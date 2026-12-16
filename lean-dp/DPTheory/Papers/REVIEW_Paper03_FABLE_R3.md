# Round-3 sign-off: `Paper03_CompFDP.lean`

- **Lean file:** `DPTheory/Papers/Paper03_CompFDP.lean`, 7802 lines, sha256 `8a48226fcf9234e9966303999ac4a5208d2c8b6e21628c031e3e472910b224c9` (same before and after the audit)
- **Paper:** `sources/paper2_comp_fdp_book.tex`
- **Previous round:** `REVIEW_Paper03_FABLE_R2.md` (MINOR REVISION)
- **Reviewer:** Fable (`claude-fable-5-2`), 2026-12-16. No `.lean` file, lakefile or earlier review was modified. No `leanchecker` replay was run.

## Verdict: ACCEPT

Both required items (R2-1, R2-2) and all five optional items (R2-3 to R2-7) are resolved. I found no false statement, vacuous theorem, trust-base problem or regression. One optional wording nit is listed in section 5.

Theorem 1 is now proved for polynomial-size Boolean circuits from size bounds on the distinguisher and on the individual suffix samplers only.

## 1. Trust base: PASS

| Check | Result |
|---|---|
| `lake env lean` on the file | Exit 0, 0 errors, 0 warnings, 71 s |
| File's own gate | Passes with **889** declarations |
| Independent sweep of the compiled module (own constant-graph traversal, not `collectAxioms`) | Also **889** declarations. Axioms reachable: `propext`, `Classical.choice`, `Quot.sound` |
| Anything after the gate | No. Its `logInfo` is the last line, and the two counts agree |
| Does the tightened gate fail when it should? | Yes, on all 10 bad inputs tried: `sorry`, `axiom`, `unsafe`, `unsafe def _a`, `partial`, `opaque`, `native_decide`, `implemented_by`, `extern`, and a hand-written `unsafe def a._unsafe_rec`. A clean theorem passes |

`unsafe def _a` passed the Round-2 gate. It is now rejected.

## 2. Regression check against Round 2: CLEAN

I recovered the exact Round-2 source (its sha256 matches the `d22ffa2c...` recorded in the R2 report) and diffed it against the current file.

- The only lines removed or changed are in the header, three docstrings and the gate.
- Every other change is an addition: the mixture-closure witness, the concrete circuit block (lines 7071-7378), the one-time-pad witness (7630-7700) and new `#print axioms` lines.
- No existing definition, statement or proof changed, so the Round-2 findings about them still hold.

## 3. R2-1, Theorem 1 for Boolean circuits: RESOLVED

`boolCircuit_poly_round_comp_fdp_composition` (line 7179) assumes:

- `k` is polynomial.
- `cs : BoolCircuitSuffixSamplers ℓ Q` gives a circuit and its own size bound `S κ r` for each round `r + 1`, and the sum over `r < k κ - 1` is polynomial. This is the paper's hypothesis (2). Round 1 is unrestricted.
- Per-round privacy holds against polynomial-size circuits, and the modulus condition holds.

The distinguisher's size bound is inside the definition of `RandPolyBoolCircuits` (7091).

| Question | Answer |
|---|---|
| Does any hypothesis mention a composed or thresholded circuit? | **No.** `realSuffixCircuit`, `SuffixMechanismSamplers` and `evalBoolSuffix` do not occur in the statement, even after unfolding the file's definitions. The same holds for all three corollaries |
| Are the composed and threshold sizes really derived? | **Yes.** All four proofs depend on `boolCircuit_suffixCompose_size_le`, `boolCircuitCostModel`, `exists_boolCircuit_threshold` and `polySize_threshold_closure`. These lemmas are no longer orphans |
| Can size be hidden in the coins? | No. Both size bounds hold for every coin outcome `ω` |
| Are the hypotheses jointly satisfiable in a non-trivial case? | **Yes** (`full_instance`, Appendix A). It has `κ + 1` adaptive rounds, each outputting the previous bit xor a randomized-response bit. The suffix sampler reads the previous round and uses up to one NOT gate, `P ≠ Q`, and `ε = log 3` is tight per round. Every hypothesis is discharged |
| Is the conclusion trivially true? | **No** (`negative_control`, Appendix A). For one round of the same mechanism, `CompFDP` with the `id` curve is *false* against `RandPolyBoolCircuits` |

**Corollaries**
- `boolCircuit_hround_of_unconditional` (7271) is correct, and `full_instance` uses it.
- `boolCircuit_poly_round_comp_epsDelta_composition` (7352) is the theorem `full_instance` instantiates.
- `boolCircuit_poly_round_comp_gdp_composition` (7288) and its constant-`μ` version (7321) have the same circuit hypotheses and add only `0 ≤ μ` and a polynomial bound. I checked these by reading and did not instantiate them separately.

**Modelling note, not a defect.** Circuits are indexed by coin outcome, and the coin distribution is arbitrary. This allows more distinguishers and samplers than the standard model, so the theorem is stronger than the paper's here.

## 4. R2-2 to R2-7: ALL RESOLVED

| Item | Status | Evidence |
|---|---|---|
| R2-2 Header accuracy | **Fixed** | The two non-existent names are gone, and a mechanical check found every declaration the header names. The abstract theorem is now described as conditional on "a flat single-run composed-circuit size bound", which is accurate |
| R2-3 Constants | **Fixed** | The header and both docstrings disclose `Σ sizes + 2M² + 2`, `max e q` and `log 10`. They match the theorems and correctly quote the paper's `O(M · S')`, `max(2, q)` and `ln 6` |
| R2-4 Scope list | **Fixed** | Adds `rem:app-fixed` and the reverse direction. The source file name is corrected |
| R2-5 Mixture closure | **Fixed** | `isBernoulliMixtureClosed_nat_markov` (1004) is proved for every measurable `Y`. The docstring explains why `Z` must be infinite |
| R2-6 Gate | **Fixed** | Exempts only names ending in `._unsafe_rec` (partial) and `.ctorIdx._impl` (unsafe). The module contains exactly 7 such names, all compiler-generated, and no safe declaration refers to them. The message now says "user-written" and lists the exemptions |
| R2-7 Proposition 1 witness | **Fixed** | `prop1_nonvacuous` (7683) applies `unbounded_M2_breaks_comp_k2` to a one-time-pad scheme. Its observer class contains `wire2 Bool`, the same kind of test that rules out plaintext, and this is proved in `wire2_mem_oneCoordObservers` |

## 5. Optional, not blocking

- **R3-1. Reverse-direction wording.** The header writes the reverse statement as "`(Q, P)` / `f_j⁻¹`". The paper says swapping the inputs gives the same bound "with zero curve inversion". Dropping `/ f_j⁻¹` would match it.

**Known and unchanged**
- The file is still not part of the default `lake build`. This was deferred on purpose in Round 2 (P1-4) until all papers finish.
- Results listed as out of scope in the header (Proposition 2(3), Theorem 2, `p`-masking) are not formalized. This verdict does not cover them.

**Limit of this audit.** I read the new statements and proofs and the definitions they rest on. For long interior proofs unchanged since Round 2 I relied on the kernel.

## Appendix A. Probes

Compiled against the audited module, built in a scratch directory under the module name `P3R3`. Both theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

```lean
import P3R3
import Lean
open MeasureTheory Set DPTheory DPTheory.Paper03
open scoped ENNReal

/-- bit with P[true] = 3/4 if w, 1/4 otherwise -/
noncomputable def rr (w : Bool) : PMF Bool :=
  PMF.ofFintype (fun b => if b = w then ENNReal.ofReal (3/4) else ENNReal.ofReal (1/4)) (by
    have h : ENNReal.ofReal (3/4) + ENNReal.ofReal (1/4) = 1 := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    cases w
    · rw [Fintype.sum_bool, if_neg (by simp), if_pos rfl, add_comm]; exact h
    · rw [Fintype.sum_bool, if_pos rfl, if_neg (by simp)]; exact h)

def prev : ∀ r : ℕ, (Fin r → Fin 1 → Bool) → Bool
  | 0, _ => false
  | r + 1, z => z (Fin.last r) 0

/-- adaptive kernel: round r outputs (previous bit) xor RR(w) -/
noncomputable def K (w : Bool) (r : ℕ) (z : Fin r → Fin 1 → Bool) : PMF (Fin 1 → Bool) :=
  (rr w).map fun b => fun _ => xor b (prev r z)

lemma flat_last (r : ℕ) (z : Fin (r + 1) → Fin 1 → Bool) :
    flattenTranscript z ⟨r, by omega⟩ = z (Fin.last r) 0 := by
  unfold flattenTranscript splitFlatIdx
  congr 1
  · congr 1; ext; simp
  · exact Subsingleton.elim _ _

def circ (r : ℕ) : Bool → MultiBoolCircuit ((r + 1) * 1) 1
  | false => ⟨[], fun _ => r, trivial, fun _ => by simp⟩
  | true => ⟨[.not r], fun _ => (r + 1) * 1, ⟨by simp [GateWF], trivial⟩, fun _ => by simp⟩

lemma circ_eval (r : ℕ) (b : Bool) (z : Fin (r + 1) → Fin 1 → Bool) :
    (circ r b).eval (flattenTranscript z) = fun _ => xor b (prev (r + 1) z) := by
  funext i
  have h := flat_last r z
  cases b <;> simp [circ, MultiBoolCircuit.eval, evalWire, evalGate, prev, h]

noncomputable def cs : BoolCircuitSuffixSamplers (fun _ => 1) (fun _ => K true) where
  Ω _ _ := Bool
  instM _ _ := inferInstance
  μ _ _ := (rr true).toMeasure
  instP _ _ := inferInstance
  C _ r := circ r
  meas _ _ _ := Measurable.of_discrete
  law _ r z := by
    simp only [circ_eval]
    exact PMF.toMeasure_map _ _ Measurable.of_discrete
  S _ _ := 1
  S_nonneg _ _ := zero_le_one
  size_le _ r ω := by cases ω <;> simp [circ, MultiBoolCircuit.size]

lemma prob_K (w : Bool) (r : ℕ) (z) (C : (Fin 1 → Bool) → Bool) :
    pmfBoolProb (K w r z) C =
      (3/4) * boolToReal (C fun _ => xor w (prev r z)) +
      (1/4) * boolToReal (C fun _ => xor (!w) (prev r z)) := by
  have h : pmfBoolProb (K w r z) C = ∫ y, boolToReal (C y) ∂(K w r z).toMeasure := by
    rw [integral_fintype Integrable.of_finite]
    unfold pmfBoolProb
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Measure.real, PMF.toMeasure_apply_singleton _ y (measurableSet_singleton y), smul_eq_mul]
    cases C y <;> simp [boolToReal]
  rw [h, K, ← PMF.toMeasure_map _ _ Measurable.of_discrete,
    integral_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  simp only [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), smul_eq_mul]
  have h3 : (ENNReal.ofReal (3/4)).toReal = 3/4 := ENNReal.toReal_ofReal (by norm_num)
  have h1 : (ENNReal.ofReal (1/4)).toReal = 1/4 := ENNReal.toReal_ofReal (by norm_num)
  rw [Fintype.sum_bool]
  cases w
  · simp only [rr, PMF.ofFintype_apply, reduceCtorEq, if_false, if_true, h3, h1, Bool.not_false]; ring
  · simp only [rr, PMF.ofFintype_apply, reduceCtorEq, if_false, if_true, h3, h1, Bool.not_true]

lemma poly_lin : IsPolyBounded fun κ : ℕ => ((κ + 1 : ℕ) : ℝ) :=
  ⟨1, 1, one_pos, fun κ => by push_cast; simp⟩

/-- FULL INSTANTIATION, κ+1 adaptive rounds, ε = log 3, every hypothesis discharged -/
theorem full_instance :
    CompFDP (RandPolyBoolCircuits (fun κ => κ + 1) (fun _ => 1))
      (fun κ => (adaptiveTranscriptPMF (K false) (κ + 1)).toMeasure)
      (fun κ => (adaptiveTranscriptPMF (K true) (κ + 1)).toMeasure)
      (fun κ => tensorTradeoff (κ + 1) (fun _ => epsDeltaSymTradeoff (Real.log 3) 0)
        (fun _ => isContinuousTradeoff_epsDeltaSym (Real.log_nonneg (by norm_num)) le_rfl)) := by
  refine boolCircuit_poly_round_comp_epsDelta_composition (fun _ => 1) (fun κ => κ + 1) poly_lin
    (fun _ => K false) (fun _ => K true) cs ?_ (fun _ _ => Real.log 3) (fun _ _ => 0)
    (fun _ _ => Real.log_nonneg (by norm_num)) (fun _ _ => le_rfl) (fun _ _ => zero_le_one)
    (E := fun _ => Real.log 3) (fun _ => Real.log_nonneg (by norm_num))
    ⟨Real.log 3, 0, Real.log_pos (by norm_num), fun _ => by simp⟩ (fun _ _ => le_rfl)
    (boolCircuit_hround_of_unconditional (fun _ => 1) (fun κ => κ + 1) _ _
      (fun _ _ => epsDeltaSymTradeoff (Real.log 3) 0) fun κ j z C => ?_)
  · refine ⟨1, 1, one_pos, fun κ => ?_⟩
    simp [cs]
  · simp only [prob_K, epsDeltaSymTradeoff, Real.exp_neg, Real.exp_log (show (0:ℝ) < 3 by norm_num),
      Bool.not_true, Bool.not_false]
    generalize C (fun _ => xor false _) = a
    generalize C (fun _ => xor true _) = b
    cases a <;> cases b <;> norm_num [boolToReal]

/-- wire-0 reader is in the concrete class -/
def wire0 : BinaryObserver (Fin 1 → Fin 1 → Bool) :=
  ⟨fun z => boolToReal (z 0 0), Measurable.of_discrete, fun _ => boolToReal_mem_Icc _⟩
theorem wire0_mem : (fun _ => wire0) ∈ RandPolyBoolCircuits (fun _ => 1) (fun _ => 1) := by
  refine ⟨fun _ => Unit, fun _ => inferInstance, fun _ => Measure.dirac (), fun _ => inferInstance,
    fun _ _ => ⟨[], 0, trivial, by simp⟩, fun _ => 0, fun _ _ => Measurable.of_discrete, fun κ z => ?_,
    fun _ => le_rfl, ⟨1, 0, one_pos, fun _ => by simp⟩, fun _ _ => by simp [BoolCircuit.size]⟩
  have h := flat_last 0 z
  simp [wire0, BoolCircuit.eval, evalWire]
  exact congrArg boolToReal h.symm

/-- NEGATIVE CONTROL: same mechanism, 1 round, is NOT id-CompFDP against the concrete class -/
theorem negative_control :
    ¬ CompFDP (RandPolyBoolCircuits (fun _ => 1) (fun _ => 1))
      (fun _ => (adaptiveTranscriptPMF (K false) 1).toMeasure)
      (fun _ => (adaptiveTranscriptPMF (K true) 1).toMeasure)
      (fun _ => idTradeoff) := by
  intro h
  obtain ⟨ν, _, hn, hb⟩ := h _ wire0_mem
  have hp : ∀ w, wire0.prob (adaptiveTranscriptPMF (K w) 1).toMeasure = if w then 3/4 else 1/4 := by
    intro w
    unfold BinaryObserver.prob
    rw [integral_pmf_toMeasure, pmfExpect_adaptiveTranscriptPMF_succ]
    have : ∀ y_lt : Fin 0 → Fin 1 → Bool, pmfExpect (K w 0 y_lt) (fun y => wire0.acceptProb
        (Fin.snoc (α := fun _ => Fin 1 → Bool) y_lt y)) = if w then 3/4 else 1/4 := by
      intro y_lt
      have e : pmfExpect (K w 0 y_lt) (fun y => wire0.acceptProb
        (Fin.snoc (α := fun _ => Fin 1 → Bool) y_lt y)) = pmfBoolProb (K w 0 y_lt) (fun y => y 0) := by
        unfold pmfExpect pmfBoolProb
        refine Finset.sum_congr rfl fun y _ => ?_
        have : (Fin.snoc (α := fun _ => Fin 1 → Bool) y_lt y : Fin 1 → Fin 1 → Bool) 0 = y :=
          Fin.snoc_last (α := fun _ => Fin 1 → Bool) _ _
        simp only [wire0, this]; by_cases hy : y 0 = true <;> simp [boolToReal, hy]
      rw [e, prob_K]; cases w <;> simp [prev, boolToReal]
    simp only [this]
    unfold pmfExpect; rw [← Finset.sum_mul, pmf_sum_toReal, one_mul]
  obtain ⟨n, hn⟩ := hn 1
  have h1 := hn (n + 3) (by omega)
  have h2 := (le_max_right _ _).trans (hb (n + 3) (1/4) ⟨by norm_num, by norm_num⟩)
  simp only [BinaryObserver.pushMeasure, hp] at h2
  have h3 := tradeoffFn_bernMeasure_le_vertex (p := 1/4) (q := 3/4) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have h4 : 1 / (((n + 3 : ℕ) : ℝ) + 1) ^ 1 ≤ 1/4 := by
    rw [pow_one]; apply one_div_le_one_div_of_le (by norm_num)
    push_cast; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  simp [idTradeoff] at h2
  norm_num at h1 h2 h3 h4
  linarith
#print axioms full_instance
#print axioms negative_control
```
