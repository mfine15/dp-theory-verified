# Round-2 hostile audit: `Paper03_CompFDP.lean`

- **Lean file:** `DPTheory/Papers/Paper03_CompFDP.lean`, 7368 lines, sha256 `d22ffa2c8c6adc4ca0e819fa1d0d6b27d3f80ee83e537b8f8ee61080144bb75c` (same before and after the audit)
- **Paper:** `sources/paper2_comp_fdp_book.tex`
- **Round 1:** `REVIEW_Paper03_FABLE.md` (MAJOR REVISION)
- **Reviewer:** Fable (`claude-fable-5-2`), 2026-12-16. No `.lean` file, lakefile or earlier review was modified. No `leanchecker` replay was run.

## Verdict: MINOR REVISION

No false statement, vacuous theorem or trust-base problem was found. P0-1 is fixed. P0-2 is mostly fixed, with one real gap left:

> **Theorem 1 still assumes the size of the *composed* suffix circuit.** The file proves the concrete composition bound that would discharge this assumption, but never uses it. No theorem in the file states Theorem 1 for polynomial-size Boolean circuits.

The gap is missing assembly, not missing mathematics. I closed it: **Appendix A is a 145-line block that compiles when inserted into the file**, passes the file's own gate (872 declarations), and proves Theorem 1 from *individual* size bounds only.

**To reach ACCEPT:** add Appendix A or an equivalent (R2-1), and correct the header (R2-2). Everything else is optional.

## 1. Trust base: PASS

| Check | Result |
|---|---|
| `lake env lean` on the file | Exit 0, 0 errors, 0 warnings, 71 s |
| Independent sweep of the compiled module, using my own constant-graph traversal rather than `collectAxioms` | Exactly **810** declarations. Axioms reachable: `propext`, `Classical.choice`, `Quot.sound` |
| `sorry`, `admit`, `axiom`, `native_decide`, `opaque`, `extern` | None |
| User-written `unsafe`, `partial`, `implemented_by` | None |
| Anything after the gate | No. The gate's `logInfo` is the last line, and the gate's count equals the count in the compiled module |
| Does the gate fail when it should? | Yes, on `sorry`, `axiom`, `partial`, `opaque`, `native_decide`, `implemented_by` and `unsafe` |

**The gate's "zero unsafe/partial/implemented_by" message is not literally true.** The module contains 7 compiler-generated auxiliaries: `BoolGate.ctorIdx._impl` (unsafe, attached by `implemented_by`) and six partial `_unsafe_rec` definitions (`evalWire`, `appendDag`, `DagWF`, `buildThresholdRow`, `evalBoolSuffix`, `runSuffix`). They are harmless: no safe declaration in the module refers to them, and the kernel ignores them. But the gate exempts every internal name, so a hand-written `unsafe def _a` also passes (tested). This cannot affect soundness.

**Limit of this audit:** I read the statements and definitions of the headline theorems and of everything new in the circuit, sampler and encryption sections. For long interior proofs I relied on the kernel.

## 2. P0-1, Proposition 1: FIXED

`PKE`, `PKE.M₁`, `PKE.brute`, `PKE.M₂`, `PKE.M₁₂` and `unbounded_M2_breaks_comp_k2` (line 7182) now state the paper's proposition:

- The key pair is drawn fresh in every run of `M₁`.
- `brute` searches for a secret key in the support of `KeyGen`, as in the paper.
- IND-CPA security is an explicit asymptotic hypothesis.
- The conclusions are `CompFDP` for round 1, unconditional `id`-privacy for round 2, and failure of `CompFDP` for `id ⊗ id` against every class containing the one-wire test.

**Attempts to break it** (Appendix B, all compiled, standard axioms only)

| Attack | Result |
|---|---|
| Is the IND-CPA hypothesis unsatisfiable? | **No.** A one-time-pad scheme (`pk = sk = b`, `c = w xor b`) satisfies it with `ν = 0` against all observers that read one coordinate. That class contains `wire2`, the test that killed the Round-1 version. The full theorem instantiates (`prop1_nonvacuous`) |
| Does plaintext still pass? | Not for any class containing `wire2` (`plaintext_fails_ind_cpa`, line 7244, is correct). This was the Round-1 acceptance criterion |
| Can a weak class trivialize it? | Yes, as expected. Plaintext passes against constant observers (`plain_ok_for_constants`), because `O₁` is a free parameter |
| Is it contradictory for unbounded observers? | Yes, and it should be. If `O₁` contains the brute-force decryptor, the hypothesis is false (`cpa_false_of_brute`) |

**Remaining caveats (optional)**
- Nothing formal says that `M₂` is expensive or that `M₁` is efficient, and `O₁` and `O₁₂` are unrelated classes. "Unbounded" is therefore a description, not a conclusion.
- Dropping efficiency of the scheme makes the theorem more general, so this is not a defect.
- To tie it to Theorem 1, add a corollary with both classes set to polynomial-size circuits.

## 3. P0-2, Theorem 1: MOSTLY FIXED, one gap (R2-1)

**What is now really proved**
- `polySize_threshold_closure` (5788) derives closure under an `M(κ)`-fold threshold from the cost model. It is correct, including the case `sel κ = none` and the `M^d_thr` term.
- `SuffixMechanismSamplers` (5839) covers only rounds `r + 1`. Round 1 is unrestricted, as the paper requires.
- `scoreOfCircuit_realSuffixCircuit` (6047) proves that the sampled suffix has the correct law. Round 1 simply assumed this.
- `BoolCircuit` (6453) is an honest circuit model: gates read only earlier wires, constants are allowed, and input wires cost nothing.
- `exists_boolCircuit_threshold` (6657) is a genuine dynamic-programming circuit of size at most `Σ sizes + 2M² + 2`.
- `boolCircuitCostModel` (6845) uses minimum gate count, so the abstract cost interface is inhabited by a realistic model.
- `boolCircuit_suffixCompose_size_le` (6909) proves the flat bound `2 + Σ|M_i| + |D|`. This is the paper's "zero nesting" step.

**R2-1 (required). The composed size is still a hypothesis.** `hO_poly_size` (line 6118 ff., and again in Corollary 1, its constant-`μ` version and the `(ε, δ)` corollary) assumes

`cost.size κ (fun y => realSuffixCircuit sam D_circ κ j y_lt y ω) ≤ S_D κ + S_suf κ`.

This is a bound on `D` already composed with the whole suffix, not on `D` and the mechanisms separately. Specifically:

1. `SuffixMechanismSamplers` has no size field. Nothing in the theorem bounds a mechanism.
2. `S_suf` carries no information. The condition with any polynomial `S_suf` is equivalent to the condition with `S_suf = 0` (`S_suf_is_decoration`, Appendix B).
3. `boolCircuitCostModel` and `boolCircuit_suffixCompose_size_le` are **orphans**. Outside their own definitions they appear only in docstrings and `#print axioms` lines.
4. The abstract interface alone forces no efficiency. The cost model `size ≡ 0` is legal and makes `PolySizeCircuits = Set.univ` (`freeCost_univ`).

So the header's claim that closure is derived "directly from `CircuitCostModel` and poly-size suffix samplers" (lines 85-86) overstates the theorem. The theorem's own docstring, item 2, describes the hypothesis accurately.

**How serious is it?** Much less than in Round 1. The old `hflat_closure` assumed the `M`-fold circuit was in the class; that part is now proved. What remains is the single-run composition bound, which is true and already proved for real circuits. The hypothesis is not circular or unrealistic, because `thm1_boolCircuit` discharges it.

**Fix.** Appendix A adds:
- `RandPoly k ℓ`: randomized distinguishers given by a Boolean circuit per coin outcome, with one polynomial size bound.
- `CircuitSuffix`: a sampler for each round `r + 1`, given by an `ℓ`-bit-output circuit per coin outcome, with its own size bound.
- `thm1_boolCircuit`: assumes `Σ_r S_r(κ)` is polynomial, per-round privacy against polynomial-size circuits, and the modulus condition, and concludes `CompFDP (RandPoly k ℓ)` for the tensor product. Complement closure is proved with one NOT gate.

Corollary 1 and the `(ε, δ)` corollary should get the same concrete version.

The hypotheses are jointly satisfiable: kernels that are unconditionally `f_j`-private satisfy the per-round hypothesis with `ν = 0` (`hround_of_unconditional`, compiled).

**Checked and cleared**
- *Hiding complexity in the coins:* this fails, because the size bound holds for every coin outcome `ω`.
- *Per-outcome circuits instead of coin input wires:* fixing the coins of a standard randomized circuit costs at most two constant gates, so standard circuits are covered. I did not formalize this remark.
- *No bound on transcript length:* this makes the theorem more general than the paper's.

## 4. Round-1 P1 and P2 items

| Item | Status | Assessment |
|---|---|---|
| P1-1 Gaussian corollary | **Fixed** | `gaussianTradeoff` is defined as `T(N(0,1), N(μ,1))`, and `gaussianTradeoff_one_sub_cdf` gives the closed form for `μ ≥ 0`. `tensorTradeoff_gaussian` and `_const` hold on all of `[0,1]`, including `k = 0` and `μ = 0`. `hasPolyLogInvModulus_gaussian` and both GDP composition theorems are correct, subject to R2-1 |
| P1-2 `(ε, δ)` corollary | **Fixed** | `hasPolyLogInvModulus_epsDeltaSym` and `poly_round_comp_epsDelta_composition`, subject to R2-1 |
| P1-3 Mixture closure | **Fixed** | `IsBernoulliMixtureClosed` no longer mentions `P` or `Q`, and the curve inequality is a lemma. It is satisfiable: all Markov kernels into `ℕ` (`mix_sat`, compiled). See R2-5 |
| P1-4 Build wiring | **Deferred** | Intentional, until all 17 papers finish. Until then `lake build` does not check this file |
| P1-5 `CompFDP` | **Fixed** | Matches Definition 1, with the quantifiers in the right order |
| P1-6 Scope list | **Mostly fixed** | Lists Prop 2(3), Theorem 2, `p`-masking and the single alphabet. See R2-4 |
| P2-1 Gate | **Fixed** | See section 1 for the wording |
| P2-2 Single alphabet | **Fixed** | Disclosed |
| P2-3 `canonicalP` | **Fixed** | `canonicalP_eq_volume_restrict_Icc` is exact equality of measures |
| P2-4 Tensor sanity lemmas | **Fixed** | `tensorTradeoff_id`, `tensorTradeoff_one`, `isContinuousTradeoff_tensorTradeoff`. `continuousOn_tradeoffFn` holds for any two probability measures, including at `0` |
| P2-5 Bathtub optimum | **Fixed** | `bathtub_isGreatest_expect` combines feasibility and optimality |
| P2-6 Link to `ApproxDP` | **Fixed** | `approxDP_iff_binary_observer_epsDelta` uses `approxDP_iff_sym_fdp` in its proof. It needs symmetric adjacency, as it should |
| P2-7, P2-8 Citation and drafting notes | **Fixed** | Both are gone |

## 5. Findings for the next revision

**Required**
- **R2-1.** Add the concrete circuit version of Theorem 1 (section 3, Appendix A).
- **R2-2. The header names two theorems that do not exist** (lines 79-80): `BoolCircuit.threshold_size_le` and `BoolCircuit.suffixCompose_size_le`. The real names are `exists_boolCircuit_threshold` and `boolCircuit_suffixCompose_size_le`. Also correct lines 85-86, or make them true by applying R2-1.

**Optional**
- **R2-3. Undisclosed differences from the paper's constants.** The threshold circuit costs `Σ sizes + 2M² + 2`, while the paper claims `O(M · S')`. The Gaussian modulus uses `max(e, q)` and `ln 10` where the paper uses `max(2, q)` and `ln 6`. Neither affects any polynomial bound.
- **R2-4. Scope list.** Add the remark `rem:app-fixed` (one `ν` for all neighbours by diagonalization) and the reverse-direction statement in Theorem 1. The header also cites `book_paper.tex`, but the file in `sources/` is `paper2_comp_fdp_book.tex`.
- **R2-5. Mixture closure needs an infinite output space.** Each mixture of a kernel with itself doubles the support, so for nonempty `Y` no nonempty class with finite `Z` is closed. The paper avoids this by letting the output space vary. Say so in the docstring and include `mix_sat`.
- **R2-6. Gate wording.** Say "no user-written unsafe/partial/implemented_by", or list the 7 exempted names.
- **R2-7.** Add `prop1_nonvacuous` next to `plaintext_fails_ind_cpa`, so the file shows both that bad schemes fail and that a good one passes.

## Appendix A. Theorem 1 for Boolean circuits (R2-1)

Tested by inserting this block before `end HybridComposition` in a scratch copy: exit 0, no warnings, gate passes with 872 declarations. If you rename the namespace, nothing else changes.

```lean
namespace E2E

/-- transcript of `a` rounds of `ℓ`-bit strings, flattened. -/
def flat {a ℓ : ℕ} (z : Fin a → Fin ℓ → Bool) : Fin (a * ℓ) → Bool :=
  fun idx => z (splitFlatIdx idx).1 (splitFlatIdx idx).2

/-- NOT gate on the output. -/
def bnot {n : ℕ} (C : BoolCircuit n) : BoolCircuit n :=
  ⟨.not C.out :: C.gates, n + C.gates.length, ⟨C.wf_out, C.wf_gates⟩, by simp⟩
lemma bnot_eval {n : ℕ} (C : BoolCircuit n) (x : Fin n → Bool) : (bnot C).eval x = !C.eval x := by
  simp [bnot, BoolCircuit.eval, evalWire, evalGate]
lemma bnot_size {n : ℕ} (C : BoolCircuit n) : (bnot C).size = C.size + 1 := by
  simp [bnot, BoolCircuit.size]

/-- Genuine `O_poly`: randomized Boolean circuit families (coins hard-wired per `ω`) of poly size on
the flattened `k κ * ℓ κ`-bit transcript. -/
def RandPoly (k ℓ : ℕ → ℕ) : Set (∀ κ, BinaryObserver (Fin (k κ) → Fin (ℓ κ) → Bool)) :=
  {D | ∃ (Ω : ℕ → Type) (_ : ∀ κ, MeasurableSpace (Ω κ)) (μ : ∀ κ, Measure (Ω κ))
      (_ : ∀ κ, IsProbabilityMeasure (μ κ)) (C : ∀ κ, Ω κ → BoolCircuit (k κ * ℓ κ)) (S : ℕ → ℝ),
      (∀ κ z, Measurable fun ω => (C κ ω).eval (flat z)) ∧
      (∀ κ z, (D κ).acceptProb z = ∫ ω, boolToReal ((C κ ω).eval (flat z)) ∂(μ κ)) ∧
      (∀ κ, 0 ≤ S κ) ∧ IsPolyBounded S ∧ ∀ κ ω, ((C κ ω).size : ℝ) ≤ S κ}

/-- Genuine PPT suffix: each round `r+1` of `Q` is sampled by `ℓ`-bit-output circuits. -/
structure CircuitSuffix (ℓ : ℕ → ℕ)
    (Q : ∀ κ (r : ℕ), (Fin r → Fin (ℓ κ) → Bool) → PMF (Fin (ℓ κ) → Bool)) where
  Ω : ℕ → ℕ → Type
  instM : ∀ κ r, MeasurableSpace (Ω κ r)
  μ : ∀ κ r, Measure (Ω κ r)
  instP : ∀ κ r, IsProbabilityMeasure (μ κ r)
  C : ∀ κ r, Ω κ r → MultiBoolCircuit ((r + 1) * ℓ κ) (ℓ κ)
  meas : ∀ κ r z, Measurable fun ω => (C κ r ω).eval (flat z)
  law : ∀ κ r z, (μ κ r).map (fun ω => (C κ r ω).eval (flat z)) = (Q κ (r + 1) z).toMeasure
  S : ℕ → ℕ → ℝ
  S0 : ∀ κ r, 0 ≤ S κ r
  size_le : ∀ κ r ω, ((C κ r ω).size : ℝ) ≤ S κ r

variable {ℓ : ℕ → ℕ} {Q : ∀ κ (r : ℕ), (Fin r → Fin (ℓ κ) → Bool) → PMF (Fin (ℓ κ) → Bool)}

def CircuitSuffix.sam (cs : CircuitSuffix ℓ Q) :
    SuffixMechanismSamplers (fun κ => Fin (ℓ κ) → Bool) Q where
  Ω := cs.Ω
  instM := cs.instM
  μ := cs.μ
  instP := cs.instP
  sample κ r z ω := (cs.C κ r ω).eval (flat z)
  measurable_sample := cs.meas
  law_sample := cs.law

/-- input-arity cast for circuits -/
def castC {n n' m : ℕ} (h : n = n') (C : MultiBoolCircuit n m) : MultiBoolCircuit n' m := h ▸ C
lemma castC_size {n n' m : ℕ} (h : n = n') (C : MultiBoolCircuit n m) : (castC h C).size = C.size := by
  subst h; rfl
lemma castC_flat {a a' l m : ℕ} (h : a = a') (C : MultiBoolCircuit (a * l) m) (z : Fin a' → Fin l → Bool) :
    (castC (by rw [h]) C : MultiBoolCircuit (a' * l) m).eval (flat z) = C.eval (flat (z ∘ Fin.cast h)) := by
  subst h; rfl

/-- The file's abstract `runSuffix` IS the concrete `evalBoolSuffix`. -/
lemma run_eq (cs : CircuitSuffix ℓ Q) (κ j d : ℕ) (y_lt : Fin j → Fin (ℓ κ) → Bool) (y : Fin (ℓ κ) → Bool)
    (ω : ∀ i : Fin d, cs.Ω κ (j + i.val)) : ∀ m (hm : m ≤ d),
    cs.sam.runSuffix κ j m (Fin.snoc (α := fun _ => Fin (ℓ κ) → Bool) y_lt y)
      (fun i => ω ⟨i.val, by omega⟩) =
    evalBoolSuffix (fun i : Fin d => castC (by rw [Nat.add_right_comm]) (cs.C κ (j + i.val) (ω i))) y_lt y m hm
  | 0, _ => rfl
  | m + 1, hm => by
    have ih := run_eq cs κ j d y_lt y ω m (by omega)
    have ih' : cs.sam.runSuffix κ j m (Fin.snoc (α := fun _ => Fin (ℓ κ) → Bool) y_lt y)
      (fun i => (fun i : Fin (m+1) => ω ⟨i.val, by omega⟩) i.castSucc) = _ := ih
    simp only [SuffixMechanismSamplers.runSuffix, evalBoolSuffix]
    rw [ih']
    congr 1
    exact (castC_flat (Nat.add_right_comm j m 1) (cs.C κ (j+m) (ω ⟨m, by omega⟩)) _).symm

/-- **Theorem 1 end-to-end for actual Boolean circuits**: only *individual* size bounds on `D` and
on each suffix mechanism are assumed; no hypothesis mentions a composed circuit. -/
theorem thm1_boolCircuit (ℓ k : ℕ → ℕ) (hk : IsPolyBounded fun κ => (k κ : ℝ))
    (P Q : ∀ κ (r : ℕ), (Fin r → Fin (ℓ κ) → Bool) → PMF (Fin (ℓ κ) → Bool))
    (cs : CircuitSuffix ℓ Q)
    (hS : IsPolyBounded fun κ => ∑ r ∈ Finset.range (k κ - 1), cs.S κ r)
    (fs : ℕ → ℕ → ℝ → ℝ) (hfs : ∀ κ j, IsContinuousTradeoff (fs κ j)) (hmod : HasPolyLogInvModulus k fs)
    (hround : ∀ C ∈ PolySizeCircuits (boolCircuitCostModel ℓ), ∃ ν : ℕ → ℝ, (∀ κ, 0 ≤ ν κ) ∧ IsNegligible ν ∧
      ∀ κ (j : Fin (k κ)) (y_lt : Fin j.val → Fin (ℓ κ) → Bool),
        fs κ j.val (pmfBoolProb (P κ j.val y_lt) (C κ)) - ν κ ≤ 1 - pmfBoolProb (Q κ j.val y_lt) (C κ)) :
    CompFDP (RandPoly k ℓ)
      (fun κ => (adaptiveTranscriptPMF (P κ) (k κ)).toMeasure)
      (fun κ => (adaptiveTranscriptPMF (Q κ) (k κ)).toMeasure)
      (fun κ => tensorTradeoff (k κ) (fun j => fs κ j) (fun j => hfs κ j)) := by
  have hSsum : IsPolyBounded fun κ => 2 + ∑ r ∈ Finset.range (k κ - 1), cs.S κ r := by
    obtain ⟨C, d, hC, h⟩ := hS
    refine ⟨2 + C, d, by positivity, fun κ => ?_⟩
    have : (1:ℝ) ≤ ((κ:ℝ)+1)^d := one_le_pow₀ (by linarith [(Nat.cast_nonneg κ : (0:ℝ) ≤ κ)])
    nlinarith [h κ]
  refine poly_round_comp_fdp_composition (fun κ => Fin (ℓ κ) → Bool) (boolCircuitCostModel ℓ) k hk P Q cs.sam
    (fun κ => 2 + ∑ r ∈ Finset.range (k κ - 1), cs.S κ r)
    (fun κ => add_nonneg zero_le_two (Finset.sum_nonneg fun r _ => cs.S0 κ r)) hSsum
    fs hfs hmod (RandPoly k ℓ) ?_ ?_ hround
  · rintro D ⟨Ω, iM, μ, iP, C, S, hm, hD, h0, hp, hsz⟩
    refine ⟨Ω, iM, μ, iP, fun κ ω => bnot (C κ ω), fun κ => S κ + 1, fun κ z => ?_, fun κ z => ?_,
      fun κ => by linarith [h0 κ], ?_, fun κ ω => ?_⟩
    · simp only [bnot_eval]; exact Measurable.of_discrete.comp (hm κ z)
    · have hint : Integrable (fun ω => boolToReal ((C κ ω).eval (flat z))) (μ κ) :=
        Integrable.of_bound (measurable_boolToReal.comp (hm κ z)).aestronglyMeasurable 1
          (ae_of_all _ fun ω => by
            rw [Real.norm_eq_abs, abs_of_nonneg (boolToReal_mem_Icc _).1]; exact (boolToReal_mem_Icc _).2)
      have : ∀ ω, boolToReal ((bnot (C κ ω)).eval (flat z)) = 1 - boolToReal ((C κ ω).eval (flat z)) := by
        intro ω; rw [bnot_eval]; cases (C κ ω).eval (flat z) <;> simp [boolToReal]
      simp only [this, BinaryObserver.compl, hD]
      rw [integral_sub (integrable_const _) hint]; simp
    · obtain ⟨c, d, hc, h⟩ := hp
      refine ⟨c + 1, d, by positivity, fun κ => ?_⟩
      have : (1:ℝ) ≤ ((κ:ℝ)+1)^d := one_le_pow₀ (by linarith [(Nat.cast_nonneg κ : (0:ℝ) ≤ κ)])
      linarith [h κ]
    · rw [bnot_size]; push_cast; linarith [hsz κ ω]
  · rintro D ⟨Ω, iM, μ, iP, C, S, hm, hD, h0, hp, hsz⟩
    refine ⟨Ω, iM, μ, iP, fun κ z ω => (C κ ω).eval (flat z), S, hm, hD, h0, hp, fun κ j y_lt ω => ?_⟩
    obtain ⟨G, hGs, hGe⟩ := boolCircuit_suffixCompose_size_le (ℓ := ℓ κ) (k := k κ) (j := j.val)
      (d := k κ - (j.val + 1)) (by omega)
      (fun i => castC (by rw [Nat.add_right_comm]) (cs.C κ (j.val + i.val) (ω.1 i))) (C κ ω.2) y_lt
    have hle : minBoolCircuitSize (fun y => realSuffixCircuit cs.sam (fun κ z ω => (C κ ω).eval (flat z)) κ j y_lt y ω) ≤ G.size := by
      refine minBoolCircuitSize_le G fun y => ?_
      rw [hGe y]
      have hr := run_eq cs κ j.val (k κ - (j.val+1)) y_lt y ω.1 _ le_rfl
      simp only [realSuffixCircuit]
      congr 1
      funext idx
      simp only [flat, Function.comp]
      rw [← hr]
      congr 1
    refine hle.trans ?_
    have h1 : (G.size : ℝ) ≤ 2 + (∑ i : Fin (k κ - (j.val+1)), ((cs.C κ (j.val+i.val) (ω.1 i)).size : ℝ)) + (C κ ω.2).size := by
      have := hGs
      simp only [castC_size] at this
      exact_mod_cast this
    have h2 : (∑ i : Fin (k κ - (j.val+1)), ((cs.C κ (j.val+i.val) (ω.1 i)).size : ℝ)) ≤
        ∑ r ∈ Finset.range (k κ - 1), cs.S κ r := by
      calc _ ≤ ∑ i : Fin (k κ - (j.val+1)), cs.S κ (j.val + i.val) := Finset.sum_le_sum fun i _ => cs.size_le _ _ _
        _ = ∑ i ∈ Finset.range (k κ - (j.val+1)), cs.S κ (j.val + i) := Fin.sum_univ_eq_sum_range (fun i => cs.S κ (j.val + i)) _
        _ = ∑ r ∈ Finset.Ico j.val (k κ - 1), cs.S κ r := by
            rw [Finset.sum_Ico_eq_sum_range]; congr 2; omega
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun r hr => by
            simp only [Finset.mem_Ico, Finset.mem_range] at *; omega) fun r _ _ => cs.S0 κ r
    have := hsz κ ω.2
    linarith
end E2E
```

## Appendix B. Adversarial probes

Compiled in a scratch file that imports the audited module, with `open MeasureTheory Set DPTheory DPTheory.Paper03`. Every result depends only on `propext`, `Classical.choice` and `Quot.sound`.

```lean
/-! one-time-pad-style PKE: pk = sk = random pad bit, c = w xor pk. -/
noncomputable def unifB : PMF Bool :=
  PMF.ofFintype (fun _ => 2⁻¹) (by simp [ENNReal.mul_inv_cancel])
noncomputable def otp : PKE Bool Bool Bool where
  keyGen := unifB.map fun b => (b, b)
  enc pk w := PMF.pure (xor w pk)
  dec sk c := xor c sk
  correct := by
    intro pk sk h w c hc
    have h' : (pk, sk) ∈ (unifB.map fun b => (b, b)).support := h
    rw [PMF.mem_support_map_iff] at h'
    obtain ⟨b, _, hb⟩ := h'
    cases hb
    have : c ∈ (PMF.pure (xor w pk)).support := hc
    rw [PMF.mem_support_pure_iff] at this
    subst this; cases w <;> cases pk <;> rfl

/-- observers reading at most one coordinate (contains the Round-1 killer `wire2`). -/
def oneCoord : Set (∀ _ : ℕ, BinaryObserver (Bool × Bool)) :=
  {D | ∀ κ, (∃ g : Bool → ℝ, ∀ p, (D κ).acceptProb p = g p.1) ∨ ∃ g : Bool → ℝ, ∀ p, (D κ).acceptProb p = g p.2}

theorem wire_mem : (fun _ => wire2 Bool) ∈ oneCoord := fun _ => Or.inr ⟨boolToReal, fun _ => rfl⟩

theorem otp_M₁ (w : Bool) : otp.M₁ w = unifB.map fun b => (b, xor w b) := by
  simp only [PKE.M₁, otp, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]

theorem otp_cpa : ∀ D ∈ oneCoord, ∃ ν : ℕ → ℝ, (∀ κ, 0 ≤ ν κ) ∧ IsNegligible ν ∧ ∀ κ,
    |(D κ).prob (otp.M₁ false).toMeasure - (D κ).prob (otp.M₁ true).toMeasure| ≤ ν κ := by
  intro D hD
  refine ⟨fun _ => 0, fun _ => le_rfl, fun d => ⟨0, fun κ _ => by positivity⟩, fun κ => ?_⟩
  have key : ∀ w, (D κ).prob (otp.M₁ w).toMeasure =
      (1/2) * (D κ).acceptProb (false, w) + (1/2) * (D κ).acceptProb (true, !w) := by
    intro w
    unfold BinaryObserver.prob
    rw [integral_pmf_toMeasure, otp_M₁]
    cases w <;>
    simp [pmfExpect, Fintype.sum_prod_type, unifB, PMF.ofFintype_apply, ENNReal.toReal_inv,
      Finset.filter_insert, Finset.filter_singleton] <;> ring
  rw [key, key]
  rcases hD κ with ⟨g, hg⟩ | ⟨g, hg⟩ <;> simp only [hg, Bool.not_false, Bool.not_true]
  · simp
  · rw [abs_le]; constructor <;> linarith

/-- every hypothesis of Prop 1 is met by a concrete scheme & a class containing the killer wire test -/
def prop1_nonvacuous := unbounded_M2_breaks_comp_k2 (fun _ => Bool) (fun _ => Bool) (fun _ => Bool)
  (fun _ => otp) oneCoord otp_cpa

/-- hypotheses are contradictory as soon as O₁ contains the brute-force decryptor (so `O₁ = univ` is vacuous, as it must be). -/
theorem cpa_false_of_brute
    (PK SK CT : ℕ → Type) [∀ κ, Countable (PK κ)] [∀ κ, Countable (CT κ)]
    [∀ κ, MeasurableSpace (PK κ)] [∀ κ, DiscreteMeasurableSpace (PK κ)]
    [∀ κ, MeasurableSpace (CT κ)] [∀ κ, DiscreteMeasurableSpace (CT κ)]
    (E : ∀ κ, PKE (PK κ) (SK κ) (CT κ))
    (hm : ∀ κ, Measurable fun y => boolToReal ((E κ).brute y)) :
    ¬ ∃ ν : ℕ → ℝ, (∀ κ, 0 ≤ ν κ) ∧ IsNegligible ν ∧ ∀ κ,
      |(⟨fun y => boolToReal ((E κ).brute y), hm κ, fun _ => boolToReal_mem_Icc _⟩ : BinaryObserver _).prob ((E κ).M₁ false).toMeasure
       - (⟨fun y => boolToReal ((E κ).brute y), hm κ, fun _ => boolToReal_mem_Icc _⟩ : BinaryObserver _).prob ((E κ).M₁ true).toMeasure| ≤ ν κ := by
  rintro ⟨ν, _, hn, hb⟩
  obtain ⟨K, hK⟩ := hn 1
  have h1 := hK (K+1) (by omega)
  have h2 := hb (K+1)
  have hp : ∀ w, (⟨fun y => boolToReal ((E (K+1)).brute y), hm _, fun _ => boolToReal_mem_Icc _⟩ : BinaryObserver _).prob ((E (K+1)).M₁ w).toMeasure = boolToReal w := by
    intro w
    unfold BinaryObserver.prob
    have : (fun y => boolToReal ((E (K+1)).brute y)) =ᵐ[((E (K+1)).M₁ w).toMeasure] fun _ => boolToReal w := by
      have hs : MeasurableSet ((E (K+1)).M₁ w).support := (Set.to_countable _).measurableSet
      have h0 : ((E (K+1)).M₁ w).toMeasure ((E (K+1)).M₁ w).supportᶜ = 0 := by
        rw [PMF.toMeasure_apply_eq_zero_iff _ hs.compl]; exact disjoint_compl_right
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with y hy
      rw [(E (K+1)).brute_correct w y (by simpa using hy)]
    rw [integral_congr_ae this]; simp
  rw [hp, hp] at h2
  simp [boolToReal] at h2 h1
  have : ((K:ℝ)+1+1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith [(Nat.cast_nonneg K : (0:ℝ) ≤ K)])
  linarith

/-- Structural mixture closure is satisfiable (Z = ℕ, all Markov kernels). -/
theorem mix_sat {Y : Type*} [MeasurableSpace Y] :
    IsBernoulliMixtureClosed {K : Y → Measure ℕ | Measurable K ∧ ∀ y, IsProbabilityMeasure (K y)} := by
  intro K₁ h₁ K₂ h₂ w hw
  let e : Bool × ℕ ≃ ℕ := Equiv.boolProdNatEquivNat
  have he : Measurable e := Measurable.of_discrete
  refine ⟨fun y => (bernoulliMixKernel K₁ K₂ w y).map e, ⟨(Measure.measurable_map e he).comp (measurable_bernoulliMixKernel h₁.1 h₂.1 h₁.2 h₂.2 w), fun y => ?_⟩, e.symm, Measurable.of_discrete, fun y => ?_⟩
  · have := h₁.2 y; have := h₂.2 y
    have : IsProbabilityMeasure (bernoulliMixKernel K₁ K₂ w y) := ⟨by
      simp [bernoulliMixKernel, ← ENNReal.ofReal_add hw.1 (sub_nonneg.2 hw.2)]⟩
    exact (Measure.isProbabilityMeasure_map_iff he.aemeasurable).2 this
  · rw [Measure.map_map Measurable.of_discrete he]; simp

/-- a free cost model: the abstract `CircuitCostModel` interface alone forces no efficiency. -/
def freeCost (Y : ℕ → Type) : CircuitCostModel Y where
  size _ _ := 0
  c := 1
  hc := one_pos
  d_thr := 0
  size_nonneg _ _ := le_rfl
  size_false_le _ := zero_le_one
  size_threshold_le _ _ _ _ := by simp
theorem freeCost_univ (Y : ℕ → Type) : PolySizeCircuits (freeCost Y) = Set.univ :=
  Set.eq_univ_of_forall fun _ => ⟨1, 0, one_pos, fun _ => by simp [freeCost]⟩

/-- `S_suf` in Theorem 1 carries no information: the composed-size hypothesis with any poly `S_suf`
is equivalent to the one with `S_suf = 0`. (stated for the size clause) -/
theorem S_suf_is_decoration {ι : ℕ → Type} (sz : ∀ κ, ι κ → ℝ) (S_suf : ℕ → ℝ)
    (h0 : ∀ κ, 0 ≤ S_suf κ) (hp : IsPolyBounded S_suf) :
    (∃ S_D : ℕ → ℝ, (∀ κ, 0 ≤ S_D κ) ∧ IsPolyBounded S_D ∧ ∀ κ i, sz κ i ≤ S_D κ + S_suf κ) ↔
    (∃ S_D : ℕ → ℝ, (∀ κ, 0 ≤ S_D κ) ∧ IsPolyBounded S_D ∧ ∀ κ i, sz κ i ≤ S_D κ + 0) := by
  constructor
  · rintro ⟨S, h, ⟨c, d, hc, hb⟩, hs⟩
    obtain ⟨c', d', hc', hb'⟩ := hp
    refine ⟨fun κ => S κ + S_suf κ, fun κ => add_nonneg (h κ) (h0 κ), ⟨c + c', max d d', by positivity, fun κ => ?_⟩, fun κ i => by simpa using hs κ i⟩
    have hx : (1 : ℝ) ≤ (κ : ℝ) + 1 := by linarith [(Nat.cast_nonneg κ : (0 : ℝ) ≤ κ)]
    have p1 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (le_max_left d d')) hc.le
    have p2 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (le_max_right d d')) hc'.le
    linarith [hb κ, hb' κ]
  · rintro ⟨S, h, hb, hs⟩
    exact ⟨S, h, hb, fun κ i => by linarith [hs κ i, h0 κ]⟩

noncomputable def plainE : PKE Unit Unit Bool :=
  ⟨PMF.pure ((), ()), fun _ w => PMF.pure w, fun _ c => c, fun _ _ _ w c hc => by
     simp only [PMF.pure_apply, ne_eq, ite_eq_right_iff, Classical.not_imp] at hc; exact hc.1⟩
/-- plaintext still meets `hcpa` for a toothless class (constant observers). -/
theorem plain_ok_for_constants : ∀ D ∈ {D : ∀ _ : ℕ, BinaryObserver (Unit × Bool) | ∀ κ, ∃ c, ∀ p, (D κ).acceptProb p = c},
    ∃ ν : ℕ → ℝ, (∀ κ, 0 ≤ ν κ) ∧ IsNegligible ν ∧ ∀ κ,
      |(D κ).prob (plainE.M₁ false).toMeasure - (D κ).prob (plainE.M₁ true).toMeasure| ≤ ν κ := by
  intro D hD
  refine ⟨fun _ => 0, fun _ => le_rfl, fun d => ⟨0, fun κ _ => by positivity⟩, fun κ => ?_⟩
  obtain ⟨c, hc⟩ := hD κ
  simp [BinaryObserver.prob, hc]
```

Joint satisfiability of the per-round hypothesis:

```lean
/-- Joint satisfiability: every hypothesis of `thm1_boolCircuit` holds whenever rounds are
unconditionally `f`-private (here for arbitrary circuit-samplable `Q` and any `P`). -/
theorem hround_of_unconditional (ℓ k : ℕ → ℕ)
    (P Q : ∀ κ (r : ℕ), (Fin r → Fin (ℓ κ) → Bool) → PMF (Fin (ℓ κ) → Bool))
    (fs : ℕ → ℕ → ℝ → ℝ)
    (h : ∀ κ (j : Fin (k κ)) (z : Fin j.val → Fin (ℓ κ) → Bool) (C : (Fin (ℓ κ) → Bool) → Bool),
      fs κ j.val (pmfBoolProb (P κ j.val z) C) ≤ 1 - pmfBoolProb (Q κ j.val z) C) :
    ∀ C ∈ PolySizeCircuits (boolCircuitCostModel ℓ), ∃ ν : ℕ → ℝ, (∀ κ, 0 ≤ ν κ) ∧ IsNegligible ν ∧
      ∀ κ (j : Fin (k κ)) (y_lt : Fin j.val → Fin (ℓ κ) → Bool),
        fs κ j.val (pmfBoolProb (P κ j.val y_lt) (C κ)) - ν κ ≤ 1 - pmfBoolProb (Q κ j.val y_lt) (C κ) :=
  fun C _ => ⟨fun _ => 0, fun _ => le_rfl, fun d => ⟨0, fun κ _ => by positivity⟩, fun κ j z => by
    simpa using h κ j z (C κ)⟩
```
