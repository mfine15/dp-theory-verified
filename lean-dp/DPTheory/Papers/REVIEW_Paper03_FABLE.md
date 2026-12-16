# Hostile audit: `Paper03_CompFDP.lean` vs. `book_paper.tex`

- **Lean file:** `DPTheory/Papers/Paper03_CompFDP.lean`, 4338 lines, md5 `0261e2cc2df1b51261d2b8a3b648bc60` (same before and after the audit)
- **Paper:** `papers/02-computational-fdp-composition/book_paper.tex`
- **Reviewer:** Fable, 2026-12-16. No `.lean` file in the project was modified.

## Verdict: MAJOR REVISION

The trust base is clean, and the information-theoretic part (canonical pair, bathtub, layer cake, threshold extraction, pullback, hybrid) is real, non-vacuous mathematics that matches the paper. The two theorems that carry the *computational* claims do not say what their docstrings say:

1. **`unbounded_M2_breaks_comp_k2` contains no cryptography.** It has no IND-CPA hypothesis and no conclusion that `M₁` is private, although its docstring claims both. Publishing the secret in plaintext satisfies every hypothesis (machine-checked below).
2. **`poly_round_comp_fdp_composition` assumes the complexity half of the reduction.** There is no notion of circuit size or PPT. The "flat size `O(M·S')`" step is the hypothesis `hflat_closure`. The theorem also applies to computationally unbounded observers (machine-checked below).

Both are fixable without touching the hard proofs. Compiled replacements are in Appendices A and B.

## 1. Kernel and trust base: PASS

| Check | Result |
|---|---|
| `lake env lean` on the file | Compiles, no errors, about 45 s |
| `sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, `implemented_by`, `extern`, `partial`, `opaque` | No uses. The only hits are the word "axiom" in the audit block (`axiomInfo`, `collectAxioms`, `#print axioms`) and the word "unsafe" in its error text |
| 29 `#print axioms` lines | All within `{propext, Classical.choice, Quot.sound}` |
| Gate coverage | 315 constants checked. I extracted all 137 named source declarations, private ones included, and none is missing from the gate's map |
| Does the gate fail when it should? | Yes for a private `sorry`, a private `axiom` and `native_decide` |
| Gate blind spots | It **passes** `partial`, `opaque` and `@[implemented_by]` declarations (P2-1). None occurs in this file |

**Limit of this audit:** I read all statements and definitions. For the long interior proofs (for example `bathtub_fdp` and `horizontal_shift_expected_gap`) I relied on the kernel rather than checking each tactic line.

## 2. Headline theorems against the paper

| Lean theorem | Line | Paper | Assessment |
|---|---|---|---|
| `binary_observer_tradeoff_iff` | 494 | Prop 2(1) | **Faithful.** Stated as `∀ D ∈ O` instead of through the infimum `T_O`. `bind_eq_pushMeasure` (437) justifies the Bernoulli pushforward |
| `tradeoffFn_canonicalPair` | 1031 | Eq. (2) | **Faithful**, including the atom at 0 |
| `bathtub_lp_optimal` | 2005 | Remark 1 | **Faithful.** Feasibility is separate, in `bathtub_fdp` (1669) |
| `uniform_mc_threshold_extraction` | 2940 | Prop 4 | **Faithful**, slightly stronger: any `M` above the bound |
| `backward_canonical_pullback` | 3440 | Lemma 3 | **Faithful and fully adaptive**, with one shared alphabet (P2-2) |
| `exact_k_round_hybrid_dichotomy` | 3688 | Thm 1, steps 1-3 | **Faithful** as a quantitative statement. `hB_score` only defines a sampler, and one always exists |
| `bounded_class_k_round_tensor_composition` | 3805 | none | Sound, but **conditional** on `hflat_closure` (3818) |
| `poly_round_comp_fdp_composition` | 3879 | Theorem 1 | **Not faithful as labelled.** See P0-2 |
| `unbounded_M2_breaks_comp_k2` | 4178 | Prop 1 | **Not faithful. Docstring is false.** See P0-1 |

**Suspicions I checked and cleared**

- *Adaptivity:* kernels have type `(Fin r → Y) → PMF Y`, so full history dependence is present. `adaptiveTranscriptPMF_toMeasure_eq_adaptivePi` (3140) ties them to the library's `adaptivePi`.
- *Unreachable histories:* `hround_priv` (3905) quantifies over all prefixes, as the paper requires.
- *Unbounded `M₁`:* suffix scores never call round 0, so the paper's asymmetry survives.
- *Fixing one pair `(P κ, Q κ)`* instead of a relation is harmless. The result applies to each sequence of neighbours, as in the paper.
- *Order of quantifiers for `ν`:* one `ν` per family `C`, uniform over rounds and histories. This matches.
- *`HasPolyLogInvModulus`* is equivalent to Definition 2 for continuous `f`.
- *Deterministic round tests only:* this weakens the hypothesis, so it strengthens the theorem.
- *Contradictory hypotheses:* none found. Theorem 1 can be instantiated (section P0-2).

## 3. P0: must fix

### P0-1. Proposition 1 is formalized without encryption (lines 4168-4197)

**Docstring claims (4168-4177):** a scheme `(KeyGen, Enc, Dec)`; indistinguishable ciphertexts "against a class `O₁`"; and conclusion 1, "Round 1 (`M₁`) is computationally `id`-private against `O₁`".

**What the statement has (4178-4197):** an arbitrary `M₁ : Bool → PMF (PK × CT)`, an arbitrary `decrypt`, and `hcorrect`. `KeyGen`, `Enc`, `Dec`, a secret key, `O₁`, a security parameter and indistinguishability never appear. The conclusion covers only `M₂` and the break.

**Counterexample (compiles, standard axioms only).** Take `PK = Unit`, `CT = Bool`, `M₁ w = PMF.pure ((), w)` and `decrypt = Prod.snd`. Every hypothesis holds. I also proved `tradeoffFn (M₁ false).toMeasure (M₁ true).toMeasure 0 = 0`, so this `M₁` has no privacy at all.

**Why it matters.** The theorem says only that if `M₁` determines `w`, then `(M₁, decrypt M₁)` determines `w`. That is post-processing. A composition failure needs round 1 to be computationally private, which is exactly the missing part. The theorem gives no support for the paper's claim that PPT suffix mechanisms are necessary.

**Fix.** Use Appendix A, which compiles. It adds a `PKE` structure, fresh `KeyGen`, brute-force `M₂` built from `∃ sk`, and an asymptotic IND-CPA hypothesis. It proves that `M₁` is `id`-private against `O₁`, and that **no** negligible `ν` satisfies the `id ⊗ id` bound for the composition. The existing theorem becomes a lemma; rename it, for example `decryptable_transcript_reveals_input`. Keep its conclusion that `M₂` is unconditionally `id`-private.

### P0-2. Theorem 1 assumes its complexity content (lines 3867-3912)

**What is missing.** `O_poly` (3886) and `C_poly` (3888) are arbitrary sets. Nothing in the file defines circuit size, PPT, transcript length or samplability. Paper hypotheses (1) and (2) do not appear as hypotheses. They are absorbed into `hflat_closure` (3892-3903), which assumes that for every `D`, all selected `M(κ)`-fold threshold circuits of its real suffix lie in `C_poly`.

That is the conclusion of the paper's size argument ("flat size `≤ S'(κ)` with zero nesting", then `O(M·S') = poly(κ)`). Avoiding the `M^k` blowup is one of the paper's two advertised contributions. In Lean, "zero nesting" occurs only in comments and docstrings.

**Evidence (compiles, standard axioms only).** `thm1_admits_unbounded_adversaries` instantiates the theorem with `O_poly = Set.univ` and `C_poly = Set.univ` for arbitrary `Y, k, P, Q, fs` meeting the other hypotheses. `hflat_closure` is discharged by the coin space `(0,1]` and the sampler `ω ≤ score`, with no efficiency argument.

**What this does and does not mean.**
- The theorem is **true and not vacuous**. The hybrid, bathtub, Hoeffding and negligible-function steps are really proved.
- It is a conditional reduction for abstract classes. It is not "full asymptotic `poly(κ)`-round `IND-CDP` composition" (line 64).
- If `M₂` is unbounded, the failure shows up as `hflat_closure` being false, so the role of the PPT hypothesis is hidden from the reader.

**Fix, in order of preference**
1. Define `C_poly` by a size measure and *derive* the closure. Appendix B compiles and does this from three inputs: constants are cheap, an `M`-fold threshold costs `c·(Σ sizes + M + 1)`, and suffix samplers have size at most `S κ = poly(κ)`. Then replace `hflat_closure` by hypotheses on `D` and on each `M_r`, `r ≥ 2`, that yield the sampler bound.
2. Stronger: instantiate the size measure with a concrete non-uniform circuit type, and prove the threshold-cost and suffix-composition bounds.
3. At minimum: rename to `abstract_class_poly_round_composition`, and state in the docstring and at line 64 that flat compilation is **assumed**. This is honest, but it does not formalize Theorem 1.

## 4. P1: should fix

**P1-1. Corollary 1 is missing and not disclosed.** The exact `√k` Gaussian law is a headline result in the paper. The file has no `G_μ`, no Gaussian tensor identity and no Gaussian modulus bound (Prop 3(2)). *Fix:* formalize them, or list them as omitted in the header (lines 17-66).

**P1-2. The `(ε, δ)` modulus result is never connected to Theorem 1.** `tradeoffModulus_epsDeltaSym_exp_neg` (261) is a pointwise bound. No lemma shows that a family with `ε = poly(κ)` satisfies `HasPolyLogInvModulus` (3863). *Fix:* add that lemma and an `(ε, δ)` corollary of Theorem 1.

**P1-3. `IsBernoulliMixtureClosed` (591-597) assumes the conclusion.** The paper's condition is structural: the class contains `O_λ(y) = (B, O_B(y))`. The Lean predicate instead assumes, for the specific `P` and `Q`, the mixture inequality on trade-off curves. Convexity in `observerTradeoff_convex_and_lipschitz` (601) then follows by taking infima. The Lipschitz part is real. *Fix:* define closure by the flagged mixture kernel and prove the curve inequality as a lemma.

**P1-4. The default build never checks this file.** `DPTheory.lean` does not import `DPTheory.Papers.*`, `lakefile.toml` sets no `globs`, and no build output for `Papers/` exists. A regression here would pass `lake build`. *Fix:* add a `DPTheoryPapers` library, or `globs = ["DPTheory.+"]`, to the default targets.

**P1-5. Computational `f`-DP is never defined.** Definition 1 is written out inline in both hypothesis and conclusion of Theorem 1. That makes the gap in P0-2 hard to see. *Fix:* add `def CompFDP (O) (P Q) (f)` and state Theorem 1, Corollary 1 and Proposition 1 with it.

**P1-6. Other omissions are not disclosed.** Prop 2(3) (the jump at `α = 0`), Theorem 2 (`π`-scheduled composition) and `p`-masking are absent. *Fix:* add a "Not formalized" list to the header.

## 5. P2: polish

- **P2-1. Gate (4319-4338):** also reject `.opaqueInfo`, `ci.isPartial`, `implemented_by` and `extern`. `isUnsafe` does not catch them.
- **P2-2. One alphabet per `κ` (3880):** the paper allows `𝒴_{j,κ}` to vary by round. Padding handles this, but the docstring should say so. Proposition 1 uses mixed types `(PK × CT) × Bool`, so it does not sit in Theorem 1's framework.
- **P2-3. `canonicalP` (862)** is described as `Unif([0,1])` but defined through a Stieltjes function. Add `canonicalP = volume.restrict (Icc 0 1)`; I checked that it is provable.
- **P2-4. `tensorTradeoff` (1334) lacks sanity lemmas.** Add `id ⊗ ⋯ ⊗ id = id`, which is a one-line use of `tradeoffFn_self`, and `T(P_f, Q_f)` for `k = 1`. Only `IsValidTradeoff` is proved (1343), not continuity, so a tensor product cannot be fed back into the composition theorems.
- **P2-5. `bathtub_lp_optimal` (2005):** combine with `bathtub_fdp` into one `IsGreatest` statement.
- **P2-6. Line 29** says the result is "linked to `DPTheory.approxDP_iff_sym_fdp`". That name is never used in the code. Prove the link or delete the claim.
- **P2-7. Line 3564** cites "Eq. (8)" for the suffix score. That display is unnumbered in the paper; Eq. (8) is the scalar goal.
- **P2-8. Lines 3930-3933** contain leftover drafting notes ("pick `q_deg` cleanly!", "Wait: ...").

## 6. Acceptance criteria for the next round

1. Proposition 1 has an indistinguishability hypothesis, proves that `M₁` is private, and refutes the composed bound. The plaintext instance must no longer satisfy the hypotheses for any class containing the one-wire test.
2. Theorem 1 either derives flat closure from size bounds or is renamed and labelled conditional.
3. The header lists everything that is not formalized.
4. The file is part of a default build target.

## Appendices: compiled code

Each snippet was compiled by appending it, inside `namespace DPTheory.Paper03.Adv` with `open DPTheory.Paper03`, after `end DPTheory` in a scratch copy of the file. All depend only on `propext`, `Classical.choice` and `Quot.sound`.

### Appendix A. Replacement for Proposition 1 (P0-1)

```lean
/-! B. faithful Prop 1 -/
structure PKE (PK SK CT : Type) where
  keyGen : PMF (PK × SK)
  enc : PK → Bool → PMF CT
  dec : SK → CT → Bool
  correct : ∀ pk sk, keyGen (pk, sk) ≠ 0 → ∀ w c, enc pk w c ≠ 0 → dec sk c = w

variable {PK SK CT : Type}
noncomputable def PKE.M₁ (E : PKE PK SK CT) (w : Bool) : PMF (PK × CT) :=
  E.keyGen.bind fun p => (E.enc p.1 w).map fun c => (p.1, c)
open Classical in
noncomputable def PKE.brute (E : PKE PK SK CT) (y : PK × CT) : Bool :=
  if h : ∃ sk, E.keyGen (y.1, sk) ≠ 0 then E.dec h.choose y.2 else false

theorem PKE.brute_correct (E : PKE PK SK CT) (w : Bool) (y : PK × CT) (hy : E.M₁ w y ≠ 0) :
    E.brute y = w := by
  have hy' : y ∈ (E.M₁ w).support := hy
  simp only [PKE.M₁, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hy'
  obtain ⟨⟨pk, sk⟩, hk, c, hc, rfl⟩ := hy'
  have h : ∃ sk, E.keyGen (pk, sk) ≠ 0 := ⟨sk, hk⟩
  unfold PKE.brute
  rw [dif_pos h]
  exact E.correct pk _ h.choose_spec w c hc

noncomputable def PKE.M₁₂ (E : PKE PK SK CT) (w : Bool) : PMF ((PK × CT) × Bool) :=
  (E.M₁ w).bind fun y₁ => (PMF.pure (E.brute y₁)).map fun y₂ => (y₁, y₂)

def wire2 (A : Type*) [MeasurableSpace A] : BinaryObserver (A × Bool) :=
  ⟨fun p => boolToReal p.2, measurable_boolToReal.comp measurable_snd, fun p => boolToReal_mem_Icc p.2⟩

theorem faithful_prop1
    (PK SK CT : ℕ → Type) [∀ κ, Countable (PK κ)] [∀ κ, Countable (CT κ)]
    [∀ κ, MeasurableSpace (PK κ)] [∀ κ, DiscreteMeasurableSpace (PK κ)]
    [∀ κ, MeasurableSpace (CT κ)] [∀ κ, DiscreteMeasurableSpace (CT κ)]
    (E : ∀ κ, PKE (PK κ) (SK κ) (CT κ))
    (O₁ : Set (∀ κ, BinaryObserver (PK κ × CT κ)))
    (hcpa : ∀ D ∈ O₁, ∃ ν : ℕ → ℝ, (∀ κ, 0 ≤ ν κ) ∧ IsNegligible ν ∧ ∀ κ,
      |(D κ).prob ((E κ).M₁ false).toMeasure - (D κ).prob ((E κ).M₁ true).toMeasure| ≤ ν κ) :
    (∀ D ∈ O₁, ∃ ν : ℕ → ℝ, (∀ κ, 0 ≤ ν κ) ∧ IsNegligible ν ∧ ∀ κ, ∀ α ∈ Icc (0:ℝ) 1,
      max 0 (idTradeoff α - ν κ) ≤ tradeoffFn ((D κ).pushMeasure ((E κ).M₁ false).toMeasure)
        ((D κ).pushMeasure ((E κ).M₁ true).toMeasure) α) ∧
    ¬ ∃ ν : ℕ → ℝ, IsNegligible ν ∧ ∀ κ, ∀ α ∈ Icc (0:ℝ) 1,
      max 0 (tensorTradeoff 2 (fun _ => idTradeoff) (fun _ => isContinuousTradeoff_id) α - ν κ) ≤
        tradeoffFn ((wire2 _).pushMeasure ((E κ).M₁₂ false).toMeasure)
          ((wire2 _).pushMeasure ((E κ).M₁₂ true).toMeasure) α := by
  constructor
  · intro D hD
    obtain ⟨ν, h0, hn, hb⟩ := hcpa D hD
    refine ⟨ν, h0, hn, fun κ α hα => ?_⟩
    have := abs_le.mp (hb κ)
    exact tradeoffFn_bernMeasure_ge isContinuousTradeoff_id.1 (h0 κ)
      ((D κ).prob_mem_Icc _) ((D κ).prob_mem_Icc _)
      (by simp only [idTradeoff]; linarith) (by simp only [idTradeoff]; linarith) α hα
  · rintro ⟨ν, hn, hb⟩
    obtain ⟨K, hK⟩ := hn 1
    have h1 := hK (K + 1) (by omega)
    have h2 := hb (K + 1) 0 ⟨le_rfl, zero_le_one⟩
    have hbr := (unbounded_M2_breaks_comp_k2 (E (K+1)).M₁ (E (K+1)).brute
      (fun w y h => (E (K+1)).brute_correct w y h)).2.2.2
    have hT : tensorTradeoff 2 (fun _ => idTradeoff) (fun _ => isContinuousTradeoff_id) 0 = 1 := by
      have := tradeoffFn_self (Measure.pi fun _ : Fin 2 => canonicalP) (t := 0) ⟨le_rfl, zero_le_one⟩
      simpa [tensorTradeoff, canonicalP] using this
    have h3 : (1:ℝ) - ν (K+1) ≤ 0 := by
      rw [hT] at h2
      exact ((le_max_right _ _).trans h2).trans_eq hbr
    have h4 : 1 / ((((K + 1 : ℕ) : ℝ)) + 1) ^ 1 < 1 := by
      rw [pow_one, div_lt_one (by positivity)]
      push_cast; linarith [(Nat.cast_nonneg K : (0:ℝ) ≤ K)]
    linarith
```

### Appendix B. Flat closure derived from a size measure (P0-2)

```lean
/-- Derives conjunct 3 of `hflat_closure` from a size measure + poly-size suffix samplers. -/
theorem closure_of_size {Y : ℕ → Type} {k : ℕ → ℕ} {Ω : ∀ κ, Fin (k κ) → Type}
    (B : ∀ κ (j : Fin (k κ)), (Fin j.val → Y κ) → Y κ → Ω κ j → Bool)
    (size : ∀ κ, (Y κ → Bool) → ℝ) {c : ℝ} (hc : 0 < c)
    (hconst : ∀ κ, size κ (fun _ => false) ≤ c)
    (hthr : ∀ κ (M : ℕ) (b : Fin M → Y κ → Bool) (τ : ℕ),
      size κ (fun y => decide (τ ≤ (Finset.univ.filter fun m => b m y = true).card)) ≤
        c * ((∑ m, size κ (b m)) + M + 1))
    {S : ℕ → ℝ} (hS0 : ∀ κ, 0 ≤ S κ) (hS : IsPolyBounded S)
    (hBS : ∀ κ j y_lt ω, size κ (fun y => B κ j y_lt y ω) ≤ S κ)
    (M : ℕ → ℕ) (hM : IsPolyBounded (fun κ => (M κ : ℝ)))
    (sel : ∀ κ, Option (Σ (j : Fin (k κ)), (Fin j.val → Y κ) × (Fin (M κ) → Ω κ j) × ℕ)) :
    (fun κ y => match sel κ with
      | none => false
      | some ⟨j, y_lt, ρ, τ⟩ => thresholdCircuit (B κ j y_lt) (M κ) ρ τ y) ∈
      {C : ∀ κ, Y κ → Bool | IsPolyBounded (fun κ => size κ (C κ))} := by
  obtain ⟨C₁, d₁, h₁, hM⟩ := hM
  obtain ⟨C₂, d₂, h₂, hS⟩ := hS
  refine ⟨c * (C₁ * C₂ + C₁ + 1), d₁ + d₂, by positivity, fun κ => ?_⟩
  have hx : (1:ℝ) ≤ (κ:ℝ) + 1 := by linarith [(Nat.cast_nonneg κ : (0:ℝ) ≤ κ)]
  have p1 : (1:ℝ) ≤ ((κ:ℝ)+1)^d₁ := one_le_pow₀ hx
  have p2 : (1:ℝ) ≤ ((κ:ℝ)+1)^d₂ := one_le_pow₀ hx
  have hMκ : (0:ℝ) ≤ M κ := Nat.cast_nonneg _
  have key : (M κ : ℝ) * S κ + M κ + 1 ≤ (C₁ * C₂ + C₁ + 1) * ((κ:ℝ)+1)^(d₁+d₂) := by
    rw [pow_add]
    have a1 := mul_le_mul (hM κ) (hS κ) (hS0 κ) (by positivity)
    have a2 : (M κ:ℝ) ≤ C₁ * (((κ:ℝ)+1)^d₁ * ((κ:ℝ)+1)^d₂) :=
      (hM κ).trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) p2) h₁.le)
    have a3 : (1:ℝ) ≤ ((κ:ℝ)+1)^d₁ * ((κ:ℝ)+1)^d₂ := one_le_mul_of_one_le_of_one_le p1 p2
    linarith
  have keyc := mul_le_mul_of_nonneg_left key hc.le
  dsimp only
  rcases sel κ with _ | ⟨j, y_lt, ρ, τ⟩
  · refine (hconst κ).trans (le_trans ?_ ((mul_assoc c _ _).symm ▸ keyc))
    exact le_mul_of_one_le_right hc.le (by linarith [mul_nonneg hMκ (hS0 κ)])
  · have h := hthr κ (M κ) (fun m y => B κ j y_lt y (ρ m)) τ
    have hsum : ∑ m, size κ (fun y => B κ j y_lt y (ρ m)) ≤ (M κ : ℝ) * S κ :=
      (Finset.sum_le_sum fun m _ => hBS κ j y_lt (ρ m)).trans (by simp)
    refine le_trans h (le_trans (mul_le_mul_of_nonneg_left (by linarith) hc.le) ((mul_assoc c _ _).symm ▸ keyc))
```

### Appendix C. Plaintext satisfies the current Proposition 1

```lean
/-- plaintext "encryption": no crypto at all -/
noncomputable def plainM₁ : Bool → PMF (Unit × Bool) := fun w => PMF.pure ((), w)

/-- All hypotheses of Prop 1 hold for the plaintext mechanism. -/
def plaintext_satisfies_prop1 :=
  unbounded_M2_breaks_comp_k2 (PK := Unit) (CT := Bool) plainM₁ (fun p => p.2) (by
    intro w y h
    simp only [plainM₁, PMF.pure_apply, ne_eq, ite_eq_right_iff, Classical.not_imp] at h
    rw [h.1])
#check @plaintext_satisfies_prop1

/-- The plaintext M₁ has no privacy at all: T(M₁ 0, M₁ 1)(0) = 0 against a one-wire test. -/
theorem plaintext_not_private :
    tradeoffFn (plainM₁ false).toMeasure (plainM₁ true).toMeasure 0 = 0 := by
  apply le_antisymm
  · unfold tradeoffFn
    refine csInf_le ⟨0, ?_⟩ ⟨fun p => boolToReal p.2, measurable_boolToReal.comp measurable_snd,
      fun p => boolToReal_mem_Icc _, ?_, ?_⟩
    · rintro r ⟨φ, hm, h01, -, rfl⟩
      rw [integral_pmf_toMeasure]
      have : pmfExpect (plainM₁ true) φ ≤ 1 := by
        rw [← pmf_sum_toReal (plainM₁ true)]
        exact Finset.sum_le_sum fun y _ => mul_le_of_le_one_right ENNReal.toReal_nonneg (h01 y).2
      linarith
    · rw [integral_pmf_toMeasure]; simp [pmfExpect, plainM₁, PMF.pure_apply, boolToReal, Fintype.sum_prod_type]
    · rw [integral_pmf_toMeasure]; simp [pmfExpect, plainM₁, PMF.pure_apply, boolToReal, Fintype.sum_prod_type]
  · exact tradeoffFn_nonneg _ _ le_rfl
```

### Appendix D. The current Theorem 1 applies to unbounded observers

```lean
/-! A. the closure hypothesis of Thm 1 contains no efficiency constraint -/
theorem score_unif {Y : Type} (s : Y → ℝ) (hs : ∀ y, s y ∈ Icc (0:ℝ) 1) (y : Y) :
    scoreOfCircuit (fun y (ω : ℝ) => decide (ω ≤ s y)) (volume.restrict (Ioc (0:ℝ) 1)) y = s y := by
  unfold scoreOfCircuit
  have h : (fun ω : ℝ => boolToReal (decide (ω ≤ s y))) = (Iic (s y)).indicator (fun _ => (1:ℝ)) := by
    funext ω; by_cases h : ω ≤ s y <;> simp [boolToReal, h, Set.indicator_apply]
  rw [h, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    show Iic (s y) ∩ Ioc (0:ℝ) 1 = Ioc 0 (s y) by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans (hs y).2⟩⟩]
  simp [(hs y).1]

def thm1_admits_unbounded_adversaries
    (Y : ℕ → Type) [∀ κ, Fintype (Y κ)] [∀ κ, Nonempty (Y κ)]
    [∀ κ, MeasurableSpace (Y κ)] [∀ κ, DiscreteMeasurableSpace (Y κ)]
    (k : ℕ → ℕ) (hk : IsPolyBounded (fun κ => (k κ : ℝ)))
    (P Q : ∀ κ (r : ℕ), (Fin r → Y κ) → PMF (Y κ))
    (fs : ℕ → ℕ → ℝ → ℝ) (hfs : ∀ κ j, IsContinuousTradeoff (fs κ j))
    (hmod : HasPolyLogInvModulus k fs)
    (hround : ∀ C : ∀ κ, Y κ → Bool, ∃ ν : ℕ → ℝ, (∀ κ, 0 ≤ ν κ) ∧ IsNegligible ν ∧
      ∀ κ (j : Fin (k κ)) (y_lt : Fin j.val → Y κ),
        fs κ j.val (pmfBoolProb (P κ j.val y_lt) (C κ)) - ν κ ≤
          1 - pmfBoolProb (Q κ j.val y_lt) (C κ)) :=
  poly_round_comp_fdp_composition Y k hk P Q fs hfs hmod Set.univ (fun _ _ => trivial) Set.univ
    (fun D _ => ⟨fun _ _ => ℝ, fun _ _ => inferInstance,
      fun _ _ => volume.restrict (Ioc (0:ℝ) 1), fun _ _ => ⟨by simp⟩,
      fun κ j y_lt y ω => decide (ω ≤ realSuffixScore (Q κ) (k κ) j.isLt (D κ).acceptProb y_lt y),
      fun κ j y_lt y => measurable_to_bool (by
        have : (fun ω : ℝ => decide (ω ≤ realSuffixScore (Q κ) (k κ) j.isLt (D κ).acceptProb y_lt y)) ⁻¹' {true}
          = Iic (realSuffixScore (Q κ) (k κ) j.isLt (D κ).acceptProb y_lt y) := by ext; simp
        rw [this]; exact measurableSet_Iic),
      fun κ j y_lt y => score_unif _ (fun y => realSuffixScore_mem_Icc _ _ _ (D κ).acceptProb_mem_Icc _ y) y,
      fun _ _ _ => trivial⟩)
    (fun C _ => hround C)
```
