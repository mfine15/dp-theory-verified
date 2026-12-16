# Hostile audit: `Paper05_ProperPureDP.lean` against `sources/prob05_book.tex`

Lean 4.37.0, Mathlib v4.37.0. File audited: SHA-256 `99ff3aca…4ed2426`, 3116 lines. I modified no `.lean` file, and this one has the same hash before and after; all experiments ran in a scratch copy.

## Verdict: **MINOR REVISION**

- **Every theorem in the file is true as stated and kernel-checked.** I found no vacuous, circular or false theorem, and no definition that has been weakened to make a result easy. **There are no P0 items.**
- **The requested checks on the definitions pass.** The dichotomy really covers infinite and uncountable domains, and the improper upper bound for `POINT (Fin N)` is a genuine constructive learner whose sample size does not depend on `N`.
- **The file claims more than it proves, in four places (P1).**
  1. The paper's contrast on a single infinite class is half missing. `POINT ℕ` is shown to have no proper learner, but nothing shows that it has an improper one.
  2. "Theorem 3.2" is proved with a factor 2 loss on the main term, and its `|C|` half is missing. Neither is disclosed.
  3. The countable-hypothesis theorem carries a side condition that the paper does not have and that is not needed.
  4. Theorem numbers are wrong from 3.4 on, and the header does not say what is left out.
- **I compiled fixes for items 1, 2 (the factor 2) and 3.** They use only the three allowed axioms. The code is in §5 and the appendix.

| Severity | Count |
|---|---|
| P0 | 0 |
| P1 | 5 |
| P2 | 8 |

---

## 1. Kernel and trust base: PASS

| Check | Result |
|---|---|
| `lake env lean DPTheory/Papers/Paper05_ProperPureDP.lean` | exit 0 in 54 s, no errors or warnings |
| Grep for `sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, `implemented_by`, `extern`, `partial`, `opaque` | No use in code. The only hits are `#print axioms`, the gate itself and doc text. Also no `set_option`, `macro`, `elab`, `notation` or local instances |
| In-file gate (lines 3097-3116) | PASSED, 204 declarations |
| My own sweep of the compiled module | 204 constants, 166 of them theorems; 0 disallowed axioms, 0 axioms, 0 opaques; all 87 source-level declarations are present |
| `leanchecker` replay of the compiled copy | exit 0 |
| `DPTheory/Audit.lean` (the library this file builds on) | PASSED, 301 declarations |

**Does the gate cover everything?** For this file, yes. I tested it with planted faults:

| Planted fault | Gate |
|---|---|
| `private theorem` proved by `sorry` | caught |
| custom `axiom` | caught |
| `native_decide` | caught |
| `opaque`, `partial def`, `@[implemented_by]` | **not caught** |
| an axiom declared *after* the gate | **not caught** |

The last two are not exploited here: the grep is clean and nothing follows the gate. See P2-2.

`#print axioms` lists 23 of the 25 `theorem`s. `expMechHypPMF_pureDP` and `expMechHypPMF_bad_prob_le` are not listed, but the gate covers them.

---

## 2. Definitions: PASS, with notes

| Definition | Finding |
|---|---|
| `FinDist` (58) | Finitely supported distribution. Matches the paper's `D ∈ Δ(X)` ("for a finitely supported distribution"). |
| `trueErr`, `errorBall` (112, 183) | Exactly `err_{D,c}(h)` and `B_α(c,D;H)`, with the non-strict `≤ α`. |
| σ-algebra on `↥H` | The trace of the product σ-algebra on `X → Bool`, which is the one the paper specifies. |
| `sampleMeasure` (195) | The correct law of `(D,c)^n`, and proved to be a probability measure. |
| `IsPureDPPACLearner` (250) | Probability outputs, pure DP over **all** neighbouring datasets (including ones no concept can label), and accuracy for every `c ∈ C` and every `D`. All three clauses have content. |
| `IsProperPureDPPACLearner` (259) | Outputs in `↥C`, so "proper" is enforced by the type. |
| `IsFracCover` (266) | A feasible pair `(μ, δ)` for the paper's `Cov`. The infimum itself is never defined, but each bound holds for every feasible pair, so the paper's bound on the infimum follows. |
| `POINT` (2570) | `{1_a : a ∈ X}` for any type `X`. `POINT ℕ` is proved infinite. |

**Vacuity checks I compiled**
- Proper learners exist: `POINT (Fin 5)` at `ε = 1, α = 1/8, β = 1/4` has one. The lower bounds are therefore not about an empty set of learners.
- `infinite_class_dichotomy` instantiates at `X = ℝ` with the discrete σ-algebra, so there is no hidden finite or countable restriction on the domain.
- `C.Nonempty` in the dichotomy is **necessary**. The empty class is finite and has no proper learner, so the paper's "iff `|C| < ∞`" needs this small correction. The docstring states it.

**One subtle point: the accuracy clause is an integral of a function that need not be measurable.** `IsPureDPPACLearner` does not require `S ↦ A S E` to be measurable, so `∫⁻` is a lower integral in general. This is harmless. When `X` has measurable singletons, I proved that the clause equals the exact finite sum for **every** `A` (`lint_exact`, appendix). The lower bounds hold for every σ-algebra, including the discrete one. See P2-3.

---

## 3. Headline theorems against the paper

| Lean theorem | Paper | Verdict |
|---|---|---|
| `parseval_dual_vc_bound` (556) | Lemma 3.3 | **Faithful.** Same constant `(1-2α)^{-2}`, any `C` and `H`, finite or infinite. |
| `sharp_dual_vc_bound_lt_quarter` (639) | Thm A.1, case `α < 1/4` | **Faithful for that case.** The case `α ≥ 1/4`, with `κ = 3/(4(1-2α)²)`, is missing. |
| `dual_vc_packing_bound` (824) | Thm 3.2, first inequality | **Weaker.** `2·ln(1/δ) + 4 ln 2 + 1` where the paper has `ln(1/δ) + 2 + 2 ln 2`. See P1-2. |
| `primal_vc_bound` (1185) | Eq. (1) | **Faithful**, and more general: any `H`, not only `H = C`. `ln 2 - binEntNat α = (1-H₂(α)) ln 2`. |
| `universal_double_log_floor_pureDP` (1764) | Thm **3.4**(1) via Prop 2.1(2) | **Faithful in leading order.** The coefficient on `ln ln|C|` is 1. The additive constant is worse by `ln 2` asymptotically. See P1-5. |
| `infinite_class_dichotomy` (2545) | Thm **3.4**(2) | **Faithful.** Any discrete domain, countable or not, and all `ε > 0`, `α ∈ (0,1/2)`, `β ∈ (0,1)`. |
| `countable_hypothesis_impossible` (1883) | Prop **3.5** | **Correct, with an extra hypothesis** the paper does not have. See P1-3. |
| `proper_vs_improper_separation` (3029) | §1 and Table 1, `POINT_N` row | **Genuine.** The order is `∃ n₀, ∀ M, ∃ N`, so `n₀` is fixed before `N`. The rate is not in this statement. See P2-5. |
| `point_nat_not_properly_learnable` (3058) | Table 1, `POINT_ℕ` row, proper half | **Faithful but only half the row.** See P1-1. |

**Is the improper upper bound genuine?** Yes. In `point_improper_pureDP_upper_bound` (2701):
- `m` and `n₀` are chosen from `(α, β, ε)` at lines 2708-2716, before `N` is introduced at 2719.
- The learner picks a uniform hash `g : Fin N → Fin m` and runs the exponential mechanism over the `m` buckets.
- Privacy is a real mixture argument, and accuracy is a real Markov, Chebyshev and utility-tail argument.
- The hypothesis space is all of `Fin N → Bool`.

---

## 4. Findings

### P0
None.

### P1: fix before calling this a formalization of the paper's §3

**P1-1. `POINT ℕ` is never shown to be improperly learnable.** Lines 39-43, 2563, 3056-3065.
The paper's abstract, Theorem 3.4(2) and Table 1 all contrast the dichotomy with improper learning of `POINT_ℕ` over `{0,1}^ℕ`. The Lean upper bound covers only `POINT (Fin N)`. It does not transfer, because the proof averages over the finite set of maps `Fin N → Fin m`. Yet the header lists `POINT_ℕ` as part of the "Proper-vs-Improper Separation Witness". As written, a reader cannot conclude from the file that any infinite class separates proper from improper.
**Fix (compiled, appendix):** `point_improper_any` gives one `n₀(α,β,ε)` that works for every discrete domain `X`, using `Measure.infinitePi` for the random hash. `point_nat_separation` then states both halves for `POINT ℕ`. `point_improper_any` also implies the current `Fin N` theorem.

**P1-2. "Theorem 3.2" is proved with a factor 2 loss, and its second half is missing.** Lines 819-830, and 28-31 in the header.
- Paper: `ln|X_eff| ≤ d*·(k' + 2 + 2 ln 2)`. Lean: `ln|F| ≤ d*·(2k' + 4 ln 2 + 1)`. The Lean bound is weaker for every `k' ≥ 0`.
- Turned around, this gives `ln Cov ≥ ln|X_eff|/(2d*) - O(1)`, half the paper's lower bound. The docstring gives the Lean formula but presents it as Theorem 3.2 with no mention of the loss.
- The paper's second inequality, `ln Cov ≥ ln|C|/(d·d*) - (3 + 2 ln 2)`, has no Lean counterpart. Its argument is buried inside `universal_double_log_floor_cover`.

**Fix (compiled, §5.1):** a small change to the end of the existing proof gives `d*·(k' + ln(2k' + 4 ln 2 + 2) + ln 2 + 1)`, which restores coefficient 1 on `k'`. Removing the remaining `ln k'` term needs Haussler's packing lemma. Then state the `|C|` inequality as its own theorem and disclose the remaining gap.

**P1-3. `countable_hypothesis_impossible` has an unnecessary hypothesis and a misleading docstring.** Lines 1881-1885.
It assumes `[MeasurableSingletonClass ↥H]`, "e.g., whenever `X` is countable". The paper has no such condition, and the text suggests that uncountable `X` might be excluded. In fact the condition holds for **every** countable `H`: each singleton is a countable intersection of coordinate events.
**Fix (compiled, §5.2):** add `msc_of_countable` and drop the instance argument.

**P1-4. Wrong theorem numbers.** Lines 33-34, 1375, 1518, 1759, 1794, 1880, 2403, 2542.
The paper uses one counter per section: 3.1 column separation, 3.2 dual-VC, 3.3 Parseval, **3.4** double-log floor, **3.5** countable hypotheses. The Lean file calls the last two "Theorem 3.3" and "Proposition 3.4". "3.3" therefore names two different results, and "3.4" names the wrong one.
**Fix:** `Theorem 3.3` → `Theorem 3.4` and `Proposition 3.4` → `Proposition 3.5` on those lines. Keep `Lemma 3.3` at lines 23 and 552.

**P1-5. The header does not say what is missing or weaker.** Lines 15-43.
"Formalizes the main structural theorems" needs a scope note. Not formalized:
- `Cov`, `PRDim` and `DRDim` as definitions; Prop 2.1(1), (3), (4) and the upper bound in (2).
- Thm 3.4(3), leading-order **sharpness**. The file proves the floor has constant 1, not that 1 is optimal.
- Thm 3.6 (derandomization) and Thm 3.7 (phase transition).
- All of Section 4, which is the paper's second headline theme.
- Thm A.1 for `α ≥ 1/4`, Cor A.2(1) for `|C|`, Cor A.2(2), and Appendices B to E.

Constants that differ from the paper:
- Domain floor (1380): Lean subtracts `ln(L_X + 2 ln 2 + 1/2) + ln 2`; the paper subtracts `ln(L_X + 2 + 2 ln 2)`. Lean is always weaker, by up to `ln 2`.
- `|C|` floor (1524, 1764): `C_α` is larger than the paper's `C̃_α` by exactly `ln 2`. This is partly offset by `ln 2 + 1/2` in place of `2.2`. Lean is weaker once `ln ln|C| > 1.24`, which includes every case where either bound is positive at the `α` values I checked (0.01, 0.1, 0.25, 0.4).

**Fix:** add a "Scope and deviations" block with these two lists.

### P2: improvements

**P2-1. `lake build` never checks this file.** `DPTheory.lean` does not import it, `lakefile.toml` sets no `globs`, and there is no `.olean` for it. A change to `DPTheory` could break it unnoticed.
Fix: add a second library, for example `[[lean_lib]] name = "DPTheoryPapers"` with `globs = ["DPTheory.Papers.+"]`, and add it to `defaultTargets`. I did not test this configuration.

**P2-2. Harden the gate.** Lines 3102-3108. Reject `.opaqueInfo` as well. Keep the gate as the last command, or run it from a separate file that imports this one, so later declarations cannot escape.

**P2-3. State the accuracy clause's meaning.** Lines 225-234. Replace or supplement `lintegral_sampleMeasure` with the version that needs `[MeasurableSingletonClass X]` but no `Measurable F` (`lint_exact`, appendix). Note in the docstring of `IsPureDPPACLearner` that the integral is a lower integral otherwise.

**P2-4. `finite_admits_proper_pureDP` hides an exponentially worse sample size.** Lines 2405-2422. The statement is only `∃ n`. The proof uses `n ≈ 2|C|/(βγ²)`, linear in `|C|`, because of Chebyshev plus a union bound. The paper claims `O((ln|C| + ln(1/β))/(αε))`. The dichotomy is unaffected, but the file does not give the paper's rate or the `O(log N)` proper upper bound for `POINT_N`.
Fix (proof sketch, not compiled): since `c ∈ C` has zero empirical error, the partition function is at least 1. So `Pr[output h] ≤ exp(-ε·count/2)`. Averaging over the sample gives `(1 - p(1 - e^{-ε/2}))^n ≤ exp(-nα(1 - e^{-ε/2}))` for any `h` with error `p > α`. Hence `n = ⌈ln(|C|/β) / (α(1 - e^{-ε/2}))⌉` is enough. This is shorter than the current argument and can be put in the statement.

**P2-5. "Exponential" is not in the separation statement.** Lines 3024-3035. The docstring says "Arbitrarily Large Exponential Sample-Complexity Gap"; the theorem proves an arbitrarily large gap. The rate is in `point_proper_pureDP_lower_bound`.
Fix: drop "Exponential", or state `∀ N ≥ 1, … → ln N - ln(1/(1-β)) ≤ n·ε` in the theorem.

**P2-6. Accuracy covers finitely supported `D` only.** This matches the paper and makes the lower bounds stronger. For the upper bound in the dichotomy on an infinite `X`, it is less than standard PAC learning. Say so in the docstring at line 248.

**P2-7. Expose the cover-level finiteness result.** Lines 1797-1878. "Any proper cover with `δ > 0` forces `C` finite" is proved inside the DP theorem. Extract it as `IsFracCover.finite`. The `|C|` floor, now only for `Finset`, would then extend to any `Set` with a proper cover.

**P2-8. Small items.**
- The sharp constant for `α < 1/4` is applied only to the domain floor (1460), not to `|C|`.
- `[Nonempty X]` can be dropped from the dichotomy: for empty `X` both sides hold.
- Add the two missing `#print axioms` lines.
- `walshChar` (319) uses the opposite sign convention from the paper, which writes `z_i = 1 - 2c_i(x)`. This is harmless because both factors flip; add a note.

---

## 5. Compiled fixes

All of these compiled against an unmodified copy of the file and use only `propext`, `Classical.choice` and `Quot.sound`.

### 5.1 Coefficient 1 in the packing bound (P1-2)

In `dual_vc_packing_bound`, change the conclusion to

```lean
Real.log (F.card : ℝ) ≤ (dstar : ℝ) *
  (Real.log (1 / δ) + Real.log (2 * Real.log (1 / δ) + 4 * Real.log 2 + 2) + Real.log 2 + 1)
```

At the start of the proof add

```lean
have hL0 : 0 ≤ Real.log (2 * Real.log (1 / δ) + 4 * Real.log 2 + 2) := by
  have h1 : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  exact Real.log_nonneg (by linarith)
```

Replace the `nlinarith` at line 1037 with

```lean
refine hlog.trans (mul_le_mul_of_nonneg_left ?_ hd_nn)
linarith
```

Keep `hu_final` (1085) and replace line 1086 with

```lean
have hmono := Real.log_le_log (by positivity : 0 < u + 1)
  (by linarith : u + 1 ≤ 2 * Real.log (1 / δ) + 4 * Real.log 2 + 2)
have hu_sharp : u ≤ Real.log (1 / δ) + Real.log (2 * Real.log (1 / δ) + 4 * Real.log 2 + 2) +
    Real.log 2 + 1 := by linarith
have := mul_le_mul_of_nonneg_left hu_sharp hd_pos.le
```

The floors that use this lemma (1380, 1460, 1524) and `proper_pureDP_implies_finite` would need their arithmetic updated. To avoid that, add this as a new theorem next to the old one, which is how I compiled it.

### 5.2 No side condition for countable `H` (P1-3)

```lean
theorem msc_of_countable {X : Type*} {H : Set (X → Bool)} (hH : H.Countable) :
    MeasurableSingletonClass ↥H := by
  classical
  have : Countable ↥H := hH.to_subtype
  refine ⟨fun h => ?_⟩
  have hex : ∀ h' : ↥H, h' ≠ h → ∃ x, h'.1 x ≠ h.1 x := fun h' hne =>
    Function.ne_iff.mp fun e => hne (Subtype.ext e)
  have heq : ({h} : Set ↥H) =
      ⋂ h' : ↥H, if hne : h' ≠ h then {g : ↥H | g.1 (hex h' hne).choose = h.1 (hex h' hne).choose}
        else Set.univ := by
    ext g
    simp only [Set.mem_singleton_iff, Set.mem_iInter]
    constructor
    · rintro rfl h'
      split_ifs <;> simp
    · intro hg
      by_contra hne
      have := hg g
      rw [dif_pos hne] at this
      exact (hex g hne).choose_spec this
  rw [heq]
  refine MeasurableSet.iInter fun h' => ?_
  split_ifs with hne
  · exact ((measurable_pi_apply _).comp measurable_subtype_coe) (measurableSet_singleton _)
  · exact MeasurableSet.univ
```

Then delete line 1885 and put `have := msc_of_countable hH_cnt` first in the proof. (`dif_pos` and `measurable_subtype_coe` give deprecation warnings on this Mathlib.)

---

## 6. Order of work

1. P1-4 and P1-5: text only.
2. P1-3: one lemma, one deleted line.
3. P1-1: paste the appendix into Section 5 of the file.
4. P1-2: add the sharper packing theorem and the `|C|` inequality.
5. P2-1, so the result stays checked.

With P1-1 to P1-5 done, I would accept this as a formalization of Sections 3.1 and 3.2 of the paper, except Theorem 3.4(3). It should not be described as covering the whole paper.

---

## Appendix: compiled proof that `POINT X` is improperly learnable on any discrete domain (P1-1)

`P05` is my scratch name for a compiled copy of `Paper05_ProperPureDP.lean`. When pasting into the file itself, replace that import with `public import Mathlib.Probability.ProductMeasure`.

```lean
import P05
import Mathlib.Probability.ProductMeasure
open MeasureTheory Set Finset DPTheory DPTheory.Paper05
open scoped ENNReal

namespace Fix

theorem lint_exact {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (D : FinDist X) (c : X → Bool) (n : ℕ) (F : (Fin n → X × Bool) → ℝ≥0∞) :
    ∫⁻ S, F S ∂(sampleMeasure D c n) =
      ∑ f : Fin n → D.supp,
        ENNReal.ofReal (∏ i : Fin n, D.weight (f i).1) * F (fun i => ((f i).1, c (f i).1)) := by
  unfold sampleMeasure
  rw [lintegral_sum_measure, tsum_fintype]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [lintegral_smul_measure, smul_eq_mul, lintegral_dirac]

/-- hash hypothesis on an arbitrary domain -/
def hh {X : Type*} {m : ℕ} (g : X → Fin m) (r : Fin m) : X → Bool := fun x => decide (g x = r)

noncomputable def unif (m : ℕ) [NeZero m] : Measure (Fin m) :=
  (m : ℝ≥0∞)⁻¹ • Measure.count

instance (m : ℕ) [NeZero m] : IsProbabilityMeasure (unif m) := ⟨by
  have hm0 : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  simp [unif, ENNReal.inv_mul_cancel hm0 (ENNReal.natCast_ne_top m)]⟩

noncomputable def μG (X : Type*) (m : ℕ) [NeZero m] : Measure (X → Fin m) :=
  Measure.infinitePi fun _ : X => unif m

instance (X : Type*) (m : ℕ) [NeZero m] : IsProbabilityMeasure (μG X m) := by
  unfold μG; infer_instance

lemma coll {X : Type*} [DecidableEq X] {m : ℕ} [NeZero m] {a x : X} (hxa : x ≠ a) :
    μG X m {g | g x = g a} = (m : ℝ≥0∞)⁻¹ := by
  have hm0 : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hU : {g : X → Fin m | g x = g a} =
      ⋃ r : Fin m, Set.pi (({x, a} : Finset X) : Set X) (fun _ => ({r} : Set (Fin m))) := by
    ext g; simp [eq_comm]
  have hd : Pairwise fun r s : Fin m => Disjoint
      (Set.pi (({x, a} : Finset X) : Set X) (fun _ => ({r} : Set (Fin m))))
      (Set.pi (({x, a} : Finset X) : Set X) (fun _ => ({s} : Set (Fin m)))) := by
    intro r s hrs
    rw [Set.disjoint_left]
    intro g h1 h2
    have e1 : g x = r := by simpa using h1 x (by simp)
    have e2 : g x = s := by simpa using h2 x (by simp)
    exact hrs (e1.symm.trans e2)
  have hmeas : ∀ r : Fin m, MeasurableSet
      (Set.pi (({x, a} : Finset X) : Set X) (fun _ => ({r} : Set (Fin m)))) := fun r =>
    MeasurableSet.pi (Finset.countable_toSet _) fun _ _ => measurableSet_singleton _
  have hs : ∀ r : Fin m, unif m {r} = (m : ℝ≥0∞)⁻¹ := by
    intro r
    simp [unif]
  rw [hU, measure_iUnion hd hmeas, tsum_fintype]
  have : ∀ r : Fin m, μG X m
      (Set.pi (({x, a} : Finset X) : Set X) (fun _ => ({r} : Set (Fin m)))) =
      (m : ℝ≥0∞)⁻¹ * (m : ℝ≥0∞)⁻¹ := by
    intro r
    unfold μG
    rw [Measure.infinitePi_pi (μ := fun _ : X => unif m) (s := {x, a}) (t := fun _ => {r})
      (fun _ _ => measurableSet_singleton _), Finset.prod_pair hxa, hs]
  simp_rw [this]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel hm0 (ENNReal.natCast_ne_top m), one_mul]

variable {X : Type*} [DecidableEq X]

theorem lint_fsum {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (s : Finset ι)
    {f : ι → Ω → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫⁻ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [lintegral_add_left (hf i (Finset.mem_insert_self _ _)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

def toU (h : X → Bool) : ↥(Set.univ : Set (X → Bool)) := ⟨h, Set.mem_univ h⟩

lemma meas_hh {m : ℕ} (r : Fin m) : Measurable fun g : X → Fin m => toU (hh g r) := by
  refine Measurable.subtype_mk (measurable_pi_iff.mpr fun x => ?_)
  exact (Measurable.of_discrete (f := fun s : Fin m => decide (s = r))).comp (measurable_pi_apply x)

noncomputable def κ {m n : ℕ} [NeZero m] (ε : ℝ) (S : Fin n → X × Bool) (g : X → Fin m) :
    Measure ↥(Set.univ : Set (X → Bool)) :=
  Measure.map (fun r => toU (hh g r)) (expMechHypPMF (hh g) ε S).toMeasure

instance {m n : ℕ} [NeZero m] (ε : ℝ) (S : Fin n → X × Bool) (g : X → Fin m) :
    IsProbabilityMeasure (κ ε S g) :=
  ⟨by rw [κ, Measure.map_apply Measurable.of_discrete MeasurableSet.univ, Set.preimage_univ,
    measure_univ]⟩

lemma meas_cnt {m n : ℕ} (S : Fin n → X × Bool) (r : Fin m) :
    Measurable fun g : X → Fin m => empErrCount S (hh g r) := by
  have : (fun g : X → Fin m => empErrCount S (hh g r)) =
      fun g => ∑ i : Fin n, if decide (g (S i).1 = r) ≠ (S i).2 then (1 : ℕ) else 0 := by
    funext g
    rw [empErrCount, Finset.card_eq_sum_ones, Finset.sum_filter]; rfl
  rw [this]
  refine Finset.measurable_sum _ fun i _ => ?_
  exact (Measurable.of_discrete
    (f := fun s : Fin m => if decide (s = r) ≠ (S i).2 then (1 : ℕ) else 0)).comp
      (measurable_pi_apply _)

lemma meas_κ {m n : ℕ} [NeZero m] (ε : ℝ) (S : Fin n → X × Bool) :
    Measurable (κ (m := m) ε S) := by
  refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
  have hw : ∀ r : Fin m, Measurable fun g : X → Fin m =>
      Real.exp (ε / (2 * 1) * negEmpErrScore (hh g) S r) := fun r =>
    Real.continuous_exp.measurable.comp (measurable_const.mul
      (((measurable_from_top (f := fun k : ℕ => (k : ℝ))).comp (meas_cnt S r)).neg))
  have hrew : (fun g : X → Fin m => κ ε S g E) =
      fun g => ∑ r : Fin m, (({g | toU (hh g r) ∈ E} : Set (X → Fin m)).indicator
        (fun g => expMechHypPMF (hh g) ε S r) g) := by
    funext g
    rw [κ, Measure.map_apply Measurable.of_discrete hE, PMF.toMeasure_apply_fintype]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : toU (hh g r) ∈ E <;> simp [hr, Set.indicator]
  rw [hrew]
  refine Finset.measurable_sum _ fun r _ => Measurable.indicator ?_ (meas_hh r hE)
  unfold expMechHypPMF expMechPMF boltzmannPMF
  simp only [PMF.ofFintype_apply]
  refine ENNReal.measurable_ofReal.comp (Measurable.div ?_ ?_)
  · exact hw r
  · show Measurable fun g : X → Fin m =>
      expPartition (ε / (2 * 1)) (negEmpErrScore (hh g)) S
    unfold expPartition
    exact Finset.measurable_sum _ fun r' _ => hw r'

/-- `O_{α,β,ε}(1)` improper learner for `POINT X` on an ARBITRARY discrete domain. -/
theorem point_improper_any {ε α β : ℝ} (hε : 0 < ε) (hα0 : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ n₀ : ℕ, ∀ (X : Type*) [DecidableEq X] [MeasurableSpace X] [DiscreteMeasurableSpace X],
      ∃ A : (Fin n₀ → X × Bool) → Measure ↥(Set.univ : Set (X → Bool)),
        IsPureDPPACLearner (POINT X) Set.univ n₀ ε α β A := by
  classical
  obtain ⟨m, hm⟩ := exists_nat_ge (max 1 (12 / (α * β)))
  have hm1R : (1 : ℝ) ≤ m := (le_max_left _ _).trans hm
  have hm_ge : 12 / (α * β) ≤ (m : ℝ) := (le_max_right _ _).trans hm
  have hm1 : 1 ≤ m := by exact_mod_cast hm1R
  have : NeZero m := ⟨by omega⟩
  have hm_pos : (0 : ℝ) < m := by linarith
  let γ : ℝ := α / 4
  have hγ : 0 < γ := by positivity
  obtain ⟨n, hn⟩ := exists_nat_ge (max 1 (max (3 * (m : ℝ) / (β * γ ^ 2))
    ((2 / (ε * γ)) * Real.log (3 * (m : ℝ) / β))))
  have hn1R : (1 : ℝ) ≤ n := (le_max_left _ _).trans hn
  have hn1 : 1 ≤ n := by exact_mod_cast hn1R
  have hn_pos : (0 : ℝ) < n := by linarith
  have ha : 3 * (m : ℝ) / (β * γ ^ 2) ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hb : (2 / (ε * γ)) * Real.log (3 * (m : ℝ) / β) ≤ n :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hterm1 : (m : ℝ) / ((n : ℝ) * γ ^ 2) ≤ β / 3 := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at ha
    nlinarith
  have hterm2 : (m : ℝ) * Real.exp (-(ε * ((n : ℝ) * γ) / 2)) ≤ β / 3 := by
    have h1 : Real.log (3 * (m : ℝ) / β) ≤ ε * ((n : ℝ) * γ) / 2 := by
      have := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ ε * γ / 2)
      have e : ε * γ / 2 * ((2 / (ε * γ)) * Real.log (3 * (m : ℝ) / β)) =
        Real.log (3 * (m : ℝ) / β) := by field_simp
      linarith
    have h2 : Real.exp (-(ε * ((n : ℝ) * γ) / 2)) ≤ β / (3 * m) := by
      calc _ ≤ Real.exp (-Real.log (3 * (m : ℝ) / β)) := Real.exp_le_exp.mpr (by linarith)
        _ = (3 * (m : ℝ) / β)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
        _ = _ := by rw [inv_div]
    calc _ ≤ (m : ℝ) * (β / (3 * m)) := mul_le_mul_of_nonneg_left h2 hm_pos.le
      _ = β / 3 := by field_simp
  refine ⟨n, fun X _ _ _ => ⟨fun S => (μG X m).bind (κ ε S), ?_, ?_, ?_⟩⟩
  · intro S
    refine ⟨?_⟩
    rw [Measure.bind_apply MeasurableSet.univ (meas_κ ε S).aemeasurable]
    simp
  · intro S S' hadj E hE
    simp only
    rw [Measure.bind_apply hE (meas_κ ε S).aemeasurable,
      Measure.bind_apply hE (meas_κ ε S').aemeasurable,
      ← lintegral_const_mul _ (show Measurable fun g : X → Fin m => κ ε S' g E from
        (Measure.measurable_coe hE).comp (meas_κ ε S'))]
    exact lintegral_mono fun g => PureDP.postprocess_map
      (expMechHypPMF_pureDP (hh g) hε.le) Measurable.of_discrete S S' hadj E hE
  · rintro c ⟨a, rfl⟩ D
    set B := errorBall Set.univ D (pointConcept a) α with hB
    have hBm : MeasurableSet B := measurableSet_errorBall _ _ _ _
    let err : (X → Fin m) → ℝ := fun g => trueErr D (pointConcept a) (hh g (g a))
    let bad : Set (X → Fin m) := {g | ENNReal.ofReal (α / 4) ≤ ENNReal.ofReal (err g)}
    have hsetm : ∀ x : X, MeasurableSet {g : X → Fin m | g x = g a} := fun x =>
      measurableSet_eq_fun (measurable_pi_apply x) (measurable_pi_apply a)
    have herr_eq : ∀ g, ENNReal.ofReal (err g) ≤ ∑ x ∈ D.supp, ENNReal.ofReal (D.weight x) *
        (if x = a then 0 else ({g : X → Fin m | g x = g a}).indicator 1 g) := by
      intro g
      simp only [err, trueErr]
      rw [ENNReal.ofReal_sum_of_nonneg (fun x _ => mul_nonneg (D.weight_nonneg x)
        (by split_ifs <;> norm_num))]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [ENNReal.ofReal_mul (D.weight_nonneg x)]
      gcongr
      by_cases hxa : x = a
      · subst hxa; simp [hh, pointConcept]
      · by_cases hg : g x = g a <;> simp [hh, pointConcept, hxa, hg]
    have hErrInt : ∫⁻ g, ENNReal.ofReal (err g) ∂(μG X m) ≤ (m : ℝ≥0∞)⁻¹ := by
      refine (lintegral_mono herr_eq).trans ?_
      rw [lint_fsum]
      · calc _ ≤ ∑ x ∈ D.supp, ENNReal.ofReal (D.weight x) * (m : ℝ≥0∞)⁻¹ := by
              refine Finset.sum_le_sum fun x _ => ?_
              by_cases hxa : x = a
              · simp [hxa]
              · simp only [hxa, ↓reduceIte]
                rw [lintegral_const_mul _ (measurable_one.indicator (hsetm x)),
                  lintegral_indicator_one (hsetm x), coll hxa]
          _ = (m : ℝ≥0∞)⁻¹ := by
              rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg
                (fun x _ => D.weight_nonneg x), D.sum_weight, ENNReal.ofReal_one, one_mul]
      · intro x _
        by_cases hxa : x = a
        · simp [hxa]
        · simp only [hxa, ↓reduceIte]
          exact (measurable_one.indicator (hsetm x)).const_mul _
    have herrm : Measurable err := by
      show Measurable fun g : X → Fin m =>
        ∑ x ∈ D.supp, D.weight x * if hh g (g a) x ≠ pointConcept a x then (1 : ℝ) else 0
      refine Finset.measurable_sum _ fun x _ => Measurable.const_mul ?_ _
      have hp : Measurable fun g : X → Fin m => (g x, g a) :=
        (measurable_pi_apply x).prodMk (measurable_pi_apply a)
      exact (Measurable.of_discrete (f := fun p : Fin m × Fin m =>
        if decide (p.1 = p.2) ≠ pointConcept a x then (1 : ℝ) else 0)).comp hp
    have hbadm : MeasurableSet bad :=
      measurableSet_le measurable_const (ENNReal.measurable_ofReal.comp herrm)
    have hbad : μG X m bad ≤ ENNReal.ofReal (β / 3) := by
      have hmk := mul_meas_ge_le_lintegral₀ (μ := μG X m)
        (ENNReal.measurable_ofReal.comp herrm).aemeasurable (ENNReal.ofReal (α / 4))
      have h1 : ENNReal.ofReal (α / 4) * μG X m bad ≤ ENNReal.ofReal (α / 4 * (β / 3)) := by
        refine hmk.trans (hErrInt.trans ?_)
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hm_pos]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [inv_le_comm₀ hm_pos (by positivity)]
        refine le_trans (le_of_eq ?_) hm_ge
        field_simp; norm_num
      rw [ENNReal.ofReal_mul (by positivity)] at h1
      exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (by positivity)).ne'
        ENNReal.ofReal_ne_top).mp h1
    have hgood : ∀ g, g ∉ bad → ∫⁻ S, κ ε S g Bᶜ ∂(sampleMeasure D (pointConcept a) n) ≤
        ENNReal.ofReal (2 * β / 3) := by
      intro g hg
      have hlt : err g ≤ α - 3 * γ := by
        by_contra hcon
        refine hg (ENNReal.ofReal_le_ofReal ?_)
        have : α - 3 * γ = α / 4 := by simp only [γ]; ring
        linarith [not_le.mp hcon]
      have h := expMechHypPMF_bad_prob_le (α := α) (hh g) D (pointConcept a) hn1 hε.le hγ
        ⟨g a, hlt⟩
      have hpre : ∀ S : Fin n → X × Bool, κ ε S g Bᶜ = (expMechHypPMF (hh g) ε S).toMeasure
          {r : Fin m | α < trueErr D (pointConcept a) (hh g r)} := by
        intro S
        rw [κ, Measure.map_apply Measurable.of_discrete hBm.compl]
        congr 1; ext r; simp [hB, errorBall, toU]
      simp_rw [hpre]
      refine h.trans (ENNReal.ofReal_le_ofReal ?_)
      simp only [Fintype.card_fin]
      linarith
    have hfail : ∫⁻ S, (μG X m).bind (κ ε S) Bᶜ ∂(sampleMeasure D (pointConcept a) n) ≤
        ENNReal.ofReal β := by
      have hcm : ∀ S : Fin n → X × Bool, Measurable fun g : X → Fin m => κ ε S g Bᶜ := fun S =>
        (Measure.measurable_coe hBm.compl).comp (meas_κ ε S)
      calc _ = ∫⁻ g, ∫⁻ S, κ ε S g Bᶜ ∂(sampleMeasure D (pointConcept a) n) ∂(μG X m) := by
            simp_rw [lint_exact]
            rw [lint_fsum _ fun f _ => (hcm _).const_mul _]
            refine Finset.sum_congr rfl fun f _ => ?_
            rw [lintegral_const_mul _ (hcm _),
              Measure.bind_apply hBm.compl (meas_κ ε _).aemeasurable]
        _ ≤ ∫⁻ g, (bad.indicator 1 g + ENNReal.ofReal (2 * β / 3)) ∂(μG X m) := by
            refine lintegral_mono fun g => ?_
            by_cases hg : g ∈ bad
            · simp only [hg, Set.indicator_of_mem, Pi.one_apply]
              refine le_trans ?_ le_self_add
              refine (lintegral_mono fun S => prob_le_one).trans ?_
              simp
            · simp only [hg, not_false_eq_true, Set.indicator_of_notMem, zero_add]
              exact hgood g hg
        _ = μG X m bad + ENNReal.ofReal (2 * β / 3) := by
            rw [lintegral_add_right _ measurable_const, lintegral_indicator_one hbadm]; simp
        _ ≤ ENNReal.ofReal (β / 3) + ENNReal.ofReal (2 * β / 3) := by gcongr
        _ = ENNReal.ofReal β := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    have hprob : ∀ S : Fin n → X × Bool, IsProbabilityMeasure ((μG X m).bind (κ ε S)) := by
      intro S
      refine ⟨?_⟩
      rw [Measure.bind_apply MeasurableSet.univ (meas_κ ε S).aemeasurable]
      simp
    have hone : ∫⁻ S, (μG X m).bind (κ ε S) B ∂(sampleMeasure D (pointConcept a) n) +
        ∫⁻ S, (μG X m).bind (κ ε S) Bᶜ ∂(sampleMeasure D (pointConcept a) n) = 1 := by
      have h1 : ∀ S : Fin n → X × Bool, (μG X m).bind (κ ε S) B + (μG X m).bind (κ ε S) Bᶜ = 1 :=
        fun S => by
          have := hprob S
          rw [measure_add_measure_compl hBm, measure_univ]
      have h2 : ∫⁻ _S, (1 : ℝ≥0∞) ∂(sampleMeasure D (pointConcept a) n) = 1 := by simp
      rw [← h2, lint_exact, lint_exact, lint_exact, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← mul_add, h1]
    have hne : ∫⁻ S, (μG X m).bind (κ ε S) Bᶜ ∂(sampleMeasure D (pointConcept a) n) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hfail
    rw [ENNReal.eq_sub_of_add_eq hne hone, ENNReal.ofReal_sub 1 hβ0.le, ENNReal.ofReal_one]
    exact tsub_le_tsub_left hfail 1

/-- The paper's infinite separation, on one infinite class. -/
theorem point_nat_separation {ε α β : ℝ} (hε : 0 < ε) (hα0 : 0 < α) (hα : α < 1 / 2)
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    (∃ (n : ℕ) (A : (Fin n → ℕ × Bool) → Measure ↥(Set.univ : Set (ℕ → Bool))),
      IsPureDPPACLearner (POINT ℕ) Set.univ n ε α β A) ∧
    ¬ ∃ (n : ℕ) (A : (Fin n → ℕ × Bool) → Measure ↥(POINT ℕ)),
      IsProperPureDPPACLearner (POINT ℕ) n ε α β A := by
  obtain ⟨n, h⟩ := point_improper_any hε hα0 hβ0 hβ1
  exact ⟨⟨n, h ℕ⟩, point_nat_not_properly_learnable hε.le hα0 hα hβ0.le hβ1⟩

#print axioms point_improper_any
#print axioms point_nat_separation
end Fix
```
