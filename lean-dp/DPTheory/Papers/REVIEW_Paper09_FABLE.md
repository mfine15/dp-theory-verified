# Paper 9 audit: `Paper09_MatrixFact.lean` against `prob11_book.tex`

Reviewer: `claude-fable-5-2`, independent. Date: 2026-12-16.
Lean file SHA-256: `3d8da3f5…237151f` (5823 lines). TeX SHA-256: `ae8e2521…16ad6` (1404 lines).
**L** means a line of the Lean file. **T** means a line of the TeX file.

## Verdict: **MAJOR REVISION**

- **Nothing is unsound.** The file compiles cleanly, the axiom base is standard, and I found no false, circular or vacuous theorem. The negative results are well formalized.
- **The paper's positive headline is not proved.** Theorem 4 says that a BLT with at most `2⌈log₂ T⌉` poles attains cost `O(H_a)`. The file proves only its lower-bound inequality plus some disconnected ingredients. The module header does not say so, and it advertises a pole count that no declaration states.
- **Two labels name theorems the file does not contain.** The "Asymmetric Spectral Envelope Principle" in Lean has different hypotheses from the paper's, and drops the workload. Lean's "Theorem 6" is the paper's Theorem 7. The paper's real Theorem 6 is absent.

| Class | Count |
|---|---|
| P0 (misleading claims; must fix) | 2 |
| P1 (major faithfulness or scope gaps) | 5 |
| P2 (minor) | 8 |

Both P0 items can be closed by honest relabelling. Closing P1-1 needs real mathematics.

## 1. Trust base and kernel hygiene: PASS

| Check | Result |
|---|---|
| `lake env lean` on the file (with `-o` to a scratch path) | Exit 0, 0 warnings, 2m18s |
| Grep for `sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, `implemented_by`, `extern`, `partial`, `opaque`, `csimp`, `set_option`, macros | No hits in code; only prose and `#print axioms` lines |
| Declarations after the gate | None. The gate is the last command in the file |
| File's own gate | Passed, 576 declarations |
| 45 `#print axioms` lines | All give exactly `[propext, Classical.choice, Quot.sound]` |

**Is the gate exhaustive?** Yes. I read the compiled module back separately. It holds 576 constants (503 theorems, 70 definitions, and 1 each of inductive, constructor and recursor), the same number the gate checked. I then walked types and proof bodies with my own traversal, not `collectAxioms`. It covered 52,688 constants, including Mathlib and `DPTheory`, and reached only the three allowed axioms.

I did not run `leanchecker`, as instructed. The proofs were checked by the kernel during compilation only.

Gate details (see P2-7): it tests `isUnsafe` but not `isPartial`. Three compiler-generated `_unsafe_rec` helpers are flagged on the `isUnsafe || isPartial` check. They are harmless, since the kernel does not let safe declarations use them.

## 2. Definitions

| Definition | Result |
|---|---|
| `frobNorm`, `normTwoToInf`, `normOneToTwo`, `normInfToInf`, `costInf`, `costFrob` (L71-128) | Correct. Both costs match T "Einf" and "EF". `costFrob` is 0 at `T = 0` (probe F) |
| `OpNormLe` (L113) | Correct bilinear form, includes `0 ≤ c` |
| `prefixSum`, `slidingWindow`, `lowerToeplitz`, `IsBandedLower` (L459-478) | Correct, no sign or index error |
| `interleavedPrefixSum` (L468) | Correct for `r ≥ 1`. At `r = 0` it becomes the identity (probe G), but Theorem 3 assumes `0 < r` |
| `IsCausal`, `hankelBlock`, `qrank` (L489-515) | Correct. The extra cuts `k = 0, T` have rank 0, and this is proved |
| `CausalRealization` (L655) | Faithful to Definition 2.1, with time-varying dimensions and `s_1 = s_{T+1} = 0` |
| `minStateDim` (L672) | Correct on causal matrices. Returns 0 for a non-causal one (P2-1) |
| `singularValues`, tail sums (L1303-1315) | Correct. Summing to `|I_b|` rather than `min(|I_b|,|J|)` only adds zeros |
| `hilbertWitness`, `harmonicWeight` (L4030-4036) | Correct |
| `SingleEntryAdj` (L5378) | Reasonable: one coordinate changes by at most 1. The paper leaves the magnitude implicit |
| `dpMFEncoderMech` (L5382) | Correct law for `Rx + z`. It is **not** the released output `L(Rx + z)` (P1-3) |

`DPTheory.renyiDiv`, `ZCDP` and `ProbZCDP` are used correctly: every order is above 1, and the one privacy certificate uses the probability-guarded version.

## 3. Theorem-by-theorem comparison

The TeX declares one global theorem counter, so source order gives the numbers below. I read this from the source; the style file `dpbook.sty` was not available to compile the PDF.

| Paper | Lean | Status |
|---|---|---|
| Thm 1, minimal realization (T184) | `theorem1_minimal_realization` L1015 | **Faithful and complete** |
| Mode-I `qrank(A) ≤ s(L)+s(R)` | `mode1_qrank_le_add` L1047 | Faithful; correctly needs no causality |
| Thm 2, block-Hankel (T273) | `theorem2_block_hankel_inf` L2149, `_frob` L2260 | **Faithful.** The "Moreover" clause exists only as separate lemmas (P2-3) |
| Thm 3 Part 1, unconstrained cost | none | **Missing** (P1-2) |
| Thm 3 Parts 2 and 3, lower bounds (T353) | `theorem3_interleaved_toeplitz` L2422 | Faithful; uses the stronger `‖Δ‖_{∞→∞}` bias |
| Thm 3 corollaries (`r = 2s`, `r = ⌊2^√log T⌋`) | none | Missing (P1-2) |
| Thm 4 Step 1, `‖Z‖ ≤ √(1+π²)` | `hilbertWitness_opNorm_le` L4181 | Faithful |
| Thm 4 lower bound | `theorem4_monotone_lower_bound` L4697 | Faithful, and more general (any non-increasing nonnegative sequence) |
| **Thm 4 BLT existence and upper bound (T449)** | none | **Missing** (P1-1, P0-1) |
| Thm 5, spectral envelope (T707) | `theorem4_asymmetric_spectral_envelope` L5205 | **Not the paper's theorem** (P0-2) |
| Prop A.1, constants `C'' < 8`, `C' < 24` | only `c_k² ≤ 1/(3k+1)` L5072 | Missing |
| **Thm 6, `γ₂ = 1` block and universal matrices (T828)** | none | **Missing** (P1-4) |
| Lemma C.1, sliding-window rank | L2749-2922 | **Faithful**, including `w = 1` and the exact `w - 1` range |
| Thm 7, hierarchy (T976) | all `theorem6_*` L2993-3392 | Partial and misnumbered (P1-4) |
| Thm 7 Part B(1), Mode-I bias barrier | `theorem6_partB_mode1_bias_barrier` L3392 | **Faithful.** Constant and range match |
| Thm 8 (`K`-frequency), Thm 9 (`O(log w)` sliding window), Lemma and Thm 10 (John, HODLR), continuous-state Proposition | none | Missing (P1-5) |
| zCDP calibration | L5473-5749 | Not in the paper; a useful addition with a scope issue (P1-3) |

On the specific items I was asked to check:

- **Quasi-rank formula.** `qrank(W^{(w)}) = min(w-1, T-w+1)` is correct for `2 ≤ w ≤ T`. It is false at `w = 1`, and Lean handles that case properly.
- **Encoder calibration.** Sufficiency (L5607) and necessity (L5644) are both correct, with matching threshold `‖R‖²/(2ρ) ≤ v`.
- **Non-vacuity.** Probe D exhibits one `(L, R, C, v)` meeting every hypothesis of the zCDP interleaved bound at `T = 4`, `r = 1`, `s = 0`, `ρ = 1`.

## 4. P0: must fix

### P0-1. The header claims a pole count that is never proved (L45-52)

The header says the file proves a "geometric-dyadic pole quadrature bound `2^{1/4} - 1` **with `≤ 2⌈log₂ T⌉` poles**", under the label `thm:cm-blt`.

- No declaration constructs the partition, counts poles, or defines a BLT filter.
- My sweep found **no statement in the module** that mentions `Nat.log`, `Nat.clog`, `Real.log`, `Real.logb` or a ceiling.
- `dyadic_pole_error_bound` (L5106) concerns a single interval and assumes the ratio bound `(1-a)/(1-b) ≤ √2`.
- The header has no list of omissions, so a reader would conclude that the paper's main positive theorem is verified.

**Fix:** delete the pole-count claim. Label the block "Theorem 4, lower bound and selected ingredients". Add a "Not formalized" list covering P1-1, P1-2, P1-4 and P1-5. Alternatively, prove P1-1.

### P0-2. `theorem4_asymmetric_spectral_envelope` is not `thm:spectral` (L5200-5216)

| | Paper (T707) | Lean |
|---|---|---|
| Workload `A_T` | `|A_T| ≤ C₀ M` | Does not appear |
| Bound on `L` | Rational symbol `L(z)`, two-sided | Degree-`(T-1)` truncation, upper bound only |
| Bound on `R` | Derived from `R = A_T / L` | **Assumed** |
| Minimum phase, `s(L_T) ≤ s`, `L_T R_T = A_T` | Assumed or concluded | Absent |

What remains is Parseval applied to two unrelated polynomials.

The Lean hypotheses also do **not** follow from the paper's. A pointwise bound on a power series does not bound its truncation. Probe B proves this for `L(z) = 1/(1 - z/2)`, `M = |L|²`, `κ_up = 1`, `T = 2`, `θ = π/2`: the paper's bound holds with equality, while Lean's `hL_env` would need `5/4 ≤ 4/5`.

So this theorem cannot be applied to the paper's BLT filter. It is true, but the name is wrong.

**Fix:** rename it, for example `costInf_le_of_truncated_symbol_bounds`, and drop the `thm:spectral` label. To prove the real result, use `‖L_T‖² ≤ ‖L‖²_{H²}`: bound finitely many squared coefficients by the integral of the full symbol, and do the same for `A_T/L`.

## 5. P1: major gaps

**P1-1. The positive half of Theorem 4 is missing.** This is the third of the paper's three pillars. Missing pieces:
- the `L¹` bound on the envelope in terms of `H_a`;
- the Nevanlinna–Herglotz representation of `F^{1/2}`;
- the pole partition and the integrated estimate `|L - G| ≤ ε|G|`;
- minimum phase, the factorization, and any constant `C''` or `C'`.

Three lemmas are never used by anything: `centralBinomCoeff_sq_le`, `dyadic_pole_error_bound` and `stieltjes_envelope_domination`. The link between `centralBinomCoeff` and `(1 - rz)^{-1/2}` appears only in a docstring. Envelope domination covers finite mixtures only, not a general measure `μ`.

**P1-2. Theorem 3 gives a lower bound, not a separation.** The header (L38) claims "the exact `0/1` interleaved Toeplitz separation". A separation also needs the small unconstrained cost `γ₂(A^{(r)}) = Θ(log(T/r))`, which is absent. The quantities `γ₂`, `γ_F`, `γ₂^{(s)}` and `γ_F^{(s)}` are never defined.
*Practical fix:* prove the upper bound for the square-root factor of `P_n`. The file already has the needed estimate `c_k² ≤ 1/(3k+1)`. What remains is `∑ c_k c_{n-k} = 1` and the block transfer to `A^{(r)}`.

**P1-3. The "end-to-end" privacy bounds are about the encoder, not the release (L5669-5749).** The docstrings say "any `ρ`-zCDP Gaussian DP-MF mechanism". The paper's mechanism releases `L(Rx + z)`, but the hypothesis asks for zCDP of `Rx + z`. That is a strictly stronger requirement.
- **Counterexample (probe C):** `L = [1 0]`, `R = [1; 100]`, `v = 1`, `ρ = 1/2`, `A = P_1`. The encoder is not `ρ`-zCDP. The release has exactly the same law as with `R' = [1; 0]`, whose encoder is `ρ`-zCDP. This valid mechanism falls outside both theorems.
- **The conclusion should survive.** By a pen-and-paper argument, replacing `R` by its projection onto the row space of `L` leaves `LR` unchanged and makes encoder and release privacy equivalent. This is not in the file.
- **"RMSE" is only a definition.** `calibratedInfRMSE` and `calibratedFrobRMSE` are never tied to a variance or expectation. The formula is right: probe E proves `Var[(Lz)_i] = v‖L_i‖²` in a few lines, and it could be added directly.
- There is no Frobenius version of the interleaved zCDP bound.

**P1-4. "Theorem 6" is the wrong theorem, and it is partial.** Every `theorem6_*` name refers to `thm:hierarchy`, which is Theorem 7. The actual Theorem 6 (`thm:univ`: the `γ₂ = 1` block matrix, its Schur–Horn upper bound, and the universal matrix `A_univ`) is absent and undisclosed. Missing from Theorem 7:
- Part A(2), banded `R`. The header's plural "banded lower bounds" suggests it is there;
- Part B(2), the `O(log w)` Mode-II correlator;
- the strict inclusion of Mode-II in unconstrained `γ₂`, in every regime;
- the banded-`R` half of the conditional embedding, and the banded non-inclusions of item (2).

**P1-5. Appendices D to F are absent and undisclosed.** This covers Theorems 8, 9 and 10, John's lemma and the continuous-state lower bound. Omitting them is acceptable if stated; at present nothing says so.

## 6. P2: minor

1. **`minStateDim` junk value.** For a non-causal matrix no realization exists, so the infimum of the empty set returns 0. Probe A proves `minStateDim = 0` for a non-causal `1 × 1` identity. The main theorem is guarded. Add a docstring caution.
2. **State hypotheses use `qrank L ≤ s`, not `s(L) ≤ s`.** These are equivalent by Theorem 1. A one-line corollary in terms of `minStateDim` would match the paper's wording.
3. **Theorem 2's "Moreover" clause and the `{0,1}`-stream form of the bias** are not assembled. `normInfToInf_le_two_mul_of_binary` (L348) is proved but never used.
4. **"Sharp" is unjustified** for the Theorem 4 lower bounds (L4693, L4734). The paper itself disclaims the sharp constant.
5. **"Including all completely monotone workloads"** has no supporting lemma, and complete monotonicity is never defined. The step is easy.
6. **"Theorem A.1" (L5200) should be Theorem 5.**
7. **Build and gate.** `DPTheory.lean` does not import the paper files, so the default `lake build` does not check this one. The gate should also reject user-written `partial` declarations.
8. **`v ≠ 0` is assumed in all zCDP results.** A zero-noise zCDP encoder forces `R = 0`, so the case is trivial. Say so or handle it.

## 7. What is needed for acceptance

1. Fix P0-1 and P0-2 by relabelling, and add a complete "Not formalized" section.
2. Rename `theorem6_*` to `theorem7_*`, or state the correspondence explicitly.
3. State the P1-3 bounds for the release, or restrict the docstrings to "any encoder that is `ρ`-zCDP". Add the variance bridge.
4. For acceptance as a formalization **of the paper**, prove P1-1 and at least Part 1 of Theorem 3. With items 1 to 3 alone, the file would be acceptable as a formalization of the paper's **lower bounds and realization theory**.

## Appendix: probes

All probes compile against the compiled module without `sorry`, and each depends only on the three standard axioms. `Paper09` is my scratch name for the compiled file. No project source file was modified.

```lean
import Paper09
open Matrix MeasureTheory ProbabilityTheory DPTheory DPTheory.Paper09
open scoped NNReal ENNReal

/-- A. junk value: non-causal matrix has no realization, so `minStateDim = sInf ∅ = 0`. -/
theorem probeA :
    minStateDim (T := 2) (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ => 0) (fun _ => 1) = 0 := by
  unfold minStateDim
  have : {s : ℕ | Nonempty (CausalRealization (T := 2) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (fun _ => 0) (fun _ => 1) s)} = ∅ := by
    ext s
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨R⟩
    have h := R.eval_eq (fun _ => 1) 0
    have e : IsEmpty {c : Fin 1 // (1 : Fin 2) = 0} := ⟨fun c => by simpa using c.2⟩
    have hd : R.dim (Fin.castSucc (0 : Fin 2)) = 0 := R.dim_zero
    have e2 : IsEmpty (Fin (R.dim (Fin.castSucc (0 : Fin 2)))) := by rw [hd]; infer_instance
    simp only [Matrix.one_mulVec, Pi.add_apply, Matrix.mulVec, dotProduct] at h
    have z1 : ∀ f : Fin (R.dim (Fin.castSucc (0 : Fin 2))) → ℝ, ∑ x, f x = 0 := fun f => Finset.sum_of_isEmpty _
    have z2 : ∀ f : {c : Fin 1 // (1 : Fin 2) = 0} → ℝ, ∑ x, f x = 0 := fun f => Finset.sum_of_isEmpty _
    have h' : (1 : ℝ) = 0 := by
      refine Eq.trans ?_ (h.trans ((congrArg₂ (· + ·) (z1 _) (z2 _)).trans (add_zero 0)))
      simp
    exact one_ne_zero h'
  rw [this]; exact Nat.sInf_empty

/-- B. Paper's envelope hypothesis |L| ≤ κ M^{1/2} (L(z) = 1/(1 - z/2), M = |L|^2, κ = 1) does NOT
imply the Lean hypothesis on the truncated polynomial (T = 2, θ = π/2). -/
theorem probeB :
    let ℓ : ℕ → ℝ := fun k => (1 / 2 : ℝ) ^ k
    let Lsym : ℝ → ℂ := fun θ => (1 - (1 / 2 : ℂ) * Complex.exp (Complex.I * θ))⁻¹
    let M : ℝ → ℝ := fun θ => ‖Lsym θ‖ ^ 2
    (∀ θ, ‖Lsym θ‖ ^ 2 ≤ 1 ^ 2 * M θ) ∧
    ¬ (‖∑ k : Fin 2, (ℓ (k : ℕ) : ℂ) *
        Complex.exp (Complex.I * ((k : ℕ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ))‖ ^ 2
        ≤ 1 ^ 2 * M (Real.pi / 2)) := by
  intro ℓ Lsym M
  have hI : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [mul_comm]; push_cast; exact Complex.exp_pi_div_two_mul_I
  refine ⟨fun θ => by simp [M], ?_⟩
  simp only [M, Lsym, ℓ, hI, Fin.sum_univ_two, norm_inv, inv_pow, ← Complex.normSq_eq_norm_sq]
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, mul_one, mul_zero, zero_mul,
    Complex.exp_zero, hI, pow_zero, pow_one]
  simp [Complex.normSq_apply]
  norm_num

/-- C. The release `L (R x + z)` may be ρ-zCDP although the encoder is not. -/
noncomputable def Lc : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
noncomputable def Rc : Matrix (Fin 2) (Fin 1) ℝ := !![1; 100]
noncomputable def Rc' : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]

/-- the actual public output of the mechanism -/
noncomputable def release {T m : ℕ} (L : Matrix (Fin T) (Fin m) ℝ) (R : Matrix (Fin m) (Fin T) ℝ)
    (v : ℝ≥0) (x : Fin T → ℝ) : Measure (Fin T → ℝ) := (dpMFEncoderMech R v x).map (L *ᵥ ·)

lemma enc_shift {T m : ℕ} (R : Matrix (Fin m) (Fin T) ℝ) (v : ℝ≥0) (x : Fin T → ℝ) :
    dpMFEncoderMech R v x =
      (Measure.pi fun _ : Fin m => gaussianReal 0 v).map (fun z c => (R *ᵥ x) c + z c) := by
  rw [Measure.pi_map_pi (fun c => (measurable_const_add _).aemeasurable)]
  unfold dpMFEncoderMech
  congr 1; funext c
  rw [gaussianReal_map_const_add, zero_add]

lemma release_eq (v : ℝ≥0) (x) : release Lc Rc v x = release Lc Rc' v x := by
  unfold release
  rw [enc_shift, enc_shift, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; funext z; ext i
  simp [Lc, Rc, Rc', Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem probeC_fact : Lc * Rc = prefixSum 1 := by
  ext i j; fin_cases i; fin_cases j; simp [Lc, Rc, prefixSum, Matrix.mul_apply, Fin.sum_univ_two]

theorem probeC_encoder_not : ¬ ZCDP (dpMFEncoderMech Rc 1) SingleEntryAdj (1 / 2) := by
  intro h
  have h1 := dpMFEncoderMech_zcdp_tight Rc one_ne_zero (by norm_num) h
  have h2 := colNormSq_le_normOneToTwo_sq Rc 0
  have h3 : colNormSq Rc 0 = 10001 := by simp [colNormSq, Rc, Fin.sum_univ_two]; norm_num
  rw [h3] at h2
  have h4 : (normOneToTwo Rc) ^ 2 ≤ 1 := by simpa using h1
  linarith
theorem probeC_encoder' : ZCDP (dpMFEncoderMech Rc' 1) SingleEntryAdj (1 / 2) := by
  refine (dpMFEncoderMech_probZCDP Rc' one_ne_zero (by norm_num) ?_).2.2
  have : normOneToTwo Rc' = 1 := by
    simp [normOneToTwo, colNormSq, Rc', Fin.sum_univ_two, Finset.univ_unique]
  rw [this]; norm_num

/-- D. Nonvacuity: all hypotheses of the zCDP interleaved bound hold simultaneously, T=4,r=1,s=0. -/
theorem probeD : ∃ (L R : Matrix (Fin 4) (Fin 4) ℝ) (C : Fin 4 → Fin 4) (v : ℝ≥0),
    IsCausal L id C ∧ qrank L id C ≤ 0 ∧ v ≠ 0 ∧ L * R = interleavedPrefixSum 4 1 ∧
    ZCDP (dpMFEncoderMech R v) SingleEntryAdj 1 := by
  refine ⟨1, interleavedPrefixSum 4 1, id, ⟨(normOneToTwo (interleavedPrefixSum 4 1))^2/2 + 1, by positivity⟩,
    fun i j h => Matrix.one_apply_ne (ne_of_lt h), ?_, ?_, Matrix.one_mul _, ?_⟩
  · have := (theorem6_mode1_vs_mode2_causal_classes (T := 4) (s := 0) (by norm_num)).2.1
    omega
  · intro h; have := congrArg NNReal.toReal h; change (normOneToTwo (interleavedPrefixSum 4 1))^2/2 + 1 = 0 at this; nlinarith [sq_nonneg (normOneToTwo (interleavedPrefixSum 4 1))]
  · refine (dpMFEncoderMech_probZCDP _ ?_ one_pos ?_).2.2
    · intro h; have := congrArg NNReal.toReal h; change (normOneToTwo (interleavedPrefixSum 4 1))^2/2 + 1 = 0 at this; nlinarith [sq_nonneg (normOneToTwo (interleavedPrefixSum 4 1))]
    · change _ ≤ (normOneToTwo (interleavedPrefixSum 4 1))^2/2 + 1
      simp

/-- E. `calibratedFrobRMSE`/`calibratedInfRMSE` per-row bridge the file omits:
Var[(L z)_i] = v * ‖L_i‖² for z ~ N(0, v I). -/
theorem probeE {T m : ℕ} (L : Matrix (Fin T) (Fin m) ℝ) (v : ℝ≥0) (i : Fin T) :
    Var[fun z => (L *ᵥ z) i; Measure.pi fun _ : Fin m => gaussianReal 0 v] = v * rowNormSq L i := by
  have h := variance_sum_pi (μ := fun _ : Fin m => gaussianReal 0 v)
    (X := fun c x => L i c * x) (fun c => (memLp_id_gaussianReal 2).const_mul _)
  have e : (fun z : Fin m → ℝ => (L *ᵥ z) i) = ∑ c, fun z : Fin m → ℝ => L i c * z c := by
    funext z; simp [Matrix.mulVec, dotProduct]
  rw [e, h]
  rw [rowNormSq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [variance_const_mul, variance_fun_id_gaussianReal, mul_comm]

/-- F. Degenerate horizon T = 0: the Frobenius cost is 0. -/
theorem probeF (L : Matrix (Fin 0) (Fin 3) ℝ) (R : Matrix (Fin 3) (Fin 0) ℝ) : costFrob L R = 0 := by
  simp [costFrob]

/-- G. r = 0 degenerates: the "interleaved" workload is the identity (guarded by hr in Theorem 3). -/
theorem probeG (T : ℕ) : interleavedPrefixSum T 0 = 1 := by
  ext i j; simp only [interleavedPrefixSum, Nat.mod_zero, Matrix.one_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (Fin.ext (by omega)) h2
  · exact absurd ⟨by rw [h2], by rw [h2]; simp⟩ h1
  · rfl

```
