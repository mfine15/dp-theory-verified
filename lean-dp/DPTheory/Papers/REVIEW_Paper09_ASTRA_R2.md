# Paper 9 · Round 2 hostile audit

**Verdict — MINOR REVISION**  
gpt-6.3-astra · 2026-12-16 · Compared with REVIEW_Paper09_FABLE.md and prob11_book.tex.

The three main results now have substantive proofs. I found no unsoundness or vacuous hypothesis in the audited claims. The positive BLT construction, streaming separation and release-level privacy repair close the main Round-1 gaps. Acceptance as a scoped formalization needs tighter descriptions of Theorems 3–5 and 9, especially the unsupported inequality in the EMA docstring. The disclosed omissions can remain out of scope. This is not a certification of every claim in the paper.

L denotes Paper09_MatrixFact.lean (12,423 lines, SHA-256 `687ac6b3e84c84e8227f3156bde72aa55cff66115819c8fe7cecdf651fa55b3d`). T denotes prob11_book.tex (1,404 lines, SHA-256 `ae8e2521719ffae58c95935bf8064b175e1aa5320584f2d45982f355a5416ad6`).

## Trust base — PASS

- `lake env lean DPTheory/Papers/Paper09_MatrixFact.lean` exited 0 with zero errors and zero warnings. There were 78 selected axiom prints. The final gate at L12395–12423 checked 1,049 declarations. No commands follow it.
- I compiled a byte-checked copy under /tmp as Audit, with a second diagnostic command appended. The count was unchanged. Separately, I imported the compiled module, enumerated its module data, and traversed types and bodies via `ConstantInfo.getUsedConstantsAsSet`, without relying on `collectAxioms` or its cache. I found 957 theorem entries, 89 definitions, and the CausalRealization inductive, constructor and recursor. The 1,049 roots reached 60,344 distinct constants. The complete axiom union was **{propext, Classical.choice, Quot.sound}**.
- A source scan excluding comments and strings found no sorry, admit, native_decide, custom axiom, unsafe, partial, opaque, implemented_by or extern commands. The module inspection found no custom axioms, opaque declarations, unsafe flags, implementation overrides or externs. Three generated helpers for stateRecursion, stateRecursionLin and statePropagateLin have suffix `._unsafe_rec` and **isPartial = true, isUnsafe = false**. No user partial definitions exist. The gate's printed “zero partial” should say “zero user partial”. Its internal-name and constructor exceptions are broader than a literal zero count.
- I used ordinary Lean elaboration and kernel checking plus dependency inspection. No full-Mathlib leanchecker replay was run.

## Findings requiring revision

1. **Qualify “full” Theorem 5** (L78–81, 7838–7881 against T707–721). The real-coefficient analytic result is substantive. It does not formalize complex matrices, McMillan degree, the implication from degree to finite state for arbitrary rational filters, or the rational continuation clause for the workload. It gives the relative bound on the complement. The BLT applications separately prove the necessary bound on the left factor. Call this the real-coefficient analytic version and list the missing degree and complex cases in Scope.
2. **State the BLT budgets and numerical claims as proved** (L84–94, 112–116, 10572–80, 10866–90, 11004–20, 11044–55 against T449–474, 1190–96). Use “at most” for actual poles. The index set counts terms. Zero weights and repeated locations are allowed. For example, with T = 2 and β = 1/8 the clipped breakpoints are 0, β, β. The second angle difference vanishes, leaving one active term in two slots. This is valid for the paper's upper bound. The general construction gives 70000. The paper gives a universal constant below 12. The special-case statements give **two separate** bounds on cost, ≤ 12 H and ≤ 39 γ_F. L10872 prints the stronger chain 12 H ≤ 39 γ_F, which does not follow from these conclusions or the stated lower bound (12√(1+π²) > 39). The proof actually gets 11 H and uses √(1+π²) ≤ 3.4, enough for 37.4 γ_F. Export those tighter bounds or correct the docstring. Avoid “sharp” as an optimality claim. The window result gives 12 H_w and omits the paper's constant below 8 and explicit comparison to γ₂(W).
3. **Describe Theorem 3 as a quantitative separation** (L50–57, 126–130, 3413, 3529, 3588, 3681 against T353–397). Scope acknowledges the missing matching lower bound. Also distinguish the finite inequalities from the exact prefix-block norm equalities, additive O(1) statement for the square root, and asymptotic corollaries. The fixed-matrix theorem assumes the floor is positive and 4r ≤ T and quantifies over 2s ≤ r. It does not prove eventual growth relative to every polylogarithm or a matching state upper bound. The separation itself stands.

## Round-1 disposition and proof checks

### P0-1 and P1-1 — positive BLTs

The missing mathematics is now present at the level of constant-factor optimality. L7315–7499 implements direct feedthrough c∞ + Σv, diagonal transition λ, input vλ and all-ones readout. The internal state stores the past contributions with exponent equal to the time lag. Its endpoint dimensions are zero. The resulting realization proves causality and both state and rank upper bounds, without assuming stability or minimality of this realization.

L8281 takes an arbitrary finite measure on ℝ supported on [0,1] and demands only the first T moments. This includes both endpoints and the zero measure. L8287 derives nonnegativity and antitonicity. L9817–10352 uses K = Nat.clog 2 T, strict interior grid points, the atom at zero and the remaining interval masses, a telescoping square-root approximation, envelope comparison and the integrated bound. The nonzero case proves minimum phase and invokes Theorem 5 at L10315. L9930 handles a₀ = 0 separately with zero factors. These are singular, so the general conclusion correctly asserts exact multiplication without a universal inverse. For nonzero inputs the proof has an inverse but drops the witness from the exported theorem. All complements are causal by lower Toeplitz form. The same witnesses satisfy the stated state bound, exact product, lower bound and both cost comparisons.

L10497–10864 derives the arcsin quadrature with normalized weights, minimum phase and the integrated error estimate using the dyadic bound at L10753. L10956 and L11141 invoke the full-symbol argument. The EMA range is 0 < β ≤ 1, with β = 1 yielding prefix sums and complement state ≤ 2⌈log₂ T⌉ + 1. β = 0 belongs to the general result. The window construction uses w for the grid and harmonic sum, T for the truncation, and works through w = T. The bound is for the noise correlator alone.

### P0-2 — spectral envelope

L7853 takes the actual finite workload symbol, both sides of the envelope for L, holomorphy past the closed disk, nonvanishing there on the unit disk, and an absolutely summable real coefficient expansion. The envelope is interval-integrable on [0,2π]. There is no assumed bound on an unknown complement. L7915–8142 expands the analytic quotient A_T(z)/L(z), identifies convolution coefficients and proves reality through order T−1. It constructs a two-sided inverse and proves R_T = L_inv A_T and s(R_T) ≤ s(L_T) + s(A_T) by inverse rank preservation and subadditivity. L7613 and L8144–8274 bound both truncated coefficient energies by normalized full-circle integrals, giving the H² argument internally and the envelope cost in the conclusion. The old truncated-polynomial lemma has its own accurate name. Round 1's truncation counterexample no longer attacks the theorem.

### P1-2 — unconstrained versus streaming

L203–210 and L1456–67 take infima over all finite exact factors. Mode II quantifies over input times, requires causal L with the state budget, and leaves R free. Nonnegative costs and the identity left factor at state zero avoid empty or unbounded infima. The convolution identity and L3314 give an actual square root. L3413 bounds its cost by 1 + ½ ln(⌊(T−1)/r⌋ + 1). L3529 uses T₀ = 2r⌊T/(2r)⌋, retaining √(T₀/T) in the Frobenius estimate. L3588 requires 1 ≤ s and 8s ≤ T and gives respective lower constants 1/(4√2) and 1/(8√2) times √(T/s). L3681 chooses r independently of s and simultaneously obtains ¼ and ⅛ times √(T/r). These are genuine finite bounds even off the divisibility grid.

### P1-3 — released mechanism and privacy

L11180–11238 uses unit single-entry adjacency, independent Gaussians of variance v, and pushforward by L. L11258 is variance of centered noise. L11273, L11339 and L11391 integrate the actual release law, including square integrability, giving v times row energy, v times total Frobenius energy, and maximum and average MSE identities. The center is LR x. For an approximate factorization, error against A x also includes bias.

L11686 proves measurable-map data processing for probability laws and orders greater than one, with separate singular and infinite cases. L11858 gives sufficiency. L11968–12110 takes privacy of the release, recovers QᵀR by postprocessing with a left inverse of LQ and uses Gaussian orthogonal invariance. The witness QQᵀR preserves LR and has the required sensitivity. The public result states existence of a calibrated equivalent encoder, not privacy of the original encoder. L12152 forces LR = 0 at zero variance, as required even for nontrivial nullspaces. L12196 and L12253 use release privacy for every nonnegative variance and positive ρ. Both metrics are present, with exact monotone workload in the first theorem and separate bias penalties in the interleaved theorem.

### P1-4 and P1-5 — hierarchy and appendices

L3802–3818 selects the lower-left repeated identity blocks. The proof constructs factors with r channels at B r and proves γ₂ = 1, γ_F = 1/√2 and both positive-part lower bounds for every s. Attainment is internal to the proof. The Schur–Horn upper bound and universal matrix remain explicitly excluded.

The hierarchy is now numbered 7. L4477–4933 covers banded inclusion, strict examples, both non-inclusions via identity pairs, zero-state strict cost separation, MIMO and SISO witnesses, and both conditional inverse embeddings. Those embeddings conclude rank inequalities. Interpreting them as state bounds uses causal A. L4939 and L5130 give both Part A constants, including the extra 1/√2 on the R side. L5351 and L5985 give the Part B bias barrier, and L11044 supplies the Mode-II construction. The file does not package every endpoint equality or every positive-state cost regime as a strict-inclusion theorem. The header specifically identifies the zero-state cost case. L108–130 discloses the omissions of A.1, the balance of Theorem 6, Theorems 8 and 10, John's lemma and the continuous nonlinear lower bound. Theorem 9 is present at the weaker constant above.

### All eight P2 items

| Round 1 | Round 2 |
|---|---|
| 1 | L807 warns about the noncausal empty-infimum value. Causality guards the state equivalence. |
| 2 | L2665, 3766 and 5985 supply state-dimension forms via Theorem 1. |
| 3 | L2629 assembles “Moreover” and the binary-stream implication for any uniform nonnegative bound. The interleaved statements use the stronger row-sum version. |
| 4 | L6671 disclaims sharp asymptotics. See the separate upper-bound wording issue above. |
| 5 | L8281–8315 defines and proves the measure implication and endpoint examples. |
| 6 | L7853 now uses Theorem 5. |
| 7 | The gate checks partial declarations. Default-build integration remains deferred. The project root does not import this paper and the default target is DPTheory. Continue invoking the file directly. |
| 8 | L12152 and the two final bounds handle v = 0 separately. Positive variance is still required by the projection lemma. |

## Adversarial probes — PASS

The scratch suite compiled with zero errors and warnings. It accepts δ₀ and the zero measure, rejects the increasing sequence (0,1), and extracts a one-state exact P₂ factorization from the general CM theorem. It checks W at T = 7, w = 2 with state ≤ 2 and cost ≤ 18, collapses a two-slot filter to a constant symbol, and instantiates Theorem 5 with nonzero A and L = M = 1. It also proves a strict positive-state block separation at B = 5, r = 2, s = 1, a positive Frobenius bound at T = 9, and the fixed-matrix corollary at T = 16, r = 4, s = 2.

I reused Round 1's L = [1 0], R = [1 100]ᵀ and encoder rejection proof. At v = 1, ρ = ½ the new probes prove release privacy by equality in law with R′ = [1 0]ᵀ, apply the projected-encoder result and the monotone release lower bound, and rule out release privacy at v = 0, ρ = 1. This directly exercises the previously excluded case.

<details>
<summary>Reproducible scratch checks</summary>

From the lean-dp root, place the two Lean blocks below in a fresh temporary directory as Walk.lean and Probes.lean. A plain source copy suffices for reproduction because the extra diagnostic command used in the audit contributes no declarations.

```bash
export PATH="$HOME/.elan/bin:$PATH"
d="${TMP_AUDIT_DIR:?Set TMP_AUDIT_DIR to the fresh directory containing the two blocks}"
cp DPTheory/Papers/Paper09_MatrixFact.lean "$d/Audit.lean"
lake env lean -j1 -R "$d" -o "$d/Audit.olean" "$d/Audit.lean"
export LEAN_PATH="$d:$(lake env printenv LEAN_PATH)"
lean -j1 "$d/Walk.lean"
lean -j1 "$d/Probes.lean"
```

**Walk.lean**

```lean
import Lean
import Audit
open Lean Elab Command
set_option maxHeartbeats 0 in
run_cmd do
  let e ← getEnv
  let some idx := e.getModuleIdx? `Audit | throwError "module missing"
  let roots := e.header.moduleData[idx.toNat]!.constants
  let mut todo := roots.map (·.name)
  let mut visited : NameSet := {}
  let mut axs : NameSet := {}
  let mut thms : Nat := 0
  let mut defs : Nat := 0
  for i in roots do
    let n := i.name
    if i.isUnsafe || i.isPartial || (Lean.Compiler.getImplementedBy? e n).isSome || Lean.isExtern e n then
      logInfo m!"FLAG {n} unsafe={i.isUnsafe} partial={i.isPartial} impl={Lean.Compiler.getImplementedBy? e n} extern={Lean.isExtern e n}"
    match i with
    | .axiomInfo _ | .opaqueInfo _ => throwError "bad {n}"
    | .thmInfo _ => thms := thms + 1
    | .defnInfo _ => defs := defs + 1
    | _ => logInfo m!"other {n}"
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if visited.contains n then continue
    visited := visited.insert n
    let some i := e.find? n | throwError "missing {n}"
    if let .axiomInfo _ := i then axs := axs.insert n
    for dep in i.getUsedConstantsAsSet do
      if !visited.contains dep then todo := todo.push dep
  logInfo m!"roots={roots.size} thms={thms} defs={defs} visited={visited.toList.length} axioms={axs.toList}"

```

**Probes.lean**

```lean
import Audit
open Matrix MeasureTheory ProbabilityTheory DPTheory DPTheory.Paper09
open scoped NNReal ENNReal
noncomputable section

-- Positive, zero and excluded moments.
example : IsCompletelyMonotone 2 (fun k => (0 : ℝ)^k) :=
  isCompletelyMonotone_expDecay 2 le_rfl zero_le_one
example : IsCompletelyMonotone 2 (fun _ => 0) :=
  ⟨0, inferInstance, by simp, fun _ _ => by simp⟩
example : ¬ IsCompletelyMonotone 2 (fun k => (k : ℝ)) := by
  intro h
  have hh := (isCompletelyMonotone_nonneg_antitone h).2 0 (by decide)
  norm_num at hh
example : ∃ L R : Matrix (Fin 2) (Fin 2) ℝ, L * R = prefixSum 2 ∧ minStateDim L id id ≤ 1 := by
  obtain ⟨c,v,l,r,_,_,_,_,hs,_,he,_⟩ := theorem4_cm_blt_positive (by decide : 2 ≤ 2) _ (isCompletelyMonotone_prefixSum 2)
  exact ⟨_,_,he,hs.trans (by decide)⟩
example : ∃ L R : Matrix (Fin 7) (Fin 7) ℝ, L * R = slidingWindow 7 2 ∧ minStateDim L id id ≤ 2 ∧ costInf L R ≤ 18 := by
  obtain ⟨v,l,r,_,_,_,hs,he,hc⟩ := theorem9_slidingWindow_blt (by decide : 2 ≤ 2) (by decide : 2 ≤ 7)
  refine ⟨_,_,he,hs.trans (by decide),hc.trans ?_⟩
  norm_num [Fin.sum_univ_two]
-- Two admissible slots need not give two actual poles.
example : bltSymbol 1 (fun _ : Fin 2 => 0) (fun _ => 1/4) = fun _ => 1 := by
  funext z
  simp [bltSymbol]
-- Theorem 5, actual nonzero A, L=1 and M=1.
example : ∃ r : ℕ → ℝ, lowerToeplitz 1 (bltImpulse 1 (fun _ : Fin 0 => 0) (fun _ => 0)) *
    lowerToeplitz 1 r = lowerToeplitz 1 (fun _ => 1) := by
  let v : Fin 0 → ℝ := fun _ => 0
  have hs := bltSymbol_hasSum_and_summable 1 v v (fun j => Fin.elim0 j)
  have h := theorem5_asymmetric_spectral_envelope (T := 1) (fun _ => 1) (bltImpulse 1 v v)
    (bltSymbol 1 v v) (by norm_num : (1:ℝ) < 2)
    (by rw [show bltSymbol 1 v v = fun _ => 1 by funext z; simp [bltSymbol]]; exact differentiableOn_const _) (by simp [bltSymbol]) hs.1 hs.2
    (fun _ => 1) intervalIntegrable_const (fun _ _ => zero_le_one)
    zero_le_one zero_lt_one zero_le_one (by simp [Finset.univ_unique])
    (by simp [bltSymbol]) (by simp [bltSymbol])
  obtain ⟨r,he,_⟩ := h
  exact ⟨r,he⟩
-- Strict separation at positive s.
example : gamma2 (blockLowerTri 5 2) < gamma2State 1 (blockLowerTri 5 2) := by
  obtain ⟨h,_,hl,_⟩ := theorem6_part1_block_exact_and_lower (s := 1) (by decide : 0 < 5) (by decide : 0 < 2)
  rw [h]
  refine lt_of_lt_of_le ?_ hl
  norm_num
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5), Real.sqrt_nonneg (5:ℝ)]
example : 0 < gammaFState 1 (interleavedPrefixSum 9 2) := by
  have h := (theorem3_corollary_r_eq_2s (T := 9) (s := 1) (by decide) (by decide)).2.2
  exact lt_of_lt_of_le (by positivity) h
noncomputable def Lc : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
noncomputable def Rc : Matrix (Fin 2) (Fin 1) ℝ := !![1; 100]
noncomputable def Rc' : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
theorem probeC_encoder_not : ¬ ZCDP (dpMFEncoderMech Rc 1) SingleEntryAdj (1 / 2) := by
  intro h
  have h1 := dpMFEncoderMech_zcdp_tight Rc one_ne_zero (by norm_num) h
  have h2 := colNormSq_le_normOneToTwo_sq Rc 0
  have h3 : colNormSq Rc 0 = 10001 := by simp [colNormSq, Rc, Fin.sum_univ_two]; norm_num
  rw [h3] at h2
  have h4 : (normOneToTwo Rc) ^ 2 ≤ 1 := by simpa using h1
  linarith
theorem releaseOK : ZCDP (dpMFReleaseMech Lc Rc 1) SingleEntryAdj (1 / 2) := by
  have he : Lc * Rc = Lc * Rc' := by
    ext i j
    fin_cases i
    fin_cases j
    simp [Lc, Rc, Rc', Matrix.mul_apply, Fin.sum_univ_two]
  have hm : dpMFReleaseMech Lc Rc 1 = dpMFReleaseMech Lc Rc' 1 := by
    funext x
    rw [dpMFReleaseMech_eq_shift, dpMFReleaseMech_eq_shift, he]
  rw [hm]
  refine (dpMFReleaseMech_probZCDP_of_encoder Lc Rc' one_ne_zero (by norm_num) ?_).2.2
  have : normOneToTwo Rc' = 1 := by
    simp [normOneToTwo, colNormSq, Rc', Fin.sum_univ_two, Finset.univ_unique]
  rw [this]
  norm_num
example : ∃ R', Lc * R' = Lc * Rc ∧ (normOneToTwo R')^2 / (2 * (1/2)) ≤ (1 : ℝ) :=
  dpMFReleaseMech_zcdp_exists_projected_encoder Lc Rc one_ne_zero (by norm_num) releaseOK
example : ¬ ZCDP (dpMFReleaseMech Lc Rc 0) SingleEntryAdj 1 := by
  intro h
  have hh := congrFun (congrFun (dpMFReleaseMech_zcdp_zero_var Lc Rc h) 0) 0
  norm_num [Lc, Rc, Matrix.mul_apply, Fin.sum_univ_two] at hh
#print axioms releaseOK

-- Nonvacuous simultaneous corollary at the threshold T=16.
example : 0 < gamma2State 2 (interleavedPrefixSum 16 4) := by
  have hr : Nat.floor ((2:ℝ) ^ Real.sqrt (Real.log ((16:ℕ):ℝ) / Real.log 2)) = 4 := by
    push_cast
    have hl : Real.log (16:ℝ) / Real.log 2 = 4 := by
      rw [show (16:ℝ) = 2^4 by norm_num, Real.log_pow]
      have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
      field_simp
      norm_num
    rw [hl, show Real.sqrt 4 = 2 by rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num, show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have h := theorem3_corollary_single_matrix (T := 16) (by rw [hr]; decide) (by rw [hr])
  rw [hr] at h
  exact lt_of_lt_of_le (by positivity) (h.2 2 (by decide)).1
example : harmonicWeight 1 (fun _ => 1) / Real.sqrt (2 * (1/2) * (1 + Real.pi ^ 2)) ≤
    calibratedFrobRMSE Lc 1 := by
  have he : Lc * Rc = lowerToeplitz 1 (fun _ => 1) := by
    ext i j
    fin_cases i
    fin_cases j
    simp [Lc, Rc, lowerToeplitz, Matrix.mul_apply, Fin.sum_univ_two]
  exact (dpMF_zcdp_monotone_lower_bound (by decide) _ (fun _ _ => zero_le_one)
    (fun _ _ => le_rfl) Lc Rc he (by norm_num) releaseOK).1

```

</details>
