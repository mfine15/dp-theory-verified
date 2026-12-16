/-
Copyright (c) 2026 DPTheory Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DPTheory
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Data.Nat.Log
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
meta import Lean.Util.CollectAxioms

/-!
# Paper 2: From `n^{1/6}` to `n^{1/4}` — Variance-Only Predictor & Matching Barriers

Formalization in Lean 4 on top of `DPTheory` of the main mathematical theorems and components of:
**"From `n^{1/6}` to `n^{1/4}`: A Variance-Only Predictor for Two-Party CDP Inner Product and
Its Matching Barrier"** (`sources/prob17_book.tex`, DP Open Problem #17).

## Formalization Scope Table

| Paper Result (`prob17_book.tex`) | Lean Formalization | Scope / Exclusions |
|---|---|---|
| **Theorem 2.1 (Theorem 1)** — Randomized-Threshold Predictor (`s` & `s = 2n`) | `theorem1_randomized_threshold_predictor`, `theorem1_specialization_2n`, `OracleTree`, `alg1OracleTree`, `alg1ExecWithTrace`, `alg1ExecWithTrace_replay`, `alg1ExecWithTrace_output_determined_by_trace`, `alg1FairCoinsEquiv` | **Complete** for arbitrary side-information `W : Type*` (`PMF (SignVec n × W)`), arbitrary input-dependent randomized Boolean kernels `F : Mask n → SignVec n → W → PMF Bool` (plus finite-tape corollary), computable integer-numerator comparisons `randThreshDecideInt`, exact fair-coin bijection (`3s(n-1) + ⌈log₂ s⌉` coins), and exact oracle-query tree execution (`alg1OracleTree : OracleTree ... (s * 3)`, executing strictly `3s` oracle calls; `6n` at `s = 2n`, with output determined solely by the `3s` logged responses). Bit-level Turing-machine time on arbitrary `w : W` is outside this algebraic query model. |
| **Fact 1.1 & Section 3 (Eq. (7), Alice contradiction)** | `dp_coordinate_prediction_bound`, `dp_coordinate_prediction_bound_randomized`, `erasure_capacity_from_quarter_root_error`, `erasure_capacity_integer_params_construct`, `alice_security_contradiction_gap` | **Components formalized**: IT Fact 1.1 (deterministic + independent randomized tape via `approxDP_prod_indep_tape`, guarded `n > 0`), constructive integer `(L, E, k)` via truncated Taylor sum proving `1 ≤ k ≤ (1/5000) exp(-ε) √n` and `k ≤ n`, and Alice-security contradiction gap (`γ ≥ 1/(500k)`). Full computational DP ensembles, hybrid/collision argument, Bob's security (App. A.3), and the AWEC-to-OT compiler (App. A.4) are outside scope. |
| **Theorem 4.1 (Theorem 3A)** — Non-Asymptotic `1/√n` Fejér-Kernel Tightness | `fejerKernel_fourier_coeff`, `discLapCharFn_eq`, `discLapCharFn_ge_contLap`, `theorem3A_fejer_tightness_barrier`, `theorem3A_fejer_tightness_bundled` | **Complete discrete witness**: pure `(ε, 0)`-`ProbPureDP` `vecDiscLapMech` (`W : Fin n → ℤ`), masked linear-arithmetic-op distinguisher `fejerDistinguisher`, strict advantage `> min(1/10, ε / (20 √n))`, and direct instantiation of `theorem1_specialization_2n` on the exact infinite-alphabet witness `(Y, W)`. Continuous Laplace Fourier identity, dyadic rounding/clipping (Remark 4.2), and LCL asymptotic constant are separate claims. |
| **Theorem B.2 / Appendix B.3 (Theorem 3B)** — Matching `n^{1/4}` Perturbed-Reveal Barrier | `cPrivAsymJointChannel`, `PerturbedRevealProtocol`, `barrierAliceDetector`, `barrierBobPredictor`, `protocol_alice_adv_lower_bound`, `protocol_bob_success_lower_bound`, `theorem3B_perturbed_reveal_barrier_universal`, `theorem3B_all_revealed_mask_exact` | **Complete universal ideal integer-scale discrete-Laplace barrier (App. B.3, T738–755)**: single coupled channel sending the same `z` to Alice and Bob, `ProbPureDP` marginals (`ε` and `ε/2`), actual channel accuracy `> 1 - δ_acc ≥ 0.999`, universal proof of `p(Γ) + q(Γ) ≥ 1 - η` over **all** `Γ : PerturbedRevealProtocol n` (for `η ∈ (0, 1/2)`, including `m = 0`), requiring the integer floor `⌊ℓ⌋₊ ≥ 4 ln(1/δ_acc) / ε`. The continuous Laplace channel (T640), truncated PPT MPC realization (T756), and direct BSC-to-OT extraction (Prop. B.3) are outside scope. |
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Finset BigOperators
open scoped ENNReal NNReal Real

namespace DPTheory.Papers.Paper02

/-! ### Section 0: Core Types, Boolean Cube, and Finite-Sample Expectations -/

section CoreHelpers

/-- Binary sign vector in `{-1, 1}^n`, encoded as `Fin n → Bool` (`true ↦ 1`, `false ↦ -1`). -/
abbrev SignVec (n : ℕ) := Fin n → Bool

/-- Binary mask vector in `{0, 1}^n`, encoded as `Fin n → Bool`. -/
abbrev Mask (n : ℕ) := Fin n → Bool

/-- Integer sign `true ↦ 1`, `false ↦ -1`. -/
def signInt (b : Bool) : ℤ := if b then 1 else -1

/-- Real sign `true ↦ 1`, `false ↦ -1`. -/
def signReal (b : Bool) : ℝ := if b then 1 else -1

/-- Real indicator of a boolean `true ↦ 1`, `false ↦ 0`. -/
def boolToReal (b : Bool) : ℝ := if b then 1 else 0

@[simp] lemma signInt_true : signInt true = 1 := rfl
@[simp] lemma signInt_false : signInt false = -1 := rfl
@[simp] lemma signInt_not (b : Bool) : signInt (!b) = -signInt b := by cases b <;> rfl
@[simp] lemma signInt_mul_self (b : Bool) : signInt b * signInt b = 1 := by cases b <;> rfl
lemma signInt_cast (b : Bool) : (signInt b : ℝ) = signReal b := by cases b <;> simp [signInt, signReal]

@[simp] lemma signReal_true : signReal true = 1 := rfl
@[simp] lemma signReal_false : signReal false = -1 := rfl
@[simp] lemma signReal_not (b : Bool) : signReal (!b) = -signReal b := by cases b <;> norm_num [signReal]
@[simp] lemma signReal_sq (b : Bool) : signReal b ^ 2 = 1 := by cases b <;> norm_num [signReal]

lemma boolToReal_mem_Icc (b : Bool) : boolToReal b ∈ Icc (0 : ℝ) 1 := by
  cases b <;> simp [boolToReal]

/-- Flip coordinate `i` of a sign vector `z` (`z^{(i)}`). -/
def flipCoord {n : ℕ} (z : SignVec n) (i : Fin n) : SignVec n :=
  Function.update z i (!(z i))

/-- Overwrite coordinate `i` of `z` with `b` (`z^b`). -/
def setCoord {n : ℕ} (z : SignVec n) (i : Fin n) (b : Bool) : SignVec n :=
  Function.update z i b

@[simp] lemma flipCoord_apply_self {n : ℕ} (z : SignVec n) (i : Fin n) :
    flipCoord z i i = !(z i) := by
  simp [flipCoord]

lemma flipCoord_apply_ne {n : ℕ} (z : SignVec n) {i j : Fin n} (h : j ≠ i) :
    flipCoord z i j = z j := by
  simp [flipCoord, Function.update_of_ne h]

@[simp] lemma flipCoord_involutive {n : ℕ} (i : Fin n) :
    Function.Involutive (fun z : SignVec n => flipCoord z i) := by
  intro z
  funext j
  by_cases h : j = i
  · subst h; simp [flipCoord]
  · simp [flipCoord, Function.update_of_ne h]

@[simp] lemma setCoord_self {n : ℕ} (z : SignVec n) (i : Fin n) :
    setCoord z i (z i) = z := by
  funext j
  by_cases h : j = i
  · subst h; simp [setCoord]
  · simp [setCoord, Function.update_of_ne h]

@[simp] lemma setCoord_not {n : ℕ} (z : SignVec n) (i : Fin n) :
    setCoord z i (!(z i)) = flipCoord z i := rfl

lemma setCoord_eq_of_ne {n : ℕ} {z z' : SignVec n} {i : Fin n} (b : Bool)
    (h : ∀ j, j ≠ i → z j = z' j) : setCoord z i b = setCoord z' i b := by
  funext j
  by_cases hji : j = i
  · subst hji; simp [setCoord]
  · simp [setCoord, Function.update_of_ne hji, h j hji]

lemma hammingAdj_flipCoord {n : ℕ} (z : SignVec n) (i : Fin n) :
    HammingAdj z (flipCoord z i) :=
  hammingAdj_update z i (!(z i))

/-- Hamming weight `|r|` of a mask `r : Mask n`. -/
def maskWeight {n : ℕ} (r : Mask n) : ℕ :=
  (Finset.univ.filter (fun j : Fin n => r j = true)).card

/-- Integer inner product `⟨x, y⟩ = ∑ j, sign(x_j) * sign(y_j)`. -/
def innerProdInt {n : ℕ} (x y : SignVec n) : ℤ :=
  ∑ j : Fin n, signInt (x j) * signInt (y j)

/-- Masked inner product `⟨w_r, z_r⟩ = ∑_{j : r_j = 1} w_j * sign(z_j)`. -/
def maskedInnerProdInt {n : ℕ} (r : Mask n) (w : Fin n → ℤ) (z : SignVec n) : ℤ :=
  ∑ j : Fin n, if r j then w j * signInt (z j) else 0

/-- An oracle `F(r, z, w, ω)` respects the mask `r` if its value depends on `z` only on
coordinates where `r j = true` (capturing `F(r, z_r, w)`). -/
def RespectsMask {n : ℕ} {W Ω : Type*}
    (F : Mask n → SignVec n → W → Ω → Bool) : Prop :=
  ∀ r z z' w ω, (∀ j, r j = true → z j = z' j) → F r z w ω = F r z' w ω

/-- Uniform average of `f : A → ℝ` over a finite type `A`.
By Lean's totalized real division (`x / 0 = 0`), this returns `0` if `A` is empty; all
probabilistic theorems guard nonemptiness explicitly (`hn : 0 < n`, `[Nonempty _]`, etc.). -/
noncomputable def cubeAvg {A : Type*} [Fintype A] (f : A → ℝ) : ℝ :=
  (∑ a : A, f a) / (Fintype.card A : ℝ)

/-- Uniform variance of `f : A → ℝ` over a finite type `A`. -/
noncomputable def cubeVar {A : Type*} [Fintype A] (f : A → ℝ) : ℝ :=
  cubeAvg (fun a => (f a - cubeAvg f) ^ 2)

lemma cubeAvg_const {A : Type*} [Fintype A] [Nonempty A] (c : ℝ) :
    cubeAvg (fun _ : A => c) = c := by
  unfold cubeAvg
  have hc : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [hc]

lemma cubeAvg_add {A : Type*} [Fintype A] (f g : A → ℝ) :
    cubeAvg (fun a => f a + g a) = cubeAvg f + cubeAvg g := by
  unfold cubeAvg
  rw [Finset.sum_add_distrib, add_div]

lemma cubeAvg_sub {A : Type*} [Fintype A] (f g : A → ℝ) :
    cubeAvg (fun a => f a - g a) = cubeAvg f - cubeAvg g := by
  unfold cubeAvg
  rw [Finset.sum_sub_distrib, sub_div]

lemma cubeAvg_mul_left {A : Type*} [Fintype A] (c : ℝ) (f : A → ℝ) :
    cubeAvg (fun a => c * f a) = c * cubeAvg f := by
  unfold cubeAvg
  rw [← Finset.mul_sum, mul_div_assoc]

lemma cubeAvg_le_cubeAvg {A : Type*} [Fintype A] {f g : A → ℝ} (h : ∀ a, f a ≤ g a) :
    cubeAvg f ≤ cubeAvg g := by
  unfold cubeAvg
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => h a) (Nat.cast_nonneg _)

lemma cubeAvg_nonneg {A : Type*} [Fintype A] {f : A → ℝ} (h : ∀ a, 0 ≤ f a) :
    0 ≤ cubeAvg f := by
  unfold cubeAvg
  exact div_nonneg (Finset.sum_nonneg fun a _ => h a) (Nat.cast_nonneg _)

lemma abs_cubeAvg_le {A : Type*} [Fintype A] (f : A → ℝ) :
    |cubeAvg f| ≤ cubeAvg (fun a => |f a|) := by
  unfold cubeAvg
  rw [abs_div, abs_of_nonneg (a := (Fintype.card A : ℝ)) (Nat.cast_nonneg _)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

lemma cubeAvg_congr_equiv {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B) (f : B → ℝ) :
    cubeAvg (fun a => f (e a)) = cubeAvg f := by
  unfold cubeAvg
  rw [Fintype.card_congr e, Fintype.sum_equiv e _ _ (fun _ => rfl)]

lemma cubeAvg_prod {A B : Type*} [Fintype A] [Fintype B] (f : A × B → ℝ) :
    cubeAvg f = cubeAvg (fun a => cubeAvg (fun b => f (a, b))) := by
  unfold cubeAvg
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  simp only [← Finset.sum_div, div_div, mul_comm]

lemma cubeAvg_prod_left {A B : Type*} [Fintype A] [Fintype B] [Nonempty B] (f : A → ℝ) :
    cubeAvg (fun p : A × B => f p.1) = cubeAvg f := by
  rw [cubeAvg_prod]
  simp [cubeAvg_const]

lemma cubeAvg_prod_right {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] (g : B → ℝ) :
    cubeAvg (fun p : A × B => g p.2) = cubeAvg g := by
  rw [cubeAvg_prod]
  exact cubeAvg_const (cubeAvg g)

lemma cubeAvg_prod_mul {A B : Type*} [Fintype A] [Fintype B] (f : A → ℝ) (g : B → ℝ) :
    cubeAvg (fun p : A × B => f p.1 * g p.2) = cubeAvg f * cubeAvg g := by
  rw [cubeAvg_prod]
  simp_rw [cubeAvg_mul_left]
  unfold cubeAvg
  rw [← Finset.sum_mul, div_mul_eq_mul_div, mul_div_assoc]

lemma cubeVar_nonneg {A : Type*} [Fintype A] (f : A → ℝ) : 0 ≤ cubeVar f :=
  cubeAvg_nonneg fun _ => sq_nonneg _

lemma cubeVar_eq_avg_sq_sub_sq_avg {A : Type*} [Fintype A] [Nonempty A] (f : A → ℝ) :
    cubeVar f = cubeAvg (fun a => f a ^ 2) - (cubeAvg f) ^ 2 := by
  unfold cubeVar
  have hexp : (fun a => (f a - cubeAvg f) ^ 2) =
      fun a => f a ^ 2 - 2 * cubeAvg f * f a + (cubeAvg f) ^ 2 := by
    funext a; ring
  rw [hexp, cubeAvg_add, cubeAvg_sub, cubeAvg_mul_left, cubeAvg_const]
  ring

/-- Cauchy–Schwarz / Jensen for squares on uniform finite averages: `(E[f])^2 ≤ E[f^2]`. -/
lemma sq_cubeAvg_le_cubeAvg_sq {A : Type*} [Fintype A] [Nonempty A] (f : A → ℝ) :
    (cubeAvg f) ^ 2 ≤ cubeAvg (fun a => f a ^ 2) := by
  have h := cubeVar_nonneg f
  rw [cubeVar_eq_avg_sq_sub_sq_avg] at h
  linarith

/-- Popoviciu's inequality for `[0, 1]`-valued functions: `Var(f) ≤ 1 / 4`. -/
lemma cubeVar_le_quarter_of_mem_Icc {A : Type*} [Fintype A] [Nonempty A]
    {f : A → ℝ} (hf : ∀ a, f a ∈ Icc (0 : ℝ) 1) :
    cubeVar f ≤ 1 / 4 := by
  rw [cubeVar_eq_avg_sq_sub_sq_avg]
  have hsq : cubeAvg (fun a => f a ^ 2) ≤ cubeAvg f := by
    refine cubeAvg_le_cubeAvg fun a => ?_
    have h0 := (hf a).1
    have h1 := (hf a).2
    nlinarith
  nlinarith [sq_nonneg (cubeAvg f - 1 / 2)]

/-- Splitting off coordinate `ℓ` from `Fin (s' + 1) → A`. -/
def piFinSuccAboveEquiv {s' : ℕ} {A : Type*} (ℓ : Fin (s' + 1)) :
    (Fin (s' + 1) → A) ≃ A × (Fin s' → A) where
  toFun a := (a ℓ, fun j => a (ℓ.succAbove j))
  invFun p := Fin.insertNth ℓ p.1 p.2
  left_inv a := by
    funext k
    refine Fin.succAboveCases ℓ (by simp) (fun j => by simp) k
  right_inv p := by
    ext
    · simp
    · simp

/-- Weighted-sum expectation over `s` i.i.d. uniform draws from `A`. -/
lemma cubeAvg_pi_eval {s : ℕ} {A : Type*} [Fintype A] [Nonempty A]
    (ℓ : Fin s) (f : A → ℝ) :
    cubeAvg (fun a : Fin s → A => f (a ℓ)) = cubeAvg f := by
  cases s with
  | zero => exact ℓ.elim0
  | succ s' =>
    let e := piFinSuccAboveEquiv (A := A) ℓ
    have h := cubeAvg_congr_equiv e.symm (fun a : Fin (s' + 1) → A => f (a ℓ))
    rw [← h]
    have hfun : (fun p : A × (Fin s' → A) => f (e.symm p ℓ)) = fun p => f p.1 := by
      funext p
      simp [e, piFinSuccAboveEquiv]
    rw [hfun]
    exact cubeAvg_prod_left f

/-- Off-diagonal factorization over `s` i.i.d. uniform draws from `A`. -/
lemma cubeAvg_pi_mul_ne {s : ℕ} {A : Type*} [Fintype A] [Nonempty A]
    {ℓ₁ ℓ₂ : Fin s} (hne : ℓ₁ ≠ ℓ₂) (f g : A → ℝ) :
    cubeAvg (fun a : Fin s → A => f (a ℓ₁) * g (a ℓ₂)) = cubeAvg f * cubeAvg g := by
  cases s with
  | zero => exact ℓ₁.elim0
  | succ s' =>
    let e := piFinSuccAboveEquiv (A := A) ℓ₁
    have h := cubeAvg_congr_equiv e.symm (fun a : Fin (s' + 1) → A => f (a ℓ₁) * g (a ℓ₂))
    rw [← h]
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne.symm
    have hfun : (fun p : A × (Fin s' → A) => f (e.symm p ℓ₁) * g (e.symm p ℓ₂)) =
        fun p => f p.1 * g (p.2 j) := by
      funext p
      have h1 : e.symm p ℓ₁ = p.1 := by simp [e, piFinSuccAboveEquiv]
      have h2 : e.symm p ℓ₂ = p.2 j := by
        rw [← hj]
        simp [e, piFinSuccAboveEquiv]
      rw [h1, h2]
    rw [hfun, cubeAvg_prod_mul f (fun q : Fin s' → A => g (q j)), cubeAvg_pi_eval j g]

/-- Linearity of `cubeAvg` over finite sums. -/
lemma cubeAvg_finset_sum {ι A : Type*} [Fintype A] (S : Finset ι) (f : ι → A → ℝ) :
    cubeAvg (fun a => ∑ i ∈ S, f i a) = ∑ i ∈ S, cubeAvg (f i) := by
  unfold cubeAvg
  rw [Finset.sum_comm, Finset.sum_div]

/-- Exact expectation of a weighted linear combination of `s` i.i.d. uniform draws. -/
lemma cubeAvg_weightedSum {s : ℕ} {A : Type*} [Fintype A] [Nonempty A]
    (θ : Fin s → ℝ) (f : A → ℝ) :
    cubeAvg (fun a : Fin s → A => ∑ ℓ : Fin s, θ ℓ * f (a ℓ)) =
      (∑ ℓ : Fin s, θ ℓ) * cubeAvg f := by
  rw [cubeAvg_finset_sum]
  simp_rw [cubeAvg_mul_left, cubeAvg_pi_eval, ← Finset.sum_mul]

/-- Exact variance of a weighted linear combination of `s` i.i.d. uniform draws. -/
lemma cubeVar_weightedSum {s : ℕ} {A : Type*} [Fintype A] [Nonempty A]
    (θ : Fin s → ℝ) (f : A → ℝ) :
    cubeVar (fun a : Fin s → A => ∑ ℓ : Fin s, θ ℓ * f (a ℓ)) =
      (∑ ℓ : Fin s, (θ ℓ) ^ 2) * cubeVar f := by
  unfold cubeVar
  rw [cubeAvg_weightedSum]
  set μ := cubeAvg f
  have hdiff : ∀ a : Fin s → A,
      (∑ ℓ : Fin s, θ ℓ * f (a ℓ)) - (∑ ℓ : Fin s, θ ℓ) * μ =
        ∑ ℓ : Fin s, θ ℓ * (f (a ℓ) - μ) := by
    intro a
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ℓ _ => by ring
  have hinner : ∀ ℓ₁ : Fin s,
      cubeAvg (fun a : Fin s → A => ∑ ℓ₂ : Fin s, (θ ℓ₁ * (f (a ℓ₁) - μ)) * (θ ℓ₂ * (f (a ℓ₂) - μ))) =
        (θ ℓ₁) ^ 2 * cubeAvg (fun x : A => (f x - μ) ^ 2) := by
    intro ℓ₁
    rw [cubeAvg_finset_sum]
    rw [Finset.sum_eq_single ℓ₁]
    · have hterm : (fun a : Fin s → A => (θ ℓ₁ * (f (a ℓ₁) - μ)) * (θ ℓ₁ * (f (a ℓ₁) - μ))) =
          fun a => (θ ℓ₁) ^ 2 * (f (a ℓ₁) - μ) ^ 2 := by
        funext a; ring
      rw [hterm, cubeAvg_mul_left, cubeAvg_pi_eval ℓ₁ (fun x => (f x - μ) ^ 2)]
    · intro ℓ₂ _ hne
      have hterm : (fun a : Fin s → A => (θ ℓ₁ * (f (a ℓ₁) - μ)) * (θ ℓ₂ * (f (a ℓ₂) - μ))) =
          fun a => (θ ℓ₁ * θ ℓ₂) * ((f (a ℓ₁) - μ) * (f (a ℓ₂) - μ)) := by
        funext a; ring
      rw [hterm, cubeAvg_mul_left, cubeAvg_pi_mul_ne hne.symm (fun x => f x - μ) (fun x => f x - μ)]
      have hzero : cubeAvg (fun x : A => f x - μ) = 0 := by
        rw [cubeAvg_sub, cubeAvg_const]; simp [μ]
      rw [hzero, mul_zero, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hlhs : cubeAvg (fun a : Fin s → A => ((∑ ℓ : Fin s, θ ℓ * f (a ℓ)) - (∑ ℓ : Fin s, θ ℓ) * μ) ^ 2) =
      cubeAvg (fun a : Fin s → A => ∑ ℓ₁ : Fin s, ∑ ℓ₂ : Fin s,
        (θ ℓ₁ * (f (a ℓ₁) - μ)) * (θ ℓ₂ * (f (a ℓ₂) - μ))) := by
    refine congrArg cubeAvg (funext fun a => ?_)
    rw [hdiff a, sq, Finset.sum_mul_sum]
  rw [hlhs, cubeAvg_finset_sum]
  simp_rw [hinner, ← Finset.sum_mul]

/-- Exact bias–variance identity for the difference of two independent weighted batch averages. -/
lemma cubeAvg_weightedSum_sub_sq {s : ℕ} {A B : Type*} [Fintype A] [Nonempty A]
    [Fintype B] [Nonempty B] (θ : Fin s → ℝ) (hθ : ∑ ℓ : Fin s, θ ℓ = 1)
    (f : A → ℝ) (g : B → ℝ) :
    cubeAvg (fun p : (Fin s → A) × (Fin s → B) =>
      ((∑ ℓ : Fin s, θ ℓ * f (p.1 ℓ)) - (∑ ℓ : Fin s, θ ℓ * g (p.2 ℓ))) ^ 2) =
      (cubeAvg f - cubeAvg g) ^ 2 + (∑ ℓ : Fin s, (θ ℓ) ^ 2) * (cubeVar f + cubeVar g) := by
  let F : (Fin s → A) → ℝ := fun a => ∑ ℓ : Fin s, θ ℓ * f (a ℓ)
  let G : (Fin s → B) → ℝ := fun b => ∑ ℓ : Fin s, θ ℓ * g (b ℓ)
  have hEF : cubeAvg F = cubeAvg f := by
    dsimp [F]; rw [cubeAvg_weightedSum, hθ, one_mul]
  have hEG : cubeAvg G = cubeAvg g := by
    dsimp [G]; rw [cubeAvg_weightedSum, hθ, one_mul]
  have hdecomp : ∀ p : (Fin s → A) × (Fin s → B),
      (F p.1 - G p.2) ^ 2 =
        (cubeAvg f - cubeAvg g) ^ 2 +
        (F p.1 - cubeAvg F) ^ 2 +
        (G p.2 - cubeAvg G) ^ 2 +
        2 * (cubeAvg f - cubeAvg g) * (F p.1 - cubeAvg F) -
        2 * (cubeAvg f - cubeAvg g) * (G p.2 - cubeAvg G) -
        2 * ((F p.1 - cubeAvg F) * (G p.2 - cubeAvg G)) := by
    intro p; rw [hEF, hEG]; ring
  change cubeAvg (fun p : (Fin s → A) × (Fin s → B) => (F p.1 - G p.2) ^ 2) = _
  simp_rw [hdecomp]
  rw [cubeAvg_sub, cubeAvg_sub, cubeAvg_add, cubeAvg_add, cubeAvg_add,
      cubeAvg_const, cubeAvg_prod_left (fun a => (F a - cubeAvg F) ^ 2),
      cubeAvg_prod_right (fun b => (G b - cubeAvg G) ^ 2),
      cubeAvg_mul_left, cubeAvg_prod_left (fun a => F a - cubeAvg F),
      cubeAvg_mul_left, cubeAvg_prod_right (fun b => G b - cubeAvg G),
      cubeAvg_mul_left, cubeAvg_prod_mul (fun a => F a - cubeAvg F) (fun b => G b - cubeAvg G)]
  have h0F : cubeAvg (fun a => F a - cubeAvg F) = 0 := by
    rw [cubeAvg_sub, cubeAvg_const, sub_self]
  have h0G : cubeAvg (fun b => G b - cubeAvg G) = 0 := by
    rw [cubeAvg_sub, cubeAvg_const, sub_self]
  have hVF : cubeAvg (fun a => (F a - cubeAvg F) ^ 2) = (∑ ℓ : Fin s, (θ ℓ) ^ 2) * cubeVar f :=
    cubeVar_weightedSum θ f
  have hVG : cubeAvg (fun b => (G b - cubeAvg G) ^ 2) = (∑ ℓ : Fin s, (θ ℓ) ^ 2) * cubeVar g :=
    cubeVar_weightedSum θ g
  rw [h0F, h0G, hVF, hVG]
  ring

/-! #### Arbitrary-Type PMF Expectations & Product/IID Finite PMFs -/

/-- Expectation `E_{a ~ μ}[f a] := ∑' a, (μ a).toReal * f a` over an arbitrary `PMF α`.
No `Fintype`, `Countable`, or `MeasurableSpace` hypothesis is required on `α` (every `PMF`
has countable support summing to `1`), so this covers arbitrary side information `W` such as
bitstrings `{0, 1}^*` or integer vectors `Fin n → ℤ`. -/
noncomputable def pmfExp {α : Type*} (μ : PMF α) (f : α → ℝ) : ℝ :=
  ∑' a : α, (μ a).toReal * f a

lemma summable_pmf_toReal {α : Type*} (μ : PMF α) :
    Summable (fun a : α => (μ a).toReal) :=
  ENNReal.summable_toReal (by rw [μ.tsum_coe]; exact ENNReal.one_ne_top)

lemma tsum_pmf_toReal {α : Type*} (μ : PMF α) :
    ∑' a : α, (μ a).toReal = 1 := by
  let : MeasurableSpace α := ⊤
  have h := PMF.integral_eq_tsum μ (fun _ : α => (1 : ℝ)) (integrable_const 1)
  simp only [smul_eq_mul, mul_one, integral_const, measure_univ, ENNReal.toReal_one,
    Measure.real_def] at h
  exact h.symm

lemma summable_pmf_mul_of_bounded {α : Type*} (μ : PMF α) {f : α → ℝ} {C : ℝ}
    (hC : ∀ a, |f a| ≤ C) :
    Summable (fun a : α => (μ a).toReal * f a) := by
  refine Summable.of_norm_bounded (g := fun a => (μ a).toReal * C)
    ((summable_pmf_toReal μ).mul_right C) (fun a => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left (hC a) ENNReal.toReal_nonneg

lemma pmfExp_const {α : Type*} (μ : PMF α) (c : ℝ) :
    pmfExp μ (fun _ => c) = c := by
  unfold pmfExp
  rw [tsum_mul_right, tsum_pmf_toReal, one_mul]

lemma pmfExp_add {α : Type*} (μ : PMF α) {f g : α → ℝ}
    (hf : Summable (fun a => (μ a).toReal * f a))
    (hg : Summable (fun a => (μ a).toReal * g a)) :
    pmfExp μ (fun a => f a + g a) = pmfExp μ f + pmfExp μ g := by
  unfold pmfExp
  simp_rw [mul_add]
  exact hf.tsum_add hg

lemma pmfExp_sub {α : Type*} (μ : PMF α) {f g : α → ℝ}
    (hf : Summable (fun a => (μ a).toReal * f a))
    (hg : Summable (fun a => (μ a).toReal * g a)) :
    pmfExp μ (fun a => f a - g a) = pmfExp μ f - pmfExp μ g := by
  unfold pmfExp
  simp_rw [mul_sub]
  exact hf.tsum_sub hg

lemma pmfExp_mul_left {α : Type*} (μ : PMF α) (c : ℝ) (f : α → ℝ) :
    pmfExp μ (fun a => c * f a) = c * pmfExp μ f := by
  unfold pmfExp
  have h : (fun a => (μ a).toReal * (c * f a)) = fun a => c * ((μ a).toReal * f a) := by
    funext a; ring
  rw [h, tsum_mul_left]

lemma pmfExp_le {α : Type*} (μ : PMF α) {f g : α → ℝ}
    (hf : Summable (fun a => (μ a).toReal * f a))
    (hg : Summable (fun a => (μ a).toReal * g a))
    (h : ∀ a, f a ≤ g a) :
    pmfExp μ f ≤ pmfExp μ g :=
  hf.tsum_le_tsum (fun a => mul_le_mul_of_nonneg_left (h a) ENNReal.toReal_nonneg) hg

lemma pmfExp_nonneg {α : Type*} (μ : PMF α) {f : α → ℝ} (h : ∀ a, 0 ≤ f a) :
    0 ≤ pmfExp μ f :=
  tsum_nonneg fun a => mul_nonneg ENNReal.toReal_nonneg (h a)

lemma abs_pmfExp_le {α : Type*} (μ : PMF α) {f : α → ℝ} {C : ℝ} (hC : ∀ a, |f a| ≤ C) :
    |pmfExp μ f| ≤ pmfExp μ (fun a => |f a|) := by
  unfold pmfExp
  have hsum : Summable (fun a => ‖(μ a).toReal * f a‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun a => ?_)
      ((summable_pmf_toReal μ).mul_right C)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (hC a) ENNReal.toReal_nonneg
  have hle := norm_tsum_le_tsum_norm hsum
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg] at hle
  exact hle

/-- Cauchy–Schwarz / Jensen for squares under an arbitrary `PMF α` on bounded `f : α → ℝ`:
`(E_μ[f])² ≤ E_μ[f²]`. -/
lemma sq_pmfExp_le_pmfExp_sq {α : Type*} (μ : PMF α) {f : α → ℝ} {C : ℝ}
    (hC : ∀ a, |f a| ≤ C) :
    (pmfExp μ f) ^ 2 ≤ pmfExp μ (fun a => (f a) ^ 2) := by
  set m := pmfExp μ f
  have h0 : 0 ≤ pmfExp μ (fun a => (f a - m) ^ 2) := pmfExp_nonneg μ fun _ => sq_nonneg _
  have hsf : Summable (fun a => (μ a).toReal * f a) := summable_pmf_mul_of_bounded μ hC
  have hsf2 : Summable (fun a => (μ a).toReal * (f a) ^ 2) := by
    refine summable_pmf_mul_of_bounded μ (C := C ^ 2) fun a => ?_
    rw [abs_of_nonneg (sq_nonneg _)]
    have := sq_le_sq' (by linarith [(abs_le.mp (hC a)).1]) (abs_le.mp (hC a)).2
    exact this
  have hsm : Summable (fun a => (μ a).toReal * (2 * m * f a)) := by
    have : (fun a => (μ a).toReal * (2 * m * f a)) = fun a => (2 * m) * ((μ a).toReal * f a) := by
      funext a; ring
    rw [this]; exact hsf.mul_left (2 * m)
  have hsc : Summable (fun a => (μ a).toReal * m ^ 2) := (summable_pmf_toReal μ).mul_right (m ^ 2)
  have hexp : (fun a => (f a - m) ^ 2) = fun a => ((f a) ^ 2 - 2 * m * f a) + m ^ 2 := by
    funext a; ring
  rw [hexp, pmfExp_add μ (by simpa [mul_sub] using hsf2.sub hsm) hsc,
      pmfExp_sub μ hsf2 hsm, pmfExp_mul_left μ (2 * m) f, pmfExp_const] at h0
  dsimp [m] at h0
  linarith

/-- Product `PMF` on `A × B` for finite types `A, B`. -/
noncomputable def prodPMF {A B : Type*} [Fintype A] [Fintype B] (μ : PMF A) (ν : PMF B) :
    PMF (A × B) :=
  ⟨fun p => μ p.1 * ν p.2, by
    convert hasSum_fintype (fun p : A × B => μ p.1 * ν p.2) using 1
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul]
    have hμ : ∑ a : A, μ a = 1 := (hasSum_fintype (fun a => μ a)).unique μ.2
    have hν : ∑ b : B, ν b = 1 := (hasSum_fintype (fun b => ν b)).unique ν.2
    rw [hμ, hν, mul_one]⟩

/-- `s`-fold i.i.d. product `PMF` on `Fin s → A` for a finite type `A`. -/
noncomputable def iidPMF (s : ℕ) {A : Type*} [Fintype A] (ν : PMF A) : PMF (Fin s → A) :=
  ⟨fun a => ∏ ℓ : Fin s, ν (a ℓ), by
    convert hasSum_fintype (fun a : Fin s → A => ∏ ℓ : Fin s, ν (a ℓ)) using 1
    rw [← Fintype.prod_sum]
    have hν : ∑ x : A, ν x = 1 := (hasSum_fintype (fun x => ν x)).unique ν.2
    simp [hν]⟩

/-- Weighted expectation over a finite `PMF` `μ : PMF α` on a `Fintype α`. -/
noncomputable def pmfAvg {α : Type*} [Fintype α] (μ : PMF α) (f : α → ℝ) : ℝ :=
  ∑ a : α, (μ a).toReal * f a

/-- Variance of `f : α → ℝ` under a finite `PMF` `μ : PMF α`. -/
noncomputable def pmfVar {α : Type*} [Fintype α] (μ : PMF α) (f : α → ℝ) : ℝ :=
  pmfAvg μ (fun a => (f a - pmfAvg μ f) ^ 2)

lemma pmfExp_eq_pmfAvg {α : Type*} [Fintype α] (μ : PMF α) (f : α → ℝ) :
    pmfExp μ f = pmfAvg μ f :=
  tsum_fintype _

lemma pmfAvg_one {α : Type*} [Fintype α] (μ : PMF α) : pmfAvg μ (fun _ => 1) = 1 := by
  rw [← pmfExp_eq_pmfAvg, pmfExp_const]

lemma pmfAvg_const {α : Type*} [Fintype α] (μ : PMF α) (c : ℝ) :
    pmfAvg μ (fun _ => c) = c := by
  rw [← pmfExp_eq_pmfAvg, pmfExp_const]

lemma pmfAvg_add {α : Type*} [Fintype α] (μ : PMF α) (f g : α → ℝ) :
    pmfAvg μ (fun a => f a + g a) = pmfAvg μ f + pmfAvg μ g := by
  unfold pmfAvg; simp_rw [mul_add, Finset.sum_add_distrib]

lemma pmfAvg_sub {α : Type*} [Fintype α] (μ : PMF α) (f g : α → ℝ) :
    pmfAvg μ (fun a => f a - g a) = pmfAvg μ f - pmfAvg μ g := by
  unfold pmfAvg; simp_rw [mul_sub, Finset.sum_sub_distrib]

lemma pmfAvg_mul_left {α : Type*} [Fintype α] (μ : PMF α) (c : ℝ) (f : α → ℝ) :
    pmfAvg μ (fun a => c * f a) = c * pmfAvg μ f := by
  unfold pmfAvg; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring

lemma pmfAvg_finset_sum {ι α : Type*} [Fintype α] (μ : PMF α) (S : Finset ι) (f : ι → α → ℝ) :
    pmfAvg μ (fun a => ∑ i ∈ S, f i a) = ∑ i ∈ S, pmfAvg μ (f i) := by
  unfold pmfAvg
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

lemma pmfAvg_le_pmfAvg {α : Type*} [Fintype α] (μ : PMF α) {f g : α → ℝ}
    (h : ∀ a, f a ≤ g a) : pmfAvg μ f ≤ pmfAvg μ g := by
  unfold pmfAvg
  exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) ENNReal.toReal_nonneg

lemma pmfAvg_nonneg {α : Type*} [Fintype α] (μ : PMF α) {f : α → ℝ} (h : ∀ a, 0 ≤ f a) :
    0 ≤ pmfAvg μ f := by
  unfold pmfAvg
  exact Finset.sum_nonneg fun a _ => mul_nonneg ENNReal.toReal_nonneg (h a)

lemma abs_pmfAvg_le {α : Type*} [Fintype α] (μ : PMF α) (f : α → ℝ) :
    |pmfAvg μ f| ≤ pmfAvg μ (fun a => |f a|) := by
  unfold pmfAvg
  calc |∑ a : α, (μ a).toReal * f a|
      ≤ ∑ a : α, |(μ a).toReal * f a| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a : α, (μ a).toReal * |f a| := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]

lemma pmfVar_nonneg {α : Type*} [Fintype α] (μ : PMF α) (f : α → ℝ) : 0 ≤ pmfVar μ f :=
  pmfAvg_nonneg μ fun _ => sq_nonneg _

lemma pmfVar_eq_avg_sq_sub_sq_avg {α : Type*} [Fintype α] (μ : PMF α) (f : α → ℝ) :
    pmfVar μ f = pmfAvg μ (fun a => f a ^ 2) - (pmfAvg μ f) ^ 2 := by
  unfold pmfVar
  have hexp : (fun a => (f a - pmfAvg μ f) ^ 2) =
      fun a => f a ^ 2 - 2 * pmfAvg μ f * f a + (pmfAvg μ f) ^ 2 := by
    funext a; ring
  rw [hexp, pmfAvg_add, pmfAvg_sub, pmfAvg_mul_left, pmfAvg_const]; ring

lemma sq_pmfAvg_le_pmfAvg_sq {α : Type*} [Fintype α] (μ : PMF α) (f : α → ℝ) :
    (pmfAvg μ f) ^ 2 ≤ pmfAvg μ (fun a => (f a) ^ 2) := by
  have h := pmfVar_nonneg μ f
  rw [pmfVar_eq_avg_sq_sub_sq_avg] at h
  linarith

lemma pmfVar_le_quarter_of_mem_Icc {α : Type*} [Fintype α] (μ : PMF α)
    {f : α → ℝ} (hf : ∀ a, f a ∈ Icc (0 : ℝ) 1) :
    pmfVar μ f ≤ 1 / 4 := by
  rw [pmfVar_eq_avg_sq_sub_sq_avg]
  have hsq : pmfAvg μ (fun a => f a ^ 2) ≤ pmfAvg μ f := by
    refine pmfAvg_le_pmfAvg μ fun a => ?_
    have h0 := (hf a).1; have h1 := (hf a).2; nlinarith
  nlinarith [sq_nonneg (pmfAvg μ f - 1 / 2)]

lemma pmfAvg_prod {A B : Type*} [Fintype A] [Fintype B] (μ : PMF A) (ν : PMF B)
    (f : A × B → ℝ) :
    pmfAvg (prodPMF μ ν) f = pmfAvg μ (fun a => pmfAvg ν (fun b => f (a, b))) := by
  unfold pmfAvg prodPMF
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  change (μ a * ν b).toReal * f (a, b) = (μ a).toReal * ((ν b).toReal * f (a, b))
  rw [ENNReal.toReal_mul, mul_assoc]

lemma pmfAvg_prod_left {A B : Type*} [Fintype A] [Fintype B] (μ : PMF A) (ν : PMF B)
    (f : A → ℝ) :
    pmfAvg (prodPMF μ ν) (fun p => f p.1) = pmfAvg μ f := by
  rw [pmfAvg_prod]; simp [pmfAvg_const]

lemma pmfAvg_prod_right {A B : Type*} [Fintype A] [Fintype B] (μ : PMF A) (ν : PMF B)
    (g : B → ℝ) :
    pmfAvg (prodPMF μ ν) (fun p => g p.2) = pmfAvg ν g := by
  rw [pmfAvg_prod]
  exact pmfAvg_const μ (pmfAvg ν g)

lemma pmfAvg_prod_mul {A B : Type*} [Fintype A] [Fintype B] (μ : PMF A) (ν : PMF B)
    (f : A → ℝ) (g : B → ℝ) :
    pmfAvg (prodPMF μ ν) (fun p => f p.1 * g p.2) = pmfAvg μ f * pmfAvg ν g := by
  rw [pmfAvg_prod]
  simp_rw [pmfAvg_mul_left]
  unfold pmfAvg
  dsimp only
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => by ring

lemma pmfAvg_iid_eval {s : ℕ} {A : Type*} [Fintype A] (ν : PMF A) (ℓ : Fin s) (f : A → ℝ) :
    pmfAvg (iidPMF s ν) (fun a => f (a ℓ)) = pmfAvg ν f := by
  cases s with
  | zero => exact ℓ.elim0
  | succ s' =>
    let e := piFinSuccAboveEquiv (A := A) ℓ
    unfold pmfAvg iidPMF
    rw [← Fintype.sum_equiv e.symm _ _ (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    have hprod_split : ∀ (x : A) (y : Fin s' → A),
        (∏ k : Fin (s' + 1), ν (e.symm (x, y) k)) = ν x * ∏ j : Fin s', ν (y j) := by
      intro x y
      rw [Fin.prod_univ_succAbove (fun k => ν (e.symm (x, y) k)) ℓ]
      simp [e, piFinSuccAboveEquiv]
    have heval : ∀ (x : A) (y : Fin s' → A), e.symm (x, y) ℓ = x := by
      intro x y; simp [e, piFinSuccAboveEquiv]
    have hsum_y : ∑ y : Fin s' → A, (∏ j : Fin s', ν (y j)).toReal = 1 := by
      have h := pmfAvg_one (iidPMF s' ν)
      unfold pmfAvg at h
      have h' : ∑ y : Fin s' → A, (iidPMF s' ν y).toReal = 1 := by
        simpa only [mul_one] using h
      exact h'
    calc ∑ x : A, ∑ y : Fin s' → A,
            (∏ k : Fin (s' + 1), ν (e.symm (x, y) k)).toReal * f (e.symm (x, y) ℓ)
        = ∑ x : A, ∑ y : Fin s' → A,
            ((ν x).toReal * f x) * (∏ j : Fin s', ν (y j)).toReal := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          rw [hprod_split, heval, ENNReal.toReal_mul]; ring
      _ = ∑ x : A, ((ν x).toReal * f x) * ∑ y : Fin s' → A, (∏ j : Fin s', ν (y j)).toReal := by
          refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ x : A, (ν x).toReal * f x := by simp_rw [hsum_y, mul_one]

lemma pmfAvg_iid_mul_ne {s : ℕ} {A : Type*} [Fintype A] (ν : PMF A)
    {ℓ₁ ℓ₂ : Fin s} (hne : ℓ₁ ≠ ℓ₂) (f g : A → ℝ) :
    pmfAvg (iidPMF s ν) (fun a => f (a ℓ₁) * g (a ℓ₂)) = pmfAvg ν f * pmfAvg ν g := by
  cases s with
  | zero => exact ℓ₁.elim0
  | succ s' =>
    let e := piFinSuccAboveEquiv (A := A) ℓ₁
    obtain ⟨j₀, hj₀⟩ := Fin.exists_succAbove_eq hne.symm
    have hprod_split : ∀ (x : A) (y : Fin s' → A),
        (∏ k : Fin (s' + 1), ν (e.symm (x, y) k)) = ν x * ∏ j : Fin s', ν (y j) := by
      intro x y
      rw [Fin.prod_univ_succAbove (fun k => ν (e.symm (x, y) k)) ℓ₁]
      simp [e, piFinSuccAboveEquiv]
    have he1 : ∀ (x : A) (y : Fin s' → A), e.symm (x, y) ℓ₁ = x := by
      intro x y; simp [e, piFinSuccAboveEquiv]
    have he2 : ∀ (x : A) (y : Fin s' → A), e.symm (x, y) ℓ₂ = y j₀ := by
      intro x y; rw [← hj₀]; simp [e, piFinSuccAboveEquiv]
    have hg_sum : ∑ y : Fin s' → A, (∏ j : Fin s', ν (y j)).toReal * g (y j₀) = pmfAvg ν g :=
      pmfAvg_iid_eval ν j₀ g
    unfold pmfAvg iidPMF
    rw [← Fintype.sum_equiv e.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
    calc ∑ x : A, ∑ y : Fin s' → A,
            (∏ k : Fin (s' + 1), ν (e.symm (x, y) k)).toReal *
              (f (e.symm (x, y) ℓ₁) * g (e.symm (x, y) ℓ₂))
        = ∑ x : A, ((ν x).toReal * f x) *
            ∑ y : Fin s' → A, (∏ j : Fin s', ν (y j)).toReal * g (y j₀) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [hprod_split, he1, he2, ENNReal.toReal_mul]; ring
      _ = (∑ x : A, (ν x).toReal * f x) * pmfAvg ν g := by
          simp_rw [hg_sum, ← Finset.sum_mul]

lemma pmfAvg_iid_weightedSum {s : ℕ} {A : Type*} [Fintype A] (ν : PMF A)
    (θ : Fin s → ℝ) (f : A → ℝ) :
    pmfAvg (iidPMF s ν) (fun a => ∑ ℓ : Fin s, θ ℓ * f (a ℓ)) =
      (∑ ℓ : Fin s, θ ℓ) * pmfAvg ν f := by
  rw [pmfAvg_finset_sum]
  simp_rw [pmfAvg_mul_left, pmfAvg_iid_eval, ← Finset.sum_mul]

lemma pmfVar_iid_weightedSum {s : ℕ} {A : Type*} [Fintype A] (ν : PMF A)
    (θ : Fin s → ℝ) (f : A → ℝ) :
    pmfVar (iidPMF s ν) (fun a => ∑ ℓ : Fin s, θ ℓ * f (a ℓ)) =
      (∑ ℓ : Fin s, (θ ℓ) ^ 2) * pmfVar ν f := by
  unfold pmfVar
  rw [pmfAvg_iid_weightedSum]
  set μ := pmfAvg ν f
  have hdiff : ∀ a : Fin s → A,
      (∑ ℓ : Fin s, θ ℓ * f (a ℓ)) - (∑ ℓ : Fin s, θ ℓ) * μ =
        ∑ ℓ : Fin s, θ ℓ * (f (a ℓ) - μ) := by
    intro a; rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ℓ _ => by ring
  have hinner : ∀ ℓ₁ : Fin s,
      pmfAvg (iidPMF s ν)
        (fun a => ∑ ℓ₂ : Fin s, (θ ℓ₁ * (f (a ℓ₁) - μ)) * (θ ℓ₂ * (f (a ℓ₂) - μ))) =
        (θ ℓ₁) ^ 2 * pmfAvg ν (fun x => (f x - μ) ^ 2) := by
    intro ℓ₁
    rw [pmfAvg_finset_sum, Finset.sum_eq_single ℓ₁]
    · have hterm : (fun a : Fin s → A => (θ ℓ₁ * (f (a ℓ₁) - μ)) * (θ ℓ₁ * (f (a ℓ₁) - μ))) =
          fun a => (θ ℓ₁) ^ 2 * (f (a ℓ₁) - μ) ^ 2 := by funext a; ring
      rw [hterm, pmfAvg_mul_left, pmfAvg_iid_eval ν ℓ₁ (fun x => (f x - μ) ^ 2)]
    · intro ℓ₂ _ hne
      have hterm : (fun a : Fin s → A => (θ ℓ₁ * (f (a ℓ₁) - μ)) * (θ ℓ₂ * (f (a ℓ₂) - μ))) =
          fun a => (θ ℓ₁ * θ ℓ₂) * ((f (a ℓ₁) - μ) * (f (a ℓ₂) - μ)) := by funext a; ring
      rw [hterm, pmfAvg_mul_left, pmfAvg_iid_mul_ne ν hne.symm (fun x => f x - μ) (fun x => f x - μ)]
      have hzero : pmfAvg ν (fun x => f x - μ) = 0 := by
        rw [pmfAvg_sub, pmfAvg_const]; simp [μ]
      rw [hzero, mul_zero, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hlhs : pmfAvg (iidPMF s ν)
      (fun a => ((∑ ℓ : Fin s, θ ℓ * f (a ℓ)) - (∑ ℓ : Fin s, θ ℓ) * μ) ^ 2) =
      pmfAvg (iidPMF s ν) (fun a => ∑ ℓ₁ : Fin s, ∑ ℓ₂ : Fin s,
        (θ ℓ₁ * (f (a ℓ₁) - μ)) * (θ ℓ₂ * (f (a ℓ₂) - μ))) := by
    refine congrArg (pmfAvg (iidPMF s ν)) (funext fun a => ?_)
    rw [hdiff a, sq, Finset.sum_mul_sum]
  rw [hlhs, pmfAvg_finset_sum]
  simp_rw [hinner, ← Finset.sum_mul]

/-- Exact bias–variance identity for the difference of two independent weighted batch averages
under arbitrary finite `PMF`s `ν₁ : PMF A` and `ν₂ : PMF B`. -/
lemma pmfAvg_weightedSum_sub_sq {s : ℕ} {A B : Type*} [Fintype A] [Fintype B]
    (ν₁ : PMF A) (ν₂ : PMF B) (θ : Fin s → ℝ) (hθ : ∑ ℓ : Fin s, θ ℓ = 1)
    (f : A → ℝ) (g : B → ℝ) :
    pmfAvg (prodPMF (iidPMF s ν₁) (iidPMF s ν₂)) (fun p =>
      ((∑ ℓ : Fin s, θ ℓ * f (p.1 ℓ)) - (∑ ℓ : Fin s, θ ℓ * g (p.2 ℓ))) ^ 2) =
      (pmfAvg ν₁ f - pmfAvg ν₂ g) ^ 2 + (∑ ℓ : Fin s, (θ ℓ) ^ 2) * (pmfVar ν₁ f + pmfVar ν₂ g) := by
  let F : (Fin s → A) → ℝ := fun a => ∑ ℓ : Fin s, θ ℓ * f (a ℓ)
  let G : (Fin s → B) → ℝ := fun b => ∑ ℓ : Fin s, θ ℓ * g (b ℓ)
  have hEF : pmfAvg (iidPMF s ν₁) F = pmfAvg ν₁ f := by
    dsimp [F]; rw [pmfAvg_iid_weightedSum, hθ, one_mul]
  have hEG : pmfAvg (iidPMF s ν₂) G = pmfAvg ν₂ g := by
    dsimp [G]; rw [pmfAvg_iid_weightedSum, hθ, one_mul]
  have hdecomp : ∀ p : (Fin s → A) × (Fin s → B),
      (F p.1 - G p.2) ^ 2 =
        (pmfAvg ν₁ f - pmfAvg ν₂ g) ^ 2 +
        (F p.1 - pmfAvg (iidPMF s ν₁) F) ^ 2 +
        (G p.2 - pmfAvg (iidPMF s ν₂) G) ^ 2 +
        2 * (pmfAvg ν₁ f - pmfAvg ν₂ g) * (F p.1 - pmfAvg (iidPMF s ν₁) F) -
        2 * (pmfAvg ν₁ f - pmfAvg ν₂ g) * (G p.2 - pmfAvg (iidPMF s ν₂) G) -
        2 * ((F p.1 - pmfAvg (iidPMF s ν₁) F) * (G p.2 - pmfAvg (iidPMF s ν₂) G)) := by
    intro p; rw [hEF, hEG]; ring
  change pmfAvg (prodPMF (iidPMF s ν₁) (iidPMF s ν₂)) (fun p => (F p.1 - G p.2) ^ 2) = _
  simp_rw [hdecomp]
  rw [pmfAvg_sub, pmfAvg_sub, pmfAvg_add, pmfAvg_add, pmfAvg_add,
      pmfAvg_const,
      pmfAvg_prod_left (iidPMF s ν₁) (iidPMF s ν₂) (fun a => (F a - pmfAvg (iidPMF s ν₁) F) ^ 2),
      pmfAvg_prod_right (iidPMF s ν₁) (iidPMF s ν₂) (fun b => (G b - pmfAvg (iidPMF s ν₂) G) ^ 2),
      pmfAvg_mul_left,
      pmfAvg_prod_left (iidPMF s ν₁) (iidPMF s ν₂) (fun a => F a - pmfAvg (iidPMF s ν₁) F),
      pmfAvg_mul_left,
      pmfAvg_prod_right (iidPMF s ν₁) (iidPMF s ν₂) (fun b => G b - pmfAvg (iidPMF s ν₂) G),
      pmfAvg_mul_left,
      pmfAvg_prod_mul (iidPMF s ν₁) (iidPMF s ν₂)
        (fun a => F a - pmfAvg (iidPMF s ν₁) F) (fun b => G b - pmfAvg (iidPMF s ν₂) G)]
  have h0F : pmfAvg (iidPMF s ν₁) (fun a => F a - pmfAvg (iidPMF s ν₁) F) = 0 := by
    rw [pmfAvg_sub, pmfAvg_const, sub_self]
  have h0G : pmfAvg (iidPMF s ν₂) (fun b => G b - pmfAvg (iidPMF s ν₂) G) = 0 := by
    rw [pmfAvg_sub, pmfAvg_const, sub_self]
  have hVF : pmfAvg (iidPMF s ν₁) (fun a => (F a - pmfAvg (iidPMF s ν₁) F) ^ 2) =
      (∑ ℓ : Fin s, (θ ℓ) ^ 2) * pmfVar ν₁ f := pmfVar_iid_weightedSum ν₁ θ f
  have hVG : pmfAvg (iidPMF s ν₂) (fun b => (G b - pmfAvg (iidPMF s ν₂) G) ^ 2) =
      (∑ ℓ : Fin s, (θ ℓ) ^ 2) * pmfVar ν₂ g := pmfVar_iid_weightedSum ν₂ θ g
  rw [h0F, h0G, hVF, hVG]
  ring

end CoreHelpers

/-! ### Section 1: Theorem 1 — The Variance-Only Randomized-Threshold Predictor -/

section Theorem1

/-- Dyadic grid size `M := 2 ^ ⌈log₂ s⌉`. -/
def dyadicGrid (s : ℕ) : ℕ := 2 ^ Nat.clog 2 s

lemma dyadicGrid_pos (s : ℕ) : 0 < dyadicGrid s :=
  Nat.pos_of_ne_zero (by unfold dyadicGrid; positivity)

lemma le_dyadicGrid (s : ℕ) : s ≤ dyadicGrid s :=
  Nat.le_pow_clog (by norm_num) s

lemma dyadicGrid_lt_two_mul {s : ℕ} (hs : 0 < s) : dyadicGrid s < 2 * s := by
  unfold dyadicGrid
  by_cases h1 : s = 1
  · subst h1; decide
  · have hlt : 2 ^ (Nat.clog 2 s - 1) < s :=
      Nat.pow_pred_clog_lt_self (b := 2) (by omega : 1 < s)
    have hclog_pos : 0 < Nat.clog 2 s := Nat.clog_pos (by norm_num) (by omega)
    have hpow : 2 ^ Nat.clog 2 s = 2 * 2 ^ (Nat.clog 2 s - 1) := by
      cases hc : Nat.clog 2 s with
      | zero => omega
      | succ k => simp [pow_succ']
    omega

/-- Helper: cardinality of `{ℓ : Fin s | (ℓ : ℕ) < k}` equals `k` when `k ≤ s`. -/
lemma card_fin_filter_lt {s k : ℕ} (hk : k ≤ s) :
    (Finset.univ.filter (fun ℓ : Fin s => (ℓ : ℕ) < k)).card = k := by
  have hbij : (Finset.univ.filter (fun ℓ : Fin s => (ℓ : ℕ) < k)).card = (Finset.range k).card := by
    refine Finset.card_bij (fun ℓ _ => (ℓ : ℕ)) ?_ ?_ ?_
    · intro ℓ hℓ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hℓ
      exact Finset.mem_range.mpr hℓ
    · intro ℓ₁ _ ℓ₂ _ h
      exact Fin.ext h
    · intro i hi
      have hik : i < k := Finset.mem_range.mp hi
      exact ⟨⟨i, by omega⟩, by simp [hik], rfl⟩
  rw [hbij, Finset.card_range]

/-- Integer dyadic weight numerator `∈ {1, 2}`: `2` on the first `M - s` indices, `1` on the rest. -/
def dyadicWeightInt (s : ℕ) (ℓ : Fin s) : ℕ :=
  if (ℓ : ℕ) < dyadicGrid s - s then 2 else 1

/-- Normalized dyadic weight `θ_ℓ = dyadicWeightInt s ℓ / M ∈ {1/M, 2/M}`. -/
noncomputable def dyadicWeight (s : ℕ) (ℓ : Fin s) : ℝ :=
  (dyadicWeightInt s ℓ : ℝ) / (dyadicGrid s : ℝ)

lemma sum_dyadicWeightInt {s : ℕ} (hs : 0 < s) :
    ∑ ℓ : Fin s, dyadicWeightInt s ℓ = dyadicGrid s := by
  have hle : s ≤ dyadicGrid s := le_dyadicGrid s
  have hlt : dyadicGrid s < 2 * s := dyadicGrid_lt_two_mul hs
  have hsplit : ∀ ℓ : Fin s, dyadicWeightInt s ℓ =
      1 + if (ℓ : ℕ) < dyadicGrid s - s then 1 else 0 := by
    intro ℓ; unfold dyadicWeightInt; split_ifs <;> omega
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one, Finset.sum_boole]
  have hcard : (Finset.univ.filter (fun ℓ : Fin s => (ℓ : ℕ) < dyadicGrid s - s)).card =
      dyadicGrid s - s := card_fin_filter_lt (by omega)
  rw [Nat.cast_id, hcard]
  omega

/-- Exact weight normalization: `∑ ℓ, θ_ℓ = 1`. -/
lemma sum_dyadicWeight {s : ℕ} (hs : 0 < s) :
    ∑ ℓ : Fin s, dyadicWeight s ℓ = 1 := by
  unfold dyadicWeight
  rw [← Finset.sum_div, ← Nat.cast_sum, sum_dyadicWeightInt hs]
  have hpos : (dyadicGrid s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (dyadicGrid_pos s).ne'
  exact div_self hpos

/-- Exact squared-weight sum: `∑ ℓ, θ_ℓ² = (3 M - 2 s) / M²`. -/
lemma sum_dyadicWeight_sq {s : ℕ} (hs : 0 < s) :
    ∑ ℓ : Fin s, (dyadicWeight s ℓ) ^ 2 =
      (3 * (dyadicGrid s : ℝ) - 2 * (s : ℝ)) / (dyadicGrid s : ℝ) ^ 2 := by
  have hle : s ≤ dyadicGrid s := le_dyadicGrid s
  have hlt : dyadicGrid s < 2 * s := dyadicGrid_lt_two_mul hs
  have hnum : ∑ ℓ : Fin s, (dyadicWeightInt s ℓ) ^ 2 = 3 * dyadicGrid s - 2 * s := by
    have hsplit : ∀ ℓ : Fin s, (dyadicWeightInt s ℓ) ^ 2 =
        1 + if (ℓ : ℕ) < dyadicGrid s - s then 3 else 0 := by
      intro ℓ; unfold dyadicWeightInt; split_ifs <;> norm_num
    have hite : ∑ ℓ : Fin s, (if (ℓ : ℕ) < dyadicGrid s - s then (3 : ℕ) else 0) =
        3 * (Finset.univ.filter (fun ℓ : Fin s => (ℓ : ℕ) < dyadicGrid s - s)).card := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, mul_comm]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one, hite]
    rw [card_fin_filter_lt (by omega)]
    omega
  unfold dyadicWeight
  simp_rw [div_pow]
  rw [← Finset.sum_div]
  have hcast : ∑ ℓ : Fin s, ((dyadicWeightInt s ℓ : ℝ) ^ 2) =
      3 * (dyadicGrid s : ℝ) - 2 * (s : ℝ) := by
    have h1 : (∑ ℓ : Fin s, (dyadicWeightInt s ℓ : ℝ) ^ 2) =
        ((∑ ℓ : Fin s, (dyadicWeightInt s ℓ) ^ 2 : ℕ) : ℝ) := by
      push_cast; rfl
    rw [h1, hnum]
    have h2 : 2 * s ≤ 3 * dyadicGrid s := by omega
    rw [Nat.cast_sub h2]
    push_cast; ring
  rw [hcast]

/-- Upper bound on squared dyadic weights: `∑ ℓ, θ_ℓ² ≤ 2 / M`. -/
lemma sum_dyadicWeight_sq_le {s : ℕ} (hs : 0 < s) :
    ∑ ℓ : Fin s, (dyadicWeight s ℓ) ^ 2 ≤ 2 / (dyadicGrid s : ℝ) := by
  rw [sum_dyadicWeight_sq hs]
  have hMpos : (0 : ℝ) < (dyadicGrid s : ℝ) := Nat.cast_pos.mpr (dyadicGrid_pos s)
  have hlt : (dyadicGrid s : ℝ) < 2 * (s : ℝ) := by exact_mod_cast dyadicGrid_lt_two_mul hs
  rw [div_le_div_iff₀ (sq_pos_of_pos hMpos) hMpos]
  nlinarith

/-- Remark 2.2: When `s = 2^k` is a power of two, `M = s` and `∑ θ_ℓ² = 1 / s`. -/
lemma sum_dyadicWeight_sq_pow_two (k : ℕ) :
    ∑ ℓ : Fin (2 ^ k), (dyadicWeight (2 ^ k) ℓ) ^ 2 = 1 / (2 ^ k : ℝ) := by
  have hs : 0 < 2 ^ k := by positivity
  rw [sum_dyadicWeight_sq hs]
  have hM : dyadicGrid (2 ^ k) = 2 ^ k := by
    unfold dyadicGrid
    rw [Nat.clog_pow 2 k (by norm_num)]
  rw [hM]
  have hne : ((2 ^ k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  push_cast at hne ⊢
  field_simp [hne]
  ring

/-- Midpoint grid threshold `U(j) = (j + 1/2) / M` for `j ∈ Fin M`. -/
noncomputable def gridThreshold (M : ℕ) (j : Fin M) : ℝ :=
  ((j : ℝ) + 1 / 2) / (M : ℝ)

/-- **Exact Grid Randomized-Threshold Probability Identity (Eq. (4) of `prob17_book.tex`)**:
for any integers `a, c ∈ {0, ..., M}`, the uniform probability over `j ∈ Fin M` that
`a / M < (j + 1/2) / M < c / M` equals `max 0 (c / M - a / M)`. -/
theorem grid_threshold_prob_exact {M : ℕ} (hM : 0 < M) {a c : ℕ} (_ha : a ≤ M) (hc : c ≤ M) :
    cubeAvg (fun j : Fin M =>
      if (a : ℝ) / (M : ℝ) < gridThreshold M j ∧ gridThreshold M j < (c : ℝ) / (M : ℝ)
      then (1 : ℝ) else 0) =
      max 0 ((c : ℝ) / (M : ℝ) - (a : ℝ) / (M : ℝ)) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hcond : ∀ j : Fin M,
      ((a : ℝ) / (M : ℝ) < gridThreshold M j ∧ gridThreshold M j < (c : ℝ) / (M : ℝ)) ↔
        (a ≤ (j : ℕ) ∧ (j : ℕ) < c) := by
    intro j
    unfold gridThreshold
    rw [div_lt_div_iff_of_pos_right hMpos, div_lt_div_iff_of_pos_right hMpos]
    constructor
    · rintro ⟨h1, h2⟩
      constructor
      · by_contra hlt
        have hle : (j : ℕ) + 1 ≤ a := by omega
        have hleR : (j : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hle
        linarith
      · by_contra hge
        have hle : c ≤ (j : ℕ) := by omega
        have hleR : (c : ℝ) ≤ (j : ℝ) := by exact_mod_cast hle
        linarith
    · rintro ⟨h1, h2⟩
      have h1R : (a : ℝ) ≤ (j : ℝ) := by exact_mod_cast h1
      have h2R : (j : ℝ) + 1 ≤ (c : ℝ) := by exact_mod_cast (show (j : ℕ) + 1 ≤ c by omega)
      constructor <;> linarith
  unfold cubeAvg
  simp_rw [hcond, Finset.sum_boole, Fintype.card_fin]
  have hcard : (Finset.univ.filter (fun j : Fin M => a ≤ (j : ℕ) ∧ (j : ℕ) < c)).card = c - a := by
    have hbij : (Finset.univ.filter (fun j : Fin M => a ≤ (j : ℕ) ∧ (j : ℕ) < c)).card =
        (Finset.Ico a c).card := by
      refine Finset.card_bij (fun j _ => (j : ℕ)) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_Ico.mpr hj
      · intro j₁ _ j₂ _ h
        exact Fin.ext h
      · intro k hk
        have hkc := Finset.mem_Ico.mp hk
        exact ⟨⟨k, by omega⟩, by simp [hkc.1, hkc.2], rfl⟩
    rw [hbij, Nat.card_Ico]
  rw [hcard]
  by_cases hac : a ≤ c
  · have hleR : (a : ℝ) ≤ (c : ℝ) := by exact_mod_cast hac
    rw [Nat.cast_sub hac, sub_div, max_eq_right (by exact sub_nonneg.mpr (div_le_div_of_nonneg_right hleR hMpos.le))]
  · have hsub : c - a = 0 := by omega
    have hltR : (c : ℝ) < (a : ℝ) := by exact_mod_cast (show c < a by omega)
    rw [hsub, Nat.cast_zero, zero_div,
      max_eq_left (by exact sub_nonpos.mpr (div_le_div_of_nonneg_right hltR.le hMpos.le))]

/-- Step 4 decision rule of Algorithm 1: output `some true` if `ΔT < U < ΔF`,
`some false` if `ΔF < U < ΔT`, and `none` (`⊥`) otherwise. -/
noncomputable def randThreshDecide {M : ℕ} (ΔT ΔF : ℝ) (j : Fin M) : Option Bool :=
  if ΔT < gridThreshold M j ∧ gridThreshold M j < ΔF then some true
  else if ΔF < gridThreshold M j ∧ gridThreshold M j < ΔT then some false
  else none

lemma randThreshDecide_eq_some_iff {M : ℕ} (ΔT ΔF : ℝ) (j : Fin M) (b : Bool) :
    randThreshDecide ΔT ΔF j = some b ↔
      (if b then ΔT else ΔF) < gridThreshold M j ∧
      gridThreshold M j < (if b then ΔF else ΔT) := by
  unfold randThreshDecide
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs with h1 h2
    · simp only [Option.some.injEq, Bool.true_eq_false, false_iff]
      intro h; linarith [h1.1, h1.2, h.1, h.2]
    · simp [h2]
    · simp [h2]
  · simp only [↓reduceIte]
    split_ifs with h1 h2
    · simp [h1]
    · simp only [Option.some.injEq, Bool.false_eq_true, false_iff]; exact h1
    · simp only [false_iff]; exact h1

/-- Exact threshold-randomization probability for any grid-valued pair `(ΔT, ΔF)`. -/
theorem randThreshDecide_prob_exact {M : ℕ} (hM : 0 < M) {aT aF : ℕ}
    (haT : aT ≤ M) (haF : aF ≤ M) (b : Bool) :
    cubeAvg (fun j : Fin M =>
      if randThreshDecide ((aT : ℝ) / (M : ℝ)) ((aF : ℝ) / (M : ℝ)) j = some b
      then (1 : ℝ) else 0) =
      max 0 ((if b then (aF : ℝ) / (M : ℝ) else (aT : ℝ) / (M : ℝ)) -
             (if b then (aT : ℝ) / (M : ℝ) else (aF : ℝ) / (M : ℝ))) := by
  simp_rw [randThreshDecide_eq_some_iff]
  cases b
  · simpa using grid_threshold_prob_exact hM haF haT
  · simpa using grid_threshold_prob_exact hM haT haF

/-- Computable integer-numerator decision rule for Step 4 of Algorithm 1:
compares doubled absolute numerator differences `2 * |numT - numS|` and `2 * |numF - numS|`
against the odd doubled threshold `2 * j + 1`. -/
def randThreshDecideInt (numT numF numS j : ℕ) : Option Bool :=
  let dT : ℕ := Int.natAbs ((numT : ℤ) - (numS : ℤ))
  let dF : ℕ := Int.natAbs ((numF : ℤ) - (numS : ℤ))
  if 2 * dT < 2 * j + 1 ∧ 2 * j + 1 < 2 * dF then some true
  else if 2 * dF < 2 * j + 1 ∧ 2 * j + 1 < 2 * dT then some false
  else none

/-- Exact equivalence between the computable integer-numerator comparison `randThreshDecideInt`
and the real-valued midpoint grid test `randThreshDecide`. -/
theorem randThreshDecideInt_eq_real {M : ℕ} (hM : 0 < M) (numT numF numS : ℕ) (j : Fin M) :
    randThreshDecideInt numT numF numS j.1 =
      randThreshDecide
        |(numT : ℝ) / (M : ℝ) - (numS : ℝ) / (M : ℝ)|
        |(numF : ℝ) / (M : ℝ) - (numS : ℝ) / (M : ℝ)| j := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have habs : ∀ a b : ℕ,
      |(a : ℝ) / (M : ℝ) - (b : ℝ) / (M : ℝ)| =
        ((Int.natAbs ((a : ℤ) - (b : ℤ)) : ℕ) : ℝ) / (M : ℝ) := by
    intro a b
    rw [← sub_div, abs_div, abs_of_pos hMpos]
    congr 1
    have h1 : ((a : ℝ) - (b : ℝ)) = (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) := by push_cast; rfl
    rw [h1, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hlt1 : ∀ d : ℕ,
      ((d : ℝ) / (M : ℝ) < gridThreshold M j) ↔ 2 * d < 2 * j.1 + 1 := by
    intro d
    unfold gridThreshold
    rw [div_lt_div_iff_of_pos_right hMpos]
    constructor
    · intro h
      have h2 : (2 * d : ℝ) < (2 * j.1 + 1 : ℝ) := by linarith
      exact_mod_cast h2
    · intro h
      have h2 : (2 * d : ℝ) < (2 * j.1 + 1 : ℝ) := by exact_mod_cast h
      linarith
  have hlt2 : ∀ d : ℕ,
      (gridThreshold M j < (d : ℝ) / (M : ℝ)) ↔ 2 * j.1 + 1 < 2 * d := by
    intro d
    unfold gridThreshold
    rw [div_lt_div_iff_of_pos_right hMpos]
    constructor
    · intro h
      have h2 : (2 * j.1 + 1 : ℝ) < (2 * d : ℝ) := by linarith
      exact_mod_cast h2
    · intro h
      have h2 : (2 * j.1 + 1 : ℝ) < (2 * d : ℝ) := by exact_mod_cast h
      linarith
  unfold randThreshDecideInt randThreshDecide
  rw [habs numT numS, habs numF numS]
  simp only [hlt1, hlt2]

/-- Binary decoding bijection `(Fin k → Bool) ≃ Fin (2 ^ k)` mapping `k` fair coins to an exact
uniform index in `{0, ..., 2^k - 1}` (least-significant bit first). -/
def bitsToFinEquiv : ∀ k : ℕ, (Fin k → Bool) ≃ Fin (2 ^ k)
  | 0 =>
    { toFun := fun _ => ⟨0, by norm_num⟩
      invFun := fun _ i => i.elim0
      left_inv := fun _ => funext fun i => i.elim0
      right_inv := fun x => Fin.ext (by omega) }
  | k + 1 =>
    { toFun := fun bits =>
        let rest := bitsToFinEquiv k (fun j => bits j.succ)
        ⟨(if bits 0 then 1 else 0) + 2 * rest.1, by
          have h := rest.2
          rw [pow_succ']
          split_ifs <;> omega⟩
      invFun := fun m =>
        Fin.cons (decide (m.1 % 2 = 1))
          ((bitsToFinEquiv k).symm ⟨m.1 / 2, by
            have h : m.1 < 2 * 2 ^ k := by simpa [pow_succ'] using m.2
            omega⟩)
      left_inv := fun bits => by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp only [Fin.cons_zero]
          by_cases h0 : bits 0 = true
          · simp [h0]
          · simp [h0]
        · simp only [Fin.cons_succ]
          have hdiv : ((if bits 0 then 1 else 0) + 2 * (bitsToFinEquiv k (fun j => bits j.succ)).1) / 2 =
              (bitsToFinEquiv k (fun j => bits j.succ)).1 := by
            cases bits 0
            · simp
            · simp; omega
          have hfin : (⟨((if bits 0 then 1 else 0) +
              2 * (bitsToFinEquiv k (fun j => bits j.succ)).1) / 2,
              by rw [hdiv]; exact (bitsToFinEquiv k (fun j => bits j.succ)).2⟩ : Fin (2 ^ k)) =
              bitsToFinEquiv k (fun j => bits j.succ) := Fin.ext hdiv
          rw [hfin, (bitsToFinEquiv k).symm_apply_apply]
      right_inv := fun m => by
        apply Fin.ext
        dsimp only
        simp only [Fin.cons_zero, Fin.cons_succ]
        have hm2 : m.1 < 2 * 2 ^ k := by simpa [pow_succ'] using m.2
        have hright : ((bitsToFinEquiv k) ((bitsToFinEquiv k).symm ⟨m.1 / 2, by omega⟩)).1 = m.1 / 2 :=
          congrArg Fin.val ((bitsToFinEquiv k).right_inv ⟨m.1 / 2, by omega⟩)
        change (if decide (m.1 % 2 = 1) = true then 1 else 0) +
            2 * ((bitsToFinEquiv k) ((bitsToFinEquiv k).symm ⟨m.1 / 2, by omega⟩)).1 = m.1
        rw [hright]
        by_cases hmod : m.1 % 2 = 1
        · simp [hmod]; omega
        · simp [hmod]; omega }

/-- Exact fair-coin bijection `(Fin (Nat.clog 2 s) → Bool) ≃ Fin (dyadicGrid s)` generating the
randomized threshold index `J ∈ {0, ..., M - 1}` from `⌈log₂ s⌉` fair coins. -/
def gridBitsEquiv (s : ℕ) : (Fin (Nat.clog 2 s) → Bool) ≃ Fin (dyadicGrid s) :=
  bitsToFinEquiv (Nat.clog 2 s)

/-! #### Boolean-Cube Degree-1 Bessel/Parseval Bound (Eq. (2) of `prob17_book.tex`) -/

/-- Subcube of masks with coordinate `i` fixed to `bit`. -/
abbrev CondMask {n : ℕ} (i : Fin n) (bit : Bool) := {r : Mask n // r i = bit}

instance instNonemptyCondMask {n : ℕ} (i : Fin n) (bit : Bool) :
    Nonempty (CondMask i bit) :=
  ⟨⟨fun _ => bit, rfl⟩⟩

/-- Exact fair-coin bijection `(Fin (n - 1) → Bool) ≃ CondMask i bit` generating a uniform mask
conditioned on `r i = bit` from `n - 1` fair coins. -/
def condMaskBitsEquiv {n : ℕ} (i : Fin n) (bit : Bool) :
    (Fin (n - 1) → Bool) ≃ CondMask i bit :=
  match n, i with
  | n' + 1, i =>
    { toFun := fun bits => ⟨Fin.insertNth i bit bits, by simp⟩
      invFun := fun r j => r.1 (i.succAbove j)
      left_inv := fun bits => by funext j; simp
      right_inv := fun r => by
        apply Subtype.ext
        funext k
        refine Fin.succAboveCases i (by simp [r.2]) (fun j => by simp) k }

/-- Exact fair-coin count `3 s (n - 1) + ⌈log₂ s⌉` for Algorithm 1 (keeping oracle randomness
completely separate). -/
def alg1FairCoinCount (n s : ℕ) : ℕ :=
  3 * s * (n - 1) + Nat.clog 2 s

/-- Exact fair-coin bijection decoding `3 s (n - 1) + ⌈log₂ s⌉` fair coins into the three
independent batches of `s` conditional masks `(rT, rF, rS)` and the threshold index `j : Fin M`. -/
def alg1FairCoinsEquiv {n s : ℕ} (i : Fin n) :
    (Fin (alg1FairCoinCount n s) → Bool) ≃
      (Fin s → CondMask i true) × (Fin s → CondMask i true) ×
      (Fin s → CondMask i false) × Fin (dyadicGrid s) :=
  let eSplit : Fin (alg1FairCoinCount n s) ≃
      (((Fin s × Fin (n - 1)) ⊕ (Fin s × Fin (n - 1))) ⊕ (Fin s × Fin (n - 1))) ⊕
        Fin (Nat.clog 2 s) :=
    (finCongr (show alg1FairCoinCount n s =
      ((s * (n - 1) + s * (n - 1)) + s * (n - 1)) + Nat.clog 2 s by
        unfold alg1FairCoinCount; ring)).trans
    (finSumFinEquiv.symm.trans
      (Equiv.sumCongr
        (finSumFinEquiv.symm.trans
          (Equiv.sumCongr
            (finSumFinEquiv.symm.trans
              (Equiv.sumCongr finProdFinEquiv.symm finProdFinEquiv.symm))
            finProdFinEquiv.symm))
        (Equiv.refl _)))
  let eFn : (Fin (alg1FairCoinCount n s) → Bool) ≃
      ((Fin s → Fin (n - 1) → Bool) × (Fin s → Fin (n - 1) → Bool) ×
       (Fin s → Fin (n - 1) → Bool)) × (Fin (Nat.clog 2 s) → Bool) :=
    (Equiv.arrowCongr eSplit (Equiv.refl Bool)).trans
    ((Equiv.sumArrowEquivProdArrow _ _ Bool).trans
      (Equiv.prodCongr
        ((Equiv.sumArrowEquivProdArrow _ _ Bool).trans
          ((Equiv.prodCongr
            ((Equiv.sumArrowEquivProdArrow _ _ Bool).trans
              (Equiv.prodCongr (Equiv.curry _ _ _) (Equiv.curry _ _ _)))
            (Equiv.curry _ _ _)).trans
            (Equiv.prodAssoc _ _ _)))
        (Equiv.refl _)))
  eFn.trans
    ((Equiv.prodAssoc _ _ _).trans
      (Equiv.prodCongr
        (Equiv.arrowCongr (Equiv.refl _) (condMaskBitsEquiv i true))
        ((Equiv.prodAssoc _ _ _).trans
          (Equiv.prodCongr
            (Equiv.arrowCongr (Equiv.refl _) (condMaskBitsEquiv i true))
            (Equiv.prodCongr
              (Equiv.arrowCongr (Equiv.refl _) (condMaskBitsEquiv i false))
              (gridBitsEquiv s))))))

/-- Bijection between `Mask n` and `Bool × (Fin n' → Bool)` splitting off coordinate `i`. -/
def maskSplitEquiv {n : ℕ} (i : Fin n) :
    Mask n ≃ Bool × CondMask i true where
  toFun r := (r i, ⟨Function.update r i true, by simp⟩)
  invFun p := Function.update p.2.1 i p.1
  left_inv r := by
    funext j
    by_cases h : j = i
    · subst h; simp
    · simp [Function.update_of_ne h]
  right_inv p := by
    rcases p with ⟨b, ⟨r, hr⟩⟩
    refine Prod.ext (by simp) (Subtype.ext ?_)
    funext j
    by_cases h : j = i
    · subst h; simp [hr]
    · simp [Function.update_of_ne h]

/-- Bijection between `CondMask i true` and `CondMask i false` by flipping bit `i`. -/
def condMaskFlipEquiv {n : ℕ} (i : Fin n) : CondMask i true ≃ CondMask i false where
  toFun r := ⟨Function.update r.1 i false, by simp⟩
  invFun r := ⟨Function.update r.1 i true, by simp⟩
  left_inv r := by
    ext j
    by_cases h : j = i
    · subst h; simp [r.2]
    · simp [Function.update_of_ne h]
  right_inv r := by
    ext j
    by_cases h : j = i
    · subst h; simp [r.2]
    · simp [Function.update_of_ne h]

/-- Conditional expectation `E_{R | R_i = bit}[g(R)]`. -/
noncomputable def condMean {n : ℕ} (g : Mask n → ℝ) (i : Fin n) (bit : Bool) : ℝ :=
  cubeAvg (fun r : CondMask i bit => g r.1)

/-- Degree-1 Walsh–Fourier coefficient `ĝ({i}) = E_R[g(R) · (2 R_i - 1)]`. -/
noncomputable def deg1Fourier {n : ℕ} (g : Mask n → ℝ) (i : Fin n) : ℝ :=
  cubeAvg (fun r : Mask n => g r * signReal (r i))

/-- Law of total expectation along coordinate `i` of the Boolean cube. -/
lemma cubeAvg_mask_split {n : ℕ} (g : Mask n → ℝ) (i : Fin n) :
    cubeAvg g = (condMean g i true + condMean g i false) / 2 := by
  have heq := cubeAvg_congr_equiv (maskSplitEquiv i).symm g
  rw [← heq, cubeAvg_prod]
  have hbool : ∀ h : Bool → ℝ, cubeAvg h = (h true + h false) / 2 := by
    intro h; unfold cubeAvg; simp [Fintype.card_bool]
  rw [hbool]
  congr 1
  congr 1
  · unfold condMean
    refine congrArg cubeAvg (funext fun r => ?_)
    have : Function.update r.1 i true = r.1 := by
      funext j; by_cases h : j = i
      · subst h; simp [r.2]
      · simp [Function.update_of_ne h]
    simp [maskSplitEquiv, this]
  · unfold condMean
    rw [← cubeAvg_congr_equiv (condMaskFlipEquiv i) (fun r : CondMask i false => g r.1)]
    rfl

/-- Exact degree-1 Fourier coefficient identity: `ĝ({i}) = (μ_i^1 - μ_i^0) / 2`. -/
lemma deg1Fourier_eq_half_diff {n : ℕ} (g : Mask n → ℝ) (i : Fin n) :
    deg1Fourier g i = (condMean g i true - condMean g i false) / 2 := by
  unfold deg1Fourier
  rw [cubeAvg_mask_split (fun r => g r * signReal (r i)) i]
  have hT : condMean (fun r => g r * signReal (r i)) i true = condMean g i true := by
    unfold condMean
    refine congrArg cubeAvg (funext fun r => ?_)
    simp [r.2]
  have hF : condMean (fun r => g r * signReal (r i)) i false = -condMean g i false := by
    unfold condMean
    have hneg : (fun r : CondMask i false => g r.1 * signReal (r.1 i)) =
        fun r => (-1 : ℝ) * g r.1 := by
      funext r; simp [r.2]
    rw [hneg, cubeAvg_mul_left]; ring
  rw [hT, hF]; ring

lemma cubeAvg_signReal_coord {n : ℕ} (i : Fin n) :
    cubeAvg (fun r : Mask n => signReal (r i)) = 0 := by
  rw [cubeAvg_mask_split _ i]
  have hT : condMean (fun r : Mask n => signReal (r i)) i true = 1 := by
    unfold condMean
    have : (fun r : CondMask i true => signReal (r.1 i)) = fun _ => 1 := by
      funext r; simp [r.2]
    rw [this, cubeAvg_const]
  have hF : condMean (fun r : Mask n => signReal (r i)) i false = -1 := by
    unfold condMean
    have : (fun r : CondMask i false => signReal (r.1 i)) = fun _ => -1 := by
      funext r; simp [r.2]
    rw [this, cubeAvg_const]
  rw [hT, hF]; ring

lemma cubeAvg_signReal_mul_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    cubeAvg (fun r : Mask n => signReal (r i) * signReal (r j)) = 0 := by
  have h := cubeAvg_pi_mul_ne hij signReal signReal
  have h1 : cubeAvg signReal = 0 := by
    unfold cubeAvg; simp [Fintype.card_bool, signReal]
  rw [h, h1, mul_zero]

/-- **Boolean-Cube Degree-1 Bessel/Parseval Inequality**:
`∑ i, ĝ({i})² ≤ Var_R(g)`. -/
theorem boolean_cube_bessel_deg1 {n : ℕ} (g : Mask n → ℝ) :
    ∑ i : Fin n, (deg1Fourier g i) ^ 2 ≤ cubeVar g := by
  set μ := cubeAvg g
  set c : Fin n → ℝ := fun i => deg1Fourier g i
  have hnonneg : 0 ≤ cubeAvg (fun r : Mask n =>
      ((g r - μ) - ∑ i : Fin n, c i * signReal (r i)) ^ 2) :=
    cubeAvg_nonneg fun _ => sq_nonneg _
  have hexp : ∀ r : Mask n,
      ((g r - μ) - ∑ i : Fin n, c i * signReal (r i)) ^ 2 =
        (g r - μ) ^ 2 - 2 * ∑ i : Fin n, c i * ((g r - μ) * signReal (r i)) +
        ∑ i : Fin n, ∑ j : Fin n, (c i * c j) * (signReal (r i) * signReal (r j)) := by
    intro r
    have h1 : (∑ i : Fin n, c i * signReal (r i)) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, (c i * c j) * (signReal (r i) * signReal (r j)) := by
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have h2 : (g r - μ) * ∑ i : Fin n, c i * signReal (r i) =
        ∑ i : Fin n, c i * ((g r - μ) * signReal (r i)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    linarith [show ((g r - μ) - ∑ i : Fin n, c i * signReal (r i)) ^ 2 =
      (g r - μ) ^ 2 - 2 * ((g r - μ) * ∑ i : Fin n, c i * signReal (r i)) +
      (∑ i : Fin n, c i * signReal (r i)) ^ 2 by ring]
  simp_rw [hexp] at hnonneg
  rw [cubeAvg_add, cubeAvg_sub, cubeAvg_mul_left, cubeAvg_finset_sum, cubeAvg_finset_sum] at hnonneg
  have hcross : ∀ i : Fin n,
      cubeAvg (fun r : Mask n => c i * ((g r - μ) * signReal (r i))) = (c i) ^ 2 := by
    intro i
    rw [cubeAvg_mul_left]
    have hsub : (fun r : Mask n => (g r - μ) * signReal (r i)) =
        fun r => g r * signReal (r i) - μ * signReal (r i) := by
      funext r; ring
    rw [hsub, cubeAvg_sub, cubeAvg_mul_left, cubeAvg_signReal_coord, mul_zero, sub_zero]
    change c i * deg1Fourier g i = (c i) ^ 2
    dsimp [c]; ring
  have hdiag : ∀ i : Fin n,
      cubeAvg (fun r : Mask n => ∑ j : Fin n, (c i * c j) * (signReal (r i) * signReal (r j))) =
        (c i) ^ 2 := by
    intro i
    rw [cubeAvg_finset_sum]
    rw [Finset.sum_eq_single i]
    · simp_rw [cubeAvg_mul_left, ← sq, signReal_sq, cubeAvg_const, mul_one]
    · intro j _ hji
      rw [cubeAvg_mul_left, cubeAvg_signReal_mul_ne hji.symm, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hcross, hdiag] at hnonneg
  change 0 ≤ cubeVar g - 2 * ∑ i : Fin n, (c i) ^ 2 + ∑ i : Fin n, (c i) ^ 2 at hnonneg
  linarith

/-- **Boolean-Cube Parseval Drift Bound (Eq. (2) of `prob17_book.tex`)**:
for any `[0, 1]`-valued `g : Mask n → ℝ` (`n > 0`),
`E_{i ← [n]}[(μ_i^1 - μ_i^0)²] ≤ 1 / n`. -/
theorem boolean_cube_drift_sq_avg_le {n : ℕ} (_hn : 0 < n) {g : Mask n → ℝ}
    (hg : ∀ r, g r ∈ Icc (0 : ℝ) 1) :
    cubeAvg (fun i : Fin n => (condMean g i true - condMean g i false) ^ 2) ≤ 1 / (n : ℝ) := by
  have hbessel := boolean_cube_bessel_deg1 g
  have hvar := cubeVar_le_quarter_of_mem_Icc hg
  have hsum : ∑ i : Fin n, (condMean g i true - condMean g i false) ^ 2 ≤ 1 := by
    have h4 : ∑ i : Fin n, (deg1Fourier g i) ^ 2 =
        (1 / 4 : ℝ) * ∑ i : Fin n, (condMean g i true - condMean g i false) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [deg1Fourier_eq_half_diff]; ring
    linarith
  unfold cubeAvg
  rw [Fintype.card_fin]
  exact div_le_div_of_nonneg_right hsum (Nat.cast_nonneg n)

/-! #### Exact-Call-Count Interactive Oracle-Query Trees -/

section OracleQueryTree

universe u

/-- An exact-call-count interactive oracle-query tree (decision tree) making **structurally `k`
queries** in `Q`, receiving answers in `A`, and returning a final result in `R`.
At depth `0`, a tree is a final value `R`; at depth `k + 1`, it is a pair `(q, cont)` consisting
of the next query `q : Q` and the continuation `cont : A → OracleTree Q A R k`.
Because an `OracleTree Q A R k` has no direct access to any oracle function, every piece of
oracle information entering the final output must pass through its `k` query levels. -/
def OracleTree (Q A R : Type u) : ℕ → Type u
  | 0 => R
  | k + 1 => Q × (A → OracleTree Q A R k)

/-- Terminal leaf of an `OracleTree` returning `val : R` with `0` remaining queries. -/
def OracleTree.ret {Q A R : Type u} (val : R) : OracleTree Q A R 0 := val

/-- Query node of an `OracleTree` issuing `q : Q` and continuing with `cont : A → OracleTree Q A R k`. -/
def OracleTree.query {Q A R : Type u} {k : ℕ} (q : Q) (cont : A → OracleTree Q A R k) :
    OracleTree Q A R (k + 1) := (q, cont)

/-- Concatenate a length-`m` vector `f` before a length-`k` vector `g` into `Fin (k + m) → α`. -/
def finAppend {m k : ℕ} {α : Type*} (f : Fin m → α) (g : Fin k → α) : Fin (k + m) → α :=
  fun idx =>
    if h : idx.1 < m then f ⟨idx.1, h⟩
    else g ⟨idx.1 - m, by omega⟩

lemma finAppend_zero_left {k : ℕ} {α : Type*} (f : Fin 0 → α) (g : Fin k → α) :
    finAppend f g = g := by
  funext idx
  simp [finAppend]

lemma finAppend_succ_zero {m k : ℕ} {α : Type*} (f : Fin (m + 1) → α) (g : Fin k → α) :
    finAppend f g 0 = f 0 := by
  simp [finAppend]

lemma finAppend_succ_succ {m k : ℕ} {α : Type*} (f : Fin (m + 1) → α) (g : Fin k → α) :
    (fun j : Fin (k + m) => finAppend f g j.succ) = finAppend (fun j => f j.succ) g := by
  funext j
  unfold finAppend
  by_cases h : j.1 < m
  · have h' : j.1 + 1 < m + 1 := by omega
    simp [h, h', Fin.succ]
  · have h' : ¬ (j.1 + 1 < m + 1) := by omega
    simp [h, h', Fin.succ]

/-- Sequentially issue a batch of `m` queries `qs : Fin m → Q`, collecting their `m` oracle
responses into `Fin m → A` and passing them to the continuation `cont`. -/
def OracleTree.queryBatch {Q A R : Type u} :
    {m k : ℕ} → (Fin m → Q) → ((Fin m → A) → OracleTree Q A R k) → OracleTree Q A R (k + m)
  | 0, _, _, cont => cont Fin.elim0
  | _ + 1, _, qs, cont =>
    OracleTree.query (qs 0) fun a =>
      OracleTree.queryBatch (fun j => qs j.succ) fun rest =>
        cont (Fin.cons a rest)

/-- Execute an `OracleTree` of depth `k` against a tape-parameterized oracle `oracle : Q → Ω → A`
and `k` independent tapes `tapes : Fin k → Ω`, returning the final output together with the
chronological transcript `List (Q × A)` of every executed `(query, response)` pair. -/
def OracleTree.runWithTrace {Q A R : Type u} {Ω : Type*} :
    {k : ℕ} → OracleTree Q A R k → (Q → Ω → A) → (Fin k → Ω) → R × List (Q × A)
  | 0, val, _, _ => (val, [])
  | _ + 1, (q, cont), oracle, tapes =>
    let a := oracle q (tapes 0)
    let sub := OracleTree.runWithTrace (cont a) oracle (fun j => tapes j.succ)
    (sub.1, (q, a) :: sub.2)

/-- Pure oracle-free replay of an `OracleTree` given only the `k` answers `ans : Fin k → A`,
returning the final output and the list of `k` issued queries. -/
def OracleTree.evalAnswers {Q A R : Type u} :
    {k : ℕ} → OracleTree Q A R k → (Fin k → A) → R × List Q
  | 0, val, _ => (val, [])
  | _ + 1, (q, cont), ans =>
    let sub := OracleTree.evalAnswers (cont (ans 0)) (fun j => ans j.succ)
    (sub.1, q :: sub.2)

/-- Every execution of `t : OracleTree Q A R k` logs **exactly `k` `(query, response)` entries**. -/
theorem OracleTree.runWithTrace_length {Q A R : Type u} {Ω : Type*} {k : ℕ}
    (t : OracleTree Q A R k) (oracle : Q → Ω → A) (tapes : Fin k → Ω) :
    (OracleTree.runWithTrace t oracle tapes).2.length = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rcases t with ⟨q, cont⟩
    simp only [OracleTree.runWithTrace, List.length_cons]
    rw [ih]

/-- **Transcript Soundness**: for every step `m : Fin k`, the `m`-th logged response in
`OracleTree.runWithTrace t oracle tapes` equals `oracle` evaluated on the `m`-th logged query
and `tapes m`. -/
theorem OracleTree.runWithTrace_getElem_snd {Q A R : Type u} {Ω : Type*} {k : ℕ}
    (t : OracleTree Q A R k) (oracle : Q → Ω → A) (tapes : Fin k → Ω)
    (m : Fin k) :
    let tr := (OracleTree.runWithTrace t oracle tapes).2
    have hm : m.1 < tr.length := by rw [OracleTree.runWithTrace_length]; exact m.2
    (tr[m.1]'hm).2 = oracle (tr[m.1]'hm).1 (tapes m) := by
  induction k with
  | zero => exact Fin.elim0 m
  | succ k ih =>
    rcases t with ⟨q, cont⟩
    refine Fin.cases ?_ (fun m' => ?_) m
    · rfl
    · simpa [OracleTree.runWithTrace] using ih (cont (oracle q (tapes 0))) (fun j => tapes j.succ) m'

/-- **Exact Oracle-Free Replay**: feeding the `k` logged answers from
`OracleTree.runWithTrace t oracle tapes` back into `OracleTree.evalAnswers` (with no access to
`oracle` or `tapes`) recovers both the exact output and the exact list of `k` issued queries. -/
theorem OracleTree.runWithTrace_eq_evalAnswers {Q A R : Type u} {Ω : Type*} {k : ℕ}
    (t : OracleTree Q A R k) (oracle : Q → Ω → A) (tapes : Fin k → Ω) :
    let out := OracleTree.runWithTrace t oracle tapes
    let ans : Fin k → A := fun m =>
      (out.2[m.1]'(by rw [OracleTree.runWithTrace_length]; exact m.2)).2
    (out.1, out.2.map Prod.fst) = OracleTree.evalAnswers t ans := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rcases t with ⟨q, cont⟩
    have hsub := ih (cont (oracle q (tapes 0))) (fun j => tapes j.succ)
    dsimp only at hsub ⊢
    simp only [OracleTree.runWithTrace, OracleTree.evalAnswers, List.map_cons,
      Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ]
    have h1 := congrArg Prod.fst hsub
    have h2 := congrArg Prod.snd hsub
    exact Prod.ext h1 (congrArg (List.cons q) h2)

/-- **Strict Answer-Determination (Non-Bypassability)**: for any fixed `t : OracleTree Q A R k`,
if two executions against arbitrary (possibly distinct) oracles and tape spaces log the same `k`
answers (`map Prod.snd`), then they produce the **identical output and identical transcript**. -/
theorem OracleTree.runWithTrace_eq_of_answers_eq {Q A R : Type u} {Ω₁ Ω₂ : Type*} {k : ℕ}
    (t : OracleTree Q A R k)
    (oracle₁ : Q → Ω₁ → A) (tapes₁ : Fin k → Ω₁)
    (oracle₂ : Q → Ω₂ → A) (tapes₂ : Fin k → Ω₂)
    (hans : (OracleTree.runWithTrace t oracle₁ tapes₁).2.map Prod.snd =
            (OracleTree.runWithTrace t oracle₂ tapes₂).2.map Prod.snd) :
    OracleTree.runWithTrace t oracle₁ tapes₁ = OracleTree.runWithTrace t oracle₂ tapes₂ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rcases t with ⟨q, cont⟩
    simp only [OracleTree.runWithTrace, List.map_cons, List.cons.injEq] at hans ⊢
    rcases hans with ⟨ha, hrest⟩
    rw [ha] at hrest ⊢
    have hrec := ih (cont (oracle₂ q (tapes₂ 0))) (fun j => tapes₁ j.succ) (fun j => tapes₂ j.succ) hrest
    rw [hrec]

lemma OracleTree.runWithTrace_ret {Q A R : Type u} {Ω : Type*}
    (val : R) (oracle : Q → Ω → A) (tapes : Fin 0 → Ω) :
    OracleTree.runWithTrace (OracleTree.ret (Q := Q) (A := A) val) oracle tapes = (val, []) := rfl

/-- Unwinding `OracleTree.runWithTrace` across a sequential batch `OracleTree.queryBatch`. -/
theorem OracleTree.runWithTrace_queryBatch {Q A R : Type u} {Ω : Type*} {m k : ℕ}
    (qs : Fin m → Q) (cont : (Fin m → A) → OracleTree Q A R k)
    (oracle : Q → Ω → A) (tapes₁ : Fin m → Ω) (tapes₂ : Fin k → Ω) :
    OracleTree.runWithTrace (OracleTree.queryBatch qs cont) oracle (finAppend tapes₁ tapes₂) =
      ((OracleTree.runWithTrace (cont (fun ℓ => oracle (qs ℓ) (tapes₁ ℓ))) oracle tapes₂).1,
       List.ofFn (fun ℓ => (qs ℓ, oracle (qs ℓ) (tapes₁ ℓ))) ++
         (OracleTree.runWithTrace (cont (fun ℓ => oracle (qs ℓ) (tapes₁ ℓ))) oracle tapes₂).2) := by
  induction m with
  | zero =>
    rw [finAppend_zero_left]
    simp only [OracleTree.queryBatch, List.ofFn_zero, List.nil_append]
    have hfun : (Fin.elim0 : Fin 0 → A) = (fun ℓ : Fin 0 => oracle (qs ℓ) (tapes₁ ℓ)) :=
      funext fun ℓ => Fin.elim0 ℓ
    rw [hfun]
  | succ m' ih =>
    simp only [OracleTree.queryBatch, OracleTree.query, OracleTree.runWithTrace, finAppend_succ_zero,
      finAppend_succ_succ, List.ofFn_succ, List.cons_append]
    rw [ih (fun j => qs j.succ) (fun rest => cont (Fin.cons (oracle (qs 0) (tapes₁ 0)) rest))
      (fun j => tapes₁ j.succ)]
    have hcons :
        Fin.cons (oracle (qs 0) (tapes₁ 0)) (fun j : Fin m' => oracle (qs j.succ) (tapes₁ j.succ)) =
          (fun ℓ : Fin (m' + 1) => oracle (qs ℓ) (tapes₁ ℓ)) := by
      funext ℓ
      exact Fin.cases rfl (fun _ => rfl) ℓ
    simp only [hcons]

end OracleQueryTree

/-! #### Algorithm 1 Exact Execution, Fair-Coin/Call Cost Model & Theorem 1 Proof -/

section Alg1

variable {n s : ℕ} {W : Type*}

/-- A general randomized Boolean oracle `F(r, z, w) : PMF Bool` respects the mask `r` if its output
distribution depends on `z` only on coordinates where `r j = true` (`F(r, z_r, w)`).
Modeling the oracle as an input-dependent Bernoulli kernel covers deterministic oracles,
bounded fair-tape oracles, and arbitrary (including irrational-probability) randomized oracles. -/
def RespectsMaskKernel (F : Mask n → SignVec n → W → PMF Bool) : Prop :=
  ∀ r z z' w, (∀ j, r j = true → z j = z' j) → F r z w = F r z' w

/-- Expected oracle output `g_{z,w}(r) := Pr[F(r, z_r, w) = 1] ∈ [0, 1]`. -/
noncomputable def oracleMeanK (F : Mask n → SignVec n → W → PMF Bool)
    (r : Mask n) (z : SignVec n) (w : W) : ℝ :=
  (F r z w true).toReal

lemma oracleMeanK_eq_pmfAvg (F : Mask n → SignVec n → W → PMF Bool)
    (r : Mask n) (z : SignVec n) (w : W) :
    oracleMeanK F r z w = pmfAvg (F r z w) boolToReal := by
  unfold oracleMeanK pmfAvg
  simp [boolToReal]

lemma oracleMeanK_mem_Icc (F : Mask n → SignVec n → W → PMF Bool)
    (r : Mask n) (z : SignVec n) (w : W) :
    oracleMeanK F r z w ∈ Icc (0 : ℝ) 1 := by
  rw [oracleMeanK_eq_pmfAvg]
  refine ⟨pmfAvg_nonneg _ fun b => (boolToReal_mem_Icc b).1, ?_⟩
  calc pmfAvg (F r z w) boolToReal
      ≤ pmfAvg (F r z w) (fun _ => (1 : ℝ)) := pmfAvg_le_pmfAvg _ fun b => (boolToReal_mem_Icc b).2
    _ = 1 := pmfAvg_one _

/-- Conditional oracle mean `μ_t^b := E_{R | R_i = 1, F}[F(R, z^b_R, w)]`. -/
noncomputable def muBitK (F : Mask n → SignVec n → W → PMF Bool)
    (i : Fin n) (z : SignVec n) (w : W) (b : Bool) : ℝ :=
  condMean (fun r => oracleMeanK F r (setCoord z i b) w) i true

/-- Baseline conditional oracle mean `μ_t^* := E_{R | R_i = 0, F}[F(R, z_R, w)]`. -/
noncomputable def muStarK (F : Mask n → SignVec n → W → PMF Bool)
    (i : Fin n) (z : SignVec n) (w : W) : ℝ :=
  condMean (fun r => oracleMeanK F r z w) i false

/-- Signal gap `D(t) := |μ_t^{z_i} - μ_t^{-z_i}|`. -/
noncomputable def signalGapK (F : Mask n → SignVec n → W → PMF Bool)
    (i : Fin n) (z : SignVec n) (w : W) : ℝ :=
  |muBitK F i z w (z i) - muBitK F i z w (!(z i))|

/-- Conditioning drift `Δ(t) := |μ_t^{z_i} - μ_t^*|`. -/
noncomputable def condDriftK (F : Mask n → SignVec n → W → PMF Bool)
    (i : Fin n) (z : SignVec n) (w : W) : ℝ :=
  |muBitK F i z w (z i) - muStarK F i z w|

lemma muBitK_mem_Icc (F : Mask n → SignVec n → W → PMF Bool)
    (i : Fin n) (z : SignVec n) (w : W) (b : Bool) :
    muBitK F i z w b ∈ Icc (0 : ℝ) 1 := by
  unfold muBitK condMean
  refine ⟨cubeAvg_nonneg fun r => (oracleMeanK_mem_Icc F r.1 _ w).1, ?_⟩
  calc cubeAvg (fun r : CondMask i true => oracleMeanK F r.1 (setCoord z i b) w)
      ≤ cubeAvg (fun _ : CondMask i true => (1 : ℝ)) :=
        cubeAvg_le_cubeAvg fun r => (oracleMeanK_mem_Icc F r.1 _ w).2
    _ = 1 := cubeAvg_const 1

lemma muStarK_mem_Icc (F : Mask n → SignVec n → W → PMF Bool)
    (i : Fin n) (z : SignVec n) (w : W) :
    muStarK F i z w ∈ Icc (0 : ℝ) 1 := by
  unfold muStarK condMean
  refine ⟨cubeAvg_nonneg fun r => (oracleMeanK_mem_Icc F r.1 _ w).1, ?_⟩
  calc cubeAvg (fun r : CondMask i false => oracleMeanK F r.1 z w)
      ≤ cubeAvg (fun _ : CondMask i false => (1 : ℝ)) :=
        cubeAvg_le_cubeAvg fun r => (oracleMeanK_mem_Icc F r.1 _ w).2
    _ = 1 := cubeAvg_const 1

lemma signalGapK_le_one (F : Mask n → SignVec n → W → PMF Bool)
    (i : Fin n) (z : SignVec n) (w : W) :
    signalGapK F i z w ≤ 1 := by
  unfold signalGapK
  have h1 := muBitK_mem_Icc F i z w (z i)
  have h2 := muBitK_mem_Icc F i z w (!(z i))
  rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma condDriftK_le_one (F : Mask n → SignVec n → W → PMF Bool)
    (i : Fin n) (z : SignVec n) (w : W) :
    condDriftK F i z w ≤ 1 := by
  unfold condDriftK
  have h1 := muBitK_mem_Icc F i z w (z i)
  have h2 := muStarK_mem_Icc F i z w
  rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- Computable dyadic integer numerator `∑ ℓ, dyadicWeightInt s ℓ · ans_ℓ ∈ {0, ..., M}`. -/
def empMuNum (s : ℕ) (ans : Fin s → Bool) : ℕ :=
  ∑ ℓ : Fin s, if ans ℓ then dyadicWeightInt s ℓ else 0

/-- Normalized dyadic empirical mean `empMuNum s ans / M = ∑ ℓ, θ_ℓ · ans_ℓ`. -/
noncomputable def empMuReal (s : ℕ) (ans : Fin s → Bool) : ℝ :=
  ∑ ℓ : Fin s, dyadicWeight s ℓ * boolToReal (ans ℓ)

lemma empMuNum_le_dyadicGrid (hs : 0 < s) (ans : Fin s → Bool) :
    empMuNum s ans ≤ dyadicGrid s := by
  unfold empMuNum
  calc ∑ ℓ : Fin s, (if ans ℓ then dyadicWeightInt s ℓ else 0)
      ≤ ∑ ℓ : Fin s, dyadicWeightInt s ℓ :=
        Finset.sum_le_sum fun ℓ _ => by split_ifs <;> omega
    _ = dyadicGrid s := sum_dyadicWeightInt hs

lemma empMuReal_eq_div (s : ℕ) (ans : Fin s → Bool) :
    empMuReal s ans = (empMuNum s ans : ℝ) / (dyadicGrid s : ℝ) := by
  unfold empMuReal empMuNum dyadicWeight
  rw [Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  cases ans ℓ <;> simp [boolToReal]

/-- **Oracle-free computable query tree of Algorithm 1**:
given `(s, i, z, coins)` (with **no access to any oracle function, side information `w`, or oracle
tapes `ω`**), decodes `(rT, rF, rS, j)` via `alg1FairCoinsEquiv` and constructs an
`OracleTree (Mask n × SignVec n) Bool (Option Bool) (s * 3)` that issues strictly `3 * s` queries
across the three batches (`T`, `F`, `S`), computes exact integer numerators `empMuNum` from the
received oracle responses, and decides via `randThreshDecideInt` (pure integer arithmetic, zero
real comparisons). -/
def alg1OracleTree (s : ℕ) (i : Fin n) (z : SignVec n)
    (coins : Fin (alg1FairCoinCount n s) → Bool) :
    OracleTree (Mask n × SignVec n) Bool (Option Bool) (s * 3) :=
  let (rT, rF, rS, j) := alg1FairCoinsEquiv (s := s) i coins
  let zT := setCoord z i true
  let zF := setCoord z i false
  OracleTree.queryBatch (fun ℓ : Fin s => ((rT ℓ).1, zT)) fun ansT =>
    OracleTree.queryBatch (fun ℓ : Fin s => ((rF ℓ).1, zF)) fun ansF =>
      OracleTree.queryBatch (fun ℓ : Fin s => ((rS ℓ).1, zT)) fun ansS =>
        OracleTree.ret
          (randThreshDecideInt (empMuNum s ansT) (empMuNum s ansF) (empMuNum s ansS) j.1)

/-- The oracle-query tree `alg1OracleTree` is structurally independent of the hidden coordinate `z i`
even before any oracle is supplied. -/
theorem alg1OracleTree_indep_of_coord (s : ℕ)
    (i : Fin n) {z z' : SignVec n} (hz : ∀ j, j ≠ i → z j = z' j)
    (coins : Fin (alg1FairCoinCount n s) → Bool) :
    alg1OracleTree s i z coins = alg1OracleTree s i z' coins := by
  unfold alg1OracleTree
  rw [setCoord_eq_of_ne true hz, setCoord_eq_of_ne false hz]

/-- **Computable instrumented execution of Algorithm 1** on raw fair coins
`coins : Fin (alg1FairCoinCount n s) → Bool` and a deterministic/tape-fixed oracle `eval`:
executes `alg1OracleTree s i z coins` via `OracleTree.runWithTrace`, charging one oracle call per
query node and logging every `(query, response)` pair `((r, z'), ans)` along the single traversal.
This formalizes the exact fair-coin count `3 s (n - 1) + ⌈log₂ s⌉` and exact executed oracle-call
count `3 s` (`6 n` at `s = 2 n`), with the output strictly determined by the `3 s` logged oracle
responses and oracle randomness kept separate from Algorithm 1's fair coins.
(Bit-level Turing-machine runtime on arbitrary `w : W` is outside this algebraic query model.) -/
def alg1ExecWithTrace {Ω : Type*} (s : ℕ)
    (eval : Mask n → SignVec n → W → Ω → Bool)
    (i : Fin n) (z : SignVec n) (w : W)
    (coins : Fin (alg1FairCoinCount n s) → Bool)
    (ωT ωF ωS : Fin s → Ω) :
    Option Bool × List ((Mask n × SignVec n) × Bool) :=
  OracleTree.runWithTrace (alg1OracleTree s i z coins)
    (fun q ω => eval q.1 q.2 w ω)
    (finAppend ωT (finAppend ωF (finAppend ωS Fin.elim0)))

/-- Exact batch-expanded form of `alg1ExecWithTrace` derived from unwinding the single
`OracleTree.runWithTrace` traversal across the three sequential `queryBatch` stages. -/
theorem alg1ExecWithTrace_eq_expanded {Ω : Type*} (s : ℕ)
    (eval : Mask n → SignVec n → W → Ω → Bool)
    (i : Fin n) (z : SignVec n) (w : W)
    (coins : Fin (alg1FairCoinCount n s) → Bool)
    (ωT ωF ωS : Fin s → Ω) :
    let (rT, rF, rS, j) := alg1FairCoinsEquiv (s := s) i coins
    let zT := setCoord z i true
    let zF := setCoord z i false
    let ansT : Fin s → Bool := fun ℓ => eval (rT ℓ).1 zT w (ωT ℓ)
    let ansF : Fin s → Bool := fun ℓ => eval (rF ℓ).1 zF w (ωF ℓ)
    let ansS : Fin s → Bool := fun ℓ => eval (rS ℓ).1 zT w (ωS ℓ)
    alg1ExecWithTrace s eval i z w coins ωT ωF ωS =
      (randThreshDecideInt (empMuNum s ansT) (empMuNum s ansF) (empMuNum s ansS) j.1,
       List.ofFn (fun ℓ : Fin s => (((rT ℓ).1, zT), ansT ℓ)) ++
       List.ofFn (fun ℓ : Fin s => (((rF ℓ).1, zF), ansF ℓ)) ++
       List.ofFn (fun ℓ : Fin s => (((rS ℓ).1, zT), ansS ℓ))) := by
  unfold alg1ExecWithTrace alg1OracleTree
  rcases alg1FairCoinsEquiv (s := s) i coins with ⟨rT, rF, rS, j⟩
  dsimp only
  rw [OracleTree.runWithTrace_queryBatch, OracleTree.runWithTrace_queryBatch,
      OracleTree.runWithTrace_queryBatch]
  simp only [OracleTree.runWithTrace_ret, List.append_nil, List.append_assoc]

/-- Algorithm 1 executes **exactly `3 * s` oracle calls** on every input and coin string
(derived directly from the depth `s * 3` of `alg1OracleTree` via `OracleTree.runWithTrace_length`). -/
theorem alg1ExecWithTrace_call_count {Ω : Type*} (s : ℕ)
    (eval : Mask n → SignVec n → W → Ω → Bool)
    (i : Fin n) (z : SignVec n) (w : W)
    (coins : Fin (alg1FairCoinCount n s) → Bool)
    (ωT ωF ωS : Fin s → Ω) :
    (alg1ExecWithTrace s eval i z w coins ωT ωF ωS).2.length = 3 * s := by
  unfold alg1ExecWithTrace
  rw [OracleTree.runWithTrace_length, Nat.mul_comm]

/-- At `s = 2 * n`, Algorithm 1 executes **exactly `6 * n` oracle calls**. -/
theorem alg1ExecWithTrace_call_count_2n {Ω : Type*}
    (eval : Mask n → SignVec n → W → Ω → Bool)
    (i : Fin n) (z : SignVec n) (w : W)
    (coins : Fin (alg1FairCoinCount n (2 * n)) → Bool)
    (ωT ωF ωS : Fin (2 * n) → Ω) :
    (alg1ExecWithTrace (2 * n) eval i z w coins ωT ωF ωS).2.length = 6 * n := by
  rw [alg1ExecWithTrace_call_count]
  omega

/-- **Transcript Soundness for Algorithm 1**: every logged entry `m : Fin (s * 3)` in
`(alg1ExecWithTrace ...).2` records an actual evaluation of `eval` on the logged query `(r, z')`
and the `m`-th independent oracle tape. -/
theorem alg1ExecWithTrace_trace_sound {Ω : Type*} (s : ℕ)
    (eval : Mask n → SignVec n → W → Ω → Bool)
    (i : Fin n) (z : SignVec n) (w : W)
    (coins : Fin (alg1FairCoinCount n s) → Bool)
    (ωT ωF ωS : Fin s → Ω) (m : Fin (s * 3)) :
    let tr := (alg1ExecWithTrace s eval i z w coins ωT ωF ωS).2
    have hm : m.1 < tr.length := by
      have hlen : tr.length = 3 * s := alg1ExecWithTrace_call_count s eval i z w coins ωT ωF ωS
      have hm' := m.2
      omega
    (tr[m.1]'hm).2 =
      eval (tr[m.1]'hm).1.1 (tr[m.1]'hm).1.2 w
        (finAppend ωT (finAppend ωF (finAppend ωS Fin.elim0)) m) :=
  OracleTree.runWithTrace_getElem_snd (alg1OracleTree s i z coins)
    (fun q ω => eval q.1 q.2 w ω)
    (finAppend ωT (finAppend ωF (finAppend ωS Fin.elim0))) m

/-- **Oracle-Free Replay for Algorithm 1**: feeding only the `3 * s` logged Boolean responses from
`alg1ExecWithTrace` into `OracleTree.evalAnswers (alg1OracleTree s i z coins)` (with no access to
`eval`, `w`, or `ω`) recovers both the exact output and the exact list of `3 * s` issued queries. -/
theorem alg1ExecWithTrace_replay {Ω : Type*} (s : ℕ)
    (eval : Mask n → SignVec n → W → Ω → Bool)
    (i : Fin n) (z : SignVec n) (w : W)
    (coins : Fin (alg1FairCoinCount n s) → Bool)
    (ωT ωF ωS : Fin s → Ω) :
    let out := alg1ExecWithTrace s eval i z w coins ωT ωF ωS
    let ans : Fin (s * 3) → Bool := fun m =>
      (out.2[m.1]'(by
        have hlen : out.2.length = 3 * s := alg1ExecWithTrace_call_count s eval i z w coins ωT ωF ωS
        have hm' := m.2
        omega)).2
    (out.1, out.2.map Prod.fst) = OracleTree.evalAnswers (alg1OracleTree s i z coins) ans :=
  OracleTree.runWithTrace_eq_evalAnswers (alg1OracleTree s i z coins)
    (fun q ω => eval q.1 q.2 w ω)
    (finAppend ωT (finAppend ωF (finAppend ωS Fin.elim0)))

/-- **Strict Trace-Determination (Non-Bypassability) for Algorithm 1**:
if two executions of `alg1ExecWithTrace` on the same `(s, i, z, coins)` — even against completely
different oracles `eval₁, eval₂`, side-information types/values `w₁, w₂`, and tape spaces `Ω₁, Ω₂`
— log the same `3 * s` Boolean oracle responses, then they produce the **identical output and
identical query-response transcript**. -/
theorem alg1ExecWithTrace_output_determined_by_trace {W₁ W₂ Ω₁ Ω₂ : Type*} (s : ℕ)
    (eval₁ : Mask n → SignVec n → W₁ → Ω₁ → Bool)
    (eval₂ : Mask n → SignVec n → W₂ → Ω₂ → Bool)
    (i : Fin n) (z : SignVec n) (w₁ : W₁) (w₂ : W₂)
    (coins : Fin (alg1FairCoinCount n s) → Bool)
    (ωT₁ ωF₁ ωS₁ : Fin s → Ω₁) (ωT₂ ωF₂ ωS₂ : Fin s → Ω₂)
    (hans : (alg1ExecWithTrace s eval₁ i z w₁ coins ωT₁ ωF₁ ωS₁).2.map Prod.snd =
            (alg1ExecWithTrace s eval₂ i z w₂ coins ωT₂ ωF₂ ωS₂).2.map Prod.snd) :
    alg1ExecWithTrace s eval₁ i z w₁ coins ωT₁ ωF₁ ωS₁ =
      alg1ExecWithTrace s eval₂ i z w₂ coins ωT₂ ωF₂ ωS₂ :=
  OracleTree.runWithTrace_eq_of_answers_eq (alg1OracleTree s i z coins)
    (fun q ω => eval₁ q.1 q.2 w₁ ω) (finAppend ωT₁ (finAppend ωF₁ (finAppend ωS₁ Fin.elim0)))
    (fun q ω => eval₂ q.1 q.2 w₂ ω) (finAppend ωT₂ (finAppend ωF₂ (finAppend ωS₂ Fin.elim0)))
    hans

/-- The computable instrumented execution never inspects the hidden coordinate `z i`
(both its output and its entire `(query, response)` trace are invariant under changing `z i`). -/
theorem alg1ExecWithTrace_indep_of_coord {Ω : Type*} (s : ℕ)
    (eval : Mask n → SignVec n → W → Ω → Bool)
    (i : Fin n) {z z' : SignVec n} (hz : ∀ j, j ≠ i → z j = z' j) (w : W)
    (coins : Fin (alg1FairCoinCount n s) → Bool)
    (ωT ωF ωS : Fin s → Ω) :
    alg1ExecWithTrace s eval i z w coins ωT ωF ωS =
      alg1ExecWithTrace s eval i z' w coins ωT ωF ωS := by
  unfold alg1ExecWithTrace
  rw [alg1OracleTree_indep_of_coord s i hz coins]

/-- Single-call joint `PMF` on `CondMask i bit × Bool`: draw `r ← CondMask i bit` uniformly
(via `n - 1` fair coins) and evaluate the randomized oracle `F r (setCoord z i b) w : PMF Bool`. -/
noncomputable def singleCallPMF (F : Mask n → SignVec n → W → PMF Bool)
    (i : Fin n) (bit : Bool) (z : SignVec n) (w : W) (b : Bool) :
    PMF (CondMask i bit × Bool) :=
  ⟨fun p => ((Fintype.card (CondMask i bit) : ℝ≥0∞)⁻¹) * F p.1.1 (setCoord z i b) w p.2, by
    convert hasSum_fintype (fun p : CondMask i bit × Bool =>
      ((Fintype.card (CondMask i bit) : ℝ≥0∞)⁻¹) * F p.1.1 (setCoord z i b) w p.2) using 1
    rw [Fintype.sum_prod_type]
    dsimp only
    have h1 : ∀ r : CondMask i bit, ∑ out : Bool, F r.1 (setCoord z i b) w out = 1 := fun r =>
      (hasSum_fintype (fun out => F r.1 (setCoord z i b) w out)).unique
        (F r.1 (setCoord z i b) w).2
    have hsum : ∑ r : CondMask i bit, ∑ out : Bool,
        ((Fintype.card (CondMask i bit) : ℝ≥0∞)⁻¹) * F r.1 (setCoord z i b) w out =
        ∑ _r : CondMask i bit, (Fintype.card (CondMask i bit) : ℝ≥0∞)⁻¹ := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.mul_sum, h1 r, mul_one]
    rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hc0 : (Fintype.card (CondMask i bit) : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    exact (ENNReal.mul_inv_cancel hc0 (ENNReal.natCast_ne_top _)).symm⟩

lemma singleCallPMF_indep_of_coord (F : Mask n → SignVec n → W → PMF Bool)
    (i : Fin n) (bit : Bool) {z z' : SignVec n} (hz : ∀ j, j ≠ i → z j = z' j)
    (w : W) (b : Bool) :
    singleCallPMF F i bit z w b = singleCallPMF F i bit z' w b := by
  ext p
  change ((Fintype.card (CondMask i bit) : ℝ≥0∞)⁻¹) * F p.1.1 (setCoord z i b) w p.2 =
    ((Fintype.card (CondMask i bit) : ℝ≥0∞)⁻¹) * F p.1.1 (setCoord z' i b) w p.2
  rw [setCoord_eq_of_ne b hz]

lemma pmfAvg_singleCallPMF_bool (F : Mask n → SignVec n → W → PMF Bool)
    (i : Fin n) (bit : Bool) (z : SignVec n) (w : W) (b : Bool) :
    pmfAvg (singleCallPMF F i bit z w b) (fun p => boolToReal p.2) =
      condMean (fun r => oracleMeanK F r (setCoord z i b) w) i bit := by
  unfold pmfAvg singleCallPMF condMean cubeAvg oracleMeanK
  rw [Fintype.sum_prod_type, Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ => ?_
  change ∑ x : Bool,
      (((Fintype.card (CondMask i bit) : ℝ≥0∞)⁻¹) * F r.1 (setCoord z i b) w x).toReal *
        boolToReal x = _
  simp only [Fintype.sum_bool, boolToReal, ↓reduceIte, Bool.false_eq_true, mul_one, mul_zero,
    add_zero]
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_inv_mul]

/-- Joint `PMF` of Algorithm 1's three independent batches of `s` queries `(sT, sF, sS)` for a
general randomized Boolean oracle `F : Mask n → SignVec n → W → PMF Bool`. -/
noncomputable def alg1BatchPMF (s : ℕ) (F : Mask n → SignVec n → W → PMF Bool)
    (i : Fin n) (z : SignVec n) (w : W) :
    PMF ((Fin s → CondMask i true × Bool) ×
         (Fin s → CondMask i true × Bool) ×
         (Fin s → CondMask i false × Bool)) :=
  prodPMF (iidPMF s (singleCallPMF F i true z w true))
    (prodPMF (iidPMF s (singleCallPMF F i true z w false))
             (iidPMF s (singleCallPMF F i false z w true)))

/-- Output of Algorithm 1 given the Boolean oracle outcomes `(ansT, ansF, ansS)` and threshold
index `j : Fin M`, defined directly via the computable integer decision rule `randThreshDecideInt`. -/
def alg1Decide (s : ℕ) (ansT ansF ansS : Fin s → Bool) (j : Fin (dyadicGrid s)) : Option Bool :=
  randThreshDecideInt (empMuNum s ansT) (empMuNum s ansF) (empMuNum s ansS) j.1

lemma alg1Decide_eq_real (s : ℕ) (ansT ansF ansS : Fin s → Bool) (j : Fin (dyadicGrid s)) :
    alg1Decide s ansT ansF ansS j =
      randThreshDecide
        |empMuReal s ansT - empMuReal s ansS|
        |empMuReal s ansF - empMuReal s ansS| j := by
  unfold alg1Decide
  rw [empMuReal_eq_div, empMuReal_eq_div, empMuReal_eq_div]
  exact randThreshDecideInt_eq_real (dyadicGrid_pos s) _ _ _ j

/-- Conditional probability `Pr[G_s^F(i, z_{-i}, w) = some b | t]` averaged over all `3s(n-1) +
⌈log₂ s⌉` fair coins of Algorithm 1 and all `3s` independent oracle draws from `F`. -/
noncomputable def alg1ProbK (s : ℕ) (F : Mask n → SignVec n → W → PMF Bool)
    (i : Fin n) (z : SignVec n) (w : W) (b : Bool) : ℝ :=
  pmfAvg (alg1BatchPMF s F i z w) (fun p =>
    cubeAvg (fun j : Fin (dyadicGrid s) =>
      if alg1Decide s (fun ℓ => (p.1 ℓ).2) (fun ℓ => (p.2.1 ℓ).2) (fun ℓ => (p.2.2 ℓ).2) j = some b
      then (1 : ℝ) else 0))

/-- Algorithm 1's output probability `alg1ProbK` never depends on the hidden coordinate `z i`! -/
theorem alg1ProbK_indep_of_coord (s : ℕ) (F : Mask n → SignVec n → W → PMF Bool)
    (i : Fin n) {z z' : SignVec n} (hz : ∀ j, j ≠ i → z j = z' j) (w : W) (b : Bool) :
    alg1ProbK s F i z w b = alg1ProbK s F i z' w b := by
  unfold alg1ProbK alg1BatchPMF
  rw [singleCallPMF_indep_of_coord F i true hz w true,
      singleCallPMF_indep_of_coord F i true hz w false,
      singleCallPMF_indep_of_coord F i false hz w true]

lemma alg1ProbK_mem_Icc (s : ℕ) (F : Mask n → SignVec n → W → PMF Bool)
    (i : Fin n) (z : SignVec n) (w : W) (b : Bool) :
    alg1ProbK s F i z w b ∈ Icc (0 : ℝ) 1 := by
  have : Nonempty (Fin (dyadicGrid s)) := ⟨⟨0, dyadicGrid_pos s⟩⟩
  unfold alg1ProbK
  refine ⟨pmfAvg_nonneg _ fun p => cubeAvg_nonneg fun j => by split_ifs <;> norm_num, ?_⟩
  calc pmfAvg (alg1BatchPMF s F i z w) _
      ≤ pmfAvg (alg1BatchPMF s F i z w) (fun _ => (1 : ℝ)) :=
        pmfAvg_le_pmfAvg _ fun p => by
          calc cubeAvg _ ≤ cubeAvg (fun _ : Fin (dyadicGrid s) => (1 : ℝ)) :=
                cubeAvg_le_cubeAvg fun j => by split_ifs <;> norm_num
            _ = 1 := cubeAvg_const 1
    _ = 1 := pmfAvg_one _

lemma empDeltaReal_grid_int (hs : 0 < s) (ansB ansS : Fin s → Bool) :
    ∃ a : ℕ, a ≤ dyadicGrid s ∧
      |empMuReal s ansB - empMuReal s ansS| = (a : ℝ) / (dyadicGrid s : ℝ) := by
  have hB_le := empMuNum_le_dyadicGrid hs ansB
  have hS_le := empMuNum_le_dyadicGrid hs ansS
  refine ⟨Int.natAbs ((empMuNum s ansB : ℤ) - (empMuNum s ansS : ℤ)), by omega, ?_⟩
  rw [empMuReal_eq_div, empMuReal_eq_div, ← sub_div, abs_div,
      abs_of_pos (a := (dyadicGrid s : ℝ)) (Nat.cast_pos.mpr (dyadicGrid_pos s))]
  congr 1
  have h1 : (empMuNum s ansB : ℝ) - (empMuNum s ansS : ℝ) =
      (((empMuNum s ansB : ℤ) - (empMuNum s ansS : ℤ) : ℤ) : ℝ) := by push_cast; rfl
  rw [h1, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

/-- **Exact conditional probability identity for Algorithm 1 (Eq. (4) of `prob17_book.tex`)**:
`Pr[G_s^F(i, z_{-i}, w) = b | t] = E[max(0, Δ̃^{-b} - Δ̃^b) | t]`. -/
theorem alg1ProbK_eq_expected_max_diff (hs : 0 < s)
    (F : Mask n → SignVec n → W → PMF Bool)
    (i : Fin n) (z : SignVec n) (w : W) (b : Bool) :
    alg1ProbK s F i z w b =
      pmfAvg (alg1BatchPMF s F i z w) (fun p =>
        max 0 (|empMuReal s (fun ℓ => ((if b then p.2.1 else p.1) ℓ).2) -
                empMuReal s (fun ℓ => (p.2.2 ℓ).2)| -
               |empMuReal s (fun ℓ => ((if b then p.1 else p.2.1) ℓ).2) -
                empMuReal s (fun ℓ => (p.2.2 ℓ).2)|)) := by
  unfold alg1ProbK pmfAvg
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  dsimp only
  obtain ⟨aT, haT, hT⟩ := empDeltaReal_grid_int hs (fun ℓ => (p.1 ℓ).2) (fun ℓ => (p.2.2 ℓ).2)
  obtain ⟨aF, haF, hF⟩ := empDeltaReal_grid_int hs (fun ℓ => (p.2.1 ℓ).2) (fun ℓ => (p.2.2 ℓ).2)
  have havg :
      cubeAvg (fun j : Fin (dyadicGrid s) =>
        if alg1Decide s (fun ℓ => (p.1 ℓ).2) (fun ℓ => (p.2.1 ℓ).2) (fun ℓ => (p.2.2 ℓ).2) j = some b
        then (1 : ℝ) else 0) =
      cubeAvg (fun j : Fin (dyadicGrid s) =>
        if randThreshDecide ((aT : ℝ) / (dyadicGrid s : ℝ)) ((aF : ℝ) / (dyadicGrid s : ℝ)) j = some b
        then (1 : ℝ) else 0) := by
    refine congrArg cubeAvg (funext fun j => ?_)
    rw [alg1Decide_eq_real, hT, hF]
  rw [havg, randThreshDecide_prob_exact (dyadicGrid_pos s) haT haF b]
  cases b <;> simp [hT, hF]

lemma singleCallPMF_star_mean {F : Mask n → SignVec n → W → PMF Bool}
    (hF : RespectsMaskKernel F) (i : Fin n) (z : SignVec n) (w : W) :
    pmfAvg (singleCallPMF F i false z w true) (fun p => boolToReal p.2) = muStarK F i z w := by
  rw [pmfAvg_singleCallPMF_bool]
  unfold muStarK condMean oracleMeanK
  refine congrArg cubeAvg (funext fun r => ?_)
  dsimp only
  have heq : F r.1 (setCoord z i true) w = F r.1 z w := by
    refine hF r.1 (setCoord z i true) z w fun j hj => ?_
    have hji : j ≠ i := by intro h; subst h; exact absurd hj (by simp [r.2])
    simp [setCoord, Function.update_of_ne hji]
  rw [heq]

/-- **Per-triplet bias–variance bound on `(Δ̃^{z_i})²`**:
`E[(Δ̃^{z_i})² | t] ≤ Δ(t)² + 1 / M`. -/
theorem alg1_empDelta_sq_le (hs : 0 < s) {F : Mask n → SignVec n → W → PMF Bool}
    (hF : RespectsMaskKernel F) (i : Fin n) (z : SignVec n) (w : W) :
    pmfAvg (prodPMF (iidPMF s (singleCallPMF F i true z w (z i)))
                    (iidPMF s (singleCallPMF F i false z w true)))
      (fun p => |empMuReal s (fun ℓ => (p.1 ℓ).2) - empMuReal s (fun ℓ => (p.2 ℓ).2)| ^ 2) ≤
      (condDriftK F i z w) ^ 2 + 1 / (dyadicGrid s : ℝ) := by
  let ν₁ := singleCallPMF F i true z w (z i)
  let ν₂ := singleCallPMF F i false z w true
  let f : CondMask i true × Bool → ℝ := fun q => boolToReal q.2
  let g : CondMask i false × Bool → ℝ := fun q => boolToReal q.2
  have hfun : (fun p : (Fin s → CondMask i true × Bool) × (Fin s → CondMask i false × Bool) =>
      |empMuReal s (fun ℓ => (p.1 ℓ).2) - empMuReal s (fun ℓ => (p.2 ℓ).2)| ^ 2) =
      fun p => ((∑ ℓ : Fin s, dyadicWeight s ℓ * f (p.1 ℓ)) -
                (∑ ℓ : Fin s, dyadicWeight s ℓ * g (p.2 ℓ))) ^ 2 := by
    funext p; rw [sq_abs]; rfl
  rw [hfun, pmfAvg_weightedSum_sub_sq ν₁ ν₂ (dyadicWeight s) (sum_dyadicWeight hs) f g]
  have hEf : pmfAvg ν₁ f = muBitK F i z w (z i) := pmfAvg_singleCallPMF_bool F i true z w (z i)
  have hEg : pmfAvg ν₂ g = muStarK F i z w := singleCallPMF_star_mean hF i z w
  have hVf : pmfVar ν₁ f ≤ 1 / 4 := pmfVar_le_quarter_of_mem_Icc ν₁ fun _ => boolToReal_mem_Icc _
  have hVg : pmfVar ν₂ g ≤ 1 / 4 := pmfVar_le_quarter_of_mem_Icc ν₂ fun _ => boolToReal_mem_Icc _
  have hθ2 := sum_dyadicWeight_sq_le hs
  rw [hEf, hEg]
  unfold condDriftK
  rw [sq_abs]
  have hVsum : pmfVar ν₁ f + pmfVar ν₂ g ≤ 1 / 2 := by linarith
  have hVsum_nn : 0 ≤ pmfVar ν₁ f + pmfVar ν₂ g := add_nonneg (pmfVar_nonneg _ _) (pmfVar_nonneg _ _)
  have hprod : (∑ ℓ : Fin s, (dyadicWeight s ℓ) ^ 2) * (pmfVar ν₁ f + pmfVar ν₂ g) ≤
      (2 / (dyadicGrid s : ℝ)) * (1 / 2) :=
    mul_le_mul hθ2 hVsum hVsum_nn (by positivity)
  have hcancel : (2 / (dyadicGrid s : ℝ)) * (1 / 2) = 1 / (dyadicGrid s : ℝ) := by ring
  linarith

/-- **Per-triplet Jensen lower bound on `E[Δ̃^{-z_i} | t]` (Eq. (6) of `prob17_book.tex`)**:
`E[Δ̃^{-z_i} | t] ≥ D(t) - Δ(t)`. -/
theorem alg1_empDelta_opp_ge (hs : 0 < s) {F : Mask n → SignVec n → W → PMF Bool}
    (hF : RespectsMaskKernel F) (i : Fin n) (z : SignVec n) (w : W) :
    pmfAvg (prodPMF (iidPMF s (singleCallPMF F i true z w (!(z i))))
                    (iidPMF s (singleCallPMF F i false z w true)))
      (fun p => |empMuReal s (fun ℓ => (p.1 ℓ).2) - empMuReal s (fun ℓ => (p.2 ℓ).2)|) ≥
      signalGapK F i z w - condDriftK F i z w := by
  let ν₁ := singleCallPMF F i true z w (!(z i))
  let ν₂ := singleCallPMF F i false z w true
  let f : CondMask i true × Bool → ℝ := fun q => boolToReal q.2
  let g : CondMask i false × Bool → ℝ := fun q => boolToReal q.2
  have hEf : pmfAvg ν₁ f = muBitK F i z w (!(z i)) :=
    pmfAvg_singleCallPMF_bool F i true z w (!(z i))
  have hEg : pmfAvg ν₂ g = muStarK F i z w := singleCallPMF_star_mean hF i z w
  have hjensen := abs_pmfAvg_le (prodPMF (iidPMF s ν₁) (iidPMF s ν₂))
    (fun p => empMuReal s (fun ℓ => (p.1 ℓ).2) - empMuReal s (fun ℓ => (p.2 ℓ).2))
  have hmean :
      pmfAvg (prodPMF (iidPMF s ν₁) (iidPMF s ν₂))
        (fun p => empMuReal s (fun ℓ => (p.1 ℓ).2) - empMuReal s (fun ℓ => (p.2 ℓ).2)) =
      muBitK F i z w (!(z i)) - muStarK F i z w := by
    rw [pmfAvg_sub,
        pmfAvg_prod_left (iidPMF s ν₁) (iidPMF s ν₂) (fun a => empMuReal s (fun ℓ => (a ℓ).2)),
        pmfAvg_prod_right (iidPMF s ν₁) (iidPMF s ν₂) (fun b => empMuReal s (fun ℓ => (b ℓ).2))]
    change pmfAvg (iidPMF s ν₁) (fun a => ∑ ℓ : Fin s, dyadicWeight s ℓ * f (a ℓ)) -
           pmfAvg (iidPMF s ν₂) (fun b => ∑ ℓ : Fin s, dyadicWeight s ℓ * g (b ℓ)) = _
    rw [pmfAvg_iid_weightedSum, pmfAvg_iid_weightedSum, sum_dyadicWeight hs, one_mul, one_mul,
        hEf, hEg]
  rw [hmean] at hjensen
  have htri : signalGapK F i z w ≤ |muBitK F i z w (!(z i)) - muStarK F i z w| + condDriftK F i z w := by
    unfold signalGapK condDriftK
    have heq : muBitK F i z w (z i) - muBitK F i z w (!(z i)) =
        (muBitK F i z w (z i) - muStarK F i z w) + (muStarK F i z w - muBitK F i z w (!(z i))) := by
      ring
    rw [heq]
    calc |(muBitK F i z w (z i) - muStarK F i z w) + (muStarK F i z w - muBitK F i z w (!(z i)))|
        ≤ |muBitK F i z w (z i) - muStarK F i z w| + |muStarK F i z w - muBitK F i z w (!(z i))| :=
          abs_add_le _ _
      _ = |muBitK F i z w (!(z i)) - muStarK F i z w| + |muBitK F i z w (z i) - muStarK F i z w| := by
          rw [abs_sub_comm (muStarK F i z w), add_comm]
  linarith

/-- First-moment lower bound on signal gap (Eq. (3) of `prob17_book.tex`) over arbitrary side
information `W : Type*` and arbitrary randomized Boolean oracle `F : Mask n → SignVec n → W → PMF Bool`:
if `|E[F(R, Z_R, W) - F(R, Z_R^{(I)}, W)]| ≥ γ`, then `E[D(I, Z, W)] ≥ 2 γ`. -/
lemma expected_signalGap_ge (hn : 0 < n) (μ : PMF (SignVec n × W))
    {F : Mask n → SignVec n → W → PMF Bool} (hF : RespectsMaskKernel F)
    {γ : ℝ}
    (hadv : γ ≤ |pmfExp μ (fun zw =>
      cubeAvg (fun i : Fin n =>
        cubeAvg (fun r : Mask n =>
          oracleMeanK F r zw.1 zw.2 - oracleMeanK F r (flipCoord zw.1 i) zw.2)))|) :
    2 * γ ≤ pmfExp μ (fun zw => cubeAvg (fun i : Fin n => signalGapK F i zw.1 zw.2)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hinner : ∀ (zw : SignVec n × W) (i : Fin n),
      cubeAvg (fun r : Mask n =>
        oracleMeanK F r zw.1 zw.2 - oracleMeanK F r (flipCoord zw.1 i) zw.2) =
        (muBitK F i zw.1 zw.2 (zw.1 i) - muBitK F i zw.1 zw.2 (!(zw.1 i))) / 2 := by
    intro zw i
    rw [cubeAvg_mask_split _ i]
    have hfalse : condMean (fun r : Mask n =>
        oracleMeanK F r zw.1 zw.2 - oracleMeanK F r (flipCoord zw.1 i) zw.2) i false = 0 := by
      unfold condMean
      have h0 : (fun r : CondMask i false =>
          oracleMeanK F r.1 zw.1 zw.2 - oracleMeanK F r.1 (flipCoord zw.1 i) zw.2) =
          fun _ => 0 := by
        funext r
        have heq : oracleMeanK F r.1 zw.1 zw.2 = oracleMeanK F r.1 (flipCoord zw.1 i) zw.2 := by
          unfold oracleMeanK
          congr 2
          refine hF r.1 zw.1 (flipCoord zw.1 i) zw.2 fun j hj => ?_
          have hji : j ≠ i := by intro h; subst h; exact absurd hj (by simp [r.2])
          exact (flipCoord_apply_ne zw.1 hji).symm
        rw [heq, sub_self]
      rw [h0, cubeAvg_const]
    have htrue : condMean (fun r : Mask n =>
        oracleMeanK F r zw.1 zw.2 - oracleMeanK F r (flipCoord zw.1 i) zw.2) i true =
        muBitK F i zw.1 zw.2 (zw.1 i) - muBitK F i zw.1 zw.2 (!(zw.1 i)) := by
      unfold condMean muBitK
      rw [cubeAvg_sub]
      simp [setCoord_self, setCoord_not]
      rfl
    rw [htrue, hfalse, add_zero]
  simp_rw [hinner] at hadv
  have hbd_inner : ∀ zw : SignVec n × W,
      |cubeAvg (fun i : Fin n =>
        (muBitK F i zw.1 zw.2 (zw.1 i) - muBitK F i zw.1 zw.2 (!(zw.1 i))) / 2)| ≤ 1 := by
    intro zw
    calc |cubeAvg (fun i : Fin n =>
            (muBitK F i zw.1 zw.2 (zw.1 i) - muBitK F i zw.1 zw.2 (!(zw.1 i))) / 2)|
        ≤ cubeAvg (fun i : Fin n =>
            |(muBitK F i zw.1 zw.2 (zw.1 i) - muBitK F i zw.1 zw.2 (!(zw.1 i))) / 2|) :=
          abs_cubeAvg_le _
      _ ≤ cubeAvg (fun _ : Fin n => (1 : ℝ)) := by
          refine cubeAvg_le_cubeAvg fun i => ?_
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have hsg : signalGapK F i zw.1 zw.2 ≤ 1 := signalGapK_le_one F i zw.1 zw.2
          unfold signalGapK at hsg
          linarith
      _ = 1 := cubeAvg_const 1
  have hbd_sig : ∀ zw : SignVec n × W,
      |cubeAvg (fun i : Fin n =>
        |(muBitK F i zw.1 zw.2 (zw.1 i) - muBitK F i zw.1 zw.2 (!(zw.1 i))) / 2|)| ≤ 1 := by
    intro zw
    rw [abs_of_nonneg (cubeAvg_nonneg fun _ => abs_nonneg _)]
    calc cubeAvg (fun i : Fin n =>
            |(muBitK F i zw.1 zw.2 (zw.1 i) - muBitK F i zw.1 zw.2 (!(zw.1 i))) / 2|)
        ≤ cubeAvg (fun _ : Fin n => (1 : ℝ)) := by
          refine cubeAvg_le_cubeAvg fun i => ?_
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have hsg := signalGapK_le_one F i zw.1 zw.2
          unfold signalGapK at hsg
          linarith
      _ = 1 := cubeAvg_const 1
  have hbound : |pmfExp μ (fun zw =>
      cubeAvg (fun i : Fin n =>
        (muBitK F i zw.1 zw.2 (zw.1 i) - muBitK F i zw.1 zw.2 (!(zw.1 i))) / 2))| ≤
      (1 / 2) * pmfExp μ (fun zw => cubeAvg (fun i : Fin n => signalGapK F i zw.1 zw.2)) := by
    calc |pmfExp μ (fun zw =>
            cubeAvg (fun i : Fin n =>
              (muBitK F i zw.1 zw.2 (zw.1 i) - muBitK F i zw.1 zw.2 (!(zw.1 i))) / 2))|
        ≤ pmfExp μ (fun zw =>
            |cubeAvg (fun i : Fin n =>
              (muBitK F i zw.1 zw.2 (zw.1 i) - muBitK F i zw.1 zw.2 (!(zw.1 i))) / 2)|) :=
          abs_pmfExp_le μ hbd_inner
      _ ≤ pmfExp μ (fun zw =>
            cubeAvg (fun i : Fin n =>
              |(muBitK F i zw.1 zw.2 (zw.1 i) - muBitK F i zw.1 zw.2 (!(zw.1 i))) / 2|)) := by
          refine pmfExp_le μ
            (summable_pmf_mul_of_bounded μ (C := 1) fun zw => by rw [abs_abs]; exact hbd_inner zw)
            (summable_pmf_mul_of_bounded μ hbd_sig)
            (fun zw => abs_cubeAvg_le _)
      _ = (1 / 2) * pmfExp μ (fun zw => cubeAvg (fun i : Fin n => signalGapK F i zw.1 zw.2)) := by
          rw [← pmfExp_mul_left]
          refine congrArg (pmfExp μ) (funext fun zw => ?_)
          rw [← cubeAvg_mul_left]
          refine congrArg cubeAvg (funext fun i => ?_)
          unfold signalGapK
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          ring
  linarith

/-- **Theorem 1 of `prob17_book.tex` (Variance-Only, `γ`-Oblivious Randomized-Threshold Predictor)**:
For every `n > 0`, `s > 0`, **arbitrary side-information type `W : Type*`** (no finiteness
assumption — covers `{0, 1}^*`, `Fin n → ℤ`, etc.), arbitrary joint distribution
`μ : PMF (SignVec n × W)`, and **arbitrary input-dependent randomized Boolean oracle**
`F : Mask n → SignVec n → W → PMF Bool` respecting the mask with single-coordinate flip advantage
`≥ γ`, setting `M := dyadicGrid s = 2 ^ ⌈log₂ s⌉`:
1. **False-guess error (independent of `γ`!)**:
   `Pr[G_s^F(I, Z_{-I}, W) = -Z_I] ≤ √(1/n + 1/M)`.
2. **Hit probability**:
   `Pr[G_s^F(I, Z_{-I}, W) = Z_I] ≥ 2γ - 1/√n - √(1/n + 1/M)`.

Moreover, `alg1FairCoinsEquiv`, `alg1OracleTree`, and `alg1ExecWithTrace` certify that Algorithm 1
uses exactly `3 s (n - 1) + ⌈log₂ s⌉` fair coins, executes an oracle-query tree of depth `3 s`
(with output determined solely by the `3 s` logged responses), and compares only integer numerators
via `randThreshDecideInt`. -/
theorem theorem1_randomized_threshold_predictor
    (hn : 0 < n) (hs : 0 < s) (μ : PMF (SignVec n × W))
    {F : Mask n → SignVec n → W → PMF Bool} (hF : RespectsMaskKernel F)
    {γ : ℝ}
    (hadv : γ ≤ |pmfExp μ (fun zw =>
      cubeAvg (fun i : Fin n =>
        cubeAvg (fun r : Mask n =>
          oracleMeanK F r zw.1 zw.2 - oracleMeanK F r (flipCoord zw.1 i) zw.2)))|) :
    pmfExp μ (fun zw => cubeAvg (fun i : Fin n => alg1ProbK s F i zw.1 zw.2 (!(zw.1 i)))) ≤
      Real.sqrt (1 / (n : ℝ) + 1 / (dyadicGrid s : ℝ)) ∧
    2 * γ - 1 / Real.sqrt (n : ℝ) - Real.sqrt (1 / (n : ℝ) + 1 / (dyadicGrid s : ℝ)) ≤
      pmfExp μ (fun zw => cubeAvg (fun i : Fin n => alg1ProbK s F i zw.1 zw.2 (zw.1 i))) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  -- Boundedness helpers for pmfExp summability
  have hbd_drift : ∀ zw : SignVec n × W,
      |cubeAvg (fun i : Fin n => condDriftK F i zw.1 zw.2)| ≤ 1 := by
    intro zw
    rw [abs_of_nonneg (cubeAvg_nonneg fun i => by unfold condDriftK; exact abs_nonneg _)]
    exact (cubeAvg_le_cubeAvg fun i => condDriftK_le_one F i zw.1 zw.2).trans_eq (cubeAvg_const 1)
  have hbd_drift2 : ∀ zw : SignVec n × W,
      |cubeAvg (fun i : Fin n => (condDriftK F i zw.1 zw.2) ^ 2)| ≤ 1 := by
    intro zw
    rw [abs_of_nonneg (cubeAvg_nonneg fun _ => sq_nonneg _)]
    refine (cubeAvg_le_cubeAvg fun i => ?_).trans_eq (cubeAvg_const 1)
    have h0 : 0 ≤ condDriftK F i zw.1 zw.2 := by unfold condDriftK; exact abs_nonneg _
    have h1 : condDriftK F i zw.1 zw.2 ≤ 1 := condDriftK_le_one F i zw.1 zw.2
    nlinarith
  have hbd_sig : ∀ zw : SignVec n × W,
      |cubeAvg (fun i : Fin n => signalGapK F i zw.1 zw.2)| ≤ 1 := by
    intro zw
    rw [abs_of_nonneg (cubeAvg_nonneg fun i => by unfold signalGapK; exact abs_nonneg _)]
    exact (cubeAvg_le_cubeAvg fun i => signalGapK_le_one F i zw.1 zw.2).trans_eq (cubeAvg_const 1)
  have hbd_prob : ∀ (flip : Bool → Bool) (zw : SignVec n × W),
      |cubeAvg (fun i : Fin n => alg1ProbK s F i zw.1 zw.2 (flip (zw.1 i)))| ≤ 1 := by
    intro flip zw
    rw [abs_of_nonneg (cubeAvg_nonneg fun i => (alg1ProbK_mem_Icc s F i zw.1 zw.2 _).1)]
    exact (cubeAvg_le_cubeAvg fun i => (alg1ProbK_mem_Icc s F i zw.1 zw.2 _).2).trans_eq (cubeAvg_const 1)
  -- Step 1: Parseval bound on E[Δ²] and Cauchy–Schwarz bound on E[Δ]
  have hDelta2 : pmfExp μ (fun zw => cubeAvg (fun i : Fin n => (condDriftK F i zw.1 zw.2) ^ 2)) ≤
      1 / (n : ℝ) := by
    calc pmfExp μ (fun zw => cubeAvg (fun i : Fin n => (condDriftK F i zw.1 zw.2) ^ 2))
        ≤ pmfExp μ (fun _ => 1 / (n : ℝ)) := by
          refine pmfExp_le μ
            (summable_pmf_mul_of_bounded μ hbd_drift2)
            (summable_pmf_mul_of_bounded μ (C := |1 / (n : ℝ)|) fun _ => le_rfl)
            fun zw => ?_
          have h := boolean_cube_drift_sq_avg_le hn
            (g := fun r => oracleMeanK F r zw.1 zw.2)
            (fun r => oracleMeanK_mem_Icc F r zw.1 zw.2)
          convert h using 2
          funext i
          unfold condDriftK muBitK muStarK
          rw [sq_abs, setCoord_self]
      _ = 1 / (n : ℝ) := pmfExp_const μ _
  have hDelta1 : pmfExp μ (fun zw => cubeAvg (fun i : Fin n => condDriftK F i zw.1 zw.2)) ≤
      1 / Real.sqrt (n : ℝ) := by
    have hsq : (pmfExp μ (fun zw => cubeAvg (fun i : Fin n => condDriftK F i zw.1 zw.2))) ^ 2 ≤
        1 / (n : ℝ) := by
      calc (pmfExp μ (fun zw => cubeAvg (fun i : Fin n => condDriftK F i zw.1 zw.2))) ^ 2
          ≤ pmfExp μ (fun zw => (cubeAvg (fun i : Fin n => condDriftK F i zw.1 zw.2)) ^ 2) :=
            sq_pmfExp_le_pmfExp_sq μ hbd_drift
        _ ≤ pmfExp μ (fun zw => cubeAvg (fun i : Fin n => (condDriftK F i zw.1 zw.2) ^ 2)) := by
            refine pmfExp_le μ ?_ (summable_pmf_mul_of_bounded μ hbd_drift2)
              fun zw => sq_cubeAvg_le_cubeAvg_sq _
            refine summable_pmf_mul_of_bounded μ (C := 1) fun zw => ?_
            rw [abs_of_nonneg (sq_nonneg _)]
            have h := hbd_drift zw
            simpa [sq_abs] using sq_le_sq' (by linarith [(abs_le.mp h).1]) (abs_le.mp h).2
        _ ≤ 1 / (n : ℝ) := hDelta2
    have hnn : 0 ≤ pmfExp μ (fun zw => cubeAvg (fun i : Fin n => condDriftK F i zw.1 zw.2)) :=
      pmfExp_nonneg μ fun _ => cubeAvg_nonneg fun _ => abs_nonneg _
    calc pmfExp μ (fun zw => cubeAvg (fun i : Fin n => condDriftK F i zw.1 zw.2))
        = Real.sqrt ((pmfExp μ (fun zw => cubeAvg (fun i : Fin n => condDriftK F i zw.1 zw.2))) ^ 2) :=
          (Real.sqrt_sq hnn).symm
      _ ≤ Real.sqrt (1 / (n : ℝ)) := Real.sqrt_le_sqrt hsq
      _ = 1 / Real.sqrt (n : ℝ) := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  -- Step 2: Expected empirical drift E[Δ̃^{Z_I}] ≤ √(1/n + 1/M)
  let empDeltaSelf : Fin n → SignVec n → W → ℝ := fun i z w =>
    pmfAvg (prodPMF (iidPMF s (singleCallPMF F i true z w (z i)))
                    (iidPMF s (singleCallPMF F i false z w true)))
      (fun p => |empMuReal s (fun ℓ => (p.1 ℓ).2) - empMuReal s (fun ℓ => (p.2 ℓ).2)|)
  have hemp_le1 : ∀ (i : Fin n) (z : SignVec n) (w : W), empDeltaSelf i z w ≤ 1 := by
    intro i z w
    dsimp [empDeltaSelf]
    calc pmfAvg _ _ ≤ pmfAvg _ (fun _ => (1 : ℝ)) := by
          refine pmfAvg_le_pmfAvg _ fun p => ?_
          obtain ⟨a, ha, hEq⟩ := empDeltaReal_grid_int hs (fun ℓ => (p.1 ℓ).2) (fun ℓ => (p.2 ℓ).2)
          rw [hEq, div_le_one (Nat.cast_pos.mpr (dyadicGrid_pos s))]
          exact_mod_cast ha
      _ = 1 := pmfAvg_one _
  have hbd_emp : ∀ zw : SignVec n × W,
      |cubeAvg (fun i : Fin n => empDeltaSelf i zw.1 zw.2)| ≤ 1 := by
    intro zw
    rw [abs_of_nonneg (cubeAvg_nonneg fun i => pmfAvg_nonneg _ fun _ => abs_nonneg _)]
    exact (cubeAvg_le_cubeAvg fun i => hemp_le1 i zw.1 zw.2).trans_eq (cubeAvg_const 1)
  have hEmpSelf_le :
      pmfExp μ (fun zw => cubeAvg (fun i : Fin n => empDeltaSelf i zw.1 zw.2)) ≤
        Real.sqrt (1 / (n : ℝ) + 1 / (dyadicGrid s : ℝ)) := by
    have hbd_emp_sq : ∀ zw : SignVec n × W,
        |cubeAvg (fun i : Fin n => (empDeltaSelf i zw.1 zw.2) ^ 2)| ≤ 1 := by
      intro zw
      rw [abs_of_nonneg (cubeAvg_nonneg fun _ => sq_nonneg _)]
      refine (cubeAvg_le_cubeAvg fun i => ?_).trans_eq (cubeAvg_const 1)
      have h0 : 0 ≤ empDeltaSelf i zw.1 zw.2 := pmfAvg_nonneg _ fun _ => abs_nonneg _
      have h1 := hemp_le1 i zw.1 zw.2
      nlinarith
    have hbd_emp_sq2 : ∀ zw : SignVec n × W,
        |cubeAvg (fun i : Fin n =>
          pmfAvg (prodPMF (iidPMF s (singleCallPMF F i true zw.1 zw.2 (zw.1 i)))
                          (iidPMF s (singleCallPMF F i false zw.1 zw.2 true)))
            (fun p => |empMuReal s (fun ℓ => (p.1 ℓ).2) - empMuReal s (fun ℓ => (p.2 ℓ).2)| ^ 2))| ≤ 1 := by
      intro zw
      rw [abs_of_nonneg (cubeAvg_nonneg fun _ => pmfAvg_nonneg _ fun _ => sq_nonneg _)]
      refine (cubeAvg_le_cubeAvg fun i => ?_).trans_eq (cubeAvg_const 1)
      calc pmfAvg _ _ ≤ pmfAvg _ (fun _ => (1 : ℝ)) := by
            refine pmfAvg_le_pmfAvg _ fun p => ?_
            obtain ⟨a, ha, hEq⟩ := empDeltaReal_grid_int hs (fun ℓ => (p.1 ℓ).2) (fun ℓ => (p.2 ℓ).2)
            rw [hEq]
            have h0 : 0 ≤ (a : ℝ) / (dyadicGrid s : ℝ) := by positivity
            have h1 : (a : ℝ) / (dyadicGrid s : ℝ) ≤ 1 := by
              rw [div_le_one (Nat.cast_pos.mpr (dyadicGrid_pos s))]; exact_mod_cast ha
            nlinarith
        _ = 1 := pmfAvg_one _
    have hsq :
        (pmfExp μ (fun zw => cubeAvg (fun i : Fin n => empDeltaSelf i zw.1 zw.2))) ^ 2 ≤
          1 / (n : ℝ) + 1 / (dyadicGrid s : ℝ) := by
      calc (pmfExp μ (fun zw => cubeAvg (fun i : Fin n => empDeltaSelf i zw.1 zw.2))) ^ 2
          ≤ pmfExp μ (fun zw => (cubeAvg (fun i : Fin n => empDeltaSelf i zw.1 zw.2)) ^ 2) :=
            sq_pmfExp_le_pmfExp_sq μ hbd_emp
        _ ≤ pmfExp μ (fun zw => cubeAvg (fun i : Fin n => (empDeltaSelf i zw.1 zw.2) ^ 2)) := by
            refine pmfExp_le μ ?_ (summable_pmf_mul_of_bounded μ hbd_emp_sq)
              fun zw => sq_cubeAvg_le_cubeAvg_sq _
            refine summable_pmf_mul_of_bounded μ (C := 1) fun zw => ?_
            rw [abs_of_nonneg (sq_nonneg _)]
            have h := hbd_emp zw
            simpa [sq_abs] using sq_le_sq' (by linarith [(abs_le.mp h).1]) (abs_le.mp h).2
        _ ≤ pmfExp μ (fun zw => cubeAvg (fun i : Fin n =>
              pmfAvg (prodPMF (iidPMF s (singleCallPMF F i true zw.1 zw.2 (zw.1 i)))
                              (iidPMF s (singleCallPMF F i false zw.1 zw.2 true)))
                (fun p => |empMuReal s (fun ℓ => (p.1 ℓ).2) - empMuReal s (fun ℓ => (p.2 ℓ).2)| ^ 2))) :=
            pmfExp_le μ (summable_pmf_mul_of_bounded μ hbd_emp_sq)
              (summable_pmf_mul_of_bounded μ hbd_emp_sq2)
              fun zw => cubeAvg_le_cubeAvg fun i => sq_pmfAvg_le_pmfAvg_sq _ _
        _ ≤ pmfExp μ (fun zw => cubeAvg (fun i : Fin n =>
              (condDriftK F i zw.1 zw.2) ^ 2 + 1 / (dyadicGrid s : ℝ))) := by
            refine pmfExp_le μ (summable_pmf_mul_of_bounded μ hbd_emp_sq2) ?_
              fun zw => cubeAvg_le_cubeAvg fun i => alg1_empDelta_sq_le hs hF i zw.1 zw.2
            simp_rw [cubeAvg_add, cubeAvg_const]
            exact (summable_pmf_mul_of_bounded μ hbd_drift2).add
              (summable_pmf_mul_of_bounded μ (C := |1 / (dyadicGrid s : ℝ)|) fun _ => le_rfl)
              |> fun h => by simpa [mul_add] using h
        _ = pmfExp μ (fun zw => cubeAvg (fun i : Fin n => (condDriftK F i zw.1 zw.2) ^ 2)) +
              1 / (dyadicGrid s : ℝ) := by
            simp_rw [cubeAvg_add, cubeAvg_const]
            rw [pmfExp_add μ (summable_pmf_mul_of_bounded μ hbd_drift2)
              (summable_pmf_mul_of_bounded μ (C := |1 / (dyadicGrid s : ℝ)|) fun _ => le_rfl),
              pmfExp_const]
        _ ≤ 1 / (n : ℝ) + 1 / (dyadicGrid s : ℝ) := by linarith
    have hnn : 0 ≤ pmfExp μ (fun zw => cubeAvg (fun i : Fin n => empDeltaSelf i zw.1 zw.2)) :=
      pmfExp_nonneg μ fun _ => cubeAvg_nonneg fun _ => pmfAvg_nonneg _ fun _ => abs_nonneg _
    calc pmfExp μ (fun zw => cubeAvg (fun i : Fin n => empDeltaSelf i zw.1 zw.2))
        = Real.sqrt ((pmfExp μ (fun zw => cubeAvg (fun i : Fin n => empDeltaSelf i zw.1 zw.2))) ^ 2) :=
          (Real.sqrt_sq hnn).symm
      _ ≤ Real.sqrt (1 / (n : ℝ) + 1 / (dyadicGrid s : ℝ)) := Real.sqrt_le_sqrt hsq
  -- Step 3: Pointwise bounds linking alg1ProbK to empDeltaSelf and empDeltaOpp
  have hmarg_T : ∀ (i : Fin n) (z : SignVec n) (w : W)
      (g : (Fin s → CondMask i true × Bool) × (Fin s → CondMask i false × Bool) → ℝ),
      pmfAvg (alg1BatchPMF s F i z w) (fun p => g (p.1, p.2.2)) =
        pmfAvg (prodPMF (iidPMF s (singleCallPMF F i true z w true))
                        (iidPMF s (singleCallPMF F i false z w true))) g := by
    intro i z w g
    unfold alg1BatchPMF
    rw [pmfAvg_prod, pmfAvg_prod]
    congr 1; funext sT
    exact pmfAvg_prod_right _ _ (fun sS => g (sT, sS))
  have hmarg_F : ∀ (i : Fin n) (z : SignVec n) (w : W)
      (g : (Fin s → CondMask i true × Bool) × (Fin s → CondMask i false × Bool) → ℝ),
      pmfAvg (alg1BatchPMF s F i z w) (fun p => g (p.2.1, p.2.2)) =
        pmfAvg (prodPMF (iidPMF s (singleCallPMF F i true z w false))
                        (iidPMF s (singleCallPMF F i false z w true))) g := by
    intro i z w g
    unfold alg1BatchPMF
    rw [pmfAvg_prod_right]
  have herr_pt : ∀ (i : Fin n) (z : SignVec n) (w : W),
      alg1ProbK s F i z w (!(z i)) ≤ empDeltaSelf i z w := by
    intro i z w
    rw [alg1ProbK_eq_expected_max_diff hs]
    have hle : pmfAvg (alg1BatchPMF s F i z w) (fun p =>
        max 0 (|empMuReal s (fun ℓ => ((if !(z i) then p.2.1 else p.1) ℓ).2) -
                empMuReal s (fun ℓ => (p.2.2 ℓ).2)| -
               |empMuReal s (fun ℓ => ((if !(z i) then p.1 else p.2.1) ℓ).2) -
                empMuReal s (fun ℓ => (p.2.2 ℓ).2)|)) ≤
      pmfAvg (alg1BatchPMF s F i z w) (fun p =>
        |empMuReal s (fun ℓ => ((if z i then p.1 else p.2.1) ℓ).2) -
         empMuReal s (fun ℓ => (p.2.2 ℓ).2)|) := by
      refine pmfAvg_le_pmfAvg _ fun p => ?_
      have hmax : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → max 0 (x - y) ≤ x := fun x y hx hy =>
        max_le hx (by linarith)
      cases hzi : z i <;> simp only [Bool.not_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
      · exact hmax _ _ (abs_nonneg _) (abs_nonneg _)
      · exact hmax _ _ (abs_nonneg _) (abs_nonneg _)
    refine hle.trans_eq ?_
    cases hzi : z i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      simpa [empDeltaSelf, hzi] using hmarg_F i z w
        (fun q => |empMuReal s (fun ℓ => (q.1 ℓ).2) - empMuReal s (fun ℓ => (q.2 ℓ).2)|)
    · simp only [↓reduceIte]
      simpa [empDeltaSelf, hzi] using hmarg_T i z w
        (fun q => |empMuReal s (fun ℓ => (q.1 ℓ).2) - empMuReal s (fun ℓ => (q.2 ℓ).2)|)
  have hhit_pt : ∀ (i : Fin n) (z : SignVec n) (w : W),
      signalGapK F i z w - condDriftK F i z w - empDeltaSelf i z w ≤ alg1ProbK s F i z w (z i) := by
    intro i z w
    rw [alg1ProbK_eq_expected_max_diff hs]
    let empDeltaOpp : ℝ :=
      pmfAvg (prodPMF (iidPMF s (singleCallPMF F i true z w (!(z i))))
                      (iidPMF s (singleCallPMF F i false z w true)))
        (fun q => |empMuReal s (fun ℓ => (q.1 ℓ).2) - empMuReal s (fun ℓ => (q.2 ℓ).2)|)
    have hdiff : empDeltaOpp - empDeltaSelf i z w =
        pmfAvg (alg1BatchPMF s F i z w) (fun p =>
          |empMuReal s (fun ℓ => ((if z i then p.2.1 else p.1) ℓ).2) -
           empMuReal s (fun ℓ => (p.2.2 ℓ).2)| -
          |empMuReal s (fun ℓ => ((if z i then p.1 else p.2.1) ℓ).2) -
           empMuReal s (fun ℓ => (p.2.2 ℓ).2)|) := by
      rw [pmfAvg_sub]
      cases hzi : z i
      · simp only [Bool.false_eq_true, ↓reduceIte]
        congr 1
        · symm
          simpa [empDeltaOpp, hzi] using hmarg_T i z w
            (fun q => |empMuReal s (fun ℓ => (q.1 ℓ).2) - empMuReal s (fun ℓ => (q.2 ℓ).2)|)
        · symm
          simpa [empDeltaSelf, hzi] using hmarg_F i z w
            (fun q => |empMuReal s (fun ℓ => (q.1 ℓ).2) - empMuReal s (fun ℓ => (q.2 ℓ).2)|)
      · simp only [↓reduceIte]
        congr 1
        · symm
          simpa [empDeltaOpp, hzi] using hmarg_F i z w
            (fun q => |empMuReal s (fun ℓ => (q.1 ℓ).2) - empMuReal s (fun ℓ => (q.2 ℓ).2)|)
        · symm
          simpa [empDeltaSelf, hzi] using hmarg_T i z w
            (fun q => |empMuReal s (fun ℓ => (q.1 ℓ).2) - empMuReal s (fun ℓ => (q.2 ℓ).2)|)
    have hge : empDeltaOpp - empDeltaSelf i z w ≤
        pmfAvg (alg1BatchPMF s F i z w) (fun p =>
          max 0 (|empMuReal s (fun ℓ => ((if z i then p.2.1 else p.1) ℓ).2) -
                  empMuReal s (fun ℓ => (p.2.2 ℓ).2)| -
                 |empMuReal s (fun ℓ => ((if z i then p.1 else p.2.1) ℓ).2) -
                  empMuReal s (fun ℓ => (p.2.2 ℓ).2)|)) := by
      rw [hdiff]
      exact pmfAvg_le_pmfAvg _ fun _ => le_max_right 0 _
    have hopp := alg1_empDelta_opp_ge hs hF i z w
    linarith
  -- Step 4: Conclude both items
  have hsig := expected_signalGap_ge hn μ hF hadv
  constructor
  · exact (pmfExp_le μ (summable_pmf_mul_of_bounded μ (hbd_prob not))
        (summable_pmf_mul_of_bounded μ hbd_emp)
        fun zw => cubeAvg_le_cubeAvg fun i => herr_pt i zw.1 zw.2).trans hEmpSelf_le
  · have hs_sig := summable_pmf_mul_of_bounded μ hbd_sig
    have hs_drift := summable_pmf_mul_of_bounded μ hbd_drift
    have hs_emp := summable_pmf_mul_of_bounded μ hbd_emp
    have hs_sig_drift : Summable (fun zw =>
        (μ zw).toReal * (cubeAvg (fun i : Fin n => signalGapK F i zw.1 zw.2) -
                         cubeAvg (fun i : Fin n => condDriftK F i zw.1 zw.2))) := by
      simpa [mul_sub] using hs_sig.sub hs_drift
    have hs_all : Summable (fun zw =>
        (μ zw).toReal * (cubeAvg (fun i : Fin n =>
          signalGapK F i zw.1 zw.2 - condDriftK F i zw.1 zw.2 - empDeltaSelf i zw.1 zw.2))) := by
      simp_rw [cubeAvg_sub]
      simpa [mul_sub] using hs_sig_drift.sub hs_emp
    calc 2 * γ - 1 / Real.sqrt (n : ℝ) - Real.sqrt (1 / (n : ℝ) + 1 / (dyadicGrid s : ℝ))
        ≤ pmfExp μ (fun zw => cubeAvg (fun i : Fin n => signalGapK F i zw.1 zw.2)) -
          pmfExp μ (fun zw => cubeAvg (fun i : Fin n => condDriftK F i zw.1 zw.2)) -
          pmfExp μ (fun zw => cubeAvg (fun i : Fin n => empDeltaSelf i zw.1 zw.2)) := by
          linarith
      _ = pmfExp μ (fun zw => cubeAvg (fun i : Fin n =>
            signalGapK F i zw.1 zw.2 - condDriftK F i zw.1 zw.2 - empDeltaSelf i zw.1 zw.2)) := by
          simp_rw [cubeAvg_sub]
          rw [pmfExp_sub μ hs_sig_drift hs_emp, pmfExp_sub μ hs_sig hs_drift]
      _ ≤ pmfExp μ (fun zw => cubeAvg (fun i : Fin n => alg1ProbK s F i zw.1 zw.2 (zw.1 i))) :=
          pmfExp_le μ hs_all (summable_pmf_mul_of_bounded μ (hbd_prob id))
            fun zw => cubeAvg_le_cubeAvg fun i => hhit_pt i zw.1 zw.2

/-- **Specialization of Theorem 1 at `s = 2 n` (`6 n` oracle calls, arbitrary `W` and Bernoulli
oracle `F`)**:
1. `Pr[G_{2n}^F(I, Z_{-I}, W) = -Z_I] ≤ √(3 / (2 n)) < 3 / (2 √n)`,
2. `Pr[G_{2n}^F(I, Z_{-I}, W) = Z_I] ≥ 2γ - (1 + √(3/2)) / √n > 2γ - 5 / (2 √n)`. -/
theorem theorem1_specialization_2n
    (hn : 0 < n) (μ : PMF (SignVec n × W))
    {F : Mask n → SignVec n → W → PMF Bool} (hF : RespectsMaskKernel F)
    {γ : ℝ}
    (hadv : γ ≤ |pmfExp μ (fun zw =>
      cubeAvg (fun i : Fin n =>
        cubeAvg (fun r : Mask n =>
          oracleMeanK F r zw.1 zw.2 - oracleMeanK F r (flipCoord zw.1 i) zw.2)))|) :
    pmfExp μ (fun zw => cubeAvg (fun i : Fin n => alg1ProbK (2 * n) F i zw.1 zw.2 (!(zw.1 i)))) ≤
      Real.sqrt (3 / (2 * (n : ℝ))) ∧
    pmfExp μ (fun zw => cubeAvg (fun i : Fin n => alg1ProbK (2 * n) F i zw.1 zw.2 (!(zw.1 i)))) <
      3 / (2 * Real.sqrt (n : ℝ)) ∧
    2 * γ - (1 + Real.sqrt (3 / 2)) / Real.sqrt (n : ℝ) ≤
      pmfExp μ (fun zw => cubeAvg (fun i : Fin n => alg1ProbK (2 * n) F i zw.1 zw.2 (zw.1 i))) ∧
    2 * γ - 5 / (2 * Real.sqrt (n : ℝ)) <
      pmfExp μ (fun zw => cubeAvg (fun i : Fin n => alg1ProbK (2 * n) F i zw.1 zw.2 (zw.1 i))) := by
  have hs : 0 < 2 * n := by omega
  have ⟨h1, h2⟩ := theorem1_randomized_threshold_predictor hn hs μ hF hadv
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnR
  have hM : (2 * (n : ℝ)) ≤ (dyadicGrid (2 * n) : ℝ) := by
    exact_mod_cast le_dyadicGrid (2 * n)
  have hsqrt_le : Real.sqrt (1 / (n : ℝ) + 1 / (dyadicGrid (2 * n) : ℝ)) ≤
      Real.sqrt (3 / (2 * (n : ℝ))) := by
    refine Real.sqrt_le_sqrt ?_
    have hinv : 1 / (dyadicGrid (2 * n) : ℝ) ≤ 1 / (2 * (n : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) hM
    have hsum : 1 / (n : ℝ) + 1 / (2 * (n : ℝ)) = 3 / (2 * (n : ℝ)) := by field_simp; ring
    linarith
  have hsqrt_eq : Real.sqrt (3 / (2 * (n : ℝ))) = Real.sqrt (3 / 2) / Real.sqrt (n : ℝ) := by
    rw [show (3 : ℝ) / (2 * (n : ℝ)) = (3 / 2) / (n : ℝ) by ring, Real.sqrt_div (by norm_num)]
  have hsqrt32 : Real.sqrt (3 / 2 : ℝ) < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hlt1 : Real.sqrt (3 / (2 * (n : ℝ))) < 3 / (2 * Real.sqrt (n : ℝ)) := by
    rw [hsqrt_eq, show (3 : ℝ) / (2 * Real.sqrt (n : ℝ)) = (3 / 2) / Real.sqrt (n : ℝ) by ring]
    exact div_lt_div_of_pos_right hsqrt32 hsn
  have hlt2 : (1 + Real.sqrt (3 / 2)) / Real.sqrt (n : ℝ) < 5 / (2 * Real.sqrt (n : ℝ)) := by
    rw [show (5 : ℝ) / (2 * Real.sqrt (n : ℝ)) = (5 / 2) / Real.sqrt (n : ℝ) by ring]
    exact div_lt_div_of_pos_right (by linarith) hsn
  refine ⟨h1.trans hsqrt_le, (h1.trans hsqrt_le).trans_lt hlt1, ?_, ?_⟩
  · have hrew : 1 / Real.sqrt (n : ℝ) + Real.sqrt (3 / (2 * (n : ℝ))) =
        (1 + Real.sqrt (3 / 2)) / Real.sqrt (n : ℝ) := by
      rw [hsqrt_eq, add_div]
    linarith
  · have hrew : 1 / Real.sqrt (n : ℝ) + Real.sqrt (3 / (2 * (n : ℝ))) =
        (1 + Real.sqrt (3 / 2)) / Real.sqrt (n : ℝ) := by
      rw [hsqrt_eq, add_div]
    linarith

/-- Uniform `PMF` over a finite nonempty type `Ω`. -/
noncomputable def uniformFintypePMF (Ω : Type*) [Fintype Ω] [Nonempty Ω] : PMF Ω :=
  ⟨fun _ => (Fintype.card Ω : ℝ≥0∞)⁻¹, by
    convert hasSum_fintype (fun _ : Ω => (Fintype.card Ω : ℝ≥0∞)⁻¹) using 1
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact (ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)).symm⟩

/-- Convert a finite-tape randomized oracle `F : Mask n → SignVec n → W → Ω → Bool` into its
exact Bernoulli kernel `PMF Bool`. -/
noncomputable def tapeToKernel {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (F : Mask n → SignVec n → W → Ω → Bool)
    (r : Mask n) (z : SignVec n) (w : W) : PMF Bool :=
  (uniformFintypePMF Ω).map (F r z w)

lemma tapeToKernel_respectsMask {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {F : Mask n → SignVec n → W → Ω → Bool} (hF : RespectsMask F) :
    RespectsMaskKernel (tapeToKernel F) := by
  intro r z z' w hagree
  unfold tapeToKernel
  have hfun : F r z w = F r z' w := funext fun ω => hF r z z' w ω hagree
  rw [hfun]

lemma oracleMeanK_tapeToKernel {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (F : Mask n → SignVec n → W → Ω → Bool) (r : Mask n) (z : SignVec n) (w : W) :
    oracleMeanK (tapeToKernel F) r z w = cubeAvg (fun ω : Ω => boolToReal (F r z w ω)) := by
  unfold oracleMeanK tapeToKernel cubeAvg
  rw [PMF.map_apply, tsum_fintype]
  rw [ENNReal.toReal_sum (fun ω _ => by split_ifs; exact PMF.apply_ne_top _ ω; exact ENNReal.zero_ne_top),
      Finset.sum_div]
  refine Finset.sum_congr rfl fun ω _ => ?_
  cases h : F r z w ω
  · simp [boolToReal]
  · simp only [↓reduceIte, boolToReal]
    change ((Fintype.card Ω : ℝ≥0∞)⁻¹).toReal = 1 / (Fintype.card Ω : ℝ)
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]

/-- Exact equivalence between uniform execution of the computable instrumented `alg1ExecWithTrace`
(over `3 s (n - 1) + ⌈log₂ s⌉` fair coins and `3 s` independent finite oracle tapes) and
`alg1ProbK` of the induced Bernoulli kernel `tapeToKernel F`. -/
theorem alg1ExecWithTrace_prob_eq_alg1ProbK {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (s : ℕ) (F : Mask n → SignVec n → W → Ω → Bool)
    (i : Fin n) (z : SignVec n) (w : W) (b : Bool) :
    cubeAvg (fun p : (Fin (alg1FairCoinCount n s) → Bool) ×
        ((Fin s → Ω) × (Fin s → Ω) × (Fin s → Ω)) =>
      if (alg1ExecWithTrace s F i z w p.1 p.2.1 p.2.2.1 p.2.2.2).1 = some b
      then (1 : ℝ) else 0) =
      alg1ProbK s (tapeToKernel F) i z w b := by
  -- Transport uniform fair coins via alg1FairCoinsEquiv to ((rT, rF, rS), j)
  let eCoins := alg1FairCoinsEquiv (s := s) i
  let eAll :
      ((Fin (alg1FairCoinCount n s) → Bool) × ((Fin s → Ω) × (Fin s → Ω) × (Fin s → Ω))) ≃
      (((Fin s → CondMask i true × Ω) × (Fin s → CondMask i true × Ω) ×
        (Fin s → CondMask i false × Ω)) × Fin (dyadicGrid s)) :=
    { toFun := fun p =>
        let (rT, rF, rS, j) := eCoins p.1
        (((fun ℓ => (rT ℓ, p.2.1 ℓ)), (fun ℓ => (rF ℓ, p.2.2.1 ℓ)),
          (fun ℓ => (rS ℓ, p.2.2.2 ℓ))), j)
      invFun := fun q =>
        (eCoins.symm (fun ℓ => (q.1.1 ℓ).1, fun ℓ => (q.1.2.1 ℓ).1,
                      fun ℓ => (q.1.2.2 ℓ).1, q.2),
         (fun ℓ => (q.1.1 ℓ).2, fun ℓ => (q.1.2.1 ℓ).2, fun ℓ => (q.1.2.2 ℓ).2))
      left_inv := fun p => by
        rcases p with ⟨c, ωT, ωF, ωS⟩
        dsimp only
        simp
      right_inv := fun q => by
        rcases q with ⟨⟨sT, sF, sS⟩, j⟩
        dsimp only
        simp }
  rw [← cubeAvg_congr_equiv eAll.symm]
  have hfun : ∀ q : ((Fin s → CondMask i true × Ω) × (Fin s → CondMask i true × Ω) ×
      (Fin s → CondMask i false × Ω)) × Fin (dyadicGrid s),
      (if (alg1ExecWithTrace s F i z w (eAll.symm q).1 (eAll.symm q).2.1
            (eAll.symm q).2.2.1 (eAll.symm q).2.2.2).1 = some b then (1 : ℝ) else 0) =
      (if alg1Decide s
            (fun ℓ => F (q.1.1 ℓ).1.1 (setCoord z i true) w (q.1.1 ℓ).2)
            (fun ℓ => F (q.1.2.1 ℓ).1.1 (setCoord z i false) w (q.1.2.1 ℓ).2)
            (fun ℓ => F (q.1.2.2 ℓ).1.1 (setCoord z i true) w (q.1.2.2 ℓ).2) q.2 = some b
        then (1 : ℝ) else 0) := by
    intro ⟨⟨sT, sF, sS⟩, j⟩
    have hinv : alg1FairCoinsEquiv (s := s) i
        (eCoins.symm (fun ℓ => (sT ℓ).1, fun ℓ => (sF ℓ).1, fun ℓ => (sS ℓ).1, j)) =
        (fun ℓ => (sT ℓ).1, fun ℓ => (sF ℓ).1, fun ℓ => (sS ℓ).1, j) := eCoins.right_inv _
    have hexp := alg1ExecWithTrace_eq_expanded s F i z w
      (eCoins.symm (fun ℓ => (sT ℓ).1, fun ℓ => (sF ℓ).1, fun ℓ => (sS ℓ).1, j))
      (fun ℓ => (sT ℓ).2) (fun ℓ => (sF ℓ).2) (fun ℓ => (sS ℓ).2)
    rw [hinv] at hexp
    dsimp only at hexp
    change (if (alg1ExecWithTrace s F i z w
        (eCoins.symm (fun ℓ => (sT ℓ).1, fun ℓ => (sF ℓ).1, fun ℓ => (sS ℓ).1, j))
        (fun ℓ => (sT ℓ).2) (fun ℓ => (sF ℓ).2) (fun ℓ => (sS ℓ).2)).1 = some b
        then (1 : ℝ) else 0) = _
    rw [hexp]
    rfl
  simp_rw [hfun]
  rw [cubeAvg_prod]
  -- Helper pushing uniform (CondMask i bit × Ω) to singleCallPMF (tapeToKernel F)
  have hpush_one : ∀ (bit : Bool) (cb : Bool) (h : CondMask i bit × Bool → ℝ),
      cubeAvg (fun p : CondMask i bit × Ω => h (p.1, F p.1.1 (setCoord z i cb) w p.2)) =
        pmfAvg (singleCallPMF (tapeToKernel F) i bit z w cb) h := by
    intro bit cb h
    rw [cubeAvg_prod]
    unfold pmfAvg singleCallPMF tapeToKernel cubeAvg
    rw [Fintype.sum_prod_type, Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_div]
    have hcard_r : (Fintype.card (CondMask i bit) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hfiber : ∑ ω : Ω, h (r, F r.1 (setCoord z i cb) w ω) / (Fintype.card Ω : ℝ) =
        ∑ out : Bool,
          ((Fintype.card (CondMask i bit) : ℝ≥0∞)⁻¹ *
            (uniformFintypePMF Ω).map (F r.1 (setCoord z i cb) w) out).toReal *
            (Fintype.card (CondMask i bit) : ℝ) * h (r, out) := by
      have hterm : ∀ out : Bool,
          ((Fintype.card (CondMask i bit) : ℝ≥0∞)⁻¹ *
            (uniformFintypePMF Ω).map (F r.1 (setCoord z i cb) w) out).toReal *
            (Fintype.card (CondMask i bit) : ℝ) =
          (((Finset.univ.filter (fun ω : Ω => F r.1 (setCoord z i cb) w ω = out)).card : ℝ) /
            (Fintype.card Ω : ℝ)) := by
        intro out
        rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
            mul_right_comm, inv_mul_cancel₀ hcard_r, one_mul,
            PMF.map_apply, tsum_fintype]
        rw [ENNReal.toReal_sum (fun ω _ => by split_ifs; exact PMF.apply_ne_top _ ω; exact ENNReal.zero_ne_top)]
        trans (∑ ω : Ω, if F r.1 (setCoord z i cb) w ω = out then (Fintype.card Ω : ℝ)⁻¹ else 0)
        · refine Finset.sum_congr rfl fun ω _ => ?_
          by_cases he : F r.1 (setCoord z i cb) w ω = out
          · simp only [he, ↓reduceIte]
            change ((Fintype.card Ω : ℝ≥0∞)⁻¹).toReal = (Fintype.card Ω : ℝ)⁻¹
            rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
          · have he' : out ≠ F r.1 (setCoord z i cb) w ω := Ne.symm he
            simp [he, he']
        · rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul,
              div_eq_mul_inv]
      simp_rw [hterm]
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
            (g := fun ω : Ω => F r.1 (setCoord z i cb) w ω) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun out _ => ?_
      have hcongr : ∑ ω ∈ Finset.univ.filter (fun ω : Ω => F r.1 (setCoord z i cb) w ω = out),
          h (r, F r.1 (setCoord z i cb) w ω) / (Fintype.card Ω : ℝ) =
          ∑ _ω ∈ Finset.univ.filter (fun ω : Ω => F r.1 (setCoord z i cb) w ω = out),
            h (r, out) / (Fintype.card Ω : ℝ) := by
        refine Finset.sum_congr rfl fun ω hω => ?_
        simp only [Finset.mem_filter] at hω
        rw [hω.2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]; ring
    rw [hfiber, Finset.sum_div]
    refine Finset.sum_congr rfl fun out _ => ?_
    change ((Fintype.card (CondMask i bit) : ℝ≥0∞)⁻¹ *
      (uniformFintypePMF Ω).map (F r.1 (setCoord z i cb) w) out).toReal *
      (Fintype.card (CondMask i bit) : ℝ) * h (r, out) / (Fintype.card (CondMask i bit) : ℝ) =
      ((Fintype.card (CondMask i bit) : ℝ≥0∞)⁻¹ *
      (uniformFintypePMF Ω).map (F r.1 (setCoord z i cb) w) out).toReal * h (r, out)
    field_simp [hcard_r]
  -- Lift single-call pushforward to Fin s i.i.d. batches by induction on s
  have hpush_iid : ∀ (m : ℕ) (bit cb : Bool) (h : (Fin m → CondMask i bit × Bool) → ℝ),
      cubeAvg (fun a : Fin m → CondMask i bit × Ω =>
        h (fun ℓ => ((a ℓ).1, F (a ℓ).1.1 (setCoord z i cb) w (a ℓ).2))) =
      pmfAvg (iidPMF m (singleCallPMF (tapeToKernel F) i bit z w cb)) h := by
    intro m bit cb
    induction m with
    | zero =>
      intro h
      have huniv : (Finset.univ : Finset (Fin 0 → CondMask i bit × Ω)) = {Fin.elim0} := by
        ext x; simp [funext_iff]
      have huniv2 : (Finset.univ : Finset (Fin 0 → CondMask i bit × Bool)) = {Fin.elim0} := by
        ext x; simp [funext_iff]
      unfold cubeAvg pmfAvg iidPMF
      rw [huniv, huniv2]
      simp only [Finset.sum_singleton, Fintype.card_fun, Fintype.card_fin, pow_zero, Nat.cast_one,
        div_one]
      change h (fun ℓ => _) = (∏ k : Fin 0, singleCallPMF (tapeToKernel F) i bit z w cb (Fin.elim0 k)).toReal * h Fin.elim0
      simp only [Finset.univ_eq_empty, Finset.prod_empty, ENNReal.toReal_one, one_mul]
      congr 1; funext ℓ; exact ℓ.elim0
    | succ m' ih =>
      intro h
      let e1 := piFinSuccAboveEquiv (A := CondMask i bit × Ω) (0 : Fin (m' + 1))
      let e2 := piFinSuccAboveEquiv (A := CondMask i bit × Bool) (0 : Fin (m' + 1))
      rw [← cubeAvg_congr_equiv e1.symm, cubeAvg_prod]
      have hstep : ∀ p : (CondMask i bit × Ω),
          cubeAvg (fun rest : Fin m' → CondMask i bit × Ω =>
            h (fun ℓ => ((e1.symm (p, rest) ℓ).1,
              F (e1.symm (p, rest) ℓ).1.1 (setCoord z i cb) w (e1.symm (p, rest) ℓ).2))) =
          pmfAvg (iidPMF m' (singleCallPMF (tapeToKernel F) i bit z w cb))
            (fun rest' => h (e2.symm ((p.1, F p.1.1 (setCoord z i cb) w p.2), rest'))) := by
        intro p
        have heq := ih (fun rest' => h (e2.symm ((p.1, F p.1.1 (setCoord z i cb) w p.2), rest')))
        rw [← heq]
        refine congrArg cubeAvg (funext fun rest => congrArg h (funext fun ℓ => ?_))
        refine Fin.cases ?_ (fun k => ?_) ℓ
        · simp [e1, e2, piFinSuccAboveEquiv]
        · simp [e1, e2, piFinSuccAboveEquiv]
      simp_rw [hstep]
      rw [hpush_one bit cb (fun p' =>
        pmfAvg (iidPMF m' (singleCallPMF (tapeToKernel F) i bit z w cb)) (fun rest' => h (e2.symm (p', rest'))))]
      unfold pmfAvg iidPMF
      conv_rhs => rw [← Fintype.sum_equiv e2.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun rest' _ => ?_
      have hprod_split :
          (∏ k : Fin (m' + 1), singleCallPMF (tapeToKernel F) i bit z w cb (e2.symm (p', rest') k)) =
          singleCallPMF (tapeToKernel F) i bit z w cb p' *
          ∏ k : Fin m', singleCallPMF (tapeToKernel F) i bit z w cb (rest' k) := by
        rw [Fin.prod_univ_succ]
        simp [e2, piFinSuccAboveEquiv]
      change (singleCallPMF (tapeToKernel F) i bit z w cb p').toReal *
          ((∏ k : Fin m', singleCallPMF (tapeToKernel F) i bit z w cb (rest' k)).toReal *
            h (e2.symm (p', rest'))) =
        (∏ k : Fin (m' + 1), singleCallPMF (tapeToKernel F) i bit z w cb (e2.symm (p', rest') k)).toReal *
          h (e2.symm (p', rest'))
      rw [hprod_split, ENNReal.toReal_mul, mul_assoc]
  -- Apply hpush_iid to the three independent batches
  unfold alg1ProbK alg1BatchPMF
  rw [cubeAvg_prod, pmfAvg_prod]
  simp_rw [cubeAvg_prod, pmfAvg_prod]
  have h1 := hpush_iid s true true (fun sT' =>
    cubeAvg fun (sF : Fin s → CondMask i true × Ω) =>
      cubeAvg fun (sS : Fin s → CondMask i false × Ω) =>
        cubeAvg fun (j : Fin (dyadicGrid s)) =>
          if alg1Decide s (fun ℓ => (sT' ℓ).2)
              (fun ℓ => F (sF ℓ).1.1 (setCoord z i false) w (sF ℓ).2)
              (fun ℓ => F (sS ℓ).1.1 (setCoord z i true) w (sS ℓ).2) j = some b
          then (1 : ℝ) else 0)
  rw [h1]
  unfold pmfAvg
  refine Finset.sum_congr rfl fun sT _ => ?_
  congr 1
  dsimp only
  have h2 := hpush_iid s true false (fun sF' =>
    cubeAvg fun (sS : Fin s → CondMask i false × Ω) =>
      cubeAvg fun (j : Fin (dyadicGrid s)) =>
        if alg1Decide s (fun ℓ => (sT ℓ).2) (fun ℓ => (sF' ℓ).2)
            (fun ℓ => F (sS ℓ).1.1 (setCoord z i true) w (sS ℓ).2) j = some b
        then (1 : ℝ) else 0)
  rw [h2]
  unfold pmfAvg
  refine Finset.sum_congr rfl fun sF _ => ?_
  congr 1
  dsimp only
  exact hpush_iid s false true (fun sS' =>
    cubeAvg fun (j : Fin (dyadicGrid s)) =>
      if alg1Decide s (fun ℓ => (sT ℓ).2) (fun ℓ => (sF ℓ).2) (fun ℓ => (sS' ℓ).2) j = some b
      then (1 : ℝ) else 0)

/-- **Finite-Tape Corollary of Theorem 1**: for any finite uniform oracle tape space `Ω` and
**arbitrary side-information type `W : Type*`**, running the computable `OracleTree` execution
`alg1ExecWithTrace` with `3 s (n - 1) + ⌈log₂ s⌉` fair coins and strictly `3 s` executed oracle
calls satisfies Theorem 1's exact error and hit bounds. -/
theorem theorem1_randomized_threshold_predictor_tape {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (hn : 0 < n) (hs : 0 < s) (μ : PMF (SignVec n × W))
    {F : Mask n → SignVec n → W → Ω → Bool} (hF : RespectsMask F)
    {γ : ℝ}
    (hadv : γ ≤ |pmfExp μ (fun zw =>
      cubeAvg (fun i : Fin n =>
        cubeAvg (fun r : Mask n =>
          cubeAvg (fun ω : Ω => boolToReal (F r zw.1 zw.2 ω)) -
          cubeAvg (fun ω : Ω => boolToReal (F r (flipCoord zw.1 i) zw.2 ω)))))|) :
    pmfExp μ (fun zw => cubeAvg (fun i : Fin n =>
      cubeAvg (fun p : (Fin (alg1FairCoinCount n s) → Bool) ×
          ((Fin s → Ω) × (Fin s → Ω) × (Fin s → Ω)) =>
        if (alg1ExecWithTrace s F i zw.1 zw.2 p.1 p.2.1 p.2.2.1 p.2.2.2).1 = some (!(zw.1 i))
        then (1 : ℝ) else 0))) ≤
      Real.sqrt (1 / (n : ℝ) + 1 / (dyadicGrid s : ℝ)) ∧
    2 * γ - 1 / Real.sqrt (n : ℝ) - Real.sqrt (1 / (n : ℝ) + 1 / (dyadicGrid s : ℝ)) ≤
      pmfExp μ (fun zw => cubeAvg (fun i : Fin n =>
        cubeAvg (fun p : (Fin (alg1FairCoinCount n s) → Bool) ×
            ((Fin s → Ω) × (Fin s → Ω) × (Fin s → Ω)) =>
          if (alg1ExecWithTrace s F i zw.1 zw.2 p.1 p.2.1 p.2.2.1 p.2.2.2).1 = some (zw.1 i)
          then (1 : ℝ) else 0))) := by
  simp_rw [alg1ExecWithTrace_prob_eq_alg1ProbK]
  refine theorem1_randomized_threshold_predictor hn hs μ (tapeToKernel_respectsMask hF) ?_
  simpa only [oracleMeanK_tapeToKernel] using hadv

end Alg1

end Theorem1

/-! ### Section 2: Fact 1.1 (`DPTheory.ApproxDP`) & Log-Free `n^{1/4}` Capacity Threshold

Scope note: This section formalizes the information-theoretic coordinate-prediction bound
(Fact 1.1, both deterministic and with an independent randomized tape), the integer parameter
construction `(L, E, k)` via truncated Taylor sums (Eq. (7)), and the Alice-security contradiction
inequality of Section 3 (`prob17_book.tex`). Full computational DP ensembles, the fresh-overwrite
hybrid/collision reduction, Bob's security (Appendix A.3), and the AWEC-to-OT compiler
(Appendix A.4) are outside the scope of this file. -/

section QuarterRootThreshold

/-- Folding an independent probability measure `ρ` (representing auxiliary private coins / tapes)
into an `(ε, δ)`-`ApproxDP` mechanism preserves `(ε, δ)`-`ApproxDP`. -/
theorem approxDP_prod_indep_tape {α V Ω : Type*} [MeasurableSpace V] [MeasurableSpace Ω]
    {Adj : α → α → Prop} {M : α → Measure V} [∀ y, IsProbabilityMeasure (M y)]
    {ε δ : ℝ} (hDP : ApproxDP M Adj ε δ)
    (ρ : Measure Ω) [IsProbabilityMeasure ρ] :
    ApproxDP (fun y => (M y).prod ρ) Adj ε δ := by
  intro y₁ y₂ hadj S hS
  rw [Measure.prod_apply_symm hS, Measure.prod_apply_symm hS]
  have hpt : ∀ ω : Ω,
      M y₁ ((fun v => (v, ω)) ⁻¹' S) ≤
        ENNReal.ofReal (Real.exp ε) * M y₂ ((fun v => (v, ω)) ⁻¹' S) + ENNReal.ofReal δ :=
    fun ω => hDP y₁ y₂ hadj _ (measurable_prodMk_right hS)
  calc ∫⁻ ω : Ω, M y₁ ((fun v => (v, ω)) ⁻¹' S) ∂ρ
      ≤ ∫⁻ ω : Ω, (ENNReal.ofReal (Real.exp ε) * M y₂ ((fun v => (v, ω)) ⁻¹' S) +
          ENNReal.ofReal δ) ∂ρ := lintegral_mono hpt
    _ = (∫⁻ ω : Ω, ENNReal.ofReal (Real.exp ε) * M y₂ ((fun v => (v, ω)) ⁻¹' S) ∂ρ) +
        (∫⁻ _ : Ω, ENNReal.ofReal δ ∂ρ) := lintegral_add_right _ measurable_const
    _ = ENNReal.ofReal (Real.exp ε) * (∫⁻ ω : Ω, M y₂ ((fun v => (v, ω)) ⁻¹' S) ∂ρ) +
        ENNReal.ofReal δ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const, measure_univ, mul_one]

/-- **Fact 1.1 of `prob17_book.tex` (Coordinate Prediction from `DPTheory.ApproxDP`)**:
for `n > 0`, any `(ε, δ)`-`ApproxDP` probability mechanism `M : SignVec n → Measure V` (with
`HammingAdj`), and any coordinate-oblivious measurable predictor `P : Fin n → SignVec n → V → Option Bool`,
`E_{i, Y}[Pr[P(i, Y_{-i}, V) = Y_i]] ≤ exp(ε) · E_{i, Y}[Pr[P(i, Y_{-i}, V) = -Y_i]] + δ`. -/
theorem dp_coordinate_prediction_bound {n : ℕ} (hn : 0 < n) {V : Type*} [MeasurableSpace V]
    {M : SignVec n → Measure V} [∀ y, IsProbabilityMeasure (M y)]
    {ε δ : ℝ} (hδ : 0 ≤ δ) (hDP : ApproxDP M HammingAdj ε δ)
    (P : Fin n → SignVec n → V → Option Bool)
    (hobliv : ∀ i y v, P i (flipCoord y i) v = P i y v)
    (hmeas : ∀ i y b, MeasurableSet {v : V | P i y v = some b}) :
    cubeAvg (fun i : Fin n =>
      cubeAvg (fun y : SignVec n => (M y {v | P i y v = some (y i)}).toReal)) ≤
      Real.exp ε * cubeAvg (fun i : Fin n =>
        cubeAvg (fun y : SignVec n => (M y {v | P i y v = some (!(y i))}).toReal)) + δ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hper_i : ∀ i : Fin n,
      cubeAvg (fun y : SignVec n => (M y {v | P i y v = some (y i)}).toReal) ≤
        Real.exp ε * cubeAvg (fun y : SignVec n => (M y {v | P i y v = some (!(y i))}).toReal) + δ := by
    intro i
    have hpt : ∀ y : SignVec n,
        (M y {v | P i y v = some (y i)}).toReal ≤
          Real.exp ε * (M (flipCoord y i) {v | P i (flipCoord y i) v = some (!((flipCoord y i) i))}).toReal + δ := by
      intro y
      have hset : {v : V | P i (flipCoord y i) v = some (!((flipCoord y i) i))} =
          {v : V | P i y v = some (y i)} := by
        ext v; simp [hobliv i y v]
      rw [hset]
      exact approxDP_toReal hDP hδ (hammingAdj_flipCoord y i) (hmeas i y (y i))
    calc cubeAvg (fun y : SignVec n => (M y {v | P i y v = some (y i)}).toReal)
        ≤ cubeAvg (fun y : SignVec n =>
            Real.exp ε * (M (flipCoord y i) {v | P i (flipCoord y i) v = some (!((flipCoord y i) i))}).toReal + δ) :=
          cubeAvg_le_cubeAvg hpt
      _ = Real.exp ε * cubeAvg (fun y : SignVec n =>
            (M (flipCoord y i) {v | P i (flipCoord y i) v = some (!((flipCoord y i) i))}).toReal) + δ := by
          rw [cubeAvg_add, cubeAvg_mul_left, cubeAvg_const]
      _ = Real.exp ε * cubeAvg (fun y : SignVec n =>
            (M y {v | P i y v = some (!(y i))}).toReal) + δ := by
          congr 2
          exact cubeAvg_congr_equiv (flipCoord_involutive i).toPerm
            (fun y : SignVec n => (M y {v | P i y v = some (!(y i))}).toReal)
  calc cubeAvg (fun i : Fin n =>
          cubeAvg (fun y : SignVec n => (M y {v | P i y v = some (y i)}).toReal))
      ≤ cubeAvg (fun i : Fin n =>
          Real.exp ε * cubeAvg (fun y : SignVec n => (M y {v | P i y v = some (!(y i))}).toReal) + δ) :=
        cubeAvg_le_cubeAvg hper_i
    _ = Real.exp ε * cubeAvg (fun i : Fin n =>
          cubeAvg (fun y : SignVec n => (M y {v | P i y v = some (!(y i))}).toReal)) + δ := by
        rw [cubeAvg_add, cubeAvg_mul_left, cubeAvg_const]

/-- **Fact 1.1 for Randomized Coordinate-Oblivious Predictors**:
folding an independent coin/tape probability measure `ρ : Measure Ω` into `M` via
`approxDP_prod_indep_tape` yields Fact 1.1 for any measurable randomized predictor
`P : Fin n → SignVec n → V → Ω → Option Bool`. -/
theorem dp_coordinate_prediction_bound_randomized {n : ℕ} (hn : 0 < n)
    {V Ω : Type*} [MeasurableSpace V] [MeasurableSpace Ω]
    {M : SignVec n → Measure V} [∀ y, IsProbabilityMeasure (M y)]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    {ε δ : ℝ} (hδ : 0 ≤ δ) (hDP : ApproxDP M HammingAdj ε δ)
    (P : Fin n → SignVec n → V → Ω → Option Bool)
    (hobliv : ∀ i y v ω, P i (flipCoord y i) v ω = P i y v ω)
    (hmeas : ∀ i y b, MeasurableSet {p : V × Ω | P i y p.1 p.2 = some b}) :
    cubeAvg (fun i : Fin n =>
      cubeAvg (fun y : SignVec n => ((M y).prod ρ {p | P i y p.1 p.2 = some (y i)}).toReal)) ≤
      Real.exp ε * cubeAvg (fun i : Fin n =>
        cubeAvg (fun y : SignVec n => ((M y).prod ρ {p | P i y p.1 p.2 = some (!(y i))}).toReal)) + δ :=
  dp_coordinate_prediction_bound hn hδ (approxDP_prod_indep_tape hDP ρ)
    (fun i y p => P i y p.1 p.2)
    (fun i y p => hobliv i y p.1 p.2)
    hmeas

/-- **Log-Free `n^{1/4}` Error-to-Erasure Capacity Bound (Eq. (7) of `prob17_book.tex`)**:
for `k = A · E · L²` with `E ≤ 2 exp(2 η₁ ε)` and
`L ≤ (exp(-(η₁ + 1/2) ε) / √(10000 A)) · n^{1/4}`, we obtain
`k ≤ (1 / 5000) · exp(-ε) · √n` with zero logarithmic overhead. -/
theorem erasure_capacity_from_quarter_root_error
    {A E L ε η₁ : ℝ} {n : ℕ}
    (hA : 0 < A) (hL0 : 0 ≤ L) (hE : E ≤ 2 * Real.exp (2 * η₁ * ε))
    (hL : L ≤ Real.exp (-(η₁ + 1 / 2) * ε) / Real.sqrt (10000 * A) * (n : ℝ) ^ ((1 : ℝ) / 4)) :
    A * E * L ^ 2 ≤ (1 / 5000) * Real.exp (-ε) * Real.sqrt (n : ℝ) := by
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hrhs0 : 0 ≤ Real.exp (-(η₁ + 1 / 2) * ε) / Real.sqrt (10000 * A) * (n : ℝ) ^ ((1 : ℝ) / 4) := by
    positivity
  have hL2 : L ^ 2 ≤
      (Real.exp (-(η₁ + 1 / 2) * ε) / Real.sqrt (10000 * A)) ^ 2 *
        ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := by
    have hsq := sq_le_sq' (by linarith) hL
    simpa [mul_pow] using hsq
  have hrpow : ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt (n : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn0]
    norm_num
  have hsq_den : (Real.sqrt (10000 * A)) ^ 2 = 10000 * A :=
    Real.sq_sqrt (by positivity)
  have hL2' : L ^ 2 ≤ Real.exp (-(2 * η₁ + 1) * ε) / (10000 * A) * Real.sqrt (n : ℝ) := by
    rw [hrpow, div_pow, hsq_den, ← Real.exp_natCast_mul] at hL2
    have hexp : ((2 : ℕ) : ℝ) * (-(η₁ + 1 / 2) * ε) = -(2 * η₁ + 1) * ε := by push_cast; ring
    rw [hexp] at hL2
    exact hL2
  have hAE_pos : 0 ≤ A * (2 * Real.exp (2 * η₁ * ε)) := by positivity
  calc A * E * L ^ 2
      ≤ A * (2 * Real.exp (2 * η₁ * ε)) * L ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE hA.le) (sq_nonneg L)
    _ ≤ A * (2 * Real.exp (2 * η₁ * ε)) *
          (Real.exp (-(2 * η₁ + 1) * ε) / (10000 * A) * Real.sqrt (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hL2' hAE_pos
    _ = (1 / 5000) * (Real.exp (2 * η₁ * ε) * Real.exp (-(2 * η₁ + 1) * ε)) * Real.sqrt (n : ℝ) := by
        field_simp [hA.ne']
        ring
    _ = (1 / 5000) * Real.exp (-ε) * Real.sqrt (n : ℝ) := by
        rw [← Real.exp_add]
        have hexp : 2 * η₁ * ε + -(2 * η₁ + 1) * ε = -ε := by ring
        rw [hexp]

/-- Truncated exponential Taylor sum `S_N(x) := ∑_{j=0}^N x^j / j!` (`prob17_book.tex`, line 314). -/
noncomputable def taylorExpSum (N : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (N + 1), x ^ j / (Nat.factorial j : ℝ)

/-- Exact Taylor truncation error bound (`prob17_book.tex`, line 314):
for `x ≥ 0` and `N := ⌈4 x⌉₊ + 4`, `0 ≤ exp x - S_N(x) < 1 / 5`. -/
theorem taylorExpSum_error_bound {x : ℝ} (hx : 0 ≤ x) :
    let N := Nat.ceil (4 * x) + 4
    0 ≤ Real.exp x - taylorExpSum N x ∧ Real.exp x - taylorExpSum N x < 1 / 5 := by
  intro N
  set N1 : ℕ := N + 1
  have hN1_ge5 : 5 ≤ N1 := by omega
  have hN1_ge4x : 4 * x ≤ (N1 : ℝ) := by
    have hceil : 4 * x ≤ (Nat.ceil (4 * x) : ℝ) := Nat.le_ceil (4 * x)
    have hcast : (Nat.ceil (4 * x) : ℝ) + 5 = (N1 : ℝ) := by
      dsimp [N1, N]; push_cast; ring
    linarith
  have hN1_pos : (0 : ℝ) < (N1 : ℝ) := by exact_mod_cast (by omega : 0 < N1)
  have hsum_all : Summable (fun j : ℕ => x ^ j / (Nat.factorial j : ℝ)) :=
    Real.summable_pow_div_factorial x
  have hexp_tsum : Real.exp x = ∑' j : ℕ, x ^ j / (Nat.factorial j : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have htail : Real.exp x - taylorExpSum N x =
      ∑' m : ℕ, x ^ (m + N1) / (Nat.factorial (m + N1) : ℝ) := by
    unfold taylorExpSum
    have hsplit := hsum_all.sum_add_tsum_nat_add N1
    rw [← hexp_tsum] at hsplit
    linarith
  constructor
  · rw [htail]
    exact tsum_nonneg fun m => by positivity
  · -- Bound each tail term by (x^{N1} / N1!) * (1/4)^m
    have hfac_ge : ∀ m : ℕ, Nat.factorial N1 * N1 ^ m ≤ Nat.factorial (m + N1) := by
      intro m
      induction m with
      | zero => simp
      | succ m' ih =>
        rw [Nat.succ_add, Nat.factorial_succ, pow_succ]
        have hstep : N1 ≤ m' + N1 + 1 := by omega
        calc Nat.factorial N1 * (N1 ^ m' * N1)
            = N1 * (Nat.factorial N1 * N1 ^ m') := by ring
          _ ≤ (m' + N1 + 1) * Nat.factorial (m' + N1) := Nat.mul_le_mul hstep ih
    have hterm_le : ∀ m : ℕ,
        x ^ (m + N1) / (Nat.factorial (m + N1) : ℝ) ≤
          (x ^ N1 / (Nat.factorial N1 : ℝ)) * (1 / 4 : ℝ) ^ m := by
      intro m
      have hfacR : (Nat.factorial N1 : ℝ) * (N1 : ℝ) ^ m ≤ (Nat.factorial (m + N1) : ℝ) := by
        exact_mod_cast hfac_ge m
      have hxm : x ^ m ≤ ((N1 : ℝ) / 4) ^ m := pow_le_pow_left₀ hx (by linarith) m
      have hnum : x ^ (m + N1) ≤ x ^ N1 * ((N1 : ℝ) ^ m * (1 / 4 : ℝ) ^ m) := by
        rw [pow_add, mul_comm (x ^ m)]
        have hr : ((N1 : ℝ) / 4) ^ m = (N1 : ℝ) ^ m * (1 / 4 : ℝ) ^ m := by
          rw [div_eq_mul_one_div, mul_pow]
        rw [← hr]
        exact mul_le_mul_of_nonneg_left hxm (pow_nonneg hx _)
      have hfac_pos : (0 : ℝ) < (Nat.factorial N1 : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N1)
      have hfacm_pos : (0 : ℝ) < (Nat.factorial (m + N1) : ℝ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos _)
      calc x ^ (m + N1) / (Nat.factorial (m + N1) : ℝ)
          ≤ x ^ (m + N1) / ((Nat.factorial N1 : ℝ) * (N1 : ℝ) ^ m) :=
            div_le_div_of_nonneg_left (pow_nonneg hx _) (by positivity) hfacR
        _ ≤ (x ^ N1 * ((N1 : ℝ) ^ m * (1 / 4 : ℝ) ^ m)) / ((Nat.factorial N1 : ℝ) * (N1 : ℝ) ^ m) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ = (x ^ N1 / (Nat.factorial N1 : ℝ)) * (1 / 4 : ℝ) ^ m := by
            have hpow_ne : (N1 : ℝ) ^ m ≠ 0 := pow_ne_zero m hN1_pos.ne'
            field_simp [hfac_pos.ne', hpow_ne]
    have hsum_tail : Summable (fun m : ℕ => x ^ (m + N1) / (Nat.factorial (m + N1) : ℝ)) :=
      (summable_nat_add_iff N1).mpr hsum_all
    have hsum_geom : Summable (fun m : ℕ => (x ^ N1 / (Nat.factorial N1 : ℝ)) * (1 / 4 : ℝ) ^ m) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have htail_le : Real.exp x - taylorExpSum N x ≤
        (x ^ N1 / (Nat.factorial N1 : ℝ)) * (4 / 3 : ℝ) := by
      rw [htail]
      calc ∑' m : ℕ, x ^ (m + N1) / (Nat.factorial (m + N1) : ℝ)
          ≤ ∑' m : ℕ, (x ^ N1 / (Nat.factorial N1 : ℝ)) * (1 / 4 : ℝ) ^ m :=
            hsum_tail.tsum_le_tsum hterm_le hsum_geom
        _ = (x ^ N1 / (Nat.factorial N1 : ℝ)) * ∑' m : ℕ, (1 / 4 : ℝ) ^ m := tsum_mul_left
        _ = (x ^ N1 / (Nat.factorial N1 : ℝ)) * (4 / 3 : ℝ) := by
            rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    -- Elementary Stirling lower bound: (N1 : ℝ)^N1 / N1! ≤ exp(N1)
    have hstirling : (N1 : ℝ) ^ N1 / (Nat.factorial N1 : ℝ) ≤ Real.exp (N1 : ℝ) := by
      have hterm := Real.sum_le_exp_of_nonneg (x := (N1 : ℝ)) hN1_pos.le (N1 + 1)
      have hsingle : (N1 : ℝ) ^ N1 / (Nat.factorial N1 : ℝ) ≤
          ∑ j ∈ Finset.range (N1 + 1), (N1 : ℝ) ^ j / (Nat.factorial j : ℝ) :=
        Finset.single_le_sum (f := fun j => (N1 : ℝ) ^ j / (Nat.factorial j : ℝ))
          (fun j _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self N1))
      exact hsingle.trans hterm
    have hlead_le : x ^ N1 / (Nat.factorial N1 : ℝ) ≤ (Real.exp 1 / 4) ^ N1 := by
      have hratio : x / (N1 : ℝ) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ hN1_pos (by norm_num : (0 : ℝ) < 4)]; linarith
      have hpow_le : (x / (N1 : ℝ)) ^ N1 ≤ (1 / 4 : ℝ) ^ N1 :=
        pow_le_pow_left₀ (by positivity) hratio N1
      have hrew : x ^ N1 / (Nat.factorial N1 : ℝ) =
          (x / (N1 : ℝ)) ^ N1 * ((N1 : ℝ) ^ N1 / (Nat.factorial N1 : ℝ)) := by
        rw [div_pow]
        have hne : (N1 : ℝ) ^ N1 ≠ 0 := pow_ne_zero N1 hN1_pos.ne'
        field_simp [hne]
      rw [hrew]
      calc (x / (N1 : ℝ)) ^ N1 * ((N1 : ℝ) ^ N1 / (Nat.factorial N1 : ℝ))
          ≤ (1 / 4 : ℝ) ^ N1 * Real.exp (N1 : ℝ) :=
            mul_le_mul hpow_le hstirling (by positivity) (by positivity)
        _ = (1 / 4 : ℝ) ^ N1 * (Real.exp 1) ^ N1 := by
            rw [← Real.exp_natCast_mul, mul_one]
        _ = (Real.exp 1 / 4) ^ N1 := by
            rw [← mul_pow]; congr 1; ring
    have he1_lt : Real.exp 1 < 68 / 25 := by
      have hsum1 : Summable (fun j : ℕ => (1 : ℝ) ^ j / (Nat.factorial j : ℝ)) :=
        Real.summable_pow_div_factorial 1
      have hexp1 : Real.exp 1 = ∑' j : ℕ, (1 : ℝ) ^ j / (Nat.factorial j : ℝ) := by
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      have hsplit := hsum1.sum_add_tsum_nat_add 5
      rw [← hexp1] at hsplit
      have hfac5 : ∀ m : ℕ, 120 * 5 ^ m ≤ Nat.factorial (m + 5) := by
        intro m
        induction m with
        | zero => norm_num [Nat.factorial]
        | succ m' ih =>
          rw [Nat.succ_add, Nat.factorial_succ, pow_succ]
          calc 120 * (5 ^ m' * 5) = 5 * (120 * 5 ^ m') := by ring
            _ ≤ (m' + 5 + 1) * Nat.factorial (m' + 5) := Nat.mul_le_mul (by omega) ih
      have htail5 : ∑' m : ℕ, (1 : ℝ) ^ (m + 5) / (Nat.factorial (m + 5) : ℝ) ≤
          (1 / 120 : ℝ) * (5 / 4 : ℝ) := by
        calc ∑' m : ℕ, (1 : ℝ) ^ (m + 5) / (Nat.factorial (m + 5) : ℝ)
            ≤ ∑' m : ℕ, (1 / 120 : ℝ) * (1 / 5 : ℝ) ^ m := by
              refine ((summable_nat_add_iff 5).mpr hsum1).tsum_le_tsum (fun m => ?_)
                ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
              have hfacR : (120 : ℝ) * (5 : ℝ) ^ m ≤ (Nat.factorial (m + 5) : ℝ) := by
                exact_mod_cast hfac5 m
              have hle : 1 / (Nat.factorial (m + 5) : ℝ) ≤ 1 / ((120 : ℝ) * (5 : ℝ) ^ m) :=
                one_div_le_one_div_of_le (by positivity) hfacR
              simpa [one_pow, one_div, mul_inv, inv_pow, mul_comm] using hle
          _ = (1 / 120 : ℝ) * ∑' m : ℕ, (1 / 5 : ℝ) ^ m := tsum_mul_left
          _ = (1 / 120 : ℝ) * (5 / 4 : ℝ) := by
              rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
      have hhead5 : ∑ j ∈ Finset.range 5, (1 : ℝ) ^ j / (Nat.factorial j : ℝ) = 65 / 24 := by
        norm_num [Finset.sum_range_succ, Nat.factorial]
      linarith
    have he4_lt : Real.exp 1 / 4 < 68 / 100 := by linarith
    have hpow_lt : (Real.exp 1 / 4) ^ N1 < (68 / 100 : ℝ) ^ 5 := by
      have h1 : (Real.exp 1 / 4) ^ N1 ≤ (Real.exp 1 / 4) ^ 5 :=
        pow_le_pow_of_le_one (by positivity) (by linarith) hN1_ge5
      have h2 : (Real.exp 1 / 4) ^ 5 < (68 / 100 : ℝ) ^ 5 :=
        pow_lt_pow_left₀ he4_lt (by positivity) (by norm_num)
      exact lt_of_le_of_lt h1 h2
    have hnum_check : (68 / 100 : ℝ) ^ 5 * (4 / 3 : ℝ) < 1 / 5 := by norm_num
    have hcomb : (x ^ N1 / (Nat.factorial N1 : ℝ)) * (4 / 3 : ℝ) < (68 / 100 : ℝ) ^ 5 * (4 / 3 : ℝ) :=
      mul_lt_mul_of_pos_right (lt_of_le_of_lt hlead_le hpow_lt) (by norm_num)
    linarith

/-- Integer accuracy parameter `L := max(⌈ℓ⌉₊ + 1, ⌈log₂ n⌉)` (`prob17_book.tex`, line 314). -/
noncomputable def quarterRootL (ℓ : ℝ) (n : ℕ) : ℕ :=
  max (Nat.ceil ℓ + 1) (Nat.clog 2 n)

/-- Integer exponential upper-bound parameter `E := ⌈S_N(2 η₁ ε) + 1/5⌉₊` (`prob17_book.tex`, line 314). -/
noncomputable def quarterRootE (η₁ ε : ℝ) : ℕ :=
  Nat.ceil (taylorExpSum (Nat.ceil (4 * (2 * η₁ * ε)) + 4) (2 * η₁ * ε) + 1 / 5)

/-- Natural-number erasure count `k := A · E · L²` (`prob17_book.tex`, line 314). -/
noncomputable def quarterRootK (A : ℕ) (η₁ ε ℓ : ℝ) (n : ℕ) : ℕ :=
  A * quarterRootE η₁ ε * (quarterRootL ℓ n) ^ 2

lemma quarterRootE_bounds {η₁ ε : ℝ} (hη₁ : 0 ≤ η₁) (hε : 0 ≤ ε) :
    Real.exp (2 * η₁ * ε) ≤ (quarterRootE η₁ ε : ℝ) ∧
    (quarterRootE η₁ ε : ℝ) ≤ 2 * Real.exp (2 * η₁ * ε) := by
  have hx : 0 ≤ 2 * η₁ * ε := by positivity
  have ⟨hlo, hhi⟩ := taylorExpSum_error_bound hx
  set S := taylorExpSum (Nat.ceil (4 * (2 * η₁ * ε)) + 4) (2 * η₁ * ε)
  have hexp_ge1 : 1 ≤ Real.exp (2 * η₁ * ε) := Real.one_le_exp hx
  constructor
  · exact le_trans (by linarith) (Nat.le_ceil (S + 1 / 5))
  · unfold quarterRootE
    by_cases hsmall : Real.exp (2 * η₁ * ε) < 6 / 5
    · have hle2 : S + 1 / 5 ≤ (2 : ℕ) := by push_cast; linarith
      have hceil2 : Nat.ceil (S + 1 / 5) ≤ 2 := Nat.ceil_le.mpr hle2
      have hceil2R : (Nat.ceil (S + 1 / 5) : ℝ) ≤ 2 := by exact_mod_cast hceil2
      linarith
    · push Not at hsmall
      have hlt : (Nat.ceil (S + 1 / 5) : ℝ) < (S + 1 / 5) + 1 := by
        have hS0 : 0 ≤ S + 1 / 5 := by
          have : 0 ≤ S := Finset.sum_nonneg fun j _ => by positivity
          linarith
        exact Nat.ceil_lt_add_one hS0
      linarith

/-- **Constructive Large-`n` Integer-Parameter Corollary (Eq. (7), `prob17_book.tex`, lines 314–325)**:
constructs valid positive natural numbers `L = quarterRootL ℓ n`, `E = quarterRootE η₁ ε`, and
`k = quarterRootK A η₁ ε ℓ n = A · E · L²`, proving both endpoints
`1 ≤ k`, `k ≤ (1/5000) exp(-ε) √n`, `k ≤ n`, and `ℓ + 1/2 < L` in the large-`n` regime
`⌈log₂ n⌉ + 2 ≤ exp(-(η₁ + 1/2) ε) / (200 √A) · n^{1/4}`. -/
theorem erasure_capacity_integer_params_construct
    {A n : ℕ} {η₁ ε ℓ : ℝ}
    (hA : 1 ≤ A) (hη₁ : 0 ≤ η₁) (hε : 0 ≤ ε) (hℓ0 : 0 ≤ ℓ)
    (hℓ_ub : ℓ ≤ Real.exp (-(η₁ + 1 / 2) * ε) / (200 * Real.sqrt (A : ℝ)) * (n : ℝ) ^ ((1 : ℝ) / 4))
    (hn_large : (Nat.clog 2 n : ℝ) + 2 ≤
      Real.exp (-(η₁ + 1 / 2) * ε) / (200 * Real.sqrt (A : ℝ)) * (n : ℝ) ^ ((1 : ℝ) / 4)) :
    let L := quarterRootL ℓ n
    let E := quarterRootE η₁ ε
    let k := quarterRootK A η₁ ε ℓ n
    ℓ + 1 / 2 < (L : ℝ) ∧
    Real.exp (2 * η₁ * ε) ≤ (E : ℝ) ∧
    (E : ℝ) ≤ 2 * Real.exp (2 * η₁ * ε) ∧
    1 ≤ k ∧
    (k : ℝ) ≤ (1 / 5000) * Real.exp (-ε) * Real.sqrt (n : ℝ) ∧
    k ≤ n := by
  intro L E k
  have hApos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr (by omega)
  have hE := quarterRootE_bounds hη₁ hε
  have hL_ge : ℓ + 1 / 2 < (L : ℝ) := by
    have h1 : ℓ ≤ (Nat.ceil ℓ : ℝ) := Nat.le_ceil ℓ
    have h2 : Nat.ceil ℓ + 1 ≤ L := le_max_left _ _
    have h2R : (Nat.ceil ℓ : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast h2
    linarith
  have hL_ub : (L : ℝ) ≤
      Real.exp (-(η₁ + 1 / 2) * ε) / Real.sqrt (10000 * (A : ℝ)) * (n : ℝ) ^ ((1 : ℝ) / 4) := by
    set B : ℝ := Real.exp (-(η₁ + 1 / 2) * ε) / (200 * Real.sqrt (A : ℝ)) * (n : ℝ) ^ ((1 : ℝ) / 4)
    have hB_eq : 2 * B =
        Real.exp (-(η₁ + 1 / 2) * ε) / Real.sqrt (10000 * (A : ℝ)) * (n : ℝ) ^ ((1 : ℝ) / 4) := by
      have hsq : Real.sqrt (10000 * (A : ℝ)) = 100 * Real.sqrt (A : ℝ) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 10000),
            show Real.sqrt (10000 : ℝ) = 100 by rw [show (10000 : ℝ) = 100 ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num)]]
      rw [hsq]; dsimp [B]; field_simp [(Real.sqrt_pos.mpr hApos).ne']; ring
    rw [← hB_eq]
    have hB_ge2 : 2 ≤ B := by
      have : (0 : ℝ) ≤ (Nat.clog 2 n : ℝ) := Nat.cast_nonneg _
      linarith
    have hceil_lt : (Nat.ceil ℓ : ℝ) + 1 < ℓ + 2 := by
      linarith [Nat.ceil_lt_add_one hℓ0]
    have hmax_le : (L : ℝ) ≤ max (ℓ + 2) (Nat.clog 2 n : ℝ) := by
      dsimp [L, quarterRootL]
      rw [Nat.cast_max]
      exact max_le_max (by push_cast; linarith) le_rfl
    exact hmax_le.trans (max_le (by linarith) (by linarith))
  have hk_ub : (k : ℝ) ≤ (1 / 5000) * Real.exp (-ε) * Real.sqrt (n : ℝ) := by
    have hk_cast : (k : ℝ) = (A : ℝ) * (E : ℝ) * (L : ℝ) ^ 2 := by
      dsimp [k, quarterRootK]; push_cast; rfl
    rw [hk_cast]
    exact erasure_capacity_from_quarter_root_error hApos (Nat.cast_nonneg L) hE.2 hL_ub
  have hE1 : 1 ≤ E := by
    have h1 : (1 : ℝ) ≤ (E : ℝ) := (Real.one_le_exp (by positivity)).trans hE.1
    exact_mod_cast h1
  have hL1 : 1 ≤ L := le_trans (Nat.le_add_left 1 (Nat.ceil ℓ)) (le_max_left _ _)
  have hk1 : 1 ≤ k := by
    dsimp [k, quarterRootK]
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (sq_pos_of_pos (by omega))
  have hk_le_n : k ≤ n := by
    have hsq_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      by_cases hn0 : n = 0
      · subst hn0; simp
      · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
        calc Real.sqrt (n : ℝ) ≤ Real.sqrt ((n : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
          _ = (n : ℝ) := Real.sqrt_sq (by linarith)
    have hexp_le1 : Real.exp (-ε) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hkR_le : (k : ℝ) ≤ (n : ℝ) := by
      have h1 : (1 / 5000) * Real.exp (-ε) * Real.sqrt (n : ℝ) ≤ Real.sqrt (n : ℝ) := by
        have hsn : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
        nlinarith
      exact hk_ub.trans (h1.trans hsq_le)
    exact_mod_cast hkR_le
  exact ⟨hL_ge, hE.1, hE.2, hk1, hk_ub, hk_le_n⟩

/-- **Section 3 Alice-Security Contradiction Inequality (lines 340, 355–361 of `prob17_book.tex`)**:
at erasure count `1 ≤ k ≤ (1/5000) exp(-ε) √n`, `δ ≤ 1/(3n)`, `η_coin ≤ 1/(10^6 n)`, and
hybrid flip advantage `γ ≥ 1/(500 k)` (matching T340's choice `γ = 1/(500 k)`), Theorem 1 at
`s = 2n` forces `Hit - exp(ε) · Err - δ > 15 exp(ε) / √n > 0`, contradicting Fact 1.1. -/
theorem alice_security_contradiction_gap
    {n : ℕ} {k ε δ γ η_coin : ℝ}
    (hk1 : 1 ≤ k) (hε : 0 ≤ ε)
    (hk_ub : k ≤ (1 / 5000) * Real.exp (-ε) * Real.sqrt (n : ℝ))
    (hδ : δ ≤ 1 / (3 * (n : ℝ)))
    (hη : η_coin ≤ 1 / (10 ^ 6 * (n : ℝ)))
    (hγ : 1 / (500 * k) ≤ γ) :
    15 * Real.exp ε / Real.sqrt (n : ℝ) <
      (2 * γ - 5 / (2 * Real.sqrt (n : ℝ)) - k / (2 * (n : ℝ)) - η_coin) -
      Real.exp ε * (3 / (2 * Real.sqrt (n : ℝ)) + k / (2 * (n : ℝ)) + η_coin) - δ := by
  set sn : ℝ := Real.sqrt (n : ℝ) with hsn_def
  have heps_ge1 : 1 ≤ Real.exp ε := Real.one_le_exp hε
  have heps_pos : 0 < Real.exp ε := Real.exp_pos ε
  have hsn_ge : 5000 * Real.exp ε ≤ sn := by
    have h1 : 1 ≤ (1 / 5000) * Real.exp (-ε) * sn := hk1.trans hk_ub
    have hmul := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 5000 * Real.exp ε by positivity)
    have hsimp : 5000 * Real.exp ε * ((1 / 5000) * Real.exp (-ε) * sn) = sn := by
      have : Real.exp ε * Real.exp (-ε) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc 5000 * Real.exp ε * ((1 / 5000) * Real.exp (-ε) * sn)
          = (Real.exp ε * Real.exp (-ε)) * sn := by ring
        _ = sn := by rw [this, one_mul]
    linarith
  have hsn_pos : 0 < sn := by linarith
  have hn_eq : (n : ℝ) = sn * sn := (Real.mul_self_sqrt (Nat.cast_nonneg n)).symm
  have hn_pos : (0 : ℝ) < (n : ℝ) := by rw [hn_eq]; positivity
  -- 2 γ ≥ 1/(250 k) ≥ 20 exp(ε) / √n
  have h2γ : 20 * Real.exp ε / sn ≤ 2 * γ := by
    have hk_pos : 0 < k := by linarith
    have h1 : 1 / (250 * k) ≤ 2 * γ := by
      have hmul : 2 * (1 / (500 * k)) ≤ 2 * γ := by linarith
      have heq : 2 * (1 / (500 * k)) = 1 / (250 * k) := by field_simp [hk_pos.ne']; ring
      linarith
    have h2 : 20 * Real.exp ε / sn ≤ 1 / (250 * k) := by
      rw [div_le_div_iff₀ hsn_pos (by positivity)]
      have : Real.exp ε * (Real.exp (-ε) * sn) = sn := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      nlinarith
    linarith
  -- k / (2 n) ≤ exp(-ε) / (10000 √n)
  have hk2n : k / (2 * (n : ℝ)) ≤ Real.exp (-ε) / (10000 * sn) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), hn_eq]
    nlinarith
  have h1e_k2n : (1 + Real.exp ε) * (k / (2 * (n : ℝ))) ≤ 2 / (10000 * sn) := by
    have hexp_le1 : Real.exp (-ε) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hprod : (1 + Real.exp ε) * (Real.exp (-ε) / (10000 * sn)) =
        (Real.exp (-ε) + 1) / (10000 * sn) := by
      have : Real.exp ε * Real.exp (-ε) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      field_simp [hsn_pos.ne']
      linarith
    calc (1 + Real.exp ε) * (k / (2 * (n : ℝ)))
        ≤ (1 + Real.exp ε) * (Real.exp (-ε) / (10000 * sn)) :=
          mul_le_mul_of_nonneg_left hk2n (by positivity)
      _ = (Real.exp (-ε) + 1) / (10000 * sn) := hprod
      _ ≤ 2 / (10000 * sn) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
  -- δ ≤ 1 / (15000 √n)
  have hδ_bound : δ ≤ 1 / (15000 * sn) := by
    refine hδ.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity), hn_eq]
    nlinarith
  -- (1 + exp(ε)) * η_coin ≤ exp(ε) / (10^5 * √n)
  have hη_bound : (1 + Real.exp ε) * η_coin ≤ Real.exp ε / (10 ^ 5 * sn) := by
    have h1 : (1 + Real.exp ε) * η_coin ≤ (1 + Real.exp ε) * (1 / (10 ^ 6 * (n : ℝ))) :=
      mul_le_mul_of_nonneg_left hη (by positivity)
    refine h1.trans ?_
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), hn_eq]
    nlinarith
  -- Combine all terms
  have h52 : 5 / (2 * sn) ≤ 5 * Real.exp ε / (2 * sn) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have h2_10000 : 2 / (10000 * sn) ≤ 2 * Real.exp ε / (10000 * sn) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have h1_15000 : 1 / (15000 * sn) ≤ Real.exp ε / (15000 * sn) :=
    div_le_div_of_nonneg_right heps_ge1 (by positivity)
  have halg : 15 * Real.exp ε / sn <
      (20 - 5 / 2 - 3 / 2 - 2 / 10000 - 1 / 15000 - 1 / 10 ^ 5 : ℝ) * (Real.exp ε / sn) := by
    have hratio : 0 < Real.exp ε / sn := div_pos heps_pos hsn_pos
    have h15 : 15 * Real.exp ε / sn = 15 * (Real.exp ε / sn) := by ring
    rw [h15]
    nlinarith
  have hrearr :
      (2 * γ - 5 / (2 * sn) - k / (2 * (n : ℝ)) - η_coin) -
      Real.exp ε * (3 / (2 * sn) + k / (2 * (n : ℝ)) + η_coin) - δ =
      2 * γ - 5 / (2 * sn) - 3 * Real.exp ε / (2 * sn) -
      (1 + Real.exp ε) * (k / (2 * (n : ℝ))) - (1 + Real.exp ε) * η_coin - δ := by
    ring
  rw [hrearr]
  have hdiv_rew :
      20 * Real.exp ε / sn -
      5 * Real.exp ε / (2 * sn) -
      3 * Real.exp ε / (2 * sn) -
      2 * Real.exp ε / (10000 * sn) -
      Real.exp ε / (10 ^ 5 * sn) -
      Real.exp ε / (15000 * sn) =
      (20 - 5 / 2 - 3 / 2 - 2 / 10000 - 1 / 15000 - 1 / 10 ^ 5 : ℝ) * (Real.exp ε / sn) := by
    ring
  linarith

end QuarterRootThreshold

/-! ### Section 3: Theorem 3A — Fejér Kernel & Non-Asymptotic `1/√n` Tightness Barrier -/

section FejerKernelAndTightness

/-! #### 3.1 Trigonometric-Polynomial Fejér Kernel `K_N(θ)` -/

/-- The degree-`(N - 1)` trigonometric-polynomial **Fejér kernel**:
`K_N(θ) := (1 / N) · ‖∑_{j=0}^{N-1} e^{i j θ}‖²`.
Convention: at `N = 0`, Lean's totalized division `1 / 0 = 0` makes `fejerKernel 0 θ = 0`.
All trigonometric expansion and Fourier coefficient theorems guard `hN : 0 < N`, and the
Theorem 3A witness uses `N = 2`. -/
noncomputable def fejerKernel (N : ℕ) (θ : ℝ) : ℝ :=
  (1 / (N : ℝ)) * ‖∑ j ∈ Finset.range N, Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ))‖ ^ 2

/-- **Fejér Kernel Nonnegativity**: `K_N(θ) ≥ 0` for all `N : ℕ` and `θ : ℝ`. -/
theorem fejerKernel_nonneg (N : ℕ) (θ : ℝ) : 0 ≤ fejerKernel N θ := by
  unfold fejerKernel
  positivity

/-- Helper: number of pairs `(j, k) ∈ {0, ..., N-1}²` with `(j : ℤ) - (k : ℤ) = d` is
`N - d.natAbs` for `|d| < N`. -/
lemma card_sub_eq_in_range_sq {N : ℕ} {d : ℤ} (hd : d ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ)) :
    ((Finset.range N ×ˢ Finset.range N).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = d)).card =
      N - d.natAbs := by
  rw [Finset.mem_Ioo] at hd
  have hbij :
      ((Finset.range N ×ˢ Finset.range N).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = d)).card =
        (Finset.range (N - d.natAbs)).card := by
    by_cases hd0 : 0 ≤ d
    · refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
        rw [Finset.mem_range]
        omega
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp₁ hp₂
        exact Prod.ext (by omega) h
      · intro k hk
        rw [Finset.mem_range] at hk
        refine ⟨(k + d.natAbs, k), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        omega
    · refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
        rw [Finset.mem_range]
        omega
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp₁ hp₂
        exact Prod.ext h (by omega)
      · intro j hj
        rw [Finset.mem_range] at hj
        refine ⟨(j, j + d.natAbs), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        omega
  rw [hbij, Finset.card_range]

/-- **Complex Trigonometric-Polynomial Expansion of the Fejér Kernel**:
`(K_N(θ) : ℂ) = ∑_{|d| < N} (1 - |d| / N) · e^{i d θ}` for all `N > 0`. -/
theorem fejerKernel_eq_complex_sum {N : ℕ} (hN : 0 < N) (θ : ℝ) :
    (fejerKernel N θ : ℂ) =
      ∑ d ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
        ((1 - (|d| : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.exp (Complex.I * (d : ℂ) * (θ : ℂ)) := by
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hnorm_sq :
      (‖∑ j ∈ Finset.range N, Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ))‖ ^ 2 : ℂ) =
        (∑ j ∈ Finset.range N, Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ))) *
        (starRingEnd ℂ) (∑ k ∈ Finset.range N, Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hconj :
      (starRingEnd ℂ) (∑ k ∈ Finset.range N, Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) =
        ∑ k ∈ Finset.range N, Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ))) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Complex.exp_conj]
    simp [Complex.conj_I, Complex.conj_ofReal]
  have hprod :
      (∑ j ∈ Finset.range N, Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ))) *
      (∑ k ∈ Finset.range N, Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ)))) =
        ∑ p ∈ Finset.range N ×ˢ Finset.range N,
          Complex.exp (Complex.I * (((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
    rw [Finset.sum_mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hfiber :
      ∑ p ∈ Finset.range N ×ˢ Finset.range N,
          Complex.exp (Complex.I * (((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℂ) * (θ : ℂ)) =
        ∑ d ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
          ((N - d.natAbs : ℕ) : ℂ) * Complex.exp (Complex.I * (d : ℂ) * (θ : ℂ)) := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := Finset.range N ×ˢ Finset.range N)
      (t := Finset.Ioo (-(N : ℤ)) (N : ℤ))
      (g := fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ))]
    · refine Finset.sum_congr rfl fun d hd => ?_
      have hconst :
          ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = d),
            Complex.exp (Complex.I * (((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℂ) * (θ : ℂ)) =
          ∑ _p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = d),
            Complex.exp (Complex.I * (d : ℂ) * (θ : ℂ)) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        simp only [Finset.mem_filter] at hp
        rw [hp.2]
      rw [hconst, Finset.sum_const, nsmul_eq_mul, card_sub_eq_in_range_sq hd]
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_range] at hp
      rw [Finset.mem_Ioo]
      omega
  unfold fejerKernel
  rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast,
      Complex.ofReal_pow, hnorm_sq, hconj, hprod, hfiber, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [← mul_assoc]
  congr 1
  rw [Finset.mem_Ioo] at hd
  have hle : d.natAbs ≤ N := by omega
  have habs_cast : (|d| : ℝ) = (d.natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [habs_cast, Nat.cast_sub hle]
  push_cast
  field_simp [hNne]

/-- **Real Cosine Expansion of the Fejér Kernel**:
`K_N(θ) = ∑_{|d| < N} (1 - |d| / N) · cos(d θ)` for all `N > 0`. -/
theorem fejerKernel_eq_cos_sum {N : ℕ} (hN : 0 < N) (θ : ℝ) :
    fejerKernel N θ =
      ∑ d ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
        (1 - (|d| : ℝ) / (N : ℝ)) * Real.cos ((d : ℝ) * θ) := by
  have h := congrArg Complex.re (fejerKernel_eq_complex_sum hN θ)
  rw [Complex.ofReal_re, Complex.re_sum] at h
  rw [h]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  congr 1
  have hexp : Complex.I * (d : ℂ) * (θ : ℂ) = (((d : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hexp, Complex.exp_ofReal_mul_I_re]

/-- Concrete case `N = 2`: `K_2(θ) = 1 + cos θ`. -/
theorem fejerKernel_two_eq (θ : ℝ) : fejerKernel 2 θ = 1 + Real.cos θ := by
  rw [fejerKernel_eq_cos_sum (by norm_num : 0 < 2) θ]
  simp only [Nat.cast_ofNat]
  have hset : Finset.Ioo (-(2 : ℤ)) (2 : ℤ) = {-1, 0, 1} := by decide
  rw [hset]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
    Int.reduceNeg, or_self, not_false_eq_true, reduceCtorEq]
  norm_num [Real.cos_neg]
  ring

/-- Orthogonality of complex exponentials on `[-π, π]`:
`(1 / (2 π)) ∫_{-π}^{π} e^{i k θ} dθ = if k = 0 then 1 else 0`. -/
lemma integral_exp_int_mul_I (k : ℤ) :
    ∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) =
      if k = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp [intervalIntegral.integral_const, sub_neg_eq_add, two_mul]
  · simp only [hk, ↓reduceIte]
    have hkne : Complex.I * (k : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    let F : ℝ → ℂ := fun θ => Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) / (Complex.I * (k : ℂ))
    have hderiv : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt F (Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) θ := Complex.ofRealCLM.hasDerivAt
      have h2 : HasDerivAt (fun t : ℝ => Complex.I * (k : ℂ) * (t : ℂ)) (Complex.I * (k : ℂ)) θ := by
        simpa using h1.const_mul (Complex.I * (k : ℂ))
      have h3 : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)))
          (Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) * (Complex.I * (k : ℂ))) θ := h2.cexp
      simpa [F, mul_div_cancel_right₀ _ hkne] using h3.div_const (Complex.I * (k : ℂ))
    have hint : IntervalIntegrable (fun θ : ℝ => Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)))
        volume (-Real.pi) Real.pi :=
      (Continuous.cexp (by fun_prop)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hpi : Complex.exp (Complex.I * (k : ℂ) * (Real.pi : ℂ)) =
        Complex.exp (Complex.I * (k : ℂ) * ((-Real.pi : ℝ) : ℂ)) := by
      have h1 : Complex.I * (k : ℂ) * (Real.pi : ℂ) = (((k : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      have h2 : Complex.I * (k : ℂ) * ((-Real.pi : ℝ) : ℂ) =
          ((-((k : ℝ) * Real.pi) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have hsin : Real.sin ((k : ℝ) * Real.pi) = 0 := Real.sin_int_mul_pi k
      rw [Real.cos_neg, Real.sin_neg, hsin, neg_zero]
    simp [F, hpi]

/-- **Exact Complex Fourier Coefficients of the Fejér Kernel**:
`(1 / (2 π)) ∫_{-π}^{π} K_N(θ) · e^{-i m θ} dθ = max(0, 1 - |m| / N)` for all `N > 0` and `m : ℤ`. -/
theorem fejerKernel_fourier_coeff {N : ℕ} (hN : 0 < N) (m : ℤ) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ θ in (-Real.pi)..Real.pi,
        (fejerKernel N θ : ℂ) * Complex.exp (-(Complex.I * (m : ℂ) * (θ : ℂ))) =
      ((max 0 (1 - (|m| : ℝ) / (N : ℝ)) : ℝ) : ℂ) := by
  have hintegrand : ∀ θ : ℝ,
      (fejerKernel N θ : ℂ) * Complex.exp (-(Complex.I * (m : ℂ) * (θ : ℂ))) =
        ∑ d ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
          ((1 - (|d| : ℝ) / (N : ℝ) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((d - m : ℤ) : ℂ) * (θ : ℂ)) := by
    intro θ
    rw [fejerKernel_eq_complex_sum hN θ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast; ring
  simp_rw [hintegrand]
  have hle_pi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hsum_int :
      ∫ θ in (-Real.pi)..Real.pi,
        ∑ d ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
          ((1 - (|d| : ℝ) / (N : ℝ) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((d - m : ℤ) : ℂ) * (θ : ℂ)) =
      ∑ d ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
        ∫ θ in (-Real.pi)..Real.pi,
          ((1 - (|d| : ℝ) / (N : ℝ) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((d - m : ℤ) : ℂ) * (θ : ℂ)) := by
    have hgen : ∀ (S : Finset ℤ),
        ∫ θ in (-Real.pi)..Real.pi,
          ∑ d ∈ S, ((1 - (|d| : ℝ) / (N : ℝ) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((d - m : ℤ) : ℂ) * (θ : ℂ)) =
        ∑ d ∈ S,
          ∫ θ in (-Real.pi)..Real.pi,
            ((1 - (|d| : ℝ) / (N : ℝ) : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((d - m : ℤ) : ℂ) * (θ : ℂ)) := by
      intro S
      induction S using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        simp_rw [Finset.sum_cons]
        have ha_int : IntervalIntegrable
            (fun θ : ℝ => ((1 - (|a| : ℝ) / (N : ℝ) : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((a - m : ℤ) : ℂ) * (θ : ℂ)))
            volume (-Real.pi) Real.pi :=
          (by fun_prop : Continuous fun θ : ℝ => ((1 - (|a| : ℝ) / (N : ℝ) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((a - m : ℤ) : ℂ) * (θ : ℂ))).intervalIntegrable _ _
        have hs_int : IntervalIntegrable
            (fun θ : ℝ => ∑ d ∈ s, ((1 - (|d| : ℝ) / (N : ℝ) : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((d - m : ℤ) : ℂ) * (θ : ℂ)))
            volume (-Real.pi) Real.pi :=
          (by fun_prop : Continuous fun θ : ℝ => ∑ d ∈ s, ((1 - (|d| : ℝ) / (N : ℝ) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((d - m : ℤ) : ℂ) * (θ : ℂ))).intervalIntegrable _ _
        rw [intervalIntegral.integral_add ha_int hs_int, ih]
    exact hgen _
  rw [hsum_int]
  have hterm : ∀ d ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
      ∫ θ in (-Real.pi)..Real.pi,
        ((1 - (|d| : ℝ) / (N : ℝ) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((d - m : ℤ) : ℂ) * (θ : ℂ)) =
      if d = m then ((1 - (|m| : ℝ) / (N : ℝ) : ℝ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ) else 0 := by
    intro d _
    rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I]
    by_cases hdm : d = m
    · subst hdm; simp
    · have hne : d - m ≠ 0 := sub_ne_zero.mpr hdm
      simp [hdm, hne]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  have h2pi_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  by_cases hm : m ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ)
  · simp only [hm, ↓reduceIte]
    rw [Finset.mem_Ioo] at hm
    have hnn : 0 ≤ 1 - (|m| : ℝ) / (N : ℝ) := by
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have habs : (|m| : ℝ) ≤ (N : ℝ) := by
        have : |m| ≤ (N : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
        exact_mod_cast this
      rw [sub_nonneg, div_le_one hNpos]
      exact habs
    rw [max_eq_right hnn]
    rw [show ((1 / (2 * Real.pi) : ℝ) : ℂ) = 1 / ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl]
    field_simp [h2pi_ne]
  · simp only [hm, ↓reduceIte, mul_zero]
    rw [Finset.mem_Ioo] at hm
    have hnp : 1 - (|m| : ℝ) / (N : ℝ) ≤ 0 := by
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have habs : (N : ℝ) ≤ (|m| : ℝ) := by
        have : (N : ℤ) ≤ |m| := by
          rcases le_or_gt 0 m with h0 | h0
          · rw [abs_of_nonneg h0]; omega
          · rw [abs_of_neg h0]; omega
        exact_mod_cast this
      rw [sub_nonpos, one_le_div hNpos]
      exact habs
    rw [max_eq_left hnp, Complex.ofReal_zero]

/-- **Exact Real Cosine Fourier Coefficients of the Fejér Kernel**:
`(1 / (2 π)) ∫_{-π}^{π} K_N(θ) · cos(m θ) dθ = max(0, 1 - |m| / N)` for all `N > 0` and `m : ℤ`. -/
theorem fejerKernel_fourier_coeff_cos {N : ℕ} (hN : 0 < N) (m : ℤ) :
    (1 / (2 * Real.pi)) *
      ∫ θ in (-Real.pi)..Real.pi, fejerKernel N θ * Real.cos ((m : ℝ) * θ) =
      max 0 (1 - (|m| : ℝ) / (N : ℝ)) := by
  have h := congrArg Complex.re (fejerKernel_fourier_coeff hN m)
  rw [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h
  rw [← h]
  congr 1
  have hre : (∫ θ in (-Real.pi)..Real.pi,
      (fejerKernel N θ : ℂ) * Complex.exp (-(Complex.I * (m : ℂ) * (θ : ℂ)))).re =
      ∫ θ in (-Real.pi)..Real.pi,
        ((fejerKernel N θ : ℂ) * Complex.exp (-(Complex.I * (m : ℂ) * (θ : ℂ)))).re := by
    have hint : IntervalIntegrable
        (fun θ : ℝ => (fejerKernel N θ : ℂ) * Complex.exp (-(Complex.I * (m : ℂ) * (θ : ℂ))))
        volume (-Real.pi) Real.pi := by
      refine Continuous.intervalIntegrable ?_ _ _
      have hcontK : Continuous (fun θ : ℝ => (fejerKernel N θ : ℂ)) := by
        have heq : (fun θ : ℝ => (fejerKernel N θ : ℂ)) =
            fun θ : ℝ => ∑ d ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
              ((1 - (|d| : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.exp (Complex.I * (d : ℂ) * (θ : ℂ)) :=
          funext (fejerKernel_eq_complex_sum hN)
        rw [heq]
        fun_prop
      exact hcontK.mul (Continuous.cexp (by fun_prop))
    simpa using (Complex.reCLM.intervalIntegral_comp_comm hint).symm
  rw [hre]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  congr 1
  have hexp : -(Complex.I * (m : ℂ) * (θ : ℂ)) = ((-((m : ℝ) * θ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hexp, Complex.exp_ofReal_mul_I_re, Real.cos_neg]

/-! #### 3.2 Continuous Fejér Kernel `sinc²(t/2)` (Section 4 of `prob17_book.tex`) -/

/-- Unnormalized sinc function `sinc(x) := sin(x) / x` (`sinc(0) := 1`). -/
noncomputable def sinc (x : ℝ) : ℝ :=
  if x = 0 then 1 else Real.sin x / x

/-- Continuous Fejér kernel `sinc²(t / 2)` from Section 4 of `prob17_book.tex`. -/
noncomputable def contFejerKernel (t : ℝ) : ℝ :=
  (sinc (t / 2)) ^ 2

theorem contFejerKernel_nonneg (t : ℝ) : 0 ≤ contFejerKernel t :=
  sq_nonneg _

lemma sin_ge_sub_cube_div_six {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 ≤ Real.sin x := by
  have hderiv2 : ∀ s ∈ Set.Icc (0 : ℝ) x,
      HasDerivAt (fun u => Real.sin u - (u - u ^ 3 / 6)) (Real.cos s - (1 - s ^ 2 / 2)) s := by
    intro s _
    have h1 := Real.hasDerivAt_sin s
    have h2 : HasDerivAt (fun u : ℝ => u - u ^ 3 / 6) (1 - s ^ 2 / 2) s := by
      have hp : HasDerivAt (fun u : ℝ => u ^ 3 / 6) (s ^ 2 / 2) s := by
        convert (hasDerivAt_pow 3 s).div_const 6 using 1; ring
      exact (hasDerivAt_id s).sub hp
    exact h1.sub h2
  have hmono2 : MonotoneOn (fun u => Real.sin u - (u - u ^ 3 / 6)) (Set.Icc 0 x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x) ?_ ?_ ?_
    · exact (Real.continuous_sin.sub (by fun_prop)).continuousOn
    · exact fun s hs => (hderiv2 s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(hderiv2 s (interior_subset hs)).deriv]
      linarith [Real.one_sub_sq_div_two_le_cos (x := s)]
  have h0 := hmono2 (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx) hx
  norm_num at h0
  linarith

/-- Lower bound from Section 4 of `prob17_book.tex`: for `|t| ≤ 1`,
`sinc(t / 2) ≥ 1 - t² / 24 ≥ 23 / 24`. -/
theorem sinc_half_lower_bound {t : ℝ} (ht : |t| ≤ 1) :
    (23 / 24 : ℝ) ≤ sinc (t / 2) := by
  have hgen : 1 - t ^ 2 / 24 ≤ sinc (t / 2) := by
    unfold sinc
    by_cases ht0 : t / 2 = 0
    · simp only [ht0, ↓reduceIte]
      have : t = 0 := by linarith
      subst this; norm_num
    · simp only [ht0, ↓reduceIte]
      rcases lt_or_gt_of_ne ht0 with hneg | hpos
      · have hpos' : 0 < -(t / 2) := by linarith
        have hsin := sin_ge_sub_cube_div_six hpos'.le
        rw [Real.sin_neg] at hsin
        have hdiv : Real.sin (t / 2) / (t / 2) = (-Real.sin (t / 2)) / (-(t / 2)) := by
          rw [neg_div_neg_eq]
        rw [hdiv, le_div_iff₀ hpos']
        nlinarith
      · have hsin := sin_ge_sub_cube_div_six hpos.le
        rw [le_div_iff₀ hpos]
        nlinarith
  have ht2 : t ^ 2 ≤ 1 := by
    have := sq_le_sq' (by linarith [abs_le.mp ht]) (abs_le.mp ht).2
    simpa using this
  linarith

/-! #### 3.3 Exact Characteristic Function of `DPTheory.discLapPMF` -/

/-- Real characteristic function of `DPTheory.discLapPMF α hα`:
`φ(θ) := E_{Z ~ DLap(e^{-α})}[cos(Z θ)]`. -/
noncomputable def discLapCharFn (α : ℝ) (hα : 0 < α) (θ : ℝ) : ℝ :=
  ∑' k : ℤ, (DPTheory.discLapPMF α hα k).toReal * Real.cos ((k : ℝ) * θ)

lemma discLapPMF_toReal_eq (α : ℝ) (hα : 0 < α) (k : ℤ) :
    (DPTheory.discLapPMF α hα k).toReal =
      ((1 - Real.exp (-α)) / (1 + Real.exp (-α))) * Real.exp (-α) ^ k.natAbs := by
  rw [DPTheory.discLapPMF_apply, ENNReal.toReal_ofReal (DPTheory.discLapWeight_nonneg hα k)]
  unfold DPTheory.discLapWeight
  congr 1
  rw [← Real.exp_natCast_mul]
  congr 1
  have habs : (|k| : ℝ) = (k.natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [habs]; ring

lemma summable_discLap_cexp (α : ℝ) (hα : 0 < α) (θ : ℝ) :
    Summable (fun k : ℤ =>
      ((DPTheory.discLapPMF α hα k).toReal : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) := by
  refine Summable.of_norm ?_
  have hnorm : ∀ k : ℤ,
      ‖((DPTheory.discLapPMF α hα k).toReal : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))‖ =
        (DPTheory.discLapPMF α hα k).toReal := by
    intro k
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    have hexp : Complex.I * (k : ℂ) * (θ : ℂ) = (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hexp, Complex.norm_exp_ofReal_mul_I, mul_one]
  simp_rw [hnorm]
  have htsum : Summable (fun k : ℤ => (DPTheory.discLapPMF α hα k).toReal) := by
    refine ENNReal.summable_toReal ?_
    rw [(DPTheory.discLapPMF α hα).tsum_coe]
    exact ENNReal.one_ne_top
  exact htsum

/-- **Exact Closed-Form Characteristic Function of `DPTheory.discLapPMF`**:
`E[e^{i θ Z}] = (1 - q)² / ((1 - q)² + 4 q sin²(θ / 2))` where `q = e^{-α}`. -/
theorem discLapCharFn_complex_eq (α : ℝ) (hα : 0 < α) (θ : ℝ) :
    (∑' k : ℤ, ((DPTheory.discLapPMF α hα k).toReal : ℂ) *
      Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) =
      (((1 - Real.exp (-α)) ^ 2 /
        ((1 - Real.exp (-α)) ^ 2 + 4 * Real.exp (-α) * Real.sin (θ / 2) ^ 2) : ℝ) : ℂ) := by
  set q : ℝ := Real.exp (-α) with hq_def
  have hq0 : 0 < q := Real.exp_pos (-α)
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)
  set z : ℂ := (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  set w : ℂ := (q : ℂ) * Complex.exp (-(Complex.I * (θ : ℂ)))
  have hz_norm : ‖z‖ < 1 := by
    dsimp [z]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hq0.le,
        show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hq1
  have hw_norm : ‖w‖ < 1 := by
    dsimp [w]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hq0.le,
        show -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hq1
  have hsz : Summable (fun n : ℕ => z ^ n) := summable_geometric_of_norm_lt_one hz_norm
  have hsw : Summable (fun n : ℕ => w ^ (n + 1)) :=
    (summable_geometric_of_norm_lt_one hw_norm).mul_left w |>.congr fun n => by
      rw [pow_succ, mul_comm]
  have hfactor : ∀ k : ℤ,
      ((DPTheory.discLapPMF α hα k).toReal : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) =
        (((1 - q) / (1 + q) : ℝ) : ℂ) *
          (((q : ℂ) ^ k.natAbs) * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) := by
    intro k
    rw [discLapPMF_toReal_eq α hα k, Complex.ofReal_mul, Complex.ofReal_pow, mul_assoc]
  simp_rw [hfactor, tsum_mul_left]
  -- Split ℤ into ℕ (inl n ↦ n) and ℕ (inr n ↦ -(n+1)) via Equiv.intEquivNatSumNat
  let eInt : ℤ ≃ ℕ ⊕ ℕ :=
    { toFun := fun k => match k with | Int.ofNat n => Sum.inl n | Int.negSucc n => Sum.inr n
      invFun := fun s => match s with | Sum.inl n => Int.ofNat n | Sum.inr n => Int.negSucc n
      left_inv := fun k => by cases k <;> rfl
      right_inv := fun s => by cases s <;> rfl }
  rw [← eInt.symm.tsum_eq]
  have hL : (fun n : ℕ => ((q : ℂ) ^ (eInt.symm (Sum.inl n)).natAbs) *
      Complex.exp (Complex.I * ((eInt.symm (Sum.inl n) : ℤ) : ℂ) * (θ : ℂ))) =
      fun n : ℕ => z ^ n := by
    funext n
    change (q : ℂ) ^ n * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) = z ^ n
    dsimp [z]
    rw [mul_pow, ← Complex.exp_natCast_mul]
    congr 2; ring
  have hR : (fun n : ℕ => ((q : ℂ) ^ (eInt.symm (Sum.inr n)).natAbs) *
      Complex.exp (Complex.I * ((eInt.symm (Sum.inr n) : ℤ) : ℂ) * (θ : ℂ))) =
      fun n : ℕ => w ^ (n + 1) := by
    funext n
    change (q : ℂ) ^ (n + 1) * Complex.exp (Complex.I * ((Int.negSucc n : ℤ) : ℂ) * (θ : ℂ)) =
      w ^ (n + 1)
    dsimp [w]
    rw [mul_pow, ← Complex.exp_natCast_mul, Int.cast_negSucc]
    congr 2; push_cast; ring
  have hsumL : Summable ((fun s : ℕ ⊕ ℕ => ((q : ℂ) ^ (eInt.symm s).natAbs) *
      Complex.exp (Complex.I * ((eInt.symm s : ℤ) : ℂ) * (θ : ℂ))) ∘ Sum.inl) := by
    change Summable (fun n : ℕ => ((q : ℂ) ^ (eInt.symm (Sum.inl n)).natAbs) *
      Complex.exp (Complex.I * ((eInt.symm (Sum.inl n) : ℤ) : ℂ) * (θ : ℂ)))
    rw [hL]; exact hsz
  have hsumR : Summable ((fun s : ℕ ⊕ ℕ => ((q : ℂ) ^ (eInt.symm s).natAbs) *
      Complex.exp (Complex.I * ((eInt.symm s : ℤ) : ℂ) * (θ : ℂ))) ∘ Sum.inr) := by
    change Summable (fun n : ℕ => ((q : ℂ) ^ (eInt.symm (Sum.inr n)).natAbs) *
      Complex.exp (Complex.I * ((eInt.symm (Sum.inr n) : ℤ) : ℂ) * (θ : ℂ)))
    rw [hR]; exact hsw
  rw [Summable.tsum_sum hsumL hsumR]
  change (((1 - q) / (1 + q) : ℝ) : ℂ) * ((∑' n : ℕ, _) + ∑' n : ℕ, _) = _
  rw [hL, hR, tsum_geometric_of_norm_lt_one hz_norm]
  have htsum_w : ∑' n : ℕ, w ^ (n + 1) = w * (1 - w)⁻¹ := by
    have : (fun n : ℕ => w ^ (n + 1)) = fun n => w * w ^ n := by
      funext n; rw [pow_succ, mul_comm]
    rw [this, tsum_mul_left, tsum_geometric_of_norm_lt_one hw_norm]
  rw [htsum_w]
  -- Algebraic simplification
  have h1mz_ne : (1 : ℂ) - z ≠ 0 := by
    intro h; have h1 : z = 1 := sub_eq_zero.mp h |>.symm
    rw [h1, norm_one] at hz_norm; exact lt_irrefl 1 hz_norm
  have h1mw_ne : (1 : ℂ) - w ≠ 0 := by
    intro h; have h1 : w = 1 := sub_eq_zero.mp h |>.symm
    rw [h1, norm_one] at hw_norm; exact lt_irrefl 1 hw_norm
  have h1pq_ne : (1 : ℂ) + (q : ℂ) ≠ 0 := by
    exact_mod_cast (show 1 + q ≠ 0 by linarith)
  have hzw : z * w = (q : ℂ) ^ 2 := by
    dsimp [z, w]
    calc (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
          ((q : ℂ) * Complex.exp (-(Complex.I * (θ : ℂ))))
        = (q : ℂ) ^ 2 * (Complex.exp (Complex.I * (θ : ℂ)) *
            Complex.exp (-(Complex.I * (θ : ℂ)))) := by ring
      _ = (q : ℂ) ^ 2 * 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      _ = (q : ℂ) ^ 2 := mul_one _
  have hzpw : z + w = (2 * q * Real.cos θ : ℝ) := by
    dsimp [z, w]
    have h1 : Complex.exp (Complex.I * (θ : ℂ)) =
        (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
      rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring, Complex.exp_mul_I]
      simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have h2 : Complex.exp (-(Complex.I * (θ : ℂ))) =
        (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
      rw [show -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [h1, h2]
    push_cast; ring
  have hden_eq : (1 - z) * (1 - w) =
      (((1 - q) ^ 2 + 4 * q * Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) := by
    have hcos_sin : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h := Real.cos_two_mul' (θ / 2)
      have h2 : 2 * (θ / 2) = θ := by ring
      rw [h2] at h
      have hpyth := Real.sin_sq_add_cos_sq (θ / 2)
      linarith
    calc (1 - z) * (1 - w) = 1 - (z + w) + z * w := by ring
      _ = 1 - (2 * q * Real.cos θ : ℝ) + (q : ℂ) ^ 2 := by rw [hzpw, hzw]
      _ = (((1 - q) ^ 2 + 4 * q * Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) := by
          rw [hcos_sin]; push_cast; ring
  have hden_ne : (((1 - q) ^ 2 + 4 * q * Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) ≠ 0 := by
    rw [← hden_eq]; exact mul_ne_zero h1mz_ne h1mw_ne
  push_cast
  have hsum_frac : (1 - z)⁻¹ + w * (1 - w)⁻¹ = (1 - (q : ℂ) ^ 2) / ((1 - z) * (1 - w)) := by
    field_simp [h1mz_ne, h1mw_ne]
    calc 1 - w + (1 - z) * w = 1 - z * w := by ring
      _ = 1 - (q : ℂ) ^ 2 := by rw [hzw]
  rw [hsum_frac, hden_eq]
  push_cast at hden_ne ⊢
  field_simp [h1pq_ne, hden_ne]
  ring

/-- Real-valued exact closed-form characteristic function of `DPTheory.discLapPMF`. -/
theorem discLapCharFn_eq (α : ℝ) (hα : 0 < α) (θ : ℝ) :
    discLapCharFn α hα θ =
      (1 - Real.exp (-α)) ^ 2 /
        ((1 - Real.exp (-α)) ^ 2 + 4 * Real.exp (-α) * Real.sin (θ / 2) ^ 2) := by
  have h := congrArg Complex.re (discLapCharFn_complex_eq α hα θ)
  rw [Complex.ofReal_re] at h
  rw [← h]
  have hre : (∑' k : ℤ, ((DPTheory.discLapPMF α hα k).toReal : ℂ) *
      Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))).re =
      ∑' k : ℤ, (((DPTheory.discLapPMF α hα k).toReal : ℂ) *
        Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))).re := by
    simpa using (Complex.reCLM.map_tsum (summable_discLap_cexp α hα θ))
  rw [hre]
  unfold discLapCharFn
  refine tsum_congr fun k => ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  congr 1
  have hexp : Complex.I * (k : ℂ) * (θ : ℂ) = (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hexp, Complex.exp_ofReal_mul_I_re]

lemma discLapCharFn_pos (α : ℝ) (hα : 0 < α) (θ : ℝ) :
    0 < discLapCharFn α hα θ := by
  rw [discLapCharFn_eq]
  have hq0 : 0 < Real.exp (-α) := Real.exp_pos (-α)
  have hq1 : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)
  have hnum : 0 < (1 - Real.exp (-α)) ^ 2 := sq_pos_of_pos (by linarith)
  have hden : 0 < (1 - Real.exp (-α)) ^ 2 + 4 * Real.exp (-α) * Real.sin (θ / 2) ^ 2 := by
    positivity
  exact div_pos hnum hden

/-- Elementary hyperbolic inequality: `sinh x > x` for `x > 0`
(equivalently `e^x - e^{-x} > 2 x`). -/
lemma sinh_gt_self {x : ℝ} (hx : 0 < x) : x < Real.sinh x := by
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) x,
      HasDerivAt (fun u => (Real.exp u - Real.exp (-u)) / 2 - u)
        ((Real.exp t + Real.exp (-t)) / 2 - 1) t := by
    intro t _
    have h1 := Real.hasDerivAt_exp t
    have h2 : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    have h3 : HasDerivAt (fun u : ℝ => (Real.exp u - Real.exp (-u)) / 2)
        ((Real.exp t + Real.exp (-t)) / 2) t := by
      simpa [sub_neg_eq_add] using (h1.sub h2).div_const 2
    exact h3.sub (hasDerivAt_id t)
  have hstrict : StrictMonoOn (fun u => (Real.exp u - Real.exp (-u)) / 2 - u) (Set.Icc 0 x) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 x) ?_ ?_
    · exact (((Real.continuous_exp.sub (Real.continuous_exp.comp continuous_neg)).div_const 2).sub
        continuous_id).continuousOn
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hderiv t (Set.Ioo_subset_Icc_self ht)).deriv]
      have ht0 : 0 < t := ht.1
      have h1 : 1 + t < Real.exp t := by linarith [Real.add_one_lt_exp ht0.ne']
      have h2 : 1 - t < Real.exp (-t) := by linarith [Real.add_one_lt_exp (neg_ne_zero.mpr ht0.ne')]
      linarith
  have h0 := hstrict (Set.left_mem_Icc.mpr hx.le) (Set.right_mem_Icc.mpr hx.le) hx
  rw [Real.sinh_eq]
  norm_num at h0
  linarith

/-- **Characteristic Function Comparison**:
`φ_{DLap(e^{-α})}(θ) ≥ (1 + (θ / α)²)⁻¹` for all `α > 0` and `θ : ℝ`.
In particular, at `α = ε / 2` (`b = 2 / ε`), `φ_{DLap(e^{-ε/2})}(θ) ≥ (1 + b² θ²)⁻¹`. -/
theorem discLapCharFn_ge_contLap (α : ℝ) (hα : 0 < α) (θ : ℝ) :
    (1 + (θ / α) ^ 2)⁻¹ ≤ discLapCharFn α hα θ := by
  rw [discLapCharFn_eq]
  set q : ℝ := Real.exp (-α) with hq_def
  have hq0 : 0 < q := Real.exp_pos (-α)
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)
  have h1mq_pos : 0 < 1 - q := by linarith
  have hnum_pos : 0 < (1 - q) ^ 2 := sq_pos_of_pos h1mq_pos
  have hden_pos : 0 < (1 - q) ^ 2 + 4 * q * Real.sin (θ / 2) ^ 2 := by positivity
  have hsinh : α / 2 < Real.sinh (α / 2) := sinh_gt_self (by positivity)
  have hsinh_sq : (1 - q) ^ 2 / (4 * q) = Real.sinh (α / 2) ^ 2 := by
    rw [Real.sinh_eq, hq_def]
    have hmul : Real.exp (α / 2) * Real.exp (-(α / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hsq1 : Real.exp (-α) = Real.exp (-(α / 2)) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hpos_e : Real.exp (-(α / 2)) ≠ 0 := (Real.exp_pos _).ne'
    have hpos_e2 : Real.exp (-α) ≠ 0 := (Real.exp_pos _).ne'
    have hinv : Real.exp (α / 2) = (Real.exp (-(α / 2)))⁻¹ := by
      rw [← Real.exp_neg, neg_neg]
    rw [hinv, hsq1]
    field_simp [hpos_e]
    ring
  have hratio_le : 4 * q / (1 - q) ^ 2 ≤ 4 / α ^ 2 := by
    have hsq_lt : (α / 2) ^ 2 < Real.sinh (α / 2) ^ 2 :=
      sq_lt_sq' (by linarith) hsinh
    rw [← hsinh_sq] at hsq_lt
    have h1 : α ^ 2 / 4 < (1 - q) ^ 2 / (4 * q) := by linarith [show (α / 2) ^ 2 = α ^ 2 / 4 by ring]
    rw [div_le_div_iff₀ hnum_pos (sq_pos_of_pos hα)]
    have h2 : α ^ 2 * (4 * q) < 4 * (1 - q) ^ 2 := by
      have := (div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 4) (by positivity : 0 < 4 * q)).mp h1
      linarith
    linarith
  have hsin_le : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
    have h1 : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
    simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (Real.sin (θ / 2))]) h1
  have hprod : (4 * q / (1 - q) ^ 2) * Real.sin (θ / 2) ^ 2 ≤ (θ / α) ^ 2 := by
    calc (4 * q / (1 - q) ^ 2) * Real.sin (θ / 2) ^ 2
        ≤ (4 / α ^ 2) * (θ / 2) ^ 2 :=
          mul_le_mul hratio_le hsin_le (sq_nonneg _) (by positivity)
      _ = (θ / α) ^ 2 := by field_simp [hα.ne']; ring
  rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hden_pos]
  have hmul : 4 * q * Real.sin (θ / 2) ^ 2 ≤ (θ / α) ^ 2 * (1 - q) ^ 2 := by
    have := mul_le_mul_of_nonneg_right hprod hnum_pos.le
    have hlhs : (4 * q / (1 - q) ^ 2) * Real.sin (θ / 2) ^ 2 * (1 - q) ^ 2 =
        4 * q * Real.sin (θ / 2) ^ 2 := by
      field_simp [hnum_pos.ne']
    linarith
  linarith

/-! #### 3.4 Pure `(ε, 0)`-DP Coordinate-Wise Discrete Laplace Mechanism & Theorem 3A -/

/-- Product i.i.d. Discrete Laplace noise measure on `Fin n → ℤ`. -/
noncomputable def discLapNoiseMeasure (n : ℕ) (α : ℝ) (hα : 0 < α) : Measure (Fin n → ℤ) :=
  Measure.pi (fun _ : Fin n => (DPTheory.discLapPMF α hα).toMeasure)

instance instIsProbabilityMeasureDiscLapNoise (n : ℕ) (α : ℝ) (hα : 0 < α) :
    IsProbabilityMeasure (discLapNoiseMeasure n α hα) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin n => (DPTheory.discLapPMF α hα).toMeasure))

/-- Single-coordinate Discrete Laplace mechanism on `b : Bool` (`signInt b ∈ {-1, 1}`, sensitivity 2). -/
noncomputable def coordDiscLapMech (ε : ℝ) (hε : 0 < ε) (b : Bool) : Measure ℤ :=
  (DPTheory.discLapMech (fun b : Bool => signInt b) 2 (by norm_num) ε hε b).toMeasure

instance instIsProbabilityMeasureCoordDiscLapMech (ε : ℝ) (hε : 0 < ε) (b : Bool) :
    IsProbabilityMeasure (coordDiscLapMech ε hε b) :=
  inferInstanceAs (IsProbabilityMeasure (PMF.toMeasure _))

/-- Coordinate-wise Discrete Laplace mechanism on `y ∈ {-1, 1}^n`:
adds independent `DLap(e^{-ε/2})` noise to each coordinate `signInt (y j) ∈ {-1, 1}`. -/
noncomputable def vecDiscLapMech (n : ℕ) (ε : ℝ) (hε : 0 < ε) (y : SignVec n) :
    Measure (Fin n → ℤ) :=
  Measure.pi (fun j : Fin n => coordDiscLapMech ε hε (y j))

instance instIsProbabilityMeasureVecDiscLapMech (n : ℕ) (ε : ℝ) (hε : 0 < ε) (y : SignVec n) :
    IsProbabilityMeasure (vecDiscLapMech n ε hε y) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi _))

/-- Helper: `HammingAdj x y` on `Fin n → X` means either `x = y` or they differ at a unique `j₀`. -/
lemma hammingAdj_partition {n : ℕ} {X : Type*} [DecidableEq X] {x y : Fin n → X}
    (hxy : HammingAdj x y) :
    (∀ j, x j = y j) ∨ ∃ j₀ : Fin n, True ∧ ∀ j ≠ j₀, x j = y j := by
  unfold HammingAdj HammingDist hammingDist at hxy
  by_cases h0 : (Finset.univ.filter (fun j : Fin n => x j ≠ y j)).card = 0
  · left
    intro j
    by_contra hne
    have hmem : j ∈ Finset.univ.filter (fun j : Fin n => x j ≠ y j) := by simp [hne]
    exact (Finset.ne_empty_iff_nonempty.mpr ⟨j, hmem⟩) (Finset.card_eq_zero.mp h0)
  · right
    have h1 : (Finset.univ.filter (fun j : Fin n => x j ≠ y j)).card = 1 := by omega
    obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp h1
    refine ⟨j₀, trivial, fun j hne => ?_⟩
    by_contra hxyj
    have hmem : j ∈ Finset.univ.filter (fun j : Fin n => x j ≠ y j) := by simp [hxyj]
    rw [hj₀, Finset.mem_singleton] at hmem
    exact hne hmem

/-- **Pure `(ε, 0)`-DP of `vecDiscLapMech`** directly via `DPTheory.PureDP.parallel_pi`
and `DPTheory.discLapMech_pureDP`. -/
theorem vecDiscLapMech_pureDP (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    PureDP (vecDiscLapMech n ε hε) HammingAdj ε := by
  have hM1 : PureDP (coordDiscLapMech ε hε) (fun _ _ => True) ε := by
    unfold coordDiscLapMech
    exact DPTheory.discLapMech_pureDP (by norm_num) hε (fun b₁ b₂ _ => by
      cases b₁ <;> cases b₂ <;> norm_num [signInt])
  have hpar := PureDP.parallel_pi (m := n) (α := SignVec n)
    (B := fun _ : Fin n => Bool) (β := fun _ : Fin n => ℤ)
    (Adj := HammingAdj) (AdjB := fun _ _ _ => True)
    (fun j y => y j) (fun x y hxy => hammingAdj_partition hxy)
    (fun _ => coordDiscLapMech ε hε) hε.le (fun _ => hM1)
  exact hpar

/-- Probability-guarded `ProbPureDP` certificate for `vecDiscLapMech`. -/
theorem vecDiscLapMech_probPureDP (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ProbPureDP (vecDiscLapMech n ε hε) HammingAdj ε :=
  ⟨fun _ => inferInstance, hε.le, vecDiscLapMech_pureDP n hε⟩

/-- Coordinate-wise pushforward of a product measure `Measure.pi` on `Fin n → ℤ`. -/
lemma measure_pi_map_pi {n : ℕ} (μ : Fin n → Measure ℤ) [∀ j, IsProbabilityMeasure (μ j)]
    (f : Fin n → ℤ → ℤ) :
    (Measure.pi μ).map (fun ξ j => f j (ξ j)) = Measure.pi (fun j => (μ j).map (f j)) := by
  have : ∀ j, IsProbabilityMeasure ((μ j).map (f j)) := fun j =>
    ⟨by rw [Measure.map_apply Measurable.of_discrete MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  symm
  refine Measure.pi_eq fun t _ => ?_
  rw [Measure.map_apply Measurable.of_discrete (MeasurableSet.univ_pi fun _ => MeasurableSet.of_discrete)]
  have hpre : (fun (ξ : Fin n → ℤ) j => f j (ξ j)) ⁻¹' Set.univ.pi t =
      Set.univ.pi (fun j => f j ⁻¹' t j) := by
    ext ξ; simp
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun j _ => ?_
  exact (Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete).symm

/-- `vecDiscLapMech` equals the pushforward of `discLapNoiseMeasure` by `ξ ↦ signInt ∘ y + ξ`. -/
lemma vecDiscLapMech_eq_map (n : ℕ) {ε : ℝ} (hε : 0 < ε) (y : SignVec n) :
    vecDiscLapMech n ε hε y =
      (discLapNoiseMeasure n (ε / 2) (by positivity)).map (fun ξ j => signInt (y j) + ξ j) := by
  unfold vecDiscLapMech coordDiscLapMech discLapNoiseMeasure
  have hcoord : ∀ j : Fin n,
      (DPTheory.discLapMech (fun b : Bool => signInt b) 2 (by norm_num) ε hε (y j)).toMeasure =
        ((DPTheory.discLapPMF (ε / 2) (by positivity)).toMeasure).map (fun z => signInt (y j) + z) := by
    intro j
    unfold DPTheory.discLapMech
    have hpmf := DPTheory.pmf_map_toMeasure
      (DPTheory.discLapPMF (ε / (2 : ℕ)) (div_pos hε (by norm_num)))
      (fun z => signInt (y j) + z)
    convert hpmf using 2
  simp_rw [hcoord]
  exact (measure_pi_map_pi (fun _ : Fin n => (DPTheory.discLapPMF (ε / 2) (by positivity)).toMeasure)
    (fun j z => signInt (y j) + z)).symm

/-- Sign-flip invariance of `discLapPMF`: multiplying by `s ∈ {-1, 1}` preserves the measure. -/
lemma discLapPMF_map_sign_mul (α : ℝ) (hα : 0 < α) (b : Bool) :
    ((DPTheory.discLapPMF α hα).toMeasure).map (fun z : ℤ => signInt b * z) =
      (DPTheory.discLapPMF α hα).toMeasure := by
  cases b
  · ext s hs
    rw [Measure.map_apply Measurable.of_discrete hs,
        PMF.toMeasure_apply _ (Measurable.of_discrete hs),
        PMF.toMeasure_apply _ hs]
    have hbij := (Equiv.neg ℤ).tsum_eq
      (fun k : ℤ => s.indicator (⇑(DPTheory.discLapPMF α hα)) k)
    rw [← hbij]
    refine tsum_congr fun k => ?_
    simp only [signInt_false, neg_one_mul, Equiv.neg_apply]
    by_cases hk : -k ∈ s
    · rw [Set.indicator_of_mem (show k ∈ (fun z : ℤ => -z) ⁻¹' s from hk),
          Set.indicator_of_mem hk, DPTheory.discLapPMF_neg]
    · rw [Set.indicator_of_notMem (show k ∉ (fun z : ℤ => -z) ⁻¹' s from hk),
          Set.indicator_of_notMem hk]
  · simp [signInt_true]

/-- Characteristic function of the sum of `m` i.i.d. `discLapPMF α hα` random variables equals
`(discLapCharFn α hα θ)^m`. -/
lemma discLapNoise_sum_charFn (m : ℕ) (α : ℝ) (hα : 0 < α) (θ : ℝ) :
    ∫ ξ : Fin m → ℤ,
        Complex.exp (Complex.I * ((∑ j : Fin m, ξ j : ℤ) : ℂ) * (θ : ℂ))
        ∂(discLapNoiseMeasure m α hα) =
      ((discLapCharFn α hα θ : ℂ)) ^ m := by
  induction m with
  | zero =>
    simp [discLapNoiseMeasure]
  | succ m' ih =>
    have hmp := MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (m' + 1) => (DPTheory.discLapPMF α hα).toMeasure) (0 : Fin (m' + 1))
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 1) => ℤ) (0 : Fin (m' + 1))
    have hrew :
        ∫ ξ : Fin (m' + 1) → ℤ,
          Complex.exp (Complex.I * ((∑ j : Fin (m' + 1), ξ j : ℤ) : ℂ) * (θ : ℂ))
          ∂(discLapNoiseMeasure (m' + 1) α hα) =
        ∫ p : ℤ × (Fin m' → ℤ),
          Complex.exp (Complex.I * (p.1 : ℂ) * (θ : ℂ)) *
          Complex.exp (Complex.I * ((∑ j : Fin m', p.2 j : ℤ) : ℂ) * (θ : ℂ))
          ∂(((DPTheory.discLapPMF α hα).toMeasure).prod (discLapNoiseMeasure m' α hα)) := by
      have hmap :
          ∫ p : ℤ × (Fin m' → ℤ),
            Complex.exp (Complex.I * (p.1 : ℂ) * (θ : ℂ)) *
            Complex.exp (Complex.I * ((∑ j : Fin m', p.2 j : ℤ) : ℂ) * (θ : ℂ))
            ∂(((DPTheory.discLapPMF α hα).toMeasure).prod (discLapNoiseMeasure m' α hα)) =
          ∫ ξ : Fin (m' + 1) → ℤ,
            Complex.exp (Complex.I * ((e ξ).1 : ℂ) * (θ : ℂ)) *
            Complex.exp (Complex.I * ((∑ j : Fin m', (e ξ).2 j : ℤ) : ℂ) * (θ : ℂ))
            ∂(discLapNoiseMeasure (m' + 1) α hα) := by
        unfold discLapNoiseMeasure
        rw [← hmp.map_eq, MeasureTheory.integral_map e.measurable.aemeasurable
          Measurable.of_discrete.aestronglyMeasurable]
      rw [hmap]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      have he1 : (e ξ).1 = ξ 0 := rfl
      have he2 : ∀ j : Fin m', (e ξ).2 j = ξ j.succ := fun _ => rfl
      simp_rw [he1, he2]
      rw [← Complex.exp_add, Fin.sum_univ_succ]
      congr 1; push_cast; ring
    rw [hrew, MeasureTheory.integral_prod_mul
        (f := fun z : ℤ => Complex.exp (Complex.I * (z : ℂ) * (θ : ℂ)))
        (g := fun η : Fin m' → ℤ => Complex.exp (Complex.I * ((∑ j : Fin m', η j : ℤ) : ℂ) * (θ : ℂ))),
        ih, pow_succ']
    congr 1
    -- Single coordinate integral = discLapCharFn α hα θ
    have hint1 : Integrable (fun k : ℤ => Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)))
        (DPTheory.discLapPMF α hα).toMeasure := by
      refine Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun k => ?_)
      have hexp : Complex.I * (k : ℂ) * (θ : ℂ) = (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hexp, Complex.norm_exp_ofReal_mul_I]
    rw [PMF.integral_eq_tsum _ _ hint1]
    simp_rw [Complex.real_smul]
    rw [discLapCharFn_complex_eq α hα θ, discLapCharFn_eq α hα θ]

/-- **6-Line Fejér-Kernel Identity for `m`-Fold Sum of `DPTheory.discLapPMF`**:
for `S_m = ∑_{j=1}^m ξ_j` with i.i.d. `ξ_j ~ DLap(e^{-α})`,
`E[max(0, 1 - |S_m| / 2)] = (1 / (2 π)) ∫_{-π}^{π} K_2(θ) · φ(θ)^m dθ`. -/
theorem discLap_sum_fejer_identity (m : ℕ) (α : ℝ) (hα : 0 < α) :
    ∫ ξ : Fin m → ℤ, max (0 : ℝ) (1 - (|∑ j : Fin m, ξ j| : ℝ) / 2)
        ∂(discLapNoiseMeasure m α hα) =
      (1 / (2 * Real.pi)) *
        ∫ θ in (-Real.pi)..Real.pi, fejerKernel 2 θ * (discLapCharFn α hα θ) ^ m := by
  -- Express integrand via Fejér Fourier coefficient at N = 2
  have hpoint : ∀ ξ : Fin m → ℤ,
      max (0 : ℝ) (1 - (|∑ j : Fin m, ξ j| : ℝ) / 2) =
        (1 / (2 * Real.pi)) *
          ∫ θ in (-Real.pi)..Real.pi,
            fejerKernel 2 θ * Real.cos (((∑ j : Fin m, ξ j : ℤ) : ℝ) * θ) := by
    intro ξ
    simpa using (fejerKernel_fourier_coeff_cos (by norm_num : 0 < 2) (∑ j : Fin m, ξ j)).symm
  simp_rw [hpoint, integral_const_mul]
  congr 1
  -- Swap integral over discLapNoiseMeasure m and intervalIntegral over (-π, π)
  have hle_pi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  simp_rw [intervalIntegral.integral_of_le hle_pi]
  have hint_prod : Integrable
      (Function.uncurry fun (ξ : Fin m → ℤ) (θ : ℝ) =>
        fejerKernel 2 θ * Real.cos (((∑ j : Fin m, ξ j : ℤ) : ℝ) * θ))
      ((discLapNoiseMeasure m α hα).prod (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    refine Integrable.of_bound ?_ 2 (Filter.Eventually.of_forall fun p => ?_)
    · have hmeas : Measurable (fun p : (Fin m → ℤ) × ℝ =>
          (1 + Real.cos p.2) * Real.cos (((∑ j : Fin m, p.1 j : ℤ) : ℝ) * p.2)) := by
        refine (measurable_const.add (Real.continuous_cos.measurable.comp measurable_snd)).mul ?_
        have hsum_meas : Measurable (fun ξ : Fin m → ℤ => ((∑ j : Fin m, ξ j : ℤ) : ℝ)) :=
          Measurable.of_discrete
        exact Real.continuous_cos.measurable.comp ((hsum_meas.comp measurable_fst).mul measurable_snd)
      have heq : (Function.uncurry fun (ξ : Fin m → ℤ) (θ : ℝ) =>
          fejerKernel 2 θ * Real.cos (((∑ j : Fin m, ξ j : ℤ) : ℝ) * θ)) =
          fun p : (Fin m → ℤ) × ℝ =>
            (1 + Real.cos p.2) * Real.cos (((∑ j : Fin m, p.1 j : ℤ) : ℝ) * p.2) := by
        funext ⟨ξ, θ⟩; simp [Function.uncurry, fejerKernel_two_eq]
      rw [heq]
      exact hmeas.aestronglyMeasurable
    · simp only [Function.uncurry, fejerKernel_two_eq, Real.norm_eq_abs, abs_mul]
      have h1 : |1 + Real.cos p.2| ≤ 2 := by
        have hc := Real.abs_cos_le_one p.2
        have hlo := (abs_le.mp hc).1
        have hhi := (abs_le.mp hc).2
        rw [abs_le]; constructor <;> linarith
      have h2 : |Real.cos (((∑ j : Fin m, p.1 j : ℤ) : ℝ) * p.2)| ≤ 1 := Real.abs_cos_le_one _
      nlinarith [abs_nonneg (Real.cos (((∑ j : Fin m, p.1 j : ℤ) : ℝ) * p.2))]
  rw [MeasureTheory.integral_integral_swap hint_prod]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
  dsimp only
  rw [integral_const_mul]
  congr 1
  -- ∫ cos(S_m θ) = Re ∫ exp(i S_m θ) = (discLapCharFn α hα θ)^m
  have hchar := congrArg Complex.re (discLapNoise_sum_charFn m α hα θ)
  have hpow_re : (((discLapCharFn α hα θ : ℂ)) ^ m).re = (discLapCharFn α hα θ) ^ m := by
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hpow_re] at hchar
  rw [← hchar]
  have hint_c : Integrable (fun ξ : Fin m → ℤ =>
      Complex.exp (Complex.I * ((∑ j : Fin m, ξ j : ℤ) : ℂ) * (θ : ℂ)))
      (discLapNoiseMeasure m α hα) := by
    refine Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ξ => ?_)
    have hexp : Complex.I * ((∑ j : Fin m, ξ j : ℤ) : ℂ) * (θ : ℂ) =
        ((((∑ j : Fin m, ξ j : ℤ) : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hexp, Complex.norm_exp_ofReal_mul_I]
  have hre_comm := (Complex.reCLM.integral_comp_comm hint_c).symm
  rw [show (∫ ξ : Fin m → ℤ, Complex.exp (Complex.I * ((∑ j : Fin m, ξ j : ℤ) : ℂ) * (θ : ℂ))
      ∂(discLapNoiseMeasure m α hα)).re =
      ∫ ξ : Fin m → ℤ, (Complex.exp (Complex.I * ((∑ j : Fin m, ξ j : ℤ) : ℂ) * (θ : ℂ))).re
      ∂(discLapNoiseMeasure m α hα) from by simpa using hre_comm]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  dsimp only
  have hexp : Complex.I * ((∑ j : Fin m, ξ j : ℤ) : ℂ) * (θ : ℂ) =
      ((((∑ j : Fin m, ξ j : ℤ) : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hexp, Complex.exp_ofReal_mul_I_re]

/-- **Non-Asymptotic Fejér Integral Lower Bound**:
for every `ε > 0` and `m ≥ 1`,
`(1 / (2 π)) ∫_{-π}^{π} K_2(θ) · φ_{DLap(e^{-ε/2})}(θ)^m dθ ≥ (1 / π) · min(1, ε / (2 √m))`. -/
theorem fejer_discLap_integral_lower_bound {ε : ℝ} (hε : 0 < ε) {m : ℕ} (hm : 0 < m) :
    (1 / Real.pi) * min 1 (ε / (2 * Real.sqrt (m : ℝ))) ≤
      (1 / (2 * Real.pi)) *
        ∫ θ in (-Real.pi)..Real.pi,
          fejerKernel 2 θ * (discLapCharFn (ε / 2) (by positivity) θ) ^ m := by
  set T : ℝ := min 1 (ε / (2 * Real.sqrt (m : ℝ))) with hT_def
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsm : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hmR
  have hT_pos : 0 < T := lt_min zero_lt_one (by positivity)
  have hT_le1 : T ≤ 1 := min_le_left _ _
  have hT_le_eps : T ≤ ε / (2 * Real.sqrt (m : ℝ)) := min_le_right _ _
  have hT_le_pi : T ≤ Real.pi := hT_le1.trans (by linarith [Real.pi_gt_three])
  have hcont_f : Continuous (fun θ : ℝ =>
      fejerKernel 2 θ * (discLapCharFn (ε / 2) (by positivity) θ) ^ m) := by
    have hK : Continuous (fun θ : ℝ => fejerKernel 2 θ) := by
      simp_rw [fejerKernel_two_eq]; fun_prop
    have hphi : Continuous (fun θ : ℝ => discLapCharFn (ε / 2) (by positivity) θ) := by
      simp_rw [discLapCharFn_eq]
      refine Continuous.div continuous_const ?_ fun θ => ?_
      · fun_prop
      · have hq0 : 0 < Real.exp (-(ε / 2)) := Real.exp_pos _
        have hq1 : Real.exp (-(ε / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        have h1 : 0 < (1 - Real.exp (-(ε / 2))) ^ 2 := sq_pos_of_pos (by linarith)
        positivity
    exact hK.mul (hphi.pow m)
  have hnn : ∀ θ : ℝ, 0 ≤ fejerKernel 2 θ * (discLapCharFn (ε / 2) (by positivity) θ) ^ m :=
    fun θ => mul_nonneg (fejerKernel_nonneg 2 θ) (pow_nonneg (discLapCharFn_pos _ _ θ).le m)
  -- Restrict integral from [-π, π] to [-T, T]
  have hrestrict :
      ∫ θ in (-T)..T, fejerKernel 2 θ * (discLapCharFn (ε / 2) (by positivity) θ) ^ m ≤
      ∫ θ in (-Real.pi)..Real.pi, fejerKernel 2 θ * (discLapCharFn (ε / 2) (by positivity) θ) ^ m := by
    have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
      (hcont_f.intervalIntegrable (μ := volume) (-Real.pi) (-T))
      (hcont_f.intervalIntegrable (μ := volume) (-T) T)).symm
    have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
      (hcont_f.intervalIntegrable (μ := volume) (-Real.pi) T)
      (hcont_f.intervalIntegrable (μ := volume) T Real.pi)).symm
    have hleft : 0 ≤ ∫ θ in (-Real.pi)..(-T),
        fejerKernel 2 θ * (discLapCharFn (ε / 2) (by positivity) θ) ^ m :=
      intervalIntegral.integral_nonneg (by linarith) fun θ _ => hnn θ
    have hright : 0 ≤ ∫ θ in T..Real.pi,
        fejerKernel 2 θ * (discLapCharFn (ε / 2) (by positivity) θ) ^ m :=
      intervalIntegral.integral_nonneg hT_le_pi fun θ _ => hnn θ
    linarith
  -- Pointwise lower bound on [-T, T]: K_2(θ) * φ(θ)^m ≥ (3 / 2) * (1 - (θ / T)^2)
  have hpt : ∀ θ ∈ Set.Icc (-T) T,
      (3 / 2 : ℝ) * (1 - (θ / T) ^ 2) ≤
        fejerKernel 2 θ * (discLapCharFn (ε / 2) (by positivity) θ) ^ m := by
    intro θ hθ
    have hθ_abs : |θ| ≤ T := abs_le.mpr hθ
    have hθ_le1 : |θ| ≤ 1 := hθ_abs.trans hT_le1
    have hθ2_le1 : θ ^ 2 ≤ 1 := by
      have := sq_le_sq' (by linarith [abs_le.mp hθ_le1]) (abs_le.mp hθ_le1).2
      simpa using this
    -- K_2(θ) = 1 + cos θ ≥ 3 / 2 since cos θ ≥ 1 - θ² / 2 ≥ 1 / 2
    have hK_ge : (3 / 2 : ℝ) ≤ fejerKernel 2 θ := by
      rw [fejerKernel_two_eq]
      have hcos : 1 - θ ^ 2 / 2 ≤ Real.cos θ := by
        have h := Real.one_sub_sq_div_two_le_cos (x := θ)
        linarith
      linarith
    -- φ(θ)^m ≥ (1 + (2/ε)^2 θ^2)^{-m} ≥ exp(-m (2/ε)^2 θ^2) ≥ 1 - (θ/T)^2
    have hphi_ge : 1 - (θ / T) ^ 2 ≤ (discLapCharFn (ε / 2) (by positivity) θ) ^ m := by
      have h1 : (1 + (θ / (ε / 2)) ^ 2)⁻¹ ≤ discLapCharFn (ε / 2) (by positivity) θ :=
        discLapCharFn_ge_contLap (ε / 2) (by positivity) θ
      have hbase_nn : 0 ≤ (1 + (θ / (ε / 2)) ^ 2)⁻¹ := by positivity
      have hpow1 : ((1 + (θ / (ε / 2)) ^ 2)⁻¹) ^ m ≤
          (discLapCharFn (ε / 2) (by positivity) θ) ^ m :=
        pow_le_pow_left₀ hbase_nn h1 m
      have hexp1 : Real.exp (-(θ / (ε / 2)) ^ 2) ≤ (1 + (θ / (ε / 2)) ^ 2)⁻¹ := by
        rw [Real.exp_neg, inv_le_inv₀ (Real.exp_pos _) (by positivity)]
        linarith [Real.add_one_le_exp ((θ / (ε / 2)) ^ 2)]
      have hpow2 : Real.exp (-((m : ℝ) * (θ / (ε / 2)) ^ 2)) ≤
          ((1 + (θ / (ε / 2)) ^ 2)⁻¹) ^ m := by
        calc Real.exp (-((m : ℝ) * (θ / (ε / 2)) ^ 2))
            = (Real.exp (-(θ / (ε / 2)) ^ 2)) ^ m := by
              rw [← Real.exp_natCast_mul]; congr 1; ring
          _ ≤ ((1 + (θ / (ε / 2)) ^ 2)⁻¹) ^ m :=
              pow_le_pow_left₀ (Real.exp_nonneg _) hexp1 m
      have hquad : (m : ℝ) * (θ / (ε / 2)) ^ 2 ≤ (θ / T) ^ 2 := by
        have hT2 : T ^ 2 ≤ (ε / (2 * Real.sqrt (m : ℝ))) ^ 2 :=
          sq_le_sq' (by linarith) hT_le_eps
        have hT2' : T ^ 2 ≤ ε ^ 2 / (4 * (m : ℝ)) := by
          rw [div_pow, mul_pow, Real.sq_sqrt hmR.le] at hT2
          linarith [show (2 : ℝ) ^ 2 * (m : ℝ) = 4 * (m : ℝ) by ring]
        have hinv : 4 * (m : ℝ) / ε ^ 2 ≤ 1 / T ^ 2 := by
          rw [div_le_div_iff₀ (sq_pos_of_pos hε) (sq_pos_of_pos hT_pos)]
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (m : ℝ))).mp hT2'
          linarith
        have hrew1 : (m : ℝ) * (θ / (ε / 2)) ^ 2 = (4 * (m : ℝ) / ε ^ 2) * θ ^ 2 := by
          field_simp [hε.ne']; ring
        have hrew2 : (θ / T) ^ 2 = (1 / T ^ 2) * θ ^ 2 := by
          field_simp [hT_pos.ne']
        rw [hrew1, hrew2]
        exact mul_le_mul_of_nonneg_right hinv (sq_nonneg θ)
      have hexp2 : 1 - (θ / T) ^ 2 ≤ Real.exp (-((m : ℝ) * (θ / (ε / 2)) ^ 2)) := by
        calc 1 - (θ / T) ^ 2
            ≤ Real.exp (-((θ / T) ^ 2)) := by linarith [Real.add_one_le_exp (-((θ / T) ^ 2))]
          _ ≤ Real.exp (-((m : ℝ) * (θ / (ε / 2)) ^ 2)) := Real.exp_le_exp.mpr (by linarith)
      exact hexp2.trans (hpow2.trans hpow1)
    have h1m_nn : 0 ≤ 1 - (θ / T) ^ 2 := by
      have hdiv : |θ / T| ≤ 1 := by
        rw [abs_div, abs_of_pos hT_pos, div_le_one hT_pos]; exact hθ_abs
      have hsq : (θ / T) ^ 2 ≤ 1 := by
        simpa using sq_le_sq' (by linarith [abs_le.mp hdiv]) (abs_le.mp hdiv).2
      linarith
    exact mul_le_mul hK_ge hphi_ge h1m_nn (fejerKernel_nonneg 2 θ)
  -- Evaluate ∫_{-T}^T (3/2) * (1 - (θ/T)^2) dθ = 2 T
  have hpoly_int : ∫ θ in (-T)..T, (3 / 2 : ℝ) * (1 - (θ / T) ^ 2) = 2 * T := by
    let F : ℝ → ℝ := fun θ => (3 / 2 : ℝ) * (θ - θ ^ 3 / (3 * T ^ 2))
    have hderiv : ∀ θ ∈ Set.uIcc (-T) T,
        HasDerivAt F ((3 / 2 : ℝ) * (1 - (θ / T) ^ 2)) θ := by
      intro θ _
      have h3 : HasDerivAt (fun u : ℝ => u ^ 3 / (3 * T ^ 2)) ((θ / T) ^ 2) θ := by
        convert (hasDerivAt_pow 3 θ).div_const (3 * T ^ 2) using 1
        field_simp [hT_pos.ne']
        norm_num; ring
      exact ((hasDerivAt_id θ).sub h3).const_mul (3 / 2 : ℝ)
    have hcont_poly : Continuous (fun x : ℝ => (3 / 2 : ℝ) * (1 - (x / T) ^ 2)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_poly.intervalIntegrable (-T) T)]
    dsimp [F]
    field_simp [hT_pos.ne']
    ring
  have hint_le : 2 * T ≤
      ∫ θ in (-T)..T, fejerKernel 2 θ * (discLapCharFn (ε / 2) (by positivity) θ) ^ m := by
    rw [← hpoly_int]
    have hcont_poly : Continuous (fun x : ℝ => (3 / 2 : ℝ) * (1 - (x / T) ^ 2)) := by fun_prop
    exact intervalIntegral.integral_mono_on (by linarith)
      (hcont_poly.intervalIntegrable (-T) T) (hcont_f.intervalIntegrable (-T) T) hpt
  have hcomb : 2 * T ≤
      ∫ θ in (-Real.pi)..Real.pi, fejerKernel 2 θ * (discLapCharFn (ε / 2) (by positivity) θ) ^ m :=
    hint_le.trans hrestrict
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hmul := mul_le_mul_of_nonneg_left hcomb (show (0 : ℝ) ≤ 1 / (2 * Real.pi) by positivity)
  have hlhs : (1 / (2 * Real.pi)) * (2 * T) = (1 / Real.pi) * T := by
    field_simp [hpi_pos.ne']
  linarith

/-- Deterministic linear-time distinguisher from Theorem 4.1 (`prob17_book.tex`):
`F(r, z_r, w) := 1[⟨w_r, z_r⟩ ≥ |r| - 1]`. -/
def fejerDistinguisher {n : ℕ} (r : Mask n) (z : SignVec n) (w : Fin n → ℤ) : Bool :=
  decide ((maskWeight r : ℤ) - 1 ≤ maskedInnerProdInt r w z)

/-- `fejerDistinguisher` respects the mask `r` (depends on `z` only through `z_r`). -/
theorem fejerDistinguisher_respectsMask {n : ℕ} :
    RespectsMask (fun (r : Mask n) (z : SignVec n) (w : Fin n → ℤ) (_ : Unit) =>
      fejerDistinguisher r z w) := by
  intro r z z' w _ hagree
  have hmip : maskedInnerProdInt r w z = maskedInnerProdInt r w z' := by
    unfold maskedInnerProdInt
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hr : r j = true
    · simp [hr, hagree j hr]
    · simp [hr]
  simp only [fejerDistinguisher, hmip]

/-- Projection of `discLapNoiseMeasure n α` onto a subset `S ⊆ Fin n` of size `m` with arbitrary
per-coordinate sign flips `s : Fin n → Bool` pushes forward to `discLapNoiseMeasure m α`. -/
lemma discLapNoise_sum_subset_dist {n : ℕ} (α : ℝ) (hα : 0 < α)
    (S : Finset (Fin n)) (s : Fin n → Bool) :
    (discLapNoiseMeasure n α hα).map (fun ξ => ∑ j ∈ S, signInt (s j) * ξ j) =
      (discLapNoiseMeasure S.card α hα).map (fun η => ∑ k : Fin S.card, η k) := by
  let μ := (DPTheory.discLapPMF α hα).toMeasure
  let e : Fin S.card ≃ {j : Fin n // j ∈ S} := S.equivFin.symm
  -- First, signing each coordinate preserves discLapNoiseMeasure n α hα
  have hsign : (discLapNoiseMeasure n α hα).map (fun ξ j => signInt (s j) * ξ j) =
      discLapNoiseMeasure n α hα := by
    unfold discLapNoiseMeasure
    rw [measure_pi_map_pi (fun _ : Fin n => μ) (fun j z => signInt (s j) * z)]
    congr 1; funext j
    exact discLapPMF_map_sign_mul α hα (s j)
  -- Next, restricting to the coordinates in S gives discLapNoiseMeasure S.card α hα
  have hproj : (discLapNoiseMeasure n α hα).map (fun ξ (k : Fin S.card) => ξ (e k).1) =
      discLapNoiseMeasure S.card α hα := by
    -- Prove via Measure.pi_eq on rectangles
    symm
    refine Measure.pi_eq fun t _ => ?_
    rw [Measure.map_apply Measurable.of_discrete (MeasurableSet.univ_pi fun _ => MeasurableSet.of_discrete)]
    let u : Fin n → Set ℤ := fun j => if h : j ∈ S then t (e.symm ⟨j, h⟩) else Set.univ
    have hpre : (fun (ξ : Fin n → ℤ) (k : Fin S.card) => ξ (e k).1) ⁻¹' Set.univ.pi t =
        Set.univ.pi u := by
      ext ξ
      simp only [Set.mem_preimage, Set.mem_univ_pi]
      constructor
      · intro h j
        dsimp [u]
        split_ifs with hj
        · simpa using h (e.symm ⟨j, hj⟩)
        · trivial
      · intro h k
        have hk := h (e k).1
        dsimp [u] at hk
        simp only [(e k).2, e.symm_apply_apply] at hk
        exact hk
    rw [hpre]
    unfold discLapNoiseMeasure
    rw [Measure.pi_pi]
    have hprod_split : ∏ j : Fin n, μ (u j) = ∏ j ∈ S, μ (u j) := by
      rw [← Finset.prod_subset (Finset.subset_univ S)]
      intro j _ hj
      simp [u, hj]
    change ∏ j : Fin n, μ (u j) = ∏ i : Fin S.card, μ (t i)
    rw [hprod_split, ← Finset.prod_attach S (fun j => μ (u j))]
    refine Fintype.prod_equiv e.symm _ _ fun j => ?_
    simp [u, j.2]
  calc (discLapNoiseMeasure n α hα).map (fun ξ => ∑ j ∈ S, signInt (s j) * ξ j)
      = ((discLapNoiseMeasure n α hα).map (fun ξ j => signInt (s j) * ξ j)).map
          (fun ξ => ∑ j ∈ S, ξ j) := by
        rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]; rfl
    _ = (discLapNoiseMeasure n α hα).map (fun ξ => ∑ j ∈ S, ξ j) := by rw [hsign]
    _ = ((discLapNoiseMeasure n α hα).map (fun ξ (k : Fin S.card) => ξ (e k).1)).map
          (fun η => ∑ k : Fin S.card, η k) := by
        rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
        congr 1; funext ξ
        dsimp [Function.comp]
        rw [← Finset.sum_attach S (fun j => ξ j)]
        exact (Fintype.sum_equiv e (fun k => ξ (e k).1) (fun j => ξ j.1) (fun _ => rfl)).symm
    _ = (discLapNoiseMeasure S.card α hα).map (fun η => ∑ k : Fin S.card, η k) := by rw [hproj]

/-- **Theorem 3A (Theorem 4.1 of `prob17_book.tex` — Non-Asymptotic Fejér-Kernel Tightness)**:
For EVERY `ε > 0` and EVERY `n ≥ 1`, the pure `(ε, 0)`-DP coordinate-wise Discrete Laplace
mechanism `W ~ vecDiscLapMech n ε hε Y` (`ProbPureDP`) and the deterministic masked distinguisher
`F(r, z_r, w) = 1[⟨w_r, z_r⟩ ≥ |r| - 1]` satisfy:
`|E_{Y, W, R, I}[F(R, Y_R, W) - F(R, Y_R^{(I)}, W)]| > min(1/10, ε / (20 √n))`.

Consequently, Theorem 1's `1/√n` threshold is non-asymptotically tight for every fixed `ε > 0`. -/
theorem theorem3A_fejer_tightness_barrier {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    min (1 / 10 : ℝ) (ε / (20 * Real.sqrt (n : ℝ))) <
      |cubeAvg (fun y : SignVec n =>
        cubeAvg (fun i : Fin n =>
          cubeAvg (fun r : Mask n =>
            ∫ w : Fin n → ℤ,
              (boolToReal (fejerDistinguisher r y w) -
               boolToReal (fejerDistinguisher r (flipCoord y i) w))
              ∂(vecDiscLapMech n ε hε y))))| := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set α : ℝ := ε / 2
  have hα : 0 < α := by positivity
  -- Step 1: Compute the inner integral for each fixed (y, i, r)
  have hinner : ∀ (y : SignVec n) (i : Fin n) (r : Mask n),
      ∫ w : Fin n → ℤ,
        (boolToReal (fejerDistinguisher r y w) -
         boolToReal (fejerDistinguisher r (flipCoord y i) w))
        ∂(vecDiscLapMech n ε hε y) =
      if r i = true then
        (1 / (2 * Real.pi)) *
          ∫ θ in (-Real.pi)..Real.pi,
            fejerKernel 2 θ * (discLapCharFn α hα θ) ^ (maskWeight r)
      else 0 := by
    intro y i r
    by_cases hri : r i = true
    · simp only [hri, ↓reduceIte]
      rw [vecDiscLapMech_eq_map n hε y]
      have hmeas_diff : Measurable (fun w : Fin n → ℤ =>
          boolToReal (fejerDistinguisher r y w) -
          boolToReal (fejerDistinguisher r (flipCoord y i) w)) := Measurable.of_discrete
      rw [MeasureTheory.integral_map Measurable.of_discrete.aemeasurable
          hmeas_diff.aestronglyMeasurable]
      let S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => r j = true)
      have hS_card : S.card = maskWeight r := rfl
      have h1_sum : ∀ ξ : Fin n → ℤ,
          maskedInnerProdInt r (fun j => signInt (y j) + ξ j) y =
            (maskWeight r : ℤ) + ∑ j ∈ S, signInt (y j) * ξ j := by
        intro ξ
        unfold maskedInnerProdInt maskWeight
        rw [← Finset.sum_filter, Finset.sum_congr rfl (g := fun j => 1 + signInt (y j) * ξ j)]
        · rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
        · intro j _; rw [add_mul, signInt_mul_self]; ring
      have h2_sum : ∀ ξ : Fin n → ℤ,
          maskedInnerProdInt r (fun j => signInt (y j) + ξ j) (flipCoord y i) =
            (maskWeight r : ℤ) - 2 +
              ∑ j ∈ S, signInt (flipCoord y i j) * ξ j := by
        intro ξ
        unfold maskedInnerProdInt maskWeight
        rw [← Finset.sum_filter]
        have hiS : i ∈ S := by simp [S, hri]
        have hsplit : ∀ j ∈ S,
            (signInt (y j) + ξ j) * signInt (flipCoord y i j) =
              (if j = i then (-1 : ℤ) else 1) + signInt (flipCoord y i j) * ξ j := by
          intro j _
          by_cases hji : j = i
          · subst hji
            simp only [↓reduceIte, flipCoord_apply_self, signInt_not]
            have := signInt_mul_self (y j)
            linarith [show (signInt (y j) + ξ j) * -signInt (y j) =
              -(signInt (y j) * signInt (y j)) + -signInt (y j) * ξ j by ring]
          · simp only [hji, ↓reduceIte, flipCoord_apply_ne y hji]
            have := signInt_mul_self (y j)
            linarith [show (signInt (y j) + ξ j) * signInt (y j) =
              signInt (y j) * signInt (y j) + signInt (y j) * ξ j by ring]
        rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
        congr 1
        have hones : ∑ j ∈ S, (if j = i then (-1 : ℤ) else 1) = (S.card : ℤ) - 2 := by
          have hite : ∀ j ∈ S, (if j = i then (-1 : ℤ) else (1 : ℤ)) =
              1 - if j = i then (2 : ℤ) else 0 := by
            intro j _; split_ifs <;> norm_num
          rw [Finset.sum_congr rfl hite, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
              mul_one, Finset.sum_ite_eq' S i]
          simp [hiS]
        exact hones
      -- Split integral into two terms and reduce both to discLapNoiseMeasure (maskWeight r) α hα
      have hint1 : Integrable (fun ξ : Fin n → ℤ =>
          boolToReal (decide ((maskWeight r : ℤ) - 1 ≤
            maskedInnerProdInt r (fun j => signInt (y j) + ξ j) y)))
          (discLapNoiseMeasure n α hα) :=
        Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun ξ => by
            rw [Real.norm_eq_abs, abs_of_nonneg (boolToReal_mem_Icc _).1]
            exact (boolToReal_mem_Icc _).2)
      have hint2 : Integrable (fun ξ : Fin n → ℤ =>
          boolToReal (decide ((maskWeight r : ℤ) - 1 ≤
            maskedInnerProdInt r (fun j => signInt (y j) + ξ j) (flipCoord y i))))
          (discLapNoiseMeasure n α hα) :=
        Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun ξ => by
            rw [Real.norm_eq_abs, abs_of_nonneg (boolToReal_mem_Icc _).1]
            exact (boolToReal_mem_Icc _).2)
      unfold fejerDistinguisher
      rw [integral_sub hint1 hint2]
      have hterm1 :
          ∫ ξ : Fin n → ℤ,
            boolToReal (decide ((maskWeight r : ℤ) - 1 ≤
              maskedInnerProdInt r (fun j => signInt (y j) + ξ j) y))
            ∂(discLapNoiseMeasure n α hα) =
          ∫ η : Fin S.card → ℤ,
            boolToReal (decide ((-1 : ℤ) ≤ ∑ k : Fin S.card, η k))
            ∂(discLapNoiseMeasure S.card α hα) := by
        have hrew1 : (fun ξ : Fin n → ℤ =>
            boolToReal (decide ((maskWeight r : ℤ) - 1 ≤
              maskedInnerProdInt r (fun j => signInt (y j) + ξ j) y))) =
            fun ξ => boolToReal (decide ((-1 : ℤ) ≤ ∑ j ∈ S, signInt (y j) * ξ j)) := by
          funext ξ
          rw [h1_sum ξ]
          congr 2; exact propext (by omega)
        rw [hrew1]
        have hm1 := MeasureTheory.integral_map
          (μ := discLapNoiseMeasure n α hα)
          (φ := fun ξ : Fin n → ℤ => ∑ j ∈ S, signInt (y j) * ξ j)
          (f := fun t : ℤ => boolToReal (decide ((-1 : ℤ) ≤ t)))
          Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable
        have hm2 := MeasureTheory.integral_map
          (μ := discLapNoiseMeasure S.card α hα)
          (φ := fun η : Fin S.card → ℤ => ∑ k : Fin S.card, η k)
          (f := fun t : ℤ => boolToReal (decide ((-1 : ℤ) ≤ t)))
          Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable
        rw [← hm1, discLapNoise_sum_subset_dist α hα S y, hm2]
      have hterm2 :
          ∫ ξ : Fin n → ℤ,
            boolToReal (decide ((maskWeight r : ℤ) - 1 ≤
              maskedInnerProdInt r (fun j => signInt (y j) + ξ j) (flipCoord y i)))
            ∂(discLapNoiseMeasure n α hα) =
          ∫ η : Fin S.card → ℤ,
            boolToReal (decide ((1 : ℤ) ≤ ∑ k : Fin S.card, η k))
            ∂(discLapNoiseMeasure S.card α hα) := by
        have hrew2 : (fun ξ : Fin n → ℤ =>
            boolToReal (decide ((maskWeight r : ℤ) - 1 ≤
              maskedInnerProdInt r (fun j => signInt (y j) + ξ j) (flipCoord y i)))) =
            fun ξ => boolToReal (decide ((1 : ℤ) ≤ ∑ j ∈ S, signInt (flipCoord y i j) * ξ j)) := by
          funext ξ
          rw [h2_sum ξ]
          congr 2; exact propext (by omega)
        rw [hrew2]
        have hm1 := MeasureTheory.integral_map
          (μ := discLapNoiseMeasure n α hα)
          (φ := fun ξ : Fin n → ℤ => ∑ j ∈ S, signInt (flipCoord y i j) * ξ j)
          (f := fun t : ℤ => boolToReal (decide ((1 : ℤ) ≤ t)))
          Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable
        have hm2 := MeasureTheory.integral_map
          (μ := discLapNoiseMeasure S.card α hα)
          (φ := fun η : Fin S.card → ℤ => ∑ k : Fin S.card, η k)
          (f := fun t : ℤ => boolToReal (decide ((1 : ℤ) ≤ t)))
          Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable
        rw [← hm1, discLapNoise_sum_subset_dist α hα S (flipCoord y i), hm2]
      rw [hterm1, hterm2]
      -- By symmetry η ↦ -η of discLapNoiseMeasure S.card α hα,
      -- ∫ (1[S ≥ -1] - 1[S ≥ 1]) = ∫ (1[S = 0] + 1[S = -1]) = ∫ max(0, 1 - |S|/2)
      have hsymm : (discLapNoiseMeasure S.card α hα).map (fun η k => -η k) =
          discLapNoiseMeasure S.card α hα := by
        unfold discLapNoiseMeasure
        rw [measure_pi_map_pi (fun _ : Fin S.card => (DPTheory.discLapPMF α hα).toMeasure)
          (fun _ z => -z)]
        congr 1; funext _
        simpa [signInt_false] using discLapPMF_map_sign_mul α hα false
      have hint_a : Integrable (fun η : Fin S.card → ℤ =>
          boolToReal (decide ((-1 : ℤ) ≤ ∑ k : Fin S.card, η k)))
          (discLapNoiseMeasure S.card α hα) :=
        Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun _ => by
            rw [Real.norm_eq_abs, abs_of_nonneg (boolToReal_mem_Icc _).1]
            exact (boolToReal_mem_Icc _).2)
      have hint_b : Integrable (fun η : Fin S.card → ℤ =>
          boolToReal (decide ((1 : ℤ) ≤ ∑ k : Fin S.card, η k)))
          (discLapNoiseMeasure S.card α hα) :=
        Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun _ => by
            rw [Real.norm_eq_abs, abs_of_nonneg (boolToReal_mem_Icc _).1]
            exact (boolToReal_mem_Icc _).2)
      have hint_ab : Integrable (fun η : Fin S.card → ℤ =>
          boolToReal (decide ((-1 : ℤ) ≤ ∑ k : Fin S.card, η k)) -
          boolToReal (decide ((1 : ℤ) ≤ ∑ k : Fin S.card, η k)))
          (discLapNoiseMeasure S.card α hα) := hint_a.sub hint_b
      rw [← integral_sub hint_a hint_b]
      have hint_neg : Integrable (fun η : Fin S.card → ℤ =>
          boolToReal (decide ((-1 : ℤ) ≤ ∑ k : Fin S.card, (-η k))) -
          boolToReal (decide ((1 : ℤ) ≤ ∑ k : Fin S.card, (-η k))))
          (discLapNoiseMeasure S.card α hα) :=
        Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 2
          (Filter.Eventually.of_forall fun η => by
            have h1 := boolToReal_mem_Icc (decide ((-1 : ℤ) ≤ ∑ k : Fin S.card, (-η k)))
            have h2 := boolToReal_mem_Icc (decide ((1 : ℤ) ≤ ∑ k : Fin S.card, (-η k)))
            rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2])
      have heq_neg :
          ∫ η : Fin S.card → ℤ,
            (boolToReal (decide ((-1 : ℤ) ≤ ∑ k : Fin S.card, η k)) -
             boolToReal (decide ((1 : ℤ) ≤ ∑ k : Fin S.card, η k)))
            ∂(discLapNoiseMeasure S.card α hα) =
          ∫ η : Fin S.card → ℤ,
            (boolToReal (decide ((-1 : ℤ) ≤ ∑ k : Fin S.card, (-η k))) -
             boolToReal (decide ((1 : ℤ) ≤ ∑ k : Fin S.card, (-η k))))
            ∂(discLapNoiseMeasure S.card α hα) := by
        conv_lhs => rw [← hsymm]
        rw [MeasureTheory.integral_map Measurable.of_discrete.aemeasurable
            Measurable.of_discrete.aestronglyMeasurable]
      have havg_eq :
          ∫ η : Fin S.card → ℤ,
            (boolToReal (decide ((-1 : ℤ) ≤ ∑ k : Fin S.card, η k)) -
             boolToReal (decide ((1 : ℤ) ≤ ∑ k : Fin S.card, η k)))
            ∂(discLapNoiseMeasure S.card α hα) =
          ∫ η : Fin S.card → ℤ,
            max (0 : ℝ) (1 - (|∑ k : Fin S.card, η k| : ℝ) / 2)
            ∂(discLapNoiseMeasure S.card α hα) := by
        have hsum_int :
            (∫ η : Fin S.card → ℤ,
              (boolToReal (decide ((-1 : ℤ) ≤ ∑ k : Fin S.card, η k)) -
               boolToReal (decide ((1 : ℤ) ≤ ∑ k : Fin S.card, η k)))
              ∂(discLapNoiseMeasure S.card α hα)) +
            (∫ η : Fin S.card → ℤ,
              (boolToReal (decide ((-1 : ℤ) ≤ ∑ k : Fin S.card, (-η k))) -
               boolToReal (decide ((1 : ℤ) ≤ ∑ k : Fin S.card, (-η k))))
              ∂(discLapNoiseMeasure S.card α hα)) =
            2 * ∫ η : Fin S.card → ℤ,
              max (0 : ℝ) (1 - (|∑ k : Fin S.card, η k| : ℝ) / 2)
              ∂(discLapNoiseMeasure S.card α hα) := by
          rw [← integral_add hint_ab hint_neg, ← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
          dsimp only
          have hneg_sum : ∑ k : Fin S.card, (-η k) = -(∑ k : Fin S.card, η k) :=
            Finset.sum_neg_distrib (f := η)
          have hcast_sum : ∑ k : Fin S.card, (η k : ℝ) = ((∑ k : Fin S.card, η k : ℤ) : ℝ) := by
            push_cast; rfl
          rw [hneg_sum, hcast_sum]
          generalize ∑ k : Fin S.card, η k = s
          by_cases hs0 : s = 0
          · subst hs0; norm_num [boolToReal]
          · by_cases hs1 : s = 1
            · subst hs1; norm_num [boolToReal]
            · by_cases hsm1 : s = -1
              · subst hsm1; norm_num [boolToReal]
              · have habs : (2 : ℤ) ≤ |s| := by
                  rcases le_or_gt 0 s with h0 | h0
                  · rw [abs_of_nonneg h0]; omega
                  · rw [abs_of_neg h0]; omega
                have habsR : (2 : ℝ) ≤ |(s : ℝ)| := by exact_mod_cast habs
                rw [max_eq_left (by linarith)]
                rcases lt_or_gt_of_ne hs0 with hlt | hgt
                · have h1 : ¬((-1 : ℤ) ≤ s) := by omega
                  have h2 : ¬((1 : ℤ) ≤ s) := by omega
                  have h3 : (-1 : ℤ) ≤ -s := by omega
                  have h4 : (1 : ℤ) ≤ -s := by omega
                  simp [h1, h2, h3, h4, boolToReal]
                · have h1 : (-1 : ℤ) ≤ s := by omega
                  have h2 : (1 : ℤ) ≤ s := by omega
                  have h3 : ¬((-1 : ℤ) ≤ -s) := by omega
                  have h4 : ¬((1 : ℤ) ≤ -s) := by omega
                  simp [h1, h2, h3, h4, boolToReal]
        linarith
      rw [havg_eq, discLap_sum_fejer_identity S.card α hα, hS_card]
    · simp only [hri]
      have hzero : ∀ w : Fin n → ℤ,
          boolToReal (fejerDistinguisher r y w) -
          boolToReal (fejerDistinguisher r (flipCoord y i) w) = 0 := by
        intro w
        have heq : fejerDistinguisher r y w = fejerDistinguisher r (flipCoord y i) w :=
          fejerDistinguisher_respectsMask r y (flipCoord y i) w () (fun j hj => by
            have hji : j ≠ i := by intro h; subst h; exact hri hj
            exact (flipCoord_apply_ne y hji).symm)
        rw [heq, sub_self]
      simp_rw [hzero, integral_zero]
      simp
  -- Step 2: Lower-bound every r with r i = true by (1/π) * min(1, ε / (2 √n)), then average
  simp_rw [hinner]
  set t0 : ℝ := min 1 (ε / (2 * Real.sqrt (n : ℝ)))
  have ht0_pos : 0 < t0 := lt_min zero_lt_one (by positivity)
  have hper_ri : ∀ (i : Fin n),
      (1 / (2 * Real.pi)) * t0 ≤
        cubeAvg (fun r : Mask n =>
          if r i = true then
            (1 / (2 * Real.pi)) *
              ∫ θ in (-Real.pi)..Real.pi,
                fejerKernel 2 θ * (discLapCharFn α hα θ) ^ (maskWeight r)
          else 0) := by
    intro i
    rw [cubeAvg_mask_split _ i]
    have hfalse : condMean (fun r : Mask n =>
        if r i = true then
          (1 / (2 * Real.pi)) *
            ∫ θ in (-Real.pi)..Real.pi,
              fejerKernel 2 θ * (discLapCharFn α hα θ) ^ (maskWeight r)
        else 0) i false = 0 := by
      unfold condMean
      have : (fun r : CondMask i false =>
          if r.1 i = true then
            (1 / (2 * Real.pi)) *
              ∫ θ in (-Real.pi)..Real.pi,
                fejerKernel 2 θ * (discLapCharFn α hα θ) ^ (maskWeight r.1)
          else 0) = fun _ => 0 := by
        funext r; simp [r.2]
      rw [this, cubeAvg_const]
    have htrue : (1 / Real.pi) * t0 ≤
        condMean (fun r : Mask n =>
          if r i = true then
            (1 / (2 * Real.pi)) *
              ∫ θ in (-Real.pi)..Real.pi,
                fejerKernel 2 θ * (discLapCharFn α hα θ) ^ (maskWeight r)
          else 0) i true := by
      unfold condMean
      calc (1 / Real.pi) * t0
          = cubeAvg (fun _ : CondMask i true => (1 / Real.pi) * t0) := (cubeAvg_const _).symm
        _ ≤ cubeAvg (fun r : CondMask i true =>
              if r.1 i = true then
                (1 / (2 * Real.pi)) *
                  ∫ θ in (-Real.pi)..Real.pi,
                    fejerKernel 2 θ * (discLapCharFn α hα θ) ^ (maskWeight r.1)
              else 0) := by
            refine cubeAvg_le_cubeAvg fun r => ?_
            simp only [r.2, ↓reduceIte]
            have hm_pos : 0 < maskWeight r.1 := by
              unfold maskWeight
              exact Finset.card_pos.mpr ⟨i, by simp [r.2]⟩
            have hm_le : maskWeight r.1 ≤ n := by
              unfold maskWeight
              calc (Finset.univ.filter (fun j : Fin n => r.1 j = true)).card
                  ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
                _ = n := Fintype.card_fin n
            have ht0_le : t0 ≤ min 1 (ε / (2 * Real.sqrt (maskWeight r.1 : ℝ))) := by
              refine le_min (min_le_left _ _) ((min_le_right _ _).trans ?_)
              refine div_le_div_of_nonneg_left hε.le (by positivity) ?_
              have hleR : (maskWeight r.1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm_le
              exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hleR) (by norm_num)
            exact (mul_le_mul_of_nonneg_left ht0_le (by positivity)).trans
              (fejer_discLap_integral_lower_bound hε hm_pos)
    rw [hfalse, add_zero]
    linarith [show (1 / Real.pi) * t0 / 2 = (1 / (2 * Real.pi)) * t0 by ring]
  have havg_ge : (1 / (2 * Real.pi)) * t0 ≤
      cubeAvg (fun _ : SignVec n =>
        cubeAvg (fun i : Fin n =>
          cubeAvg (fun r : Mask n =>
            if r i = true then
              (1 / (2 * Real.pi)) *
                ∫ θ in (-Real.pi)..Real.pi,
                  fejerKernel 2 θ * (discLapCharFn α hα θ) ^ (maskWeight r)
            else 0))) := by
    rw [cubeAvg_const]
    calc (1 / (2 * Real.pi)) * t0
        = cubeAvg (fun _ : Fin n => (1 / (2 * Real.pi)) * t0) := (cubeAvg_const _).symm
      _ ≤ cubeAvg (fun i : Fin n =>
            cubeAvg (fun r : Mask n =>
              if r i = true then
                (1 / (2 * Real.pi)) *
                  ∫ θ in (-Real.pi)..Real.pi,
                    fejerKernel 2 θ * (discLapCharFn α hα θ) ^ (maskWeight r)
              else 0)) := cubeAvg_le_cubeAvg hper_ri
  have hstrict : min (1 / 10 : ℝ) (ε / (20 * Real.sqrt (n : ℝ))) < (1 / (2 * Real.pi)) * t0 := by
    have hmin_eq : min (1 / 10 : ℝ) (ε / (20 * Real.sqrt (n : ℝ))) = (1 / 10 : ℝ) * t0 := by
      dsimp [t0]
      rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 10), mul_one]
      congr 1
      ring
    rw [hmin_eq]
    have hpi_lt : 2 * Real.pi < 10 := by linarith [Real.pi_lt_d2]
    have hcoeff : (1 / 10 : ℝ) < 1 / (2 * Real.pi) :=
      one_div_lt_one_div_of_lt (by positivity) hpi_lt
    exact mul_lt_mul_of_pos_right hcoeff ht0_pos
  have habs : (1 / (2 * Real.pi)) * t0 ≤
      |cubeAvg (fun _ : SignVec n =>
        cubeAvg (fun i : Fin n =>
          cubeAvg (fun r : Mask n =>
            if r i = true then
              (1 / (2 * Real.pi)) *
                ∫ θ in (-Real.pi)..Real.pi,
                  fejerKernel 2 θ * (discLapCharFn α hα θ) ^ (maskWeight r)
            else 0)))| :=
    havg_ge.trans (le_abs_self _)
  exact hstrict.trans_le habs

/-- Coordinate-wise Discrete Laplace `PMF` on `Fin n → ℤ`, built recursively via `PMF.bind`/`PMF.map`
so its `.toMeasure` equals `vecDiscLapMech n ε hε y`. -/
noncomputable def vecDiscLapPMF : (n : ℕ) → (ε : ℝ) → (0 < ε) → SignVec n → PMF (Fin n → ℤ)
  | 0, _, _, _ => PMF.pure Fin.elim0
  | n' + 1, ε, hε, y =>
      (DPTheory.discLapMech (fun b : Bool => signInt b) 2 (by norm_num) ε hε (y 0)).bind
        (fun z => (vecDiscLapPMF n' ε hε (fun j => y j.succ)).map (fun rest => Fin.cons z rest))

lemma vecDiscLapPMF_toMeasure (n : ℕ) {ε : ℝ} (hε : 0 < ε) (y : SignVec n) :
    (vecDiscLapPMF n ε hε y).toMeasure = vecDiscLapMech n ε hε y := by
  induction n with
  | zero =>
    symm
    refine Measure.pi_eq fun t _ => ?_
    simp [vecDiscLapPMF, PMF.toMeasure_pure]
  | succ n' ih =>
    have hmp := MeasureTheory.measurePreserving_piFinSuccAbove
      (fun j : Fin (n' + 1) => coordDiscLapMech ε hε (y j)) (0 : Fin (n' + 1))
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n' + 1) => ℤ) (0 : Fin (n' + 1))
    have hvec_eq : vecDiscLapMech (n' + 1) ε hε y =
        ((coordDiscLapMech ε hε (y 0)).prod (vecDiscLapMech n' ε hε (fun j => y j.succ))).map e.symm := by
      unfold vecDiscLapMech
      have hmap : (Measure.pi (fun j : Fin (n' + 1) => coordDiscLapMech ε hε (y j))).map e =
          (coordDiscLapMech ε hε (y 0)).prod
            (Measure.pi (fun j : Fin n' => coordDiscLapMech ε hε (y j.succ))) := hmp.map_eq
      rw [← hmap, Measure.map_map e.symm.measurable e.measurable]
      simp [Function.comp_def]
    rw [hvec_eq]
    ext s hs
    rw [Measure.map_apply e.symm.measurable hs]
    unfold vecDiscLapPMF
    rw [PMF.toMeasure_bind_apply _ _ s hs]
    have hcoord : (DPTheory.discLapMech (fun b : Bool => signInt b) 2 (by norm_num) ε hε (y 0)).toMeasure =
        coordDiscLapMech ε hε (y 0) := rfl
    rw [Measure.prod_apply (e.symm.measurable hs), ← hcoord, DPTheory.lintegral_pmf_toMeasure]
    refine tsum_congr fun z => ?_
    rw [mul_comm]
    congr 1
    rw [PMF.toMeasure_map_apply _ _ s Measurable.of_discrete hs, ih (fun j => y j.succ)]
    congr 1
    ext rest
    simp only [Set.mem_preimage, e]
    change Fin.cons z rest ∈ s ↔ e.symm (z, rest) ∈ s
    have hcons : Fin.cons z rest = e.symm (z, rest) := by
      funext k
      refine Fin.cases ?_ (fun j => ?_) k
      · simp [e]
      · simp [e]
    rw [hcons]

/-- Exact joint `PMF` of `(Y, W)` for the Theorem 3A Fejér witness, where `Y` is uniform on
`SignVec n` and `W ~ vecDiscLapPMF n ε hε Y` has infinite type `Fin n → ℤ`. -/
noncomputable def fejerWitnessJointPMF (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    PMF (SignVec n × (Fin n → ℤ)) :=
  (uniformFintypePMF (SignVec n)).bind (fun y => (vecDiscLapPMF n ε hε y).map (fun w => (y, w)))

/-- Deterministic Bernoulli-kernel lifting of `fejerDistinguisher` (`PMF.pure`). -/
noncomputable def fejerDistinguisherKernel {n : ℕ}
    (r : Mask n) (z : SignVec n) (w : Fin n → ℤ) : PMF Bool :=
  PMF.pure (fejerDistinguisher r z w)

lemma fejerDistinguisherKernel_respectsMask {n : ℕ} :
    RespectsMaskKernel (fejerDistinguisherKernel (n := n)) := by
  intro r z z' w hagree
  unfold fejerDistinguisherKernel
  congr 1
  exact fejerDistinguisher_respectsMask r z z' w () hagree

lemma oracleMeanK_fejerDistinguisherKernel {n : ℕ}
    (r : Mask n) (z : SignVec n) (w : Fin n → ℤ) :
    oracleMeanK fejerDistinguisherKernel r z w = boolToReal (fejerDistinguisher r z w) := by
  unfold oracleMeanK fejerDistinguisherKernel
  cases h : fejerDistinguisher r z w <;> simp [PMF.pure_apply, boolToReal]

lemma fejerWitnessJointPMF_apply (n : ℕ) {ε : ℝ} (hε : 0 < ε) (y : SignVec n) (w : Fin n → ℤ) :
    fejerWitnessJointPMF n ε hε (y, w) =
      (Fintype.card (SignVec n) : ℝ≥0∞)⁻¹ * vecDiscLapPMF n ε hε y w := by
  unfold fejerWitnessJointPMF
  rw [PMF.bind_apply, tsum_eq_single y]
  · congr 1
    rw [PMF.map_apply, tsum_eq_single w]
    · simp
    · intro w' hw'; simp [hw'.symm]
  · intro y' hy'
    have h0 : ((vecDiscLapPMF n ε hε y').map (fun w' => (y', w'))) (y, w) = 0 := by
      rw [PMF.map_apply]
      have hne : ∀ w', (y, w) ≠ (y', w') := fun w' h => hy' (congrArg Prod.fst h).symm
      simp [hne]
    rw [h0, mul_zero]

lemma integral_finset_sum_real {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  suffices h : Integrable (fun a => ∑ i ∈ s, f i a) μ ∧
      ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ from h.2
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | insert a s ha ih =>
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have ⟨hfs, heq⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    refine ⟨?_, ?_⟩
    · simp_rw [Finset.sum_insert ha]
      exact hfa.add hfs
    · simp_rw [Finset.sum_insert ha]
      rw [integral_add hfa hfs, heq]

lemma pmfExp_fejerWitnessJointPMF {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {f : SignVec n × (Fin n → ℤ) → ℝ} {C : ℝ} (hC : ∀ p, |f p| ≤ C) :
    pmfExp (fejerWitnessJointPMF n ε hε) f =
      cubeAvg (fun y : SignVec n => ∫ w : Fin n → ℤ, f (y, w) ∂(vecDiscLapMech n ε hε y)) := by
  have hsum : Summable (fun p : SignVec n × (Fin n → ℤ) =>
      (fejerWitnessJointPMF n ε hε p).toReal * f p) :=
    summable_pmf_mul_of_bounded _ hC
  unfold pmfExp
  rw [hsum.tsum_prod, tsum_fintype]
  unfold cubeAvg
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hint : Integrable (fun w : Fin n → ℤ => f (y, w)) (vecDiscLapPMF n ε hε y).toMeasure :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hC (y, w))
  have htsum_y : ∑' w : Fin n → ℤ, (vecDiscLapPMF n ε hε y w).toReal * f (y, w) =
      ∫ w : Fin n → ℤ, f (y, w) ∂(vecDiscLapMech n ε hε y) := by
    rw [← vecDiscLapPMF_toMeasure n hε y, PMF.integral_eq_tsum _ _ hint]
    rfl
  rw [← htsum_y, div_eq_inv_mul, ← tsum_mul_left]
  refine tsum_congr fun w => ?_
  rw [fejerWitnessJointPMF_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      mul_assoc]

/-- **Bundled Theorem 3A Certificate + Direct Application to Theorem 1 (`s = 2 n`)**:
For EVERY `n > 0` and `ε > 0`, for the **same** infinite-output-alphabet witness
`(Y, W) ~ fejerWitnessJointPMF n ε hε` (`W : Fin n → ℤ`) and masked distinguisher
`fejerDistinguisherKernel` (a single masked integer inner product over `n` coordinates — linear in
`n` arithmetic operations; bit complexity on unbounded integers is separate):
1. Pure `(ε, 0)`-DP: `ProbPureDP (vecDiscLapMech n ε hε) HammingAdj ε`,
2. Mask dependence: `RespectsMaskKernel fejerDistinguisherKernel`,
3. Non-asymptotic strict advantage `> min(1/10, ε / (20 √n))` under `pmfExp (fejerWitnessJointPMF n ε hε)`,
4. Direct instantiation of `theorem1_specialization_2n` on `(fejerWitnessJointPMF n ε hε, fejerDistinguisherKernel)`
   with `γ := min(1/10, ε / (20 √n))`. -/
theorem theorem3A_fejer_tightness_bundled {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    let μ := fejerWitnessJointPMF n ε hε
    let F := fejerDistinguisherKernel (n := n)
    let γ := min (1 / 10 : ℝ) (ε / (20 * Real.sqrt (n : ℝ)))
    ProbPureDP (vecDiscLapMech n ε hε) HammingAdj ε ∧
    RespectsMaskKernel F ∧
    γ < |pmfExp μ (fun yw =>
      cubeAvg (fun i : Fin n =>
        cubeAvg (fun r : Mask n =>
          oracleMeanK F r yw.1 yw.2 - oracleMeanK F r (flipCoord yw.1 i) yw.2)))| ∧
    (pmfExp μ (fun yw => cubeAvg (fun i : Fin n => alg1ProbK (2 * n) F i yw.1 yw.2 (!(yw.1 i)))) ≤
      Real.sqrt (3 / (2 * (n : ℝ))) ∧
     pmfExp μ (fun yw => cubeAvg (fun i : Fin n => alg1ProbK (2 * n) F i yw.1 yw.2 (!(yw.1 i)))) <
      3 / (2 * Real.sqrt (n : ℝ)) ∧
     2 * γ - (1 + Real.sqrt (3 / 2)) / Real.sqrt (n : ℝ) ≤
      pmfExp μ (fun yw => cubeAvg (fun i : Fin n => alg1ProbK (2 * n) F i yw.1 yw.2 (yw.1 i))) ∧
     2 * γ - 5 / (2 * Real.sqrt (n : ℝ)) <
      pmfExp μ (fun yw => cubeAvg (fun i : Fin n => alg1ProbK (2 * n) F i yw.1 yw.2 (yw.1 i)))) := by
  intro μ F γ
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hDP := vecDiscLapMech_probPureDP n hε
  have hMask := fejerDistinguisherKernel_respectsMask (n := n)
  have hadv_eq :
      pmfExp μ (fun yw =>
        cubeAvg (fun i : Fin n =>
          cubeAvg (fun r : Mask n =>
            oracleMeanK F r yw.1 yw.2 - oracleMeanK F r (flipCoord yw.1 i) yw.2))) =
      cubeAvg (fun y : SignVec n =>
        cubeAvg (fun i : Fin n =>
          cubeAvg (fun r : Mask n =>
            ∫ w : Fin n → ℤ,
              (boolToReal (fejerDistinguisher r y w) -
               boolToReal (fejerDistinguisher r (flipCoord y i) w))
              ∂(vecDiscLapMech n ε hε y)))) := by
    have hbd : ∀ p : SignVec n × (Fin n → ℤ),
        |cubeAvg (fun i : Fin n => cubeAvg (fun r : Mask n =>
          oracleMeanK F r p.1 p.2 - oracleMeanK F r (flipCoord p.1 i) p.2))| ≤ 2 := by
      intro p
      calc |cubeAvg fun i => cubeAvg fun r =>
              oracleMeanK F r p.1 p.2 - oracleMeanK F r (flipCoord p.1 i) p.2|
          ≤ cubeAvg fun i => |cubeAvg fun r =>
              oracleMeanK F r p.1 p.2 - oracleMeanK F r (flipCoord p.1 i) p.2| := abs_cubeAvg_le _
        _ ≤ cubeAvg fun _ : Fin n => (2 : ℝ) := by
            refine cubeAvg_le_cubeAvg fun i => ?_
            calc |cubeAvg fun r => oracleMeanK F r p.1 p.2 - oracleMeanK F r (flipCoord p.1 i) p.2|
                ≤ cubeAvg fun r => |oracleMeanK F r p.1 p.2 - oracleMeanK F r (flipCoord p.1 i) p.2| :=
                  abs_cubeAvg_le _
              _ ≤ cubeAvg fun _ : Mask n => (2 : ℝ) := by
                  refine cubeAvg_le_cubeAvg fun r => ?_
                  have h1 := oracleMeanK_mem_Icc F r p.1 p.2
                  have h2 := oracleMeanK_mem_Icc F r (flipCoord p.1 i) p.2
                  rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
              _ = 2 := cubeAvg_const 2
        _ = 2 := cubeAvg_const 2
    rw [pmfExp_fejerWitnessJointPMF hε hbd]
    refine congrArg cubeAvg (funext fun y => ?_)
    have hint_ir : ∀ (i : Fin n) (r : Mask n),
        Integrable (fun w : Fin n → ℤ =>
          oracleMeanK F r y w - oracleMeanK F r (flipCoord y i) w)
          (vecDiscLapMech n ε hε y) := fun i r =>
      Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 2
        (Filter.Eventually.of_forall fun w => by
          have h1 := oracleMeanK_mem_Icc F r y w
          have h2 := oracleMeanK_mem_Icc F r (flipCoord y i) w
          rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2])
    have hint_i : ∀ i : Fin n,
        Integrable (fun w : Fin n → ℤ =>
          cubeAvg (fun r : Mask n => oracleMeanK F r y w - oracleMeanK F r (flipCoord y i) w))
          (vecDiscLapMech n ε hε y) := fun i =>
      Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 2
        (Filter.Eventually.of_forall fun w => by
          rw [Real.norm_eq_abs]
          calc |cubeAvg fun r => oracleMeanK F r y w - oracleMeanK F r (flipCoord y i) w|
              ≤ cubeAvg fun r => |oracleMeanK F r y w - oracleMeanK F r (flipCoord y i) w| :=
                abs_cubeAvg_le _
            _ ≤ cubeAvg fun _ : Mask n => (2 : ℝ) := by
                refine cubeAvg_le_cubeAvg fun r => ?_
                have h1 := oracleMeanK_mem_Icc F r y w
                have h2 := oracleMeanK_mem_Icc F r (flipCoord y i) w
                rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
            _ = 2 := cubeAvg_const 2)
    change ∫ w : Fin n → ℤ,
        (∑ i : Fin n, cubeAvg (fun r : Mask n =>
          oracleMeanK F r y w - oracleMeanK F r (flipCoord y i) w)) / (Fintype.card (Fin n) : ℝ)
        ∂(vecDiscLapMech n ε hε y) =
      (∑ i : Fin n, cubeAvg (fun r : Mask n =>
        ∫ w : Fin n → ℤ,
          boolToReal (fejerDistinguisher r y w) - boolToReal (fejerDistinguisher r (flipCoord y i) w)
          ∂(vecDiscLapMech n ε hε y))) / (Fintype.card (Fin n) : ℝ)
    rw [integral_div, integral_finset_sum_real _ _ (fun i _ => hint_i i)]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold cubeAvg
    rw [integral_div, integral_finset_sum_real _ _ (fun r _ => hint_ir i r)]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    simp [F, oracleMeanK_fejerDistinguisherKernel]
  have hadv_strict : γ < |pmfExp μ (fun yw =>
      cubeAvg (fun i : Fin n =>
        cubeAvg (fun r : Mask n =>
          oracleMeanK F r yw.1 yw.2 - oracleMeanK F r (flipCoord yw.1 i) yw.2)))| := by
    rw [hadv_eq]
    exact theorem3A_fejer_tightness_barrier hn hε
  exact ⟨hDP, hMask, hadv_strict, theorem1_specialization_2n hn μ hMask hadv_strict.le⟩

end FejerKernelAndTightness

/-! ### Section 4: Theorem 3B — Matching `n^{1/4}` Perturbed-Reveal Barrier (Appendix B) -/

section PerturbedRevealBarrier

/-! #### 4.1 Discrete Laplace Variance Domination & Ideal Channel `C_{priv,asym}(ℓ)` -/

/-- **Appendix B.3 Variance Domination (`prob17_book.tex`, line 749–754)**:
For every `b > 0`, `Var(DLap(e^{-1/b})) = 2 e^{-1/b} / (1 - e^{-1/b})² < 2 b² = Var(Lap(b))`. -/
theorem discLapPMF_variance_lt_contLap {b : ℝ} (hb : 0 < b) :
    ∫ k : ℤ, ((k : ℝ) ^ 2) ∂(DPTheory.discLapPMF (1 / b) (by positivity)).toMeasure < 2 * b ^ 2 := by
  rw [DPTheory.discLapPMF_variance (by positivity : (0 : ℝ) < 1 / b)]
  set α : ℝ := 1 / b
  have hα : 0 < α := by positivity
  set q : ℝ := Real.exp (-α)
  have hq0 : 0 < q := Real.exp_pos (-α)
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)
  have h1mq_pos : 0 < 1 - q := by linarith
  have hsinh : α / 2 < Real.sinh (α / 2) := sinh_gt_self (by positivity)
  have hsinh_sq : (1 - q) ^ 2 / (4 * q) = Real.sinh (α / 2) ^ 2 := by
    rw [Real.sinh_eq]
    have hsq1 : q = Real.exp (-(α / 2)) ^ 2 := by
      dsimp [q]; rw [sq, ← Real.exp_add]; congr 1; ring
    have hpos_e : Real.exp (-(α / 2)) ≠ 0 := (Real.exp_pos _).ne'
    have hinv : Real.exp (α / 2) = (Real.exp (-(α / 2)))⁻¹ := by
      rw [← Real.exp_neg, neg_neg]
    rw [hinv, hsq1]
    field_simp [hpos_e]
    ring
  have hsq_lt : (α / 2) ^ 2 < (1 - q) ^ 2 / (4 * q) := by
    rw [hsinh_sq]
    exact sq_lt_sq' (by linarith) hsinh
  have h1 : α ^ 2 * q < (1 - q) ^ 2 := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * q)).mp hsq_lt
    linarith [show (α / 2) ^ 2 * (4 * q) = α ^ 2 * q by ring]
  rw [div_lt_iff₀ (sq_pos_of_pos h1mq_pos)]
  have hαb : α ^ 2 * b ^ 2 = 1 := by dsimp [α]; field_simp [hb.ne']
  have hmul : q < (1 - q) ^ 2 * b ^ 2 := by
    have := mul_lt_mul_of_pos_right h1 (sq_pos_of_pos hb)
    have hlhs : α ^ 2 * q * b ^ 2 = q := by
      calc α ^ 2 * q * b ^ 2 = (α ^ 2 * b ^ 2) * q := by ring
        _ = 1 * q := by rw [hαb]
        _ = q := one_mul q
    linarith
  linarith

/-- Target tail accuracy `δ_acc := min(0.001, η / 4)` for `C_{priv,asym}(ℓ)`. -/
noncomputable def barrierDeltaAcc (η : ℝ) : ℝ := min (1 / 1000) (η / 4)

/-- Integer-scale Discrete Laplace noise parameter `ℓ'_int := ⌊ℓ⌋₊ / ln(1 / δ_acc)`. -/
noncomputable def barrierNoiseScale (η ℓ : ℝ) : ℝ :=
  (⌊ℓ⌋₊ : ℝ) / Real.log (1 / barrierDeltaAcc η)

lemma barrierDeltaAcc_pos {η : ℝ} (hη : 0 < η) : 0 < barrierDeltaAcc η :=
  lt_min (by norm_num) (by positivity)

lemma barrierDeltaAcc_le_mill {η : ℝ} : barrierDeltaAcc η ≤ 1 / 1000 :=
  min_le_left _ _

lemma barrierDeltaAcc_le_quarter {η : ℝ} : barrierDeltaAcc η ≤ η / 4 :=
  min_le_right _ _

lemma log_inv_barrierDeltaAcc_pos {η : ℝ} (hη : 0 < η) :
    0 < Real.log (1 / barrierDeltaAcc η) := by
  have hpos := barrierDeltaAcc_pos hη
  have hle : barrierDeltaAcc η ≤ 1 / 1000 := barrierDeltaAcc_le_mill
  refine Real.log_pos ?_
  rw [one_lt_div hpos]
  linarith

lemma barrierNoiseScale_ge {ε η ℓ : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hℓ : 4 * Real.log (1 / barrierDeltaAcc η) / ε ≤ (⌊ℓ⌋₊ : ℝ)) :
    4 / ε ≤ barrierNoiseScale η ℓ := by
  unfold barrierNoiseScale
  have hlog : 0 < Real.log (1 / barrierDeltaAcc η) := log_inv_barrierDeltaAcc_pos hη
  rw [le_div_iff₀ hlog]
  have := (div_le_iff₀ hε).mp hℓ
  rw [div_mul_eq_mul_div, div_le_iff₀ hε]
  linarith

/-- Inner-product Discrete Laplace mechanism `z = ⟨x, y⟩ + DLap(e^{-1 / ℓ'})`
(sensitivity `2` in `y` for fixed `x`, and symmetrically sensitivity `2` in `x` for fixed `y`). -/
noncomputable def innerProdDiscLapMech {n : ℕ} (x : SignVec n) (ℓ' : ℝ) (hℓ' : 0 < ℓ')
    (y : SignVec n) : Measure ℤ :=
  (DPTheory.discLapMech (fun y' : SignVec n => innerProdInt x y') 2 (by norm_num)
    (2 / ℓ') (by positivity) y).toMeasure

instance instIsProbabilityMeasureInnerProdDiscLap {n : ℕ} (x : SignVec n) (ℓ' : ℝ) (hℓ' : 0 < ℓ')
    (y : SignVec n) : IsProbabilityMeasure (innerProdDiscLapMech x ℓ' hℓ' y) :=
  inferInstanceAs (IsProbabilityMeasure (PMF.toMeasure _))

lemma innerProdInt_sens {n : ℕ} (x : SignVec n) {y₁ y₂ : SignVec n} (h : HammingAdj y₁ y₂) :
    |innerProdInt x y₁ - innerProdInt x y₂| ≤ (2 : ℤ) := by
  rcases hammingAdj_partition h with hall | ⟨j₀, _, hother⟩
  · have heq : y₁ = y₂ := funext hall
    subst heq; simp
  · unfold innerProdInt
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j₀]
    · cases x j₀ <;> cases y₁ j₀ <;> cases y₂ j₀ <;> norm_num [signInt]
    · intro j _ hne
      rw [hother j hne, sub_self]
    · intro hj; exact (hj (Finset.mem_univ _)).elim

lemma innerProdInt_comm {n : ℕ} (x y : SignVec n) :
    innerProdInt x y = innerProdInt y x := by
  unfold innerProdInt
  refine Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- Alice's view `U = (U_1, z)` in the ideal integer-scale channel `C_{priv,asym}(ℓ)`:
`U_1 = Y + DLap(e^{-ε/4})^n` and `z = ⟨X, Y⟩ + DLap(e^{-1/ℓ'})`. -/
noncomputable def cPrivAsymAliceView (n : ℕ) (ε : ℝ) (hε : 0 < ε) (ℓ' : ℝ) (hℓ' : 0 < ℓ')
    (x y : SignVec n) : Measure ((Fin n → ℤ) × ℤ) :=
  (vecDiscLapMech n (ε / 2) (by positivity) y).prod (innerProdDiscLapMech x ℓ' hℓ' y)

instance instIsProbabilityMeasureCPrivAsymAliceView (n : ℕ) (ε : ℝ) (hε : 0 < ε) (ℓ' : ℝ)
    (hℓ' : 0 < ℓ') (x y : SignVec n) :
    IsProbabilityMeasure (cPrivAsymAliceView n ε hε ℓ' hℓ' x y) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.prod _ _))

/-- Bob's view `V = z` in `C_{priv,asym}(ℓ)` as a mechanism in `x` for fixed `y`. -/
noncomputable def cPrivAsymBobView (n : ℕ) (ℓ' : ℝ) (hℓ' : 0 < ℓ')
    (y x : SignVec n) : Measure ℤ :=
  innerProdDiscLapMech y ℓ' hℓ' x

instance instIsProbabilityMeasureCPrivAsymBobView (n : ℕ) (ℓ' : ℝ) (hℓ' : 0 < ℓ')
    (y x : SignVec n) : IsProbabilityMeasure (cPrivAsymBobView n ℓ' hℓ' y x) :=
  inferInstanceAs (IsProbabilityMeasure (innerProdDiscLapMech y ℓ' hℓ' x))

/-- **Pure `(ε, 0)`-DP of Alice's view in `C_{priv,asym}(ℓ)`** (Appendix B.3),
proved directly from `DPTheory.PureDP.prod_comp`, `vecDiscLapMech_pureDP`, and
`DPTheory.discLapMech_pureDP`. -/
theorem cPrivAsym_alice_probPureDP (n : ℕ) {ε ℓ' : ℝ} (hε : 0 < ε) (hℓ' : 4 / ε ≤ ℓ')
    (x : SignVec n) :
    ProbPureDP (cPrivAsymAliceView n ε hε ℓ' (by linarith [show 0 < 4 / ε by positivity]) x)
      HammingAdj ε := by
  have hℓ'_pos : 0 < ℓ' := lt_of_lt_of_le (by positivity) hℓ'
  have hU1 : PureDP (vecDiscLapMech n (ε / 2) (by positivity)) HammingAdj (ε / 2) :=
    vecDiscLapMech_pureDP n (by positivity)
  have hz_raw : PureDP (innerProdDiscLapMech x ℓ' hℓ'_pos) HammingAdj (2 / ℓ') :=
    DPTheory.discLapMech_pureDP (by norm_num) (by positivity) (fun y₁ y₂ h => innerProdInt_sens x h)
  have h2le : 2 / ℓ' ≤ ε / 2 := by
    rw [div_le_div_iff₀ hℓ'_pos (by norm_num : (0 : ℝ) < 2)]
    have := (div_le_iff₀ hε).mp hℓ'
    linarith
  have hz : PureDP (innerProdDiscLapMech x ℓ' hℓ'_pos) HammingAdj (ε / 2) :=
    hz_raw.mono h2le
  have hprod := PureDP.prod_comp hU1 hz
  have hhalf : ε / 2 + ε / 2 = ε := by ring
  rw [hhalf] at hprod
  exact ⟨fun _ => inferInstance, hε.le, hprod⟩

/-- **Pure `(ε / 2, 0)`-DP of Bob's view in `C_{priv,asym}(ℓ)`** (Appendix B.3). -/
theorem cPrivAsym_bob_probPureDP (n : ℕ) {ε ℓ' : ℝ} (hε : 0 < ε) (hℓ' : 4 / ε ≤ ℓ')
    (y : SignVec n) :
    ProbPureDP (cPrivAsymBobView n ℓ' (by linarith [show 0 < 4 / ε by positivity]) y)
      HammingAdj (ε / 2) := by
  have hℓ'_pos : 0 < ℓ' := lt_of_lt_of_le (by positivity) hℓ'
  have hz_raw : PureDP (cPrivAsymBobView n ℓ' hℓ'_pos y) HammingAdj (2 / ℓ') :=
    DPTheory.discLapMech_pureDP (by norm_num) (by positivity) (fun x₁ x₂ h => innerProdInt_sens y h)
  have h2le : 2 / ℓ' ≤ ε / 2 := by
    rw [div_le_div_iff₀ hℓ'_pos (by norm_num : (0 : ℝ) < 2)]
    have := (div_le_iff₀ hε).mp hℓ'
    linarith
  exact ⟨fun _ => inferInstance, by positivity, hz_raw.mono h2le⟩

/-- Coupled noise measure `(ξ, e) ~ DLap(e^{-ε/4})^n × DLap(e^{-1/ℓ'})` for the ideal
integer-scale channel `C_{priv,asym}(ℓ)` (Appendix B.3, lines 738–755 of `prob17_book.tex`). -/
noncomputable def cPrivAsymNoiseMeasure (n : ℕ) (ε : ℝ) (hε : 0 < ε) (ℓ' : ℝ) (hℓ' : 0 < ℓ') :
    Measure ((Fin n → ℤ) × ℤ) :=
  (discLapNoiseMeasure n (ε / 4) (by positivity)).prod
    (DPTheory.discLapPMF (1 / ℓ') (by positivity)).toMeasure

instance instIsProbabilityMeasureCPrivAsymNoise (n : ℕ) (ε : ℝ) (hε : 0 < ε) (ℓ' : ℝ) (hℓ' : 0 < ℓ') :
    IsProbabilityMeasure (cPrivAsymNoiseMeasure n ε hε ℓ' hℓ') :=
  inferInstanceAs (IsProbabilityMeasure (Measure.prod _ _))

/-- **Single Joint Coupled Channel `C_{priv,asym}(ℓ)` (Appendix B.3, T653–658 & T738)**:
on inputs `(x, y)`, draws independent `(ξ, e) ~ DLap(e^{-ε/4})^n × DLap(e^{-1/ℓ'})` and emits
`(U, V) = ((Y + ξ, ⟨X, Y⟩ + e), ⟨X, Y⟩ + e)` so that the **exact same `z`** is delivered to both
Alice (`U = (U_1, z)`) and Bob (`V = z`). -/
noncomputable def cPrivAsymJointChannel (n : ℕ) (ε : ℝ) (hε : 0 < ε) (ℓ' : ℝ) (hℓ' : 0 < ℓ')
    (x y : SignVec n) : Measure (((Fin n → ℤ) × ℤ) × ℤ) :=
  (cPrivAsymNoiseMeasure n ε hε ℓ' hℓ').map
    (fun p => (((fun j => signInt (y j) + p.1 j), innerProdInt x y + p.2),
                innerProdInt x y + p.2))

instance instIsProbabilityMeasureCPrivAsymJoint (n : ℕ) (ε : ℝ) (hε : 0 < ε) (ℓ' : ℝ) (hℓ' : 0 < ℓ')
    (x y : SignVec n) : IsProbabilityMeasure (cPrivAsymJointChannel n ε hε ℓ' hℓ' x y) :=
  ⟨by
    unfold cPrivAsymJointChannel
    rw [Measure.map_apply Measurable.of_discrete MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

lemma innerProdDiscLapMech_eq_map {n : ℕ} (x : SignVec n) (ℓ' : ℝ) (hℓ' : 0 < ℓ') (y : SignVec n) :
    innerProdDiscLapMech x ℓ' hℓ' y =
      ((DPTheory.discLapPMF (1 / ℓ') (by positivity)).toMeasure).map (fun e => innerProdInt x y + e) := by
  unfold innerProdDiscLapMech DPTheory.discLapMech
  have hpmf := DPTheory.pmf_map_toMeasure
    (DPTheory.discLapPMF ((2 / ℓ') / (2 : ℕ)) (div_pos (by positivity) (by norm_num)))
    (fun e => innerProdInt x y + e)
  have hrate : (2 / ℓ') / ((2 : ℕ) : ℝ) = 1 / ℓ' := by
    push_cast; field_simp [hℓ'.ne']
  rw [hpmf]
  have hpmf_eq : ∀ (a b : ℝ) (ha : 0 < a) (hb : 0 < b), a = b →
      DPTheory.discLapPMF a ha = DPTheory.discLapPMF b hb := fun a b ha hb h => by subst h; rfl
  rw [hpmf_eq _ _ _ (by positivity) hrate]

/-- Alice's marginal view of the coupled joint channel `cPrivAsymJointChannel` equals
`cPrivAsymAliceView` identically. -/
theorem cPrivAsymJointChannel_alice_marginal (n : ℕ) {ε ℓ' : ℝ} (hε : 0 < ε) (hℓ' : 0 < ℓ')
    (x y : SignVec n) :
    (cPrivAsymJointChannel n ε hε ℓ' hℓ' x y).map Prod.fst =
      cPrivAsymAliceView n ε hε ℓ' hℓ' x y := by
  unfold cPrivAsymJointChannel cPrivAsymAliceView cPrivAsymNoiseMeasure
  rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  have h1 := vecDiscLapMech_eq_map n (by positivity : (0 : ℝ) < ε / 2) y
  have hrate : (ε / 2) / 2 = ε / 4 := by ring
  have h1' : vecDiscLapMech n (ε / 2) (by positivity) y =
      (discLapNoiseMeasure n (ε / 4) (by positivity)).map (fun ξ j => signInt (y j) + ξ j) := by
    simpa only [hrate] using h1
  rw [h1', innerProdDiscLapMech_eq_map x ℓ' hℓ' y]
  symm
  refine Measure.prod_eq fun s t _ _ => ?_
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
      Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
      Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
  have hpre : (Prod.fst ∘ fun p : (Fin n → ℤ) × ℤ =>
      (((fun j => signInt (y j) + p.1 j), innerProdInt x y + p.2), innerProdInt x y + p.2)) ⁻¹'
      (s ×ˢ t) =
      ((fun ξ : Fin n → ℤ => fun j => signInt (y j) + ξ j) ⁻¹' s) ×ˢ
      ((fun e : ℤ => innerProdInt x y + e) ⁻¹' t) := by
    ext ⟨ξ, e⟩; simp [Function.comp]
  rw [hpre, Measure.prod_prod]

/-- Bob's marginal view of the coupled joint channel `cPrivAsymJointChannel` equals
`cPrivAsymBobView` identically (using symmetry `innerProdInt_comm`). -/
theorem cPrivAsymJointChannel_bob_marginal (n : ℕ) {ε ℓ' : ℝ} (hε : 0 < ε) (hℓ' : 0 < ℓ')
    (x y : SignVec n) :
    (cPrivAsymJointChannel n ε hε ℓ' hℓ' x y).map Prod.snd =
      cPrivAsymBobView n ℓ' hℓ' y x := by
  unfold cPrivAsymJointChannel cPrivAsymBobView cPrivAsymNoiseMeasure
  rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete,
      innerProdDiscLapMech_eq_map y ℓ' hℓ' x, innerProdInt_comm y x]
  ext s hs
  rw [Measure.map_apply Measurable.of_discrete hs, Measure.map_apply Measurable.of_discrete hs]
  have hpre : (Prod.snd ∘ fun p : (Fin n → ℤ) × ℤ =>
      (((fun j => signInt (y j) + p.1 j), innerProdInt x y + p.2), innerProdInt x y + p.2)) ⁻¹' s =
      Set.univ ×ˢ ((fun e : ℤ => innerProdInt x y + e) ⁻¹' s) := by
    ext ⟨ξ, e⟩; simp [Function.comp]
  rw [hpre, Measure.prod_prod, measure_univ, one_mul]

/-- Alice and Bob receive the exact same inner-product estimate `z` with probability `1`. -/
theorem cPrivAsymJointChannel_shared_z (n : ℕ) {ε ℓ' : ℝ} (hε : 0 < ε) (hℓ' : 0 < ℓ')
    (x y : SignVec n) :
    cPrivAsymJointChannel n ε hε ℓ' hℓ' x y {uv | uv.1.2 = uv.2} = 1 := by
  unfold cPrivAsymJointChannel
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
  have hpre : (fun p : (Fin n → ℤ) × ℤ =>
      (((fun j => signInt (y j) + p.1 j), innerProdInt x y + p.2), innerProdInt x y + p.2)) ⁻¹'
      {uv | uv.1.2 = uv.2} = Set.univ := by
    ext ⟨ξ, e⟩; simp
  rw [hpre, measure_univ]

/-- **Exact Integer-Scale Tail Accuracy of `C_{priv,asym}(ℓ)`** (Appendix B.3, lines 739–746),
proved directly from `DPTheory.discLapPMF_tail_eq`:
`Pr[|e| > ⌊ℓ⌋₊] < δ_acc = min(0.001, η / 4)`. -/
theorem cPrivAsym_accuracy_tail {ε η ℓ : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hℓ : 4 * Real.log (1 / barrierDeltaAcc η) / ε ≤ (⌊ℓ⌋₊ : ℝ)) :
    let ℓ' := barrierNoiseScale η ℓ
    let hℓ' : 0 < ℓ' := lt_of_lt_of_le (by positivity) (barrierNoiseScale_ge hε hη hℓ)
    ((DPTheory.discLapPMF (1 / ℓ') (by positivity)).toMeasure
      {k : ℤ | ((⌊ℓ⌋₊ : ℕ) : ℤ) < |k|}).toReal < barrierDeltaAcc η := by
  intro ℓ' hℓ'
  have hα : 0 < 1 / ℓ' := by positivity
  rw [DPTheory.discLapPMF_tail_eq hα ⌊ℓ⌋₊]
  set r : ℝ := Real.exp (-(1 / ℓ'))
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1pr : 0 < 1 + r := by linarith
  have hnn : 0 ≤ 2 * r ^ (⌊ℓ⌋₊ + 1) / (1 + r) := by positivity
  rw [ENNReal.toReal_ofReal hnn]
  have hpow : r ^ ⌊ℓ⌋₊ = barrierDeltaAcc η := by
    dsimp [r, ℓ', barrierNoiseScale]
    rw [← Real.exp_natCast_mul]
    have hlog : Real.log (1 / barrierDeltaAcc η) ≠ 0 := (log_inv_barrierDeltaAcc_pos hη).ne'
    have hfl_pos : (0 : ℝ) < (⌊ℓ⌋₊ : ℝ) := by
      have : 0 < 4 * Real.log (1 / barrierDeltaAcc η) / ε :=
        div_pos (mul_pos (by norm_num) (log_inv_barrierDeltaAcc_pos hη)) hε
      linarith
    have hexp : (⌊ℓ⌋₊ : ℝ) * -(1 / ((⌊ℓ⌋₊ : ℝ) / Real.log (1 / barrierDeltaAcc η))) =
        Real.log (barrierDeltaAcc η) := by
      have hlog_inv : Real.log (1 / barrierDeltaAcc η) = -Real.log (barrierDeltaAcc η) := by
        rw [one_div, Real.log_inv]
      rw [hlog_inv]
      field_simp [hfl_pos.ne']
    rw [hexp, Real.exp_log (barrierDeltaAcc_pos hη)]
  have h2r : 2 * r / (1 + r) < 1 := by
    rw [div_lt_one h1pr]; linarith
  calc 2 * r ^ (⌊ℓ⌋₊ + 1) / (1 + r)
      = (2 * r / (1 + r)) * r ^ ⌊ℓ⌋₊ := by rw [pow_succ]; ring
    _ < 1 * r ^ ⌊ℓ⌋₊ := mul_lt_mul_of_pos_right h2r (pow_pos hr0 _)
    _ = barrierDeltaAcc η := by rw [one_mul, hpow]

/-- **Channel Accuracy Event (T136 & Appendix B.3, T739–746)** on the coupled joint channel
`cPrivAsymJointChannel`: for every `(x, y)` (and hence averaged over uniform `(X, Y)`),
`Pr[|V - ⟨X, Y⟩| ≤ ℓ] > 1 - barrierDeltaAcc η ≥ 0.999`. -/
theorem cPrivAsymJointChannel_accuracy (n : ℕ) {ε η ℓ : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hℓ : 4 * Real.log (1 / barrierDeltaAcc η) / ε ≤ (⌊ℓ⌋₊ : ℝ)) :
    let ℓ' := barrierNoiseScale η ℓ
    let hℓ' : 0 < ℓ' := lt_of_lt_of_le (by positivity) (barrierNoiseScale_ge hε hη hℓ)
    (∀ x y : SignVec n,
      1 - barrierDeltaAcc η <
        ((cPrivAsymJointChannel n ε hε ℓ' hℓ' x y)
          {uv | |(uv.2 : ℝ) - (innerProdInt x y : ℝ)| ≤ ℓ}).toReal) ∧
    (999 / 1000 : ℝ) <
      cubeAvg (fun x : SignVec n => cubeAvg (fun y : SignVec n =>
        ((cPrivAsymJointChannel n ε hε ℓ' hℓ' x y)
          {uv | |(uv.2 : ℝ) - (innerProdInt x y : ℝ)| ≤ ℓ}).toReal)) := by
  intro ℓ' hℓ'
  have hℓ_pos : 0 < ℓ := by
    have hfl_pos : (0 : ℝ) < (⌊ℓ⌋₊ : ℝ) := by
      have : 0 < 4 * Real.log (1 / barrierDeltaAcc η) / ε :=
        div_pos (mul_pos (by norm_num) (log_inv_barrierDeltaAcc_pos hη)) hε
      linarith
    have hfl_posN : 0 < ⌊ℓ⌋₊ := by exact_mod_cast hfl_pos
    exact lt_of_lt_of_le hfl_pos (Nat.floor_le (by by_contra h; push Not at h; simp [Nat.floor_of_nonpos h.le] at hfl_posN))
  have htail := cPrivAsym_accuracy_tail hε hη hℓ
  have hper : ∀ x y : SignVec n,
      1 - barrierDeltaAcc η <
        ((cPrivAsymJointChannel n ε hε ℓ' hℓ' x y)
          {uv | |(uv.2 : ℝ) - (innerProdInt x y : ℝ)| ≤ ℓ}).toReal := by
    intro x y
    set Eacc : Set (((Fin n → ℤ) × ℤ) × ℤ) := {uv | |(uv.2 : ℝ) - (innerProdInt x y : ℝ)| ≤ ℓ}
    have hsum1 : ((cPrivAsymJointChannel n ε hε ℓ' hℓ' x y) Eacc).toReal +
        ((cPrivAsymJointChannel n ε hε ℓ' hℓ' x y) Eaccᶜ).toReal = 1 := by
      rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
          measure_add_measure_compl MeasurableSet.of_discrete, measure_univ, ENNReal.toReal_one]
    have hcompl_eq : (cPrivAsymJointChannel n ε hε ℓ' hℓ' x y) Eaccᶜ =
        (DPTheory.discLapPMF (1 / ℓ') (by positivity)).toMeasure {e : ℤ | ((⌊ℓ⌋₊ : ℕ) : ℤ) < |e|} := by
      unfold cPrivAsymJointChannel cPrivAsymNoiseMeasure
      rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
      have hpre : (fun p : (Fin n → ℤ) × ℤ =>
          (((fun j => signInt (y j) + p.1 j), innerProdInt x y + p.2), innerProdInt x y + p.2)) ⁻¹'
          Eaccᶜ = Set.univ ×ˢ {e : ℤ | ((⌊ℓ⌋₊ : ℕ) : ℤ) < |e|} := by
        ext ⟨ξ, e⟩
        simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_prod,
          Set.mem_univ, true_and, Eacc, Int.cast_add, add_sub_cancel_left, not_le]
        constructor
        · intro hlt
          have hna : ⌊ℓ⌋₊ < e.natAbs := by
            rw [Nat.floor_lt hℓ_pos.le]
            have hcast : (e.natAbs : ℝ) = |(e : ℝ)| := by
              rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
            linarith
          have : ((⌊ℓ⌋₊ : ℕ) : ℤ) < (e.natAbs : ℤ) := by exact_mod_cast hna
          rwa [← Int.abs_eq_natAbs] at this
        · intro hgt
          have hna : ⌊ℓ⌋₊ < e.natAbs := by
            rw [Int.abs_eq_natAbs] at hgt; exact_mod_cast hgt
          have hlt := (Nat.floor_lt hℓ_pos.le).mp hna
          have hcast : (e.natAbs : ℝ) = |(e : ℝ)| := by
            rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          linarith
      rw [hpre, Measure.prod_prod, measure_univ, one_mul]
    rw [hcompl_eq] at hsum1
    linarith
  refine ⟨hper, ?_⟩
  have hmill : (999 / 1000 : ℝ) ≤ 1 - barrierDeltaAcc η := by
    linarith [barrierDeltaAcc_le_mill (η := η)]
  have hge_y : ∀ x : SignVec n,
      1 - barrierDeltaAcc η <
        cubeAvg (fun y : SignVec n =>
          ((cPrivAsymJointChannel n ε hε ℓ' hℓ' x y)
            {uv | |(uv.2 : ℝ) - (innerProdInt x y : ℝ)| ≤ ℓ}).toReal) := by
    intro x
    unfold cubeAvg
    rw [lt_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
    calc (1 - barrierDeltaAcc η) * (Fintype.card (SignVec n) : ℝ)
        = ∑ _y : SignVec n, (1 - barrierDeltaAcc η) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
      _ < ∑ y : SignVec n,
            ((cPrivAsymJointChannel n ε hε ℓ' hℓ' x y)
              {uv | |(uv.2 : ℝ) - (innerProdInt x y : ℝ)| ≤ ℓ}).toReal :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun y _ => hper x y
  have hge_xy : 1 - barrierDeltaAcc η <
      cubeAvg (fun x : SignVec n => cubeAvg (fun y : SignVec n =>
        ((cPrivAsymJointChannel n ε hε ℓ' hℓ' x y)
          {uv | |(uv.2 : ℝ) - (innerProdInt x y : ℝ)| ≤ ℓ}).toReal)) := by
    unfold cubeAvg
    rw [lt_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
    calc (1 - barrierDeltaAcc η) * (Fintype.card (SignVec n) : ℝ)
        = ∑ _x : SignVec n, (1 - barrierDeltaAcc η) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
      _ < ∑ x : SignVec n,
            (∑ y : SignVec n, ((cPrivAsymJointChannel n ε hε ℓ' hℓ' x y)
              {uv | |(uv.2 : ℝ) - (innerProdInt x y : ℝ)| ≤ ℓ}).toReal) /
            (Fintype.card (SignVec n) : ℝ) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun x _ => hge_y x
  linarith

/-! #### 4.2 Barrier Step 1: One-Sided Symmetric Chebyshev for Alice's Erasure Detector -/

lemma discLapWeight_eq_geom (α : ℝ) (k : ℤ) :
    DPTheory.discLapWeight α k =
      ((1 - Real.exp (-α)) / (1 + Real.exp (-α))) * Real.exp (-α) ^ k.natAbs := by
  unfold DPTheory.discLapWeight
  congr 1
  rw [← Real.exp_natCast_mul]
  congr 1
  have habs : (|k| : ℝ) = (k.natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [habs]; ring

lemma discLapPMF_integrable_id (α : ℝ) (hα : 0 < α) :
    Integrable (fun k : ℤ => (k : ℝ)) (DPTheory.discLapPMF α hα).toMeasure := by
  have hr0 : 0 < Real.exp (-α) := Real.exp_pos (-α)
  have hr1 : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)
  have hnorm : ‖Real.exp (-α)‖ < 1 := by rw [Real.norm_of_nonneg hr0.le]; exact hr1
  have hs1 : Summable (fun n : ℕ => (n : ℝ) * Real.exp (-α) ^ n) := by
    simpa [pow_one, Real.norm_of_nonneg hr0.le] using
      summable_norm_pow_mul_geometric_of_norm_lt_one 1 hnorm
  have hs1_shift : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * Real.exp (-α) ^ (n + 1)) :=
    (summable_nat_add_iff 1).mpr hs1
  refine ⟨Measurable.of_discrete.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, DPTheory.lintegral_pmf_toMeasure]
  let eInt : ℤ ≃ ℕ ⊕ ℕ :=
    { toFun := fun k => match k with | Int.ofNat n => Sum.inl n | Int.negSucc n => Sum.inr n
      invFun := fun s => match s with | Sum.inl n => Int.ofNat n | Sum.inr n => Int.negSucc n
      left_inv := fun k => by cases k <;> rfl
      right_inv := fun s => by cases s <;> rfl }
  have hterm : ∀ k : ℤ,
      ‖(k : ℝ)‖ₑ * DPTheory.discLapPMF α hα k =
        ENNReal.ofReal (|(k : ℝ)| * DPTheory.discLapWeight α k) := fun k => by
    rw [DPTheory.discLapPMF_apply, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_mul (abs_nonneg _)]
  simp_rw [hterm]
  have hsum : Summable (fun k : ℤ => |(k : ℝ)| * DPTheory.discLapWeight α k) := by
    rw [← eInt.symm.summable_iff]
    have hL : Summable ((fun s : ℕ ⊕ ℕ =>
        |((eInt.symm s : ℤ) : ℝ)| * DPTheory.discLapWeight α (eInt.symm s)) ∘ Sum.inl) := by
      have heq : ((fun s : ℕ ⊕ ℕ =>
          |((eInt.symm s : ℤ) : ℝ)| * DPTheory.discLapWeight α (eInt.symm s)) ∘ Sum.inl) =
          fun n : ℕ => ((1 - Real.exp (-α)) / (1 + Real.exp (-α))) *
            ((n : ℝ) * Real.exp (-α) ^ n) := by
        funext n
        change |((Int.ofNat n : ℤ) : ℝ)| * DPTheory.discLapWeight α (Int.ofNat n) = _
        rw [discLapWeight_eq_geom]
        simp only [Int.ofNat_eq_natCast, Int.cast_natCast, Int.natAbs_natCast,
          abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
        ring
      rw [heq]; exact hs1.mul_left _
    have hR : Summable ((fun s : ℕ ⊕ ℕ =>
        |((eInt.symm s : ℤ) : ℝ)| * DPTheory.discLapWeight α (eInt.symm s)) ∘ Sum.inr) := by
      have heq : ((fun s : ℕ ⊕ ℕ =>
          |((eInt.symm s : ℤ) : ℝ)| * DPTheory.discLapWeight α (eInt.symm s)) ∘ Sum.inr) =
          fun n : ℕ => ((1 - Real.exp (-α)) / (1 + Real.exp (-α))) *
            (((n + 1 : ℕ) : ℝ) * Real.exp (-α) ^ (n + 1)) := by
        funext n
        change |((Int.negSucc n : ℤ) : ℝ)| * DPTheory.discLapWeight α (Int.negSucc n) = _
        rw [discLapWeight_eq_geom, Int.cast_negSucc, abs_neg,
            abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n + 1))]
        have hna : (Int.negSucc n).natAbs = n + 1 := rfl
        rw [hna]; ring
      rw [heq]; exact hs1_shift.mul_left _
    exact Summable.sum _ hL hR
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun k => mul_nonneg (abs_nonneg _) (DPTheory.discLapWeight_nonneg hα k)) hsum]
  exact ENNReal.ofReal_lt_top

lemma discLapPMF_integrable_sq (α : ℝ) (hα : 0 < α) :
    Integrable (fun k : ℤ => (k : ℝ) ^ 2) (DPTheory.discLapPMF α hα).toMeasure := by
  have hr0 : 0 < Real.exp (-α) := Real.exp_pos (-α)
  have hr1 : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)
  have hnorm : ‖Real.exp (-α)‖ < 1 := by rw [Real.norm_of_nonneg hr0.le]; exact hr1
  have hs2 : Summable (fun n : ℕ => (n : ℝ) ^ 2 * Real.exp (-α) ^ n) := by
    simpa [Real.norm_of_nonneg hr0.le] using
      summable_norm_pow_mul_geometric_of_norm_lt_one 2 hnorm
  have hs2_shift : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-α) ^ (n + 1)) :=
    (summable_nat_add_iff 1).mpr hs2
  refine ⟨Measurable.of_discrete.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, DPTheory.lintegral_pmf_toMeasure]
  let eInt : ℤ ≃ ℕ ⊕ ℕ :=
    { toFun := fun k => match k with | Int.ofNat n => Sum.inl n | Int.negSucc n => Sum.inr n
      invFun := fun s => match s with | Sum.inl n => Int.ofNat n | Sum.inr n => Int.negSucc n
      left_inv := fun k => by cases k <;> rfl
      right_inv := fun s => by cases s <;> rfl }
  have hterm : ∀ k : ℤ,
      ‖(k : ℝ) ^ 2‖ₑ * DPTheory.discLapPMF α hα k =
        ENNReal.ofReal ((k : ℝ) ^ 2 * DPTheory.discLapWeight α k) := fun k => by
    rw [DPTheory.discLapPMF_apply, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _),
        ENNReal.ofReal_mul (sq_nonneg _)]
  simp_rw [hterm]
  have hsum : Summable (fun k : ℤ => (k : ℝ) ^ 2 * DPTheory.discLapWeight α k) := by
    rw [← eInt.symm.summable_iff]
    have hL : Summable ((fun s : ℕ ⊕ ℕ =>
        ((eInt.symm s : ℤ) : ℝ) ^ 2 * DPTheory.discLapWeight α (eInt.symm s)) ∘ Sum.inl) := by
      have heq : ((fun s : ℕ ⊕ ℕ =>
          ((eInt.symm s : ℤ) : ℝ) ^ 2 * DPTheory.discLapWeight α (eInt.symm s)) ∘ Sum.inl) =
          fun n : ℕ => ((1 - Real.exp (-α)) / (1 + Real.exp (-α))) *
            ((n : ℝ) ^ 2 * Real.exp (-α) ^ n) := by
        funext n
        change ((Int.ofNat n : ℤ) : ℝ) ^ 2 * DPTheory.discLapWeight α (Int.ofNat n) = _
        rw [discLapWeight_eq_geom]
        simp only [Int.ofNat_eq_natCast, Int.cast_natCast, Int.natAbs_natCast]
        ring
      rw [heq]; exact hs2.mul_left _
    have hR : Summable ((fun s : ℕ ⊕ ℕ =>
        ((eInt.symm s : ℤ) : ℝ) ^ 2 * DPTheory.discLapWeight α (eInt.symm s)) ∘ Sum.inr) := by
      have heq : ((fun s : ℕ ⊕ ℕ =>
          ((eInt.symm s : ℤ) : ℝ) ^ 2 * DPTheory.discLapWeight α (eInt.symm s)) ∘ Sum.inr) =
          fun n : ℕ => ((1 - Real.exp (-α)) / (1 + Real.exp (-α))) *
            (((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-α) ^ (n + 1)) := by
        funext n
        change ((Int.negSucc n : ℤ) : ℝ) ^ 2 * DPTheory.discLapWeight α (Int.negSucc n) = _
        rw [discLapWeight_eq_geom, Int.cast_negSucc, neg_sq]
        have hna : (Int.negSucc n).natAbs = n + 1 := rfl
        rw [hna]; ring
      rw [heq]; exact hs2_shift.mul_left _
    exact Summable.sum _ hL hR
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun k => mul_nonneg (sq_nonneg _) (DPTheory.discLapWeight_nonneg hα k)) hsum]
  exact ENNReal.ofReal_lt_top

/-- Integrability of `(∑ k, η k)^2` and `(∑ k, η k)` under `discLapNoiseMeasure m α`. -/
lemma discLapNoise_sum_integrable (m : ℕ) (α : ℝ) (hα : 0 < α) :
    Integrable (fun η : Fin m → ℤ => (∑ k : Fin m, (η k : ℝ))) (discLapNoiseMeasure m α hα) ∧
    Integrable (fun η : Fin m → ℤ => (∑ k : Fin m, (η k : ℝ)) ^ 2) (discLapNoiseMeasure m α hα) := by
  have hint1_coord := discLapPMF_integrable_id α hα
  have hint2_coord := discLapPMF_integrable_sq α hα
  induction m with
  | zero => simp [discLapNoiseMeasure]
  | succ m' ih =>
    have hmp := MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (m' + 1) => (DPTheory.discLapPMF α hα).toMeasure) (0 : Fin (m' + 1))
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 1) => ℤ) (0 : Fin (m' + 1))
    have hcomp_iff : ∀ f : ℤ × (Fin m' → ℤ) → ℝ,
        Integrable (f ∘ e) (discLapNoiseMeasure (m' + 1) α hα) ↔
        Integrable f (((DPTheory.discLapPMF α hα).toMeasure).prod (discLapNoiseMeasure m' α hα)) :=
      fun f => hmp.integrable_comp_emb e.measurableEmbedding
    have h1_prod : Integrable (fun p : ℤ × (Fin m' → ℤ) => (p.1 : ℝ) + ∑ k : Fin m', (p.2 k : ℝ))
        (((DPTheory.discLapPMF α hα).toMeasure).prod (discLapNoiseMeasure m' α hα)) :=
      (hint1_coord.comp_fst _).add (ih.1.comp_snd _)
    have h1 : Integrable (fun η : Fin (m' + 1) → ℤ => ∑ k : Fin (m' + 1), (η k : ℝ))
        (discLapNoiseMeasure (m' + 1) α hα) := by
      have heq : (fun η : Fin (m' + 1) → ℤ => ∑ k : Fin (m' + 1), (η k : ℝ)) =
          (fun p : ℤ × (Fin m' → ℤ) => (p.1 : ℝ) + ∑ k : Fin m', (p.2 k : ℝ)) ∘ e := by
        funext η
        simp only [Function.comp_apply, Fin.sum_univ_succ]; rfl
      rw [heq]
      exact (hcomp_iff _).mpr h1_prod
    have h2_prod : Integrable
        (fun p : ℤ × (Fin m' → ℤ) => ((p.1 : ℝ) + ∑ k : Fin m', (p.2 k : ℝ)) ^ 2)
        (((DPTheory.discLapPMF α hα).toMeasure).prod (discLapNoiseMeasure m' α hα)) := by
      have hexp : (fun p : ℤ × (Fin m' → ℤ) => ((p.1 : ℝ) + ∑ k : Fin m', (p.2 k : ℝ)) ^ 2) =
          fun p => (p.1 : ℝ) ^ 2 + 2 * ((p.1 : ℝ) * ∑ k : Fin m', (p.2 k : ℝ)) +
            (∑ k : Fin m', (p.2 k : ℝ)) ^ 2 := by
        funext p; ring
      rw [hexp]
      exact ((hint2_coord.comp_fst _).add ((hint1_coord.mul_prod ih.1).const_mul 2)).add
        (ih.2.comp_snd _)
    have h2 : Integrable (fun η : Fin (m' + 1) → ℤ => (∑ k : Fin (m' + 1), (η k : ℝ)) ^ 2)
        (discLapNoiseMeasure (m' + 1) α hα) := by
      have heq : (fun η : Fin (m' + 1) → ℤ => (∑ k : Fin (m' + 1), (η k : ℝ)) ^ 2) =
          (fun p : ℤ × (Fin m' → ℤ) => ((p.1 : ℝ) + ∑ k : Fin m', (p.2 k : ℝ)) ^ 2) ∘ e := by
        funext η
        simp only [Function.comp_apply, Fin.sum_univ_succ]; rfl
      rw [heq]
      exact (hcomp_iff _).mpr h2_prod
    exact ⟨h1, h2⟩

/-- Exact zero mean and additive variance of `m` i.i.d. `DPTheory.discLapPMF` random variables:
`E[S_m] = 0` and `E[S_m²] = m · 2 e^{-α} / (1 - e^{-α})²`. -/
theorem discLapNoise_sum_moments (m : ℕ) (α : ℝ) (hα : 0 < α) :
    (∫ η : Fin m → ℤ, (∑ k : Fin m, (η k : ℝ)) ∂(discLapNoiseMeasure m α hα) = 0) ∧
    (∫ η : Fin m → ℤ, (∑ k : Fin m, (η k : ℝ)) ^ 2 ∂(discLapNoiseMeasure m α hα) =
      (m : ℝ) * (2 * Real.exp (-α) / (1 - Real.exp (-α)) ^ 2)) := by
  have hint1_z := discLapPMF_integrable_id α hα
  have hint2_z := discLapPMF_integrable_sq α hα
  induction m with
  | zero => simp [discLapNoiseMeasure]
  | succ m' ih =>
    have hmp := MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (m' + 1) => (DPTheory.discLapPMF α hα).toMeasure) (0 : Fin (m' + 1))
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 1) => ℤ) (0 : Fin (m' + 1))
    have hint_m' := discLapNoise_sum_integrable m' α hα
    let μ1 := (DPTheory.discLapPMF α hα).toMeasure
    let μ2 := discLapNoiseMeasure m' α hα
    have hint_fst : ∀ (f : ℤ → ℝ), ∫ p : ℤ × (Fin m' → ℤ), f p.1 ∂(μ1.prod μ2) = ∫ z : ℤ, f z ∂μ1 := by
      intro f
      have h := MeasureTheory.integral_prod_mul (μ := μ1) (ν := μ2) f (fun _ : Fin m' → ℤ => (1 : ℝ))
      simp only [mul_one, integral_const, measure_univ, ENNReal.toReal_one, smul_eq_mul,
        Measure.real_def] at h
      simpa using h
    have hint_snd : ∀ (g : (Fin m' → ℤ) → ℝ),
        ∫ p : ℤ × (Fin m' → ℤ), g p.2 ∂(μ1.prod μ2) = ∫ η : Fin m' → ℤ, g η ∂μ2 := by
      intro g
      have h := MeasureTheory.integral_prod_mul (μ := μ1) (ν := μ2) (fun _ : ℤ => (1 : ℝ)) g
      simp only [one_mul, integral_const, measure_univ, ENNReal.toReal_one, smul_eq_mul,
        Measure.real_def] at h
      simpa using h
    have hmean :
        ∫ η : Fin (m' + 1) → ℤ, (∑ k : Fin (m' + 1), (η k : ℝ))
          ∂(discLapNoiseMeasure (m' + 1) α hα) = 0 := by
      have hmap :
          ∫ p : ℤ × (Fin m' → ℤ), ((p.1 : ℝ) + ∑ k : Fin m', (p.2 k : ℝ)) ∂(μ1.prod μ2) =
          ∫ η : Fin (m' + 1) → ℤ, (∑ k : Fin (m' + 1), (η k : ℝ))
            ∂(discLapNoiseMeasure (m' + 1) α hα) := by
        dsimp [μ1, μ2]; unfold discLapNoiseMeasure
        rw [← hmp.map_eq, MeasureTheory.integral_map e.measurable.aemeasurable
            Measurable.of_discrete.aestronglyMeasurable]
        refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
        simp only [Fin.sum_univ_succ]; rfl
      have hf1 : Integrable (fun p : ℤ × (Fin m' → ℤ) => (p.1 : ℝ)) (μ1.prod μ2) :=
        hint1_z.comp_fst μ2
      have hf2 : Integrable (fun p : ℤ × (Fin m' → ℤ) => ∑ k : Fin m', (p.2 k : ℝ)) (μ1.prod μ2) :=
        hint_m'.1.comp_snd μ1
      rw [← hmap, integral_add hf1 hf2,
          hint_fst (fun z : ℤ => (z : ℝ)),
          hint_snd (fun η : Fin m' → ℤ => ∑ k : Fin m', (η k : ℝ)),
          DPTheory.discLapPMF_mean hα, ih.1, add_zero]
    have hvar :
        ∫ η : Fin (m' + 1) → ℤ, (∑ k : Fin (m' + 1), (η k : ℝ)) ^ 2
          ∂(discLapNoiseMeasure (m' + 1) α hα) =
        ((m' + 1 : ℕ) : ℝ) * (2 * Real.exp (-α) / (1 - Real.exp (-α)) ^ 2) := by
      have hmap :
          ∫ p : ℤ × (Fin m' → ℤ), ((p.1 : ℝ) + ∑ k : Fin m', (p.2 k : ℝ)) ^ 2 ∂(μ1.prod μ2) =
          ∫ η : Fin (m' + 1) → ℤ, (∑ k : Fin (m' + 1), (η k : ℝ)) ^ 2
            ∂(discLapNoiseMeasure (m' + 1) α hα) := by
        dsimp [μ1, μ2]; unfold discLapNoiseMeasure
        rw [← hmp.map_eq, MeasureTheory.integral_map e.measurable.aemeasurable
            Measurable.of_discrete.aestronglyMeasurable]
        refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
        simp only [Fin.sum_univ_succ]; rfl
      rw [← hmap]
      have hexp : (fun p : ℤ × (Fin m' → ℤ) => ((p.1 : ℝ) + ∑ k : Fin m', (p.2 k : ℝ)) ^ 2) =
          fun p => (p.1 : ℝ) ^ 2 + 2 * ((p.1 : ℝ) * ∑ k : Fin m', (p.2 k : ℝ)) +
            (∑ k : Fin m', (p.2 k : ℝ)) ^ 2 := by
        funext p; ring
      have ha1 : Integrable (fun p : ℤ × (Fin m' → ℤ) => (p.1 : ℝ) ^ 2) (μ1.prod μ2) :=
        hint2_z.comp_fst μ2
      have ha2 : Integrable (fun p : ℤ × (Fin m' → ℤ) =>
          2 * ((p.1 : ℝ) * ∑ k : Fin m', (p.2 k : ℝ))) (μ1.prod μ2) :=
        (hint1_z.mul_prod hint_m'.1).const_mul 2
      have ha12 : Integrable (fun p : ℤ × (Fin m' → ℤ) =>
          (p.1 : ℝ) ^ 2 + 2 * ((p.1 : ℝ) * ∑ k : Fin m', (p.2 k : ℝ))) (μ1.prod μ2) :=
        ha1.add ha2
      have ha3 : Integrable (fun p : ℤ × (Fin m' → ℤ) =>
          (∑ k : Fin m', (p.2 k : ℝ)) ^ 2) (μ1.prod μ2) :=
        hint_m'.2.comp_snd μ1
      rw [hexp, integral_add ha12 ha3, integral_add ha1 ha2, integral_const_mul,
          hint_fst (fun z : ℤ => (z : ℝ) ^ 2),
          hint_snd (fun η : Fin m' → ℤ => (∑ k : Fin m', (η k : ℝ)) ^ 2),
          MeasureTheory.integral_prod_mul (μ := μ1) (ν := μ2)
            (f := fun z : ℤ => (z : ℝ))
            (g := fun η : Fin m' → ℤ => ∑ k : Fin m', (η k : ℝ)),
          DPTheory.discLapPMF_mean hα, DPTheory.discLapPMF_variance hα, ih.2]
      push_cast; ring
    exact ⟨hmean, hvar⟩

/-- **One-Sided Symmetric Chebyshev Bound for Discrete-Laplace Sums** (Appendix B.2, Step 1):
for any `m : ℕ`, `α > 0`, and `a > 0`,
`Pr[S_m > a] = Pr[S_m < -a] ≤ m · Var(DLap(e^{-α})) / (2 a²)`. -/
theorem discLapNoise_sum_one_sided_chebyshev (m : ℕ) {α a : ℝ} (hα : 0 < α) (ha : 0 < a) :
    ((discLapNoiseMeasure m α hα) {η | a < ∑ k : Fin m, (η k : ℝ)}).toReal =
      ((discLapNoiseMeasure m α hα) {η | ∑ k : Fin m, (η k : ℝ) < -a}).toReal ∧
    ((discLapNoiseMeasure m α hα) {η | a < ∑ k : Fin m, (η k : ℝ)}).toReal ≤
      (m : ℝ) * (2 * Real.exp (-α) / (1 - Real.exp (-α)) ^ 2) / (2 * a ^ 2) := by
  have hsymm : (discLapNoiseMeasure m α hα).map (fun η k => -η k) = discLapNoiseMeasure m α hα := by
    unfold discLapNoiseMeasure
    rw [measure_pi_map_pi (fun _ : Fin m => (DPTheory.discLapPMF α hα).toMeasure) (fun _ z => -z)]
    congr 1; funext _
    simpa [signInt_false] using discLapPMF_map_sign_mul α hα false
  set Apos : Set (Fin m → ℤ) := {η | a < ∑ k : Fin m, (η k : ℝ)}
  set Aneg : Set (Fin m → ℤ) := {η | ∑ k : Fin m, (η k : ℝ) < -a}
  have hsymm_eq : (discLapNoiseMeasure m α hα) Apos = (discLapNoiseMeasure m α hα) Aneg := by
    conv_lhs => rw [← hsymm]
    rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
    congr 1
    ext η
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Apos, Aneg, Int.cast_neg, Finset.sum_neg_distrib]
    constructor <;> intro h <;> linarith
  have hdisj : Disjoint Apos Aneg := by
    rw [Set.disjoint_left]
    intro η h1 h2
    simp only [Set.mem_ofPred_eq, Apos, Aneg] at h1 h2
    linarith
  have hunion : (discLapNoiseMeasure m α hα) (Apos ∪ Aneg) =
      (discLapNoiseMeasure m α hα) Apos + (discLapNoiseMeasure m α hα) Aneg :=
    measure_union hdisj MeasurableSet.of_discrete
  have hint2 := (discLapNoise_sum_integrable m α hα).2
  have hmarkov :
      a ^ 2 * ((discLapNoiseMeasure m α hα) (Apos ∪ Aneg)).toReal ≤
        ∫ η : Fin m → ℤ, (∑ k : Fin m, (η k : ℝ)) ^ 2 ∂(discLapNoiseMeasure m α hα) := by
    have hind_int : Integrable ((Apos ∪ Aneg).indicator (fun _ : Fin m → ℤ => a ^ 2))
        (discLapNoiseMeasure m α hα) :=
      (integrable_const (a ^ 2)).indicator MeasurableSet.of_discrete
    have hle : ∀ η : Fin m → ℤ,
        (Apos ∪ Aneg).indicator (fun _ => a ^ 2) η ≤ (∑ k : Fin m, (η k : ℝ)) ^ 2 := by
      intro η
      by_cases hη : η ∈ Apos ∪ Aneg
      · rw [Set.indicator_of_mem hη]
        rcases hη with h1 | h2
        · simp only [Set.mem_ofPred_eq, Apos] at h1
          exact (sq_lt_sq' (by linarith) h1).le
        · simp only [Set.mem_ofPred_eq, Aneg] at h2
          have hpos : a < -(∑ k : Fin m, (η k : ℝ)) := by linarith
          simpa [neg_sq] using (sq_lt_sq' (by linarith) hpos).le
      · rw [Set.indicator_of_notMem hη]; exact sq_nonneg _
    have hint_le := integral_mono hind_int hint2 hle
    rw [integral_indicator MeasurableSet.of_discrete, setIntegral_const, smul_eq_mul,
        mul_comm, Measure.real_def] at hint_le
    exact hint_le
  rw [hunion, ← hsymm_eq, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      (discLapNoise_sum_moments m α hα).2] at hmarkov
  refine ⟨congrArg ENNReal.toReal hsymm_eq, ?_⟩
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- **Step 1 of Theorem~\ref{thm:barrier} (Alice's Erasure Detector Bounds)**:
for `α = ε / 4`, `τ(m) = (8 / √η) · √m / ε`, and `m ≥ 1`:
1. False-positive under `b = 0` (`T_A = m + N_A`): `Pr[T_A < m - τ(m)] ≤ η / 4`.
2. True-positive under `b = 1` when `d_H > τ(m)` (`T_A = m - 2 d_H + N_A`):
   `Pr[T_A < m - τ(m)] ≥ 1 - η / 4`. -/
theorem barrier_alice_detector_bounds {m : ℕ} (hm : 0 < m) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    let τ : ℝ := (8 / Real.sqrt η) * Real.sqrt (m : ℝ) / ε
    ((discLapNoiseMeasure m (ε / 4) (by positivity))
      {η' | (m : ℝ) + ∑ k : Fin m, (η' k : ℝ) < (m : ℝ) - τ}).toReal ≤ η / 4 ∧
    ∀ dH : ℝ, τ < dH →
      1 - η / 4 ≤ ((discLapNoiseMeasure m (ε / 4) (by positivity))
        {η' | (m : ℝ) - 2 * dH + ∑ k : Fin m, (η' k : ℝ) < (m : ℝ) - τ}).toReal := by
  intro τ
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hτ_pos : 0 < τ := by dsimp [τ]; positivity
  have hvar_lt : 2 * Real.exp (-(ε / 4)) / (1 - Real.exp (-(ε / 4))) ^ 2 < 2 * (4 / ε) ^ 2 := by
    have h := discLapPMF_variance_lt_contLap (b := 4 / ε) (by positivity)
    rw [DPTheory.discLapPMF_variance (by positivity : (0 : ℝ) < 1 / (4 / ε))] at h
    have heq : 1 / (4 / ε) = ε / 4 := by field_simp [hε.ne']
    rw [heq] at h
    exact h
  have hcheb := discLapNoise_sum_one_sided_chebyshev m (α := ε / 4) (a := τ) (by positivity) hτ_pos
  have hbound : (m : ℝ) * (2 * Real.exp (-(ε / 4)) / (1 - Real.exp (-(ε / 4))) ^ 2) / (2 * τ ^ 2) ≤
      η / 4 := by
    have h1 : (m : ℝ) * (2 * Real.exp (-(ε / 4)) / (1 - Real.exp (-(ε / 4))) ^ 2) ≤
        (m : ℝ) * (2 * (4 / ε) ^ 2) :=
      mul_le_mul_of_nonneg_left hvar_lt.le hmR.le
    have h2 : (m : ℝ) * (2 * (4 / ε) ^ 2) / (2 * τ ^ 2) = η / 4 := by
      dsimp [τ]
      have hsq_m : (Real.sqrt (m : ℝ)) ^ 2 = (m : ℝ) := Real.sq_sqrt hmR.le
      have hsq_η : (Real.sqrt η) ^ 2 = η := Real.sq_sqrt hη.le
      have hne_m : (m : ℝ) ≠ 0 := hmR.ne'
      have hne_η : η ≠ 0 := hη.ne'
      have hne_sη : Real.sqrt η ≠ 0 := (Real.sqrt_pos.mpr hη).ne'
      have hne_sm : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hmR).ne'
      have hτ2 : τ ^ 2 = (64 / η) * (m : ℝ) / ε ^ 2 := by
        dsimp [τ]
        rw [div_pow, mul_pow, div_pow, hsq_m, hsq_η]
        norm_num
      rw [hτ2]
      field_simp [hε.ne', hne_m, hne_η]
      ring
    exact (div_le_div_of_nonneg_right h1 (by positivity)).trans_eq h2
  have hfp : ((discLapNoiseMeasure m (ε / 4) (by positivity))
      {η' | ∑ k : Fin m, (η' k : ℝ) < -τ}).toReal ≤ η / 4 := by
    rw [← hcheb.1]; exact hcheb.2.trans hbound
  constructor
  · have hset : {η' : Fin m → ℤ | (m : ℝ) + ∑ k : Fin m, (η' k : ℝ) < (m : ℝ) - τ} =
        {η' : Fin m → ℤ | ∑ k : Fin m, (η' k : ℝ) < -τ} := by
      ext η'; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
    rw [hset]; exact hfp
  · intro dH hdH
    set Egood : Set (Fin m → ℤ) := {η' | (m : ℝ) - 2 * dH + ∑ k : Fin m, (η' k : ℝ) < (m : ℝ) - τ}
    set Ebad : Set (Fin m → ℤ) := {η' | τ < ∑ k : Fin m, (η' k : ℝ)}
    have hcomp_sub : Egoodᶜ ⊆ Ebad := by
      intro η' hη'
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, Egood, Ebad] at hη' ⊢
      linarith
    have hprob_sum :
        ((discLapNoiseMeasure m (ε / 4) (by positivity)) Egood).toReal +
        ((discLapNoiseMeasure m (ε / 4) (by positivity)) Egoodᶜ).toReal = 1 := by
      rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
          measure_add_measure_compl MeasurableSet.of_discrete, measure_univ, ENNReal.toReal_one]
    have hbad_le : ((discLapNoiseMeasure m (ε / 4) (by positivity)) Egoodᶜ).toReal ≤ η / 4 := by
      calc ((discLapNoiseMeasure m (ε / 4) (by positivity)) Egoodᶜ).toReal
          ≤ ((discLapNoiseMeasure m (ε / 4) (by positivity)) Ebad).toReal :=
            ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hcomp_sub)
        _ ≤ η / 4 := hcheb.2.trans hbound
    linarith

/-! #### 4.3 Barrier Step 2: Exact Fixed-Sum Hypergeometric Mean & Variance for Bob's Predictor -/

/-- Set of sign vectors `v ∈ {-1, 1}^m` with exact total sum `∑ i, signInt (v i) = W`. -/
def fixedSumSet (m : ℕ) (W : ℤ) : Finset (SignVec m) :=
  Finset.univ.filter (fun v : SignVec m => ∑ i : Fin m, signInt (v i) = W)

/-- Uniform average over `fixedSumSet m W`.
Convention: by Lean's totalized real division (`x / 0 = 0`), this returns `0` when
`fixedSumSet m W` is empty (e.g., wrong parity or `|W| > m`); all probabilistic theorems below
explicitly guard `hne : (fixedSumSet m W).Nonempty`. -/
noncomputable def fixedSumAvg (m : ℕ) (W : ℤ) (f : SignVec m → ℝ) : ℝ :=
  (∑ v ∈ fixedSumSet m W, f v) / ((fixedSumSet m W).card : ℝ)

lemma fixedSumAvg_perm (m : ℕ) (W : ℤ) (σ : Equiv.Perm (Fin m)) (f : SignVec m → ℝ) :
    fixedSumAvg m W (fun v => f (v ∘ σ)) = fixedSumAvg m W f := by
  unfold fixedSumAvg
  congr 1
  refine Finset.sum_bij (fun v _ => v ∘ σ) ?_ ?_ ?_ ?_
  · intro v hv
    simp only [fixedSumSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    simpa [Function.comp] using (Equiv.sum_comp σ (fun i => signInt (v i))).trans hv
  · intro v₁ _ v₂ _ h
    funext i
    have hi := congrFun h (σ.symm i)
    simpa [Function.comp] using hi
  · intro w hw
    refine ⟨w ∘ σ.symm, ?_, ?_⟩
    · simp only [fixedSumSet, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      simpa [Function.comp] using (Equiv.sum_comp σ.symm (fun i => signInt (w i))).trans hw
    · funext i; simp
  · intro _ _; rfl

/-- Exact single-coordinate conditional expectation under fixed sum `W`:
`E[sign(v_i) | ∑ v = W] = W / m`. -/
theorem fixedSum_coord_mean {m : ℕ} (hm : 0 < m) (W : ℤ) (hne : (fixedSumSet m W).Nonempty)
    (i : Fin m) :
    fixedSumAvg m W (fun v => signReal (v i)) = (W : ℝ) / (m : ℝ) := by
  have hsame : ∀ j : Fin m,
      fixedSumAvg m W (fun v => signReal (v j)) = fixedSumAvg m W (fun v => signReal (v i)) := by
    intro j
    have h := fixedSumAvg_perm m W (Equiv.swap i j) (fun v => signReal (v i))
    simpa [Function.comp] using h
  have hsum : ∑ j : Fin m, fixedSumAvg m W (fun v => signReal (v j)) = (W : ℝ) := by
    unfold fixedSumAvg
    rw [← Finset.sum_div, Finset.sum_comm]
    have hpt : ∀ v ∈ fixedSumSet m W, ∑ j : Fin m, signReal (v j) = (W : ℝ) := by
      intro v hv
      simp only [fixedSumSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have hcast : ∑ j : Fin m, signReal (v j) = ((∑ j : Fin m, signInt (v j) : ℤ) : ℝ) := by
        simp_rw [← signInt_cast]; push_cast; rfl
      rw [hcast, hv]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
    have hcard_ne : ((fixedSumSet m W).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne).ne'
    field_simp [hcard_ne]
  have hconst : ∑ j : Fin m, fixedSumAvg m W (fun v => signReal (v j)) =
      (m : ℝ) * fixedSumAvg m W (fun v => signReal (v i)) := by
    rw [Finset.sum_congr rfl fun j _ => hsame j, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
  have hmne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [hconst] at hsum
  field_simp [hmne]
  linarith

/-- Exact two-coordinate conditional correlation under fixed sum `W` (`m ≥ 2`, `i ≠ j`):
`E[sign(v_i) · sign(v_j) | ∑ v = W] = (W² - m) / (m (m - 1))`. -/
theorem fixedSum_pair_prod_mean {m : ℕ} (hm : 2 ≤ m) (W : ℤ) (hne : (fixedSumSet m W).Nonempty)
    {i j : Fin m} (hij : i ≠ j) :
    fixedSumAvg m W (fun v => signReal (v i) * signReal (v j)) =
      ((W : ℝ) ^ 2 - (m : ℝ)) / ((m : ℝ) * ((m : ℝ) - 1)) := by
  -- Any ordered distinct pair (a, b) can be mapped from (i, j) by a permutation
  have hsame : ∀ a b : Fin m, a ≠ b →
      fixedSumAvg m W (fun v => signReal (v a) * signReal (v b)) =
        fixedSumAvg m W (fun v => signReal (v i) * signReal (v j)) := by
    intro a b hab
    let σ₁ : Equiv.Perm (Fin m) := Equiv.swap i a
    let j' : Fin m := σ₁ j
    have hj'_ne : j' ≠ a := by
      intro heq
      have : σ₁ j = σ₁ i := by simpa [j', σ₁] using heq
      exact hij (σ₁.injective this).symm
    let τ : Equiv.Perm (Fin m) := σ₁.trans (Equiv.swap j' b)
    have hτi : τ i = a := by
      simp only [τ, Equiv.trans_apply, σ₁, Equiv.swap_apply_left]
      exact Equiv.swap_apply_of_ne_of_ne hj'_ne.symm hab
    have hτj : τ j = b := by
      simp only [τ, Equiv.trans_apply]
      exact Equiv.swap_apply_left j' b
    have h := fixedSumAvg_perm m W τ (fun v => signReal (v i) * signReal (v j))
    simpa [Function.comp, hτi, hτj] using h
  -- Sum over all ordered pairs (a, b) ∈ Fin m × Fin m equals W²
  have htotal :
      ∑ a : Fin m, ∑ b : Fin m, fixedSumAvg m W (fun v => signReal (v a) * signReal (v b)) =
        (W : ℝ) ^ 2 := by
    unfold fixedSumAvg
    simp_rw [← Finset.sum_div]
    have hcomm :
        ∑ a : Fin m, ∑ b : Fin m, ∑ v ∈ fixedSumSet m W, signReal (v a) * signReal (v b) =
        ∑ v ∈ fixedSumSet m W, (∑ a : Fin m, signReal (v a)) ^ 2 := by
      calc ∑ a : Fin m, ∑ b : Fin m, ∑ v ∈ fixedSumSet m W, signReal (v a) * signReal (v b)
          = ∑ a : Fin m, ∑ v ∈ fixedSumSet m W, ∑ b : Fin m, signReal (v a) * signReal (v b) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ v ∈ fixedSumSet m W, ∑ a : Fin m, ∑ b : Fin m, signReal (v a) * signReal (v b) :=
            Finset.sum_comm
        _ = ∑ v ∈ fixedSumSet m W, (∑ a : Fin m, signReal (v a)) ^ 2 := by
            refine Finset.sum_congr rfl fun v _ => by rw [sq, Finset.sum_mul_sum]
    rw [hcomm]
    have hpt : ∀ v ∈ fixedSumSet m W, (∑ a : Fin m, signReal (v a)) ^ 2 = (W : ℝ) ^ 2 := by
      intro v hv
      simp only [fixedSumSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have hcast : ∑ a : Fin m, signReal (v a) = ((∑ a : Fin m, signInt (v a) : ℤ) : ℝ) := by
        simp_rw [← signInt_cast]; push_cast; rfl
      rw [hcast, hv]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
    have hcard_ne : ((fixedSumSet m W).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne).ne'
    field_simp [hcard_ne]
  -- Split total into diagonal (m terms equal to 1) + off-diagonal (m(m-1) equal terms)
  set c : ℝ := fixedSumAvg m W (fun v => signReal (v i) * signReal (v j))
  have hdiag : ∀ a : Fin m, fixedSumAvg m W (fun v => signReal (v a) * signReal (v a)) = 1 := by
    intro a
    unfold fixedSumAvg
    have h1 : ∀ v ∈ fixedSumSet m W, signReal (v a) * signReal (v a) = 1 := fun v _ => by
      rw [← sq, signReal_sq]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact div_self (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne).ne')
  have hsplit :
      ∑ a : Fin m, ∑ b : Fin m, fixedSumAvg m W (fun v => signReal (v a) * signReal (v b)) =
        (m : ℝ) + ((m : ℝ) * ((m : ℝ) - 1)) * c := by
    have hinner : ∀ a : Fin m,
        ∑ b : Fin m, fixedSumAvg m W (fun v => signReal (v a) * signReal (v b)) =
          1 + ((m : ℝ) - 1) * c := by
      intro a
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), hdiag a]
      congr 1
      have hoff : ∀ b ∈ Finset.univ.erase a,
          fixedSumAvg m W (fun v => signReal (v a) * signReal (v b)) = c :=
        fun b hb => hsame a b (Finset.ne_of_mem_erase hb).symm
      rw [Finset.sum_congr rfl hoff, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ m),
          Nat.cast_one]
    rw [Finset.sum_congr rfl fun a _ => hinner a, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hsplit] at htotal
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm1 : (m : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  field_simp [hm0, hm1]
  linarith

/-- **Exact Conditional Hypergeometric Variance Formula (Appendix B.2, line 711 of `prob17_book.tex`)**:
for any `m ≥ 2`, nonempty `fixedSumSet m W`, and any fixed subset `S ⊆ Fin m` of size `dH = S.card`,
`Var(∑_{i ∈ S} sign(v_i) | ∑ v = W) = dH · (1 - W² / m²) · (m - dH) / (m - 1)`. -/
theorem fixedSum_subset_variance_eq {m : ℕ} (hm : 2 ≤ m) (W : ℤ) (hne : (fixedSumSet m W).Nonempty)
    (S : Finset (Fin m)) :
    fixedSumAvg m W (fun v => (∑ i ∈ S, signReal (v i) - (S.card : ℝ) / (m : ℝ) * (W : ℝ)) ^ 2) =
      (S.card : ℝ) * (1 - (W : ℝ) ^ 2 / (m : ℝ) ^ 2) * (((m : ℝ) - (S.card : ℝ)) / ((m : ℝ) - 1)) := by
  set dH : ℕ := S.card
  have hm0 : 0 < m := by omega
  have hcard_ne : ((fixedSumSet m W).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne).ne'
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hlin_add : ∀ f g : SignVec m → ℝ,
      fixedSumAvg m W (fun v => f v + g v) = fixedSumAvg m W f + fixedSumAvg m W g := by
    intro f g; unfold fixedSumAvg; rw [Finset.sum_add_distrib, add_div]
  have hlin_sub : ∀ f g : SignVec m → ℝ,
      fixedSumAvg m W (fun v => f v - g v) = fixedSumAvg m W f - fixedSumAvg m W g := by
    intro f g; unfold fixedSumAvg; rw [Finset.sum_sub_distrib, sub_div]
  have hlin_mul : ∀ (a : ℝ) (f : SignVec m → ℝ),
      fixedSumAvg m W (fun v => a * f v) = a * fixedSumAvg m W f := by
    intro a f; unfold fixedSumAvg; rw [← Finset.mul_sum, mul_div_assoc]
  have hlin_const : ∀ a : ℝ, fixedSumAvg m W (fun _ => a) = a := by
    intro a; unfold fixedSumAvg; rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hcard_ne]
  have hlin_sum : ∀ (T : Finset (Fin m)) (f : Fin m → SignVec m → ℝ),
      fixedSumAvg m W (fun v => ∑ i ∈ T, f i v) = ∑ i ∈ T, fixedSumAvg m W (f i) := by
    intro T f; unfold fixedSumAvg; rw [Finset.sum_comm, Finset.sum_div]
  set μS : ℝ := (dH : ℝ) / (m : ℝ) * (W : ℝ)
  have hmeanS : fixedSumAvg m W (fun v => ∑ i ∈ S, signReal (v i)) = μS := by
    rw [hlin_sum]
    have hcoord : ∀ i ∈ S, fixedSumAvg m W (fun v => signReal (v i)) = (W : ℝ) / (m : ℝ) :=
      fun i _ => fixedSum_coord_mean hm0 W hne i
    rw [Finset.sum_congr rfl hcoord, Finset.sum_const, nsmul_eq_mul]
    dsimp [μS]; ring
  have hsqS : fixedSumAvg m W (fun v => (∑ i ∈ S, signReal (v i)) ^ 2) =
      (dH : ℝ) + ((dH : ℝ) * ((dH : ℝ) - 1)) *
        (((W : ℝ) ^ 2 - (m : ℝ)) / ((m : ℝ) * ((m : ℝ) - 1))) := by
    have hexp : (fun v : SignVec m => (∑ i ∈ S, signReal (v i)) ^ 2) =
        fun v => ∑ i ∈ S, ∑ j ∈ S, signReal (v i) * signReal (v j) := by
      funext v; rw [sq, Finset.sum_mul_sum]
    rw [hexp, hlin_sum]
    have hinner : ∀ i ∈ S,
        fixedSumAvg m W (fun v => ∑ j ∈ S, signReal (v i) * signReal (v j)) =
          1 + ((dH : ℝ) - 1) * (((W : ℝ) ^ 2 - (m : ℝ)) / ((m : ℝ) * ((m : ℝ) - 1))) := by
      intro i hi
      rw [hlin_sum, ← Finset.add_sum_erase _ _ hi]
      have hdiag : fixedSumAvg m W (fun v => signReal (v i) * signReal (v i)) = 1 := by
        have : (fun v : SignVec m => signReal (v i) * signReal (v i)) = fun _ => 1 := by
          funext v; rw [← sq, signReal_sq]
        rw [this, hlin_const]
      rw [hdiag]
      congr 1
      have hoff : ∀ j ∈ S.erase i,
          fixedSumAvg m W (fun v => signReal (v i) * signReal (v j)) =
            ((W : ℝ) ^ 2 - (m : ℝ)) / ((m : ℝ) * ((m : ℝ) - 1)) :=
        fun j hj => fixedSum_pair_prod_mean hm W hne (Finset.ne_of_mem_erase hj).symm
      rw [Finset.sum_congr rfl hoff, Finset.sum_const, Finset.card_erase_of_mem hi, nsmul_eq_mul]
      have h1le : 1 ≤ dH := Finset.card_pos.mpr ⟨i, hi⟩
      rw [Nat.cast_sub h1le, Nat.cast_one]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
    ring
  have hexp : (fun v : SignVec m => (∑ i ∈ S, signReal (v i) - μS) ^ 2) =
      fun v => (∑ i ∈ S, signReal (v i)) ^ 2 - 2 * μS * (∑ i ∈ S, signReal (v i)) + μS ^ 2 := by
    funext v; ring
  rw [hexp, hlin_add, hlin_sub, hlin_mul, hlin_const, hsqS, hmeanS]
  dsimp [μS]
  field_simp [hm_pos.ne', hm1_pos.ne']
  ring

/-- **Exact Conditional Hypergeometric Variance Bound (Appendix B.2, lines 708–712 of `prob17_book.tex`)**:
for any `m ≥ 1`, nonempty `fixedSumSet m W`, and any subset `S ⊆ Fin m` of size `dH = S.card`,
`Var(∑_{i ∈ S} sign(v_i) | ∑ v = W) ≤ dH`
(using `fixedSum_subset_variance_eq` when `m ≥ 2`, and `0` when `m = 1`). -/
theorem fixedSum_subset_variance_le {m : ℕ} (hm : 0 < m) (W : ℤ) (hne : (fixedSumSet m W).Nonempty)
    (S : Finset (Fin m)) :
    fixedSumAvg m W (fun v => (∑ i ∈ S, signReal (v i) - (S.card : ℝ) / (m : ℝ) * (W : ℝ)) ^ 2) ≤
      (S.card : ℝ) := by
  set dH : ℕ := S.card
  have hdH_le : dH ≤ m := by
    calc dH ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ S
      _ = m := Fintype.card_fin m
  by_cases hm1 : m = 1
  · -- When m = 1, every v ∈ fixedSumSet 1 W has signReal (v 0) = W, so variance is 0!
    subst hm1
    have hzero : ∀ v ∈ fixedSumSet 1 W,
        (∑ i ∈ S, signReal (v i) - (dH : ℝ) / (1 : ℝ) * (W : ℝ)) ^ 2 = 0 := by
      intro v hv
      simp only [fixedSumSet, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.sum_univ_one] at hv
      have hv0 : signReal (v 0) = (W : ℝ) := by rw [← signInt_cast, hv]
      have hsumS : ∑ i ∈ S, signReal (v i) = (dH : ℝ) * (W : ℝ) := by
        have hconst : ∀ i ∈ S, signReal (v i) = (W : ℝ) := fun i _ => by
          rw [Fin.eq_zero i, hv0]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      rw [hsumS, div_one, sub_self, zero_pow (by norm_num)]
    unfold fixedSumAvg
    simp only [Nat.cast_one]
    rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero, zero_div]
    positivity
  · have hm2 : 2 ≤ m := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      linarith
    rw [fixedSum_subset_variance_eq hm2 W hne S]
    -- Bound each factor: (1 - W²/m²) ≤ 1 and (m - dH)/(m - 1) ≤ 1 (when dH ≥ 1; if dH = 0, LHS = 0)
    by_cases hdH0 : dH = 0
    · have hS0 : S.card = 0 := hdH0
      simp [hS0]
    · have h1le_dH : (1 : ℝ) ≤ (dH : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hdH0
      have hdH_le_mR : (dH : ℝ) ≤ (m : ℝ) := by exact_mod_cast hdH_le
      have hf1_le : 1 - (W : ℝ) ^ 2 / (m : ℝ) ^ 2 ≤ 1 := by
        have : 0 ≤ (W : ℝ) ^ 2 / (m : ℝ) ^ 2 := by positivity
        linarith
      have hf1_nn : 0 ≤ 1 - (W : ℝ) ^ 2 / (m : ℝ) ^ 2 := by
        obtain ⟨v0, hv0⟩ := hne
        simp only [fixedSumSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv0
        have hWabs : |W| ≤ (m : ℤ) := by
          rw [← hv0]
          calc |∑ i : Fin m, signInt (v0 i)|
              ≤ ∑ i : Fin m, |signInt (v0 i)| := Finset.abs_sum_le_sum_abs _ _
            _ = ∑ _i : Fin m, (1 : ℤ) := Finset.sum_congr rfl fun i _ => by cases v0 i <;> decide
            _ = (m : ℤ) := by simp
        have hWR : |(W : ℝ)| ≤ (m : ℝ) := by exact_mod_cast hWabs
        have hW2 : (W : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by
          simpa [sq_abs] using sq_le_sq' (by linarith [abs_le.mp hWR]) (abs_le.mp hWR).2
        have : (W : ℝ) ^ 2 / (m : ℝ) ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hm_pos)).mpr hW2
        linarith
      have hf2_le : ((m : ℝ) - (dH : ℝ)) / ((m : ℝ) - 1) ≤ 1 := by
        rw [div_le_one hm1_pos]; linarith
      have hf2_nn : 0 ≤ ((m : ℝ) - (dH : ℝ)) / ((m : ℝ) - 1) := div_nonneg (by linarith) hm1_pos.le
      calc (dH : ℝ) * (1 - (W : ℝ) ^ 2 / (m : ℝ) ^ 2) * (((m : ℝ) - (dH : ℝ)) / ((m : ℝ) - 1))
          ≤ (dH : ℝ) * 1 * 1 := by
            have h1 : (dH : ℝ) * (1 - (W : ℝ) ^ 2 / (m : ℝ) ^ 2) ≤ (dH : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left hf1_le (Nat.cast_nonneg dH)
            exact mul_le_mul h1 hf2_le hf2_nn (by positivity)
        _ = (dH : ℝ) := by ring

/-- **Step 2 Conditional Chebyshev Bound (Appendix B.2, lines 717–723 of `prob17_book.tex`)**:
whenever `n ≥ 1`, `m ≥ 1`, `ℓ ≥ (8 √2 / 999) · η^{-3/4} · n^{1/4} / √ε`, and
`dH ≤ (8 / √η) · √n / ε`, the conditional failure probability of Bob's adaptive linear predictor
is at most `η / 4`. -/
theorem barrier_bob_chebyshev_error_le {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {ε η ℓ : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hℓ_bar : (8 * Real.sqrt 2 / 999) * η ^ (-(3 : ℝ) / 4) * ((n : ℝ) ^ ((1 : ℝ) / 4) / Real.sqrt ε) ≤ ℓ)
    (W : ℤ) (hne : (fixedSumSet m W).Nonempty) (S : Finset (Fin m))
    (hdH_le : (S.card : ℝ) ≤ (8 / Real.sqrt η) * Real.sqrt (n : ℝ) / ε) :
    (((fixedSumSet m W).filter (fun v =>
        999 * ℓ < |2 * (∑ i ∈ S, signReal (v i) - (S.card : ℝ) / (m : ℝ) * (W : ℝ))|)).card : ℝ) /
      ((fixedSumSet m W).card : ℝ) ≤ η / 4 := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hℓ_rhs_pos : 0 < (8 * Real.sqrt 2 / 999) * η ^ (-(3 : ℝ) / 4) *
      ((n : ℝ) ^ ((1 : ℝ) / 4) / Real.sqrt ε) := by
    have h1 : 0 < η ^ (-(3 : ℝ) / 4) := Real.rpow_pos_of_pos hη _
    have h2 : 0 < (n : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hnR _
    positivity
  have hℓ_pos : 0 < ℓ := lt_of_lt_of_le hℓ_rhs_pos hℓ_bar
  have h999ℓ_ge : 8 * Real.sqrt 2 * η ^ (-(3 : ℝ) / 4) *
      ((n : ℝ) ^ ((1 : ℝ) / 4) / Real.sqrt ε) ≤ 999 * ℓ := by
    have hmul := mul_le_mul_of_nonneg_left hℓ_bar (by norm_num : (0 : ℝ) ≤ 999)
    linarith [show 999 * ((8 * Real.sqrt 2 / 999) * η ^ (-(3 : ℝ) / 4) *
      ((n : ℝ) ^ ((1 : ℝ) / 4) / Real.sqrt ε)) =
      8 * Real.sqrt 2 * η ^ (-(3 : ℝ) / 4) * ((n : ℝ) ^ ((1 : ℝ) / 4) / Real.sqrt ε) by ring]
  -- Square both sides: (999 ℓ)² ≥ 128 * (η * √η)⁻¹ * (√n / ε) ≥ 16 * S.card / η
  have h999sq : 16 * (S.card : ℝ) / η ≤ (999 * ℓ) ^ 2 := by
    have hrhs_nn : 0 ≤ 8 * Real.sqrt 2 * η ^ (-(3 : ℝ) / 4) *
        ((n : ℝ) ^ ((1 : ℝ) / 4) / Real.sqrt ε) := by
      have h1 : 0 < η ^ (-(3 : ℝ) / 4) := Real.rpow_pos_of_pos hη _
      have h2 : 0 < (n : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hnR _
      positivity
    have hsq := sq_le_sq' (by linarith) h999ℓ_ge
    have hlhs_sq :
        (8 * Real.sqrt 2 * η ^ (-(3 : ℝ) / 4) * ((n : ℝ) ^ ((1 : ℝ) / 4) / Real.sqrt ε)) ^ 2 =
          (16 / η) * ((8 / Real.sqrt η) * Real.sqrt (n : ℝ) / ε) := by
      have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hsqε : (Real.sqrt ε) ^ 2 = ε := Real.sq_sqrt hε.le
      have hn_rpow : ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt (n : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hnR.le]; norm_num
      have hη_rpow : (η ^ (-(3 : ℝ) / 4)) ^ 2 = (η * Real.sqrt η)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hη.le]
        have hexp : (-(3 : ℝ) / 4) * (2 : ℕ) = -((1 : ℝ) + 1 / 2) := by push_cast; ring
        rw [hexp, Real.rpow_neg hη.le, Real.rpow_add hη, Real.rpow_one, Real.sqrt_eq_rpow]
      rw [mul_pow, mul_pow, mul_pow, div_pow, hsq2, hsqε, hn_rpow, hη_rpow]
      have hsη_ne : Real.sqrt η ≠ 0 := (Real.sqrt_pos.mpr hη).ne'
      field_simp [hη.ne', hsη_ne, hε.ne']
      ring
    have hstep : (16 / η) * (S.card : ℝ) ≤ (16 / η) * ((8 / Real.sqrt η) * Real.sqrt (n : ℝ) / ε) :=
      mul_le_mul_of_nonneg_left hdH_le (by positivity)
    rw [hlhs_sq] at hsq
    linarith [show (16 / η) * (S.card : ℝ) = 16 * (S.card : ℝ) / η by ring]
  -- Finite Markov/Chebyshev on fixedSumSet m W
  set bad := (fixedSumSet m W).filter (fun v =>
      999 * ℓ < |2 * (∑ i ∈ S, signReal (v i) - (S.card : ℝ) / (m : ℝ) * (W : ℝ))|)
  have hcard_pos : (0 : ℝ) < ((fixedSumSet m W).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  have hmarkov : (999 * ℓ) ^ 2 * ((bad.card : ℝ) / ((fixedSumSet m W).card : ℝ)) ≤
      4 * fixedSumAvg m W (fun v => (∑ i ∈ S, signReal (v i) - (S.card : ℝ) / (m : ℝ) * (W : ℝ)) ^ 2) := by
    unfold fixedSumAvg
    rw [← mul_div_assoc, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hcard_pos.le
    calc (999 * ℓ) ^ 2 * (bad.card : ℝ)
        = ∑ _v ∈ bad, (999 * ℓ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ bad, 4 * (∑ i ∈ S, signReal (v i) - (S.card : ℝ) / (m : ℝ) * (W : ℝ)) ^ 2 := by
          refine Finset.sum_le_sum fun v hv => ?_
          simp only [bad, Finset.mem_filter] at hv
          have hsq := sq_le_sq' (by linarith [abs_nonneg (2 * (∑ i ∈ S, signReal (v i) - (S.card : ℝ) / (m : ℝ) * (W : ℝ)))]) hv.2.le
          rw [sq_abs] at hsq
          linarith [show (2 * (∑ i ∈ S, signReal (v i) - (S.card : ℝ) / (m : ℝ) * (W : ℝ))) ^ 2 =
            4 * (∑ i ∈ S, signReal (v i) - (S.card : ℝ) / (m : ℝ) * (W : ℝ)) ^ 2 by ring]
      _ ≤ ∑ v ∈ fixedSumSet m W, 4 * (∑ i ∈ S, signReal (v i) - (S.card : ℝ) / (m : ℝ) * (W : ℝ)) ^ 2 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      _ = 4 * ∑ v ∈ fixedSumSet m W, (∑ i ∈ S, signReal (v i) - (S.card : ℝ) / (m : ℝ) * (W : ℝ)) ^ 2 := by
          rw [Finset.mul_sum]
  have hvar := fixedSum_subset_variance_le hm W hne S
  have h4dH : (999 * ℓ) ^ 2 * ((bad.card : ℝ) / ((fixedSumSet m W).card : ℝ)) ≤ 4 * (S.card : ℝ) :=
    hmarkov.trans (by linarith)
  have h999sq_pos : 0 < (999 * ℓ) ^ 2 := by positivity
  calc (bad.card : ℝ) / ((fixedSumSet m W).card : ℝ)
      ≤ 4 * (S.card : ℝ) / (999 * ℓ) ^ 2 := (le_div_iff₀ h999sq_pos).mpr (by linarith)
    _ ≤ η / 4 := by
        rw [div_le_div_iff₀ h999sq_pos (by norm_num : (0 : ℝ) < 4)]
        have hmul := mul_le_mul_of_nonneg_left h999sq hη.le
        have hlhs : η * (16 * (S.card : ℝ) / η) = 16 * (S.card : ℝ) := by field_simp [hη.ne']
        linarith

/-! #### 4.4 Single-Call Perturbed-Reveal Protocol Class & Universal Attackers (Def. B.1, Thm. B.2)

Scope note: This section formalizes the **exact ideal integer-scale discrete-Laplace barrier**
(Appendix B.3, lines 738–755 of `prob17_book.tex`), which requires the floor threshold
`⌊ℓ⌋₊ ≥ 4 ln(1 / min(0.001, η/4)) / ε` alongside `ℓ ≥ (8 √2 / 999) η^{-3/4} n^{1/4} / √ε`, and
proves `p + q ≥ 1 - η` universally over **every** single-call perturbed-reveal protocol
(Definition B.1, lines 624–632), including zero hidden coordinates (`m = 0`). The continuous
Laplace channel (T640) and truncated PPT MPC realization (T756) are separate claims outside this
file. -/

/-- Exact error decomposition for Bob's adaptive linear predictor `B̂(V_B) = (1 - 2 dH / m)(W + e)`:
when `|2 (∑_{i ∈ S} P_i - (dH/m) W)| ≤ 999 ℓ` and `|e| ≤ ℓ`, we have `|O_A - B̂(V_B)| ≤ 1000 ℓ`. -/
theorem barrier_bob_error_decomp {m dH : ℕ} (hm : 0 < m) (hdH : dH ≤ m)
    {W sumS e ℓ : ℝ}
    (h1 : |2 * (sumS - (dH : ℝ) / (m : ℝ) * W)| ≤ 999 * ℓ)
    (h2 : |e| ≤ ℓ) :
    |(W - 2 * sumS) - (1 - 2 * (dH : ℝ) / (m : ℝ)) * (W + e)| ≤ 1000 * ℓ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hdH_le : (dH : ℝ) ≤ (m : ℝ) := by exact_mod_cast hdH
  have hdecomp :
      (W - 2 * sumS) - (1 - 2 * (dH : ℝ) / (m : ℝ)) * (W + e) =
        -(2 * (sumS - (dH : ℝ) / (m : ℝ) * W)) - (1 - 2 * (dH : ℝ) / (m : ℝ)) * e := by
    ring
  have hcoeff : |1 - 2 * (dH : ℝ) / (m : ℝ)| ≤ 1 := by
    rw [abs_le]
    have h0 : 0 ≤ (dH : ℝ) / (m : ℝ) := by positivity
    have hle1 : (dH : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr hdH_le
    have h2 : 2 * (dH : ℝ) / (m : ℝ) = 2 * ((dH : ℝ) / (m : ℝ)) := by ring
    constructor <;> linarith
  rw [hdecomp]
  calc |-(2 * (sumS - (dH : ℝ) / (m : ℝ) * W)) - (1 - 2 * (dH : ℝ) / (m : ℝ)) * e|
      ≤ |-(2 * (sumS - (dH : ℝ) / (m : ℝ) * W))| + |(1 - 2 * (dH : ℝ) / (m : ℝ)) * e| :=
        abs_sub _ _
    _ = |2 * (sumS - (dH : ℝ) / (m : ℝ) * W)| + |1 - 2 * (dH : ℝ) / (m : ℝ)| * |e| := by
        rw [abs_neg, abs_mul (1 - 2 * (dH : ℝ) / (m : ℝ)) e]
    _ ≤ 999 * ℓ + 1 * ℓ := by
        have hprod : |1 - 2 * (dH : ℝ) / (m : ℝ)| * |e| ≤ 1 * ℓ :=
          mul_le_mul hcoeff h2 (abs_nonneg e) zero_le_one
        linarith
    _ = 1000 * ℓ := by ring

/-- Scalar cancellation lemma combining Alice's advantage lower bound and Bob's prediction lower
bound (`p ≥ β (1 - η/4) - η/4` and `q ≥ (1 - β) - η/2` imply `p + q ≥ 1 - η`). -/
theorem theorem3B_perturbed_reveal_barrier_tradeoff
    {β η p q : ℝ} (_hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hη0 : 0 < η)
    (hp : β * (1 - η / 4) - η / 4 ≤ p)
    (hq : (1 - β) - η / 4 - η / 4 ≤ q) :
    1 - η ≤ p + q := by
  have h1 : β - η / 2 ≤ p := by nlinarith
  linarith

/-- Hidden coordinates `-R := {j : Fin n | r j = false}`. -/
def hiddenSet {n : ℕ} (r : Mask n) : Finset (Fin n) :=
  Finset.univ.filter (fun j : Fin n => r j = false)

/-- Number of hidden coordinates `m := |-R| ∈ {0, ..., n}`. -/
def hiddenCount {n : ℕ} (r : Mask n) : ℕ :=
  (hiddenSet r).card

lemma hiddenCount_le {n : ℕ} (r : Mask n) : hiddenCount r ≤ n := by
  unfold hiddenCount hiddenSet
  exact (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin n)

/-- Revealed sign view `X_R` restricted structurally to `{j : Fin n // r j = true}`. -/
abbrev RevealedView {n : ℕ} (r : Mask n) := {j : Fin n // r j = true} → Bool

/-- Hidden sign view `Y_{-R}` restricted structurally to `{j : Fin n // r j = false}`. -/
abbrev HiddenView {n : ℕ} (r : Mask n) := {j : Fin n // r j = false} → Bool

/-- Restrict `x : SignVec n` to the revealed coordinates `X_R`. -/
def revealedView {n : ℕ} (r : Mask n) (x : SignVec n) : RevealedView r :=
  fun j => x j.1

/-- Restrict `y : SignVec n` to the hidden coordinates `Y_{-R}`. -/
def hiddenView {n : ℕ} (r : Mask n) (y : SignVec n) : HiddenView r :=
  fun j => y j.1

/-- Number of perturbed hidden coordinates `d_H := |{j ∈ -R : yHat_j ≠ y_j}|`. -/
def pertCount {n : ℕ} (r : Mask n) (y : SignVec n) (yHat : HiddenView r) : ℕ :=
  (Finset.univ.filter (fun j : {j : Fin n // r j = false} => yHat j ≠ y j.1)).card

lemma pertCount_le_hiddenCount {n : ℕ} (r : Mask n) (y : SignVec n) (yHat : HiddenView r) :
    pertCount r y yHat ≤ hiddenCount r := by
  unfold pertCount hiddenCount hiddenSet
  calc (Finset.univ.filter (fun j : {j : Fin n // r j = false} => yHat j ≠ y j.1)).card
      ≤ (Finset.univ : Finset {j : Fin n // r j = false}).card := Finset.card_filter_le _ _
    _ = Fintype.card {j : Fin n // r j = false} := Finset.card_univ
    _ = (Finset.univ.filter (fun j : Fin n => r j = false)).card := Fintype.card_subtype _

lemma pertCount_hiddenView_self {n : ℕ} (r : Mask n) (y : SignVec n) :
    pertCount r y (hiddenView r y) = 0 := by
  unfold pertCount hiddenView
  simp

/-- Alice's protocol output `O_A := ⟨X_{-R}, Ŷ_{-R}⟩` (Step 4 of Definition B.1). -/
def aliceOutput {n : ℕ} (r : Mask n) (x : SignVec n) (yHat : HiddenView r) : ℤ :=
  ∑ j : {j : Fin n // r j = false}, signInt (x j.1) * signInt (yHat j)

/-- Revealed inner product `⟨X_R, Y_R⟩` computable from Bob's view `(Y, R, X_R)`. -/
def revealedInnerProd {n : ℕ} (r : Mask n) (xR : RevealedView r) (y : SignVec n) : ℤ :=
  ∑ j : {j : Fin n // r j = true}, signInt (xR j) * signInt (y j.1)

/-- **Definition B.1 of `prob17_book.tex` (Single-Call Perturbed-Reveal AWEC Protocol)**:
- `maskPMF`: arbitrary distribution over masks `R ∈ {0, 1}^n` independent of `(X, Y, U, V)`
  (explicitly permitting `m = 0`, e.g., point mass on the all-revealed mask `fun _ => true`).
- `honestOut`: Bob's non-`⊥` output when `b = false` (honest branch, where Bob sends `Y_{-R}`).
- `erasureReply`: arbitrary stochastic, possibly adaptive reply `Ỹ_{-R} ∈ {-1, 1}^{|-R|}` when
  `b = true`, structurally typed to depend **only** on Bob's allowed view `(Y, z, R, X_R)`
  (enforcing invariance under hidden coordinates `X_{-R}` by type-checking). -/
structure PerturbedRevealProtocol (n : ℕ) where
  maskPMF : PMF (Mask n)
  honestOut : (y : SignVec n) → (z : ℤ) → (r : Mask n) → RevealedView r → ℤ
  erasureReply : (y : SignVec n) → (z : ℤ) → (r : Mask n) → RevealedView r → PMF (HiddenView r)

/-- Construct a `PerturbedRevealProtocol` from an explicit local-coin distribution `(ΩB, μB)`
and a coin-dependent deterministic reply `reply(Y, z, R, X_R, ωB)`. -/
noncomputable def PerturbedRevealProtocol.ofCoins {n : ℕ} {ΩB : Type*}
    (maskPMF : PMF (Mask n))
    (honestOut : (y : SignVec n) → (z : ℤ) → (r : Mask n) → RevealedView r → ℤ)
    (μB : PMF ΩB)
    (reply : (y : SignVec n) → (z : ℤ) → (r : Mask n) → RevealedView r → ΩB → HiddenView r) :
    PerturbedRevealProtocol n where
  maskPMF := maskPMF
  honestOut := honestOut
  erasureReply := fun y z r xR => μB.map (reply y z r xR)

/-- Bob's protocol output `O_B ∈ ℤ ∪ {⊥}`: `some (honestOut ...)` when `b = false`,
and `none` (`⊥`) if and only if `b = true`. -/
def bobProtocolOut {n : ℕ} (Γ : PerturbedRevealProtocol n) (b : Bool)
    (y : SignVec n) (z : ℤ) (r : Mask n) (xR : RevealedView r) : Option ℤ :=
  if b then none else some (Γ.honestOut y z r xR)

/-- Threshold `τ(m) := (8 / √η) · √m / ε` (Appendix B.2, line 668 of `prob17_book.tex`).
Note `barrierTau ε η 0 = 0`. -/
noncomputable def barrierTau (ε η : ℝ) (m : ℕ) : ℝ :=
  (8 / Real.sqrt η) * Real.sqrt (m : ℝ) / ε

@[simp] lemma barrierTau_zero (ε η : ℝ) : barrierTau ε η 0 = 0 := by
  simp [barrierTau]

lemma barrierTau_mono {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    barrierTau ε η m₁ ≤ barrierTau ε η m₂ := by
  unfold barrierTau
  refine div_le_div_of_nonneg_right ?_ hε.le
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Real.sqrt_le_sqrt (by exact_mod_cast h)

/-- Alice's linear test statistic `T_A := ⟨U_{1, -R}, Ŷ_{-R}⟩` (Step 1, line 675).
Uses a single masked sum of `m ≤ n` integer multiply-adds (linear arithmetic operation count in `n`;
bit complexity on unbounded integer noise is distinct). -/
def barrierAliceTestStat {n : ℕ} (u1 : Fin n → ℤ) (r : Mask n) (yHat : HiddenView r) : ℤ :=
  ∑ j : {j : Fin n // r j = false}, u1 j.1 * signInt (yHat j)

/-- Alice's erasure detector `Â(V_A)`: outputs `true` iff `T_A < m - τ(m)` (line 675).
When `m = 0`, `T_A = 0 = m - τ(0)`, so the strict comparison is false and `Â` outputs `false`. -/
noncomputable def barrierAliceDetector {n : ℕ} (ε η : ℝ)
    (u1 : Fin n → ℤ) (r : Mask n) (yHat : HiddenView r) : Bool := by
  classical
  exact decide ((barrierAliceTestStat u1 r yHat : ℝ) < (hiddenCount r : ℝ) - barrierTau ε η (hiddenCount r))

/-- Bob's adaptive linear predictor `B̂(V_B)` (Step 2, line 703):
explicitly returns `0` when `m = 0` (matching `O_A = 0` identically, regardless of `e`),
and `(1 - 2 d_H / m) · (z - ⟨X_R, Y_R⟩)` when `m ≥ 1`.
Uses a single masked sum and Hamming count (linear arithmetic operation count in `n`). -/
noncomputable def barrierBobPredictor {n : ℕ}
    (y : SignVec n) (z : ℤ) (r : Mask n) (xR : RevealedView r) (yHat : HiddenView r) : ℝ :=
  if hiddenCount r = 0 then 0
  else (1 - 2 * (pertCount r y yHat : ℝ) / (hiddenCount r : ℝ)) *
         ((z - revealedInnerProd r xR y : ℤ) : ℝ)

/-- Expectation of a bounded observable under the **honest (`b = false`) branch** of `Γ` on the
coupled joint channel `C_{priv,asym}(ℓ)`: independent uniform `X, Y`, independent `R ~ Γ.maskPMF`,
independent `(ξ, e) ~ cPrivAsymNoiseMeasure`, with `yHat = hiddenView r y`. -/
noncomputable def probHonest {n : ℕ} (Γ : PerturbedRevealProtocol n)
    (ε : ℝ) (hε : 0 < ε) (ℓ' : ℝ) (hℓ' : 0 < ℓ')
    (f : (x y : SignVec n) → (r : Mask n) → (Fin n → ℤ) → ℤ → HiddenView r → ℝ) : ℝ :=
  cubeAvg (fun x : SignVec n =>
    cubeAvg (fun y : SignVec n =>
      pmfAvg Γ.maskPMF (fun r : Mask n =>
        ∫ p : (Fin n → ℤ) × ℤ, f x y r p.1 p.2 (hiddenView r y)
          ∂(cPrivAsymNoiseMeasure n ε hε ℓ' hℓ'))))

/-- Expectation of a bounded observable under the **erasure (`b = true`) branch** of `Γ` on the
coupled joint channel `C_{priv,asym}(ℓ)`: independent uniform `X, Y`, independent `R ~ Γ.maskPMF`,
independent `(ξ, e) ~ cPrivAsymNoiseMeasure`, with the **same** `z = ⟨X, Y⟩ + e` delivered to
both parties and `yHat ~ Γ.erasureReply Y z R X_R`. -/
noncomputable def probErasure {n : ℕ} (Γ : PerturbedRevealProtocol n)
    (ε : ℝ) (hε : 0 < ε) (ℓ' : ℝ) (hℓ' : 0 < ℓ')
    (f : (x y : SignVec n) → (r : Mask n) → (Fin n → ℤ) → ℤ → HiddenView r → ℝ) : ℝ :=
  cubeAvg (fun x : SignVec n =>
    cubeAvg (fun y : SignVec n =>
      pmfAvg Γ.maskPMF (fun r : Mask n =>
        ∫ p : (Fin n → ℤ) × ℤ,
          pmfAvg (Γ.erasureReply y (innerProdInt x y + p.2) r (revealedView r x))
            (fun yHat => f x y r p.1 p.2 yHat)
          ∂(cPrivAsymNoiseMeasure n ε hε ℓ' hℓ'))))

/-- Induced large-perturbation mass `β(Γ) := Pr[d_H > τ(m) | b = 1]` (line 670). -/
noncomputable def protocolBeta {n : ℕ} (Γ : PerturbedRevealProtocol n)
    (ε η ℓ' : ℝ) (hε : 0 < ε) (hℓ' : 0 < ℓ') : ℝ :=
  probErasure Γ ε hε ℓ' hℓ' (fun _ y r _ _ yHat =>
    by classical exact if barrierTau ε η (hiddenCount r) < (pertCount r y yHat : ℝ) then 1 else 0)

/-- Induced Alice false-positive rate `Pr[Â(V_A) = 1 | b = 0]`. -/
noncomputable def protocolAliceFalsePos {n : ℕ} (Γ : PerturbedRevealProtocol n)
    (ε η ℓ' : ℝ) (hε : 0 < ε) (hℓ' : 0 < ℓ') : ℝ :=
  probHonest Γ ε hε ℓ' hℓ' (fun _ y r ξ _ yHat =>
    boolToReal (barrierAliceDetector ε η (fun j => signInt (y j) + ξ j) r yHat))

/-- Induced Alice true-positive rate `Pr[Â(V_A) = 1 | b = 1]`. -/
noncomputable def protocolAliceTruePos {n : ℕ} (Γ : PerturbedRevealProtocol n)
    (ε η ℓ' : ℝ) (hε : 0 < ε) (hℓ' : 0 < ℓ') : ℝ :=
  probErasure Γ ε hε ℓ' hℓ' (fun _ y r ξ _ yHat =>
    boolToReal (barrierAliceDetector ε η (fun j => signInt (y j) + ξ j) r yHat))

/-- Induced Alice erasure-distinguishing advantage
`p(Γ) := Pr[Â(V_A) = 1 | b = 1] - Pr[Â(V_A) = 1 | b = 0]` (line 697). -/
noncomputable def protocolAliceAdv {n : ℕ} (Γ : PerturbedRevealProtocol n)
    (ε η ℓ' : ℝ) (hε : 0 < ε) (hℓ' : 0 < ℓ') : ℝ :=
  protocolAliceTruePos Γ ε η ℓ' hε hℓ' - protocolAliceFalsePos Γ ε η ℓ' hε hℓ'

/-- Induced Bob erasure-prediction success probability
`q(Γ) := Pr[|O_A - B̂(V_B)| ≤ 1000 ℓ | b = 1]` (lines 644, 727). -/
noncomputable def protocolBobSuccess {n : ℕ} (Γ : PerturbedRevealProtocol n)
    (ε ℓ ℓ' : ℝ) (hε : 0 < ε) (hℓ' : 0 < ℓ') : ℝ :=
  probErasure Γ ε hε ℓ' hℓ' (fun x y r _ e yHat =>
    by classical
       exact if |(aliceOutput r x yHat : ℝ) -
                  barrierBobPredictor y (innerProdInt x y + e) r (revealedView r x) yHat| ≤
                1000 * ℓ then 1 else 0)

/-! #### 4.5 Universal Proofs of Alice's and Bob's Attack Bounds (P0 Steps 3 & 4) -/

lemma probErasure_le {n : ℕ} (Γ : PerturbedRevealProtocol n)
    {ε ℓ' : ℝ} (hε : 0 < ε) (hℓ' : 0 < ℓ')
    {f g : (x y : SignVec n) → (r : Mask n) → (Fin n → ℤ) → ℤ → HiddenView r → ℝ}
    {C : ℝ} (hf : ∀ x y r ξ e yHat, |f x y r ξ e yHat| ≤ C)
    (hg : ∀ x y r ξ e yHat, |g x y r ξ e yHat| ≤ C)
    (hle : ∀ x y r ξ e yHat, f x y r ξ e yHat ≤ g x y r ξ e yHat) :
    probErasure Γ ε hε ℓ' hℓ' f ≤ probErasure Γ ε hε ℓ' hℓ' g := by
  unfold probErasure
  refine cubeAvg_le_cubeAvg fun x => cubeAvg_le_cubeAvg fun y => pmfAvg_le_pmfAvg _ fun r => ?_
  have hint_f : Integrable (fun p : (Fin n → ℤ) × ℤ =>
      pmfAvg (Γ.erasureReply y (innerProdInt x y + p.2) r (revealedView r x))
        (fun yHat => f x y r p.1 p.2 yHat))
      (cPrivAsymNoiseMeasure n ε hε ℓ' hℓ') :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs]
        calc |pmfAvg _ _| ≤ pmfAvg _ (fun yHat => |f x y r p.1 p.2 yHat|) := abs_pmfAvg_le _ _
          _ ≤ pmfAvg _ (fun _ => C) := pmfAvg_le_pmfAvg _ fun yHat => hf x y r p.1 p.2 yHat
          _ = C := pmfAvg_const _ C)
  have hint_g : Integrable (fun p : (Fin n → ℤ) × ℤ =>
      pmfAvg (Γ.erasureReply y (innerProdInt x y + p.2) r (revealedView r x))
        (fun yHat => g x y r p.1 p.2 yHat))
      (cPrivAsymNoiseMeasure n ε hε ℓ' hℓ') :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs]
        calc |pmfAvg _ _| ≤ pmfAvg _ (fun yHat => |g x y r p.1 p.2 yHat|) := abs_pmfAvg_le _ _
          _ ≤ pmfAvg _ (fun _ => C) := pmfAvg_le_pmfAvg _ fun yHat => hg x y r p.1 p.2 yHat
          _ = C := pmfAvg_const _ C)
  exact integral_mono hint_f hint_g fun p => pmfAvg_le_pmfAvg _ fun yHat => hle x y r p.1 p.2 yHat

lemma probErasure_const {n : ℕ} (Γ : PerturbedRevealProtocol n)
    {ε ℓ' : ℝ} (hε : 0 < ε) (hℓ' : 0 < ℓ') (c : ℝ) :
    probErasure Γ ε hε ℓ' hℓ' (fun _ _ _ _ _ _ => c) = c := by
  unfold probErasure
  simp_rw [pmfAvg_const]
  simp only [integral_const, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul,
    Measure.real_def, cubeAvg_const]

lemma probErasure_sub {n : ℕ} (Γ : PerturbedRevealProtocol n)
    {ε ℓ' : ℝ} (hε : 0 < ε) (hℓ' : 0 < ℓ')
    {f g : (x y : SignVec n) → (r : Mask n) → (Fin n → ℤ) → ℤ → HiddenView r → ℝ}
    {C : ℝ} (hf : ∀ x y r ξ e yHat, |f x y r ξ e yHat| ≤ C)
    (hg : ∀ x y r ξ e yHat, |g x y r ξ e yHat| ≤ C) :
    probErasure Γ ε hε ℓ' hℓ' (fun x y r ξ e yHat => f x y r ξ e yHat - g x y r ξ e yHat) =
      probErasure Γ ε hε ℓ' hℓ' f - probErasure Γ ε hε ℓ' hℓ' g := by
  unfold probErasure
  simp_rw [← cubeAvg_sub, ← pmfAvg_sub]
  refine congrArg cubeAvg (funext fun x => congrArg cubeAvg (funext fun y =>
    congrArg (pmfAvg Γ.maskPMF) (funext fun r => ?_)))
  have hint_f : Integrable (fun p : (Fin n → ℤ) × ℤ =>
      pmfAvg (Γ.erasureReply y (innerProdInt x y + p.2) r (revealedView r x))
        (fun yHat => f x y r p.1 p.2 yHat))
      (cPrivAsymNoiseMeasure n ε hε ℓ' hℓ') :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs]
        calc |pmfAvg _ _| ≤ pmfAvg _ (fun yHat => |f x y r p.1 p.2 yHat|) := abs_pmfAvg_le _ _
          _ ≤ pmfAvg _ (fun _ => C) := pmfAvg_le_pmfAvg _ fun yHat => hf x y r p.1 p.2 yHat
          _ = C := pmfAvg_const _ C)
  have hint_g : Integrable (fun p : (Fin n → ℤ) × ℤ =>
      pmfAvg (Γ.erasureReply y (innerProdInt x y + p.2) r (revealedView r x))
        (fun yHat => g x y r p.1 p.2 yHat))
      (cPrivAsymNoiseMeasure n ε hε ℓ' hℓ') :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs]
        calc |pmfAvg _ _| ≤ pmfAvg _ (fun yHat => |g x y r p.1 p.2 yHat|) := abs_pmfAvg_le _ _
          _ ≤ pmfAvg _ (fun _ => C) := pmfAvg_le_pmfAvg _ fun yHat => hg x y r p.1 p.2 yHat
          _ = C := pmfAvg_const _ C)
  simp_rw [pmfAvg_sub]
  exact integral_sub hint_f hint_g

lemma protocolBeta_mem_Icc {n : ℕ} (Γ : PerturbedRevealProtocol n)
    {ε η ℓ' : ℝ} (hε : 0 < ε) (hℓ' : 0 < ℓ') :
    0 ≤ protocolBeta Γ ε η ℓ' hε hℓ' ∧ protocolBeta Γ ε η ℓ' hε hℓ' ≤ 1 := by
  classical
  constructor
  · calc (0 : ℝ) = probErasure Γ ε hε ℓ' hℓ' (fun _ _ _ _ _ _ => 0) :=
          (probErasure_const Γ hε hℓ' 0).symm
      _ ≤ protocolBeta Γ ε η ℓ' hε hℓ' :=
          probErasure_le Γ hε hℓ' (C := 1)
            (fun _ _ _ _ _ _ => by norm_num)
            (fun _ _ _ _ _ _ => by split_ifs <;> norm_num)
            (fun _ _ _ _ _ _ => by split_ifs <;> norm_num)
  · calc protocolBeta Γ ε η ℓ' hε hℓ'
        ≤ probErasure Γ ε hε ℓ' hℓ' (fun _ _ _ _ _ _ => 1) :=
          probErasure_le Γ hε hℓ' (C := 1)
            (fun _ _ _ _ _ _ => by split_ifs <;> norm_num)
            (fun _ _ _ _ _ _ => by norm_num)
            (fun _ _ _ _ _ _ => by split_ifs <;> norm_num)
      _ = 1 := probErasure_const Γ hε hℓ' 1

/-- Extend `yHat : HiddenView r` to all of `Fin n` (arbitrary `true` outside `-R`). -/
def extendHidden {n : ℕ} (r : Mask n) (yHat : HiddenView r) (j : Fin n) : Bool :=
  if h : r j = false then yHat ⟨j, h⟩ else true

/-- Algebraic decomposition of Alice's test statistic:
`T_A = (m - 2 d_H) + ∑_{j ∈ -R} sign(yHat_j) · ξ_j`. -/
lemma barrierAliceTestStat_decomp {n : ℕ} (y : SignVec n) (ξ : Fin n → ℤ)
    (r : Mask n) (yHat : HiddenView r) :
    barrierAliceTestStat (fun j => signInt (y j) + ξ j) r yHat =
      ((hiddenCount r : ℤ) - 2 * (pertCount r y yHat : ℤ)) +
        ∑ j ∈ hiddenSet r, signInt (extendHidden r yHat j) * ξ j := by
  unfold barrierAliceTestStat
  have hsplit : ∀ j : {j : Fin n // r j = false},
      (signInt (y j.1) + ξ j.1) * signInt (yHat j) =
        signInt (y j.1) * signInt (yHat j) + signInt (yHat j) * ξ j.1 := by
    intro j; ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  · have hsign : ∀ j : {j : Fin n // r j = false},
        signInt (y j.1) * signInt (yHat j) =
          (1 : ℤ) - if yHat j ≠ y j.1 then 2 else 0 := by
      intro j; cases y j.1 <;> cases yHat j <;> decide
    simp_rw [hsign, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one]
    have hcard : (Fintype.card {j : Fin n // r j = false} : ℤ) = (hiddenCount r : ℤ) := by
      unfold hiddenCount hiddenSet
      rw [Fintype.card_subtype]
    have hpert : ∑ j : {j : Fin n // r j = false}, (if yHat j ≠ y j.1 then (2 : ℤ) else 0) =
        2 * (pertCount r y yHat : ℤ) := by
      unfold pertCount
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_comm]
    rw [hcard, hpert]
  · -- Match subtype sum with Finset sum over hiddenSet r
    have hbij : ∑ j : {j : Fin n // r j = false}, signInt (yHat j) * ξ j.1 =
        ∑ j ∈ hiddenSet r, signInt (extendHidden r yHat j) * ξ j := by
      refine Finset.sum_bij (fun (j : {j : Fin n // r j = false}) _ => j.1) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩
      · intro j₁ _ j₂ _ h; exact Subtype.ext h
      · intro j hj
        have hrf : r j = false := (Finset.mem_filter.mp hj).2
        exact ⟨⟨j, hrf⟩, Finset.mem_univ _, rfl⟩
      · intro j _
        unfold extendHidden
        simp [j.2]
    exact hbij

/-- Fiberwise exact probability of Alice's detector firing over `ξ ~ discLapNoiseMeasure n (ε/4)`
for any fixed `(y, r, yHat)`:
- `m = 0`: identically `0` (exact `m = 0` false-positive rate `0`, P1.1).
- `d_H = 0` (`b = false`): `≤ η / 4`.
- `d_H > τ(m)` (`b = true`): `≥ 1 - η / 4` (with `m > 0` forced automatically). -/
lemma barrierAliceDetector_fiber_bounds {n : ℕ} {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (y : SignVec n) (r : Mask n) (yHat : HiddenView r) :
    (hiddenCount r = 0 →
      ∫ ξ : Fin n → ℤ,
        boolToReal (barrierAliceDetector ε η (fun j => signInt (y j) + ξ j) r yHat)
        ∂(discLapNoiseMeasure n (ε / 4) (by positivity)) = 0) ∧
    (pertCount r y yHat = 0 →
      ∫ ξ : Fin n → ℤ,
        boolToReal (barrierAliceDetector ε η (fun j => signInt (y j) + ξ j) r yHat)
        ∂(discLapNoiseMeasure n (ε / 4) (by positivity)) ≤ η / 4) ∧
    (barrierTau ε η (hiddenCount r) < (pertCount r y yHat : ℝ) →
      1 - η / 4 ≤
        ∫ ξ : Fin n → ℤ,
          boolToReal (barrierAliceDetector ε η (fun j => signInt (y j) + ξ j) r yHat)
          ∂(discLapNoiseMeasure n (ε / 4) (by positivity))) := by
  classical
  set m : ℕ := hiddenCount r
  set dH : ℕ := pertCount r y yHat
  -- Reduce the integral over Fin n → ℤ to discLapNoiseMeasure m (ε/4) via sign symmetry & projection
  have hpush :
      ∫ ξ : Fin n → ℤ,
        boolToReal (barrierAliceDetector ε η (fun j => signInt (y j) + ξ j) r yHat)
        ∂(discLapNoiseMeasure n (ε / 4) (by positivity)) =
      ((discLapNoiseMeasure m (ε / 4) (by positivity))
        {η' | (m : ℝ) - 2 * (dH : ℝ) + ∑ k : Fin m, (η' k : ℝ) <
              (m : ℝ) - barrierTau ε η m}).toReal := by
    let φ : (Fin n → ℤ) → ℤ := fun ξ => ∑ j ∈ hiddenSet r, signInt (extendHidden r yHat j) * ξ j
    let g : ℤ → ℝ := fun t =>
      if ((m : ℝ) - 2 * (dH : ℝ) + (t : ℝ) < (m : ℝ) - barrierTau ε η m) then 1 else 0
    have hfun : (fun ξ : Fin n → ℤ =>
        boolToReal (barrierAliceDetector ε η (fun j => signInt (y j) + ξ j) r yHat)) =
        fun ξ => g (φ ξ) := by
      funext ξ
      unfold barrierAliceDetector boolToReal
      rw [barrierAliceTestStat_decomp y ξ r yHat]
      dsimp only [g, φ, m, dH]
      have hcast : (((hiddenCount r : ℤ) - 2 * (pertCount r y yHat : ℤ) +
          ∑ j ∈ hiddenSet r, signInt (extendHidden r yHat j) * ξ j : ℤ) : ℝ) =
          (hiddenCount r : ℝ) - 2 * (pertCount r y yHat : ℝ) +
            ((∑ j ∈ hiddenSet r, signInt (extendHidden r yHat j) * ξ j : ℤ) : ℝ) := by
        push_cast; ring
      rw [hcast]
      simp only [decide_eq_true_eq]
    rw [hfun]
    have hm1 := MeasureTheory.integral_map
      (μ := discLapNoiseMeasure n (ε / 4) (by positivity)) (φ := φ) (f := g)
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable
    have hm2 := MeasureTheory.integral_map
      (μ := discLapNoiseMeasure m (ε / 4) (by positivity))
      (φ := fun η' : Fin m → ℤ => ∑ k : Fin m, η' k) (f := g)
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable
    rw [← hm1, discLapNoise_sum_subset_dist (ε / 4) (by positivity) (hiddenSet r) (extendHidden r yHat)]
    change ∫ z : ℤ, g z ∂((discLapNoiseMeasure m (ε / 4) (by positivity)).map
        (fun η' : Fin m → ℤ => ∑ k : Fin m, η' k)) = _
    rw [hm2]
    set E : Set (Fin m → ℤ) :=
      {η' | (m : ℝ) - 2 * (dH : ℝ) + ∑ k : Fin m, (η' k : ℝ) < (m : ℝ) - barrierTau ε η m}
    have hind : (fun η' : Fin m → ℤ => g (∑ k : Fin m, η' k)) = E.indicator (fun _ => (1 : ℝ)) := by
      funext η'
      dsimp only [g, E]
      have hcast : ((∑ k : Fin m, η' k : ℤ) : ℝ) = ∑ k : Fin m, (η' k : ℝ) := by push_cast; rfl
      rw [hcast]
      by_cases h : (m : ℝ) - 2 * (dH : ℝ) + ∑ k : Fin m, (η' k : ℝ) < (m : ℝ) - barrierTau ε η m
      · rw [ite_eq_left_iff.mpr (fun hn => (hn h).elim), Set.indicator_of_mem h]
      · rw [ite_eq_right_iff.mpr (fun hp => (h hp).elim), Set.indicator_of_notMem h]
    rw [hind, integral_indicator MeasurableSet.of_discrete, setIntegral_const, smul_eq_mul,
        mul_one, Measure.real_def]
  have hm0_zero : m = 0 →
      ∫ ξ : Fin n → ℤ,
        boolToReal (barrierAliceDetector ε η (fun j => signInt (y j) + ξ j) r yHat)
        ∂(discLapNoiseMeasure n (ε / 4) (by positivity)) = 0 := by
    intro hm0
    rw [hpush]
    have hdH0 : dH = 0 := Nat.le_zero.mp (hm0 ▸ pertCount_le_hiddenCount r y yHat)
    have hempty : {η' : Fin m → ℤ |
        (m : ℝ) - 2 * (dH : ℝ) + ∑ k : Fin m, (η' k : ℝ) < (m : ℝ) - barrierTau ε η m} = ∅ := by
      ext η'
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have : IsEmpty (Fin m) := by
        rw [← Fintype.card_eq_zero_iff, Fintype.card_fin]; exact hm0
      have hsum0 : ∑ k : Fin m, (η' k : ℝ) = 0 := by simp
      have hmR : (m : ℝ) = 0 := by exact_mod_cast hm0
      have hτ0 : barrierTau ε η m = 0 := by rw [hm0, barrierTau_zero]
      rw [hsum0, hdH0, hmR, hτ0]; norm_num
    rw [hempty, measure_empty, ENNReal.toReal_zero]
  refine ⟨hm0_zero, ?_, ?_⟩
  · intro hdH0
    by_cases hm0 : m = 0
    · rw [hm0_zero hm0]; positivity
    · rw [hpush]
      have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
      have hset : {η' : Fin m → ℤ |
          (m : ℝ) - 2 * (dH : ℝ) + ∑ k : Fin m, (η' k : ℝ) < (m : ℝ) - barrierTau ε η m} =
          {η' : Fin m → ℤ | (m : ℝ) + ∑ k : Fin m, (η' k : ℝ) < (m : ℝ) - barrierTau ε η m} := by
        ext η'; simp [hdH0]
      rw [hset]
      exact (barrier_alice_detector_bounds hm_pos hε hη).1
  · intro hgt
    have hm_pos : 0 < m := by
      by_contra h
      have hm0 : m = 0 := by omega
      have hdH0 : dH = 0 := Nat.le_zero.mp (hm0 ▸ pertCount_le_hiddenCount r y yHat)
      rw [hm0, hdH0, barrierTau_zero] at hgt
      norm_num at hgt
    rw [hpush]
    exact (barrier_alice_detector_bounds hm_pos hε hη).2 (dH : ℝ) hgt

/-- **Universal Alice Advantage Bound (P0 Step 3, Appendix B.2 Eq. (17), T675–700)**:
for **every** `Γ : PerturbedRevealProtocol n`,
1. `protocolAliceFalsePos Γ ≤ η / 4`,
2. `protocolBeta Γ * (1 - η / 4) ≤ protocolAliceTruePos Γ`,
3. `protocolBeta Γ * (1 - η / 4) - η / 4 ≤ protocolAliceAdv Γ`. -/
theorem protocol_alice_adv_lower_bound {n : ℕ} (Γ : PerturbedRevealProtocol n)
    {ε η ℓ' : ℝ} (hε : 0 < ε) (hη : 0 < η) (hℓ' : 0 < ℓ') :
    protocolAliceFalsePos Γ ε η ℓ' hε hℓ' ≤ η / 4 ∧
    protocolBeta Γ ε η ℓ' hε hℓ' * (1 - η / 4) ≤ protocolAliceTruePos Γ ε η ℓ' hε hℓ' ∧
    protocolBeta Γ ε η ℓ' hε hℓ' * (1 - η / 4) - η / 4 ≤ protocolAliceAdv Γ ε η ℓ' hε hℓ' := by
  classical
  -- Part 1: False-positive rate ≤ η / 4
  have hFP : protocolAliceFalsePos Γ ε η ℓ' hε hℓ' ≤ η / 4 := by
    unfold protocolAliceFalsePos probHonest
    calc cubeAvg (fun x => cubeAvg (fun y => pmfAvg Γ.maskPMF (fun r =>
            ∫ p : (Fin n → ℤ) × ℤ,
              boolToReal (barrierAliceDetector ε η (fun j => signInt (y j) + p.1 j) r (hiddenView r y))
              ∂(cPrivAsymNoiseMeasure n ε hε ℓ' hℓ'))))
        ≤ cubeAvg (fun _ : SignVec n => cubeAvg (fun _ : SignVec n => pmfAvg Γ.maskPMF (fun _ : Mask n => η / 4))) := by
          refine cubeAvg_le_cubeAvg fun x => cubeAvg_le_cubeAvg fun y => pmfAvg_le_pmfAvg _ fun r => ?_
          have hint : Integrable (fun p : (Fin n → ℤ) × ℤ =>
              boolToReal (barrierAliceDetector ε η (fun j => signInt (y j) + p.1 j) r (hiddenView r y)))
              (cPrivAsymNoiseMeasure n ε hε ℓ' hℓ') :=
            Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
              (Filter.Eventually.of_forall fun p => by
                rw [Real.norm_eq_abs, abs_of_nonneg (boolToReal_mem_Icc _).1]
                exact (boolToReal_mem_Icc _).2)
          unfold cPrivAsymNoiseMeasure at hint ⊢
          rw [MeasureTheory.integral_prod_symm _ hint]
          have hfiber : ∀ e : ℤ,
              ∫ ξ : Fin n → ℤ,
                boolToReal (barrierAliceDetector ε η (fun j => signInt (y j) + ξ j) r (hiddenView r y))
                ∂(discLapNoiseMeasure n (ε / 4) (by positivity)) ≤ η / 4 := fun _ =>
            (barrierAliceDetector_fiber_bounds hε hη y r (hiddenView r y)).2.1 (pertCount_hiddenView_self r y)
          calc ∫ e : ℤ, ∫ ξ : Fin n → ℤ,
                  boolToReal (barrierAliceDetector ε η (fun j => signInt (y j) + ξ j) r (hiddenView r y))
                  ∂(discLapNoiseMeasure n (ε / 4) (by positivity))
                  ∂(DPTheory.discLapPMF (1 / ℓ') (by positivity)).toMeasure
              ≤ ∫ _e : ℤ, (η / 4) ∂(DPTheory.discLapPMF (1 / ℓ') (by positivity)).toMeasure :=
                integral_mono_of_nonneg
                  (Filter.Eventually.of_forall fun _ => integral_nonneg fun _ => (boolToReal_mem_Icc _).1)
                  (integrable_const _) (Filter.Eventually.of_forall hfiber)
            _ = η / 4 := by simp
      _ = η / 4 := by simp [pmfAvg_const, cubeAvg_const]
  -- Part 2: True-positive rate ≥ β * (1 - η / 4)
  have hTP : protocolBeta Γ ε η ℓ' hε hℓ' * (1 - η / 4) ≤ protocolAliceTruePos Γ ε η ℓ' hε hℓ' := by
    unfold protocolBeta protocolAliceTruePos probErasure
    have hmul_beta :
        cubeAvg (fun x => cubeAvg (fun y => pmfAvg Γ.maskPMF (fun r =>
          ∫ p : (Fin n → ℤ) × ℤ,
            pmfAvg (Γ.erasureReply y (innerProdInt x y + p.2) r (revealedView r x))
              (fun yHat => if barrierTau ε η (hiddenCount r) < (pertCount r y yHat : ℝ) then 1 else 0)
            ∂(cPrivAsymNoiseMeasure n ε hε ℓ' hℓ')))) * (1 - η / 4) =
        cubeAvg (fun x => cubeAvg (fun y => pmfAvg Γ.maskPMF (fun r =>
          ∫ p : (Fin n → ℤ) × ℤ,
            pmfAvg (Γ.erasureReply y (innerProdInt x y + p.2) r (revealedView r x))
              (fun yHat => (1 - η / 4) *
                (if barrierTau ε η (hiddenCount r) < (pertCount r y yHat : ℝ) then 1 else 0))
            ∂(cPrivAsymNoiseMeasure n ε hε ℓ' hℓ')))) := by
      rw [mul_comm, ← cubeAvg_mul_left]
      refine congrArg cubeAvg (funext fun x => ?_)
      rw [← cubeAvg_mul_left]
      refine congrArg cubeAvg (funext fun y => ?_)
      rw [← pmfAvg_mul_left]
      refine congrArg (pmfAvg Γ.maskPMF) (funext fun r => ?_)
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      dsimp only
      rw [← pmfAvg_mul_left]
    rw [hmul_beta]
    refine cubeAvg_le_cubeAvg fun x => cubeAvg_le_cubeAvg fun y => pmfAvg_le_pmfAvg _ fun r => ?_
    have hint_lhs : Integrable (fun p : (Fin n → ℤ) × ℤ =>
        pmfAvg (Γ.erasureReply y (innerProdInt x y + p.2) r (revealedView r x))
          (fun yHat => (1 - η / 4) *
            (if barrierTau ε η (hiddenCount r) < (pertCount r y yHat : ℝ) then 1 else 0)))
        (cPrivAsymNoiseMeasure n ε hε ℓ' hℓ') :=
      Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable |1 - η / 4|
        (Filter.Eventually.of_forall fun p => by
          rw [Real.norm_eq_abs]
          calc |pmfAvg _ _| ≤ pmfAvg _ (fun yHat => |(1 - η / 4) *
                  (if barrierTau ε η (hiddenCount r) < (pertCount r y yHat : ℝ) then 1 else 0)|) :=
                abs_pmfAvg_le _ _
            _ ≤ pmfAvg _ (fun _ => |1 - η / 4|) :=
                pmfAvg_le_pmfAvg _ fun yHat => by split_ifs <;> simp
            _ = |1 - η / 4| := pmfAvg_const _ _)
    have hint_rhs : Integrable (fun p : (Fin n → ℤ) × ℤ =>
        pmfAvg (Γ.erasureReply y (innerProdInt x y + p.2) r (revealedView r x))
          (fun yHat => boolToReal (barrierAliceDetector ε η (fun j => signInt (y j) + p.1 j) r yHat)))
        (cPrivAsymNoiseMeasure n ε hε ℓ' hℓ') :=
      Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun p => by
          rw [Real.norm_eq_abs]
          calc |pmfAvg _ _| ≤ pmfAvg _ (fun yHat =>
                  |boolToReal (barrierAliceDetector ε η (fun j => signInt (y j) + p.1 j) r yHat)|) :=
                abs_pmfAvg_le _ _
            _ ≤ pmfAvg _ (fun _ => 1) :=
                pmfAvg_le_pmfAvg _ fun yHat => by
                  rw [abs_of_nonneg (boolToReal_mem_Icc _).1]; exact (boolToReal_mem_Icc _).2
            _ = 1 := pmfAvg_one _)
    unfold cPrivAsymNoiseMeasure at hint_lhs hint_rhs ⊢
    rw [MeasureTheory.integral_prod_symm _ hint_lhs, MeasureTheory.integral_prod_symm _ hint_rhs]
    refine integral_mono (hint_lhs.integral_prod_right) (hint_rhs.integral_prod_right) fun e => ?_
    -- For fixed e, z = ⟨x, y⟩ + e is fixed so erasureReply does NOT depend on ξ!
    set μY := Γ.erasureReply y (innerProdInt x y + e) r (revealedView r x)
    have hpull_lhs :
        ∫ _ξ : Fin n → ℤ,
          pmfAvg μY (fun yHat => (1 - η / 4) *
            (if barrierTau ε η (hiddenCount r) < (pertCount r y yHat : ℝ) then 1 else 0))
          ∂(discLapNoiseMeasure n (ε / 4) (by positivity)) =
        pmfAvg μY (fun yHat => (1 - η / 4) *
          (if barrierTau ε η (hiddenCount r) < (pertCount r y yHat : ℝ) then 1 else 0)) := by
      simp
    have hpull_rhs :
        ∫ ξ : Fin n → ℤ,
          pmfAvg μY (fun yHat => boolToReal (barrierAliceDetector ε η (fun j => signInt (y j) + ξ j) r yHat))
          ∂(discLapNoiseMeasure n (ε / 4) (by positivity)) =
        pmfAvg μY (fun yHat =>
          ∫ ξ : Fin n → ℤ,
            boolToReal (barrierAliceDetector ε η (fun j => signInt (y j) + ξ j) r yHat)
            ∂(discLapNoiseMeasure n (ε / 4) (by positivity))) := by
      unfold pmfAvg
      rw [integral_finset_sum_real]
      · refine Finset.sum_congr rfl fun yHat _ => integral_const_mul _ _
      · intro yHat _
        exact Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable ((μY yHat).toReal)
          (Filter.Eventually.of_forall fun ξ => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
                abs_of_nonneg (boolToReal_mem_Icc _).1]
            exact mul_le_of_le_one_right ENNReal.toReal_nonneg (boolToReal_mem_Icc _).2)
    rw [hpull_lhs, hpull_rhs]
    refine pmfAvg_le_pmfAvg μY fun yHat => ?_
    split_ifs with hgt
    · rw [mul_one]
      exact (barrierAliceDetector_fiber_bounds hε hη y r yHat).2.2 hgt
    · rw [mul_zero]
      exact integral_nonneg fun _ => (boolToReal_mem_Icc _).1
  refine ⟨hFP, hTP, ?_⟩
  unfold protocolAliceAdv
  linarith

/-- Boolean equality (XNOR): `signInt (xnorBool a b) = signInt a * signInt b`. -/
def xnorBool (a b : Bool) : Bool := (a == b)

@[simp] lemma xnorBool_invol (a b : Bool) : xnorBool (xnorBool a b) b = a := by
  cases a <;> cases b <;> rfl

lemma signInt_xnorBool (a b : Bool) : signInt (xnorBool a b) = signInt a * signInt b := by
  cases a <;> cases b <;> rfl

/-- Canonical equivalence indexing the hidden coordinates `-R` by `Fin (hiddenCount r)`. -/
noncomputable def hiddenIdxEquiv {n : ℕ} (r : Mask n) :
    Fin (hiddenCount r) ≃ {j : Fin n // r j = false} :=
  ((hiddenSet r).equivFin.symm).trans
    (Equiv.subtypeEquivRight fun j => by simp [hiddenSet])

/-- Bijection `SignVec n ≃ RevealedView r × SignVec (hiddenCount r)` splitting `x` into its
revealed coordinates `xR` and the hidden product signs `v_k = X_{h_k} Y_{h_k}` (`k : Fin m`).
This proves that conditioned on `(Y, R, X_R)`, the hidden product vector `P = (X_i Y_i)_{i ∈ -R}`
is exactly uniform on `{-1, 1}^m` (T708). -/
noncomputable def signVecMaskProdEquiv {n : ℕ} (r : Mask n) (y : SignVec n) :
    SignVec n ≃ RevealedView r × SignVec (hiddenCount r) where
  toFun x := (revealedView r x, fun k => xnorBool (x (hiddenIdxEquiv r k).1) (y (hiddenIdxEquiv r k).1))
  invFun p j :=
    if h : r j = true then p.1 ⟨j, h⟩
    else xnorBool (p.2 ((hiddenIdxEquiv r).symm ⟨j, Bool.eq_false_iff.mpr h⟩)) (y j)
  left_inv x := by
    funext j
    by_cases h : r j = true
    · simp [h, revealedView]
    · simp [h, Equiv.apply_symm_apply, xnorBool_invol]
  right_inv p := by
    rcases p with ⟨xR, v⟩
    refine Prod.ext ?_ ?_
    · funext j; simp [revealedView, j.2]
    · funext k
      have hrf : r (hiddenIdxEquiv r k).1 = false := (hiddenIdxEquiv r k).2
      dsimp only
      simp only [hrf, Bool.false_eq_true, ↓reduceDIte]
      have hsub : ∀ h, (⟨(hiddenIdxEquiv r k).1, h⟩ : {j : Fin n // r j = false}) =
          hiddenIdxEquiv r k := fun _ => Subtype.ext rfl
      rw [hsub, Equiv.symm_apply_apply, xnorBool_invol]

/-- Perturbed hidden subset `S ⊆ Fin (hiddenCount r)` induced by `(r, y, yHat)`. -/
noncomputable def pertFinset {n : ℕ} (r : Mask n) (y : SignVec n) (yHat : HiddenView r) :
    Finset (Fin (hiddenCount r)) :=
  Finset.univ.filter (fun k : Fin (hiddenCount r) => yHat (hiddenIdxEquiv r k) ≠ y (hiddenIdxEquiv r k).1)

lemma pertFinset_card {n : ℕ} (r : Mask n) (y : SignVec n) (yHat : HiddenView r) :
    (pertFinset r y yHat).card = pertCount r y yHat := by
  unfold pertFinset pertCount
  refine Finset.card_bij (fun k _ => hiddenIdxEquiv r k) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact hk
  · intro k₁ _ k₂ _ h; exact (hiddenIdxEquiv r).injective h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨(hiddenIdxEquiv r).symm j, by simp [hj], (hiddenIdxEquiv r).apply_symm_apply j⟩

lemma signVecMaskProdEquiv_symm_revealed {n : ℕ} (r : Mask n) (y : SignVec n)
    (xR : RevealedView r) (v : SignVec (hiddenCount r)) :
    revealedView r ((signVecMaskProdEquiv r y).symm (xR, v)) = xR := by
  have h := congrArg Prod.fst ((signVecMaskProdEquiv r y).right_inv (xR, v))
  exact h

lemma signVecMaskProdEquiv_symm_innerProd {n : ℕ} (r : Mask n) (y : SignVec n)
    (xR : RevealedView r) (v : SignVec (hiddenCount r)) :
    innerProdInt ((signVecMaskProdEquiv r y).symm (xR, v)) y =
      revealedInnerProd r xR y + ∑ k : Fin (hiddenCount r), signInt (v k) := by
  set x := (signVecMaskProdEquiv r y).symm (xR, v)
  have hto : signVecMaskProdEquiv r y x = (xR, v) := (signVecMaskProdEquiv r y).right_inv (xR, v)
  have hrev : ∀ j : {j : Fin n // r j = true}, x j.1 = xR j := fun j =>
    congrFun (congrArg Prod.fst hto) j
  have hhid : ∀ k : Fin (hiddenCount r),
      signInt (x (hiddenIdxEquiv r k).1) * signInt (y (hiddenIdxEquiv r k).1) = signInt (v k) := by
    intro k
    have hk : xnorBool (x (hiddenIdxEquiv r k).1) (y (hiddenIdxEquiv r k).1) = v k :=
      congrFun (congrArg Prod.snd hto) k
    rw [← hk, signInt_xnorBool]
  unfold innerProdInt
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun j : Fin n => r j = true)]
  congr 1
  · unfold revealedInnerProd
    refine Finset.sum_bij (fun j hj => (⟨j, (Finset.mem_filter.mp hj).2⟩ : {j : Fin n // r j = true}))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun j _ => ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
      (fun j hj => by simp [hrev ⟨j, (Finset.mem_filter.mp hj).2⟩])
  · refine Finset.sum_bij
      (fun j hj => (hiddenIdxEquiv r).symm ⟨j, Bool.eq_false_iff.mpr (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun j₁ hj₁ j₂ hj₂ h => by
        have h' := (hiddenIdxEquiv r).symm.injective h
        exact congrArg Subtype.val h')
      (fun k _ => ⟨(hiddenIdxEquiv r k).1,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [(hiddenIdxEquiv r k).2]⟩,
        by
          have hsub : (⟨(hiddenIdxEquiv r k).1,
              Bool.eq_false_iff.mpr (by simp [(hiddenIdxEquiv r k).2])⟩ : {j : Fin n // r j = false}) =
              hiddenIdxEquiv r k := Subtype.ext rfl
          rw [hsub, Equiv.symm_apply_apply]⟩)
      (fun j hj => by
        set k := (hiddenIdxEquiv r).symm ⟨j, Bool.eq_false_iff.mpr (Finset.mem_filter.mp hj).2⟩
        have hk := hhid k
        have hj_eq : (hiddenIdxEquiv r k).1 = j := by
          dsimp [k]; rw [Equiv.apply_symm_apply]
        rw [hj_eq] at hk
        exact hk)

lemma signVecMaskProdEquiv_symm_aliceOutput {n : ℕ} (r : Mask n) (y : SignVec n)
    (xR : RevealedView r) (v : SignVec (hiddenCount r)) (yHat : HiddenView r) :
    aliceOutput r ((signVecMaskProdEquiv r y).symm (xR, v)) yHat =
      (∑ k : Fin (hiddenCount r), signInt (v k)) -
        2 * ∑ k ∈ pertFinset r y yHat, signInt (v k) := by
  set x := (signVecMaskProdEquiv r y).symm (xR, v)
  have hto : signVecMaskProdEquiv r y x = (xR, v) := (signVecMaskProdEquiv r y).right_inv (xR, v)
  have hhid : ∀ k : Fin (hiddenCount r),
      signInt (x (hiddenIdxEquiv r k).1) * signInt (y (hiddenIdxEquiv r k).1) = signInt (v k) := by
    intro k
    have hk : xnorBool (x (hiddenIdxEquiv r k).1) (y (hiddenIdxEquiv r k).1) = v k :=
      congrFun (congrArg Prod.snd hto) k
    rw [← hk, signInt_xnorBool]
  unfold aliceOutput
  rw [← Fintype.sum_equiv (hiddenIdxEquiv r)
    (fun k => signInt (x (hiddenIdxEquiv r k).1) * signInt (yHat (hiddenIdxEquiv r k)))
    (fun j => signInt (x j.1) * signInt (yHat j)) (fun _ => rfl)]
  have hterm : ∀ k : Fin (hiddenCount r),
      signInt (x (hiddenIdxEquiv r k).1) * signInt (yHat (hiddenIdxEquiv r k)) =
        signInt (v k) - if yHat (hiddenIdxEquiv r k) ≠ y (hiddenIdxEquiv r k).1 then 2 * signInt (v k) else 0 := by
    intro k
    rw [← hhid k]
    cases x (hiddenIdxEquiv r k).1 <;> cases y (hiddenIdxEquiv r k).1 <;>
      cases yHat (hiddenIdxEquiv r k) <;> decide
  simp_rw [hterm, Finset.sum_sub_distrib]
  congr 1
  unfold pertFinset
  rw [← Finset.sum_filter, Finset.mul_sum]

/-- **Universal Bob Prediction Bound (P0 Step 4, P1.1 `m = 0`, Appendix B.2 Eq. (18), T703–731)**:
for **every** `Γ : PerturbedRevealProtocol n`, conditioning on the exact fibers
`(Y, R, X_R, W, e)` (so the hidden product vector `v` is uniform on the nonempty slice
`fixedSumSet m W` and the reply law `Γ.erasureReply` is constant on every fiber; after
interchanging the finite reply sum, each fixed reply `yHat` determines a fixed changed set `S`
and perturbation count `d_H` on that fiber),
combining `barrier_bob_chebyshev_error_le`, `barrier_bob_error_decomp`, the exact `m = 0` branch,
and the **unconditional** tail `Pr[|e| > ℓ] < δ_acc ≤ η / 4` yields:
`(1 - protocolBeta Γ) - η / 4 - η / 4 ≤ protocolBobSuccess Γ`. -/
theorem protocol_bob_success_lower_bound {n : ℕ} (hn : 0 < n) (Γ : PerturbedRevealProtocol n)
    {ε η ℓ : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hℓ_acc : 4 * Real.log (1 / barrierDeltaAcc η) / ε ≤ (⌊ℓ⌋₊ : ℝ))
    (hℓ_bar : (8 * Real.sqrt 2 / 999) * η ^ (-(3 : ℝ) / 4) * ((n : ℝ) ^ ((1 : ℝ) / 4) / Real.sqrt ε) ≤ ℓ) :
    let ℓ' := barrierNoiseScale η ℓ
    let hℓ' : 0 < ℓ' := lt_of_lt_of_le (by positivity) (barrierNoiseScale_ge hε hη hℓ_acc)
    (1 - protocolBeta Γ ε η ℓ' hε hℓ') - η / 4 - η / 4 ≤ protocolBobSuccess Γ ε ℓ ℓ' hε hℓ' := by
  classical
  intro ℓ' hℓ'
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hℓ_pos : 0 < ℓ := by
    have h1 : 0 < η ^ (-(3 : ℝ) / 4) := Real.rpow_pos_of_pos hη _
    have h2 : 0 < (n : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hnR _
    have hpos : 0 < (8 * Real.sqrt 2 / 999) * η ^ (-(3 : ℝ) / 4) *
        ((n : ℝ) ^ ((1 : ℝ) / 4) / Real.sqrt ε) := by positivity
    exact lt_of_lt_of_le hpos hℓ_bar
  -- Define indicators for E1, (E1 ∧ ¬E2), and ¬E3 on (x, y, r, ξ, e, yHat)
  let indE1 : (x y : SignVec n) → (r : Mask n) → (Fin n → ℤ) → ℤ → HiddenView r → ℝ :=
    fun _ y r _ _ yHat =>
      if (pertCount r y yHat : ℝ) ≤ barrierTau ε η (hiddenCount r) then 1 else 0
  let indBadE2 : (x y : SignVec n) → (r : Mask n) → (Fin n → ℤ) → ℤ → HiddenView r → ℝ :=
    fun x y r _ _ yHat =>
      let m := hiddenCount r
      let v := (signVecMaskProdEquiv r y x).2
      let W : ℤ := ∑ k : Fin m, signInt (v k)
      let S := pertFinset r y yHat
      if (pertCount r y yHat : ℝ) ≤ barrierTau ε η m ∧
         0 < m ∧
         999 * ℓ < |2 * (∑ k ∈ S, signReal (v k) - (S.card : ℝ) / (m : ℝ) * (W : ℝ))|
      then 1 else 0
  let indBadE3 : (x y : SignVec n) → (r : Mask n) → (Fin n → ℤ) → ℤ → HiddenView r → ℝ :=
    fun _ _ _ _ e _ => if ℓ < |(e : ℝ)| then 1 else 0
  let indSucc : (x y : SignVec n) → (r : Mask n) → (Fin n → ℤ) → ℤ → HiddenView r → ℝ :=
    fun x y r _ e yHat =>
      if |(aliceOutput r x yHat : ℝ) -
            barrierBobPredictor y (innerProdInt x y + e) r (revealedView r x) yHat| ≤ 1000 * ℓ
      then 1 else 0
  -- Pointwise union bound: indE1 - indBadE2 - indBadE3 ≤ indSucc (including m = 0!)
  have hpt_union : ∀ x y r ξ e yHat,
      indE1 x y r ξ e yHat - indBadE2 x y r ξ e yHat - indBadE3 x y r ξ e yHat ≤
        indSucc x y r ξ e yHat := by
    intro x y r ξ e yHat
    have hE2_nonneg : 0 ≤ indBadE2 x y r ξ e yHat := by
      dsimp only [indBadE2]; split_ifs <;> norm_num
    have hE3_nonneg : 0 ≤ indBadE3 x y r ξ e yHat := by
      dsimp only [indBadE3]; split_ifs <;> norm_num
    have hS_nonneg : 0 ≤ indSucc x y r ξ e yHat := by
      dsimp only [indSucc]; split_ifs <;> norm_num
    by_cases hE1 : (pertCount r y yHat : ℝ) ≤ barrierTau ε η (hiddenCount r)
    · have hE1_1 : indE1 x y r ξ e yHat = 1 := by dsimp only [indE1]; simp [hE1]
      by_cases hE3 : ℓ < |(e : ℝ)|
      · have hE3_1 : indBadE3 x y r ξ e yHat = 1 := by dsimp only [indBadE3]; simp [hE3]
        linarith
      · push Not at hE3
        have hE3_0 : indBadE3 x y r ξ e yHat = 0 := by
          dsimp only [indBadE3]; simp [not_lt.mpr hE3]
        by_cases hm0 : hiddenCount r = 0
        · -- Case m = 0: O_A = 0 and B̂ = 0, so |O_A - B̂| = 0 ≤ 1000 ℓ deterministically!
          have hOA0 : aliceOutput r x yHat = 0 := by
            unfold aliceOutput
            have : IsEmpty {j : Fin n // r j = false} := by
              rw [← Fintype.card_eq_zero_iff]
              unfold hiddenCount hiddenSet at hm0
              rwa [Fintype.card_subtype]
            simp
          have hB0 : barrierBobPredictor y (innerProdInt x y + e) r (revealedView r x) yHat = 0 := by
            unfold barrierBobPredictor; simp [hm0]
          have hsucc : |(aliceOutput r x yHat : ℝ) -
              barrierBobPredictor y (innerProdInt x y + e) r (revealedView r x) yHat| ≤ 1000 * ℓ := by
            rw [hOA0, hB0]; norm_num; linarith
          have hS_1 : indSucc x y r ξ e yHat = 1 := by dsimp only [indSucc]; simp [hsucc]
          linarith
        · have hm_pos : 0 < hiddenCount r := Nat.pos_of_ne_zero hm0
          set m := hiddenCount r
          set xR := revealedView r x
          set v := (signVecMaskProdEquiv r y x).2
          set W : ℤ := ∑ k : Fin m, signInt (v k)
          set S := pertFinset r y yHat
          by_cases hE2bad : 999 * ℓ < |2 * (∑ k ∈ S, signReal (v k) - (S.card : ℝ) / (m : ℝ) * (W : ℝ))|
          · have hE2_1 : indBadE2 x y r ξ e yHat = 1 := by
              dsimp only [indBadE2]
              exact ite_eq_left_iff.mpr (fun h => (h ⟨hE1, hm_pos, hE2bad⟩).elim)
            linarith
          · push Not at hE2bad
            have hx_eq : (signVecMaskProdEquiv r y).symm (xR, v) = x :=
              (signVecMaskProdEquiv r y).left_inv x
            have hOA : (aliceOutput r x yHat : ℝ) = (W : ℝ) - 2 * ∑ k ∈ S, signReal (v k) := by
              have h := signVecMaskProdEquiv_symm_aliceOutput r y xR v yHat
              rw [hx_eq] at h
              rw [h]
              have hcast1 : ((∑ k : Fin m, signInt (v k) : ℤ) : ℝ) = (W : ℝ) := rfl
              have hcast2 : ((∑ k ∈ S, signInt (v k) : ℤ) : ℝ) = ∑ k ∈ S, signReal (v k) := by
                simp_rw [← signInt_cast]; push_cast; rfl
              rw [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, hcast1, hcast2]
            have hB : barrierBobPredictor y (innerProdInt x y + e) r xR yHat =
                (1 - 2 * (S.card : ℝ) / (m : ℝ)) * ((W : ℝ) + (e : ℝ)) := by
              unfold barrierBobPredictor
              rw [ite_eq_right_iff.mpr (fun h => (hm0 h).elim), ← pertFinset_card r y yHat]
              have hip := signVecMaskProdEquiv_symm_innerProd r y xR v
              rw [hx_eq] at hip
              have hsub : innerProdInt x y + e - revealedInnerProd r xR y = W + e := by
                rw [hip]; ring
              rw [hsub]; push_cast; rfl
            have hsucc : |(aliceOutput r x yHat : ℝ) -
                barrierBobPredictor y (innerProdInt x y + e) r xR yHat| ≤ 1000 * ℓ := by
              rw [hOA, hB]
              have hdH_le : S.card ≤ m := by
                rw [pertFinset_card]; exact pertCount_le_hiddenCount r y yHat
              exact barrier_bob_error_decomp hm_pos hdH_le hE2bad hE3
            have hS_1 : indSucc x y r ξ e yHat = 1 := by
              dsimp only [indSucc]
              exact ite_eq_left_iff.mpr (fun h => (h hsucc).elim)
            linarith
    · have hE1_0 : indE1 x y r ξ e yHat = 0 := by dsimp only [indE1]; simp [hE1]
      linarith
  -- Integrate the pointwise inequality under probErasure
  have hbound_ind : ∀ f : (x y : SignVec n) → (r : Mask n) → (Fin n → ℤ) → ℤ → HiddenView r → ℝ,
      (∀ x y r ξ e yHat, f x y r ξ e yHat = 0 ∨ f x y r ξ e yHat = 1) →
      ∀ x y r ξ e yHat, |f x y r ξ e yHat| ≤ (1 : ℝ) := by
    intro f hf x y r ξ e yHat
    rcases hf x y r ξ e yHat with h0 | h1
    · simp [h0]
    · simp [h1]
  have hbd1 : ∀ x y r ξ e yHat, |indE1 x y r ξ e yHat| ≤ 1 :=
    hbound_ind indE1 fun _ _ _ _ _ _ => by dsimp only [indE1]; split_ifs <;> simp
  have hbd2 : ∀ x y r ξ e yHat, |indBadE2 x y r ξ e yHat| ≤ 1 :=
    hbound_ind indBadE2 fun _ _ _ _ _ _ => by dsimp only [indBadE2]; split_ifs <;> simp
  have hbd3 : ∀ x y r ξ e yHat, |indBadE3 x y r ξ e yHat| ≤ 1 :=
    hbound_ind indBadE3 fun _ _ _ _ _ _ => by dsimp only [indBadE3]; split_ifs <;> simp
  have hbdS : ∀ x y r ξ e yHat, |indSucc x y r ξ e yHat| ≤ 1 :=
    hbound_ind indSucc fun _ _ _ _ _ _ => by dsimp only [indSucc]; split_ifs <;> simp
  have hbd12 : ∀ x y r ξ e yHat, |indE1 x y r ξ e yHat - indBadE2 x y r ξ e yHat| ≤ 2 := by
    intro x y r ξ e yHat
    calc |indE1 x y r ξ e yHat - indBadE2 x y r ξ e yHat|
        ≤ |indE1 x y r ξ e yHat| + |indBadE2 x y r ξ e yHat| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (hbd1 x y r ξ e yHat) (hbd2 x y r ξ e yHat)
      _ = 2 := by norm_num
  have hbd123 : ∀ x y r ξ e yHat,
      |indE1 x y r ξ e yHat - indBadE2 x y r ξ e yHat - indBadE3 x y r ξ e yHat| ≤ 3 := by
    intro x y r ξ e yHat
    calc |indE1 x y r ξ e yHat - indBadE2 x y r ξ e yHat - indBadE3 x y r ξ e yHat|
        ≤ |indE1 x y r ξ e yHat - indBadE2 x y r ξ e yHat| + |indBadE3 x y r ξ e yHat| := abs_sub _ _
      _ ≤ 2 + 1 := add_le_add (hbd12 x y r ξ e yHat) (hbd3 x y r ξ e yHat)
      _ = 3 := by norm_num
  have hmain_ineq :
      probErasure Γ ε hε ℓ' hℓ' indE1 -
      probErasure Γ ε hε ℓ' hℓ' indBadE2 -
      probErasure Γ ε hε ℓ' hℓ' indBadE3 ≤
      protocolBobSuccess Γ ε ℓ ℓ' hε hℓ' := by
    have h1 := probErasure_le Γ hε hℓ' (C := 3) hbd123
      (fun x y r ξ e yHat => (hbdS x y r ξ e yHat).trans (by norm_num)) hpt_union
    rw [probErasure_sub Γ hε hℓ' (C := 2) hbd12
          (fun x y r ξ e yHat => (hbd3 x y r ξ e yHat).trans (by norm_num)),
        probErasure_sub Γ hε hℓ' (C := 1) hbd1 hbd2] at h1
    exact h1
  -- Term 1: probErasure indE1 = 1 - protocolBeta
  have hTerm1 : probErasure Γ ε hε ℓ' hℓ' indE1 = 1 - protocolBeta Γ ε η ℓ' hε hℓ' := by
    have hrew : indE1 = fun x y r ξ e yHat =>
        1 - (if barrierTau ε η (hiddenCount r) < (pertCount r y yHat : ℝ) then (1 : ℝ) else 0) := by
      funext x y r ξ e yHat
      dsimp only [indE1]
      by_cases h : (pertCount r y yHat : ℝ) ≤ barrierTau ε η (hiddenCount r)
      · have hnot : ¬(barrierTau ε η (hiddenCount r) < (pertCount r y yHat : ℝ)) := not_lt.mpr h
        simp [h, hnot]
      · have hgt : barrierTau ε η (hiddenCount r) < (pertCount r y yHat : ℝ) := lt_of_not_ge h
        simp [h, hgt]
    rw [hrew, probErasure_sub Γ hε hℓ' (C := 1) (fun _ _ _ _ _ _ => by norm_num)
        (fun _ _ _ _ _ _ => by split_ifs <;> norm_num), probErasure_const Γ hε hℓ' 1]
    rfl
  -- Term 3: unconditional noise tail probErasure indBadE3 ≤ η / 4
  have hTerm3 : probErasure Γ ε hε ℓ' hℓ' indBadE3 ≤ η / 4 := by
    have hEq : probErasure Γ ε hε ℓ' hℓ' indBadE3 =
        ((DPTheory.discLapPMF (1 / ℓ') (by positivity)).toMeasure {e : ℤ | ℓ < |(e : ℝ)|}).toReal := by
      unfold probErasure
      dsimp only [indBadE3]
      simp_rw [pmfAvg_const]
      have hInt : ∫ p : (Fin n → ℤ) × ℤ, (if ℓ < |(p.2 : ℝ)| then (1 : ℝ) else 0)
            ∂(cPrivAsymNoiseMeasure n ε hε ℓ' hℓ') =
          ((DPTheory.discLapPMF (1 / ℓ') (by positivity)).toMeasure {e : ℤ | ℓ < |(e : ℝ)|}).toReal := by
        have hint : Integrable (fun p : (Fin n → ℤ) × ℤ => if ℓ < |(p.2 : ℝ)| then (1 : ℝ) else 0)
            (cPrivAsymNoiseMeasure n ε hε ℓ' hℓ') :=
          Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
            (Filter.Eventually.of_forall fun p => by split_ifs <;> norm_num)
        unfold cPrivAsymNoiseMeasure at hint ⊢
        rw [MeasureTheory.integral_prod_symm _ hint]
        have hinner : ∀ e : ℤ,
            ∫ _ξ : Fin n → ℤ, (if ℓ < |(e : ℝ)| then (1 : ℝ) else 0)
              ∂(discLapNoiseMeasure n (ε / 4) (by positivity)) =
            if ℓ < |(e : ℝ)| then (1 : ℝ) else 0 := fun e => by
          simp only [integral_const, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul, Measure.real_def]
        simp_rw [hinner]
        have hind : (fun e : ℤ => if ℓ < |(e : ℝ)| then (1 : ℝ) else 0) =
            Set.indicator {e : ℤ | ℓ < |(e : ℝ)|} (fun _ => (1 : ℝ)) := by
          funext e
          by_cases h : ℓ < |(e : ℝ)|
          · simp [h, Set.indicator_of_mem]
          · simp [h, Set.indicator_of_notMem]
        rw [hind, integral_indicator MeasurableSet.of_discrete, setIntegral_const, smul_eq_mul,
            mul_one, Measure.real_def]
      simp only [hInt, cubeAvg_const]
    rw [hEq]
    have hsub : {e : ℤ | ℓ < |(e : ℝ)|} ⊆ {e : ℤ | ((⌊ℓ⌋₊ : ℕ) : ℤ) < |e|} := by
      intro e he
      simp only [Set.mem_ofPred_eq] at he ⊢
      have hna : ⌊ℓ⌋₊ < e.natAbs := by
        rw [Nat.floor_lt hℓ_pos.le]
        have hcast : (e.natAbs : ℝ) = |(e : ℝ)| := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        linarith
      have : ((⌊ℓ⌋₊ : ℕ) : ℤ) < (e.natAbs : ℤ) := by exact_mod_cast hna
      rwa [← Int.abs_eq_natAbs] at this
    have hmono : ((DPTheory.discLapPMF (1 / ℓ') (by positivity)).toMeasure {e : ℤ | ℓ < |(e : ℝ)|}).toReal ≤
        ((DPTheory.discLapPMF (1 / ℓ') (by positivity)).toMeasure {e : ℤ | ((⌊ℓ⌋₊ : ℕ) : ℤ) < |e|}).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    have htail := cPrivAsym_accuracy_tail hε hη hℓ_acc
    exact hmono.trans ((le_of_lt htail).trans barrierDeltaAcc_le_quarter)
  -- Term 2: fiberwise fixed-sum Chebyshev bound probErasure indBadE2 ≤ η / 4
  have hTerm2 : probErasure Γ ε hε ℓ' hℓ' indBadE2 ≤ η / 4 := by
    unfold probErasure
    -- Swap finite cubeAvg x inside cubeAvg y, pmfAvg maskPMF, and ∫ e
    have hcollapse : ∀ x y r,
        ∫ p : (Fin n → ℤ) × ℤ,
          pmfAvg (Γ.erasureReply y (innerProdInt x y + p.2) r (revealedView r x))
            (fun yHat => indBadE2 x y r p.1 p.2 yHat)
          ∂(cPrivAsymNoiseMeasure n ε hε ℓ' hℓ') =
        ∫ e : ℤ,
          pmfAvg (Γ.erasureReply y (innerProdInt x y + e) r (revealedView r x))
            (fun yHat => indBadE2 x y r (fun _ => 0) e yHat)
          ∂(DPTheory.discLapPMF (1 / ℓ') (by positivity)).toMeasure := by
      intro x y r
      have hint : Integrable (fun p : (Fin n → ℤ) × ℤ =>
          pmfAvg (Γ.erasureReply y (innerProdInt x y + p.2) r (revealedView r x))
            (fun yHat => indBadE2 x y r p.1 p.2 yHat))
          (cPrivAsymNoiseMeasure n ε hε ℓ' hℓ') :=
        Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun p => by
            rw [Real.norm_eq_abs]
            calc |pmfAvg _ _| ≤ pmfAvg _ (fun yHat => |indBadE2 x y r p.1 p.2 yHat|) := abs_pmfAvg_le _ _
              _ ≤ pmfAvg _ (fun _ => 1) := pmfAvg_le_pmfAvg _ fun yHat => hbd2 x y r p.1 p.2 yHat
              _ = 1 := pmfAvg_one _)
      unfold cPrivAsymNoiseMeasure at hint ⊢
      rw [MeasureTheory.integral_prod_symm _ hint]
      refine integral_congr_ae (Filter.Eventually.of_forall fun e => ?_)
      simp [indBadE2]
    simp_rw [hcollapse]
    -- Swap cubeAvg x past cubeAvg y and pmfAvg Γ.maskPMF
    have hswap_xy :
        cubeAvg (fun x : SignVec n => cubeAvg (fun y : SignVec n => pmfAvg Γ.maskPMF (fun r =>
          ∫ e : ℤ, pmfAvg (Γ.erasureReply y (innerProdInt x y + e) r (revealedView r x))
            (fun yHat => indBadE2 x y r (fun _ => 0) e yHat)
            ∂(DPTheory.discLapPMF (1 / ℓ') (by positivity)).toMeasure))) =
        cubeAvg (fun y : SignVec n => pmfAvg Γ.maskPMF (fun r =>
          cubeAvg (fun x : SignVec n =>
            ∫ e : ℤ, pmfAvg (Γ.erasureReply y (innerProdInt x y + e) r (revealedView r x))
              (fun yHat => indBadE2 x y r (fun _ => 0) e yHat)
              ∂(DPTheory.discLapPMF (1 / ℓ') (by positivity)).toMeasure))) := by
      unfold cubeAvg pmfAvg
      simp_rw [Finset.sum_div]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp_rw [← Finset.sum_div]
      congr 1
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.mul_sum, mul_div_assoc]
    rw [hswap_xy]
    calc cubeAvg (fun y : SignVec n => pmfAvg Γ.maskPMF (fun r =>
            cubeAvg (fun x : SignVec n =>
              ∫ e : ℤ, pmfAvg (Γ.erasureReply y (innerProdInt x y + e) r (revealedView r x))
                (fun yHat => indBadE2 x y r (fun _ => 0) e yHat)
                ∂(DPTheory.discLapPMF (1 / ℓ') (by positivity)).toMeasure)))
        ≤ cubeAvg (fun _ : SignVec n => pmfAvg Γ.maskPMF (fun _ : Mask n => η / 4)) := by
          refine cubeAvg_le_cubeAvg fun y => pmfAvg_le_pmfAvg _ fun r => ?_
          -- Pull cubeAvg x inside ∫ e
          have hint_x : ∀ x : SignVec n, Integrable (fun e : ℤ =>
              pmfAvg (Γ.erasureReply y (innerProdInt x y + e) r (revealedView r x))
                (fun yHat => indBadE2 x y r (fun _ => 0) e yHat))
              (DPTheory.discLapPMF (1 / ℓ') (by positivity)).toMeasure := fun x =>
            Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
              (Filter.Eventually.of_forall fun e => by
                rw [Real.norm_eq_abs]
                exact (abs_pmfAvg_le _ _).trans
                  ((pmfAvg_le_pmfAvg _ fun yHat => hbd2 x y r (fun _ => 0) e yHat).trans_eq (pmfAvg_one _)))
          have hswap_e :
              cubeAvg (fun x : SignVec n =>
                ∫ e : ℤ, pmfAvg (Γ.erasureReply y (innerProdInt x y + e) r (revealedView r x))
                  (fun yHat => indBadE2 x y r (fun _ => 0) e yHat)
                  ∂(DPTheory.discLapPMF (1 / ℓ') (by positivity)).toMeasure) =
              ∫ e : ℤ,
                cubeAvg (fun x : SignVec n =>
                  pmfAvg (Γ.erasureReply y (innerProdInt x y + e) r (revealedView r x))
                    (fun yHat => indBadE2 x y r (fun _ => 0) e yHat))
                ∂(DPTheory.discLapPMF (1 / ℓ') (by positivity)).toMeasure := by
            unfold cubeAvg
            rw [integral_div, integral_finset_sum_real _ _ (fun x _ => hint_x x)]
          rw [hswap_e]
          -- Bound fiberwise for every fixed (y, r, e)
          have hper_e : ∀ e : ℤ,
              cubeAvg (fun x : SignVec n =>
                pmfAvg (Γ.erasureReply y (innerProdInt x y + e) r (revealedView r x))
                  (fun yHat => indBadE2 x y r (fun _ => 0) e yHat)) ≤ η / 4 := by
            intro e
            by_cases hm0 : hiddenCount r = 0
            · have h0 : ∀ x : SignVec n,
                  pmfAvg (Γ.erasureReply y (innerProdInt x y + e) r (revealedView r x))
                    (fun yHat => indBadE2 x y r (fun _ => 0) e yHat) = 0 := by
                intro x
                have : (fun yHat => indBadE2 x y r (fun _ => 0) e yHat) = fun _ => 0 := by
                  funext yHat; dsimp only [indBadE2]; simp [hm0]
                rw [this, pmfAvg_const]
              simp_rw [h0, cubeAvg_const]; positivity
            · have hm_pos : 0 < hiddenCount r := Nat.pos_of_ne_zero hm0
              set m := hiddenCount r
              -- Reparameterize uniform x via signVecMaskProdEquiv r y to uniform (xR, v)
              rw [← cubeAvg_congr_equiv (signVecMaskProdEquiv r y).symm, cubeAvg_prod]
              refine (cubeAvg_le_cubeAvg fun xR => ?_).trans_eq (cubeAvg_const (η / 4))
              -- Fix xR: average over uniform v : SignVec m by grouping into nonempty fixed-sum fibers W
              let sumOf : SignVec m → ℤ := fun v => ∑ k : Fin m, signInt (v k)
              let Wimg : Finset ℤ := Finset.univ.image sumOf
              unfold cubeAvg
              rw [div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
              rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Wimg) (g := sumOf)
                    (fun v _ => Finset.mem_image_of_mem sumOf (Finset.mem_univ v))]
              have hcard_sum : (Fintype.card (SignVec m) : ℝ) =
                  ∑ W ∈ Wimg, ((fixedSumSet m W).card : ℝ) := by
                have hN : Fintype.card (SignVec m) = ∑ W ∈ Wimg, (fixedSumSet m W).card := by
                  rw [← Finset.card_univ]
                  simpa [fixedSumSet, sumOf] using
                    (Finset.card_eq_sum_card_fiberwise (f := sumOf) (s := Finset.univ) (t := Wimg)
                      (fun v _ => Finset.mem_image_of_mem sumOf (Finset.mem_univ v)))
                exact_mod_cast hN
              rw [hcard_sum, Finset.mul_sum]
              refine Finset.sum_le_sum fun W hW => ?_
              have hne : (fixedSumSet m W).Nonempty := by
                obtain ⟨v0, _, hv0⟩ := Finset.mem_image.mp hW
                exact ⟨v0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0⟩⟩
              -- On the fiber fixedSumSet m W, z = revealedInnerProd r xR y + W + e is CONSTANT!
              set μY := Γ.erasureReply y (revealedInnerProd r xR y + W + e) r xR
              have hfiber_eq :
                  ∑ v ∈ Finset.univ.filter (fun v : SignVec m => sumOf v = W),
                    pmfAvg (Γ.erasureReply y (innerProdInt ((signVecMaskProdEquiv r y).symm (xR, v)) y + e)
                      r (revealedView r ((signVecMaskProdEquiv r y).symm (xR, v))))
                      (fun yHat => indBadE2 ((signVecMaskProdEquiv r y).symm (xR, v)) y r (fun _ => 0) e yHat) =
                  pmfAvg μY (fun yHat =>
                    ∑ v ∈ fixedSumSet m W,
                      if (pertCount r y yHat : ℝ) ≤ barrierTau ε η m ∧
                         0 < m ∧
                         999 * ℓ < |2 * (∑ k ∈ pertFinset r y yHat, signReal (v k) -
                                         ((pertFinset r y yHat).card : ℝ) / (m : ℝ) * (W : ℝ))|
                      then (1 : ℝ) else 0) := by
                have hrew_term : ∀ v ∈ fixedSumSet m W,
                    pmfAvg (Γ.erasureReply y (innerProdInt ((signVecMaskProdEquiv r y).symm (xR, v)) y + e)
                      r (revealedView r ((signVecMaskProdEquiv r y).symm (xR, v))))
                      (fun yHat => indBadE2 ((signVecMaskProdEquiv r y).symm (xR, v)) y r (fun _ => 0) e yHat) =
                    pmfAvg μY (fun yHat =>
                      if (pertCount r y yHat : ℝ) ≤ barrierTau ε η m ∧
                         0 < m ∧
                         999 * ℓ < |2 * (∑ k ∈ pertFinset r y yHat, signReal (v k) -
                                         ((pertFinset r y yHat).card : ℝ) / (m : ℝ) * (W : ℝ))|
                      then (1 : ℝ) else 0) := by
                  intro v hv
                  have hvW : ∑ k : Fin m, signInt (v k) = W := (Finset.mem_filter.mp hv).2
                  rw [signVecMaskProdEquiv_symm_revealed r y xR v,
                      signVecMaskProdEquiv_symm_innerProd r y xR v, hvW]
                  refine Finset.sum_congr rfl fun yHat _ => ?_
                  congr 1
                  dsimp only [indBadE2]
                  have hv_eq : (signVecMaskProdEquiv r y ((signVecMaskProdEquiv r y).symm (xR, v))).2 = v :=
                    congrArg Prod.snd ((signVecMaskProdEquiv r y).right_inv (xR, v))
                  simp only [hv_eq]
                  change (if (pertCount r y yHat : ℝ) ≤ barrierTau ε η m ∧ 0 < m ∧
                      999 * ℓ < |2 * (∑ k ∈ pertFinset r y yHat, signReal (v k) -
                        ((pertFinset r y yHat).card : ℝ) / (m : ℝ) * ((∑ k : Fin m, signInt (v k) : ℤ) : ℝ))|
                    then (1 : ℝ) else 0) = _
                  rw [hvW]
                change ∑ v ∈ fixedSumSet m W, _ = _
                rw [Finset.sum_congr rfl hrew_term]
                unfold pmfAvg
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun yHat _ => (Finset.mul_sum _ _ _).symm
              rw [hfiber_eq]
              calc pmfAvg μY (fun yHat =>
                      ∑ v ∈ fixedSumSet m W,
                        if (pertCount r y yHat : ℝ) ≤ barrierTau ε η m ∧
                           0 < m ∧
                           999 * ℓ < |2 * (∑ k ∈ pertFinset r y yHat, signReal (v k) -
                                           ((pertFinset r y yHat).card : ℝ) / (m : ℝ) * (W : ℝ))|
                        then (1 : ℝ) else 0)
                  ≤ pmfAvg μY (fun _ => η / 4 * ((fixedSumSet m W).card : ℝ)) := by
                    refine pmfAvg_le_pmfAvg μY fun yHat => ?_
                    by_cases hdH_ok : (pertCount r y yHat : ℝ) ≤ barrierTau ε η m
                    · -- Apply barrier_bob_chebyshev_error_le on the fixed subset S = pertFinset r y yHat!
                      set S := pertFinset r y yHat
                      have hS_le : (S.card : ℝ) ≤ (8 / Real.sqrt η) * Real.sqrt (n : ℝ) / ε := by
                        rw [pertFinset_card]
                        exact hdH_ok.trans (barrierTau_mono hε hη (hiddenCount_le r))
                      have hcheb := barrier_bob_chebyshev_error_le hn hm_pos hε hη hℓ_bar W hne S hS_le
                      have hcard_pos : (0 : ℝ) < ((fixedSumSet m W).card : ℝ) :=
                        Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
                      have hsum_eq :
                          (∑ v ∈ fixedSumSet m W,
                            if (pertCount r y yHat : ℝ) ≤ barrierTau ε η m ∧
                               0 < m ∧
                               999 * ℓ < |2 * (∑ k ∈ S, signReal (v k) - (S.card : ℝ) / (m : ℝ) * (W : ℝ))|
                            then (1 : ℝ) else 0) =
                          (((fixedSumSet m W).filter (fun v =>
                              999 * ℓ < |2 * (∑ k ∈ S, signReal (v k) - (S.card : ℝ) / (m : ℝ) * (W : ℝ))|)).card : ℝ) := by
                        have hiff : ∀ v ∈ fixedSumSet m W,
                            (if (pertCount r y yHat : ℝ) ≤ barrierTau ε η m ∧ 0 < m ∧
                                999 * ℓ < |2 * (∑ k ∈ S, signReal (v k) - (S.card : ℝ) / (m : ℝ) * (W : ℝ))|
                             then (1 : ℝ) else 0) =
                            (if 999 * ℓ < |2 * (∑ k ∈ S, signReal (v k) - (S.card : ℝ) / (m : ℝ) * (W : ℝ))|
                             then (1 : ℝ) else 0) := fun v _ => by simp [hdH_ok, hm_pos]
                        rw [Finset.sum_congr rfl hiff, Finset.sum_boole]
                      rw [hsum_eq]
                      exact (div_le_iff₀ hcard_pos).mp hcheb
                    · have h0 : ∑ v ∈ fixedSumSet m W,
                          (if (pertCount r y yHat : ℝ) ≤ barrierTau ε η m ∧ 0 < m ∧
                              999 * ℓ < |2 * (∑ k ∈ pertFinset r y yHat, signReal (v k) -
                                              ((pertFinset r y yHat).card : ℝ) / (m : ℝ) * (W : ℝ))|
                           then (1 : ℝ) else 0) = 0 := by
                        refine Finset.sum_eq_zero fun v _ => by simp [hdH_ok]
                      rw [h0]; positivity
                _ = η / 4 * ((fixedSumSet m W).card : ℝ) := pmfAvg_const μY _
          calc ∫ e : ℤ,
                  cubeAvg (fun x : SignVec n =>
                    pmfAvg (Γ.erasureReply y (innerProdInt x y + e) r (revealedView r x))
                      (fun yHat => indBadE2 x y r (fun _ => 0) e yHat))
                  ∂(DPTheory.discLapPMF (1 / ℓ') (by positivity)).toMeasure
              ≤ ∫ _e : ℤ, (η / 4) ∂(DPTheory.discLapPMF (1 / ℓ') (by positivity)).toMeasure :=
                integral_mono_of_nonneg
                  (Filter.Eventually.of_forall fun _ =>
                    cubeAvg_nonneg fun _ => pmfAvg_nonneg _ fun _ => by dsimp only [indBadE2]; split_ifs <;> norm_num)
                  (integrable_const _) (Filter.Eventually.of_forall hper_e)
            _ = η / 4 := by simp
      _ = η / 4 := by simp [pmfAvg_const, cubeAvg_const]
  linarith

/-! #### 4.6 Main Universal Theorem 3B (`n^{1/4}` Perturbed-Reveal Barrier) & `m = 0` Verification -/

/-- **Theorem 3B (Universal `n^{1/4}` Perturbed-Reveal Barrier, Ideal Integer-Scale Discrete-Laplace
Channel — Appendix B.3, lines 624–648 & 738–755 of `prob17_book.tex`)**:
For every `n ≥ 1`, `ε > 0`, `η ∈ (0, 1/2)`, and `ℓ` satisfying the integer-scale accuracy floor
`⌊ℓ⌋₊ ≥ 4 ln(1 / min(0.001, η/4)) / ε` and the barrier threshold
`ℓ ≥ (8 √2 / 999) η^{-3/4} n^{1/4} / √ε`, the single coupled channel `cPrivAsymJointChannel`
simultaneously satisfies:
1. Alice's marginal view `U = (U_1, z)` is `ProbPureDP` at budget `ε` for every `x`,
2. Bob's marginal view `V = z` is `ProbPureDP` at budget `ε / 2` for every `y`,
3. Alice and Bob receive the exact same `z` with probability `1`,
4. Actual channel average accuracy `> 999 / 1000` (derived from the stronger pointwise bound
   `Pr[|V - ⟨X, Y⟩| ≤ ℓ] > 1 - min(0.001, η/4) ≥ 0.999` in `cPrivAsymJointChannel_accuracy`),
5. **Universal attack over EVERY single-call perturbed-reveal protocol `Γ : PerturbedRevealProtocol n`**
   (with NO `hp`/`hq` assumptions — `β`, `p`, `q` are defined from the coupled protocol experiment
   and the linear-arithmetic-operation attackers `barrierAliceDetector` and `barrierBobPredictor`):
   - `0 ≤ β(Γ) ≤ 1`,
   - `β(Γ) · (1 - η / 4) - η / 4 ≤ p(Γ)`,
   - `(1 - β(Γ)) - η / 4 - η / 4 ≤ q(Γ)`,
   - **`1 - η ≤ p(Γ) + q(Γ)`**! -/
theorem theorem3B_perturbed_reveal_barrier_universal
    {n : ℕ} (hn : 0 < n) {ε η ℓ : ℝ} (hε : 0 < ε) (hη0 : 0 < η) (_hη_half : η < 1 / 2)
    (hℓ_acc : 4 * Real.log (1 / barrierDeltaAcc η) / ε ≤ (⌊ℓ⌋₊ : ℝ))
    (hℓ_bar : (8 * Real.sqrt 2 / 999) * η ^ (-(3 : ℝ) / 4) * ((n : ℝ) ^ ((1 : ℝ) / 4) / Real.sqrt ε) ≤ ℓ) :
    let ℓ' := barrierNoiseScale η ℓ
    let hℓ' : 0 < ℓ' := lt_of_lt_of_le (by positivity) (barrierNoiseScale_ge hε hη0 hℓ_acc)
    (∀ x : SignVec n, ProbPureDP (fun y => (cPrivAsymJointChannel n ε hε ℓ' hℓ' x y).map Prod.fst)
      HammingAdj ε) ∧
    (∀ y : SignVec n, ProbPureDP (fun x => (cPrivAsymJointChannel n ε hε ℓ' hℓ' x y).map Prod.snd)
      HammingAdj (ε / 2)) ∧
    (∀ x y : SignVec n, cPrivAsymJointChannel n ε hε ℓ' hℓ' x y {uv | uv.1.2 = uv.2} = 1) ∧
    ((999 / 1000 : ℝ) < cubeAvg (fun x : SignVec n => cubeAvg (fun y : SignVec n =>
      ((cPrivAsymJointChannel n ε hε ℓ' hℓ' x y)
        {uv | |(uv.2 : ℝ) - (innerProdInt x y : ℝ)| ≤ ℓ}).toReal))) ∧
    (∀ Γ : PerturbedRevealProtocol n,
      let β := protocolBeta Γ ε η ℓ' hε hℓ'
      let p := protocolAliceAdv Γ ε η ℓ' hε hℓ'
      let q := protocolBobSuccess Γ ε ℓ ℓ' hε hℓ'
      (0 ≤ β ∧ β ≤ 1) ∧
      β * (1 - η / 4) - η / 4 ≤ p ∧
      (1 - β) - η / 4 - η / 4 ≤ q ∧
      1 - η ≤ p + q) := by
  intro ℓ' hℓ'
  have hge := barrierNoiseScale_ge hε hη0 hℓ_acc
  refine ⟨?_, ?_, ?_, (cPrivAsymJointChannel_accuracy n hε hη0 hℓ_acc).2, ?_⟩
  · intro x
    have hfun : (fun y => (cPrivAsymJointChannel n ε hε ℓ' hℓ' x y).map Prod.fst) =
        cPrivAsymAliceView n ε hε ℓ' hℓ' x :=
      funext fun y => cPrivAsymJointChannel_alice_marginal n hε hℓ' x y
    rw [hfun]
    exact cPrivAsym_alice_probPureDP n hε hge x
  · intro y
    have hfun : (fun x => (cPrivAsymJointChannel n ε hε ℓ' hℓ' x y).map Prod.snd) =
        cPrivAsymBobView n ℓ' hℓ' y :=
      funext fun x => cPrivAsymJointChannel_bob_marginal n hε hℓ' x y
    rw [hfun]
    exact cPrivAsym_bob_probPureDP n hε hge y
  · exact fun x y => cPrivAsymJointChannel_shared_z n hε hℓ' x y
  · intro Γ
    have hβ := protocolBeta_mem_Icc (η := η) Γ hε hℓ'
    have hp := (protocol_alice_adv_lower_bound Γ hε hη0 hℓ').2.2
    have hq := protocol_bob_success_lower_bound hn Γ hε hη0 hℓ_acc hℓ_bar
    exact ⟨hβ, hp, hq, theorem3B_perturbed_reveal_barrier_tradeoff hβ.1 hβ.2 hη0 hp hq⟩

/-- **Explicit `m = 0` Boundary Verification (P1.1, T629, T672, T679, T703)**:
For any protocol `Γ` placing point mass `1` on the all-revealed mask `fun _ => true` (`m = 0`),
regardless of `n`, `ε`, `η`, `ℓ > 0`, `ℓ' > 0`, and `erasureReply`:
`β = 0`, Alice's false-positive rate is `0`, Alice's true-positive rate is `0`, `p = 0`, and
Bob's prediction success probability is **identically `1`** (even when `|e| > 1000 ℓ`)! -/
theorem theorem3B_all_revealed_mask_exact {n : ℕ} (Γ : PerturbedRevealProtocol n)
    (hmask : Γ.maskPMF = PMF.pure (fun _ : Fin n => true))
    {ε η ℓ ℓ' : ℝ} (hε : 0 < ε) (hη : 0 < η) (hℓ : 0 < ℓ) (hℓ' : 0 < ℓ') :
    protocolBeta Γ ε η ℓ' hε hℓ' = 0 ∧
    protocolAliceFalsePos Γ ε η ℓ' hε hℓ' = 0 ∧
    protocolAliceTruePos Γ ε η ℓ' hε hℓ' = 0 ∧
    protocolAliceAdv Γ ε η ℓ' hε hℓ' = 0 ∧
    protocolBobSuccess Γ ε ℓ ℓ' hε hℓ' = 1 := by
  classical
  let rAll : Mask n := fun _ => true
  have hm0 : hiddenCount rAll = 0 := by
    unfold hiddenCount hiddenSet rAll; simp
  have hpmf_pure : ∀ (f : Mask n → ℝ), pmfAvg Γ.maskPMF f = f rAll := by
    intro f
    rw [hmask]
    unfold pmfAvg
    rw [Finset.sum_eq_single rAll]
    · simp [rAll, PMF.pure_apply]
    · intro r _ hr
      have hr' : r ≠ fun _ => true := hr
      simp [PMF.pure_apply, hr']
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hβ0 : protocolBeta Γ ε η ℓ' hε hℓ' = 0 := by
    unfold protocolBeta probErasure
    simp_rw [hpmf_pure]
    have hinner : ∀ x y (p : (Fin n → ℤ) × ℤ),
        pmfAvg (Γ.erasureReply y (innerProdInt x y + p.2) rAll (revealedView rAll x))
          (fun yHat => if barrierTau ε η (hiddenCount rAll) < (pertCount rAll y yHat : ℝ) then (1 : ℝ) else 0) = 0 := by
      intro x y p
      have h0 : ∀ yHat : HiddenView rAll,
          (if barrierTau ε η (hiddenCount rAll) < (pertCount rAll y yHat : ℝ) then (1 : ℝ) else 0) = 0 := by
        intro yHat
        have hdH0 : pertCount rAll y yHat = 0 :=
          Nat.le_zero.mp (hm0 ▸ pertCount_le_hiddenCount rAll y yHat)
        rw [hm0, hdH0, barrierTau_zero]; norm_num
      simp_rw [h0, pmfAvg_const]
    simp_rw [hinner, integral_zero, cubeAvg_const]
  have hFP0 : protocolAliceFalsePos Γ ε η ℓ' hε hℓ' = 0 := by
    unfold protocolAliceFalsePos probHonest
    simp_rw [hpmf_pure]
    have hinner : ∀ y : SignVec n,
        ∫ p : (Fin n → ℤ) × ℤ,
          boolToReal (barrierAliceDetector ε η (fun j => signInt (y j) + p.1 j) rAll (hiddenView rAll y))
          ∂(cPrivAsymNoiseMeasure n ε hε ℓ' hℓ') = 0 := by
      intro y
      have hint : Integrable (fun p : (Fin n → ℤ) × ℤ =>
          boolToReal (barrierAliceDetector ε η (fun j => signInt (y j) + p.1 j) rAll (hiddenView rAll y)))
          (cPrivAsymNoiseMeasure n ε hε ℓ' hℓ') :=
        Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun p => by
            rw [Real.norm_eq_abs, abs_of_nonneg (boolToReal_mem_Icc _).1]
            exact (boolToReal_mem_Icc _).2)
      unfold cPrivAsymNoiseMeasure at hint ⊢
      rw [MeasureTheory.integral_prod_symm _ hint]
      simp_rw [(barrierAliceDetector_fiber_bounds hε hη y rAll (hiddenView rAll y)).1 hm0, integral_zero]
    simp_rw [hinner, cubeAvg_const]
  have hTP0 : protocolAliceTruePos Γ ε η ℓ' hε hℓ' = 0 := by
    unfold protocolAliceTruePos probErasure
    simp_rw [hpmf_pure]
    have hinner : ∀ x y,
        ∫ p : (Fin n → ℤ) × ℤ,
          pmfAvg (Γ.erasureReply y (innerProdInt x y + p.2) rAll (revealedView rAll x))
            (fun yHat => boolToReal (barrierAliceDetector ε η (fun j => signInt (y j) + p.1 j) rAll yHat))
          ∂(cPrivAsymNoiseMeasure n ε hε ℓ' hℓ') = 0 := by
      intro x y
      have h0 : ∀ p : (Fin n → ℤ) × ℤ,
          pmfAvg (Γ.erasureReply y (innerProdInt x y + p.2) rAll (revealedView rAll x))
            (fun yHat => boolToReal (barrierAliceDetector ε η (fun j => signInt (y j) + p.1 j) rAll yHat)) = 0 := by
        intro p
        have hdet : ∀ yHat : HiddenView rAll,
            boolToReal (barrierAliceDetector ε η (fun j => signInt (y j) + p.1 j) rAll yHat) = 0 := by
          intro yHat
          unfold barrierAliceDetector barrierAliceTestStat boolToReal
          have : IsEmpty {j : Fin n // rAll j = false} := by
            rw [← Fintype.card_eq_zero_iff]
            unfold hiddenCount hiddenSet at hm0
            rwa [Fintype.card_subtype]
          simp [hm0]
        simp_rw [hdet, pmfAvg_const]
      simp_rw [h0, integral_zero]
    simp_rw [hinner, cubeAvg_const]
  have hAdv0 : protocolAliceAdv Γ ε η ℓ' hε hℓ' = 0 := by
    unfold protocolAliceAdv; rw [hTP0, hFP0, sub_self]
  have hBob1 : protocolBobSuccess Γ ε ℓ ℓ' hε hℓ' = 1 := by
    unfold protocolBobSuccess probErasure
    simp_rw [hpmf_pure]
    have hinner : ∀ x y (p : (Fin n → ℤ) × ℤ),
        pmfAvg (Γ.erasureReply y (innerProdInt x y + p.2) rAll (revealedView rAll x))
          (fun yHat => if |(aliceOutput rAll x yHat : ℝ) -
            barrierBobPredictor y (innerProdInt x y + p.2) rAll (revealedView rAll x) yHat| ≤ 1000 * ℓ
          then (1 : ℝ) else 0) = 1 := by
      intro x y p
      have h1 : ∀ yHat : HiddenView rAll,
          (if |(aliceOutput rAll x yHat : ℝ) -
            barrierBobPredictor y (innerProdInt x y + p.2) rAll (revealedView rAll x) yHat| ≤ 1000 * ℓ
          then (1 : ℝ) else 0) = 1 := by
        intro yHat
        have hOA0 : aliceOutput rAll x yHat = 0 := by
          unfold aliceOutput
          have : IsEmpty {j : Fin n // rAll j = false} := by
            rw [← Fintype.card_eq_zero_iff]
            unfold hiddenCount hiddenSet at hm0
            rwa [Fintype.card_subtype]
          simp
        have hB0 : barrierBobPredictor y (innerProdInt x y + p.2) rAll (revealedView rAll x) yHat = 0 := by
          unfold barrierBobPredictor; simp [hm0]
        rw [hOA0, hB0]
        have hle : (0 : ℝ) ≤ 1000 * ℓ := by linarith
        simp [hle]
      simp_rw [h1, pmfAvg_const]
    simp only [hinner, integral_const, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul,
      Measure.real_def, cubeAvg_const]
  exact ⟨hβ0, hFP0, hTP0, hAdv0, hBob1⟩

/-- **Component-Level Lemma Collection for Theorem 3B** (retained for modular reference alongside
the full universal protocol theorem `theorem3B_perturbed_reveal_barrier_universal`). -/
theorem theorem3B_perturbed_reveal_barrier_components
    {n : ℕ} (hn : 0 < n) {ε η ℓ : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hℓ_acc : 4 * Real.log (1 / barrierDeltaAcc η) / ε ≤ (⌊ℓ⌋₊ : ℝ))
    (hℓ_bar : (8 * Real.sqrt 2 / 999) * η ^ (-(3 : ℝ) / 4) * ((n : ℝ) ^ ((1 : ℝ) / 4) / Real.sqrt ε) ≤ ℓ) :
    let ℓ' := barrierNoiseScale η ℓ
    let hℓ' : 0 < ℓ' := lt_of_lt_of_le (by positivity) (barrierNoiseScale_ge hε hη hℓ_acc)
    (∀ x : SignVec n, ProbPureDP (cPrivAsymAliceView n ε hε ℓ' hℓ' x) HammingAdj ε) ∧
    (∀ y : SignVec n, ProbPureDP (cPrivAsymBobView n ℓ' hℓ' y) HammingAdj (ε / 2)) ∧
    (((DPTheory.discLapPMF (1 / ℓ') (by positivity)).toMeasure
        {k : ℤ | ((⌊ℓ⌋₊ : ℕ) : ℤ) < |k|}).toReal < barrierDeltaAcc η) ∧
    (∀ {m : ℕ} (_hm : 0 < m),
      let τ : ℝ := (8 / Real.sqrt η) * Real.sqrt (m : ℝ) / ε
      ((discLapNoiseMeasure m (ε / 4) (by positivity))
        {η' | (m : ℝ) + ∑ k : Fin m, (η' k : ℝ) < (m : ℝ) - τ}).toReal ≤ η / 4 ∧
      ∀ dH : ℝ, τ < dH →
        1 - η / 4 ≤ ((discLapNoiseMeasure m (ε / 4) (by positivity))
          {η' | (m : ℝ) - 2 * dH + ∑ k : Fin m, (η' k : ℝ) < (m : ℝ) - τ}).toReal) ∧
    (∀ {m : ℕ} (_hm : 0 < m) (W : ℤ) (_hne : (fixedSumSet m W).Nonempty) (S : Finset (Fin m)),
      (S.card : ℝ) ≤ (8 / Real.sqrt η) * Real.sqrt (n : ℝ) / ε →
      (((fixedSumSet m W).filter (fun v =>
          999 * ℓ < |2 * (∑ i ∈ S, signReal (v i) - (S.card : ℝ) / (m : ℝ) * (W : ℝ))|)).card : ℝ) /
        ((fixedSumSet m W).card : ℝ) ≤ η / 4) := by
  intro ℓ' hℓ'
  have hge := barrierNoiseScale_ge hε hη hℓ_acc
  exact ⟨fun x => cPrivAsym_alice_probPureDP n hε hge x,
         fun y => cPrivAsym_bob_probPureDP n hε hge y,
         cPrivAsym_accuracy_tail hε hη hℓ_acc,
         fun hm => barrier_alice_detector_bounds hm hε hη,
         fun hm W hne S hdH => barrier_bob_chebyshev_error_le hn hm hε hη hℓ_bar W hne S hdH⟩

end PerturbedRevealBarrier

/-! ### Section 5: Non-Vacuity Witnesses & Negative Controls -/

section NonVacuityAndControls

private lemma witness_theorem1_parametric (n : ℕ) (hn : 0 < n) :
    let μ : PMF (SignVec n × Unit) := PMF.pure (fun _ => true, ())
    let F : Mask n → SignVec n → Unit → PMF Bool := fun r z _ =>
      PMF.pure (decide (∀ j : Fin n, r j = true → z j = true))
    RespectsMaskKernel F ∧
    pmfExp μ (fun zw => cubeAvg (fun i : Fin n => alg1ProbK (2 * n) F i zw.1 zw.2 (!(zw.1 i)))) <
      3 / (2 * Real.sqrt (n : ℝ)) ∧
    2 * (1 / 2 : ℝ) - 5 / (2 * Real.sqrt (n : ℝ)) <
      pmfExp μ (fun zw => cubeAvg (fun i : Fin n => alg1ProbK (2 * n) F i zw.1 zw.2 (zw.1 i))) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  intro μ F
  have hMask : RespectsMaskKernel F := by
    intro r z z' _ hagree
    exact congrArg PMF.pure (decide_eq_decide.mpr
      ⟨fun h j hj => by rw [← hagree j hj]; exact h j hj,
       fun h j hj => by rw [hagree j hj]; exact h j hj⟩)
  have hadv : (1 / 2 : ℝ) ≤ |pmfExp μ (fun zw =>
      cubeAvg (fun i : Fin n =>
        cubeAvg (fun r : Mask n =>
          oracleMeanK F r zw.1 zw.2 - oracleMeanK F r (flipCoord zw.1 i) zw.2)))| := by
    have hpmf : ∀ f : SignVec n × Unit → ℝ, pmfExp μ f = f (fun _ => true, ()) := by
      intro f
      unfold pmfExp
      rw [tsum_eq_single (fun _ => true, ())]
      · simp [μ, PMF.pure_apply]
      · intro p hp; simp [μ, PMF.pure_apply, hp]
    rw [hpmf]
    have hper_i : ∀ i : Fin n,
        cubeAvg (fun r : Mask n =>
          oracleMeanK F r (fun _ => true) () - oracleMeanK F r (flipCoord (fun _ => true) i) ()) =
          1 / 2 := by
      intro i
      rw [cubeAvg_mask_split _ i]
      have hT : condMean (fun r : Mask n =>
          oracleMeanK F r (fun _ => true) () - oracleMeanK F r (flipCoord (fun _ => true) i) ()) i true = 1 := by
        unfold condMean
        have h1 : (fun r : CondMask i true =>
            oracleMeanK F r.1 (fun _ => true) () - oracleMeanK F r.1 (flipCoord (fun _ => true) i) ()) =
            fun _ => (1 : ℝ) := by
          funext r
          have hpos : oracleMeanK F r.1 (fun _ => true) () = 1 := by
            unfold oracleMeanK; simp [F, PMF.pure_apply]
          have hneg : oracleMeanK F r.1 (flipCoord (fun _ => true) i) () = 0 := by
            unfold oracleMeanK; dsimp [F]
            have hfalse : ¬(∀ j : Fin n, r.1 j = true → flipCoord (fun _ => true) i j = true) := by
              intro h; have hi := h i r.2; simp [flipCoord] at hi
            simp [hfalse]
          rw [hpos, hneg, sub_zero]
        rw [h1, cubeAvg_const]
      have hF : condMean (fun r : Mask n =>
          oracleMeanK F r (fun _ => true) () - oracleMeanK F r (flipCoord (fun _ => true) i) ()) i false = 0 := by
        unfold condMean
        have h0 : (fun r : CondMask i false =>
            oracleMeanK F r.1 (fun _ => true) () - oracleMeanK F r.1 (flipCoord (fun _ => true) i) ()) =
            fun _ => (0 : ℝ) := by
          funext r
          have heq : F r.1 (fun _ => true) () = F r.1 (flipCoord (fun _ => true) i) () := by
            refine hMask r.1 _ _ () fun j hj => ?_
            have hji : j ≠ i := by intro h; subst h; exact absurd hj (by simp [r.2])
            exact (flipCoord_apply_ne (fun _ => true) hji).symm
          unfold oracleMeanK; rw [heq, sub_self]
        rw [h0, cubeAvg_const]
      rw [hT, hF]; norm_num
    simp_rw [hper_i, cubeAvg_const]; norm_num
  have hthm := theorem1_specialization_2n hn μ hMask hadv
  exact ⟨hMask, hthm.2.1, hthm.2.2.2⟩

/-- **Non-Vacuity Witness for Theorem 1 (`n = 16`, `s = 32`)**:
Take `Z = all-true`, singleton `W = Unit`, and deterministic masked oracle
`F(r, z, ()) = decide (∀ j, r j = true → z j = true)`.
Then `F` respects the mask, has exact flip advantage `1 / 2`, and `theorem1_specialization_2n`
produces a strictly positive hit lower bound `> 3 / 8` and error upper bound `< 3 / 8`. -/
theorem witness_theorem1_nontrivial :
    let n : ℕ := 16
    let μ : PMF (SignVec n × Unit) := PMF.pure (fun _ => true, ())
    let F : Mask n → SignVec n → Unit → PMF Bool := fun r z _ =>
      PMF.pure (decide (∀ j : Fin n, r j = true → z j = true))
    RespectsMaskKernel F ∧
    pmfExp μ (fun zw => cubeAvg (fun i : Fin n => alg1ProbK (2 * n) F i zw.1 zw.2 (!(zw.1 i)))) < 3 / 8 ∧
    3 / 8 < pmfExp μ (fun zw => cubeAvg (fun i : Fin n => alg1ProbK (2 * n) F i zw.1 zw.2 (zw.1 i))) := by
  have h := witness_theorem1_parametric 16 (by norm_num)
  have hsq16 : Real.sqrt ((16 : ℕ) : ℝ) = 4 := by
    rw [Nat.cast_ofNat, show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨h.1, ?_, ?_⟩
  · have h1 := h.2.1; rw [hsq16] at h1; linarith
  · have h2 := h.2.2; rw [hsq16] at h2; linarith

/-- **Non-Vacuity Witness for Theorem 3B (`n = 4`, `ε = 1`, `η = 1 / 4`, `ℓ = 28`)**:
verifies that the two numerical hypotheses of `theorem3B_perturbed_reveal_barrier_universal`
are concretely satisfied at `(n = 4, ε = 1, η = 1 / 4, ℓ = 28)` (so the universal barrier
theorem is non-vacuous; see `witness_theorem3B_universal_app` below for the direct application). -/
theorem witness_theorem3B_nontrivial :
    let n : ℕ := 4
    let ε : ℝ := 1
    let η : ℝ := 1 / 4
    let ℓ : ℝ := 28
    4 * Real.log (1 / barrierDeltaAcc η) / ε ≤ (⌊ℓ⌋₊ : ℝ) ∧
    (8 * Real.sqrt 2 / 999) * η ^ (-(3 : ℝ) / 4) * ((n : ℝ) ^ ((1 : ℝ) / 4) / Real.sqrt ε) ≤ ℓ := by
  intro n ε η ℓ
  have hdelta : barrierDeltaAcc η = 1 / 1000 := by
    unfold barrierDeltaAcc; dsimp [η]; norm_num
  have hfl : (⌊ℓ⌋₊ : ℝ) = 28 := by
    dsimp [ℓ]; norm_num
  constructor
  · rw [hdelta, hfl]
    dsimp [ε]
    rw [div_one, one_div_one_div]
    -- 4 * log 1000 ≤ 28 ↔ log 1000 ≤ 7 ↔ 1000 ≤ exp 7 (since exp 1 > 2.71 > 1000^{1/7})
    have hlog : Real.log 1000 ≤ 7 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have he1 : (27 / 10 : ℝ) ≤ Real.exp 1 := by
        have hsum := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one 5
        have hval : ∑ j ∈ Finset.range 5, (1 : ℝ) ^ j / (Nat.factorial j : ℝ) = 65 / 24 := by
          norm_num [Finset.sum_range_succ, Nat.factorial]
        linarith
      have hpow : (27 / 10 : ℝ) ^ 7 ≤ Real.exp 7 := by
        calc (27 / 10 : ℝ) ^ 7 ≤ (Real.exp 1) ^ 7 := pow_le_pow_left₀ (by norm_num) he1 7
          _ = Real.exp 7 := by rw [← Real.exp_natCast_mul]; norm_num
      linarith [show (1000 : ℝ) ≤ (27 / 10 : ℝ) ^ 7 by norm_num]
    linarith
  · dsimp [n, ε, η, ℓ]
    have hsq1 : Real.sqrt 1 = 1 := Real.sqrt_one
    rw [hsq1, div_one]
    have h4pow : ((4 : ℝ) ^ ((1 : ℝ) / 4)) = Real.sqrt 2 := by
      rw [Real.sqrt_eq_rpow, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
          ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hηpow : ((1 / 4 : ℝ) ^ (-(3 : ℝ) / 4)) ≤ 3 := by
      have hrew : (1 / 4 : ℝ) ^ (-(3 : ℝ) / 4) = (2 : ℝ) ^ ((3 : ℝ) / 2) := by
        rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 4), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4),
            show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      rw [hrew]
      have hsq : ((2 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = 8 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) ((3 : ℝ) / 2)]
    rw [h4pow]
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have h1 : (8 * Real.sqrt 2 / 999) * ((1 / 4 : ℝ) ^ (-(3 : ℝ) / 4)) * Real.sqrt 2 =
        (16 / 999) * ((1 / 4 : ℝ) ^ (-(3 : ℝ) / 4)) := by
      calc (8 * Real.sqrt 2 / 999) * ((1 / 4 : ℝ) ^ (-(3 : ℝ) / 4)) * Real.sqrt 2
          = (8 / 999) * (Real.sqrt 2 * Real.sqrt 2) * ((1 / 4 : ℝ) ^ (-(3 : ℝ) / 4)) := by ring
        _ = (16 / 999) * ((1 / 4 : ℝ) ^ (-(3 : ℝ) / 4)) := by rw [hsq2]; ring
    rw [h1]
    linarith

/-- **Concrete Application of Theorem 3B at the Non-Vacuity Witness (`n = 4`, `ε = 1`, `η = 1 / 4`,
`ℓ = 28`)**: applies `theorem3B_perturbed_reveal_barrier_universal` via
`witness_theorem3B_nontrivial` to every `Γ : PerturbedRevealProtocol 4`, yielding
`3 / 4 ≤ p(Γ) + q(Γ)` universally, and confirms on an explicit all-revealed (`m = 0`) protocol
that `p = 0`, `q = 1`, and `p + q = 1 ≥ 3 / 4`. -/
theorem witness_theorem3B_universal_app :
    let n : ℕ := 4
    let ε : ℝ := 1
    let η : ℝ := 1 / 4
    let ℓ : ℝ := 28
    let ℓ' := barrierNoiseScale η ℓ
    have hε : 0 < ε := by norm_num
    have hη0 : 0 < η := by norm_num
    have hℓ' : 0 < ℓ' :=
      lt_of_lt_of_le (by positivity) (barrierNoiseScale_ge hε hη0 witness_theorem3B_nontrivial.1)
    (∀ Γ : PerturbedRevealProtocol n,
      (3 / 4 : ℝ) ≤ protocolAliceAdv Γ ε η ℓ' hε hℓ' + protocolBobSuccess Γ ε ℓ ℓ' hε hℓ') ∧
    ∃ Γ₀ : PerturbedRevealProtocol n,
      Γ₀.maskPMF = PMF.pure (fun _ : Fin n => true) ∧
      protocolAliceAdv Γ₀ ε η ℓ' hε hℓ' = 0 ∧
      protocolBobSuccess Γ₀ ε ℓ ℓ' hε hℓ' = 1 := by
  intro n ε η ℓ ℓ' hε hη0 hℓ'
  have hU := theorem3B_perturbed_reveal_barrier_universal (n := n) (ε := ε) (η := η) (ℓ := ℓ)
    (by decide) hε hη0 (by norm_num [η]) witness_theorem3B_nontrivial.1 witness_theorem3B_nontrivial.2
  constructor
  · intro Γ
    have hsum := (hU.2.2.2.2 Γ).2.2.2
    have h34 : (3 / 4 : ℝ) = 1 - η := by norm_num [η]
    rwa [h34]
  · let Γ₀ : PerturbedRevealProtocol n :=
      { maskPMF := PMF.pure (fun _ : Fin n => true)
        honestOut := fun _ _ _ _ => 0
        erasureReply := fun y _ r _ => PMF.pure (hiddenView r y) }
    have hAll := theorem3B_all_revealed_mask_exact Γ₀ rfl hε hη0 (ℓ := ℓ) (by norm_num [ℓ]) hℓ'
    exact ⟨Γ₀, rfl, hAll.2.2.2.1, hAll.2.2.2.2⟩

/-- **Negative Control (Why Fiber Conditioning Matters in Theorem 3B)**:
On the nonempty slice `m = 4, W = 0`, an illegal adaptive subset `S(v) := {i | v i = true}` that
inspects hidden signs `v` satisfies `|S(v)| = 2` and `(∑_{i ∈ S(v)} signInt (v i))² = 4 > 2` on
every vector in the slice, violating the fixed-subset hypergeometric variance bound `≤ |S| = 2`.
This confirms that structural noninterference (`RevealedView r` in `PerturbedRevealProtocol`) and
exact fiber conditioning on `(Y, R, X_R, W, e)` are genuinely load-bearing in
`protocol_bob_success_lower_bound`. -/
theorem negative_control_illegal_adaptive_subset :
    ∀ v : SignVec 4, (∑ i : Fin 4, signInt (v i)) = 0 →
      let S := Finset.univ.filter (fun i : Fin 4 => v i = true)
      S.card = 2 ∧ (∑ i ∈ S, signInt (v i)) ^ 2 = 4 := by
  decide +kernel

end NonVacuityAndControls

end DPTheory.Papers.Paper02

/-! ### Section 6: `#print axioms` & Automated Axiom Allowlist Gate -/

-- Theorem 1 & Dyadic Randomized-Threshold Predictor
#print axioms DPTheory.Papers.Paper02.sum_dyadicWeight
#print axioms DPTheory.Papers.Paper02.sum_dyadicWeight_sq
#print axioms DPTheory.Papers.Paper02.sum_dyadicWeight_sq_le
#print axioms DPTheory.Papers.Paper02.sum_dyadicWeight_sq_pow_two
#print axioms DPTheory.Papers.Paper02.grid_threshold_prob_exact
#print axioms DPTheory.Papers.Paper02.randThreshDecide_prob_exact
#print axioms DPTheory.Papers.Paper02.randThreshDecideInt_eq_real
#print axioms DPTheory.Papers.Paper02.boolean_cube_bessel_deg1
#print axioms DPTheory.Papers.Paper02.boolean_cube_drift_sq_avg_le
#print axioms DPTheory.Papers.Paper02.OracleTree.runWithTrace_length
#print axioms DPTheory.Papers.Paper02.OracleTree.runWithTrace_getElem_snd
#print axioms DPTheory.Papers.Paper02.OracleTree.runWithTrace_eq_evalAnswers
#print axioms DPTheory.Papers.Paper02.OracleTree.runWithTrace_eq_of_answers_eq
#print axioms DPTheory.Papers.Paper02.OracleTree.runWithTrace_queryBatch
#print axioms DPTheory.Papers.Paper02.alg1OracleTree_indep_of_coord
#print axioms DPTheory.Papers.Paper02.alg1ExecWithTrace_eq_expanded
#print axioms DPTheory.Papers.Paper02.alg1ExecWithTrace_call_count
#print axioms DPTheory.Papers.Paper02.alg1ExecWithTrace_call_count_2n
#print axioms DPTheory.Papers.Paper02.alg1ExecWithTrace_trace_sound
#print axioms DPTheory.Papers.Paper02.alg1ExecWithTrace_replay
#print axioms DPTheory.Papers.Paper02.alg1ExecWithTrace_output_determined_by_trace
#print axioms DPTheory.Papers.Paper02.alg1ExecWithTrace_indep_of_coord
#print axioms DPTheory.Papers.Paper02.alg1ProbK_indep_of_coord
#print axioms DPTheory.Papers.Paper02.alg1ProbK_eq_expected_max_diff
#print axioms DPTheory.Papers.Paper02.alg1ExecWithTrace_prob_eq_alg1ProbK
#print axioms DPTheory.Papers.Paper02.alg1_empDelta_sq_le
#print axioms DPTheory.Papers.Paper02.alg1_empDelta_opp_ge
#print axioms DPTheory.Papers.Paper02.theorem1_randomized_threshold_predictor
#print axioms DPTheory.Papers.Paper02.theorem1_specialization_2n
#print axioms DPTheory.Papers.Paper02.theorem1_randomized_threshold_predictor_tape

-- Fact 1.1 & Log-Free n^{1/4} Threshold
#print axioms DPTheory.Papers.Paper02.approxDP_prod_indep_tape
#print axioms DPTheory.Papers.Paper02.dp_coordinate_prediction_bound
#print axioms DPTheory.Papers.Paper02.dp_coordinate_prediction_bound_randomized
#print axioms DPTheory.Papers.Paper02.erasure_capacity_from_quarter_root_error
#print axioms DPTheory.Papers.Paper02.taylorExpSum_error_bound
#print axioms DPTheory.Papers.Paper02.erasure_capacity_integer_params_construct
#print axioms DPTheory.Papers.Paper02.alice_security_contradiction_gap

-- Theorem 3A: Fejér Kernel & Non-Asymptotic 1/√n Tightness Barrier
#print axioms DPTheory.Papers.Paper02.fejerKernel_nonneg
#print axioms DPTheory.Papers.Paper02.fejerKernel_eq_complex_sum
#print axioms DPTheory.Papers.Paper02.fejerKernel_eq_cos_sum
#print axioms DPTheory.Papers.Paper02.fejerKernel_two_eq
#print axioms DPTheory.Papers.Paper02.fejerKernel_fourier_coeff
#print axioms DPTheory.Papers.Paper02.fejerKernel_fourier_coeff_cos
#print axioms DPTheory.Papers.Paper02.contFejerKernel_nonneg
#print axioms DPTheory.Papers.Paper02.sinc_half_lower_bound
#print axioms DPTheory.Papers.Paper02.discLapCharFn_complex_eq
#print axioms DPTheory.Papers.Paper02.discLapCharFn_eq
#print axioms DPTheory.Papers.Paper02.discLapCharFn_ge_contLap
#print axioms DPTheory.Papers.Paper02.vecDiscLapMech_pureDP
#print axioms DPTheory.Papers.Paper02.vecDiscLapMech_probPureDP
#print axioms DPTheory.Papers.Paper02.discLap_sum_fejer_identity
#print axioms DPTheory.Papers.Paper02.fejer_discLap_integral_lower_bound
#print axioms DPTheory.Papers.Paper02.fejerDistinguisher_respectsMask
#print axioms DPTheory.Papers.Paper02.theorem3A_fejer_tightness_barrier
#print axioms DPTheory.Papers.Paper02.theorem3A_fejer_tightness_bundled

-- Theorem 3B: Universal Matching n^{1/4} Perturbed-Reveal Barrier
#print axioms DPTheory.Papers.Paper02.discLapPMF_variance_lt_contLap
#print axioms DPTheory.Papers.Paper02.cPrivAsym_alice_probPureDP
#print axioms DPTheory.Papers.Paper02.cPrivAsym_bob_probPureDP
#print axioms DPTheory.Papers.Paper02.cPrivAsymJointChannel_alice_marginal
#print axioms DPTheory.Papers.Paper02.cPrivAsymJointChannel_bob_marginal
#print axioms DPTheory.Papers.Paper02.cPrivAsymJointChannel_shared_z
#print axioms DPTheory.Papers.Paper02.cPrivAsym_accuracy_tail
#print axioms DPTheory.Papers.Paper02.cPrivAsymJointChannel_accuracy
#print axioms DPTheory.Papers.Paper02.discLapNoise_sum_moments
#print axioms DPTheory.Papers.Paper02.discLapNoise_sum_one_sided_chebyshev
#print axioms DPTheory.Papers.Paper02.barrier_alice_detector_bounds
#print axioms DPTheory.Papers.Paper02.fixedSum_coord_mean
#print axioms DPTheory.Papers.Paper02.fixedSum_pair_prod_mean
#print axioms DPTheory.Papers.Paper02.fixedSum_subset_variance_eq
#print axioms DPTheory.Papers.Paper02.fixedSum_subset_variance_le
#print axioms DPTheory.Papers.Paper02.barrier_bob_chebyshev_error_le
#print axioms DPTheory.Papers.Paper02.barrier_bob_error_decomp
#print axioms DPTheory.Papers.Paper02.theorem3B_perturbed_reveal_barrier_tradeoff
#print axioms DPTheory.Papers.Paper02.protocol_alice_adv_lower_bound
#print axioms DPTheory.Papers.Paper02.protocol_bob_success_lower_bound
#print axioms DPTheory.Papers.Paper02.theorem3B_perturbed_reveal_barrier_universal
#print axioms DPTheory.Papers.Paper02.theorem3B_all_revealed_mask_exact
#print axioms DPTheory.Papers.Paper02.theorem3B_perturbed_reveal_barrier_components

-- Non-Vacuity Witnesses & Negative Controls
#print axioms DPTheory.Papers.Paper02.witness_theorem1_nontrivial
#print axioms DPTheory.Papers.Paper02.witness_theorem3B_nontrivial
#print axioms DPTheory.Papers.Paper02.witness_theorem3B_universal_app
#print axioms DPTheory.Papers.Paper02.negative_control_illegal_adaptive_subset

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  for (c, ci) in env.constants.map₂ do
    if ci.isUnsafe then
      throwError "Paper02 axiom gate failed: unsafe declaration {c}"
    let axioms ← liftCoreM <| Lean.collectAxioms c
    for ax in axioms do
      if !allowed.contains ax then
        throwError "Paper02 axiom gate failed: {c} depends on disallowed axiom {ax}"
    checked := checked + 1
  if checked == 0 then
    throwError "Paper02 axiom gate failed: no declarations checked"
  logInfo m!"Paper02 automated axiom gate PASSED: {checked} declarations checked; all axioms ⊆ \{propext, Classical.choice, Quot.sound}."
