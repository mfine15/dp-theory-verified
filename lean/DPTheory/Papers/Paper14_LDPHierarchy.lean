/-
Copyright (c) 2026 DPTheory Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DPTheory
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Probability.Kernel.Composition.RadonNikodym
public import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.Probability.Kernel.MeasurableLIntegral
public import Mathlib.Probability.Kernel.WithDensity
meta import Lean.Util.CollectAxioms

/-!
# Paper 14: Interactive Local Differential Privacy Round Hierarchy (`prob16_book.tex`)

Formalization of the lower-bound information-contraction machinery and $k$-round interactive LDP
sample-complexity lower bounds for *Sparse $L$-Step Staircase Regression*:

1. **Bhatia–Davis Ratio-Variance Inequality** (`Lemma 3.2`, `lem:bhatia-davis`) and exact
   $\sinh^2(\varepsilon/2)$ identity (`4 * sinh²(ε/2) = exp(-ε) * (exp ε - 1)²`), bridged to
   `DPTheory.chiSqDiv_le_of_pureDP_symm` on arbitrary probability spaces.
2. **Scalar & Conditional Bregman–KL Elimination** (`Lemma 3.3`, `lem:bregman`): exact Bregman–KL
   identity `α̃ * KL((γ̃/α̃) p₀ ‖ (γ/α) p₀) = ∫ B(γ̃, γ) dp₀ - B(α̃, α)` for uniformly bounded positive
   densities (`conditional_bregman_kl_identity`, `conditional_bregman_kl_elimination`) and the
   unbounded extended-real inequality (`conditional_bregman_kl_elimination_ennreal`) for arbitrary
   positive integrable densities on general probability spaces.
3. **Sparse $L$-Step Staircase Regression, Weighted-Parseval Fourier Contraction, and Packing**
   (`Definition 1.4` / `def:staircase`, `Lemma 3.1` / `lem:fourier` in both sharp round-specific
   and uniform forms, `Lemma 3.4` / `lem:packing`).
4. **One-Sided Clipping of $(\varepsilon,\delta)$-LDP Channels & Markov Kernels** (`Lemma A.1` /
   `lem:clip-approx`, both single-channel `one_sided_clip_approx_ldp` on arbitrary measurable
   spaces and jointly measurable kernel clipping `one_sided_clip_approx_ldp_kernel` on standard
   Borel message spaces via `Kernel.rnDeriv`) and **Sharp $\sinh^2(\varepsilon/2)$ Single-User
   Approximate-LDP Contraction** (`Theorem A.2` / `thm:approx-ldp`).
5. **General `adaptivePi` KL Chain Rule & TV Telescoping**, **Full-Transcript $k$-Round Blackboard
   Pure $\varepsilon$-LDP Model** (`Definition 1.2` / `def:bb-ldp`, using
   `DPTheory.PureDP _ HammingAdj ε` on the actual interactive transcript with arbitrary measurable
   persistent private tapes `(ℛ, ρ)`, arbitrary standard Borel message spaces `[StandardBorelSpace 𝒵]`,
   and arbitrary non-compositional adaptivity), and **$k$-Round Sequentially Interactive
   $(\varepsilon,\delta)$-LDP Model** (`Definition 1.1` / `def:seq-ldp`, on arbitrary standard Borel
   message spaces `[StandardBorelSpace 𝒵]`, together with the exact i.i.d.-data mixture bridge
   `SeqLDPProtocol.transcriptLaw_eq_channelMix_data`).
6. **General Unified Progressive-Hybrid Contraction (`Proposition 4.1` / `prop:unified`)** for
   arbitrary prefix-indexed `TruncatedFamily` instances with density floor `ρ ∈ [0, 1]` and
   spectral contraction `κ ≥ 0` on general standard Borel message spaces `[StandardBorelSpace 𝒵]`,
   instantiated to staircases (`unified_blackboard_pure_ldp_contraction`,
   `unified_sequential_pure_ldp_contraction`), yielding **Sequential & Blackboard Pure
   $\varepsilon$-LDP Lower Bounds (`Theorem 1.5(2)–(3)` / `thm:staircase`)** and **Tight Approximate
   $(\varepsilon,\delta)$-LDP Lower Bound (`Theorem A.2` / `thm:approx-ldp`)** in fixed-seed
   prior-average, fixed-seed uniform, public-randomness, and public-plus-estimator-randomness forms.

### Scope Boundaries
- **Proved in this module:** All lower-bound lemmas, general `Proposition 4.1`, and the three main
  sample-complexity lower bounds (`Theorem 1.5(2)`, `Theorem 1.5(3)`, `Theorem A.2`) on arbitrary
  standard Borel message spaces `[StandardBorelSpace 𝒵]` (covering finite, countable, and Euclidean
  message spaces), allowing arbitrary measurable public randomness `(𝒰, μ_U)`, independent
  estimator coins `(𝒲, μ_W)`, and arbitrary measurable persistent private tapes `(ℛ, ρ)` in the
  blackboard model.
- **Paper results outside this module:** The constructive upper bound (`Theorem 1.5(1)`),
  round-separation corollaries (`Corollary 1.7`), and the ReLU-gated SCO encoding (`Appendix B`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal BigOperators

namespace DPTheory.Paper14

/-! ### Section 1: Bhatia–Davis Ratio-Variance Inequality and $\sinh^2(\varepsilon/2)$ Identity -/

section BhatiaDavis

/-- Exact algebraic identity relating the symmetric pure-DP $\chi^2$ factor to $\sinh^2(\varepsilon/2)$:
`4 * (Real.sinh (ε / 2)) ^ 2 = Real.exp (-ε) * (Real.exp ε - 1) ^ 2`. -/
theorem four_mul_sinh_half_sq_eq (ε : ℝ) :
    4 * (Real.sinh (ε / 2)) ^ 2 = Real.exp (-ε) * (Real.exp ε - 1) ^ 2 := by
  rw [Real.sinh_eq]
  have h1 : Real.exp (ε / 2) * Real.exp (ε / 2) = Real.exp ε := by
    rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp (-(ε / 2)) * Real.exp (-(ε / 2)) = Real.exp (-ε) := by
    rw [← Real.exp_add]; ring_nf
  have h3 : Real.exp (ε / 2) * Real.exp (-(ε / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h4 : Real.exp (-ε) * Real.exp ε = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h5 : Real.exp (-ε) * (Real.exp ε - 1) ^ 2 = Real.exp ε + Real.exp (-ε) - 2 := by
    linear_combination (Real.exp ε - 2) * h4
  rw [h5]
  linear_combination h1 + h2 - 2 * h3

/-- Equivalent symmetric form: `Real.exp (-ε) * (Real.exp ε - 1) ^ 2 = Real.exp ε + Real.exp (-ε) - 2`. -/
theorem exp_neg_mul_exp_sub_one_sq_eq (ε : ℝ) :
    Real.exp (-ε) * (Real.exp ε - 1) ^ 2 = Real.exp ε + Real.exp (-ε) - 2 := by
  have h : Real.exp (-ε) * Real.exp ε = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  linear_combination (Real.exp ε - 2) * h

/-- Bridge to `DPTheory.chiSqDiv_le_of_pureDP_symm`: any symmetric `ε`-PureDP mechanism satisfies
`chiSqDiv (M x) (M y) ≤ ENNReal.ofReal (4 * sinh(ε / 2) ^ 2)`. -/
theorem chiSqDiv_le_four_sinh_sq_of_pureDP_symm
    {α β : Type*} [MeasurableSpace β] {M : α → Measure β} [∀ x, IsProbabilityMeasure (M x)]
    {Adj : α → α → Prop} {ε : ℝ}
    (hM : PureDP M Adj ε) {x y : α} (hxy : Adj x y) (hyx : Adj y x) :
    chiSqDiv (M x) (M y) ≤ ENNReal.ofReal (4 * (Real.sinh (ε / 2)) ^ 2) := by
  rw [four_mul_sinh_half_sq_eq]
  exact chiSqDiv_le_of_pureDP_symm hM hxy hyx

/-- **Lemma 3.2 (Bhatia–Davis Ratio-Variance Inequality)** on an arbitrary probability space
`(Ω, P₀)`: if `0 < a ≤ b` and `r : Ω → ℝ` lies in `[a, b]` `P₀`-almost everywhere, then with
`m := ∫ x, r x ∂P₀`,
`(∫ x, (r x - m) ^ 2 ∂P₀) / m ≤ (Real.sqrt b - Real.sqrt a) ^ 2`. -/
theorem bhatia_davis_ratio_variance {Ω : Type*} [MeasurableSpace Ω]
    (P₀ : Measure Ω) [IsProbabilityMeasure P₀]
    {r : Ω → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hr_m : AEStronglyMeasurable r P₀)
    (hr_bounds : ∀ᵐ x ∂P₀, a ≤ r x ∧ r x ≤ b) :
    (∫ x, (r x - ∫ y, r y ∂P₀) ^ 2 ∂P₀) / (∫ y, r y ∂P₀) ≤ (Real.sqrt b - Real.sqrt a) ^ 2 := by
  set m : ℝ := ∫ y, r y ∂P₀
  have hb_pos : 0 < b := lt_of_lt_of_le ha hab
  have hr_int : Integrable r P₀ := by
    refine Integrable.of_bound hr_m b ?_
    filter_upwards [hr_bounds] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (le_trans ha.le hx.1)]
    exact hx.2
  have hr2_int : Integrable (fun x => r x ^ 2) P₀ := by
    refine Integrable.of_bound (hr_m.pow 2) (b ^ 2) ?_
    filter_upwards [hr_bounds] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hx_nn : 0 ≤ r x := le_trans ha.le hx.1
    nlinarith
  have hm_ge : a ≤ m := by
    calc a = ∫ _x, a ∂P₀ := by simp
      _ ≤ ∫ x, r x ∂P₀ := integral_mono_ae (integrable_const a) hr_int (hr_bounds.mono fun _ h => h.1)
  have hm_pos : 0 < m := lt_of_lt_of_le ha hm_ge
  have hvar_eq : ∫ x, (r x - m) ^ 2 ∂P₀ = (∫ x, r x ^ 2 ∂P₀) - m ^ 2 := by
    have h1 : (fun x => (r x - m) ^ 2) = fun x => (r x ^ 2 - 2 * m * r x) + m ^ 2 := by
      funext x; ring
    have h2 : Integrable (fun x => r x ^ 2 - 2 * m * r x) P₀ :=
      hr2_int.sub (by simpa [mul_assoc] using hr_int.const_mul (2 * m))
    rw [h1, integral_add h2 (integrable_const _),
        integral_sub hr2_int (by simpa [mul_assoc] using hr_int.const_mul (2 * m)),
        integral_const_mul, integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul, m]
    ring
  have hpt : ∀ᵐ x ∂P₀, r x ^ 2 ≤ (a + b) * r x - a * b := by
    filter_upwards [hr_bounds] with x hx
    have : 0 ≤ (b - r x) * (r x - a) := mul_nonneg (by linarith [hx.2]) (by linarith [hx.1])
    nlinarith
  have hint_r2 : ∫ x, r x ^ 2 ∂P₀ ≤ (a + b) * m - a * b := by
    have hle := integral_mono_ae hr2_int
      (Integrable.sub (hr_int.const_mul (a + b)) (integrable_const (a * b))) hpt
    have heq : ∫ x, ((a + b) * r x - a * b) ∂P₀ = (a + b) * m - a * b := by
      rw [integral_sub (hr_int.const_mul (a + b)) (integrable_const (a * b)),
          integral_const_mul, integral_const]
      simp [m]
    exact hle.trans_eq heq
  have hamgm : 2 * Real.sqrt (a * b) * m ≤ m ^ 2 + a * b := by
    have hsq : 0 ≤ (m - Real.sqrt (a * b)) ^ 2 := sq_nonneg _
    have hsqrt_sq : Real.sqrt (a * b) ^ 2 = a * b := Real.sq_sqrt (mul_nonneg ha.le hb_pos.le)
    nlinarith
  have hsqrt_expand : (Real.sqrt b - Real.sqrt a) ^ 2 = a + b - 2 * Real.sqrt (a * b) := by
    rw [sub_sq, Real.sq_sqrt hb_pos.le, Real.sq_sqrt ha.le, mul_assoc, ← Real.sqrt_mul hb_pos.le,
        mul_comm b a]
    ring
  rw [hvar_eq, hsqrt_expand, div_le_iff₀ hm_pos]
  nlinarith

/-- Specialization of Bhatia–Davis (`Lemma 3.2`) to `[exp (-ε), exp ε]` (`0 ≤ ε`):
`Var(r) / E[r] ≤ 4 * sinh(ε / 2)² = exp(-ε) * (exp ε - 1)²`. -/
theorem bhatia_davis_ratio_variance_exp {Ω : Type*} [MeasurableSpace Ω]
    (P₀ : Measure Ω) [IsProbabilityMeasure P₀]
    {r : Ω → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hr_m : AEStronglyMeasurable r P₀)
    (hr_bounds : ∀ᵐ x ∂P₀, Real.exp (-ε) ≤ r x ∧ r x ≤ Real.exp ε) :
    (∫ x, (r x - ∫ y, r y ∂P₀) ^ 2 ∂P₀) / (∫ y, r y ∂P₀) ≤ 4 * (Real.sinh (ε / 2)) ^ 2 := by
  have hbd := bhatia_davis_ratio_variance P₀ (Real.exp_pos (-ε))
    (Real.exp_le_exp.mpr (by linarith)) hr_m hr_bounds
  have hsq_eq : (Real.sqrt (Real.exp ε) - Real.sqrt (Real.exp (-ε))) ^ 2 =
      4 * (Real.sinh (ε / 2)) ^ 2 := by
    rw [four_mul_sinh_half_sq_eq, exp_neg_mul_exp_sub_one_sq_eq, sub_sq,
        Real.sq_sqrt (Real.exp_nonneg ε), Real.sq_sqrt (Real.exp_nonneg (-ε)),
        mul_assoc, ← Real.sqrt_mul (Real.exp_nonneg ε), ← Real.exp_add, add_neg_cancel,
        Real.exp_zero, Real.sqrt_one]
    ring
  rwa [hsq_eq] at hbd

/-- Finite-sum form of Bhatia–Davis on a finite probability distribution `(𝒳, P₀)`. -/
theorem bhatia_davis_fin {𝒳 : Type*} [Fintype 𝒳]
    (P₀ : 𝒳 → ℝ) (hP₀_nn : ∀ x, 0 ≤ P₀ x) (hP₀_sum : ∑ x, P₀ x = 1)
    {r : 𝒳 → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hr : ∀ x, a ≤ r x ∧ r x ≤ b) :
    (∑ x, P₀ x * (r x - ∑ y, P₀ y * r y) ^ 2) / (∑ y, P₀ y * r y) ≤
      (Real.sqrt b - Real.sqrt a) ^ 2 := by
  set m : ℝ := ∑ y, P₀ y * r y
  have hb_pos : 0 < b := lt_of_lt_of_le ha hab
  have hm_ge : a ≤ m := by
    calc a = ∑ x, P₀ x * a := by rw [← Finset.sum_mul, hP₀_sum, one_mul]
      _ ≤ ∑ x, P₀ x * r x := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hr x).1 (hP₀_nn x)
  have hm_pos : 0 < m := lt_of_lt_of_le ha hm_ge
  have hvar : ∑ x, P₀ x * (r x - m) ^ 2 = (∑ x, P₀ x * r x ^ 2) - m ^ 2 := by
    have h1 : ∀ x, P₀ x * (r x - m) ^ 2 = P₀ x * r x ^ 2 - 2 * m * (P₀ x * r x) + m ^ 2 * P₀ x := by
      intro x; ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hP₀_sum]
    simp only [m]; ring
  have hr2 : ∑ x, P₀ x * r x ^ 2 ≤ (a + b) * m - a * b := by
    have hpt : ∀ x, P₀ x * r x ^ 2 ≤ P₀ x * ((a + b) * r x - a * b) := by
      intro x
      refine mul_le_mul_of_nonneg_left ?_ (hP₀_nn x)
      have : 0 ≤ (b - r x) * (r x - a) := mul_nonneg (by linarith [(hr x).2]) (by linarith [(hr x).1])
      nlinarith
    calc ∑ x, P₀ x * r x ^ 2
        ≤ ∑ x, P₀ x * ((a + b) * r x - a * b) := Finset.sum_le_sum fun x _ => hpt x
      _ = (a + b) * (∑ x, P₀ x * r x) - (a * b) * (∑ x, P₀ x) := by
          have : ∀ x, P₀ x * ((a + b) * r x - a * b) = (a + b) * (P₀ x * r x) - (a * b) * P₀ x := by
            intro x; ring
          simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = (a + b) * m - a * b := by rw [hP₀_sum, mul_one]
  have hamgm : 2 * Real.sqrt (a * b) * m ≤ m ^ 2 + a * b := by
    have hsq : 0 ≤ (m - Real.sqrt (a * b)) ^ 2 := sq_nonneg _
    have hsqrt_sq : Real.sqrt (a * b) ^ 2 = a * b := Real.sq_sqrt (mul_nonneg ha.le hb_pos.le)
    nlinarith
  have hsqrt_expand : (Real.sqrt b - Real.sqrt a) ^ 2 = a + b - 2 * Real.sqrt (a * b) := by
    rw [sub_sq, Real.sq_sqrt hb_pos.le, Real.sq_sqrt ha.le, mul_assoc, ← Real.sqrt_mul hb_pos.le,
        mul_comm b a]
    ring
  rw [hvar, hsqrt_expand, div_le_iff₀ hm_pos]
  nlinarith

/-- Finite-sum Bhatia–Davis on `[exp (-ε), exp ε]` (`0 ≤ ε`). -/
theorem bhatia_davis_fin_exp {𝒳 : Type*} [Fintype 𝒳]
    (P₀ : 𝒳 → ℝ) (hP₀_nn : ∀ x, 0 ≤ P₀ x) (hP₀_sum : ∑ x, P₀ x = 1)
    {r : 𝒳 → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hr : ∀ x, Real.exp (-ε) ≤ r x ∧ r x ≤ Real.exp ε) :
    (∑ x, P₀ x * (r x - ∑ y, P₀ y * r y) ^ 2) / (∑ y, P₀ y * r y) ≤
      4 * (Real.sinh (ε / 2)) ^ 2 := by
  have hbd := bhatia_davis_fin P₀ hP₀_nn hP₀_sum (Real.exp_pos (-ε))
    (Real.exp_le_exp.mpr (by linarith)) hr
  have hsq_eq : (Real.sqrt (Real.exp ε) - Real.sqrt (Real.exp (-ε))) ^ 2 =
      4 * (Real.sinh (ε / 2)) ^ 2 := by
    rw [four_mul_sinh_half_sq_eq, exp_neg_mul_exp_sub_one_sq_eq, sub_sq,
        Real.sq_sqrt (Real.exp_nonneg ε), Real.sq_sqrt (Real.exp_nonneg (-ε)),
        mul_assoc, ← Real.sqrt_mul (Real.exp_nonneg ε), ← Real.exp_add, add_neg_cancel,
        Real.exp_zero, Real.sqrt_one]
    ring
  rwa [hsq_eq] at hbd

end BhatiaDavis

/-! ### Section 2: Scalar & Conditional Bregman–KL Elimination (`Lemma 3.3`) -/

section BregmanKL

/-- Scalar negative-entropy Bregman divergence `B(u, v) := u * log (u / v) - u + v`. -/
noncomputable def bregmanDiv (u v : ℝ) : ℝ :=
  u * Real.log (u / v) - u + v

/-- Exact relation between `bregmanDiv` and Mathlib's `InformationTheory.klFun`:
`bregmanDiv u v = v * klFun (u / v)` for `v ≠ 0`. -/
lemma bregmanDiv_eq_mul_klFun {u v : ℝ} (hv : v ≠ 0) :
    bregmanDiv u v = v * klFun (u / v) := by
  unfold bregmanDiv klFun
  field_simp [hv]
  ring

/-- Nonnegativity of the scalar Bregman divergence: `0 ≤ B(u, v)` for all `0 < u, 0 < v`. -/
theorem bregmanDiv_nonneg {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    0 ≤ bregmanDiv u v := by
  rw [bregmanDiv_eq_mul_klFun hv.ne']
  exact mul_nonneg hv.le (klFun_nonneg (div_nonneg hu.le hv.le))

/-- Elementary quadratic upper bound for `klFun t`:
for all `0 < t`, `klFun t ≤ (t - 1) ^ 2 / (2 * min t 1)`. -/
lemma klFun_le_sq_div_two_min {t : ℝ} (ht : 0 < t) :
    klFun t ≤ (t - 1) ^ 2 / (2 * min t 1) := by
  rcases le_total 1 t with h1t | ht1
  · -- Case t ≥ 1: min t 1 = 1, show f(t) = (t - 1)^2 / 2 - klFun t ≥ 0 on [1, ∞)
    rw [min_eq_right h1t, mul_one]
    let f : ℝ → ℝ := fun s => (s - 1) ^ 2 / 2 - klFun s
    have hf_deriv : ∀ s ∈ Ici (1 : ℝ), HasDerivAt f (s - 1 - Real.log s) s := by
      intro s hs
      have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs
      have h1 : HasDerivAt (fun x : ℝ => (x - 1) ^ 2 / 2) (s - 1) s := by
        have hsub : HasDerivAt (fun x : ℝ => x - 1) 1 s := (hasDerivAt_id s).sub_const 1
        have hsq : HasDerivAt (fun x : ℝ => (x - 1) ^ 2) (2 * (s - 1) ^ 1 * 1) s := hsub.pow 2
        convert hsq.div_const 2 using 1
        ring
      have h2 : HasDerivAt klFun (Real.log s) s := hasDerivAt_klFun hs_pos.ne'
      exact h1.sub h2
    have hf_mono : MonotoneOn f (Ici (1 : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 1)
        (fun s hs => (hf_deriv s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hf_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt) ?_
      intro s hs
      have hs_mem : s ∈ Ici (1 : ℝ) := interior_subset hs
      rw [(hf_deriv s hs_mem).deriv]
      have hlog := Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one hs_mem)
      linarith
    have hf1 : f 1 = 0 := by simp [f, klFun_one]
    have hge : 0 ≤ f t := by rw [← hf1]; exact hf_mono le_rfl h1t h1t
    dsimp [f] at hge
    linarith
  · -- Case 0 < t ≤ 1: min t 1 = t, show g(t) = (t - 1)^2 / (2 * t) - klFun t ≥ 0 on (0, 1]
    rw [min_eq_left ht1]
    let g : ℝ → ℝ := fun s => (s - 1) ^ 2 / (2 * s) - klFun s
    let g' : ℝ → ℝ := fun s => 1 / 2 - 1 / (2 * s ^ 2) - Real.log s
    have hg_deriv : ∀ s ∈ Ioc (0 : ℝ) 1, HasDerivAt g (g' s) s := by
      intro s hs
      have hs_ne : s ≠ 0 := hs.1.ne'
      have hrew : ∀ x : ℝ, x ≠ 0 → (x - 1) ^ 2 / (2 * x) = x / 2 - 1 + (1 / 2) * x⁻¹ := by
        intro x hx; field_simp [hx]; ring
      have h1 : HasDerivAt (fun x : ℝ => (x - 1) ^ 2 / (2 * x)) (1 / 2 - 1 / (2 * s ^ 2)) s := by
        have hlin : HasDerivAt (fun x : ℝ => x / 2 - 1 + (1 / 2) * x⁻¹)
            (1 / 2 + (1 / 2) * (-(s ^ 2)⁻¹)) s := by
          have ha : HasDerivAt (fun x : ℝ => x / 2 - 1) (1 / 2) s := by
            simpa using ((hasDerivAt_id s).div_const 2).sub_const 1
          have hb : HasDerivAt (fun x : ℝ => (1 / 2) * x⁻¹) ((1 / 2) * (-(s ^ 2)⁻¹)) s :=
            (hasDerivAt_inv hs_ne).const_mul (1 / 2)
          exact ha.add hb
        have hev : (fun x : ℝ => (x - 1) ^ 2 / (2 * x)) =ᶠ[nhds s]
            fun x : ℝ => x / 2 - 1 + (1 / 2) * x⁻¹ := by
          filter_upwards [eventually_ne_nhds hs_ne] with x hx using hrew x hx
        refine (hlin.congr_of_eventuallyEq hev).congr_deriv ?_
        field_simp [hs_ne]; ring
      have h2 : HasDerivAt klFun (Real.log s) s := hasDerivAt_klFun hs_ne
      exact h1.sub h2
    have hg'_deriv : ∀ s ∈ Ioc (0 : ℝ) 1, HasDerivAt g' ((1 - s ^ 2) / s ^ 3) s := by
      intro s hs
      have hs_ne : s ≠ 0 := hs.1.ne'
      have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s ^ 1) s := hasDerivAt_pow 2 s
      have hinv : HasDerivAt (fun x : ℝ => (x ^ 2)⁻¹) (-(2 * s ^ 1) / (s ^ 2) ^ 2) s :=
        hsq.inv (pow_ne_zero 2 hs_ne)
      have h1 : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) - (1 / 2) * (x ^ 2)⁻¹)
          (-((1 / 2) * (-(2 * s ^ 1) / (s ^ 2) ^ 2))) s :=
        (hinv.const_mul (1 / 2)).const_sub (1 / 2)
      have h1' : HasDerivAt (fun x : ℝ => 1 / 2 - 1 / (2 * x ^ 2)) (1 / s ^ 3) s := by
        have heq : (fun x : ℝ => 1 / 2 - 1 / (2 * x ^ 2)) =
            fun x : ℝ => (1 / 2 : ℝ) - (1 / 2) * (x ^ 2)⁻¹ := by
          funext x; ring
        rw [heq]
        refine h1.congr_deriv ?_
        field_simp [hs_ne]
      have h2 : HasDerivAt Real.log s⁻¹ s := Real.hasDerivAt_log hs_ne
      refine (h1'.sub h2).congr_deriv ?_
      field_simp [hs_ne]
    have hg'_mono : MonotoneOn g' (Ioc (0 : ℝ) 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 1)
        (fun s hs => (hg'_deriv s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hg'_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt) ?_
      intro s hs
      have hs_mem : s ∈ Ioc (0 : ℝ) 1 := interior_subset hs
      rw [(hg'_deriv s hs_mem).deriv]
      have hnum : 0 ≤ 1 - s ^ 2 := by nlinarith [hs_mem.1, hs_mem.2]
      exact div_nonneg hnum (pow_nonneg hs_mem.1.le 3)
    have hg'_1 : g' 1 = 0 := by simp [g']
    have hg_anti : AntitoneOn g (Ioc (0 : ℝ) 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
        (fun s hs => (hg_deriv s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hg_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt) ?_
      intro s hs
      have hs_mem : s ∈ Ioc (0 : ℝ) 1 := interior_subset hs
      rw [(hg_deriv s hs_mem).deriv, ← hg'_1]
      exact hg'_mono hs_mem ⟨zero_lt_one, le_rfl⟩ hs_mem.2
    have hg1 : g 1 = 0 := by simp [g, klFun_one]
    have hge : 0 ≤ g t := by
      rw [← hg1]
      exact hg_anti ⟨ht, ht1⟩ ⟨zero_lt_one, le_rfl⟩ ht1
    dsimp [g] at hge
    linarith

/-- **Lemma 3.3 (Scalar Bregman–KL Bound, eq. (5))**:
For all `u, v > 0`, `0 ≤ B(u, v) ≤ (u - v)^2 / (2 * min u v)`. -/
theorem bregmanDiv_le_sq_div_two_min {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    bregmanDiv u v ≤ (u - v) ^ 2 / (2 * min u v) := by
  rw [bregmanDiv_eq_mul_klFun hv.ne']
  have hkl := klFun_le_sq_div_two_min (div_pos hu hv)
  have hmul := mul_le_mul_of_nonneg_left hkl hv.le
  have hmin : v * min (u / v) 1 = min u v := by
    rw [mul_min_of_nonneg _ _ hv.le, mul_div_cancel₀ u hv.ne', mul_one]
  have hmin_pos : 0 < min u v := lt_min hu hv
  have hmin_div_pos : 0 < min (u / v) 1 := lt_min (div_pos hu hv) zero_lt_one
  have hrhs : v * ((u / v - 1) ^ 2 / (2 * min (u / v) 1)) = (u - v) ^ 2 / (2 * min u v) := by
    rw [← hmin]
    field_simp [hv.ne', hmin_div_pos.ne']
  rwa [hrhs] at hmul

/-- **Lemma 3.3 (Exact Conditional Bregman–KL Decomposition Identity)**:
For any probability measure `p₀` and measurable positive density factors `γ̃, γ : Ω → ℝ` bounded
between `0 < c_lo` and `c_hi`, with `α̃ := ∫ z, γ̃ z ∂p₀`, `α := ∫ z, γ z ∂p₀`,
`μ̃ := p₀.withDensity (ofReal ∘ (γ̃ / α̃))`, and `μ := p₀.withDensity (ofReal ∘ (γ / α))`:
1. `IsProbabilityMeasure μ̃` and `IsProbabilityMeasure μ`
2. `klDiv μ̃ μ ≠ ⊤`
3. **Exact identity**: `α̃ * (klDiv μ̃ μ).toReal = (∫ z, bregmanDiv (γ̃ z) (γ z) ∂p₀) - bregmanDiv α̃ α`. -/
theorem conditional_bregman_kl_identity {Ω : Type*} [MeasurableSpace Ω]
    (p₀ : Measure Ω) [IsProbabilityMeasure p₀]
    {γt γ : Ω → ℝ} {c_lo c_hi : ℝ} (hc_lo : 0 < c_lo)
    (hγt_m : Measurable γt) (hγ_m : Measurable γ)
    (hγt_b : ∀ z, c_lo ≤ γt z ∧ γt z ≤ c_hi)
    (hγ_b : ∀ z, c_lo ≤ γ z ∧ γ z ≤ c_hi) :
    let αt := ∫ z, γt z ∂p₀
    let α := ∫ z, γ z ∂p₀
    let μt := p₀.withDensity (fun z => ENNReal.ofReal (γt z / αt))
    let μ := p₀.withDensity (fun z => ENNReal.ofReal (γ z / α))
    IsProbabilityMeasure μt ∧ IsProbabilityMeasure μ ∧ klDiv μt μ ≠ ⊤ ∧
      αt * (klDiv μt μ).toReal = (∫ z, bregmanDiv (γt z) (γ z) ∂p₀) - bregmanDiv αt α := by
  intro αt α μt μ
  have hne : Nonempty Ω := by
    by_contra h
    have : IsEmpty Ω := not_nonempty_iff.mp h
    have h1 := measure_univ (μ := p₀)
    rw [Set.univ_eq_empty_iff.mpr inferInstance, measure_empty] at h1
    exact zero_ne_one h1
  have hc_hi : c_lo ≤ c_hi := le_trans (hγt_b (Classical.arbitrary Ω)).1 (hγt_b (Classical.arbitrary Ω)).2
  have hc_hi_pos : 0 < c_hi := lt_of_lt_of_le hc_lo hc_hi
  have hγt_int : Integrable γt p₀ := Integrable.of_bound hγt_m.aestronglyMeasurable c_hi
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (le_trans hc_lo.le (hγt_b z).1)]; exact (hγt_b z).2)
  have hγ_int : Integrable γ p₀ := Integrable.of_bound hγ_m.aestronglyMeasurable c_hi
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (le_trans hc_lo.le (hγ_b z).1)]; exact (hγ_b z).2)
  have hαt_ge : c_lo ≤ αt := by
    calc c_lo = ∫ _z, c_lo ∂p₀ := by simp
      _ ≤ ∫ z, γt z ∂p₀ := integral_mono (integrable_const c_lo) hγt_int (fun z => (hγt_b z).1)
  have hα_ge : c_lo ≤ α := by
    calc c_lo = ∫ _z, c_lo ∂p₀ := by simp
      _ ≤ ∫ z, γ z ∂p₀ := integral_mono (integrable_const c_lo) hγ_int (fun z => (hγ_b z).1)
  have hαt_pos : 0 < αt := lt_of_lt_of_le hc_lo hαt_ge
  have hα_pos : 0 < α := lt_of_lt_of_le hc_lo hα_ge
  have hμt_prob : IsProbabilityMeasure μt := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal (hγt_int.div_const αt)
          (ae_of_all _ fun z => div_nonneg (le_trans hc_lo.le (hγt_b z).1) hαt_pos.le),
        integral_div, div_self hαt_pos.ne', ENNReal.ofReal_one]
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal (hγ_int.div_const α)
          (ae_of_all _ fun z => div_nonneg (le_trans hc_lo.le (hγ_b z).1) hα_pos.le),
        integral_div, div_self hα_pos.ne', ENNReal.ofReal_one]
  -- Ratio density of μt wrt μ
  let ratio : Ω → ℝ := fun z => (γt z / αt) / (γ z / α)
  have hratio_m : Measurable ratio := (hγt_m.div_const αt).div (hγ_m.div_const α)
  have hratio_pos : ∀ z, 0 < ratio z := fun z =>
    div_pos (div_pos (lt_of_lt_of_le hc_lo (hγt_b z).1) hαt_pos)
      (div_pos (lt_of_lt_of_le hc_lo (hγ_b z).1) hα_pos)
  have hratio_le : ∀ z, ratio z ≤ (c_hi / αt) / (c_lo / α) := fun z =>
    div_le_div₀ (div_nonneg hc_hi_pos.le hαt_pos.le)
      (div_le_div_of_nonneg_right (hγt_b z).2 hαt_pos.le)
      (div_pos hc_lo hα_pos)
      (div_le_div_of_nonneg_right (hγ_b z).1 hα_pos.le)
  have hratio_ge : ∀ z, (c_lo / αt) / (c_hi / α) ≤ ratio z := fun z =>
    div_le_div₀ (div_nonneg (le_trans hc_lo.le (hγt_b z).1) hαt_pos.le)
      (div_le_div_of_nonneg_right (hγt_b z).1 hαt_pos.le)
      (div_pos (lt_of_lt_of_le hc_lo (hγ_b z).1) hα_pos)
      (div_le_div_of_nonneg_right (hγ_b z).2 hα_pos.le)
  have hμt_eq_wd : μt = μ.withDensity (fun z => ENNReal.ofReal (ratio z)) := by
    ext s hs
    rw [withDensity_apply _ hs, withDensity_apply _ hs,
        setLIntegral_withDensity_eq_setLIntegral_mul _ (hγ_m.div_const α).ennreal_ofReal
          hratio_m.ennreal_ofReal hs]
    refine setLIntegral_congr_fun hs fun z _ => ?_
    dsimp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (div_nonneg (le_trans hc_lo.le (hγ_b z).1) hα_pos.le)]
    congr 1
    have hγ_ne : γ z / α ≠ 0 := (div_pos (lt_of_lt_of_le hc_lo (hγ_b z).1) hα_pos).ne'
    dsimp [ratio]
    exact (mul_div_cancel₀ _ hγ_ne).symm
  have hac : μt ≪ μ := by
    rw [hμt_eq_wd]; exact withDensity_absolutelyContinuous _ _
  have hrn : μt.rnDeriv μ =ᵐ[μ] fun z => ENNReal.ofReal (ratio z) := by
    rw [hμt_eq_wd]; exact Measure.rnDeriv_withDensity μ hratio_m.ennreal_ofReal
  -- Integrability of klFun ∘ ratio wrt μ (hence klDiv μt μ ≠ ⊤)
  set R_hi : ℝ := (c_hi / αt) / (c_lo / α)
  set R_lo : ℝ := (c_lo / αt) / (c_hi / α)
  have hR_lo_pos : 0 < R_lo := div_pos (div_pos hc_lo hαt_pos) (div_pos hc_hi_pos hα_pos)
  have hR_hi_pos : 0 < R_hi := div_pos (div_pos hc_hi_pos hαt_pos) (div_pos hc_lo hα_pos)
  have hklFun_bound : ∀ z, klFun (ratio z) ≤ R_hi * |Real.log R_hi| + R_hi * |Real.log R_lo| + 1 := by
    intro z
    unfold klFun
    have hlog_le : Real.log (ratio z) ≤ Real.log R_hi :=
      Real.log_le_log (hratio_pos z) (hratio_le z)
    have hlog_abs : Real.log (ratio z) ≤ |Real.log R_hi| + |Real.log R_lo| := by
      linarith [le_abs_self (Real.log R_hi), abs_nonneg (Real.log R_lo)]
    have hmul : ratio z * Real.log (ratio z) ≤ R_hi * (|Real.log R_hi| + |Real.log R_lo|) := by
      have h1 : ratio z * Real.log (ratio z) ≤ ratio z * (|Real.log R_hi| + |Real.log R_lo|) :=
        mul_le_mul_of_nonneg_left hlog_abs (hratio_pos z).le
      have h2 : ratio z * (|Real.log R_hi| + |Real.log R_lo|) ≤
          R_hi * (|Real.log R_hi| + |Real.log R_lo|) :=
        mul_le_mul_of_nonneg_right (hratio_le z) (by positivity)
      linarith
    linarith [hratio_pos z]
  have hint_kl_ratio : Integrable (fun z => klFun (ratio z)) μ := by
    refine Integrable.of_bound
      (stronglyMeasurable_klFun.comp_measurable hratio_m).aestronglyMeasurable
      (R_hi * |Real.log R_hi| + R_hi * |Real.log R_lo| + 1) (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (klFun_nonneg (hratio_pos z).le)]
    exact hklFun_bound z
  have hint_kl_rn : Integrable (fun z => klFun (μt.rnDeriv μ z).toReal) μ := by
    refine hint_kl_ratio.congr ?_
    filter_upwards [hrn] with z hz
    rw [hz, ENNReal.toReal_ofReal (hratio_pos z).le]
  have hint_llr : Integrable (llr μt μ) μt := (integrable_klFun_rnDeriv_iff hac).mp hint_kl_rn
  have hkl_ne_top : klDiv μt μ ≠ ⊤ := klDiv_ne_top_iff.mpr ⟨hac, hint_llr⟩
  -- Compute (klDiv μt μ).toReal = ∫ (γ z / α) * klFun (ratio z) ∂p₀
  have hkl_toReal : (klDiv μt μ).toReal = ∫ z, (γ z / α) * klFun (ratio z) ∂p₀ := by
    rw [toReal_klDiv_eq_integral_klFun hac]
    have heq_μ : ∫ z, klFun (μt.rnDeriv μ z).toReal ∂μ = ∫ z, klFun (ratio z) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hrn] with z hz
      rw [hz, ENNReal.toReal_ofReal (hratio_pos z).le]
    rw [heq_μ]
    have hwd_int := integral_withDensity_eq_integral_toReal_smul (μ := p₀)
      (hγ_m.div_const α).ennreal_ofReal (ae_of_all p₀ fun _ => ENNReal.ofReal_lt_top)
      (g := fun z => klFun (ratio z))
    rw [hwd_int]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (div_nonneg (le_trans hc_lo.le (hγ_b z).1) hα_pos.le), smul_eq_mul]
  -- Pointwise algebraic identity
  have hpt_id : ∀ z,
      αt * ((γ z / α) * klFun (ratio z)) =
        (bregmanDiv (γt z) (γ z) - γt z * Real.log (αt / α)) + ((αt / α) * γ z - γ z) := by
    intro z
    have hγt_pos : 0 < γt z := lt_of_lt_of_le hc_lo (hγt_b z).1
    have hγ_pos : 0 < γ z := lt_of_lt_of_le hc_lo (hγ_b z).1
    have hlog_eq : Real.log (ratio z) = Real.log (γt z / γ z) - Real.log (αt / α) := by
      have hrew : ratio z = (γt z / γ z) / (αt / α) := by
        dsimp [ratio]; field_simp [hαt_pos.ne', hα_pos.ne', hγ_pos.ne']
      rw [hrew, Real.log_div (div_pos hγt_pos hγ_pos).ne' (div_pos hαt_pos hα_pos).ne']
    unfold klFun bregmanDiv
    rw [hlog_eq]
    have hcancel : αt * ((γ z / α) * ratio z) = γt z := by
      dsimp [ratio]; field_simp [hαt_pos.ne', hα_pos.ne', hγ_pos.ne']
    calc αt * ((γ z / α) * (ratio z * (Real.log (γt z / γ z) - Real.log (αt / α)) + 1 - ratio z))
        = (αt * ((γ z / α) * ratio z)) * (Real.log (γt z / γ z) - Real.log (αt / α)) +
            αt * (γ z / α) - αt * ((γ z / α) * ratio z) := by ring
      _ = γt z * (Real.log (γt z / γ z) - Real.log (αt / α)) + αt * (γ z / α) - γt z := by
            rw [hcancel]
      _ = ((γt z * Real.log (γt z / γ z) - γt z + γ z) - γt z * Real.log (αt / α)) +
            ((αt / α) * γ z - γ z) := by ring
  have hB_int : Integrable (fun z => bregmanDiv (γt z) (γ z)) p₀ := by
    have hB_m : Measurable (fun z => bregmanDiv (γt z) (γ z)) :=
      (hγt_m.mul (Real.measurable_log.comp (hγt_m.div hγ_m))).sub hγt_m |>.add hγ_m
    refine Integrable.of_bound hB_m.aestronglyMeasurable ((c_hi - c_lo) ^ 2 / (2 * c_lo))
      (ae_of_all _ fun z => ?_)
    have hγt_pos : 0 < γt z := lt_of_lt_of_le hc_lo (hγt_b z).1
    have hγ_pos : 0 < γ z := lt_of_lt_of_le hc_lo (hγ_b z).1
    rw [Real.norm_eq_abs, abs_of_nonneg (bregmanDiv_nonneg hγt_pos hγ_pos)]
    calc bregmanDiv (γt z) (γ z)
        ≤ (γt z - γ z) ^ 2 / (2 * min (γt z) (γ z)) := bregmanDiv_le_sq_div_two_min hγt_pos hγ_pos
      _ ≤ (c_hi - c_lo) ^ 2 / (2 * c_lo) := by
          refine div_le_div₀ (sq_nonneg _) ?_ (by positivity) ?_
          · have h1 : γt z - γ z ≤ c_hi - c_lo := by linarith [(hγt_b z).2, (hγ_b z).1]
            have h2 : -(c_hi - c_lo) ≤ γt z - γ z := by linarith [(hγt_b z).1, (hγ_b z).2]
            nlinarith
          · have : c_lo ≤ min (γt z) (γ z) := le_min (hγt_b z).1 (hγ_b z).1
            linarith
  have hid : αt * (klDiv μt μ).toReal = (∫ z, bregmanDiv (γt z) (γ z) ∂p₀) - bregmanDiv αt α := by
    rw [hkl_toReal, ← integral_const_mul]
    simp_rw [hpt_id]
    have hterm1 : Integrable (fun z => γt z * Real.log (αt / α)) p₀ := hγt_int.mul_const _
    have hterm2 : Integrable (fun z => (αt / α) * γ z - γ z) p₀ := (hγ_int.const_mul _).sub hγ_int
    have hterm0 : Integrable (fun z => bregmanDiv (γt z) (γ z) - γt z * Real.log (αt / α)) p₀ :=
      hB_int.sub hterm1
    rw [integral_add hterm0 hterm2, integral_sub hB_int hterm1,
        integral_mul_const, integral_sub (hγ_int.const_mul _) hγ_int, integral_const_mul]
    change (∫ z, bregmanDiv (γt z) (γ z) ∂p₀) - αt * Real.log (αt / α) + ((αt / α) * α - α) =
      (∫ z, bregmanDiv (γt z) (γ z) ∂p₀) - (αt * Real.log (αt / α) - αt + α)
    rw [div_mul_cancel₀ _ hα_pos.ne']
    ring
  exact ⟨hμt_prob, hμ_prob, hkl_ne_top, hid⟩

/-- **Lemma 3.3 (Conditional Bregman–KL Elimination Inequality, eq. (6))**:
Dropping the nonnegative denominator perturbation `-B(αt, α) ≤ 0` and bounding `B(γt, γ)` gives:
`(klDiv μt μ).toReal ≤ (1 / (2 * αt)) * ∫ z, (γt z - γ z) ^ 2 / min (γt z) (γ z) ∂p₀`. -/
theorem conditional_bregman_kl_elimination {Ω : Type*} [MeasurableSpace Ω]
    (p₀ : Measure Ω) [IsProbabilityMeasure p₀]
    {γt γ : Ω → ℝ} {c_lo c_hi : ℝ} (hc_lo : 0 < c_lo)
    (hγt_m : Measurable γt) (hγ_m : Measurable γ)
    (hγt_b : ∀ z, c_lo ≤ γt z ∧ γt z ≤ c_hi)
    (hγ_b : ∀ z, c_lo ≤ γ z ∧ γ z ≤ c_hi) :
    let αt := ∫ z, γt z ∂p₀
    let α := ∫ z, γ z ∂p₀
    let μt := p₀.withDensity (fun z => ENNReal.ofReal (γt z / αt))
    let μ := p₀.withDensity (fun z => ENNReal.ofReal (γ z / α))
    (klDiv μt μ).toReal ≤
      (1 / (2 * αt)) * ∫ z, (γt z - γ z) ^ 2 / min (γt z) (γ z) ∂p₀ := by
  intro αt α μt μ
  obtain ⟨_, _, _, hid⟩ := conditional_bregman_kl_identity p₀ hc_lo hγt_m hγ_m hγt_b hγ_b
  have hne : Nonempty Ω := by
    by_contra h
    have : IsEmpty Ω := not_nonempty_iff.mp h
    have h1 := measure_univ (μ := p₀)
    rw [Set.univ_eq_empty_iff.mpr inferInstance, measure_empty] at h1
    exact zero_ne_one h1
  have hc_hi : c_lo ≤ c_hi := le_trans (hγt_b (Classical.arbitrary Ω)).1 (hγt_b (Classical.arbitrary Ω)).2
  have hγt_int : Integrable γt p₀ := Integrable.of_bound hγt_m.aestronglyMeasurable c_hi
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (le_trans hc_lo.le (hγt_b z).1)]; exact (hγt_b z).2)
  have hγ_int : Integrable γ p₀ := Integrable.of_bound hγ_m.aestronglyMeasurable c_hi
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (le_trans hc_lo.le (hγ_b z).1)]; exact (hγ_b z).2)
  have hαt_pos : 0 < αt := lt_of_lt_of_le hc_lo <| by
    calc c_lo = ∫ _z, c_lo ∂p₀ := by simp
      _ ≤ ∫ z, γt z ∂p₀ := integral_mono (integrable_const c_lo) hγt_int (fun z => (hγt_b z).1)
  have hα_pos : 0 < α := lt_of_lt_of_le hc_lo <| by
    calc c_lo = ∫ _z, c_lo ∂p₀ := by simp
      _ ≤ ∫ z, γ z ∂p₀ := integral_mono (integrable_const c_lo) hγ_int (fun z => (hγ_b z).1)
  have hBα_nn : 0 ≤ bregmanDiv αt α := bregmanDiv_nonneg hαt_pos hα_pos
  have hB_int : Integrable (fun z => bregmanDiv (γt z) (γ z)) p₀ := by
    have hB_m : Measurable (fun z => bregmanDiv (γt z) (γ z)) :=
      (hγt_m.mul (Real.measurable_log.comp (hγt_m.div hγ_m))).sub hγt_m |>.add hγ_m
    refine Integrable.of_bound hB_m.aestronglyMeasurable ((c_hi - c_lo) ^ 2 / (2 * c_lo))
      (ae_of_all _ fun z => ?_)
    have hγt_pos : 0 < γt z := lt_of_lt_of_le hc_lo (hγt_b z).1
    have hγ_pos : 0 < γ z := lt_of_lt_of_le hc_lo (hγ_b z).1
    rw [Real.norm_eq_abs, abs_of_nonneg (bregmanDiv_nonneg hγt_pos hγ_pos)]
    calc bregmanDiv (γt z) (γ z)
        ≤ (γt z - γ z) ^ 2 / (2 * min (γt z) (γ z)) := bregmanDiv_le_sq_div_two_min hγt_pos hγ_pos
      _ ≤ (c_hi - c_lo) ^ 2 / (2 * c_lo) := by
          refine div_le_div₀ (sq_nonneg _) ?_ (by positivity) ?_
          · have h1 : γt z - γ z ≤ c_hi - c_lo := by linarith [(hγt_b z).2, (hγ_b z).1]
            have h2 : -(c_hi - c_lo) ≤ γt z - γ z := by linarith [(hγt_b z).1, (hγ_b z).2]
            nlinarith
          · linarith [le_min (hγt_b z).1 (hγ_b z).1]
  have hsq_int : Integrable (fun z => (γt z - γ z) ^ 2 / (2 * min (γt z) (γ z))) p₀ := by
    have hm : Measurable (fun z => (γt z - γ z) ^ 2 / (2 * min (γt z) (γ z))) :=
      ((hγt_m.sub hγ_m).pow_const 2).div (measurable_const.mul (hγt_m.min hγ_m))
    refine Integrable.of_bound hm.aestronglyMeasurable ((c_hi - c_lo) ^ 2 / (2 * c_lo))
      (ae_of_all _ fun z => ?_)
    have hmin_ge : c_lo ≤ min (γt z) (γ z) := le_min (hγt_b z).1 (hγ_b z).1
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (by linarith))]
    refine div_le_div₀ (sq_nonneg _) ?_ (by positivity) (by linarith)
    have h1 : γt z - γ z ≤ c_hi - c_lo := by linarith [(hγt_b z).2, (hγ_b z).1]
    have h2 : -(c_hi - c_lo) ≤ γt z - γ z := by linarith [(hγt_b z).1, (hγ_b z).2]
    nlinarith
  have hstep : αt * (klDiv μt μ).toReal ≤ ∫ z, (γt z - γ z) ^ 2 / (2 * min (γt z) (γ z)) ∂p₀ := by
    calc αt * (klDiv μt μ).toReal
        = (∫ z, bregmanDiv (γt z) (γ z) ∂p₀) - bregmanDiv αt α := hid
      _ ≤ ∫ z, bregmanDiv (γt z) (γ z) ∂p₀ := by linarith
      _ ≤ ∫ z, (γt z - γ z) ^ 2 / (2 * min (γt z) (γ z)) ∂p₀ :=
          integral_mono hB_int hsq_int fun z =>
            bregmanDiv_le_sq_div_two_min (lt_of_lt_of_le hc_lo (hγt_b z).1)
              (lt_of_lt_of_le hc_lo (hγ_b z).1)
  have hpull : ∫ z, (γt z - γ z) ^ 2 / (2 * min (γt z) (γ z)) ∂p₀ =
      (1 / 2) * ∫ z, (γt z - γ z) ^ 2 / min (γt z) (γ z) ∂p₀ := by
    rw [← integral_const_mul]
    congr 1; funext z; ring
  rw [hpull] at hstep
  have hdiv := div_le_div_of_nonneg_right hstep hαt_pos.le
  rw [mul_div_cancel_left₀ _ hαt_pos.ne'] at hdiv
  calc (klDiv μt μ).toReal
      ≤ ((1 / 2) * ∫ z, (γt z - γ z) ^ 2 / min (γt z) (γ z) ∂p₀) / αt := hdiv
    _ = (1 / (2 * αt)) * ∫ z, (γt z - γ z) ^ 2 / min (γt z) (γ z) ∂p₀ := by ring

/-- **Lemma 3.3 (`lem:bregman`, Unbounded Extended-Real Conditional Bregman–KL Elimination)**:
For ANY probability measure `p₀` and arbitrary measurable strictly positive integrable densities
`γ̃, γ : Ω → ℝ` (with NO uniform lower or upper bounds, allowing infinite KL or infinite RHS),
with `α̃ := ∫ z, γ̃ z ∂p₀`, `α := ∫ z, γ z ∂p₀`,
`μ̃ := p₀.withDensity (ofReal ∘ (γ̃ / α̃))`, and `μ := p₀.withDensity (ofReal ∘ (γ / α))`:
1. `IsProbabilityMeasure μ̃` and `IsProbabilityMeasure μ`;
2. `klDiv μ̃ μ ≤ ENNReal.ofReal (1 / (2 * α̃)) * ∫⁻ z, ENNReal.ofReal ((γ̃ z - γ z) ^ 2 / min (γ̃ z) (γ z)) ∂p₀`. -/
theorem conditional_bregman_kl_elimination_ennreal {Ω : Type*} [MeasurableSpace Ω]
    (p₀ : Measure Ω) [IsProbabilityMeasure p₀]
    {γt γ : Ω → ℝ}
    (hγt_m : Measurable γt) (hγ_m : Measurable γ)
    (hγt_pos : ∀ z, 0 < γt z) (hγ_pos : ∀ z, 0 < γ z)
    (hγt_int : Integrable γt p₀) (hγ_int : Integrable γ p₀) :
    let αt := ∫ z, γt z ∂p₀
    let α := ∫ z, γ z ∂p₀
    let μt := p₀.withDensity (fun z => ENNReal.ofReal (γt z / αt))
    let μ := p₀.withDensity (fun z => ENNReal.ofReal (γ z / α))
    IsProbabilityMeasure μt ∧ IsProbabilityMeasure μ ∧
      klDiv μt μ ≤
        ENNReal.ofReal (1 / (2 * αt)) *
          ∫⁻ z, ENNReal.ofReal ((γt z - γ z) ^ 2 / min (γt z) (γ z)) ∂p₀ := by
  intro αt α μt μ
  have hαt_pos : 0 < αt := by
    have hsupp : Function.support (fun z => ENNReal.ofReal (γt z)) = Set.univ := by
      ext z; simp [hγt_pos z]
    have hlint : 0 < ∫⁻ z, ENNReal.ofReal (γt z) ∂p₀ :=
      (lintegral_pos_iff_support hγt_m.ennreal_ofReal).mpr (by rw [hsupp, measure_univ]; exact zero_lt_one)
    rw [← ofReal_integral_eq_lintegral_ofReal hγt_int (ae_of_all _ fun z => (hγt_pos z).le)] at hlint
    exact ENNReal.ofReal_pos.mp hlint
  have hα_pos : 0 < α := by
    have hsupp : Function.support (fun z => ENNReal.ofReal (γ z)) = Set.univ := by
      ext z; simp [hγ_pos z]
    have hlint : 0 < ∫⁻ z, ENNReal.ofReal (γ z) ∂p₀ :=
      (lintegral_pos_iff_support hγ_m.ennreal_ofReal).mpr (by rw [hsupp, measure_univ]; exact zero_lt_one)
    rw [← ofReal_integral_eq_lintegral_ofReal hγ_int (ae_of_all _ fun z => (hγ_pos z).le)] at hlint
    exact ENNReal.ofReal_pos.mp hlint
  have hμt_prob : IsProbabilityMeasure μt := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal (hγt_int.div_const αt)
          (ae_of_all _ fun z => div_nonneg (hγt_pos z).le hαt_pos.le),
        integral_div, div_self hαt_pos.ne', ENNReal.ofReal_one]
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal (hγ_int.div_const α)
          (ae_of_all _ fun z => div_nonneg (hγ_pos z).le hα_pos.le),
        integral_div, div_self hα_pos.ne', ENNReal.ofReal_one]
  refine ⟨hμt_prob, hμ_prob, ?_⟩
  let q : Ω → ℝ := fun z => (γt z - γ z) ^ 2 / min (γt z) (γ z)
  have hq_m : Measurable q := ((hγt_m.sub hγ_m).pow_const 2).div (hγt_m.min hγ_m)
  have hq_nn : ∀ z, 0 ≤ q z := fun z => div_nonneg (sq_nonneg _) (lt_min (hγt_pos z) (hγ_pos z)).le
  by_cases htop : ∫⁻ z, ENNReal.ofReal (q z) ∂p₀ = ⊤
  · change klDiv μt μ ≤ ENNReal.ofReal (1 / (2 * αt)) * ∫⁻ z, ENNReal.ofReal (q z) ∂p₀
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
    exact le_top
  · -- Finite RHS case: derive Integrable q p₀, finite KL, and exact Bregman-KL elimination
    have hq_int : Integrable q p₀ := by
      refine ⟨hq_m.aestronglyMeasurable, ?_⟩
      change ∫⁻ z, ‖q z‖ₑ ∂p₀ < ⊤
      have heq : (fun z => (‖q z‖ₑ : ℝ≥0∞)) = fun z => ENNReal.ofReal (q z) := by
        funext z
        rw [Real.eNorm_eq_ofReal (hq_nn z)]
      rw [heq]
      exact lt_top_iff_ne_top.mpr htop
    let ratio : Ω → ℝ := fun z => (γt z / αt) / (γ z / α)
    have hratio_m : Measurable ratio := (hγt_m.div_const αt).div (hγ_m.div_const α)
    have hratio_pos : ∀ z, 0 < ratio z := fun z =>
      div_pos (div_pos (hγt_pos z) hαt_pos) (div_pos (hγ_pos z) hα_pos)
    have hμt_eq_wd : μt = μ.withDensity (fun z => ENNReal.ofReal (ratio z)) := by
      ext s hs
      rw [withDensity_apply _ hs, withDensity_apply _ hs,
          setLIntegral_withDensity_eq_setLIntegral_mul _ (hγ_m.div_const α).ennreal_ofReal
            hratio_m.ennreal_ofReal hs]
      refine setLIntegral_congr_fun hs fun z _ => ?_
      dsimp only [Pi.mul_apply]
      rw [← ENNReal.ofReal_mul (div_nonneg (hγ_pos z).le hα_pos.le)]
      congr 1
      have hγ_ne : γ z / α ≠ 0 := (div_pos (hγ_pos z) hα_pos).ne'
      dsimp [ratio]
      exact (mul_div_cancel₀ _ hγ_ne).symm
    have hac : μt ≪ μ := by
      rw [hμt_eq_wd]; exact withDensity_absolutelyContinuous _ _
    have hrn : μt.rnDeriv μ =ᵐ[μ] fun z => ENNReal.ofReal (ratio z) := by
      rw [hμt_eq_wd]; exact Measure.rnDeriv_withDensity μ hratio_m.ennreal_ofReal
    have hB_m : Measurable (fun z => bregmanDiv (γt z) (γ z)) :=
      (hγt_m.mul (Real.measurable_log.comp (hγt_m.div hγ_m))).sub hγt_m |>.add hγ_m
    have hB_int : Integrable (fun z => bregmanDiv (γt z) (γ z)) p₀ := by
      refine Integrable.mono' (hq_int.const_mul (1 / 2 : ℝ)) hB_m.aestronglyMeasurable
        (ae_of_all _ fun z => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (bregmanDiv_nonneg (hγt_pos z) (hγ_pos z))]
      have hb := bregmanDiv_le_sq_div_two_min (hγt_pos z) (hγ_pos z)
      have hr : (1 / 2 : ℝ) * q z = (γt z - γ z) ^ 2 / (2 * min (γt z) (γ z)) := by
        dsimp [q]; ring
      linarith
    have hpt_id : ∀ z,
        αt * ((γ z / α) * klFun (ratio z)) =
          (bregmanDiv (γt z) (γ z) - γt z * Real.log (αt / α)) + ((αt / α) * γ z - γ z) := by
      intro z
      have hlog_eq : Real.log (ratio z) = Real.log (γt z / γ z) - Real.log (αt / α) := by
        have hrew : ratio z = (γt z / γ z) / (αt / α) := by
          dsimp [ratio]; field_simp [hαt_pos.ne', hα_pos.ne', (hγ_pos z).ne']
        rw [hrew, Real.log_div (div_pos (hγt_pos z) (hγ_pos z)).ne' (div_pos hαt_pos hα_pos).ne']
      unfold klFun bregmanDiv
      rw [hlog_eq]
      have hcancel : αt * ((γ z / α) * ratio z) = γt z := by
        dsimp [ratio]; field_simp [hαt_pos.ne', hα_pos.ne', (hγ_pos z).ne']
      calc αt * ((γ z / α) * (ratio z * (Real.log (γt z / γ z) - Real.log (αt / α)) + 1 - ratio z))
          = (αt * ((γ z / α) * ratio z)) * (Real.log (γt z / γ z) - Real.log (αt / α)) +
              αt * (γ z / α) - αt * ((γ z / α) * ratio z) := by ring
        _ = γt z * (Real.log (γt z / γ z) - Real.log (αt / α)) + αt * (γ z / α) - γt z := by
              rw [hcancel]
        _ = ((γt z * Real.log (γt z / γ z) - γt z + γ z) - γt z * Real.log (αt / α)) +
              ((αt / α) * γ z - γ z) := by ring
    have hterm1 : Integrable (fun z => γt z * Real.log (αt / α)) p₀ := hγt_int.mul_const _
    have hterm2 : Integrable (fun z => (αt / α) * γ z - γ z) p₀ := (hγ_int.const_mul _).sub hγ_int
    have hterm0 : Integrable (fun z => bregmanDiv (γt z) (γ z) - γt z * Real.log (αt / α)) p₀ :=
      hB_int.sub hterm1
    have hrhs_int : Integrable (fun z => αt * ((γ z / α) * klFun (ratio z))) p₀ := by
      have heq : (fun z => αt * ((γ z / α) * klFun (ratio z))) =
          fun z => (bregmanDiv (γt z) (γ z) - γt z * Real.log (αt / α)) + ((αt / α) * γ z - γ z) :=
        funext hpt_id
      rw [heq]; exact hterm0.add hterm2
    have hprod_int : Integrable (fun z => (γ z / α) * klFun (ratio z)) p₀ := by
      have h1 := hrhs_int.const_mul αt⁻¹
      have heq : (fun z => αt⁻¹ * (αt * ((γ z / α) * klFun (ratio z)))) =
          fun z => (γ z / α) * klFun (ratio z) := by
        funext z; field_simp [hαt_pos.ne']
      rwa [heq] at h1
    have hint_kl_ratio : Integrable (fun z => klFun (ratio z)) μ := by
      refine ⟨(stronglyMeasurable_klFun.comp_measurable hratio_m).aestronglyMeasurable, ?_⟩
      change ∫⁻ z, ‖klFun (ratio z)‖ₑ ∂μ < ⊤
      have h1 : (fun z => (‖klFun (ratio z)‖ₑ : ℝ≥0∞)) = fun z => ENNReal.ofReal (klFun (ratio z)) := by
        funext z; exact Real.eNorm_eq_ofReal (klFun_nonneg (hratio_pos z).le)
      have hkl_ofReal_m : Measurable (fun z => ENNReal.ofReal (klFun (ratio z))) :=
        (stronglyMeasurable_klFun.comp_measurable hratio_m).measurable.ennreal_ofReal
      rw [h1]
      dsimp only [μ]
      rw [lintegral_withDensity_eq_lintegral_mul p₀ (hγ_m.div_const α).ennreal_ofReal hkl_ofReal_m]
      have h2 : (fun z => ENNReal.ofReal (γ z / α) * ENNReal.ofReal (klFun (ratio z))) =
          fun z => ENNReal.ofReal ((γ z / α) * klFun (ratio z)) := by
        funext z; rw [← ENNReal.ofReal_mul (div_nonneg (hγ_pos z).le hα_pos.le)]
      change ∫⁻ z, ENNReal.ofReal (γ z / α) * ENNReal.ofReal (klFun (ratio z)) ∂p₀ < ⊤
      rw [h2, ← ofReal_integral_eq_lintegral_ofReal hprod_int
            (ae_of_all _ fun z => mul_nonneg (div_nonneg (hγ_pos z).le hα_pos.le)
              (klFun_nonneg (hratio_pos z).le))]
      exact ENNReal.ofReal_lt_top
    have hint_kl_rn : Integrable (fun z => klFun (μt.rnDeriv μ z).toReal) μ := by
      refine hint_kl_ratio.congr ?_
      filter_upwards [hrn] with z hz
      rw [hz, ENNReal.toReal_ofReal (hratio_pos z).le]
    have hint_llr : Integrable (llr μt μ) μt := (integrable_klFun_rnDeriv_iff hac).mp hint_kl_rn
    have hkl_ne_top : klDiv μt μ ≠ ⊤ := klDiv_ne_top_iff.mpr ⟨hac, hint_llr⟩
    have hkl_toReal : (klDiv μt μ).toReal = ∫ z, (γ z / α) * klFun (ratio z) ∂p₀ := by
      rw [toReal_klDiv_eq_integral_klFun hac]
      have heq_μ : ∫ z, klFun (μt.rnDeriv μ z).toReal ∂μ = ∫ z, klFun (ratio z) ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hrn] with z hz
        rw [hz, ENNReal.toReal_ofReal (hratio_pos z).le]
      rw [heq_μ]
      have hwd_int := integral_withDensity_eq_integral_toReal_smul (μ := p₀)
        (hγ_m.div_const α).ennreal_ofReal (ae_of_all p₀ fun _ => ENNReal.ofReal_lt_top)
        (g := fun z => klFun (ratio z))
      rw [hwd_int]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (div_nonneg (hγ_pos z).le hα_pos.le), smul_eq_mul]
    have hid : αt * (klDiv μt μ).toReal = (∫ z, bregmanDiv (γt z) (γ z) ∂p₀) - bregmanDiv αt α := by
      rw [hkl_toReal, ← integral_const_mul]
      simp_rw [hpt_id]
      rw [integral_add hterm0 hterm2, integral_sub hB_int hterm1,
          integral_mul_const, integral_sub (hγ_int.const_mul _) hγ_int, integral_const_mul]
      change (∫ z, bregmanDiv (γt z) (γ z) ∂p₀) - αt * Real.log (αt / α) + ((αt / α) * α - α) =
        (∫ z, bregmanDiv (γt z) (γ z) ∂p₀) - (αt * Real.log (αt / α) - αt + α)
      rw [div_mul_cancel₀ _ hα_pos.ne']
      ring
    have hBα_nn : 0 ≤ bregmanDiv αt α := bregmanDiv_nonneg hαt_pos hα_pos
    have hstep : αt * (klDiv μt μ).toReal ≤ (1 / 2 : ℝ) * ∫ z, q z ∂p₀ := by
      calc αt * (klDiv μt μ).toReal
          = (∫ z, bregmanDiv (γt z) (γ z) ∂p₀) - bregmanDiv αt α := hid
        _ ≤ ∫ z, bregmanDiv (γt z) (γ z) ∂p₀ := by linarith
        _ ≤ ∫ z, (1 / 2 : ℝ) * q z ∂p₀ := integral_mono hB_int (hq_int.const_mul _) fun z => by
              have hb := bregmanDiv_le_sq_div_two_min (hγt_pos z) (hγ_pos z)
              have hr : (1 / 2 : ℝ) * q z = (γt z - γ z) ^ 2 / (2 * min (γt z) (γ z)) := by
                dsimp [q]; ring
              linarith
        _ = (1 / 2 : ℝ) * ∫ z, q z ∂p₀ := integral_const_mul _ _
    have hreal_le : (klDiv μt μ).toReal ≤ (1 / (2 * αt)) * ∫ z, q z ∂p₀ := by
      have hdiv := div_le_div_of_nonneg_right hstep hαt_pos.le
      rw [mul_div_cancel_left₀ _ hαt_pos.ne'] at hdiv
      calc (klDiv μt μ).toReal
          ≤ ((1 / 2 : ℝ) * ∫ z, q z ∂p₀) / αt := hdiv
        _ = (1 / (2 * αt)) * ∫ z, q z ∂p₀ := by ring
    change klDiv μt μ ≤ ENNReal.ofReal (1 / (2 * αt)) * ∫⁻ z, ENNReal.ofReal (q z) ∂p₀
    rw [← ENNReal.ofReal_toReal hkl_ne_top,
        ← ofReal_integral_eq_lintegral_ofReal hq_int (ae_of_all _ hq_nn),
        ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hreal_le

end BregmanKL

/-! ### Section 3: Sparse $L$-Step Staircase Regression, Fourier Contraction (`Lemma 3.1`), and Packing (`Lemma 3.4`) -/

section StaircaseAndFourier

/-- Sign encoding `{-1, +1}` of a Boolean bit. -/
def pm1 (b : Bool) : ℝ := if b then 1 else -1

@[simp] lemma pm1_sq (b : Bool) : (pm1 b) ^ 2 = 1 := by
  cases b <;> norm_num [pm1]

@[simp] lemma pm1_mul_self (b : Bool) : pm1 b * pm1 b = 1 := by
  cases b <;> norm_num [pm1]

@[simp] lemma pm1_not (b : Bool) : pm1 (!b) = -pm1 b := by
  cases b <;> norm_num [pm1]

lemma abs_pm1 (b : Bool) : |pm1 b| = 1 := by
  cases b <;> norm_num [pm1]

lemma sum_pm1_bool : ∑ b : Bool, pm1 b = 0 := by
  simp [pm1]

/-- Data sample domain `{-1, +1}^d × {-1, +1}` for Sparse $L$-Step Staircase Regression. -/
abbrev StaircaseSample (d : ℕ) := (Fin d → Bool) × Bool

/-- Uniform probability mass `2^{-(d+1)}` on `StaircaseSample d`. -/
noncomputable def unifSampleProb (d : ℕ) : ℝ := 1 / (2 : ℝ) ^ (d + 1)

lemma unifSampleProb_pos (d : ℕ) : 0 < unifSampleProb d := by
  unfold unifSampleProb; positivity

lemma sum_unifSampleProb (d : ℕ) : ∑ _xy : StaircaseSample d, unifSampleProb d = 1 := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card (StaircaseSample d) : ℝ) = (2 : ℝ) ^ (d + 1) := by
    simp [StaircaseSample, pow_succ]
  rw [hcard, unifSampleProb, mul_one_div_cancel (by positivity)]

/-- Expectation under the uniform distribution `P₀ = Unif({-1, +1}^d × {-1, +1})`. -/
noncomputable def unifExp {d : ℕ} (g : StaircaseSample d → ℝ) : ℝ :=
  ∑ xy : StaircaseSample d, unifSampleProb d * g xy

/-- Expectation under the uniform distribution on covariates `X ~ Unif({-1, +1}^d)`. -/
noncomputable def unifXExp {d : ℕ} (g : (Fin d → Bool) → ℝ) : ℝ :=
  (1 / (2 : ℝ) ^ d) * ∑ x : Fin d → Bool, g x

/-- Walsh character on `{-1, +1}^d` indexed by `S : Finset (Fin d)`. -/
def walshX {d : ℕ} (S : Finset (Fin d)) (x : Fin d → Bool) : ℝ :=
  ∏ a ∈ S, pm1 (x a)

/-- Label-coupled Walsh character `χ_{{Y} ∪ S}(x, y) = y * ∏_{a ∈ S} x_a`. -/
def yWalsh {d : ℕ} (S : Finset (Fin d)) (xy : StaircaseSample d) : ℝ :=
  pm1 xy.2 * walshX S xy.1

lemma abs_walshX {d : ℕ} (S : Finset (Fin d)) (x : Fin d → Bool) : |walshX S x| = 1 := by
  unfold walshX
  rw [Finset.abs_prod]
  simp [abs_pm1]

lemma abs_yWalsh {d : ℕ} (S : Finset (Fin d)) (xy : StaircaseSample d) : |yWalsh S xy| = 1 := by
  unfold yWalsh
  rw [abs_mul, abs_pm1, abs_walshX, mul_one]

lemma walshX_mul {d : ℕ} (S T : Finset (Fin d)) (x : Fin d → Bool) :
    walshX S x * walshX T x = walshX (symmDiff S T) x := by
  classical
  unfold walshX
  have hS : S = (S \ T) ∪ (S ∩ T) := (Finset.sdiff_union_inter S T).symm
  have hT : T = (T \ S) ∪ (S ∩ T) := by
    rw [Finset.inter_comm]; exact (Finset.sdiff_union_inter T S).symm
  have hSD : symmDiff S T = (S \ T) ∪ (T \ S) := Finset.symmDiff_def S T
  have hdisj : Disjoint (S \ T) (T \ S) :=
    Finset.disjoint_left.mpr fun a h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  rw [hSD, Finset.prod_union hdisj]
  have hprodS : ∏ a ∈ S, pm1 (x a) = (∏ a ∈ S \ T, pm1 (x a)) * ∏ a ∈ S ∩ T, pm1 (x a) := by
    conv_lhs => rw [hS]
    exact Finset.prod_union (Finset.disjoint_sdiff_inter S T)
  have hprodT : ∏ a ∈ T, pm1 (x a) = (∏ a ∈ T \ S, pm1 (x a)) * ∏ a ∈ S ∩ T, pm1 (x a) := by
    conv_lhs => rw [hT]
    exact Finset.prod_union (by rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter T S)
  rw [hprodS, hprodT]
  have hsq : (∏ a ∈ S ∩ T, pm1 (x a)) * (∏ a ∈ S ∩ T, pm1 (x a)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    simp [pm1_mul_self]
  calc ((∏ a ∈ S \ T, pm1 (x a)) * ∏ a ∈ S ∩ T, pm1 (x a)) *
        ((∏ a ∈ T \ S, pm1 (x a)) * ∏ a ∈ S ∩ T, pm1 (x a))
      = ((∏ a ∈ S \ T, pm1 (x a)) * ∏ a ∈ T \ S, pm1 (x a)) *
          ((∏ a ∈ S ∩ T, pm1 (x a)) * ∏ a ∈ S ∩ T, pm1 (x a)) := by ring
    _ = (∏ a ∈ S \ T, pm1 (x a)) * ∏ a ∈ T \ S, pm1 (x a) := by rw [hsq, mul_one]

lemma unifXExp_walshX {d : ℕ} (S : Finset (Fin d)) :
    unifXExp (walshX S) = if S = ∅ then 1 else 0 := by
  classical
  unfold unifXExp
  by_cases hS : S = ∅
  · subst hS
    simp only [↓reduceIte, walshX, Finset.prod_empty, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one]
    have hcard : (Fintype.card (Fin d → Bool) : ℝ) = (2 : ℝ) ^ d := by simp
    rw [hcard, one_div_mul_cancel (by positivity)]
  · rw [ite_eq_right hS]
    obtain ⟨a₀, ha₀⟩ := Finset.ne_empty_iff_nonempty.mp hS
    let flip : (Fin d → Bool) ≃ (Fin d → Bool) :=
      { toFun := fun x => Function.update x a₀ (!x a₀)
        invFun := fun x => Function.update x a₀ (!x a₀)
        left_inv := fun x => by
          funext i
          by_cases h : i = a₀
          · subst h; simp
          · simp [Function.update_of_ne h]
        right_inv := fun x => by
          funext i
          by_cases h : i = a₀
          · subst h; simp
          · simp [Function.update_of_ne h] }
    have hneg : ∀ x : Fin d → Bool, walshX S (flip x) = -walshX S x := by
      intro x
      unfold walshX
      rw [← Finset.mul_prod_erase _ _ ha₀, ← Finset.mul_prod_erase _ _ ha₀]
      have hsame : ∏ a ∈ S.erase a₀, pm1 (flip x a) = ∏ a ∈ S.erase a₀, pm1 (x a) := by
        refine Finset.prod_congr rfl fun a ha => ?_
        have hne : a ≠ a₀ := (Finset.mem_erase.mp ha).1
        simp [flip, Function.update_of_ne hne]
      rw [hsame]
      simp [flip, pm1_not]
    have hsum_eq : ∑ x : Fin d → Bool, walshX S x = -∑ x : Fin d → Bool, walshX S x := by
      conv_lhs => rw [← Equiv.sum_comp flip]
      simp_rw [hneg, Finset.sum_neg_distrib]
    have hsum0 : ∑ x : Fin d → Bool, walshX S x = 0 := by linarith
    rw [hsum0, mul_zero]

lemma unifExp_yWalsh_zero {d : ℕ} (S : Finset (Fin d)) :
    unifExp (yWalsh S) = 0 := by
  unfold unifExp yWalsh
  rw [← Finset.mul_sum, Fintype.sum_prod_type]
  have hinner : ∀ x : Fin d → Bool, ∑ y : Bool, pm1 y * walshX S x = 0 := by
    intro x
    rw [← Finset.sum_mul, sum_pm1_bool, zero_mul]
  simp_rw [hinner, Finset.sum_const_zero, mul_zero]

/-- Orthonormality of the label-coupled Walsh basis `yWalsh S` under `P₀`. -/
theorem unifExp_yWalsh_mul {d : ℕ} (S T : Finset (Fin d)) :
    unifExp (fun xy => yWalsh S xy * yWalsh T xy) = if S = T then 1 else 0 := by
  classical
  have hprod : ∀ xy : StaircaseSample d,
      yWalsh S xy * yWalsh T xy = walshX (symmDiff S T) xy.1 := by
    rintro ⟨x, y⟩
    unfold yWalsh
    calc (pm1 y * walshX S x) * (pm1 y * walshX T x)
        = (pm1 y * pm1 y) * (walshX S x * walshX T x) := by ring
      _ = walshX (symmDiff S T) x := by rw [pm1_mul_self, one_mul, walshX_mul]
  unfold unifExp
  simp_rw [hprod, ← Finset.mul_sum]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat]
  have heq : unifSampleProb d * ∑ x : Fin d → Bool, (2 : ℝ) * walshX (symmDiff S T) x =
      unifXExp (walshX (symmDiff S T)) := by
    rw [← Finset.mul_sum]
    unfold unifSampleProb unifXExp
    rw [pow_succ]
    field_simp
  rw [heq, unifXExp_walshX]
  by_cases hST : S = T
  · subst hST; simp
  · have hne : symmDiff S T ≠ ∅ := by
      intro h; exact hST (symmDiff_eq_bot.mp h)
    simp [hST, hne]

/-- Label-coupled Fourier coefficient `ĝ({Y} ∪ S) = E_{P₀}[g · yWalsh S]`. -/
noncomputable def yFourier {d : ℕ} (g : StaircaseSample d → ℝ) (S : Finset (Fin d)) : ℝ :=
  unifExp (fun xy => g xy * yWalsh S xy)

/-- **Bessel's Inequality** for the label-coupled Walsh system:
`∑ S, ĝ({Y} ∪ S)² ≤ E_{P₀}[g²]`. -/
theorem bessel_yWalsh {d : ℕ} (g : StaircaseSample d → ℝ) :
    ∑ S : Finset (Fin d), (yFourier g S) ^ 2 ≤ unifExp (fun xy => (g xy) ^ 2) := by
  classical
  have hnn : 0 ≤ unifExp (fun xy => (g xy - ∑ S : Finset (Fin d), yFourier g S * yWalsh S xy) ^ 2) := by
    unfold unifExp
    exact Finset.sum_nonneg fun xy _ => mul_nonneg (unifSampleProb_pos d).le (sq_nonneg _)
  have hexp :
      unifExp (fun xy => (g xy - ∑ S : Finset (Fin d), yFourier g S * yWalsh S xy) ^ 2) =
        unifExp (fun xy => (g xy) ^ 2) - ∑ S : Finset (Fin d), (yFourier g S) ^ 2 := by
    have h1 : ∀ xy, (g xy - ∑ S : Finset (Fin d), yFourier g S * yWalsh S xy) ^ 2 =
        (g xy) ^ 2 - 2 * ∑ S : Finset (Fin d), yFourier g S * (g xy * yWalsh S xy) +
          ∑ S : Finset (Fin d), ∑ T : Finset (Fin d),
            (yFourier g S * yFourier g T) * (yWalsh S xy * yWalsh T xy) := by
      intro xy
      rw [sub_sq]
      have ha : 2 * g xy * ∑ S : Finset (Fin d), yFourier g S * yWalsh S xy =
          2 * ∑ S : Finset (Fin d), yFourier g S * (g xy * yWalsh S xy) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => by ring
      have hb : (∑ S : Finset (Fin d), yFourier g S * yWalsh S xy) ^ 2 =
          ∑ S : Finset (Fin d), ∑ T : Finset (Fin d),
            (yFourier g S * yFourier g T) * (yWalsh S xy * yWalsh T xy) := by
        rw [pow_two, Finset.sum_mul]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun T _ => by ring
      linarith
    unfold unifExp
    simp_rw [h1, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hcross :
        ∑ xy : StaircaseSample d,
          unifSampleProb d * (2 * ∑ S : Finset (Fin d), yFourier g S * (g xy * yWalsh S xy)) =
          2 * ∑ S : Finset (Fin d), (yFourier g S) ^ 2 := by
      simp_rw [← mul_assoc, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      have hterm : ∑ xy : StaircaseSample d,
          unifSampleProb d * 2 * (yFourier g S * (g xy * yWalsh S xy)) =
          2 * yFourier g S * ∑ xy : StaircaseSample d, unifSampleProb d * (g xy * yWalsh S xy) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun xy _ => by ring
      have hrew : ∑ xy : StaircaseSample d,
          unifSampleProb d * 2 * (yFourier g S * g xy * yWalsh S xy) =
          ∑ xy : StaircaseSample d,
            unifSampleProb d * 2 * (yFourier g S * (g xy * yWalsh S xy)) :=
        Finset.sum_congr rfl fun xy _ => by ring
      rw [hrew, hterm]
      change 2 * yFourier g S * yFourier g S = 2 * (yFourier g S) ^ 2
      ring
    have hdiag :
        ∑ xy : StaircaseSample d,
          unifSampleProb d *
            ∑ S : Finset (Fin d), ∑ T : Finset (Fin d),
              (yFourier g S * yFourier g T) * (yWalsh S xy * yWalsh T xy) =
          ∑ S : Finset (Fin d), (yFourier g S) ^ 2 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.sum_comm]
      have hinner : ∀ T : Finset (Fin d),
          ∑ xy : StaircaseSample d,
            unifSampleProb d * ((yFourier g S * yFourier g T) * (yWalsh S xy * yWalsh T xy)) =
            (yFourier g S * yFourier g T) * (if S = T then 1 else 0) := by
        intro T
        have hrew :
            ∑ xy : StaircaseSample d,
              unifSampleProb d * ((yFourier g S * yFourier g T) * (yWalsh S xy * yWalsh T xy)) =
              (yFourier g S * yFourier g T) *
                unifExp (fun xy => yWalsh S xy * yWalsh T xy) := by
          unfold unifExp
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun xy _ => by ring
        rw [hrew, unifExp_yWalsh_mul]
      simp_rw [hinner]
      simp [pow_two]
    rw [hcross, hdiag]
    ring
  linarith

/-- Prefix index set `{j 0, ..., j (m - 1)}` of a staircase tuple `j : Fin L ↪ Fin d`. -/
def prefixSet {d L : ℕ} (j : Fin L ↪ Fin d) (m : ℕ) : Finset (Fin d) :=
  (Finset.univ.filter fun a : Fin L => a.val < m).image j

/-- **Definition 1.4 (`def:staircase`, Sparse $L$-Step Staircase Regression Target)**:
`f_j(x) = (1 / (2 L)) * ∑_{s=0}^{L-1} ∏_{a=0}^s x_{j_a}`. -/
noncomputable def staircaseFn {d L : ℕ} (j : Fin L ↪ Fin d) (x : Fin d → Bool) : ℝ :=
  (1 / (2 * (L : ℝ))) * ∑ s : Fin L, walshX (prefixSet j (s.val + 1)) x

/-- Excess squared risk `E_{X ~ Unif}[(h(X) - f_j(X))^2]` of a predictor `h`. -/
noncomputable def excessSqRisk {d L : ℕ} (h : (Fin d → Bool) → ℝ) (j : Fin L ↪ Fin d) : ℝ :=
  unifXExp (fun x => (h x - staircaseFn j x) ^ 2)

/-- **Equation (3) ($m$-Truncated Staircase Density Ratio)**:
`P_j^{(≤ m)}(x, y) / P₀(x, y) = 1 + (1 / (2 L)) * ∑_{s < m} χ_{{Y, j_0, ..., j_s}}(x, y)`. -/
noncomputable def truncDensityRatio {d L : ℕ} (j : Fin L ↪ Fin d) (m : ℕ)
    (xy : StaircaseSample d) : ℝ :=
  1 + (1 / (2 * (L : ℝ))) *
    ∑ s ∈ Finset.univ.filter (fun s : Fin L => s.val < m),
      yWalsh (prefixSet j (s.val + 1)) xy

/-- $m$-truncated staircase distribution `P_j^{(≤ m)}(x, y)`. -/
noncomputable def truncProb {d L : ℕ} (j : Fin L ↪ Fin d) (m : ℕ) (xy : StaircaseSample d) : ℝ :=
  unifSampleProb d * truncDensityRatio j m xy

lemma truncDensityRatio_zero {d L : ℕ} (j : Fin L ↪ Fin d) (xy : StaircaseSample d) :
    truncDensityRatio j 0 xy = 1 := by
  simp [truncDensityRatio]

lemma truncDensityRatio_full {d L : ℕ} (j : Fin L ↪ Fin d) (xy : StaircaseSample d) :
    truncDensityRatio j L xy = 1 + pm1 xy.2 * staircaseFn j xy.1 := by
  unfold truncDensityRatio staircaseFn yWalsh
  have hfilt : Finset.univ.filter (fun s : Fin L => s.val < L) = Finset.univ := by
    ext s; simp
  rw [hfilt, ← Finset.mul_sum]
  ring

/-- **Equation (4) (Density Floor and Ceiling)**:
for all `L ≥ 1`, `m ≤ L`, `j`, and `(x, y)`, `truncDensityRatio j m (x, y) ∈ [1/2, 3/2]`. -/
theorem truncDensityRatio_bounds {d L : ℕ} (hL : 1 ≤ L) (j : Fin L ↪ Fin d) (m : ℕ)
    (xy : StaircaseSample d) :
    (1 / 2 : ℝ) ≤ truncDensityRatio j m xy ∧ truncDensityRatio j m xy ≤ 3 / 2 := by
  unfold truncDensityRatio
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have habs_sum :
      |∑ s ∈ Finset.univ.filter (fun s : Fin L => s.val < m),
        yWalsh (prefixSet j (s.val + 1)) xy| ≤ (L : ℝ) := by
    calc |∑ s ∈ Finset.univ.filter (fun s : Fin L => s.val < m),
            yWalsh (prefixSet j (s.val + 1)) xy|
        ≤ ∑ s ∈ Finset.univ.filter (fun s : Fin L => s.val < m),
            |yWalsh (prefixSet j (s.val + 1)) xy| := Finset.abs_sum_le_sum_abs _ _
      _ = ((Finset.univ.filter (fun s : Fin L => s.val < m)).card : ℝ) := by
            simp [abs_yWalsh]
      _ ≤ (Fintype.card (Fin L) : ℝ) := by
            exact_mod_cast Finset.card_le_univ _
      _ = (L : ℝ) := by simp
  have habs_scaled :
      |(1 / (2 * (L : ℝ))) *
        ∑ s ∈ Finset.univ.filter (fun s : Fin L => s.val < m),
          yWalsh (prefixSet j (s.val + 1)) xy| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left habs_sum (by positivity : (0 : ℝ) ≤ 1 / (2 * (L : ℝ)))
    have hsimp : 1 / (2 * (L : ℝ)) * (L : ℝ) = 1 / 2 := by field_simp [hL_pos.ne']
    linarith
  rw [abs_le] at habs_scaled
  constructor <;> linarith

/-- Every truncated staircase distribution `P_j^{(≤ m)}` sums to `1`. -/
theorem sum_truncProb {d L : ℕ} (j : Fin L ↪ Fin d) (m : ℕ) :
    ∑ xy : StaircaseSample d, truncProb j m xy = 1 := by
  unfold truncProb truncDensityRatio
  simp_rw [mul_add, mul_one, Finset.sum_add_distrib, sum_unifSampleProb]
  have hzero :
      ∑ xy : StaircaseSample d,
        unifSampleProb d *
          ((1 / (2 * (L : ℝ))) *
            ∑ s ∈ Finset.univ.filter (fun s : Fin L => s.val < m),
              yWalsh (prefixSet j (s.val + 1)) xy) = 0 := by
    simp_rw [← mul_assoc, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun s _ => ?_
    have : ∑ xy : StaircaseSample d,
        unifSampleProb d * (1 / (2 * (L : ℝ))) * yWalsh (prefixSet j (s.val + 1)) xy =
        (1 / (2 * (L : ℝ))) * unifExp (yWalsh (prefixSet j (s.val + 1))) := by
      unfold unifExp
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun xy _ => by ring
    rw [this, unifExp_yWalsh_zero, mul_zero]
  rw [hzero, add_zero]

/-- Prefix dependence (Property (i)): `truncDensityRatio j m` depends only on `j 0, ..., j (m - 1)`. -/
theorem truncDensityRatio_prefix_congr {d L : ℕ} {j₁ j₂ : Fin L ↪ Fin d} {m : ℕ}
    (hpref : ∀ a : Fin L, a.val < m → j₁ a = j₂ a) (xy : StaircaseSample d) :
    truncDensityRatio j₁ m xy = truncDensityRatio j₂ m xy := by
  unfold truncDensityRatio
  congr 2
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs_lt : s.val < m := (Finset.mem_filter.mp hs).2
  congr 1
  unfold prefixSet
  refine Finset.image_congr fun a ha => ?_
  have ha_lt : a.val < s.val + 1 := (Finset.mem_filter.mp ha).2
  exact hpref a (by omega)

/-- **Equation (5) (Exact Walsh Expansion of Density Difference)**:
`truncDensityRatio j L - truncDensityRatio j m = (1 / (2 L)) * ∑_{s ≥ m} yWalsh (prefixSet j (s+1))`. -/
theorem truncDensityRatio_sub_eq {d L : ℕ} (j : Fin L ↪ Fin d) (m : ℕ) (xy : StaircaseSample d) :
    truncDensityRatio j L xy - truncDensityRatio j m xy =
      (1 / (2 * (L : ℝ))) *
        ∑ s ∈ Finset.univ.filter (fun s : Fin L => m ≤ s.val),
          yWalsh (prefixSet j (s.val + 1)) xy := by
  unfold truncDensityRatio
  have hfiltL : Finset.univ.filter (fun s : Fin L => s.val < L) = Finset.univ := by
    ext s; simp
  rw [hfiltL]
  have hpart :
      ∑ s : Fin L, yWalsh (prefixSet j (s.val + 1)) xy =
        (∑ s ∈ Finset.univ.filter (fun s : Fin L => s.val < m),
          yWalsh (prefixSet j (s.val + 1)) xy) +
        (∑ s ∈ Finset.univ.filter (fun s : Fin L => m ≤ s.val),
          yWalsh (prefixSet j (s.val + 1)) xy) := by
    have hcomp : Finset.univ.filter (fun s : Fin L => m ≤ s.val) =
        Finset.univ.filter (fun s : Fin L => ¬ s.val < m) := by
      ext s; simp [not_lt]
    rw [hcomp, Finset.sum_filter_add_sum_filter_not]
  rw [hpart]
  ring

/-- **Lemma 3.4 (Packing Under Ignorance of $J_L$)**:
For any predictor `h : (Fin d → Bool) → ℝ` and any two staircase tuples `j₁, j₂ : Fin L ↪ Fin d`
agreeing on the first `L - 1` coordinates and differing in the last coordinate, they cannot both
achieve excess squared risk strictly below `1 / (8 L²)`. -/
theorem staircase_packing_last_coord {d L : ℕ} (hL : 1 ≤ L)
    (h : (Fin d → Bool) → ℝ) {j₁ j₂ : Fin L ↪ Fin d}
    (hpref : ∀ a : Fin L, a.val < L - 1 → j₁ a = j₂ a)
    (hne : j₁ ⟨L - 1, by omega⟩ ≠ j₂ ⟨L - 1, by omega⟩)
    (h1 : excessSqRisk h j₁ < 1 / (8 * (L : ℝ) ^ 2))
    (h2 : excessSqRisk h j₂ < 1 / (8 * (L : ℝ) ^ 2)) : False := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  let lastIdx : Fin L := ⟨L - 1, by omega⟩
  have hdiff_fn : ∀ x : Fin d → Bool,
      staircaseFn j₁ x - staircaseFn j₂ x =
        (1 / (2 * (L : ℝ))) *
          (walshX (prefixSet j₁ L) x - walshX (prefixSet j₂ L) x) := by
    intro x
    unfold staircaseFn
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_eq_single lastIdx]
    · have hval : lastIdx.val + 1 = L := by dsimp [lastIdx]; omega
      rw [hval]
    · intro s _ hs_ne
      have hs_lt : s.val < L - 1 := by
        have := s.isLt
        have : s.val ≠ L - 1 := fun heq => hs_ne (Fin.ext heq)
        omega
      have hset : prefixSet j₁ (s.val + 1) = prefixSet j₂ (s.val + 1) := by
        unfold prefixSet
        refine Finset.image_congr fun a ha => ?_
        have ha_lt : a.val < s.val + 1 := (Finset.mem_filter.mp ha).2
        exact hpref a (by omega)
      rw [hset, sub_self]
    · intro hnot; exact absurd (Finset.mem_univ lastIdx) hnot
  have hsets_ne : prefixSet j₁ L ≠ prefixSet j₂ L := by
    intro heq
    have hmem1 : j₁ lastIdx ∈ prefixSet j₁ L := by
      unfold prefixSet
      exact Finset.mem_image.mpr ⟨lastIdx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, lastIdx.isLt⟩, rfl⟩
    rw [heq] at hmem1
    obtain ⟨a, _, ha_eq⟩ := Finset.mem_image.mp hmem1
    by_cases ha_last : a = lastIdx
    · subst ha_last; exact hne ha_eq.symm
    · have ha_lt : a.val < L - 1 := by
        have := a.isLt
        have : a.val ≠ L - 1 := fun h => ha_last (Fin.ext h)
        omega
      have h12 := hpref a ha_lt
      rw [← h12] at ha_eq
      exact ha_last (j₁.injective ha_eq)
  have hsq_dist :
      unifXExp (fun x => (staircaseFn j₁ x - staircaseFn j₂ x) ^ 2) = 1 / (2 * (L : ℝ) ^ 2) := by
    simp_rw [hdiff_fn]
    have hexpand : ∀ x,
        ((1 / (2 * (L : ℝ))) * (walshX (prefixSet j₁ L) x - walshX (prefixSet j₂ L) x)) ^ 2 =
          (1 / (4 * (L : ℝ) ^ 2)) * (2 - 2 * walshX (symmDiff (prefixSet j₁ L) (prefixSet j₂ L)) x) := by
      intro x
      have hsq1 : walshX (prefixSet j₁ L) x ^ 2 = 1 := by
        rw [← sq_abs, abs_walshX]; norm_num
      have hsq2 : walshX (prefixSet j₂ L) x ^ 2 = 1 := by
        rw [← sq_abs, abs_walshX]; norm_num
      rw [mul_pow, sub_sq, hsq1, hsq2, mul_assoc, walshX_mul]
      ring
    simp_rw [hexpand]
    unfold unifXExp
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.mul_sum]
    have hsym_ne : symmDiff (prefixSet j₁ L) (prefixSet j₂ L) ≠ ∅ := by
      intro h; exact hsets_ne (symmDiff_eq_bot.mp h)
    have hwalsh0 : unifXExp (walshX (symmDiff (prefixSet j₁ L) (prefixSet j₂ L))) = 0 := by
      rw [unifXExp_walshX, ite_eq_right hsym_ne]
    unfold unifXExp at hwalsh0
    have hsum0 : ∑ x : Fin d → Bool, walshX (symmDiff (prefixSet j₁ L) (prefixSet j₂ L)) x = 0 := by
      have hpos : (1 : ℝ) / (2 : ℝ) ^ d ≠ 0 := by positivity
      exact (mul_eq_zero.mp hwalsh0).resolve_left hpos
    rw [hsum0, mul_zero, sub_zero]
    have hcard : (Fintype.card (Fin d → Bool) : ℝ) = (2 : ℝ) ^ d := by simp
    rw [hcard]
    field_simp [hL_pos.ne']
    ring
  -- Triangle inequality in squared L²: (f₁ - f₂)² ≤ 2(h - f₁)² + 2(h - f₂)²
  have htri :
      unifXExp (fun x => (staircaseFn j₁ x - staircaseFn j₂ x) ^ 2) ≤
        2 * excessSqRisk h j₁ + 2 * excessSqRisk h j₂ := by
    unfold excessSqRisk unifXExp
    have hpt : ∀ x : Fin d → Bool,
        (staircaseFn j₁ x - staircaseFn j₂ x) ^ 2 ≤
          2 * (h x - staircaseFn j₁ x) ^ 2 + 2 * (h x - staircaseFn j₂ x) ^ 2 := by
      intro x
      have hnn : 0 ≤ (2 * h x - staircaseFn j₁ x - staircaseFn j₂ x) ^ 2 := sq_nonneg _
      nlinarith
    calc (1 / (2 : ℝ) ^ d) * ∑ x, (staircaseFn j₁ x - staircaseFn j₂ x) ^ 2
        ≤ (1 / (2 : ℝ) ^ d) * ∑ x, (2 * (h x - staircaseFn j₁ x) ^ 2 + 2 * (h x - staircaseFn j₂ x) ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hpt x) (by positivity)
      _ = 2 * ((1 / (2 : ℝ) ^ d) * ∑ x, (h x - staircaseFn j₁ x) ^ 2) +
          2 * ((1 / (2 : ℝ) ^ d) * ∑ x, (h x - staircaseFn j₂ x) ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
  rw [hsq_dist] at htri
  have hval : 1 / (2 * (L : ℝ) ^ 2) = 2 * (1 / (8 * (L : ℝ) ^ 2)) + 2 * (1 / (8 * (L : ℝ) ^ 2)) := by
    ring
  linarith

/-- Ceiling quotient `q = ⌈L / k⌉` in `ℕ` (valid for `k ≥ 1`). -/
def ceilDiv (L k : ℕ) : ℕ := (L + k - 1) / k

/-- Progressive truncation schedule `m_t = t * (q - 1)` for round `t`. -/
def progTrunc (L k t : ℕ) : ℕ := t * (ceilDiv L k - 1)

lemma ceilDiv_pos {L k : ℕ} (hL : 1 ≤ L) (hk : 1 ≤ k) : 1 ≤ ceilDiv L k := by
  unfold ceilDiv
  exact Nat.div_pos (by omega) (by omega)

lemma ceilDiv_le {L k : ℕ} (hk : 1 ≤ k) : ceilDiv L k ≤ L := by
  unfold ceilDiv
  rcases eq_or_lt_of_le (Nat.zero_le L) with rfl | hL
  · simp [Nat.div_eq_of_lt (show k - 1 < k by omega)]
  · refine Nat.div_le_of_le_mul ?_
    have hmul : 1 * (L - 1) ≤ k * (L - 1) := Nat.mul_le_mul_right (L - 1) hk
    have hkL : k * L = k * (L - 1) + k := by
      conv_lhs => rw [show L = (L - 1) + 1 by omega, mul_add, mul_one]
    omega

lemma progTrunc_last_lt {L k : ℕ} (hL : 1 ≤ L) (hk : 1 ≤ k) : progTrunc L k k < L := by
  unfold progTrunc ceilDiv
  have hsub : (L + k - 1) / k - 1 = (L - 1) / k := by
    have h1 : L + k - 1 = (L - 1) + k := by omega
    rw [h1, Nat.add_div_right _ (by omega), Nat.add_sub_cancel]
  rw [hsub]
  have hmul : k * ((L - 1) / k) ≤ L - 1 := Nat.mul_div_le (L - 1) k
  omega

lemma progTrunc_step {L k t : ℕ} (hL : 1 ≤ L) (hk : 1 ≤ k) :
    progTrunc L k (t + 1) + 1 - progTrunc L k t = ceilDiv L k := by
  unfold progTrunc
  have hq := ceilDiv_pos hL hk
  have : (t + 1) * (ceilDiv L k - 1) = t * (ceilDiv L k - 1) + (ceilDiv L k - 1) := by ring
  omega

lemma progTrunc_eq_zero_of_eq {L : ℕ} (hL : 1 ≤ L) (t : ℕ) : progTrunc L L t = 0 := by
  unfold progTrunc ceilDiv
  have hq : (L + L - 1) / L = 1 := by
    have h1 : L + L - 1 = (L - 1) + L := by omega
    rw [h1, Nat.add_div_right _ (by omega), Nat.div_eq_of_lt (by omega)]
  rw [hq]; simp

/-- Extensions of an injective prefix `pref : Fin m₀ ↪ Fin d` to full staircase tuples `Fin L ↪ Fin d`. -/
noncomputable def extSet {d L m₀ : ℕ} (hm₀ : m₀ ≤ L) (pref : Fin m₀ ↪ Fin d) : Finset (Fin L ↪ Fin d) :=
  Finset.univ.filter fun j => ∀ a : Fin m₀, j ⟨a.val, by omega⟩ = pref a

/-- Suffix index set `{j m₀, ..., j ℓ}` of cardinality `ℓ + 1 - m₀`. -/
def suffixSet {d L : ℕ} (j : Fin L ↪ Fin d) (m₀ ℓ : ℕ) : Finset (Fin d) :=
  (Finset.univ.filter fun a : Fin L => m₀ ≤ a.val ∧ a.val ≤ ℓ).image j

/-- Existence of a permutation of `Fin d` fixing all elements outside `R` and mapping `S₁` to `S₂`,
for any two equal-size subsets `S₁, S₂ ⊆ R`. -/
private lemma exists_perm_fix_compl_map_eq {d : ℕ} {R S₁ S₂ : Finset (Fin d)}
    (hS₁ : S₁ ⊆ R) (hS₂ : S₂ ⊆ R) (hcard : S₁.card = S₂.card) :
    ∃ σ : Equiv.Perm (Fin d),
      (∀ x, x ∉ R → σ x = x) ∧ S₁.image σ = S₂ := by
  classical
  have hcard_diff : (R \ S₁).card = (R \ S₂).card := by
    rw [Finset.card_sdiff_of_subset hS₁, Finset.card_sdiff_of_subset hS₂, hcard]
  have e₁ : {x : Fin d // x ∈ S₁} ≃ {x : Fin d // x ∈ S₂} :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact hcard)
  have e₂ : {x : Fin d // x ∈ R \ S₁} ≃ {x : Fin d // x ∈ R \ S₂} :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact hcard_diff)
  let toF : Fin d → Fin d := fun x =>
    if hx1 : x ∈ S₁ then (e₁ ⟨x, hx1⟩).1
    else if hx2 : x ∈ R \ S₁ then (e₂ ⟨x, hx2⟩).1
    else x
  let invF : Fin d → Fin d := fun y =>
    if hy1 : y ∈ S₂ then (e₁.symm ⟨y, hy1⟩).1
    else if hy2 : y ∈ R \ S₂ then (e₂.symm ⟨y, hy2⟩).1
    else y
  have hleft : Function.LeftInverse invF toF := by
    intro x
    dsimp only [toF, invF]
    by_cases hx1 : x ∈ S₁
    · simp only [hx1, ↓reduceDIte]
      have hy1 : (e₁ ⟨x, hx1⟩).1 ∈ S₂ := (e₁ ⟨x, hx1⟩).2
      simp [hy1]
    · simp only [hx1, ↓reduceDIte]
      by_cases hx2 : x ∈ R \ S₁
      · simp only [hx2, ↓reduceDIte]
        have hy2 : (e₂ ⟨x, hx2⟩).1 ∈ R \ S₂ := (e₂ ⟨x, hx2⟩).2
        have hnot : (e₂ ⟨x, hx2⟩).1 ∉ S₂ := (Finset.mem_sdiff.mp hy2).2
        simp [hnot, hy2]
      · simp only [hx2, ↓reduceDIte]
        have hxR : x ∉ R := fun hR => hx2 (Finset.mem_sdiff.mpr ⟨hR, hx1⟩)
        have hnot1 : x ∉ S₂ := fun h => hxR (hS₂ h)
        have hnot2 : x ∉ R \ S₂ := fun h => hxR (Finset.mem_sdiff.mp h).1
        simp [hnot1, hnot2]
  have hright : Function.RightInverse invF toF := by
    intro y
    dsimp only [toF, invF]
    by_cases hy1 : y ∈ S₂
    · simp only [hy1, ↓reduceDIte]
      have hx1 : (e₁.symm ⟨y, hy1⟩).1 ∈ S₁ := (e₁.symm ⟨y, hy1⟩).2
      simp [hx1]
    · simp only [hy1, ↓reduceDIte]
      by_cases hy2 : y ∈ R \ S₂
      · simp only [hy2, ↓reduceDIte]
        have hx2 : (e₂.symm ⟨y, hy2⟩).1 ∈ R \ S₁ := (e₂.symm ⟨y, hy2⟩).2
        have hnot : (e₂.symm ⟨y, hy2⟩).1 ∉ S₁ := (Finset.mem_sdiff.mp hx2).2
        simp [hnot, hx2]
      · simp only [hy2, ↓reduceDIte]
        have hyR : y ∉ R := fun hR => hy2 (Finset.mem_sdiff.mpr ⟨hR, hy1⟩)
        have hnot1 : y ∉ S₁ := fun h => hyR (hS₁ h)
        have hnot2 : y ∉ R \ S₁ := fun h => hyR (Finset.mem_sdiff.mp h).1
        simp [hnot1, hnot2]
  refine ⟨⟨toF, invF, hleft, hright⟩, ?_, ?_⟩
  · intro x hxR
    dsimp only [Equiv.coe_fn_mk, toF]
    have h1 : x ∉ S₁ := fun h => hxR (hS₁ h)
    have h2 : x ∉ R \ S₁ := fun h => hxR (Finset.mem_sdiff.mp h).1
    simp [h1, h2]
  · ext y
    simp only [Finset.mem_image, Equiv.coe_fn_mk]
    constructor
    · rintro ⟨x, hx1, rfl⟩
      dsimp only [toF]
      simp only [hx1, ↓reduceDIte]
      exact (e₁ ⟨x, hx1⟩).2
    · intro hy2
      refine ⟨(e₁.symm ⟨y, hy2⟩).1, (e₁.symm ⟨y, hy2⟩).2, ?_⟩
      dsimp only [toF]
      simp [(e₁.symm ⟨y, hy2⟩).2]

/-- Uniformity of `suffixSet j m₀ ℓ` over `R.powersetCard (ℓ + 1 - m₀)` as `j` ranges uniformly over
`extSet hm₀ pref`, proved by permutation symmetry of fibers. -/
theorem avg_extSet_suffixSet {d L m₀ ℓ : ℕ} (hLd : L ≤ d) (hm₀ : m₀ ≤ L)
    (hℓ_lo : m₀ ≤ ℓ) (hℓ_hi : ℓ < L)
    (pref : Fin m₀ ↪ Fin d) (F : Finset (Fin d) → ℝ) :
    let R := Finset.univ \ (Finset.univ.image pref)
    let s := ℓ + 1 - m₀
    ((extSet hm₀ pref).card : ℝ)⁻¹ * ∑ j ∈ extSet hm₀ pref, F (suffixSet j m₀ ℓ) =
      ((Nat.choose (d - m₀) s : ℝ))⁻¹ * ∑ S ∈ R.powersetCard s, F S := by
  classical
  intro R s
  have hR_card : R.card = d - m₀ := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_image_of_injective _ pref.injective, Finset.card_univ, Fintype.card_fin]
  have hpow_card : (R.powersetCard s).card = Nat.choose (d - m₀) s := by
    rw [Finset.card_powersetCard, hR_card]
  have hmem_pow : ∀ j ∈ extSet hm₀ pref, suffixSet j m₀ ℓ ∈ R.powersetCard s := by
    intro j hj
    have hj_pref : ∀ a : Fin m₀, j ⟨a.val, by omega⟩ = pref a := (Finset.mem_filter.mp hj).2
    rw [Finset.mem_powersetCard]
    constructor
    · intro x hx
      obtain ⟨a, ha_f, rfl⟩ := Finset.mem_image.mp hx
      have ha_ge : m₀ ≤ a.val := (Finset.mem_filter.mp ha_f).2.1
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ _, ?_⟩
      intro hmem_img
      obtain ⟨b, _, hb_eq⟩ := Finset.mem_image.mp hmem_img
      rw [← hj_pref b] at hb_eq
      have hfin := j.injective hb_eq
      have : b.val = a.val := congrArg Fin.val hfin
      omega
    · unfold suffixSet
      rw [Finset.card_image_of_injective _ j.injective]
      have hcard_f : (Finset.univ.filter fun a : Fin L => m₀ ≤ a.val ∧ a.val ≤ ℓ).card = s := by
        have hbij : (Finset.univ.filter fun a : Fin L => m₀ ≤ a.val ∧ a.val ≤ ℓ).card =
            (Finset.Icc m₀ ℓ).card := by
          refine Finset.card_bij (fun a _ => a.val) ?_ ?_ ?_
          · intro a ha
            have := (Finset.mem_filter.mp ha).2
            exact Finset.mem_Icc.mpr this
          · intro a₁ _ a₂ _ h; exact Fin.ext h
          · intro n hn
            have hn' := Finset.mem_Icc.mp hn
            exact ⟨⟨n, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn'⟩, rfl⟩
        rw [hbij, Nat.card_Icc]
      exact hcard_f
  -- All fibers `{j ∈ extSet hm₀ pref | suffixSet j m₀ ℓ = S}` have identical cardinality
  have hfiber_eq : ∀ S₁ ∈ R.powersetCard s, ∀ S₂ ∈ R.powersetCard s,
      ((extSet hm₀ pref).filter fun j => suffixSet j m₀ ℓ = S₁).card =
        ((extSet hm₀ pref).filter fun j => suffixSet j m₀ ℓ = S₂).card := by
    intro S₁ hS₁ S₂ hS₂
    obtain ⟨hS₁R, hS₁c⟩ := Finset.mem_powersetCard.mp hS₁
    obtain ⟨hS₂R, hS₂c⟩ := Finset.mem_powersetCard.mp hS₂
    obtain ⟨σ, hσ_fix, hσ_img⟩ := exists_perm_fix_compl_map_eq hS₁R hS₂R (hS₁c.trans hS₂c.symm)
    refine Finset.card_bij (fun j _ => j.trans σ.toEmbedding) ?_ ?_ ?_
    · intro j hj
      obtain ⟨hj_ext, hj_suf⟩ := Finset.mem_filter.mp hj
      have hj_pref : ∀ a : Fin m₀, j ⟨a.val, by omega⟩ = pref a := (Finset.mem_filter.mp hj_ext).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a => ?_⟩, ?_⟩
      · simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, hj_pref a]
        refine hσ_fix (pref a) ?_
        intro hmemR
        exact (Finset.mem_sdiff.mp hmemR).2 (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)
      · unfold suffixSet
        have hcomp :
            ((Finset.univ.filter fun a : Fin L => m₀ ≤ a.val ∧ a.val ≤ ℓ).image
              (j.trans σ.toEmbedding)) = (suffixSet j m₀ ℓ).image σ := by
          unfold suffixSet
          rw [Finset.image_image]
          rfl
        rw [hcomp, hj_suf, hσ_img]
    · intro j₁ _ j₂ _ h
      refine Function.Embedding.ext fun a => ?_
      have ha := congrArg (fun e : Fin L ↪ Fin d => e a) h
      simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding] at ha
      exact σ.injective ha
    · intro j' hj'
      obtain ⟨hj'_ext, hj'_suf⟩ := Finset.mem_filter.mp hj'
      have hj'_pref : ∀ a : Fin m₀, j' ⟨a.val, by omega⟩ = pref a :=
        (Finset.mem_filter.mp hj'_ext).2
      let j : Fin L ↪ Fin d := j'.trans σ.symm.toEmbedding
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a => ?_⟩, ?_⟩, ?_⟩
      · simp only [j, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, hj'_pref a]
        have hfix : σ (pref a) = pref a := hσ_fix (pref a) fun hmemR =>
          (Finset.mem_sdiff.mp hmemR).2 (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)
        exact (σ.symm_apply_eq).mpr hfix.symm
      · have hcomp : (suffixSet j m₀ ℓ).image σ = suffixSet j' m₀ ℓ := by
          unfold suffixSet
          rw [Finset.image_image]
          refine Finset.image_congr fun a _ => ?_
          simp [j]
        rw [hj'_suf] at hcomp
        have hinj : (suffixSet j m₀ ℓ).image σ = S₁.image σ := hcomp.trans hσ_img.symm
        ext x
        constructor
        · intro hx
          have hmem : σ x ∈ S₁.image σ := by rw [← hinj]; exact Finset.mem_image_of_mem _ hx
          obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hmem
          rwa [σ.injective hyx] at hy
        · intro hx
          have hmem : σ x ∈ (suffixSet j m₀ ℓ).image σ := by
            rw [hinj]; exact Finset.mem_image_of_mem _ hx
          obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hmem
          rwa [σ.injective hyx] at hy
      · ext a; simp [j]
  -- Nonemptiness of extSet hm₀ pref (since L ≤ d)
  have hext_pos : 0 < (extSet hm₀ pref).card := by
    have hrem : L - m₀ ≤ R.card := by omega
    obtain ⟨f_rem⟩ := Function.Embedding.nonempty_of_card_le
      (α := Fin (L - m₀)) (β := {x : Fin d // x ∈ R}) (by simpa using hrem)
    let jfun : Fin L → Fin d := fun a =>
      if ha : a.val < m₀ then pref ⟨a.val, ha⟩
      else (f_rem ⟨a.val - m₀, by omega⟩).1
    have hj_inj : Function.Injective jfun := by
      intro a b hab
      dsimp only [jfun] at hab
      by_cases ha : a.val < m₀ <;> by_cases hb : b.val < m₀
      · simp only [ha, hb, ↓reduceDIte] at hab
        have hEq : (⟨a.val, ha⟩ : Fin m₀) = ⟨b.val, hb⟩ := pref.injective hab
        have hval : a.val = b.val := congrArg (fun z : Fin m₀ => z.val) hEq
        exact Fin.ext hval
      · simp only [ha, hb, ↓reduceDIte] at hab
        have hmemR : pref ⟨a.val, ha⟩ ∈ R := by rw [hab]; exact (f_rem ⟨b.val - m₀, by omega⟩).2
        have hmemP : pref ⟨a.val, ha⟩ ∈ Finset.univ.image pref :=
          Finset.mem_image.mpr ⟨(⟨a.val, ha⟩ : Fin m₀), Finset.mem_univ _, rfl⟩
        exact absurd hmemP (Finset.mem_sdiff.mp hmemR).2
      · simp only [ha, hb, ↓reduceDIte] at hab
        have hmemR : pref ⟨b.val, hb⟩ ∈ R := by rw [← hab]; exact (f_rem ⟨a.val - m₀, by omega⟩).2
        have hmemP : pref ⟨b.val, hb⟩ ∈ Finset.univ.image pref :=
          Finset.mem_image.mpr ⟨(⟨b.val, hb⟩ : Fin m₀), Finset.mem_univ _, rfl⟩
        exact absurd hmemP (Finset.mem_sdiff.mp hmemR).2
      · simp only [ha, hb, ↓reduceDIte] at hab
        have hval := f_rem.injective (Subtype.ext hab)
        have : a.val - m₀ = b.val - m₀ := congrArg Fin.val hval
        exact Fin.ext (by omega)
    let j0 : Fin L ↪ Fin d := ⟨jfun, hj_inj⟩
    have hj0_mem : j0 ∈ extSet hm₀ pref := by
      rw [extSet, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, fun a => by simp [j0, jfun, a.isLt]⟩
    exact Finset.card_pos.mpr ⟨j0, hj0_mem⟩
  -- Pick a reference S₀ ∈ R.powersetCard s to name the common fiber cardinality c
  have hpow_ne : (R.powersetCard s).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hemp
    have h0 := congrArg Finset.card hemp
    rw [hpow_card, Finset.card_empty] at h0
    have hs_le : s ≤ d - m₀ := by dsimp [s]; omega
    exact (Nat.choose_pos hs_le).ne' h0
  obtain ⟨S₀, hS₀⟩ := hpow_ne
  set c : ℕ := ((extSet hm₀ pref).filter fun j => suffixSet j m₀ ℓ = S₀).card
  have hsum_fiber :
      ∑ j ∈ extSet hm₀ pref, F (suffixSet j m₀ ℓ) =
        (c : ℝ) * ∑ S ∈ R.powersetCard s, F S := by
    rw [← Finset.sum_fiberwise_of_maps_to hmem_pow]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]]
    rw [Finset.sum_const, nsmul_eq_mul, hfiber_eq S hS S₀ hS₀]
  have hcard_eq : (extSet hm₀ pref).card = c * Nat.choose (d - m₀) s := by
    have h1 := Finset.card_eq_sum_card_fiberwise hmem_pow
    rw [h1]
    have h2 : ∑ S ∈ R.powersetCard s, ((extSet hm₀ pref).filter fun j => suffixSet j m₀ ℓ = S).card =
        ∑ _S ∈ R.powersetCard s, c :=
      Finset.sum_congr rfl fun S hS => hfiber_eq S hS S₀ hS₀
    rw [h2, Finset.sum_const, smul_eq_mul, hpow_card, mul_comm]
  have hc_pos : (0 : ℝ) < (c : ℝ) := by
    have : 0 < c * Nat.choose (d - m₀) s := by omega
    have hc0 : 0 < c := Nat.pos_of_mul_pos_right this
    exact Nat.cast_pos.mpr hc0
  have hch_pos : (0 : ℝ) < (Nat.choose (d - m₀) s : ℝ) := by
    have hs_le : s ≤ d - m₀ := by dsimp [s]; omega
    exact Nat.cast_pos.mpr (Nat.choose_pos hs_le)
  rw [hsum_fiber, hcard_eq, Nat.cast_mul, mul_inv]
  field_simp [hc_pos.ne', hch_pos.ne']

/-- Geometric series bound for reciprocal binomial coefficients in `Lemma 3.1`:
for `L ≥ 2`, `d ≥ 4 L`, `1 ≤ k ≤ L`, `t < k`, `m₀ = t (q - 1)`, `m₁ = (t + 1)(q - 1)`,
`∑_{ℓ ∈ [m₁, L)} 1 / C(d - m₀, ℓ + 1 - m₀) ≤ (3 / 2) / C(d - m₀, q)`. -/
lemma inv_choose_sum_le_three_halves {d L k t : ℕ}
    (hL : 2 ≤ L) (hd : 4 * L ≤ d) (hk1 : 1 ≤ k) (_hkL : k ≤ L) (ht : t < k) :
    let q := ceilDiv L k
    let m₀ := progTrunc L k t
    ∑ s ∈ Finset.Icc q (L - m₀), (1 : ℝ) / (Nat.choose (d - m₀) s : ℝ) ≤
      (3 / 2 : ℝ) / (Nat.choose (d - m₀) q : ℝ) := by
  intro q m₀
  have hq1 : 1 ≤ q := ceilDiv_pos (by omega) hk1
  have hm_lt : progTrunc L k k < L := progTrunc_last_lt (by omega) hk1
  have hm₀_le : m₀ ≤ progTrunc L k (t + 1) := Nat.mul_le_mul_right _ (Nat.le_succ t)
  have hm₁_le : progTrunc L k (t + 1) ≤ progTrunc L k k := Nat.mul_le_mul_right _ (by omega)
  have hq_le : q ≤ L - m₀ := by
    have hstep := progTrunc_step (L := L) (k := k) (t := t) (by omega) hk1
    omega
  -- Ratio step: 3 * C(d - m₀, s) ≤ C(d - m₀, s + 1) for s + 1 ≤ L - m₀
  have hstep_ratio : ∀ s : ℕ, s + 1 ≤ L - m₀ →
      3 * Nat.choose (d - m₀) s ≤ Nat.choose (d - m₀) (s + 1) := by
    intro s hs
    have hrec := Nat.choose_succ_right_eq (d - m₀) s
    have hdm : 3 * (s + 1) ≤ d - m₀ - s := by omega
    have h1 : 3 * (s + 1) * Nat.choose (d - m₀) s ≤ (d - m₀ - s) * Nat.choose (d - m₀) s :=
      Nat.mul_le_mul_right _ hdm
    have h2 : (d - m₀ - s) * Nat.choose (d - m₀) s = Nat.choose (d - m₀) (s + 1) * (s + 1) := by
      rw [mul_comm]; exact hrec.symm
    have h3 : (3 * Nat.choose (d - m₀) s) * (s + 1) ≤ Nat.choose (d - m₀) (s + 1) * (s + 1) := by
      calc (3 * Nat.choose (d - m₀) s) * (s + 1)
          = 3 * (s + 1) * Nat.choose (d - m₀) s := by ring
        _ ≤ Nat.choose (d - m₀) (s + 1) * (s + 1) := by rw [← h2]; exact h1
    exact Nat.le_of_mul_le_mul_right h3 (Nat.succ_pos s)
  -- Induction on r: 3^r * C(d - m₀, q) ≤ C(d - m₀, q + r) for q + r ≤ L - m₀
  have hpow_ratio : ∀ r : ℕ, q + r ≤ L - m₀ →
      3 ^ r * Nat.choose (d - m₀) q ≤ Nat.choose (d - m₀) (q + r) := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      calc 3 ^ (r + 1) * Nat.choose (d - m₀) q
          = 3 * (3 ^ r * Nat.choose (d - m₀) q) := by ring
        _ ≤ 3 * Nat.choose (d - m₀) (q + r) := Nat.mul_le_mul_left 3 (ih (by omega))
        _ ≤ Nat.choose (d - m₀) (q + r + 1) := hstep_ratio (q + r) (by omega)
        _ = Nat.choose (d - m₀) (q + (r + 1)) := by ring_nf
  have hch_q_pos : (0 : ℝ) < (Nat.choose (d - m₀) q : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  -- Reindex Icc q (L - m₀) as range (L - m₀ - q + 1)
  have hreindex :
      ∑ s ∈ Finset.Icc q (L - m₀), (1 : ℝ) / (Nat.choose (d - m₀) s : ℝ) =
        ∑ r ∈ Finset.range (L - m₀ - q + 1), (1 : ℝ) / (Nat.choose (d - m₀) (q + r) : ℝ) := by
    refine Finset.sum_bij (fun s _ => s - q) ?_ ?_ ?_ ?_
    · intro s hs
      have hs' := Finset.mem_Icc.mp hs
      exact Finset.mem_range.mpr (by omega)
    · intro s₁ hs₁ s₂ hs₂ h
      have h1 := Finset.mem_Icc.mp hs₁
      have h2 := Finset.mem_Icc.mp hs₂
      omega
    · intro r hr
      have hr' := Finset.mem_range.mp hr
      exact ⟨q + r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro s hs
      have h1 := Finset.mem_Icc.mp hs
      rw [Nat.add_sub_cancel' h1.1]
  rw [hreindex]
  have hterm : ∀ r ∈ Finset.range (L - m₀ - q + 1),
      (1 : ℝ) / (Nat.choose (d - m₀) (q + r) : ℝ) ≤
        ((1 / 3 : ℝ) ^ r) / (Nat.choose (d - m₀) q : ℝ) := by
    intro r hr
    have hr' : q + r ≤ L - m₀ := by have := Finset.mem_range.mp hr; omega
    have hch_r_pos : (0 : ℝ) < (Nat.choose (d - m₀) (q + r) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hnat : ((3 ^ r : ℕ) : ℝ) * (Nat.choose (d - m₀) q : ℝ) ≤
        (Nat.choose (d - m₀) (q + r) : ℝ) := by
      exact_mod_cast hpow_ratio r hr'
    rw [Nat.cast_pow, Nat.cast_ofNat] at hnat
    rw [div_le_div_iff₀ hch_r_pos hch_q_pos, one_mul, one_div, inv_pow, inv_mul_eq_div]
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (3 : ℝ) ^ r)]
    linarith
  have hgeom : ∀ N : ℕ, ∑ r ∈ Finset.range N, (1 / 3 : ℝ) ^ r ≤ 3 / 2 := by
    intro N
    induction N with
    | zero => norm_num
    | succ N ih =>
      have hsum : ∑ r ∈ Finset.range (N + 1), (1 / 3 : ℝ) ^ r =
          (3 / 2 : ℝ) * (1 - (1 / 3 : ℝ) ^ (N + 1)) := by
        rw [geom_sum_eq (by norm_num : (1 / 3 : ℝ) ≠ 1)]
        ring
      rw [hsum]
      have hnn : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ (N + 1) := by positivity
      linarith
  calc ∑ r ∈ Finset.range (L - m₀ - q + 1), (1 : ℝ) / (Nat.choose (d - m₀) (q + r) : ℝ)
      ≤ ∑ r ∈ Finset.range (L - m₀ - q + 1), ((1 / 3 : ℝ) ^ r) / (Nat.choose (d - m₀) q : ℝ) :=
        Finset.sum_le_sum hterm
    _ = (∑ r ∈ Finset.range (L - m₀ - q + 1), (1 / 3 : ℝ) ^ r) / (Nat.choose (d - m₀) q : ℝ) := by
        rw [← Finset.sum_div]
    _ ≤ (3 / 2 : ℝ) / (Nat.choose (d - m₀) q : ℝ) :=
        div_le_div_of_nonneg_right (hgeom _) hch_q_pos.le

/-- **Lemma 3.1 (`lem:fourier`, Round-Specific Weighted-Parseval Fourier Contraction)**:
Fix `L ≥ 2`, `d ≥ 4 L`, `1 ≤ k ≤ L`, `t < k`, `q = ⌈L / k⌉`, `m₀ = t (q - 1)`, `m₁ = (t + 1)(q - 1)`.
For any injective prefix `pref : Fin m₀ ↪ Fin d` and any function `g : StaircaseSample d → ℝ`:
`Avg_{j ∈ extSet pref} [ (E_{P₀}[g · (P_j - P_j^{(≤ m₁)}) / P₀])² ]`
`  ≤ (3 / (8 L² · C(d - m₀, q))) * E_{P₀}[g²]`. -/
theorem weighted_parseval_fourier_contraction_round {d L k t : ℕ}
    (hL : 2 ≤ L) (hd : 4 * L ≤ d) (hk1 : 1 ≤ k) (hkL : k ≤ L) (ht : t < k)
    (pref : Fin (progTrunc L k t) ↪ Fin d) (g : StaircaseSample d → ℝ) :
    let q := ceilDiv L k
    let m₀ := progTrunc L k t
    let m₁ := progTrunc L k (t + 1)
    let hm₀ : m₀ ≤ L := le_of_lt (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega))
      (progTrunc_last_lt (by omega) hk1))
    ((extSet hm₀ pref).card : ℝ)⁻¹ *
      ∑ j ∈ extSet hm₀ pref,
        (unifExp (fun xy => g xy * (truncDensityRatio j L xy - truncDensityRatio j m₁ xy))) ^ 2
      ≤ (3 / (8 * (L : ℝ) ^ 2 * (Nat.choose (d - m₀) q : ℝ))) *
          unifExp (fun xy => (g xy) ^ 2) := by
  classical
  intro q m₀ m₁ hm₀
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq1 : 1 ≤ q := ceilDiv_pos (by omega) hk1
  have hm_lt : progTrunc L k k < L := progTrunc_last_lt (by omega) hk1
  have hm₀_le_m₁ : m₀ ≤ m₁ := Nat.mul_le_mul_right _ (Nat.le_succ t)
  have hm₁_lt : m₁ < L := lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hm_lt
  have hstep : m₁ + 1 - m₀ = q := progTrunc_step (L := L) (k := k) (t := t) (by omega) hk1
  let P_set : Finset (Fin d) := Finset.univ.image pref
  let R : Finset (Fin d) := Finset.univ \ P_set
  let idxSet : Finset (Fin L) := Finset.univ.filter fun ℓ : Fin L => m₁ ≤ ℓ.val
  -- Step 1: Express E_{P₀}[g * (P_j - P_j^{(≤ m₁)}) / P₀] = (1/(2L)) * ∑_{ℓ ∈ idxSet} yFourier g (prefixSet j (ℓ+1))
  have hexp_diff : ∀ j : Fin L ↪ Fin d,
      unifExp (fun xy => g xy * (truncDensityRatio j L xy - truncDensityRatio j m₁ xy)) =
        (1 / (2 * (L : ℝ))) * ∑ ℓ ∈ idxSet, yFourier g (prefixSet j (ℓ.val + 1)) := by
    intro j
    simp_rw [truncDensityRatio_sub_eq]
    unfold unifExp yFourier
    simp_rw [mul_left_comm (g _), Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    unfold unifExp
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun xy _ => by ring
  -- Step 2: Weighted Cauchy-Schwarz on idxSet with weights w_ℓ = C(d - m₀, ℓ + 1 - m₀)
  let w : Fin L → ℝ := fun ℓ => (Nat.choose (d - m₀) (ℓ.val + 1 - m₀) : ℝ)
  have hw_pos : ∀ ℓ ∈ idxSet, 0 < w ℓ := by
    intro ℓ hℓ
    have hℓ_ge : m₁ ≤ ℓ.val := (Finset.mem_filter.mp hℓ).2
    have hle : ℓ.val + 1 - m₀ ≤ d - m₀ := by omega
    exact Nat.cast_pos.mpr (Nat.choose_pos hle)
  have hcs_pt : ∀ j : Fin L ↪ Fin d,
      (unifExp (fun xy => g xy * (truncDensityRatio j L xy - truncDensityRatio j m₁ xy))) ^ 2 ≤
        (1 / (4 * (L : ℝ) ^ 2)) *
          (∑ ℓ ∈ idxSet, 1 / w ℓ) *
          (∑ ℓ ∈ idxSet, w ℓ * (yFourier g (prefixSet j (ℓ.val + 1))) ^ 2) := by
    intro j
    rw [hexp_diff, mul_pow]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq idxSet
      (fun ℓ => 1 / Real.sqrt (w ℓ))
      (fun ℓ => Real.sqrt (w ℓ) * yFourier g (prefixSet j (ℓ.val + 1)))
    have hlhs : ∑ ℓ ∈ idxSet, (1 / Real.sqrt (w ℓ)) *
        (Real.sqrt (w ℓ) * yFourier g (prefixSet j (ℓ.val + 1))) =
        ∑ ℓ ∈ idxSet, yFourier g (prefixSet j (ℓ.val + 1)) := by
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      have hsp : Real.sqrt (w ℓ) ≠ 0 := (Real.sqrt_pos.mpr (hw_pos ℓ hℓ)).ne'
      field_simp [hsp]
    have hr1 : ∑ ℓ ∈ idxSet, (1 / Real.sqrt (w ℓ)) ^ 2 = ∑ ℓ ∈ idxSet, 1 / w ℓ := by
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      rw [div_pow, one_pow, Real.sq_sqrt (hw_pos ℓ hℓ).le]
    have hr2 : ∑ ℓ ∈ idxSet, (Real.sqrt (w ℓ) * yFourier g (prefixSet j (ℓ.val + 1))) ^ 2 =
        ∑ ℓ ∈ idxSet, w ℓ * (yFourier g (prefixSet j (ℓ.val + 1))) ^ 2 := by
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      rw [mul_pow, Real.sq_sqrt (hw_pos ℓ hℓ).le]
    rw [hlhs, hr1, hr2] at hcs
    have hconst : (1 / (2 * (L : ℝ))) ^ 2 = 1 / (4 * (L : ℝ) ^ 2) := by ring
    rw [hconst, mul_assoc]
    exact mul_le_mul_of_nonneg_left hcs (by positivity)
  -- Step 3: Average the second factor over j ∈ extSet hm₀ pref using avg_extSet_suffixSet
  have hprefix_eq : ∀ j ∈ extSet hm₀ pref, ∀ ℓ ∈ idxSet,
      prefixSet j (ℓ.val + 1) = P_set ∪ suffixSet j m₀ ℓ.val := by
    intro j hj ℓ hℓ
    have hj_pref : ∀ a : Fin m₀, j ⟨a.val, by omega⟩ = pref a := (Finset.mem_filter.mp hj).2
    have hℓ_ge : m₁ ≤ ℓ.val := (Finset.mem_filter.mp hℓ).2
    ext x
    simp only [prefixSet, P_set, suffixSet, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, ha_lt, rfl⟩
      by_cases ham : a.val < m₀
      · left
        refine ⟨⟨a.val, ham⟩, ?_⟩
        exact (hj_pref ⟨a.val, ham⟩).symm
      · right
        exact ⟨a, ⟨by omega, by omega⟩, rfl⟩
    · rintro (⟨b, rfl⟩ | ⟨a, ⟨_, ha_le⟩, rfl⟩)
      · have hb_lt : b.val < m₀ := b.isLt
        exact ⟨⟨b.val, by omega⟩, by dsimp; omega, hj_pref b⟩
      · exact ⟨a, by omega, rfl⟩
  have havg_second :
      ((extSet hm₀ pref).card : ℝ)⁻¹ *
        ∑ j ∈ extSet hm₀ pref, ∑ ℓ ∈ idxSet, w ℓ * (yFourier g (prefixSet j (ℓ.val + 1))) ^ 2
      ≤ unifExp (fun xy => (g xy) ^ 2) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    have hterm_eq : ∀ ℓ ∈ idxSet,
        ((extSet hm₀ pref).card : ℝ)⁻¹ *
          ∑ j ∈ extSet hm₀ pref, w ℓ * (yFourier g (prefixSet j (ℓ.val + 1))) ^ 2 =
          ∑ S ∈ R.powersetCard (ℓ.val + 1 - m₀), (yFourier g (P_set ∪ S)) ^ 2 := by
      intro ℓ hℓ
      have hℓ_ge : m₁ ≤ ℓ.val := (Finset.mem_filter.mp hℓ).2
      rw [← Finset.mul_sum, ← mul_assoc, mul_comm _ (w ℓ), mul_assoc]
      have hcongr : ∑ j ∈ extSet hm₀ pref, (yFourier g (prefixSet j (ℓ.val + 1))) ^ 2 =
          ∑ j ∈ extSet hm₀ pref, (yFourier g (P_set ∪ suffixSet j m₀ ℓ.val)) ^ 2 :=
        Finset.sum_congr rfl fun j hj => by rw [hprefix_eq j hj ℓ hℓ]
      rw [hcongr]
      have havg := avg_extSet_suffixSet (d := d) (L := L) (m₀ := m₀) (ℓ := ℓ.val)
        (by omega) hm₀ (by omega) ℓ.isLt pref (fun S => (yFourier g (P_set ∪ S)) ^ 2)
      rw [havg]
      have hw_ne : w ℓ ≠ 0 := (hw_pos ℓ hℓ).ne'
      dsimp only [w] at hw_ne ⊢
      rw [← mul_assoc, mul_inv_cancel₀ hw_ne, one_mul]
    rw [Finset.sum_congr rfl hterm_eq]
    -- Map (ℓ, S) ↦ P_set ∪ S is injective because different ℓ give different cardinalities
    let fam : Finset (Finset (Fin d)) :=
      idxSet.biUnion fun ℓ => (R.powersetCard (ℓ.val + 1 - m₀)).image (fun S => P_set ∪ S)
    have hdisj_idx : Set.PairwiseDisjoint (idxSet : Set (Fin L))
        (fun ℓ => (R.powersetCard (ℓ.val + 1 - m₀)).image (fun S => P_set ∪ S)) := by
      intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro A hA₁ hA₂
      obtain ⟨S₁, hS₁, rfl⟩ := Finset.mem_image.mp hA₁
      obtain ⟨S₂, hS₂, hEq⟩ := Finset.mem_image.mp hA₂
      obtain ⟨hS₁R, hS₁c⟩ := Finset.mem_powersetCard.mp hS₁
      obtain ⟨hS₂R, hS₂c⟩ := Finset.mem_powersetCard.mp hS₂
      have hd₁ : Disjoint P_set S₁ := Finset.disjoint_sdiff.mono_right hS₁R
      have hd₂ : Disjoint P_set S₂ := Finset.disjoint_sdiff.mono_right hS₂R
      have hc := congrArg Finset.card hEq
      rw [Finset.card_union_of_disjoint hd₁, Finset.card_union_of_disjoint hd₂, hS₁c, hS₂c] at hc
      have hℓ₁_ge : m₁ ≤ ℓ₁.val := (Finset.mem_filter.mp hℓ₁).2
      have hℓ₂_ge : m₁ ≤ ℓ₂.val := (Finset.mem_filter.mp hℓ₂).2
      exact hne (Fin.ext (by omega))
    have hsum_eq :
        ∑ ℓ ∈ idxSet, ∑ S ∈ R.powersetCard (ℓ.val + 1 - m₀), (yFourier g (P_set ∪ S)) ^ 2 =
          ∑ A ∈ fam, (yFourier g A) ^ 2 := by
      rw [Finset.sum_biUnion hdisj_idx]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [Finset.sum_image]
      intro S₁ hS₁ S₂ hS₂ hEq
      dsimp only at hEq
      have hS₁R := (Finset.mem_powersetCard.mp hS₁).1
      have hS₂R := (Finset.mem_powersetCard.mp hS₂).1
      have hd₁ : Disjoint P_set S₁ := Finset.disjoint_sdiff.mono_right hS₁R
      have hd₂ : Disjoint P_set S₂ := Finset.disjoint_sdiff.mono_right hS₂R
      ext x
      constructor
      · intro hx
        have hmem : x ∈ P_set ∪ S₂ := by rw [← hEq]; exact Finset.mem_union_right _ hx
        rcases Finset.mem_union.mp hmem with hP | hS
        · exact absurd hP (Finset.disjoint_right.mp hd₁ hx)
        · exact hS
      · intro hx
        have hmem : x ∈ P_set ∪ S₁ := by rw [hEq]; exact Finset.mem_union_right _ hx
        rcases Finset.mem_union.mp hmem with hP | hS
        · exact absurd hP (Finset.disjoint_right.mp hd₂ hx)
        · exact hS
    rw [hsum_eq]
    calc ∑ A ∈ fam, (yFourier g A) ^ 2
        ≤ ∑ A : Finset (Fin d), (yFourier g A) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      _ ≤ unifExp (fun xy => (g xy) ^ 2) := bessel_yWalsh g
  -- Step 4: Bound first factor ∑_{ℓ ∈ idxSet} 1 / w ℓ using inv_choose_sum_le_three_halves
  have hfirst_eq :
      ∑ ℓ ∈ idxSet, 1 / w ℓ =
        ∑ s ∈ Finset.Icc q (L - m₀), (1 : ℝ) / (Nat.choose (d - m₀) s : ℝ) := by
    refine Finset.sum_bij (fun ℓ _ => ℓ.val + 1 - m₀) ?_ ?_ ?_ ?_
    · intro ℓ hℓ
      have hℓ_ge : m₁ ≤ ℓ.val := (Finset.mem_filter.mp hℓ).2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ h
      have h1 : m₁ ≤ ℓ₁.val := (Finset.mem_filter.mp hℓ₁).2
      have h2 : m₁ ≤ ℓ₂.val := (Finset.mem_filter.mp hℓ₂).2
      exact Fin.ext (by omega)
    · intro s hs
      have hs' := Finset.mem_Icc.mp hs
      refine ⟨⟨m₀ + s - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · dsimp; omega
      · dsimp; omega
    · intro _ _; rfl
  have hfirst_le :
      ∑ ℓ ∈ idxSet, 1 / w ℓ ≤ (3 / 2 : ℝ) / (Nat.choose (d - m₀) q : ℝ) := by
    rw [hfirst_eq]
    exact inv_choose_sum_le_three_halves hL hd hk1 hkL ht
  -- Step 5: Combine all steps
  calc ((extSet hm₀ pref).card : ℝ)⁻¹ *
        ∑ j ∈ extSet hm₀ pref,
          (unifExp (fun xy => g xy * (truncDensityRatio j L xy - truncDensityRatio j m₁ xy))) ^ 2
      ≤ ((extSet hm₀ pref).card : ℝ)⁻¹ *
          ∑ j ∈ extSet hm₀ pref,
            ((1 / (4 * (L : ℝ) ^ 2)) * (∑ ℓ ∈ idxSet, 1 / w ℓ) *
              (∑ ℓ ∈ idxSet, w ℓ * (yFourier g (prefixSet j (ℓ.val + 1))) ^ 2)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hcs_pt j) (by positivity)
    _ = ((1 / (4 * (L : ℝ) ^ 2)) * (∑ ℓ ∈ idxSet, 1 / w ℓ)) *
          (((extSet hm₀ pref).card : ℝ)⁻¹ *
            ∑ j ∈ extSet hm₀ pref,
              ∑ ℓ ∈ idxSet, w ℓ * (yFourier g (prefixSet j (ℓ.val + 1))) ^ 2) := by
        rw [← Finset.mul_sum]; ring
    _ ≤ ((1 / (4 * (L : ℝ) ^ 2)) * ((3 / 2 : ℝ) / (Nat.choose (d - m₀) q : ℝ))) *
          unifExp (fun xy => (g xy) ^ 2) := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left hfirst_le (by positivity))
          havg_second
          (mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ =>
            Finset.sum_nonneg fun ℓ hℓ => mul_nonneg (hw_pos ℓ hℓ).le (sq_nonneg _)))
          (by positivity)
    _ = (3 / (8 * (L : ℝ) ^ 2 * (Nat.choose (d - m₀) q : ℝ))) *
          unifExp (fun xy => (g xy) ^ 2) := by ring

/-- **Lemma 3.1 (`lem:fourier`, Uniform Weighted-Parseval Fourier Contraction on Truncated Staircases)**:
Derived from the sharper round-specific bound `weighted_parseval_fourier_contraction_round` by
binomial monotonicity `C(d - m_{k-1}, q) ≤ C(d - m₀, q)`. -/
theorem weighted_parseval_fourier_contraction {d L k t : ℕ}
    (hL : 2 ≤ L) (hd : 4 * L ≤ d) (hk1 : 1 ≤ k) (hkL : k ≤ L) (ht : t < k)
    (pref : Fin (progTrunc L k t) ↪ Fin d) (g : StaircaseSample d → ℝ) :
    let q := ceilDiv L k
    let m₀ := progTrunc L k t
    let m₁ := progTrunc L k (t + 1)
    let hm₀ : m₀ ≤ L := le_of_lt (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega))
      (progTrunc_last_lt (by omega) hk1))
    ((extSet hm₀ pref).card : ℝ)⁻¹ *
      ∑ j ∈ extSet hm₀ pref,
        (unifExp (fun xy => g xy * (truncDensityRatio j L xy - truncDensityRatio j m₁ xy))) ^ 2
      ≤ (3 / (8 * (L : ℝ) ^ 2 * (Nat.choose (d - progTrunc L k (k - 1)) q : ℝ))) *
          unifExp (fun xy => (g xy) ^ 2) := by
  intro q m₀ m₁ hm₀
  have hround := weighted_parseval_fourier_contraction_round hL hd hk1 hkL ht pref g
  have hmono : Nat.choose (d - progTrunc L k (k - 1)) q ≤ Nat.choose (d - m₀) q := by
    refine Nat.choose_le_choose q ?_
    have : m₀ ≤ progTrunc L k (k - 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hch_k_pos : (0 : ℝ) < (Nat.choose (d - progTrunc L k (k - 1)) q : ℝ) := by
    have hm_lt : progTrunc L k k < L := progTrunc_last_lt (by omega) hk1
    have hq_le : q ≤ L := ceilDiv_le hk1
    have hm_km1 : progTrunc L k (k - 1) ≤ progTrunc L k k := Nat.mul_le_mul_right _ (by omega)
    exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hg2_nn : 0 ≤ unifExp (fun xy => (g xy) ^ 2) :=
    Finset.sum_nonneg fun xy _ => mul_nonneg (unifSampleProb_pos d).le (sq_nonneg _)
  have hcoeff :
      3 / (8 * (L : ℝ) ^ 2 * (Nat.choose (d - m₀) q : ℝ)) ≤
        3 / (8 * (L : ℝ) ^ 2 * (Nat.choose (d - progTrunc L k (k - 1)) q : ℝ)) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hmono) (by positivity))
  exact hround.trans (mul_le_mul_of_nonneg_right hcoeff hg2_nn)

end StaircaseAndFourier

/-! ### Section 4: One-Sided Clipping (`Lemma A.1`) & Single-User Pure / Approx-LDP Contraction -/

section OneSidedClippingAndSingleUser

/-- Finite mixture of probability measures `channelMix P Q := ∑ x, ofReal (P x) • Q x`. -/
noncomputable def channelMix {𝒳 𝒵 : Type*} [Fintype 𝒳] [MeasurableSpace 𝒵]
    (P : 𝒳 → ℝ) (Q : 𝒳 → Measure 𝒵) : Measure 𝒵 :=
  ∑ x : 𝒳, ENNReal.ofReal (P x) • Q x

lemma channelMix_apply {𝒳 𝒵 : Type*} [Fintype 𝒳] [MeasurableSpace 𝒵]
    (P : 𝒳 → ℝ) (Q : 𝒳 → Measure 𝒵) (s : Set 𝒵) :
    channelMix P Q s = ∑ x : 𝒳, ENNReal.ofReal (P x) * Q x s := by
  classical
  unfold channelMix
  have hgen : ∀ S : Finset 𝒳,
      (∑ x ∈ S, ENNReal.ofReal (P x) • Q x) s = ∑ x ∈ S, ENNReal.ofReal (P x) * Q x s := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]
      simp [smul_eq_mul]
  exact hgen Finset.univ

lemma isProbabilityMeasure_channelMix {𝒳 𝒵 : Type*} [Fintype 𝒳] [MeasurableSpace 𝒵]
    {P : 𝒳 → ℝ} (hP_nn : ∀ x, 0 ≤ P x) (hP_sum : ∑ x, P x = 1)
    (Q : 𝒳 → Measure 𝒵) [∀ x, IsProbabilityMeasure (Q x)] :
    IsProbabilityMeasure (channelMix P Q) := by
  refine ⟨?_⟩
  rw [channelMix_apply]
  simp_rw [measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => hP_nn x), hP_sum, ENNReal.ofReal_one]

lemma channelMix_toReal {𝒳 𝒵 : Type*} [Fintype 𝒳] [MeasurableSpace 𝒵]
    {P : 𝒳 → ℝ} (hP_nn : ∀ x, 0 ≤ P x)
    (Q : 𝒳 → Measure 𝒵) [∀ x, IsProbabilityMeasure (Q x)] (s : Set 𝒵) :
    (channelMix P Q s).toReal = ∑ x : 𝒳, P x * (Q x s).toReal := by
  rw [channelMix_apply, ENNReal.toReal_sum (fun x _ =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (Q x) s))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hP_nn x)]

private lemma lintegral_finset_sum_local {ι 𝒵 : Type*} [MeasurableSpace 𝒵] (μ : Measure 𝒵)
    (S : Finset ι) {f : ι → 𝒵 → ℝ≥0∞} (hf : ∀ i ∈ S, Measurable (f i)) :
    ∫⁻ z, ∑ i ∈ S, f i z ∂μ = ∑ i ∈ S, ∫⁻ z, f i z ∂μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : Measurable (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, Measurable (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left hfa, ih hfs]

private lemma integrable_finset_sum_local {ι 𝒵 : Type*} [MeasurableSpace 𝒵] (μ : Measure 𝒵)
    (S : Finset ι) {f : ι → 𝒵 → ℝ} (hf : ∀ i ∈ S, Integrable (f i) μ) :
    Integrable (fun z => ∑ i ∈ S, f i z) μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, Integrable (f i) μ := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    exact hfa.add (ih hfs)

private lemma integral_finset_sum_local {ι 𝒵 : Type*} [MeasurableSpace 𝒵] (μ : Measure 𝒵)
    (S : Finset ι) {f : ι → 𝒵 → ℝ} (hf : ∀ i ∈ S, Integrable (f i) μ) :
    ∫ z, ∑ i ∈ S, f i z ∂μ = ∑ i ∈ S, ∫ z, f i z ∂μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, Integrable (f i) μ := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add hfa (integrable_finset_sum_local μ s hfs), ih hfs]

/-- Mixture of density-defined channels `Qt x = ν.withDensity (ofReal ∘ r x)` equals
`ν.withDensity (ofReal ∘ (fun z => ∑ x, P x * r x z))`. -/
lemma channelMix_withDensity {𝒳 𝒵 : Type*} [Fintype 𝒳] [MeasurableSpace 𝒵]
    (ν : Measure 𝒵) {P : 𝒳 → ℝ} (hP_nn : ∀ x, 0 ≤ P x)
    {r : 𝒳 → 𝒵 → ℝ} (hr_m : ∀ x, Measurable (r x)) (hr_nn : ∀ x z, 0 ≤ r x z) :
    channelMix P (fun x => ν.withDensity (fun z => ENNReal.ofReal (r x z))) =
      ν.withDensity (fun z => ENNReal.ofReal (∑ x : 𝒳, P x * r x z)) := by
  ext s hs
  rw [channelMix_apply, withDensity_apply _ hs]
  simp_rw [withDensity_apply _ hs, ← lintegral_const_mul _ (hr_m _).ennreal_ofReal]
  rw [← lintegral_finset_sum_local (ν.restrict s) Finset.univ
        (f := fun x z => ENNReal.ofReal (P x) * ENNReal.ofReal (r x z))
        fun x _ => measurable_const.mul (hr_m x).ennreal_ofReal]
  refine setLIntegral_congr_fun hs fun z _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun x _ => mul_nonneg (hP_nn x) (hr_nn x z))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [ENNReal.ofReal_mul (hP_nn x)]

/-- Hahn decomposition helper for two `withDensity` measures sharing a base measure `ν`:
`s = {z | f z < g z}` is a Hahn decomposition of `(ν.withDensity (ofReal ∘ f), ν.withDensity (ofReal ∘ g))`. -/
private lemma isHahnDecomposition_withDensity_lt {𝒵 : Type*} [MeasurableSpace 𝒵]
    (ν : Measure 𝒵) {f g : 𝒵 → ℝ} (hf_m : Measurable f) (hg_m : Measurable g) :
    IsHahnDecomposition
      (ν.withDensity (fun z => ENNReal.ofReal (f z)))
      (ν.withDensity (fun z => ENNReal.ofReal (g z)))
      {z | f z < g z} := by
  have hs : MeasurableSet {z | f z < g z} := measurableSet_lt hf_m hg_m
  refine ⟨hs, ?_, ?_⟩
  · rw [Measure.le_iff]
    intro t ht
    rw [Measure.restrict_apply ht, Measure.restrict_apply ht,
        withDensity_apply _ (ht.inter hs), withDensity_apply _ (ht.inter hs)]
    refine setLIntegral_mono' (ht.inter hs) fun z hz => ?_
    exact ENNReal.ofReal_le_ofReal (le_of_lt hz.2)
  · rw [Measure.le_iff]
    intro t ht
    rw [Measure.restrict_apply ht, Measure.restrict_apply ht,
        withDensity_apply _ (ht.inter hs.compl), withDensity_apply _ (ht.inter hs.compl)]
    refine setLIntegral_mono' (ht.inter hs.compl) fun z hz => ?_
    exact ENNReal.ofReal_le_ofReal (not_lt.mp hz.2)

/-- **Lemma A.1 (One-Sided Clipping of $(\varepsilon, \delta)$-LDP Channels)** on an arbitrary
measurable output space `𝒵`:
Given a finite domain `𝒳`, a full-support distribution `P₀` on `𝒳`, and any `(ε, δ)`-LDP channel
`Q : 𝒳 → Measure 𝒵` (`ε > 0, δ ≥ 0`), there exists a measurable density `r : 𝒳 → 𝒵 → ℝ` wrt
`ν := channelMix P₀ Q` such that `Qt x := ν.withDensity (ofReal ∘ r x)` satisfies:
1. `∀ x, IsProbabilityMeasure (Qt x)` and `∀ x z, exp (-ε) ≤ r x z ∧ r x z ≤ exp ε`;
2. `PureDP Qt (fun _ _ => True) (2 * ε)`;
3. `∀ x, tvProb (Q x) (Qt x) ≤ δ` (with NO `1 / (1 - exp (-ε))` blowup!). -/
theorem one_sided_clip_approx_ldp {𝒳 𝒵 : Type*} [Fintype 𝒳] [MeasurableSpace 𝒵]
    (P₀ : 𝒳 → ℝ) (hP₀_pos : ∀ x, 0 < P₀ x) (hP₀_sum : ∑ x, P₀ x = 1)
    (Q : 𝒳 → Measure 𝒵) [∀ x, IsProbabilityMeasure (Q x)]
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ)
    (hQ : ApproxDP Q (fun _ _ => True) ε δ) :
    let ν := channelMix P₀ Q
    ∃ r : 𝒳 → 𝒵 → ℝ,
      (∀ x, Measurable (r x)) ∧
      (∀ x z, Real.exp (-ε) ≤ r x z ∧ r x z ≤ Real.exp ε) ∧
      (∀ x, IsProbabilityMeasure (ν.withDensity (fun z => ENNReal.ofReal (r x z)))) ∧
      PureDP (fun x => ν.withDensity (fun z => ENNReal.ofReal (r x z))) (fun _ _ => True) (2 * ε) ∧
      (∀ x, tvProb (Q x) (ν.withDensity (fun z => ENNReal.ofReal (r x z))) ≤ δ) := by
  intro ν
  have hP₀_nn : ∀ x, 0 ≤ P₀ x := fun x => (hP₀_pos x).le
  have : IsProbabilityMeasure ν := isProbabilityMeasure_channelMix hP₀_nn hP₀_sum Q
  set a : ℝ := Real.exp (-ε)
  set b : ℝ := Real.exp ε
  have ha_pos : 0 < a := Real.exp_pos (-ε)
  have ha_lt1 : a < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1_lt_b : 1 < b := Real.one_lt_exp_iff.mpr hε
  have hb_pos : 0 < b := lt_trans zero_lt_one h1_lt_b
  have hab_mul : a * b = 1 := by
    dsimp [a, b]; rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  -- Absolute continuity Q x ≪ ν
  have hac : ∀ x, Q x ≪ ν := by
    intro x s hs
    have hle : ENNReal.ofReal (P₀ x) * Q x s ≤ ν s := by
      rw [channelMix_apply]
      exact Finset.single_le_sum (f := fun y => ENNReal.ofReal (P₀ y) * Q y s)
        (fun _ _ => by positivity) (Finset.mem_univ x)
    rw [hs, nonpos_iff_eq_zero, mul_eq_zero] at hle
    exact hle.resolve_left (ENNReal.ofReal_pos.mpr (hP₀_pos x)).ne'
  -- Averaged (ε, δ) inequalities against ν
  have hdp_upper : ∀ x (E : Set 𝒵), MeasurableSet E →
      (Q x E).toReal - b * (ν E).toReal ≤ δ := by
    intro x E hE
    have havg : ∑ x' : 𝒳, P₀ x' * (Q x E).toReal ≤
        ∑ x' : 𝒳, P₀ x' * (b * (Q x' E).toReal + δ) :=
      Finset.sum_le_sum fun x' _ =>
        mul_le_mul_of_nonneg_left (approxDP_toReal hQ hδ trivial hE) (hP₀_nn x')
    rw [← Finset.sum_mul, hP₀_sum, one_mul] at havg
    have hrhs : ∑ x' : 𝒳, P₀ x' * (b * (Q x' E).toReal + δ) = b * (ν E).toReal + δ := by
      have hterm : ∀ x', P₀ x' * (b * (Q x' E).toReal + δ) =
          b * (P₀ x' * (Q x' E).toReal) + P₀ x' * δ := fun x' => by ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hP₀_sum, one_mul,
          channelMix_toReal hP₀_nn Q E]
    linarith
  have hdp_lower : ∀ x (E : Set 𝒵), MeasurableSet E →
      a * (ν E).toReal - (Q x E).toReal ≤ a * δ := by
    intro x E hE
    have havg : ∑ x' : 𝒳, P₀ x' * (Q x' E).toReal ≤
        ∑ x' : 𝒳, P₀ x' * (b * (Q x E).toReal + δ) :=
      Finset.sum_le_sum fun x' _ =>
        mul_le_mul_of_nonneg_left (approxDP_toReal hQ hδ trivial hE) (hP₀_nn x')
    rw [← channelMix_toReal hP₀_nn Q E, ← Finset.sum_mul, hP₀_sum, one_mul] at havg
    have hmul := mul_le_mul_of_nonneg_left havg ha_pos.le
    have hsimp : a * (b * (Q x E).toReal + δ) = (Q x E).toReal + a * δ := by
      linear_combination (Q x E).toReal * hab_mul
    linarith
  -- Define densities q x, clipped densities h x, clipped masses Z x, and normalized densities r x
  let q : 𝒳 → 𝒵 → ℝ := fun x z => ((Q x).rnDeriv ν z).toReal
  let h : 𝒳 → 𝒵 → ℝ := fun x z => min b (max a (q x z))
  let Z : 𝒳 → ℝ := fun x => ∫ z, h x z ∂ν
  let r : 𝒳 → 𝒵 → ℝ := fun x z =>
    if Z x < 1 then
      let lam := (1 - Z x) / (b - Z x)
      (1 - lam) * h x z + lam * b
    else if 1 < Z x then
      let lam := (Z x - 1) / (Z x - a)
      (1 - lam) * h x z + lam * a
    else
      h x z
  have hq_m : ∀ x, Measurable (q x) := fun x => (Measure.measurable_rnDeriv (Q x) ν).ennreal_toReal
  have hh_m : ∀ x, Measurable (h x) := fun x => measurable_const.min (measurable_const.max (hq_m x))
  have hh_bounds : ∀ x z, a ≤ h x z ∧ h x z ≤ b := fun x z =>
    ⟨le_min (le_trans ha_lt1.le h1_lt_b.le) (le_max_left _ _), min_le_left _ _⟩
  have hh_int : ∀ x, Integrable (h x) ν := fun x =>
    Integrable.of_bound (hh_m x).aestronglyMeasurable b (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_trans ha_pos.le (hh_bounds x z).1)]
      exact (hh_bounds x z).2)
  have hZ_bounds : ∀ x, a ≤ Z x ∧ Z x ≤ b := fun x => by
    constructor
    · calc a = ∫ _z, a ∂ν := by simp
        _ ≤ ∫ z, h x z ∂ν := integral_mono (integrable_const a) (hh_int x) (fun z => (hh_bounds x z).1)
    · calc ∫ z, h x z ∂ν ≤ ∫ _z, b ∂ν :=
            integral_mono (hh_int x) (integrable_const b) (fun z => (hh_bounds x z).2)
        _ = b := by simp
  have hr_m : ∀ x, Measurable (r x) := fun x => by
    dsimp only [r]
    split_ifs
    · exact (measurable_const.mul (hh_m x)).add measurable_const
    · exact (measurable_const.mul (hh_m x)).add measurable_const
    · exact hh_m x
  have hr_bounds : ∀ x z, a ≤ r x z ∧ r x z ≤ b := fun x z => by
    dsimp only [r]
    split_ifs with hlt hgt
    · have hden : 0 < b - Z x := by linarith
      set lam := (1 - Z x) / (b - Z x)
      have hlam0 : 0 ≤ lam := div_nonneg (by linarith) hden.le
      have hlam1 : lam ≤ 1 := (div_le_one hden).mpr (by linarith)
      constructor <;> nlinarith [(hh_bounds x z).1, (hh_bounds x z).2]
    · have hden : 0 < Z x - a := by linarith
      set lam := (Z x - 1) / (Z x - a)
      have hlam0 : 0 ≤ lam := div_nonneg (by linarith) hden.le
      have hlam1 : lam ≤ 1 := (div_le_one hden).mpr (by linarith)
      constructor <;> nlinarith [(hh_bounds x z).1, (hh_bounds x z).2]
    · exact hh_bounds x z
  have hr_int : ∀ x, Integrable (r x) ν := fun x =>
    Integrable.of_bound (hr_m x).aestronglyMeasurable b (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_trans ha_pos.le (hr_bounds x z).1)]
      exact (hr_bounds x z).2)
  have hr_sum : ∀ x, ∫ z, r x z ∂ν = 1 := fun x => by
    dsimp only [r]
    split_ifs with hlt hgt
    · have hden : b - Z x ≠ 0 := by linarith
      rw [integral_add ((hh_int x).const_mul _) (integrable_const _), integral_const_mul,
          integral_const]
      simp only [probReal_univ, smul_eq_mul, one_mul]
      change (1 - (1 - Z x) / (b - Z x)) * Z x + (1 - Z x) / (b - Z x) * b = 1
      field_simp [hden]; ring
    · have hden : Z x - a ≠ 0 := by linarith
      rw [integral_add ((hh_int x).const_mul _) (integrable_const _), integral_const_mul,
          integral_const]
      simp only [probReal_univ, smul_eq_mul, one_mul]
      change (1 - (Z x - 1) / (Z x - a)) * Z x + (Z x - 1) / (Z x - a) * a = 1
      field_simp [hden]; ring
    · have : Z x = 1 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      exact this
  have hQt_prob : ∀ x, IsProbabilityMeasure (ν.withDensity (fun z => ENNReal.ofReal (r x z))) := by
    intro x
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal (hr_int x)
          (ae_of_all _ fun z => le_trans ha_pos.le (hr_bounds x z).1),
        hr_sum x, ENNReal.ofReal_one]
  -- Pure 2ε-DP of Qt
  have hQt_dp : PureDP (fun x => ν.withDensity (fun z => ENNReal.ofReal (r x z)))
      (fun _ _ => True) (2 * ε) := by
    intro x y _ s hs
    rw [withDensity_apply _ hs, withDensity_apply _ hs,
        ← lintegral_const_mul _ (hr_m y).ennreal_ofReal]
    refine setLIntegral_mono' hs fun z _ => ?_
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hmul_b : Real.exp (2 * ε) * a = b := by
      dsimp [a, b]; rw [← Real.exp_add]; congr 1; ring
    have h1 : b ≤ Real.exp (2 * ε) * r y z := by
      rw [← hmul_b]; exact mul_le_mul_of_nonneg_left (hr_bounds y z).1 (Real.exp_nonneg _)
    exact (hr_bounds x z).2.trans h1
  -- Q x = ν.withDensity (ofReal ∘ q x)
  have hQ_eq_wd : ∀ x, Q x = ν.withDensity (fun z => ENNReal.ofReal (q x z)) := by
    intro x
    rw [← Measure.withDensity_rnDeriv_eq (Q x) ν (hac x)]
    refine withDensity_congr_ae ?_
    filter_upwards [Measure.rnDeriv_lt_top (Q x) ν] with z hz
    exact (ENNReal.ofReal_toReal hz.ne).symm
  -- Total variation bound tvProb (Q x) (Qt x) ≤ δ
  have htv_le : ∀ x, tvProb (Q x) (ν.withDensity (fun z => ENNReal.ofReal (r x z))) ≤ δ := by
    intro x
    let Qt_x := ν.withDensity (fun z => ENNReal.ofReal (r x z))
    have : IsProbabilityMeasure Qt_x := hQt_prob x
    by_cases hgt : 1 < Z x
    · -- Case Z x > 1: use Hahn decomposition S_x = {z | q x z < r x z} = {z | q x z < a}
      have hnotlt : ¬ Z x < 1 := not_lt.mpr hgt.le
      have hden : 0 < Z x - a := by linarith
      set lam := (Z x - 1) / (Z x - a)
      have hlam_pos : 0 < lam := div_pos (by linarith) hden
      have hlam_lt1 : lam < 1 := (div_lt_one hden).mpr (by linarith [(hZ_bounds x).2])
      have hr_eq : ∀ z, r x z = (1 - lam) * h x z + lam * a := fun z => by
        dsimp only [r]; simp [hnotlt, hgt, lam]
      have hset_eq : {z | q x z < r x z} = {z | q x z < a} := by
        ext z
        simp only [Set.mem_ofPred_eq, hr_eq]
        constructor
        · intro hqr
          by_contra hge
          have ha_le_q : a ≤ q x z := not_lt.mp hge
          have hh_le_q : h x z ≤ q x z := by
            dsimp [h]
            calc min b (max a (q x z)) ≤ max a (q x z) := min_le_right _ _
              _ = q x z := max_eq_right ha_le_q
          have hr_le_h : (1 - lam) * h x z + lam * a ≤ h x z := by
            nlinarith [(hh_bounds x z).1]
          linarith
        · intro hqa
          have hh_eq : h x z = a := by
            dsimp [h]
            rw [max_eq_left hqa.le, min_eq_right (le_trans ha_lt1.le h1_lt_b.le)]
          rw [hh_eq]; linarith
      have hhahn := isHahnDecomposition_withDensity_lt ν (hq_m x) (hr_m x)
      rw [← hQ_eq_wd x] at hhahn
      have htv_eq := tvProb_eq_of_isHahnDecomposition (Q x) Qt_x hhahn
      rw [hset_eq] at htv_eq
      have hSm : MeasurableSet {z | q x z < a} := measurableSet_lt (hq_m x) measurable_const
      have hQt_S : (Qt_x {z | q x z < a}).toReal = a * (ν {z | q x z < a}).toReal := by
        have h1 : Qt_x {z | q x z < a} = ENNReal.ofReal a * ν {z | q x z < a} := by
          dsimp only [Qt_x]
          rw [withDensity_apply _ hSm, ← setLIntegral_const]
          refine setLIntegral_congr_fun hSm fun z hz => ?_
          have hh_eq : h x z = a := by
            dsimp [h]
            rw [max_eq_left (le_of_lt hz), min_eq_right (le_trans ha_lt1.le h1_lt_b.le)]
          rw [hr_eq z, hh_eq]
          congr 1; ring
        rw [h1, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha_pos.le]
      rw [htv_eq, hQt_S]
      have hlo := hdp_lower x {z | q x z < a} hSm
      have haδ : a * δ ≤ δ := by nlinarith
      linarith
    · -- Case Z x ≤ 1: use Hahn decomposition B_x = {z | r x z < q x z} = {z | b < q x z}
      have hZ_le1 : Z x ≤ 1 := not_lt.mp hgt
      have hr_ge_h : ∀ z, h x z ≤ r x z ∧ (b < q x z → r x z = b) := by
        intro z
        dsimp only [r]
        by_cases hlt : Z x < 1
        · simp only [hlt, ↓reduceIte]
          have hden : 0 < b - Z x := by linarith
          set lam := (1 - Z x) / (b - Z x)
          have hlam0 : 0 ≤ lam := div_nonneg (by linarith) hden.le
          constructor
          · nlinarith [(hh_bounds x z).2]
          · intro hbq
            have hh_eq : h x z = b := by
              dsimp [h]
              rw [max_eq_right (le_trans (le_trans ha_lt1.le h1_lt_b.le) hbq.le), min_eq_left hbq.le]
            rw [hh_eq]; ring
        · simp only [hlt, hgt, ↓reduceIte]
          refine ⟨le_rfl, fun hbq => ?_⟩
          dsimp [h]
          rw [max_eq_right (le_trans (le_trans ha_lt1.le h1_lt_b.le) hbq.le), min_eq_left hbq.le]
      have hset_eq : {z | r x z < q x z} = {z | b < q x z} := by
        ext z
        simp only [Set.mem_ofPred_eq]
        constructor
        · intro hrq
          by_contra hle
          have hq_le_b : q x z ≤ b := not_lt.mp hle
          have hq_le_h : q x z ≤ h x z := by
            dsimp [h]
            exact le_min hq_le_b (le_max_right _ _)
          linarith [(hr_ge_h z).1]
        · intro hbq
          rw [(hr_ge_h z).2 hbq]; exact hbq
      have hhahn := isHahnDecomposition_withDensity_lt ν (hr_m x) (hq_m x)
      rw [← hQ_eq_wd x] at hhahn
      have htv_eq : tvProb (Q x) Qt_x = (Q x {z | r x z < q x z}).toReal -
          (Qt_x {z | r x z < q x z}).toReal := by
        rw [tvProb_comm, tvProb_eq_of_isHahnDecomposition Qt_x (Q x) hhahn]
      rw [hset_eq] at htv_eq
      have hBm : MeasurableSet {z | b < q x z} := measurableSet_lt measurable_const (hq_m x)
      have hQt_B : (Qt_x {z | b < q x z}).toReal = b * (ν {z | b < q x z}).toReal := by
        have h1 : Qt_x {z | b < q x z} = ENNReal.ofReal b * ν {z | b < q x z} := by
          dsimp only [Qt_x]
          rw [withDensity_apply _ hBm, ← setLIntegral_const]
          refine setLIntegral_congr_fun hBm fun z hz => ?_
          rw [(hr_ge_h z).2 hz]
        rw [h1, ENNReal.toReal_mul, ENNReal.toReal_ofReal hb_pos.le]
      rw [htv_eq, hQt_B]
      exact hdp_upper x {z | b < q x z} hBm
  exact ⟨r, hr_m, hr_bounds, hQt_prob, hQt_dp, htv_le⟩

/-- Measurability of `channelMix P` as a map into `Measure 𝒵` when each `Q · x` is measurable. -/
lemma measurable_channelMix {ℋ 𝒳 𝒵 : Type*} [MeasurableSpace ℋ] [Fintype 𝒳] [MeasurableSpace 𝒵]
    {P : 𝒳 → ℝ} (Q : ℋ → 𝒳 → Measure 𝒵) (hQ_m : ∀ x, Measurable (fun h => Q h x)) :
    Measurable (fun h => channelMix P (Q h)) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have heq : (fun h => channelMix P (Q h) s) =
      fun h => ∑ x : 𝒳, ENNReal.ofReal (P x) * Q h x s := by
    funext h; exact channelMix_apply P (Q h) s
  rw [heq]
  exact Finset.measurable_sum _ fun x _ =>
    measurable_const.mul ((Measure.measurable_coe hs).comp (hQ_m x))

/-- **Lemma A.1 (`lem:clip-approx`, Jointly Measurable Adaptive Kernel Version)**:
For ANY measurable history space `ℋ`, finite domain `𝒳`, full-support `P₀`, and standard Borel
(or countably generated) output space `𝒵`, given an adaptive family of Markov kernels
`Q : ℋ → 𝒳 → Measure 𝒵` that is `(ε, δ)`-LDP for every history `h`, there exists a **jointly
measurable** density `r : 𝒳 → ℋ → 𝒵 → ℝ` wrt the reference kernel `ν h := channelMix P₀ (Q h)`
such that `Qt h x := (ν h).withDensity (ofReal ∘ r x h)` satisfies:
1. `∀ x, Measurable (Function.uncurry (r x))` and `∀ x, Measurable (fun h => Qt h x)`;
2. `∀ x h z, exp (-ε) ≤ r x h z ∧ r x h z ≤ exp ε`;
3. `∀ h x, IsProbabilityMeasure (Qt h x)`;
4. `∀ h, PureDP (Qt h) (fun _ _ => True) (2 * ε)`;
5. `∀ h x, tvProb (Q h x) (Qt h x) ≤ δ`. -/
theorem one_sided_clip_approx_ldp_kernel {ℋ 𝒳 𝒵 : Type*} [MeasurableSpace ℋ]
    [Fintype 𝒳] [MeasurableSpace 𝒵] [MeasurableSpace.CountablyGenerated 𝒵]
    (P₀ : 𝒳 → ℝ) (hP₀_pos : ∀ x, 0 < P₀ x) (hP₀_sum : ∑ x, P₀ x = 1)
    (Q : ℋ → 𝒳 → Measure 𝒵) (hQ_m : ∀ x, Measurable (fun h => Q h x))
    [∀ h x, IsProbabilityMeasure (Q h x)]
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ)
    (hQ : ∀ h, ApproxDP (Q h) (fun _ _ => True) ε δ) :
    let ν : ℋ → Measure 𝒵 := fun h => channelMix P₀ (Q h)
    ∃ r : 𝒳 → ℋ → 𝒵 → ℝ,
      (∀ x, Measurable (Function.uncurry (r x))) ∧
      (∀ x, Measurable (fun h => (ν h).withDensity (fun z => ENNReal.ofReal (r x h z)))) ∧
      (∀ x h z, Real.exp (-ε) ≤ r x h z ∧ r x h z ≤ Real.exp ε) ∧
      (∀ h x, IsProbabilityMeasure ((ν h).withDensity (fun z => ENNReal.ofReal (r x h z)))) ∧
      (∀ h, PureDP (fun x => (ν h).withDensity (fun z => ENNReal.ofReal (r x h z)))
        (fun _ _ => True) (2 * ε)) ∧
      (∀ h x, tvProb (Q h x) ((ν h).withDensity (fun z => ENNReal.ofReal (r x h z))) ≤ δ) := by
  intro ν
  have hP₀_nn : ∀ x, 0 ≤ P₀ x := fun x => (hP₀_pos x).le
  have hν_prob : ∀ h, IsProbabilityMeasure (ν h) := fun h =>
    isProbabilityMeasure_channelMix hP₀_nn hP₀_sum (Q h)
  let Qk : 𝒳 → Kernel ℋ 𝒵 := fun x => Kernel.mk (fun h => Q h x) (hQ_m x)
  have hQk_markov : ∀ x, IsMarkovKernel (Qk x) := fun x => ⟨fun h => inferInstance⟩
  let νk : Kernel ℋ 𝒵 := Kernel.mk ν (measurable_channelMix Q hQ_m)
  have hνk_markov : IsMarkovKernel νk := ⟨fun h => hν_prob h⟩
  set a : ℝ := Real.exp (-ε)
  set b : ℝ := Real.exp ε
  have ha_pos : 0 < a := Real.exp_pos (-ε)
  have ha_lt1 : a < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1_lt_b : 1 < b := Real.one_lt_exp_iff.mpr hε
  have hb_pos : 0 < b := lt_trans zero_lt_one h1_lt_b
  have hab_mul : a * b = 1 := by
    dsimp [a, b]; rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  -- Absolute continuity Q h x ≪ ν h
  have hac : ∀ h x, Q h x ≪ ν h := by
    intro h x s hs
    have hle : ENNReal.ofReal (P₀ x) * Q h x s ≤ ν h s := by
      rw [channelMix_apply]
      exact Finset.single_le_sum (f := fun y => ENNReal.ofReal (P₀ y) * Q h y s)
        (fun _ _ => by positivity) (Finset.mem_univ x)
    rw [hs, nonpos_iff_eq_zero, mul_eq_zero] at hle
    exact hle.resolve_left (ENNReal.ofReal_pos.mpr (hP₀_pos x)).ne'
  -- Averaged (ε, δ) inequalities against ν h
  have hdp_upper : ∀ h x (E : Set 𝒵), MeasurableSet E →
      (Q h x E).toReal - b * (ν h E).toReal ≤ δ := by
    intro h x E hE
    have havg : ∑ x' : 𝒳, P₀ x' * (Q h x E).toReal ≤
        ∑ x' : 𝒳, P₀ x' * (b * (Q h x' E).toReal + δ) :=
      Finset.sum_le_sum fun x' _ =>
        mul_le_mul_of_nonneg_left (approxDP_toReal (hQ h) hδ trivial hE) (hP₀_nn x')
    rw [← Finset.sum_mul, hP₀_sum, one_mul] at havg
    have hrhs : ∑ x' : 𝒳, P₀ x' * (b * (Q h x' E).toReal + δ) = b * (ν h E).toReal + δ := by
      have hterm : ∀ x', P₀ x' * (b * (Q h x' E).toReal + δ) =
          b * (P₀ x' * (Q h x' E).toReal) + P₀ x' * δ := fun x' => by ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hP₀_sum, one_mul,
          channelMix_toReal hP₀_nn (Q h) E]
    linarith
  have hdp_lower : ∀ h x (E : Set 𝒵), MeasurableSet E →
      a * (ν h E).toReal - (Q h x E).toReal ≤ a * δ := by
    intro h x E hE
    have havg : ∑ x' : 𝒳, P₀ x' * (Q h x' E).toReal ≤
        ∑ x' : 𝒳, P₀ x' * (b * (Q h x E).toReal + δ) :=
      Finset.sum_le_sum fun x' _ =>
        mul_le_mul_of_nonneg_left (approxDP_toReal (hQ h) hδ trivial hE) (hP₀_nn x')
    rw [← channelMix_toReal hP₀_nn (Q h) E, ← Finset.sum_mul, hP₀_sum, one_mul] at havg
    have hmul := mul_le_mul_of_nonneg_left havg ha_pos.le
    have hsimp : a * (b * (Q h x E).toReal + δ) = (Q h x E).toReal + a * δ := by
      linear_combination (Q h x E).toReal * hab_mul
    linarith
  -- Jointly measurable kernel Radon-Nikodym density q x h z
  let q : 𝒳 → ℋ → 𝒵 → ℝ := fun x h z => ((Qk x).rnDeriv νk h z).toReal
  let hh : 𝒳 → ℋ → 𝒵 → ℝ := fun x h z => min b (max a (q x h z))
  let Z : 𝒳 → ℋ → ℝ := fun x h => ∫ z, hh x h z ∂(νk h)
  let r : 𝒳 → ℋ → 𝒵 → ℝ := fun x h z =>
    if Z x h < 1 then
      let lam := (1 - Z x h) / (b - Z x h)
      (1 - lam) * hh x h z + lam * b
    else if 1 < Z x h then
      let lam := (Z x h - 1) / (Z x h - a)
      (1 - lam) * hh x h z + lam * a
    else
      hh x h z
  have hq_jm : ∀ x, Measurable (Function.uncurry (q x)) := fun x =>
    (Kernel.measurable_rnDeriv (Qk x) νk).ennreal_toReal
  have hhh_jm : ∀ x, Measurable (Function.uncurry (hh x)) := fun x =>
    measurable_const.min (measurable_const.max (hq_jm x))
  have hq_m : ∀ x h, Measurable (q x h) := fun x h => (hq_jm x).comp measurable_prodMk_left
  have hhh_m : ∀ x h, Measurable (hh x h) := fun x h => (hhh_jm x).comp measurable_prodMk_left
  have hhh_bounds : ∀ x h z, a ≤ hh x h z ∧ hh x h z ≤ b := fun x h z =>
    ⟨le_min (le_trans ha_lt1.le h1_lt_b.le) (le_max_left _ _), min_le_left _ _⟩
  have hhh_int : ∀ x h, Integrable (hh x h) (ν h) := fun x h =>
    Integrable.of_bound (hhh_m x h).aestronglyMeasurable b (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_trans ha_pos.le (hhh_bounds x h z).1)]
      exact (hhh_bounds x h z).2)
  have hZ_m : ∀ x, Measurable (Z x) := fun x =>
    (StronglyMeasurable.integral_kernel_prod_right (κ := νk)
      (hhh_jm x).stronglyMeasurable).measurable
  have hZ_bounds : ∀ x h, a ≤ Z x h ∧ Z x h ≤ b := fun x h => by
    have := hν_prob h
    constructor
    · calc a = ∫ _z, a ∂(ν h) := by simp
        _ ≤ ∫ z, hh x h z ∂(ν h) :=
            integral_mono (integrable_const a) (hhh_int x h) (fun z => (hhh_bounds x h z).1)
    · calc ∫ z, hh x h z ∂(ν h) ≤ ∫ _z, b ∂(ν h) :=
            integral_mono (hhh_int x h) (integrable_const b) (fun z => (hhh_bounds x h z).2)
        _ = b := by simp
  have hr_jm : ∀ x, Measurable (Function.uncurry (r x)) := fun x => by
    have hZ1 : Measurable (fun p : ℋ × 𝒵 => Z x p.1) := (hZ_m x).comp measurable_fst
    have hS1 : MeasurableSet {p : ℋ × 𝒵 | Z x p.1 < 1} := measurableSet_lt hZ1 measurable_const
    have hS2 : MeasurableSet {p : ℋ × 𝒵 | 1 < Z x p.1} := measurableSet_lt measurable_const hZ1
    have h1 : Measurable (fun p : ℋ × 𝒵 =>
        (1 - (1 - Z x p.1) / (b - Z x p.1)) * Function.uncurry (hh x) p +
          ((1 - Z x p.1) / (b - Z x p.1)) * b) := by
      have hlam : Measurable (fun p : ℋ × 𝒵 => (1 - Z x p.1) / (b - Z x p.1)) :=
        (measurable_const.sub hZ1).div (measurable_const.sub hZ1)
      exact ((measurable_const.sub hlam).mul (hhh_jm x)).add (hlam.mul measurable_const)
    have h2 : Measurable (fun p : ℋ × 𝒵 =>
        (1 - (Z x p.1 - 1) / (Z x p.1 - a)) * Function.uncurry (hh x) p +
          ((Z x p.1 - 1) / (Z x p.1 - a)) * a) := by
      have hlam : Measurable (fun p : ℋ × 𝒵 => (Z x p.1 - 1) / (Z x p.1 - a)) :=
        (hZ1.sub measurable_const).div (hZ1.sub measurable_const)
      exact ((measurable_const.sub hlam).mul (hhh_jm x)).add (hlam.mul measurable_const)
    exact Measurable.ite hS1 h1 (Measurable.ite hS2 h2 (hhh_jm x))
  have hr_m : ∀ x h, Measurable (r x h) := fun x h => (hr_jm x).comp measurable_prodMk_left
  have hr_bounds : ∀ x h z, a ≤ r x h z ∧ r x h z ≤ b := fun x h z => by
    dsimp only [r]
    split_ifs with hlt hgt
    · have hden : 0 < b - Z x h := by linarith
      set lam := (1 - Z x h) / (b - Z x h)
      have hlam0 : 0 ≤ lam := div_nonneg (by linarith) hden.le
      have hlam1 : lam ≤ 1 := (div_le_one hden).mpr (by linarith)
      constructor <;> nlinarith [(hhh_bounds x h z).1, (hhh_bounds x h z).2]
    · have hden : 0 < Z x h - a := by linarith
      set lam := (Z x h - 1) / (Z x h - a)
      have hlam0 : 0 ≤ lam := div_nonneg (by linarith) hden.le
      have hlam1 : lam ≤ 1 := (div_le_one hden).mpr (by linarith)
      constructor <;> nlinarith [(hhh_bounds x h z).1, (hhh_bounds x h z).2]
    · exact hhh_bounds x h z
  have hr_int : ∀ x h, Integrable (r x h) (ν h) := fun x h =>
    Integrable.of_bound (hr_m x h).aestronglyMeasurable b (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_trans ha_pos.le (hr_bounds x h z).1)]
      exact (hr_bounds x h z).2)
  have hr_sum : ∀ x h, ∫ z, r x h z ∂(ν h) = 1 := fun x h => by
    have := hν_prob h
    dsimp only [r]
    split_ifs with hlt hgt
    · have hden : b - Z x h ≠ 0 := by linarith
      rw [integral_add ((hhh_int x h).const_mul _) (integrable_const _), integral_const_mul,
          integral_const]
      simp only [probReal_univ, smul_eq_mul, one_mul]
      change (1 - (1 - Z x h) / (b - Z x h)) * Z x h + (1 - Z x h) / (b - Z x h) * b = 1
      field_simp [hden]; ring
    · have hden : Z x h - a ≠ 0 := by linarith
      rw [integral_add ((hhh_int x h).const_mul _) (integrable_const _), integral_const_mul,
          integral_const]
      simp only [probReal_univ, smul_eq_mul, one_mul]
      change (1 - (Z x h - 1) / (Z x h - a)) * Z x h + (Z x h - 1) / (Z x h - a) * a = 1
      field_simp [hden]; ring
    · exact le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
  have hQt_prob : ∀ h x,
      IsProbabilityMeasure ((ν h).withDensity (fun z => ENNReal.ofReal (r x h z))) := by
    intro h x
    have := hν_prob h
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal (hr_int x h)
          (ae_of_all _ fun z => le_trans ha_pos.le (hr_bounds x h z).1),
        hr_sum x h, ENNReal.ofReal_one]
  have hQt_meas : ∀ x,
      Measurable (fun h => (ν h).withDensity (fun z => ENNReal.ofReal (r x h z))) := by
    intro x
    have hof_m : Measurable (Function.uncurry fun h z => ENNReal.ofReal (r x h z)) :=
      (hr_jm x).ennreal_ofReal
    have heq : (fun h => (ν h).withDensity (fun z => ENNReal.ofReal (r x h z))) =
        ⇑(νk.withDensity (fun h z => ENNReal.ofReal (r x h z))) := by
      funext h
      exact (Kernel.withDensity_apply νk hof_m h).symm
    rw [heq]
    exact Kernel.measurable _
  have hQt_dp : ∀ h, PureDP (fun x => (ν h).withDensity (fun z => ENNReal.ofReal (r x h z)))
      (fun _ _ => True) (2 * ε) := by
    intro h x y _ s hs
    rw [withDensity_apply _ hs, withDensity_apply _ hs,
        ← lintegral_const_mul _ (hr_m y h).ennreal_ofReal]
    refine setLIntegral_mono' hs fun z _ => ?_
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hmul_b : Real.exp (2 * ε) * a = b := by
      dsimp [a, b]; rw [← Real.exp_add]; congr 1; ring
    have h1 : b ≤ Real.exp (2 * ε) * r y h z := by
      rw [← hmul_b]; exact mul_le_mul_of_nonneg_left (hr_bounds y h z).1 (Real.exp_nonneg _)
    exact (hr_bounds x h z).2.trans h1
  -- Q h x = (ν h).withDensity (ofReal ∘ q x h)
  have hQ_eq_wd : ∀ h x, Q h x = (ν h).withDensity (fun z => ENNReal.ofReal (q x h z)) := by
    intro h x
    have := hQk_markov x
    have hwd : (ν h).withDensity ((Qk x).rnDeriv νk h) = Q h x := by
      have h1 := Kernel.withDensity_rnDeriv_eq (κ := Qk x) (η := νk) (a := h) (hac h x)
      rwa [Kernel.withDensity_apply νk (Kernel.measurable_rnDeriv (Qk x) νk) h] at h1
    rw [← hwd]
    refine withDensity_congr_ae ?_
    filter_upwards [Kernel.rnDeriv_lt_top (Qk x) νk (a := h)] with z hz
    exact (ENNReal.ofReal_toReal hz.ne).symm
  -- Total variation bound tvProb (Q h x) (Qt h x) ≤ δ
  have htv_le : ∀ h x,
      tvProb (Q h x) ((ν h).withDensity (fun z => ENNReal.ofReal (r x h z))) ≤ δ := by
    intro h x
    have := hν_prob h
    let Qt_x := (ν h).withDensity (fun z => ENNReal.ofReal (r x h z))
    have : IsProbabilityMeasure Qt_x := hQt_prob h x
    by_cases hgt : 1 < Z x h
    · have hnotlt : ¬ Z x h < 1 := not_lt.mpr hgt.le
      have hden : 0 < Z x h - a := by linarith
      set lam := (Z x h - 1) / (Z x h - a)
      have hlam_pos : 0 < lam := div_pos (by linarith) hden
      have hlam_lt1 : lam < 1 := (div_lt_one hden).mpr (by linarith [(hZ_bounds x h).2])
      have hr_eq : ∀ z, r x h z = (1 - lam) * hh x h z + lam * a := fun z => by
        dsimp only [r]; simp [hnotlt, hgt, lam]
      have hset_eq : {z | q x h z < r x h z} = {z | q x h z < a} := by
        ext z; simp only [Set.mem_ofPred_eq, hr_eq]
        constructor
        · intro hqr; by_contra hge
          have ha_le_q : a ≤ q x h z := not_lt.mp hge
          have hhh_le_q : hh x h z ≤ q x h z :=
            (min_le_right _ _).trans_eq (max_eq_right ha_le_q)
          nlinarith [(hhh_bounds x h z).1]
        · intro hqa
          have hhh_eq : hh x h z = a := by
            dsimp [hh]; rw [max_eq_left hqa.le, min_eq_right (le_trans ha_lt1.le h1_lt_b.le)]
          rw [hhh_eq]; linarith
      have hhahn := isHahnDecomposition_withDensity_lt (ν h) (hq_m x h) (hr_m x h)
      rw [← hQ_eq_wd h x] at hhahn
      have htv_eq := tvProb_eq_of_isHahnDecomposition (Q h x) Qt_x hhahn
      rw [hset_eq] at htv_eq
      have hSm : MeasurableSet {z | q x h z < a} := measurableSet_lt (hq_m x h) measurable_const
      have hQt_S : (Qt_x {z | q x h z < a}).toReal = a * (ν h {z | q x h z < a}).toReal := by
        have h1 : Qt_x {z | q x h z < a} = ENNReal.ofReal a * ν h {z | q x h z < a} := by
          dsimp only [Qt_x]
          rw [withDensity_apply _ hSm, ← setLIntegral_const]
          refine setLIntegral_congr_fun hSm fun z hz => ?_
          have hhh_eq : hh x h z = a := by
            dsimp [hh]; rw [max_eq_left (le_of_lt hz), min_eq_right (le_trans ha_lt1.le h1_lt_b.le)]
          rw [hr_eq z, hhh_eq]; congr 1; ring
        rw [h1, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha_pos.le]
      rw [htv_eq, hQt_S]
      have hlo := hdp_lower h x {z | q x h z < a} hSm
      have haδ : a * δ ≤ δ := by nlinarith
      linarith
    · have hZ_le1 : Z x h ≤ 1 := not_lt.mp hgt
      have hr_ge_h : ∀ z, hh x h z ≤ r x h z ∧ (b < q x h z → r x h z = b) := by
        intro z; dsimp only [r]
        by_cases hlt : Z x h < 1
        · simp only [hlt, ↓reduceIte]
          have hden : 0 < b - Z x h := by linarith
          set lam := (1 - Z x h) / (b - Z x h)
          have hlam0 : 0 ≤ lam := div_nonneg (by linarith) hden.le
          constructor
          · nlinarith [(hhh_bounds x h z).2]
          · intro hbq
            have hhh_eq : hh x h z = b := by
              dsimp [hh]
              rw [max_eq_right (le_trans (le_trans ha_lt1.le h1_lt_b.le) hbq.le), min_eq_left hbq.le]
            rw [hhh_eq]; ring
        · simp only [hlt, hgt, ↓reduceIte]
          refine ⟨le_rfl, fun hbq => ?_⟩
          dsimp [hh]
          rw [max_eq_right (le_trans (le_trans ha_lt1.le h1_lt_b.le) hbq.le), min_eq_left hbq.le]
      have hset_eq : {z | r x h z < q x h z} = {z | b < q x h z} := by
        ext z; simp only [Set.mem_ofPred_eq]
        constructor
        · intro hrq; by_contra hle
          have hq_le_h : q x h z ≤ hh x h z := le_min (not_lt.mp hle) (le_max_right _ _)
          linarith [(hr_ge_h z).1]
        · intro hbq; rw [(hr_ge_h z).2 hbq]; exact hbq
      have hhahn := isHahnDecomposition_withDensity_lt (ν h) (hr_m x h) (hq_m x h)
      rw [← hQ_eq_wd h x] at hhahn
      have htv_eq : tvProb (Q h x) Qt_x = (Q h x {z | r x h z < q x h z}).toReal -
          (Qt_x {z | r x h z < q x h z}).toReal := by
        rw [tvProb_comm, tvProb_eq_of_isHahnDecomposition Qt_x (Q h x) hhahn]
      rw [hset_eq] at htv_eq
      have hBm : MeasurableSet {z | b < q x h z} := measurableSet_lt measurable_const (hq_m x h)
      have hQt_B : (Qt_x {z | b < q x h z}).toReal = b * (ν h {z | b < q x h z}).toReal := by
        have h1 : Qt_x {z | b < q x h z} = ENNReal.ofReal b * ν h {z | b < q x h z} := by
          dsimp only [Qt_x]
          rw [withDensity_apply _ hBm, ← setLIntegral_const]
          refine setLIntegral_congr_fun hBm fun z hz => ?_
          rw [(hr_ge_h z).2 hz]
        rw [h1, ENNReal.toReal_mul, ENNReal.toReal_ofReal hb_pos.le]
      rw [htv_eq, hQt_B]
      exact hdp_upper h x {z | b < q x h z} hBm
  exact ⟨r, hr_jm, hQt_meas, hr_bounds, hQt_prob, hQt_dp, htv_le⟩

/-- **Single-User Pure-$\varepsilon$-LDP Bregman–KL Information Contraction** (`Proposition 4.1`, Step 3):
Given a base probability measure `p₀` on `𝒵`, a prior-normalized posterior factor `c : 𝒵 → 𝒳 → ℝ`
with `c z x ∈ [exp(-ε), exp ε]` and `∑ x, P₀ x * c z x = 1`, and a family of distributions
`{P_j, P_j^{(≤ m₁)}}` indexed by `j ∈ J_set` satisfying density floor `ρ` and spectral contraction `κ`:
`(|J_set|⁻¹) * ∑ j ∈ J_set, (klDiv (μt j) (μ j)).toReal`
`  ≤ (κ / (2 * αt_min * max ρ (exp (-ε)))) * (4 * sinh(ε / 2)²)`
`  = (κ / (2 * αt_min * max ρ (exp (-ε)))) * exp(-ε) * (exp ε - 1)²`. -/
theorem single_user_pure_ldp_contraction
    {𝒳 𝒵 ι : Type*} [Fintype 𝒳] [MeasurableSpace 𝒵]
    (p₀ : Measure 𝒵) [IsProbabilityMeasure p₀]
    (P₀ : 𝒳 → ℝ) (hP₀_pos : ∀ x, 0 < P₀ x) (hP₀_sum : ∑ x, P₀ x = 1)
    {J_set : Finset ι} (hJ_ne : J_set.Nonempty)
    (P_full P_trunc : ι → 𝒳 → ℝ)
    (hPf_nn : ∀ j x, 0 ≤ P_full j x) (hPf_sum : ∀ j, ∑ x, P_full j x = 1)
    (hPt_nn : ∀ j x, 0 ≤ P_trunc j x) (hPt_sum : ∀ j, ∑ x, P_trunc j x = 1)
    {ρ κ αt_min ε : ℝ} (_hρ_nn : 0 ≤ ρ) (hκ_nn : 0 ≤ κ) (hαt_pos : 0 < αt_min) (hε : 0 ≤ ε)
    (hfloor_f : ∀ j x, ρ * P₀ x ≤ P_full j x)
    (hfloor_t : ∀ j x, ρ * P₀ x ≤ P_trunc j x)
    (hspec : ∀ g : 𝒳 → ℝ,
      (J_set.card : ℝ)⁻¹ * ∑ j ∈ J_set,
        (∑ x : 𝒳, g x * (P_full j x - P_trunc j x)) ^ 2 ≤
        κ * ∑ x : 𝒳, P₀ x * (g x) ^ 2)
    (c : 𝒵 → 𝒳 → ℝ) (hc_m : ∀ x, Measurable (fun z => c z x))
    (hc_bounds : ∀ z x, Real.exp (-ε) ≤ c z x ∧ c z x ≤ Real.exp ε)
    (hc_mean : ∀ z, ∑ x : 𝒳, P₀ x * c z x = 1)
    (hαt_ge : ∀ j ∈ J_set, αt_min ≤ ∫ z, (∑ x : 𝒳, P_trunc j x * c z x) ∂p₀) :
    let γt := fun j z => ∑ x : 𝒳, P_trunc j x * c z x
    let γ := fun j z => ∑ x : 𝒳, P_full j x * c z x
    let αt := fun j => ∫ z, γt j z ∂p₀
    let α := fun j => ∫ z, γ j z ∂p₀
    let μt := fun j => p₀.withDensity (fun z => ENNReal.ofReal (γt j z / αt j))
    let μ := fun j => p₀.withDensity (fun z => ENNReal.ofReal (γ j z / α j))
    (J_set.card : ℝ)⁻¹ * ∑ j ∈ J_set, (klDiv (μt j) (μ j)).toReal ≤
      (κ / (2 * αt_min * max ρ (Real.exp (-ε)))) * (Real.exp (-ε) * (Real.exp ε - 1) ^ 2) := by
  intro γt γ αt α μt μ
  set γ_min : ℝ := max ρ (Real.exp (-ε))
  have hγ_min_pos : 0 < γ_min := lt_of_lt_of_le (Real.exp_pos (-ε)) (le_max_right _ _)
  have hγt_m : ∀ j, Measurable (γt j) := fun j =>
    Finset.measurable_sum _ fun x _ => measurable_const.mul (hc_m x)
  have hγ_m : ∀ j, Measurable (γ j) := fun j =>
    Finset.measurable_sum _ fun x _ => measurable_const.mul (hc_m x)
  have hγt_bounds : ∀ j z, γ_min ≤ γt j z ∧ γt j z ≤ Real.exp ε := fun j z => by
    constructor
    · refine max_le ?_ ?_
      · calc ρ = ρ * ∑ x, P₀ x * c z x := by rw [hc_mean z, mul_one]
          _ = ∑ x, (ρ * P₀ x) * c z x := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
          _ ≤ ∑ x, P_trunc j x * c z x := Finset.sum_le_sum fun x _ =>
              mul_le_mul_of_nonneg_right (hfloor_t j x) (le_trans (Real.exp_pos _).le (hc_bounds z x).1)
      · calc Real.exp (-ε) = ∑ x, P_trunc j x * Real.exp (-ε) := by rw [← Finset.sum_mul, hPt_sum j, one_mul]
          _ ≤ ∑ x, P_trunc j x * c z x := Finset.sum_le_sum fun x _ =>
              mul_le_mul_of_nonneg_left (hc_bounds z x).1 (hPt_nn j x)
    · calc ∑ x, P_trunc j x * c z x ≤ ∑ x, P_trunc j x * Real.exp ε := Finset.sum_le_sum fun x _ =>
            mul_le_mul_of_nonneg_left (hc_bounds z x).2 (hPt_nn j x)
        _ = Real.exp ε := by rw [← Finset.sum_mul, hPt_sum j, one_mul]
  have hγ_bounds : ∀ j z, γ_min ≤ γ j z ∧ γ j z ≤ Real.exp ε := fun j z => by
    constructor
    · refine max_le ?_ ?_
      · calc ρ = ρ * ∑ x, P₀ x * c z x := by rw [hc_mean z, mul_one]
          _ = ∑ x, (ρ * P₀ x) * c z x := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
          _ ≤ ∑ x, P_full j x * c z x := Finset.sum_le_sum fun x _ =>
              mul_le_mul_of_nonneg_right (hfloor_f j x) (le_trans (Real.exp_pos _).le (hc_bounds z x).1)
      · calc Real.exp (-ε) = ∑ x, P_full j x * Real.exp (-ε) := by rw [← Finset.sum_mul, hPf_sum j, one_mul]
          _ ≤ ∑ x, P_full j x * c z x := Finset.sum_le_sum fun x _ =>
              mul_le_mul_of_nonneg_left (hc_bounds z x).1 (hPf_nn j x)
    · calc ∑ x, P_full j x * c z x ≤ ∑ x, P_full j x * Real.exp ε := Finset.sum_le_sum fun x _ =>
            mul_le_mul_of_nonneg_left (hc_bounds z x).2 (hPf_nn j x)
        _ = Real.exp ε := by rw [← Finset.sum_mul, hPf_sum j, one_mul]
  -- Apply Conditional Bregman-KL Elimination to each j ∈ J_set
  have hkl_j : ∀ j ∈ J_set,
      (klDiv (μt j) (μ j)).toReal ≤
        (1 / (2 * αt_min * γ_min)) * ∫ z, (γt j z - γ j z) ^ 2 ∂p₀ := by
    intro j hj
    have helim := conditional_bregman_kl_elimination p₀ hγ_min_pos (hγt_m j) (hγ_m j)
      (hγt_bounds j) (hγ_bounds j)
    have hdiff_int : Integrable (fun z => (γt j z - γ j z) ^ 2) p₀ := by
      refine Integrable.of_bound (((hγt_m j).sub (hγ_m j)).pow_const 2).aestronglyMeasurable
        ((Real.exp ε) ^ 2) (ae_of_all _ fun z => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 : γt j z - γ j z ≤ Real.exp ε := by linarith [(hγt_bounds j z).2, (hγ_bounds j z).1, hγ_min_pos]
      have h2 : -(Real.exp ε) ≤ γt j z - γ j z := by linarith [(hγt_bounds j z).1, (hγ_bounds j z).2, hγ_min_pos]
      nlinarith
    have hratio_int : Integrable (fun z => (γt j z - γ j z) ^ 2 / min (γt j z) (γ j z)) p₀ := by
      refine Integrable.of_bound
        ((((hγt_m j).sub (hγ_m j)).pow_const 2).div ((hγt_m j).min (hγ_m j))).aestronglyMeasurable
        ((Real.exp ε) ^ 2 / γ_min) (ae_of_all _ fun z => ?_)
      have hmin_ge : γ_min ≤ min (γt j z) (γ j z) := le_min (hγt_bounds j z).1 (hγ_bounds j z).1
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (lt_of_lt_of_le hγ_min_pos hmin_ge).le)]
      refine div_le_div₀ (sq_nonneg _) ?_ hγ_min_pos hmin_ge
      have h1 : γt j z - γ j z ≤ Real.exp ε := by linarith [(hγt_bounds j z).2, (hγ_bounds j z).1, hγ_min_pos]
      have h2 : -(Real.exp ε) ≤ γt j z - γ j z := by linarith [(hγt_bounds j z).1, (hγ_bounds j z).2, hγ_min_pos]
      nlinarith
    have hint_le : ∫ z, (γt j z - γ j z) ^ 2 / min (γt j z) (γ j z) ∂p₀ ≤
        (1 / γ_min) * ∫ z, (γt j z - γ j z) ^ 2 ∂p₀ := by
      rw [← integral_const_mul]
      refine integral_mono hratio_int (hdiff_int.const_mul _) fun z => ?_
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_left (sq_nonneg _) hγ_min_pos
        (le_min (hγt_bounds j z).1 (hγ_bounds j z).1)
    have hαt_le : 1 / (2 * αt j) ≤ 1 / (2 * αt_min) :=
      one_div_le_one_div_of_le (by positivity) (by linarith [hαt_ge j hj])
    have hint_nn : 0 ≤ ∫ z, (γt j z - γ j z) ^ 2 / min (γt j z) (γ j z) ∂p₀ :=
      integral_nonneg fun z => div_nonneg (sq_nonneg _)
        (lt_of_lt_of_le hγ_min_pos (le_min (hγt_bounds j z).1 (hγ_bounds j z).1)).le
    calc (klDiv (μt j) (μ j)).toReal
        ≤ (1 / (2 * αt j)) * ∫ z, (γt j z - γ j z) ^ 2 / min (γt j z) (γ j z) ∂p₀ := helim
      _ ≤ (1 / (2 * αt_min)) * ∫ z, (γt j z - γ j z) ^ 2 / min (γt j z) (γ j z) ∂p₀ :=
          mul_le_mul_of_nonneg_right hαt_le hint_nn
      _ ≤ (1 / (2 * αt_min)) * ((1 / γ_min) * ∫ z, (γt j z - γ j z) ^ 2 ∂p₀) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = (1 / (2 * αt_min * γ_min)) * ∫ z, (γt j z - γ j z) ^ 2 ∂p₀ := by ring
  -- Pointwise spectral + Bhatia-Davis bound for each z
  have hpt_z : ∀ z,
      (J_set.card : ℝ)⁻¹ * ∑ j ∈ J_set, (γt j z - γ j z) ^ 2 ≤
        κ * (Real.exp (-ε) * (Real.exp ε - 1) ^ 2) := by
    intro z
    have hdiff_eq : ∀ j, (γt j z - γ j z) ^ 2 =
        (∑ x : 𝒳, (c z x - 1) * (P_full j x - P_trunc j x)) ^ 2 := by
      intro j
      have h1 : ∑ x : 𝒳, (c z x - 1) * (P_full j x - P_trunc j x) = γ j z - γt j z := by
        have hterm : ∀ x, (c z x - 1) * (P_full j x - P_trunc j x) =
            (P_full j x * c z x - P_trunc j x * c z x) - (P_full j x - P_trunc j x) := fun x => by ring
        simp_rw [hterm, Finset.sum_sub_distrib, hPf_sum j, hPt_sum j, sub_self, sub_zero]
        rfl
      rw [h1]; ring
    simp_rw [hdiff_eq]
    have hsp := hspec (fun x => c z x - 1)
    have hbd := bhatia_davis_fin_exp P₀ (fun x => (hP₀_pos x).le) hP₀_sum hε (hc_bounds z)
    rw [hc_mean z, div_one, four_mul_sinh_half_sq_eq] at hbd
    exact hsp.trans (mul_le_mul_of_nonneg_left hbd hκ_nn)
  -- Swap finite sum over J_set with integral over p₀
  have hdiff_int : ∀ j, Integrable (fun z => (γt j z - γ j z) ^ 2) p₀ := fun j => by
    refine Integrable.of_bound (((hγt_m j).sub (hγ_m j)).pow_const 2).aestronglyMeasurable
      ((Real.exp ε) ^ 2) (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 : γt j z - γ j z ≤ Real.exp ε := by linarith [(hγt_bounds j z).2, (hγ_bounds j z).1, hγ_min_pos]
    have h2 : -(Real.exp ε) ≤ γt j z - γ j z := by linarith [(hγt_bounds j z).1, (hγ_bounds j z).2, hγ_min_pos]
    nlinarith
  have hsum_int :
      (J_set.card : ℝ)⁻¹ * ∑ j ∈ J_set, ∫ z, (γt j z - γ j z) ^ 2 ∂p₀ ≤
        κ * (Real.exp (-ε) * (Real.exp ε - 1) ^ 2) := by
    rw [← integral_finset_sum_local p₀ J_set fun j _ => hdiff_int j, ← integral_const_mul]
    calc ∫ z, (J_set.card : ℝ)⁻¹ * ∑ j ∈ J_set, (γt j z - γ j z) ^ 2 ∂p₀
        ≤ ∫ _z, κ * (Real.exp (-ε) * (Real.exp ε - 1) ^ 2) ∂p₀ :=
          integral_mono ((integrable_finset_sum_local p₀ J_set fun j _ => hdiff_int j).const_mul _)
            (integrable_const _) hpt_z
      _ = κ * (Real.exp (-ε) * (Real.exp ε - 1) ^ 2) := by simp
  calc (J_set.card : ℝ)⁻¹ * ∑ j ∈ J_set, (klDiv (μt j) (μ j)).toReal
      ≤ (J_set.card : ℝ)⁻¹ *
          ∑ j ∈ J_set, ((1 / (2 * αt_min * γ_min)) * ∫ z, (γt j z - γ j z) ^ 2 ∂p₀) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hkl_j) (by positivity)
    _ = (1 / (2 * αt_min * γ_min)) *
          ((J_set.card : ℝ)⁻¹ * ∑ j ∈ J_set, ∫ z, (γt j z - γ j z) ^ 2 ∂p₀) := by
        rw [← Finset.mul_sum]; ring
    _ ≤ (1 / (2 * αt_min * γ_min)) * (κ * (Real.exp (-ε) * (Real.exp ε - 1) ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum_int (by positivity)
    _ = (κ / (2 * αt_min * γ_min)) * (Real.exp (-ε) * (Real.exp ε - 1) ^ 2) := by ring

/-- **Sharp $\sinh^2(\varepsilon/2)$ Single-User Clipped Approximate-LDP Contraction** (`Theorem A.2`):
For ANY clipped channel `Qt x = ν.withDensity (ofReal ∘ r x)` with `r x z ∈ [exp (-ε), exp ε]`
(as constructed by `one_sided_clip_approx_ldp`, WITHOUT requiring `E_{P₀}[r_X(z)] = 1`!),
the average KL divergence between `Qt P_J^{(≤ m₁)}` and `Qt P_J` satisfies:
`Avg_{j ∈ extSet pref} [ (klDiv (Qt P_j^{(≤ m₁)}) (Qt P_j)).toReal ]`
`  ≤ (3 * (Real.sinh (ε / 2)) ^ 2) / (2 * L² * C(d - m_{k-1}, q))`! -/
theorem single_user_approx_ldp_sinh_contraction
    {𝒵 : Type*} [MeasurableSpace 𝒵] (ν : Measure 𝒵) [IsProbabilityMeasure ν]
    {d L k t : ℕ} (hL : 2 ≤ L) (hd : 4 * L ≤ d) (hk1 : 1 ≤ k) (hkL : k ≤ L) (ht : t < k)
    (pref : Fin (progTrunc L k t) ↪ Fin d)
    {ε : ℝ} (hε : 0 ≤ ε)
    {r : StaircaseSample d → 𝒵 → ℝ}
    (hr_m : ∀ xy, Measurable (r xy))
    (hr_bounds : ∀ xy z, Real.exp (-ε) ≤ r xy z ∧ r xy z ≤ Real.exp ε)
    (hr_prob : ∀ xy, IsProbabilityMeasure (ν.withDensity (fun z => ENNReal.ofReal (r xy z)))) :
    let q := ceilDiv L k
    let m₀ := progTrunc L k t
    let m₁ := progTrunc L k (t + 1)
    let hm₀ : m₀ ≤ L := le_of_lt (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega))
      (progTrunc_last_lt (by omega) hk1))
    let Qt := fun xy => ν.withDensity (fun z => ENNReal.ofReal (r xy z))
    ((extSet hm₀ pref).card : ℝ)⁻¹ *
      ∑ j ∈ extSet hm₀ pref,
        (klDiv (channelMix (truncProb j m₁) Qt) (channelMix (truncProb j L) Qt)).toReal
      ≤ (3 * (Real.sinh (ε / 2)) ^ 2) /
          (2 * (L : ℝ) ^ 2 * (Nat.choose (d - progTrunc L k (k - 1)) q : ℝ)) := by
  intro q m₀ m₁ hm₀ Qt
  have ha_pos : 0 < Real.exp (-ε) := Real.exp_pos (-ε)
  have hr_nn : ∀ xy z, 0 ≤ r xy z := fun xy z => le_trans ha_pos.le (hr_bounds xy z).1
  have hP_nn : ∀ (j : Fin L ↪ Fin d) (m : ℕ) (xy : StaircaseSample d), 0 ≤ truncProb j m xy :=
    fun j m xy => mul_nonneg (unifSampleProb_pos d).le
      (le_trans (by norm_num) (truncDensityRatio_bounds (by omega) j m xy).1)
  let m_fn : 𝒵 → ℝ := fun z => unifExp (fun xy => r xy z)
  let u_fn : (Fin L ↪ Fin d) → 𝒵 → ℝ := fun j z => ∑ xy : StaircaseSample d, truncProb j m₁ xy * r xy z
  let v_fn : (Fin L ↪ Fin d) → 𝒵 → ℝ := fun j z => ∑ xy : StaircaseSample d, truncProb j L xy * r xy z
  have hm_m : Measurable m_fn := by
    unfold m_fn unifExp
    exact Finset.measurable_sum _ fun xy _ => measurable_const.mul (hr_m xy)
  have hu_m : ∀ j, Measurable (u_fn j) := fun j =>
    Finset.measurable_sum _ fun xy _ => measurable_const.mul (hr_m xy)
  have hv_m : ∀ j, Measurable (v_fn j) := fun j =>
    Finset.measurable_sum _ fun xy _ => measurable_const.mul (hr_m xy)
  have hm_bounds : ∀ z, Real.exp (-ε) ≤ m_fn z ∧ m_fn z ≤ Real.exp ε := fun z => by
    unfold m_fn unifExp
    constructor
    · calc Real.exp (-ε) = ∑ xy : StaircaseSample d, unifSampleProb d * Real.exp (-ε) := by
            rw [← Finset.sum_mul, sum_unifSampleProb, one_mul]
        _ ≤ ∑ xy, unifSampleProb d * r xy z := Finset.sum_le_sum fun xy _ =>
            mul_le_mul_of_nonneg_left (hr_bounds xy z).1 (unifSampleProb_pos d).le
    · calc ∑ xy, unifSampleProb d * r xy z ≤ ∑ xy, unifSampleProb d * Real.exp ε :=
            Finset.sum_le_sum fun xy _ => mul_le_mul_of_nonneg_left (hr_bounds xy z).2 (unifSampleProb_pos d).le
        _ = Real.exp ε := by rw [← Finset.sum_mul, sum_unifSampleProb, one_mul]
  have hu_bounds : ∀ j z, Real.exp (-ε) ≤ u_fn j z ∧ u_fn j z ≤ Real.exp ε := fun j z => by
    constructor
    · calc Real.exp (-ε) = ∑ xy, truncProb j m₁ xy * Real.exp (-ε) := by
            rw [← Finset.sum_mul, sum_truncProb, one_mul]
        _ ≤ ∑ xy, truncProb j m₁ xy * r xy z := Finset.sum_le_sum fun xy _ =>
            mul_le_mul_of_nonneg_left (hr_bounds xy z).1 (hP_nn j m₁ xy)
    · calc ∑ xy, truncProb j m₁ xy * r xy z ≤ ∑ xy, truncProb j m₁ xy * Real.exp ε :=
            Finset.sum_le_sum fun xy _ => mul_le_mul_of_nonneg_left (hr_bounds xy z).2 (hP_nn j m₁ xy)
        _ = Real.exp ε := by rw [← Finset.sum_mul, sum_truncProb, one_mul]
  have hv_bounds : ∀ j z, Real.exp (-ε) ≤ v_fn j z ∧ v_fn j z ≤ Real.exp ε := fun j z => by
    constructor
    · calc Real.exp (-ε) = ∑ xy, truncProb j L xy * Real.exp (-ε) := by
            rw [← Finset.sum_mul, sum_truncProb, one_mul]
        _ ≤ ∑ xy, truncProb j L xy * r xy z := Finset.sum_le_sum fun xy _ =>
            mul_le_mul_of_nonneg_left (hr_bounds xy z).1 (hP_nn j L xy)
    · calc ∑ xy, truncProb j L xy * r xy z ≤ ∑ xy, truncProb j L xy * Real.exp ε :=
            Finset.sum_le_sum fun xy _ => mul_le_mul_of_nonneg_left (hr_bounds xy z).2 (hP_nn j L xy)
        _ = Real.exp ε := by rw [← Finset.sum_mul, sum_truncProb, one_mul]
  -- Integral of r xy wrt ν is 1, hence ∫ u_fn j dν = 1 and ∫ v_fn j dν = 1
  have hr_int1 : ∀ xy, ∫ z, r xy z ∂ν = 1 := by
    intro xy
    have hprob := (hr_prob xy).measure_univ
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hprob
    have hint : Integrable (r xy) ν := Integrable.of_bound (hr_m xy).aestronglyMeasurable (Real.exp ε)
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (hr_nn xy z)]; exact (hr_bounds xy z).2)
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun z => hr_nn xy z)] at hprob
    have hnn : 0 ≤ ∫ z, r xy z ∂ν := integral_nonneg fun z => hr_nn xy z
    have h1 := congrArg ENNReal.toReal hprob
    rwa [ENNReal.toReal_ofReal hnn, ENNReal.toReal_one] at h1
  have hu_int1 : ∀ j, ∫ z, u_fn j z ∂ν = 1 := fun j => by
    have hint : ∀ xy, Integrable (fun z => truncProb j m₁ xy * r xy z) ν := fun xy =>
      (Integrable.of_bound (hr_m xy).aestronglyMeasurable (Real.exp ε) (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hr_nn xy z)]; exact (hr_bounds xy z).2)).const_mul _
    change ∫ z, ∑ xy, truncProb j m₁ xy * r xy z ∂ν = 1
    rw [integral_finset_sum_local ν Finset.univ fun xy _ => hint xy]
    simp_rw [integral_const_mul, hr_int1, mul_one]
    exact sum_truncProb j m₁
  have hv_int1 : ∀ j, ∫ z, v_fn j z ∂ν = 1 := fun j => by
    have hint : ∀ xy, Integrable (fun z => truncProb j L xy * r xy z) ν := fun xy =>
      (Integrable.of_bound (hr_m xy).aestronglyMeasurable (Real.exp ε) (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hr_nn xy z)]; exact (hr_bounds xy z).2)).const_mul _
    change ∫ z, ∑ xy, truncProb j L xy * r xy z ∂ν = 1
    rw [integral_finset_sum_local ν Finset.univ fun xy _ => hint xy]
    simp_rw [integral_const_mul, hr_int1, mul_one]
    exact sum_truncProb j L
  -- Density floor gives min(u_fn j z, v_fn j z) ≥ (1/2) * m_fn z
  have hmin_ge : ∀ j z, (1 / 2 : ℝ) * m_fn z ≤ min (u_fn j z) (v_fn j z) := fun j z => by
    refine le_min ?_ ?_
    · unfold m_fn unifExp u_fn truncProb
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun xy _ => ?_
      have hfl := (truncDensityRatio_bounds (by omega) j m₁ xy).1
      have h1 : (1 / 2 : ℝ) * (unifSampleProb d * r xy z) =
          (unifSampleProb d * (1 / 2)) * r xy z := by ring
      rw [h1]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hfl (unifSampleProb_pos d).le) (hr_nn xy z)
    · unfold m_fn unifExp v_fn truncProb
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun xy _ => ?_
      have hfl := (truncDensityRatio_bounds (by omega) j L xy).1
      have h1 : (1 / 2 : ℝ) * (unifSampleProb d * r xy z) =
          (unifSampleProb d * (1 / 2)) * r xy z := by ring
      rw [h1]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hfl (unifSampleProb_pos d).le) (hr_nn xy z)
  -- Per-j KL bound via Conditional Bregman-KL Elimination (with αt = α = 1!)
  have hkl_j : ∀ j,
      (klDiv (channelMix (truncProb j m₁) Qt) (channelMix (truncProb j L) Qt)).toReal ≤
        ∫ z, (u_fn j z - v_fn j z) ^ 2 / m_fn z ∂ν := by
    intro j
    have helim := conditional_bregman_kl_elimination ν ha_pos (hu_m j) (hv_m j)
      (hu_bounds j) (hv_bounds j)
    rw [hu_int1 j, hv_int1 j] at helim
    simp_rw [div_one] at helim
    rw [channelMix_withDensity ν (hP_nn j m₁) hr_m hr_nn,
        channelMix_withDensity ν (hP_nn j L) hr_m hr_nn]
    have hratio1_int : Integrable (fun z => (u_fn j z - v_fn j z) ^ 2 / min (u_fn j z) (v_fn j z)) ν := by
      refine Integrable.of_bound
        ((((hu_m j).sub (hv_m j)).pow_const 2).div ((hu_m j).min (hv_m j))).aestronglyMeasurable
        ((Real.exp ε) ^ 2 / Real.exp (-ε)) (ae_of_all _ fun z => ?_)
      have hmin_p : Real.exp (-ε) ≤ min (u_fn j z) (v_fn j z) := le_min (hu_bounds j z).1 (hv_bounds j z).1
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (lt_of_lt_of_le ha_pos hmin_p).le)]
      refine div_le_div₀ (sq_nonneg _) ?_ ha_pos hmin_p
      have h1 : u_fn j z - v_fn j z ≤ Real.exp ε := by linarith [(hu_bounds j z).2, (hv_bounds j z).1]
      have h2 : -(Real.exp ε) ≤ u_fn j z - v_fn j z := by linarith [(hu_bounds j z).1, (hv_bounds j z).2]
      nlinarith
    have hratio2_int : Integrable (fun z => (u_fn j z - v_fn j z) ^ 2 / m_fn z) ν := by
      refine Integrable.of_bound
        ((((hu_m j).sub (hv_m j)).pow_const 2).div hm_m).aestronglyMeasurable
        ((Real.exp ε) ^ 2 / Real.exp (-ε)) (ae_of_all _ fun z => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (lt_of_lt_of_le ha_pos (hm_bounds z).1).le)]
      refine div_le_div₀ (sq_nonneg _) ?_ ha_pos (hm_bounds z).1
      have h1 : u_fn j z - v_fn j z ≤ Real.exp ε := by linarith [(hu_bounds j z).2, (hv_bounds j z).1]
      have h2 : -(Real.exp ε) ≤ u_fn j z - v_fn j z := by linarith [(hu_bounds j z).1, (hv_bounds j z).2]
      nlinarith
    have hint_le : (1 / (2 * 1 : ℝ)) * ∫ z, (u_fn j z - v_fn j z) ^ 2 / min (u_fn j z) (v_fn j z) ∂ν ≤
        ∫ z, (u_fn j z - v_fn j z) ^ 2 / m_fn z ∂ν := by
      rw [← integral_const_mul]
      refine integral_mono (hratio1_int.const_mul _) hratio2_int fun z => ?_
      have hm_pos : 0 < m_fn z := lt_of_lt_of_le ha_pos (hm_bounds z).1
      have h1 : (1 / (2 * 1 : ℝ)) * ((u_fn j z - v_fn j z) ^ 2 / min (u_fn j z) (v_fn j z)) =
          (u_fn j z - v_fn j z) ^ 2 / (2 * min (u_fn j z) (v_fn j z)) := by ring
      rw [h1]
      exact div_le_div_of_nonneg_left (sq_nonneg _) hm_pos (by linarith [hmin_ge j z])
    exact helim.trans hint_le
  -- Pointwise spectral + Bhatia-Davis contraction for each z
  have hpt_z : ∀ z,
      ((extSet hm₀ pref).card : ℝ)⁻¹ *
        ∑ j ∈ extSet hm₀ pref, (u_fn j z - v_fn j z) ^ 2 / m_fn z ≤
        (3 * (Real.sinh (ε / 2)) ^ 2) /
          (2 * (L : ℝ) ^ 2 * (Nat.choose (d - progTrunc L k (k - 1)) q : ℝ)) := by
    intro z
    have hm_pos : 0 < m_fn z := lt_of_lt_of_le ha_pos (hm_bounds z).1
    have hdiff_eq : ∀ j, (u_fn j z - v_fn j z) ^ 2 =
        (unifExp (fun xy => (r xy z - m_fn z) * (truncDensityRatio j L xy - truncDensityRatio j m₁ xy))) ^ 2 := by
      intro j
      have hsub :
          unifExp (fun xy => (r xy z - m_fn z) * (truncDensityRatio j L xy - truncDensityRatio j m₁ xy)) =
            v_fn j z - u_fn j z := by
        unfold unifExp v_fn u_fn truncProb
        have hterm : ∀ xy,
            unifSampleProb d * ((r xy z - m_fn z) * (truncDensityRatio j L xy - truncDensityRatio j m₁ xy)) =
              (unifSampleProb d * truncDensityRatio j L xy * r xy z -
               unifSampleProb d * truncDensityRatio j m₁ xy * r xy z) -
              m_fn z * (unifSampleProb d * truncDensityRatio j L xy -
                        unifSampleProb d * truncDensityRatio j m₁ xy) := fun xy => by ring
        simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
        have hsumL : ∑ xy : StaircaseSample d, unifSampleProb d * truncDensityRatio j L xy = 1 :=
          sum_truncProb j L
        have hsumm : ∑ xy : StaircaseSample d, unifSampleProb d * truncDensityRatio j m₁ xy = 1 :=
          sum_truncProb j m₁
        rw [Finset.sum_sub_distrib, hsumL, hsumm, sub_self, mul_zero, sub_zero]
      rw [hsub]; ring
    rw [← Finset.sum_div, mul_div_assoc']
    simp_rw [hdiff_eq]
    have hfour := weighted_parseval_fourier_contraction hL hd hk1 hkL ht pref (fun xy => r xy z - m_fn z)
    have hbd := bhatia_davis_fin_exp (fun _ : StaircaseSample d => unifSampleProb d)
      (fun _ => (unifSampleProb_pos d).le) (sum_unifSampleProb d) hε (fun xy => hr_bounds xy z)
    have hbd' : unifExp (fun xy => (r xy z - m_fn z) ^ 2) / m_fn z ≤ 4 * (Real.sinh (ε / 2)) ^ 2 := by
      simpa [unifExp, m_fn] using hbd
    have hstep := div_le_div_of_nonneg_right hfour hm_pos.le
    calc ((extSet hm₀ pref).card : ℝ)⁻¹ *
          (∑ j ∈ extSet hm₀ pref,
            (unifExp fun xy => (r xy z - m_fn z) * (truncDensityRatio j L xy - truncDensityRatio j m₁ xy)) ^ 2) /
          m_fn z
        ≤ ((3 / (8 * (L : ℝ) ^ 2 * (Nat.choose (d - progTrunc L k (k - 1)) q : ℝ))) *
            unifExp (fun xy => (r xy z - m_fn z) ^ 2)) / m_fn z := by
          simpa [mul_div_assoc] using hstep
      _ = (3 / (8 * (L : ℝ) ^ 2 * (Nat.choose (d - progTrunc L k (k - 1)) q : ℝ))) *
            (unifExp (fun xy => (r xy z - m_fn z) ^ 2) / m_fn z) := by ring
      _ ≤ (3 / (8 * (L : ℝ) ^ 2 * (Nat.choose (d - progTrunc L k (k - 1)) q : ℝ))) *
            (4 * (Real.sinh (ε / 2)) ^ 2) :=
          mul_le_mul_of_nonneg_left hbd' (by positivity)
      _ = (3 * (Real.sinh (ε / 2)) ^ 2) /
            (2 * (L : ℝ) ^ 2 * (Nat.choose (d - progTrunc L k (k - 1)) q : ℝ)) := by ring
  -- Swap sum and integral over ν
  have hratio_int : ∀ j, Integrable (fun z => (u_fn j z - v_fn j z) ^ 2 / m_fn z) ν := fun j => by
    refine Integrable.of_bound
      ((((hu_m j).sub (hv_m j)).pow_const 2).div hm_m).aestronglyMeasurable
      ((Real.exp ε) ^ 2 / Real.exp (-ε)) (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (lt_of_lt_of_le ha_pos (hm_bounds z).1).le)]
    refine div_le_div₀ (sq_nonneg _) ?_ ha_pos (hm_bounds z).1
    have h1 : u_fn j z - v_fn j z ≤ Real.exp ε := by linarith [(hu_bounds j z).2, (hv_bounds j z).1]
    have h2 : -(Real.exp ε) ≤ u_fn j z - v_fn j z := by linarith [(hu_bounds j z).1, (hv_bounds j z).2]
    nlinarith
  calc ((extSet hm₀ pref).card : ℝ)⁻¹ *
        ∑ j ∈ extSet hm₀ pref,
          (klDiv (channelMix (truncProb j m₁) Qt) (channelMix (truncProb j L) Qt)).toReal
      ≤ ((extSet hm₀ pref).card : ℝ)⁻¹ *
          ∑ j ∈ extSet hm₀ pref, ∫ z, (u_fn j z - v_fn j z) ^ 2 / m_fn z ∂ν :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hkl_j j) (by positivity)
    _ = ∫ z, ((extSet hm₀ pref).card : ℝ)⁻¹ *
          ∑ j ∈ extSet hm₀ pref, (u_fn j z - v_fn j z) ^ 2 / m_fn z ∂ν := by
        rw [← integral_finset_sum_local ν (extSet hm₀ pref) fun j _ => hratio_int j, ← integral_const_mul]
    _ ≤ ∫ _z, (3 * (Real.sinh (ε / 2)) ^ 2) /
          (2 * (L : ℝ) ^ 2 * (Nat.choose (d - progTrunc L k (k - 1)) q : ℝ)) ∂ν :=
        integral_mono ((integrable_finset_sum_local ν (extSet hm₀ pref) fun j _ => hratio_int j).const_mul _)
          (integrable_const _) hpt_z
    _ = (3 * (Real.sinh (ε / 2)) ^ 2) /
          (2 * (L : ℝ) ^ 2 * (Nat.choose (d - progTrunc L k (k - 1)) q : ℝ)) := by simp

end OneSidedClippingAndSingleUser

/-! ### Section 5: `adaptivePi` KL Chain Rule and TV Telescoping -/

section AdaptivePiChainRules

/-- `Fin.snoc` as a `MeasurableEquiv` `(Fin k → β) × β ≃ᵐ (Fin (k + 1) → β)`. -/
def measurableEquivFinSnoc {k : ℕ} {β : Type*} [MeasurableSpace β] :
    ((Fin k → β) × β) ≃ᵐ (Fin (k + 1) → β) where
  toFun p := Fin.snoc (α := fun _ => β) p.1 p.2
  invFun v := (Fin.init v, v (Fin.last k))
  left_inv p := by
    ext i
    · simp [Fin.init]
    · simp
  right_inv v := by
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j; simp [Fin.init]
  measurable_toFun := measurable_finSnoc
  measurable_invFun := by
    refine Measurable.prodMk ?_ (measurable_pi_apply (Fin.last k))
    rw [measurable_pi_iff]
    intro j
    exact measurable_pi_apply j.castSucc

/-- `klDiv` is invariant under pushforward by a `MeasurableEquiv`. -/
lemma klDiv_map_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : α ≃ᵐ β) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  apply le_antisymm
  · exact klDiv_map_le μ ν e.measurable
  · have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
    rwa [Measure.map_map e.symm.measurable e.measurable,
         Measure.map_map e.symm.measurable e.measurable,
         MeasurableEquiv.symm_comp_self, Measure.map_id, Measure.map_id] at h

/-- `tvProb` is invariant under pushforward by a `MeasurableEquiv`. -/
lemma tvProb_map_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (e : α ≃ᵐ β) :
    tvProb (μ.map e) (ν.map e) = tvProb μ ν := by
  have : IsProbabilityMeasure (μ.map e) :=
    ⟨by rw [Measure.map_apply e.measurable MeasurableSet.univ]; simp⟩
  have : IsProbabilityMeasure (ν.map e) :=
    ⟨by rw [Measure.map_apply e.measurable MeasurableSet.univ]; simp⟩
  apply le_antisymm
  · exact tvProb_map_le μ ν e.measurable
  · have h := tvProb_map_le (μ.map e) (ν.map e) e.symm.measurable
    rwa [Measure.map_map e.symm.measurable e.measurable,
         Measure.map_map e.symm.measurable e.measurable,
         MeasurableEquiv.symm_comp_self, Measure.map_id, Measure.map_id] at h

/-- Congruence for `adaptivePi`: depends only on the kernels at rounds `j < m`. -/
lemma adaptivePi_congr {α β : Type*} [MeasurableSpace β]
    {κ₁ κ₂ : (j : ℕ) → α → Kernel (Fin j → β) β} (m : ℕ) (x : α)
    (h : ∀ j < m, κ₁ j x = κ₂ j x) :
    adaptivePi κ₁ m x = adaptivePi κ₂ m x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [adaptivePi]
    rw [ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h m (Nat.lt_succ_self m)]

/-- Measurability of finite product measures `a ↦ Measure.pi (fun i => K i a)` for Markov kernels. -/
lemma measurable_measure_pi {α : Type*} {n : ℕ} {β : Fin n → Type*}
    [MeasurableSpace α] [∀ i, MeasurableSpace (β i)]
    (K : ∀ i : Fin n, α → Measure (β i))
    (hK_m : ∀ i, Measurable (K i)) [∀ i a, IsProbabilityMeasure (K i a)] :
    Measurable (fun a => Measure.pi (fun i => K i a)) := by
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  have hpi_gen : (MeasurableSpace.pi : MeasurableSpace (∀ i : Fin n, β i)) =
      MeasurableSpace.generateFrom {t | ∃ s : ∀ i, Set (β i), (∀ i, MeasurableSet (s i)) ∧ t = Set.univ.pi s} := by
    rw [← generateFrom_pi]; congr 1; ext t; simp [eq_comm]
  have hisPi : IsPiSystem {t : Set (∀ i : Fin n, β i) |
      ∃ s : ∀ i, Set (β i), (∀ i, MeasurableSet (s i)) ∧ t = Set.univ.pi s} := by
    rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩ _
    refine ⟨fun i => s₁ i ∩ s₂ i, fun i => (hs₁ i).inter (hs₂ i), ?_⟩
    ext x; simp [forall_and]
  refine MeasurableSpace.induction_on_inter hpi_gen hisPi ?_ ?_ ?_ ?_ S hS
  · simp [measurable_const]
  · rintro _ ⟨s, hs, rfl⟩
    have heq : (fun a => Measure.pi (fun i => K i a) (Set.univ.pi s)) =
        fun a => ∏ i : Fin n, K i a (s i) := by
      funext a; exact Measure.pi_pi _ _
    rw [heq]
    exact Finset.measurable_prod _ fun i _ => (Measure.measurable_coe (hs i)).comp (hK_m i)
  · intro t ht hm
    have heq : (fun a => Measure.pi (fun i => K i a) tᶜ) =
        fun a => 1 - Measure.pi (fun i => K i a) t := by
      funext a
      rw [measure_compl ht (measure_ne_top _ _), measure_univ]
    rw [heq]
    exact measurable_const.sub hm
  · intro f hdisj hf_m hm
    have heq : (fun a => Measure.pi (fun i => K i a) (⋃ m, f m)) =
        fun a => ⨆ s : Finset ℕ, ∑ m ∈ s, Measure.pi (fun i => K i a) (f m) := by
      funext a; rw [measure_iUnion hdisj hf_m, tsum_eq_iSup_sum]
    rw [heq]
    exact Measurable.iSup fun s => Finset.measurable_sum s fun m _ => hm m

/-- Product Markov kernel `piKernel K a = Measure.pi (fun i => K i a)` on arbitrary measurable spaces. -/
noncomputable def piKernel {α : Type*} {n : ℕ} {β : Fin n → Type*}
    [MeasurableSpace α] [∀ i, MeasurableSpace (β i)]
    (K : ∀ i : Fin n, Kernel α (β i)) [∀ i, IsMarkovKernel (K i)] :
    Kernel α (∀ i : Fin n, β i) :=
  Kernel.mk (fun a => Measure.pi (fun i => K i a))
    (measurable_measure_pi (fun i a => K i a) (fun i => Kernel.measurable (K i)))

instance instIsMarkovKernelPiKernel {α : Type*} {n : ℕ} {β : Fin n → Type*}
    [MeasurableSpace α] [∀ i, MeasurableSpace (β i)]
    (K : ∀ i : Fin n, Kernel α (β i)) [∀ i, IsMarkovKernel (K i)] :
    IsMarkovKernel (piKernel K) :=
  ⟨fun a => by unfold piKernel; change IsProbabilityMeasure (Measure.pi fun i => K i a); infer_instance⟩

@[simp]
lemma piKernel_apply {α : Type*} {n : ℕ} {β : Fin n → Type*}
    [MeasurableSpace α] [∀ i, MeasurableSpace (β i)]
    (K : ∀ i : Fin n, Kernel α (β i)) [∀ i, IsMarkovKernel (K i)] (a : α) :
    piKernel K a = Measure.pi (fun i => K i a) := rfl

/-- Measurability of `a ↦ klDiv (κ a) (η a)` for Markov kernels on countably generated spaces. -/
lemma measurable_klDiv_kernel {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    [MeasurableSpace.CountableOrCountablyGenerated α γ]
    (κ η : Kernel α γ) [IsMarkovKernel κ] [IsMarkovKernel η] :
    Measurable (fun a => klDiv (κ a) (η a)) := by
  classical
  let S : Set α := {a | κ a ≪ η a}
  have hS : MeasurableSet S := Kernel.measurableSet_absolutelyContinuous κ η
  let f : α → γ → ℝ≥0∞ := fun a b => ENNReal.ofReal (klFun (κ.rnDeriv η a b).toReal)
  have hf_m : Measurable (Function.uncurry f) :=
    (stronglyMeasurable_klFun.measurable.comp (Kernel.measurable_rnDeriv κ η).ennreal_toReal).ennreal_ofReal
  have hint_m : Measurable (fun a => ∫⁻ b, f a b ∂(η a)) :=
    Measurable.lintegral_kernel_prod_right (κ := η) hf_m
  have heq : (fun a => klDiv (κ a) (η a)) =
      fun a => if a ∈ S then ∫⁻ b, f a b ∂(η a) else ⊤ := by
    funext a
    by_cases ha : a ∈ S
    · simp only [ha, ↓reduceIte]
      rw [klDiv_eq_lintegral_klFun_of_ac ha]
      refine lintegral_congr_ae ?_
      filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := η) (a := a)] with b hb
      simp [f, hb]
    · simp only [ha, ↓reduceIte]
      exact klDiv_of_not_ac ha
  rw [heq]
  exact Measurable.ite hS hint_m measurable_const

/-- **General Conditional KL Divergence Formula** on arbitrary measurable base `α` and countably
generated (in particular standard Borel) output space `γ`:
`klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η) = ∫⁻ a, klDiv (κ a) (η a) ∂μ`. -/
theorem klDiv_compProd_right_eq_lintegral {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    [MeasurableSpace.CountableOrCountablyGenerated α γ]
    (μ : Measure α) [IsFiniteMeasure μ]
    (κ η : Kernel α γ) [IsMarkovKernel κ] [IsMarkovKernel η] :
    klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η) = ∫⁻ a, klDiv (κ a) (η a) ∂μ := by
  by_cases h_ac : μ ⊗ₘ κ ≪ μ ⊗ₘ η
  · have h_ae_ac : ∀ᵐ a ∂μ, κ a ≪ η a := Measure.absolutelyContinuous_compProd_right_iff.mp h_ac
    rw [klDiv_eq_lintegral_klFun_of_ac h_ac]
    have hcongr :
        ∫⁻ p, ENNReal.ofReal (klFun ((μ ⊗ₘ κ).rnDeriv (μ ⊗ₘ η) p).toReal) ∂(μ ⊗ₘ η) =
          ∫⁻ p, ENNReal.ofReal (klFun (κ.rnDeriv η p.1 p.2).toReal) ∂(μ ⊗ₘ η) := by
      refine lintegral_congr_ae ?_
      filter_upwards [ProbabilityTheory.rnDeriv_measure_compProd_right μ κ η] with p hp
      simp [hp]
    have hkl_m : Measurable (fun p : α × γ => ENNReal.ofReal (klFun (κ.rnDeriv η p.1 p.2).toReal)) :=
      (stronglyMeasurable_klFun.measurable.comp (Kernel.measurable_rnDeriv κ η).ennreal_toReal).ennreal_ofReal
    rw [hcongr, Measure.lintegral_compProd hkl_m]
    refine lintegral_congr_ae ?_
    filter_upwards [h_ae_ac] with a ha
    rw [klDiv_eq_lintegral_klFun_of_ac ha]
    refine lintegral_congr_ae ?_
    filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := η) (a := a)] with b hb
    simp [hb]
  · rw [klDiv_of_not_ac h_ac]
    have hnot_ae : ¬ ∀ᵐ a ∂μ, κ a ≪ η a := by
      intro h; exact h_ac (Measure.absolutelyContinuous_compProd_right_iff.mpr h)
    let S : Set α := {a | κ a ≪ η a}ᶜ
    have hS : MeasurableSet S := (Kernel.measurableSet_absolutelyContinuous κ η).compl
    have hμS : μ S ≠ 0 := by
      intro h0
      apply hnot_ae
      rwa [ae_iff]
    symm
    rw [eq_top_iff]
    calc (⊤ : ℝ≥0∞) = ⊤ * μ S := (ENNReal.top_mul hμS).symm
      _ = ∫⁻ _ in S, (⊤ : ℝ≥0∞) ∂μ := (setLIntegral_const S ⊤).symm
      _ ≤ ∫⁻ a in S, klDiv (κ a) (η a) ∂μ := by
          refine setLIntegral_mono' hS fun a ha => ?_
          rw [klDiv_of_not_ac ha]
      _ ≤ ∫⁻ a, klDiv (κ a) (η a) ∂μ := setLIntegral_le_lintegral S _

/-- **Exact General KL Chain Rule for `DPTheory.adaptivePi`** on any countably generated (in
particular standard Borel) round output space `β`:
`klDiv (adaptivePi κ₁ k x) (adaptivePi κ₂ k y) = ∑ t : Fin k, ∫⁻ h, klDiv (κ₁ t x h) (κ₂ t y h) ∂(adaptivePi κ₁ t x)`. -/
theorem klDiv_adaptivePi_eq_sum_lintegral {α β : Type*} [MeasurableSpace β]
    [MeasurableSpace.CountablyGenerated β]
    (κ₁ κ₂ : ∀ j : ℕ, α → Kernel (Fin j → β) β)
    [∀ j x, IsMarkovKernel (κ₁ j x)] [∀ j x, IsMarkovKernel (κ₂ j x)]
    (k : ℕ) (x y : α) :
    klDiv (adaptivePi κ₁ k x) (adaptivePi κ₂ k y) =
      ∑ t : Fin k, ∫⁻ h, klDiv (κ₁ t.val x h) (κ₂ t.val y h) ∂(adaptivePi κ₁ t.val x) := by
  induction k with
  | zero =>
    simp [adaptivePi]
  | succ k ih =>
    change klDiv (((adaptivePi κ₁ k x).compProd (κ₁ k x)).map measurableEquivFinSnoc)
      (((adaptivePi κ₂ k y).compProd (κ₂ k y)).map measurableEquivFinSnoc) = _
    rw [klDiv_map_measurableEquiv, klDiv_compProd_eq_add,
        klDiv_compProd_right_eq_lintegral, ih, Fin.sum_univ_castSucc]
    rfl

/-- **General TV Telescoping for `compProd`** on completely arbitrary measurable spaces `α, γ`:
for any integrable bound `b : α → ℝ` with `∀ a, tvProb (κ a) (η a) ≤ b a`,
`tvProb (μ ⊗ₘ κ) (ν ⊗ₘ η) ≤ tvProb μ ν + ∫ a, b a ∂μ`. -/
theorem tvProb_compProd_le_bound {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (κ η : Kernel α γ) [IsMarkovKernel κ] [IsMarkovKernel η]
    {b : α → ℝ} (hb_int : Integrable b μ) (hb : ∀ a, tvProb (κ a) (η a) ≤ b a) :
    tvProb (μ ⊗ₘ κ) (ν ⊗ₘ η) ≤ tvProb μ ν + ∫ a, b a ∂μ := by
  have hcomp_eval : ∀ (P : Measure α) [IsProbabilityMeasure P] (K : Kernel α γ) [IsMarkovKernel K]
      (S : Set (α × γ)), MeasurableSet S →
      Integrable (fun a => (K a (Prod.mk a ⁻¹' S)).toReal) P ∧
      ((P ⊗ₘ K) S).toReal = ∫ a, (K a (Prod.mk a ⁻¹' S)).toReal ∂P := by
    intro P _ K _ S hS
    have hm : Measurable (fun a => (K a (Prod.mk a ⁻¹' S)).toReal) :=
      (Kernel.measurable_kernel_prodMk_left hS).ennreal_toReal
    have hint : Integrable (fun a => (K a (Prod.mk a ⁻¹' S)).toReal) P :=
      Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun a => by
        rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mpr prob_le_one
          |>.trans_eq ENNReal.toReal_one)
    refine ⟨hint, ?_⟩
    have h1 : (P ⊗ₘ K) S = ENNReal.ofReal (∫ a, (K a (Prod.mk a ⁻¹' S)).toReal ∂P) := by
      rw [Measure.compProd_apply hS,
          ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => ENNReal.toReal_nonneg)]
      refine lintegral_congr fun a => ?_
      exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    rw [h1, ENNReal.toReal_ofReal (integral_nonneg fun _ => ENNReal.toReal_nonneg)]
  have h1 : tvProb (μ ⊗ₘ κ) (μ ⊗ₘ η) ≤ ∫ a, b a ∂μ := by
    obtain ⟨S, hS⟩ := exists_isHahnDecomposition (μ ⊗ₘ κ) (μ ⊗ₘ η)
    rw [tvProb_eq_of_isHahnDecomposition (μ ⊗ₘ κ) (μ ⊗ₘ η) hS]
    obtain ⟨hint_η, hη⟩ := hcomp_eval μ η S hS.measurableSet
    obtain ⟨hint_κ, hκ⟩ := hcomp_eval μ κ S hS.measurableSet
    rw [hη, hκ, ← integral_sub hint_η hint_κ]
    refine integral_mono (hint_η.sub hint_κ) hb_int fun a => ?_
    have hsec : MeasurableSet (Prod.mk a ⁻¹' S) := measurable_prodMk_left hS.measurableSet
    have htv := abs_sub_le_tvProb (κ a) (η a) hsec
    rw [abs_sub_comm] at htv
    exact ((le_abs_self _).trans htv).trans (hb a)
  have h2 : tvProb (μ ⊗ₘ η) (ν ⊗ₘ η) ≤ tvProb μ ν := by
    obtain ⟨S, hS⟩ := exists_isHahnDecomposition (μ ⊗ₘ η) (ν ⊗ₘ η)
    rw [tvProb_eq_of_isHahnDecomposition (μ ⊗ₘ η) (ν ⊗ₘ η) hS]
    let φ : α → ℝ := fun a => (η a (Prod.mk a ⁻¹' S)).toReal
    have hφ_m : Measurable φ := (Kernel.measurable_kernel_prodMk_left hS.measurableSet).ennreal_toReal
    rw [(hcomp_eval ν η S hS.measurableSet).2, (hcomp_eval μ η S hS.measurableSet).2]
    have hφ0 : ∀ a, 0 ≤ φ a := fun _ => ENNReal.toReal_nonneg
    have hφ1 : ∀ a, φ a ≤ 1 := fun a =>
      (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mpr prob_le_one
        |>.trans_eq ENNReal.toReal_one
    have habs := abs_integral_sub_le_tvProb ν μ hφ_m hφ0 hφ1
    rw [tvProb_comm] at habs
    exact (le_abs_self _).trans habs
  calc tvProb (μ ⊗ₘ κ) (ν ⊗ₘ η)
      ≤ tvProb (μ ⊗ₘ κ) (μ ⊗ₘ η) + tvProb (μ ⊗ₘ η) (ν ⊗ₘ η) := tvProb_triangle _ _ _
    _ ≤ (∫ a, b a ∂μ) + tvProb μ ν := add_le_add h1 h2
    _ = tvProb μ ν + ∫ a, b a ∂μ := add_comm _ _

/-- **General TV Telescoping for `DPTheory.adaptivePi`** on arbitrary measurable spaces `β`:
if `b t` is integrable wrt `adaptivePi κ₁ t x` and bounds `tvProb (κ₁ t x h) (κ₂ t y h)` for each
round `t < k`, then `tvProb (adaptivePi κ₁ k x) (adaptivePi κ₂ k y) ≤ ∑ t : Fin k, ∫ h, b t h ∂(adaptivePi κ₁ t x)`. -/
theorem tvProb_adaptivePi_le_bound {α β : Type*} [MeasurableSpace β]
    (κ₁ κ₂ : ∀ j : ℕ, α → Kernel (Fin j → β) β)
    [∀ j x, IsMarkovKernel (κ₁ j x)] [∀ j x, IsMarkovKernel (κ₂ j x)]
    (k : ℕ) (x y : α)
    (b : ∀ t : ℕ, (Fin t → β) → ℝ)
    (hb_int : ∀ t < k, Integrable (b t) (adaptivePi κ₁ t x))
    (hb : ∀ t < k, ∀ h, tvProb (κ₁ t x h) (κ₂ t y h) ≤ b t h) :
    tvProb (adaptivePi κ₁ k x) (adaptivePi κ₂ k y) ≤
      ∑ t : Fin k, ∫ h, b t.val h ∂(adaptivePi κ₁ t.val x) := by
  induction k with
  | zero =>
    simp [adaptivePi]
  | succ k ih =>
    change tvProb (((adaptivePi κ₁ k x).compProd (κ₁ k x)).map measurableEquivFinSnoc)
      (((adaptivePi κ₂ k y).compProd (κ₂ k y)).map measurableEquivFinSnoc) ≤ _
    rw [tvProb_map_measurableEquiv, Fin.sum_univ_castSucc]
    calc tvProb ((adaptivePi κ₁ k x).compProd (κ₁ k x)) ((adaptivePi κ₂ k y).compProd (κ₂ k y))
        ≤ tvProb (adaptivePi κ₁ k x) (adaptivePi κ₂ k y) +
            ∫ h, b k h ∂(adaptivePi κ₁ k x) :=
          tvProb_compProd_le_bound _ _ _ _ (hb_int k (Nat.lt_succ_self k)) (hb k (Nat.lt_succ_self k))
      _ ≤ (∑ t : Fin k, ∫ h, b t.val h ∂(adaptivePi κ₁ t.val x)) +
            ∫ h, b k h ∂(adaptivePi κ₁ k x) :=
          add_le_add (ih (fun t ht => hb_int t (Nat.lt_succ_of_lt ht))
            (fun t ht => hb t (Nat.lt_succ_of_lt ht))) le_rfl

end AdaptivePiChainRules

/-! ### Section 6: Full-Transcript $k$-Round Blackboard Pure $\varepsilon$-LDP (`Definition 1.2`)
    and $k$-Round Sequentially Interactive $(\varepsilon,\delta)$-LDP (`Definition 1.1`) -/

section InteractiveLDPModels

/-- Prefix restriction of a `k`-round transcript `z : Fin k → β` to its first `t` rounds (`t ≤ k`). -/
def transcriptPrefix {k : ℕ} {β : Type*} (t : ℕ) (ht : t ≤ k) (z : Fin k → β) : Fin t → β :=
  fun s => z ⟨s.val, by omega⟩

lemma measurable_transcriptPrefix {k t : ℕ} {β : Type*} [MeasurableSpace β] (ht : t ≤ k) :
    Measurable (transcriptPrefix t ht : (Fin k → β) → (Fin t → β)) :=
  measurable_pi_iff.mpr fun s => measurable_pi_apply (⟨s.val, by omega⟩ : Fin k)

/-- Tonelli's theorem for a product of nonnegative measurable functions on a finite `Measure.pi`. -/
lemma lintegral_pi_prod_fin {n : ℕ} {E : Fin n → Type*} [∀ i, MeasurableSpace (E i)]
    (μ : ∀ i : Fin n, Measure (E i)) [∀ i, SigmaFinite (μ i)]
    {f : ∀ i : Fin n, E i → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : ∀ i : Fin n, E i, ∏ i, f i (x i) ∂(Measure.pi μ) = ∏ i, ∫⁻ y, f i y ∂(μ i) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    have hmp := (measurePreserving_piFinSuccAbove μ 0).symm
    have hprod_m : Measurable (fun p : E 0 × (∀ i : Fin n, E i.succ) =>
        f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i)) :=
      ((hf 0).comp measurable_fst).mul
        ((Finset.measurable_prod _ fun (i : Fin n) _ => (hf i.succ).comp (measurable_pi_apply i)).comp measurable_snd)
    calc ∫⁻ x : ∀ i : Fin (n + 1), E i, ∏ i, f i (x i) ∂(Measure.pi μ)
        = ∫⁻ p : E 0 × (∀ i : Fin n, E i.succ),
            f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i)
            ∂((μ 0).prod (Measure.pi fun i => μ i.succ)) := by
          rw [← hmp.lintegral_comp_emb (MeasurableEquiv.piFinSuccAbove _ 0).symm.measurableEmbedding]
          refine lintegral_congr fun p => ?_
          rw [Fin.prod_univ_succ]
          change f 0 ((0 : Fin (n + 1)).insertNth p.1 p.2 0) *
              ∏ i : Fin n, f i.succ ((0 : Fin (n + 1)).insertNth p.1 p.2 ((0 : Fin (n + 1)).succAbove i)) = _
          rw [Fin.insertNth_apply_same]
          congr 1
      _ = (∫⁻ y, f 0 y ∂(μ 0)) *
            ∫⁻ q : ∀ i : Fin n, E i.succ, ∏ i : Fin n, f i.succ (q i)
            ∂(Measure.pi fun i => μ i.succ) := by
          rw [lintegral_prod _ hprod_m.aemeasurable]
          have hm_q : Measurable (fun q : ∀ i : Fin n, E i.succ => ∏ i : Fin n, f i.succ (q i)) :=
            Finset.measurable_prod _ fun (i : Fin n) _ => (hf i.succ).comp (measurable_pi_apply i)
          simp_rw [lintegral_const_mul _ hm_q]
          rw [lintegral_mul_const _ (hf 0)]
      _ = (∫⁻ y, f 0 y ∂(μ 0)) * ∏ i : Fin n, ∫⁻ y, f i.succ y ∂(μ i.succ) := by
          rw [ih (fun i => μ i.succ) (fun i => hf i.succ)]
      _ = ∏ i : Fin (n + 1), ∫⁻ y, f i y ∂(μ i) :=
          (Fin.prod_univ_succ (fun i : Fin (n + 1) => ∫⁻ y, f i y ∂(μ i))).symm

/-- **Definition 1.2(1) (`def:bb-ldp`): $k$-Round Fully Interactive (Blackboard) Protocol** with
`n` users, arbitrary measurable persistent private randomness `R_i ~ ρ i` (no finiteness or
discreteness restriction on `ℛ`), arbitrary standard Borel (or measurable) message space `𝒵`, and
completely unrestricted measurable adaptive round functions
`f t i : 𝒳 → ℛ → (Fin t → Fin n → 𝒵) → 𝒵` jointly measurable in `(R_i, Z^{(< t)})`. -/
structure BlackboardProtocol (n k : ℕ) (𝒳 ℛ 𝒵 : Type*) [MeasurableSpace ℛ] [MeasurableSpace 𝒵] where
  /-- Independent persistent private randomness probability law for each user `i : Fin n`. -/
  ρ : Fin n → Measure ℛ
  /-- Each user's private randomness law is a probability measure. -/
  hρ_prob : ∀ i, IsProbabilityMeasure (ρ i)
  /-- Round-`t` message function for user `i` observing `(X_i, R_i, Z^{(< t)})`. -/
  f : ∀ t : Fin k, Fin n → 𝒳 → ℛ → (Fin t.val → Fin n → 𝒵) → 𝒵
  /-- Joint measurability of each round function in `(R_i, Z^{(< t)})`. -/
  hf_meas : ∀ t i x, Measurable (fun p : ℛ × (Fin t.val → Fin n → 𝒵) => f t i x p.1 p.2)

namespace BlackboardProtocol

variable {n k : ℕ} {𝒳 ℛ 𝒵 : Type*} [MeasurableSpace ℛ] [MeasurableSpace 𝒵]

/-- Deterministic prefix execution of a blackboard protocol for `t ≤ k` rounds. -/
def execPrefix (prot : BlackboardProtocol n k 𝒳 ℛ 𝒵) :
    ∀ t : ℕ, t ≤ k → (Fin n → 𝒳) → (Fin n → ℛ) → (Fin t → Fin n → 𝒵)
  | 0, _, _, _ => Fin.elim0
  | t + 1, ht, x, r =>
      let prev := prot.execPrefix t (Nat.le_of_succ_le ht) x r
      Fin.snoc (α := fun _ => Fin n → 𝒵) prev (fun i => prot.f ⟨t, ht⟩ i (x i) (r i) prev)

/-- Full `k`-round transcript execution. -/
def execFull (prot : BlackboardProtocol n k 𝒳 ℛ 𝒵) (x : Fin n → 𝒳) (r : Fin n → ℛ) :
    Fin k → Fin n → 𝒵 :=
  prot.execPrefix k le_rfl x r

lemma transcriptPrefix_execPrefix (prot : BlackboardProtocol n k 𝒳 ℛ 𝒵) :
    ∀ (m t : ℕ) (hm : m ≤ k) (htm : t ≤ m) (x : Fin n → 𝒳) (r : Fin n → ℛ),
      transcriptPrefix t htm (prot.execPrefix m hm x r) = prot.execPrefix t (le_trans htm hm) x r
  | 0, 0, _, _, _, _ => by ext s; exact s.elim0
  | m + 1, t, hm, htm, x, r => by
      by_cases heq : t = m + 1
      · subst heq; ext s; rfl
      · have ht_le : t ≤ m := by omega
        ext s i
        simp only [transcriptPrefix, execPrefix]
        have hs : (⟨s.val, by omega⟩ : Fin (m + 1)) = (⟨s.val, by omega⟩ : Fin m).castSucc := rfl
        rw [hs, Fin.snoc_castSucc]
        exact congrFun (congrFun (transcriptPrefix_execPrefix prot m t (Nat.le_of_succ_le hm) ht_le x r) s) i

/-- Local compatibility predicate: user `i`'s `(x_i, r_i)` agrees with all messages in `z` up to round `t`. -/
def compat (prot : BlackboardProtocol n k 𝒳 ℛ 𝒵) (i : Fin n) (t : ℕ) (ht : t ≤ k)
    (z : Fin t → Fin n → 𝒵) (xi : 𝒳) (ri : ℛ) : Prop :=
  ∀ s : Fin t, prot.f ⟨s.val, by omega⟩ i xi ri (transcriptPrefix s.val (le_of_lt s.isLt) z) = z s i

/-- **Key Factorization Equivalence**: `execPrefix t x r = z` iff every user `i` is individually
compatible with `z`. -/
theorem execPrefix_eq_iff (prot : BlackboardProtocol n k 𝒳 ℛ 𝒵) :
    ∀ (t : ℕ) (ht : t ≤ k) (x : Fin n → 𝒳) (r : Fin n → ℛ) (z : Fin t → Fin n → 𝒵),
      prot.execPrefix t ht x r = z ↔ ∀ i : Fin n, prot.compat i t ht z (x i) (r i)
  | 0, _, _, _, z => by
      constructor
      · intro _ i s; exact s.elim0
      · intro _; ext s; exact s.elim0
  | t + 1, ht, x, r, z => by
      have ih := execPrefix_eq_iff prot t (Nat.le_of_succ_le ht) x r (Fin.init z)
      constructor
      · intro heq i s
        have hprev : prot.execPrefix t (Nat.le_of_succ_le ht) x r = Fin.init z := by
          ext a j
          have h := congrFun (congrFun heq a.castSucc) j
          simpa [execPrefix, Fin.init] using h
        refine Fin.lastCases ?_ ?_ s
        · have hlast := congrFun (congrFun heq (Fin.last t)) i
          simp only [execPrefix, Fin.snoc_last] at hlast
          have hpref_eq : transcriptPrefix t (by omega) z = Fin.init z := by
            ext a j; rfl
          simp only [Fin.val_last]
          rw [hpref_eq, ← hprev]
          exact hlast
        · intro a
          have hcompat := ih.mp hprev i a
          have hpref_eq :
              transcriptPrefix a.val (by omega) z =
                transcriptPrefix a.val (le_of_lt a.isLt) (Fin.init z) := by
            ext b j; rfl
          simp only [Fin.val_castSucc]
          rw [hpref_eq]
          exact hcompat
      · intro hcompat
        have hcompat_prev : ∀ i : Fin n, prot.compat i t (Nat.le_of_succ_le ht) (Fin.init z) (x i) (r i) := by
          intro i a
          have h := hcompat i a.castSucc
          have hpref_eq :
              transcriptPrefix a.val (by omega) z =
                transcriptPrefix a.val (le_of_lt a.isLt) (Fin.init z) := by
            ext b j; rfl
          simp only [Fin.val_castSucc] at h
          rw [hpref_eq] at h
          exact h
        have hprev := ih.mpr hcompat_prev
        ext s i
        refine Fin.lastCases ?_ ?_ s
        · simp only [execPrefix, Fin.snoc_last, hprev]
          have h := hcompat i (Fin.last t)
          have hpref_eq : transcriptPrefix t (by omega) z = Fin.init z := by ext a j; rfl
          simp only [Fin.val_last] at h
          rwa [hpref_eq] at h
        · intro a
          simp only [execPrefix, Fin.snoc_castSucc, hprev]
          rfl

/-- Prefix execution `r ↦ prot.execPrefix t ht x r` is measurable for any measurable tape space `ℛ`
and any measurable message space `𝒵`. -/
lemma execPrefix_measurable (prot : BlackboardProtocol n k 𝒳 ℛ 𝒵) :
    ∀ (t : ℕ) (ht : t ≤ k) (x : Fin n → 𝒳), Measurable (prot.execPrefix t ht x)
  | 0, _, _ => measurable_const
  | t + 1, ht, x => by
      have ih := execPrefix_measurable prot t (Nat.le_of_succ_le ht) x
      refine measurable_finSnoc.comp (ih.prodMk ?_)
      refine measurable_pi_iff.mpr fun i => ?_
      exact (prot.hf_meas ⟨t, ht⟩ i (x i)).comp ((measurable_pi_apply i).prodMk ih)

lemma execFull_measurable (prot : BlackboardProtocol n k 𝒳 ℛ 𝒵) (x : Fin n → 𝒳) :
    Measurable (prot.execFull x) :=
  prot.execPrefix_measurable k le_rfl x

/-- Full-transcript distribution given fixed input profile `x : Fin n → 𝒳`, integrating over
independent persistent user randomness `R_i ~ ρ i`. -/
noncomputable def transcriptMeasure (prot : BlackboardProtocol n k 𝒳 ℛ 𝒵) (x : Fin n → 𝒳) :
    Measure (Fin k → Fin n → 𝒵) :=
  (Measure.pi prot.ρ).map (prot.execFull x)

instance instIsProbabilityMeasureTranscriptMeasure (prot : BlackboardProtocol n k 𝒳 ℛ 𝒵)
    (x : Fin n → 𝒳) : IsProbabilityMeasure (prot.transcriptMeasure x) := by
  have := prot.hρ_prob
  exact ⟨by unfold transcriptMeasure; rw [Measure.map_apply (prot.execFull_measurable x) MeasurableSet.univ]; simp⟩

/-- **Definition 1.2(2) (`def:bb-ldp`): Full-Transcript Blackboard Pure $\varepsilon$-LDP** —
literally `DPTheory.PureDP prot.transcriptMeasure HammingAdj ε`! No per-round compositionality constraint. -/
def IsPureLDP [DecidableEq 𝒳] (prot : BlackboardProtocol n k 𝒳 ℛ 𝒵) (ε : ℝ) : Prop :=
  PureDP prot.transcriptMeasure HammingAdj ε

/-- Prefix transcript distribution given fixed input profile `x : Fin n → 𝒳`. -/
noncomputable def prefixMeasure (prot : BlackboardProtocol n k 𝒳 ℛ 𝒵) (t : ℕ) (ht : t ≤ k)
    (x : Fin n → 𝒳) : Measure (Fin t → Fin n → 𝒵) :=
  (Measure.pi prot.ρ).map (prot.execPrefix t ht x)

instance instIsProbabilityMeasurePrefixMeasure (prot : BlackboardProtocol n k 𝒳 ℛ 𝒵)
    (t : ℕ) (ht : t ≤ k) (x : Fin n → 𝒳) : IsProbabilityMeasure (prot.prefixMeasure t ht x) := by
  have := prot.hρ_prob
  exact ⟨by unfold prefixMeasure; rw [Measure.map_apply (prot.execPrefix_measurable t ht x) MeasurableSet.univ]; simp⟩

lemma prefixMeasure_eq_map (prot : BlackboardProtocol n k 𝒳 ℛ 𝒵) (t : ℕ) (ht : t ≤ k)
    (x : Fin n → 𝒳) :
    prot.prefixMeasure t ht x = (prot.transcriptMeasure x).map (transcriptPrefix t ht) := by
  unfold prefixMeasure transcriptMeasure
  rw [Measure.map_map (measurable_transcriptPrefix ht) (prot.execFull_measurable x)]
  congr 1; funext r
  exact (prot.transcriptPrefix_execPrefix k t le_rfl ht x r).symm

variable [Fintype 𝒳]

/-- Transcript law when user inputs `X_1, ..., X_n` are drawn i.i.d. from `P : 𝒳 → ℝ`. -/
noncomputable def transcriptLaw (prot : BlackboardProtocol n k 𝒳 ℛ 𝒵) (P : 𝒳 → ℝ) :
    Measure (Fin k → Fin n → 𝒵) :=
  channelMix (fun x : Fin n → 𝒳 => ∏ i : Fin n, P (x i)) prot.transcriptMeasure

/-- Prefix transcript law when user inputs `X_1, ..., X_n` are drawn i.i.d. from `P : 𝒳 → ℝ`. -/
noncomputable def prefixLaw (prot : BlackboardProtocol n k 𝒳 ℛ 𝒵) (t : ℕ) (ht : t ≤ k) (P : 𝒳 → ℝ) :
    Measure (Fin t → Fin n → 𝒵) :=
  channelMix (fun x : Fin n → 𝒳 => ∏ i : Fin n, P (x i)) (prot.prefixMeasure t ht)

lemma prod_prob_sum {P : 𝒳 → ℝ} (hP_sum : ∑ x : 𝒳, P x = 1) :
    ∑ x : Fin n → 𝒳, ∏ i : Fin n, P (x i) = 1 := by
  rw [← Fintype.prod_sum]
  simp [hP_sum]

lemma isProbabilityMeasure_transcriptLaw (prot : BlackboardProtocol n k 𝒳 ℛ 𝒵)
    {P : 𝒳 → ℝ} (hP_nn : ∀ x, 0 ≤ P x) (hP_sum : ∑ x, P x = 1) :
    IsProbabilityMeasure (prot.transcriptLaw P) :=
  isProbabilityMeasure_channelMix (fun x => Finset.prod_nonneg fun i _ => hP_nn (x i))
    (prod_prob_sum hP_sum) prot.transcriptMeasure

lemma isProbabilityMeasure_prefixLaw (prot : BlackboardProtocol n k 𝒳 ℛ 𝒵) (t : ℕ) (ht : t ≤ k)
    {P : 𝒳 → ℝ} (hP_nn : ∀ x, 0 ≤ P x) (hP_sum : ∑ x, P x = 1) :
    IsProbabilityMeasure (prot.prefixLaw t ht P) :=
  isProbabilityMeasure_channelMix (fun x => Finset.prod_nonneg fun i _ => hP_nn (x i))
    (prod_prob_sum hP_sum) (prot.prefixMeasure t ht)

/-- Joint law of `(Z^{(< t)}, Z_i^{(t)})` under `P₀^{⊗ n}`. -/
noncomputable def jointStepMeasure (prot : BlackboardProtocol n k 𝒳 ℛ 𝒵) (P₀ : 𝒳 → ℝ)
    (t : ℕ) (ht : t < k) (i : Fin n) : Measure ((Fin t → Fin n → 𝒵) × 𝒵) :=
  channelMix (fun x : Fin n → 𝒳 => ∏ j : Fin n, P₀ (x j)) fun x =>
    (Measure.pi prot.ρ).map fun r =>
      (prot.execPrefix t (le_of_lt ht) x r,
       prot.f ⟨t, ht⟩ i (x i) (r i) (prot.execPrefix t (le_of_lt ht) x r))

lemma isProbabilityMeasure_jointStepMeasure (prot : BlackboardProtocol n k 𝒳 ℛ 𝒵)
    {P₀ : 𝒳 → ℝ} (hP₀_nn : ∀ x, 0 ≤ P₀ x) (hP₀_sum : ∑ x, P₀ x = 1)
    (t : ℕ) (ht : t < k) (i : Fin n) :
    IsProbabilityMeasure (prot.jointStepMeasure P₀ t ht i) := by
  have := prot.hρ_prob
  have hprob : ∀ x : Fin n → 𝒳, IsProbabilityMeasure ((Measure.pi prot.ρ).map fun r =>
      (prot.execPrefix t (le_of_lt ht) x r,
       prot.f ⟨t, ht⟩ i (x i) (r i) (prot.execPrefix t (le_of_lt ht) x r))) := fun x => by
    have hm : Measurable (fun r : Fin n → ℛ =>
        (prot.execPrefix t (le_of_lt ht) x r,
         prot.f ⟨t, ht⟩ i (x i) (r i) (prot.execPrefix t (le_of_lt ht) x r))) :=
      (prot.execPrefix_measurable t (le_of_lt ht) x).prodMk
        ((prot.hf_meas ⟨t, ht⟩ i (x i)).comp
          ((measurable_pi_apply i).prodMk (prot.execPrefix_measurable t (le_of_lt ht) x)))
    exact ⟨by rw [Measure.map_apply hm MeasurableSet.univ]; simp⟩
  exact isProbabilityMeasure_channelMix (fun x => Finset.prod_nonneg fun j _ => hP₀_nn (x j))
    (prod_prob_sum hP₀_sum) _

lemma jointStepMeasure_fst (prot : BlackboardProtocol n k 𝒳 ℛ 𝒵) (P₀ : 𝒳 → ℝ)
    (t : ℕ) (ht : t < k) (i : Fin n) :
    (prot.jointStepMeasure P₀ t ht i).fst = prot.prefixLaw t (le_of_lt ht) P₀ := by
  ext E hE
  rw [Measure.fst_apply hE, jointStepMeasure, prefixLaw, channelMix_apply, channelMix_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  have hm : Measurable (fun r : Fin n → ℛ =>
      (prot.execPrefix t (le_of_lt ht) x r,
       prot.f ⟨t, ht⟩ i (x i) (r i) (prot.execPrefix t (le_of_lt ht) x r))) :=
    (prot.execPrefix_measurable t (le_of_lt ht) x).prodMk
      ((prot.hf_meas ⟨t, ht⟩ i (x i)).comp
        ((measurable_pi_apply i).prodMk (prot.execPrefix_measurable t (le_of_lt ht) x)))
  rw [Measure.map_apply hm (measurable_fst hE), prefixMeasure,
      Measure.map_apply (prot.execPrefix_measurable t (le_of_lt ht) x) hE]
  rfl

/-- Sub-measure of `(Z^{(< t)}, Z_i^{(t)})` restricted to `X_i = xi` under `P₀^{⊗ n}`. -/
noncomputable def jointStepXMeasure [DecidableEq 𝒳] (prot : BlackboardProtocol n k 𝒳 ℛ 𝒵)
    (P₀ : 𝒳 → ℝ) (t : ℕ) (ht : t < k) (i : Fin n) (xi : 𝒳) :
    Measure ((Fin t → Fin n → 𝒵) × 𝒵) :=
  channelMix (fun x : Fin n → 𝒳 => if x i = xi then ∏ j : Fin n, P₀ (x j) else 0) fun x =>
    (Measure.pi prot.ρ).map fun r =>
      (prot.execPrefix t (le_of_lt ht) x r,
       prot.f ⟨t, ht⟩ i (x i) (r i) (prot.execPrefix t (le_of_lt ht) x r))

/-- Sub-measure of `Z^{(≤ t)}` restricted to `X_i = xi` under `P₀^{⊗ n}`. -/
noncomputable def prefixXMeasure [DecidableEq 𝒳] (prot : BlackboardProtocol n k 𝒳 ℛ 𝒵)
    (P₀ : 𝒳 → ℝ) (t : ℕ) (ht : t ≤ k) (i : Fin n) (xi : 𝒳) :
    Measure (Fin t → Fin n → 𝒵) :=
  channelMix (fun x : Fin n → 𝒳 => if x i = xi then ∏ j : Fin n, P₀ (x j) else 0)
    (prot.prefixMeasure t ht)

/-- Raw normalized Bayes posterior ratio at prefix `Z^{(≤ t)}`:
`aPostRaw P₀ t ht i z xi = (d(prefixXMeasure P₀ t ht i xi) / d(prefixLaw t ht P₀))(z) / P₀ xi`. -/
noncomputable def aPostRaw [DecidableEq 𝒳] (prot : BlackboardProtocol n k 𝒳 ℛ 𝒵) (P₀ : 𝒳 → ℝ)
    (t : ℕ) (ht : t ≤ k) (i : Fin n) (z : Fin t → Fin n → 𝒵) (xi : 𝒳) : ℝ :=
  ((prot.prefixXMeasure P₀ t ht i xi).rnDeriv (prot.prefixLaw t ht P₀) z).toReal / P₀ xi

/-- Raw normalized Bayes posterior ratio at step `(Z^{(< t)}, Z_i^{(t)})`:
`cStepRaw P₀ t ht i p xi = (d(jointStepXMeasure P₀ t ht i xi) / d(jointStepMeasure P₀ t ht i))(p) / P₀ xi`. -/
noncomputable def cStepRaw [DecidableEq 𝒳] (prot : BlackboardProtocol n k 𝒳 ℛ 𝒵) (P₀ : 𝒳 → ℝ)
    (t : ℕ) (ht : t < k) (i : Fin n) (p : (Fin t → Fin n → 𝒵) × 𝒵) (xi : 𝒳) : ℝ :=
  ((prot.jointStepXMeasure P₀ t ht i xi).rnDeriv (prot.jointStepMeasure P₀ t ht i) p).toReal / P₀ xi

lemma cStepRaw_measurable [DecidableEq 𝒳] (prot : BlackboardProtocol n k 𝒳 ℛ 𝒵) (P₀ : 𝒳 → ℝ)
    (t : ℕ) (ht : t < k) (i : Fin n) (xi : 𝒳) :
    Measurable (fun p : (Fin t → Fin n → 𝒵) × 𝒵 => prot.cStepRaw P₀ t ht i p xi) :=
  ((Measure.measurable_rnDeriv _ _).ennreal_toReal).div_const _

lemma aPostRaw_measurable [DecidableEq 𝒳] (prot : BlackboardProtocol n k 𝒳 ℛ 𝒵) (P₀ : 𝒳 → ℝ)
    (t : ℕ) (ht : t ≤ k) (i : Fin n) (xi : 𝒳) :
    Measurable (fun z : Fin t → Fin n → 𝒵 => prot.aPostRaw P₀ t ht i z xi) :=
  ((Measure.measurable_rnDeriv _ _).ennreal_toReal).div_const _

/-- Clean, everywhere-bounded, mean-one, jointly measurable version of the step Bayes posterior
ratio `cStep P₀ ε t ht i p xi`, coinciding with `cStepRaw` almost everywhere under
`jointStepMeasure P₀ t ht i` whenever `prot.IsPureLDP ε` holds. -/
noncomputable def cStep [DecidableEq 𝒳] (prot : BlackboardProtocol n k 𝒳 ℛ 𝒵) (P₀ : 𝒳 → ℝ) (ε : ℝ)
    (t : ℕ) (ht : t < k) (i : Fin n) (p : (Fin t → Fin n → 𝒵) × 𝒵) (xi : 𝒳) : ℝ :=
  if (∀ x : 𝒳, Real.exp (-ε) ≤ prot.cStepRaw P₀ t ht i p x ∧
      prot.cStepRaw P₀ t ht i p x ≤ Real.exp ε) ∧
      ∑ x : 𝒳, P₀ x * prot.cStepRaw P₀ t ht i p x = 1 then
    prot.cStepRaw P₀ t ht i p xi
  else 1

lemma cStep_measurable [DecidableEq 𝒳] (prot : BlackboardProtocol n k 𝒳 ℛ 𝒵) (P₀ : 𝒳 → ℝ) (ε : ℝ)
    (t : ℕ) (ht : t < k) (i : Fin n) (xi : 𝒳) :
    Measurable (fun p : (Fin t → Fin n → 𝒵) × 𝒵 => prot.cStep P₀ ε t ht i p xi) := by
  classical
  let S1 : Set ((Fin t → Fin n → 𝒵) × 𝒵) :=
    ⋂ x : 𝒳, ({p | Real.exp (-ε) ≤ prot.cStepRaw P₀ t ht i p x} ∩
              {p | prot.cStepRaw P₀ t ht i p x ≤ Real.exp ε})
  let S2 : Set ((Fin t → Fin n → 𝒵) × 𝒵) :=
    {p | ∑ x : 𝒳, P₀ x * prot.cStepRaw P₀ t ht i p x = 1}
  have hS1 : MeasurableSet S1 := MeasurableSet.iInter fun x =>
    (measurableSet_le measurable_const (prot.cStepRaw_measurable P₀ t ht i x)).inter
      (measurableSet_le (prot.cStepRaw_measurable P₀ t ht i x) measurable_const)
  have hS2 : MeasurableSet S2 :=
    measurableSet_eq_fun (Finset.measurable_sum _ fun x _ =>
      measurable_const.mul (prot.cStepRaw_measurable P₀ t ht i x)) measurable_const
  have hS : MeasurableSet (S1 ∩ S2) := hS1.inter hS2
  have heq : (fun p => prot.cStep P₀ ε t ht i p xi) =
      fun p => if p ∈ S1 ∩ S2 then prot.cStepRaw P₀ t ht i p xi else 1 := by
    funext p; unfold cStep; simp [S1, S2]
  rw [heq]
  exact Measurable.ite hS (prot.cStepRaw_measurable P₀ t ht i xi) measurable_const

lemma cStep_bounds [DecidableEq 𝒳] (prot : BlackboardProtocol n k 𝒳 ℛ 𝒵) (P₀ : 𝒳 → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) (t : ℕ) (ht : t < k) (i : Fin n)
    (p : (Fin t → Fin n → 𝒵) × 𝒵) (xi : 𝒳) :
    Real.exp (-ε) ≤ prot.cStep P₀ ε t ht i p xi ∧ prot.cStep P₀ ε t ht i p xi ≤ Real.exp ε := by
  unfold cStep
  split_ifs with h
  · exact h.1 xi
  · exact ⟨Real.exp_le_one_iff.mpr (by linarith), Real.one_le_exp hε⟩

lemma cStep_mean_one [DecidableEq 𝒳] (prot : BlackboardProtocol n k 𝒳 ℛ 𝒵)
    {P₀ : 𝒳 → ℝ} (hP₀_sum : ∑ x, P₀ x = 1) (ε : ℝ) (t : ℕ) (ht : t < k) (i : Fin n)
    (p : (Fin t → Fin n → 𝒵) × 𝒵) :
    ∑ xi : 𝒳, P₀ xi * prot.cStep P₀ ε t ht i p xi = 1 := by
  unfold cStep
  by_cases h : (∀ x : 𝒳, Real.exp (-ε) ≤ prot.cStepRaw P₀ t ht i p x ∧
      prot.cStepRaw P₀ t ht i p x ≤ Real.exp ε) ∧
      ∑ x : 𝒳, P₀ x * prot.cStepRaw P₀ t ht i p x = 1
  · simp [h]
  · simp [h, hP₀_sum]

section StandardBorelDisintegration

variable [DecidableEq 𝒳] [StandardBorelSpace 𝒵] [Nonempty 𝒵]

/-- Reference conditional step Markov kernel `p_{0, i, t}(dz' | z)` obtained by disintegrating
`jointStepMeasure P₀ t ht i` on the standard Borel message space `𝒵`. -/
noncomputable def p0StepKernel (prot : BlackboardProtocol n k 𝒳 ℛ 𝒵) (P₀ : 𝒳 → ℝ)
    (hP₀_nn : ∀ x, 0 ≤ P₀ x) (hP₀_sum : ∑ x, P₀ x = 1)
    (t : ℕ) (ht : t < k) (i : Fin n) : Kernel (Fin t → Fin n → 𝒵) 𝒵 :=
  haveI : IsProbabilityMeasure (prot.jointStepMeasure P₀ t ht i) :=
    prot.isProbabilityMeasure_jointStepMeasure hP₀_nn hP₀_sum t ht i
  (prot.jointStepMeasure P₀ t ht i).condKernel

instance instIsMarkovKernelP0StepKernel (prot : BlackboardProtocol n k 𝒳 ℛ 𝒵) (P₀ : 𝒳 → ℝ)
    (hP₀_nn : ∀ x, 0 ≤ P₀ x) (hP₀_sum : ∑ x, P₀ x = 1)
    (t : ℕ) (ht : t < k) (i : Fin n) :
    IsMarkovKernel (prot.p0StepKernel P₀ hP₀_nn hP₀_sum t ht i) := by
  have : IsProbabilityMeasure (prot.jointStepMeasure P₀ t ht i) :=
    prot.isProbabilityMeasure_jointStepMeasure hP₀_nn hP₀_sum t ht i
  unfold p0StepKernel
  infer_instance

omit [DecidableEq 𝒳] in
lemma compProd_prefixLaw_p0StepKernel (prot : BlackboardProtocol n k 𝒳 ℛ 𝒵) (P₀ : 𝒳 → ℝ)
    (hP₀_nn : ∀ x, 0 ≤ P₀ x) (hP₀_sum : ∑ x, P₀ x = 1)
    (t : ℕ) (ht : t < k) (i : Fin n) :
    (prot.prefixLaw t (le_of_lt ht) P₀) ⊗ₘ (prot.p0StepKernel P₀ hP₀_nn hP₀_sum t ht i) =
      prot.jointStepMeasure P₀ t ht i := by
  have : IsProbabilityMeasure (prot.jointStepMeasure P₀ t ht i) :=
    prot.isProbabilityMeasure_jointStepMeasure hP₀_nn hP₀_sum t ht i
  rw [← prot.jointStepMeasure_fst P₀ t ht i]
  unfold p0StepKernel
  exact Measure.disintegrate (prot.jointStepMeasure P₀ t ht i)
    (prot.jointStepMeasure P₀ t ht i).condKernel

/-- Per-user round-`t` conditional Markov kernel under distribution `P`, expressed directly in
the Bregman–KL `withDensity` form `(γ_P / α_P) · p_{0, i, t}` (`eq:round-factor`). -/
noncomputable def bbUserKernel (prot : BlackboardProtocol n k 𝒳 ℛ 𝒵)
    (P₀ : 𝒳 → ℝ) (hP₀_nn : ∀ x, 0 ≤ P₀ x) (hP₀_sum : ∑ x, P₀ x = 1)
    (ε : ℝ) (P : 𝒳 → ℝ) (t : ℕ) (ht : t < k) (i : Fin n) :
    Kernel (Fin t → Fin n → 𝒵) 𝒵 :=
  let p0 := prot.p0StepKernel P₀ hP₀_nn hP₀_sum t ht i
  let γ : (Fin t → Fin n → 𝒵) → 𝒵 → ℝ := fun z zi' =>
    ∑ xi : 𝒳, P xi * prot.cStep P₀ ε t ht i (z, zi') xi
  let α : (Fin t → Fin n → 𝒵) → ℝ := fun z => ∫ zi', γ z zi' ∂(p0 z)
  p0.withDensity fun z zi' => ENNReal.ofReal (γ z zi' / α z)

lemma bbUserKernel_apply (prot : BlackboardProtocol n k 𝒳 ℛ 𝒵)
    (P₀ : 𝒳 → ℝ) (hP₀_nn : ∀ x, 0 ≤ P₀ x) (hP₀_sum : ∑ x, P₀ x = 1)
    (ε : ℝ) (P : 𝒳 → ℝ) (t : ℕ) (ht : t < k) (i : Fin n) (z : Fin t → Fin n → 𝒵) :
    prot.bbUserKernel P₀ hP₀_nn hP₀_sum ε P t ht i z =
      (prot.p0StepKernel P₀ hP₀_nn hP₀_sum t ht i z).withDensity fun zi' =>
        ENNReal.ofReal ((∑ xi : 𝒳, P xi * prot.cStep P₀ ε t ht i (z, zi') xi) /
          (∫ z', (∑ xi : 𝒳, P xi * prot.cStep P₀ ε t ht i (z, z') xi)
            ∂(prot.p0StepKernel P₀ hP₀_nn hP₀_sum t ht i z))) := by
  let p0 := prot.p0StepKernel P₀ hP₀_nn hP₀_sum t ht i
  let γ : (Fin t → Fin n → 𝒵) → 𝒵 → ℝ := fun z zi' =>
    ∑ xi : 𝒳, P xi * prot.cStep P₀ ε t ht i (z, zi') xi
  have hγ_jm : Measurable (Function.uncurry γ) :=
    Finset.measurable_sum _ fun xi _ => measurable_const.mul (prot.cStep_measurable P₀ ε t ht i xi)
  have hα_m : Measurable (fun z => ∫ zi', γ z zi' ∂(p0 z)) :=
    (StronglyMeasurable.integral_kernel_prod_right (κ := p0) hγ_jm.stronglyMeasurable).measurable
  have hdens_m : Measurable (Function.uncurry fun z zi' =>
      ENNReal.ofReal (γ z zi' / (∫ z', γ z z' ∂(p0 z)))) :=
    (hγ_jm.div (hα_m.comp measurable_fst)).ennreal_ofReal
  exact Kernel.withDensity_apply p0 hdens_m z

lemma isMarkovKernel_bbUserKernel (prot : BlackboardProtocol n k 𝒳 ℛ 𝒵)
    (P₀ : 𝒳 → ℝ) (hP₀_nn : ∀ x, 0 ≤ P₀ x) (hP₀_sum : ∑ x, P₀ x = 1)
    {ε : ℝ} (hε : 0 ≤ ε)
    {P : 𝒳 → ℝ} (hP_nn : ∀ x, 0 ≤ P x) (hP_sum : ∑ x, P x = 1)
    (t : ℕ) (ht : t < k) (i : Fin n) :
    IsMarkovKernel (prot.bbUserKernel P₀ hP₀_nn hP₀_sum ε P t ht i) := by
  refine ⟨fun z => ⟨?_⟩⟩
  rw [prot.bbUserKernel_apply]
  let p0z := prot.p0StepKernel P₀ hP₀_nn hP₀_sum t ht i z
  let γz : 𝒵 → ℝ := fun zi' => ∑ xi : 𝒳, P xi * prot.cStep P₀ ε t ht i (z, zi') xi
  have hγz_m : Measurable γz :=
    Finset.measurable_sum _ fun xi _ =>
      measurable_const.mul ((prot.cStep_measurable P₀ ε t ht i xi).comp measurable_prodMk_left)
  have hγz_bd : ∀ zi', Real.exp (-ε) ≤ γz zi' ∧ γz zi' ≤ Real.exp ε := fun zi' => by
    constructor
    · calc Real.exp (-ε) = ∑ xi, P xi * Real.exp (-ε) := by rw [← Finset.sum_mul, hP_sum, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun xi _ =>
            mul_le_mul_of_nonneg_left (prot.cStep_bounds P₀ hε t ht i (z, zi') xi).1 (hP_nn xi)
    · calc _ ≤ ∑ xi, P xi * Real.exp ε := Finset.sum_le_sum fun xi _ =>
            mul_le_mul_of_nonneg_left (prot.cStep_bounds P₀ hε t ht i (z, zi') xi).2 (hP_nn xi)
        _ = Real.exp ε := by rw [← Finset.sum_mul, hP_sum, one_mul]
  have hγz_int : Integrable γz p0z := Integrable.of_bound hγz_m.aestronglyMeasurable (Real.exp ε)
    (ae_of_all _ fun zi' => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_trans (Real.exp_pos _).le (hγz_bd zi').1)]
      exact (hγz_bd zi').2)
  have hα_pos : 0 < ∫ zi', γz zi' ∂p0z := lt_of_lt_of_le (Real.exp_pos (-ε)) <| by
    calc Real.exp (-ε) = ∫ _zi', Real.exp (-ε) ∂p0z := by simp
      _ ≤ ∫ zi', γz zi' ∂p0z := integral_mono (integrable_const _) hγz_int fun zi' => (hγz_bd zi').1
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hγz_int.div_const _)
        (ae_of_all _ fun zi' => div_nonneg (le_trans (Real.exp_pos _).le (hγz_bd zi').1) hα_pos.le),
      integral_div, div_self hα_pos.ne', ENNReal.ofReal_one]

/-- Round-`t` product Markov kernel for a sequence of distributions `P_seq : ℕ → 𝒳 → ℝ`
on general standard Borel message spaces `𝒵`. -/
noncomputable def bbRoundKernel (prot : BlackboardProtocol n k 𝒳 ℛ 𝒵)
    (P₀ : 𝒳 → ℝ) (hP₀_nn : ∀ x, 0 ≤ P₀ x) (hP₀_sum : ∑ x, P₀ x = 1)
    {ε : ℝ} (hε : 0 ≤ ε)
    (P_seq : ℕ → 𝒳 → ℝ) (hP_nn : ∀ t x, 0 ≤ P_seq t x) (hP_sum : ∀ t, ∑ x, P_seq t x = 1)
    (t : ℕ) : Kernel (Fin t → Fin n → 𝒵) (Fin n → 𝒵) :=
  if ht : t < k then
    @piKernel _ n (fun _ => 𝒵) _ _
      (fun i => prot.bbUserKernel P₀ hP₀_nn hP₀_sum ε (P_seq t) t ht i)
      (fun i => prot.isMarkovKernel_bbUserKernel P₀ hP₀_nn hP₀_sum hε (hP_nn t) (hP_sum t) t ht i)
  else
    Kernel.const _ (Measure.pi fun _ : Fin n => Measure.dirac (Classical.arbitrary 𝒵))

lemma isMarkovKernel_bbRoundKernel (prot : BlackboardProtocol n k 𝒳 ℛ 𝒵)
    (P₀ : 𝒳 → ℝ) (hP₀_nn : ∀ x, 0 ≤ P₀ x) (hP₀_sum : ∑ x, P₀ x = 1)
    {ε : ℝ} (hε : 0 ≤ ε)
    (P_seq : ℕ → 𝒳 → ℝ) (hP_nn : ∀ t x, 0 ≤ P_seq t x) (hP_sum : ∀ t, ∑ x, P_seq t x = 1)
    (t : ℕ) :
    IsMarkovKernel (prot.bbRoundKernel P₀ hP₀_nn hP₀_sum hε P_seq hP_nn hP_sum t) := by
  unfold bbRoundKernel
  split_ifs with ht
  · exact @instIsMarkovKernelPiKernel _ n (fun _ => 𝒵) _ _ _
      (fun i => prot.isMarkovKernel_bbUserKernel P₀ hP₀_nn hP₀_sum hε (hP_nn t) (hP_sum t) t ht i)
  · infer_instance

/-- **Step 1(a–c) on Standard Borel Message Spaces**:
For ANY standard Borel message space `[StandardBorelSpace 𝒵] [Nonempty 𝒵]`, arbitrary measurable
persistent private tapes `(ℛ, ρ)`, full-support `P₀`, and full-transcript pure `ε`-LDP blackboard
protocol `prot.IsPureLDP ε` (`0 ≤ ε`), the actual interactive transcript law `prot.transcriptLaw P`
is IDENTICALLY EQUAL to
`DPTheory.adaptivePi (fun t _ => prot.bbRoundKernel P₀ ... (fun _ => P) ... t) k ()`! -/
theorem transcriptLaw_eq_adaptivePi (prot : BlackboardProtocol n k 𝒳 ℛ 𝒵)
    {ε : ℝ} (hε : 0 ≤ ε) (hDP : prot.IsPureLDP ε)
    {P₀ P : 𝒳 → ℝ} (hP₀_pos : ∀ x, 0 < P₀ x) (hP₀_sum : ∑ x, P₀ x = 1)
    (hP_nn : ∀ x, 0 ≤ P x) (hP_sum : ∑ x, P x = 1) :
    prot.transcriptLaw P =
      adaptivePi (fun t _ => prot.bbRoundKernel P₀ (fun x => (hP₀_pos x).le) hP₀_sum hε
        (fun _ => P) (fun _ => hP_nn) (fun _ => hP_sum) t) k () := by
  classical
  have hP₀_nn : ∀ x, 0 ≤ P₀ x := fun x => (hP₀_pos x).le
  have := prot.hρ_prob
  -- Equip finite 𝒳 locally with the discrete measurable space to build the joint product law Prob₀
  let : MeasurableSpace 𝒳 := ⊤
  have : DiscreteMeasurableSpace 𝒳 := ⟨fun _ => trivial⟩
  let μP₀ : Measure 𝒳 := channelMix P₀ Measure.dirac
  have : IsProbabilityMeasure μP₀ := isProbabilityMeasure_channelMix hP₀_nn hP₀_sum Measure.dirac
  let ν₀ : Fin n → Measure (𝒳 × ℛ) := fun i => μP₀.prod (prot.ρ i)
  have : ∀ i, IsProbabilityMeasure (ν₀ i) := fun i => inferInstance
  let Prob₀ : Measure (Fin n → 𝒳 × ℛ) := Measure.pi ν₀
  have : IsProbabilityMeasure Prob₀ := inferInstance
  -- Measurable equivalence separating inputs and tapes: (Fin n → 𝒳 × ℛ) ≃ᵐ (Fin n → 𝒳) × (Fin n → ℛ)
  let eSplit : (Fin n → 𝒳 × ℛ) ≃ᵐ (Fin n → 𝒳) × (Fin n → ℛ) :=
    { toFun := fun xr => (fun i => (xr i).1, fun i => (xr i).2)
      invFun := fun p i => (p.1 i, p.2 i)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      measurable_toFun :=
        (measurable_pi_iff.mpr fun i => measurable_fst.comp (measurable_pi_apply i)).prodMk
          (measurable_pi_iff.mpr fun i => measurable_snd.comp (measurable_pi_apply i))
      measurable_invFun :=
        measurable_pi_iff.mpr fun i =>
          ((measurable_pi_apply i).comp measurable_fst).prodMk
            ((measurable_pi_apply i).comp measurable_snd) }
  have hProb₀_map : Prob₀.map eSplit = (Measure.pi fun _ : Fin n => μP₀).prod (Measure.pi prot.ρ) := by
    have : IsProbabilityMeasure (Prob₀.map eSplit) :=
      ⟨by rw [Measure.map_apply eSplit.measurable MeasurableSet.univ]; simp⟩
    refine (Measure.ext_prod fun {A B} hA hB => ?_).symm
    -- Show both agree on arbitrary A (finite discrete) ×ˢ B by π-λ / Measure.pi_eq on B
    have hrect : ∀ (s : Fin n → Set 𝒳) (t : Fin n → Set ℛ),
        (∀ i, MeasurableSet (t i)) →
        ((Measure.pi fun _ : Fin n => μP₀).prod (Measure.pi prot.ρ))
          ((Set.univ.pi s) ×ˢ (Set.univ.pi t)) =
        (Prob₀.map eSplit) ((Set.univ.pi s) ×ˢ (Set.univ.pi t)) := by
      intro s t ht
      rw [Measure.prod_prod, Measure.pi_pi, Measure.pi_pi,
          Measure.map_apply eSplit.measurable
            ((MeasurableSet.univ_pi fun _ => MeasurableSet.of_discrete).prod (MeasurableSet.univ_pi ht))]
      have hpre : eSplit ⁻¹' ((Set.univ.pi s) ×ˢ (Set.univ.pi t)) =
          Set.univ.pi fun i => s i ×ˢ t i := by
        ext xr; simp [eSplit, forall_and]
      rw [hpre, Measure.pi_pi]
      simp_rw [ν₀, Measure.prod_prod]
      exact (Finset.prod_mul_distrib).symm
    -- Decompose A = ⋃ x ∈ A.toFinset, {x} and compare measures on Fin n → ℛ for each fixed x
    have hprod_union : A ×ˢ B = ⋃ x ∈ A.toFinset, ({x} : Set (Fin n → 𝒳)) ×ˢ B := by
      ext ⟨x, r⟩; simp
    have hdisj_prod : Set.PairwiseDisjoint (A.toFinset : Set (Fin n → 𝒳))
        (fun x => ({x} : Set (Fin n → 𝒳)) ×ˢ B) := by
      intro a _ b _ hab
      change Disjoint ({a} ×ˢ B) ({b} ×ˢ B)
      rw [Set.disjoint_left]
      rintro ⟨x, _⟩ ⟨ha, _⟩ ⟨hb, _⟩
      exact hab (ha.symm.trans hb)
    rw [hprod_union,
        measure_biUnion_finset hdisj_prod (fun _ _ => MeasurableSet.of_discrete.prod hB),
        measure_biUnion_finset hdisj_prod (fun _ _ => MeasurableSet.of_discrete.prod hB)]
    refine Finset.sum_congr rfl fun x _ => ?_
    -- For fixed x, compare the finite measures W ↦ μ ({x} ×ˢ W) via π-λ induction!
    have hsing_pi : ({x} : Set (Fin n → 𝒳)) = Set.univ.pi (fun i => {x i}) := by
      ext y; simp [funext_iff]
    let μL : Measure (Fin n → ℛ) := (Measure.pi fun _ : Fin n => μP₀) {x} • Measure.pi prot.ρ
    let μR : Measure (Fin n → ℛ) :=
      ((Prob₀.map eSplit).restrict (({x} : Set (Fin n → 𝒳)) ×ˢ Set.univ)).snd
    have hL_eq : ∀ W, MeasurableSet W → ((Measure.pi fun _ : Fin n => μP₀).prod (Measure.pi prot.ρ)) ({x} ×ˢ W) = μL W :=
      fun W _ => by rw [Measure.prod_prod]; rfl
    have hR_eq : ∀ W, MeasurableSet W → (Prob₀.map eSplit) ({x} ×ˢ W) = μR W := fun W hW => by
      rw [Measure.snd_apply hW, Measure.restrict_apply (measurable_snd hW)]
      congr 1; ext ⟨y, r⟩; simp [and_comm]
    rw [hL_eq B hB, hR_eq B hB]
    -- Show μL = μR by π-λ induction on MeasurableSpace.pi
    suffices hmeas_eq : μL = μR by rw [hmeas_eq]
    have hpi_gen : (MeasurableSpace.pi : MeasurableSpace (Fin n → ℛ)) =
        MeasurableSpace.generateFrom {u | ∃ t : Fin n → Set ℛ, (∀ i, MeasurableSet (t i)) ∧ u = Set.univ.pi t} := by
      rw [← generateFrom_pi]; congr 1; ext t; simp [eq_comm]
    have hisPi : IsPiSystem {u : Set (Fin n → ℛ) |
        ∃ t : Fin n → Set ℛ, (∀ i, MeasurableSet (t i)) ∧ u = Set.univ.pi t} := by
      rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ _
      refine ⟨fun i => t₁ i ∩ t₂ i, fun i => (ht₁ i).inter (ht₂ i), ?_⟩
      ext r; simp [forall_and]
    have huniv : μL Set.univ = μR Set.univ := by
      have h1 := hrect (fun i => {x i}) (fun _ => Set.univ) (fun _ => MeasurableSet.univ)
      have hpu : Set.univ.pi (fun _ : Fin n => (Set.univ : Set ℛ)) = Set.univ := by ext _; simp
      rw [← hsing_pi, hpu] at h1
      rw [← hL_eq Set.univ MeasurableSet.univ, ← hR_eq Set.univ MeasurableSet.univ]; exact h1
    have hL_fin : μL Set.univ ≠ ⊤ := by
      dsimp [μL]; exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
    ext S hS
    refine MeasurableSpace.induction_on_inter hpi_gen hisPi ?_ ?_ ?_ ?_ S hS
    · simp
    · rintro _ ⟨t, ht, rfl⟩
      have h1 := hrect (fun i => {x i}) t ht
      rw [← hsing_pi] at h1
      rw [← hL_eq _ (MeasurableSet.univ_pi ht), ← hR_eq _ (MeasurableSet.univ_pi ht)]; exact h1
    · intro u hu ih
      rw [measure_compl hu (ne_top_of_le_ne_top hL_fin (measure_mono (Set.subset_univ u))),
          measure_compl hu (ne_top_of_le_ne_top (huniv ▸ hL_fin) (measure_mono (Set.subset_univ u))),
          huniv, ih]
    · intro f hdisj_f hf_m ih
      rw [measure_iUnion hdisj_f hf_m, measure_iUnion hdisj_f hf_m]
      exact tsum_congr ih
  -- Exact bridge for integrating nonnegative measurable functions over Prob₀
  have hProb₀_lintegral : ∀ (g : (Fin n → 𝒳 × ℛ) → ℝ≥0∞), Measurable g →
      ∫⁻ xr, g xr ∂Prob₀ =
        ∑ x : Fin n → 𝒳, ENNReal.ofReal (∏ i : Fin n, P₀ (x i)) *
          ∫⁻ r, g (fun i => (x i, r i)) ∂(Measure.pi prot.ρ) := by
    intro g hg
    have hg' : Measurable (g ∘ eSplit.symm) := hg.comp eSplit.symm.measurable
    have h1 : ∫⁻ xr, g xr ∂Prob₀ = ∫⁻ p, (g ∘ eSplit.symm) p ∂(Prob₀.map eSplit) := by
      rw [lintegral_map hg' eSplit.measurable]
      refine lintegral_congr fun xr => by simp [eSplit]
    rw [h1, hProb₀_map, lintegral_prod _ hg'.aemeasurable]
    have hsing : ∀ x : Fin n → 𝒳,
        (Measure.pi fun _ : Fin n => μP₀) {x} = ENNReal.ofReal (∏ i : Fin n, P₀ (x i)) := by
      intro x
      have hpi : ({x} : Set (Fin n → 𝒳)) = Set.univ.pi (fun i => {x i}) := by ext y; simp [funext_iff]
      rw [hpi, Measure.pi_pi, ENNReal.ofReal_prod_of_nonneg (fun i _ => hP₀_nn (x i))]
      refine Finset.prod_congr rfl fun i _ => ?_
      change channelMix P₀ Measure.dirac {x i} = _
      rw [channelMix_apply, Finset.sum_eq_single (x i)]
      · simp
      · intro b _ hne
        rw [Measure.dirac_apply' _ MeasurableSet.of_discrete,
            Set.indicator_of_notMem (by simp [hne]), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    -- Evaluate lintegral over finite discrete (Fin n → 𝒳)
    let φ : (Fin n → 𝒳) → ℝ≥0∞ := fun x => ∫⁻ r, g (fun i => (x i, r i)) ∂(Measure.pi prot.ρ)
    have hrew : φ = fun x => ∑ y : Fin n → 𝒳, ({y} : Set (Fin n → 𝒳)).indicator (fun _ => φ y) x := by
      funext x
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hyx; simp [Set.indicator_of_notMem, Ne.symm hyx]
      · intro h; exact absurd (Finset.mem_univ _) h
    change ∫⁻ x, φ x ∂(Measure.pi fun _ : Fin n => μP₀) = _
    conv_lhs => rw [hrew]
    rw [lintegral_finset_sum_local _ Finset.univ fun _ _ => Measurable.of_discrete]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [lintegral_indicator MeasurableSet.of_discrete, setLIntegral_const, hsing x, mul_comm]
  -- Define prefix execution on the joint space Ω = Fin n → 𝒳 × ℛ
  let Z : ∀ (t : ℕ), t ≤ k → (Fin n → 𝒳 × ℛ) → (Fin t → Fin n → 𝒵) :=
    fun t ht xr => prot.execPrefix t ht (fun i => (xr i).1) (fun i => (xr i).2)
  have hZ_m : ∀ (t : ℕ) (ht : t ≤ k), Measurable (Z t ht) := by
    intro t ht S hS
    have hpre : Z t ht ⁻¹' S =
        ⋃ x : Fin n → 𝒳,
          ({xr : Fin n → 𝒳 × ℛ | (fun i => (xr i).1) = x}) ∩
          ((fun xr : Fin n → 𝒳 × ℛ => prot.execPrefix t ht x (fun i => (xr i).2)) ⁻¹' S) := by
      ext xr
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, Z]
      constructor
      · intro h; exact ⟨fun i => (xr i).1, rfl, h⟩
      · rintro ⟨x, rfl, h⟩; exact h
    rw [hpre]
    refine MeasurableSet.iUnion fun x => ?_
    have hm1 : Measurable (fun xr : Fin n → 𝒳 × ℛ => fun i => (xr i).1) :=
      measurable_pi_iff.mpr fun i => measurable_fst.comp (measurable_pi_apply i)
    have hm2 : Measurable (fun xr : Fin n → 𝒳 × ℛ => fun i => (xr i).2) :=
      measurable_pi_iff.mpr fun i => measurable_snd.comp (measurable_pi_apply i)
    exact (hm1 (MeasurableSet.of_discrete (s := {x}))).inter (((prot.execPrefix_measurable t ht x).comp hm2) hS)
  have hZ_map : ∀ (t : ℕ) (ht : t ≤ k), Prob₀.map (Z t ht) = prot.prefixLaw t ht P₀ := by
    intro t ht
    ext E hE
    rw [Measure.map_apply (hZ_m t ht) hE, ← lintegral_indicator_one ((hZ_m t ht) hE),
        hProb₀_lintegral ((Z t ht ⁻¹' E).indicator (1 : (Fin n → 𝒳 × ℛ) → ℝ≥0∞))
          (measurable_const.indicator ((hZ_m t ht) hE)),
        prefixLaw, channelMix_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    have hind : (fun r => (Z t ht ⁻¹' E).indicator (1 : (Fin n → 𝒳 × ℛ) → ℝ≥0∞) (fun i => (x i, r i))) =
        (prot.execPrefix t ht x ⁻¹' E).indicator 1 := by
      funext r; by_cases hr : prot.execPrefix t ht x r ∈ E <;> simp [Z, hr]
    rw [hind, lintegral_indicator_one ((prot.execPrefix_measurable t ht x) hE),
        prefixMeasure, Measure.map_apply (prot.execPrefix_measurable t ht x) hE]
  have hZ_step_m : ∀ (t : ℕ) (ht : t < k) (i : Fin n),
      Measurable (fun xr : Fin n → 𝒳 × ℛ =>
        (Z t (le_of_lt ht) xr, prot.f ⟨t, ht⟩ i (xr i).1 (xr i).2 (Z t (le_of_lt ht) xr))) := by
    intro t ht i
    refine (hZ_m t (le_of_lt ht)).prodMk ?_
    intro S hS
    have hpre : (fun xr : Fin n → 𝒳 × ℛ =>
          prot.f ⟨t, ht⟩ i (xr i).1 (xr i).2 (Z t (le_of_lt ht) xr)) ⁻¹' S =
        ⋃ xi : 𝒳,
          ({xr : Fin n → 𝒳 × ℛ | (xr i).1 = xi}) ∩
          ((fun xr => prot.f ⟨t, ht⟩ i xi (xr i).2 (Z t (le_of_lt ht) xr)) ⁻¹' S) := by
      ext xr; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun h => ⟨(xr i).1, rfl, h⟩, fun ⟨_, hEq, h⟩ => hEq ▸ h⟩
    rw [hpre]
    refine MeasurableSet.iUnion fun xi => ?_
    have hm_xi : Measurable (fun xr : Fin n → 𝒳 × ℛ => (xr i).1) :=
      measurable_fst.comp (measurable_pi_apply i)
    exact (hm_xi (MeasurableSet.of_discrete (s := {xi}))).inter
      (((prot.hf_meas ⟨t, ht⟩ i xi).comp
        ((measurable_snd.comp (measurable_pi_apply i)).prodMk (hZ_m t (le_of_lt ht)))) hS)
  have hZ_step_map : ∀ (t : ℕ) (ht : t < k) (i : Fin n),
      Prob₀.map (fun xr : Fin n → 𝒳 × ℛ =>
        (Z t (le_of_lt ht) xr, prot.f ⟨t, ht⟩ i (xr i).1 (xr i).2 (Z t (le_of_lt ht) xr))) =
      prot.jointStepMeasure P₀ t ht i := by
    intro t ht i
    ext E hE
    rw [Measure.map_apply (hZ_step_m t ht i) hE, ← lintegral_indicator_one ((hZ_step_m t ht i) hE),
        hProb₀_lintegral (((fun xr : Fin n → 𝒳 × ℛ =>
          (Z t (le_of_lt ht) xr, prot.f ⟨t, ht⟩ i (xr i).1 (xr i).2 (Z t (le_of_lt ht) xr))) ⁻¹' E).indicator
          (1 : (Fin n → 𝒳 × ℛ) → ℝ≥0∞))
          (measurable_const.indicator ((hZ_step_m t ht i) hE)),
        jointStepMeasure, channelMix_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    have hmx : Measurable (fun r : Fin n → ℛ =>
        (prot.execPrefix t (le_of_lt ht) x r,
         prot.f ⟨t, ht⟩ i (x i) (r i) (prot.execPrefix t (le_of_lt ht) x r))) :=
      (prot.execPrefix_measurable t (le_of_lt ht) x).prodMk
        ((prot.hf_meas ⟨t, ht⟩ i (x i)).comp
          ((measurable_pi_apply i).prodMk (prot.execPrefix_measurable t (le_of_lt ht) x)))
    have hind : (fun r => (((fun xr : Fin n → 𝒳 × ℛ =>
          (Z t (le_of_lt ht) xr, prot.f ⟨t, ht⟩ i (xr i).1 (xr i).2 (Z t (le_of_lt ht) xr))) ⁻¹' E).indicator
          (1 : (Fin n → 𝒳 × ℛ) → ℝ≥0∞) (fun j => (x j, r j)))) =
        ((fun r => (prot.execPrefix t (le_of_lt ht) x r,
          prot.f ⟨t, ht⟩ i (x i) (r i) (prot.execPrefix t (le_of_lt ht) x r))) ⁻¹' E).indicator 1 := by
      funext r; by_cases hr : (prot.execPrefix t (le_of_lt ht) x r,
          prot.f ⟨t, ht⟩ i (x i) (r i) (prot.execPrefix t (le_of_lt ht) x r)) ∈ E <;> simp [Z, hr]
    rw [hind, lintegral_indicator_one (hmx hE), Measure.map_apply hmx hE]
  -- Functional conditional expectation `ce t ht h := min 1 (d((Prob₀.withDensity h).map (Z t ht)) / d(prefixLaw t ht P₀))`
  let ce : ∀ (t : ℕ) (ht : t ≤ k), ((Fin n → 𝒳 × ℛ) → ℝ≥0∞) → (Fin t → Fin n → 𝒵) → ℝ≥0∞ :=
    fun t ht h z => min 1 (((Prob₀.withDensity h).map (Z t ht)).rnDeriv (prot.prefixLaw t ht P₀) z)
  have hce_m : ∀ t ht h, Measurable (ce t ht h) := fun t ht h =>
    measurable_const.min (Measure.measurable_rnDeriv _ _)
  have hce_le_one : ∀ t ht h z, ce t ht h z ≤ 1 := fun _ _ _ _ => min_le_left _ _
  have hce_spec : ∀ (t : ℕ) (ht : t ≤ k) (h : (Fin n → 𝒳 × ℛ) → ℝ≥0∞),
      Measurable h → (∀ xr, h xr ≤ 1) →
      ∀ (F : (Fin t → Fin n → 𝒵) → ℝ≥0∞), Measurable F →
        ∫⁻ xr, F (Z t ht xr) * h xr ∂Prob₀ =
          ∫⁻ z, F z * ce t ht h z ∂(prot.prefixLaw t ht P₀) := by
    intro t ht h hh hle F hF
    have : IsProbabilityMeasure (prot.prefixLaw t ht P₀) :=
      prot.isProbabilityMeasure_prefixLaw t ht hP₀_nn hP₀_sum
    have hwd_le : Prob₀.withDensity h ≤ Prob₀ := by
      refine Measure.le_intro fun T hT _ => ?_
      rw [withDensity_apply _ hT]
      calc ∫⁻ xr in T, h xr ∂Prob₀ ≤ ∫⁻ _ in T, 1 ∂Prob₀ := setLIntegral_mono' hT fun xr _ => hle xr
        _ = Prob₀ T := by simp
    have hle_m : (Prob₀.withDensity h).map (Z t ht) ≤ prot.prefixLaw t ht P₀ := by
      rw [← hZ_map t ht]
      exact Measure.map_mono hwd_le (hZ_m t ht)
    have : IsFiniteMeasure ((Prob₀.withDensity h).map (Z t ht)) :=
      isFiniteMeasure_of_le (prot.prefixLaw t ht P₀) hle_m
    have hac : (Prob₀.withDensity h).map (Z t ht) ≪ prot.prefixLaw t ht P₀ :=
      Measure.absolutelyContinuous_of_le hle_m
    have hrn_le1 : ((Prob₀.withDensity h).map (Z t ht)).rnDeriv (prot.prefixLaw t ht P₀) ≤ᵐ[prot.prefixLaw t ht P₀] 1 :=
      Measure.rnDeriv_le_one_of_le hle_m
    have hce_ae : ce t ht h =ᵐ[prot.prefixLaw t ht P₀]
        ((Prob₀.withDensity h).map (Z t ht)).rnDeriv (prot.prefixLaw t ht P₀) :=
      hrn_le1.mono fun z hz => min_eq_right hz
    calc ∫⁻ xr, F (Z t ht xr) * h xr ∂Prob₀
        = ∫⁻ xr, F (Z t ht xr) ∂(Prob₀.withDensity h) := by
          rw [lintegral_withDensity_eq_lintegral_mul₀ (f := h) (g := fun xr => F (Z t ht xr))
            hh.aemeasurable (hF.comp (hZ_m t ht)).aemeasurable]
          refine lintegral_congr fun xr => mul_comm _ _
      _ = ∫⁻ z, F z ∂((Prob₀.withDensity h).map (Z t ht)) := (lintegral_map hF (hZ_m t ht)).symm
      _ = ∫⁻ z, F z * ((Prob₀.withDensity h).map (Z t ht)).rnDeriv (prot.prefixLaw t ht P₀) z
            ∂(prot.prefixLaw t ht P₀) := by
          conv_lhs => rw [← Measure.withDensity_rnDeriv_eq _ _ hac]
          rw [lintegral_withDensity_eq_lintegral_mul₀ (g := F) (Measure.measurable_rnDeriv _ _).aemeasurable hF.aemeasurable]
          refine lintegral_congr fun z => mul_comm _ _
      _ = ∫⁻ z, F z * ce t ht h z ∂(prot.prefixLaw t ht P₀) :=
          lintegral_congr_ae (hce_ae.mono fun z hz => by simp [hz])
  have hce_ae_eq : ∀ (t : ℕ) (ht : t ≤ k) (h : (Fin n → 𝒳 × ℛ) → ℝ≥0∞),
      Measurable h → (∀ xr, h xr ≤ 1) →
      ∀ (ψ : (Fin t → Fin n → 𝒵) → ℝ≥0∞), Measurable ψ →
        (∀ E, MeasurableSet E → ∫⁻ xr in Z t ht ⁻¹' E, h xr ∂Prob₀ = ∫⁻ z in E, ψ z ∂(prot.prefixLaw t ht P₀)) →
        ce t ht h =ᵐ[prot.prefixLaw t ht P₀] ψ := by
    intro t ht h hh hle ψ hψ heq
    have : IsProbabilityMeasure (prot.prefixLaw t ht P₀) :=
      prot.isProbabilityMeasure_prefixLaw t ht hP₀_nn hP₀_sum
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (hce_m t ht h) hψ fun E hE _ => ?_
    have h1 := hce_spec t ht h hh hle (E.indicator 1) (measurable_const.indicator hE)
    have hL : ∫⁻ xr, E.indicator 1 (Z t ht xr) * h xr ∂Prob₀ = ∫⁻ xr in Z t ht ⁻¹' E, h xr ∂Prob₀ := by
      rw [← lintegral_indicator ((hZ_m t ht) hE)]
      refine lintegral_congr fun xr => by by_cases hxr : Z t ht xr ∈ E <;> simp [hxr]
    have hR : ∫⁻ z, E.indicator 1 z * ce t ht h z ∂(prot.prefixLaw t ht P₀) =
        ∫⁻ z in E, ce t ht h z ∂(prot.prefixLaw t ht P₀) := by
      rw [← lintegral_indicator hE]
      refine lintegral_congr fun z => by by_cases hz : z ∈ E <;> simp [hz]
    rw [hL, hR] at h1
    exact h1.symm.trans (heq E hE)
  -- STEP 1 INDUCTION: conditional independence at round t AND single-message step factorization
  have hCI_both : ∀ (t : ℕ) (ht : t ≤ k),
      (∀ (A : Fin n → Set (𝒳 × ℛ)), (∀ i, MeasurableSet (A i)) →
        ∀ (E : Set (Fin t → Fin n → 𝒵)), MeasurableSet E →
          ∫⁻ xr in Z t ht ⁻¹' E, (∏ i : Fin n, (A i).indicator 1 (xr i)) ∂Prob₀ =
          ∫⁻ z in E, (∏ i : Fin n, ce t ht (fun xr => (A i).indicator 1 (xr i)) z) ∂(prot.prefixLaw t ht P₀)) ∧
      (∀ (m : ℕ), m + 1 = t → ∀ (hm_lt : m < k),
        ∀ (A' : Fin n → Set (𝒳 × ℛ)), (∀ i, MeasurableSet (A' i)) →
          ∀ (F : Set (Fin (m + 1) → Fin n → 𝒵)), MeasurableSet F →
            ∫⁻ xr in Z (m + 1) hm_lt ⁻¹' F, (∏ i : Fin n, (A' i).indicator 1 (xr i)) ∂Prob₀ =
            ∫⁻ p in measurableEquivFinSnoc ⁻¹' F,
              (∏ i : Fin n,
                ((Prob₀.withDensity (fun xr => (A' i).indicator 1 (xr i))).map
                  (fun xr => (Z m (le_of_lt hm_lt) xr,
                    prot.f ⟨m, hm_lt⟩ i (xr i).1 (xr i).2 (Z m (le_of_lt hm_lt) xr)))).rnDeriv
                  (prot.jointStepMeasure P₀ m hm_lt i) (p.1, p.2 i))
              ∂((prot.prefixLaw m (le_of_lt hm_lt) P₀) ⊗ₘ
                @piKernel _ n (fun _ => 𝒵) _ _
                  (fun i => prot.p0StepKernel P₀ hP₀_nn hP₀_sum m hm_lt i)
                  (fun i => prot.instIsMarkovKernelP0StepKernel P₀ hP₀_nn hP₀_sum m hm_lt i))) := by
    intro t
    induction t with
    | zero =>
      intro ht
      refine ⟨?_, fun m hm => by omega⟩
      intro A hA E hE
      have : IsProbabilityMeasure (prot.prefixLaw 0 ht P₀) :=
        prot.isProbabilityMeasure_prefixLaw 0 ht hP₀_nn hP₀_sum
      by_cases hmem : (Fin.elim0 : Fin 0 → Fin n → 𝒵) ∈ E
      · have hEu : E = Set.univ := by ext z; simp [Subsingleton.elim z Fin.elim0, hmem]
        subst hEu
        simp only [Set.preimage_univ, Measure.restrict_univ]
        have hLHS : ∫⁻ xr, (∏ i : Fin n, (A i).indicator 1 (xr i)) ∂Prob₀ = ∏ i : Fin n, ν₀ i (A i) := by
          rw [lintegral_pi_prod_fin ν₀ (f := fun i y => (A i).indicator (1 : 𝒳 × ℛ → ℝ≥0∞) y)
            fun i => measurable_const.indicator (hA i)]
          refine Finset.prod_congr rfl fun i _ => lintegral_indicator_one (hA i)
        have hce_const : ∀ i : Fin n,
            ce 0 ht (fun xr => (A i).indicator 1 (xr i)) =ᵐ[prot.prefixLaw 0 ht P₀] fun _ => ν₀ i (A i) := by
          intro i
          refine hce_ae_eq 0 ht _ ((measurable_const.indicator (hA i)).comp (measurable_pi_apply i))
            (fun xr => by by_cases h : xr i ∈ A i <;> simp [h]) _ measurable_const fun S hS => ?_
          by_cases hS0 : (Fin.elim0 : Fin 0 → Fin n → 𝒵) ∈ S
          · have hSu : S = Set.univ := by ext z; simp [Subsingleton.elim z Fin.elim0, hS0]
            subst hSu
            simp only [Set.preimage_univ, Measure.restrict_univ, lintegral_const, measure_univ, mul_one]
            change ∫⁻ xr, (A i).indicator (1 : 𝒳 × ℛ → ℝ≥0∞) (xr i) ∂Prob₀ = ν₀ i (A i)
            have h1 : ∀ xr : Fin n → 𝒳 × ℛ, (A i).indicator (1 : 𝒳 × ℛ → ℝ≥0∞) (xr i) =
                ∏ j : Fin n, (if j = i then A j else Set.univ).indicator 1 (xr j) := by
              intro xr
              rw [Finset.prod_eq_single i]
              · simp
              · intro j _ hji; simp [hji]
              · intro h; exact absurd (Finset.mem_univ i) h
            rw [lintegral_congr h1, lintegral_pi_prod_fin ν₀
              (f := fun j y => (if j = i then A j else Set.univ).indicator (1 : 𝒳 × ℛ → ℝ≥0∞) y)
              fun j => by split_ifs; exact measurable_const.indicator (hA j); exact measurable_const.indicator MeasurableSet.univ]
            rw [Finset.prod_eq_single i]
            · simp [lintegral_indicator_one (hA i)]
            · intro j _ hji; simp [hji]
            · intro h; exact absurd (Finset.mem_univ i) h
          · have hSe : S = ∅ := by ext z; simp [Subsingleton.elim z Fin.elim0, hS0]
            subst hSe; simp
        rw [hLHS]
        have hprod_ae : (fun z => ∏ i : Fin n, ce 0 ht (fun xr => (A i).indicator 1 (xr i)) z) =ᵐ[prot.prefixLaw 0 ht P₀]
            fun _ => ∏ i : Fin n, ν₀ i (A i) := by
          have hall : ∀ᵐ z ∂(prot.prefixLaw 0 ht P₀), ∀ i : Fin n,
              ce 0 ht (fun xr => (A i).indicator 1 (xr i)) z = ν₀ i (A i) :=
            ae_all_iff.mpr hce_const
          exact hall.mono fun z hz => Finset.prod_congr rfl fun i _ => hz i
        rw [lintegral_congr_ae hprod_ae, lintegral_const, measure_univ, mul_one]
      · have hEe : E = ∅ := by ext z; simp [Subsingleton.elim z Fin.elim0, hmem]
        subst hEe; simp
    | succ t ih =>
      intro ht
      have ht_le : t ≤ k := Nat.le_of_succ_le ht
      have : IsProbabilityMeasure (prot.prefixLaw t ht_le P₀) :=
        prot.isProbabilityMeasure_prefixLaw t ht_le hP₀_nn hP₀_sum
      have : IsProbabilityMeasure (prot.prefixLaw (t + 1) ht P₀) :=
        prot.isProbabilityMeasure_prefixLaw (t + 1) ht hP₀_nn hP₀_sum
      -- Monotone class extension of `(ih ht_le).1` from `A i ⊆ 𝒳 × ℛ` to `S i ⊆ (𝒳 × ℛ) × H t`!
      have hMC : ∀ (m : ℕ), m ≤ n →
          ∀ (S : Fin n → Set ((𝒳 × ℛ) × (Fin t → Fin n → 𝒵)))
            (A' : Fin n → Set (𝒳 × ℛ)),
            (∀ i, MeasurableSet (S i)) → (∀ i, MeasurableSet (A' i)) →
            ∀ (F : Set (Fin t → Fin n → 𝒵)), MeasurableSet F →
              let w : Fin n → (Fin n → 𝒳 × ℛ) → ℝ≥0∞ := fun i xr =>
                if i.val < m then (S i).indicator 1 (xr i, Z t ht_le xr)
                else (A' i).indicator 1 (xr i)
              ∫⁻ xr in Z t ht_le ⁻¹' F, (∏ i : Fin n, w i xr) ∂Prob₀ =
              ∫⁻ z in F, (∏ i : Fin n, ce t ht_le (w i) z) ∂(prot.prefixLaw t ht_le P₀) := by
        intro m
        induction m with
        | zero =>
          intro _ S A' _ hA' F hF
          simpa using (ih ht_le).1 A' hA' F hF
        | succ m ihm =>
          intro hm S A' hS hA' F hF
          let i₀ : Fin n := ⟨m, hm⟩
          let w : Fin n → (Fin n → 𝒳 × ℛ) → ℝ≥0∞ := fun i xr =>
            if i.val < m + 1 then (S i).indicator 1 (xr i, Z t ht_le xr)
            else (A' i).indicator 1 (xr i)
          have hw_m : ∀ i, Measurable (w i) := fun i => by
            dsimp only [w]; split_ifs
            · exact (measurable_const.indicator (hS i)).comp
                ((measurable_pi_apply i).prodMk (hZ_m t ht_le))
            · exact (measurable_const.indicator (hA' i)).comp (measurable_pi_apply i)
          have hw_le1 : ∀ i xr, w i xr ≤ 1 := fun i xr => by
            dsimp only [w]; split_ifs
            · by_cases h : (xr i, Z t ht_le xr) ∈ S i <;> simp [h]
            · by_cases h : xr i ∈ A' i <;> simp [h]
          -- Define the two finite measures on `(𝒳 × ℛ) × H t` for coordinate `i₀`
          let restL : (Fin n → 𝒳 × ℛ) → ℝ≥0∞ := fun xr =>
            F.indicator 1 (Z t ht_le xr) * ∏ j ∈ Finset.univ.erase i₀, w j xr
          let restR : (Fin n → 𝒳 × ℛ) → ℝ≥0∞ := fun xr =>
            F.indicator 1 (Z t ht_le xr) * ∏ j ∈ Finset.univ.erase i₀, ce t ht_le (w j) (Z t ht_le xr)
          have hrestL_m : Measurable restL :=
            ((measurable_const.indicator hF).comp (hZ_m t ht_le)).mul
              (Finset.measurable_prod _ fun j _ => hw_m j)
          have hrestR_m : Measurable restR :=
            ((measurable_const.indicator hF).comp (hZ_m t ht_le)).mul
              (Finset.measurable_prod _ fun j _ => (hce_m t ht_le (w j)).comp (hZ_m t ht_le))
          have hrestL_le1 : ∀ xr, restL xr ≤ 1 := fun xr => by
            refine mul_le_one (by by_cases h : Z t ht_le xr ∈ F <;> simp [h]) ?_
            exact Finset.prod_le_one fun j _ => hw_le1 j xr
          have hrestR_le1 : ∀ xr, restR xr ≤ 1 := fun xr => by
            refine mul_le_one (by by_cases h : Z t ht_le xr ∈ F <;> simp [h]) ?_
            exact Finset.prod_le_one fun j _ => hce_le_one t ht_le (w j) _
          let proj : (Fin n → 𝒳 × ℛ) → (𝒳 × ℛ) × (Fin t → Fin n → 𝒵) :=
            fun xr => (xr i₀, Z t ht_le xr)
          have hproj_m : Measurable proj := (measurable_pi_apply i₀).prodMk (hZ_m t ht_le)
          let μL : Measure ((𝒳 × ℛ) × (Fin t → Fin n → 𝒵)) := (Prob₀.withDensity restL).map proj
          let μR : Measure ((𝒳 × ℛ) × (Fin t → Fin n → 𝒵)) := (Prob₀.withDensity restR).map proj
          have hμL_fin : IsFiniteMeasure μL := by
            refine ⟨?_⟩
            rw [Measure.map_apply hproj_m MeasurableSet.univ, Set.preimage_univ,
                withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
            exact (lintegral_mono hrestL_le1).trans_lt (by simp)
          have hμ_eval : ∀ (μ_dens : (Fin n → 𝒳 × ℛ) → ℝ≥0∞), Measurable μ_dens →
              ∀ (U : Set ((𝒳 × ℛ) × (Fin t → Fin n → 𝒵))), MeasurableSet U →
                ((Prob₀.withDensity μ_dens).map proj) U =
                  ∫⁻ xr, U.indicator 1 (proj xr) * μ_dens xr ∂Prob₀ := by
            intro μ_dens hd U hU
            rw [Measure.map_apply hproj_m hU, withDensity_apply _ (hproj_m hU),
                ← lintegral_indicator (hproj_m hU)]
            refine lintegral_congr fun xr => by by_cases h : proj xr ∈ U <;> simp [h]
          have hμL_eq_μR : μL = μR := by
            refine Measure.ext_prod fun {U V} hU hV => ?_
            rw [hμ_eval restL hrestL_m _ (hU.prod hV), hμ_eval restR hrestR_m _ (hU.prod hV)]
            -- On rectangle U ×ˢ V, pull V into F ∩ V and use ihm!
            let A'' : Fin n → Set (𝒳 × ℛ) := fun j => if j = i₀ then U else A' j
            have hA''_m : ∀ j, MeasurableSet (A'' j) := fun j => by
              dsimp only [A'']; split_ifs; exact hU; exact hA' j
            have hstep := ihm (Nat.le_of_succ_le hm) S A'' hS hA''_m (F ∩ V) (hF.inter hV)
            dsimp only at hstep
            have hL_rew : ∫⁻ xr, (U ×ˢ V).indicator 1 (proj xr) * restL xr ∂Prob₀ =
                ∫⁻ xr in Z t ht_le ⁻¹' (F ∩ V),
                  (∏ j : Fin n, if j.val < m then (S j).indicator 1 (xr j, Z t ht_le xr)
                    else (A'' j).indicator 1 (xr j)) ∂Prob₀ := by
              rw [← lintegral_indicator ((hZ_m t ht_le) (hF.inter hV))]
              refine lintegral_congr fun xr => ?_
              have hprod_split :
                  (∏ j : Fin n, if j.val < m then (S j).indicator (1 : (𝒳 × ℛ) × (Fin t → Fin n → 𝒵) → ℝ≥0∞) (xr j, Z t ht_le xr)
                    else (A'' j).indicator 1 (xr j)) =
                  U.indicator 1 (xr i₀) * ∏ j ∈ Finset.univ.erase i₀, w j xr := by
                rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
                congr 1
                · simp [i₀, A'']
                · refine Finset.prod_congr rfl fun j hj => ?_
                  have hne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
                  have hval : j.val ≠ m := fun h => hne (Fin.ext h)
                  have hiff : j.val < m ↔ j.val < m + 1 := by omega
                  simp [w, A'', hne, hiff]
              dsimp only [restL, proj]
              by_cases hF' : Z t ht_le xr ∈ F <;> by_cases hV' : Z t ht_le xr ∈ V <;>
                by_cases hU' : xr i₀ ∈ U <;> simp [hF', hV', hU', hprod_split]
            have hR_rew : ∫⁻ xr, (U ×ˢ V).indicator 1 (proj xr) * restR xr ∂Prob₀ =
                ∫⁻ z in F ∩ V,
                  (∏ j : Fin n, ce t ht_le (fun xr =>
                    if j.val < m then (S j).indicator 1 (xr j, Z t ht_le xr)
                    else (A'' j).indicator 1 (xr j)) z) ∂(prot.prefixLaw t ht_le P₀) := by
              let G : (Fin t → Fin n → 𝒵) → ℝ≥0∞ := fun z =>
                (F ∩ V).indicator 1 z * ∏ j ∈ Finset.univ.erase i₀, ce t ht_le (w j) z
              have hG_m : Measurable G :=
                (measurable_const.indicator (hF.inter hV)).mul
                  (Finset.measurable_prod _ fun j _ => hce_m t ht_le (w j))
              have h1 : ∫⁻ xr, (U ×ˢ V).indicator 1 (proj xr) * restR xr ∂Prob₀ =
                  ∫⁻ xr, G (Z t ht_le xr) * U.indicator 1 (xr i₀) ∂Prob₀ := by
                refine lintegral_congr fun xr => ?_
                dsimp only [G, restR, proj]
                by_cases hF' : Z t ht_le xr ∈ F <;> by_cases hV' : Z t ht_le xr ∈ V <;>
                  by_cases hU' : xr i₀ ∈ U <;> simp [hF', hV', hU']
              rw [h1, hce_spec t ht_le (fun xr => U.indicator 1 (xr i₀))
                    ((measurable_const.indicator hU).comp (measurable_pi_apply i₀))
                    (fun xr => by by_cases h : xr i₀ ∈ U <;> simp [h]) G hG_m,
                  ← lintegral_indicator (hF.inter hV)]
              refine lintegral_congr fun z => ?_
              have hprod_split :
                  (∏ j : Fin n, ce t ht_le (fun xr =>
                    if j.val < m then (S j).indicator (1 : (𝒳 × ℛ) × (Fin t → Fin n → 𝒵) → ℝ≥0∞) (xr j, Z t ht_le xr)
                    else (A'' j).indicator 1 (xr j)) z) =
                  ce t ht_le (fun xr => U.indicator 1 (xr i₀)) z *
                    ∏ j ∈ Finset.univ.erase i₀, ce t ht_le (w j) z := by
                rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
                congr 1
                · congr 1; funext xr; simp [i₀, A'']
                · refine Finset.prod_congr rfl fun j hj => ?_
                  congr 1; funext xr
                  have hne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
                  have hval : j.val ≠ m := fun h => hne (Fin.ext h)
                  have hiff : j.val < m ↔ j.val < m + 1 := by omega
                  simp [w, A'', hne, hiff]
              dsimp only [G]
              by_cases hz : z ∈ F ∩ V <;> simp [hz, hprod_split, mul_comm]
            rw [hL_rew, hR_rew]
            exact hstep
          -- Evaluate μL = μR at S i₀!
          have hS_eq := congrArg (fun μ => μ (S i₀)) hμL_eq_μR
          rw [hμ_eval restL hrestL_m (S i₀) (hS i₀), hμ_eval restR hrestR_m (S i₀) (hS i₀)] at hS_eq
          have hL_final : ∫⁻ xr, (S i₀).indicator 1 (proj xr) * restL xr ∂Prob₀ =
              ∫⁻ xr in Z t ht_le ⁻¹' F, (∏ j : Fin n, w j xr) ∂Prob₀ := by
            rw [← lintegral_indicator ((hZ_m t ht_le) hF)]
            refine lintegral_congr fun xr => ?_
            have hprod_split : ∏ j : Fin n, w j xr = (S i₀).indicator 1 (proj xr) * ∏ j ∈ Finset.univ.erase i₀, w j xr := by
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
              congr 1; simp [w, i₀, proj]
            dsimp only [restL]
            by_cases hF' : Z t ht_le xr ∈ F <;> simp [hF', hprod_split]
          have hR_final : ∫⁻ xr, (S i₀).indicator 1 (proj xr) * restR xr ∂Prob₀ =
              ∫⁻ z in F, (∏ j : Fin n, ce t ht_le (w j) z) ∂(prot.prefixLaw t ht_le P₀) := by
            let G : (Fin t → Fin n → 𝒵) → ℝ≥0∞ := fun z =>
              F.indicator 1 z * ∏ j ∈ Finset.univ.erase i₀, ce t ht_le (w j) z
            have hG_m : Measurable G :=
              (measurable_const.indicator hF).mul (Finset.measurable_prod _ fun j _ => hce_m t ht_le (w j))
            have h1 : ∫⁻ xr, (S i₀).indicator 1 (proj xr) * restR xr ∂Prob₀ =
                ∫⁻ xr, G (Z t ht_le xr) * w i₀ xr ∂Prob₀ := by
              refine lintegral_congr fun xr => ?_
              have hi0 : w i₀ xr = (S i₀).indicator 1 (proj xr) := by simp [w, i₀, proj]
              rw [hi0]; dsimp only [G, restR]; ring
            rw [h1, hce_spec t ht_le (w i₀) (hw_m i₀) (hw_le1 i₀) G hG_m, ← lintegral_indicator hF]
            refine lintegral_congr fun z => ?_
            have hprod_split : ∏ j : Fin n, ce t ht_le (w j) z =
                ce t ht_le (w i₀) z * ∏ j ∈ Finset.univ.erase i₀, ce t ht_le (w j) z :=
              (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)).symm
            dsimp only [G]
            by_cases hz : z ∈ F <;> simp [hz, hprod_split, mul_comm]
          change ∫⁻ xr in Z t ht_le ⁻¹' F, (∏ j : Fin n, w j xr) ∂Prob₀ =
            ∫⁻ z in F, (∏ j : Fin n, ce t ht_le (w j) z) ∂(prot.prefixLaw t ht_le P₀)
          rw [← hL_final, ← hR_final]
          exact hS_eq
      -- Apply hMC at m = n to S_i = {(y, z) | y ∈ A i ∧ f t i y.1 y.2 z ∈ B i}!
      have hMC_full : ∀ (S : Fin n → Set ((𝒳 × ℛ) × (Fin t → Fin n → 𝒵))),
          (∀ i, MeasurableSet (S i)) → ∀ (F : Set (Fin t → Fin n → 𝒵)), MeasurableSet F →
          ∫⁻ xr in Z t ht_le ⁻¹' F, (∏ i : Fin n, (S i).indicator 1 (xr i, Z t ht_le xr)) ∂Prob₀ =
          ∫⁻ z in F, (∏ i : Fin n, ce t ht_le (fun xr => (S i).indicator 1 (xr i, Z t ht_le xr)) z)
            ∂(prot.prefixLaw t ht_le P₀) := by
        intro S hS F hF
        have h1 := hMC n le_rfl S (fun _ => Set.univ) hS (fun _ => MeasurableSet.univ) F hF
        simpa [Fin.is_lt] using h1
      -- Helper: for any measurable A_i ⊆ 𝒳 × ℛ, define single-message posterior ψ_i on H t × 𝒵
      have hstep_factor : ∀ (A' : Fin n → Set (𝒳 × ℛ)), (∀ i, MeasurableSet (A' i)) →
          let ψ : Fin n → (Fin t → Fin n → 𝒵) × 𝒵 → ℝ≥0∞ := fun i =>
            ((Prob₀.withDensity (fun xr => (A' i).indicator 1 (xr i))).map
              (fun xr => (Z t ht_le xr, prot.f ⟨t, ht⟩ i (xr i).1 (xr i).2 (Z t ht_le xr)))).rnDeriv
              (prot.jointStepMeasure P₀ t ht i)
          ∀ (F : Set (Fin (t + 1) → Fin n → 𝒵)), MeasurableSet F →
            ∫⁻ xr in Z (t + 1) ht ⁻¹' F, (∏ i : Fin n, (A' i).indicator 1 (xr i)) ∂Prob₀ =
            ∫⁻ p in measurableEquivFinSnoc ⁻¹' F, (∏ i : Fin n, ψ i (p.1, p.2 i))
              ∂((prot.prefixLaw t ht_le P₀) ⊗ₘ
                @piKernel _ n (fun _ => 𝒵) _ _
                  (fun i => prot.p0StepKernel P₀ hP₀_nn hP₀_sum t ht i)
                  (fun i => prot.instIsMarkovKernelP0StepKernel P₀ hP₀_nn hP₀_sum t ht i)) := by
        intro A' hA' ψ F hF
        let μStep : Measure ((Fin t → Fin n → 𝒵) × (Fin n → 𝒵)) :=
          (prot.prefixLaw t ht_le P₀) ⊗ₘ
            @piKernel _ n (fun _ => 𝒵) _ _
              (fun i => prot.p0StepKernel P₀ hP₀_nn hP₀_sum t ht i)
              (fun i => prot.instIsMarkovKernelP0StepKernel P₀ hP₀_nn hP₀_sum t ht i)
        have hψ_m : ∀ i, Measurable (ψ i) := fun i => Measure.measurable_rnDeriv _ _
        have hψ_le : ∀ i,
            (Prob₀.withDensity (fun xr => (A' i).indicator 1 (xr i))).map
              (fun xr => (Z t ht_le xr, prot.f ⟨t, ht⟩ i (xr i).1 (xr i).2 (Z t ht_le xr))) ≤
            prot.jointStepMeasure P₀ t ht i := by
          intro i
          rw [← hZ_step_map t ht i]
          refine Measure.map_mono ?_ (hZ_step_m t ht i)
          refine Measure.le_intro fun T hT _ => ?_
          rw [withDensity_apply _ hT]
          calc ∫⁻ xr in T, (A' i).indicator 1 (xr i) ∂Prob₀
              ≤ ∫⁻ _ in T, 1 ∂Prob₀ := setLIntegral_mono' hT fun xr _ => by
                by_cases h : xr i ∈ A' i <;> simp [h]
            _ = Prob₀ T := by simp
        have hψ_ac : ∀ i,
            (Prob₀.withDensity (fun xr => (A' i).indicator 1 (xr i))).map
              (fun xr => (Z t ht_le xr, prot.f ⟨t, ht⟩ i (xr i).1 (xr i).2 (Z t ht_le xr))) ≪
            prot.jointStepMeasure P₀ t ht i := fun i => Measure.absolutelyContinuous_of_le (hψ_le i)
        have hψ_fin : ∀ i, IsFiniteMeasure
            ((Prob₀.withDensity (fun xr => (A' i).indicator 1 (xr i))).map
              (fun xr => (Z t ht_le xr, prot.f ⟨t, ht⟩ i (xr i).1 (xr i).2 (Z t ht_le xr)))) := fun i => by
          have : IsProbabilityMeasure (prot.jointStepMeasure P₀ t ht i) :=
            prot.isProbabilityMeasure_jointStepMeasure hP₀_nn hP₀_sum t ht i
          exact isFiniteMeasure_of_le (prot.jointStepMeasure P₀ t ht i) (hψ_le i)
        -- For each i and measurable B_i ⊆ 𝒵, ce t (1_{A' i} * 1_{B_i}) =ᵐ fun z => ∫⁻ z' in B_i, ψ i (z, z') dp0
        have hce_ψ : ∀ (i : Fin n) (B : Set 𝒵), MeasurableSet B →
            ce t ht_le (fun xr => ((A' i).indicator 1 (xr i)) *
                (B.indicator 1 (prot.f ⟨t, ht⟩ i (xr i).1 (xr i).2 (Z t ht_le xr)))) =ᵐ[prot.prefixLaw t ht_le P₀]
              fun z => ∫⁻ z' in B, ψ i (z, z') ∂(prot.p0StepKernel P₀ hP₀_nn hP₀_sum t ht i z) := by
          intro i B hB
          have : IsProbabilityMeasure (prot.jointStepMeasure P₀ t ht i) :=
            prot.isProbabilityMeasure_jointStepMeasure hP₀_nn hP₀_sum t ht i
          have : IsFiniteMeasure ((Prob₀.withDensity (fun xr => (A' i).indicator 1 (xr i))).map
              (fun xr => (Z t ht_le xr, prot.f ⟨t, ht⟩ i (xr i).1 (xr i).2 (Z t ht_le xr)))) := hψ_fin i
          have hf_m : Measurable (fun xr : Fin n → 𝒳 × ℛ =>
              prot.f ⟨t, ht⟩ i (xr i).1 (xr i).2 (Z t ht_le xr)) :=
            measurable_snd.comp (hZ_step_m t ht i)
          have hprod_m : Measurable (fun xr : Fin n → 𝒳 × ℛ =>
              (A' i).indicator (1 : 𝒳 × ℛ → ℝ≥0∞) (xr i) *
              B.indicator (1 : 𝒵 → ℝ≥0∞) (prot.f ⟨t, ht⟩ i (xr i).1 (xr i).2 (Z t ht_le xr))) := by
            have h1 : Measurable (fun xr : Fin n → 𝒳 × ℛ => (A' i).indicator (1 : 𝒳 × ℛ → ℝ≥0∞) (xr i)) :=
              (measurable_const.indicator (hA' i)).comp (measurable_pi_apply i)
            have h2 : Measurable (fun xr : Fin n → 𝒳 × ℛ =>
                B.indicator (1 : 𝒵 → ℝ≥0∞) (prot.f ⟨t, ht⟩ i (xr i).1 (xr i).2 (Z t ht_le xr))) :=
              (measurable_const.indicator hB).comp hf_m
            exact h1.mul h2
          have hrhs_m : Measurable (fun z : Fin t → Fin n → 𝒵 =>
              ∫⁻ z' in B, ψ i (z, z') ∂(prot.p0StepKernel P₀ hP₀_nn hP₀_sum t ht i z)) := by
            have hrew : (fun z => ∫⁻ z' in B, ψ i (z, z') ∂(prot.p0StepKernel P₀ hP₀_nn hP₀_sum t ht i z)) =
                fun z => ∫⁻ z', B.indicator (fun z' => ψ i (z, z')) z'
                  ∂(prot.p0StepKernel P₀ hP₀_nn hP₀_sum t ht i z) := by
              funext z; exact (lintegral_indicator hB _).symm
            rw [hrew]
            refine Measurable.lintegral_kernel_prod_right
              (κ := prot.p0StepKernel P₀ hP₀_nn hP₀_sum t ht i) ?_
            have hrew2 : Function.uncurry (fun z z' => B.indicator (fun z' => ψ i (z, z')) z') =
                (Set.univ ×ˢ B).indicator (ψ i) := by
              funext ⟨z, z'⟩; by_cases hz : z' ∈ B <;> simp [hz]
            rw [hrew2]
            exact (hψ_m i).indicator (MeasurableSet.univ.prod hB)
          refine hce_ae_eq t ht_le _ hprod_m (fun xr =>
            mul_le_one (by by_cases h : xr i ∈ A' i <;> simp [h])
              (by by_cases h : prot.f ⟨t, ht⟩ i (xr i).1 (xr i).2 (Z t ht_le xr) ∈ B <;> simp [h]))
            _ hrhs_m fun U hU => ?_
          calc ∫⁻ xr in Z t ht_le ⁻¹' U,
                (A' i).indicator 1 (xr i) * B.indicator 1 (prot.f ⟨t, ht⟩ i (xr i).1 (xr i).2 (Z t ht_le xr)) ∂Prob₀
              = ((Prob₀.withDensity (fun xr => (A' i).indicator 1 (xr i))).map
                  (fun xr => (Z t ht_le xr, prot.f ⟨t, ht⟩ i (xr i).1 (xr i).2 (Z t ht_le xr)))) (U ×ˢ B) := by
                rw [Measure.map_apply (hZ_step_m t ht i) (hU.prod hB),
                    withDensity_apply _ ((hZ_step_m t ht i) (hU.prod hB)),
                    ← lintegral_indicator ((hZ_m t ht_le) hU),
                    ← lintegral_indicator ((hZ_step_m t ht i) (hU.prod hB))]
                refine lintegral_congr fun xr => by
                  by_cases h1 : Z t ht_le xr ∈ U <;>
                  by_cases h2 : prot.f ⟨t, ht⟩ i (xr i).1 (xr i).2 (Z t ht_le xr) ∈ B <;>
                  simp [h1, h2]
            _ = ∫⁻ p in U ×ˢ B, ψ i p ∂(prot.jointStepMeasure P₀ t ht i) :=
                (Measure.setLIntegral_rnDeriv (hψ_ac i) (U ×ˢ B)).symm
            _ = ∫⁻ p in U ×ˢ B, ψ i p ∂((prot.prefixLaw t ht_le P₀) ⊗ₘ
                  (prot.p0StepKernel P₀ hP₀_nn hP₀_sum t ht i)) := by
                rw [prot.compProd_prefixLaw_p0StepKernel P₀ hP₀_nn hP₀_sum t ht i]
            _ = ∫⁻ z in U, ∫⁻ z' in B, ψ i (z, z') ∂(prot.p0StepKernel P₀ hP₀_nn hP₀_sum t ht i z)
                  ∂(prot.prefixLaw t ht_le P₀) :=
                Measure.setLIntegral_compProd (hψ_m i) hU hB
        -- Define the two finite measures on `(Fin t → Fin n → 𝒵) × (Fin n → 𝒵)` and equate them!
        let stepMap : (Fin n → 𝒳 × ℛ) → (Fin t → Fin n → 𝒵) × (Fin n → 𝒵) := fun xr =>
          (Z t ht_le xr, fun i => prot.f ⟨t, ht⟩ i (xr i).1 (xr i).2 (Z t ht_le xr))
        have hstepMap_m : Measurable stepMap :=
          (hZ_m t ht_le).prodMk (measurable_pi_iff.mpr fun i => measurable_snd.comp (hZ_step_m t ht i))
        have hsnoc_step : ∀ xr, measurableEquivFinSnoc (stepMap xr) = Z (t + 1) ht xr := fun _ => rfl
        let μ1 : Measure ((Fin t → Fin n → 𝒵) × (Fin n → 𝒵)) :=
          (Prob₀.withDensity (fun xr => ∏ i : Fin n, (A' i).indicator 1 (xr i))).map stepMap
        let μ2 : Measure ((Fin t → Fin n → 𝒵) × (Fin n → 𝒵)) :=
          μStep.withDensity (fun p => ∏ i : Fin n, ψ i (p.1, p.2 i))
        have hμ1_fin : IsFiniteMeasure μ1 := by
          refine ⟨?_⟩
          rw [Measure.map_apply hstepMap_m MeasurableSet.univ, Set.preimage_univ,
              withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
          exact (lintegral_mono fun xr => Finset.prod_le_one fun i _ => by
            by_cases h : xr i ∈ A' i <;> simp [h]).trans_lt (by simp)
        -- Compare μ1 and μ2 on U ×ˢ (Set.univ.pi B)!
        have hrect_eq : ∀ (U : Set (Fin t → Fin n → 𝒵)), MeasurableSet U →
            ∀ (B : Fin n → Set 𝒵), (∀ i, MeasurableSet (B i)) →
              μ1 (U ×ˢ Set.univ.pi B) = μ2 (U ×ˢ Set.univ.pi B) := by
          intro U hU B hB
          let S : Fin n → Set ((𝒳 × ℛ) × (Fin t → Fin n → 𝒵)) := fun i =>
            {q | q.1 ∈ A' i ∧ prot.f ⟨t, ht⟩ i q.1.1 q.1.2 q.2 ∈ B i}
          have hS_m : ∀ i, MeasurableSet (S i) := by
            intro i
            have hf_q : Measurable (fun q : (𝒳 × ℛ) × (Fin t → Fin n → 𝒵) =>
                prot.f ⟨t, ht⟩ i q.1.1 q.1.2 q.2) := by
              intro T hT
              have hpre : (fun q : (𝒳 × ℛ) × (Fin t → Fin n → 𝒵) =>
                    prot.f ⟨t, ht⟩ i q.1.1 q.1.2 q.2) ⁻¹' T =
                  ⋃ xi : 𝒳,
                    ({q : (𝒳 × ℛ) × (Fin t → Fin n → 𝒵) | q.1.1 = xi}) ∩
                    ((fun q => prot.f ⟨t, ht⟩ i xi q.1.2 q.2) ⁻¹' T) := by
                ext q; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
                exact ⟨fun h => ⟨q.1.1, rfl, h⟩, fun ⟨_, hEq, h⟩ => hEq ▸ h⟩
              rw [hpre]
              refine MeasurableSet.iUnion fun xi => ?_
              have hm_xi : Measurable (fun q : (𝒳 × ℛ) × (Fin t → Fin n → 𝒵) => q.1.1) :=
                measurable_fst.comp measurable_fst
              exact (hm_xi (MeasurableSet.of_discrete (s := {xi}))).inter
                (((prot.hf_meas ⟨t, ht⟩ i xi).comp
                  ((measurable_snd.comp measurable_fst).prodMk measurable_snd)) hT)
            exact (measurable_fst (hA' i)).inter (hf_q (hB i))
          have hS_ind : ∀ i xr, (S i).indicator (1 : (𝒳 × ℛ) × (Fin t → Fin n → 𝒵) → ℝ≥0∞) (xr i, Z t ht_le xr) =
              (A' i).indicator 1 (xr i) * (B i).indicator 1 (prot.f ⟨t, ht⟩ i (xr i).1 (xr i).2 (Z t ht_le xr)) := by
            intro i xr
            by_cases h1 : xr i ∈ A' i <;>
            by_cases h2 : prot.f ⟨t, ht⟩ i (xr i).1 (xr i).2 (Z t ht_le xr) ∈ B i <;>
            simp [S, h1, h2]
          have hL : μ1 (U ×ˢ Set.univ.pi B) =
              ∫⁻ xr in Z t ht_le ⁻¹' U, (∏ i : Fin n, (S i).indicator 1 (xr i, Z t ht_le xr)) ∂Prob₀ := by
            rw [Measure.map_apply hstepMap_m (hU.prod (MeasurableSet.univ_pi hB)),
                withDensity_apply _ (hstepMap_m (hU.prod (MeasurableSet.univ_pi hB))),
                ← lintegral_indicator (hstepMap_m (hU.prod (MeasurableSet.univ_pi hB))),
                ← lintegral_indicator ((hZ_m t ht_le) hU)]
            refine lintegral_congr fun xr => ?_
            by_cases h1 : Z t ht_le xr ∈ U
            · by_cases h2 : ∀ i, prot.f ⟨t, ht⟩ i (xr i).1 (xr i).2 (Z t ht_le xr) ∈ B i
              · simp only [Set.mem_preimage, stepMap, Set.mem_prod, Set.mem_univ_pi, h1, h2, and_self,
                    Set.indicator_of_mem, implies_true]
                refine Finset.prod_congr rfl fun i _ => ?_
                rw [hS_ind i xr, Set.indicator_of_mem (h2 i), Pi.one_apply, mul_one]
              · simp only [Set.mem_preimage, stepMap, h1, Set.indicator_of_mem]
                push Not at h2
                obtain ⟨i₀, hi₀⟩ := h2
                have hnotS : (xr i₀, Z t ht_le xr) ∉ S i₀ := fun h => hi₀ h.2
                have hnotP : xr ∉ (fun xr : Fin n → 𝒳 × ℛ =>
                    (Z t ht_le xr, fun i => prot.f ⟨t, ht⟩ i (xr i).1 (xr i).2 (Z t ht_le xr))) ⁻¹'
                    (U ×ˢ Set.univ.pi B) := fun h => hi₀ (h.2 i₀ (Set.mem_univ i₀))
                rw [Set.indicator_of_notMem hnotP]
                symm
                exact Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hnotS _)
            · simp [stepMap, h1]
          have hR : μ2 (U ×ˢ Set.univ.pi B) =
              ∫⁻ z in U, (∏ i : Fin n, ∫⁻ z' in B i, ψ i (z, z') ∂(prot.p0StepKernel P₀ hP₀_nn hP₀_sum t ht i z))
                ∂(prot.prefixLaw t ht_le P₀) := by
            have hprod_m : Measurable (fun p : (Fin t → Fin n → 𝒵) × (Fin n → 𝒵) =>
                ∏ i : Fin n, ψ i (p.1, p.2 i)) :=
              Finset.measurable_prod _ fun i _ =>
                (hψ_m i).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
            rw [withDensity_apply _ (hU.prod (MeasurableSet.univ_pi hB)),
                Measure.setLIntegral_compProd hprod_m hU (MeasurableSet.univ_pi hB)]
            refine setLIntegral_congr_fun hU fun z _ => ?_
            simp only [piKernel_apply]
            rw [← lintegral_indicator (MeasurableSet.univ_pi hB)]
            have hind : (Set.univ.pi B).indicator (fun z_next : Fin n → 𝒵 => ∏ i : Fin n, ψ i (z, z_next i)) =
                fun z_next => ∏ i : Fin n, (B i).indicator (fun z' => ψ i (z, z')) (z_next i) := by
              funext z_next
              by_cases hz : ∀ i, z_next i ∈ B i
              · simp only [Set.mem_univ_pi, hz, implies_true, Set.indicator_of_mem]
              · simp only [Set.mem_univ_pi, hz, not_false_eq_true, Set.indicator_of_notMem]
                push Not at hz
                obtain ⟨i₀, hi₀⟩ := hz
                exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)).symm
            rw [hind, lintegral_pi_prod_fin (fun i => prot.p0StepKernel P₀ hP₀_nn hP₀_sum t ht i z)
                  (f := fun i z' => (B i).indicator (fun w => ψ i (z, w)) z')
                  fun i => ((hψ_m i).comp measurable_prodMk_left).indicator (hB i)]
            exact Finset.prod_congr rfl fun i _ => lintegral_indicator (hB i) _
          rw [hL, hR, hMC_full S hS_m U hU]
          refine setLIntegral_congr_fun_ae hU ?_
          have hall : ∀ᵐ z ∂(prot.prefixLaw t ht_le P₀), ∀ i : Fin n,
              ce t ht_le (fun xr => (S i).indicator 1 (xr i, Z t ht_le xr)) z =
                ∫⁻ z' in B i, ψ i (z, z') ∂(prot.p0StepKernel P₀ hP₀_nn hP₀_sum t ht i z) := by
            refine ae_all_iff.mpr fun i => ?_
            have heq_fn : (fun xr => (S i).indicator (1 : (𝒳 × ℛ) × (Fin t → Fin n → 𝒵) → ℝ≥0∞) (xr i, Z t ht_le xr)) =
                fun xr => (A' i).indicator 1 (xr i) *
                  (B i).indicator 1 (prot.f ⟨t, ht⟩ i (xr i).1 (xr i).2 (Z t ht_le xr)) := by
              funext xr; exact hS_ind i xr
            rw [heq_fn]
            exact hce_ψ i (B i) (hB i)
          exact hall.mono fun z hz _ => Finset.prod_congr rfl fun i _ => hz i
        -- Extend μ1 = μ2 from rectangles `U ×ˢ Set.univ.pi B` to ALL measurable sets!
        have hμ1_eq_μ2 : μ1 = μ2 := by
          refine Measure.ext_prod fun {U V} hU hV => ?_
          -- For fixed U, both `V ↦ μ1 (U ×ˢ V)` and `V ↦ μ2 (U ×ˢ V)` are finite measures agreeing on `Set.univ.pi B`!
          let ν1 : Measure (Fin n → 𝒵) := (μ1.restrict (U ×ˢ Set.univ)).snd
          let ν2 : Measure (Fin n → 𝒵) := (μ2.restrict (U ×ˢ Set.univ)).snd
          have h1_ev : ∀ W, MeasurableSet W → μ1 (U ×ˢ W) = ν1 W := fun W hW => by
            rw [Measure.snd_apply hW, Measure.restrict_apply (measurable_snd hW)]
            congr 1; ext ⟨z, w⟩; simp [and_comm]
          have h2_ev : ∀ W, MeasurableSet W → μ2 (U ×ˢ W) = ν2 W := fun W hW => by
            rw [Measure.snd_apply hW, Measure.restrict_apply (measurable_snd hW)]
            congr 1; ext ⟨z, w⟩; simp [and_comm]
          rw [h1_ev V hV, h2_ev V hV]
          suffices ν1 = ν2 by rw [this]
          have hpi_gen : (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)) =
              MeasurableSpace.generateFrom {u | ∃ B : Fin n → Set 𝒵, (∀ i, MeasurableSet (B i)) ∧ u = Set.univ.pi B} := by
            rw [← generateFrom_pi]; congr 1; ext t; simp [eq_comm]
          have hisPi : IsPiSystem {u : Set (Fin n → 𝒵) |
              ∃ B : Fin n → Set 𝒵, (∀ i, MeasurableSet (B i)) ∧ u = Set.univ.pi B} := by
            rintro _ ⟨B₁, hB₁, rfl⟩ _ ⟨B₂, hB₂, rfl⟩ _
            refine ⟨fun i => B₁ i ∩ B₂ i, fun i => (hB₁ i).inter (hB₂ i), ?_⟩
            ext w; simp [forall_and]
          have huniv : ν1 Set.univ = ν2 Set.univ := by
            have hpu : Set.univ.pi (fun _ : Fin n => (Set.univ : Set 𝒵)) = Set.univ := by ext _; simp
            rw [← h1_ev Set.univ MeasurableSet.univ, ← h2_ev Set.univ MeasurableSet.univ, ← hpu]
            exact hrect_eq U hU (fun _ => Set.univ) (fun _ => MeasurableSet.univ)
          have hν1_fin : ν1 Set.univ ≠ ⊤ := by
            rw [← h1_ev Set.univ MeasurableSet.univ]; exact measure_ne_top μ1 _
          ext W hW
          refine MeasurableSpace.induction_on_inter hpi_gen hisPi ?_ ?_ ?_ ?_ W hW
          · simp
          · rintro _ ⟨B, hB, rfl⟩
            rw [← h1_ev _ (MeasurableSet.univ_pi hB), ← h2_ev _ (MeasurableSet.univ_pi hB)]
            exact hrect_eq U hU B hB
          · intro W' hW' ihW
            rw [measure_compl hW' (ne_top_of_le_ne_top hν1_fin (measure_mono (Set.subset_univ W'))),
                measure_compl hW' (ne_top_of_le_ne_top (huniv ▸ hν1_fin) (measure_mono (Set.subset_univ W'))),
                huniv, ihW]
          · intro f hdisj_f hf_m ihf
            rw [measure_iUnion hdisj_f hf_m, measure_iUnion hdisj_f hf_m]
            exact tsum_congr ihf
        -- Evaluate μ1 = μ2 at measurableEquivFinSnoc ⁻¹' F!
        have hF_eq := congrArg (fun μ => μ (measurableEquivFinSnoc ⁻¹' F)) hμ1_eq_μ2
        have hL_F : μ1 (measurableEquivFinSnoc ⁻¹' F) =
            ∫⁻ xr in Z (t + 1) ht ⁻¹' F, (∏ i : Fin n, (A' i).indicator 1 (xr i)) ∂Prob₀ := by
          rw [Measure.map_apply hstepMap_m (measurableEquivFinSnoc.measurable hF),
              withDensity_apply _ (hstepMap_m (measurableEquivFinSnoc.measurable hF))]
          rfl
        have hR_F : μ2 (measurableEquivFinSnoc ⁻¹' F) =
            ∫⁻ p in measurableEquivFinSnoc ⁻¹' F, (∏ i : Fin n, ψ i (p.1, p.2 i)) ∂μStep :=
          withDensity_apply _ (measurableEquivFinSnoc.measurable hF)
        rw [← hL_F, ← hR_F]
        exact hF_eq
      -- Consequence 1 (A' = univ): prefixLaw (t + 1) = (prefixLaw t ⊗ₘ piKernel p0StepKernel).map snoc
      have hPi_snoc : prot.prefixLaw (t + 1) ht P₀ =
          ((prot.prefixLaw t ht_le P₀) ⊗ₘ
            @piKernel _ n (fun _ => 𝒵) _ _
              (fun i => prot.p0StepKernel P₀ hP₀_nn hP₀_sum t ht i)
              (fun i => prot.instIsMarkovKernelP0StepKernel P₀ hP₀_nn hP₀_sum t ht i)).map
            measurableEquivFinSnoc := by
        ext F hF
        rw [← hZ_map (t + 1) ht, Measure.map_apply (hZ_m (t + 1) ht) hF,
            Measure.map_apply measurableEquivFinSnoc.measurable hF]
        have h1 := hstep_factor (fun _ => Set.univ) (fun _ => MeasurableSet.univ) F hF
        have hLHS_eq : ∫⁻ xr in Z (t + 1) ht ⁻¹' F, (∏ _i : Fin n, (Set.univ : Set (𝒳 × ℛ)).indicator 1 (xr _i)) ∂Prob₀ =
            Prob₀ (Z (t + 1) ht ⁻¹' F) := by simp
        rw [hLHS_eq] at h1
        rw [h1]
        have hψ1 : ∀ i : Fin n,
            ((Prob₀.withDensity (fun xr => (Set.univ : Set (𝒳 × ℛ)).indicator 1 (xr i))).map
              (fun xr => (Z t ht_le xr, prot.f ⟨t, ht⟩ i (xr i).1 (xr i).2 (Z t ht_le xr)))).rnDeriv
              (prot.jointStepMeasure P₀ t ht i) =ᵐ[prot.jointStepMeasure P₀ t ht i] 1 := by
          intro i
          have hwd1 : Prob₀.withDensity (fun _ : Fin n → 𝒳 × ℛ => (1 : ℝ≥0∞)) = Prob₀ := by
            ext S _; simp
          have hmap1 : (Prob₀.withDensity (fun xr : Fin n → 𝒳 × ℛ => (Set.univ : Set (𝒳 × ℛ)).indicator 1 (xr i))).map
              (fun xr => (Z t ht_le xr, prot.f ⟨t, ht⟩ i (xr i).1 (xr i).2 (Z t ht_le xr))) =
              prot.jointStepMeasure P₀ t ht i := by
            simp only [Set.indicator_univ, Pi.one_apply, hwd1, hZ_step_map t ht i]
          rw [hmap1]
          have : IsProbabilityMeasure (prot.jointStepMeasure P₀ t ht i) :=
            prot.isProbabilityMeasure_jointStepMeasure hP₀_nn hP₀_sum t ht i
          exact Measure.rnDeriv_self _
        -- Pushforward of μStep by (p.1, p.2 i) equals jointStepMeasure!
        let μStep := (prot.prefixLaw t ht_le P₀) ⊗ₘ
            @piKernel _ n (fun _ => 𝒵) _ _
              (fun i => prot.p0StepKernel P₀ hP₀_nn hP₀_sum t ht i)
              (fun i => prot.instIsMarkovKernelP0StepKernel P₀ hP₀_nn hP₀_sum t ht i)
        have hproj_i : ∀ i : Fin n,
            μStep.map (fun p => (p.1, p.2 i)) = prot.jointStepMeasure P₀ t ht i := by
          intro i
          rw [← prot.compProd_prefixLaw_p0StepKernel P₀ hP₀_nn hP₀_sum t ht i]
          ext S hS
          have hm_i : Measurable (fun p : (Fin t → Fin n → 𝒵) × (Fin n → 𝒵) => (p.1, p.2 i)) :=
            measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
          rw [Measure.map_apply hm_i hS,
              Measure.compProd_apply (hm_i hS),
              Measure.compProd_apply hS]
          refine lintegral_congr fun z => ?_
          simp only [piKernel_apply]
          have hpre : Prod.mk z ⁻¹' ((fun p : (Fin t → Fin n → 𝒵) × (Fin n → 𝒵) => (p.1, p.2 i)) ⁻¹' S) =
              (fun w : Fin n → 𝒵 => w i) ⁻¹' (Prod.mk z ⁻¹' S) := rfl
          rw [hpre, ← Measure.map_apply (measurable_pi_apply i) (measurable_prodMk_left hS),
              Measure.pi_map_eval]
          simp
        have hae1 : ∀ᵐ p ∂μStep,
            (∏ i : Fin n,
              ((Prob₀.withDensity (fun xr => (Set.univ : Set (𝒳 × ℛ)).indicator 1 (xr i))).map
                (fun xr => (Z t ht_le xr, prot.f ⟨t, ht⟩ i (xr i).1 (xr i).2 (Z t ht_le xr)))).rnDeriv
                (prot.jointStepMeasure P₀ t ht i) (p.1, p.2 i)) = 1 := by
          have hall : ∀ i : Fin n, ∀ᵐ p ∂μStep,
              ((Prob₀.withDensity (fun xr => (Set.univ : Set (𝒳 × ℛ)).indicator 1 (xr i))).map
                (fun xr => (Z t ht_le xr, prot.f ⟨t, ht⟩ i (xr i).1 (xr i).2 (Z t ht_le xr)))).rnDeriv
                (prot.jointStepMeasure P₀ t ht i) (p.1, p.2 i) = 1 := by
            intro i
            have hm_i : Measurable (fun p : (Fin t → Fin n → 𝒵) × (Fin n → 𝒵) => (p.1, p.2 i)) :=
              measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
            have hψ1' : ∀ᵐ q ∂(μStep.map (fun p => (p.1, p.2 i))),
                ((Prob₀.withDensity (fun xr => (Set.univ : Set (𝒳 × ℛ)).indicator 1 (xr i))).map
                  (fun xr => (Z t ht_le xr, prot.f ⟨t, ht⟩ i (xr i).1 (xr i).2 (Z t ht_le xr)))).rnDeriv
                  (prot.jointStepMeasure P₀ t ht i) q = 1 := by
              rw [hproj_i i]; exact hψ1 i
            exact ae_of_ae_map hm_i.aemeasurable hψ1'
          exact (ae_all_iff.mpr hall).mono fun p hp => Finset.prod_eq_one fun i _ => hp i
        rw [setLIntegral_congr_fun_ae (measurableEquivFinSnoc.measurable hF) (hae1.mono fun p hp _ => hp)]
        simp [μStep]
      -- Consequence 2: single-message sufficiency for each i, then complete IH(t + 1)!
      refine ⟨?_, fun m hm _ => ?_⟩
      · intro A hA E hE
        let μStep := (prot.prefixLaw t ht_le P₀) ⊗ₘ
            @piKernel _ n (fun _ => 𝒵) _ _
              (fun i => prot.p0StepKernel P₀ hP₀_nn hP₀_sum t ht i)
              (fun i => prot.instIsMarkovKernelP0StepKernel P₀ hP₀_nn hP₀_sum t ht i)
        let ψ : Fin n → (Fin t → Fin n → 𝒵) × 𝒵 → ℝ≥0∞ := fun i =>
          ((Prob₀.withDensity (fun xr => (A i).indicator 1 (xr i))).map
            (fun xr => (Z t ht_le xr, prot.f ⟨t, ht⟩ i (xr i).1 (xr i).2 (Z t ht_le xr)))).rnDeriv
            (prot.jointStepMeasure P₀ t ht i)
        have hψ_m : ∀ i, Measurable (ψ i) := fun i => Measure.measurable_rnDeriv _ _
        have hce_eq_ψ : ∀ i : Fin n,
            ce (t + 1) ht (fun xr => (A i).indicator 1 (xr i)) =ᵐ[prot.prefixLaw (t + 1) ht P₀]
              fun z' => ψ i (Fin.init z', z' (Fin.last t) i) := by
          intro i
          let A_one : Fin n → Set (𝒳 × ℛ) := fun j => if j = i then A i else Set.univ
          have hA_one_m : ∀ j, MeasurableSet (A_one j) := fun j => by
            dsimp only [A_one]; split_ifs; exact hA i; exact MeasurableSet.univ
          have hproj_j : ∀ j : Fin n,
              μStep.map (fun p => (p.1, p.2 j)) = prot.jointStepMeasure P₀ t ht j := by
            intro j
            rw [← prot.compProd_prefixLaw_p0StepKernel P₀ hP₀_nn hP₀_sum t ht j]
            ext S hS
            have hm_j : Measurable (fun p : (Fin t → Fin n → 𝒵) × (Fin n → 𝒵) => (p.1, p.2 j)) :=
              measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)
            rw [Measure.map_apply hm_j hS,
                Measure.compProd_apply (hm_j hS),
                Measure.compProd_apply hS]
            refine lintegral_congr fun z => ?_
            simp only [piKernel_apply]
            have hpre : Prod.mk z ⁻¹' ((fun p : (Fin t → Fin n → 𝒵) × (Fin n → 𝒵) => (p.1, p.2 j)) ⁻¹' S) =
                (fun w : Fin n → 𝒵 => w j) ⁻¹' (Prod.mk z ⁻¹' S) := rfl
            rw [hpre, ← Measure.map_apply (measurable_pi_apply j) (measurable_prodMk_left hS),
                Measure.pi_map_eval]
            simp
          have hψ_z_m : Measurable (fun z' : Fin (t + 1) → Fin n → 𝒵 =>
              ψ i (Fin.init z', z' (Fin.last t) i)) :=
            (hψ_m i).comp ((measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)).comp
              measurableEquivFinSnoc.symm.measurable)
          refine hce_ae_eq (t + 1) ht _ ((measurable_const.indicator (hA i)).comp (measurable_pi_apply i))
            (fun xr => by by_cases h : xr i ∈ A i <;> simp [h]) _ hψ_z_m fun F hF => ?_
          have h1 := hstep_factor A_one hA_one_m F hF
          have hLHS_one : (fun xr : Fin n → 𝒳 × ℛ => ∏ j : Fin n, (A_one j).indicator (1 : 𝒳 × ℛ → ℝ≥0∞) (xr j)) =
              fun xr => (A i).indicator 1 (xr i) := by
            funext xr
            rw [Finset.prod_eq_single i]
            · simp [A_one]
            · intro j _ hji; simp [A_one, hji]
            · intro h; exact absurd (Finset.mem_univ i) h
          rw [hLHS_one] at h1
          change ∫⁻ xr in Z (t + 1) ht ⁻¹' F, (A i).indicator (1 : 𝒳 × ℛ → ℝ≥0∞) (xr i) ∂Prob₀ = _
          rw [h1, hPi_snoc, setLIntegral_map hF hψ_z_m measurableEquivFinSnoc.measurable]
          have hae_rest : ∀ᵐ p ∂μStep,
              (∏ j : Fin n,
                ((Prob₀.withDensity (fun xr => (A_one j).indicator 1 (xr j))).map
                  (fun xr => (Z t ht_le xr, prot.f ⟨t, ht⟩ j (xr j).1 (xr j).2 (Z t ht_le xr)))).rnDeriv
                  (prot.jointStepMeasure P₀ t ht j) (p.1, p.2 j)) =
                ψ i (p.1, p.2 i) := by
            have hrest : ∀ j : Fin n, j ≠ i → ∀ᵐ p ∂μStep,
                ((Prob₀.withDensity (fun xr => (A_one j).indicator 1 (xr j))).map
                  (fun xr => (Z t ht_le xr, prot.f ⟨t, ht⟩ j (xr j).1 (xr j).2 (Z t ht_le xr)))).rnDeriv
                  (prot.jointStepMeasure P₀ t ht j) (p.1, p.2 j) = 1 := by
              intro j hji
              have hmap1 : (Prob₀.withDensity (fun xr : Fin n → 𝒳 × ℛ => (A_one j).indicator 1 (xr j))).map
                  (fun xr => (Z t ht_le xr, prot.f ⟨t, ht⟩ j (xr j).1 (xr j).2 (Z t ht_le xr))) =
                  prot.jointStepMeasure P₀ t ht j := by
                have hwd1 : Prob₀.withDensity (fun _ : Fin n → 𝒳 × ℛ => (1 : ℝ≥0∞)) = Prob₀ := by
                  ext S _; simp
                simp only [A_one, hji, ↓reduceIte, Set.indicator_univ, Pi.one_apply, hwd1, hZ_step_map t ht j]
              rw [hmap1]
              have : IsProbabilityMeasure (prot.jointStepMeasure P₀ t ht j) :=
                prot.isProbabilityMeasure_jointStepMeasure hP₀_nn hP₀_sum t ht j
              have hm_j : Measurable (fun p : (Fin t → Fin n → 𝒵) × (Fin n → 𝒵) => (p.1, p.2 j)) :=
                measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)
              have hself' : ∀ᵐ q ∂(μStep.map (fun p => (p.1, p.2 j))),
                  (prot.jointStepMeasure P₀ t ht j).rnDeriv (prot.jointStepMeasure P₀ t ht j) q = 1 := by
                rw [hproj_j j]; exact Measure.rnDeriv_self _
              exact ae_of_ae_map hm_j.aemeasurable hself'
            have hall : ∀ᵐ p ∂μStep, ∀ j : Fin n, j ≠ i →
                ((Prob₀.withDensity (fun xr => (A_one j).indicator 1 (xr j))).map
                  (fun xr => (Z t ht_le xr, prot.f ⟨t, ht⟩ j (xr j).1 (xr j).2 (Z t ht_le xr)))).rnDeriv
                  (prot.jointStepMeasure P₀ t ht j) (p.1, p.2 j) = 1 :=
              ae_all_iff.mpr fun j => by
                by_cases hji : j = i
                · exact ae_of_all _ fun _ h => absurd hji h
                · exact (hrest j hji).mono fun p hp _ => hp
            exact hall.mono fun p hp => by
              rw [Finset.prod_eq_single i]
              · simp [A_one, ψ]
              · intro j _ hji; exact hp j hji
              · intro h; exact absurd (Finset.mem_univ i) h
          refine setLIntegral_congr_fun_ae (measurableEquivFinSnoc.measurable hF)
            (hae_rest.mono fun p hp _ => ?_)
          rw [hp]
          have hinv : (Fin.init (measurableEquivFinSnoc p), measurableEquivFinSnoc p (Fin.last t) i) =
              (p.1, p.2 i) := by
            have h := measurableEquivFinSnoc.left_inv p
            have h1 : Fin.init (measurableEquivFinSnoc p) = p.1 := congrArg Prod.fst h
            have h2 : measurableEquivFinSnoc p (Fin.last t) = p.2 := congrArg Prod.snd h
            rw [h1, h2]
          rw [hinv]
        -- Combine hstep_factor with hce_eq_ψ to conclude IH(t + 1)!
        rw [hstep_factor A hA E hE, hPi_snoc,
            setLIntegral_map hE (Finset.measurable_prod _ fun i _ => hce_m (t + 1) ht _)
              measurableEquivFinSnoc.measurable]
        have hae_all : ∀ᵐ p ∂μStep, ∀ i : Fin n,
            ce (t + 1) ht (fun xr => (A i).indicator 1 (xr i)) (measurableEquivFinSnoc p) =
              ψ i (p.1, p.2 i) := by
          refine ae_all_iff.mpr fun i => ?_
          have hce_i' : ce (t + 1) ht (fun xr => (A i).indicator 1 (xr i)) =ᵐ[μStep.map measurableEquivFinSnoc]
              fun z' => ψ i (Fin.init z', z' (Fin.last t) i) := by
            rw [← hPi_snoc]; exact hce_eq_ψ i
          have h1 := ae_of_ae_map measurableEquivFinSnoc.measurable.aemeasurable hce_i'
          exact h1.mono fun p hp => by
            have hinv := measurableEquivFinSnoc.left_inv p
            have h1' : Fin.init (measurableEquivFinSnoc p) = p.1 := congrArg Prod.fst hinv
            have h2' : measurableEquivFinSnoc p (Fin.last t) = p.2 := congrArg Prod.snd hinv
            dsimp only at hp
            rw [hp, h1', h2']
        exact setLIntegral_congr_fun_ae (measurableEquivFinSnoc.measurable hE)
          (hae_all.mono fun p hp _ => Finset.prod_congr rfl fun i _ => (hp i).symm)
      · have hmt : m = t := Nat.succ.inj hm
        subst hmt
        exact hstep_factor
  have hCI := fun t ht => (hCI_both t ht).1
  have hstep_factor_all := fun (t : ℕ) (ht : t < k) => (hCI_both (t + 1) ht).2 t rfl ht
  -- Now derive Steps 1(a), 1(b), 1(c) directly from hCI!
  -- Bridge for prefixXMeasure and jointStepXMeasure
  have hprefX_eq : ∀ (t : ℕ) (ht : t ≤ k) (i : Fin n) (xi : 𝒳),
      (Prob₀.withDensity (fun xr => ({y : 𝒳 × ℛ | y.1 = xi}).indicator 1 (xr i))).map (Z t ht) =
        prot.prefixXMeasure P₀ t ht i xi := by
    intro t ht i xi
    ext E hE
    have hX_xi : MeasurableSet {y : 𝒳 × ℛ | y.1 = xi} :=
      measurable_fst (MeasurableSet.of_discrete (s := {xi}))
    have hg_m : Measurable (fun xr : Fin n → 𝒳 × ℛ =>
        (Z t ht ⁻¹' E).indicator (fun xr => ({y : 𝒳 × ℛ | y.1 = xi}).indicator (1 : 𝒳 × ℛ → ℝ≥0∞) (xr i)) xr) :=
      ((measurable_const.indicator hX_xi).comp (measurable_pi_apply i)).indicator ((hZ_m t ht) hE)
    rw [Measure.map_apply (hZ_m t ht) hE, withDensity_apply _ ((hZ_m t ht) hE),
        ← lintegral_indicator ((hZ_m t ht) hE),
        hProb₀_lintegral _ hg_m,
        prefixXMeasure, channelMix_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hxi : x i = xi
    · simp only [hxi, ↓reduceIte]
      congr 1
      have hind : (fun r : Fin n → ℛ =>
          (Z t ht ⁻¹' E).indicator (fun xr => ({y : 𝒳 × ℛ | y.1 = xi}).indicator (1 : 𝒳 × ℛ → ℝ≥0∞) (xr i))
            (fun j => (x j, r j))) =
          (prot.execPrefix t ht x ⁻¹' E).indicator 1 := by
        funext r; by_cases hr : prot.execPrefix t ht x r ∈ E <;> simp [Z, hr, hxi]
      rw [hind, lintegral_indicator_one ((prot.execPrefix_measurable t ht x) hE),
          prefixMeasure, Measure.map_apply (prot.execPrefix_measurable t ht x) hE]
    · simp only [hxi, ↓reduceIte, ENNReal.ofReal_zero, zero_mul]
      have h0 : ∀ r : Fin n → ℛ,
          (Z t ht ⁻¹' E).indicator (fun xr => ({y : 𝒳 × ℛ | y.1 = xi}).indicator (1 : 𝒳 × ℛ → ℝ≥0∞) (xr i))
            (fun j => (x j, r j)) = 0 := fun r => by
        by_cases hr : prot.execPrefix t ht x r ∈ E <;> simp [Z, hr, hxi]
      rw [lintegral_congr h0, lintegral_zero, mul_zero]
  have hstepX_eq : ∀ (t : ℕ) (ht : t < k) (i : Fin n) (xi : 𝒳),
      (Prob₀.withDensity (fun xr => ({y : 𝒳 × ℛ | y.1 = xi}).indicator 1 (xr i))).map
        (fun xr => (Z t (le_of_lt ht) xr, prot.f ⟨t, ht⟩ i (xr i).1 (xr i).2 (Z t (le_of_lt ht) xr))) =
        prot.jointStepXMeasure P₀ t ht i xi := by
    intro t ht i xi
    ext E hE
    have hX_xi : MeasurableSet {y : 𝒳 × ℛ | y.1 = xi} :=
      measurable_fst (MeasurableSet.of_discrete (s := {xi}))
    have hg_m : Measurable (fun xr : Fin n → 𝒳 × ℛ =>
        ((fun xr : Fin n → 𝒳 × ℛ => (Z t (le_of_lt ht) xr,
          prot.f ⟨t, ht⟩ i (xr i).1 (xr i).2 (Z t (le_of_lt ht) xr))) ⁻¹' E).indicator
          (fun xr => ({y : 𝒳 × ℛ | y.1 = xi}).indicator (1 : 𝒳 × ℛ → ℝ≥0∞) (xr i)) xr) :=
      ((measurable_const.indicator hX_xi).comp (measurable_pi_apply i)).indicator
        ((hZ_step_m t ht i) hE)
    rw [Measure.map_apply (hZ_step_m t ht i) hE, withDensity_apply _ ((hZ_step_m t ht i) hE),
        ← lintegral_indicator ((hZ_step_m t ht i) hE),
        hProb₀_lintegral _ hg_m,
        jointStepXMeasure, channelMix_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hxi : x i = xi
    · simp only [hxi, ↓reduceIte]
      congr 1
      have hmx : Measurable (fun r : Fin n → ℛ =>
          (prot.execPrefix t (le_of_lt ht) x r,
           prot.f ⟨t, ht⟩ i xi (r i) (prot.execPrefix t (le_of_lt ht) x r))) :=
        (prot.execPrefix_measurable t (le_of_lt ht) x).prodMk
          ((prot.hf_meas ⟨t, ht⟩ i xi).comp
            ((measurable_pi_apply i).prodMk (prot.execPrefix_measurable t (le_of_lt ht) x)))
      have hind : (fun r : Fin n → ℛ =>
          (((fun xr : Fin n → 𝒳 × ℛ => (Z t (le_of_lt ht) xr,
            prot.f ⟨t, ht⟩ i (xr i).1 (xr i).2 (Z t (le_of_lt ht) xr))) ⁻¹' E).indicator
            (fun xr => ({y : 𝒳 × ℛ | y.1 = xi}).indicator (1 : 𝒳 × ℛ → ℝ≥0∞) (xr i))
            (fun j => (x j, r j)))) =
          ((fun r => (prot.execPrefix t (le_of_lt ht) x r,
            prot.f ⟨t, ht⟩ i xi (r i) (prot.execPrefix t (le_of_lt ht) x r))) ⁻¹' E).indicator 1 := by
        funext r
        have hmem_iff : (fun j => (x j, r j)) ∈ (fun xr : Fin n → 𝒳 × ℛ =>
            (Z t (le_of_lt ht) xr, prot.f ⟨t, ht⟩ i (xr i).1 (xr i).2 (Z t (le_of_lt ht) xr))) ⁻¹' E ↔
            r ∈ (fun r : Fin n → ℛ => (prot.execPrefix t (le_of_lt ht) x r,
            prot.f ⟨t, ht⟩ i xi (r i) (prot.execPrefix t (le_of_lt ht) x r))) ⁻¹' E := by
          simp only [Set.mem_preimage, Z, hxi]
        by_cases hr : r ∈ (fun r : Fin n → ℛ => (prot.execPrefix t (le_of_lt ht) x r,
            prot.f ⟨t, ht⟩ i xi (r i) (prot.execPrefix t (le_of_lt ht) x r))) ⁻¹' E
        · rw [Set.indicator_of_mem (hmem_iff.mpr hr), Set.indicator_of_mem hr,
              Set.indicator_of_mem (by simp [hxi])]
          rfl
        · rw [Set.indicator_of_notMem (fun h => hr (hmem_iff.mp h)), Set.indicator_of_notMem hr]
      rw [hind, lintegral_indicator_one (hmx hE), Measure.map_apply hmx hE]
    · simp only [hxi, ↓reduceIte, ENNReal.ofReal_zero, zero_mul]
      have h0 : ∀ r : Fin n → ℛ,
          (((fun xr : Fin n → 𝒳 × ℛ => (Z t (le_of_lt ht) xr,
            prot.f ⟨t, ht⟩ i (xr i).1 (xr i).2 (Z t (le_of_lt ht) xr))) ⁻¹' E).indicator
            (fun xr => ({y : 𝒳 × ℛ | y.1 = xi}).indicator (1 : 𝒳 × ℛ → ℝ≥0∞) (xr i))
            (fun j => (x j, r j))) = 0 := fun r => by
        by_cases hr : (prot.execPrefix t (le_of_lt ht) x r,
            prot.f ⟨t, ht⟩ i (x i) (r i) (prot.execPrefix t (le_of_lt ht) x r)) ∈ E <;>
          simp [Z, hr, hxi]
      rw [lintegral_congr h0, lintegral_zero, mul_zero]
  -- Step 1(a): Privacy bounds for prefixXMeasure & jointStepXMeasure
  have hDP_pref : ∀ (t : ℕ) (ht : t ≤ k), PureDP (prot.prefixMeasure t ht) HammingAdj ε := by
    intro t ht
    have hmap := hDP.postprocess_map (f := transcriptPrefix t ht) (measurable_transcriptPrefix ht)
    have heq : (fun x => (prot.transcriptMeasure x).map (transcriptPrefix t ht)) = prot.prefixMeasure t ht := by
      funext x; exact (prot.prefixMeasure_eq_map t ht x).symm
    rwa [heq] at hmap
  have hprefX_dp : ∀ (t : ℕ) (ht : t ≤ k) (i : Fin n) (xi : 𝒳) (E : Set (Fin t → Fin n → 𝒵)),
      MeasurableSet E →
      ENNReal.ofReal (Real.exp (-ε) * P₀ xi) * prot.prefixLaw t ht P₀ E ≤ prot.prefixXMeasure P₀ t ht i xi E ∧
      prot.prefixXMeasure P₀ t ht i xi E ≤ ENNReal.ofReal (Real.exp ε * P₀ xi) * prot.prefixLaw t ht P₀ E := by
    intro t ht i xi E hE
    -- Pairwise bound for prefixXMeasure divided by P₀: for all u v, P₀ v * prefX u E ≤ exp ε * P₀ u * prefX v E
    have hpair : ∀ u v : 𝒳,
        ENNReal.ofReal (P₀ v) * prot.prefixXMeasure P₀ t ht i u E ≤
          ENNReal.ofReal (Real.exp ε) * (ENNReal.ofReal (P₀ u) * prot.prefixXMeasure P₀ t ht i v E) := by
      intro u v
      -- Reindex by Function.update x i u ↔ Function.update x i v via equiv on Fin n → 𝒳
      have hrew : ∀ w : 𝒳,
          prot.prefixXMeasure P₀ t ht i w E =
            ENNReal.ofReal (P₀ w) * ∑ x : Fin n → 𝒳,
              ENNReal.ofReal (∏ j : Fin n, P₀ (x j)) *
                prot.prefixMeasure t ht (Function.update x i w) E := by
        intro w
        rw [prefixXMeasure, channelMix_apply, Finset.mul_sum]
        have hsum_eq : ∑ x : Fin n → 𝒳,
              ENNReal.ofReal (P₀ w) * (ENNReal.ofReal (∏ j : Fin n, P₀ (x j)) *
                prot.prefixMeasure t ht (Function.update x i w) E) =
            ∑ x : Fin n → 𝒳,
              ENNReal.ofReal (P₀ (x i)) *
                (ENNReal.ofReal (P₀ w * ∏ j ∈ Finset.univ.erase i, P₀ (x j)) *
                  prot.prefixMeasure t ht (Function.update x i w) E) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.mul_prod_erase Finset.univ (fun j => P₀ (x j)) (Finset.mem_univ i),
              ENNReal.ofReal_mul (hP₀_nn (x i)),
              ENNReal.ofReal_mul (hP₀_nn w)]
          ring
        rw [hsum_eq]
        -- Group by `y = Function.update x i w` (each `y` with `y i = w` appears with weight `∑ a, P₀ a = 1`)
        symm
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : Fin n → 𝒳 => Function.update x i w)
              (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hy : y i = w
        · simp only [hy, ↓reduceIte]
          have hfib_sum : ∑ x ∈ Finset.univ.filter (fun x : Fin n → 𝒳 => Function.update x i w = y),
              ENNReal.ofReal (P₀ (x i)) *
                (ENNReal.ofReal (P₀ w * ∏ j ∈ Finset.univ.erase i, P₀ (x j)) *
                  prot.prefixMeasure t ht (Function.update x i w) E) =
              (∑ a : 𝒳, ENNReal.ofReal (P₀ a)) *
                (ENNReal.ofReal (∏ j : Fin n, P₀ (y j)) * prot.prefixMeasure t ht y E) := by
            rw [Finset.sum_mul]
            refine Finset.sum_bij (fun x _ => x i) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
            · intro x₁ hx₁ x₂ hx₂ heq
              have h1 := (Finset.mem_filter.mp hx₁).2
              have h2 := (Finset.mem_filter.mp hx₂).2
              funext j
              by_cases hj : j = i
              · subst hj; exact heq
              · have := congrFun (h1.trans h2.symm) j
                simpa [Function.update, hj] using this
            · intro a _
              refine ⟨Function.update y i a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
              funext j
              by_cases hj : j = i
              · subst hj; simp [hy]
              · simp [hj]
            · intro x hx
              have hxy := (Finset.mem_filter.mp hx).2
              rw [hxy]
              have hprod : P₀ w * ∏ j ∈ Finset.univ.erase i, P₀ (x j) = ∏ j : Fin n, P₀ (y j) := by
                rw [← Finset.mul_prod_erase Finset.univ (fun j => P₀ (y j)) (Finset.mem_univ i), hy]
                congr 1
                refine Finset.prod_congr rfl fun j hj => ?_
                have hne : j ≠ i := (Finset.mem_erase.mp hj).1
                have := congrFun hxy j
                congr 1
                simpa [hne] using this
              rw [hprod]
          rw [hfib_sum, ← ENNReal.ofReal_sum_of_nonneg (fun a _ => hP₀_nn a), hP₀_sum,
              ENNReal.ofReal_one, one_mul]
        · simp only [hy, ↓reduceIte, ENNReal.ofReal_zero, zero_mul]
          have hemp : Finset.univ.filter (fun x : Fin n → 𝒳 => Function.update x i w = y) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro x _ hEq
            exact hy (by have := congrFun hEq i; simpa using this.symm)
          rw [hemp, Finset.sum_empty]
      rw [hrew u, hrew v]
      have hterm : ∀ x : Fin n → 𝒳,
          ENNReal.ofReal (∏ j : Fin n, P₀ (x j)) * prot.prefixMeasure t ht (Function.update x i u) E ≤
          ENNReal.ofReal (Real.exp ε) *
            (ENNReal.ofReal (∏ j : Fin n, P₀ (x j)) * prot.prefixMeasure t ht (Function.update x i v) E) := by
        intro x
        have hadj : HammingAdj (Function.update x i u) (Function.update x i v) := by
          have h1 : Function.update (Function.update x i u) i v = Function.update x i v := by simp
          rw [← h1]; exact hammingAdj_update _ i v
        have hdp := hDP_pref t ht (Function.update x i u) (Function.update x i v) hadj E hE
        calc ENNReal.ofReal (∏ j : Fin n, P₀ (x j)) * prot.prefixMeasure t ht (Function.update x i u) E
            ≤ ENNReal.ofReal (∏ j : Fin n, P₀ (x j)) *
                (ENNReal.ofReal (Real.exp ε) * prot.prefixMeasure t ht (Function.update x i v) E) :=
              mul_le_mul' le_rfl hdp
          _ = ENNReal.ofReal (Real.exp ε) *
                (ENNReal.ofReal (∏ j : Fin n, P₀ (x j)) * prot.prefixMeasure t ht (Function.update x i v) E) := by
              ring
      calc ENNReal.ofReal (P₀ v) * (ENNReal.ofReal (P₀ u) * ∑ x, _)
          = ENNReal.ofReal (P₀ u) * (ENNReal.ofReal (P₀ v) * ∑ x, _) := by ring
        _ ≤ ENNReal.ofReal (P₀ u) * (ENNReal.ofReal (P₀ v) *
              (ENNReal.ofReal (Real.exp ε) * ∑ x, _)) := by
            refine mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_)
            rw [Finset.mul_sum]
            exact Finset.sum_le_sum fun x _ => hterm x
        _ = ENNReal.ofReal (Real.exp ε) * (ENNReal.ofReal (P₀ u) * (ENNReal.ofReal (P₀ v) * ∑ x, _)) := by
            ring
    have hsum_prefX : ∑ u : 𝒳, prot.prefixXMeasure P₀ t ht i u E = prot.prefixLaw t ht P₀ E := by
      simp_rw [prefixXMeasure, channelMix_apply]
      rw [Finset.sum_comm, prefixLaw, channelMix_apply]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single (x i)]
      · simp
      · intro u _ hu; simp [Ne.symm hu]
      · intro h; exact absurd (Finset.mem_univ _) h
    constructor
    · have hsum_le : ENNReal.ofReal (P₀ xi) * prot.prefixLaw t ht P₀ E ≤
          ENNReal.ofReal (Real.exp ε) * prot.prefixXMeasure P₀ t ht i xi E := by
        rw [← hsum_prefX, Finset.mul_sum]
        calc ∑ u : 𝒳, ENNReal.ofReal (P₀ xi) * prot.prefixXMeasure P₀ t ht i u E
            ≤ ∑ u : 𝒳, ENNReal.ofReal (Real.exp ε) * (ENNReal.ofReal (P₀ u) * prot.prefixXMeasure P₀ t ht i xi E) :=
              Finset.sum_le_sum fun u _ => hpair u xi
          _ = ENNReal.ofReal (Real.exp ε) * ((∑ u : 𝒳, ENNReal.ofReal (P₀ u)) * prot.prefixXMeasure P₀ t ht i xi E) := by
              rw [← Finset.mul_sum, ← Finset.sum_mul]
          _ = ENNReal.ofReal (Real.exp ε) * prot.prefixXMeasure P₀ t ht i xi E := by
              rw [← ENNReal.ofReal_sum_of_nonneg (fun u _ => hP₀_nn u), hP₀_sum, ENNReal.ofReal_one, one_mul]
      calc ENNReal.ofReal (Real.exp (-ε) * P₀ xi) * prot.prefixLaw t ht P₀ E
          = ENNReal.ofReal (Real.exp (-ε)) * (ENNReal.ofReal (P₀ xi) * prot.prefixLaw t ht P₀ E) := by
            rw [ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
        _ ≤ ENNReal.ofReal (Real.exp (-ε)) * (ENNReal.ofReal (Real.exp ε) * prot.prefixXMeasure P₀ t ht i xi E) :=
            mul_le_mul' le_rfl hsum_le
        _ = prot.prefixXMeasure P₀ t ht i xi E := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
                neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
    · calc prot.prefixXMeasure P₀ t ht i xi E
          = (∑ v : 𝒳, ENNReal.ofReal (P₀ v)) * prot.prefixXMeasure P₀ t ht i xi E := by
            rw [← ENNReal.ofReal_sum_of_nonneg (fun v _ => hP₀_nn v), hP₀_sum, ENNReal.ofReal_one, one_mul]
        _ = ∑ v : 𝒳, ENNReal.ofReal (P₀ v) * prot.prefixXMeasure P₀ t ht i xi E := Finset.sum_mul ..
        _ ≤ ∑ v : 𝒳, ENNReal.ofReal (Real.exp ε) * (ENNReal.ofReal (P₀ xi) * prot.prefixXMeasure P₀ t ht i v E) :=
            Finset.sum_le_sum fun v _ => hpair xi v
        _ = ENNReal.ofReal (Real.exp ε * P₀ xi) * prot.prefixLaw t ht P₀ E := by
            rw [← Finset.mul_sum, ← Finset.mul_sum, hsum_prefX, ← mul_assoc,
                ENNReal.ofReal_mul (Real.exp_pos _).le]
  -- Finite-measure helpers for prefixXMeasure and jointStepXMeasure (needed for rnDeriv / Lebesgue decomposition)
  have hprefX_le : ∀ (t : ℕ) (ht : t ≤ k) (i : Fin n) (xi : 𝒳),
      prot.prefixXMeasure P₀ t ht i xi ≤ prot.prefixLaw t ht P₀ := by
    intro t ht i xi
    refine Measure.le_intro fun S _ _ => ?_
    rw [prefixXMeasure, prefixLaw, channelMix_apply, channelMix_apply]
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs
    · exact le_rfl
    · simp
  have hprefX_fin : ∀ (t : ℕ) (ht : t ≤ k) (i : Fin n) (xi : 𝒳),
      IsFiniteMeasure (prot.prefixXMeasure P₀ t ht i xi) := fun t ht i xi => by
    have : IsProbabilityMeasure (prot.prefixLaw t ht P₀) :=
      prot.isProbabilityMeasure_prefixLaw t ht hP₀_nn hP₀_sum
    exact isFiniteMeasure_of_le (prot.prefixLaw t ht P₀) (hprefX_le t ht i xi)
  have hstepX_le : ∀ (t : ℕ) (ht : t < k) (i : Fin n) (xi : 𝒳),
      prot.jointStepXMeasure P₀ t ht i xi ≤ prot.jointStepMeasure P₀ t ht i := by
    intro t ht i xi
    refine Measure.le_intro fun S _ _ => ?_
    rw [jointStepXMeasure, jointStepMeasure, channelMix_apply, channelMix_apply]
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs
    · exact le_rfl
    · simp
  have hstepX_fin : ∀ (t : ℕ) (ht : t < k) (i : Fin n) (xi : 𝒳),
      IsFiniteMeasure (prot.jointStepXMeasure P₀ t ht i xi) := fun t ht i xi => by
    have : IsProbabilityMeasure (prot.jointStepMeasure P₀ t ht i) :=
      prot.isProbabilityMeasure_jointStepMeasure hP₀_nn hP₀_sum t ht i
    exact isFiniteMeasure_of_le (prot.jointStepMeasure P₀ t ht i) (hstepX_le t ht i xi)
  -- Bounds and sum-to-one for aPostRaw
  have haPost_ae : ∀ (t : ℕ) (ht : t ≤ k) (i : Fin n),
      (∀ xi : 𝒳, ∀ᵐ z ∂(prot.prefixLaw t ht P₀),
        Real.exp (-ε) ≤ prot.aPostRaw P₀ t ht i z xi ∧ prot.aPostRaw P₀ t ht i z xi ≤ Real.exp ε) ∧
      (∀ᵐ z ∂(prot.prefixLaw t ht P₀), ∑ xi : 𝒳, P₀ xi * prot.aPostRaw P₀ t ht i z xi = 1) := by
    intro t ht i
    have : IsProbabilityMeasure (prot.prefixLaw t ht P₀) :=
      prot.isProbabilityMeasure_prefixLaw t ht hP₀_nn hP₀_sum
    have hac : ∀ xi, prot.prefixXMeasure P₀ t ht i xi ≪ prot.prefixLaw t ht P₀ := fun xi =>
      Measure.absolutelyContinuous_of_le_smul (c := ENNReal.ofReal (Real.exp ε * P₀ xi))
        (Measure.le_intro fun E hE _ => (hprefX_dp t ht i xi E hE).2)
    have hrn_b : ∀ xi, ∀ᵐ z ∂(prot.prefixLaw t ht P₀),
        ENNReal.ofReal (Real.exp (-ε) * P₀ xi) ≤ (prot.prefixXMeasure P₀ t ht i xi).rnDeriv (prot.prefixLaw t ht P₀) z ∧
        (prot.prefixXMeasure P₀ t ht i xi).rnDeriv (prot.prefixLaw t ht P₀) z ≤ ENNReal.ofReal (Real.exp ε * P₀ xi) := by
      intro xi
      have : IsFiniteMeasure (prot.prefixXMeasure P₀ t ht i xi) := hprefX_fin t ht i xi
      have h1 : ∀ᵐ z ∂(prot.prefixLaw t ht P₀),
          ENNReal.ofReal (Real.exp (-ε) * P₀ xi) ≤
            (prot.prefixXMeasure P₀ t ht i xi).rnDeriv (prot.prefixLaw t ht P₀) z := by
        refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite measurable_const fun E hE _ => ?_
        rw [setLIntegral_const, Measure.setLIntegral_rnDeriv (hac xi) E]
        exact (hprefX_dp t ht i xi E hE).1
      have h2 : ∀ᵐ z ∂(prot.prefixLaw t ht P₀),
          (prot.prefixXMeasure P₀ t ht i xi).rnDeriv (prot.prefixLaw t ht P₀) z ≤
            ENNReal.ofReal (Real.exp ε * P₀ xi) := by
        refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _) fun E hE _ => ?_
        rw [setLIntegral_const, Measure.setLIntegral_rnDeriv (hac xi) E]
        exact (hprefX_dp t ht i xi E hE).2
      exact h1.and h2
    refine ⟨fun xi => ?_, ?_⟩
    · filter_upwards [hrn_b xi] with z ⟨hlo, hhi⟩
      have hne_top : (prot.prefixXMeasure P₀ t ht i xi).rnDeriv (prot.prefixLaw t ht P₀) z ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top hhi
      have hlo_r : Real.exp (-ε) * P₀ xi ≤
          ((prot.prefixXMeasure P₀ t ht i xi).rnDeriv (prot.prefixLaw t ht P₀) z).toReal := by
        have h := ENNReal.toReal_mono hne_top hlo
        rwa [ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le (hP₀_nn xi))] at h
      have hhi_r : ((prot.prefixXMeasure P₀ t ht i xi).rnDeriv (prot.prefixLaw t ht P₀) z).toReal ≤
          Real.exp ε * P₀ xi := by
        have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hhi
        rwa [ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le (hP₀_nn xi))] at h
      unfold aPostRaw
      exact ⟨(le_div_iff₀ (hP₀_pos xi)).mpr hlo_r, (div_le_iff₀ (hP₀_pos xi)).mpr hhi_r⟩
    · have hsum_apply : ∀ E : Set (Fin t → Fin n → 𝒵),
          ∑ xi : 𝒳, prot.prefixXMeasure P₀ t ht i xi E = prot.prefixLaw t ht P₀ E := by
        intro E
        simp_rw [prefixXMeasure, channelMix_apply]
        rw [Finset.sum_comm, prefixLaw, channelMix_apply]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single (x i)]
        · simp
        · intro u _ hu; simp [Ne.symm hu]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hsum_ae : (fun z => ∑ xi : 𝒳, (prot.prefixXMeasure P₀ t ht i xi).rnDeriv (prot.prefixLaw t ht P₀) z) =ᵐ[prot.prefixLaw t ht P₀]
          fun _ => (1 : ℝ≥0∞) := by
        refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
          (Finset.measurable_sum _ fun xi _ => Measure.measurable_rnDeriv _ _) measurable_const fun E hE _ => ?_
        rw [lintegral_finset_sum_local ((prot.prefixLaw t ht P₀).restrict E) Finset.univ fun xi _ => Measure.measurable_rnDeriv _ _]
        have hterm : ∀ xi : 𝒳, ∫⁻ z in E, (prot.prefixXMeasure P₀ t ht i xi).rnDeriv (prot.prefixLaw t ht P₀) z
            ∂(prot.prefixLaw t ht P₀) = prot.prefixXMeasure P₀ t ht i xi E := fun xi => by
          have : IsFiniteMeasure (prot.prefixXMeasure P₀ t ht i xi) := hprefX_fin t ht i xi
          exact Measure.setLIntegral_rnDeriv (hac xi) E
        simp_rw [hterm]
        rw [hsum_apply E]
        simp
      have hall_ne : ∀ᵐ z ∂(prot.prefixLaw t ht P₀), ∀ xi : 𝒳,
          (prot.prefixXMeasure P₀ t ht i xi).rnDeriv (prot.prefixLaw t ht P₀) z ≠ ⊤ :=
        ae_all_iff.mpr fun xi => (hrn_b xi).mono fun z hz => ne_top_of_le_ne_top ENNReal.ofReal_ne_top hz.2
      filter_upwards [hsum_ae, hall_ne] with z hsum hne
      have hterm : ∀ xi : 𝒳, P₀ xi * prot.aPostRaw P₀ t ht i z xi =
          ((prot.prefixXMeasure P₀ t ht i xi).rnDeriv (prot.prefixLaw t ht P₀) z).toReal := fun xi => by
        unfold aPostRaw; exact mul_div_cancel₀ _ (hP₀_pos xi).ne'
      simp_rw [hterm, ← ENNReal.toReal_sum (fun xi _ => hne xi), hsum, ENNReal.toReal_one]
  -- Step 1(c) part 1: Product likelihood formula `prefixLaw t ht P = (prefixLaw t ht P₀).withDensity (∏ i, ∑ xi, P xi * aPostRaw)`
  have hprod_lik : ∀ (t : ℕ) (ht : t ≤ k),
      prot.prefixLaw t ht P =
        (prot.prefixLaw t ht P₀).withDensity fun z =>
          ∏ i : Fin n, ENNReal.ofReal (∑ xi : 𝒳, P xi * prot.aPostRaw P₀ t ht i z xi) := by
    intro t ht
    have : IsProbabilityMeasure (prot.prefixLaw t ht P₀) :=
      prot.isProbabilityMeasure_prefixLaw t ht hP₀_nn hP₀_sum
    ext E hE
    rw [withDensity_apply _ hE]
    -- Expand LHS as finite sum over `x : Fin n → 𝒳` of `P(x)/P₀(x)` times `Prob₀` restricted to `X = x`
    have hLHS : prot.prefixLaw t ht P E =
        ∑ x : Fin n → 𝒳, (∏ i : Fin n, ENNReal.ofReal (P (x i) / P₀ (x i))) *
          ∫⁻ xr in Z t ht ⁻¹' E, (∏ i : Fin n, ({y : 𝒳 × ℛ | y.1 = x i}).indicator 1 (xr i)) ∂Prob₀ := by
      rw [prefixLaw, channelMix_apply]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hg_m : Measurable (fun xr : Fin n → 𝒳 × ℛ =>
          (Z t ht ⁻¹' E).indicator
            (fun xr => ∏ i : Fin n, ({y : 𝒳 × ℛ | y.1 = x i}).indicator (1 : 𝒳 × ℛ → ℝ≥0∞) (xr i)) xr) :=
        (Finset.measurable_prod _ fun i _ =>
          (measurable_const.indicator
            (measurable_fst (MeasurableSet.of_discrete (s := {x i})))).comp (measurable_pi_apply i)).indicator
          ((hZ_m t ht) hE)
      rw [← lintegral_indicator ((hZ_m t ht) hE), hProb₀_lintegral _ hg_m]
      rw [Finset.sum_eq_single x]
      · have hprod_cancel : (∏ i : Fin n, ENNReal.ofReal (P (x i) / P₀ (x i))) *
            ENNReal.ofReal (∏ i : Fin n, P₀ (x i)) = ENNReal.ofReal (∏ i : Fin n, P (x i)) := by
          rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => hP₀_nn (x i)),
              ENNReal.ofReal_prod_of_nonneg (fun i _ => hP_nn (x i)), ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [← ENNReal.ofReal_mul (div_nonneg (hP_nn (x i)) (hP₀_pos (x i)).le),
              div_mul_cancel₀ _ (hP₀_pos (x i)).ne']
        rw [← mul_assoc, hprod_cancel]
        congr 1
        have hind : (fun r : Fin n → ℛ =>
            (Z t ht ⁻¹' E).indicator
              (fun xr => ∏ i : Fin n, ({y : 𝒳 × ℛ | y.1 = x i}).indicator (1 : 𝒳 × ℛ → ℝ≥0∞) (xr i))
              (fun j => (x j, r j))) =
            (prot.execPrefix t ht x ⁻¹' E).indicator 1 := by
          funext r; by_cases hr : prot.execPrefix t ht x r ∈ E <;> simp [Z, hr]
        rw [hind, lintegral_indicator_one ((prot.execPrefix_measurable t ht x) hE),
            prefixMeasure, Measure.map_apply (prot.execPrefix_measurable t ht x) hE]
      · intro y _ hyx
        have hne : ∃ i, y i ≠ x i := by
          by_contra hall; push Not at hall; exact hyx (funext hall)
        obtain ⟨i₀, hi₀⟩ := hne
        have h0 : ∀ r : Fin n → ℛ,
            (Z t ht ⁻¹' E).indicator
              (fun xr => ∏ i : Fin n, ({y' : 𝒳 × ℛ | y'.1 = x i}).indicator (1 : 𝒳 × ℛ → ℝ≥0∞) (xr i))
              (fun j => (y j, r j)) = 0 := fun r => by
          by_cases hr : prot.execPrefix t ht y r ∈ E
          · simp only [Set.mem_preimage, Z, hr, Set.indicator_of_mem]
            exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
          · simp [Z, hr]
        rw [lintegral_congr h0, lintegral_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hLHS]
    -- Apply hCI to every term `x : Fin n → 𝒳`!
    have hce_aPost : ∀ (i : Fin n) (xi : 𝒳),
        (fun z => ENNReal.ofReal (P xi / P₀ xi) * ce t ht (fun xr => ({y : 𝒳 × ℛ | y.1 = xi}).indicator 1 (xr i)) z)
          =ᵐ[prot.prefixLaw t ht P₀]
        fun z => ENNReal.ofReal (P xi * prot.aPostRaw P₀ t ht i z xi) := by
      intro i xi
      have : IsFiniteMeasure (prot.prefixXMeasure P₀ t ht i xi) := hprefX_fin t ht i xi
      have hce_rn : ce t ht (fun xr => ({y : 𝒳 × ℛ | y.1 = xi}).indicator 1 (xr i)) =ᵐ[prot.prefixLaw t ht P₀]
          (prot.prefixXMeasure P₀ t ht i xi).rnDeriv (prot.prefixLaw t ht P₀) := by
        filter_upwards [Measure.rnDeriv_le_one_of_le (hprefX_le t ht i xi)] with z hz
        dsimp only [ce]
        rw [hprefX_eq t ht i xi]
        exact min_eq_right hz
      filter_upwards [hce_rn, Measure.rnDeriv_lt_top (prot.prefixXMeasure P₀ t ht i xi) (prot.prefixLaw t ht P₀)]
        with z hz hlt
      rw [hz, ← ENNReal.ofReal_toReal hlt.ne,
          ← ENNReal.ofReal_mul (div_nonneg (hP_nn xi) (hP₀_pos xi).le)]
      congr 1; unfold aPostRaw; ring
    have hterm_eq : ∀ x : Fin n → 𝒳,
        (∏ i : Fin n, ENNReal.ofReal (P (x i) / P₀ (x i))) *
          ∫⁻ xr in Z t ht ⁻¹' E, (∏ i : Fin n, ({y : 𝒳 × ℛ | y.1 = x i}).indicator 1 (xr i)) ∂Prob₀ =
        ∫⁻ z in E, (∏ i : Fin n, ENNReal.ofReal (P (x i) * prot.aPostRaw P₀ t ht i z (x i)))
          ∂(prot.prefixLaw t ht P₀) := by
      intro x
      rw [hCI t ht (fun i => {y : 𝒳 × ℛ | y.1 = x i})
            (fun i => measurable_fst (MeasurableSet.of_discrete (s := {x i}))) E hE,
          ← lintegral_const_mul _ (Finset.measurable_prod _ fun i _ => hce_m t ht _)]
      refine setLIntegral_congr_fun_ae hE ?_
      have hall : ∀ᵐ z ∂(prot.prefixLaw t ht P₀), ∀ i : Fin n,
          ENNReal.ofReal (P (x i) / P₀ (x i)) *
            ce t ht (fun xr => ({y : 𝒳 × ℛ | y.1 = x i}).indicator 1 (xr i)) z =
          ENNReal.ofReal (P (x i) * prot.aPostRaw P₀ t ht i z (x i)) :=
        ae_all_iff.mpr fun i => hce_aPost i (x i)
      exact hall.mono fun z hz _ => by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => hz i
    simp_rw [hterm_eq]
    rw [← lintegral_finset_sum_local ((prot.prefixLaw t ht P₀).restrict E) Finset.univ fun x _ =>
      Finset.measurable_prod _ fun i _ =>
        (measurable_const.mul (prot.aPostRaw_measurable P₀ t ht i (x i))).ennreal_ofReal]
    refine setLIntegral_congr_fun hE fun z _ => ?_
    rw [← Fintype.prod_sum (fun i xi => ENNReal.ofReal (P xi * prot.aPostRaw P₀ t ht i z xi))]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hnn_a : ∀ xi : 𝒳, 0 ≤ P xi * prot.aPostRaw P₀ t ht i z xi := fun xi =>
      mul_nonneg (hP_nn xi) (div_nonneg ENNReal.toReal_nonneg (hP₀_pos xi).le)
    exact (ENNReal.ofReal_sum_of_nonneg (fun xi _ => hnn_a xi)).symm
  -- Step 1(a–b) for cStep: cStepRaw =ᵐ cStep and marginal consistency
  have hcStep_ae_and_marg : ∀ (t : ℕ) (ht : t < k) (i : Fin n),
      (∀ xi : 𝒳, (fun p => prot.cStep P₀ ε t ht i p xi) =ᵐ[prot.jointStepMeasure P₀ t ht i]
        (fun p => prot.cStepRaw P₀ t ht i p xi)) ∧
      (∀ xi : 𝒳, ∀ᵐ z ∂(prot.prefixLaw t (le_of_lt ht) P₀),
        ∫ zi', prot.cStep P₀ ε t ht i (z, zi') xi ∂(prot.p0StepKernel P₀ hP₀_nn hP₀_sum t ht i z) =
          prot.aPostRaw P₀ t (le_of_lt ht) i z xi) := by
    intro t ht i
    have ht_le : t ≤ k := le_of_lt ht
    have : IsProbabilityMeasure (prot.prefixLaw t ht_le P₀) :=
      prot.isProbabilityMeasure_prefixLaw t ht_le hP₀_nn hP₀_sum
    have : IsProbabilityMeasure (prot.prefixLaw (t + 1) ht P₀) :=
      prot.isProbabilityMeasure_prefixLaw (t + 1) ht hP₀_nn hP₀_sum
    have : IsProbabilityMeasure (prot.jointStepMeasure P₀ t ht i) :=
      prot.isProbabilityMeasure_jointStepMeasure hP₀_nn hP₀_sum t ht i
    -- Prove privacy bounds directly on jointStepXMeasure by pushing forward prefixXMeasure (t+1)!
    let π_i : (Fin (t + 1) → Fin n → 𝒵) → (Fin t → Fin n → 𝒵) × 𝒵 :=
      fun z' => (Fin.init z', z' (Fin.last t) i)
    have hπ_m : Measurable π_i :=
      (measurable_pi_iff.mpr fun s => measurable_pi_apply s.castSucc).prodMk
        ((measurable_pi_apply i).comp (measurable_pi_apply (Fin.last t)))
    have hπ_map0 : (prot.prefixLaw (t + 1) ht P₀).map π_i = prot.jointStepMeasure P₀ t ht i := by
      rw [← hZ_map (t + 1) ht, Measure.map_map hπ_m (hZ_m (t + 1) ht), ← hZ_step_map t ht i]
      congr 1; funext xr
      refine Prod.ext ?_ ?_
      · ext s j; simp [π_i, Z, execPrefix]
      · simp [π_i, Z, execPrefix]
    have hπ_mapX : ∀ xi : 𝒳, (prot.prefixXMeasure P₀ (t + 1) ht i xi).map π_i =
        prot.jointStepXMeasure P₀ t ht i xi := by
      intro xi
      rw [← hprefX_eq (t + 1) ht i xi, Measure.map_map hπ_m (hZ_m (t + 1) ht), ← hstepX_eq t ht i xi]
      congr 1; funext xr
      refine Prod.ext ?_ ?_
      · ext s j; simp [π_i, Z, execPrefix]
      · simp [π_i, Z, execPrefix]
    have hstepX_dp : ∀ (xi : 𝒳) (E : Set ((Fin t → Fin n → 𝒵) × 𝒵)), MeasurableSet E →
        ENNReal.ofReal (Real.exp (-ε) * P₀ xi) * prot.jointStepMeasure P₀ t ht i E ≤
          prot.jointStepXMeasure P₀ t ht i xi E ∧
        prot.jointStepXMeasure P₀ t ht i xi E ≤
          ENNReal.ofReal (Real.exp ε * P₀ xi) * prot.jointStepMeasure P₀ t ht i E := by
      intro xi E hE
      rw [← hπ_map0, ← hπ_mapX xi, Measure.map_apply hπ_m hE, Measure.map_apply hπ_m hE]
      exact hprefX_dp (t + 1) ht i xi (π_i ⁻¹' E) (hπ_m hE)
    have hac_step : ∀ xi, prot.jointStepXMeasure P₀ t ht i xi ≪ prot.jointStepMeasure P₀ t ht i := fun xi =>
      Measure.absolutelyContinuous_of_le_smul (c := ENNReal.ofReal (Real.exp ε * P₀ xi))
        (Measure.le_intro fun E hE _ => (hstepX_dp xi E hE).2)
    have hcRaw_ae :
        (∀ xi : 𝒳, ∀ᵐ p ∂(prot.jointStepMeasure P₀ t ht i),
          Real.exp (-ε) ≤ prot.cStepRaw P₀ t ht i p xi ∧ prot.cStepRaw P₀ t ht i p xi ≤ Real.exp ε) ∧
        (∀ᵐ p ∂(prot.jointStepMeasure P₀ t ht i), ∑ xi : 𝒳, P₀ xi * prot.cStepRaw P₀ t ht i p xi = 1) := by
      have hrn_b : ∀ xi, ∀ᵐ p ∂(prot.jointStepMeasure P₀ t ht i),
          ENNReal.ofReal (Real.exp (-ε) * P₀ xi) ≤
            (prot.jointStepXMeasure P₀ t ht i xi).rnDeriv (prot.jointStepMeasure P₀ t ht i) p ∧
          (prot.jointStepXMeasure P₀ t ht i xi).rnDeriv (prot.jointStepMeasure P₀ t ht i) p ≤
            ENNReal.ofReal (Real.exp ε * P₀ xi) := by
        intro xi
        have : IsFiniteMeasure (prot.jointStepXMeasure P₀ t ht i xi) := hstepX_fin t ht i xi
        have h1 : ∀ᵐ p ∂(prot.jointStepMeasure P₀ t ht i),
            ENNReal.ofReal (Real.exp (-ε) * P₀ xi) ≤
              (prot.jointStepXMeasure P₀ t ht i xi).rnDeriv (prot.jointStepMeasure P₀ t ht i) p := by
          refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite measurable_const fun E hE _ => ?_
          rw [setLIntegral_const, Measure.setLIntegral_rnDeriv (hac_step xi) E]
          exact (hstepX_dp xi E hE).1
        have h2 : ∀ᵐ p ∂(prot.jointStepMeasure P₀ t ht i),
            (prot.jointStepXMeasure P₀ t ht i xi).rnDeriv (prot.jointStepMeasure P₀ t ht i) p ≤
              ENNReal.ofReal (Real.exp ε * P₀ xi) := by
          refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _) fun E hE _ => ?_
          rw [setLIntegral_const, Measure.setLIntegral_rnDeriv (hac_step xi) E]
          exact (hstepX_dp xi E hE).2
        exact h1.and h2
      refine ⟨fun xi => ?_, ?_⟩
      · filter_upwards [hrn_b xi] with p ⟨hlo, hhi⟩
        have hne_top : (prot.jointStepXMeasure P₀ t ht i xi).rnDeriv (prot.jointStepMeasure P₀ t ht i) p ≠ ⊤ :=
          ne_top_of_le_ne_top ENNReal.ofReal_ne_top hhi
        have hlo_r : Real.exp (-ε) * P₀ xi ≤
            ((prot.jointStepXMeasure P₀ t ht i xi).rnDeriv (prot.jointStepMeasure P₀ t ht i) p).toReal := by
          have h := ENNReal.toReal_mono hne_top hlo
          rwa [ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le (hP₀_nn xi))] at h
        have hhi_r : ((prot.jointStepXMeasure P₀ t ht i xi).rnDeriv (prot.jointStepMeasure P₀ t ht i) p).toReal ≤
            Real.exp ε * P₀ xi := by
          have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hhi
          rwa [ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le (hP₀_nn xi))] at h
        unfold cStepRaw
        exact ⟨(le_div_iff₀ (hP₀_pos xi)).mpr hlo_r, (div_le_iff₀ (hP₀_pos xi)).mpr hhi_r⟩
      · have hsum_apply : ∀ E : Set ((Fin t → Fin n → 𝒵) × 𝒵),
            ∑ xi : 𝒳, prot.jointStepXMeasure P₀ t ht i xi E = prot.jointStepMeasure P₀ t ht i E := by
          intro E
          simp_rw [jointStepXMeasure, channelMix_apply]
          rw [Finset.sum_comm, jointStepMeasure, channelMix_apply]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_eq_single (x i)]
          · simp
          · intro u _ hu; simp [Ne.symm hu]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hsum_ae : (fun p => ∑ xi : 𝒳,
              (prot.jointStepXMeasure P₀ t ht i xi).rnDeriv (prot.jointStepMeasure P₀ t ht i) p) =ᵐ[prot.jointStepMeasure P₀ t ht i]
            fun _ => (1 : ℝ≥0∞) := by
          refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
            (Finset.measurable_sum _ fun xi _ => Measure.measurable_rnDeriv _ _) measurable_const fun E hE _ => ?_
          rw [lintegral_finset_sum_local ((prot.jointStepMeasure P₀ t ht i).restrict E) Finset.univ fun xi _ => Measure.measurable_rnDeriv _ _]
          have hterm : ∀ xi : 𝒳, ∫⁻ p in E, (prot.jointStepXMeasure P₀ t ht i xi).rnDeriv (prot.jointStepMeasure P₀ t ht i) p
              ∂(prot.jointStepMeasure P₀ t ht i) = prot.jointStepXMeasure P₀ t ht i xi E := fun xi => by
            have : IsFiniteMeasure (prot.jointStepXMeasure P₀ t ht i xi) := hstepX_fin t ht i xi
            exact Measure.setLIntegral_rnDeriv (hac_step xi) E
          simp_rw [hterm]
          rw [hsum_apply E]
          simp
        have hall_ne : ∀ᵐ p ∂(prot.jointStepMeasure P₀ t ht i), ∀ xi : 𝒳,
            (prot.jointStepXMeasure P₀ t ht i xi).rnDeriv (prot.jointStepMeasure P₀ t ht i) p ≠ ⊤ :=
          ae_all_iff.mpr fun xi => (hrn_b xi).mono fun p hp => ne_top_of_le_ne_top ENNReal.ofReal_ne_top hp.2
        filter_upwards [hsum_ae, hall_ne] with p hsum hne
        have hterm : ∀ xi : 𝒳, P₀ xi * prot.cStepRaw P₀ t ht i p xi =
            ((prot.jointStepXMeasure P₀ t ht i xi).rnDeriv (prot.jointStepMeasure P₀ t ht i) p).toReal := fun xi => by
          unfold cStepRaw; exact mul_div_cancel₀ _ (hP₀_pos xi).ne'
        simp_rw [hterm, ← ENNReal.toReal_sum (fun xi _ => hne xi), hsum, ENNReal.toReal_one]
    have hc_eq : ∀ xi : 𝒳, (fun p => prot.cStep P₀ ε t ht i p xi) =ᵐ[prot.jointStepMeasure P₀ t ht i]
        (fun p => prot.cStepRaw P₀ t ht i p xi) := by
      intro xi
      filter_upwards [ae_all_iff.mpr hcRaw_ae.1, hcRaw_ae.2] with p h1 h2
      unfold cStep
      simp [h1, h2]
    refine ⟨hc_eq, fun xi => ?_⟩
    have : IsFiniteMeasure (prot.jointStepXMeasure P₀ t ht i xi) := hstepX_fin t ht i xi
    have : IsFiniteMeasure (prot.prefixXMeasure P₀ t ht_le i xi) := hprefX_fin t ht_le i xi
    -- Marginal consistency: ∫ cStep(z, zi', xi) dp0(zi'|z) = aPostRaw(z, xi) for prefixLaw t P₀-a.e. z!
    have hfst_X : (prot.jointStepXMeasure P₀ t ht i xi).fst = prot.prefixXMeasure P₀ t ht_le i xi := by
      ext E hE
      rw [Measure.fst_apply hE, jointStepXMeasure, prefixXMeasure, channelMix_apply, channelMix_apply]
      refine Finset.sum_congr rfl fun x _ => ?_
      congr 1
      have hm : Measurable (fun r : Fin n → ℛ =>
          (prot.execPrefix t ht_le x r, prot.f ⟨t, ht⟩ i (x i) (r i) (prot.execPrefix t ht_le x r))) :=
        (prot.execPrefix_measurable t ht_le x).prodMk
          ((prot.hf_meas ⟨t, ht⟩ i (x i)).comp ((measurable_pi_apply i).prodMk (prot.execPrefix_measurable t ht_le x)))
      rw [Measure.map_apply hm (measurable_fst hE), prefixMeasure,
          Measure.map_apply (prot.execPrefix_measurable t ht_le x) hE]
      rfl
    have hlint_eq : (fun z => ENNReal.ofReal (∫ zi', prot.cStep P₀ ε t ht i (z, zi') xi
          ∂(prot.p0StepKernel P₀ hP₀_nn hP₀_sum t ht i z))) =ᵐ[prot.prefixLaw t ht_le P₀]
        fun z => ENNReal.ofReal (prot.aPostRaw P₀ t ht_le i z xi) := by
      have hmL : Measurable (fun z => ENNReal.ofReal (∫ zi', prot.cStep P₀ ε t ht i (z, zi') xi
          ∂(prot.p0StepKernel P₀ hP₀_nn hP₀_sum t ht i z))) :=
        (StronglyMeasurable.integral_kernel_prod_right
          (κ := prot.p0StepKernel P₀ hP₀_nn hP₀_sum t ht i)
          (f := fun z zi' => prot.cStep P₀ ε t ht i (z, zi') xi)
          (prot.cStep_measurable P₀ ε t ht i xi).stronglyMeasurable).measurable.ennreal_ofReal
      have hmR : Measurable (fun z => ENNReal.ofReal (prot.aPostRaw P₀ t ht_le i z xi)) :=
        (prot.aPostRaw_measurable P₀ t ht_le i xi).ennreal_ofReal
      refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hmL hmR fun E hE _ => ?_
      have hL_rew : ∫⁻ z in E, ENNReal.ofReal (∫ zi', prot.cStep P₀ ε t ht i (z, zi') xi
            ∂(prot.p0StepKernel P₀ hP₀_nn hP₀_sum t ht i z)) ∂(prot.prefixLaw t ht_le P₀) =
          ∫⁻ z in E, ∫⁻ zi' in Set.univ, ENNReal.ofReal (prot.cStep P₀ ε t ht i (z, zi') xi)
            ∂(prot.p0StepKernel P₀ hP₀_nn hP₀_sum t ht i z) ∂(prot.prefixLaw t ht_le P₀) := by
        refine setLIntegral_congr_fun hE fun z _ => ?_
        rw [Measure.restrict_univ]
        have hint : Integrable (fun zi' => prot.cStep P₀ ε t ht i (z, zi') xi)
            (prot.p0StepKernel P₀ hP₀_nn hP₀_sum t ht i z) :=
          Integrable.of_bound ((prot.cStep_measurable P₀ ε t ht i xi).comp measurable_prodMk_left).aestronglyMeasurable
            (Real.exp ε) (ae_of_all _ fun zi' => by
              rw [Real.norm_eq_abs, abs_of_nonneg (le_trans (Real.exp_pos _).le (prot.cStep_bounds P₀ hε t ht i (z, zi') xi).1)]
              exact (prot.cStep_bounds P₀ hε t ht i (z, zi') xi).2)
        exact ofReal_integral_eq_lintegral_ofReal hint
          (ae_of_all _ fun zi' => le_trans (Real.exp_pos _).le (prot.cStep_bounds P₀ hε t ht i (z, zi') xi).1)
      rw [hL_rew, ← Measure.setLIntegral_compProd (prot.cStep_measurable P₀ ε t ht i xi).ennreal_ofReal hE MeasurableSet.univ,
          prot.compProd_prefixLaw_p0StepKernel P₀ hP₀_nn hP₀_sum t ht i]
      have hcongr_c : ∫⁻ p in E ×ˢ Set.univ, ENNReal.ofReal (prot.cStep P₀ ε t ht i p xi)
            ∂(prot.jointStepMeasure P₀ t ht i) =
          (ENNReal.ofReal (P₀ xi))⁻¹ * prot.jointStepXMeasure P₀ t ht i xi (E ×ˢ Set.univ) := by
        have hae_c : ∀ᵐ p ∂(prot.jointStepMeasure P₀ t ht i),
            ENNReal.ofReal (prot.cStep P₀ ε t ht i p xi) =
              (ENNReal.ofReal (P₀ xi))⁻¹ *
                (prot.jointStepXMeasure P₀ t ht i xi).rnDeriv (prot.jointStepMeasure P₀ t ht i) p := by
          filter_upwards [hc_eq xi,
              Measure.rnDeriv_lt_top (prot.jointStepXMeasure P₀ t ht i xi) (prot.jointStepMeasure P₀ t ht i)]
            with p hp hlt
          rw [hp]
          unfold cStepRaw
          rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr (hP₀_pos xi).le),
              ENNReal.ofReal_inv_of_pos (hP₀_pos xi), ENNReal.ofReal_toReal hlt.ne]
        rw [setLIntegral_congr_fun_ae (hE.prod MeasurableSet.univ) (hae_c.mono fun p hp _ => hp),
            lintegral_const_mul _ (Measure.measurable_rnDeriv _ _),
            Measure.setLIntegral_rnDeriv (hac_step xi) (E ×ˢ Set.univ)]
      have hR_eval : ∫⁻ z in E, ENNReal.ofReal (prot.aPostRaw P₀ t ht_le i z xi)
            ∂(prot.prefixLaw t ht_le P₀) =
          (ENNReal.ofReal (P₀ xi))⁻¹ * prot.prefixXMeasure P₀ t ht_le i xi E := by
        have hac_p : prot.prefixXMeasure P₀ t ht_le i xi ≪ prot.prefixLaw t ht_le P₀ :=
          Measure.absolutelyContinuous_of_le_smul (c := ENNReal.ofReal (Real.exp ε * P₀ xi))
            (Measure.le_intro fun S hS _ => (hprefX_dp t ht_le i xi S hS).2)
        have hae_a : ∀ᵐ z ∂(prot.prefixLaw t ht_le P₀),
            ENNReal.ofReal (prot.aPostRaw P₀ t ht_le i z xi) =
              (ENNReal.ofReal (P₀ xi))⁻¹ *
                (prot.prefixXMeasure P₀ t ht_le i xi).rnDeriv (prot.prefixLaw t ht_le P₀) z := by
          filter_upwards [Measure.rnDeriv_lt_top (prot.prefixXMeasure P₀ t ht_le i xi) (prot.prefixLaw t ht_le P₀)]
            with z hlt
          unfold aPostRaw
          rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr (hP₀_pos xi).le),
              ENNReal.ofReal_inv_of_pos (hP₀_pos xi), ENNReal.ofReal_toReal hlt.ne]
        rw [setLIntegral_congr_fun_ae hE (hae_a.mono fun z hz _ => hz),
            lintegral_const_mul _ (Measure.measurable_rnDeriv _ _),
            Measure.setLIntegral_rnDeriv hac_p E]
      rw [hcongr_c, hR_eval, ← hfst_X, Measure.fst_apply hE]
      congr 2; ext ⟨z, w⟩; simp
    filter_upwards [hlint_eq] with z hz
    have hnnL : 0 ≤ ∫ zi', prot.cStep P₀ ε t ht i (z, zi') xi ∂(prot.p0StepKernel P₀ hP₀_nn hP₀_sum t ht i z) :=
      integral_nonneg fun zi' => le_trans (Real.exp_pos _).le (prot.cStep_bounds P₀ hε t ht i (z, zi') xi).1
    have hnnR : 0 ≤ prot.aPostRaw P₀ t ht_le i z xi := div_nonneg ENNReal.toReal_nonneg (hP₀_pos xi).le
    have hto := congrArg ENNReal.toReal hz
    rwa [ENNReal.toReal_ofReal hnnL, ENNReal.toReal_ofReal hnnR] at hto
  -- Step 1(c) part 2: Induction on t ≤ k proving `prefixLaw t ht P = adaptivePi (bbRoundKernel P) t ()`!
  have hmk : ∀ s (u : Unit), IsMarkovKernel (prot.bbRoundKernel P₀ hP₀_nn hP₀_sum hε
      (fun _ => P) (fun _ => hP_nn) (fun _ => hP_sum) s) := fun s _ =>
    prot.isMarkovKernel_bbRoundKernel P₀ hP₀_nn hP₀_sum hε (fun _ => P) (fun _ => hP_nn) (fun _ => hP_sum) s
  have hpref : ∀ (t : ℕ) (ht : t ≤ k),
      prot.prefixLaw t ht P =
        adaptivePi (fun s _ => prot.bbRoundKernel P₀ hP₀_nn hP₀_sum hε
          (fun _ => P) (fun _ => hP_nn) (fun _ => hP_sum) s) t () := by
    intro t
    induction t with
    | zero =>
      intro ht
      have : IsProbabilityMeasure (prot.prefixLaw 0 ht P) :=
        prot.isProbabilityMeasure_prefixLaw 0 ht hP_nn hP_sum
      ext S _
      by_cases h0 : (Fin.elim0 : Fin 0 → Fin n → 𝒵) ∈ S
      · have hSu : S = Set.univ := by ext v; simp [Subsingleton.elim v Fin.elim0, h0]
        subst hSu; simp [adaptivePi]
      · have hSe : S = ∅ := by ext v; simp [Subsingleton.elim v Fin.elim0, h0]
        subst hSe; simp [adaptivePi]
    | succ t ih =>
      intro ht
      have ht_le : t ≤ k := Nat.le_of_succ_le ht
      have : IsProbabilityMeasure (prot.prefixLaw t ht_le P₀) :=
        prot.isProbabilityMeasure_prefixLaw t ht_le hP₀_nn hP₀_sum
      have : IsProbabilityMeasure (prot.prefixLaw (t + 1) ht P₀) :=
        prot.isProbabilityMeasure_prefixLaw (t + 1) ht hP₀_nn hP₀_sum
      have : IsProbabilityMeasure (prot.prefixLaw t ht_le P) :=
        prot.isProbabilityMeasure_prefixLaw t ht_le hP_nn hP_sum
      have : IsProbabilityMeasure (prot.prefixLaw (t + 1) ht P) :=
        prot.isProbabilityMeasure_prefixLaw (t + 1) ht hP_nn hP_sum
      have : IsMarkovKernel (prot.bbRoundKernel P₀ hP₀_nn hP₀_sum hε
          (fun _ => P) (fun _ => hP_nn) (fun _ => hP_sum) t) := hmk t ()
      change prot.prefixLaw (t + 1) ht P =
        ((adaptivePi (fun s _ => prot.bbRoundKernel P₀ hP₀_nn hP₀_sum hε
          (fun _ => P) (fun _ => hP_nn) (fun _ => hP_sum) s) t ()).compProd
          (prot.bbRoundKernel P₀ hP₀_nn hP₀_sum hε (fun _ => P) (fun _ => hP_nn) (fun _ => hP_sum) t)).map
          measurableEquivFinSnoc
      rw [← ih ht_le]
      -- Pull back by measurableEquivFinSnoc and compare two probability measures on H t × (Fin n → 𝒵)!
      suffices hpull : (prot.prefixLaw (t + 1) ht P).map measurableEquivFinSnoc.symm =
          (prot.prefixLaw t ht_le P) ⊗ₘ
            (prot.bbRoundKernel P₀ hP₀_nn hP₀_sum hε (fun _ => P) (fun _ => hP_nn) (fun _ => hP_sum) t) by
        rw [← hpull, Measure.map_map measurableEquivFinSnoc.measurable measurableEquivFinSnoc.symm.measurable,
            MeasurableEquiv.self_comp_symm, Measure.map_id]
      -- First prove `prefixLaw (t + 1) ht P₀` pulled back by snoc.symm equals `prefixLaw t P₀ ⊗ₘ piKernel p0StepKernel`
      let μStep0 : Measure ((Fin t → Fin n → 𝒵) × (Fin n → 𝒵)) :=
        (prot.prefixLaw t ht_le P₀) ⊗ₘ
          @piKernel _ n (fun _ => 𝒵) _ _
            (fun i => prot.p0StepKernel P₀ hP₀_nn hP₀_sum t ht i)
            (fun i => prot.instIsMarkovKernelP0StepKernel P₀ hP₀_nn hP₀_sum t ht i)
      -- Show both probability measures agree on all rectangles `U ×ˢ Set.univ.pi B`!
      have hrect : ∀ (U : Set (Fin t → Fin n → 𝒵)), MeasurableSet U →
          ∀ (B : Fin n → Set 𝒵), (∀ i, MeasurableSet (B i)) →
            ((prot.prefixLaw (t + 1) ht P).map measurableEquivFinSnoc.symm) (U ×ˢ Set.univ.pi B) =
            ((prot.prefixLaw t ht_le P) ⊗ₘ
              (prot.bbRoundKernel P₀ hP₀_nn hP₀_sum hε (fun _ => P) (fun _ => hP_nn) (fun _ => hP_sum) t))
              (U ×ˢ Set.univ.pi B) := by
        intro U hU B hB
        -- Evaluate RHS using hprod_lik at round t + marginal consistency!
        have hRHS :
            ((prot.prefixLaw t ht_le P) ⊗ₘ
              (prot.bbRoundKernel P₀ hP₀_nn hP₀_sum hε (fun _ => P) (fun _ => hP_nn) (fun _ => hP_sum) t))
              (U ×ˢ Set.univ.pi B) =
            ∫⁻ z in U, (∏ i : Fin n,
              ∫⁻ zi' in B i, ENNReal.ofReal (∑ xi : 𝒳, P xi * prot.cStep P₀ ε t ht i (z, zi') xi)
                ∂(prot.p0StepKernel P₀ hP₀_nn hP₀_sum t ht i z))
              ∂(prot.prefixLaw t ht_le P₀) := by
          have hdens_m : Measurable (fun z : Fin t → Fin n → 𝒵 =>
              ∏ i : Fin n, ENNReal.ofReal (∑ xi : 𝒳, P xi * prot.aPostRaw P₀ t ht_le i z xi)) :=
            Finset.measurable_prod _ fun i _ =>
              (Finset.measurable_sum _ fun xi _ =>
                measurable_const.mul (prot.aPostRaw_measurable P₀ t ht_le i xi)).ennreal_ofReal
          rw [Measure.compProd_apply_prod hU (MeasurableSet.univ_pi hB), hprod_lik t ht_le,
              setLIntegral_withDensity_eq_setLIntegral_mul _ hdens_m
                (Kernel.measurable_coe _ (MeasurableSet.univ_pi hB)) hU]
          -- On prefixLaw t P₀-a.e. z, ∑ xi, P xi * aPostRaw z xi = ∫ ∑ xi, P xi * cStep (z, zi') xi dp0!
          have hα_ae : ∀ᵐ z ∂(prot.prefixLaw t ht_le P₀), ∀ i : Fin n,
              (∑ xi : 𝒳, P xi * prot.aPostRaw P₀ t ht_le i z xi) =
                ∫ zi', (∑ xi : 𝒳, P xi * prot.cStep P₀ ε t ht i (z, zi') xi)
                  ∂(prot.p0StepKernel P₀ hP₀_nn hP₀_sum t ht i z) := by
            refine ae_all_iff.mpr fun i => ?_
            filter_upwards [ae_all_iff.mpr (hcStep_ae_and_marg t ht i).2] with z hz
            have hint : ∀ xi : 𝒳, Integrable (fun zi' => P xi * prot.cStep P₀ ε t ht i (z, zi') xi)
                (prot.p0StepKernel P₀ hP₀_nn hP₀_sum t ht i z) := fun xi =>
              (Integrable.of_bound
                ((prot.cStep_measurable P₀ ε t ht i xi).comp measurable_prodMk_left).aestronglyMeasurable
                (Real.exp ε) (ae_of_all _ fun zi' => by
                  dsimp only [Function.comp_apply]
                  rw [Real.norm_eq_abs, abs_of_nonneg (le_trans (Real.exp_pos _).le
                    (prot.cStep_bounds P₀ hε t ht i (z, zi') xi).1)]
                  exact (prot.cStep_bounds P₀ hε t ht i (z, zi') xi).2)).const_mul _
            rw [integral_finset_sum_local _ Finset.univ fun xi _ => hint xi]
            refine Finset.sum_congr rfl fun xi _ => ?_
            rw [integral_const_mul, hz xi]
          refine setLIntegral_congr_fun_ae hU (hα_ae.mono fun z hz _ => ?_)
          have ht_lt : t < k := ht
          have : ∀ i : Fin n, IsProbabilityMeasure
              ((prot.bbUserKernel P₀ hP₀_nn hP₀_sum ε P t ht_lt i) z) := fun i =>
            (prot.isMarkovKernel_bbUserKernel P₀ hP₀_nn hP₀_sum hε hP_nn hP_sum t ht_lt i).isProbabilityMeasure z
          simp only [bbRoundKernel, ht_lt, ↓reduceDIte, piKernel_apply, Pi.mul_apply]
          rw [Measure.pi_pi, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [prot.bbUserKernel_apply, withDensity_apply _ (hB i), hz i]
          let α_i : ℝ := ∫ zi', (∑ xi : 𝒳, P xi * prot.cStep P₀ ε t ht i (z, zi') xi)
            ∂(prot.p0StepKernel P₀ hP₀_nn hP₀_sum t ht i z)
          have hα_pos : 0 < α_i := by
            have hγ_ge : ∀ zi', Real.exp (-ε) ≤ ∑ xi : 𝒳, P xi * prot.cStep P₀ ε t ht i (z, zi') xi := fun zi' => by
              calc Real.exp (-ε) = ∑ xi, P xi * Real.exp (-ε) := by rw [← Finset.sum_mul, hP_sum, one_mul]
                _ ≤ _ := Finset.sum_le_sum fun xi _ =>
                    mul_le_mul_of_nonneg_left (prot.cStep_bounds P₀ hε t ht i (z, zi') xi).1 (hP_nn xi)
            have hint : Integrable (fun zi' => ∑ xi : 𝒳, P xi * prot.cStep P₀ ε t ht i (z, zi') xi)
                (prot.p0StepKernel P₀ hP₀_nn hP₀_sum t ht i z) :=
              Integrable.of_bound
                (Finset.measurable_sum _ fun xi _ =>
                  measurable_const.mul ((prot.cStep_measurable P₀ ε t ht i xi).comp measurable_prodMk_left)).aestronglyMeasurable
                (Real.exp ε) (ae_of_all _ fun zi' => by
                  rw [Real.norm_eq_abs, abs_of_nonneg (le_trans (Real.exp_pos _).le (hγ_ge zi'))]
                  calc _ ≤ ∑ xi, P xi * Real.exp ε := Finset.sum_le_sum fun xi _ =>
                        mul_le_mul_of_nonneg_left (prot.cStep_bounds P₀ hε t ht i (z, zi') xi).2 (hP_nn xi)
                    _ = Real.exp ε := by rw [← Finset.sum_mul, hP_sum, one_mul])
            exact lt_of_lt_of_le (Real.exp_pos (-ε)) <|
              (by simp : Real.exp (-ε) = ∫ _zi', Real.exp (-ε) ∂(prot.p0StepKernel P₀ hP₀_nn hP₀_sum t ht i z)).trans_le
                (integral_mono (integrable_const _) hint hγ_ge)
          have hm_div : Measurable (fun a : 𝒵 =>
              ENNReal.ofReal ((∑ xi : 𝒳, P xi * prot.cStep P₀ ε t ht i (z, a) xi) / α_i)) :=
            ((Finset.measurable_sum _ fun xi _ =>
              measurable_const.mul ((prot.cStep_measurable P₀ ε t ht i xi).comp measurable_prodMk_left)).div_const _).ennreal_ofReal
          rw [← lintegral_const_mul _ hm_div]
          refine setLIntegral_congr_fun (hB i) fun zi' _ => ?_
          rw [← ENNReal.ofReal_mul hα_pos.le, mul_div_cancel₀ _ hα_pos.ne']
        -- Evaluate LHS directly via `hstep_factor_all` + `hstepX_eq` + `hcStep_ae_and_marg`!
        have hLHS :
            ((prot.prefixLaw (t + 1) ht P).map measurableEquivFinSnoc.symm) (U ×ˢ Set.univ.pi B) =
            ∫⁻ z in U, (∏ i : Fin n,
              ∫⁻ zi' in B i, ENNReal.ofReal (∑ xi : 𝒳, P xi * prot.cStep P₀ ε t ht i (z, zi') xi)
                ∂(prot.p0StepKernel P₀ hP₀_nn hP₀_sum t ht i z))
              ∂(prot.prefixLaw t ht_le P₀) := by
          let F_rect : Set (Fin (t + 1) → Fin n → 𝒵) :=
            measurableEquivFinSnoc.symm ⁻¹' (U ×ˢ Set.univ.pi B)
          have hF_rect_m : MeasurableSet F_rect :=
            measurableEquivFinSnoc.symm.measurable (hU.prod (MeasurableSet.univ_pi hB))
          have hpre_F : measurableEquivFinSnoc ⁻¹' F_rect = U ×ˢ Set.univ.pi B := by
            ext p; simp [F_rect]
          have hL1 : ((prot.prefixLaw (t + 1) ht P).map measurableEquivFinSnoc.symm) (U ×ˢ Set.univ.pi B) =
              ∑ x : Fin n → 𝒳, (∏ i : Fin n, ENNReal.ofReal (P (x i) / P₀ (x i))) *
                ∫⁻ xr in Z (t + 1) ht ⁻¹' F_rect,
                  (∏ i : Fin n, ({y : 𝒳 × ℛ | y.1 = x i}).indicator 1 (xr i)) ∂Prob₀ := by
            rw [Measure.map_apply measurableEquivFinSnoc.symm.measurable (hU.prod (MeasurableSet.univ_pi hB)),
                prefixLaw, channelMix_apply]
            refine Finset.sum_congr rfl fun x _ => ?_
            have hg_m : Measurable (fun xr : Fin n → 𝒳 × ℛ =>
                (Z (t + 1) ht ⁻¹' F_rect).indicator
                  (fun xr => ∏ i : Fin n, ({y : 𝒳 × ℛ | y.1 = x i}).indicator (1 : 𝒳 × ℛ → ℝ≥0∞) (xr i)) xr) :=
              (Finset.measurable_prod _ fun i _ =>
                (measurable_const.indicator
                  (measurable_fst (MeasurableSet.of_discrete (s := {x i})))).comp (measurable_pi_apply i)).indicator
                ((hZ_m (t + 1) ht) hF_rect_m)
            rw [← lintegral_indicator ((hZ_m (t + 1) ht) hF_rect_m), hProb₀_lintegral _ hg_m]
            rw [Finset.sum_eq_single x]
            · have hprod_cancel : (∏ i : Fin n, ENNReal.ofReal (P (x i) / P₀ (x i))) *
                  ENNReal.ofReal (∏ i : Fin n, P₀ (x i)) = ENNReal.ofReal (∏ i : Fin n, P (x i)) := by
                rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => hP₀_nn (x i)),
                    ENNReal.ofReal_prod_of_nonneg (fun i _ => hP_nn (x i)), ← Finset.prod_mul_distrib]
                refine Finset.prod_congr rfl fun i _ => ?_
                rw [← ENNReal.ofReal_mul (div_nonneg (hP_nn (x i)) (hP₀_pos (x i)).le),
                    div_mul_cancel₀ _ (hP₀_pos (x i)).ne']
              rw [← mul_assoc, hprod_cancel]
              congr 1
              have hind : (fun r : Fin n → ℛ =>
                  (Z (t + 1) ht ⁻¹' F_rect).indicator
                    (fun xr => ∏ i : Fin n, ({y : 𝒳 × ℛ | y.1 = x i}).indicator (1 : 𝒳 × ℛ → ℝ≥0∞) (xr i))
                    (fun j => (x j, r j))) =
                  (prot.execPrefix (t + 1) ht x ⁻¹' F_rect).indicator 1 := by
                funext r; by_cases hr : prot.execPrefix (t + 1) ht x r ∈ F_rect <;> simp [Z, hr]
              rw [hind, lintegral_indicator_one ((prot.execPrefix_measurable (t + 1) ht x) hF_rect_m),
                  prefixMeasure, Measure.map_apply (prot.execPrefix_measurable (t + 1) ht x) hF_rect_m]
            · intro y _ hyx
              have hne : ∃ i, y i ≠ x i := by
                by_contra hall; push Not at hall; exact hyx (funext hall)
              obtain ⟨i₀, hi₀⟩ := hne
              have h0 : ∀ r : Fin n → ℛ,
                  (Z (t + 1) ht ⁻¹' F_rect).indicator
                    (fun xr => ∏ i : Fin n, ({y' : 𝒳 × ℛ | y'.1 = x i}).indicator (1 : 𝒳 × ℛ → ℝ≥0∞) (xr i))
                    (fun j => (y j, r j)) = 0 := fun r => by
                by_cases hr : prot.execPrefix (t + 1) ht y r ∈ F_rect
                · simp only [Set.mem_preimage, Z, hr, Set.indicator_of_mem]
                  exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
                · simp [Z, hr]
              rw [lintegral_congr h0, lintegral_zero, mul_zero]
            · intro h; exact absurd (Finset.mem_univ _) h
          -- Apply `hstep_factor_all t ht` to each `x : Fin n → 𝒳`!
          have hproj_i : ∀ i : Fin n,
              μStep0.map (fun p => (p.1, p.2 i)) = prot.jointStepMeasure P₀ t ht i := by
            intro i
            rw [← prot.compProd_prefixLaw_p0StepKernel P₀ hP₀_nn hP₀_sum t ht i]
            ext S hS
            have hm_i : Measurable (fun p : (Fin t → Fin n → 𝒵) × (Fin n → 𝒵) => (p.1, p.2 i)) :=
              measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
            rw [Measure.map_apply hm_i hS,
                Measure.compProd_apply (hm_i hS),
                Measure.compProd_apply hS]
            refine lintegral_congr fun z => ?_
            simp only [piKernel_apply]
            have hpre : Prod.mk z ⁻¹' ((fun p : (Fin t → Fin n → 𝒵) × (Fin n → 𝒵) => (p.1, p.2 i)) ⁻¹' S) =
                (fun w : Fin n → 𝒵 => w i) ⁻¹' (Prod.mk z ⁻¹' S) := rfl
            rw [hpre, ← Measure.map_apply (measurable_pi_apply i) (measurable_prodMk_left hS),
                Measure.pi_map_eval]
            simp
          have hterm_x : ∀ x : Fin n → 𝒳,
              (∏ i : Fin n, ENNReal.ofReal (P (x i) / P₀ (x i))) *
                ∫⁻ xr in Z (t + 1) ht ⁻¹' F_rect,
                  (∏ i : Fin n, ({y : 𝒳 × ℛ | y.1 = x i}).indicator 1 (xr i)) ∂Prob₀ =
              ∫⁻ z in U, (∏ i : Fin n,
                ∫⁻ zi' in B i, ENNReal.ofReal (P (x i) * prot.cStep P₀ ε t ht i (z, zi') (x i))
                  ∂(prot.p0StepKernel P₀ hP₀_nn hP₀_sum t ht i z))
                ∂(prot.prefixLaw t ht_le P₀) := by
            intro x
            rw [hstep_factor_all t ht (fun i => {y : 𝒳 × ℛ | y.1 = x i})
                  (fun i => measurable_fst (MeasurableSet.of_discrete (s := {x i}))) F_rect hF_rect_m,
                hpre_F]
            simp_rw [hstepX_eq t ht]
            have hprod_m : Measurable (fun p : (Fin t → Fin n → 𝒵) × (Fin n → 𝒵) =>
                ∏ i : Fin n, (prot.jointStepXMeasure P₀ t ht i (x i)).rnDeriv
                  (prot.jointStepMeasure P₀ t ht i) (p.1, p.2 i)) :=
              Finset.measurable_prod _ fun i _ =>
                (Measure.measurable_rnDeriv _ _).comp
                  (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
            rw [← lintegral_const_mul _ hprod_m]
            have hae_x : ∀ᵐ p ∂μStep0,
                (∏ i : Fin n, ENNReal.ofReal (P (x i) / P₀ (x i))) *
                  (∏ i : Fin n, (prot.jointStepXMeasure P₀ t ht i (x i)).rnDeriv
                    (prot.jointStepMeasure P₀ t ht i) (p.1, p.2 i)) =
                ∏ i : Fin n, ENNReal.ofReal (P (x i) * prot.cStep P₀ ε t ht i (p.1, p.2 i) (x i)) := by
              have hi_ae : ∀ i : Fin n, ∀ᵐ p ∂μStep0,
                  ENNReal.ofReal (P (x i) / P₀ (x i)) *
                    (prot.jointStepXMeasure P₀ t ht i (x i)).rnDeriv
                      (prot.jointStepMeasure P₀ t ht i) (p.1, p.2 i) =
                  ENNReal.ofReal (P (x i) * prot.cStep P₀ ε t ht i (p.1, p.2 i) (x i)) := by
                intro i
                have : IsFiniteMeasure (prot.jointStepXMeasure P₀ t ht i (x i)) := hstepX_fin t ht i (x i)
                have : IsProbabilityMeasure (prot.jointStepMeasure P₀ t ht i) :=
                  prot.isProbabilityMeasure_jointStepMeasure hP₀_nn hP₀_sum t ht i
                have hm_i : Measurable (fun p : (Fin t → Fin n → 𝒵) × (Fin n → 𝒵) => (p.1, p.2 i)) :=
                  measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
                have hbase : ∀ᵐ q ∂(prot.jointStepMeasure P₀ t ht i),
                    ENNReal.ofReal (P (x i) / P₀ (x i)) *
                      (prot.jointStepXMeasure P₀ t ht i (x i)).rnDeriv
                        (prot.jointStepMeasure P₀ t ht i) q =
                    ENNReal.ofReal (P (x i) * prot.cStep P₀ ε t ht i q (x i)) := by
                  filter_upwards [(hcStep_ae_and_marg t ht i).1 (x i),
                      Measure.rnDeriv_lt_top (prot.jointStepXMeasure P₀ t ht i (x i))
                        (prot.jointStepMeasure P₀ t ht i)] with q hq hlt
                  rw [hq, ← ENNReal.ofReal_toReal hlt.ne,
                      ← ENNReal.ofReal_mul (div_nonneg (hP_nn (x i)) (hP₀_pos (x i)).le)]
                  congr 1; unfold cStepRaw; ring
                have hbase' : ∀ᵐ q ∂(μStep0.map (fun p => (p.1, p.2 i))),
                    ENNReal.ofReal (P (x i) / P₀ (x i)) *
                      (prot.jointStepXMeasure P₀ t ht i (x i)).rnDeriv
                        (prot.jointStepMeasure P₀ t ht i) q =
                    ENNReal.ofReal (P (x i) * prot.cStep P₀ ε t ht i q (x i)) := by
                  rw [hproj_i i]; exact hbase
                exact ae_of_ae_map hm_i.aemeasurable hbase'
              exact (ae_all_iff.mpr hi_ae).mono fun p hp => by
                rw [← Finset.prod_mul_distrib]
                exact Finset.prod_congr rfl fun i _ => hp i
            rw [setLIntegral_congr_fun_ae (hU.prod (MeasurableSet.univ_pi hB)) (hae_x.mono fun p hp _ => hp)]
            have hprod_c_m : Measurable (fun p : (Fin t → Fin n → 𝒵) × (Fin n → 𝒵) =>
                ∏ i : Fin n, ENNReal.ofReal (P (x i) * prot.cStep P₀ ε t ht i (p.1, p.2 i) (x i))) :=
              Finset.measurable_prod _ fun i _ =>
                (measurable_const.mul ((prot.cStep_measurable P₀ ε t ht i (x i)).comp
                  (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))).ennreal_ofReal
            rw [Measure.setLIntegral_compProd hprod_c_m hU (MeasurableSet.univ_pi hB)]
            refine setLIntegral_congr_fun hU fun z _ => ?_
            simp only [piKernel_apply]
            rw [← lintegral_indicator (MeasurableSet.univ_pi hB)]
            have hind : (Set.univ.pi B).indicator (fun w : Fin n → 𝒵 =>
                  ∏ i : Fin n, ENNReal.ofReal (P (x i) * prot.cStep P₀ ε t ht i (z, w i) (x i))) =
                fun w => ∏ i : Fin n, (B i).indicator
                  (fun zi' => ENNReal.ofReal (P (x i) * prot.cStep P₀ ε t ht i (z, zi') (x i))) (w i) := by
              funext w
              by_cases hw : ∀ i, w i ∈ B i
              · simp only [Set.mem_univ_pi, hw, implies_true, Set.indicator_of_mem]
              · simp only [Set.mem_univ_pi, hw, not_false_eq_true, Set.indicator_of_notMem]
                push Not at hw
                obtain ⟨i₀, hi₀⟩ := hw
                exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)).symm
            rw [hind, lintegral_pi_prod_fin (fun i => prot.p0StepKernel P₀ hP₀_nn hP₀_sum t ht i z)
                  (f := fun i zi' => (B i).indicator
                    (fun w => ENNReal.ofReal (P (x i) * prot.cStep P₀ ε t ht i (z, w) (x i))) zi')
                  fun i => ((measurable_const.mul ((prot.cStep_measurable P₀ ε t ht i (x i)).comp
                    measurable_prodMk_left)).ennreal_ofReal).indicator (hB i)]
            exact Finset.prod_congr rfl fun i _ => lintegral_indicator (hB i) _
          rw [hL1]
          simp_rw [hterm_x]
          have hinner_m : ∀ (i : Fin n) (xi : 𝒳),
              Measurable (fun z : Fin t → Fin n → 𝒵 =>
                ∫⁻ zi' in B i, ENNReal.ofReal (P xi * prot.cStep P₀ ε t ht i (z, zi') xi)
                  ∂(prot.p0StepKernel P₀ hP₀_nn hP₀_sum t ht i z)) := fun i xi => by
            have hrew : (fun z => ∫⁻ zi' in B i, ENNReal.ofReal (P xi * prot.cStep P₀ ε t ht i (z, zi') xi)
                  ∂(prot.p0StepKernel P₀ hP₀_nn hP₀_sum t ht i z)) =
                fun z => ∫⁻ zi', (B i).indicator
                  (fun zi' => ENNReal.ofReal (P xi * prot.cStep P₀ ε t ht i (z, zi') xi)) zi'
                  ∂(prot.p0StepKernel P₀ hP₀_nn hP₀_sum t ht i z) := by
              funext z; exact (lintegral_indicator (hB i) _).symm
            rw [hrew]
            refine Measurable.lintegral_kernel_prod_right
              (κ := prot.p0StepKernel P₀ hP₀_nn hP₀_sum t ht i) ?_
            have hrew2 : Function.uncurry (fun z zi' => (B i).indicator
                (fun zi' => ENNReal.ofReal (P xi * prot.cStep P₀ ε t ht i (z, zi') xi)) zi') =
                (Set.univ ×ˢ B i).indicator (fun p => ENNReal.ofReal (P xi * prot.cStep P₀ ε t ht i p xi)) := by
              funext ⟨z, zi'⟩; by_cases hzi : zi' ∈ B i <;> simp [hzi]
            rw [hrew2]
            exact ((measurable_const.mul (prot.cStep_measurable P₀ ε t ht i xi)).ennreal_ofReal).indicator
              (MeasurableSet.univ.prod (hB i))
          rw [← lintegral_finset_sum_local ((prot.prefixLaw t ht_le P₀).restrict U) Finset.univ fun x _ =>
            Finset.measurable_prod _ fun i _ => hinner_m i (x i)]
          refine setLIntegral_congr_fun hU fun z _ => ?_
          rw [← Fintype.prod_sum (fun i xi => ∫⁻ zi' in B i,
            ENNReal.ofReal (P xi * prot.cStep P₀ ε t ht i (z, zi') xi)
              ∂(prot.p0StepKernel P₀ hP₀_nn hP₀_sum t ht i z))]
          refine Finset.prod_congr rfl fun i _ => ?_
          have hm_xi : ∀ xi : 𝒳, Measurable (fun zi' : 𝒵 =>
              ENNReal.ofReal (P xi * prot.cStep P₀ ε t ht i (z, zi') xi)) := fun xi =>
            (measurable_const.mul ((prot.cStep_measurable P₀ ε t ht i xi).comp
              measurable_prodMk_left)).ennreal_ofReal
          rw [← lintegral_finset_sum_local ((prot.p0StepKernel P₀ hP₀_nn hP₀_sum t ht i z).restrict (B i))
                Finset.univ fun xi _ => hm_xi xi]
          refine setLIntegral_congr_fun (hB i) fun zi' _ => ?_
          rw [ENNReal.ofReal_sum_of_nonneg fun xi _ =>
            mul_nonneg (hP_nn xi) (le_trans (Real.exp_pos _).le (prot.cStep_bounds P₀ hε t ht i (z, zi') xi).1)]
        rw [hLHS, hRHS]
      -- Extend from rectangles `U ×ˢ Set.univ.pi B` to all measurable sets via Measure.ext_prod + π-λ!
      have : IsProbabilityMeasure ((prot.prefixLaw (t + 1) ht P).map measurableEquivFinSnoc.symm) :=
        ⟨by rw [Measure.map_apply measurableEquivFinSnoc.symm.measurable MeasurableSet.univ]; simp⟩
      refine Measure.ext_prod fun {U V} hU hV => ?_
      let ν1 : Measure (Fin n → 𝒵) :=
        (((prot.prefixLaw (t + 1) ht P).map measurableEquivFinSnoc.symm).restrict (U ×ˢ Set.univ)).snd
      let ν2 : Measure (Fin n → 𝒵) :=
        (((prot.prefixLaw t ht_le P) ⊗ₘ
          (prot.bbRoundKernel P₀ hP₀_nn hP₀_sum hε (fun _ => P) (fun _ => hP_nn) (fun _ => hP_sum) t)).restrict
          (U ×ˢ Set.univ)).snd
      have h1_ev : ∀ W, MeasurableSet W →
          ((prot.prefixLaw (t + 1) ht P).map measurableEquivFinSnoc.symm) (U ×ˢ W) = ν1 W := fun W hW => by
        rw [Measure.snd_apply hW, Measure.restrict_apply (measurable_snd hW)]
        congr 1; ext ⟨z, w⟩; simp [and_comm]
      have h2_ev : ∀ W, MeasurableSet W →
          ((prot.prefixLaw t ht_le P) ⊗ₘ
            (prot.bbRoundKernel P₀ hP₀_nn hP₀_sum hε (fun _ => P) (fun _ => hP_nn) (fun _ => hP_sum) t))
            (U ×ˢ W) = ν2 W := fun W hW => by
        rw [Measure.snd_apply hW, Measure.restrict_apply (measurable_snd hW)]
        congr 1; ext ⟨z, w⟩; simp [and_comm]
      rw [h1_ev V hV, h2_ev V hV]
      suffices ν1 = ν2 by rw [this]
      have hpi_gen : (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)) =
          MeasurableSpace.generateFrom {u | ∃ B : Fin n → Set 𝒵, (∀ i, MeasurableSet (B i)) ∧ u = Set.univ.pi B} := by
        rw [← generateFrom_pi]; congr 1; ext t; simp [eq_comm]
      have hisPi : IsPiSystem {u : Set (Fin n → 𝒵) |
          ∃ B : Fin n → Set 𝒵, (∀ i, MeasurableSet (B i)) ∧ u = Set.univ.pi B} := by
        rintro _ ⟨B₁, hB₁, rfl⟩ _ ⟨B₂, hB₂, rfl⟩ _
        refine ⟨fun i => B₁ i ∩ B₂ i, fun i => (hB₁ i).inter (hB₂ i), ?_⟩
        ext w; simp [forall_and]
      have huniv : ν1 Set.univ = ν2 Set.univ := by
        have hpu : Set.univ.pi (fun _ : Fin n => (Set.univ : Set 𝒵)) = Set.univ := by ext _; simp
        rw [← h1_ev Set.univ MeasurableSet.univ, ← h2_ev Set.univ MeasurableSet.univ, ← hpu]
        exact hrect U hU (fun _ => Set.univ) (fun _ => MeasurableSet.univ)
      have hν1_fin : ν1 Set.univ ≠ ⊤ := by
        rw [← h1_ev Set.univ MeasurableSet.univ]; exact measure_ne_top _ _
      ext W hW
      refine MeasurableSpace.induction_on_inter hpi_gen hisPi ?_ ?_ ?_ ?_ W hW
      · simp
      · rintro _ ⟨B, hB, rfl⟩
        rw [← h1_ev _ (MeasurableSet.univ_pi hB), ← h2_ev _ (MeasurableSet.univ_pi hB)]
        exact hrect U hU B hB
      · intro W' hW' ihW
        rw [measure_compl hW' (ne_top_of_le_ne_top hν1_fin (measure_mono (Set.subset_univ W'))),
            measure_compl hW' (ne_top_of_le_ne_top (huniv ▸ hν1_fin) (measure_mono (Set.subset_univ W'))),
            huniv, ihW]
      · intro f hdisj_f hf_m ihf
        rw [measure_iUnion hdisj_f hf_m, measure_iUnion hdisj_f hf_m]
        exact tsum_congr ihf
  have heq_full : prot.transcriptLaw P = prot.prefixLaw k le_rfl P := rfl
  rw [heq_full]
  exact hpref k le_rfl

end StandardBorelDisintegration

end BlackboardProtocol

/-- **Definition 1.1: $k$-Round Sequentially Interactive LDP Protocol** on an arbitrary measurable
(in particular standard Borel) message space `𝒵`, with measurable adaptive pairwise-disjoint
batches `S_t(z^{(< t)}) ⊆ Fin n`, inactive dummy symbol `bot : 𝒵`, and local Markov kernels
`Q t i · x : Kernel (Fin t → Fin n → 𝒵) 𝒵`. -/
structure SeqLDPProtocol (n k : ℕ) (𝒳 𝒵 : Type*) [MeasurableSpace 𝒵] where
  /-- Fixed dummy symbol emitted by inactive users `i ∉ batch t h`. -/
  bot : 𝒵
  /-- Adaptively chosen active batch `S_t(h) ⊆ Fin n` at round `t : Fin k`. -/
  batch : ∀ t : Fin k, (Fin t.val → Fin n → 𝒵) → Finset (Fin n)
  /-- Measurability of adaptive batch membership `{h | i ∈ S_t(h)}`. -/
  hbatch_meas : ∀ (t : Fin k) (i : Fin n), MeasurableSet {h : Fin t.val → Fin n → 𝒵 | i ∈ batch t h}
  /-- Pairwise disjointness of batches along every full transcript `z`. -/
  hdisj : ∀ (z : Fin k → Fin n → 𝒵) (t₁ t₂ : Fin k), t₁ ≠ t₂ →
    Disjoint (batch t₁ (transcriptPrefix t₁.val (le_of_lt t₁.isLt) z))
             (batch t₂ (transcriptPrefix t₂.val (le_of_lt t₂.isLt) z))
  /-- Local channel for active user `i` at round `t` given history `h`. -/
  Q : ∀ t : Fin k, Fin n → (Fin t.val → Fin n → 𝒵) → 𝒳 → Measure 𝒵
  /-- Each local channel is a Markov kernel in the history `h`. -/
  hQ_meas : ∀ t i x, Measurable (fun h => Q t i h x)
  /-- Each local channel outputs probability measures. -/
  hQ_prob : ∀ t i h x, IsProbabilityMeasure (Q t i h x)

namespace SeqLDPProtocol

variable {n k : ℕ} {𝒳 𝒵 : Type*} [Fintype 𝒳] [MeasurableSpace 𝒵]

/-- Pure `ε`-LDP condition for a `k`-round sequential protocol (`Definition 1.1` with `δ = 0`). -/
def IsPureLDP (prot : SeqLDPProtocol n k 𝒳 𝒵) (ε : ℝ) : Prop :=
  ∀ t i h, PureDP (prot.Q t i h) (fun _ _ => True) ε

/-- Approximate `(ε, δ)`-LDP condition for a `k`-round sequential protocol (`Definition 1.1`). -/
def IsApproxLDP (prot : SeqLDPProtocol n k 𝒳 𝒵) (ε δ : ℝ) : Prop :=
  ∀ t i h, ApproxDP (prot.Q t i h) (fun _ _ => True) ε δ

omit [Fintype 𝒳] in
/-- Total active-user count along any full transcript `z` is at most `n` (even for adaptive batches!). -/
theorem sum_batch_card_le (prot : SeqLDPProtocol n k 𝒳 𝒵) (z : Fin k → Fin n → 𝒵) :
    ∑ t : Fin k, (prot.batch t (transcriptPrefix t.val (le_of_lt t.isLt) z)).card ≤ n := by
  classical
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin k)))
      (fun t => prot.batch t (transcriptPrefix t.val (le_of_lt t.isLt) z)) :=
    fun t₁ _ t₂ _ hne => prot.hdisj z t₁ t₂ hne
  rw [← Finset.card_biUnion hdisj]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

omit [Fintype 𝒳] in
/-- Measurability of the event `{h | batch t h = B}` for any subset `B : Finset (Fin n)`. -/
lemma measurableSet_batch_eq (prot : SeqLDPProtocol n k 𝒳 𝒵) (t : Fin k) (B : Finset (Fin n)) :
    MeasurableSet {h : Fin t.val → Fin n → 𝒵 | prot.batch t h = B} := by
  have hset : {h : Fin t.val → Fin n → 𝒵 | prot.batch t h = B} =
      (⋂ i : Fin n, if i ∈ B then {h | i ∈ prot.batch t h} else {h | i ∈ prot.batch t h}ᶜ) := by
    ext h
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro hEq i; split_ifs with hi <;> simp [hEq, hi]
    · intro hall
      ext i
      have hi := hall i
      by_cases hB : i ∈ B
      · simp only [hB, ↓reduceIte, Set.mem_ofPred_eq] at hi
        exact ⟨fun _ => hB, fun _ => hi⟩
      · simp only [hB, ↓reduceIte, Set.mem_compl_iff, Set.mem_ofPred_eq] at hi
        exact ⟨fun hm => absurd hm hi, fun hm => absurd hm hB⟩
  rw [hset]
  refine MeasurableSet.iInter fun i => ?_
  split_ifs
  · exact prot.hbatch_meas t i
  · exact (prot.hbatch_meas t i).compl

omit [Fintype 𝒳] in
/-- Measurability of the round-`t` batch cardinality `h ↦ ((prot.batch t h).card : ℝ)`. -/
lemma measurable_batch_card (prot : SeqLDPProtocol n k 𝒳 𝒵) (t : Fin k) :
    Measurable (fun h : Fin t.val → Fin n → 𝒵 => ((prot.batch t h).card : ℝ)) := by
  have heq : (fun h : Fin t.val → Fin n → 𝒵 => ((prot.batch t h).card : ℝ)) =
      fun h => ∑ i : Fin n, if i ∈ prot.batch t h then (1 : ℝ) else 0 := by
    funext h
    rw [Finset.sum_boole]
    have hfilt : (Finset.univ.filter fun i : Fin n => i ∈ prot.batch t h) = prot.batch t h := by
      ext i; simp
    rw [hfilt]
  rw [heq]
  exact Finset.measurable_sum _ fun i _ =>
    Measurable.ite (prot.hbatch_meas t i) measurable_const measurable_const

omit [Fintype 𝒳] in
/-- Round-`t` Markov kernel for a fixed dataset `x : Fin n → 𝒳` on arbitrary measurable `𝒵`. -/
noncomputable def roundKernelData (prot : SeqLDPProtocol n k 𝒳 𝒵) (t : ℕ) (x : Fin n → 𝒳) :
    Kernel (Fin t → Fin n → 𝒵) (Fin n → 𝒵) :=
  if ht : t < k then
    @piKernel _ n (fun _ => 𝒵) _ _
      (fun i => Kernel.mk
        (fun h => if i ∈ prot.batch ⟨t, ht⟩ h then prot.Q ⟨t, ht⟩ i h (x i) else Measure.dirac prot.bot)
        (Measurable.ite (prot.hbatch_meas ⟨t, ht⟩ i) (prot.hQ_meas ⟨t, ht⟩ i (x i)) measurable_const))
      (fun i => ⟨fun h => by
        change IsProbabilityMeasure (if i ∈ prot.batch ⟨t, ht⟩ h then prot.Q ⟨t, ht⟩ i h (x i) else Measure.dirac prot.bot)
        split_ifs
        · exact prot.hQ_prob ⟨t, ht⟩ i h (x i)
        · infer_instance⟩)
  else
    Kernel.const _ (Measure.pi fun _ : Fin n => Measure.dirac prot.bot)

omit [Fintype 𝒳] in
instance instIsMarkovKernelRoundKernelData (prot : SeqLDPProtocol n k 𝒳 𝒵) (t : ℕ)
    (x : Fin n → 𝒳) : IsMarkovKernel (prot.roundKernelData t x) := by
  unfold roundKernelData
  split_ifs with ht
  · refine @instIsMarkovKernelPiKernel _ n (fun _ => 𝒵) _ _ _ (fun i => ⟨fun h => ?_⟩)
    change IsProbabilityMeasure (if i ∈ prot.batch ⟨t, ht⟩ h then prot.Q ⟨t, ht⟩ i h (x i) else Measure.dirac prot.bot)
    split_ifs
    · exact prot.hQ_prob ⟨t, ht⟩ i h (x i)
    · infer_instance
  · infer_instance

/-- Round-`t` Markov kernel under a sequence of i.i.d. data distributions `P_seq : ℕ → 𝒳 → ℝ`
on arbitrary measurable `𝒵` (falling back to `dirac prot.bot` if `P_seq t` is not a probability
distribution or `t ≥ k`). -/
noncomputable def roundKernelDist (prot : SeqLDPProtocol n k 𝒳 𝒵) (P_seq : ℕ → 𝒳 → ℝ) (t : ℕ) :
    Kernel (Fin t → Fin n → 𝒵) (Fin n → 𝒵) := by
  classical
  exact if ht : t < k then
    if hP : (∀ x, 0 ≤ P_seq t x) ∧ ∑ x, P_seq t x = 1 then
      @piKernel _ n (fun _ => 𝒵) _ _
        (fun i => Kernel.mk
          (fun h => if i ∈ prot.batch ⟨t, ht⟩ h then channelMix (P_seq t) (prot.Q ⟨t, ht⟩ i h) else Measure.dirac prot.bot)
          (Measurable.ite (prot.hbatch_meas ⟨t, ht⟩ i)
            (measurable_channelMix (P := P_seq t) (prot.Q ⟨t, ht⟩ i) (prot.hQ_meas ⟨t, ht⟩ i))
            measurable_const))
        (fun i => ⟨fun h => by
          change IsProbabilityMeasure (if i ∈ prot.batch ⟨t, ht⟩ h then channelMix (P_seq t) (prot.Q ⟨t, ht⟩ i h) else Measure.dirac prot.bot)
          split_ifs
          · have := prot.hQ_prob ⟨t, ht⟩ i h
            exact isProbabilityMeasure_channelMix hP.1 hP.2 _
          · infer_instance⟩)
    else
      Kernel.const _ (Measure.pi fun _ : Fin n => Measure.dirac prot.bot)
  else
    Kernel.const _ (Measure.pi fun _ : Fin n => Measure.dirac prot.bot)

instance instIsMarkovKernelRoundKernelDist (prot : SeqLDPProtocol n k 𝒳 𝒵)
    (P_seq : ℕ → 𝒳 → ℝ) (t : ℕ) :
    IsMarkovKernel (prot.roundKernelDist P_seq t) := by
  classical
  unfold roundKernelDist
  split_ifs with ht hP
  · refine @instIsMarkovKernelPiKernel _ n (fun _ => 𝒵) _ _ _ (fun i => ⟨fun h => ?_⟩)
    change IsProbabilityMeasure (if i ∈ prot.batch ⟨t, ht⟩ h then channelMix (P_seq t) (prot.Q ⟨t, ht⟩ i h) else Measure.dirac prot.bot)
    split_ifs
    · have := prot.hQ_prob ⟨t, ht⟩ i h
      exact isProbabilityMeasure_channelMix hP.1 hP.2 _
    · infer_instance
  · infer_instance
  · infer_instance

lemma roundKernelDist_apply (prot : SeqLDPProtocol n k 𝒳 𝒵)
    {P_seq : ℕ → 𝒳 → ℝ} {t : ℕ} (hP_nn : ∀ x, 0 ≤ P_seq t x) (hP_sum : ∑ x, P_seq t x = 1)
    (ht : t < k) (h : Fin t → Fin n → 𝒵) :
    prot.roundKernelDist P_seq t h =
      Measure.pi fun i : Fin n =>
        if i ∈ prot.batch ⟨t, ht⟩ h then channelMix (P_seq t) (prot.Q ⟨t, ht⟩ i h) else Measure.dirac prot.bot := by
  classical
  have hP : (∀ x, 0 ≤ P_seq t x) ∧ ∑ x, P_seq t x = 1 := ⟨hP_nn, hP_sum⟩
  simp [roundKernelDist, ht, hP]

lemma isMarkovKernel_roundKernelDist (prot : SeqLDPProtocol n k 𝒳 𝒵)
    {P_seq : ℕ → 𝒳 → ℝ} (_hP_nn : ∀ t x, 0 ≤ P_seq t x) (_hP_sum : ∀ t, ∑ x, P_seq t x = 1) (t : ℕ) :
    IsMarkovKernel (prot.roundKernelDist P_seq t) :=
  prot.instIsMarkovKernelRoundKernelDist P_seq t

omit [Fintype 𝒳] in
/-- Transcript law of a sequential protocol given a fixed dataset `x : Fin n → 𝒳`, defined
via `DPTheory.adaptivePi` of the fixed-dataset round kernels `roundKernelData`. -/
noncomputable def transcriptMeasureData (prot : SeqLDPProtocol n k 𝒳 𝒵) (x : Fin n → 𝒳) :
    Measure (Fin k → Fin n → 𝒵) :=
  adaptivePi (fun t _ => prot.roundKernelData t x) k ()

omit [Fintype 𝒳] in
instance instIsProbabilityMeasureTranscriptMeasureData (prot : SeqLDPProtocol n k 𝒳 𝒵)
    (x : Fin n → 𝒳) : IsProbabilityMeasure (prot.transcriptMeasureData x) :=
  @instIsProbabilityMeasureAdaptivePi _ _ _ _ (fun t _ => prot.instIsMarkovKernelRoundKernelData t x) k ()

/-- Transcript law of a sequential protocol under a sequence of round distributions `P_seq`,
defined directly via `DPTheory.adaptivePi` (used for progressive hybrids). -/
noncomputable def transcriptLawSeq (prot : SeqLDPProtocol n k 𝒳 𝒵) (P_seq : ℕ → 𝒳 → ℝ) :
    Measure (Fin k → Fin n → 𝒵) :=
  adaptivePi (fun t _ => prot.roundKernelDist P_seq t) k ()

instance instIsProbabilityMeasureTranscriptLawSeq (prot : SeqLDPProtocol n k 𝒳 𝒵)
    (P_seq : ℕ → 𝒳 → ℝ) : IsProbabilityMeasure (prot.transcriptLawSeq P_seq) :=
  @instIsProbabilityMeasureAdaptivePi _ _ _ _ (fun t _ => prot.instIsMarkovKernelRoundKernelDist P_seq t) k ()

/-- Transcript law of a sequential protocol under i.i.d. data `X ~ P^{⊗ n}`. -/
noncomputable def transcriptLaw (prot : SeqLDPProtocol n k 𝒳 𝒵) (P : 𝒳 → ℝ) :
    Measure (Fin k → Fin n → 𝒵) :=
  prot.transcriptLawSeq (fun _ => P)

instance instIsProbabilityMeasureTranscriptLaw (prot : SeqLDPProtocol n k 𝒳 𝒵) (P : 𝒳 → ℝ) :
    IsProbabilityMeasure (prot.transcriptLaw P) :=
  prot.instIsProbabilityMeasureTranscriptLawSeq (fun _ => P)

/-- **Sequential Data-Law Semantics Bridge** on arbitrary measurable message spaces `𝒵`:
Mixing the fixed-dataset transcript law `prot.transcriptMeasureData x` over i.i.d. user samples
`X ~ P^{⊗ n}` is IDENTICALLY EQUAL to `prot.transcriptLaw P`!
Because adaptive batches along every transcript are pairwise disjoint (`prot.hdisj`), on the
measurable event where users `U` have spoken before round `m` and users `B` speak in round `m`
(`Disjoint U B`), the prefix law depends only on `(x i)_{i ∈ U}` while the round-`m` kernel
depends only on `(x i)_{i ∈ B}`, so mixing over `P^{⊗ n}` factors round-by-round into
`roundKernelDist (fun _ => P)`. -/
theorem transcriptLaw_eq_channelMix_data (prot : SeqLDPProtocol n k 𝒳 𝒵)
    {P : 𝒳 → ℝ} (hP_nn : ∀ x, 0 ≤ P x) (hP_sum : ∑ x, P x = 1) :
    channelMix (fun x : Fin n → 𝒳 => ∏ i : Fin n, P (x i)) prot.transcriptMeasureData =
      prot.transcriptLaw P := by
  classical
  -- Set of users active strictly before round `m` along history `h : Fin m → Fin n → 𝒵`
  let usedBefore : ∀ (m : ℕ), m ≤ k → (Fin m → Fin n → 𝒵) → Finset (Fin n) :=
    fun m hm h => Finset.univ.biUnion fun s : Fin m =>
      prot.batch ⟨s.val, by omega⟩ (transcriptPrefix s.val (le_of_lt s.isLt) h)
  have hused_meas : ∀ (m : ℕ) (hm : m ≤ k) (U : Finset (Fin n)),
      MeasurableSet {h : Fin m → Fin n → 𝒵 | usedBefore m hm h = U} := by
    intro m hm U
    have hi_m : ∀ i : Fin n, MeasurableSet {h : Fin m → Fin n → 𝒵 | i ∈ usedBefore m hm h} := by
      intro i
      have hset : {h : Fin m → Fin n → 𝒵 | i ∈ usedBefore m hm h} =
          ⋃ s : Fin m, (transcriptPrefix s.val (le_of_lt s.isLt)) ⁻¹'
            {h' | i ∈ prot.batch ⟨s.val, by omega⟩ h'} := by
        ext h; simp [usedBefore]
      rw [hset]
      exact MeasurableSet.iUnion fun s =>
        (measurable_transcriptPrefix (le_of_lt s.isLt)) (prot.hbatch_meas ⟨s.val, by omega⟩ i)
    have hset : {h : Fin m → Fin n → 𝒵 | usedBefore m hm h = U} =
        ⋂ i : Fin n, if i ∈ U then {h | i ∈ usedBefore m hm h} else {h | i ∈ usedBefore m hm h}ᶜ := by
      ext h; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      constructor
      · intro hEq i; split_ifs with hi <;> simp [hEq, hi]
      · intro hall; ext i; have hi := hall i; by_cases hU : i ∈ U <;> simp [hU] at hi ⊢ <;> tauto
    rw [hset]
    exact MeasurableSet.iInter fun i => by split_ifs; exact hi_m i; exact (hi_m i).compl
  -- Pairwise disjointness between `usedBefore m hm h` and `batch ⟨m, hm⟩ h` for every prefix `h`
  have hdisj_pref : ∀ (m : ℕ) (hm : m < k) (h : Fin m → Fin n → 𝒵),
      Disjoint (usedBefore m (le_of_lt hm) h) (prot.batch ⟨m, hm⟩ h) := by
    intro m hm h
    -- Extend `h` to a full `k`-round transcript `z` using `prot.bot`
    let z : Fin k → Fin n → 𝒵 := fun s =>
      if hs : s.val < m then h ⟨s.val, hs⟩ else fun _ => prot.bot
    have hpref_m : transcriptPrefix m (le_of_lt hm) z = h := by
      ext s i; simp [transcriptPrefix, z, s.isLt]
    have hpref_s : ∀ s : Fin m,
        transcriptPrefix s.val (by omega) z = transcriptPrefix s.val (le_of_lt s.isLt) h := by
      intro s; ext a i
      have ha : a.val < m := lt_trans a.isLt s.isLt
      simp [transcriptPrefix, z, ha]
    rw [Finset.disjoint_biUnion_left]
    intro s _
    rw [← hpref_s s, ← hpref_m]
    exact prot.hdisj z ⟨s.val, by omega⟩ ⟨m, hm⟩ (fun hEq => by have := congrArg Fin.val hEq; dsimp at this; omega)
  -- Prefix dependence: if `x` and `y` agree on `U`, then `adaptivePi (roundKernelData · x) m ()` and
  -- `adaptivePi (roundKernelData · y) m ()` agree on `{h | usedBefore m hm h ⊆ U}`!
  have hdep_used : ∀ (m : ℕ) (hm : m ≤ k) (U : Finset (Fin n)) (x y : Fin n → 𝒳),
      (∀ i ∈ U, x i = y i) →
      ∀ (S : Set (Fin m → Fin n → 𝒵)), MeasurableSet S →
        S ⊆ {h | usedBefore m hm h ⊆ U} →
        adaptivePi (fun t _ => prot.roundKernelData t x) m () S =
        adaptivePi (fun t _ => prot.roundKernelData t y) m () S := by
    intro m
    induction m with
    | zero =>
      intro _ _ _ _ _ S _ _
      simp [adaptivePi]
    | succ m ih =>
      intro hm U x y hxy S hS hSub
      have hm_le : m ≤ k := Nat.le_of_succ_le hm
      change (((adaptivePi (fun t _ => prot.roundKernelData t x) m ()).compProd
        (prot.roundKernelData m x)).map measurableEquivFinSnoc) S =
        (((adaptivePi (fun t _ => prot.roundKernelData t y) m ()).compProd
        (prot.roundKernelData m y)).map measurableEquivFinSnoc) S
      rw [Measure.map_apply measurableEquivFinSnoc.measurable hS,
          Measure.map_apply measurableEquivFinSnoc.measurable hS,
          Measure.compProd_apply (measurableEquivFinSnoc.measurable hS),
          Measure.compProd_apply (measurableEquivFinSnoc.measurable hS)]
      -- On the support of the integrand, both `usedBefore m hm_le h ⊆ U` and `batch ⟨m, hm⟩ h ⊆ U`!
      let G : Set (Fin m → Fin n → 𝒵) :=
        {h | usedBefore m hm_le h ⊆ U ∧ prot.batch ⟨m, hm⟩ h ⊆ U}
      have hG_m : MeasurableSet G := by
        have h1 : MeasurableSet {h : Fin m → Fin n → 𝒵 | usedBefore m hm_le h ⊆ U} := by
          have heq : {h : Fin m → Fin n → 𝒵 | usedBefore m hm_le h ⊆ U} =
              ⋃ V ∈ (Finset.univ.filter fun V : Finset (Fin n) => V ⊆ U),
                {h | usedBefore m hm_le h = V} := by
            ext h; simp
          rw [heq]
          exact MeasurableSet.biUnion (Set.to_countable _) fun V _ => hused_meas m hm_le V
        have h2 : MeasurableSet {h : Fin m → Fin n → 𝒵 | prot.batch ⟨m, hm⟩ h ⊆ U} := by
          have heq : {h : Fin m → Fin n → 𝒵 | prot.batch ⟨m, hm⟩ h ⊆ U} =
              ⋃ V ∈ (Finset.univ.filter fun V : Finset (Fin n) => V ⊆ U),
                {h | prot.batch ⟨m, hm⟩ h = V} := by
            ext h; simp
          rw [heq]
          exact MeasurableSet.biUnion (Set.to_countable _) fun V _ =>
            prot.measurableSet_batch_eq ⟨m, hm⟩ V
        exact h1.inter h2
      -- Any `h ∉ G` has empty section `Prod.mk h ⁻¹' (snoc ⁻¹' S)`!
      have hsec_empty : ∀ h : Fin m → Fin n → 𝒵, h ∉ G →
          Prod.mk h ⁻¹' (measurableEquivFinSnoc ⁻¹' S) = ∅ := by
        intro h hnotG
        ext z_next
        simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        intro hmem
        apply hnotG
        have hsub' := hSub hmem
        simp only [Set.mem_ofPred_eq] at hsub'
        constructor
        · intro i hi
          apply hsub'
          simp only [usedBefore, Finset.mem_biUnion, Finset.mem_univ, true_and] at hi ⊢
          obtain ⟨s, hs⟩ := hi
          refine ⟨s.castSucc, ?_⟩
          have hpref : transcriptPrefix s.val (by omega) (measurableEquivFinSnoc (h, z_next)) =
              transcriptPrefix s.val (le_of_lt s.isLt) h := by
            ext a j
            change Fin.snoc (α := fun _ => Fin n → 𝒵) h z_next ⟨a.val, by omega⟩ j = h ⟨a.val, by omega⟩ j
            have ha : (⟨a.val, by omega⟩ : Fin (m + 1)) = (⟨a.val, by omega⟩ : Fin m).castSucc := rfl
            rw [ha, Fin.snoc_castSucc]
          simpa [hpref] using hs
        · intro i hi
          apply hsub'
          simp only [usedBefore, Finset.mem_biUnion, Finset.mem_univ, true_and]
          refine ⟨Fin.last m, ?_⟩
          have hpref : transcriptPrefix m (by omega) (measurableEquivFinSnoc (h, z_next)) = h := by
            ext a j
            change Fin.snoc (α := fun _ => Fin n → 𝒵) h z_next a.castSucc j = h a j
            rw [Fin.snoc_castSucc]
          simpa [hpref] using hi
      -- On `G`, `roundKernelData m x h = roundKernelData m y h`!
      have hk_eq : ∀ h ∈ G, prot.roundKernelData m x h = prot.roundKernelData m y h := by
        intro h hh
        have hm_lt : m < k := hm
        simp only [roundKernelData, hm_lt, ↓reduceDIte, piKernel_apply]
        congr 1; funext i
        change (if i ∈ prot.batch ⟨m, hm_lt⟩ h then prot.Q ⟨m, hm_lt⟩ i h (x i) else Measure.dirac prot.bot) =
          if i ∈ prot.batch ⟨m, hm_lt⟩ h then prot.Q ⟨m, hm_lt⟩ i h (y i) else Measure.dirac prot.bot
        split_ifs with hi
        · rw [hxy i (hh.2 hi)]
        · rfl
      -- Restrict both lintegrals to `G` and use `ih hm_le` (since `μ_x.restrict G = μ_y.restrict G`)!
      have hres_eq : (adaptivePi (fun t _ => prot.roundKernelData t x) m ()).restrict G =
          (adaptivePi (fun t _ => prot.roundKernelData t y) m ()).restrict G := by
        ext T hT
        rw [Measure.restrict_apply hT, Measure.restrict_apply hT]
        exact ih hm_le U x y hxy (T ∩ G) (hT.inter hG_m) fun h hh => hh.2.1
      have h1 : ∀ (w : Fin n → 𝒳),
          ∫⁻ h, prot.roundKernelData m w h (Prod.mk h ⁻¹' (measurableEquivFinSnoc ⁻¹' S))
            ∂(adaptivePi (fun t _ => prot.roundKernelData t w) m ()) =
          ∫⁻ h in G, prot.roundKernelData m w h (Prod.mk h ⁻¹' (measurableEquivFinSnoc ⁻¹' S))
            ∂(adaptivePi (fun t _ => prot.roundKernelData t w) m ()) := by
        intro w
        rw [← lintegral_indicator hG_m]
        refine lintegral_congr fun h => ?_
        by_cases hh : h ∈ G
        · simp [hh]
        · simp [hh, hsec_empty h hh]
      rw [h1 x, h1 y, hres_eq]
      exact setLIntegral_congr_fun hG_m fun h hh => by rw [hk_eq h hh]
  -- Induction on `m ≤ k`: `channelMix (P^{⊗ n}) (adaptivePi roundKernelData m) = adaptivePi (roundKernelDist P) m`!
  have hpref : ∀ (m : ℕ) (hm : m ≤ k),
      channelMix (fun x : Fin n → 𝒳 => ∏ i : Fin n, P (x i))
        (fun x => adaptivePi (fun t _ => prot.roundKernelData t x) m ()) =
      adaptivePi (fun t _ => prot.roundKernelDist (fun _ => P) t) m () := by
    intro m
    induction m with
    | zero =>
      intro _
      ext S _
      rw [channelMix_apply]
      simp_rw [adaptivePi]
      rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun x _ => Finset.prod_nonneg fun i _ => hP_nn (x i)),
          ← Fintype.prod_sum, Finset.prod_eq_one (fun _ _ => hP_sum), ENNReal.ofReal_one, one_mul]
    | succ m ih =>
      intro hm
      have hm_le : m ≤ k := Nat.le_of_succ_le hm
      ext S hS
      rw [channelMix_apply]
      change ∑ x : Fin n → 𝒳, ENNReal.ofReal (∏ i : Fin n, P (x i)) *
          (((adaptivePi (fun t _ => prot.roundKernelData t x) m ()).compProd
            (prot.roundKernelData m x)).map measurableEquivFinSnoc) S =
        (((adaptivePi (fun t _ => prot.roundKernelDist (fun _ => P) t) m ()).compProd
          (prot.roundKernelDist (fun _ => P) m)).map measurableEquivFinSnoc) S
      simp_rw [Measure.map_apply measurableEquivFinSnoc.measurable hS,
          Measure.compProd_apply (measurableEquivFinSnoc.measurable hS)]
      -- Partition `h : Fin m → Fin n → 𝒵` by `(U, B) = (usedBefore m hm_le h, batch ⟨m, hm⟩ h)`!
      let part : Finset (Fin n) × Finset (Fin n) → Set (Fin m → Fin n → 𝒵) := fun UB =>
        {h | usedBefore m hm_le h = UB.1 ∧ prot.batch ⟨m, hm⟩ h = UB.2}
      have hpart_m : ∀ UB, MeasurableSet (part UB) := fun UB =>
        (hused_meas m hm_le UB.1).inter (prot.measurableSet_batch_eq ⟨m, hm⟩ UB.2)
      have hpart_split : ∀ (μ : Measure (Fin m → Fin n → 𝒵)) (f : (Fin m → Fin n → 𝒵) → ℝ≥0∞),
          Measurable f →
          ∫⁻ h, f h ∂μ = ∑ UB : Finset (Fin n) × Finset (Fin n), ∫⁻ h in part UB, f h ∂μ := by
        intro μ f hf
        have hrew : f = fun h => ∑ UB : Finset (Fin n) × Finset (Fin n), (part UB).indicator f h := by
          funext h
          rw [Finset.sum_eq_single (usedBefore m hm_le h, prot.batch ⟨m, hm⟩ h)]
          · simp [part]
          · intro UB _ hne
            have hnot : h ∉ part UB := fun ⟨h1, h2⟩ => hne (Prod.ext h1.symm h2.symm)
            simp [hnot]
          · intro hc; exact absurd (Finset.mem_univ _) hc
        conv_lhs => rw [hrew]
        rw [lintegral_finset_sum_local μ Finset.univ fun UB _ => hf.indicator (hpart_m UB)]
        exact Finset.sum_congr rfl fun UB _ => lintegral_indicator (hpart_m UB) f
      have hf_data_m : ∀ x, Measurable (fun h =>
          prot.roundKernelData m x h (Prod.mk h ⁻¹' (measurableEquivFinSnoc ⁻¹' S))) := fun x =>
        Kernel.measurable_kernel_prodMk_left (measurableEquivFinSnoc.measurable hS)
      have hf_dist_m : Measurable (fun h =>
          prot.roundKernelDist (fun _ => P) m h (Prod.mk h ⁻¹' (measurableEquivFinSnoc ⁻¹' S))) :=
        Kernel.measurable_kernel_prodMk_left (measurableEquivFinSnoc.measurable hS)
      have hsplit_lhs : ∀ x : Fin n → 𝒳,
          ∫⁻ h, prot.roundKernelData m x h (Prod.mk h ⁻¹' (measurableEquivFinSnoc ⁻¹' S))
              ∂(adaptivePi (fun t _ => prot.roundKernelData t x) m ()) =
            ∑ UB : Finset (Fin n) × Finset (Fin n),
              ∫⁻ h in part UB, prot.roundKernelData m x h (Prod.mk h ⁻¹' (measurableEquivFinSnoc ⁻¹' S))
                ∂(adaptivePi (fun t _ => prot.roundKernelData t x) m ()) :=
        fun x => hpart_split _ _ (hf_data_m x)
      simp_rw [hsplit_lhs, Finset.mul_sum]
      rw [Finset.sum_comm, hpart_split _ _ hf_dist_m]
      refine Finset.sum_congr rfl fun ⟨U, B⟩ _ => ?_
      -- If `¬ Disjoint U B`, `part (U, B) = ∅`!
      by_cases hdisjUB : Disjoint U B
      · -- Pick an arbitrary default `x₀ : 𝒳` (if `𝒳` is empty, `∑ P = 0 ≠ 1`!)
        rcases isEmpty_or_nonempty 𝒳 with hEmp | hNe
        · have h1 : (∑ x : 𝒳, P x) = 0 := Finset.sum_eq_zero fun x => isEmptyElim x
          linarith
        obtain ⟨x₀⟩ := hNe
        -- Define projections `projU x i := if i ∈ U then x i else x₀` and `projB x i := if i ∈ B then x i else x₀`
        let projU : (Fin n → 𝒳) → (Fin n → 𝒳) := fun x i => if i ∈ U then x i else x₀
        let projB : (Fin n → 𝒳) → (Fin n → 𝒳) := fun x i => if i ∈ B then x i else x₀
        -- On `part (U, B)`: `adaptivePi m x` equals `adaptivePi m (projU x)`, and `roundKernelData m x h` equals `roundKernelData m (projB x) h`!
        have hres_U : ∀ x : Fin n → 𝒳,
            (adaptivePi (fun t _ => prot.roundKernelData t x) m ()).restrict (part (U, B)) =
            (adaptivePi (fun t _ => prot.roundKernelData t (projU x)) m ()).restrict (part (U, B)) := by
          intro x
          ext T hT
          rw [Measure.restrict_apply hT, Measure.restrict_apply hT]
          exact hdep_used m hm_le U x (projU x) (fun i hi => by simp [projU, hi])
            (T ∩ part (U, B)) (hT.inter (hpart_m (U, B))) (fun h hh => by simp only [Set.mem_ofPred_eq]; rw [hh.2.1])
        have hk_B : ∀ (x : Fin n → 𝒳) (h : Fin m → Fin n → 𝒵), h ∈ part (U, B) →
            prot.roundKernelData m x h = prot.roundKernelData m (projB x) h := by
          intro x h hh
          have hm_lt : m < k := hm
          simp only [roundKernelData, hm_lt, ↓reduceDIte, piKernel_apply]
          congr 1; funext i
          change (if i ∈ prot.batch ⟨m, hm_lt⟩ h then prot.Q ⟨m, hm_lt⟩ i h (x i) else Measure.dirac prot.bot) =
            if i ∈ prot.batch ⟨m, hm_lt⟩ h then prot.Q ⟨m, hm_lt⟩ i h (projB x i) else Measure.dirac prot.bot
          split_ifs with hi
          · have hB_eq : prot.batch ⟨m, hm_lt⟩ h = B := hh.2
            have hiB : i ∈ B := hB_eq ▸ hi
            simp [projB, hiB]
          · rfl
        have hLHS_rew :
            ∑ x : Fin n → 𝒳, ENNReal.ofReal (∏ i : Fin n, P (x i)) *
              ∫⁻ h in part (U, B),
                prot.roundKernelData m x h (Prod.mk h ⁻¹' (measurableEquivFinSnoc ⁻¹' S))
                ∂(adaptivePi (fun t _ => prot.roundKernelData t x) m ()) =
            ∑ x : Fin n → 𝒳, ENNReal.ofReal (∏ i : Fin n, P (x i)) *
              ∫⁻ h in part (U, B),
                prot.roundKernelData m (projB x) h (Prod.mk h ⁻¹' (measurableEquivFinSnoc ⁻¹' S))
                ∂(adaptivePi (fun t _ => prot.roundKernelData t (projU x)) m ()) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          congr 1
          rw [hres_U x]
          exact setLIntegral_congr_fun (hpart_m (U, B)) fun h hh => by rw [hk_B x h hh]
        rw [hLHS_rew]
        -- Key factorization: for any `h ∈ part (U, B)`, averaging `roundKernelData m (fun i => if i ∈ B then xB i else x₀) h`
        -- over `xB : B → 𝒳` with weight `∏ i ∈ B, P (xB i)` equals `roundKernelDist (fun _ => P) m h`!
        have hsum_apply : ∀ (T : Finset ({i : Fin n // i ∈ B} → 𝒳))
            (μ : ({i : Fin n // i ∈ B} → 𝒳) → Measure (Fin n → 𝒵)) (E : Set (Fin n → 𝒵)),
            (∑ a ∈ T, μ a) E = ∑ a ∈ T, μ a E := by
          intro T μ E
          induction T using Finset.induction_on with
          | empty => simp
          | insert a t ha ihT => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ihT]
        have hmix_B : ∀ (h : Fin m → Fin n → 𝒵), h ∈ part (U, B) →
            (∑ xB : {i : Fin n // i ∈ B} → 𝒳,
              ENNReal.ofReal (∏ i : {i : Fin n // i ∈ B}, P (xB i)) •
                prot.roundKernelData m (fun i => if hi : i ∈ B then xB ⟨i, hi⟩ else x₀) h) =
            prot.roundKernelDist (fun _ => P) m h := by
          intro h hh
          have hm_lt : m < k := hm
          rw [prot.roundKernelDist_apply hP_nn hP_sum hm_lt h]
          have : ∀ i : Fin n, IsProbabilityMeasure
              (if i ∈ prot.batch ⟨m, hm_lt⟩ h then channelMix P (prot.Q ⟨m, hm_lt⟩ i h) else Measure.dirac prot.bot) := by
            intro i; split_ifs
            · have := prot.hQ_prob ⟨m, hm_lt⟩ i h; exact isProbabilityMeasure_channelMix hP_nn hP_sum _
            · infer_instance
          symm
          refine Measure.pi_eq fun s hs => ?_
          rw [hsum_apply Finset.univ (fun xB => ENNReal.ofReal (∏ i : {i : Fin n // i ∈ B}, P (xB i)) •
            prot.roundKernelData m (fun i => if hi : i ∈ B then xB ⟨i, hi⟩ else x₀) h) (Set.univ.pi s)]
          simp only [smul_apply, smul_eq_mul]
          have hB_eq : prot.batch ⟨m, hm_lt⟩ h = B := hh.2
          have hterm_mk : ∀ (xB : {i : Fin n // i ∈ B} → 𝒳),
              prot.roundKernelData m (fun i => if hi : i ∈ B then xB ⟨i, hi⟩ else x₀) h (Set.univ.pi s) =
              ∏ i : Fin n, if i ∈ B then prot.Q ⟨m, hm_lt⟩ i h (if hi : i ∈ B then xB ⟨i, hi⟩ else x₀) (s i)
                else Measure.dirac prot.bot (s i) := fun xB => by
            have hdat : prot.roundKernelData m (fun i => if hi : i ∈ B then xB ⟨i, hi⟩ else x₀) h =
                Measure.pi fun i : Fin n =>
                  if i ∈ prot.batch ⟨m, hm_lt⟩ h then
                    prot.Q ⟨m, hm_lt⟩ i h (if hi : i ∈ B then xB ⟨i, hi⟩ else x₀)
                  else Measure.dirac prot.bot := by
              simp [roundKernelData, hm_lt]
            have : ∀ i : Fin n, IsProbabilityMeasure
                (if i ∈ prot.batch ⟨m, hm_lt⟩ h then
                  prot.Q ⟨m, hm_lt⟩ i h (if hi : i ∈ B then xB ⟨i, hi⟩ else x₀)
                else Measure.dirac prot.bot) := fun i => by
              by_cases h1 : i ∈ prot.batch ⟨m, hm_lt⟩ h
              · simp only [h1, ↓reduceIte]
                exact prot.hQ_prob ⟨m, hm_lt⟩ i h _
              · simp only [h1, ↓reduceIte]
                infer_instance
            rw [hdat, Measure.pi_pi]
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [hB_eq]; split_ifs <;> rfl
          simp_rw [hterm_mk, hB_eq]
          -- Factor out `i ∉ B` and apply `Fintype.prod_sum` on `i ∈ B`!
          have hterm : ∀ xB : {i : Fin n // i ∈ B} → 𝒳,
              ENNReal.ofReal (∏ i : {i : Fin n // i ∈ B}, P (xB i)) *
                (∏ i : Fin n, if i ∈ B then prot.Q ⟨m, hm⟩ i h (if hi : i ∈ B then xB ⟨i, hi⟩ else x₀) (s i)
                  else Measure.dirac prot.bot (s i)) =
              (∏ i ∈ Finset.univ \ B, Measure.dirac prot.bot (s i)) *
                ∏ i : {i : Fin n // i ∈ B}, ENNReal.ofReal (P (xB i)) * prot.Q ⟨m, hm⟩ i.val h (xB i) (s i.val) := by
            intro xB
            have hsplit_fin :
                (∏ i : Fin n, if i ∈ B then prot.Q ⟨m, hm⟩ i h (if hi : i ∈ B then xB ⟨i, hi⟩ else x₀) (s i)
                  else Measure.dirac prot.bot (s i)) =
                (∏ i ∈ B, prot.Q ⟨m, hm⟩ i h (if hi : i ∈ B then xB ⟨i, hi⟩ else x₀) (s i)) *
                (∏ i ∈ Finset.univ \ B, Measure.dirac prot.bot (s i)) := by
              rw [← Finset.prod_sdiff (Finset.subset_univ B), mul_comm]
              congr 1
              · refine Finset.prod_congr rfl fun i hi => by simp [hi]
              · refine Finset.prod_congr rfl fun i hi => by
                  have hnot : i ∉ B := (Finset.mem_sdiff.mp hi).2
                  simp [hnot]
            have hB_sub : (∏ i ∈ B, prot.Q ⟨m, hm⟩ i h (if hi : i ∈ B then xB ⟨i, hi⟩ else x₀) (s i)) =
                ∏ i : {i : Fin n // i ∈ B}, prot.Q ⟨m, hm⟩ i.val h (xB i) (s i.val) := by
              rw [← Finset.prod_attach B]
              refine Finset.prod_congr rfl fun i _ => by simp [i.property]
            rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => hP_nn (xB i)), hsplit_fin, hB_sub]
            calc (∏ i : {i : Fin n // i ∈ B}, ENNReal.ofReal (P (xB i))) *
                  ((∏ i : {i : Fin n // i ∈ B}, prot.Q ⟨m, hm⟩ i.val h (xB i) (s i.val)) *
                    ∏ i ∈ Finset.univ \ B, Measure.dirac prot.bot (s i))
                = (∏ i ∈ Finset.univ \ B, Measure.dirac prot.bot (s i)) *
                  ((∏ i : {i : Fin n // i ∈ B}, ENNReal.ofReal (P (xB i))) *
                    ∏ i : {i : Fin n // i ∈ B}, prot.Q ⟨m, hm⟩ i.val h (xB i) (s i.val)) := by ring
              _ = _ := by rw [← Finset.prod_mul_distrib]
          simp_rw [hterm]
          rw [← Finset.mul_sum,
              ← Fintype.prod_sum (fun (i : {i : Fin n // i ∈ B}) (xi : 𝒳) =>
                ENNReal.ofReal (P xi) * prot.Q ⟨m, hm⟩ i.val h xi (s i.val))]
          have hsplit_rhs :
              (∏ i : Fin n, (if i ∈ B then channelMix P (prot.Q ⟨m, hm_lt⟩ i h)
                else Measure.dirac prot.bot) (s i)) =
              (∏ i ∈ Finset.univ \ B, Measure.dirac prot.bot (s i)) *
              ∏ i : {i : Fin n // i ∈ B}, channelMix P (prot.Q ⟨m, hm⟩ i.val h) (s i.val) := by
            rw [← Finset.prod_sdiff (Finset.subset_univ B)]
            congr 1
            · refine Finset.prod_congr rfl fun i hi => by
                have hnot : i ∉ B := (Finset.mem_sdiff.mp hi).2
                simp [hnot]
            · rw [← Finset.prod_attach B]
              refine Finset.prod_congr rfl fun i _ => by simp [i.property]
          rw [hsplit_rhs]
          congr 1
          refine Finset.prod_congr rfl fun i _ => (channelMix_apply P (prot.Q ⟨m, hm⟩ i.val h) (s i.val)).symm
        -- Reindex `∑ x : Fin n → 𝒳` via the equivalence `(Fin n → 𝒳) ≃ ({i // i ∈ B} → 𝒳) × ({i // i ∉ B} → 𝒳)`!
        let eB : (Fin n → 𝒳) ≃ ({i : Fin n // i ∈ B} → 𝒳) × ({i : Fin n // i ∉ B} → 𝒳) :=
          { toFun := fun x => (fun i => x i.val, fun i => x i.val)
            invFun := fun p i => if hi : i ∈ B then p.1 ⟨i, hi⟩ else p.2 ⟨i, hi⟩
            left_inv := fun x => by funext i; dsimp only; split_ifs <;> rfl
            right_inv := fun ⟨a, b⟩ => Prod.ext (by funext i; simp [i.property]) (by funext i; simp [i.property]) }
        rw [← Equiv.sum_comp eB.symm, Fintype.sum_prod_type]
        have hprojU_indep : ∀ (xB : {i : Fin n // i ∈ B} → 𝒳) (xC : {i : Fin n // i ∉ B} → 𝒳),
            projU (eB.symm (xB, xC)) = fun i => if hi : i ∈ U then xC ⟨i, Finset.disjoint_left.mp hdisjUB hi⟩ else x₀ := by
          intro xB xC; funext i
          by_cases hi : i ∈ U
          · have hnotB : i ∉ B := Finset.disjoint_left.mp hdisjUB hi
            simp [projU, eB, hi, hnotB]
          · simp [projU, hi]
        have hprojB_indep : ∀ (xB : {i : Fin n // i ∈ B} → 𝒳) (xC : {i : Fin n // i ∉ B} → 𝒳),
            projB (eB.symm (xB, xC)) = fun i => if hi : i ∈ B then xB ⟨i, hi⟩ else x₀ := by
          intro xB xC; funext i
          by_cases hi : i ∈ B <;> simp [projB, eB, hi]
        have hprod_split : ∀ (xB : {i : Fin n // i ∈ B} → 𝒳) (xC : {i : Fin n // i ∉ B} → 𝒳),
            ENNReal.ofReal (∏ i : Fin n, P (eB.symm (xB, xC) i)) =
            ENNReal.ofReal (∏ i : {i : Fin n // i ∈ B}, P (xB i)) *
            ENNReal.ofReal (∏ i : {i : Fin n // i ∉ B}, P (xC i)) := by
          intro xB xC
          rw [← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => hP_nn (xB i))]
          congr 1
          rw [← Finset.prod_sdiff (Finset.subset_univ B), mul_comm]
          congr 1
          · rw [← Finset.prod_attach B]
            refine Finset.prod_congr rfl fun i _ => by simp [eB, i.property]
          · rw [← Finset.prod_attach (Finset.univ \ B)]
            refine Finset.prod_bij (fun i _ => ⟨i.val, (Finset.mem_sdiff.mp i.property).2⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun a _ b _ hEq => Subtype.ext (congrArg (fun z : {i : Fin n // i ∉ B} => z.val) hEq))
              (fun b _ => ⟨⟨b.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, b.property⟩⟩,
                Finset.mem_univ _, rfl⟩)
              (fun i _ => by
                have hnot : i.val ∉ B := (Finset.mem_sdiff.mp i.property).2
                simp [eB, hnot])
        simp_rw [hprojU_indep, hprojB_indep, hprod_split]
        rw [Finset.sum_comm]
        have hinner : ∀ xC : {i : Fin n // i ∉ B} → 𝒳,
            ∑ xB : {i : Fin n // i ∈ B} → 𝒳,
              ENNReal.ofReal (∏ i : {i : Fin n // i ∈ B}, P (xB i)) *
                ENNReal.ofReal (∏ i : {i : Fin n // i ∉ B}, P (xC i)) *
                ∫⁻ h in part (U, B),
                  prot.roundKernelData m (fun i => if hi : i ∈ B then xB ⟨i, hi⟩ else x₀) h
                    (Prod.mk h ⁻¹' (measurableEquivFinSnoc ⁻¹' S))
                  ∂(adaptivePi (fun t _ => prot.roundKernelData t
                    (fun i => if hi : i ∈ U then xC ⟨i, Finset.disjoint_left.mp hdisjUB hi⟩ else x₀)) m ()) =
            ENNReal.ofReal (∏ i : {i : Fin n // i ∉ B}, P (xC i)) *
              ∫⁻ h in part (U, B),
                prot.roundKernelDist (fun _ => P) m h (Prod.mk h ⁻¹' (measurableEquivFinSnoc ⁻¹' S))
                ∂(adaptivePi (fun t _ => prot.roundKernelData t
                  (fun i => if hi : i ∈ U then xC ⟨i, Finset.disjoint_left.mp hdisjUB hi⟩ else x₀)) m ()) := by
          intro xC
          have hpull : ∀ xB : {i : Fin n // i ∈ B} → 𝒳,
              ENNReal.ofReal (∏ i : {i : Fin n // i ∈ B}, P (xB i)) *
                ENNReal.ofReal (∏ i : {i : Fin n // i ∉ B}, P (xC i)) *
                ∫⁻ h in part (U, B),
                  prot.roundKernelData m (fun i => if hi : i ∈ B then xB ⟨i, hi⟩ else x₀) h
                    (Prod.mk h ⁻¹' (measurableEquivFinSnoc ⁻¹' S))
                  ∂(adaptivePi (fun t _ => prot.roundKernelData t
                    (fun i => if hi : i ∈ U then xC ⟨i, Finset.disjoint_left.mp hdisjUB hi⟩ else x₀)) m ()) =
              ENNReal.ofReal (∏ i : {i : Fin n // i ∉ B}, P (xC i)) *
                ∫⁻ h in part (U, B),
                  ENNReal.ofReal (∏ i : {i : Fin n // i ∈ B}, P (xB i)) *
                  prot.roundKernelData m (fun i => if hi : i ∈ B then xB ⟨i, hi⟩ else x₀) h
                    (Prod.mk h ⁻¹' (measurableEquivFinSnoc ⁻¹' S))
                  ∂(adaptivePi (fun t _ => prot.roundKernelData t
                    (fun i => if hi : i ∈ U then xC ⟨i, Finset.disjoint_left.mp hdisjUB hi⟩ else x₀)) m ()) := by
            intro xB
            rw [lintegral_const_mul _ (hf_data_m _)]
            ring
          simp_rw [hpull, ← Finset.mul_sum]
          congr 1
          have hm_term : ∀ xB : {i : Fin n // i ∈ B} → 𝒳,
              Measurable (fun h : Fin m → Fin n → 𝒵 =>
                ENNReal.ofReal (∏ i : {i : Fin n // i ∈ B}, P (xB i)) *
                  prot.roundKernelData m (fun i => if hi : i ∈ B then xB ⟨i, hi⟩ else x₀) h
                    (Prod.mk h ⁻¹' (measurableEquivFinSnoc ⁻¹' S))) := fun xB =>
            measurable_const.mul (hf_data_m _)
          rw [← lintegral_finset_sum_local _ Finset.univ fun xB _ => hm_term xB]
          refine setLIntegral_congr_fun (hpart_m (U, B)) fun h hh => ?_
          have hmB := hmix_B h hh
          have heval := congrArg (fun μ => μ (Prod.mk h ⁻¹' (measurableEquivFinSnoc ⁻¹' S))) hmB
          rw [hsum_apply Finset.univ (fun xB => ENNReal.ofReal (∏ i : {i : Fin n // i ∈ B}, P (xB i)) •
            prot.roundKernelData m (fun i => if hi : i ∈ B then xB ⟨i, hi⟩ else x₀) h)] at heval
          simpa only [smul_apply, smul_eq_mul] using heval
        simp_rw [hinner]
        -- Re-multiply by `∑ xB, P(xB) = 1`, restore `∑ x : Fin n → 𝒳`, and apply `ih hm_le`!
        have hsum_B_one : (∑ xB : {i : Fin n // i ∈ B} → 𝒳,
            ENNReal.ofReal (∏ i : {i : Fin n // i ∈ B}, P (xB i))) = 1 := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun xB _ => Finset.prod_nonneg fun i _ => hP_nn (xB i)),
              ← Fintype.prod_sum, Finset.prod_eq_one (fun _ _ => hP_sum), ENNReal.ofReal_one]
        have hback :
            ∑ xC : {i : Fin n // i ∉ B} → 𝒳,
              ENNReal.ofReal (∏ i : {i : Fin n // i ∉ B}, P (xC i)) *
                ∫⁻ h in part (U, B),
                  prot.roundKernelDist (fun _ => P) m h (Prod.mk h ⁻¹' (measurableEquivFinSnoc ⁻¹' S))
                  ∂(adaptivePi (fun t _ => prot.roundKernelData t
                    (fun i => if hi : i ∈ U then xC ⟨i, Finset.disjoint_left.mp hdisjUB hi⟩ else x₀)) m ()) =
            ∑ x : Fin n → 𝒳,
              ENNReal.ofReal (∏ i : Fin n, P (x i)) *
                ∫⁻ h in part (U, B),
                  prot.roundKernelDist (fun _ => P) m h (Prod.mk h ⁻¹' (measurableEquivFinSnoc ⁻¹' S))
                  ∂(adaptivePi (fun t _ => prot.roundKernelData t x) m ()) := by
          rw [← Equiv.sum_comp eB.symm, Fintype.sum_prod_type, Finset.sum_comm]
          refine Finset.sum_congr rfl fun xC _ => ?_
          have hrew_xB : ∀ xB : {i : Fin n // i ∈ B} → 𝒳,
              ENNReal.ofReal (∏ i : Fin n, P (eB.symm (xB, xC) i)) *
                ∫⁻ h in part (U, B),
                  prot.roundKernelDist (fun _ => P) m h (Prod.mk h ⁻¹' (measurableEquivFinSnoc ⁻¹' S))
                  ∂(adaptivePi (fun t _ => prot.roundKernelData t (eB.symm (xB, xC))) m ()) =
              ENNReal.ofReal (∏ i : {i : Fin n // i ∈ B}, P (xB i)) *
                (ENNReal.ofReal (∏ i : {i : Fin n // i ∉ B}, P (xC i)) *
                  ∫⁻ h in part (U, B),
                    prot.roundKernelDist (fun _ => P) m h (Prod.mk h ⁻¹' (measurableEquivFinSnoc ⁻¹' S))
                    ∂(adaptivePi (fun t _ => prot.roundKernelData t
                      (fun i => if hi : i ∈ U then xC ⟨i, Finset.disjoint_left.mp hdisjUB hi⟩ else x₀)) m ())) := by
            intro xB
            rw [hprod_split xB xC, mul_assoc, hres_U (eB.symm (xB, xC)), hprojU_indep xB xC]
          simp_rw [hrew_xB, ← Finset.sum_mul, hsum_B_one, one_mul]
        rw [hback, ← ih hm_le]
        -- Evaluate `∫⁻ h in part (U, B), f h ∂(channelMix w μ) = ∑ x, ofReal (w x) * ∫⁻ h in part (U, B), f h ∂(μ x)`
        have hcmix_lint : ∀ (g : (Fin m → Fin n → 𝒵) → ℝ≥0∞), Measurable g →
            ∫⁻ h, g h ∂(channelMix (fun x : Fin n → 𝒳 => ∏ i : Fin n, P (x i))
              (fun x => adaptivePi (fun t _ => prot.roundKernelData t x) m ())) =
            ∑ x : Fin n → 𝒳, ENNReal.ofReal (∏ i : Fin n, P (x i)) *
              ∫⁻ h, g h ∂(adaptivePi (fun t _ => prot.roundKernelData t x) m ()) := by
          intro g hg
          unfold channelMix
          have hgen : ∀ (T : Finset (Fin n → 𝒳)),
              ∫⁻ h, g h ∂(∑ x ∈ T, ENNReal.ofReal (∏ i : Fin n, P (x i)) •
                adaptivePi (fun t _ => prot.roundKernelData t x) m ()) =
              ∑ x ∈ T, ENNReal.ofReal (∏ i : Fin n, P (x i)) *
                ∫⁻ h, g h ∂(adaptivePi (fun t _ => prot.roundKernelData t x) m ()) := by
            intro T
            induction T using Finset.induction_on with
            | empty => simp
            | insert a s ha ihT =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha, lintegral_add_measure,
                  lintegral_smul_measure, smul_eq_mul, ihT]
          exact hgen Finset.univ
        rw [← lintegral_indicator (hpart_m (U, B)), hcmix_lint _ (hf_dist_m.indicator (hpart_m (U, B)))]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [lintegral_indicator (hpart_m (U, B))]
      · -- `¬ Disjoint U B`: `part (U, B) = ∅`, so both sides are 0!
        have hemp : part (U, B) = ∅ := by
          ext h; simp only [Set.mem_empty_iff_false, iff_false]
          rintro ⟨h1, h2⟩
          dsimp only at h1 h2
          apply hdisjUB
          rw [← h1, ← h2]
          exact hdisj_pref m hm h
        simp [hemp]
  exact hpref k le_rfl

/-- **Expected Total Active Users ≤ `n`** on arbitrary measurable message spaces `𝒵`:
for ANY `k`-round adaptive sequential protocol and ANY probability round-distribution sequence `P_seq`,
`∑ t : Fin k, ∫ h, ((prot.batch t h).card : ℝ) ∂(adaptivePi ... t ()) ≤ n`! -/
theorem expected_sum_batch_card_le (prot : SeqLDPProtocol n k 𝒳 𝒵)
    {P_seq : ℕ → 𝒳 → ℝ} (hP_nn : ∀ t x, 0 ≤ P_seq t x) (hP_sum : ∀ t, ∑ x, P_seq t x = 1) :
    ∑ t : Fin k, ∫ h, ((prot.batch t h).card : ℝ)
      ∂(adaptivePi (fun s _ => prot.roundKernelDist P_seq s) t.val ()) ≤ (n : ℝ) := by
  classical
  have hmk : ∀ s (u : Unit), IsMarkovKernel (prot.roundKernelDist P_seq s) := fun s _ =>
    prot.isMarkovKernel_roundKernelDist hP_nn hP_sum s
  -- Key marginalization lemma on arbitrary measurable `𝒵`:
  have hmarg : ∀ (m t : ℕ) (hm : m ≤ k) (htm : t ≤ m),
      (adaptivePi (fun s _ => prot.roundKernelDist P_seq s) m ()).map (transcriptPrefix t htm) =
        adaptivePi (fun s _ => prot.roundKernelDist P_seq s) t () := by
    intro m
    induction m with
    | zero =>
      intro t _ htm
      have ht0 : t = 0 := Nat.le_zero.mp htm
      subst ht0
      have hid : transcriptPrefix 0 (le_refl 0) (β := Fin n → 𝒵) = id := by
        funext v; ext s; exact s.elim0
      rw [hid, Measure.map_id]
    | succ m ih =>
      intro t hm htm
      by_cases heq : t = m + 1
      · subst heq
        have hid : transcriptPrefix (m + 1) (le_refl (m + 1)) (β := Fin n → 𝒵) = id := by
          funext v; ext s; rfl
        rw [hid, Measure.map_id]
      · have htm' : t ≤ m := by omega
        have hcomp :
            transcriptPrefix t htm (β := Fin n → 𝒵) =
              (transcriptPrefix t htm') ∘ Fin.init := by
          funext v; ext s; rfl
        have hinit_m : Measurable (Fin.init : (Fin (m + 1) → Fin n → 𝒵) → (Fin m → Fin n → 𝒵)) :=
          measurable_pi_iff.mpr fun s => measurable_pi_apply s.castSucc
        have hmap_init :
            (adaptivePi (fun s _ => prot.roundKernelDist P_seq s) (m + 1) ()).map Fin.init =
              adaptivePi (fun s _ => prot.roundKernelDist P_seq s) m () := by
          have : IsMarkovKernel (prot.roundKernelDist P_seq m) := hmk m ()
          change (((adaptivePi (fun s _ => prot.roundKernelDist P_seq s) m ()).compProd
            (prot.roundKernelDist P_seq m)).map measurableEquivFinSnoc).map Fin.init = _
          rw [Measure.map_map hinit_m measurableEquivFinSnoc.measurable]
          have hfst : Fin.init ∘ (measurableEquivFinSnoc : (Fin m → Fin n → 𝒵) × (Fin n → 𝒵) → _) = Prod.fst := by
            funext ⟨a, b⟩; ext s; simp [measurableEquivFinSnoc, Fin.init]
          rw [hfst]
          ext S hS
          rw [Measure.map_apply measurable_fst hS, Measure.compProd_apply (measurable_fst hS)]
          have hsec : ∀ a : Fin m → Fin n → 𝒵,
              (Prod.mk a ⁻¹' (Prod.fst ⁻¹' S) : Set (Fin n → 𝒵)) = if a ∈ S then Set.univ else ∅ := by
            intro a; by_cases ha : a ∈ S <;> ext b <;> simp [ha]
          simp_rw [hsec]
          have hind : (fun a => prot.roundKernelDist P_seq m a (if a ∈ S then Set.univ else ∅)) =
              S.indicator (fun _ => (1 : ℝ≥0∞)) := by
            funext a; by_cases ha : a ∈ S <;> simp [ha]
          rw [hind, lintegral_indicator hS, setLIntegral_const, one_mul]
        rw [hcomp, ← Measure.map_map (measurable_transcriptPrefix htm') hinit_m, hmap_init]
        exact ih t (Nat.le_of_succ_le hm) htm'
  have hround_eq : ∀ t : Fin k,
      ∫ h, ((prot.batch t h).card : ℝ)
        ∂(adaptivePi (fun s _ => prot.roundKernelDist P_seq s) t.val ()) =
      ∫ z, ((prot.batch t (transcriptPrefix t.val (le_of_lt t.isLt) z)).card : ℝ)
        ∂(prot.transcriptLawSeq P_seq) := by
    intro t
    rw [← hmarg k t.val le_rfl (le_of_lt t.isLt)]
    exact integral_map (measurable_transcriptPrefix (le_of_lt t.isLt)).aemeasurable
      (prot.measurable_batch_card t).aestronglyMeasurable
  have hint_t : ∀ t : Fin k,
      Integrable (fun z : Fin k → Fin n → 𝒵 =>
        ((prot.batch t (transcriptPrefix t.val (le_of_lt t.isLt) z)).card : ℝ))
        (prot.transcriptLawSeq P_seq) := fun t =>
    Integrable.of_bound
      ((prot.measurable_batch_card t).comp (measurable_transcriptPrefix (le_of_lt t.isLt))).aestronglyMeasurable
      (n : ℝ) (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n))
  simp_rw [hround_eq]
  rw [← integral_finset_sum_local (prot.transcriptLawSeq P_seq) Finset.univ fun t _ => hint_t t]
  calc ∫ z, ∑ t : Fin k, ((prot.batch t (transcriptPrefix t.val (le_of_lt t.isLt) z)).card : ℝ)
        ∂(prot.transcriptLawSeq P_seq)
      ≤ ∫ _z, (n : ℝ) ∂(prot.transcriptLawSeq P_seq) :=
        integral_mono (integrable_finset_sum_local _ Finset.univ fun t _ => hint_t t)
          (integrable_const _) fun z => by exact_mod_cast prot.sum_batch_card_le z
    _ = (n : ℝ) := by simp

/-- **One-Sided Clipping Simulation of a $k$-Round Sequential $(\varepsilon,\delta)$-LDP Protocol**
on arbitrary countably generated (in particular standard Borel) message spaces `𝒵`:
applies `one_sided_clip_approx_ldp_kernel` to each `(t, i)` to produce a **jointly measurable**
clipped density `r` and a genuine `SeqLDPProtocol n k 𝒳 𝒵` (`prot_sim`, preserving `bot`, `batch`,
and kernel measurability `hQ_meas`!) satisfying `tvProb (prot.transcriptLaw P) (prot_sim.transcriptLaw P) ≤ n * δ`! -/
theorem exists_clipped_simulation [MeasurableSpace.CountablyGenerated 𝒵]
    (prot : SeqLDPProtocol n k 𝒳 𝒵)
    {P₀ : 𝒳 → ℝ} (hP₀_pos : ∀ x, 0 < P₀ x) (hP₀_sum : ∑ x, P₀ x = 1)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ) (hDP : prot.IsApproxLDP ε δ) :
    ∃ r : (t : Fin k) → Fin n → (Fin t.val → Fin n → 𝒵) → 𝒳 → 𝒵 → ℝ,
      (∀ t i h x, Measurable (r t i h x)) ∧
      (∀ t i h x z, Real.exp (-ε) ≤ r t i h x z ∧ r t i h x z ≤ Real.exp ε) ∧
      (∀ t i h x, IsProbabilityMeasure
        ((channelMix P₀ (prot.Q t i h)).withDensity (fun z => ENNReal.ofReal (r t i h x z)))) ∧
      ∃ prot_sim : SeqLDPProtocol n k 𝒳 𝒵,
        prot_sim.bot = prot.bot ∧
        prot_sim.batch = prot.batch ∧
        (∀ t i h x, prot_sim.Q t i h x =
          (channelMix P₀ (prot.Q t i h)).withDensity (fun z => ENNReal.ofReal (r t i h x z))) ∧
        (∀ P : 𝒳 → ℝ, (∀ x, 0 ≤ P x) → (∑ x, P x = 1) →
          tvProb (prot.transcriptLaw P) (prot_sim.transcriptLaw P) ≤ (n : ℝ) * δ) := by
  classical
  -- Apply jointly measurable kernel clipping `one_sided_clip_approx_ldp_kernel` to every `(t, i)`!
  have hclip : ∀ (t : Fin k) (i : Fin n),
      ∃ r : 𝒳 → (Fin t.val → Fin n → 𝒵) → 𝒵 → ℝ,
        (∀ x, Measurable (Function.uncurry (r x))) ∧
        (∀ x, Measurable (fun h => (channelMix P₀ (prot.Q t i h)).withDensity (fun z => ENNReal.ofReal (r x h z)))) ∧
        (∀ x h z, Real.exp (-ε) ≤ r x h z ∧ r x h z ≤ Real.exp ε) ∧
        (∀ h x, IsProbabilityMeasure
          ((channelMix P₀ (prot.Q t i h)).withDensity (fun z => ENNReal.ofReal (r x h z)))) ∧
        (∀ h, PureDP (fun x => (channelMix P₀ (prot.Q t i h)).withDensity (fun z => ENNReal.ofReal (r x h z)))
          (fun _ _ => True) (2 * ε)) ∧
        (∀ h x, tvProb (prot.Q t i h x)
          ((channelMix P₀ (prot.Q t i h)).withDensity (fun z => ENNReal.ofReal (r x h z))) ≤ δ) := by
    intro t i
    have : ∀ h x, IsProbabilityMeasure (prot.Q t i h x) := prot.hQ_prob t i
    exact one_sided_clip_approx_ldp_kernel P₀ hP₀_pos hP₀_sum (prot.Q t i) (prot.hQ_meas t i) hε hδ (hDP t i)
  let r0 : (t : Fin k) → Fin n → 𝒳 → (Fin t.val → Fin n → 𝒵) → 𝒵 → ℝ :=
    fun t i => Classical.choose (hclip t i)
  have hr0_spec : ∀ t i,
      (∀ x, Measurable (Function.uncurry (r0 t i x))) ∧
      (∀ x, Measurable (fun h => (channelMix P₀ (prot.Q t i h)).withDensity (fun z => ENNReal.ofReal (r0 t i x h z)))) ∧
      (∀ x h z, Real.exp (-ε) ≤ r0 t i x h z ∧ r0 t i x h z ≤ Real.exp ε) ∧
      (∀ h x, IsProbabilityMeasure
        ((channelMix P₀ (prot.Q t i h)).withDensity (fun z => ENNReal.ofReal (r0 t i x h z)))) ∧
      (∀ h, PureDP (fun x => (channelMix P₀ (prot.Q t i h)).withDensity (fun z => ENNReal.ofReal (r0 t i x h z)))
        (fun _ _ => True) (2 * ε)) ∧
      (∀ h x, tvProb (prot.Q t i h x)
        ((channelMix P₀ (prot.Q t i h)).withDensity (fun z => ENNReal.ofReal (r0 t i x h z))) ≤ δ) :=
    fun t i => Classical.choose_spec (hclip t i)
  let r : (t : Fin k) → Fin n → (Fin t.val → Fin n → 𝒵) → 𝒳 → 𝒵 → ℝ :=
    fun t i h x z => r0 t i x h z
  let prot_sim : SeqLDPProtocol n k 𝒳 𝒵 :=
    { bot := prot.bot
      batch := prot.batch
      hbatch_meas := prot.hbatch_meas
      hdisj := prot.hdisj
      Q := fun t i h x =>
        (channelMix P₀ (prot.Q t i h)).withDensity (fun z => ENNReal.ofReal (r t i h x z))
      hQ_meas := fun t i x => (hr0_spec t i).2.1 x
      hQ_prob := fun t i h x => (hr0_spec t i).2.2.2.1 h x }
  refine ⟨r,
    fun t i h x => ((hr0_spec t i).1 x).comp measurable_prodMk_left,
    fun t i h x z => (hr0_spec t i).2.2.1 x h z,
    fun t i h x => (hr0_spec t i).2.2.2.1 h x,
    prot_sim, rfl, rfl, fun _ _ _ _ => rfl, ?_⟩
  intro P hP_nn hP_sum
  have hmk1 : ∀ s (u : Unit), IsMarkovKernel (prot.roundKernelDist (fun _ => P) s) := fun s _ =>
    prot.instIsMarkovKernelRoundKernelDist (fun _ => P) s
  have hmk2 : ∀ s (u : Unit), IsMarkovKernel (prot_sim.roundKernelDist (fun _ => P) s) := fun s _ =>
    prot_sim.instIsMarkovKernelRoundKernelDist (fun _ => P) s
  -- Convexity of TV for finite mixtures: tvProb (channelMix P Q₁) (channelMix P Q₂) ≤ δ
  have hmix_tv : ∀ (t : Fin k) (i : Fin n) (h : Fin t.val → Fin n → 𝒵),
      tvProb (channelMix P (prot.Q t i h)) (channelMix P (prot_sim.Q t i h)) ≤ δ := by
    intro t i h
    have : ∀ x, IsProbabilityMeasure (prot.Q t i h x) := prot.hQ_prob t i h
    have : ∀ x, IsProbabilityMeasure (prot_sim.Q t i h x) := prot_sim.hQ_prob t i h
    have : IsProbabilityMeasure (channelMix P (prot.Q t i h)) :=
      isProbabilityMeasure_channelMix hP_nn hP_sum _
    have : IsProbabilityMeasure (channelMix P (prot_sim.Q t i h)) :=
      isProbabilityMeasure_channelMix hP_nn hP_sum _
    obtain ⟨S, hS⟩ := exists_isHahnDecomposition
      (channelMix P (prot.Q t i h)) (channelMix P (prot_sim.Q t i h))
    rw [tvProb_eq_of_isHahnDecomposition _ _ hS,
        channelMix_toReal hP_nn (prot_sim.Q t i h) S, channelMix_toReal hP_nn (prot.Q t i h) S,
        ← Finset.sum_sub_distrib]
    calc ∑ x : 𝒳, (P x * (prot_sim.Q t i h x S).toReal - P x * (prot.Q t i h x S).toReal)
        = ∑ x : 𝒳, P x * ((prot_sim.Q t i h x S).toReal - (prot.Q t i h x S).toReal) := by
          refine Finset.sum_congr rfl fun x _ => by ring
      _ ≤ ∑ x : 𝒳, P x * δ := by
          refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hP_nn x)
          have habs := abs_sub_le_tvProb (prot.Q t i h x) (prot_sim.Q t i h x) hS.measurableSet
          rw [abs_sub_comm] at habs
          exact ((le_abs_self _).trans habs).trans ((hr0_spec t i).2.2.2.2.2 h x)
      _ = δ := by rw [← Finset.sum_mul, hP_sum, one_mul]
  -- Per-round TV bound via DPTheory.tvProb_pi_le_sum
  have hround_tv : ∀ (t : ℕ) (ht : t < k) (h : Fin t → Fin n → 𝒵),
      tvProb (prot.roundKernelDist (fun _ => P) t h)
             (prot_sim.roundKernelDist (fun _ => P) t h) ≤ ((prot.batch ⟨t, ht⟩ h).card : ℝ) * δ := by
    intro t ht h
    rw [prot.roundKernelDist_apply hP_nn hP_sum ht h,
        prot_sim.roundKernelDist_apply hP_nn hP_sum ht h]
    have hprob1 : ∀ i : Fin n, IsProbabilityMeasure
        (if i ∈ prot.batch ⟨t, ht⟩ h then channelMix P (prot.Q ⟨t, ht⟩ i h) else Measure.dirac prot.bot) := by
      intro i; split_ifs
      · have : ∀ x, IsProbabilityMeasure (prot.Q ⟨t, ht⟩ i h x) := prot.hQ_prob ⟨t, ht⟩ i h
        exact isProbabilityMeasure_channelMix hP_nn hP_sum _
      · exact inferInstance
    have hprob2 : ∀ i : Fin n, IsProbabilityMeasure
        (if i ∈ prot_sim.batch ⟨t, ht⟩ h then channelMix P (prot_sim.Q ⟨t, ht⟩ i h) else Measure.dirac prot_sim.bot) := by
      intro i; split_ifs
      · have : ∀ x, IsProbabilityMeasure (prot_sim.Q ⟨t, ht⟩ i h x) := prot_sim.hQ_prob ⟨t, ht⟩ i h
        exact isProbabilityMeasure_channelMix hP_nn hP_sum _
      · exact inferInstance
    have hpi := tvProb_pi_le_sum
      (fun i : Fin n => if i ∈ prot.batch ⟨t, ht⟩ h then channelMix P (prot.Q ⟨t, ht⟩ i h) else Measure.dirac prot.bot)
      (fun i : Fin n => if i ∈ prot_sim.batch ⟨t, ht⟩ h then channelMix P (prot_sim.Q ⟨t, ht⟩ i h) else Measure.dirac prot_sim.bot)
    calc tvProb (Measure.pi fun i => if i ∈ prot.batch ⟨t, ht⟩ h then channelMix P (prot.Q ⟨t, ht⟩ i h) else Measure.dirac prot.bot)
          (Measure.pi fun i => if i ∈ prot_sim.batch ⟨t, ht⟩ h then channelMix P (prot_sim.Q ⟨t, ht⟩ i h) else Measure.dirac prot_sim.bot)
        ≤ ∑ i : Fin n, tvProb
            (if i ∈ prot.batch ⟨t, ht⟩ h then channelMix P (prot.Q ⟨t, ht⟩ i h) else Measure.dirac prot.bot)
            (if i ∈ prot_sim.batch ⟨t, ht⟩ h then channelMix P (prot_sim.Q ⟨t, ht⟩ i h) else Measure.dirac prot_sim.bot) := hpi
      _ ≤ ∑ i : Fin n, (if i ∈ prot.batch ⟨t, ht⟩ h then δ else 0) := by
          refine Finset.sum_le_sum fun i _ => ?_
          change tvProb
            (if i ∈ prot.batch ⟨t, ht⟩ h then channelMix P (prot.Q ⟨t, ht⟩ i h) else Measure.dirac prot.bot)
            (if i ∈ prot.batch ⟨t, ht⟩ h then channelMix P (prot_sim.Q ⟨t, ht⟩ i h) else Measure.dirac prot.bot) ≤ _
          split_ifs
          · exact hmix_tv ⟨t, ht⟩ i h
          · simp
      _ = ((prot.batch ⟨t, ht⟩ h).card : ℝ) * δ := by
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
          congr 1; simp
  -- Telescope across `k` rounds via general `tvProb_adaptivePi_le_bound` and `expected_sum_batch_card_le`!
  let b : ∀ t : ℕ, (Fin t → Fin n → 𝒵) → ℝ := fun t h =>
    if ht : t < k then ((prot.batch ⟨t, ht⟩ h).card : ℝ) * δ else 0
  have hb_int : ∀ t < k, Integrable (b t) (adaptivePi (fun s _ => prot.roundKernelDist (fun _ => P) s) t ()) := by
    intro t ht
    have : IsProbabilityMeasure (adaptivePi (fun s _ => prot.roundKernelDist (fun _ => P) s) t ()) :=
      @instIsProbabilityMeasureAdaptivePi _ _ _ _ hmk1 t ()
    have hbm : Measurable (b t) := by
      have heq : b t = fun h => ((prot.batch ⟨t, ht⟩ h).card : ℝ) * δ := by
        funext h; simp [b, ht]
      rw [heq]; exact (prot.measurable_batch_card ⟨t, ht⟩).mul measurable_const
    refine Integrable.of_bound hbm.aestronglyMeasurable ((n : ℝ) * δ) (ae_of_all _ fun h => ?_)
    simp only [b, ht, ↓reduceDIte, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hδ)]
    refine mul_le_mul_of_nonneg_right ?_ hδ
    exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  calc tvProb (prot.transcriptLaw P) (prot_sim.transcriptLaw P)
      ≤ ∑ t : Fin k, ∫ h, b t.val h
          ∂(adaptivePi (fun s _ => prot.roundKernelDist (fun _ => P) s) t.val ()) :=
        @tvProb_adaptivePi_le_bound _ _ _ _ _ hmk1 hmk2 k () () b hb_int
          (fun t ht h => by simp only [b, ht, ↓reduceDIte]; exact hround_tv t ht h)
    _ = (∑ t : Fin k, ∫ h, ((prot.batch t h).card : ℝ)
          ∂(adaptivePi (fun s _ => prot.roundKernelDist (fun _ => P) s) t.val ())) * δ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ => ?_
        simp only [b, t.isLt, ↓reduceDIte]
        exact integral_mul_const _ _
    _ ≤ (n : ℝ) * δ := mul_le_mul_of_nonneg_right
        (prot.expected_sum_batch_card_le (fun _ => hP_nn) (fun _ => hP_sum)) hδ

end SeqLDPProtocol

end InteractiveLDPModels

/-! ### Section 7: General Unified Progressive-Hybrid Contraction (`Proposition 4.1` / `prop:unified`)
    and Main $k$-Round Lower Bounds (`Theorem 1.5(2)–(3)` / `thm:staircase` and `Theorem A.2` / `thm:approx-ldp`) -/

section MainLowerBounds

/-- Extract the length-`m` injective prefix of a staircase tuple `j : Fin L ↪ Fin d`. -/
def takePrefix {d L m : ℕ} (hm : m ≤ L) (j : Fin L ↪ Fin d) : Fin m ↪ Fin d :=
  ⟨fun a => j ⟨a.val, by omega⟩,
   fun a b hab => Fin.ext (congrArg (fun x : Fin L => x.val) (j.injective hab))⟩

/-- Partitioning sums over `Fin L ↪ Fin d` into prefix fibers `extSet hm pref`. -/
lemma sum_staircase_by_prefix {d L m : ℕ} (hm : m ≤ L) (F : (Fin L ↪ Fin d) → ℝ) :
    ∑ j : Fin L ↪ Fin d, F j =
      ∑ pref : Fin m ↪ Fin d, ∑ j ∈ extSet hm pref, F j := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := takePrefix hm) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun pref _ => ?_
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, extSet]
  constructor
  · intro h a
    have ha := congrArg (fun e : Fin m ↪ Fin d => e a) h
    exact ha
  · intro h
    refine Function.Embedding.ext fun a => h a

/-- Fiber-averaging reduction: if the average of `F` over EVERY prefix fiber `extSet hm pref` is
at most `B`, then the global uniform average of `F` over `Fin L ↪ Fin d` is at most `B`. -/
lemma avg_staircase_le_of_prefix_avg_le {d L m : ℕ} (hLd : L ≤ d) (hm : m ≤ L)
    (F : (Fin L ↪ Fin d) → ℝ) (B : ℝ)
    (hfib : ∀ pref : Fin m ↪ Fin d,
      ((extSet hm pref).card : ℝ)⁻¹ * ∑ j ∈ extSet hm pref, F j ≤ B) :
    (Fintype.card (Fin L ↪ Fin d) : ℝ)⁻¹ * ∑ j : Fin L ↪ Fin d, F j ≤ B := by
  classical
  have hcard_pos : 0 < Fintype.card (Fin L ↪ Fin d) := by
    have : Nonempty (Fin L ↪ Fin d) :=
      Function.Embedding.nonempty_of_card_le (by simp; omega)
    exact Fintype.card_pos
  have hsum_card : ∑ pref : Fin m ↪ Fin d, ((extSet hm pref).card : ℝ) =
      (Fintype.card (Fin L ↪ Fin d) : ℝ) := by
    have h1 := sum_staircase_by_prefix hm (fun _ : Fin L ↪ Fin d => (1 : ℝ))
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h1
    exact h1.symm
  have hfib_mul : ∀ pref : Fin m ↪ Fin d,
      ∑ j ∈ extSet hm pref, F j ≤ ((extSet hm pref).card : ℝ) * B := by
    intro pref
    by_cases hc0 : (extSet hm pref).card = 0
    · have hemp : extSet hm pref = ∅ := Finset.card_eq_zero.mp hc0
      simp [hemp]
    · have hc_pos : (0 : ℝ) < ((extSet hm pref).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc0)
      have hmul := mul_le_mul_of_nonneg_left (hfib pref) hc_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul] at hmul
  have htotal : ∑ j : Fin L ↪ Fin d, F j ≤ (Fintype.card (Fin L ↪ Fin d) : ℝ) * B := by
    rw [sum_staircase_by_prefix hm F]
    calc ∑ pref : Fin m ↪ Fin d, ∑ j ∈ extSet hm pref, F j
        ≤ ∑ pref : Fin m ↪ Fin d, ((extSet hm pref).card : ℝ) * B :=
          Finset.sum_le_sum fun pref _ => hfib_mul pref
      _ = (∑ pref : Fin m ↪ Fin d, ((extSet hm pref).card : ℝ)) * B := (Finset.sum_mul _ _ _).symm
      _ = (Fintype.card (Fin L ↪ Fin d) : ℝ) * B := by rw [hsum_card]
  have hcard_rpos : (0 : ℝ) < (Fintype.card (Fin L ↪ Fin d) : ℝ) := Nat.cast_pos.mpr hcard_pos
  calc (Fintype.card (Fin L ↪ Fin d) : ℝ)⁻¹ * ∑ j : Fin L ↪ Fin d, F j
      ≤ (Fintype.card (Fin L ↪ Fin d) : ℝ)⁻¹ * ((Fintype.card (Fin L ↪ Fin d) : ℝ) * B) :=
        mul_le_mul_of_nonneg_left htotal (by positivity)
    _ = B := by rw [← mul_assoc, inv_mul_cancel₀ hcard_rpos.ne', one_mul]

/-- Exact fiber size of `extSet (L - 1) pref`: there are `d - (L - 1)` choices for the last index `J_L`. -/
lemma card_extSet_pred {d L : ℕ} (hL : 1 ≤ L) (pref : Fin (L - 1) ↪ Fin d) :
    (extSet (Nat.sub_le L 1) pref).card = d - (L - 1) := by
  classical
  let R : Finset (Fin d) := Finset.univ \ (Finset.univ.image pref)
  have hR_card : R.card = d - (L - 1) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_image_of_injective _ pref.injective, Finset.card_univ, Fintype.card_fin]
  rw [← hR_card]
  refine Finset.card_bij (fun j _ => j ⟨L - 1, by omega⟩) ?_ ?_ ?_
  · intro j hj
    have hj_pref : ∀ a : Fin (L - 1), j ⟨a.val, by omega⟩ = pref a := (Finset.mem_filter.mp hj).2
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, ?_⟩
    intro hmem
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hmem
    rw [← hj_pref a] at ha
    have hval := congrArg (fun x : Fin L => x.val) (j.injective ha)
    dsimp only at hval
    have ha_lt := a.isLt
    omega
  · intro j₁ hj₁ j₂ hj₂ hlast
    have h1 := (Finset.mem_filter.mp hj₁).2
    have h2 := (Finset.mem_filter.mp hj₂).2
    refine Function.Embedding.ext fun a => ?_
    by_cases ha : a.val < L - 1
    · have heq : a = ⟨a.val, by omega⟩ := rfl
      rw [heq, h1 ⟨a.val, ha⟩, h2 ⟨a.val, ha⟩]
    · have ha_lt := a.isLt
      have ha_eq : a = ⟨L - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [ha_eq, hlast]
  · intro x hx
    have hx_not : x ∉ Finset.univ.image pref := (Finset.mem_sdiff.mp hx).2
    let f : Fin L → Fin d := fun a =>
      if ha : a.val < L - 1 then pref ⟨a.val, ha⟩ else x
    have hf_inj : Function.Injective f := by
      intro a b hab
      dsimp only [f] at hab
      by_cases ha : a.val < L - 1 <;> by_cases hb : b.val < L - 1
      · simp only [ha, hb, ↓reduceDIte] at hab
        have hEq : (⟨a.val, ha⟩ : Fin (L - 1)) = ⟨b.val, hb⟩ := pref.injective hab
        exact Fin.ext (congrArg (fun z : Fin (L - 1) => z.val) hEq)
      · simp only [ha, hb, ↓reduceDIte] at hab
        exact absurd (Finset.mem_image.mpr ⟨⟨a.val, ha⟩, Finset.mem_univ _, hab⟩) hx_not
      · simp only [ha, hb, ↓reduceDIte] at hab
        exact absurd (Finset.mem_image.mpr ⟨⟨b.val, hb⟩, Finset.mem_univ _, hab.symm⟩) hx_not
      · exact Fin.ext (by omega)
    refine ⟨⟨f, hf_inj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a => by simp [f, a.isLt]⟩, ?_⟩
    simp [f]

/-- **Packing Upper Bound on Hybrid Success Probability (`≤ 1/6`)**:
If `μt j` is a probability measure on ANY measurable transcript space `Ω` that depends ONLY on
`j 0, ..., j (L - 2)` (in particular, if it depends only on `j 0, ..., j (m_k - 1)` with `m_k ≤ L - 1`),
then for `L ≥ 2` and `d ≥ 4 L`, ANY estimator `est : Ω → (Fin d → Bool) → ℝ` with measurable
success events achieves average success probability at most `1 / 6` under `μt`! -/
theorem packing_avg_prob_le_sixth {Ω : Type*} [MeasurableSpace Ω]
    {d L : ℕ} (hL : 2 ≤ L) (hd : 4 * L ≤ d)
    (μt : (Fin L ↪ Fin d) → Measure Ω) [∀ j, IsProbabilityMeasure (μt j)]
    (hdep : ∀ j₁ j₂ : Fin L ↪ Fin d,
      (∀ a : Fin L, a.val < L - 1 → j₁ a = j₂ a) → μt j₁ = μt j₂)
    (est : Ω → (Fin d → Bool) → ℝ)
    (hGood_m : ∀ j : Fin L ↪ Fin d,
      MeasurableSet {z : Ω | excessSqRisk (est z) j < 1 / (8 * (L : ℝ) ^ 2)}) :
    (Fintype.card (Fin L ↪ Fin d) : ℝ)⁻¹ *
      ∑ j : Fin L ↪ Fin d,
        (μt j {z | excessSqRisk (est z) j < 1 / (8 * (L : ℝ) ^ 2)}).toReal ≤ 1 / 6 := by
  classical
  refine avg_staircase_le_of_prefix_avg_le (by omega) (Nat.sub_le L 1) _ (1 / 6) fun pref => ?_
  have hcard : (extSet (Nat.sub_le L 1) pref).card = d - (L - 1) := card_extSet_pred (by omega) pref
  have hcard_ge7 : 7 ≤ (extSet (Nat.sub_le L 1) pref).card := by omega
  have hne : (extSet (Nat.sub_le L 1) pref).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨j₀, hj₀⟩ := hne
  have hμ_const : ∀ j ∈ extSet (Nat.sub_le L 1) pref, μt j = μt j₀ := by
    intro j hj
    refine hdep j j₀ fun a ha => ?_
    have h1 := (Finset.mem_filter.mp hj).2 ⟨a.val, ha⟩
    have h2 := (Finset.mem_filter.mp hj₀).2 ⟨a.val, ha⟩
    exact h1.trans h2.symm
  -- The good events `{z | excessSqRisk (est z) j < 1/(8L²)}` are pairwise disjoint across j ∈ extSet pref!
  let E : (Fin L ↪ Fin d) → Set Ω := fun j =>
    {z : Ω | excessSqRisk (est z) j < 1 / (8 * (L : ℝ) ^ 2)}
  have hdisj : Set.PairwiseDisjoint (extSet (Nat.sub_le L 1) pref : Set (Fin L ↪ Fin d)) E := by
    intro j₁ hj₁ j₂ hj₂ hne_j
    change Disjoint (E j₁) (E j₂)
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    have hpref12 : ∀ a : Fin L, a.val < L - 1 → j₁ a = j₂ a := fun a ha =>
      ((Finset.mem_filter.mp hj₁).2 ⟨a.val, ha⟩).trans
        ((Finset.mem_filter.mp hj₂).2 ⟨a.val, ha⟩).symm
    have hlast_ne : j₁ ⟨L - 1, by omega⟩ ≠ j₂ ⟨L - 1, by omega⟩ := by
      intro heq
      apply hne_j
      refine Function.Embedding.ext fun a => ?_
      by_cases ha : a.val < L - 1
      · exact hpref12 a ha
      · have ha_lt := a.isLt
        have ha_eq : a = ⟨L - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [ha_eq, heq]
    exact staircase_packing_last_coord (by omega) (est z) hpref12 hlast_ne hz₁ hz₂
  have hsum_le1 :
      ∑ j ∈ extSet (Nat.sub_le L 1) pref, (μt j (E j)).toReal ≤ 1 := by
    have hcongr : ∑ j ∈ extSet (Nat.sub_le L 1) pref, (μt j (E j)).toReal =
        ∑ j ∈ extSet (Nat.sub_le L 1) pref, (μt j₀ (E j)).toReal :=
      Finset.sum_congr rfl fun j hj => by rw [hμ_const j hj]
    rw [hcongr, ← ENNReal.toReal_sum (fun j _ => measure_ne_top (μt j₀) (E j)),
        ← measure_biUnion_finset hdisj (fun j _ => hGood_m j)]
    exact ((ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mpr prob_le_one).trans_eq
      ENNReal.toReal_one
  have hcard_r : (7 : ℝ) ≤ ((extSet (Nat.sub_le L 1) pref).card : ℝ) := by exact_mod_cast hcard_ge7
  have hcard_pos : (0 : ℝ) < ((extSet (Nat.sub_le L 1) pref).card : ℝ) := by linarith
  calc ((extSet (Nat.sub_le L 1) pref).card : ℝ)⁻¹ *
        ∑ j ∈ extSet (Nat.sub_le L 1) pref, (μt j (E j)).toReal
      ≤ ((extSet (Nat.sub_le L 1) pref).card : ℝ)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left hsum_le1 (by positivity)
    _ ≤ (7 : ℝ)⁻¹ := by
        rw [mul_one]; exact inv_anti₀ (by norm_num) hcard_r
    _ ≤ 1 / 6 := by norm_num

/-- **Pinsker + Cauchy–Schwarz Average-KL Lower Bound**:
If `Avg_j μ_j(Good_j) ≥ p_real`, `Avg_j μt_j(Good_j) ≤ 1/6`, and `klDiv (μt j) (μ j) ≠ ⊤`, then
`2 * (p_real - 1 / 6) ^ 2 ≤ Avg_j (klDiv (μt j) (μ j)).toReal`. -/
theorem avg_klDiv_ge_of_avg_prob_gap {Ω ι : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Ω]
    (μt μ : ι → Measure Ω) [∀ j, IsProbabilityMeasure (μt j)] [∀ j, IsProbabilityMeasure (μ j)]
    (hkl_fin : ∀ j, klDiv (μt j) (μ j) ≠ ⊤)
    (Good : ι → Set Ω) (hGood_m : ∀ j, MeasurableSet (Good j))
    {p_real : ℝ} (hp : 1 / 6 ≤ p_real)
    (hreal : p_real ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, (μ j (Good j)).toReal)
    (hhyb : (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, (μt j (Good j)).toReal ≤ 1 / 6) :
    2 * (p_real - 1 / 6) ^ 2 ≤
      (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, (klDiv (μt j) (μ j)).toReal := by
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have htv_avg : p_real - 1 / 6 ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, tvProb (μt j) (μ j) := by
    have hdiff : p_real - 1 / 6 ≤
        (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, ((μ j (Good j)).toReal - (μt j (Good j)).toReal) := by
      rw [Finset.sum_sub_distrib, mul_sub]
      linarith
    refine hdiff.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by positivity))
    have habs := abs_sub_le_tvProb (μt j) (μ j) (hGood_m j)
    rw [abs_sub_comm] at habs
    exact (le_abs_self _).trans habs
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun _ => (1 : ℝ)) (fun j => tvProb (μt j) (μ j))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
  have hsq_avg :
      ((Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, tvProb (μt j) (μ j)) ^ 2 ≤
        (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, (tvProb (μt j) (μ j)) ^ 2 := by
    rw [mul_pow, inv_pow]
    have hdiv := mul_le_mul_of_nonneg_left hcs (by positivity : (0 : ℝ) ≤ ((Fintype.card ι : ℝ) ^ 2)⁻¹)
    calc ((Fintype.card ι : ℝ) ^ 2)⁻¹ * (∑ j : ι, tvProb (μt j) (μ j)) ^ 2
        ≤ ((Fintype.card ι : ℝ) ^ 2)⁻¹ * ((Fintype.card ι : ℝ) * ∑ j : ι, (tvProb (μt j) (μ j)) ^ 2) := hdiv
      _ = (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, (tvProb (μt j) (μ j)) ^ 2 := by
          field_simp [hcard_pos.ne']
  have hgap_sq : (p_real - 1 / 6) ^ 2 ≤ ((Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, tvProb (μt j) (μ j)) ^ 2 := by
    have hnn : 0 ≤ p_real - 1 / 6 := by linarith
    nlinarith
  have hpinsk :
      2 * ((Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, (tvProb (μt j) (μ j)) ^ 2) ≤
        (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, (klDiv (μt j) (μ j)).toReal := by
    rw [mul_left_comm, Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun j _ => pinsker_inequality_real (μt j) (μ j) (hkl_fin j)) (by positivity)
  linarith

/-- **Public-Randomness Seed-Selection Lemma (Prior-Average Extraction)**:
On any measurable probability space `(𝒰, μ_U)` and any nonempty finite target index set `ι`,
if conditional success probabilities `s : 𝒰 → ι → ℝ` are integrable in `u` for each `j : ι` and
satisfy `c ≤ ∫ u, s u j ∂μ_U` for every `j`, then there exists a fixed seed `u : 𝒰` whose
uniform-prior average success satisfies `c ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ j, s u j`.
Notice that this avoids the unsound quantifier exchange `∀ j, E_U[s(U,j)] ≥ c ⟹ ∃ u, ∀ j, s(u,j) ≥ c`. -/
theorem exists_seed_avg_ge_of_integral_ge
    {𝒰 ι : Type*} [MeasurableSpace 𝒰] (μ_U : Measure 𝒰) [IsProbabilityMeasure μ_U]
    [Fintype ι] [Nonempty ι]
    (s : 𝒰 → ι → ℝ) (c : ℝ)
    (hint : ∀ j : ι, Integrable (fun u => s u j) μ_U)
    (havg : ∀ j : ι, c ≤ ∫ u, s u j ∂μ_U) :
    ∃ u : 𝒰, c ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, s u j := by
  let f : 𝒰 → ℝ := fun u => (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, s u j
  have hf_int : Integrable f μ_U :=
    (integrable_finset_sum_local μ_U Finset.univ fun j _ => hint j).const_mul _
  have hc_le : c ≤ ∫ u, f u ∂μ_U := by
    calc c = (Fintype.card ι : ℝ)⁻¹ * ∑ _j : ι, c := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, ∫ u, s u j ∂μ_U :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => havg j) (by positivity)
      _ = ∫ u, f u ∂μ_U := by
            rw [← integral_finset_sum_local μ_U Finset.univ fun j _ => hint j, ← integral_const_mul]
  by_contra hno
  push Not at hno
  let g : 𝒰 → ℝ := fun u => c - f u
  have hg_pos : ∀ u : 𝒰, 0 < g u := fun u => sub_pos.mpr (hno u)
  have hg_int : Integrable g μ_U := (integrable_const c).sub hf_int
  have hg_int_nonpos : ∫ u, g u ∂μ_U ≤ 0 := by
    have heq : ∫ u, g u ∂μ_U = c - ∫ u, f u ∂μ_U := by
      rw [integral_sub (integrable_const c) hf_int, integral_const]
      simp
    linarith
  have hg_int_pos : 0 < ∫ u, g u ∂μ_U := by
    obtain ⟨g', hg'_sm, hgg'⟩ := hg_int.aestronglyMeasurable
    have hsupp_ne : μ_U (Function.support (fun u => ENNReal.ofReal (g' u))) ≠ 0 := by
      intro h0
      have hae0 : ∀ᵐ u ∂μ_U, ENNReal.ofReal (g' u) = 0 := by
        rw [ae_iff]
        convert h0 using 2
        ext u; simp [Function.mem_support]
      have hcontra : ∀ᵐ u ∂μ_U, False := by
        filter_upwards [hgg', hae0] with u hu h0u
        rw [← hu] at h0u
        exact (ENNReal.ofReal_pos.mpr (hg_pos u)).ne' h0u
      rw [ae_iff] at hcontra
      simp at hcontra
    have hlint' : 0 < ∫⁻ u, ENNReal.ofReal (g' u) ∂μ_U :=
      (lintegral_pos_iff_support hg'_sm.measurable.ennreal_ofReal).mpr (pos_iff_ne_zero.mpr hsupp_ne)
    have hlint_eq : ∫⁻ u, ENNReal.ofReal (g' u) ∂μ_U = ∫⁻ u, ENNReal.ofReal (g u) ∂μ_U :=
      lintegral_congr_ae (hgg'.mono fun u hu => by dsimp only; rw [hu])
    have hlint : 0 < ∫⁻ u, ENNReal.ofReal (g u) ∂μ_U := hlint_eq ▸ hlint'
    rw [← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ fun u => (hg_pos u).le)] at hlint
    exact ENNReal.ofReal_pos.mp hlint
  linarith

/-- **Joint Public-Seed and Independent-Estimator-Coin Selection Lemma**:
Given arbitrary probability spaces `(𝒰, μ_U)` (public randomness) and `(𝒲, μ_W)` (independent
estimator coins), if `c ≤ ∫ u, (∫ w, s u w j ∂μ_W) ∂μ_U` for all `j : ι`, then there exist fixed
`(u, w)` with `c ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ j, s u w j`. -/
theorem exists_seed_and_coin_avg_ge
    {𝒰 𝒲 ι : Type*} [MeasurableSpace 𝒰] [MeasurableSpace 𝒲]
    (μ_U : Measure 𝒰) [IsProbabilityMeasure μ_U]
    (μ_W : Measure 𝒲) [IsProbabilityMeasure μ_W]
    [Fintype ι] [Nonempty ι]
    (s : 𝒰 → 𝒲 → ι → ℝ) (c : ℝ)
    (hint_W : ∀ u j, Integrable (fun w => s u w j) μ_W)
    (hint_U : ∀ j, Integrable (fun u => ∫ w, s u w j ∂μ_W) μ_U)
    (havg : ∀ j : ι, c ≤ ∫ u, (∫ w, s u w j ∂μ_W) ∂μ_U) :
    ∃ (u : 𝒰) (w : 𝒲), c ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, s u w j := by
  obtain ⟨u, hu⟩ := exists_seed_avg_ge_of_integral_ge μ_U
    (fun u j => ∫ w, s u w j ∂μ_W) c hint_U havg
  have hu_int : c ≤ ∫ w, ((Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, s u w j) ∂μ_W := by
    rwa [← integral_finset_sum_local μ_W Finset.univ fun j _ => hint_W u j,
         ← integral_const_mul] at hu
  obtain ⟨w, hw⟩ := exists_seed_avg_ge_of_integral_ge μ_W
    (fun w (_ : Unit) => (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, s u w j) c
    (fun _ => (integrable_finset_sum_local μ_W Finset.univ fun j _ => hint_W u j).const_mul _)
    (fun _ => hu_int)
  refine ⟨u, w, ?_⟩
  simpa using hw

/-- **Prefix-Indexed Truncated Distribution Family** (`Proposition 4.1` / `prop:unified`, hypotheses (i)–(iii)):
Packages an arbitrary finite domain `𝒳`, full-support reference law `P₀`, prefix-indexed truncated
distributions `P j m` (`P_j^{(≤ m)}`), density floor `ρ ∈ [0, 1]` (permitting `ρ = 0`), and
per-round spectral contraction constant `κ ≥ 0` along the progressive truncation schedule
`m_t = progTrunc L k t = t * (⌈L / k⌉ - 1)`. -/
structure TruncatedFamily (d L k : ℕ) (𝒳 : Type*) [Fintype 𝒳] where
  /-- Full-support reference distribution `P₀` on `𝒳`. -/
  P₀ : 𝒳 → ℝ
  /-- Full support: `0 < P₀ x` for all `x ∈ 𝒳`. -/
  hP₀_pos : ∀ x, 0 < P₀ x
  /-- Normalization: `∑ x, P₀ x = 1`. -/
  hP₀_sum : ∑ x, P₀ x = 1
  /-- Truncated distributions `P j m` (`P_j^{(≤ m)}`). -/
  P : (Fin L ↪ Fin d) → ℕ → 𝒳 → ℝ
  /-- Nonnegativity of every `P j m`. -/
  hP_nn : ∀ j m x, 0 ≤ P j m x
  /-- Normalization of every `P j m`. -/
  hP_sum : ∀ j m, ∑ x, P j m x = 1
  /-- Base truncation: `P_j^{(≤ 0)} = P₀`. -/
  hP_zero : ∀ j x, P j 0 x = P₀ x
  /-- Hypothesis (i): `P_j^{(≤ m)}` depends only on `(j 0, ..., j (m - 1))`. -/
  hprefix_dep : ∀ (m : ℕ) (j₁ j₂ : Fin L ↪ Fin d),
    (∀ a : Fin L, a.val < m → j₁ a = j₂ a) → ∀ x, P j₁ m x = P j₂ m x
  /-- Density floor `ρ ∈ [0, 1]`. -/
  ρ : ℝ
  hρ_nn : 0 ≤ ρ
  hρ_le_one : ρ ≤ 1
  /-- Hypothesis (ii): `P_j^{(≤ m)}(x) ≥ ρ * P₀(x)` for all `m ≤ L`, `j`, `x`. -/
  hfloor : ∀ (j : Fin L ↪ Fin d) (m : ℕ), m ≤ L → ∀ x, ρ * P₀ x ≤ P j m x
  /-- Per-round spectral contraction constant `κ ≥ 0`. -/
  κ : ℝ
  hκ_nn : 0 ≤ κ
  /-- Hypothesis (iii): spectral contraction of `P_j - P_j^{(≤ m_{t+1})}` averaged over
  extensions of any length-`m_t` prefix `pref`. -/
  hspec : ∀ (t : Fin k) (hm₀ : progTrunc L k t.val ≤ L)
    (pref : Fin (progTrunc L k t.val) ↪ Fin d) (g : 𝒳 → ℝ),
    ((extSet hm₀ pref).card : ℝ)⁻¹ *
      ∑ j ∈ extSet hm₀ pref,
        (∑ x : 𝒳, g x * (P j L x - P j (progTrunc L k (t.val + 1)) x)) ^ 2 ≤
      κ * ∑ x : 𝒳, P₀ x * (g x) ^ 2

/-- Instantiation of `TruncatedFamily` for Sparse $L$-Step Staircase Regression (`def:staircase`),
with `P₀ = Unif`, `P j m = truncProb j m`, `ρ = 1 / 2`, and
`κ = 3 / (8 L² · C(d - m_{k-1}, q))` via `truncDensityRatio_bounds` and `weighted_parseval_fourier_contraction`. -/
noncomputable def staircaseTruncatedFamily {d L k : ℕ}
    (hL : 2 ≤ L) (hd : 4 * L ≤ d) (hk1 : 1 ≤ k) (hkL : k ≤ L) :
    TruncatedFamily d L k (StaircaseSample d) where
  P₀ := fun _ => unifSampleProb d
  hP₀_pos := fun _ => unifSampleProb_pos d
  hP₀_sum := sum_unifSampleProb d
  P := fun j m => truncProb j m
  hP_nn := fun j m xy => mul_nonneg (unifSampleProb_pos d).le
    (le_trans (by norm_num) (truncDensityRatio_bounds (by omega) j m xy).1)
  hP_sum := fun j m => sum_truncProb j m
  hP_zero := fun j xy => by unfold truncProb; rw [truncDensityRatio_zero, mul_one]
  hprefix_dep := fun m j₁ j₂ hpref xy => by
    unfold truncProb; rw [truncDensityRatio_prefix_congr hpref xy]
  ρ := 1 / 2
  hρ_nn := by norm_num
  hρ_le_one := by norm_num
  hfloor := fun j m _ xy => by
    unfold truncProb
    rw [mul_comm (1 / 2 : ℝ)]
    exact mul_le_mul_of_nonneg_left (truncDensityRatio_bounds (by omega) j m xy).1
      (unifSampleProb_pos d).le
  κ := 3 / (8 * (L : ℝ) ^ 2 * (Nat.choose (d - progTrunc L k (k - 1)) (ceilDiv L k) : ℝ))
  hκ_nn := by positivity
  hspec := fun t hm₀ pref g => by
    have hw := weighted_parseval_fourier_contraction hL hd hk1 hkL t.isLt pref g
    have hlhs :
        ∑ j ∈ extSet hm₀ pref,
          (∑ xy : StaircaseSample d,
            g xy * (truncProb j L xy - truncProb j (progTrunc L k (t.val + 1)) xy)) ^ 2 =
        ∑ j ∈ extSet hm₀ pref,
          (unifExp (fun xy =>
            g xy * (truncDensityRatio j L xy - truncDensityRatio j (progTrunc L k (t.val + 1)) xy))) ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1; unfold unifExp truncProb
      exact Finset.sum_congr rfl fun xy _ => by ring
    rw [hlhs]
    exact hw

/-- Algebraic ratio identity for sequential pure-LDP:
`exp (-ε) / max (1 / 2) (exp (-ε)) = min 1 (2 * exp (-ε))`. -/
lemma exp_neg_div_max_half (ε : ℝ) :
    Real.exp (-ε) / max (1 / 2 : ℝ) (Real.exp (-ε)) = min 1 (2 * Real.exp (-ε)) := by
  have he_pos : 0 < Real.exp (-ε) := Real.exp_pos (-ε)
  rcases le_total (1 / 2 : ℝ) (Real.exp (-ε)) with h | h
  · rw [max_eq_right h, div_self he_pos.ne', min_eq_left (by linarith)]
  · rw [max_eq_left h, min_eq_right (by linarith)]; ring

/-- Algebraic ratio identity for blackboard pure-LDP:
`exp (-ε) / (max (1 / 2) (exp (-ε))) ^ 2 = min (exp ε) (4 * exp (-ε))`. -/
lemma exp_neg_div_max_half_sq (ε : ℝ) :
    Real.exp (-ε) / (max (1 / 2 : ℝ) (Real.exp (-ε))) ^ 2 = min (Real.exp ε) (4 * Real.exp (-ε)) := by
  have he_pos : 0 < Real.exp (-ε) := Real.exp_pos (-ε)
  have hmul : Real.exp ε * Real.exp (-ε) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rcases le_total (1 / 2 : ℝ) (Real.exp (-ε)) with h | h
  · rw [max_eq_right h]
    have hlt : Real.exp ε ≤ 2 := by nlinarith
    have h4 : 2 ≤ 4 * Real.exp (-ε) := by linarith
    rw [min_eq_left (le_trans hlt h4)]
    field_simp [he_pos.ne']
    linarith
  · rw [max_eq_left h]
    have hge : 2 ≤ Real.exp ε := by nlinarith
    have h4 : 4 * Real.exp (-ε) ≤ 2 := by linarith
    rw [min_eq_right (le_trans h4 hge)]
    ring

/-- Helper: prefix dependence of the general blackboard progressive-hybrid round-`t` measure on
`j 0, ..., j (m_t - 1)` for any `TruncatedFamily d L k 𝒳` on standard Borel message spaces `𝒵`. -/
lemma bbHybrid_prefix_dep {n k d L : ℕ} {𝒳 ℛ 𝒵 : Type*}
    [Fintype 𝒳] [DecidableEq 𝒳] [MeasurableSpace ℛ]
    [MeasurableSpace 𝒵] [StandardBorelSpace 𝒵] [Nonempty 𝒵]
    (fam : TruncatedFamily d L k 𝒳)
    (prot : BlackboardProtocol n k 𝒳 ℛ 𝒵)
    {ε : ℝ} (hε : 0 ≤ ε)
    (t : ℕ) {j₁ j₂ : Fin L ↪ Fin d}
    (hpref : ∀ a : Fin L, a.val < progTrunc L k t → j₁ a = j₂ a) :
    adaptivePi (fun s _ => prot.bbRoundKernel fam.P₀ (fun x => (fam.hP₀_pos x).le) fam.hP₀_sum hε
      (fun r => fam.P j₁ (progTrunc L k (r + 1))) (fun _ => fam.hP_nn j₁ _) (fun _ => fam.hP_sum j₁ _) s) t () =
    adaptivePi (fun s _ => prot.bbRoundKernel fam.P₀ (fun x => (fam.hP₀_pos x).le) fam.hP₀_sum hε
      (fun r => fam.P j₂ (progTrunc L k (r + 1))) (fun _ => fam.hP_nn j₂ _) (fun _ => fam.hP_sum j₂ _) s) t () := by
  refine adaptivePi_congr t () fun s hs => ?_
  have hpref_s : ∀ a : Fin L, a.val < progTrunc L k (s + 1) → j₁ a = j₂ a := fun a ha =>
    hpref a (lt_of_lt_of_le ha (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hs)))
  have hP_eq : fam.P j₁ (progTrunc L k (s + 1)) = fam.P j₂ (progTrunc L k (s + 1)) := by
    funext x; exact fam.hprefix_dep (progTrunc L k (s + 1)) j₁ j₂ hpref_s x
  ext z E hE
  unfold BlackboardProtocol.bbRoundKernel
  split_ifs with hsk
  · simp only [piKernel_apply]
    congr 2
    funext i
    simp only [BlackboardProtocol.bbUserKernel_apply, hP_eq]
  · rfl

/-- Helper: per-user uniform KL upper bound, finiteness, and `αt_min` lower bound at EVERY history `z`
for the general standard-Borel blackboard progressive hybrid (`Proposition 4.1(2)`). -/
lemma bbHybrid_user_props {n k d L : ℕ} {𝒳 ℛ 𝒵 : Type*}
    [Fintype 𝒳] [DecidableEq 𝒳] [MeasurableSpace ℛ]
    [MeasurableSpace 𝒵] [StandardBorelSpace 𝒵] [Nonempty 𝒵]
    (hL : 2 ≤ L) (hk1 : 1 ≤ k) (_hkL : k ≤ L)
    (fam : TruncatedFamily d L k 𝒳)
    (prot : BlackboardProtocol n k 𝒳 ℛ 𝒵)
    {ε : ℝ} (hε : 0 ≤ ε)
    (t : Fin k) (i : Fin n) (z : Fin t.val → Fin n → 𝒵)
    (j : Fin L ↪ Fin d) :
    let γ_min : ℝ := max fam.ρ (Real.exp (-ε))
    let αt_min : ℝ := if k = L then (1 : ℝ) else γ_min
    let hP₀_nn : ∀ x, 0 ≤ fam.P₀ x := fun x => (fam.hP₀_pos x).le
    klDiv (prot.bbUserKernel fam.P₀ hP₀_nn fam.hP₀_sum ε (fam.P j (progTrunc L k (t.val + 1))) t.val t.isLt i z)
          (prot.bbUserKernel fam.P₀ hP₀_nn fam.hP₀_sum ε (fam.P j L) t.val t.isLt i z) ≤
      ENNReal.ofReal ((Real.exp ε) ^ 2 / (2 * γ_min ^ 2)) ∧
    αt_min ≤ ∫ zi', (∑ x, fam.P j (progTrunc L k (t.val + 1)) x *
        prot.cStep fam.P₀ ε t.val t.isLt i (z, zi') x)
        ∂(prot.p0StepKernel fam.P₀ hP₀_nn fam.hP₀_sum t.val t.isLt i z) := by
  classical
  intro γ_min αt_min hP₀_nn
  have hγ_min_pos : 0 < γ_min := lt_of_lt_of_le (Real.exp_pos (-ε)) (le_max_right _ _)
  have hm_le : progTrunc L k (t.val + 1) ≤ L :=
    le_of_lt (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt t.isLt))
      (progTrunc_last_lt (by omega) hk1))
  let p0z := prot.p0StepKernel fam.P₀ hP₀_nn fam.hP₀_sum t.val t.isLt i z
  have : IsProbabilityMeasure p0z :=
    IsMarkovKernel.isProbabilityMeasure z
  have hc_bd : ∀ zi' x,
      Real.exp (-ε) ≤ prot.cStep fam.P₀ ε t.val t.isLt i (z, zi') x ∧
      prot.cStep fam.P₀ ε t.val t.isLt i (z, zi') x ≤ Real.exp ε :=
    fun zi' x => prot.cStep_bounds fam.P₀ hε t.val t.isLt i (z, zi') x
  have hγ_m : ∀ (m : ℕ), Measurable (fun zi' : 𝒵 =>
      ∑ x, fam.P j m x * prot.cStep fam.P₀ ε t.val t.isLt i (z, zi') x) := fun m =>
    Finset.measurable_sum _ fun x _ =>
      measurable_const.mul ((prot.cStep_measurable fam.P₀ ε t.val t.isLt i x).comp measurable_prodMk_left)
  have hγ_bd : ∀ (m : ℕ), m ≤ L → ∀ (zi' : 𝒵),
      γ_min ≤ ∑ x, fam.P j m x * prot.cStep fam.P₀ ε t.val t.isLt i (z, zi') x ∧
      ∑ x, fam.P j m x * prot.cStep fam.P₀ ε t.val t.isLt i (z, zi') x ≤ Real.exp ε := by
    intro m hm zi'
    constructor
    · refine max_le ?_ ?_
      · calc fam.ρ = fam.ρ * ∑ x, fam.P₀ x * prot.cStep fam.P₀ ε t.val t.isLt i (z, zi') x := by
              rw [prot.cStep_mean_one fam.hP₀_sum, mul_one]
          _ = ∑ x, (fam.ρ * fam.P₀ x) * prot.cStep fam.P₀ ε t.val t.isLt i (z, zi') x := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ ∑ x, fam.P j m x * prot.cStep fam.P₀ ε t.val t.isLt i (z, zi') x :=
              Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (fam.hfloor j m hm x)
                (le_trans (Real.exp_pos _).le (hc_bd zi' x).1)
      · calc Real.exp (-ε) = ∑ x, fam.P j m x * Real.exp (-ε) := by
              rw [← Finset.sum_mul, fam.hP_sum, one_mul]
          _ ≤ ∑ x, fam.P j m x * prot.cStep fam.P₀ ε t.val t.isLt i (z, zi') x :=
              Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hc_bd zi' x).1 (fam.hP_nn j m x)
    · calc ∑ x, fam.P j m x * prot.cStep fam.P₀ ε t.val t.isLt i (z, zi') x
          ≤ ∑ x, fam.P j m x * Real.exp ε :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hc_bd zi' x).2 (fam.hP_nn j m x)
        _ = Real.exp ε := by rw [← Finset.sum_mul, fam.hP_sum, one_mul]
  have hγ_int : ∀ m, m ≤ L → Integrable (fun zi' => ∑ x, fam.P j m x * prot.cStep fam.P₀ ε t.val t.isLt i (z, zi') x) p0z :=
    fun m hm => Integrable.of_bound (hγ_m m).aestronglyMeasurable (Real.exp ε)
      (ae_of_all _ fun zi' => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_trans hγ_min_pos.le (hγ_bd m hm zi').1)]
        exact (hγ_bd m hm zi').2)
  have hα_ge : ∀ m : ℕ, m ≤ L → γ_min ≤ ∫ zi',
      (∑ x, fam.P j m x * prot.cStep fam.P₀ ε t.val t.isLt i (z, zi') x) ∂p0z := fun m hm => by
    calc γ_min = ∫ _zi', γ_min ∂p0z := by simp
      _ ≤ _ := integral_mono (integrable_const _) (hγ_int m hm) (fun zi' => (hγ_bd m hm zi').1)
  have hkl_le :
      klDiv (prot.bbUserKernel fam.P₀ hP₀_nn fam.hP₀_sum ε (fam.P j (progTrunc L k (t.val + 1))) t.val t.isLt i z)
            (prot.bbUserKernel fam.P₀ hP₀_nn fam.hP₀_sum ε (fam.P j L) t.val t.isLt i z) ≤
        ENNReal.ofReal ((Real.exp ε) ^ 2 / (2 * γ_min ^ 2)) := by
    rw [prot.bbUserKernel_apply, prot.bbUserKernel_apply]
    have hbel := (conditional_bregman_kl_elimination_ennreal p0z
      (hγ_m (progTrunc L k (t.val + 1))) (hγ_m L)
      (fun zi' => lt_of_lt_of_le hγ_min_pos (hγ_bd _ hm_le zi').1)
      (fun zi' => lt_of_lt_of_le hγ_min_pos (hγ_bd L le_rfl zi').1)
      (hγ_int _ hm_le) (hγ_int L le_rfl)).2.2
    refine hbel.trans ?_
    have hαt_ge : γ_min ≤ ∫ zi', (∑ x, fam.P j (progTrunc L k (t.val + 1)) x *
        prot.cStep fam.P₀ ε t.val t.isLt i (z, zi') x) ∂p0z := hα_ge _ hm_le
    have hcoef : ENNReal.ofReal (1 / (2 * ∫ zi', (∑ x, fam.P j (progTrunc L k (t.val + 1)) x *
        prot.cStep fam.P₀ ε t.val t.isLt i (z, zi') x) ∂p0z)) ≤ ENNReal.ofReal (1 / (2 * γ_min)) :=
      ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by positivity) (by linarith))
    have hint_le : ∫⁻ zi', ENNReal.ofReal
          (((∑ x, fam.P j (progTrunc L k (t.val + 1)) x * prot.cStep fam.P₀ ε t.val t.isLt i (z, zi') x) -
            (∑ x, fam.P j L x * prot.cStep fam.P₀ ε t.val t.isLt i (z, zi') x)) ^ 2 /
            min (∑ x, fam.P j (progTrunc L k (t.val + 1)) x * prot.cStep fam.P₀ ε t.val t.isLt i (z, zi') x)
                (∑ x, fam.P j L x * prot.cStep fam.P₀ ε t.val t.isLt i (z, zi') x)) ∂p0z ≤
        ENNReal.ofReal ((Real.exp ε) ^ 2 / γ_min) := by
      calc _ ≤ ∫⁻ _zi', ENNReal.ofReal ((Real.exp ε) ^ 2 / γ_min) ∂p0z := by
            refine lintegral_mono fun zi' => ENNReal.ofReal_le_ofReal ?_
            have h1 := hγ_bd (progTrunc L k (t.val + 1)) hm_le zi'
            have h2 := hγ_bd L le_rfl zi'
            refine div_le_div₀ (sq_nonneg _) ?_ hγ_min_pos (le_min h1.1 h2.1)
            have hdiff_hi : (∑ x, fam.P j (progTrunc L k (t.val + 1)) x * prot.cStep fam.P₀ ε t.val t.isLt i (z, zi') x) -
                (∑ x, fam.P j L x * prot.cStep fam.P₀ ε t.val t.isLt i (z, zi') x) ≤ Real.exp ε := by linarith
            have hdiff_lo : -(Real.exp ε) ≤ (∑ x, fam.P j (progTrunc L k (t.val + 1)) x * prot.cStep fam.P₀ ε t.val t.isLt i (z, zi') x) -
                (∑ x, fam.P j L x * prot.cStep fam.P₀ ε t.val t.isLt i (z, zi') x) := by linarith
            nlinarith
        _ = ENNReal.ofReal ((Real.exp ε) ^ 2 / γ_min) := by simp
    calc ENNReal.ofReal (1 / (2 * ∫ zi', _ ∂p0z)) * ∫⁻ zi', _ ∂p0z
        ≤ ENNReal.ofReal (1 / (2 * γ_min)) * ENNReal.ofReal ((Real.exp ε) ^ 2 / γ_min) :=
          mul_le_mul' hcoef hint_le
      _ = ENNReal.ofReal ((1 / (2 * γ_min)) * ((Real.exp ε) ^ 2 / γ_min)) :=
          (ENNReal.ofReal_mul (by positivity)).symm
      _ = ENNReal.ofReal ((Real.exp ε) ^ 2 / (2 * γ_min ^ 2)) := by congr 1; ring
  refine ⟨hkl_le, ?_⟩
  dsimp only [αt_min]
  split_ifs with hkEq
  · subst hkEq
    rw [progTrunc_eq_zero_of_eq (by omega)]
    simp_rw [fam.hP_zero, prot.cStep_mean_one fam.hP₀_sum]
    simp
  · exact hα_ge _ hm_le

/-- **Proposition 4.1(2) (`prop:unified`, General Blackboard Progressive-Hybrid KL Contraction on Standard Borel Message Spaces)**:
For ANY prefix-indexed `TruncatedFamily d L k 𝒳` (arbitrary finite domain `𝒳`, full-support `P₀`,
density floor `ρ ∈ [0, 1]` including `ρ = 0`, and spectral contraction `κ ≥ 0`) and ANY `k`-round
standard-Borel blackboard pure `ε`-LDP protocol `prot : BlackboardProtocol n k 𝒳 ℛ 𝒵`
(`prot.IsPureLDP ε`, with arbitrary measurable persistent private tapes `(ℛ, ρ)` and fixed public
seed), the progressive hybrid `bbHybrid j` satisfies:
1. `∀ j, IsProbabilityMeasure (bbHybrid j)`;
2. `bbHybrid j` depends ONLY on `(j 0, ..., j (m_k - 1))` where `m_k = progTrunc L k k < L`;
3. `∀ j, klDiv (bbHybrid j) (prot.transcriptLaw (fam.P j L)) ≠ ⊤`;
4. `Avg_j (klDiv (bbHybrid j) (prot.transcriptLaw (fam.P j L))).toReal`
   `  ≤ (k * n * κ) / (2 * αt_min * γ_min) * exp (-ε) * (exp ε - 1)²`,
   where `γ_min = max ρ (exp (-ε))`, `αt_min = 1` if `k = L`, and `αt_min = γ_min` otherwise. -/
theorem proposition_4_1_blackboard
    {n k d L : ℕ} {𝒳 ℛ 𝒵 : Type*}
    [Fintype 𝒳] [DecidableEq 𝒳] [MeasurableSpace ℛ]
    [MeasurableSpace 𝒵] [StandardBorelSpace 𝒵] [Nonempty 𝒵]
    (hL : 2 ≤ L) (hd : L ≤ d) (hk1 : 1 ≤ k) (hkL : k ≤ L)
    (fam : TruncatedFamily d L k 𝒳)
    (prot : BlackboardProtocol n k 𝒳 ℛ 𝒵)
    {ε : ℝ} (hε : 0 ≤ ε) (hDP : prot.IsPureLDP ε) :
    let bbHybrid : (Fin L ↪ Fin d) → Measure (Fin k → Fin n → 𝒵) := fun j =>
      adaptivePi (fun t _ => prot.bbRoundKernel fam.P₀ (fun x => (fam.hP₀_pos x).le) fam.hP₀_sum hε
        (fun s => fam.P j (progTrunc L k (s + 1))) (fun _ => fam.hP_nn j _) (fun _ => fam.hP_sum j _) t) k ()
    let γ_min : ℝ := max fam.ρ (Real.exp (-ε))
    let αt_min : ℝ := if k = L then (1 : ℝ) else γ_min
    (∀ j, IsProbabilityMeasure (bbHybrid j)) ∧
    (∀ j₁ j₂ : Fin L ↪ Fin d,
      (∀ a : Fin L, a.val < progTrunc L k k → j₁ a = j₂ a) → bbHybrid j₁ = bbHybrid j₂) ∧
    (∀ j, klDiv (bbHybrid j) (prot.transcriptLaw (fam.P j L)) ≠ ⊤) ∧
    (Fintype.card (Fin L ↪ Fin d) : ℝ)⁻¹ *
      ∑ j : Fin L ↪ Fin d,
        (klDiv (bbHybrid j) (prot.transcriptLaw (fam.P j L))).toReal ≤
      ((k : ℝ) * (n : ℝ) * fam.κ) / (2 * αt_min * γ_min) *
        (Real.exp (-ε) * (Real.exp ε - 1) ^ 2) := by
  classical
  intro bbHybrid γ_min αt_min
  have hP₀_nn : ∀ x : 𝒳, 0 ≤ fam.P₀ x := fun x => (fam.hP₀_pos x).le
  have : StandardBorelSpace (Fin n → 𝒵) := inferInstance
  have : MeasurableSpace.CountablyGenerated (Fin n → 𝒵) := inferInstance
  have hmk_hyb : ∀ (j : Fin L ↪ Fin d) (s : ℕ) (u : Unit),
      IsMarkovKernel (prot.bbRoundKernel fam.P₀ hP₀_nn fam.hP₀_sum hε
        (fun r => fam.P j (progTrunc L k (r + 1))) (fun r => fam.hP_nn j _) (fun r => fam.hP_sum j _) s) :=
    fun j s _ => prot.isMarkovKernel_bbRoundKernel fam.P₀ hP₀_nn fam.hP₀_sum hε _ _ _ s
  have hmk_real : ∀ (j : Fin L ↪ Fin d) (s : ℕ) (u : Unit),
      IsMarkovKernel (prot.bbRoundKernel fam.P₀ hP₀_nn fam.hP₀_sum hε
        (fun _ => fam.P j L) (fun _ => fam.hP_nn j L) (fun _ => fam.hP_sum j L) s) :=
    fun j s _ => prot.isMarkovKernel_bbRoundKernel fam.P₀ hP₀_nn fam.hP₀_sum hε _ _ _ s
  have hprob_hyb : ∀ j, IsProbabilityMeasure (bbHybrid j) :=
    fun j => @instIsProbabilityMeasureAdaptivePi _ _ _ _ (hmk_hyb j) k ()
  have hdep_mk : ∀ j₁ j₂ : Fin L ↪ Fin d,
      (∀ a : Fin L, a.val < progTrunc L k k → j₁ a = j₂ a) → bbHybrid j₁ = bbHybrid j₂ :=
    fun _ _ hpref => bbHybrid_prefix_dep fam prot hε k hpref
  have hγ_min_pos : 0 < γ_min := lt_of_lt_of_le (Real.exp_pos (-ε)) (le_max_right _ _)
  have hαt_min_pos : 0 < αt_min := by
    dsimp [αt_min]; split_ifs
    · exact zero_lt_one
    · exact hγ_min_pos
  set C_kl : ℝ := (Real.exp ε) ^ 2 / (2 * γ_min ^ 2)
  have hC_kl_nn : 0 ≤ C_kl := by positivity
  have huser_props := fun (t : Fin k) (i : Fin n) (z : Fin t.val → Fin n → 𝒵) (j : Fin L ↪ Fin d) =>
    bbHybrid_user_props hL hk1 hkL fam prot hε t i z j
  let μ_t : (Fin L ↪ Fin d) → (t : Fin k) → Measure (Fin t.val → Fin n → 𝒵) := fun j t =>
    adaptivePi (fun s _ => prot.bbRoundKernel fam.P₀ hP₀_nn fam.hP₀_sum hε
      (fun r => fam.P j (progTrunc L k (r + 1))) (fun r => fam.hP_nn j _) (fun r => fam.hP_sum j _) s) t.val ()
  have hprob_μt : ∀ j t, IsProbabilityMeasure (μ_t j t) := fun j t =>
    @instIsProbabilityMeasureAdaptivePi _ _ _ _ (hmk_hyb j) t.val ()
  let uKL : (Fin L ↪ Fin d) → (t : Fin k) → Fin n → (Fin t.val → Fin n → 𝒵) → ℝ := fun j t i z =>
    (klDiv (prot.bbUserKernel fam.P₀ hP₀_nn fam.hP₀_sum ε (fam.P j (progTrunc L k (t.val + 1))) t.val t.isLt i z)
           (prot.bbUserKernel fam.P₀ hP₀_nn fam.hP₀_sum ε (fam.P j L) t.val t.isLt i z)).toReal
  have huKL_m : ∀ j t i, Measurable (uKL j t i) := fun j t i => by
    have : IsMarkovKernel (prot.bbUserKernel fam.P₀ hP₀_nn fam.hP₀_sum ε (fam.P j (progTrunc L k (t.val + 1))) t.val t.isLt i) :=
      prot.isMarkovKernel_bbUserKernel fam.P₀ hP₀_nn fam.hP₀_sum hε (fam.hP_nn j _) (fam.hP_sum j _) t.val t.isLt i
    have : IsMarkovKernel (prot.bbUserKernel fam.P₀ hP₀_nn fam.hP₀_sum ε (fam.P j L) t.val t.isLt i) :=
      prot.isMarkovKernel_bbUserKernel fam.P₀ hP₀_nn fam.hP₀_sum hε (fam.hP_nn j L) (fam.hP_sum j L) t.val t.isLt i
    exact (measurable_klDiv_kernel _ _).ennreal_toReal
  have huKL_bd : ∀ j t i z, uKL j t i z ≤ C_kl := fun j t i z => by
    have h1 := (huser_props t i z j).1
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rwa [ENNReal.toReal_ofReal hC_kl_nn] at h2
  have huKL_int : ∀ j₁ j₂ t, Integrable (fun z => ∑ i : Fin n, uKL j₁ t i z) (μ_t j₂ t) := fun j₁ j₂ t => by
    have := hprob_μt j₂ t
    refine Integrable.of_bound
      (Finset.measurable_sum _ fun i _ => huKL_m j₁ t i).aestronglyMeasurable
      ((n : ℝ) * C_kl) (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i _ => ENNReal.toReal_nonneg)]
    calc ∑ i : Fin n, uKL j₁ t i z ≤ ∑ _i : Fin n, C_kl := Finset.sum_le_sum fun i _ => huKL_bd j₁ t i z
      _ = (n : ℝ) * C_kl := by simp [Finset.sum_const, nsmul_eq_mul]
  -- Exact round-by-round KL evaluation and finiteness via klDiv_adaptivePi_eq_sum_lintegral
  have hround_lint : ∀ j t,
      ∫⁻ z, klDiv (prot.bbRoundKernel fam.P₀ hP₀_nn fam.hP₀_sum hε
              (fun r => fam.P j (progTrunc L k (r + 1))) (fun r => fam.hP_nn j _) (fun r => fam.hP_sum j _) t.val z)
            (prot.bbRoundKernel fam.P₀ hP₀_nn fam.hP₀_sum hε
              (fun _ => fam.P j L) (fun _ => fam.hP_nn j L) (fun _ => fam.hP_sum j L) t.val z) ∂(μ_t j t) =
        ENNReal.ofReal (∫ z, (∑ i : Fin n, uKL j t i z) ∂(μ_t j t)) := by
    intro j t
    rw [ofReal_integral_eq_lintegral_ofReal (huKL_int j j t)
      (ae_of_all _ fun z => Finset.sum_nonneg fun i _ => ENNReal.toReal_nonneg)]
    refine lintegral_congr fun z => ?_
    simp only [BlackboardProtocol.bbRoundKernel, t.isLt, ↓reduceDIte, piKernel_apply]
    have : ∀ i, IsProbabilityMeasure
        (prot.bbUserKernel fam.P₀ hP₀_nn fam.hP₀_sum ε (fam.P j (progTrunc L k (t.val + 1))) t.val t.isLt i z) := fun i =>
      @IsMarkovKernel.isProbabilityMeasure _ _ _ _ _
        (prot.isMarkovKernel_bbUserKernel fam.P₀ hP₀_nn fam.hP₀_sum hε (fam.hP_nn j _) (fam.hP_sum j _) t.val t.isLt i) z
    have : ∀ i, IsProbabilityMeasure
        (prot.bbUserKernel fam.P₀ hP₀_nn fam.hP₀_sum ε (fam.P j L) t.val t.isLt i z) := fun i =>
      @IsMarkovKernel.isProbabilityMeasure _ _ _ _ _
        (prot.isMarkovKernel_bbUserKernel fam.P₀ hP₀_nn fam.hP₀_sum hε (fam.hP_nn j L) (fam.hP_sum j L) t.val t.isLt i) z
    rw [klDiv_pi_eq_sum, ENNReal.ofReal_sum_of_nonneg (fun i _ => ENNReal.toReal_nonneg)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hne : klDiv (prot.bbUserKernel fam.P₀ hP₀_nn fam.hP₀_sum ε (fam.P j (progTrunc L k (t.val + 1))) t.val t.isLt i z)
        (prot.bbUserKernel fam.P₀ hP₀_nn fam.hP₀_sum ε (fam.P j L) t.val t.isLt i z) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (huser_props t i z j).1
    exact (ENNReal.ofReal_toReal hne).symm
  have hkl_fin : ∀ j : Fin L ↪ Fin d,
      klDiv (bbHybrid j) (prot.transcriptLaw (fam.P j L)) ≠ ⊤ := by
    intro j
    dsimp only [bbHybrid]
    rw [prot.transcriptLaw_eq_adaptivePi hε hDP fam.hP₀_pos fam.hP₀_sum (fam.hP_nn j L) (fam.hP_sum j L)]
    rw [@klDiv_adaptivePi_eq_sum_lintegral _ _ _ _ _ _ (hmk_hyb j) (hmk_real j) k () ()]
    refine ENNReal.sum_ne_top.mpr fun t _ => ?_
    change ∫⁻ z, klDiv _ _ ∂(μ_t j t) ≠ ⊤
    rw [hround_lint j t]
    exact ENNReal.ofReal_ne_top
  have hkl_real_eq : ∀ j : Fin L ↪ Fin d,
      (klDiv (bbHybrid j) (prot.transcriptLaw (fam.P j L))).toReal =
        ∑ t : Fin k, ∫ z, (∑ i : Fin n, uKL j t i z) ∂(μ_t j t) := by
    intro j
    dsimp only [bbHybrid]
    rw [prot.transcriptLaw_eq_adaptivePi hε hDP fam.hP₀_pos fam.hP₀_sum (fam.hP_nn j L) (fam.hP_sum j L)]
    rw [@klDiv_adaptivePi_eq_sum_lintegral _ _ _ _ _ _ (hmk_hyb j) (hmk_real j) k () ()]
    have hsum_rew : ∑ t : Fin k, ∫⁻ z, klDiv _ _ ∂(μ_t j t) =
        ∑ t : Fin k, ENNReal.ofReal (∫ z, (∑ i : Fin n, uKL j t i z) ∂(μ_t j t)) :=
      Finset.sum_congr rfl fun t _ => hround_lint j t
    change (∑ t : Fin k, ∫⁻ z, klDiv _ _ ∂(μ_t j t)).toReal = _
    rw [hsum_rew, ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
    refine Finset.sum_congr rfl fun t _ => ?_
    exact ENNReal.toReal_ofReal (integral_nonneg fun z => Finset.sum_nonneg fun i _ => ENNReal.toReal_nonneg)
  -- Bound round t's uniform average over j : Fin L ↪ Fin d
  have hround_avg : ∀ t : Fin k,
      (Fintype.card (Fin L ↪ Fin d) : ℝ)⁻¹ *
        ∑ j : Fin L ↪ Fin d, ∫ z, (∑ i : Fin n, uKL j t i z) ∂(μ_t j t) ≤
        (n : ℝ) * ((fam.κ / (2 * αt_min * γ_min)) * (Real.exp (-ε) * (Real.exp ε - 1) ^ 2)) := by
    intro t
    have hm₀ : progTrunc L k t.val ≤ L :=
      le_of_lt (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega))
        (progTrunc_last_lt (by omega) hk1))
    have hm₁ : progTrunc L k (t.val + 1) ≤ L :=
      le_of_lt (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt t.isLt))
        (progTrunc_last_lt (by omega) hk1))
    refine avg_staircase_le_of_prefix_avg_le hd hm₀ _ _ fun pref => ?_
    by_cases hemp : (extSet hm₀ pref).Nonempty
    · obtain ⟨j₀, hj₀⟩ := hemp
      have := hprob_μt j₀ t
      have hpref_const : ∀ j ∈ extSet hm₀ pref, μ_t j t = μ_t j₀ t := by
        intro j hj
        refine bbHybrid_prefix_dep fam prot hε t.val fun a ha => ?_
        exact ((Finset.mem_filter.mp hj).2 ⟨a.val, ha⟩).trans ((Finset.mem_filter.mp hj₀).2 ⟨a.val, ha⟩).symm
      have hcongr :
          ((extSet hm₀ pref).card : ℝ)⁻¹ *
            ∑ j ∈ extSet hm₀ pref, ∫ z, (∑ i : Fin n, uKL j t i z) ∂(μ_t j t) =
          ∫ z, (((extSet hm₀ pref).card : ℝ)⁻¹ *
            ∑ j ∈ extSet hm₀ pref, ∑ i : Fin n, uKL j t i z) ∂(μ_t j₀ t) := by
        have h1 : ∑ j ∈ extSet hm₀ pref, ∫ z, (∑ i : Fin n, uKL j t i z) ∂(μ_t j t) =
            ∑ j ∈ extSet hm₀ pref, ∫ z, (∑ i : Fin n, uKL j t i z) ∂(μ_t j₀ t) :=
          Finset.sum_congr rfl fun j hj => by rw [hpref_const j hj]
        rw [h1, ← integral_finset_sum_local (μ_t j₀ t) (extSet hm₀ pref) fun j _ => huKL_int j j₀ t,
            ← integral_const_mul]
      rw [hcongr]
      have hpt : ∀ z : Fin t.val → Fin n → 𝒵,
          ((extSet hm₀ pref).card : ℝ)⁻¹ * ∑ j ∈ extSet hm₀ pref, ∑ i : Fin n, uKL j t i z ≤
            (n : ℝ) * ((fam.κ / (2 * αt_min * γ_min)) * (Real.exp (-ε) * (Real.exp ε - 1) ^ 2)) := by
        intro z
        rw [Finset.sum_comm, Finset.mul_sum]
        calc ∑ i : Fin n, ((extSet hm₀ pref).card : ℝ)⁻¹ * ∑ j ∈ extSet hm₀ pref, uKL j t i z
            ≤ ∑ _i : Fin n, ((fam.κ / (2 * αt_min * γ_min)) * (Real.exp (-ε) * (Real.exp ε - 1) ^ 2)) := by
              refine Finset.sum_le_sum fun i _ => ?_
              have : IsProbabilityMeasure (prot.p0StepKernel fam.P₀ hP₀_nn fam.hP₀_sum t.val t.isLt i z) :=
                IsMarkovKernel.isProbabilityMeasure z
              have hsu := single_user_pure_ldp_contraction
                (prot.p0StepKernel fam.P₀ hP₀_nn fam.hP₀_sum t.val t.isLt i z)
                fam.P₀ fam.hP₀_pos fam.hP₀_sum ⟨j₀, hj₀⟩
                (fun j => fam.P j L) (fun j => fam.P j (progTrunc L k (t.val + 1)))
                (fun j => fam.hP_nn j L) (fun j => fam.hP_sum j L)
                (fun j => fam.hP_nn j _) (fun j => fam.hP_sum j _)
                fam.hρ_nn fam.hκ_nn hαt_min_pos hε
                (fun j => fam.hfloor j L le_rfl) (fun j => fam.hfloor j _ hm₁) (fam.hspec t hm₀ pref)
                (fun zi' x => prot.cStep fam.P₀ ε t.val t.isLt i (z, zi') x)
                (fun x => (prot.cStep_measurable fam.P₀ ε t.val t.isLt i x).comp measurable_prodMk_left)
                (fun zi' x => prot.cStep_bounds fam.P₀ hε t.val t.isLt i (z, zi') x)
                (fun zi' => prot.cStep_mean_one fam.hP₀_sum ε t.val t.isLt i (z, zi'))
                (fun j _ => (huser_props t i z j).2)
              have hrew : ∀ j : Fin L ↪ Fin d,
                  uKL j t i z =
                    (klDiv ((prot.p0StepKernel fam.P₀ hP₀_nn fam.hP₀_sum t.val t.isLt i z).withDensity (fun zi' =>
                      ENNReal.ofReal ((∑ x, fam.P j (progTrunc L k (t.val + 1)) x *
                        prot.cStep fam.P₀ ε t.val t.isLt i (z, zi') x) /
                        (∫ z', (∑ x, fam.P j (progTrunc L k (t.val + 1)) x *
                          prot.cStep fam.P₀ ε t.val t.isLt i (z, z') x)
                          ∂(prot.p0StepKernel fam.P₀ hP₀_nn fam.hP₀_sum t.val t.isLt i z)))))
                      ((prot.p0StepKernel fam.P₀ hP₀_nn fam.hP₀_sum t.val t.isLt i z).withDensity (fun zi' =>
                        ENNReal.ofReal ((∑ x, fam.P j L x *
                          prot.cStep fam.P₀ ε t.val t.isLt i (z, zi') x) /
                          (∫ z', (∑ x, fam.P j L x *
                            prot.cStep fam.P₀ ε t.val t.isLt i (z, z') x)
                            ∂(prot.p0StepKernel fam.P₀ hP₀_nn fam.hP₀_sum t.val t.isLt i z)))))).toReal := by
                intro j
                dsimp only [uKL]
                rw [prot.bbUserKernel_apply, prot.bbUserKernel_apply]
              simp_rw [hrew]
              exact hsu
          _ = (n : ℝ) * ((fam.κ / (2 * αt_min * γ_min)) * (Real.exp (-ε) * (Real.exp ε - 1) ^ 2)) := by
              simp [Finset.sum_const, nsmul_eq_mul]
      calc ∫ z, (((extSet hm₀ pref).card : ℝ)⁻¹ * ∑ j ∈ extSet hm₀ pref, ∑ i : Fin n, uKL j t i z) ∂(μ_t j₀ t)
          ≤ ∫ _z, ((n : ℝ) * ((fam.κ / (2 * αt_min * γ_min)) * (Real.exp (-ε) * (Real.exp ε - 1) ^ 2))) ∂(μ_t j₀ t) :=
            integral_mono
              ((integrable_finset_sum_local (μ_t j₀ t) (extSet hm₀ pref) fun j _ => huKL_int j j₀ t).const_mul _)
              (integrable_const _) hpt
        _ = (n : ℝ) * ((fam.κ / (2 * αt_min * γ_min)) * (Real.exp (-ε) * (Real.exp ε - 1) ^ 2)) := by simp
    · have hemp' : extSet hm₀ pref = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
      rw [hemp']; simp only [Finset.sum_empty, mul_zero]; have := fam.hκ_nn; positivity
  refine ⟨hprob_hyb, hdep_mk, hkl_fin, ?_⟩
  simp_rw [hkl_real_eq]
  rw [Finset.sum_comm, Finset.mul_sum]
  calc ∑ t : Fin k,
        (Fintype.card (Fin L ↪ Fin d) : ℝ)⁻¹ *
          ∑ j : Fin L ↪ Fin d, ∫ z, (∑ i : Fin n, uKL j t i z) ∂(μ_t j t)
      ≤ ∑ _t : Fin k, (n : ℝ) * ((fam.κ / (2 * αt_min * γ_min)) * (Real.exp (-ε) * (Real.exp ε - 1) ^ 2)) :=
        Finset.sum_le_sum fun t _ => hround_avg t
    _ = (k : ℝ) * ((n : ℝ) * ((fam.κ / (2 * αt_min * γ_min)) * (Real.exp (-ε) * (Real.exp ε - 1) ^ 2))) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = ((k : ℝ) * (n : ℝ) * fam.κ) / (2 * αt_min * γ_min) * (Real.exp (-ε) * (Real.exp ε - 1) ^ 2) := by
        ring

/-- **Staircase Specialization of Proposition 4.1(2) (Blackboard Progressive-Hybrid KL Contraction on Standard Borel Message Spaces)**:
Derived directly by instantiating `proposition_4_1_blackboard` on `staircaseTruncatedFamily`.
Applies to every `k`-round standard-Borel blackboard pure `ε`-LDP protocol (`prot.IsPureLDP ε`,
with arbitrary measurable persistent private tapes `(ℛ, ρ)` and fixed public seed), exporting
dependence of `bbHybrid` strictly on the first `m_k = progTrunc L k k` indices. -/
theorem unified_blackboard_pure_ldp_contraction
    {n k d L : ℕ} {ℛ 𝒵 : Type*}
    [MeasurableSpace ℛ]
    [MeasurableSpace 𝒵] [StandardBorelSpace 𝒵] [Nonempty 𝒵]
    (hL : 2 ≤ L) (hd : 4 * L ≤ d) (hk1 : 1 ≤ k) (hkL : k ≤ L)
    (prot : BlackboardProtocol n k (StaircaseSample d) ℛ 𝒵)
    {ε : ℝ} (hε : 0 ≤ ε) (hDP : prot.IsPureLDP ε) :
    let fam := staircaseTruncatedFamily hL hd hk1 hkL
    let bbHybrid : (Fin L ↪ Fin d) → Measure (Fin k → Fin n → 𝒵) := fun j =>
      adaptivePi (fun t _ => prot.bbRoundKernel fam.P₀ (fun x => (fam.hP₀_pos x).le) fam.hP₀_sum hε
        (fun s => fam.P j (progTrunc L k (s + 1))) (fun _ => fam.hP_nn j _) (fun _ => fam.hP_sum j _) t) k ()
    let C_eps : ℝ := if k = L then min 1 (2 * Real.exp (-ε)) else min (Real.exp ε) (4 * Real.exp (-ε))
    (∀ j, IsProbabilityMeasure (bbHybrid j)) ∧
    (∀ j₁ j₂ : Fin L ↪ Fin d,
      (∀ a : Fin L, a.val < progTrunc L k k → j₁ a = j₂ a) → bbHybrid j₁ = bbHybrid j₂) ∧
    (∀ j, klDiv (bbHybrid j) (prot.transcriptLaw (truncProb j L)) ≠ ⊤) ∧
    (Fintype.card (Fin L ↪ Fin d) : ℝ)⁻¹ *
      ∑ j : Fin L ↪ Fin d,
        (klDiv (bbHybrid j) (prot.transcriptLaw (truncProb j L))).toReal ≤
      (3 * (k : ℝ) * (n : ℝ) * C_eps * (Real.exp ε - 1) ^ 2) /
        (16 * (L : ℝ) ^ 2 * (Nat.choose (d - progTrunc L k (k - 1)) (ceilDiv L k) : ℝ)) := by
  intro fam bbHybrid C_eps
  obtain ⟨hprob, hdep, hfin, hub⟩ :=
    proposition_4_1_blackboard hL (by omega) hk1 hkL fam prot hε hDP
  refine ⟨hprob, hdep, hfin, hub.trans_eq ?_⟩
  have hC_eq : Real.exp (-ε) /
      ((if k = L then (1 : ℝ) else max (1 / 2 : ℝ) (Real.exp (-ε))) *
        max (1 / 2 : ℝ) (Real.exp (-ε))) = C_eps := by
    dsimp only [C_eps]
    split_ifs
    · rw [one_mul]; exact exp_neg_div_max_half ε
    · rw [← pow_two]; exact exp_neg_div_max_half_sq ε
  dsimp only [fam, staircaseTruncatedFamily]
  rw [← hC_eq]
  ring

/-- **Theorem 1.5(3) (`thm:staircase`, Prior-Average Fixed-Seed Blackboard Pure $\varepsilon$-LDP Lower Bound on Standard Borel Message Spaces)**:
Any $k$-round standard-Borel blackboard pure $\varepsilon$-LDP protocol (`prot.IsPureLDP ε`, with
arbitrary measurable persistent private tapes `(ℛ, ρ)`) and fixed estimator `est` with measurable
success events achieving uniform-prior average success `Avg_j P_j(excessSqRisk < 1 / (8 L²)) ≥ 2 / 3`
requires:
`n ≥ (8 * L²) / (3 * k * C_ε * (exp ε - 1)²) * C(d - m_{k-1}, q)`,
where `C_ε = min 1 (2 * exp (-ε))` if `k = L`, and `C_ε = min (exp ε) (4 * exp (-ε))` otherwise. -/
theorem staircase_blackboard_pure_ldp_lower_bound_avg
    {n k d L : ℕ} {ℛ 𝒵 : Type*}
    [MeasurableSpace ℛ]
    [MeasurableSpace 𝒵] [StandardBorelSpace 𝒵] [Nonempty 𝒵]
    (hL : 2 ≤ L) (hd : 4 * L ≤ d) (hk1 : 1 ≤ k) (hkL : k ≤ L)
    (prot : BlackboardProtocol n k (StaircaseSample d) ℛ 𝒵)
    {ε : ℝ} (hε : 0 < ε) (hDP : prot.IsPureLDP ε)
    (est : (Fin k → Fin n → 𝒵) → (Fin d → Bool) → ℝ)
    (hGood_m : ∀ j : Fin L ↪ Fin d,
      MeasurableSet {z : Fin k → Fin n → 𝒵 | excessSqRisk (est z) j < 1 / (8 * (L : ℝ) ^ 2)})
    (hreal_avg : (2 / 3 : ℝ) ≤ (Fintype.card (Fin L ↪ Fin d) : ℝ)⁻¹ *
      ∑ j : Fin L ↪ Fin d,
        (prot.transcriptLaw (truncProb j L)
          {z | excessSqRisk (est z) j < 1 / (8 * (L : ℝ) ^ 2)}).toReal) :
    let C_eps : ℝ := if k = L then min 1 (2 * Real.exp (-ε)) else min (Real.exp ε) (4 * Real.exp (-ε))
    (8 * (L : ℝ) ^ 2) / (3 * (k : ℝ) * C_eps * (Real.exp ε - 1) ^ 2) *
        (Nat.choose (d - progTrunc L k (k - 1)) (ceilDiv L k) : ℝ) ≤ (n : ℝ) := by
  intro C_eps
  obtain ⟨hprob_hyb, hdep_mk, hkl_fin, hkl_ub⟩ :=
    unified_blackboard_pure_ldp_contraction hL hd hk1 hkL prot hε.le hDP
  let fam := staircaseTruncatedFamily hL hd hk1 hkL
  let bbHybrid : (Fin L ↪ Fin d) → Measure (Fin k → Fin n → 𝒵) := fun j =>
    adaptivePi (fun t _ => prot.bbRoundKernel fam.P₀ (fun x => (fam.hP₀_pos x).le) fam.hP₀_sum hε.le
      (fun s => fam.P j (progTrunc L k (s + 1))) (fun s => fam.hP_nn j _) (fun s => fam.hP_sum j _) t) k ()
  have hdep_hyb : ∀ j₁ j₂ : Fin L ↪ Fin d,
      (∀ a : Fin L, a.val < L - 1 → j₁ a = j₂ a) → bbHybrid j₁ = bbHybrid j₂ := by
    intro j₁ j₂ hpref
    have hmk_le : progTrunc L k k ≤ L - 1 := by
      have := progTrunc_last_lt (L := L) (k := k) (by omega) hk1; omega
    exact hdep_mk j₁ j₂ fun a ha => hpref a (lt_of_lt_of_le ha hmk_le)
  have hprob_real : ∀ j : Fin L ↪ Fin d, IsProbabilityMeasure (prot.transcriptLaw (truncProb j L)) :=
    fun j => prot.isProbabilityMeasure_transcriptLaw
      (fun xy => mul_nonneg (unifSampleProb_pos d).le (le_trans (by norm_num) (truncDensityRatio_bounds (by omega) j L xy).1))
      (sum_truncProb j L)
  have hne_J : Nonempty (Fin L ↪ Fin d) :=
    Function.Embedding.nonempty_of_card_le (by simp; omega)
  have hhyb_avg := packing_avg_prob_le_sixth hL hd bbHybrid hdep_hyb est hGood_m
  have hkl_lb := avg_klDiv_ge_of_avg_prob_gap bbHybrid (fun j => prot.transcriptLaw (truncProb j L))
    hkl_fin (fun j => {z | excessSqRisk (est z) j < 1 / (8 * (L : ℝ) ^ 2)})
    hGood_m (by norm_num : (1 / 6 : ℝ) ≤ 2 / 3) hreal_avg hhyb_avg
  have hhalf : (1 / 2 : ℝ) ≤ (3 * (k : ℝ) * (n : ℝ) * C_eps * (Real.exp ε - 1) ^ 2) /
      (16 * (L : ℝ) ^ 2 * (Nat.choose (d - progTrunc L k (k - 1)) (ceilDiv L k) : ℝ)) := by
    have hconst : 2 * (2 / 3 - 1 / 6 : ℝ) ^ 2 = 1 / 2 := by norm_num
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexp_pos : 0 < (Real.exp ε - 1) ^ 2 := sq_pos_of_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hε))
  have hC_pos : 0 < C_eps := by
    dsimp [C_eps]; split_ifs
    · exact lt_min zero_lt_one (by positivity)
    · exact lt_min (Real.exp_pos ε) (by positivity)
  have hch_pos : (0 : ℝ) < (Nat.choose (d - progTrunc L k (k - 1)) (ceilDiv L k) : ℝ) := by
    have hm_lt : progTrunc L k k < L := progTrunc_last_lt (by omega) hk1
    have hq_le : ceilDiv L k ≤ L := ceilDiv_le hk1
    have hm_le : progTrunc L k (k - 1) ≤ progTrunc L k k := Nat.mul_le_mul_right _ (by omega)
    exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hden1 : 0 < 16 * (L : ℝ) ^ 2 * (Nat.choose (d - progTrunc L k (k - 1)) (ceilDiv L k) : ℝ) := by
    positivity
  have hden2 : 0 < 3 * (k : ℝ) * C_eps * (Real.exp ε - 1) ^ 2 := by positivity
  rw [le_div_iff₀ hden1] at hhalf
  rw [div_mul_eq_mul_div, div_le_iff₀ hden2]
  linarith

/-- **Theorem 1.5(3) (`thm:staircase`, Uniform Fixed-Seed Blackboard Pure $\varepsilon$-LDP Lower Bound on Standard Borel Message Spaces)**:
Corollary of `staircase_blackboard_pure_ldp_lower_bound_avg` for any fixed-seed $k$-round
standard-Borel blackboard pure $\varepsilon$-LDP protocol achieving uniform accuracy `≥ 2 / 3`. -/
theorem staircase_blackboard_pure_ldp_lower_bound
    {n k d L : ℕ} {ℛ 𝒵 : Type*}
    [MeasurableSpace ℛ]
    [MeasurableSpace 𝒵] [StandardBorelSpace 𝒵] [Nonempty 𝒵]
    (hL : 2 ≤ L) (hd : 4 * L ≤ d) (hk1 : 1 ≤ k) (hkL : k ≤ L)
    (prot : BlackboardProtocol n k (StaircaseSample d) ℛ 𝒵)
    {ε : ℝ} (hε : 0 < ε) (hDP : prot.IsPureLDP ε)
    (est : (Fin k → Fin n → 𝒵) → (Fin d → Bool) → ℝ)
    (hGood_m : ∀ j : Fin L ↪ Fin d,
      MeasurableSet {z : Fin k → Fin n → 𝒵 | excessSqRisk (est z) j < 1 / (8 * (L : ℝ) ^ 2)})
    (hacc : ∀ j : Fin L ↪ Fin d,
      (2 / 3 : ℝ) ≤ (prot.transcriptLaw (truncProb j L)
        {z | excessSqRisk (est z) j < 1 / (8 * (L : ℝ) ^ 2)}).toReal) :
    let C_eps : ℝ := if k = L then min 1 (2 * Real.exp (-ε)) else min (Real.exp ε) (4 * Real.exp (-ε))
    (8 * (L : ℝ) ^ 2) / (3 * (k : ℝ) * C_eps * (Real.exp ε - 1) ^ 2) *
        (Nat.choose (d - progTrunc L k (k - 1)) (ceilDiv L k) : ℝ) ≤ (n : ℝ) := by
  have hne_J : Nonempty (Fin L ↪ Fin d) :=
    Function.Embedding.nonempty_of_card_le (by simp; omega)
  refine staircase_blackboard_pure_ldp_lower_bound_avg hL hd hk1 hkL prot hε hDP est hGood_m ?_
  calc (2 / 3 : ℝ) = (Fintype.card (Fin L ↪ Fin d) : ℝ)⁻¹ *
          ∑ _j : Fin L ↪ Fin d, (2 / 3 : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hacc j) (by positivity)

/-- **Theorem 1.5(3) (`thm:staircase`, Public-Randomness Blackboard Pure $\varepsilon$-LDP Lower Bound on Standard Borel Message Spaces)**:
For ANY probability space `(𝒰, μ_U)` of public randomness (also absorbing independent estimator
coins or a curator's independent private tape whenever per-seed privacy `∀ u, (prot u).IsPureLDP ε`
holds after fixing `u`), ANY seed-indexed $k$-round standard-Borel blackboard pure $\varepsilon$-LDP
protocol `prot : 𝒰 → BlackboardProtocol n k (StaircaseSample d) ℛ 𝒵` and estimator `est` achieving
`∀ j, E_{U ~ μ_U}[P_{prot U, j}(excessSqRisk (est U Z) j < 1 / (8 L²))] ≥ 2 / 3` requires:
`n ≥ (8 * L²) / (3 * k * C_ε * (exp ε - 1)²) * C(d - m_{k-1}, q)`. -/
theorem staircase_blackboard_pure_ldp_lower_bound_public_coins
    {n k d L : ℕ} {𝒰 ℛ 𝒵 : Type*}
    [MeasurableSpace 𝒰] (μ_U : Measure 𝒰) [IsProbabilityMeasure μ_U]
    [MeasurableSpace ℛ]
    [MeasurableSpace 𝒵] [StandardBorelSpace 𝒵] [Nonempty 𝒵]
    (hL : 2 ≤ L) (hd : 4 * L ≤ d) (hk1 : 1 ≤ k) (hkL : k ≤ L)
    (prot : 𝒰 → BlackboardProtocol n k (StaircaseSample d) ℛ 𝒵)
    {ε : ℝ} (hε : 0 < ε) (hDP : ∀ u : 𝒰, (prot u).IsPureLDP ε)
    (est : 𝒰 → (Fin k → Fin n → 𝒵) → (Fin d → Bool) → ℝ)
    (hGood_m : ∀ (u : 𝒰) (j : Fin L ↪ Fin d),
      MeasurableSet {z : Fin k → Fin n → 𝒵 | excessSqRisk (est u z) j < 1 / (8 * (L : ℝ) ^ 2)})
    (hm : ∀ j : Fin L ↪ Fin d, AEStronglyMeasurable
      (fun u => ((prot u).transcriptLaw (truncProb j L)
        {z | excessSqRisk (est u z) j < 1 / (8 * (L : ℝ) ^ 2)}).toReal) μ_U)
    (hacc : ∀ j : Fin L ↪ Fin d,
      (2 / 3 : ℝ) ≤ ∫ u, ((prot u).transcriptLaw (truncProb j L)
        {z | excessSqRisk (est u z) j < 1 / (8 * (L : ℝ) ^ 2)}).toReal ∂μ_U) :
    let C_eps : ℝ := if k = L then min 1 (2 * Real.exp (-ε)) else min (Real.exp ε) (4 * Real.exp (-ε))
    (8 * (L : ℝ) ^ 2) / (3 * (k : ℝ) * C_eps * (Real.exp ε - 1) ^ 2) *
        (Nat.choose (d - progTrunc L k (k - 1)) (ceilDiv L k) : ℝ) ≤ (n : ℝ) := by
  have hne_J : Nonempty (Fin L ↪ Fin d) :=
    Function.Embedding.nonempty_of_card_le (by simp; omega)
  have hint : ∀ j : Fin L ↪ Fin d, Integrable
      (fun u => ((prot u).transcriptLaw (truncProb j L)
        {z | excessSqRisk (est u z) j < 1 / (8 * (L : ℝ) ^ 2)}).toReal) μ_U := fun j => by
    refine Integrable.of_bound (hm j) 1 (ae_of_all _ fun u => ?_)
    have : IsProbabilityMeasure ((prot u).transcriptLaw (truncProb j L)) :=
      (prot u).isProbabilityMeasure_transcriptLaw
        (fun xy => mul_nonneg (unifSampleProb_pos d).le (le_trans (by norm_num) (truncDensityRatio_bounds (by omega) j L xy).1))
        (sum_truncProb j L)
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mpr prob_le_one
      |>.trans_eq ENNReal.toReal_one
  obtain ⟨u, hu⟩ := exists_seed_avg_ge_of_integral_ge μ_U
    (fun u j => ((prot u).transcriptLaw (truncProb j L)
      {z | excessSqRisk (est u z) j < 1 / (8 * (L : ℝ) ^ 2)}).toReal)
    (2 / 3) hint hacc
  exact staircase_blackboard_pure_ldp_lower_bound_avg hL hd hk1 hkL (prot u) hε (hDP u) (est u) (hGood_m u) hu

/-- **Theorem 1.5(3) (`thm:staircase`, Public Randomness + Independent Estimator Coins, Blackboard Pure $\varepsilon$-LDP on Standard Borel Message Spaces)**:
Explicit two-space wrapper with public randomness `(𝒰, μ_U)` and independent estimator coins
`(𝒲, μ_W)` (requiring no product-measure construction). -/
theorem staircase_blackboard_pure_ldp_lower_bound_public_and_est_coins
    {n k d L : ℕ} {𝒰 𝒲 ℛ 𝒵 : Type*}
    [MeasurableSpace 𝒰] (μ_U : Measure 𝒰) [IsProbabilityMeasure μ_U]
    [MeasurableSpace 𝒲] (μ_W : Measure 𝒲) [IsProbabilityMeasure μ_W]
    [MeasurableSpace ℛ]
    [MeasurableSpace 𝒵] [StandardBorelSpace 𝒵] [Nonempty 𝒵]
    (hL : 2 ≤ L) (hd : 4 * L ≤ d) (hk1 : 1 ≤ k) (hkL : k ≤ L)
    (prot : 𝒰 → BlackboardProtocol n k (StaircaseSample d) ℛ 𝒵)
    {ε : ℝ} (hε : 0 < ε) (hDP : ∀ u : 𝒰, (prot u).IsPureLDP ε)
    (est : 𝒰 → 𝒲 → (Fin k → Fin n → 𝒵) → (Fin d → Bool) → ℝ)
    (hGood_m : ∀ (u : 𝒰) (w : 𝒲) (j : Fin L ↪ Fin d),
      MeasurableSet {z : Fin k → Fin n → 𝒵 | excessSqRisk (est u w z) j < 1 / (8 * (L : ℝ) ^ 2)})
    (hm_W : ∀ (u : 𝒰) (j : Fin L ↪ Fin d), AEStronglyMeasurable
      (fun w => ((prot u).transcriptLaw (truncProb j L)
        {z | excessSqRisk (est u w z) j < 1 / (8 * (L : ℝ) ^ 2)}).toReal) μ_W)
    (hm_U : ∀ j : Fin L ↪ Fin d, AEStronglyMeasurable
      (fun u => ∫ w, ((prot u).transcriptLaw (truncProb j L)
        {z | excessSqRisk (est u w z) j < 1 / (8 * (L : ℝ) ^ 2)}).toReal ∂μ_W) μ_U)
    (hacc : ∀ j : Fin L ↪ Fin d,
      (2 / 3 : ℝ) ≤ ∫ u, (∫ w, ((prot u).transcriptLaw (truncProb j L)
        {z | excessSqRisk (est u w z) j < 1 / (8 * (L : ℝ) ^ 2)}).toReal ∂μ_W) ∂μ_U) :
    let C_eps : ℝ := if k = L then min 1 (2 * Real.exp (-ε)) else min (Real.exp ε) (4 * Real.exp (-ε))
    (8 * (L : ℝ) ^ 2) / (3 * (k : ℝ) * C_eps * (Real.exp ε - 1) ^ 2) *
        (Nat.choose (d - progTrunc L k (k - 1)) (ceilDiv L k) : ℝ) ≤ (n : ℝ) := by
  have hne_J : Nonempty (Fin L ↪ Fin d) :=
    Function.Embedding.nonempty_of_card_le (by simp; omega)
  have hbd : ∀ (u : 𝒰) (w : 𝒲) (j : Fin L ↪ Fin d),
      0 ≤ ((prot u).transcriptLaw (truncProb j L)
        {z | excessSqRisk (est u w z) j < 1 / (8 * (L : ℝ) ^ 2)}).toReal ∧
      ((prot u).transcriptLaw (truncProb j L)
        {z | excessSqRisk (est u w z) j < 1 / (8 * (L : ℝ) ^ 2)}).toReal ≤ 1 := fun u w j => by
    have : IsProbabilityMeasure ((prot u).transcriptLaw (truncProb j L)) :=
      (prot u).isProbabilityMeasure_transcriptLaw
        (fun xy => mul_nonneg (unifSampleProb_pos d).le (le_trans (by norm_num) (truncDensityRatio_bounds (by omega) j L xy).1))
        (sum_truncProb j L)
    exact ⟨ENNReal.toReal_nonneg,
      (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mpr prob_le_one
        |>.trans_eq ENNReal.toReal_one⟩
  have hint_W : ∀ u j, Integrable (fun w => ((prot u).transcriptLaw (truncProb j L)
      {z | excessSqRisk (est u w z) j < 1 / (8 * (L : ℝ) ^ 2)}).toReal) μ_W := fun u j =>
    Integrable.of_bound (hm_W u j) 1 (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hbd u w j).1]; exact (hbd u w j).2)
  have hint_U : ∀ j, Integrable (fun u => ∫ w, ((prot u).transcriptLaw (truncProb j L)
      {z | excessSqRisk (est u w z) j < 1 / (8 * (L : ℝ) ^ 2)}).toReal ∂μ_W) μ_U := fun j =>
    Integrable.of_bound (hm_U j) 1 (ae_of_all _ fun u => by
      have hnn : 0 ≤ ∫ w, ((prot u).transcriptLaw (truncProb j L)
          {z | excessSqRisk (est u w z) j < 1 / (8 * (L : ℝ) ^ 2)}).toReal ∂μ_W :=
        integral_nonneg fun w => (hbd u w j).1
      have hle : ∫ w, ((prot u).transcriptLaw (truncProb j L)
          {z | excessSqRisk (est u w z) j < 1 / (8 * (L : ℝ) ^ 2)}).toReal ∂μ_W ≤ 1 := by
        calc _ ≤ ∫ _w, (1 : ℝ) ∂μ_W := integral_mono (hint_W u j) (integrable_const 1) fun w => (hbd u w j).2
          _ = 1 := by simp
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]; exact hle)
  obtain ⟨u, w, huw⟩ := exists_seed_and_coin_avg_ge μ_U μ_W
    (fun u w j => ((prot u).transcriptLaw (truncProb j L)
      {z | excessSqRisk (est u w z) j < 1 / (8 * (L : ℝ) ^ 2)}).toReal)
    (2 / 3) hint_W hint_U hacc
  exact staircase_blackboard_pure_ldp_lower_bound_avg hL hd hk1 hkL (prot u) hε (hDP u) (est u w) (hGood_m u w) huw

/-- Helper: a pure `ε`-LDP channel `Q` on ANY measurable output space `𝒵` admits a measurable
`P₀`-normalized density `c : 𝒵 → 𝒳 → ℝ` taking values in `[exp(-ε), exp ε]`, with
`∑ x, P₀ x * c z x = 1` everywhere and `channelMix P Q = (channelMix P₀ Q).withDensity (∑ x, P x * c z x)`
with unit integral! -/
lemma pureLDP_local_density {𝒳 𝒵 : Type*} [Fintype 𝒳] [MeasurableSpace 𝒵]
    (P₀ : 𝒳 → ℝ) (hP₀_pos : ∀ x, 0 < P₀ x) (hP₀_sum : ∑ x, P₀ x = 1)
    (Q : 𝒳 → Measure 𝒵) [∀ x, IsProbabilityMeasure (Q x)]
    {ε : ℝ} (hε : 0 ≤ ε) (hDP : PureDP Q (fun _ _ => True) ε) :
    let p0 := channelMix P₀ Q
    ∃ c : 𝒵 → 𝒳 → ℝ,
      (∀ x, Measurable (fun z => c z x)) ∧
      (∀ z x, Real.exp (-ε) ≤ c z x ∧ c z x ≤ Real.exp ε) ∧
      (∀ z, ∑ x, P₀ x * c z x = 1) ∧
      (∀ P : 𝒳 → ℝ, (∀ x, 0 ≤ P x) → (∑ x, P x = 1) →
        channelMix P Q = p0.withDensity (fun z => ENNReal.ofReal (∑ x, P x * c z x)) ∧
        ∫ z, (∑ x, P x * c z x) ∂p0 = 1) := by
  classical
  intro p0
  have hP₀_nn : ∀ x, 0 ≤ P₀ x := fun x => (hP₀_pos x).le
  have : IsProbabilityMeasure p0 := isProbabilityMeasure_channelMix hP₀_nn hP₀_sum _
  have hpair_le : ∀ (u v : 𝒳) (S : Set 𝒵), MeasurableSet S →
      Q u S ≤ ENNReal.ofReal (Real.exp ε) * Q v S := by
    intro u v S hS
    have h1 := approxDP_toReal (pureDP_iff_approxDP_zero.mp hDP) le_rfl trivial
      (x := u) (y := v) (s := S) hS
    rw [add_zero] at h1
    rw [← ENNReal.ofReal_toReal (measure_ne_top (Q u) S),
        ← ENNReal.ofReal_toReal (measure_ne_top (Q v) S),
        ← ENNReal.ofReal_mul (Real.exp_pos ε).le]
    exact ENNReal.ofReal_le_ofReal h1
  have hQ_bounds : ∀ (x : 𝒳),
      ENNReal.ofReal (Real.exp (-ε)) • p0 ≤ Q x ∧ Q x ≤ ENNReal.ofReal (Real.exp ε) • p0 := by
    intro x
    constructor
    · refine Measure.le_intro fun S hS _ => ?_
      change ENNReal.ofReal (Real.exp (-ε)) * p0 S ≤ Q x S
      have havg : p0 S ≤ ENNReal.ofReal (Real.exp ε) * Q x S := by
        rw [channelMix_apply]
        calc ∑ u : 𝒳, ENNReal.ofReal (P₀ u) * Q u S
            ≤ ∑ u : 𝒳, ENNReal.ofReal (P₀ u) * (ENNReal.ofReal (Real.exp ε) * Q x S) :=
              Finset.sum_le_sum fun u _ => mul_le_mul' le_rfl (hpair_le u x S hS)
          _ = (∑ u : 𝒳, ENNReal.ofReal (P₀ u)) * (ENNReal.ofReal (Real.exp ε) * Q x S) :=
              (Finset.sum_mul _ _ _).symm
          _ = ENNReal.ofReal (Real.exp ε) * Q x S := by
              rw [← ENNReal.ofReal_sum_of_nonneg (fun u _ => hP₀_nn u), hP₀_sum, ENNReal.ofReal_one, one_mul]
      calc ENNReal.ofReal (Real.exp (-ε)) * p0 S
          ≤ ENNReal.ofReal (Real.exp (-ε)) * (ENNReal.ofReal (Real.exp ε) * Q x S) :=
            mul_le_mul' le_rfl havg
        _ = (ENNReal.ofReal (Real.exp (-ε)) * ENNReal.ofReal (Real.exp ε)) * Q x S := by ring
        _ = Q x S := by
            rw [← ENNReal.ofReal_mul (Real.exp_pos (-ε)).le, ← Real.exp_add, neg_add_cancel,
                Real.exp_zero, ENNReal.ofReal_one, one_mul]
    · refine Measure.le_intro fun S hS _ => ?_
      change Q x S ≤ ENNReal.ofReal (Real.exp ε) * p0 S
      rw [channelMix_apply, Finset.mul_sum]
      calc Q x S = (∑ v : 𝒳, ENNReal.ofReal (P₀ v)) * Q x S := by
              rw [← ENNReal.ofReal_sum_of_nonneg (fun v _ => hP₀_nn v), hP₀_sum, ENNReal.ofReal_one, one_mul]
        _ = ∑ v : 𝒳, ENNReal.ofReal (P₀ v) * Q x S := Finset.sum_mul _ _ _
        _ ≤ ∑ v : 𝒳, ENNReal.ofReal (P₀ v) * (ENNReal.ofReal (Real.exp ε) * Q v S) :=
              Finset.sum_le_sum fun v _ => mul_le_mul' le_rfl (hpair_le x v S hS)
        _ = ∑ v : 𝒳, ENNReal.ofReal (Real.exp ε) * (ENNReal.ofReal (P₀ v) * Q v S) :=
              Finset.sum_congr rfl fun v _ => by ring
  have hac : ∀ x : 𝒳, Q x ≪ p0 := fun x =>
    Measure.absolutelyContinuous_of_le_smul (hQ_bounds x).2
  let q : 𝒳 → 𝒵 → ℝ := fun x z => ((Q x).rnDeriv p0 z).toReal
  have hq_m : ∀ x, Measurable (q x) := fun x => (Measure.measurable_rnDeriv (Q x) p0).ennreal_toReal
  have hrn_bd : ∀ x : 𝒳, ∀ᵐ z ∂p0,
      ENNReal.ofReal (Real.exp (-ε)) ≤ (Q x).rnDeriv p0 z ∧
      (Q x).rnDeriv p0 z ≤ ENNReal.ofReal (Real.exp ε) := by
    intro x
    have h1 : ∀ᵐ z ∂p0, ENNReal.ofReal (Real.exp (-ε)) ≤ (Q x).rnDeriv p0 z := by
      refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite measurable_const fun S _ _ => ?_
      rw [setLIntegral_const, Measure.setLIntegral_rnDeriv (hac x) S]
      exact (hQ_bounds x).1 S
    have h2 : ∀ᵐ z ∂p0, (Q x).rnDeriv p0 z ≤ ENNReal.ofReal (Real.exp ε) := by
      refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _) fun S _ _ => ?_
      rw [setLIntegral_const, Measure.setLIntegral_rnDeriv (hac x) S]
      exact (hQ_bounds x).2 S
    exact h1.and h2
  have hq_ae_bd : ∀ᵐ z ∂p0, ∀ x : 𝒳, Real.exp (-ε) ≤ q x z ∧ q x z ≤ Real.exp ε := by
    refine ae_all_iff.mpr fun x => (hrn_bd x).mono fun z ⟨hlo, hhi⟩ => ?_
    have hne : (Q x).rnDeriv p0 z ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hhi
    refine ⟨?_, ?_⟩
    · have h := ENNReal.toReal_mono hne hlo
      rwa [ENNReal.toReal_ofReal (Real.exp_pos _).le] at h
    · have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hhi
      rwa [ENNReal.toReal_ofReal (Real.exp_pos _).le] at h
  have hq_ae_sum : ∀ᵐ z ∂p0, ∑ x : 𝒳, P₀ x * q x z = 1 := by
    have hsum_ae : (fun z => ∑ x : 𝒳, ENNReal.ofReal (P₀ x) * (Q x).rnDeriv p0 z) =ᵐ[p0] fun _ => (1 : ℝ≥0∞) := by
      refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
        (Finset.measurable_sum _ fun x _ => measurable_const.mul (Measure.measurable_rnDeriv _ _))
        measurable_const fun S _ _ => ?_
      rw [lintegral_finset_sum_local (p0.restrict S) Finset.univ
        (f := fun x z => ENNReal.ofReal (P₀ x) * (Q x).rnDeriv p0 z)
        fun x _ => measurable_const.mul (Measure.measurable_rnDeriv _ _)]
      simp_rw [lintegral_const_mul _ (Measure.measurable_rnDeriv _ _), Measure.setLIntegral_rnDeriv (hac _) S]
      rw [← channelMix_apply]
      simp [p0]
    have hall_ne : ∀ᵐ z ∂p0, ∀ x : 𝒳, (Q x).rnDeriv p0 z ≠ ⊤ :=
      ae_all_iff.mpr fun x => (hrn_bd x).mono fun z hz => ne_top_of_le_ne_top ENNReal.ofReal_ne_top hz.2
    filter_upwards [hsum_ae, hall_ne] with z hsum hne
    have hterm : ∀ x : 𝒳, P₀ x * q x z = (ENNReal.ofReal (P₀ x) * (Q x).rnDeriv p0 z).toReal := fun x => by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hP₀_nn x)]
    simp_rw [hterm, ← ENNReal.toReal_sum (fun x _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hne x)),
      hsum, ENNReal.toReal_one]
  let E_good : Set 𝒵 :=
    {z | (∀ x : 𝒳, Real.exp (-ε) ≤ q x z ∧ q x z ≤ Real.exp ε) ∧ ∑ x : 𝒳, P₀ x * q x z = 1}
  have hE_good_m : MeasurableSet E_good := by
    have h1 : MeasurableSet {z : 𝒵 | ∀ x : 𝒳, Real.exp (-ε) ≤ q x z ∧ q x z ≤ Real.exp ε} := by
      have heq : {z : 𝒵 | ∀ x : 𝒳, Real.exp (-ε) ≤ q x z ∧ q x z ≤ Real.exp ε} =
          ⋂ x : 𝒳, ({z | Real.exp (-ε) ≤ q x z} ∩ {z | q x z ≤ Real.exp ε}) := by ext z; simp
      rw [heq]
      exact MeasurableSet.iInter fun x =>
        (measurableSet_le measurable_const (hq_m x)).inter (measurableSet_le (hq_m x) measurable_const)
    have h2 : MeasurableSet {z : 𝒵 | ∑ x : 𝒳, P₀ x * q x z = 1} :=
      (Finset.measurable_sum _ fun x _ => measurable_const.mul (hq_m x)) (measurableSet_singleton 1)
    exact h1.inter h2
  have hE_good_ae : ∀ᵐ z ∂p0, z ∈ E_good := hq_ae_bd.and hq_ae_sum
  let c : 𝒵 → 𝒳 → ℝ := fun z x => if z ∈ E_good then q x z else 1
  have hc_m : ∀ x, Measurable (fun z => c z x) := fun x =>
    Measurable.ite hE_good_m (hq_m x) measurable_const
  have hc_bd : ∀ z x, Real.exp (-ε) ≤ c z x ∧ c z x ≤ Real.exp ε := fun z x => by
    dsimp only [c]
    by_cases hz : z ∈ E_good
    · simp only [hz, ↓reduceIte]; exact hz.1 x
    · simp only [hz, ↓reduceIte]
      exact ⟨Real.exp_le_one_iff.mpr (by linarith), Real.one_le_exp hε⟩
  have hc_mean : ∀ z, ∑ x, P₀ x * c z x = 1 := fun z => by
    dsimp only [c]
    by_cases hz : z ∈ E_good
    · simp only [hz, ↓reduceIte]; exact hz.2
    · simp only [hz, ↓reduceIte, mul_one, hP₀_sum]
  refine ⟨c, hc_m, hc_bd, hc_mean, fun P hP_nn' hP_sum' => ?_⟩
  have hwd : channelMix P Q = p0.withDensity (fun z => ENNReal.ofReal (∑ x, P x * c z x)) := by
    ext S hS
    rw [withDensity_apply _ hS, channelMix_apply]
    have hae_eq : ∀ᵐ z ∂p0, ENNReal.ofReal (∑ x, P x * c z x) =
        ∑ x : 𝒳, ENNReal.ofReal (P x) * (Q x).rnDeriv p0 z := by
      have hall_ne : ∀ᵐ z ∂p0, ∀ x : 𝒳, (Q x).rnDeriv p0 z ≠ ⊤ :=
        ae_all_iff.mpr fun x => (hrn_bd x).mono fun z hz => ne_top_of_le_ne_top ENNReal.ofReal_ne_top hz.2
      filter_upwards [hE_good_ae, hall_ne] with z hz hne
      rw [ENNReal.ofReal_sum_of_nonneg fun x _ =>
        mul_nonneg (hP_nn' x) (le_trans (Real.exp_pos _).le (hc_bd z x).1)]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [ENNReal.ofReal_mul (hP_nn' x)]
      congr 1
      dsimp only [c, q]
      simp only [hz, ↓reduceIte, ENNReal.ofReal_toReal (hne x)]
    rw [setLIntegral_congr_fun_ae hS (hae_eq.mono fun z hz _ => hz),
        lintegral_finset_sum_local (p0.restrict S) Finset.univ
          (f := fun x z => ENNReal.ofReal (P x) * (Q x).rnDeriv p0 z)
          fun x _ => measurable_const.mul (Measure.measurable_rnDeriv _ _)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [lintegral_const_mul _ (Measure.measurable_rnDeriv _ _), Measure.setLIntegral_rnDeriv (hac x) S]
  have hint1 : ∫ z, (∑ x, P x * c z x) ∂p0 = 1 := by
    have hprob_mix : IsProbabilityMeasure (channelMix P Q) :=
      isProbabilityMeasure_channelMix hP_nn' hP_sum' _
    have hγ_nn : ∀ z, 0 ≤ ∑ x, P x * c z x := fun z =>
      Finset.sum_nonneg fun x _ => mul_nonneg (hP_nn' x) (le_trans (Real.exp_pos _).le (hc_bd z x).1)
    have hγ_int : Integrable (fun z => ∑ x, P x * c z x) p0 :=
      Integrable.of_bound (Finset.measurable_sum _ fun x _ => measurable_const.mul (hc_m x)).aestronglyMeasurable
        (Real.exp ε) (ae_of_all _ fun z => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hγ_nn z)]
          calc ∑ x, P x * c z x ≤ ∑ x, P x * Real.exp ε :=
                Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hc_bd z x).2 (hP_nn' x)
            _ = Real.exp ε := by rw [← Finset.sum_mul, hP_sum', one_mul])
    have h1 := hprob_mix.measure_univ
    rw [hwd, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hγ_int (ae_of_all _ hγ_nn)] at h1
    have h2 := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_ofReal (integral_nonneg hγ_nn), ENNReal.toReal_one] at h2
    exact h2
  exact ⟨hwd, hint1⟩

/-- Helper: prefix dependence of the general sequential progressive-hybrid round-`t` measure on
`j 0, ..., j (m_t - 1)` for any `TruncatedFamily d L k 𝒳` on any measurable space `𝒵`. -/
lemma seqLDP_hybrid_prefix_dep {n k d L : ℕ} {𝒳 𝒵 : Type*}
    [Fintype 𝒳] [MeasurableSpace 𝒵]
    (fam : TruncatedFamily d L k 𝒳)
    (prot : SeqLDPProtocol n k 𝒳 𝒵)
    (t : ℕ) {j₁ j₂ : Fin L ↪ Fin d}
    (hpref : ∀ a : Fin L, a.val < progTrunc L k t → j₁ a = j₂ a) :
    adaptivePi (fun s _ => prot.roundKernelDist
      (fun r => fam.P j₁ (progTrunc L k (r + 1))) s) t () =
    adaptivePi (fun s _ => prot.roundKernelDist
      (fun r => fam.P j₂ (progTrunc L k (r + 1))) s) t () := by
  refine adaptivePi_congr t () fun s hs => ?_
  have hpref_s : ∀ a : Fin L, a.val < progTrunc L k (s + 1) → j₁ a = j₂ a := fun a ha =>
    hpref a (lt_of_lt_of_le ha (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hs)))
  have hP_eq : fam.P j₁ (progTrunc L k (s + 1)) = fam.P j₂ (progTrunc L k (s + 1)) := by
    funext x; exact fam.hprefix_dep (progTrunc L k (s + 1)) j₁ j₂ hpref_s x
  unfold SeqLDPProtocol.roundKernelDist
  simp only [hP_eq]

/-- Helper: KL finiteness, round-wise integrability, and exact integral chain-rule expansion
between two sequential transcript laws `prot.transcriptLawSeq P₁` and `prot.transcriptLawSeq P₂`
on a standard Borel message space `𝒵`, given a uniform finite per-user KL upper bound `C ≥ 0`. -/
lemma seqLDP_kl_fin_and_eq {n k : ℕ} {𝒳 𝒵 : Type*} [Fintype 𝒳]
    [MeasurableSpace 𝒵] [StandardBorelSpace 𝒵]
    (prot : SeqLDPProtocol n k 𝒳 𝒵)
    (P₁ P₂ : ℕ → 𝒳 → ℝ)
    (hP₁_nn : ∀ s x, 0 ≤ P₁ s x) (hP₁_sum : ∀ s, ∑ x, P₁ s x = 1)
    (hP₂_nn : ∀ s x, 0 ≤ P₂ s x) (hP₂_sum : ∀ s, ∑ x, P₂ s x = 1)
    {C : ℝ} (hC : 0 ≤ C)
    (huser_bd : ∀ (t : Fin k) (i : Fin n) (h : Fin t.val → Fin n → 𝒵),
      klDiv (channelMix (P₁ t.val) (prot.Q t i h))
            (channelMix (P₂ t.val) (prot.Q t i h)) ≤ ENNReal.ofReal C) :
    klDiv (prot.transcriptLawSeq P₁) (prot.transcriptLawSeq P₂) ≠ ⊤ ∧
    (∀ t : Fin k, Measurable (fun h : Fin t.val → Fin n → 𝒵 =>
      ∑ i ∈ prot.batch t h,
        (klDiv (channelMix (P₁ t.val) (prot.Q t i h))
               (channelMix (P₂ t.val) (prot.Q t i h))).toReal)) ∧
    (klDiv (prot.transcriptLawSeq P₁) (prot.transcriptLawSeq P₂)).toReal =
      ∑ t : Fin k, ∫ h,
        (∑ i ∈ prot.batch t h,
          (klDiv (channelMix (P₁ t.val) (prot.Q t i h))
                 (channelMix (P₂ t.val) (prot.Q t i h))).toReal)
        ∂(adaptivePi (fun s _ => prot.roundKernelDist P₁ s) t.val ()) := by
  classical
  have : StandardBorelSpace (Fin n → 𝒵) := inferInstance
  have : MeasurableSpace.CountablyGenerated (Fin n → 𝒵) := inferInstance
  have : MeasurableSpace.CountablyGenerated 𝒵 := inferInstance
  have hmk1 : ∀ (s : ℕ) (u : Unit), IsMarkovKernel (prot.roundKernelDist P₁ s) :=
    fun s _ => prot.instIsMarkovKernelRoundKernelDist P₁ s
  have hmk2 : ∀ (s : ℕ) (u : Unit), IsMarkovKernel (prot.roundKernelDist P₂ s) :=
    fun s _ => prot.instIsMarkovKernelRoundKernelDist P₂ s
  have huKL_m : ∀ (t : Fin k) (i : Fin n),
      Measurable (fun h : Fin t.val → Fin n → 𝒵 =>
        (klDiv (channelMix (P₁ t.val) (prot.Q t i h))
               (channelMix (P₂ t.val) (prot.Q t i h))).toReal) := fun t i => by
    let κ₁ : Kernel (Fin t.val → Fin n → 𝒵) 𝒵 :=
      Kernel.mk (fun h => channelMix (P₁ t.val) (prot.Q t i h))
        (measurable_channelMix (P := P₁ t.val) (prot.Q t i) (prot.hQ_meas t i))
    let κ₂ : Kernel (Fin t.val → Fin n → 𝒵) 𝒵 :=
      Kernel.mk (fun h => channelMix (P₂ t.val) (prot.Q t i h))
        (measurable_channelMix (P := P₂ t.val) (prot.Q t i) (prot.hQ_meas t i))
    have : IsMarkovKernel κ₁ := ⟨fun h => by
      have := prot.hQ_prob t i h
      exact isProbabilityMeasure_channelMix (hP₁_nn t.val) (hP₁_sum t.val) _⟩
    have : IsMarkovKernel κ₂ := ⟨fun h => by
      have := prot.hQ_prob t i h
      exact isProbabilityMeasure_channelMix (hP₂_nn t.val) (hP₂_sum t.val) _⟩
    exact (measurable_klDiv_kernel κ₁ κ₂).ennreal_toReal
  have hsum_m : ∀ t : Fin k, Measurable (fun h : Fin t.val → Fin n → 𝒵 =>
      ∑ i ∈ prot.batch t h,
        (klDiv (channelMix (P₁ t.val) (prot.Q t i h))
               (channelMix (P₂ t.val) (prot.Q t i h))).toReal) := fun t => by
    have hrew : (fun h : Fin t.val → Fin n → 𝒵 =>
          ∑ i ∈ prot.batch t h,
            (klDiv (channelMix (P₁ t.val) (prot.Q t i h))
                   (channelMix (P₂ t.val) (prot.Q t i h))).toReal) =
        fun h => ∑ i : Fin n, ({h' | i ∈ prot.batch t h'}).indicator
          (fun h' => (klDiv (channelMix (P₁ t.val) (prot.Q t i h'))
                            (channelMix (P₂ t.val) (prot.Q t i h'))).toReal) h := by
      funext h
      simp_rw [Set.indicator_apply, Set.mem_ofPred_eq, Finset.sum_ite_mem, Finset.univ_inter]
    rw [hrew]
    exact Finset.measurable_sum _ fun i _ => (huKL_m t i).indicator (prot.hbatch_meas t i)
  have hsum_int : ∀ t : Fin k, Integrable (fun h : Fin t.val → Fin n → 𝒵 =>
      ∑ i ∈ prot.batch t h,
        (klDiv (channelMix (P₁ t.val) (prot.Q t i h))
               (channelMix (P₂ t.val) (prot.Q t i h))).toReal)
      (adaptivePi (fun s _ => prot.roundKernelDist P₁ s) t.val ()) := fun t => by
    have : IsProbabilityMeasure (adaptivePi (fun s _ => prot.roundKernelDist P₁ s) t.val ()) :=
      @instIsProbabilityMeasureAdaptivePi _ _ _ _ hmk1 t.val ()
    refine Integrable.of_bound (hsum_m t).aestronglyMeasurable ((n : ℝ) * C) (ae_of_all _ fun h => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i _ => ENNReal.toReal_nonneg)]
    calc ∑ i ∈ prot.batch t h,
          (klDiv (channelMix (P₁ t.val) (prot.Q t i h))
                 (channelMix (P₂ t.val) (prot.Q t i h))).toReal
        ≤ ∑ _i ∈ prot.batch t h, C := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (huser_bd t i h)
          rwa [ENNReal.toReal_ofReal hC] at h1
      _ = ((prot.batch t h).card : ℝ) * C := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * C := mul_le_mul_of_nonneg_right
          (by exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)) hC
  have hround_lint : ∀ t : Fin k,
      ∫⁻ h, klDiv (prot.roundKernelDist P₁ t.val h) (prot.roundKernelDist P₂ t.val h)
        ∂(adaptivePi (fun s _ => prot.roundKernelDist P₁ s) t.val ()) =
      ENNReal.ofReal (∫ h,
        (∑ i ∈ prot.batch t h,
          (klDiv (channelMix (P₁ t.val) (prot.Q t i h))
                 (channelMix (P₂ t.val) (prot.Q t i h))).toReal)
        ∂(adaptivePi (fun s _ => prot.roundKernelDist P₁ s) t.val ())) := by
    intro t
    rw [ofReal_integral_eq_lintegral_ofReal (hsum_int t)
      (ae_of_all _ fun h => Finset.sum_nonneg fun i _ => ENNReal.toReal_nonneg)]
    refine lintegral_congr fun h => ?_
    rw [prot.roundKernelDist_apply (hP₁_nn t.val) (hP₁_sum t.val) t.isLt h,
        prot.roundKernelDist_apply (hP₂_nn t.val) (hP₂_sum t.val) t.isLt h]
    have : ∀ i : Fin n, IsProbabilityMeasure (if i ∈ prot.batch t h then
        channelMix (P₁ t.val) (prot.Q t i h) else Measure.dirac prot.bot) := by
      intro i; split_ifs
      · have := prot.hQ_prob t i h; exact isProbabilityMeasure_channelMix (hP₁_nn _) (hP₁_sum _) _
      · exact inferInstance
    have : ∀ i : Fin n, IsProbabilityMeasure (if i ∈ prot.batch t h then
        channelMix (P₂ t.val) (prot.Q t i h) else Measure.dirac prot.bot) := by
      intro i; split_ifs
      · have := prot.hQ_prob t i h; exact isProbabilityMeasure_channelMix (hP₂_nn _) (hP₂_sum _) _
      · exact inferInstance
    rw [klDiv_pi_eq_sum]
    have hite : ∀ i : Fin n,
        klDiv (if i ∈ prot.batch t h then channelMix (P₁ t.val) (prot.Q t i h) else Measure.dirac prot.bot)
              (if i ∈ prot.batch t h then channelMix (P₂ t.val) (prot.Q t i h) else Measure.dirac prot.bot) =
          if i ∈ prot.batch t h then
            ENNReal.ofReal (klDiv (channelMix (P₁ t.val) (prot.Q t i h)) (channelMix (P₂ t.val) (prot.Q t i h))).toReal
          else 0 := by
      intro i; split_ifs
      · exact (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (huser_bd t i h))).symm
      · simp
    simp_rw [hite, Finset.sum_ite_mem, Finset.univ_inter,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
  have hchain : klDiv (prot.transcriptLawSeq P₁) (prot.transcriptLawSeq P₂) =
      ∑ t : Fin k, ENNReal.ofReal (∫ h,
        (∑ i ∈ prot.batch t h,
          (klDiv (channelMix (P₁ t.val) (prot.Q t i h))
                 (channelMix (P₂ t.val) (prot.Q t i h))).toReal)
        ∂(adaptivePi (fun s _ => prot.roundKernelDist P₁ s) t.val ())) := by
    rw [SeqLDPProtocol.transcriptLawSeq, SeqLDPProtocol.transcriptLawSeq,
        @klDiv_adaptivePi_eq_sum_lintegral _ _ _ _ _ _ hmk1 hmk2 k () ()]
    exact Finset.sum_congr rfl fun t _ => hround_lint t
  refine ⟨?_, hsum_m, ?_⟩
  · rw [hchain]
    exact ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top
  · rw [hchain, ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
    refine Finset.sum_congr rfl fun t _ => ?_
    exact ENNReal.toReal_ofReal (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)

/-- **Proposition 4.1(1) (`prop:unified`, General Sequential Pure $\varepsilon$-LDP Progressive-Hybrid Contraction on Standard Borel Message Spaces)**:
For ANY prefix-indexed `TruncatedFamily d L k 𝒳` (arbitrary finite domain `𝒳`, full-support `P₀`,
density floor `ρ ∈ [0, 1]` including `ρ = 0`, and spectral contraction `κ ≥ 0`) and ANY `k`-round
standard-Borel sequentially interactive pure `ε`-LDP protocol `prot : SeqLDPProtocol n k 𝒳 𝒵`
(`prot.IsPureLDP ε`, allowing measurable adaptive pairwise-disjoint batches and fixed public seed),
the progressive hybrid `seqHybrid j` satisfies:
1. `∀ j, IsProbabilityMeasure (seqHybrid j)`;
2. `seqHybrid j` depends ONLY on `(j 0, ..., j (m_k - 1))` where `m_k = progTrunc L k k < L`;
3. `∀ j, klDiv (seqHybrid j) (prot.transcriptLaw (fam.P j L)) ≠ ⊤`;
4. `Avg_j (klDiv (seqHybrid j) (prot.transcriptLaw (fam.P j L))).toReal`
   `  ≤ (n * κ) / (2 * max ρ (exp (-ε))) * exp (-ε) * (exp ε - 1)²`. -/
theorem proposition_4_1_sequential
    {n k d L : ℕ} {𝒳 𝒵 : Type*}
    [Fintype 𝒳] [MeasurableSpace 𝒵] [StandardBorelSpace 𝒵]
    (hL : 2 ≤ L) (hd : L ≤ d) (hk1 : 1 ≤ k) (_hkL : k ≤ L)
    (fam : TruncatedFamily d L k 𝒳)
    (prot : SeqLDPProtocol n k 𝒳 𝒵)
    {ε : ℝ} (hε : 0 ≤ ε) (hDP : prot.IsPureLDP ε) :
    let seqHybrid : (Fin L ↪ Fin d) → Measure (Fin k → Fin n → 𝒵) := fun j =>
      prot.transcriptLawSeq (fun s => fam.P j (progTrunc L k (s + 1)))
    (∀ j, IsProbabilityMeasure (seqHybrid j)) ∧
    (∀ j₁ j₂ : Fin L ↪ Fin d,
      (∀ a : Fin L, a.val < progTrunc L k k → j₁ a = j₂ a) → seqHybrid j₁ = seqHybrid j₂) ∧
    (∀ j, klDiv (seqHybrid j) (prot.transcriptLaw (fam.P j L)) ≠ ⊤) ∧
    (Fintype.card (Fin L ↪ Fin d) : ℝ)⁻¹ *
      ∑ j : Fin L ↪ Fin d,
        (klDiv (seqHybrid j) (prot.transcriptLaw (fam.P j L))).toReal ≤
      ((n : ℝ) * fam.κ) / (2 * max fam.ρ (Real.exp (-ε))) *
        (Real.exp (-ε) * (Real.exp ε - 1) ^ 2) := by
  classical
  intro seqHybrid
  have hP₀_nn : ∀ x : 𝒳, 0 ≤ fam.P₀ x := fun x => (fam.hP₀_pos x).le
  have hmk_hyb : ∀ (j : Fin L ↪ Fin d) (s : ℕ) (u : Unit),
      IsMarkovKernel (prot.roundKernelDist (fun r => fam.P j (progTrunc L k (r + 1))) s) :=
    fun j s _ => prot.instIsMarkovKernelRoundKernelDist _ s
  have hprob_hyb : ∀ j, IsProbabilityMeasure (seqHybrid j) :=
    fun j => @instIsProbabilityMeasureAdaptivePi _ _ _ _ (hmk_hyb j) k ()
  have hdep_mk : ∀ j₁ j₂ : Fin L ↪ Fin d,
      (∀ a : Fin L, a.val < progTrunc L k k → j₁ a = j₂ a) → seqHybrid j₁ = seqHybrid j₂ :=
    fun _ _ hpref => seqLDP_hybrid_prefix_dep fam prot k hpref
  set γ_min : ℝ := max fam.ρ (Real.exp (-ε))
  have hγ_min_pos : 0 < γ_min := lt_of_lt_of_le (Real.exp_pos (-ε)) (le_max_right _ _)
  set C_kl : ℝ := (Real.exp ε) ^ 2 / (2 * γ_min)
  have hC_kl_nn : 0 ≤ C_kl := by positivity
  have hlocal_density : ∀ (t : Fin k) (i : Fin n) (h : Fin t.val → Fin n → 𝒵),
      let p0 := channelMix fam.P₀ (prot.Q t i h)
      ∃ c : 𝒵 → 𝒳 → ℝ,
        (∀ x, Measurable (fun z => c z x)) ∧
        (∀ z x, Real.exp (-ε) ≤ c z x ∧ c z x ≤ Real.exp ε) ∧
        (∀ z, ∑ x, fam.P₀ x * c z x = 1) ∧
        (∀ P : 𝒳 → ℝ, (∀ x, 0 ≤ P x) → (∑ x, P x = 1) →
          channelMix P (prot.Q t i h) = p0.withDensity (fun z => ENNReal.ofReal (∑ x, P x * c z x)) ∧
          ∫ z, (∑ x, P x * c z x) ∂p0 = 1) := by
    intro t i h
    have := prot.hQ_prob t i h
    exact pureLDP_local_density fam.P₀ fam.hP₀_pos fam.hP₀_sum (prot.Q t i h) hε (hDP t i h)
  have hkl_user_bd : ∀ (t : Fin k) (i : Fin n) (h : Fin t.val → Fin n → 𝒵) (j : Fin L ↪ Fin d),
      klDiv (channelMix (fam.P j (progTrunc L k (t.val + 1))) (prot.Q t i h))
            (channelMix (fam.P j L) (prot.Q t i h)) ≤ ENNReal.ofReal C_kl := by
    intro t i h j
    obtain ⟨c, hc_m, hc_bd, hc_mean, hwd⟩ := hlocal_density t i h
    have : ∀ x, IsProbabilityMeasure (prot.Q t i h x) := prot.hQ_prob t i h
    have : IsProbabilityMeasure (channelMix fam.P₀ (prot.Q t i h)) :=
      isProbabilityMeasure_channelMix hP₀_nn fam.hP₀_sum _
    have hm₁ : progTrunc L k (t.val + 1) ≤ L :=
      le_of_lt (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt t.isLt))
        (progTrunc_last_lt (by omega) hk1))
    obtain ⟨hwd1, hint1⟩ := hwd (fam.P j (progTrunc L k (t.val + 1))) (fam.hP_nn j _) (fam.hP_sum j _)
    obtain ⟨hwd2, hint2⟩ := hwd (fam.P j L) (fam.hP_nn j L) (fam.hP_sum j L)
    rw [hwd1, hwd2]
    have hγ_m : ∀ m, Measurable (fun z => ∑ x, fam.P j m x * c z x) := fun m =>
      Finset.measurable_sum _ fun x _ => measurable_const.mul (hc_m x)
    have hγ_bd : ∀ m, m ≤ L → ∀ z,
        γ_min ≤ ∑ x, fam.P j m x * c z x ∧ ∑ x, fam.P j m x * c z x ≤ Real.exp ε := by
      intro m hm z
      constructor
      · refine max_le ?_ ?_
        · calc fam.ρ = fam.ρ * ∑ x, fam.P₀ x * c z x := by rw [hc_mean z, mul_one]
            _ = ∑ x, (fam.ρ * fam.P₀ x) * c z x := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
            _ ≤ ∑ x, fam.P j m x * c z x := Finset.sum_le_sum fun x _ =>
                mul_le_mul_of_nonneg_right (fam.hfloor j m hm x) (le_trans (Real.exp_pos _).le (hc_bd z x).1)
        · calc Real.exp (-ε) = ∑ x, fam.P j m x * Real.exp (-ε) := by rw [← Finset.sum_mul, fam.hP_sum, one_mul]
            _ ≤ ∑ x, fam.P j m x * c z x := Finset.sum_le_sum fun x _ =>
                mul_le_mul_of_nonneg_left (hc_bd z x).1 (fam.hP_nn j m x)
      · calc ∑ x, fam.P j m x * c z x ≤ ∑ x, fam.P j m x * Real.exp ε :=
              Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hc_bd z x).2 (fam.hP_nn j m x)
          _ = Real.exp ε := by rw [← Finset.sum_mul, fam.hP_sum, one_mul]
    have hγ_int : ∀ m, m ≤ L → Integrable (fun z => ∑ x, fam.P j m x * c z x) (channelMix fam.P₀ (prot.Q t i h)) :=
      fun m hm => Integrable.of_bound (hγ_m m).aestronglyMeasurable (Real.exp ε) (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_trans hγ_min_pos.le (hγ_bd m hm z).1)]
        exact (hγ_bd m hm z).2)
    have hbel := (conditional_bregman_kl_elimination_ennreal (channelMix fam.P₀ (prot.Q t i h))
      (hγ_m (progTrunc L k (t.val + 1))) (hγ_m L)
      (fun z => lt_of_lt_of_le hγ_min_pos (hγ_bd _ hm₁ z).1)
      (fun z => lt_of_lt_of_le hγ_min_pos (hγ_bd L le_rfl z).1)
      (hγ_int _ hm₁) (hγ_int L le_rfl)).2.2
    rw [hint1, hint2] at hbel
    simp only [div_one] at hbel
    refine hbel.trans ?_
    calc ENNReal.ofReal (1 / (2 * 1)) * ∫⁻ z, ENNReal.ofReal
            (((∑ x, fam.P j (progTrunc L k (t.val + 1)) x * c z x) - (∑ x, fam.P j L x * c z x)) ^ 2 /
              min (∑ x, fam.P j (progTrunc L k (t.val + 1)) x * c z x) (∑ x, fam.P j L x * c z x))
            ∂(channelMix fam.P₀ (prot.Q t i h))
        ≤ ENNReal.ofReal (1 / 2) * ∫⁻ _z, ENNReal.ofReal ((Real.exp ε) ^ 2 / γ_min)
            ∂(channelMix fam.P₀ (prot.Q t i h)) := by
          rw [mul_one]
          refine mul_le_mul' le_rfl (lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_)
          have h1 := hγ_bd (progTrunc L k (t.val + 1)) hm₁ z
          have h2 := hγ_bd L le_rfl z
          refine div_le_div₀ (sq_nonneg _) ?_ hγ_min_pos (le_min h1.1 h2.1)
          have hdiff_hi : (∑ x, fam.P j (progTrunc L k (t.val + 1)) x * c z x) - (∑ x, fam.P j L x * c z x) ≤ Real.exp ε := by linarith
          have hdiff_lo : -(Real.exp ε) ≤ (∑ x, fam.P j (progTrunc L k (t.val + 1)) x * c z x) - (∑ x, fam.P j L x * c z x) := by linarith
          nlinarith
      _ = ENNReal.ofReal C_kl := by
          simp only [lintegral_const, measure_univ, mul_one]
          rw [← ENNReal.ofReal_mul (by norm_num)]
          congr 1; dsimp [C_kl]; ring
  have hkl_all : ∀ j : Fin L ↪ Fin d,
      klDiv (seqHybrid j) (prot.transcriptLaw (fam.P j L)) ≠ ⊤ ∧
      (∀ t : Fin k, Measurable (fun h : Fin t.val → Fin n → 𝒵 =>
        ∑ i ∈ prot.batch t h,
          (klDiv (channelMix (fam.P j (progTrunc L k (t.val + 1))) (prot.Q t i h))
                 (channelMix (fam.P j L) (prot.Q t i h))).toReal)) ∧
      (klDiv (seqHybrid j) (prot.transcriptLaw (fam.P j L))).toReal =
        ∑ t : Fin k, ∫ h,
          (∑ i ∈ prot.batch t h,
            (klDiv (channelMix (fam.P j (progTrunc L k (t.val + 1))) (prot.Q t i h))
                   (channelMix (fam.P j L) (prot.Q t i h))).toReal)
          ∂(adaptivePi (fun s _ => prot.roundKernelDist (fun r => fam.P j (progTrunc L k (r + 1))) s) t.val ()) :=
    fun j => seqLDP_kl_fin_and_eq prot (fun r => fam.P j (progTrunc L k (r + 1))) (fun _ => fam.P j L)
      (fun r => fam.hP_nn j _) (fun r => fam.hP_sum j _)
      (fun _ => fam.hP_nn j L) (fun _ => fam.hP_sum j L) hC_kl_nn (fun t i h => hkl_user_bd t i h j)
  have hkl_fin : ∀ j, klDiv (seqHybrid j) (prot.transcriptLaw (fam.P j L)) ≠ ⊤ := fun j => (hkl_all j).1
  have hkl_real_eq : ∀ j : Fin L ↪ Fin d,
      (klDiv (seqHybrid j) (prot.transcriptLaw (fam.P j L))).toReal =
        ∑ t : Fin k, ∫ h,
          (∑ i ∈ prot.batch t h,
            (klDiv (channelMix (fam.P j (progTrunc L k (t.val + 1))) (prot.Q t i h))
                   (channelMix (fam.P j L) (prot.Q t i h))).toReal)
          ∂(adaptivePi (fun s _ => prot.roundKernelDist (fun r => fam.P j (progTrunc L k (r + 1))) s) t.val ()) :=
    fun j => (hkl_all j).2.2
  let μ_t : (Fin L ↪ Fin d) → (t : Fin k) → Measure (Fin t.val → Fin n → 𝒵) := fun j t =>
    adaptivePi (fun s _ => prot.roundKernelDist (fun r => fam.P j (progTrunc L k (r + 1))) s) t.val ()
  have hprob_μt : ∀ j t, IsProbabilityMeasure (μ_t j t) := fun j t =>
    @instIsProbabilityMeasureAdaptivePi _ _ _ _ (hmk_hyb j) t.val ()
  have hsum_int : ∀ j₁ j₂ t, Integrable (fun h : Fin t.val → Fin n → 𝒵 =>
      ∑ i ∈ prot.batch t h,
        (klDiv (channelMix (fam.P j₁ (progTrunc L k (t.val + 1))) (prot.Q t i h))
               (channelMix (fam.P j₁ L) (prot.Q t i h))).toReal) (μ_t j₂ t) := fun j₁ j₂ t => by
    have := hprob_μt j₂ t
    refine Integrable.of_bound ((hkl_all j₁).2.1 t).aestronglyMeasurable ((n : ℝ) * C_kl) (ae_of_all _ fun h => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)]
    calc ∑ i ∈ prot.batch t h,
          (klDiv (channelMix (fam.P j₁ (progTrunc L k (t.val + 1))) (prot.Q t i h))
                 (channelMix (fam.P j₁ L) (prot.Q t i h))).toReal
        ≤ ∑ _i ∈ prot.batch t h, C_kl := Finset.sum_le_sum fun i _ => by
            have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hkl_user_bd t i h j₁)
            rwa [ENNReal.toReal_ofReal hC_kl_nn] at h1
      _ = ((prot.batch t h).card : ℝ) * C_kl := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * C_kl := mul_le_mul_of_nonneg_right
          (by exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)) hC_kl_nn
  have hcard_int : ∀ j t, Integrable (fun h : Fin t.val → Fin n → 𝒵 => ((prot.batch t h).card : ℝ)) (μ_t j t) :=
    fun j t => by
      have := hprob_μt j t
      refine Integrable.of_bound (prot.measurable_batch_card t).aestronglyMeasurable (n : ℝ) (ae_of_all _ fun h => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  set B_unit : ℝ := (fam.κ / (2 * 1 * γ_min)) * (Real.exp (-ε) * (Real.exp ε - 1) ^ 2)
  have hB_nn : 0 ≤ B_unit := by have := fam.hκ_nn; positivity
  have hround_le : ∀ t : Fin k,
      ∑ j : Fin L ↪ Fin d, ∫ h,
          (∑ i ∈ prot.batch t h,
            (klDiv (channelMix (fam.P j (progTrunc L k (t.val + 1))) (prot.Q t i h))
                   (channelMix (fam.P j L) (prot.Q t i h))).toReal) ∂(μ_t j t) ≤
      B_unit * ∑ j : Fin L ↪ Fin d, ∫ h, ((prot.batch t h).card : ℝ) ∂(μ_t j t) := by
    intro t
    have hm₀ : progTrunc L k t.val ≤ L :=
      le_of_lt (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega))
        (progTrunc_last_lt (by omega) hk1))
    have hm₁ : progTrunc L k (t.val + 1) ≤ L :=
      le_of_lt (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt t.isLt))
        (progTrunc_last_lt (by omega) hk1))
    rw [sum_staircase_by_prefix hm₀, sum_staircase_by_prefix hm₀, Finset.mul_sum]
    refine Finset.sum_le_sum fun pref _ => ?_
    by_cases hemp : (extSet hm₀ pref).Nonempty
    · obtain ⟨j₀, hj₀⟩ := hemp
      have := hprob_μt j₀ t
      have hpref_const : ∀ j ∈ extSet hm₀ pref, μ_t j t = μ_t j₀ t := by
        intro j hj
        refine seqLDP_hybrid_prefix_dep fam prot t.val fun a ha => ?_
        exact ((Finset.mem_filter.mp hj).2 ⟨a.val, ha⟩).trans ((Finset.mem_filter.mp hj₀).2 ⟨a.val, ha⟩).symm
      have hlhs_congr :
          ∑ j ∈ extSet hm₀ pref, ∫ h,
            (∑ i ∈ prot.batch t h,
              (klDiv (channelMix (fam.P j (progTrunc L k (t.val + 1))) (prot.Q t i h))
                     (channelMix (fam.P j L) (prot.Q t i h))).toReal) ∂(μ_t j t) =
          ∫ h, (∑ j ∈ extSet hm₀ pref, ∑ i ∈ prot.batch t h,
            (klDiv (channelMix (fam.P j (progTrunc L k (t.val + 1))) (prot.Q t i h))
                   (channelMix (fam.P j L) (prot.Q t i h))).toReal) ∂(μ_t j₀ t) := by
        have h1 : ∑ j ∈ extSet hm₀ pref, ∫ h, _ ∂(μ_t j t) =
            ∑ j ∈ extSet hm₀ pref, ∫ h,
              (∑ i ∈ prot.batch t h,
                (klDiv (channelMix (fam.P j (progTrunc L k (t.val + 1))) (prot.Q t i h))
                       (channelMix (fam.P j L) (prot.Q t i h))).toReal) ∂(μ_t j₀ t) :=
          Finset.sum_congr rfl fun j hj => by rw [hpref_const j hj]
        rw [h1, ← integral_finset_sum_local (μ_t j₀ t) (extSet hm₀ pref) fun j _ => hsum_int j j₀ t]
      have hrhs_congr :
          B_unit * ∑ j ∈ extSet hm₀ pref, ∫ h, ((prot.batch t h).card : ℝ) ∂(μ_t j t) =
          ∫ h, (((extSet hm₀ pref).card : ℝ) * B_unit) * ((prot.batch t h).card : ℝ) ∂(μ_t j₀ t) := by
        have h1 : ∑ j ∈ extSet hm₀ pref, ∫ h, ((prot.batch t h).card : ℝ) ∂(μ_t j t) =
            ∑ _j ∈ extSet hm₀ pref, ∫ h, ((prot.batch t h).card : ℝ) ∂(μ_t j₀ t) :=
          Finset.sum_congr rfl fun j hj => by rw [hpref_const j hj]
        rw [h1, Finset.sum_const, nsmul_eq_mul, integral_const_mul]
        ring
      rw [hlhs_congr, hrhs_congr]
      refine integral_mono
        (integrable_finset_sum_local (μ_t j₀ t) (extSet hm₀ pref) fun j _ => hsum_int j j₀ t)
        ((hcard_int j₀ t).const_mul _) fun h => ?_
      rw [Finset.sum_comm]
      calc ∑ i ∈ prot.batch t h,
            ∑ j ∈ extSet hm₀ pref,
              (klDiv (channelMix (fam.P j (progTrunc L k (t.val + 1))) (prot.Q t i h))
                     (channelMix (fam.P j L) (prot.Q t i h))).toReal
          ≤ ∑ _i ∈ prot.batch t h, (((extSet hm₀ pref).card : ℝ) * B_unit) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hc_pos : (0 : ℝ) < ((extSet hm₀ pref).card : ℝ) :=
              Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨j₀, hj₀⟩)
            obtain ⟨c, hc_m, hc_bd, hc_mean, hwd⟩ := hlocal_density t i h
            have : ∀ x, IsProbabilityMeasure (prot.Q t i h x) := prot.hQ_prob t i h
            have : IsProbabilityMeasure (channelMix fam.P₀ (prot.Q t i h)) :=
              isProbabilityMeasure_channelMix hP₀_nn fam.hP₀_sum _
            have hsu := single_user_pure_ldp_contraction
              (channelMix fam.P₀ (prot.Q t i h)) fam.P₀ fam.hP₀_pos fam.hP₀_sum ⟨j₀, hj₀⟩
              (fun j => fam.P j L) (fun j => fam.P j (progTrunc L k (t.val + 1)))
              (fun j => fam.hP_nn j L) (fun j => fam.hP_sum j L)
              (fun j => fam.hP_nn j _) (fun j => fam.hP_sum j _)
              fam.hρ_nn fam.hκ_nn zero_lt_one hε
              (fun j => fam.hfloor j L le_rfl) (fun j => fam.hfloor j _ hm₁) (fam.hspec t hm₀ pref)
              c hc_m hc_bd hc_mean
              (fun j _ => by rw [(hwd (fam.P j _) (fam.hP_nn j _) (fam.hP_sum j _)).2])
            have hrew : ∀ j : Fin L ↪ Fin d,
                klDiv (channelMix (fam.P j (progTrunc L k (t.val + 1))) (prot.Q t i h))
                      (channelMix (fam.P j L) (prot.Q t i h)) =
                  klDiv ((channelMix fam.P₀ (prot.Q t i h)).withDensity (fun z =>
                    ENNReal.ofReal ((∑ x, fam.P j (progTrunc L k (t.val + 1)) x * c z x) /
                      (∫ z, (∑ x, fam.P j (progTrunc L k (t.val + 1)) x * c z x) ∂(channelMix fam.P₀ (prot.Q t i h))))))
                    ((channelMix fam.P₀ (prot.Q t i h)).withDensity (fun z =>
                      ENNReal.ofReal ((∑ x, fam.P j L x * c z x) /
                        (∫ z, (∑ x, fam.P j L x * c z x) ∂(channelMix fam.P₀ (prot.Q t i h)))))) := by
              intro j
              obtain ⟨hwd1, hint1⟩ := hwd (fam.P j (progTrunc L k (t.val + 1))) (fam.hP_nn j _) (fam.hP_sum j _)
              obtain ⟨hwd2, hint2⟩ := hwd (fam.P j L) (fam.hP_nn j L) (fam.hP_sum j L)
              rw [hint1, hint2]; simp only [div_one]; rw [hwd1, hwd2]
            simp_rw [hrew]
            have hmul := mul_le_mul_of_nonneg_left hsu hc_pos.le
            rwa [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul] at hmul
        _ = (((extSet hm₀ pref).card : ℝ) * B_unit) * ((prot.batch t h).card : ℝ) := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
    · have hemp' : extSet hm₀ pref = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
      simp [hemp']
  refine ⟨hprob_hyb, hdep_mk, hkl_fin, ?_⟩
  simp_rw [hkl_real_eq]
  rw [Finset.sum_comm]
  have hne_J : Nonempty (Fin L ↪ Fin d) :=
    Function.Embedding.nonempty_of_card_le (by simp; omega)
  calc (Fintype.card (Fin L ↪ Fin d) : ℝ)⁻¹ *
        ∑ t : Fin k, ∑ j : Fin L ↪ Fin d, ∫ h,
          (∑ i ∈ prot.batch t h,
            (klDiv (channelMix (fam.P j (progTrunc L k (t.val + 1))) (prot.Q t i h))
                   (channelMix (fam.P j L) (prot.Q t i h))).toReal) ∂(μ_t j t)
      ≤ (Fintype.card (Fin L ↪ Fin d) : ℝ)⁻¹ *
          ∑ t : Fin k, B_unit *
            ∑ j : Fin L ↪ Fin d, ∫ h, ((prot.batch t h).card : ℝ) ∂(μ_t j t) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => hround_le t) (by positivity)
    _ = B_unit * ((Fintype.card (Fin L ↪ Fin d) : ℝ)⁻¹ *
          ∑ j : Fin L ↪ Fin d,
            ∑ t : Fin k, ∫ h, ((prot.batch t h).card : ℝ) ∂(μ_t j t)) := by
        rw [← Finset.mul_sum, Finset.sum_comm]; ring
    _ ≤ B_unit * ((Fintype.card (Fin L ↪ Fin d) : ℝ)⁻¹ * ∑ _j : Fin L ↪ Fin d, (n : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
            prot.expected_sum_batch_card_le (fun r => fam.hP_nn j _) (fun r => fam.hP_sum j _))
            (by positivity))
          hB_nn
    _ = B_unit * (n : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = ((n : ℝ) * fam.κ) / (2 * γ_min) * (Real.exp (-ε) * (Real.exp ε - 1) ^ 2) := by
        dsimp only [B_unit]; ring

/-- **Staircase Specialization of Proposition 4.1(1) (Sequential Pure $\varepsilon$-LDP Progressive-Hybrid Contraction on Standard Borel Message Spaces)**:
Derived directly by instantiating `proposition_4_1_sequential` on `staircaseTruncatedFamily`.
Applies to every `k`-round standard-Borel sequentially interactive pure `ε`-LDP protocol
(`prot.IsPureLDP ε`, with measurable adaptive disjoint batches and fixed public seed), exporting
dependence of `seqHybrid` strictly on the first `m_k = progTrunc L k k` indices. -/
theorem unified_sequential_pure_ldp_contraction
    {n k d L : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵] [StandardBorelSpace 𝒵]
    (hL : 2 ≤ L) (hd : 4 * L ≤ d) (hk1 : 1 ≤ k) (hkL : k ≤ L)
    (prot : SeqLDPProtocol n k (StaircaseSample d) 𝒵)
    {ε : ℝ} (hε : 0 ≤ ε) (hDP : prot.IsPureLDP ε) :
    let seqHybrid : (Fin L ↪ Fin d) → Measure (Fin k → Fin n → 𝒵) := fun j =>
      prot.transcriptLawSeq (fun s => truncProb j (progTrunc L k (s + 1)))
    (∀ j, IsProbabilityMeasure (seqHybrid j)) ∧
    (∀ j₁ j₂ : Fin L ↪ Fin d,
      (∀ a : Fin L, a.val < progTrunc L k k → j₁ a = j₂ a) → seqHybrid j₁ = seqHybrid j₂) ∧
    (∀ j, klDiv (seqHybrid j) (prot.transcriptLaw (truncProb j L)) ≠ ⊤) ∧
    (Fintype.card (Fin L ↪ Fin d) : ℝ)⁻¹ *
      ∑ j : Fin L ↪ Fin d,
        (klDiv (seqHybrid j) (prot.transcriptLaw (truncProb j L))).toReal ≤
      (3 * (n : ℝ) * min 1 (2 * Real.exp (-ε)) * (Real.exp ε - 1) ^ 2) /
        (16 * (L : ℝ) ^ 2 * (Nat.choose (d - progTrunc L k (k - 1)) (ceilDiv L k) : ℝ)) := by
  intro seqHybrid
  obtain ⟨hprob, hdep, hfin, hub⟩ :=
    proposition_4_1_sequential hL (by omega) hk1 hkL
      (staircaseTruncatedFamily hL hd hk1 hkL) prot hε hDP
  refine ⟨hprob, hdep, hfin, hub.trans_eq ?_⟩
  have hmin := exp_neg_div_max_half ε
  dsimp only [staircaseTruncatedFamily]
  rw [← hmin]
  ring

/-- **Theorem 1.5(2) (`thm:staircase`, Prior-Average Fixed-Seed Sequential Pure $\varepsilon$-LDP Lower Bound on Standard Borel Message Spaces)**:
Any $k$-round standard-Borel sequentially interactive pure $\varepsilon$-LDP protocol and fixed
estimator with measurable success events achieving uniform-prior average success
`Avg_j P_j(excessSqRisk < 1 / (8 L²)) ≥ 2 / 3` requires:
`n ≥ (8 * L²) / (3 * min 1 (2 * exp (-ε)) * (exp ε - 1)²) * C(d - m_{k-1}, q)`. -/
theorem staircase_sequential_pure_ldp_lower_bound_avg
    {n k d L : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵] [StandardBorelSpace 𝒵]
    (hL : 2 ≤ L) (hd : 4 * L ≤ d) (hk1 : 1 ≤ k) (hkL : k ≤ L)
    (prot : SeqLDPProtocol n k (StaircaseSample d) 𝒵)
    {ε : ℝ} (hε : 0 < ε) (hDP : prot.IsPureLDP ε)
    (est : (Fin k → Fin n → 𝒵) → (Fin d → Bool) → ℝ)
    (hGood_m : ∀ j : Fin L ↪ Fin d,
      MeasurableSet {z : Fin k → Fin n → 𝒵 | excessSqRisk (est z) j < 1 / (8 * (L : ℝ) ^ 2)})
    (hreal_avg : (2 / 3 : ℝ) ≤ (Fintype.card (Fin L ↪ Fin d) : ℝ)⁻¹ *
      ∑ j : Fin L ↪ Fin d,
        (prot.transcriptLaw (truncProb j L)
          {z | excessSqRisk (est z) j < 1 / (8 * (L : ℝ) ^ 2)}).toReal) :
    (8 * (L : ℝ) ^ 2) / (3 * min 1 (2 * Real.exp (-ε)) * (Real.exp ε - 1) ^ 2) *
        (Nat.choose (d - progTrunc L k (k - 1)) (ceilDiv L k) : ℝ) ≤ (n : ℝ) := by
  obtain ⟨hprob_hyb, hdep_mk, hkl_fin, hkl_ub⟩ :=
    unified_sequential_pure_ldp_contraction hL hd hk1 hkL prot hε.le hDP
  have hdep_hyb : ∀ j₁ j₂ : Fin L ↪ Fin d,
      (∀ a : Fin L, a.val < L - 1 → j₁ a = j₂ a) →
      prot.transcriptLawSeq (fun s => truncProb j₁ (progTrunc L k (s + 1))) =
      prot.transcriptLawSeq (fun s => truncProb j₂ (progTrunc L k (s + 1))) := by
    intro j₁ j₂ hpref
    have hmk_le : progTrunc L k k ≤ L - 1 := by
      have := progTrunc_last_lt (L := L) (k := k) (by omega) hk1; omega
    exact hdep_mk j₁ j₂ fun a ha => hpref a (lt_of_lt_of_le ha hmk_le)
  have hprob_real : ∀ j : Fin L ↪ Fin d, IsProbabilityMeasure (prot.transcriptLaw (truncProb j L)) :=
    fun j => @instIsProbabilityMeasureAdaptivePi _ _ _ _
      (fun s _ => prot.instIsMarkovKernelRoundKernelDist _ s) k ()
  have hne_J : Nonempty (Fin L ↪ Fin d) :=
    Function.Embedding.nonempty_of_card_le (by simp; omega)
  have hhyb_avg := packing_avg_prob_le_sixth hL hd _ hdep_hyb est hGood_m
  have hkl_lb := avg_klDiv_ge_of_avg_prob_gap _ (fun j => prot.transcriptLaw (truncProb j L))
    hkl_fin (fun j => {z | excessSqRisk (est z) j < 1 / (8 * (L : ℝ) ^ 2)})
    hGood_m (by norm_num : (1 / 6 : ℝ) ≤ 2 / 3) hreal_avg hhyb_avg
  have hhalf : (1 / 2 : ℝ) ≤ (3 * (n : ℝ) * min 1 (2 * Real.exp (-ε)) * (Real.exp ε - 1) ^ 2) /
      (16 * (L : ℝ) ^ 2 * (Nat.choose (d - progTrunc L k (k - 1)) (ceilDiv L k) : ℝ)) := by
    have hconst : 2 * (2 / 3 - 1 / 6 : ℝ) ^ 2 = 1 / 2 := by norm_num
    linarith
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexp_pos : 0 < (Real.exp ε - 1) ^ 2 := sq_pos_of_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hε))
  have hC_pos : 0 < min 1 (2 * Real.exp (-ε)) := lt_min zero_lt_one (by positivity)
  have hch_pos : (0 : ℝ) < (Nat.choose (d - progTrunc L k (k - 1)) (ceilDiv L k) : ℝ) := by
    have hm_lt : progTrunc L k k < L := progTrunc_last_lt (by omega) hk1
    have hq_le : ceilDiv L k ≤ L := ceilDiv_le hk1
    have hm_le : progTrunc L k (k - 1) ≤ progTrunc L k k := Nat.mul_le_mul_right _ (by omega)
    exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hden1 : 0 < 16 * (L : ℝ) ^ 2 * (Nat.choose (d - progTrunc L k (k - 1)) (ceilDiv L k) : ℝ) := by
    positivity
  have hden2 : 0 < 3 * min 1 (2 * Real.exp (-ε)) * (Real.exp ε - 1) ^ 2 := by positivity
  rw [le_div_iff₀ hden1] at hhalf
  rw [div_mul_eq_mul_div, div_le_iff₀ hden2]
  linarith

/-- **Theorem 1.5(2) (`thm:staircase`, Uniform Fixed-Seed Sequential Pure $\varepsilon$-LDP Lower Bound on Standard Borel Message Spaces)**:
Corollary of `staircase_sequential_pure_ldp_lower_bound_avg` for any fixed-seed $k$-round
standard-Borel sequential pure $\varepsilon$-LDP protocol achieving uniform accuracy `≥ 2 / 3`. -/
theorem staircase_sequential_pure_ldp_lower_bound
    {n k d L : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵] [StandardBorelSpace 𝒵]
    (hL : 2 ≤ L) (hd : 4 * L ≤ d) (hk1 : 1 ≤ k) (hkL : k ≤ L)
    (prot : SeqLDPProtocol n k (StaircaseSample d) 𝒵)
    {ε : ℝ} (hε : 0 < ε) (hDP : prot.IsPureLDP ε)
    (est : (Fin k → Fin n → 𝒵) → (Fin d → Bool) → ℝ)
    (hGood_m : ∀ j : Fin L ↪ Fin d,
      MeasurableSet {z : Fin k → Fin n → 𝒵 | excessSqRisk (est z) j < 1 / (8 * (L : ℝ) ^ 2)})
    (hacc : ∀ j : Fin L ↪ Fin d,
      (2 / 3 : ℝ) ≤ (prot.transcriptLaw (truncProb j L)
        {z | excessSqRisk (est z) j < 1 / (8 * (L : ℝ) ^ 2)}).toReal) :
    (8 * (L : ℝ) ^ 2) / (3 * min 1 (2 * Real.exp (-ε)) * (Real.exp ε - 1) ^ 2) *
        (Nat.choose (d - progTrunc L k (k - 1)) (ceilDiv L k) : ℝ) ≤ (n : ℝ) := by
  have hne_J : Nonempty (Fin L ↪ Fin d) :=
    Function.Embedding.nonempty_of_card_le (by simp; omega)
  refine staircase_sequential_pure_ldp_lower_bound_avg hL hd hk1 hkL prot hε hDP est hGood_m ?_
  calc (2 / 3 : ℝ) = (Fintype.card (Fin L ↪ Fin d) : ℝ)⁻¹ *
          ∑ _j : Fin L ↪ Fin d, (2 / 3 : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hacc j) (by positivity)

/-- **Theorem 1.5(2) (`thm:staircase`, Public-Randomness Sequential Pure $\varepsilon$-LDP Lower Bound on Standard Borel Message Spaces)**:
For ANY probability space `(𝒰, μ_U)` of public randomness, ANY seed-indexed $k$-round standard-Borel
sequential pure $\varepsilon$-LDP protocol `prot : 𝒰 → SeqLDPProtocol n k (StaircaseSample d) 𝒵`
with per-seed privacy `∀ u, (prot u).IsPureLDP ε` and estimator `est` achieving
`∀ j, E_{U ~ μ_U}[P_{prot U, j}(excessSqRisk (est U Z) j < 1 / (8 L²))] ≥ 2 / 3` requires:
`n ≥ (8 * L²) / (3 * min 1 (2 * exp (-ε)) * (exp ε - 1)²) * C(d - m_{k-1}, q)`. -/
theorem staircase_sequential_pure_ldp_lower_bound_public_coins
    {n k d L : ℕ} {𝒰 𝒵 : Type*}
    [MeasurableSpace 𝒰] (μ_U : Measure 𝒰) [IsProbabilityMeasure μ_U]
    [MeasurableSpace 𝒵] [StandardBorelSpace 𝒵]
    (hL : 2 ≤ L) (hd : 4 * L ≤ d) (hk1 : 1 ≤ k) (hkL : k ≤ L)
    (prot : 𝒰 → SeqLDPProtocol n k (StaircaseSample d) 𝒵)
    {ε : ℝ} (hε : 0 < ε) (hDP : ∀ u : 𝒰, (prot u).IsPureLDP ε)
    (est : 𝒰 → (Fin k → Fin n → 𝒵) → (Fin d → Bool) → ℝ)
    (hGood_m : ∀ (u : 𝒰) (j : Fin L ↪ Fin d),
      MeasurableSet {z : Fin k → Fin n → 𝒵 | excessSqRisk (est u z) j < 1 / (8 * (L : ℝ) ^ 2)})
    (hm : ∀ j : Fin L ↪ Fin d, AEStronglyMeasurable
      (fun u => ((prot u).transcriptLaw (truncProb j L)
        {z | excessSqRisk (est u z) j < 1 / (8 * (L : ℝ) ^ 2)}).toReal) μ_U)
    (hacc : ∀ j : Fin L ↪ Fin d,
      (2 / 3 : ℝ) ≤ ∫ u, ((prot u).transcriptLaw (truncProb j L)
        {z | excessSqRisk (est u z) j < 1 / (8 * (L : ℝ) ^ 2)}).toReal ∂μ_U) :
    (8 * (L : ℝ) ^ 2) / (3 * min 1 (2 * Real.exp (-ε)) * (Real.exp ε - 1) ^ 2) *
        (Nat.choose (d - progTrunc L k (k - 1)) (ceilDiv L k) : ℝ) ≤ (n : ℝ) := by
  have hne_J : Nonempty (Fin L ↪ Fin d) :=
    Function.Embedding.nonempty_of_card_le (by simp; omega)
  have hint : ∀ j : Fin L ↪ Fin d, Integrable
      (fun u => ((prot u).transcriptLaw (truncProb j L)
        {z | excessSqRisk (est u z) j < 1 / (8 * (L : ℝ) ^ 2)}).toReal) μ_U := fun j => by
    refine Integrable.of_bound (hm j) 1 (ae_of_all _ fun u => ?_)
    have : IsProbabilityMeasure ((prot u).transcriptLaw (truncProb j L)) :=
      @instIsProbabilityMeasureAdaptivePi _ _ _ _
        (fun s _ => (prot u).instIsMarkovKernelRoundKernelDist _ s) k ()
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mpr prob_le_one
      |>.trans_eq ENNReal.toReal_one
  obtain ⟨u, hu⟩ := exists_seed_avg_ge_of_integral_ge μ_U
    (fun u j => ((prot u).transcriptLaw (truncProb j L)
      {z | excessSqRisk (est u z) j < 1 / (8 * (L : ℝ) ^ 2)}).toReal)
    (2 / 3) hint hacc
  exact staircase_sequential_pure_ldp_lower_bound_avg hL hd hk1 hkL (prot u) hε (hDP u) (est u) (hGood_m u) hu

/-- **Theorem 1.5(2) (`thm:staircase`, Public Randomness + Independent Estimator Coins, Sequential Pure $\varepsilon$-LDP on Standard Borel Message Spaces)**:
Explicit two-space wrapper with public randomness `(𝒰, μ_U)` and independent estimator coins `(𝒲, μ_W)`. -/
theorem staircase_sequential_pure_ldp_lower_bound_public_and_est_coins
    {n k d L : ℕ} {𝒰 𝒲 𝒵 : Type*}
    [MeasurableSpace 𝒰] (μ_U : Measure 𝒰) [IsProbabilityMeasure μ_U]
    [MeasurableSpace 𝒲] (μ_W : Measure 𝒲) [IsProbabilityMeasure μ_W]
    [MeasurableSpace 𝒵] [StandardBorelSpace 𝒵]
    (hL : 2 ≤ L) (hd : 4 * L ≤ d) (hk1 : 1 ≤ k) (hkL : k ≤ L)
    (prot : 𝒰 → SeqLDPProtocol n k (StaircaseSample d) 𝒵)
    {ε : ℝ} (hε : 0 < ε) (hDP : ∀ u : 𝒰, (prot u).IsPureLDP ε)
    (est : 𝒰 → 𝒲 → (Fin k → Fin n → 𝒵) → (Fin d → Bool) → ℝ)
    (hGood_m : ∀ (u : 𝒰) (w : 𝒲) (j : Fin L ↪ Fin d),
      MeasurableSet {z : Fin k → Fin n → 𝒵 | excessSqRisk (est u w z) j < 1 / (8 * (L : ℝ) ^ 2)})
    (hm_W : ∀ (u : 𝒰) (j : Fin L ↪ Fin d), AEStronglyMeasurable
      (fun w => ((prot u).transcriptLaw (truncProb j L)
        {z | excessSqRisk (est u w z) j < 1 / (8 * (L : ℝ) ^ 2)}).toReal) μ_W)
    (hm_U : ∀ j : Fin L ↪ Fin d, AEStronglyMeasurable
      (fun u => ∫ w, ((prot u).transcriptLaw (truncProb j L)
        {z | excessSqRisk (est u w z) j < 1 / (8 * (L : ℝ) ^ 2)}).toReal ∂μ_W) μ_U)
    (hacc : ∀ j : Fin L ↪ Fin d,
      (2 / 3 : ℝ) ≤ ∫ u, (∫ w, ((prot u).transcriptLaw (truncProb j L)
        {z | excessSqRisk (est u w z) j < 1 / (8 * (L : ℝ) ^ 2)}).toReal ∂μ_W) ∂μ_U) :
    (8 * (L : ℝ) ^ 2) / (3 * min 1 (2 * Real.exp (-ε)) * (Real.exp ε - 1) ^ 2) *
        (Nat.choose (d - progTrunc L k (k - 1)) (ceilDiv L k) : ℝ) ≤ (n : ℝ) := by
  have hne_J : Nonempty (Fin L ↪ Fin d) :=
    Function.Embedding.nonempty_of_card_le (by simp; omega)
  have hbd : ∀ (u : 𝒰) (w : 𝒲) (j : Fin L ↪ Fin d),
      0 ≤ ((prot u).transcriptLaw (truncProb j L)
        {z | excessSqRisk (est u w z) j < 1 / (8 * (L : ℝ) ^ 2)}).toReal ∧
      ((prot u).transcriptLaw (truncProb j L)
        {z | excessSqRisk (est u w z) j < 1 / (8 * (L : ℝ) ^ 2)}).toReal ≤ 1 := fun u w j => by
    have : IsProbabilityMeasure ((prot u).transcriptLaw (truncProb j L)) :=
      @instIsProbabilityMeasureAdaptivePi _ _ _ _
        (fun s _ => (prot u).instIsMarkovKernelRoundKernelDist _ s) k ()
    exact ⟨ENNReal.toReal_nonneg,
      (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mpr prob_le_one
        |>.trans_eq ENNReal.toReal_one⟩
  have hint_W : ∀ u j, Integrable (fun w => ((prot u).transcriptLaw (truncProb j L)
      {z | excessSqRisk (est u w z) j < 1 / (8 * (L : ℝ) ^ 2)}).toReal) μ_W := fun u j =>
    Integrable.of_bound (hm_W u j) 1 (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hbd u w j).1]; exact (hbd u w j).2)
  have hint_U : ∀ j, Integrable (fun u => ∫ w, ((prot u).transcriptLaw (truncProb j L)
      {z | excessSqRisk (est u w z) j < 1 / (8 * (L : ℝ) ^ 2)}).toReal ∂μ_W) μ_U := fun j =>
    Integrable.of_bound (hm_U j) 1 (ae_of_all _ fun u => by
      have hnn : 0 ≤ ∫ w, ((prot u).transcriptLaw (truncProb j L)
          {z | excessSqRisk (est u w z) j < 1 / (8 * (L : ℝ) ^ 2)}).toReal ∂μ_W :=
        integral_nonneg fun w => (hbd u w j).1
      have hle : ∫ w, ((prot u).transcriptLaw (truncProb j L)
          {z | excessSqRisk (est u w z) j < 1 / (8 * (L : ℝ) ^ 2)}).toReal ∂μ_W ≤ 1 := by
        calc _ ≤ ∫ _w, (1 : ℝ) ∂μ_W := integral_mono (hint_W u j) (integrable_const 1) fun w => (hbd u w j).2
          _ = 1 := by simp
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]; exact hle)
  obtain ⟨u, w, huw⟩ := exists_seed_and_coin_avg_ge μ_U μ_W
    (fun u w j => ((prot u).transcriptLaw (truncProb j L)
      {z | excessSqRisk (est u w z) j < 1 / (8 * (L : ℝ) ^ 2)}).toReal)
    (2 / 3) hint_W hint_U hacc
  exact staircase_sequential_pure_ldp_lower_bound_avg hL hd hk1 hkL (prot u) hε (hDP u) (est u w) (hGood_m u w) huw

/-- **Theorem A.2 (`thm:approx-ldp`, Prior-Average Fixed-Seed Approximate $(\varepsilon,\delta)$-LDP Lower Bound on Standard Borel Message Spaces)**:
For all `L ≥ 2`, `d ≥ 4 L`, `1 ≤ k ≤ L`, `ε > 0`, and `0 ≤ δ` with `n * δ ≤ 1 / 100`, any
$k$-round standard-Borel sequentially interactive `(ε, δ)`-LDP protocol (`prot.IsApproxLDP ε δ`)
and fixed estimator with measurable success events achieving uniform-prior average success
`Avg_j P_j(excessSqRisk < 1 / (8 L²)) ≥ 2 / 3` requires:
`n ≥ (8 * L²) / (25 * sinh(ε / 2)²) * C(d - m_{k-1}, q)`
`= (32 * L²) / (25 * exp (-ε) * (exp ε - 1)²) * C(d - m_{k-1}, q)`. -/
theorem staircase_sequential_approx_ldp_lower_bound_avg
    {n k d L : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵] [StandardBorelSpace 𝒵]
    (hL : 2 ≤ L) (hd : 4 * L ≤ d) (hk1 : 1 ≤ k) (hkL : k ≤ L)
    (prot : SeqLDPProtocol n k (StaircaseSample d) 𝒵)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ) (hnδ : (n : ℝ) * δ ≤ 1 / 100)
    (hDP : prot.IsApproxLDP ε δ)
    (est : (Fin k → Fin n → 𝒵) → (Fin d → Bool) → ℝ)
    (hGood_m : ∀ j : Fin L ↪ Fin d,
      MeasurableSet {z : Fin k → Fin n → 𝒵 | excessSqRisk (est z) j < 1 / (8 * (L : ℝ) ^ 2)})
    (hreal_orig_avg : (2 / 3 : ℝ) ≤ (Fintype.card (Fin L ↪ Fin d) : ℝ)⁻¹ *
      ∑ j : Fin L ↪ Fin d,
        (prot.transcriptLaw (truncProb j L)
          {z | excessSqRisk (est z) j < 1 / (8 * (L : ℝ) ^ 2)}).toReal) :
    (8 * (L : ℝ) ^ 2) / (25 * (Real.sinh (ε / 2)) ^ 2) *
        (Nat.choose (d - progTrunc L k (k - 1)) (ceilDiv L k) : ℝ) ≤ (n : ℝ) := by
  classical
  have : MeasurableSpace.CountablyGenerated 𝒵 := inferInstance
  let P₀ : StaircaseSample d → ℝ := fun _ => unifSampleProb d
  have hP₀_pos : ∀ xy : StaircaseSample d, 0 < P₀ xy := fun _ => unifSampleProb_pos d
  have hP₀_nn : ∀ xy : StaircaseSample d, 0 ≤ P₀ xy := fun xy => (hP₀_pos xy).le
  have hP₀_sum : ∑ xy : StaircaseSample d, P₀ xy = 1 := sum_unifSampleProb d
  have hP_nn : ∀ (j : Fin L ↪ Fin d) (m : ℕ) (xy : StaircaseSample d), 0 ≤ truncProb j m xy :=
    fun j m xy => mul_nonneg (unifSampleProb_pos d).le
      (le_trans (by norm_num) (truncDensityRatio_bounds (by omega) j m xy).1)
  have hne_J : Nonempty (Fin L ↪ Fin d) :=
    Function.Embedding.nonempty_of_card_le (by simp; omega)
  -- Step 1: Jointly measurable one-sided clipped simulation prot_sim with TV ≤ n * δ ≤ 1/100
  obtain ⟨r, hr_m, hr_bd, hr_prob, prot_sim, hbot, hbatch, hQ_sim, htv_sim⟩ :=
    prot.exists_clipped_simulation hP₀_pos hP₀_sum hε hδ hDP
  -- Step 2: Average success probability of prot_sim is ≥ 2/3 - n*δ ≥ 197/300
  have hmk_orig : ∀ (j : Fin L ↪ Fin d) (s : ℕ) (u : Unit),
      IsMarkovKernel (prot.roundKernelDist (fun _ => truncProb j L) s) :=
    fun j s _ => prot.instIsMarkovKernelRoundKernelDist _ s
  have hmk_sim : ∀ (j : Fin L ↪ Fin d) (s : ℕ) (u : Unit),
      IsMarkovKernel (prot_sim.roundKernelDist (fun _ => truncProb j L) s) :=
    fun j s _ => prot_sim.instIsMarkovKernelRoundKernelDist _ s
  have hmk_hyb : ∀ (j : Fin L ↪ Fin d) (s : ℕ) (u : Unit),
      IsMarkovKernel (prot_sim.roundKernelDist (fun r => truncProb j (progTrunc L k (r + 1))) s) :=
    fun j s _ => prot_sim.instIsMarkovKernelRoundKernelDist _ s
  have hprob_orig : ∀ j, IsProbabilityMeasure (prot.transcriptLaw (truncProb j L)) :=
    fun j => @instIsProbabilityMeasureAdaptivePi _ _ _ _ (hmk_orig j) k ()
  have hprob_sim : ∀ j, IsProbabilityMeasure (prot_sim.transcriptLaw (truncProb j L)) :=
    fun j => @instIsProbabilityMeasureAdaptivePi _ _ _ _ (hmk_sim j) k ()
  let seqHybrid : (Fin L ↪ Fin d) → Measure (Fin k → Fin n → 𝒵) := fun j =>
    prot_sim.transcriptLawSeq (fun s => truncProb j (progTrunc L k (s + 1)))
  have hprob_hyb : ∀ j, IsProbabilityMeasure (seqHybrid j) :=
    fun j => @instIsProbabilityMeasureAdaptivePi _ _ _ _ (hmk_hyb j) k ()
  have hdiff_j : ∀ j : Fin L ↪ Fin d,
      (prot.transcriptLaw (truncProb j L)
        {z | excessSqRisk (est z) j < 1 / (8 * (L : ℝ) ^ 2)}).toReal -
      (prot_sim.transcriptLaw (truncProb j L)
        {z | excessSqRisk (est z) j < 1 / (8 * (L : ℝ) ^ 2)}).toReal ≤ (n : ℝ) * δ := by
    intro j
    have habs := abs_sub_le_tvProb (prot.transcriptLaw (truncProb j L))
      (prot_sim.transcriptLaw (truncProb j L))
      (s := {z | excessSqRisk (est z) j < 1 / (8 * (L : ℝ) ^ 2)}) (hGood_m j)
    have htv := htv_sim (truncProb j L) (hP_nn j L) (sum_truncProb j L)
    exact (le_abs_self _).trans (habs.trans htv)
  have hreal_avg : (197 / 300 : ℝ) ≤ (Fintype.card (Fin L ↪ Fin d) : ℝ)⁻¹ *
      ∑ j : Fin L ↪ Fin d,
        (prot_sim.transcriptLaw (truncProb j L)
          {z | excessSqRisk (est z) j < 1 / (8 * (L : ℝ) ^ 2)}).toReal := by
    have havg_diff :
        (Fintype.card (Fin L ↪ Fin d) : ℝ)⁻¹ *
          ∑ j : Fin L ↪ Fin d,
            (prot.transcriptLaw (truncProb j L)
              {z | excessSqRisk (est z) j < 1 / (8 * (L : ℝ) ^ 2)}).toReal -
        (Fintype.card (Fin L ↪ Fin d) : ℝ)⁻¹ *
          ∑ j : Fin L ↪ Fin d,
            (prot_sim.transcriptLaw (truncProb j L)
              {z | excessSqRisk (est z) j < 1 / (8 * (L : ℝ) ^ 2)}).toReal ≤ (n : ℝ) * δ := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      calc (Fintype.card (Fin L ↪ Fin d) : ℝ)⁻¹ *
            ∑ j : Fin L ↪ Fin d,
              ((prot.transcriptLaw (truncProb j L)
                {z | excessSqRisk (est z) j < 1 / (8 * (L : ℝ) ^ 2)}).toReal -
               (prot_sim.transcriptLaw (truncProb j L)
                {z | excessSqRisk (est z) j < 1 / (8 * (L : ℝ) ^ 2)}).toReal)
          ≤ (Fintype.card (Fin L ↪ Fin d) : ℝ)⁻¹ *
              ∑ _j : Fin L ↪ Fin d, ((n : ℝ) * δ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hdiff_j j) (by positivity)
        _ = (n : ℝ) * δ := by simp [Finset.sum_const, nsmul_eq_mul]
    linarith
  -- Step 3: Prefix dependence of seqHybrid via seqLDP_hybrid_prefix_dep
  have hdep_full : ∀ j₁ j₂ : Fin L ↪ Fin d,
      (∀ a : Fin L, a.val < L - 1 → j₁ a = j₂ a) → seqHybrid j₁ = seqHybrid j₂ := by
    intro j₁ j₂ hpref
    have hmk_le : progTrunc L k k ≤ L - 1 := by
      have := progTrunc_last_lt (L := L) (k := k) (by omega) hk1; omega
    exact seqLDP_hybrid_prefix_dep (staircaseTruncatedFamily hL hd hk1 hkL) prot_sim k
      fun a ha => hpref a (lt_of_lt_of_le ha hmk_le)
  -- Step 4: Uniform per-user KL upper bound and sharp sinh²(ε/2) contraction
  set C_kl : ℝ := (Real.exp ε) ^ 2 / (2 * Real.exp (-ε))
  have hC_kl_nn : 0 ≤ C_kl := by positivity
  have hkl_user_bd : ∀ (t : Fin k) (i : Fin n) (h : Fin t.val → Fin n → 𝒵) (j : Fin L ↪ Fin d),
      klDiv (channelMix (truncProb j (progTrunc L k (t.val + 1))) (prot_sim.Q t i h))
            (channelMix (truncProb j L) (prot_sim.Q t i h)) ≤ ENNReal.ofReal C_kl := by
    intro t i h j
    let ν := channelMix P₀ (prot.Q t i h)
    have : ∀ xy, IsProbabilityMeasure (prot.Q t i h xy) := prot.hQ_prob t i h
    have : IsProbabilityMeasure ν := isProbabilityMeasure_channelMix hP₀_nn hP₀_sum _
    have hrew : prot_sim.Q t i h = fun xy => ν.withDensity (fun z => ENNReal.ofReal (r t i h xy z)) := by
      funext xy; exact hQ_sim t i h xy
    rw [hrew,
        channelMix_withDensity ν (hP_nn j _) (hr_m t i h)
          (fun xy z => le_trans (Real.exp_pos _).le (hr_bd t i h xy z).1),
        channelMix_withDensity ν (hP_nn j L) (hr_m t i h)
          (fun xy z => le_trans (Real.exp_pos _).le (hr_bd t i h xy z).1)]
    have hγ_m : ∀ m, Measurable (fun z => ∑ xy, truncProb j m xy * r t i h xy z) := fun m =>
      Finset.measurable_sum _ fun xy _ => measurable_const.mul (hr_m t i h xy)
    have hbd_m : ∀ m z,
        Real.exp (-ε) ≤ ∑ xy, truncProb j m xy * r t i h xy z ∧
        ∑ xy, truncProb j m xy * r t i h xy z ≤ Real.exp ε := fun m z => by
      constructor
      · calc Real.exp (-ε) = ∑ xy, truncProb j m xy * Real.exp (-ε) := by rw [← Finset.sum_mul, sum_truncProb, one_mul]
          _ ≤ _ := Finset.sum_le_sum fun xy _ => mul_le_mul_of_nonneg_left (hr_bd t i h xy z).1 (hP_nn j m xy)
      · calc ∑ xy, truncProb j m xy * r t i h xy z ≤ ∑ xy, truncProb j m xy * Real.exp ε :=
              Finset.sum_le_sum fun xy _ => mul_le_mul_of_nonneg_left (hr_bd t i h xy z).2 (hP_nn j m xy)
          _ = Real.exp ε := by rw [← Finset.sum_mul, sum_truncProb, one_mul]
    have hγ_int : ∀ m, Integrable (fun z => ∑ xy, truncProb j m xy * r t i h xy z) ν := fun m =>
      Integrable.of_bound (hγ_m m).aestronglyMeasurable (Real.exp ε) (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_trans (Real.exp_pos _).le (hbd_m m z).1)]
        exact (hbd_m m z).2)
    have hint_m : ∀ m, ∫ z, (∑ xy, truncProb j m xy * r t i h xy z) ∂ν = 1 := fun m => by
      have : ∀ xy, IsProbabilityMeasure (ν.withDensity (fun z => ENNReal.ofReal (r t i h xy z))) :=
        hr_prob t i h
      have hprob_mix : IsProbabilityMeasure
          (channelMix (truncProb j m) (fun xy => ν.withDensity (fun z => ENNReal.ofReal (r t i h xy z)))) :=
        isProbabilityMeasure_channelMix (hP_nn j m) (sum_truncProb j m) _
      have h1 := hprob_mix.measure_univ
      rw [channelMix_withDensity ν (hP_nn j m) (hr_m t i h)
            (fun xy z => le_trans (Real.exp_pos _).le (hr_bd t i h xy z).1),
          withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
          ← ofReal_integral_eq_lintegral_ofReal (hγ_int m)
            (ae_of_all _ fun z => le_trans (Real.exp_pos _).le (hbd_m m z).1)] at h1
      have h2 := congrArg ENNReal.toReal h1
      rw [ENNReal.toReal_ofReal (integral_nonneg fun z => le_trans (Real.exp_pos _).le (hbd_m m z).1),
          ENNReal.toReal_one] at h2
      exact h2
    have hbel := (conditional_bregman_kl_elimination_ennreal ν
      (hγ_m (progTrunc L k (t.val + 1))) (hγ_m L)
      (fun z => lt_of_lt_of_le (Real.exp_pos (-ε)) (hbd_m _ z).1)
      (fun z => lt_of_lt_of_le (Real.exp_pos (-ε)) (hbd_m L z).1)
      (hγ_int _) (hγ_int L)).2.2
    rw [hint_m _, hint_m L] at hbel
    simp only [div_one] at hbel
    refine hbel.trans ?_
    calc ENNReal.ofReal (1 / (2 * 1)) * ∫⁻ z, ENNReal.ofReal
            (((∑ xy, truncProb j (progTrunc L k (t.val + 1)) xy * r t i h xy z) -
              (∑ xy, truncProb j L xy * r t i h xy z)) ^ 2 /
              min (∑ xy, truncProb j (progTrunc L k (t.val + 1)) xy * r t i h xy z)
                  (∑ xy, truncProb j L xy * r t i h xy z)) ∂ν
        ≤ ENNReal.ofReal (1 / 2) * ∫⁻ _z, ENNReal.ofReal ((Real.exp ε) ^ 2 / Real.exp (-ε)) ∂ν := by
          rw [mul_one]
          refine mul_le_mul' le_rfl (lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_)
          have h1 := hbd_m (progTrunc L k (t.val + 1)) z
          have h2 := hbd_m L z
          refine div_le_div₀ (sq_nonneg _) ?_ (Real.exp_pos (-ε)) (le_min h1.1 h2.1)
          have he_pos : 0 < Real.exp (-ε) := Real.exp_pos (-ε)
          have hdiff_hi : (∑ xy, truncProb j (progTrunc L k (t.val + 1)) xy * r t i h xy z) -
              (∑ xy, truncProb j L xy * r t i h xy z) ≤ Real.exp ε := by linarith
          have hdiff_lo : -(Real.exp ε) ≤ (∑ xy, truncProb j (progTrunc L k (t.val + 1)) xy * r t i h xy z) -
              (∑ xy, truncProb j L xy * r t i h xy z) := by linarith
          nlinarith
      _ = ENNReal.ofReal C_kl := by
          simp only [lintegral_const, measure_univ, mul_one]
          rw [← ENNReal.ofReal_mul (by norm_num)]
          congr 1; dsimp [C_kl]; ring
  have hkl_all : ∀ j : Fin L ↪ Fin d,
      klDiv (seqHybrid j) (prot_sim.transcriptLaw (truncProb j L)) ≠ ⊤ ∧
      (∀ t : Fin k, Measurable (fun h : Fin t.val → Fin n → 𝒵 =>
        ∑ i ∈ prot_sim.batch t h,
          (klDiv (channelMix (truncProb j (progTrunc L k (t.val + 1))) (prot_sim.Q t i h))
                 (channelMix (truncProb j L) (prot_sim.Q t i h))).toReal)) ∧
      (klDiv (seqHybrid j) (prot_sim.transcriptLaw (truncProb j L))).toReal =
        ∑ t : Fin k, ∫ h,
          (∑ i ∈ prot_sim.batch t h,
            (klDiv (channelMix (truncProb j (progTrunc L k (t.val + 1))) (prot_sim.Q t i h))
                   (channelMix (truncProb j L) (prot_sim.Q t i h))).toReal)
          ∂(adaptivePi (fun s _ => prot_sim.roundKernelDist (fun r => truncProb j (progTrunc L k (r + 1))) s) t.val ()) :=
    fun j => seqLDP_kl_fin_and_eq prot_sim (fun r => truncProb j (progTrunc L k (r + 1))) (fun _ => truncProb j L)
      (fun r => hP_nn j _) (fun r => sum_truncProb j _)
      (fun _ => hP_nn j L) (fun _ => sum_truncProb j L) hC_kl_nn (fun t i h => hkl_user_bd t i h j)
  have hkl_fin : ∀ j, klDiv (seqHybrid j) (prot_sim.transcriptLaw (truncProb j L)) ≠ ⊤ := fun j => (hkl_all j).1
  have hkl_real_eq : ∀ j : Fin L ↪ Fin d,
      (klDiv (seqHybrid j) (prot_sim.transcriptLaw (truncProb j L))).toReal =
        ∑ t : Fin k, ∫ h,
          (∑ i ∈ prot_sim.batch t h,
            (klDiv (channelMix (truncProb j (progTrunc L k (t.val + 1))) (prot_sim.Q t i h))
                   (channelMix (truncProb j L) (prot_sim.Q t i h))).toReal)
          ∂(adaptivePi (fun s _ => prot_sim.roundKernelDist (fun r => truncProb j (progTrunc L k (r + 1))) s) t.val ()) :=
    fun j => (hkl_all j).2.2
  let μ_t : (Fin L ↪ Fin d) → (t : Fin k) → Measure (Fin t.val → Fin n → 𝒵) := fun j t =>
    adaptivePi (fun s _ => prot_sim.roundKernelDist (fun r => truncProb j (progTrunc L k (r + 1))) s) t.val ()
  have hprob_μt : ∀ j t, IsProbabilityMeasure (μ_t j t) := fun j t =>
    @instIsProbabilityMeasureAdaptivePi _ _ _ _ (hmk_hyb j) t.val ()
  have hsum_int : ∀ j₁ j₂ t, Integrable (fun h : Fin t.val → Fin n → 𝒵 =>
      ∑ i ∈ prot_sim.batch t h,
        (klDiv (channelMix (truncProb j₁ (progTrunc L k (t.val + 1))) (prot_sim.Q t i h))
               (channelMix (truncProb j₁ L) (prot_sim.Q t i h))).toReal) (μ_t j₂ t) := fun j₁ j₂ t => by
    have := hprob_μt j₂ t
    refine Integrable.of_bound ((hkl_all j₁).2.1 t).aestronglyMeasurable ((n : ℝ) * C_kl) (ae_of_all _ fun h => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)]
    calc ∑ i ∈ prot_sim.batch t h,
          (klDiv (channelMix (truncProb j₁ (progTrunc L k (t.val + 1))) (prot_sim.Q t i h))
                 (channelMix (truncProb j₁ L) (prot_sim.Q t i h))).toReal
        ≤ ∑ _i ∈ prot_sim.batch t h, C_kl := Finset.sum_le_sum fun i _ => by
            have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hkl_user_bd t i h j₁)
            rwa [ENNReal.toReal_ofReal hC_kl_nn] at h1
      _ = ((prot_sim.batch t h).card : ℝ) * C_kl := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * C_kl := mul_le_mul_of_nonneg_right
          (by exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)) hC_kl_nn
  have hcard_int : ∀ j t, Integrable (fun h : Fin t.val → Fin n → 𝒵 => ((prot_sim.batch t h).card : ℝ)) (μ_t j t) :=
    fun j t => by
      have := hprob_μt j t
      refine Integrable.of_bound (prot_sim.measurable_batch_card t).aestronglyMeasurable (n : ℝ) (ae_of_all _ fun h => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  -- Chain rule in ℝ and per-round sharp sinh²(ε/2) contraction
  set B_sinh : ℝ := (3 * (Real.sinh (ε / 2)) ^ 2) /
      (2 * (L : ℝ) ^ 2 * (Nat.choose (d - progTrunc L k (k - 1)) (ceilDiv L k) : ℝ))
  have hB_nn : 0 ≤ B_sinh := by positivity
  have hround_le : ∀ t : Fin k,
      ∑ j : Fin L ↪ Fin d, ∫ h,
          (∑ i ∈ prot_sim.batch t h,
            (klDiv (channelMix (truncProb j (progTrunc L k (t.val + 1))) (prot_sim.Q t i h))
                   (channelMix (truncProb j L) (prot_sim.Q t i h))).toReal) ∂(μ_t j t) ≤
      B_sinh * ∑ j : Fin L ↪ Fin d, ∫ h, ((prot_sim.batch t h).card : ℝ) ∂(μ_t j t) := by
    intro t
    have hm₀ : progTrunc L k t.val ≤ L :=
      le_of_lt (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega))
        (progTrunc_last_lt (by omega) hk1))
    rw [sum_staircase_by_prefix hm₀, sum_staircase_by_prefix hm₀, Finset.mul_sum]
    refine Finset.sum_le_sum fun pref _ => ?_
    by_cases hemp : (extSet hm₀ pref).Nonempty
    · obtain ⟨j₀, hj₀⟩ := hemp
      have := hprob_μt j₀ t
      have hpref_const : ∀ j ∈ extSet hm₀ pref, μ_t j t = μ_t j₀ t := by
        intro j hj
        refine seqLDP_hybrid_prefix_dep (staircaseTruncatedFamily hL hd hk1 hkL) prot_sim t.val fun a ha => ?_
        exact ((Finset.mem_filter.mp hj).2 ⟨a.val, ha⟩).trans ((Finset.mem_filter.mp hj₀).2 ⟨a.val, ha⟩).symm
      have hlhs_congr :
          ∑ j ∈ extSet hm₀ pref, ∫ h,
            (∑ i ∈ prot_sim.batch t h,
              (klDiv (channelMix (truncProb j (progTrunc L k (t.val + 1))) (prot_sim.Q t i h))
                     (channelMix (truncProb j L) (prot_sim.Q t i h))).toReal) ∂(μ_t j t) =
          ∫ h, (∑ j ∈ extSet hm₀ pref, ∑ i ∈ prot_sim.batch t h,
            (klDiv (channelMix (truncProb j (progTrunc L k (t.val + 1))) (prot_sim.Q t i h))
                   (channelMix (truncProb j L) (prot_sim.Q t i h))).toReal) ∂(μ_t j₀ t) := by
        have h1 : ∑ j ∈ extSet hm₀ pref, ∫ h, _ ∂(μ_t j t) =
            ∑ j ∈ extSet hm₀ pref, ∫ h,
              (∑ i ∈ prot_sim.batch t h,
                (klDiv (channelMix (truncProb j (progTrunc L k (t.val + 1))) (prot_sim.Q t i h))
                       (channelMix (truncProb j L) (prot_sim.Q t i h))).toReal) ∂(μ_t j₀ t) :=
          Finset.sum_congr rfl fun j hj => by rw [hpref_const j hj]
        rw [h1, ← integral_finset_sum_local (μ_t j₀ t) (extSet hm₀ pref) fun j _ => hsum_int j j₀ t]
      have hrhs_congr :
          B_sinh * ∑ j ∈ extSet hm₀ pref, ∫ h, ((prot_sim.batch t h).card : ℝ) ∂(μ_t j t) =
          ∫ h, (((extSet hm₀ pref).card : ℝ) * B_sinh) * ((prot_sim.batch t h).card : ℝ) ∂(μ_t j₀ t) := by
        have h1 : ∑ j ∈ extSet hm₀ pref, ∫ h, ((prot_sim.batch t h).card : ℝ) ∂(μ_t j t) =
            ∑ _j ∈ extSet hm₀ pref, ∫ h, ((prot_sim.batch t h).card : ℝ) ∂(μ_t j₀ t) :=
          Finset.sum_congr rfl fun j hj => by rw [hpref_const j hj]
        rw [h1, Finset.sum_const, nsmul_eq_mul, integral_const_mul]
        ring
      rw [hlhs_congr, hrhs_congr]
      refine integral_mono
        (integrable_finset_sum_local (μ_t j₀ t) (extSet hm₀ pref) fun j _ => hsum_int j j₀ t)
        ((hcard_int j₀ t).const_mul _) fun h => ?_
      rw [Finset.sum_comm]
      calc ∑ i ∈ prot_sim.batch t h,
            ∑ j ∈ extSet hm₀ pref,
              (klDiv (channelMix (truncProb j (progTrunc L k (t.val + 1))) (prot_sim.Q t i h))
                     (channelMix (truncProb j L) (prot_sim.Q t i h))).toReal
          ≤ ∑ _i ∈ prot_sim.batch t h, (((extSet hm₀ pref).card : ℝ) * B_sinh) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hc_pos : (0 : ℝ) < ((extSet hm₀ pref).card : ℝ) :=
              Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨j₀, hj₀⟩)
            have : ∀ xy, IsProbabilityMeasure (prot.Q t i h xy) := prot.hQ_prob t i h
            have : IsProbabilityMeasure (channelMix P₀ (prot.Q t i h)) :=
              isProbabilityMeasure_channelMix hP₀_nn hP₀_sum _
            have hsu := single_user_approx_ldp_sinh_contraction
              (channelMix P₀ (prot.Q t i h)) hL hd hk1 hkL t.isLt pref hε.le
              (r := r t i h) (hr_m t i h) (hr_bd t i h) (hr_prob t i h)
            have hQ_eq : prot_sim.Q t i h = fun xy =>
                (channelMix P₀ (prot.Q t i h)).withDensity (fun z => ENNReal.ofReal (r t i h xy z)) := by
              funext xy; exact hQ_sim t i h xy
            rw [hQ_eq]
            have hmul := mul_le_mul_of_nonneg_left hsu hc_pos.le
            rwa [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul] at hmul
        _ = (((extSet hm₀ pref).card : ℝ) * B_sinh) * ((prot_sim.batch t h).card : ℝ) := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
    · have hemp' : extSet hm₀ pref = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
      simp [hemp']
  -- Step 5: Combine KL upper bound (≤ n * B_sinh) with Pinsker lower bound (≥ 2401/5000)
  have hne_J : Nonempty (Fin L ↪ Fin d) :=
    Function.Embedding.nonempty_of_card_le (by simp; omega)
  have hkl_ub :
      (Fintype.card (Fin L ↪ Fin d) : ℝ)⁻¹ *
        ∑ j : Fin L ↪ Fin d,
          (klDiv (seqHybrid j) (prot_sim.transcriptLaw (truncProb j L))).toReal ≤
        B_sinh * (n : ℝ) := by
    simp_rw [hkl_real_eq]
    rw [Finset.sum_comm]
    calc (Fintype.card (Fin L ↪ Fin d) : ℝ)⁻¹ *
          ∑ t : Fin k, ∑ j : Fin L ↪ Fin d, ∫ h,
            (∑ i ∈ prot_sim.batch t h,
              (klDiv (channelMix (truncProb j (progTrunc L k (t.val + 1))) (prot_sim.Q t i h))
                     (channelMix (truncProb j L) (prot_sim.Q t i h))).toReal) ∂(μ_t j t)
        ≤ (Fintype.card (Fin L ↪ Fin d) : ℝ)⁻¹ *
            ∑ t : Fin k, B_sinh *
              ∑ j : Fin L ↪ Fin d, ∫ h, ((prot_sim.batch t h).card : ℝ) ∂(μ_t j t) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => hround_le t) (by positivity)
      _ = B_sinh * ((Fintype.card (Fin L ↪ Fin d) : ℝ)⁻¹ *
            ∑ j : Fin L ↪ Fin d,
              ∑ t : Fin k, ∫ h, ((prot_sim.batch t h).card : ℝ) ∂(μ_t j t)) := by
          rw [← Finset.mul_sum, Finset.sum_comm]; ring
      _ ≤ B_sinh * ((Fintype.card (Fin L ↪ Fin d) : ℝ)⁻¹ * ∑ _j : Fin L ↪ Fin d, (n : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
              prot_sim.expected_sum_batch_card_le (fun r => hP_nn j _) (fun r => sum_truncProb j _))
              (by positivity))
            hB_nn
      _ = B_sinh * (n : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hhyb_avg := packing_avg_prob_le_sixth hL hd seqHybrid hdep_full est hGood_m
  have hkl_lb := avg_klDiv_ge_of_avg_prob_gap seqHybrid
    (fun j => prot_sim.transcriptLaw (truncProb j L))
    hkl_fin (fun j => {z | excessSqRisk (est z) j < 1 / (8 * (L : ℝ) ^ 2)})
    hGood_m (by norm_num : (1 / 6 : ℝ) ≤ 197 / 300) hreal_avg hhyb_avg
  have hcomb : (2400 / 5000 : ℝ) ≤ B_sinh * (n : ℝ) := by
    have hconst : (2400 / 5000 : ℝ) ≤ 2 * (197 / 300 - 1 / 6 : ℝ) ^ 2 := by norm_num
    linarith
  have hsinh_pos : 0 < (Real.sinh (ε / 2)) ^ 2 := by
    have h4 := four_mul_sinh_half_sq_eq ε
    have hpos : 0 < Real.exp (-ε) * (Real.exp ε - 1) ^ 2 :=
      mul_pos (Real.exp_pos _) (sq_pos_of_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)))
    linarith
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hch_pos : (0 : ℝ) < (Nat.choose (d - progTrunc L k (k - 1)) (ceilDiv L k) : ℝ) := by
    have hm_lt : progTrunc L k k < L := progTrunc_last_lt (by omega) hk1
    have hq_le : ceilDiv L k ≤ L := ceilDiv_le hk1
    have hm_le : progTrunc L k (k - 1) ≤ progTrunc L k k := Nat.mul_le_mul_right _ (by omega)
    exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  dsimp only [B_sinh] at hcomb
  have hden1 : 0 < 2 * (L : ℝ) ^ 2 * (Nat.choose (d - progTrunc L k (k - 1)) (ceilDiv L k) : ℝ) := by
    positivity
  have hden2 : 0 < 25 * (Real.sinh (ε / 2)) ^ 2 := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hden1] at hcomb
  rw [div_mul_eq_mul_div, div_le_iff₀ hden2]
  linarith

/-- **Theorem A.2 (`thm:approx-ldp`, Uniform Fixed-Seed Approximate $(\varepsilon,\delta)$-LDP Lower Bound on Standard Borel Message Spaces)**:
Corollary of `staircase_sequential_approx_ldp_lower_bound_avg` for any fixed-seed $k$-round
standard-Borel sequential `(ε, δ)`-LDP protocol achieving uniform accuracy `≥ 2 / 3`. -/
theorem staircase_sequential_approx_ldp_lower_bound
    {n k d L : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵] [StandardBorelSpace 𝒵]
    (hL : 2 ≤ L) (hd : 4 * L ≤ d) (hk1 : 1 ≤ k) (hkL : k ≤ L)
    (prot : SeqLDPProtocol n k (StaircaseSample d) 𝒵)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ) (hnδ : (n : ℝ) * δ ≤ 1 / 100)
    (hDP : prot.IsApproxLDP ε δ)
    (est : (Fin k → Fin n → 𝒵) → (Fin d → Bool) → ℝ)
    (hGood_m : ∀ j : Fin L ↪ Fin d,
      MeasurableSet {z : Fin k → Fin n → 𝒵 | excessSqRisk (est z) j < 1 / (8 * (L : ℝ) ^ 2)})
    (hacc : ∀ j : Fin L ↪ Fin d,
      (2 / 3 : ℝ) ≤ (prot.transcriptLaw (truncProb j L)
        {z | excessSqRisk (est z) j < 1 / (8 * (L : ℝ) ^ 2)}).toReal) :
    (8 * (L : ℝ) ^ 2) / (25 * (Real.sinh (ε / 2)) ^ 2) *
        (Nat.choose (d - progTrunc L k (k - 1)) (ceilDiv L k) : ℝ) ≤ (n : ℝ) := by
  have hne_J : Nonempty (Fin L ↪ Fin d) :=
    Function.Embedding.nonempty_of_card_le (by simp; omega)
  refine staircase_sequential_approx_ldp_lower_bound_avg hL hd hk1 hkL prot hε hδ hnδ hDP est hGood_m ?_
  calc (2 / 3 : ℝ) = (Fintype.card (Fin L ↪ Fin d) : ℝ)⁻¹ *
          ∑ _j : Fin L ↪ Fin d, (2 / 3 : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hacc j) (by positivity)

/-- **Theorem A.2 (`thm:approx-ldp`, Public-Randomness Approximate $(\varepsilon,\delta)$-LDP Lower Bound on Standard Borel Message Spaces)**:
For ANY probability space `(𝒰, μ_U)` of public randomness, ANY seed-indexed $k$-round standard-Borel
sequential `(ε, δ)`-LDP protocol `prot : 𝒰 → SeqLDPProtocol n k (StaircaseSample d) 𝒵` with
per-seed privacy `∀ u, (prot u).IsApproxLDP ε δ`, `n * δ ≤ 1 / 100`, and estimator `est` achieving
`∀ j, E_{U ~ μ_U}[P_{prot U, j}(excessSqRisk (est U Z) j < 1 / (8 L²))] ≥ 2 / 3` requires:
`n ≥ (8 * L²) / (25 * sinh(ε / 2)²) * C(d - m_{k-1}, q)`. -/
theorem staircase_sequential_approx_ldp_lower_bound_public_coins
    {n k d L : ℕ} {𝒰 𝒵 : Type*}
    [MeasurableSpace 𝒰] (μ_U : Measure 𝒰) [IsProbabilityMeasure μ_U]
    [MeasurableSpace 𝒵] [StandardBorelSpace 𝒵]
    (hL : 2 ≤ L) (hd : 4 * L ≤ d) (hk1 : 1 ≤ k) (hkL : k ≤ L)
    (prot : 𝒰 → SeqLDPProtocol n k (StaircaseSample d) 𝒵)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ) (hnδ : (n : ℝ) * δ ≤ 1 / 100)
    (hDP : ∀ u : 𝒰, (prot u).IsApproxLDP ε δ)
    (est : 𝒰 → (Fin k → Fin n → 𝒵) → (Fin d → Bool) → ℝ)
    (hGood_m : ∀ (u : 𝒰) (j : Fin L ↪ Fin d),
      MeasurableSet {z : Fin k → Fin n → 𝒵 | excessSqRisk (est u z) j < 1 / (8 * (L : ℝ) ^ 2)})
    (hm : ∀ j : Fin L ↪ Fin d, AEStronglyMeasurable
      (fun u => ((prot u).transcriptLaw (truncProb j L)
        {z | excessSqRisk (est u z) j < 1 / (8 * (L : ℝ) ^ 2)}).toReal) μ_U)
    (hacc : ∀ j : Fin L ↪ Fin d,
      (2 / 3 : ℝ) ≤ ∫ u, ((prot u).transcriptLaw (truncProb j L)
        {z | excessSqRisk (est u z) j < 1 / (8 * (L : ℝ) ^ 2)}).toReal ∂μ_U) :
    (8 * (L : ℝ) ^ 2) / (25 * (Real.sinh (ε / 2)) ^ 2) *
        (Nat.choose (d - progTrunc L k (k - 1)) (ceilDiv L k) : ℝ) ≤ (n : ℝ) := by
  have hne_J : Nonempty (Fin L ↪ Fin d) :=
    Function.Embedding.nonempty_of_card_le (by simp; omega)
  have hint : ∀ j : Fin L ↪ Fin d, Integrable
      (fun u => ((prot u).transcriptLaw (truncProb j L)
        {z | excessSqRisk (est u z) j < 1 / (8 * (L : ℝ) ^ 2)}).toReal) μ_U := fun j => by
    refine Integrable.of_bound (hm j) 1 (ae_of_all _ fun u => ?_)
    have : IsProbabilityMeasure ((prot u).transcriptLaw (truncProb j L)) :=
      @instIsProbabilityMeasureAdaptivePi _ _ _ _
        (fun s _ => (prot u).instIsMarkovKernelRoundKernelDist _ s) k ()
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mpr prob_le_one
      |>.trans_eq ENNReal.toReal_one
  obtain ⟨u, hu⟩ := exists_seed_avg_ge_of_integral_ge μ_U
    (fun u j => ((prot u).transcriptLaw (truncProb j L)
      {z | excessSqRisk (est u z) j < 1 / (8 * (L : ℝ) ^ 2)}).toReal)
    (2 / 3) hint hacc
  exact staircase_sequential_approx_ldp_lower_bound_avg hL hd hk1 hkL (prot u) hε hδ hnδ (hDP u) (est u) (hGood_m u) hu

/-- **Theorem A.2 (`thm:approx-ldp`, Public Randomness + Independent Estimator Coins, Sequential Approximate $(\varepsilon,\delta)$-LDP on Standard Borel Message Spaces)**:
Explicit two-space wrapper with public randomness `(𝒰, μ_U)` and independent estimator coins `(𝒲, μ_W)`. -/
theorem staircase_sequential_approx_ldp_lower_bound_public_and_est_coins
    {n k d L : ℕ} {𝒰 𝒲 𝒵 : Type*}
    [MeasurableSpace 𝒰] (μ_U : Measure 𝒰) [IsProbabilityMeasure μ_U]
    [MeasurableSpace 𝒲] (μ_W : Measure 𝒲) [IsProbabilityMeasure μ_W]
    [MeasurableSpace 𝒵] [StandardBorelSpace 𝒵]
    (hL : 2 ≤ L) (hd : 4 * L ≤ d) (hk1 : 1 ≤ k) (hkL : k ≤ L)
    (prot : 𝒰 → SeqLDPProtocol n k (StaircaseSample d) 𝒵)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ) (hnδ : (n : ℝ) * δ ≤ 1 / 100)
    (hDP : ∀ u : 𝒰, (prot u).IsApproxLDP ε δ)
    (est : 𝒰 → 𝒲 → (Fin k → Fin n → 𝒵) → (Fin d → Bool) → ℝ)
    (hGood_m : ∀ (u : 𝒰) (w : 𝒲) (j : Fin L ↪ Fin d),
      MeasurableSet {z : Fin k → Fin n → 𝒵 | excessSqRisk (est u w z) j < 1 / (8 * (L : ℝ) ^ 2)})
    (hm_W : ∀ (u : 𝒰) (j : Fin L ↪ Fin d), AEStronglyMeasurable
      (fun w => ((prot u).transcriptLaw (truncProb j L)
        {z | excessSqRisk (est u w z) j < 1 / (8 * (L : ℝ) ^ 2)}).toReal) μ_W)
    (hm_U : ∀ j : Fin L ↪ Fin d, AEStronglyMeasurable
      (fun u => ∫ w, ((prot u).transcriptLaw (truncProb j L)
        {z | excessSqRisk (est u w z) j < 1 / (8 * (L : ℝ) ^ 2)}).toReal ∂μ_W) μ_U)
    (hacc : ∀ j : Fin L ↪ Fin d,
      (2 / 3 : ℝ) ≤ ∫ u, (∫ w, ((prot u).transcriptLaw (truncProb j L)
        {z | excessSqRisk (est u w z) j < 1 / (8 * (L : ℝ) ^ 2)}).toReal ∂μ_W) ∂μ_U) :
    (8 * (L : ℝ) ^ 2) / (25 * (Real.sinh (ε / 2)) ^ 2) *
        (Nat.choose (d - progTrunc L k (k - 1)) (ceilDiv L k) : ℝ) ≤ (n : ℝ) := by
  have hne_J : Nonempty (Fin L ↪ Fin d) :=
    Function.Embedding.nonempty_of_card_le (by simp; omega)
  have hbd : ∀ (u : 𝒰) (w : 𝒲) (j : Fin L ↪ Fin d),
      0 ≤ ((prot u).transcriptLaw (truncProb j L)
        {z | excessSqRisk (est u w z) j < 1 / (8 * (L : ℝ) ^ 2)}).toReal ∧
      ((prot u).transcriptLaw (truncProb j L)
        {z | excessSqRisk (est u w z) j < 1 / (8 * (L : ℝ) ^ 2)}).toReal ≤ 1 := fun u w j => by
    have : IsProbabilityMeasure ((prot u).transcriptLaw (truncProb j L)) :=
      @instIsProbabilityMeasureAdaptivePi _ _ _ _
        (fun s _ => (prot u).instIsMarkovKernelRoundKernelDist _ s) k ()
    exact ⟨ENNReal.toReal_nonneg,
      (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mpr prob_le_one
        |>.trans_eq ENNReal.toReal_one⟩
  have hint_W : ∀ u j, Integrable (fun w => ((prot u).transcriptLaw (truncProb j L)
      {z | excessSqRisk (est u w z) j < 1 / (8 * (L : ℝ) ^ 2)}).toReal) μ_W := fun u j =>
    Integrable.of_bound (hm_W u j) 1 (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hbd u w j).1]; exact (hbd u w j).2)
  have hint_U : ∀ j, Integrable (fun u => ∫ w, ((prot u).transcriptLaw (truncProb j L)
      {z | excessSqRisk (est u w z) j < 1 / (8 * (L : ℝ) ^ 2)}).toReal ∂μ_W) μ_U := fun j =>
    Integrable.of_bound (hm_U j) 1 (ae_of_all _ fun u => by
      have hnn : 0 ≤ ∫ w, ((prot u).transcriptLaw (truncProb j L)
          {z | excessSqRisk (est u w z) j < 1 / (8 * (L : ℝ) ^ 2)}).toReal ∂μ_W :=
        integral_nonneg fun w => (hbd u w j).1
      have hle : ∫ w, ((prot u).transcriptLaw (truncProb j L)
          {z | excessSqRisk (est u w z) j < 1 / (8 * (L : ℝ) ^ 2)}).toReal ∂μ_W ≤ 1 := by
        calc _ ≤ ∫ _w, (1 : ℝ) ∂μ_W := integral_mono (hint_W u j) (integrable_const 1) fun w => (hbd u w j).2
          _ = 1 := by simp
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]; exact hle)
  obtain ⟨u, w, huw⟩ := exists_seed_and_coin_avg_ge μ_U μ_W
    (fun u w j => ((prot u).transcriptLaw (truncProb j L)
      {z | excessSqRisk (est u w z) j < 1 / (8 * (L : ℝ) ^ 2)}).toReal)
    (2 / 3) hint_W hint_U hacc
  exact staircase_sequential_approx_ldp_lower_bound_avg hL hd hk1 hkL (prot u) hε hδ hnδ (hDP u) (est u w) (hGood_m u w) huw

end MainLowerBounds

/-! ### SpecAudit Witnesses & Negative Controls -/

section SpecAuditWitnesses

/-- Helper: biased coin `3/4 δ_true + 1/4 δ_false` on `Bool` (used by concrete RR witnesses). -/
noncomputable def rrCoin : Measure Bool :=
  ENNReal.ofReal (3 / 4) • Measure.dirac true + ENNReal.ofReal (1 / 4) • Measure.dirac false

lemma isProbabilityMeasure_rrCoin : IsProbabilityMeasure rrCoin := by
  refine ⟨?_⟩
  simp only [rrCoin, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private lemma rrCoin_flip_le (b : Bool) : rrCoin {!b} ≤ ENNReal.ofReal 3 * rrCoin {b} := by
  have h34 : rrCoin {true} = ENNReal.ofReal (3 / 4) := by
    simp [rrCoin, add_apply, smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _)]
  have h14 : rrCoin {false} = ENNReal.ofReal (1 / 4) := by
    simp [rrCoin, add_apply, smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _)]
  cases b
  · rw [Bool.not_false, h34, h14, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  · rw [Bool.not_true, h14, h34, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)

/-- Concrete 1-round `log 3`-PureLDP randomized-response `BlackboardProtocol` (`n = 2, k = 1, d = 8`). -/
noncomputable def rrBlackboardProt :
    BlackboardProtocol 2 1 (StaircaseSample 8) Bool Bool where
  ρ := fun _ => rrCoin
  hρ_prob := fun _ => isProbabilityMeasure_rrCoin
  f := fun _ _ xy r _ => if r then xy.2 else !xy.2
  hf_meas := fun _ _ _ => Measurable.of_discrete

private lemma rrBlackboardProt_isPureLDP :
    rrBlackboardProt.IsPureLDP (Real.log 3) := by
  classical
  intro x y hadj E hE
  have hexp : ENNReal.ofReal (Real.exp (Real.log 3)) = ENNReal.ofReal 3 := by
    rw [Real.exp_log (by norm_num)]
  rw [hexp]
  unfold BlackboardProtocol.transcriptMeasure
  rw [Measure.map_apply (rrBlackboardProt.execFull_measurable x) hE,
      Measure.map_apply (rrBlackboardProt.execFull_measurable y) hE]
  -- Express `Measure.pi` on the finite discrete space `Fin 2 → Bool` as a finite sum over points.
  have hpi_sum : ∀ A : Set (Fin 2 → Bool),
      Measure.pi rrBlackboardProt.ρ A =
        ∑ r : Fin 2 → Bool, if r ∈ A then ∏ i : Fin 2, rrCoin {r i} else 0 := by
    intro A
    have hunion : A = ⋃ r ∈ (Finset.univ.filter fun r : Fin 2 → Bool => r ∈ A), ({r} : Set (Fin 2 → Bool)) := by
      ext r; simp
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ.filter fun r : Fin 2 → Bool => r ∈ A))
        (fun r : Fin 2 → Bool => ({r} : Set (Fin 2 → Bool))) := by
      intro a _ b _ hab
      exact Set.disjoint_singleton.mpr hab
    conv_lhs => rw [hunion]
    rw [measure_biUnion_finset hdisj (fun _ _ => measurableSet_singleton _),
        Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs
    · have hsing : ({r} : Set (Fin 2 → Bool)) = Set.univ.pi (fun i => ({r i} : Set Bool)) := by
        ext f; simp [funext_iff]
      have : ∀ i : Fin 2, IsProbabilityMeasure (rrBlackboardProt.ρ i) := rrBlackboardProt.hρ_prob
      rw [hsing, Measure.pi_pi]
      rfl
    · rfl
  rw [hpi_sum, hpi_sum]
  -- Define the involution σ flipping coordinate i iff (x i).2 ≠ (y i).2
  let flipCoord : Fin 2 → Bool → Bool := fun i b => if (x i).2 = (y i).2 then b else !b
  let σ : (Fin 2 → Bool) ≃ (Fin 2 → Bool) :=
    { toFun := fun r i => flipCoord i (r i)
      invFun := fun r i => flipCoord i (r i)
      left_inv := fun r => by
        funext i; dsimp [flipCoord]; split_ifs <;> simp
      right_inv := fun r => by
        funext i; dsimp [flipCoord]; split_ifs <;> simp }
  have hexec : ∀ r, rrBlackboardProt.execFull x (σ r) = rrBlackboardProt.execFull y r := by
    intro r
    ext t i
    fin_cases t
    simp only [BlackboardProtocol.execFull, BlackboardProtocol.execPrefix, Fin.snoc,
      cast_eq, rrBlackboardProt, σ, Equiv.coe_fn_mk, flipCoord]
    split_ifs with hxy <;> cases hx : (x i).2 <;> cases hy : (y i).2 <;> simp_all
  -- Under HammingAdj x y, at most one coordinate i ∈ Fin 2 differs between x and y.
  have hdiff_le : (Finset.univ.filter fun i : Fin 2 => (x i).2 ≠ (y i).2).card ≤ 1 := by
    have hsub : (Finset.univ.filter fun i : Fin 2 => (x i).2 ≠ (y i).2) ⊆
        (Finset.univ.filter fun i : Fin 2 => x i ≠ y i) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      intro h; exact hi (congrArg Prod.snd h)
    exact (Finset.card_le_card hsub).trans hadj
  have hprod_le : ∀ r : Fin 2 → Bool,
      ∏ i : Fin 2, rrCoin {σ r i} ≤ ENNReal.ofReal 3 * ∏ i : Fin 2, rrCoin {r i} := by
    intro r
    rw [Fin.prod_univ_two, Fin.prod_univ_two]
    by_cases h0 : (x 0).2 = (y 0).2
    · by_cases h1 : (x 1).2 = (y 1).2
      · simp only [σ, Equiv.coe_fn_mk, flipCoord, h0, h1, ↓reduceIte]
        have h13 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 3 := by
          rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
        calc rrCoin {r 0} * rrCoin {r 1}
            = 1 * (rrCoin {r 0} * rrCoin {r 1}) := (one_mul _).symm
          _ ≤ ENNReal.ofReal 3 * (rrCoin {r 0} * rrCoin {r 1}) := by gcongr
      · simp only [σ, Equiv.coe_fn_mk, flipCoord, h0, h1, ↓reduceIte]
        have hle := rrCoin_flip_le (r 1)
        calc rrCoin {r 0} * rrCoin {!r 1}
            ≤ rrCoin {r 0} * (ENNReal.ofReal 3 * rrCoin {r 1}) := by gcongr
          _ = ENNReal.ofReal 3 * (rrCoin {r 0} * rrCoin {r 1}) := by ring
    · have h1 : (x 1).2 = (y 1).2 := by
        by_contra h1ne
        have hboth : ({0, 1} : Finset (Fin 2)) ⊆ Finset.univ.filter (fun i : Fin 2 => (x i).2 ≠ (y i).2) := by
          intro i hi
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hi with rfl | rfl <;> assumption
        have hc := Finset.card_le_card hboth
        have h2 : ({0, 1} : Finset (Fin 2)).card = 2 := by decide
        omega
      simp only [σ, Equiv.coe_fn_mk, flipCoord, h0, h1, ↓reduceIte]
      have hle := rrCoin_flip_le (r 0)
      calc rrCoin {!r 0} * rrCoin {r 1}
          ≤ (ENNReal.ofReal 3 * rrCoin {r 0}) * rrCoin {r 1} := by gcongr
        _ = ENNReal.ofReal 3 * (rrCoin {r 0} * rrCoin {r 1}) := by ring
  rw [← Equiv.sum_comp σ, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  have hmem : σ r ∈ rrBlackboardProt.execFull x ⁻¹' E ↔ r ∈ rrBlackboardProt.execFull y ⁻¹' E := by
    simp only [Set.mem_preimage, hexec]
  simp only [hmem]
  split_ifs
  · exact hprod_le r
  · simp

/-- Concrete 2-round `log 3`-PureLDP (and `(log 3, 1/200)`-ApproxLDP) randomized-response
`SeqLDPProtocol` (`n = 2, k = 2, d = 8`), where user `0` speaks in round `0` and user `1` speaks
in round `1`. -/
noncomputable def rrSeqProt :
    SeqLDPProtocol 2 2 (StaircaseSample 8) Bool where
  bot := false
  batch := fun t _ => {t}
  hbatch_meas := fun t i => by
    by_cases h : i = t
    · simp [h]
    · simp [h]
  hdisj := fun _ t₁ t₂ hne => Finset.disjoint_singleton.mpr hne
  Q := fun _ _ _ xy =>
    ENNReal.ofReal (3 / 4) • Measure.dirac xy.2 + ENNReal.ofReal (1 / 4) • Measure.dirac (!xy.2)
  hQ_meas := fun _ _ _ => measurable_const
  hQ_prob := fun _ _ _ xy => by
    refine ⟨?_⟩
    simp only [add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num

private lemma rrSeqProt_isPureLDP : rrSeqProt.IsPureLDP (Real.log 3) := by
  intro t i h xy₁ xy₂ _ E hE
  have hexp : ENNReal.ofReal (Real.exp (Real.log 3)) = ENNReal.ofReal 3 := by
    rw [Real.exp_log (by norm_num)]
  rw [hexp]
  simp only [rrSeqProt, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hE]
  by_cases hsame : xy₁.2 = xy₂.2
  · rw [hsame]
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 3 := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
    calc
      ENNReal.ofReal (3 / 4) * E.indicator 1 xy₂.2 +
        ENNReal.ofReal (1 / 4) * E.indicator 1 (!xy₂.2)
          = 1 * (ENNReal.ofReal (3 / 4) * E.indicator 1 xy₂.2 +
              ENNReal.ofReal (1 / 4) * E.indicator 1 (!xy₂.2)) := (one_mul _).symm
      _ ≤ ENNReal.ofReal 3 * (ENNReal.ofReal (3 / 4) * E.indicator 1 xy₂.2 +
            ENNReal.ofReal (1 / 4) * E.indicator 1 (!xy₂.2)) := by gcongr
  · have hflip : xy₁.2 = !xy₂.2 := by
      cases h1 : xy₁.2 <;> cases h2 : xy₂.2 <;> simp_all
    rw [hflip, Bool.not_not, mul_add, ← mul_assoc, ← mul_assoc,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
    have hle1 : ENNReal.ofReal (3 / 4) ≤ ENNReal.ofReal (3 * (1 / 4)) :=
      ENNReal.ofReal_le_ofReal (by norm_num)
    have hle2 : ENNReal.ofReal (1 / 4) ≤ ENNReal.ofReal (3 * (3 / 4)) :=
      ENNReal.ofReal_le_ofReal (by norm_num)
    rw [add_comm (ENNReal.ofReal (3 / 4) * _)]
    gcongr

/-- **Concrete Non-Vacuity Witness 1 (Blackboard Pure-LDP Contraction + Theorem 1.5(3) Lower Bound)**:
Instantiates `unified_blackboard_pure_ldp_contraction` and `staircase_blackboard_pure_ldp_lower_bound`
on the concrete non-trivial 1-round `log 3`-PureLDP randomized-response blackboard protocol
`rrBlackboardProt` (`n = 2, k = 1, d = 8, L = 2`), proving both the explicit KL contraction bound
and that NO estimator can achieve `≥ 2/3` accuracy at `n = 2` (since the certified lower bound is `56 > 2`). -/
theorem witness_blackboard_pure_ldp_concrete :
    let L : ℕ := 2
    rrBlackboardProt.IsPureLDP (Real.log 3) ∧
      (∀ (est : (Fin 1 → Fin 2 → Bool) → (Fin 8 → Bool) → ℝ),
        ¬ ∀ j : Fin L ↪ Fin 8,
          (2 / 3 : ℝ) ≤ (rrBlackboardProt.transcriptLaw (truncProb j L)
            {z | excessSqRisk (est z) j < 1 / (8 * (L : ℝ) ^ 2)}).toReal) := by
  intro L
  have hdp := rrBlackboardProt_isPureLDP
  have _hcontr := unified_blackboard_pure_ldp_contraction (n := 2) (k := 1) (d := 8) (L := L)
    le_rfl (by omega) le_rfl (by omega) rrBlackboardProt (Real.log_nonneg (by norm_num)) hdp
  refine ⟨hdp, fun est hacc => ?_⟩
  have hlb := staircase_blackboard_pure_ldp_lower_bound (n := 2) (k := 1) (d := 8) (L := L)
    le_rfl (by omega) le_rfl (by omega) rrBlackboardProt
    (Real.log_pos (by norm_num)) hdp est (fun _ => MeasurableSet.of_discrete) hacc
  have hexp : Real.exp (Real.log 3) = 3 := Real.exp_log (by norm_num)
  have hexp_neg : Real.exp (-Real.log 3) = 1 / 3 := by
    rw [Real.exp_neg, hexp, one_div]
  have hch : Nat.choose (8 - progTrunc L 1 (1 - 1)) (ceilDiv L 1) = 28 := by decide
  rw [hexp, hexp_neg, hch] at hlb
  norm_num [L] at hlb

/-- **Concrete Non-Vacuity Witness 2 (2-Round Sequential Pure-LDP & Approximate-LDP Lower Bounds,
Theorems 1.5(2) & A.2)**:
Instantiates `unified_sequential_pure_ldp_contraction`, `staircase_sequential_pure_ldp_lower_bound`,
and `staircase_sequential_approx_ldp_lower_bound` on the concrete 2-round disjoint-batch
randomized-response protocol `rrSeqProt` (`n = 2, k = 2, d = 8, L = 2, ε = log 3, δ = 1/200`),
proving both pure-LDP and approximate-LDP privacy (with `n * δ = 1/100 ≤ 1/100`) and deriving
impossibility of `≥ 2/3` accuracy at `n = 2` via BOTH Theorem 1.5(2) (`32 > 2`) and Theorem A.2
(`768 / 25 > 2`). -/
theorem witness_sequential_pure_and_approx_ldp_concrete :
    rrSeqProt.IsPureLDP (Real.log 3) ∧
      rrSeqProt.IsApproxLDP (Real.log 3) (1 / 200) ∧
      (∀ (est : (Fin 2 → Fin 2 → Bool) → (Fin 8 → Bool) → ℝ),
        ¬ ∀ j : Fin 2 ↪ Fin 8,
          (2 / 3 : ℝ) ≤ (rrSeqProt.transcriptLaw (truncProb j 2)
            {z | excessSqRisk (est z) j < 1 / (8 * (2 : ℝ) ^ 2)}).toReal) := by
  have hpure := rrSeqProt_isPureLDP
  have happrox : rrSeqProt.IsApproxLDP (Real.log 3) (1 / 200) :=
    fun t i h => (hpure t i h).approxDP
  have _hcontr := unified_sequential_pure_ldp_contraction (n := 2) (k := 2) (d := 8) (L := 2)
    le_rfl (by omega) (by omega) le_rfl rrSeqProt (Real.log_nonneg (by norm_num)) hpure
  refine ⟨hpure, happrox, fun est hacc => ?_⟩
  -- Exercise BOTH `staircase_sequential_pure_ldp_lower_bound` and `staircase_sequential_approx_ldp_lower_bound`
  have _hlb_pure := staircase_sequential_pure_ldp_lower_bound (n := 2) (k := 2) (d := 8) (L := 2)
    le_rfl (by omega) (by omega) le_rfl rrSeqProt
    (Real.log_pos (by norm_num)) hpure est (fun _ => MeasurableSet.of_discrete) hacc
  have hlb_approx := staircase_sequential_approx_ldp_lower_bound (n := 2) (k := 2) (d := 8) (L := 2)
    le_rfl (by omega) (by omega) le_rfl rrSeqProt
    (Real.log_pos (by norm_num)) (by norm_num) (by norm_num) happrox est
    (fun _ => MeasurableSet.of_discrete) hacc
  have hsinh : (Real.sinh (Real.log 3 / 2)) ^ 2 = 1 / 3 := by
    have h4 := four_mul_sinh_half_sq_eq (Real.log 3)
    rw [Real.exp_neg, Real.exp_log (by norm_num)] at h4
    linarith
  have hch : Nat.choose (8 - progTrunc 2 2 (2 - 1)) (ceilDiv 2 2) = 8 := by decide
  rw [hsinh, hch] at hlb_approx
  norm_num at hlb_approx

/-- **Concrete Non-Vacuity Witness 3 (Bhatia–Davis, Conditional Bregman–KL, and One-Sided Clipping)**:
Concretely instantiates `bhatia_davis_fin_exp`, `conditional_bregman_kl_identity`, and
`one_sided_clip_approx_ldp` on non-constant functions over `Bool` at `ε = log 3`, `δ = 1/200`. -/
theorem witness_bhatia_davis_bregman_and_clip_concrete :
    let P₀ : Bool → ℝ := fun _ => 1 / 2
    let r_bd : Bool → ℝ := fun b => if b then 3 else 1 / 3
    let Q : Bool → Measure Bool := fun x =>
      ENNReal.ofReal (3 / 4) • Measure.dirac x + ENNReal.ofReal (1 / 4) • Measure.dirac (!x)
    ((∑ x : Bool, P₀ x * (r_bd x - ∑ y : Bool, P₀ y * r_bd y) ^ 2) / (∑ y : Bool, P₀ y * r_bd y) ≤
        4 * (Real.sinh (Real.log 3 / 2)) ^ 2) ∧
      (∃ r_clip : Bool → Bool → ℝ,
        (∀ x z, Real.exp (-Real.log 3) ≤ r_clip x z ∧ r_clip x z ≤ Real.exp (Real.log 3)) ∧
        PureDP (fun x => (channelMix P₀ Q).withDensity (fun z => ENNReal.ofReal (r_clip x z)))
          (fun _ _ => True) (2 * Real.log 3) ∧
        (∀ x, tvProb (Q x) ((channelMix P₀ Q).withDensity (fun z => ENNReal.ofReal (r_clip x z))) ≤ 1 / 200)) := by
  intro P₀ r_bd Q
  have hP₀_pos : ∀ x : Bool, 0 < P₀ x := fun _ => by norm_num [P₀]
  have hP₀_sum : ∑ x : Bool, P₀ x = 1 := by simp [P₀]
  have hexp : Real.exp (Real.log 3) = 3 := Real.exp_log (by norm_num)
  have hexp_neg : Real.exp (-Real.log 3) = 1 / 3 := by rw [Real.exp_neg, hexp, one_div]
  have hbd := bhatia_davis_fin_exp P₀ (fun x => (hP₀_pos x).le) hP₀_sum
    (ε := Real.log 3) (Real.log_nonneg (by norm_num)) (r := r_bd)
    (fun b => by cases b <;> simp [r_bd, hexp, hexp_neg] <;> norm_num)
  have : ∀ x : Bool, IsProbabilityMeasure (Q x) := fun x => by
    refine ⟨?_⟩
    simp only [Q, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hQ_dp : ApproxDP Q (fun _ _ => True) (Real.log 3) (1 / 200) := by
    have hQ_pure : PureDP Q (fun _ _ => True) (Real.log 3) := by
      intro x y _ E hE
      rw [show ENNReal.ofReal (Real.exp (Real.log 3)) = ENNReal.ofReal 3 by rw [hexp]]
      simp only [Q, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hE]
      by_cases hxy : x = y
      · subst hxy
        have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 3 := by
          rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
        calc ENNReal.ofReal (3 / 4) * E.indicator 1 x + ENNReal.ofReal (1 / 4) * E.indicator 1 (!x)
            = 1 * (ENNReal.ofReal (3 / 4) * E.indicator 1 x + ENNReal.ofReal (1 / 4) * E.indicator 1 (!x)) :=
              (one_mul _).symm
          _ ≤ ENNReal.ofReal 3 * (ENNReal.ofReal (3 / 4) * E.indicator 1 x +
                ENNReal.ofReal (1 / 4) * E.indicator 1 (!x)) := by gcongr
      · have hflip : x = !y := by cases x <;> cases y <;> simp_all
        rw [hflip, Bool.not_not, mul_add, ← mul_assoc, ← mul_assoc,
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
        have hle1 : ENNReal.ofReal (3 / 4) ≤ ENNReal.ofReal (3 * (1 / 4)) :=
          ENNReal.ofReal_le_ofReal (by norm_num)
        have hle2 : ENNReal.ofReal (1 / 4) ≤ ENNReal.ofReal (3 * (3 / 4)) :=
          ENNReal.ofReal_le_ofReal (by norm_num)
        rw [add_comm (ENNReal.ofReal (3 / 4) * _)]
        gcongr
    exact hQ_pure.approxDP
  obtain ⟨r_clip, _, hbd_clip, _, hpure_clip, htv_clip⟩ :=
    one_sided_clip_approx_ldp P₀ hP₀_pos hP₀_sum Q (Real.log_pos (by norm_num)) (by norm_num) hQ_dp
  exact ⟨hbd, r_clip, hbd_clip, hpure_clip, htv_clip⟩

/-- **Anti-Gaming Negative Control 1 (Zero Measure Fails Probability-Guarded DP Predicates)**:
The zero measure `fun _ => 0` trivially satisfies raw `PureDP` and `ApproxDP` for every `ε, δ`,
yet is rejected by `DPTheory.ProbPureDP` and `DPTheory.ProbApproxDP` (and cannot form a valid
`SeqLDPProtocol` channel since `hQ_prob` enforces `IsProbabilityMeasure`). -/
theorem neg_ctrl_zero_measure_not_probLDP (ε δ : ℝ) :
    let Q0 : Bool → Measure Bool := fun _ => 0
    PureDP Q0 (fun _ _ => True) ε ∧
      ApproxDP Q0 (fun _ _ => True) ε δ ∧
      ¬ DPTheory.ProbPureDP Q0 (fun _ _ => True) ε ∧
      ¬ DPTheory.ProbApproxDP Q0 (fun _ _ => True) ε δ ∧
      ¬ IsProbabilityMeasure (Q0 false) := by
  intro Q0
  have hnot_prob : ¬ IsProbabilityMeasure (Q0 false) := by
    intro h
    have := h.measure_univ
    simp [Q0] at this
  refine ⟨fun _ _ _ _ _ => by simp [Q0], fun _ _ _ _ _ => by simp [Q0], ?_, ?_, hnot_prob⟩
  · intro h; exact hnot_prob (h.1 false)
  · intro h; exact hnot_prob (h.1 false)

/-- **Anti-Gaming Negative Control 2 (Unnoised Deterministic `SeqLDPProtocol` Fails Pure & Approx LDP)**:
The unnoised sequential protocol outputting `Measure.dirac xy.2` directly is a valid `SeqLDPProtocol`,
yet fails `IsPureLDP ε` for every `ε : ℝ` and fails `IsApproxLDP ε δ` for every `ε : ℝ` and `δ < 1`. -/
theorem neg_ctrl_deterministic_seq_not_ldp :
    let detSeq : SeqLDPProtocol 1 1 (StaircaseSample 8) Bool :=
      { bot := false
        batch := fun _ _ => {0}
        hbatch_meas := fun _ i => by simp [Subsingleton.elim i 0]
        hdisj := fun _ t₁ t₂ hne => absurd (Subsingleton.elim t₁ t₂) hne
        Q := fun _ _ _ xy => Measure.dirac xy.2
        hQ_meas := fun _ _ _ => measurable_const
        hQ_prob := fun _ _ _ _ => inferInstance }
    (∀ ε : ℝ, ¬ detSeq.IsPureLDP ε) ∧
      (∀ ε δ : ℝ, δ < 1 → ¬ detSeq.IsApproxLDP ε δ) := by
  intro detSeq
  let xy₁ : StaircaseSample 8 := (fun _ => false, true)
  let xy₂ : StaircaseSample 8 := (fun _ => false, false)
  let E : Set Bool := {true}
  have hE : MeasurableSet E := measurableSet_singleton true
  have h1 : detSeq.Q 0 0 Fin.elim0 xy₁ E = 1 := by simp [detSeq, xy₁, E]
  have h2 : detSeq.Q 0 0 Fin.elim0 xy₂ E = 0 := by
    have hnot : (false : Bool) ∉ E := by simp [E]
    change Measure.dirac false E = 0
    rw [Measure.dirac_apply' _ hE, Set.indicator_of_notMem hnot]
  constructor
  · intro ε hdp
    have hineq := hdp 0 0 Fin.elim0 xy₁ xy₂ trivial E hE
    rw [h1, h2, mul_zero] at hineq
    simp at hineq
  · intro ε δ hδ1 hdp
    have hineq := hdp 0 0 Fin.elim0 xy₁ xy₂ trivial E hE
    rw [h1, h2, mul_zero, zero_add] at hineq
    have hlt : ENNReal.ofReal δ < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hδ1
    exact not_le_of_gt hlt hineq

/-- **Anti-Gaming Negative Control 3 (Unnoised Deterministic `BlackboardProtocol` Fails Pure LDP)**:
The unnoised deterministic blackboard protocol emitting `(x i).2` directly is a valid
`BlackboardProtocol`, yet fails `IsPureLDP ε` for every `ε : ℝ`. -/
theorem neg_ctrl_deterministic_blackboard_not_pureLDP :
    let detBB : BlackboardProtocol 1 1 (StaircaseSample 8) Unit Bool :=
      { ρ := fun _ => Measure.dirac ()
        hρ_prob := fun _ => inferInstance
        f := fun _ _ xy _ _ => xy.2
        hf_meas := fun _ _ _ => measurable_const }
    ∀ ε : ℝ, ¬ detBB.IsPureLDP ε := by
  intro detBB ε hdp
  let x₁ : Fin 1 → StaircaseSample 8 := fun _ => (fun _ => false, true)
  let x₂ : Fin 1 → StaircaseSample 8 := fun _ => (fun _ => false, false)
  have hadj : HammingAdj x₁ x₂ :=
    (hammingDist_le_card_fintype (x := x₁) (y := x₂)).trans (by simp)
  let E : Set (Fin 1 → Fin 1 → Bool) := { z | z 0 0 = true }
  have hE : MeasurableSet E := MeasurableSet.of_discrete
  have h1 : detBB.transcriptMeasure x₁ E = 1 := by
    unfold BlackboardProtocol.transcriptMeasure
    rw [Measure.map_apply (detBB.execFull_measurable x₁) hE]
    have huniv : detBB.execFull x₁ ⁻¹' E = Set.univ := by
      ext r
      simp only [Set.mem_preimage, Set.mem_univ, iff_true, E, Set.mem_ofPred_eq,
        BlackboardProtocol.execFull, BlackboardProtocol.execPrefix, detBB, x₁]
      change Fin.snoc (α := fun _ => Fin 1 → Bool) Fin.elim0 (fun _ => true) (Fin.last 0) 0 = true
      rw [Fin.snoc_last]
    rw [huniv]
    have : ∀ i : Fin 1, IsProbabilityMeasure (detBB.ρ i) := detBB.hρ_prob
    exact measure_univ
  have h2 : detBB.transcriptMeasure x₂ E = 0 := by
    unfold BlackboardProtocol.transcriptMeasure
    rw [Measure.map_apply (detBB.execFull_measurable x₂) hE]
    have hemp : detBB.execFull x₂ ⁻¹' E = ∅ := by
      ext r
      simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false, E, Set.mem_ofPred_eq,
        BlackboardProtocol.execFull, BlackboardProtocol.execPrefix, detBB, x₂]
      change ¬ (Fin.snoc (α := fun _ => Fin 1 → Bool) Fin.elim0 (fun _ => false) (Fin.last 0) 0 = true)
      rw [Fin.snoc_last]
      decide
    rw [hemp, measure_empty]
  have hineq := hdp x₁ x₂ hadj E hE
  rw [h1, h2, mul_zero] at hineq
  simp at hineq

end SpecAuditWitnesses

end DPTheory.Paper14

end

/-! ### Section 8: Selected `#print axioms` and Exhaustive Local Automated Allowlist Gate -/

-- Section 1: Bhatia–Davis Ratio-Variance Inequality & Sharp sinh²(ε/2) Constant
#print axioms DPTheory.Paper14.four_mul_sinh_half_sq_eq
#print axioms DPTheory.Paper14.exp_neg_mul_exp_sub_one_sq_eq
#print axioms DPTheory.Paper14.chiSqDiv_le_four_sinh_sq_of_pureDP_symm
#print axioms DPTheory.Paper14.bhatia_davis_ratio_variance
#print axioms DPTheory.Paper14.bhatia_davis_ratio_variance_exp
#print axioms DPTheory.Paper14.bhatia_davis_fin
#print axioms DPTheory.Paper14.bhatia_davis_fin_exp

-- Section 2: Scalar & Conditional Bregman–KL Elimination (Lemma 3.3 / lem:bregman)
#print axioms DPTheory.Paper14.bregmanDiv_eq_mul_klFun
#print axioms DPTheory.Paper14.bregmanDiv_nonneg
#print axioms DPTheory.Paper14.klFun_le_sq_div_two_min
#print axioms DPTheory.Paper14.bregmanDiv_le_sq_div_two_min
#print axioms DPTheory.Paper14.conditional_bregman_kl_identity
#print axioms DPTheory.Paper14.conditional_bregman_kl_elimination
#print axioms DPTheory.Paper14.conditional_bregman_kl_elimination_ennreal

-- Section 3: Sparse L-Step Staircase Regression, Fourier Contraction & Packing (Def. 1.4, Lemmas 3.1 & 3.4)
#print axioms DPTheory.Paper14.unifExp_yWalsh_mul
#print axioms DPTheory.Paper14.bessel_yWalsh
#print axioms DPTheory.Paper14.truncDensityRatio_bounds
#print axioms DPTheory.Paper14.sum_truncProb
#print axioms DPTheory.Paper14.truncDensityRatio_prefix_congr
#print axioms DPTheory.Paper14.truncDensityRatio_sub_eq
#print axioms DPTheory.Paper14.staircase_packing_last_coord
#print axioms DPTheory.Paper14.avg_extSet_suffixSet
#print axioms DPTheory.Paper14.inv_choose_sum_le_three_halves
#print axioms DPTheory.Paper14.weighted_parseval_fourier_contraction_round
#print axioms DPTheory.Paper14.weighted_parseval_fourier_contraction

-- Section 4: One-Sided Clipping (Lemma A.1) & Single-User Pure/Approx Contraction
#print axioms DPTheory.Paper14.one_sided_clip_approx_ldp
#print axioms DPTheory.Paper14.one_sided_clip_approx_ldp_kernel
#print axioms DPTheory.Paper14.single_user_pure_ldp_contraction
#print axioms DPTheory.Paper14.single_user_approx_ldp_sinh_contraction

-- Section 5: adaptivePi KL Chain Rule & TV Telescoping (General Standard Borel / Countably Generated)
#print axioms DPTheory.Paper14.measurable_klDiv_kernel
#print axioms DPTheory.Paper14.klDiv_compProd_right_eq_lintegral
#print axioms DPTheory.Paper14.klDiv_adaptivePi_eq_sum_lintegral
#print axioms DPTheory.Paper14.tvProb_compProd_le_bound
#print axioms DPTheory.Paper14.tvProb_adaptivePi_le_bound

-- Section 6: Full-Transcript Blackboard Pure-LDP & Sequential Approx-LDP Models (Standard Borel, Def. 1.1 & 1.2)
#print axioms DPTheory.Paper14.BlackboardProtocol.execPrefix_eq_iff
#print axioms DPTheory.Paper14.BlackboardProtocol.cStep_bounds
#print axioms DPTheory.Paper14.BlackboardProtocol.cStep_mean_one
#print axioms DPTheory.Paper14.BlackboardProtocol.transcriptLaw_eq_adaptivePi
#print axioms DPTheory.Paper14.SeqLDPProtocol.sum_batch_card_le
#print axioms DPTheory.Paper14.SeqLDPProtocol.transcriptLaw_eq_channelMix_data
#print axioms DPTheory.Paper14.SeqLDPProtocol.expected_sum_batch_card_le
#print axioms DPTheory.Paper14.SeqLDPProtocol.exists_clipped_simulation

-- Section 7: General Contraction (Prop. 4.1) & Main k-Round Lower Bounds (Thm. 1.5(2)-(3) & Thm. A.2)
#print axioms DPTheory.Paper14.packing_avg_prob_le_sixth
#print axioms DPTheory.Paper14.avg_klDiv_ge_of_avg_prob_gap
#print axioms DPTheory.Paper14.exists_seed_avg_ge_of_integral_ge
#print axioms DPTheory.Paper14.exists_seed_and_coin_avg_ge
#print axioms DPTheory.Paper14.proposition_4_1_blackboard
#print axioms DPTheory.Paper14.unified_blackboard_pure_ldp_contraction
#print axioms DPTheory.Paper14.staircase_blackboard_pure_ldp_lower_bound_avg
#print axioms DPTheory.Paper14.staircase_blackboard_pure_ldp_lower_bound
#print axioms DPTheory.Paper14.staircase_blackboard_pure_ldp_lower_bound_public_coins
#print axioms DPTheory.Paper14.staircase_blackboard_pure_ldp_lower_bound_public_and_est_coins
#print axioms DPTheory.Paper14.proposition_4_1_sequential
#print axioms DPTheory.Paper14.unified_sequential_pure_ldp_contraction
#print axioms DPTheory.Paper14.staircase_sequential_pure_ldp_lower_bound_avg
#print axioms DPTheory.Paper14.staircase_sequential_pure_ldp_lower_bound
#print axioms DPTheory.Paper14.staircase_sequential_pure_ldp_lower_bound_public_coins
#print axioms DPTheory.Paper14.staircase_sequential_pure_ldp_lower_bound_public_and_est_coins
#print axioms DPTheory.Paper14.staircase_sequential_approx_ldp_lower_bound_avg
#print axioms DPTheory.Paper14.staircase_sequential_approx_ldp_lower_bound
#print axioms DPTheory.Paper14.staircase_sequential_approx_ldp_lower_bound_public_coins
#print axioms DPTheory.Paper14.staircase_sequential_approx_ldp_lower_bound_public_and_est_coins
#print axioms DPTheory.Paper14.witness_blackboard_pure_ldp_concrete
#print axioms DPTheory.Paper14.witness_sequential_pure_and_approx_ldp_concrete
#print axioms DPTheory.Paper14.witness_bhatia_davis_bregman_and_clip_concrete
#print axioms DPTheory.Paper14.neg_ctrl_zero_measure_not_probLDP
#print axioms DPTheory.Paper14.neg_ctrl_deterministic_seq_not_ldp
#print axioms DPTheory.Paper14.neg_ctrl_deterministic_blackboard_not_pureLDP

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  let mut compilerPartialCompanions : Array Name := #[]
  for (c, ci) in env.constants.map₂.toList do
    if ci.isUnsafe then
      throwError "Audit gate failed: unsafe declaration {c}"
    if let .axiomInfo _ := ci then
      throwError "Audit gate failed: custom axiom declaration {c}"
    if ci.isPartial then
      if c.getString! == "_unsafe_rec" then
        compilerPartialCompanions := compilerPartialCompanions.push c
      else
        throwError "Audit gate failed: authored partial declaration {c}"
    let axioms ← liftCoreM <| Lean.collectAxioms c
    for ax in axioms do
      if !allowed.contains ax then
        throwError "Audit gate failed: {c} depends on disallowed axiom {ax}"
    checked := checked + 1
  if checked == 0 then
    throwError "Audit gate failed: no declarations checked"
  logInfo m!"Paper14_LDPHierarchy automated axiom gate PASSED: {checked} local declarations checked; 0 unsafe, 0 custom axioms, 0 authored partial decls ({compilerPartialCompanions.size} compiler-generated _unsafe_rec companions: {compilerPartialCompanions}), all axioms ⊆ \{propext, Classical.choice, Quot.sound}."
