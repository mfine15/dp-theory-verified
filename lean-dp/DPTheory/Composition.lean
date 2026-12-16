/-
Copyright (c) 2026 DPTheory Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DPTheory.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.MeasurableLIntegral
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Post-Processing, Monotonicity, Group Privacy, and Composition (`DPTheory.Composition`)

This module proves the core structural theorems of Differential Privacy:

* **Monotonicity** in privacy parameters (`PureDP.mono`, `ApproxDP.mono`, `RDP.mono`, `ZCDP.mono`,
  `FDP.mono`).
* **Post-processing** under deterministic measurable maps (`Measure.map`), randomized Markov
  kernels (`Measure.bind`), and discrete `PMF.bind` / `PMF.map`, for both `PureDP` and `ApproxDP`,
  plus deterministic and Markov-kernel `FDP` post-processing (`FDP.postprocess_map`,
  `FDP.postprocess_bind`).
* **Group privacy** along arbitrary `k`-step `AdjChain` paths and specifically for Hamming distance
  `HammingDist x y ≤ k` on `Fin n → X`, giving the upper bound `k * ε` for `PureDP` and
  `(k * ε, (∑ j ∈ range k, exp (j * ε)) * δ)` for `ApproxDP`, together with the closed-form
  geometric sum identity `(exp (k * ε) - 1) / (exp ε - 1)`.
* **Sequential composition** for independent products (`Measure.prod`, `Fin k`-indexed
  `Measure.pi`), adaptive 2-step composition (`Measure.compProd` / `Measure.bind` / `PMF` joint &
  marginal), and adaptive `k`-round interactive composition (`adaptivePi`), yielding additive
  `∑ ε_j` for `PureDP` and `(∑ ε_j, ∑ δ_j)` for `ApproxDP` (via the truncation trick
  `a ≤ min a c + d` in `ℝ≥0∞`).
* **Parallel composition** on disjoint dataset blocks/partitions for both 2-block `Measure.prod`
  and general `Fin m`-indexed `Measure.pi`, for both `PureDP` and `ApproxDP`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace DPTheory

/-! ### Monotonicity in Privacy Parameters -/

section Monotonicity

variable {α β : Type*} [MeasurableSpace β]
variable {M : α → Measure β} {Adj : α → α → Prop}

theorem PureDP.mono {ε₁ ε₂ : ℝ} (h : PureDP M Adj ε₁) (hε : ε₁ ≤ ε₂) :
    PureDP M Adj ε₂ := by
  intro x y hxy s hs
  refine (h x y hxy s hs).trans ?_
  gcongr

theorem ApproxDP.mono {ε₁ ε₂ δ₁ δ₂ : ℝ} (h : ApproxDP M Adj ε₁ δ₁)
    (hε : ε₁ ≤ ε₂) (hδ : δ₁ ≤ δ₂) :
    ApproxDP M Adj ε₂ δ₂ := by
  intro x y hxy s hs
  refine (h x y hxy s hs).trans ?_
  gcongr

theorem RDP.mono {r ε₁ ε₂ : ℝ} (h : RDP M Adj r ε₁) (hε : ε₁ ≤ ε₂) :
    RDP M Adj r ε₂ :=
  ⟨h.1, fun x y hxy => (h.2 x y hxy).trans (ENNReal.ofReal_le_ofReal hε)⟩

theorem ZCDP.mono {ρ₁ ρ₂ : ℝ} (h : ZCDP M Adj ρ₁) (hρ : ρ₁ ≤ ρ₂) :
    ZCDP M Adj ρ₂ := by
  intro x y hxy r hr
  refine (h x y hxy r hr).trans (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_left hρ (by linarith)

theorem FDP.mono {f₁ f₂ : ℝ → ℝ} (h : FDP M Adj f₁)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, f₂ t ≤ f₁ t) :
    FDP M Adj f₂ := by
  intro x y hxy t ht
  exact (hf t ht).trans (h x y hxy t ht)

end Monotonicity

/-! ### Post-Processing Immunity -/

section PostProcessing

variable {α β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
variable {M : α → Measure β} {Adj : α → α → Prop}

/-- Deterministic post-processing for `PureDP` under a measurable function `f`. -/
theorem PureDP.postprocess_map {ε : ℝ} (hM : PureDP M Adj ε)
    {f : β → γ} (hf : Measurable f) :
    PureDP (fun x => (M x).map f) Adj ε := by
  intro x y hxy s hs
  rw [Measure.map_apply hf hs, Measure.map_apply hf hs]
  exact hM x y hxy (f ⁻¹' s) (hf hs)

/-- Deterministic post-processing for `ApproxDP` under a measurable function `f`. -/
theorem ApproxDP.postprocess_map {ε δ : ℝ} (hM : ApproxDP M Adj ε δ)
    {f : β → γ} (hf : Measurable f) :
    ApproxDP (fun x => (M x).map f) Adj ε δ := by
  intro x y hxy s hs
  rw [Measure.map_apply hf hs, Measure.map_apply hf hs]
  exact hM x y hxy (f ⁻¹' s) (hf hs)

/-- Deterministic post-processing for `FDP` under a measurable function `f`. -/
theorem FDP.postprocess_map [∀ x, IsProbabilityMeasure (M x)] {fn : ℝ → ℝ}
    (hM : FDP M Adj fn) {f : β → γ} (hf : Measurable f) :
    FDP (fun x => (M x).map f) Adj fn := by
  intro x y hxy t ht
  exact (hM x y hxy t ht).trans (tradeoffFn_le_map (M y) (M x) hf ht.1)

/-- Randomized Markov-kernel post-processing for `FDP`. -/
theorem FDP.postprocess_bind [∀ x, IsProbabilityMeasure (M x)] {fn : ℝ → ℝ}
    (hM : FDP M Adj fn) {K : β → Measure γ} (hK : Measurable K)
    [∀ b, IsProbabilityMeasure (K b)] :
    FDP (fun x => (M x).bind K) Adj fn := by
  intro x y hxy t ht
  exact (hM x y hxy t ht).trans (tradeoffFn_le_bind (M y) (M x) hK ht.1)

/-- Randomized post-processing for `PureDP` under any measurable kernel `K : β → Measure γ`
(via the Giry monad `Measure.bind`). -/
theorem PureDP.postprocess_bind {ε : ℝ} (hM : PureDP M Adj ε)
    {K : β → Measure γ} (hK : Measurable K) :
    PureDP (fun x => (M x).bind K) Adj ε := by
  intro x y hxy s hs
  rw [Measure.bind_apply hs hK.aemeasurable, Measure.bind_apply hs hK.aemeasurable]
  exact lintegral_le_of_measure_le_mul ENNReal.ofReal_ne_top (hM x y hxy)
    ((Measure.measurable_coe hs).comp hK)

/-- Randomized post-processing for `ApproxDP` under any measurable Markov kernel
`K : β → Measure γ` (each `K b` is a probability measure). -/
theorem ApproxDP.postprocess_bind {ε δ : ℝ} (hM : ApproxDP M Adj ε δ)
    {K : β → Measure γ} (hK : Measurable K) [∀ b, IsProbabilityMeasure (K b)] :
    ApproxDP (fun x => (M x).bind K) Adj ε δ := by
  intro x y hxy s hs
  rw [Measure.bind_apply hs hK.aemeasurable, Measure.bind_apply hs hK.aemeasurable]
  refine lintegral_le_of_measure_le_mul_add ENNReal.ofReal_ne_top (hM x y hxy)
    ((Measure.measurable_coe hs).comp hK) (fun b => ?_)
  exact (measure_mono (subset_univ s)).trans_eq measure_univ

/-- Bridge between discrete `PMF.bind` and measure-theoretic `Measure.bind` on discrete spaces. -/
lemma pmf_bind_toMeasure [DiscreteMeasurableSpace β] [DiscreteMeasurableSpace γ]
    (p : PMF β) (K : β → PMF γ) :
    (p.bind K).toMeasure = p.toMeasure.bind (fun b => (K b).toMeasure) := by
  ext s hs
  rw [Measure.bind_apply hs (Measurable.of_discrete).aemeasurable,
      PMF.toMeasure_apply _ hs, lintegral_pmf_toMeasure]
  simp_rw [PMF.toMeasure_apply _ hs]
  calc
    ∑' c, s.indicator (⇑(p.bind K)) c
      = ∑' c, ∑' b, p b * s.indicator (fun c => K b c) c := by
          refine tsum_congr fun c => ?_
          by_cases hc : c ∈ s <;> simp [hc, PMF.bind_apply]
    _ = ∑' b, ∑' c, p b * s.indicator (fun c => K b c) c := tsum_comm
    _ = ∑' b, (∑' c, s.indicator (fun c => K b c) c) * p b := by
          refine tsum_congr fun b => ?_
          rw [ENNReal.tsum_mul_left, mul_comm]

/-- Bridge between discrete `PMF.map` and `Measure.map` on discrete spaces. -/
lemma pmf_map_toMeasure [DiscreteMeasurableSpace β] [DiscreteMeasurableSpace γ]
    (p : PMF β) (f : β → γ) :
    (p.map f).toMeasure = p.toMeasure.map f := by
  classical
  ext s hs
  rw [Measure.map_apply Measurable.of_discrete hs, PMF.toMeasure_apply _ hs,
      PMF.toMeasure_apply _ MeasurableSet.of_discrete]
  calc
    ∑' c, s.indicator (⇑(p.map f)) c
      = ∑' c, ∑' b, if c = f b then (f ⁻¹' s).indicator (⇑p) b else 0 := by
          refine tsum_congr fun c => ?_
          by_cases hc : c ∈ s
          · rw [Set.indicator_of_mem hc, PMF.map_apply]
            refine tsum_congr fun b => ?_
            by_cases hcb : c = f b
            · subst hcb; simp [hc]
            · simp [hcb]
          · rw [Set.indicator_of_notMem hc]
            symm
            refine tsum_eq_zero_iff.mpr fun b => ?_
            by_cases hcb : c = f b
            · subst hcb; simp [hc]
            · simp [hcb]
    _ = ∑' b, ∑' c, if c = f b then (f ⁻¹' s).indicator (⇑p) b else 0 := tsum_comm
    _ = ∑' b, (f ⁻¹' s).indicator (⇑p) b := by
          refine tsum_congr fun b => ?_
          rw [tsum_eq_single (f b)]
          · simp
          · intro c hc; simp [hc]

/-- Discrete `PMF.map` post-processing for `PureDP`. -/
theorem PureDP.postprocess_pmf_map [DiscreteMeasurableSpace β] [DiscreteMeasurableSpace γ]
    {P : α → PMF β} {ε : ℝ}
    (hP : PureDP (fun x => (P x).toMeasure) Adj ε) (f : β → γ) :
    PureDP (fun x => ((P x).map f).toMeasure) Adj ε := by
  simp_rw [pmf_map_toMeasure]
  exact hP.postprocess_map Measurable.of_discrete

/-- Discrete `PMF.map` post-processing for `ApproxDP`. -/
theorem ApproxDP.postprocess_pmf_map [DiscreteMeasurableSpace β] [DiscreteMeasurableSpace γ]
    {P : α → PMF β} {ε δ : ℝ}
    (hP : ApproxDP (fun x => (P x).toMeasure) Adj ε δ) (f : β → γ) :
    ApproxDP (fun x => ((P x).map f).toMeasure) Adj ε δ := by
  simp_rw [pmf_map_toMeasure]
  exact hP.postprocess_map Measurable.of_discrete

/-- Discrete `PMF.bind` post-processing for `PureDP`. -/
theorem PureDP.postprocess_pmf_bind [DiscreteMeasurableSpace β] [DiscreteMeasurableSpace γ]
    {P : α → PMF β} {ε : ℝ}
    (hP : PureDP (fun x => (P x).toMeasure) Adj ε) (K : β → PMF γ) :
    PureDP (fun x => ((P x).bind K).toMeasure) Adj ε := by
  simp_rw [pmf_bind_toMeasure]
  exact hP.postprocess_bind Measurable.of_discrete

/-- Discrete `PMF.bind` post-processing for `ApproxDP`. -/
theorem ApproxDP.postprocess_pmf_bind [DiscreteMeasurableSpace β] [DiscreteMeasurableSpace γ]
    {P : α → PMF β} {ε δ : ℝ}
    (hP : ApproxDP (fun x => (P x).toMeasure) Adj ε δ) (K : β → PMF γ) :
    ApproxDP (fun x => ((P x).bind K).toMeasure) Adj ε δ := by
  simp_rw [pmf_bind_toMeasure]
  exact hP.postprocess_bind Measurable.of_discrete

end PostProcessing

/-! ### Group Privacy -/

section GroupPrivacy

variable {α β : Type*} [MeasurableSpace β]
variable {M : α → Measure β} {Adj : α → α → Prop}

/-- Pure-DP group privacy: along any `k`-step `Adj`-chain, `ε`-DP degrades to `k * ε`-DP. -/
theorem PureDP.group_privacy {ε : ℝ} (hM : PureDP M Adj ε) (k : ℕ) :
    PureDP M (AdjChain Adj k) ((k : ℝ) * ε) := by
  intro x y hchain s hs
  induction hchain with
  | refl a =>
    simp
  | @step m a b c hab _ ih =>
    have h1 := hM a b hab s hs
    calc
      M a s ≤ ENNReal.ofReal (Real.exp ε) * M b s := h1
      _ ≤ ENNReal.ofReal (Real.exp ε) * (ENNReal.ofReal (Real.exp ((m : ℝ) * ε)) * M c s) := by
        gcongr
      _ = (ENNReal.ofReal (Real.exp ε) * ENNReal.ofReal (Real.exp ((m : ℝ) * ε))) * M c s :=
        (mul_assoc _ _ _).symm
      _ = ENNReal.ofReal (Real.exp (((m + 1 : ℕ) : ℝ) * ε)) * M c s := by
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg ε), ← Real.exp_add]
        have hexp : ε + (m : ℝ) * ε = ((m + 1 : ℕ) : ℝ) * ε := by push_cast; ring
        rw [hexp]

/-- Approximate-DP group privacy: along any `k`-step `Adj`-chain, `(ε, δ)`-DP (with `δ ≥ 0`)
degrades to `(k * ε, (∑ j ∈ Finset.range k, exp (j * ε)) * δ)`-DP. -/
theorem ApproxDP.group_privacy {ε δ : ℝ} (hM : ApproxDP M Adj ε δ) (hδ : 0 ≤ δ) (k : ℕ) :
    ApproxDP M (AdjChain Adj k) ((k : ℝ) * ε)
      ((∑ j ∈ Finset.range k, Real.exp ((j : ℝ) * ε)) * δ) := by
  intro x y hchain s hs
  induction hchain with
  | refl a =>
    simp
  | @step m a b c hab _ ih =>
    have h1 := hM a b hab s hs
    have hsum_nn : 0 ≤ (∑ j ∈ Finset.range m, Real.exp ((j : ℝ) * ε)) * δ :=
      mul_nonneg (Finset.sum_nonneg fun _ _ => Real.exp_nonneg _) hδ
    have hsum_step :
        Real.exp ε * ((∑ j ∈ Finset.range m, Real.exp ((j : ℝ) * ε)) * δ) + δ =
          (∑ j ∈ Finset.range (m + 1), Real.exp ((j : ℝ) * ε)) * δ := by
      have hgeom :
          Real.exp ε * (∑ j ∈ Finset.range m, Real.exp ((j : ℝ) * ε)) + 1 =
            ∑ j ∈ Finset.range (m + 1), Real.exp ((j : ℝ) * ε) := by
        rw [Finset.sum_range_succ', Finset.mul_sum]
        simp only [Nat.cast_zero, zero_mul, Real.exp_zero, Nat.cast_add, Nat.cast_one]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Real.exp_add]
        congr 1
        ring
      calc
        Real.exp ε * ((∑ j ∈ Finset.range m, Real.exp ((j : ℝ) * ε)) * δ) + δ
          = (Real.exp ε * (∑ j ∈ Finset.range m, Real.exp ((j : ℝ) * ε)) + 1) * δ := by ring
        _ = (∑ j ∈ Finset.range (m + 1), Real.exp ((j : ℝ) * ε)) * δ := by rw [hgeom]
    calc
      M a s ≤ ENNReal.ofReal (Real.exp ε) * M b s + ENNReal.ofReal δ := h1
      _ ≤ ENNReal.ofReal (Real.exp ε) *
            (ENNReal.ofReal (Real.exp ((m : ℝ) * ε)) * M c s +
              ENNReal.ofReal ((∑ j ∈ Finset.range m, Real.exp ((j : ℝ) * ε)) * δ)) +
            ENNReal.ofReal δ := by gcongr
      _ = ENNReal.ofReal (Real.exp ε) * (ENNReal.ofReal (Real.exp ((m : ℝ) * ε)) * M c s) +
            (ENNReal.ofReal (Real.exp ε) *
              ENNReal.ofReal ((∑ j ∈ Finset.range m, Real.exp ((j : ℝ) * ε)) * δ) +
              ENNReal.ofReal δ) := by rw [mul_add, add_assoc]
      _ = ENNReal.ofReal (Real.exp (((m + 1 : ℕ) : ℝ) * ε)) * M c s +
            ENNReal.ofReal ((∑ j ∈ Finset.range (m + 1), Real.exp ((j : ℝ) * ε)) * δ) := by
        congr 1
        · rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg ε), ← Real.exp_add]
          have hexp : ε + (m : ℝ) * ε = ((m + 1 : ℕ) : ℝ) * ε := by push_cast; ring
          rw [hexp]
        · rw [← ENNReal.ofReal_mul (Real.exp_nonneg ε),
              ← ENNReal.ofReal_add (mul_nonneg (Real.exp_nonneg ε) hsum_nn) hδ,
              hsum_step]

/-- Closed-form geometric sum for the approximate-DP group privacy factor when `ε ≠ 0`. -/
theorem group_privacy_delta_closed_form {ε : ℝ} (hε : ε ≠ 0) (k : ℕ) :
    ∑ j ∈ Finset.range k, Real.exp ((j : ℝ) * ε) =
      (Real.exp ((k : ℝ) * ε) - 1) / (Real.exp ε - 1) := by
  have hne : Real.exp ε ≠ 1 := fun h => hε (Real.exp_injective (h.trans Real.exp_zero.symm))
  have hpow : ∀ j : ℕ, Real.exp ((j : ℝ) * ε) = (Real.exp ε) ^ j := fun j =>
    by rw [Real.exp_natCast_mul]
  simp_rw [hpow]
  rw [geom_sum_eq hne, ← Real.exp_natCast_mul]

/-- Pure-DP group privacy specialized to Hamming distance `HammingDist x y ≤ k` on `Fin n → X`. -/
theorem PureDP.group_privacy_hamming {n : ℕ} {X : Type*} [DecidableEq X]
    {M : (Fin n → X) → Measure β} {ε : ℝ} (hM : PureDP M HammingAdj ε) (k : ℕ) :
    PureDP M (fun x y => HammingDist x y ≤ k) ((k : ℝ) * ε) := by
  intro x y hxy s hs
  exact hM.group_privacy k x y (adjChain_hammingAdj_of_hammingDist_le hxy) s hs

/-- Approximate-DP group privacy specialized to Hamming distance `HammingDist x y ≤ k`. -/
theorem ApproxDP.group_privacy_hamming {n : ℕ} {X : Type*} [DecidableEq X]
    {M : (Fin n → X) → Measure β} {ε δ : ℝ} (hM : ApproxDP M HammingAdj ε δ) (hδ : 0 ≤ δ)
    (k : ℕ) :
    ApproxDP M (fun x y => HammingDist x y ≤ k) ((k : ℝ) * ε)
      ((∑ j ∈ Finset.range k, Real.exp ((j : ℝ) * ε)) * δ) := by
  intro x y hxy s hs
  exact hM.group_privacy hδ k x y (adjChain_hammingAdj_of_hammingDist_le hxy) s hs

end GroupPrivacy

/-! ### Sequential Composition (Independent and Adaptive) -/

section SequentialComposition

variable {α β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
variable {Adj : α → α → Prop}

/-- Elementary truncation inequality in `ℝ≥0∞`: if `a ≤ c + d` then `a ≤ min a c + d`.
This single lemma drives exact `(ε₁ + ε₂, δ₁ + δ₂)` adaptive composition without extra
exponential factors on `δ₁`. -/
private lemma ennreal_le_min_add {a c d : ℝ≥0∞} (h : a ≤ c + d) :
    a ≤ min a c + d := by
  rcases le_total a c with hac | hca
  · rw [min_eq_left hac]; exact le_self_add
  · rw [min_eq_right hca]; exact h

/-- **Adaptive 2-step sequential composition for `PureDP`** (joint output in `β × γ` via
`Measure.compProd`): `M₁` is `ε₁`-DP and the adaptive kernel `κ₂ x : Kernel β γ` is `ε₂`-DP
for every fixed first output `b`. -/
theorem PureDP.adaptive_compProd {M₁ : α → Measure β} [∀ x, SFinite (M₁ x)]
    {κ₂ : α → Kernel β γ} [∀ x, IsSFiniteKernel (κ₂ x)] {ε₁ ε₂ : ℝ}
    (h₁ : PureDP M₁ Adj ε₁)
    (h₂ : ∀ b, PureDP (fun x => κ₂ x b) Adj ε₂) :
    PureDP (fun x => (M₁ x).compProd (κ₂ x)) Adj (ε₁ + ε₂) := by
  intro x y hxy S hS
  rw [Measure.compProd_apply hS, Measure.compProd_apply hS]
  have hpoint : ∀ b, κ₂ x b (Prod.mk b ⁻¹' S) ≤
      ENNReal.ofReal (Real.exp ε₂) * κ₂ y b (Prod.mk b ⁻¹' S) := by
    intro b
    exact h₂ b x y hxy _ (measurable_prodMk_left hS)
  have hm_y : Measurable (fun b => κ₂ y b (Prod.mk b ⁻¹' S)) :=
    Kernel.measurable_kernel_prodMk_left hS
  calc
    ∫⁻ b, κ₂ x b (Prod.mk b ⁻¹' S) ∂(M₁ x)
      ≤ ∫⁻ b, ENNReal.ofReal (Real.exp ε₂) * κ₂ y b (Prod.mk b ⁻¹' S) ∂(M₁ x) :=
        lintegral_mono hpoint
    _ = ENNReal.ofReal (Real.exp ε₂) * ∫⁻ b, κ₂ y b (Prod.mk b ⁻¹' S) ∂(M₁ x) :=
        lintegral_const_mul _ hm_y
    _ ≤ ENNReal.ofReal (Real.exp ε₂) *
          (ENNReal.ofReal (Real.exp ε₁) * ∫⁻ b, κ₂ y b (Prod.mk b ⁻¹' S) ∂(M₁ y)) := by
        gcongr
        exact lintegral_le_of_measure_le_mul ENNReal.ofReal_ne_top (h₁ x y hxy) hm_y
    _ = ENNReal.ofReal (Real.exp (ε₁ + ε₂)) * ∫⁻ b, κ₂ y b (Prod.mk b ⁻¹' S) ∂(M₁ y) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg ε₂), ← Real.exp_add, add_comm ε₂ ε₁]

/-- **Adaptive 2-step sequential composition for `ApproxDP`** (joint output in `β × γ` via
`Measure.compProd`), achieving the exact additive parameter `(ε₁ + ε₂, δ₁ + δ₂)`. -/
theorem ApproxDP.adaptive_compProd {M₁ : α → Measure β} [∀ x, IsProbabilityMeasure (M₁ x)]
    {κ₂ : α → Kernel β γ} [∀ x, IsMarkovKernel (κ₂ x)] {ε₁ ε₂ δ₁ δ₂ : ℝ}
    (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (h₁ : ApproxDP M₁ Adj ε₁ δ₁)
    (h₂ : ∀ b, ApproxDP (fun x => κ₂ x b) Adj ε₂ δ₂) :
    ApproxDP (fun x => (M₁ x).compProd (κ₂ x)) Adj (ε₁ + ε₂) (δ₁ + δ₂) := by
  intro x y hxy S hS
  rw [Measure.compProd_apply hS, Measure.compProd_apply hS]
  let fx : β → ℝ≥0∞ := fun b => κ₂ x b (Prod.mk b ⁻¹' S)
  let fy : β → ℝ≥0∞ := fun b => κ₂ y b (Prod.mk b ⁻¹' S)
  let u : β → ℝ≥0∞ := fun b => min (fx b) (ENNReal.ofReal (Real.exp ε₂) * fy b)
  have hfx_m : Measurable fx := Kernel.measurable_kernel_prodMk_left hS
  have hfy_m : Measurable fy := Kernel.measurable_kernel_prodMk_left hS
  have hu_m : Measurable u := hfx_m.min (measurable_const.mul hfy_m)
  have hu_le1 : ∀ b, u b ≤ 1 := fun b =>
    (min_le_left _ _).trans ((measure_mono (subset_univ _)).trans_eq measure_univ)
  have hpoint : ∀ b, fx b ≤ u b + ENNReal.ofReal δ₂ := fun b =>
    ennreal_le_min_add (h₂ b x y hxy _ (measurable_prodMk_left hS))
  calc
    ∫⁻ b, fx b ∂(M₁ x)
      ≤ ∫⁻ b, (u b + ENNReal.ofReal δ₂) ∂(M₁ x) := lintegral_mono hpoint
    _ = (∫⁻ b, u b ∂(M₁ x)) + ENNReal.ofReal δ₂ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ (ENNReal.ofReal (Real.exp ε₁) * (∫⁻ b, u b ∂(M₁ y)) + ENNReal.ofReal δ₁) +
          ENNReal.ofReal δ₂ := by
        gcongr
        exact lintegral_le_of_measure_le_mul_add ENNReal.ofReal_ne_top (h₁ x y hxy) hu_m hu_le1
    _ ≤ ENNReal.ofReal (Real.exp ε₁) *
          (∫⁻ b, ENNReal.ofReal (Real.exp ε₂) * fy b ∂(M₁ y)) +
          (ENNReal.ofReal δ₁ + ENNReal.ofReal δ₂) := by
        rw [add_assoc]
        gcongr
        exact min_le_right _ _
    _ = ENNReal.ofReal (Real.exp (ε₁ + ε₂)) * (∫⁻ b, fy b ∂(M₁ y)) +
          ENNReal.ofReal (δ₁ + δ₂) := by
        rw [lintegral_const_mul _ hfy_m, ← mul_assoc,
            ← ENNReal.ofReal_mul (Real.exp_nonneg ε₁), ← Real.exp_add,
            ← ENNReal.ofReal_add hδ₁ hδ₂]

/-- **Adaptive 2-step sequential composition via `Measure.bind`** (marginal output in `γ`)
for `PureDP`. -/
theorem PureDP.adaptive_bind {M₁ : α → Measure β} {M₂ : α → β → Measure γ} {ε₁ ε₂ : ℝ}
    (hM₂ : ∀ x, Measurable (M₂ x))
    (h₁ : PureDP M₁ Adj ε₁)
    (h₂ : ∀ b, PureDP (fun x => M₂ x b) Adj ε₂) :
    PureDP (fun x => (M₁ x).bind (M₂ x)) Adj (ε₁ + ε₂) := by
  intro x y hxy s hs
  rw [Measure.bind_apply hs (hM₂ x).aemeasurable, Measure.bind_apply hs (hM₂ y).aemeasurable]
  have hm_y : Measurable (fun b => M₂ y b s) := (Measure.measurable_coe hs).comp (hM₂ y)
  calc
    ∫⁻ b, M₂ x b s ∂(M₁ x)
      ≤ ∫⁻ b, ENNReal.ofReal (Real.exp ε₂) * M₂ y b s ∂(M₁ x) :=
        lintegral_mono (fun b => h₂ b x y hxy s hs)
    _ = ENNReal.ofReal (Real.exp ε₂) * ∫⁻ b, M₂ y b s ∂(M₁ x) :=
        lintegral_const_mul _ hm_y
    _ ≤ ENNReal.ofReal (Real.exp ε₂) *
          (ENNReal.ofReal (Real.exp ε₁) * ∫⁻ b, M₂ y b s ∂(M₁ y)) := by
        gcongr
        exact lintegral_le_of_measure_le_mul ENNReal.ofReal_ne_top (h₁ x y hxy) hm_y
    _ = ENNReal.ofReal (Real.exp (ε₁ + ε₂)) * ∫⁻ b, M₂ y b s ∂(M₁ y) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg ε₂), ← Real.exp_add, add_comm ε₂ ε₁]

/-- **Adaptive 2-step sequential composition via `Measure.bind`** (marginal output in `γ`)
for `ApproxDP`, giving exact `(ε₁ + ε₂, δ₁ + δ₂)`. -/
theorem ApproxDP.adaptive_bind {M₁ : α → Measure β} [∀ x, IsProbabilityMeasure (M₁ x)]
    {M₂ : α → β → Measure γ} (hM₂ : ∀ x, Measurable (M₂ x))
    [∀ x b, IsProbabilityMeasure (M₂ x b)] {ε₁ ε₂ δ₁ δ₂ : ℝ}
    (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (h₁ : ApproxDP M₁ Adj ε₁ δ₁)
    (h₂ : ∀ b, ApproxDP (fun x => M₂ x b) Adj ε₂ δ₂) :
    ApproxDP (fun x => (M₁ x).bind (M₂ x)) Adj (ε₁ + ε₂) (δ₁ + δ₂) := by
  intro x y hxy s hs
  rw [Measure.bind_apply hs (hM₂ x).aemeasurable, Measure.bind_apply hs (hM₂ y).aemeasurable]
  let fx : β → ℝ≥0∞ := fun b => M₂ x b s
  let fy : β → ℝ≥0∞ := fun b => M₂ y b s
  let u : β → ℝ≥0∞ := fun b => min (fx b) (ENNReal.ofReal (Real.exp ε₂) * fy b)
  have hfx_m : Measurable fx := (Measure.measurable_coe hs).comp (hM₂ x)
  have hfy_m : Measurable fy := (Measure.measurable_coe hs).comp (hM₂ y)
  have hu_m : Measurable u := hfx_m.min (measurable_const.mul hfy_m)
  have hu_le1 : ∀ b, u b ≤ 1 := fun b =>
    (min_le_left _ _).trans ((measure_mono (subset_univ _)).trans_eq measure_univ)
  calc
    ∫⁻ b, fx b ∂(M₁ x)
      ≤ ∫⁻ b, (u b + ENNReal.ofReal δ₂) ∂(M₁ x) :=
        lintegral_mono (fun b => ennreal_le_min_add (h₂ b x y hxy s hs))
    _ = (∫⁻ b, u b ∂(M₁ x)) + ENNReal.ofReal δ₂ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ (ENNReal.ofReal (Real.exp ε₁) * (∫⁻ b, u b ∂(M₁ y)) + ENNReal.ofReal δ₁) +
          ENNReal.ofReal δ₂ := by
        gcongr
        exact lintegral_le_of_measure_le_mul_add ENNReal.ofReal_ne_top (h₁ x y hxy) hu_m hu_le1
    _ ≤ ENNReal.ofReal (Real.exp ε₁) *
          (∫⁻ b, ENNReal.ofReal (Real.exp ε₂) * fy b ∂(M₁ y)) +
          (ENNReal.ofReal δ₁ + ENNReal.ofReal δ₂) := by
        rw [add_assoc]
        gcongr
        exact min_le_right _ _
    _ = ENNReal.ofReal (Real.exp (ε₁ + ε₂)) * (∫⁻ b, fy b ∂(M₁ y)) +
          ENNReal.ofReal (δ₁ + δ₂) := by
        rw [lintegral_const_mul _ hfy_m, ← mul_assoc,
            ← ENNReal.ofReal_mul (Real.exp_nonneg ε₁), ← Real.exp_add,
            ← ENNReal.ofReal_add hδ₁ hδ₂]

/-- **Independent sequential composition (`Measure.prod`)** for `PureDP`. -/
theorem PureDP.prod_comp {M₁ : α → Measure β} {M₂ : α → Measure γ}
    [∀ x, SFinite (M₁ x)] [∀ x, SFinite (M₂ x)] {ε₁ ε₂ : ℝ}
    (h₁ : PureDP M₁ Adj ε₁) (h₂ : PureDP M₂ Adj ε₂) :
    PureDP (fun x => (M₁ x).prod (M₂ x)) Adj (ε₁ + ε₂) := by
  have hcomp : ∀ x, (M₁ x).prod (M₂ x) = (M₁ x).compProd (Kernel.const β (M₂ x)) :=
    fun x => (Measure.compProd_const (μ := M₁ x) (ν := M₂ x)).symm
  simp_rw [hcomp]
  exact PureDP.adaptive_compProd h₁ (fun _ => h₂)

/-- **Independent sequential composition (`Measure.prod`)** for `ApproxDP`,
achieving exact `(ε₁ + ε₂, δ₁ + δ₂)`. -/
theorem ApproxDP.prod_comp {M₁ : α → Measure β} {M₂ : α → Measure γ}
    [∀ x, IsProbabilityMeasure (M₁ x)] [∀ x, IsProbabilityMeasure (M₂ x)]
    {ε₁ ε₂ δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (h₁ : ApproxDP M₁ Adj ε₁ δ₁) (h₂ : ApproxDP M₂ Adj ε₂ δ₂) :
    ApproxDP (fun x => (M₁ x).prod (M₂ x)) Adj (ε₁ + ε₂) (δ₁ + δ₂) := by
  have hcomp : ∀ x, (M₁ x).prod (M₂ x) = (M₁ x).compProd (Kernel.const β (M₂ x)) :=
    fun x => (Measure.compProd_const (μ := M₁ x) (ν := M₂ x)).symm
  simp_rw [hcomp]
  exact ApproxDP.adaptive_compProd hδ₁ hδ₂ h₁ (fun _ => h₂)

/-- **Discrete `PMF` adaptive 2-step joint composition** for `PureDP`. -/
theorem PureDP.adaptive_pmf_joint [DiscreteMeasurableSpace β] [DiscreteMeasurableSpace γ]
    {P₁ : α → PMF β} {P₂ : α → β → PMF γ} {ε₁ ε₂ : ℝ}
    (h₁ : PureDP (fun x => (P₁ x).toMeasure) Adj ε₁)
    (h₂ : ∀ b, PureDP (fun x => (P₂ x b).toMeasure) Adj ε₂) :
    PureDP (fun x => ((P₁ x).bind (fun b => PMF.map (fun c => (b, c)) (P₂ x b))).toMeasure)
      Adj (ε₁ + ε₂) := by
  rw [pureDP_pmf_iff] at h₁ ⊢
  intro x y hxy ⟨b, c⟩
  have hval : ∀ z : α,
      ((P₁ z).bind (fun b' => PMF.map (fun c' => (b', c')) (P₂ z b'))) (b, c) =
        P₁ z b * P₂ z b c := by
    intro z
    classical
    rw [PMF.bind_apply]
    rw [tsum_eq_single b]
    · simp only [PMF.map_apply]
      rw [tsum_eq_single c]
      · simp
      · intro c' hc'
        simp [hc'.symm]
    · intro b' hb'
      simp only [PMF.map_apply]
      simp [hb'.symm]
  rw [hval x, hval y]
  have h1 := h₁ x y hxy b
  have h2 := (pureDP_pmf_iff.mp (h₂ b)) x y hxy c
  calc
    P₁ x b * P₂ x b c
      ≤ (ENNReal.ofReal (Real.exp ε₁) * P₁ y b) *
          (ENNReal.ofReal (Real.exp ε₂) * P₂ y b c) := mul_le_mul' h1 h2
    _ = (ENNReal.ofReal (Real.exp ε₁) * ENNReal.ofReal (Real.exp ε₂)) * (P₁ y b * P₂ y b c) := by
        ring
    _ = ENNReal.ofReal (Real.exp (ε₁ + ε₂)) * (P₁ y b * P₂ y b c) := by
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg ε₁), ← Real.exp_add]

/-- **Discrete `PMF` adaptive 2-step marginal composition** for `PureDP`. -/
theorem PureDP.adaptive_pmf_bind [DiscreteMeasurableSpace β] [DiscreteMeasurableSpace γ]
    {P₁ : α → PMF β} {P₂ : α → β → PMF γ} {ε₁ ε₂ : ℝ}
    (h₁ : PureDP (fun x => (P₁ x).toMeasure) Adj ε₁)
    (h₂ : ∀ b, PureDP (fun x => (P₂ x b).toMeasure) Adj ε₂) :
    PureDP (fun x => ((P₁ x).bind (P₂ x)).toMeasure) Adj (ε₁ + ε₂) := by
  simp_rw [pmf_bind_toMeasure]
  exact PureDP.adaptive_bind (fun _ => Measurable.of_discrete) h₁ h₂

/-- **Discrete `PMF` adaptive 2-step marginal composition** for `ApproxDP`,
achieving `(ε₁ + ε₂, δ₁ + δ₂)`. -/
theorem ApproxDP.adaptive_pmf_bind [DiscreteMeasurableSpace β] [DiscreteMeasurableSpace γ]
    {P₁ : α → PMF β} {P₂ : α → β → PMF γ} {ε₁ ε₂ δ₁ δ₂ : ℝ}
    (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (h₁ : ApproxDP (fun x => (P₁ x).toMeasure) Adj ε₁ δ₁)
    (h₂ : ∀ b, ApproxDP (fun x => (P₂ x b).toMeasure) Adj ε₂ δ₂) :
    ApproxDP (fun x => ((P₁ x).bind (P₂ x)).toMeasure) Adj (ε₁ + ε₂) (δ₁ + δ₂) := by
  simp_rw [pmf_bind_toMeasure]
  exact ApproxDP.adaptive_bind (fun _ => Measurable.of_discrete) hδ₁ hδ₂ h₁ h₂

/-- **Discrete `PMF` adaptive 2-step joint composition** for `ApproxDP`,
achieving `(ε₁ + ε₂, δ₁ + δ₂)` on the joint pair `(b, c)`. -/
theorem ApproxDP.adaptive_pmf_joint [DiscreteMeasurableSpace β] [DiscreteMeasurableSpace γ]
    {P₁ : α → PMF β} {P₂ : α → β → PMF γ} {ε₁ ε₂ δ₁ δ₂ : ℝ}
    (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (h₁ : ApproxDP (fun x => (P₁ x).toMeasure) Adj ε₁ δ₁)
    (h₂ : ∀ b, ApproxDP (fun x => (P₂ x b).toMeasure) Adj ε₂ δ₂) :
    ApproxDP (fun x => ((P₁ x).bind (fun b => PMF.map (fun c => (b, c)) (P₂ x b))).toMeasure)
      Adj (ε₁ + ε₂) (δ₁ + δ₂) := by
  have heq : ∀ x,
      ((P₁ x).bind (fun b => PMF.map (fun c => (b, c)) (P₂ x b))).toMeasure =
        (P₁ x).toMeasure.bind (fun b => (P₂ x b).toMeasure.map (fun c => (b, c))) := by
    intro x
    ext S hS
    rw [Measure.bind_apply hS (Measurable.of_discrete).aemeasurable,
        PMF.toMeasure_apply _ hS, lintegral_pmf_toMeasure]
    have hval : ∀ p : β × γ,
        ((P₁ x).bind (fun b' => PMF.map (fun c' => (b', c')) (P₂ x b'))) p =
          P₁ x p.1 * P₂ x p.1 p.2 := by
      rintro ⟨b, c⟩
      classical
      rw [PMF.bind_apply, tsum_eq_single b]
      · simp only [PMF.map_apply]
        rw [tsum_eq_single c]
        · simp
        · intro c' hc'; simp [hc'.symm]
      · intro b' hb'
        simp only [PMF.map_apply]
        simp [hb'.symm]
    calc
      ∑' p : β × γ, S.indicator (⇑((P₁ x).bind (fun b' => PMF.map (fun c' => (b', c')) (P₂ x b')))) p
        = ∑' p : β × γ, S.indicator (fun p => P₁ x p.1 * P₂ x p.1 p.2) p := by
            refine tsum_congr fun p => ?_
            by_cases hp : p ∈ S <;> simp [hp, hval p]
      _ = ∑' b : β, ∑' c : γ, S.indicator (fun p => P₁ x p.1 * P₂ x p.1 p.2) (b, c) :=
            tsum_prod (f := fun b c => S.indicator (fun p => P₁ x p.1 * P₂ x p.1 p.2) (b, c))
      _ = ∑' b : β, ((P₂ x b).toMeasure.map (fun c => (b, c))) S * P₁ x b := by
            refine tsum_congr fun b => ?_
            rw [Measure.map_apply measurable_prodMk_left hS,
                PMF.toMeasure_apply _ (measurable_prodMk_left hS), ← ENNReal.tsum_mul_right]
            refine tsum_congr fun c => ?_
            by_cases hbc : (b, c) ∈ S
            · rw [Set.indicator_of_mem hbc, Set.indicator_of_mem (show c ∈ Prod.mk b ⁻¹' S from hbc),
                  mul_comm]
            · rw [Set.indicator_of_notMem hbc,
                  Set.indicator_of_notMem (show c ∉ Prod.mk b ⁻¹' S from hbc), zero_mul]
  simp_rw [heq]
  have hprob : ∀ x b, IsProbabilityMeasure ((P₂ x b).toMeasure.map (fun c => (b, c))) := by
    intro x b
    exact ⟨by rw [Measure.map_apply measurable_prodMk_left MeasurableSet.univ]; simp⟩
  exact ApproxDP.adaptive_bind (fun _ => Measurable.of_discrete) hδ₁ hδ₂ h₁
    (fun b => (h₂ b).postprocess_map measurable_prodMk_left)

/-- **Independent `k`-round sequential composition (`Measure.pi`)** for `PureDP`:
running `k` independent mechanisms `M j` with budgets `ε j` satisfies `(∑ j, ε j)`-PureDP. -/
theorem PureDP.pi_comp {k : ℕ} {β : Fin k → Type*} [∀ j, MeasurableSpace (β j)]
    {M : ∀ j : Fin k, α → Measure (β j)} [∀ j x, SigmaFinite (M j x)]
    {ε : Fin k → ℝ} (hM : ∀ j, PureDP (M j) Adj (ε j)) :
    PureDP (fun x => Measure.pi (fun j => M j x)) Adj (∑ j : Fin k, ε j) := by
  induction k with
  | zero =>
    intro x y _ S _
    have heq : (fun j : Fin 0 => M j x) = (fun j : Fin 0 => M j y) := funext fun j => j.elim0
    simp [heq]
  | succ k ih =>
    let M' : ∀ j : Fin k, α → Measure (β (Fin.succAbove 0 j)) :=
      fun j x => M (Fin.succAbove 0 j) x
    have hrest : PureDP (fun x => Measure.pi (fun j : Fin k => M' j x)) Adj
        (∑ j : Fin k, ε (Fin.succAbove 0 j)) :=
      ih (fun j => hM (Fin.succAbove 0 j))
    have hprod : PureDP (fun x => (M 0 x).prod (Measure.pi (fun j : Fin k => M' j x))) Adj
        (ε 0 + ∑ j : Fin k, ε (Fin.succAbove 0 j)) :=
      PureDP.prod_comp (hM 0) hrest
    have hmap : PureDP (fun x => ((M 0 x).prod (Measure.pi (fun j : Fin k => M' j x))).map
        (MeasurableEquiv.piFinSuccAbove β 0).symm) Adj
        (ε 0 + ∑ j : Fin k, ε (Fin.succAbove 0 j)) :=
      hprod.postprocess_map (MeasurableEquiv.piFinSuccAbove β 0).symm.measurable
    have heq : ∀ x,
        ((M 0 x).prod (Measure.pi (fun j : Fin k => M' j x))).map
          (MeasurableEquiv.piFinSuccAbove β 0).symm = Measure.pi (fun j => M j x) := by
      intro x
      have hmp := measurePreserving_piFinSuccAbove (fun j => M j x) 0
      rw [← hmp.map_eq, Measure.map_map (MeasurableEquiv.piFinSuccAbove β 0).symm.measurable
        (MeasurableEquiv.piFinSuccAbove β 0).measurable,
        MeasurableEquiv.symm_comp_self, Measure.map_id]
    simp_rw [heq] at hmap
    simpa [Fin.sum_univ_succ, Fin.succAbove_zero] using hmap

/-- **Independent `k`-round sequential composition (`Measure.pi`)** for `ApproxDP`:
running `k` independent probability mechanisms `M j` with budgets `(ε j, δ j)` (`0 ≤ δ j`)
satisfies `(∑ j, ε j, ∑ j, δ j)`-ApproxDP. -/
theorem ApproxDP.pi_comp {k : ℕ} {β : Fin k → Type*} [∀ j, MeasurableSpace (β j)]
    {M : ∀ j : Fin k, α → Measure (β j)} [∀ j x, IsProbabilityMeasure (M j x)]
    {ε δ : Fin k → ℝ} (hδ : ∀ j, 0 ≤ δ j)
    (hM : ∀ j, ApproxDP (M j) Adj (ε j) (δ j)) :
    ApproxDP (fun x => Measure.pi (fun j => M j x)) Adj
      (∑ j : Fin k, ε j) (∑ j : Fin k, δ j) := by
  induction k with
  | zero =>
    intro x y _ S _
    have heq : (fun j : Fin 0 => M j x) = (fun j : Fin 0 => M j y) := funext fun j => j.elim0
    simp [heq]
  | succ k ih =>
    let M' : ∀ j : Fin k, α → Measure (β (Fin.succAbove 0 j)) :=
      fun j x => M (Fin.succAbove 0 j) x
    have hrest : ApproxDP (fun x => Measure.pi (fun j : Fin k => M' j x)) Adj
        (∑ j : Fin k, ε (Fin.succAbove 0 j)) (∑ j : Fin k, δ (Fin.succAbove 0 j)) :=
      ih (fun j => hδ (Fin.succAbove 0 j)) (fun j => hM (Fin.succAbove 0 j))
    have hsum_nn : 0 ≤ ∑ j : Fin k, δ (Fin.succAbove 0 j) :=
      Finset.sum_nonneg fun j _ => hδ (Fin.succAbove 0 j)
    have hprod : ApproxDP (fun x => (M 0 x).prod (Measure.pi (fun j : Fin k => M' j x))) Adj
        (ε 0 + ∑ j : Fin k, ε (Fin.succAbove 0 j)) (δ 0 + ∑ j : Fin k, δ (Fin.succAbove 0 j)) :=
      ApproxDP.prod_comp (hδ 0) hsum_nn (hM 0) hrest
    have hmap : ApproxDP (fun x => ((M 0 x).prod (Measure.pi (fun j : Fin k => M' j x))).map
        (MeasurableEquiv.piFinSuccAbove β 0).symm) Adj
        (ε 0 + ∑ j : Fin k, ε (Fin.succAbove 0 j)) (δ 0 + ∑ j : Fin k, δ (Fin.succAbove 0 j)) :=
      hprod.postprocess_map (MeasurableEquiv.piFinSuccAbove β 0).symm.measurable
    have heq : ∀ x,
        ((M 0 x).prod (Measure.pi (fun j : Fin k => M' j x))).map
          (MeasurableEquiv.piFinSuccAbove β 0).symm = Measure.pi (fun j => M j x) := by
      intro x
      have hmp := measurePreserving_piFinSuccAbove (fun j => M j x) 0
      rw [← hmp.map_eq, Measure.map_map (MeasurableEquiv.piFinSuccAbove β 0).symm.measurable
        (MeasurableEquiv.piFinSuccAbove β 0).measurable,
        MeasurableEquiv.symm_comp_self, Measure.map_id]
    simp_rw [heq] at hmap
    simpa [Fin.sum_univ_succ, Fin.succAbove_zero] using hmap

/-- Measurability of appending a new round output to a `k`-round transcript via `Fin.snoc`. -/
lemma measurable_finSnoc {k : ℕ} {β : Type*} [MeasurableSpace β] :
    Measurable (fun p : (Fin k → β) × β => Fin.snoc (α := fun _ => β) p.1 p.2) := by
  rw [measurable_pi_iff]
  intro i
  refine Fin.lastCases ?_ ?_ i
  · simpa using measurable_snd
  · intro j
    simp only [Fin.snoc_castSucc]
    exact (measurable_pi_apply j).comp measurable_fst

/-- Recursive `k`-round **adaptive transcript measure** `adaptivePi κ k x : Measure (Fin k → β)`:
at round `j`, the adaptive kernel `κ j x : Kernel (Fin j → β) β` observes the full previous
transcript `Fin j → β` and produces the `(j+1)`-st output, appended via `Fin.snoc`. -/
noncomputable def adaptivePi {α β : Type*} [MeasurableSpace β]
    (κ : ∀ j : ℕ, α → Kernel (Fin j → β) β) : ∀ k : ℕ, α → Measure (Fin k → β)
  | 0, _ => Measure.dirac Fin.elim0
  | k + 1, x =>
      ((adaptivePi κ k x).compProd (κ k x)).map (fun p => Fin.snoc (α := fun _ => β) p.1 p.2)

instance instIsProbabilityMeasureAdaptivePi {α β : Type*} [MeasurableSpace β]
    (κ : ∀ j : ℕ, α → Kernel (Fin j → β) β) [∀ j x, IsMarkovKernel (κ j x)]
    (k : ℕ) (x : α) : IsProbabilityMeasure (adaptivePi κ k x) := by
  induction k with
  | zero => exact inferInstanceAs (IsProbabilityMeasure (Measure.dirac Fin.elim0))
  | succ k ih =>
    have : IsProbabilityMeasure ((adaptivePi κ k x).compProd (κ k x)) := inferInstance
    exact ⟨by simp only [adaptivePi]; rw [Measure.map_apply measurable_finSnoc MeasurableSet.univ]; simp⟩

/-- **`k`-round adaptive sequential composition for `PureDP`**:
if round `j` is `ε j`-PureDP for every fixed prior transcript `h : Fin j → β`, then the
`k`-round adaptive transcript `adaptivePi κ k` is `(∑ j : Fin k, ε j)`-PureDP. -/
theorem PureDP.adaptive_pi {β : Type*} [MeasurableSpace β]
    {κ : ∀ j : ℕ, α → Kernel (Fin j → β) β} [∀ j x, IsMarkovKernel (κ j x)]
    {ε : ℕ → ℝ} (hκ : ∀ j (h : Fin j → β), PureDP (fun x => κ j x h) Adj (ε j)) (k : ℕ) :
    PureDP (adaptivePi κ k) Adj (∑ j : Fin k, ε j) := by
  induction k with
  | zero =>
    intro x y _ S _
    simp [adaptivePi]
  | succ k ih =>
    have hcomp := PureDP.adaptive_compProd ih (hκ k)
    have hmap := hcomp.postprocess_map measurable_finSnoc
    simpa [adaptivePi, Fin.sum_univ_castSucc] using hmap

/-- **`k`-round adaptive sequential composition for `ApproxDP`**:
if round `j` is `(ε j, δ j)`-ApproxDP (`0 ≤ δ j`) for every fixed prior transcript
`h : Fin j → β`, then the `k`-round adaptive transcript `adaptivePi κ k` is
`(∑ j : Fin k, ε j, ∑ j : Fin k, δ j)`-ApproxDP. -/
theorem ApproxDP.adaptive_pi {β : Type*} [MeasurableSpace β]
    {κ : ∀ j : ℕ, α → Kernel (Fin j → β) β} [∀ j x, IsMarkovKernel (κ j x)]
    {ε δ : ℕ → ℝ} (hδ : ∀ j, 0 ≤ δ j)
    (hκ : ∀ j (h : Fin j → β), ApproxDP (fun x => κ j x h) Adj (ε j) (δ j)) (k : ℕ) :
    ApproxDP (adaptivePi κ k) Adj (∑ j : Fin k, ε j) (∑ j : Fin k, δ j) := by
  induction k with
  | zero =>
    intro x y _ S _
    simp [adaptivePi]
  | succ k ih =>
    have hsum_nn : 0 ≤ ∑ j : Fin k, δ j := Finset.sum_nonneg fun j _ => hδ j
    have hcomp := ApproxDP.adaptive_compProd hsum_nn (hδ k) ih (hκ k)
    have hmap := hcomp.postprocess_map measurable_finSnoc
    simpa [adaptivePi, Fin.sum_univ_castSucc] using hmap

end SequentialComposition

/-! ### Parallel Composition on Disjoint Dataset Blocks -/

section ParallelComposition

/-- **2-Block Parallel Composition for `PureDP`**:
if `x` and `y` are adjacent then at most one of two disjoint dataset views `proj₁, proj₂`
changes (while the other stays identical), so running `ε`-DP mechanisms `M₁, M₂` independently
on the two blocks remains `ε`-DP (not `2ε`-DP!). -/
theorem PureDP.parallel_prod {α α₁ α₂ β₁ β₂ : Type*}
    [MeasurableSpace β₁] [MeasurableSpace β₂]
    {Adj : α → α → Prop} {Adj₁ : α₁ → α₁ → Prop} {Adj₂ : α₂ → α₂ → Prop}
    (proj₁ : α → α₁) (proj₂ : α → α₂)
    (hpart : ∀ x y, Adj x y →
      (Adj₁ (proj₁ x) (proj₁ y) ∧ proj₂ x = proj₂ y) ∨
      (proj₁ x = proj₁ y ∧ Adj₂ (proj₂ x) (proj₂ y)))
    {M₁ : α₁ → Measure β₁} {M₂ : α₂ → Measure β₂}
    [∀ a, SFinite (M₁ a)] [∀ a, SFinite (M₂ a)]
    {ε : ℝ}
    (hM₁ : PureDP M₁ Adj₁ ε) (hM₂ : PureDP M₂ Adj₂ ε) :
    PureDP (fun x => (M₁ (proj₁ x)).prod (M₂ (proj₂ x))) Adj ε := by
  intro x y hxy S hS
  rcases hpart x y hxy with ⟨h1, h2eq⟩ | ⟨h1eq, h2⟩
  · rw [Measure.prod_apply hS, Measure.prod_apply hS, h2eq]
    have hm : Measurable (fun b₁ => M₂ (proj₂ y) (Prod.mk b₁ ⁻¹' S)) :=
      measurable_measure_prodMk_left hS
    exact lintegral_le_of_measure_le_mul ENNReal.ofReal_ne_top (hM₁ _ _ h1) hm
  · rw [Measure.prod_apply_symm hS, Measure.prod_apply_symm hS, h1eq]
    have hm : Measurable (fun b₂ => M₁ (proj₁ y) (Prod.swap ⁻¹' S |> fun T => Prod.mk b₂ ⁻¹' T)) :=
      measurable_measure_prodMk_left (measurable_swap hS)
    have hmeq : (fun b₂ => M₁ (proj₁ y) ((fun b₁ => (b₁, b₂)) ⁻¹' S)) =
        (fun b₂ => M₁ (proj₁ y) (Prod.mk b₂ ⁻¹' (Prod.swap ⁻¹' S))) := by
      funext b₂; rfl
    rw [hmeq]
    exact lintegral_le_of_measure_le_mul ENNReal.ofReal_ne_top (hM₂ _ _ h2) hm

/-- **2-Block Parallel Composition for `ApproxDP`**:
if `x` and `y` are adjacent then at most one of two disjoint dataset views `proj₁, proj₂`
changes (while the other stays identical), so running `(ε, δ)`-ApproxDP probability mechanisms
`M₁, M₂` independently on the two blocks remains `(ε, δ)`-ApproxDP. -/
theorem ApproxDP.parallel_prod {α α₁ α₂ β₁ β₂ : Type*}
    [MeasurableSpace β₁] [MeasurableSpace β₂]
    {Adj : α → α → Prop} {Adj₁ : α₁ → α₁ → Prop} {Adj₂ : α₂ → α₂ → Prop}
    (proj₁ : α → α₁) (proj₂ : α → α₂)
    (hpart : ∀ x y, Adj x y →
      (Adj₁ (proj₁ x) (proj₁ y) ∧ proj₂ x = proj₂ y) ∨
      (proj₁ x = proj₁ y ∧ Adj₂ (proj₂ x) (proj₂ y)))
    {M₁ : α₁ → Measure β₁} {M₂ : α₂ → Measure β₂}
    [∀ a, IsProbabilityMeasure (M₁ a)] [∀ a, IsProbabilityMeasure (M₂ a)]
    {ε δ : ℝ}
    (hM₁ : ApproxDP M₁ Adj₁ ε δ) (hM₂ : ApproxDP M₂ Adj₂ ε δ) :
    ApproxDP (fun x => (M₁ (proj₁ x)).prod (M₂ (proj₂ x))) Adj ε δ := by
  intro x y hxy S hS
  rcases hpart x y hxy with ⟨h1, h2eq⟩ | ⟨h1eq, h2⟩
  · rw [Measure.prod_apply hS, Measure.prod_apply hS, h2eq]
    exact lintegral_le_of_measure_le_mul_add ENNReal.ofReal_ne_top (hM₁ _ _ h1)
      (measurable_measure_prodMk_left hS) (fun _ => prob_le_one)
  · rw [Measure.prod_apply_symm hS, Measure.prod_apply_symm hS, h1eq]
    exact lintegral_le_of_measure_le_mul_add ENNReal.ofReal_ne_top (hM₂ _ _ h2)
      (measurable_measure_prodMk_right hS) (fun _ => prob_le_one)

/-- **General `m`-block Parallel Composition for `PureDP`** via `Measure.pi`:
if `m` independent mechanisms `M j` act on disjoint blocks `block j x` such that any adjacent
pair `(x, y)` differs in at most one block `j₀` (where `AdjB j₀ (block j₀ x) (block j₀ y)` holds,
and `block j x = block j y` for all `j ≠ j₀`), then the joint product mechanism
`x ↦ Measure.pi (fun j => M j (block j x))` is `ε`-PureDP! -/
theorem PureDP.parallel_pi {m : ℕ} {α : Type*} {B : Fin m → Type*} {β : Fin m → Type*}
    [∀ j, MeasurableSpace (β j)]
    {Adj : α → α → Prop} {AdjB : ∀ j, B j → B j → Prop}
    (block : ∀ j, α → B j)
    (hpart : ∀ x y, Adj x y →
      (∀ j, block j x = block j y) ∨
      ∃ j₀ : Fin m, AdjB j₀ (block j₀ x) (block j₀ y) ∧ ∀ j ≠ j₀, block j x = block j y)
    (M : ∀ j, B j → Measure (β j))
    [∀ j b, SigmaFinite (M j b)]
    {ε : ℝ} (hε : 0 ≤ ε)
    (hM : ∀ j, PureDP (M j) (AdjB j) ε) :
    PureDP (fun x => Measure.pi (fun j => M j (block j x))) Adj ε := by
  intro x y hxy S hS
  rcases hpart x y hxy with hall | ⟨j₀, hj₀, hother⟩
  · have heq : (fun j => M j (block j x)) = (fun j => M j (block j y)) := by
      funext j; rw [hall j]
    dsimp only
    rw [heq]
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp ε) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hε)
    calc
      Measure.pi (fun j => M j (block j y)) S
        = 1 * Measure.pi (fun j => M j (block j y)) S := (one_mul _).symm
      _ ≤ ENNReal.ofReal (Real.exp ε) * Measure.pi (fun j => M j (block j y)) S := by gcongr
  · cases m with
    | zero => exact j₀.elim0
    | succ m' =>
      let e := MeasurableEquiv.piFinSuccAbove β j₀
      have hmp_x := measurePreserving_piFinSuccAbove (fun j => M j (block j x)) j₀
      have hmp_y := measurePreserving_piFinSuccAbove (fun j => M j (block j y)) j₀
      let T : Set (β j₀ × (∀ k : Fin m', β (j₀.succAbove k))) := e.symm ⁻¹' S
      have hT : MeasurableSet T := e.symm.measurable hS
      have hSx : Measure.pi (fun j => M j (block j x)) S =
          ((M j₀ (block j₀ x)).prod (Measure.pi fun k => M (j₀.succAbove k) (block (j₀.succAbove k) x))) T := by
        rw [← hmp_x.map_eq, Measure.map_apply e.measurable hT]
        congr 1
        ext z
        simp [T]
      have hSy : Measure.pi (fun j => M j (block j y)) S =
          ((M j₀ (block j₀ y)).prod (Measure.pi fun k => M (j₀.succAbove k) (block (j₀.succAbove k) y))) T := by
        rw [← hmp_y.map_eq, Measure.map_apply e.measurable hT]
        congr 1
        ext z
        simp [T]
      have hrest :
          (fun k : Fin m' => M (j₀.succAbove k) (block (j₀.succAbove k) x)) =
          (fun k : Fin m' => M (j₀.succAbove k) (block (j₀.succAbove k) y)) := by
        funext k
        rw [hother (j₀.succAbove k) (Fin.succAbove_ne j₀ k)]
      rw [hSx, hSy, hrest, Measure.prod_apply hT, Measure.prod_apply hT]
      exact lintegral_le_of_measure_le_mul ENNReal.ofReal_ne_top (hM j₀ _ _ hj₀)
        (measurable_measure_prodMk_left hT)

/-- **General `m`-block Parallel Composition for `ApproxDP`** via `Measure.pi`
(for probability-measure block mechanisms and `ε ≥ 0`; note that `ENNReal.ofReal δ` clamps
negative `δ` to `0`). -/
theorem ApproxDP.parallel_pi {m : ℕ} {α : Type*} {B : Fin m → Type*} {β : Fin m → Type*}
    [∀ j, MeasurableSpace (β j)]
    {Adj : α → α → Prop} {AdjB : ∀ j, B j → B j → Prop}
    (block : ∀ j, α → B j)
    (hpart : ∀ x y, Adj x y →
      (∀ j, block j x = block j y) ∨
      ∃ j₀ : Fin m, AdjB j₀ (block j₀ x) (block j₀ y) ∧ ∀ j ≠ j₀, block j x = block j y)
    (M : ∀ j, B j → Measure (β j))
    [∀ j b, IsProbabilityMeasure (M j b)]
    {ε δ : ℝ} (hε : 0 ≤ ε)
    (hM : ∀ j, ApproxDP (M j) (AdjB j) ε δ) :
    ApproxDP (fun x => Measure.pi (fun j => M j (block j x))) Adj ε δ := by
  intro x y hxy S hS
  rcases hpart x y hxy with hall | ⟨j₀, hj₀, hother⟩
  · have heq : (fun j => M j (block j x)) = (fun j => M j (block j y)) := by
      funext j; rw [hall j]
    dsimp only
    rw [heq]
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp ε) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hε)
    calc
      Measure.pi (fun j => M j (block j y)) S
        = 1 * Measure.pi (fun j => M j (block j y)) S := (one_mul _).symm
      _ ≤ ENNReal.ofReal (Real.exp ε) * Measure.pi (fun j => M j (block j y)) S := by gcongr
      _ ≤ ENNReal.ofReal (Real.exp ε) * Measure.pi (fun j => M j (block j y)) S +
            ENNReal.ofReal δ := le_self_add
  · cases m with
    | zero => exact j₀.elim0
    | succ m' =>
      let e := MeasurableEquiv.piFinSuccAbove β j₀
      have hmp_x := measurePreserving_piFinSuccAbove (fun j => M j (block j x)) j₀
      have hmp_y := measurePreserving_piFinSuccAbove (fun j => M j (block j y)) j₀
      let T : Set (β j₀ × (∀ k : Fin m', β (j₀.succAbove k))) := e.symm ⁻¹' S
      have hT : MeasurableSet T := e.symm.measurable hS
      have hSx : Measure.pi (fun j => M j (block j x)) S =
          ((M j₀ (block j₀ x)).prod (Measure.pi fun k => M (j₀.succAbove k) (block (j₀.succAbove k) x))) T := by
        rw [← hmp_x.map_eq, Measure.map_apply e.measurable hT]
        congr 1; ext z; simp [T]
      have hSy : Measure.pi (fun j => M j (block j y)) S =
          ((M j₀ (block j₀ y)).prod (Measure.pi fun k => M (j₀.succAbove k) (block (j₀.succAbove k) y))) T := by
        rw [← hmp_y.map_eq, Measure.map_apply e.measurable hT]
        congr 1; ext z; simp [T]
      have hrest :
          (fun k : Fin m' => M (j₀.succAbove k) (block (j₀.succAbove k) x)) =
          (fun k : Fin m' => M (j₀.succAbove k) (block (j₀.succAbove k) y)) := by
        funext k
        rw [hother (j₀.succAbove k) (Fin.succAbove_ne j₀ k)]
      rw [hSx, hSy, hrest, Measure.prod_apply hT, Measure.prod_apply hT]
      refine lintegral_le_of_measure_le_mul_add ENNReal.ofReal_ne_top (hM j₀ _ _ hj₀)
        (measurable_measure_prodMk_left hT) (fun b => ?_)
      exact (measure_mono (subset_univ _)).trans_eq measure_univ

end ParallelComposition

end DPTheory
