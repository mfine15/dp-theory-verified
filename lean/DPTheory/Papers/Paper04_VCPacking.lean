/-
Copyright (c) 2026 DPTheory Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DPTheory
public import Mathlib.Combinatorics.SetFamily.Shatter
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
meta import Lean.Util.CollectAxioms

/-!
# Paper 4: Universal Distributional Packing for Bounded-VC Classes (`DPTheory.Papers.Paper04_VCPacking`)

This module formalizes the core mathematical results of *Universal Distributional Packing for
Bounded-VC Classes* (`prob04_book.tex`) on top of `DPTheory` and Mathlib's `Finset.vcDim` /
Sauer–Shelah and Radon–Nikodym machinery, covering both finite discrete domains and general
measurable domains with unrestricted concept-class size:

1. **Core Finite-Domain Objects & Bridges to `DPTheory`**:
   * Probability distributions (`IsProbDist`, `pmfToDist`), hypothesis error (`conceptErr`),
     disagreement overlap (`disagreementOverlap`), pairwise `α`-conflict (`AlphaConflict`),
     VC dimension (`classVCDim` via Mathlib's `Finset.vcDim`), and a total-variation bridge
     to `DPTheory.tvFin` / `DPTheory.tvProb` (including exact equality when `c₁, c₂` disagree
     everywhere).
2. **Lemma 1 (`lem:conflict` — Exact Conflict Characterization, Finite & General Measurable Domains)**:
   * Exact infimum identity `⨅ h, (err_{D₁,c₁}(h) + err_{D₂,c₂}(h)) = Δ(D₁,c₁; D₂,c₂)` attained
     by `optimalHypothesis` (finite domains) and `measOptimalHypothesis` via Radon–Nikodym
     derivatives (arbitrary `[MeasurableSpace X]` and any `σ`-finite dominating measure `μ`,
     establishing independence of `μ`),
   * Sharp two-sided characterization `Δ > 2α → α-conflict → Δ > α` plus sharpness witnesses for
     both boundaries, general measurable TV bridge (`≤` and everywhere-disagreement `=`), and
     equivalence with disjointness of `α`-accurate hypothesis sets.
3. **Sauer–Shelah Growth & Single-Distribution Packing Lemma**:
   * Growth-function bound `Π_C(N) ≤ (e N / v)^v` derived directly from Mathlib's
     `Finset.card_le_card_shatterer` and `Finset.card_shatterer_le_sum_vcDim`,
   * Self-contained probabilistic single-distribution `δ`-packing bound
     `m ≤ ((4e / δ) * log (4e / δ))^v` (and its simpler polynomial weakening `(4e / δ)^(2v)`).
4. **Theorem 1a (`thm:packing-ub`), Proposition 1 (`prop:tight-ub`), & Measurable-Domain Reduction**:
   * Direct pivot-subtraction peeling `D_j ↦ (D_j - P)_+`,
   * Parametric peeling recursions for both the main-text schedule (`T = ⌈2/γ⌉`, `δ₀ = γ/(4T)`)
     and Appendix A's tightened schedule (`prop1_tight_peeling_bound`: `θ ∈ (0, 1/2]`,
     `T₀ = ⌊1/((1-θ)γ)⌋`, `δ₀ = θγ/T₀`, parametric in any single-distribution packing bound `K ≥ 2`),
   * Unconditional Universal Distributional Packing Upper Bound (`M ≤ 1` when `v = 0`, and
     `M ≤ exp (17 * (v / γ) * log (e / γ))` for all `v ≥ 1`, `γ ∈ (0, 1]`),
   * Uniform-in-`v` asymptotic Proposition 1(b) bound `log M ≤ (2 + o_{γ → 0⁺}(1)) * (v / γ) * log (1 / γ)`
     instantiating the parametric recursion at `θ = 1 / (1 + log (e / γ))` via the unsquared
     Sauer–Shelah packing estimate,
   * General measurable-domain lifting (`theorem1a_vc_zero_measurable`,
     `theorem1a_universal_packing_ub_measurable`, `prop1_asymptotic_const_two_measurable`) via
     finite realized label-profile coarsening for arbitrary `[MeasurableSpace X]` and unrestricted
     `C : Set (X → Bool)` with `HasVCDimLe C v`.
5. **Corollary 1 (`cor:barrier`), Fixed-Dataset DP Packing Lemmas, & Genuine DP-PAC Corollaries**:
   * Unique-decoding / integral packing barrier in any `PseudoMetricSpace` (for `r > 0`), both on
     finite domains and on general measurable domains over arbitrary (possibly infinite) parameter
     sets `P : Set M` via `metricPackingNumber P (2 * r)`,
   * Explicit separation between fixed-dataset DP packing inequalities
     (`fixed_dataset_packing_barrier_*`, using `ProbPureDP` / `ProbApproxDP`) and genuine DP-PAC
     learning (`IsPureDPPACLearner`, `IsApproxDPPACLearner` over i.i.d. `labeledSampleMeasure`),
     certified by a counterexample (`fixed_dataset_not_pac_counterexample`) with valid probability
     laws and ordinary parameters,
   * Genuine DP-PAC packing lower bounds (`dp_pac_packing_lower_bound_pureDP` / `_approxDP`) and
     quantitative `q > 1/2` postprocessing corollaries carrying `q * (1 - β)` through the bound,
     noting that Theorem 1a / Corollary 1 cap the packing size `|ι|` (not sample complexity in `ε`).
6. **Theorem 1b (`thm:packing-lb` — Matching Distributional Packing Lower Bound)**:
   * Complete binary tree root-to-leaf threshold construction giving `M = 2 ^ ⌊1 / γ⌋` at `v = 1`,
   * Product-tree + Gilbert–Varshamov code construction giving `M ≥ 2 ^ (v / (16 * γ))` for all
     `v ≥ 1` and `γ ∈ (0, 1/6]` with exact `classVCDim = v`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal BigOperators

namespace DPTheory.Paper04

/-! ### Section 1: Core Definitions on Finite Domains -/

section CoreDefs

variable {X : Type*} [Fintype X]

/-- A real-valued probability distribution on a finite domain `X`. -/
def IsProbDist (D : X → ℝ) : Prop :=
  (∀ x : X, 0 ≤ D x) ∧ ∑ x : X, D x = 1

/-- Convert a Mathlib `PMF X` on a finite domain into a real-valued distribution. -/
noncomputable def pmfToDist (p : PMF X) : X → ℝ :=
  fun x => (p x).toReal

lemma isProbDist_pmfToDist (p : PMF X) : IsProbDist (pmfToDist p) := by
  refine ⟨fun x => ENNReal.toReal_nonneg, ?_⟩
  have hsum : ∑ x : X, p x = 1 := by
    simpa [tsum_fintype] using p.tsum_coe
  have hne : ∀ x ∈ (Finset.univ : Finset X), p x ≠ ⊤ := fun x _ => p.apply_ne_top x
  calc
    ∑ x : X, (p x).toReal = (∑ x : X, p x).toReal := (ENNReal.toReal_sum hne).symm
    _ = (1 : ℝ≥0∞).toReal := by rw [hsum]
    _ = 1 := ENNReal.toReal_one

/-- Error of a binary hypothesis `h : X → Bool` with respect to weight function `D` and
target concept `c : X → Bool`: `err_{D,c}(h) = ∑_{x : h x ≠ c x} D x`. -/
def conceptErr (D : X → ℝ) (c h : X → Bool) : ℝ :=
  ∑ x : X, if h x ≠ c x then D x else 0

/-- Disagreement overlap between two weighted concepts `(D₁, c₁)` and `(D₂, c₂)`:
`Δ(D₁, c₁; D₂, c₂) = ∑_{x : c₁ x ≠ c₂ x} min (D₁ x) (D₂ x)`. -/
def disagreementOverlap (D₁ : X → ℝ) (c₁ : X → Bool) (D₂ : X → ℝ) (c₂ : X → Bool) : ℝ :=
  ∑ x : X, if c₁ x ≠ c₂ x then min (D₁ x) (D₂ x) else 0

/-- Two realizable tasks `(D₁, c₁)` and `(D₂, c₂)` `α`-conflict if no hypothesis `h : X → Bool`
simultaneously satisfies `err_{D₁,c₁}(h) ≤ α` and `err_{D₂,c₂}(h) ≤ α`. -/
def AlphaConflict (α : ℝ) (D₁ : X → ℝ) (c₁ : X → Bool) (D₂ : X → ℝ) (c₂ : X → Bool) : Prop :=
  ∀ h : X → Bool, ¬ (conceptErr D₁ c₁ h ≤ α ∧ conceptErr D₂ c₂ h ≤ α)

/-- The set of hypotheses achieving error at most `α` on task `(D, c)`. -/
def accurateHypotheses (α : ℝ) (D : X → ℝ) (c : X → Bool) : Set (X → Bool) :=
  {h : X → Bool | conceptErr D c h ≤ α}

/-- Support finset of a binary concept `c : X → Bool`. -/
def conceptSupport (c : X → Bool) : Finset X :=
  Finset.univ.filter (fun x => c x = true)

/-- Set family associated to a finite binary concept class `C`. -/
def conceptFamily [DecidableEq X] (C : Finset (X → Bool)) : Finset (Finset X) :=
  C.image conceptSupport

/-- Vapnik–Chervonenkis dimension of a finite binary concept class `C`, defined directly via
Mathlib's `Finset.vcDim`. -/
def classVCDim [DecidableEq X] (C : Finset (X → Bool)) : ℕ :=
  (conceptFamily C).vcDim

lemma mem_conceptSupport {c : X → Bool} {x : X} :
    x ∈ conceptSupport c ↔ c x = true := by
  simp [conceptSupport]

lemma conceptSupport_injective : Function.Injective (conceptSupport (X := X)) := by
  intro c₁ c₂ h
  funext x
  have hx := Finset.ext_iff.mp h x
  simp only [mem_conceptSupport] at hx
  cases hc1 : c₁ x <;> cases hc2 : c₂ x <;> simp_all

lemma shatters_conceptFamily_iff [DecidableEq X] {C : Finset (X → Bool)} {s : Finset X} :
    (conceptFamily C).Shatters s ↔
      ∀ t ⊆ s, ∃ c ∈ C, ∀ x ∈ s, c x = decide (x ∈ t) := by
  constructor
  · intro hs t ht
    obtain ⟨u, hu, hsu⟩ := hs ht
    rcases Finset.mem_image.mp hu with ⟨c, hcC, rfl⟩
    refine ⟨c, hcC, fun x hx => ?_⟩
    have hmem : x ∈ s ∩ conceptSupport c ↔ x ∈ t := by rw [hsu]
    simp only [Finset.mem_inter, hx, true_and, mem_conceptSupport] at hmem
    by_cases hxt : x ∈ t
    · simp [hxt, hmem.mpr hxt]
    · simp only [hxt, decide_false]
      cases hcx : c x with
      | false => rfl
      | true => exact absurd (hmem.mp hcx) hxt
  · intro h t ht
    obtain ⟨c, hcC, hc⟩ := h t ht
    refine ⟨conceptSupport c, Finset.mem_image.mpr ⟨c, hcC, rfl⟩, ?_⟩
    ext x
    simp only [Finset.mem_inter, mem_conceptSupport]
    constructor
    · rintro ⟨hxs, hcx⟩
      have := hc x hxs
      rw [hcx] at this
      exact of_decide_eq_true this.symm
    · intro hxt
      have hxs : x ∈ s := ht hxt
      exact ⟨hxs, by rw [hc x hxs]; exact decide_eq_true hxt⟩

lemma conceptErr_nonneg {D : X → ℝ} (hD : ∀ x, 0 ≤ D x) (c h : X → Bool) :
    0 ≤ conceptErr D c h := by
  unfold conceptErr
  exact Finset.sum_nonneg fun x _ => by split_ifs <;> [exact hD x; exact le_rfl]

lemma conceptErr_comm (D : X → ℝ) (c₁ c₂ : X → Bool) :
    conceptErr D c₁ c₂ = conceptErr D c₂ c₁ := by
  unfold conceptErr
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : c₂ x = c₁ x
  · simp [h]
  · have h' : c₁ x ≠ c₂ x := Ne.symm h
    simp [h, h']

lemma conceptErr_self (D : X → ℝ) (c : X → Bool) :
    conceptErr D c c = 0 := by
  simp [conceptErr]

lemma conceptErr_le_sum {D : X → ℝ} (hD : ∀ x, 0 ≤ D x) (c h : X → Bool) :
    conceptErr D c h ≤ ∑ x : X, D x := by
  unfold conceptErr
  refine Finset.sum_le_sum fun x _ => ?_
  split_ifs
  · exact le_rfl
  · exact hD x

lemma conceptErr_triangle {D : X → ℝ} (hD : ∀ x, 0 ≤ D x) (c₁ c₂ c₃ : X → Bool) :
    conceptErr D c₁ c₃ ≤ conceptErr D c₁ c₂ + conceptErr D c₂ c₃ := by
  unfold conceptErr
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases h13 : c₃ x ≠ c₁ x
  · by_cases h12 : c₂ x ≠ c₁ x
    · by_cases h23 : c₃ x ≠ c₂ x
      · simp [h13, h12, h23, hD x]
      · simp [h13, h12, h23]
    · push Not at h12
      have h23 : c₃ x ≠ c₂ x := by rw [h12]; exact h13
      simp [h13, h12]
  · simp only [h13, ↓reduceIte]
    split_ifs <;> linarith [hD x]

lemma conceptErr_smul (a : ℝ) (D : X → ℝ) (c h : X → Bool) :
    conceptErr (fun x => a * D x) c h = a * conceptErr D c h := by
  unfold conceptErr
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> ring

lemma disagreementOverlap_nonneg {D₁ D₂ : X → ℝ} (h₁ : ∀ x, 0 ≤ D₁ x) (h₂ : ∀ x, 0 ≤ D₂ x)
    (c₁ c₂ : X → Bool) : 0 ≤ disagreementOverlap D₁ c₁ D₂ c₂ := by
  unfold disagreementOverlap
  exact Finset.sum_nonneg fun x _ => by
    split_ifs
    · exact le_min (h₁ x) (h₂ x)
    · exact le_rfl

lemma disagreementOverlap_comm (D₁ : X → ℝ) (c₁ : X → Bool) (D₂ : X → ℝ) (c₂ : X → Bool) :
    disagreementOverlap D₁ c₁ D₂ c₂ = disagreementOverlap D₂ c₂ D₁ c₁ := by
  unfold disagreementOverlap
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : c₁ x = c₂ x
  · simp [h]
  · have h' : c₂ x ≠ c₁ x := Ne.symm h
    simp [h, h', min_comm]

lemma disagreementOverlap_le_sum_left {D₁ D₂ : X → ℝ} (h₁ : ∀ x, 0 ≤ D₁ x)
    (c₁ c₂ : X → Bool) :
    disagreementOverlap D₁ c₁ D₂ c₂ ≤ ∑ x : X, D₁ x := by
  unfold disagreementOverlap
  refine Finset.sum_le_sum fun x _ => ?_
  split_ifs
  · exact min_le_left _ _
  · exact h₁ x

lemma disagreementOverlap_le_sum_right {D₁ D₂ : X → ℝ} (h₂ : ∀ x, 0 ≤ D₂ x)
    (c₁ c₂ : X → Bool) :
    disagreementOverlap D₁ c₁ D₂ c₂ ≤ ∑ x : X, D₂ x := by
  rw [disagreementOverlap_comm]
  exact disagreementOverlap_le_sum_left h₂ c₂ c₁

lemma disagreementOverlap_same_dist (D : X → ℝ) (c₁ c₂ : X → Bool) :
    disagreementOverlap D c₁ D c₂ = conceptErr D c₁ c₂ := by
  unfold disagreementOverlap conceptErr
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : c₁ x = c₂ x
  · simp [h]
  · have h' : c₂ x ≠ c₁ x := Ne.symm h
    simp [h, h']

/-- Bridge to `DPTheory.tvFin`: for any two probability distributions `D₁, D₂` on `X`,
`Δ(D₁, c₁; D₂, c₂) ≤ 1 - tvFin D₁ D₂`. -/
lemma disagreementOverlap_le_one_sub_tvFin {D₁ D₂ : X → ℝ}
    (h₁ : IsProbDist D₁) (h₂ : IsProbDist D₂) (c₁ c₂ : X → Bool) :
    disagreementOverlap D₁ c₁ D₂ c₂ ≤ 1 - DPTheory.tvFin D₁ D₂ := by
  have hmin : ∀ a b : ℝ, min a b = (a + b - |a - b|) / 2 := fun a b => by
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab, abs_of_nonpos (sub_nonpos.mpr hab)]; ring
    · rw [min_eq_right hba, abs_of_nonneg (sub_nonneg.mpr hba)]; ring
  have hle : disagreementOverlap D₁ c₁ D₂ c₂ ≤ ∑ x : X, min (D₁ x) (D₂ x) := by
    unfold disagreementOverlap
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs
    · exact le_rfl
    · exact le_min (h₁.1 x) (h₂.1 x)
  have hsum_min : ∑ x : X, min (D₁ x) (D₂ x) = 1 - DPTheory.tvFin D₁ D₂ := by
    simp_rw [hmin]
    unfold DPTheory.tvFin
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib, h₁.2, h₂.2]
    ring
  linarith

/-- Everywhere-disagreement equality for `DPTheory.tvFin`: when `c₁ x ≠ c₂ x` for all `x`,
`Δ(D₁, c₁; D₂, c₂) = 1 - tvFin D₁ D₂`. -/
lemma disagreementOverlap_eq_one_sub_tvFin_of_ne {D₁ D₂ : X → ℝ}
    (h₁ : IsProbDist D₁) (h₂ : IsProbDist D₂) {c₁ c₂ : X → Bool}
    (hne : ∀ x : X, c₁ x ≠ c₂ x) :
    disagreementOverlap D₁ c₁ D₂ c₂ = 1 - DPTheory.tvFin D₁ D₂ := by
  have hmin : ∀ a b : ℝ, min a b = (a + b - |a - b|) / 2 := fun a b => by
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab, abs_of_nonpos (sub_nonpos.mpr hab)]; ring
    · rw [min_eq_right hba, abs_of_nonneg (sub_nonneg.mpr hba)]; ring
  have heq : disagreementOverlap D₁ c₁ D₂ c₂ = ∑ x : X, min (D₁ x) (D₂ x) := by
    unfold disagreementOverlap
    refine Finset.sum_congr rfl fun x _ => by simp [hne x]
  rw [heq]
  simp_rw [hmin]
  unfold DPTheory.tvFin
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib, h₁.2, h₂.2]
  ring

/-- Bridge to `DPTheory.tvProb`: for `PMF`s `p, q` on a finite domain,
`Δ(pmfToDist p, c₁; pmfToDist q, c₂) ≤ 1 - tvProb p.toMeasure q.toMeasure`. -/
lemma disagreementOverlap_pmf_le_one_sub_tvProb [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (p q : PMF X) (c₁ c₂ : X → Bool) :
    disagreementOverlap (pmfToDist p) c₁ (pmfToDist q) c₂ ≤
      1 - DPTheory.tvProb p.toMeasure q.toMeasure := by
  have h1 := disagreementOverlap_le_one_sub_tvFin
    (isProbDist_pmfToDist p) (isProbDist_pmfToDist q) c₁ c₂
  have htv : DPTheory.tvProb p.toMeasure q.toMeasure = DPTheory.tvFin (pmfToDist p) (pmfToDist q) := by
    rw [DPTheory.tvProb_pmf_eq_tvPMF]
    unfold DPTheory.tvPMF DPTheory.tvFin pmfToDist
    rfl
  linarith

/-- Everywhere-disagreement equality for `DPTheory.tvProb` on finite `PMF`s:
when `c₁ x ≠ c₂ x` for all `x`,
`Δ(pmfToDist p, c₁; pmfToDist q, c₂) = 1 - tvProb p.toMeasure q.toMeasure`. -/
lemma disagreementOverlap_pmf_eq_one_sub_tvProb_of_ne [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (p q : PMF X) {c₁ c₂ : X → Bool} (hne : ∀ x : X, c₁ x ≠ c₂ x) :
    disagreementOverlap (pmfToDist p) c₁ (pmfToDist q) c₂ =
      1 - DPTheory.tvProb p.toMeasure q.toMeasure := by
  have h1 := disagreementOverlap_eq_one_sub_tvFin_of_ne
    (isProbDist_pmfToDist p) (isProbDist_pmfToDist q) hne
  have htv : DPTheory.tvProb p.toMeasure q.toMeasure = DPTheory.tvFin (pmfToDist p) (pmfToDist q) := by
    rw [DPTheory.tvProb_pmf_eq_tvPMF]
    unfold DPTheory.tvPMF DPTheory.tvFin pmfToDist
    rfl
  linarith

end CoreDefs

/-! ### Section 2: Lemma 1 — Exact Conflict Characterization (`lem:conflict`) -/

section Lemma1

variable {X : Type*} [Fintype X]

/-- Pointwise Bayes-optimal hypothesis minimizing `err_{D₁,c₁}(h) + err_{D₂,c₂}(h)`. -/
noncomputable def optimalHypothesis (D₁ : X → ℝ) (c₁ : X → Bool)
    (D₂ : X → ℝ) (c₂ : X → Bool) : X → Bool :=
  fun x => if c₁ x = c₂ x then c₁ x else if D₂ x ≤ D₁ x then c₁ x else c₂ x

/-- Lower bound: for every hypothesis `h`, `Δ(D₁,c₁; D₂,c₂) ≤ err_{D₁,c₁}(h) + err_{D₂,c₂}(h)`. -/
lemma disagreementOverlap_le_err_add {D₁ D₂ : X → ℝ} (h₁ : ∀ x, 0 ≤ D₁ x) (h₂ : ∀ x, 0 ≤ D₂ x)
    (c₁ c₂ h : X → Bool) :
    disagreementOverlap D₁ c₁ D₂ c₂ ≤ conceptErr D₁ c₁ h + conceptErr D₂ c₂ h := by
  unfold disagreementOverlap conceptErr
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  cases c₁ x <;> cases c₂ x <;> cases h x <;>
    simp <;>
    linarith [h₁ x, h₂ x, min_le_left (D₁ x) (D₂ x), min_le_right (D₁ x) (D₂ x)]

/-- Attainment: `optimalHypothesis` achieves exact equality `err₁ + err₂ = Δ`. -/
lemma err_add_optimalHypothesis (D₁ : X → ℝ) (c₁ : X → Bool) (D₂ : X → ℝ) (c₂ : X → Bool) :
    conceptErr D₁ c₁ (optimalHypothesis D₁ c₁ D₂ c₂) +
      conceptErr D₂ c₂ (optimalHypothesis D₁ c₁ D₂ c₂) =
      disagreementOverlap D₁ c₁ D₂ c₂ := by
  unfold conceptErr disagreementOverlap optimalHypothesis
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h12 : c₁ x = c₂ x
  · simp [h12]
  · by_cases hD : D₂ x ≤ D₁ x
    · simp [h12, hD]
    · have hD' : D₁ x ≤ D₂ x := le_of_not_ge hD
      have h21 : c₂ x ≠ c₁ x := Ne.symm h12
      simp [h12, hD, h21, min_eq_left hD']

/-- **Lemma 1 (Exact Infimum Identity)**:
`⨅ h : X → Bool, (err_{D₁,c₁}(h) + err_{D₂,c₂}(h)) = Δ(D₁,c₁; D₂,c₂)`. -/
theorem lemma1_iInf_err_add_eq_disagreementOverlap {D₁ D₂ : X → ℝ}
    (h₁ : ∀ x, 0 ≤ D₁ x) (h₂ : ∀ x, 0 ≤ D₂ x) (c₁ c₂ : X → Bool) :
    (⨅ h : X → Bool, (conceptErr D₁ c₁ h + conceptErr D₂ c₂ h)) =
      disagreementOverlap D₁ c₁ D₂ c₂ := by
  apply le_antisymm
  · have hbdd : BddBelow (Set.range fun h : X → Bool => conceptErr D₁ c₁ h + conceptErr D₂ c₂ h) :=
      ⟨disagreementOverlap D₁ c₁ D₂ c₂, by
        rintro _ ⟨h, rfl⟩
        exact disagreementOverlap_le_err_add h₁ h₂ c₁ c₂ h⟩
    calc
      (⨅ h : X → Bool, (conceptErr D₁ c₁ h + conceptErr D₂ c₂ h))
        ≤ conceptErr D₁ c₁ (optimalHypothesis D₁ c₁ D₂ c₂) +
            conceptErr D₂ c₂ (optimalHypothesis D₁ c₁ D₂ c₂) :=
          ciInf_le hbdd (optimalHypothesis D₁ c₁ D₂ c₂)
      _ = disagreementOverlap D₁ c₁ D₂ c₂ := err_add_optimalHypothesis D₁ c₁ D₂ c₂
  · exact le_ciInf fun h => disagreementOverlap_le_err_add h₁ h₂ c₁ c₂ h

/-- **Lemma 1 (Sufficient Condition)**: `Δ(D₁,c₁; D₂,c₂) > 2α → α`-conflict. -/
theorem lemma1_alphaConflict_of_two_mul_lt_overlap {α : ℝ} {D₁ D₂ : X → ℝ}
    (h₁ : ∀ x, 0 ≤ D₁ x) (h₂ : ∀ x, 0 ≤ D₂ x) {c₁ c₂ : X → Bool}
    (hΔ : 2 * α < disagreementOverlap D₁ c₁ D₂ c₂) :
    AlphaConflict α D₁ c₁ D₂ c₂ := by
  intro h ⟨he₁, he₂⟩
  have hle := disagreementOverlap_le_err_add h₁ h₂ c₁ c₂ h
  linarith

/-- **Lemma 1 (Necessary Condition)**: `α`-conflict `→ Δ(D₁,c₁; D₂,c₂) > α`. -/
theorem lemma1_alpha_lt_overlap_of_alphaConflict {α : ℝ} {D₁ D₂ : X → ℝ}
    (h₁ : ∀ x, 0 ≤ D₁ x) (h₂ : ∀ x, 0 ≤ D₂ x) {c₁ c₂ : X → Bool}
    (hconf : AlphaConflict α D₁ c₁ D₂ c₂) :
    α < disagreementOverlap D₁ c₁ D₂ c₂ := by
  by_contra hle
  push Not at hle
  let hstar := optimalHypothesis D₁ c₁ D₂ c₂
  have hsum : conceptErr D₁ c₁ hstar + conceptErr D₂ c₂ hstar =
      disagreementOverlap D₁ c₁ D₂ c₂ := err_add_optimalHypothesis D₁ c₁ D₂ c₂
  have hn1 : 0 ≤ conceptErr D₁ c₁ hstar := conceptErr_nonneg h₁ c₁ hstar
  have hn2 : 0 ≤ conceptErr D₂ c₂ hstar := conceptErr_nonneg h₂ c₂ hstar
  exact hconf hstar ⟨by linarith, by linarith⟩

/-- **Lemma 1 (Disjoint Learner Accuracy Events)**:
Pairwise `α`-conflict is equivalent to disjointness of the `α`-accurate hypothesis sets. -/
theorem alphaConflict_iff_disjoint_accurate {α : ℝ} (D₁ : X → ℝ) (c₁ : X → Bool)
    (D₂ : X → ℝ) (c₂ : X → Bool) :
    AlphaConflict α D₁ c₁ D₂ c₂ ↔
      Disjoint (accurateHypotheses α D₁ c₁) (accurateHypotheses α D₂ c₂) := by
  constructor
  · intro hconf
    rw [Set.disjoint_left]
    intro h h1 h2
    exact hconf h ⟨h1, h2⟩
  · intro hdisj h ⟨h1, h2⟩
    exact Set.disjoint_left.mp hdisj h1 h2

/-- Disagreement overlap `> 2α` implies disjoint `α`-accurate hypothesis sets. -/
theorem disjoint_accurate_of_two_mul_lt_overlap {α : ℝ} {D₁ D₂ : X → ℝ}
    (h₁ : ∀ x, 0 ≤ D₁ x) (h₂ : ∀ x, 0 ≤ D₂ x) {c₁ c₂ : X → Bool}
    (hΔ : 2 * α < disagreementOverlap D₁ c₁ D₂ c₂) :
    Disjoint (accurateHypotheses α D₁ c₁) (accurateHypotheses α D₂ c₂) :=
  (alphaConflict_iff_disjoint_accurate D₁ c₁ D₂ c₂).mp
    (lemma1_alphaConflict_of_two_mul_lt_overlap h₁ h₂ hΔ)

/-- **Lemma 1 (Sharpness of `Δ > 2α`)**: for every `α ∈ (0, 1/2)`, there exist probability
distributions on `Fin 3` with `Δ = 2α` and no `α`-conflict. -/
theorem lemma1_sharp_upper {α : ℝ} (hα0 : 0 < α) (hαhalf : α < 1 / 2) :
    ∃ (D₁ D₂ : Fin 3 → ℝ) (c₁ c₂ : Fin 3 → Bool),
      IsProbDist D₁ ∧ IsProbDist D₂ ∧
      disagreementOverlap D₁ c₁ D₂ c₂ = 2 * α ∧
      ¬ AlphaConflict α D₁ c₁ D₂ c₂ := by
  let D : Fin 3 → ℝ := ![α, α, 1 - 2 * α]
  let c₁ : Fin 3 → Bool := ![true, true, true]
  let c₂ : Fin 3 → Bool := ![false, false, true]
  let h : Fin 3 → Bool := ![true, false, true]
  refine ⟨D, D, c₁, c₂, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> simp [D] <;> linarith
    · simp [D, Fin.sum_univ_three]; ring
  · refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> simp [D] <;> linarith
    · simp [D, Fin.sum_univ_three]; ring
  · simp [disagreementOverlap, D, c₁, c₂, Fin.sum_univ_three]; ring
  · intro hconf
    apply hconf h
    constructor
    · simp [conceptErr, D, c₁, h, Fin.sum_univ_three]
    · simp [conceptErr, D, c₂, h, Fin.sum_univ_three]

/-- **Lemma 1 (Sharpness of `Δ > α`)**: for every `α > 0` and `η > 0` with `α + η ≤ 1`
(in particular for `α ∈ (0, 1/2)` and `η ∈ (0, α]` as in Lemma 1 of the paper),
there exist probability distributions on `Fin 2` that `α`-conflict with `Δ = α + η`. -/
theorem lemma1_sharp_lower {α η : ℝ} (hα0 : 0 < α) (hη0 : 0 < η) (hsum : α + η ≤ 1) :
    ∃ (D₁ D₂ : Fin 2 → ℝ) (c₁ c₂ : Fin 2 → Bool),
      IsProbDist D₁ ∧ IsProbDist D₂ ∧
      disagreementOverlap D₁ c₁ D₂ c₂ = α + η ∧
      AlphaConflict α D₁ c₁ D₂ c₂ := by
  let D : Fin 2 → ℝ := ![α + η, 1 - (α + η)]
  let c₁ : Fin 2 → Bool := ![true, true]
  let c₂ : Fin 2 → Bool := ![false, true]
  refine ⟨D, D, c₁, c₂, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> simp [D] <;> linarith
    · simp [D, Fin.sum_univ_two]
  · refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> simp [D] <;> linarith
    · simp [D, Fin.sum_univ_two]
  · simp [disagreementOverlap, D, c₁, c₂, Fin.sum_univ_two]
  · intro h ⟨he₁, he₂⟩
    cases h0 : h 0 <;> cases h1 : h 1
    · simp [conceptErr, Fin.sum_univ_two, h0, h1, c₁, D] at he₁; linarith
    · simp [conceptErr, Fin.sum_univ_two, h0, h1, c₁, D] at he₁; linarith
    · simp [conceptErr, Fin.sum_univ_two, h0, h1, c₂, D] at he₂; linarith
    · simp [conceptErr, Fin.sum_univ_two, h0, h1, c₂, D] at he₂; linarith

end Lemma1

/-! ### Section 3: Sauer–Shelah Growth Function & Single-Distribution Packing Lemma -/

section SauerShelahPacking

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Classical Sauer–Shelah–Perles binomial-sum upper bound:
for `1 ≤ v ≤ N`, `∑_{k=0}^v C(N, k) ≤ (e * N / v)^v`. -/
theorem sum_choose_le_exp_div_pow {v N : ℕ} (hv : 1 ≤ v) (hvN : v ≤ N) :
    (∑ k ∈ Finset.Iic v, (N.choose k : ℝ)) ≤ (Real.exp 1 * (N : ℝ) / (v : ℝ)) ^ v := by
  have hvpos : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  set p : ℝ := (v : ℝ) / (N : ℝ)
  have hp_pos : 0 < p := div_pos hvpos hNpos
  have hp_le_one : p ≤ 1 := (div_le_one hNpos).mpr (Nat.cast_le.mpr hvN)
  have h1 : p ^ v * ∑ k ∈ Finset.Iic v, (N.choose k : ℝ) ≤
      ∑ k ∈ Finset.Iic v, (N.choose k : ℝ) * p ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [Finset.mem_Iic] at hk
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp_pos.le hp_le_one hk)
      (Nat.cast_nonneg _)
  have h2 : ∑ k ∈ Finset.Iic v, (N.choose k : ℝ) * p ^ k ≤
      ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * p ^ k := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ =>
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp_pos.le k))
    intro k hk
    rw [Finset.mem_Iic] at hk
    rw [Finset.mem_range]
    omega
  have hbinom : ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * p ^ k = (1 + p) ^ N := by
    rw [add_comm (1 : ℝ) p, add_pow]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hexp : (1 + p) ^ N ≤ Real.exp (v : ℝ) := by
    calc
      (1 + p) ^ N ≤ (Real.exp p) ^ N :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp p]) N
      _ = Real.exp ((N : ℝ) * p) := by rw [← Real.exp_natCast_mul]
      _ = Real.exp (v : ℝ) := by
        congr 1
        simp only [p]
        field_simp
  have hprod : p ^ v * ∑ k ∈ Finset.Iic v, (N.choose k : ℝ) ≤ (Real.exp 1) ^ v := by
    calc
      p ^ v * ∑ k ∈ Finset.Iic v, (N.choose k : ℝ)
        ≤ Real.exp (v : ℝ) := h1.trans (h2.trans (hbinom.symm ▸ hexp))
      _ = (Real.exp 1) ^ v := by rw [← Real.exp_natCast_mul, mul_one]
  have hpv_pos : 0 < p ^ v := pow_pos hp_pos v
  calc
    ∑ k ∈ Finset.Iic v, (N.choose k : ℝ)
      ≤ (Real.exp 1) ^ v / p ^ v := (le_div_iff₀ hpv_pos).mpr (by linarith)
    _ = (Real.exp 1 / p) ^ v := (div_pow _ _ _).symm
    _ = (Real.exp 1 * (N : ℝ) / (v : ℝ)) ^ v := by
        congr 1
        simp only [p]
        field_simp

/-- **Sauer–Shelah–Perles Growth Function Bound**:
for any concept class `C` with `classVCDim C ≤ v` (`1 ≤ v ≤ N`) and any tuple `xs : Fin N → X`,
the number of distinct restrictions of `C` to `xs` is at most `(e * N / v)^v`. -/
theorem growth_bound_of_vcDim {C : Finset (X → Bool)} {v N : ℕ}
    (hvc : classVCDim C ≤ v) (hv : 1 ≤ v) (hvN : v ≤ N) (xs : Fin N → X) :
    ((C.image (fun c => fun i : Fin N => c (xs i))).card : ℝ) ≤
      (Real.exp 1 * (N : ℝ) / (v : ℝ)) ^ v := by
  let trace : (X → Bool) → Finset (Fin N) := fun c => Finset.univ.filter (fun i => c (xs i) = true)
  let 𝒜 : Finset (Finset (Fin N)) := C.image trace
  have hcard_eq : (C.image (fun c => fun i : Fin N => c (xs i))).card = 𝒜.card := by
    let φ : (Fin N → Bool) → Finset (Fin N) := fun f => Finset.univ.filter (fun i => f i = true)
    have hφ_inj : Function.Injective φ := by
      intro f₁ f₂ h
      funext i
      have hi := Finset.ext_iff.mp h i
      simp only [φ, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      cases h1 : f₁ i <;> cases h2 : f₂ i <;> simp_all
    have h𝒜 : 𝒜 = (C.image (fun c => fun i : Fin N => c (xs i))).image φ := by
      rw [Finset.image_image]
      rfl
    rw [h𝒜, Finset.card_image_of_injective _ hφ_inj]
  have hvc_le : 𝒜.vcDim ≤ classVCDim C := by
    unfold Finset.vcDim
    rw [Finset.sup_le_iff]
    intro S hS
    rw [Finset.mem_shatterer] at hS
    have hinj : Set.InjOn xs (S : Set (Fin N)) := by
      intro i hi j hj hxs_eq
      by_contra hne
      obtain ⟨u, hu𝒜, hSu⟩ := hS (Finset.singleton_subset_iff.mpr hi)
      rcases Finset.mem_image.mp hu𝒜 with ⟨c, _, rfl⟩
      have hi_mem : i ∈ S ∩ trace c := by rw [hSu]; exact Finset.mem_singleton_self i
      have hj_not : j ∉ S ∩ trace c := by rw [hSu]; simp [Ne.symm hne]
      simp only [Finset.mem_inter, trace, Finset.mem_filter, Finset.mem_univ, true_and] at hi_mem hj_not
      exact hj_not ⟨hj, by rw [← hxs_eq]; exact hi_mem.2⟩
    have hshat : (conceptFamily C).Shatters (S.image xs) := by
      rw [shatters_conceptFamily_iff]
      intro T hT
      let T' : Finset (Fin N) := S.filter (fun i => xs i ∈ T)
      obtain ⟨u, hu𝒜, hSu⟩ := hS (Finset.filter_subset (fun i => xs i ∈ T) S)
      rcases Finset.mem_image.mp hu𝒜 with ⟨c, hcC, rfl⟩
      refine ⟨c, hcC, fun x hx => ?_⟩
      rcases Finset.mem_image.mp hx with ⟨i, hiS, rfl⟩
      have hiff : i ∈ S ∩ trace c ↔ i ∈ T' := by rw [hSu]
      simp only [Finset.mem_inter, hiS, true_and, trace, T', Finset.mem_filter,
        Finset.mem_univ] at hiff
      by_cases hmem : xs i ∈ T
      · simp [hmem, hiff.mpr hmem]
      · simp only [hmem, decide_false]
        cases hc : c (xs i) with
        | false => rfl
        | true => exact absurd (hiff.mp hc) hmem
    have hcard_img : (S.image xs).card = S.card := Finset.card_image_of_injOn hinj
    rw [← hcard_img]
    exact hshat.card_le_vcDim
  have hss1 : 𝒜.card ≤ 𝒜.shatterer.card := Finset.card_le_card_shatterer 𝒜
  have hss2 : 𝒜.shatterer.card ≤ ∑ k ∈ Finset.Iic 𝒜.vcDim, (Fintype.card (Fin N)).choose k :=
    Finset.card_shatterer_le_sum_vcDim (𝒜 := 𝒜)
  have hss3 : ∑ k ∈ Finset.Iic 𝒜.vcDim, N.choose k ≤ ∑ k ∈ Finset.Iic v, N.choose k := by
    refine Finset.sum_le_sum_of_subset ?_
    intro k hk
    rw [Finset.mem_Iic] at hk ⊢
    omega
  have hnat : 𝒜.card ≤ ∑ k ∈ Finset.Iic v, N.choose k := by
    simpa [Fintype.card_fin] using hss1.trans (hss2.trans (by simpa [Fintype.card_fin] using hss3))
  rw [hcard_eq]
  calc
    (𝒜.card : ℝ) ≤ ((∑ k ∈ Finset.Iic v, N.choose k : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    _ = ∑ k ∈ Finset.Iic v, (N.choose k : ℝ) := by push_cast; rfl
    _ ≤ (Real.exp 1 * (N : ℝ) / (v : ℝ)) ^ v := sum_choose_le_exp_div_pow hv hvN

/-- Probabilistic separation step: if a finite concept family `F` is strictly `δ`-separated under
a probability distribution `P` and `(|F| * (|F| - 1) / 2) * (1 - δ)^N ≤ 1`, then some sample
`xs : Fin N → X` separates all concepts in `F`. -/
lemma exists_separating_sample_of_packing {P : X → ℝ} (hP : IsProbDist P)
    {F : Finset (X → Bool)} {δ : ℝ}
    (hsep : ∀ h₁ ∈ F, ∀ h₂ ∈ F, h₁ ≠ h₂ → δ < conceptErr P h₁ h₂)
    {N : ℕ} (hN : 1 ≤ N) (hF2 : 2 ≤ F.card)
    (hbound : (F.card : ℝ) * ((F.card : ℝ) - 1) / 2 * (1 - δ) ^ N ≤ 1) :
    ∃ xs : Fin N → X, Set.InjOn (fun c => fun i : Fin N => c (xs i)) (F : Set (X → Bool)) := by
  let W : (Fin N → X) → ℝ := fun xs => ∏ i : Fin N, P (xs i)
  have hW_nonneg : ∀ xs, 0 ≤ W xs := fun xs => Finset.prod_nonneg fun i _ => hP.1 (xs i)
  have hW_sum : ∑ xs : Fin N → X, W xs = 1 := by
    calc
      ∑ xs : Fin N → X, ∏ i : Fin N, P (xs i)
        = ∏ _i : Fin N, ∑ x : X, P x := (Fintype.prod_sum fun _ x => P x).symm
      _ = ∏ _i : Fin N, (1 : ℝ) := by simp [hP.2]
      _ = 1 := by simp
  let bad : Finset (Fin N → X) :=
    Finset.univ.filter fun xs =>
      ∃ h₁ ∈ F, ∃ h₂ ∈ F, h₁ ≠ h₂ ∧ ∀ i : Fin N, h₁ (xs i) = h₂ (xs i)
  have hpair_lt : ∀ p ∈ F.offDiag,
      (∑ xs : Fin N → X, if (∀ i : Fin N, p.1 (xs i) = p.2 (xs i)) then W xs else 0) <
        (1 - δ) ^ N := by
    intro p hp
    rw [Finset.mem_offDiag] at hp
    rcases hp with ⟨h1F, h2F, hne⟩
    have hprod_eq :
        (∑ xs : Fin N → X, if (∀ i : Fin N, p.1 (xs i) = p.2 (xs i)) then W xs else 0) =
          (∑ x : X, if p.1 x = p.2 x then P x else 0) ^ N := by
      have hterm : ∀ xs : Fin N → X,
          (if (∀ i : Fin N, p.1 (xs i) = p.2 (xs i)) then W xs else 0) =
            ∏ i : Fin N, (if p.1 (xs i) = p.2 (xs i) then P (xs i) else 0) := by
        intro xs
        by_cases hall : ∀ i : Fin N, p.1 (xs i) = p.2 (xs i)
        · simp [hall, W]
        · simp only [hall, ↓reduceIte]
          push Not at hall
          rcases hall with ⟨i₀, hi₀⟩
          symm
          exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
      simp_rw [hterm]
      rw [← Fintype.prod_sum (fun (_ : Fin N) (x : X) => if p.1 x = p.2 x then P x else 0)]
      simp
    have hagree_eq : (∑ x : X, if p.1 x = p.2 x then P x else 0) = 1 - conceptErr P p.1 p.2 := by
      have hsplit : ∑ x : X, P x =
          (∑ x : X, if p.1 x = p.2 x then P x else 0) + conceptErr P p.1 p.2 := by
        unfold conceptErr
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases h : p.1 x = p.2 x
        · simp [h]
        · have h' : p.2 x ≠ p.1 x := Ne.symm h
          simp [h, h']
      linarith [hP.2]
    rw [hprod_eq, hagree_eq]
    have herr_gt : δ < conceptErr P p.1 p.2 := hsep p.1 h1F p.2 h2F hne
    have hnonneg : 0 ≤ 1 - conceptErr P p.1 p.2 := by
      linarith [conceptErr_le_sum hP.1 p.1 p.2, hP.2]
    exact pow_lt_pow_left₀ (by linarith) hnonneg (by omega)
  have hoff_ne : F.offDiag.Nonempty := by
    have hcard_pos : 0 < F.offDiag.card := by
      rw [Finset.offDiag_card]
      have hlt : F.card < F.card * F.card := by nlinarith
      omega
    exact Finset.card_pos.mp hcard_pos
  have hsum_bad_le : 2 * ∑ xs ∈ bad, W xs ≤
      ∑ p ∈ F.offDiag, ∑ xs : Fin N → X,
        if (∀ i : Fin N, p.1 (xs i) = p.2 (xs i)) then W xs else 0 := by
    rw [Finset.sum_comm]
    have hlhs : 2 * ∑ xs ∈ bad, W xs =
        ∑ xs : Fin N → X, if xs ∈ bad then 2 * W xs else 0 := by
      rw [Finset.mul_sum, ← Finset.sum_filter]
      congr 1
      ext xs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hlhs]
    refine Finset.sum_le_sum fun xs _ => ?_
    by_cases hxs : xs ∈ bad
    · simp only [hxs, ↓reduceIte]
      simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hxs
      rcases hxs with ⟨h₁, h1F, h₂, h2F, hne, hall⟩
      let S₂ : Finset ((X → Bool) × (X → Bool)) := {(h₁, h₂), (h₂, h₁)}
      have hS₂_sub : S₂ ⊆ F.offDiag := by
        intro p hp
        simp only [S₂, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact Finset.mem_offDiag.mpr ⟨h1F, h2F, hne⟩
        · exact Finset.mem_offDiag.mpr ⟨h2F, h1F, Ne.symm hne⟩
      have hne_pair : (h₁, h₂) ≠ (h₂, h₁) := fun h => hne (congrArg Prod.fst h)
      calc
        2 * W xs = ∑ p ∈ S₂, (if (∀ i : Fin N, p.1 (xs i) = p.2 (xs i)) then W xs else 0) := by
          rw [Finset.sum_pair hne_pair]
          have hall' : ∀ i : Fin N, h₂ (xs i) = h₁ (xs i) := fun i => (hall i).symm
          rw [ite_eq_left_iff.mpr fun h => absurd hall h,
            ite_eq_left_iff.mpr fun h => absurd hall' h]
          ring
        _ ≤ ∑ p ∈ F.offDiag, if (∀ i : Fin N, p.1 (xs i) = p.2 (xs i)) then W xs else 0 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hS₂_sub fun p _ _ => ?_
          split_ifs
          · exact hW_nonneg xs
          · exact le_rfl
    · simp only [hxs, ↓reduceIte]
      exact Finset.sum_nonneg fun p _ => by split_ifs <;> [exact hW_nonneg xs; exact le_rfl]
  have hoff_card : (F.offDiag.card : ℝ) = (F.card : ℝ) * ((F.card : ℝ) - 1) := by
    rw [Finset.offDiag_card]
    have h1 : F.card ≤ F.card * F.card := Nat.le_mul_self F.card
    rw [Nat.cast_sub h1, Nat.cast_mul]
    ring
  have hstrict : 2 * ∑ xs ∈ bad, W xs < 2 := by
    calc
      2 * ∑ xs ∈ bad, W xs
        ≤ ∑ p ∈ F.offDiag, ∑ xs : Fin N → X,
            if (∀ i : Fin N, p.1 (xs i) = p.2 (xs i)) then W xs else 0 := hsum_bad_le
      _ < ∑ _p ∈ F.offDiag, (1 - δ) ^ N := Finset.sum_lt_sum_of_nonempty hoff_ne hpair_lt
      _ = (F.offDiag.card : ℝ) * (1 - δ) ^ N := by simp
      _ = (F.card : ℝ) * ((F.card : ℝ) - 1) * (1 - δ) ^ N := by rw [hoff_card]
      _ ≤ 2 := by linarith
  have hbad_lt : ∑ xs ∈ bad, W xs < ∑ xs : Fin N → X, W xs := by linarith
  have hnot_univ : bad ≠ Finset.univ := fun h => by rw [h] at hbad_lt; exact lt_irrefl _ hbad_lt
  have hcompl_ne : (Finset.univ \ bad).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hemp
    apply hnot_univ
    ext xs
    simp only [Finset.mem_univ, iff_true]
    by_contra hnb
    have : xs ∈ Finset.univ \ bad := Finset.mem_sdiff.mpr ⟨Finset.mem_univ xs, hnb⟩
    rw [hemp] at this
    exact Finset.notMem_empty xs this
  rcases hcompl_ne with ⟨xs, hxs⟩
  rw [Finset.mem_sdiff] at hxs
  refine ⟨xs, fun h₁ h1F h₂ h2F heq => ?_⟩
  by_contra hne
  apply hxs.2
  simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨h₁, h1F, h₂, h2F, hne, fun i => congrFun heq i⟩

/-- **Sauer–Shelah Single-Distribution Packing Lemma**:
any strictly `δ`-separated subset `F ⊆ C` under a single probability distribution `P` on a finite
domain `X` with `classVCDim C ≤ v` (`v ≥ 1`, `δ ∈ (0, 1]`) satisfies
`|F| ≤ ((4e / δ) * log (4e / δ))^v`. -/
theorem sauer_shelah_single_dist_packing {P : X → ℝ} (hP : IsProbDist P)
    {C F : Finset (X → Bool)} (hFC : F ⊆ C) {v : ℕ} (hvc : classVCDim C ≤ v) (hv : 1 ≤ v)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hsep : ∀ h₁ ∈ F, ∀ h₂ ∈ F, h₁ ≠ h₂ → δ < conceptErr P h₁ h₂) :
    (F.card : ℝ) ≤ (4 * Real.exp 1 / δ * Real.log (4 * Real.exp 1 / δ)) ^ v := by
  have he_gt_one : (1 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
    linarith
  have hB2_ge : 4 * Real.exp 1 ≤ 4 * Real.exp 1 / δ := by
    exact le_div_iff₀ hδ0 |>.mpr (by nlinarith)
  have hlog_ge_one : 1 ≤ Real.log (4 * Real.exp 1 / δ) := by
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (4 * Real.exp 1 / δ) := Real.log_le_log (Real.exp_pos 1) (by linarith)
  have hbase_ge_e : Real.exp 1 ≤ 4 * Real.exp 1 / δ * Real.log (4 * Real.exp 1 / δ) := by
    nlinarith
  by_cases hF2 : F.card < 2
  · have hF_le_one : (F.card : ℝ) ≤ 1 := by exact_mod_cast (show F.card ≤ 1 by omega)
    have hpow_ge_one : (1 : ℝ) ≤ (4 * Real.exp 1 / δ * Real.log (4 * Real.exp 1 / δ)) ^ v :=
      one_le_pow₀ (by linarith)
    linarith
  · push Not at hF2
    set m : ℝ := (F.card : ℝ)
    have hm_ge2 : (2 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hF2
    have hm_pos : 0 < m := by linarith
    have hlogm_pos : 0 < Real.log m := Real.log_pos (by linarith)
    let N : ℕ := max v ⌈2 * Real.log m / δ⌉₊
    have hvN : v ≤ N := le_max_left _ _
    have hN1 : 1 ≤ N := hv.trans hvN
    have hN_ge_log : 2 * Real.log m / δ ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    have hbound : m * (m - 1) / 2 * (1 - δ) ^ N ≤ 1 := by
      have h1d_nn : 0 ≤ 1 - δ := by linarith
      have h1d_exp : 1 - δ ≤ Real.exp (-δ) := by linarith [Real.add_one_le_exp (-δ)]
      have hpow_exp : (1 - δ) ^ N ≤ Real.exp (-(2 * Real.log m)) := by
        calc
          (1 - δ) ^ N ≤ (Real.exp (-δ)) ^ N := pow_le_pow_left₀ h1d_nn h1d_exp N
          _ = Real.exp ((N : ℝ) * (-δ)) := by rw [← Real.exp_natCast_mul]
          _ ≤ Real.exp (-(2 * Real.log m)) := by
              apply Real.exp_le_exp.mpr
              have := (div_le_iff₀ hδ0).mp hN_ge_log
              linarith
      have hexp_inv : Real.exp (-(2 * Real.log m)) = 1 / m ^ 2 := by
        rw [Real.exp_neg, mul_comm, Real.exp_mul, Real.exp_log hm_pos, Real.rpow_two, one_div]
      calc
        m * (m - 1) / 2 * (1 - δ) ^ N
          ≤ (m ^ 2 / 2) * Real.exp (-(2 * Real.log m)) := by
              have h1 : m * (m - 1) / 2 ≤ m ^ 2 / 2 := by nlinarith
              have h2 : 0 ≤ m * (m - 1) / 2 := by nlinarith
              calc
                m * (m - 1) / 2 * (1 - δ) ^ N
                  ≤ m * (m - 1) / 2 * Real.exp (-(2 * Real.log m)) :=
                    mul_le_mul_of_nonneg_left hpow_exp h2
                _ ≤ m ^ 2 / 2 * Real.exp (-(2 * Real.log m)) :=
                    mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = (m ^ 2 / 2) * (1 / m ^ 2) := by rw [hexp_inv]
        _ = 1 / 2 := by field_simp
        _ ≤ 1 := by norm_num
    obtain ⟨xs, hxs_inj⟩ :=
      exists_separating_sample_of_packing hP hsep hN1 hF2 hbound
    have hcard_le : F.card ≤ (C.image (fun c => fun i : Fin N => c (xs i))).card := by
      calc
        F.card = (F.image (fun c => fun i : Fin N => c (xs i))).card :=
          (Finset.card_image_of_injOn hxs_inj).symm
        _ ≤ (C.image (fun c => fun i : Fin N => c (xs i))).card :=
          Finset.card_le_card (Finset.image_subset_image hFC)
    have hm_le_pow : m ≤ (Real.exp 1 * (N : ℝ) / (v : ℝ)) ^ v :=
      (Nat.cast_le.mpr hcard_le).trans (growth_bound_of_vcDim hvc hv hvN xs)
    have hv_pos : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr (by omega)
    let y : ℝ := m ^ (1 / (v : ℝ))
    have hy_pos : 0 < y := Real.rpow_pos_of_pos hm_pos _
    have hy_pow : y ^ v = m := by
      simp only [y]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]
      have : (1 / (v : ℝ)) * (v : ℝ) = 1 := one_div_mul_cancel hv_pos.ne'
      rw [this, Real.rpow_one]
    have hy_le_base : y ≤ Real.exp 1 * (N : ℝ) / (v : ℝ) := by
      have hnn : 0 ≤ Real.exp 1 * (N : ℝ) / (v : ℝ) := by positivity
      have hpow_le : y ^ v ≤ (Real.exp 1 * (N : ℝ) / (v : ℝ)) ^ v := by rw [hy_pow]; exact hm_le_pow
      by_contra hgt
      push Not at hgt
      have := pow_lt_pow_left₀ hgt hnn (by omega : v ≠ 0)
      linarith
    have hy_le_target : y ≤ 4 * Real.exp 1 / δ * Real.log (4 * Real.exp 1 / δ) := by
      rcases le_or_gt (⌈2 * Real.log m / δ⌉₊) v with hcase | hcase
      · have hN_eq : N = v := max_eq_left hcase
        rw [hN_eq] at hy_le_base
        have : Real.exp 1 * (v : ℝ) / (v : ℝ) = Real.exp 1 := by field_simp
        linarith
      · have hN_eq : N = ⌈2 * Real.log m / δ⌉₊ := max_eq_right hcase.le
        have hN_lt : (N : ℝ) < 2 * Real.log m / δ + 1 := by
          rw [hN_eq]
          exact Nat.ceil_lt_add_one (by positivity)
        have hlogm_eq : Real.log m = (v : ℝ) * Real.log y := by
          rw [← hy_pow, Real.log_pow]
        set B : ℝ := 2 * Real.exp 1 / δ
        have hB_ge_2e : 2 * Real.exp 1 ≤ B := by
          exact (le_div_iff₀ hδ0).mpr (by nlinarith)
        have hB_pos : 0 < B := by linarith
        have hy_lin : y ≤ B * Real.log y + Real.exp 1 := by
          have hv1 : (1 : ℝ) ≤ (v : ℝ) := Nat.one_le_cast.mpr hv
          have he_div_v : Real.exp 1 / (v : ℝ) ≤ Real.exp 1 := div_le_self (Real.exp_pos 1).le hv1
          have h1 : Real.exp 1 * (N : ℝ) / (v : ℝ) ≤
              Real.exp 1 * (2 * Real.log m / δ + 1) / (v : ℝ) := by
            gcongr
          have h2 : Real.exp 1 * (2 * Real.log m / δ + 1) / (v : ℝ) =
              B * Real.log y + Real.exp 1 / (v : ℝ) := by
            rw [hlogm_eq]
            simp only [B]
            field_simp
          linarith
        have hlog_trick : Real.log y ≤ Real.log (2 * B) + y / (2 * B) - 1 := by
          have h2B_pos : 0 < 2 * B := by linarith
          have h1 : Real.log (y / (2 * B)) ≤ y / (2 * B) - 1 :=
            Real.log_le_sub_one_of_pos (div_pos hy_pos h2B_pos)
          rw [Real.log_div hy_pos.ne' h2B_pos.ne'] at h1
          linarith
        have hhalf : y ≤ B * (Real.log (2 * B) + y / (2 * B) - 1) + Real.exp 1 := by
          nlinarith
        have hsimpl : B * (Real.log (2 * B) + y / (2 * B) - 1) + Real.exp 1 =
            y / 2 + B * Real.log (2 * B) - (B - Real.exp 1) := by
          field_simp
          ring
        have h2B_eq : 2 * B = 4 * Real.exp 1 / δ := by simp only [B]; ring
        rw [hsimpl] at hhalf
        have : y ≤ 2 * B * Real.log (2 * B) := by linarith
        simpa [h2B_eq] using this
    rw [← hy_pow]
    exact pow_le_pow_left₀ hy_pos.le hy_le_target v

/-- Simpler polynomial form of the Sauer–Shelah single-distribution packing lemma:
`|F| ≤ (4e / δ)^(2v)`. -/
theorem sauer_shelah_single_dist_packing_sq {P : X → ℝ} (hP : IsProbDist P)
    {C F : Finset (X → Bool)} (hFC : F ⊆ C) {v : ℕ} (hvc : classVCDim C ≤ v) (hv : 1 ≤ v)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hsep : ∀ h₁ ∈ F, ∀ h₂ ∈ F, h₁ ≠ h₂ → δ < conceptErr P h₁ h₂) :
    (F.card : ℝ) ≤ (4 * Real.exp 1 / δ) ^ (2 * v) := by
  have h1 := sauer_shelah_single_dist_packing hP hFC hvc hv hδ0 hδ1 hsep
  set u : ℝ := 4 * Real.exp 1 / δ
  have hu_pos : 0 < u := by positivity
  have hlog_le : Real.log u ≤ u := by linarith [Real.log_le_sub_one_of_pos hu_pos]
  have hbase_nn : 0 ≤ u * Real.log u := by
    have he1 : (1 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
      linarith
    have hu_gt1 : 1 < u := (lt_div_iff₀ hδ0).mpr (by linarith)
    exact mul_nonneg hu_pos.le (Real.log_nonneg hu_gt1.le)
  calc
    (F.card : ℝ) ≤ (u * Real.log u) ^ v := h1
    _ ≤ (u * u) ^ v := pow_le_pow_left₀ hbase_nn (mul_le_mul_of_nonneg_left hlog_le hu_pos.le) v
    _ = (u ^ 2) ^ v := by rw [sq]
    _ = u ^ (2 * v) := by rw [← pow_mul]

end SauerShelahPacking

/-! ### Section 4: Theorem 1a — Universal Distributional Packing Upper Bound (`thm:packing-ub` & `prop:tight-ub`) -/

section Theorem1a

variable {X : Type*} [Fintype X]

/-- Direct pivot-subtraction peeling operator: `peelDist D P := (D - P)_+ = max (D - P) 0`. -/
def peelDist (D P : X → ℝ) : X → ℝ :=
  fun x => max (D x - P x) 0

omit [Fintype X] in
lemma peelDist_nonneg (D P : X → ℝ) (x : X) : 0 ≤ peelDist D P x :=
  le_max_right _ _

/-- Pointwise mass-drop identity: for `a, p ≥ 0`, `a - (a - p)_+ = min a p`. -/
lemma sub_posPart_eq_min (a p : ℝ) :
    a - max (a - p) 0 = min a p := by
  rcases le_total a p with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), min_eq_left h, sub_zero]
  · rw [max_eq_left (sub_nonneg.mpr h), min_eq_right h]; ring

/-- Pointwise overlap-preservation inequality: `min a b - p ≤ min ((a - p)_+) ((b - p)_+)`. -/
lemma min_sub_le_min_posPart (a b p : ℝ) :
    min a b - p ≤ min (max (a - p) 0) (max (b - p) 0) :=
  le_min
    ((sub_le_sub_right (min_le_left a b) p).trans (le_max_left _ _))
    ((sub_le_sub_right (min_le_right a b) p).trans (le_max_left _ _))

/-- Mass drop under direct pivot subtraction `(D - P)_+`:
peeling `P` strips at least `Δ(D, c; P, c₀)` total mass from `D`. -/
lemma sum_peelDist_le {D P : X → ℝ} (hD : ∀ x, 0 ≤ D x) (hP : ∀ x, 0 ≤ P x) (c c₀ : X → Bool) :
    ∑ x : X, peelDist D P x ≤ (∑ x : X, D x) - disagreementOverlap D c P c₀ := by
  have hsub : (∑ x : X, D x) - (∑ x : X, peelDist D P x) = ∑ x : X, min (D x) (P x) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => sub_posPart_eq_min (D x) (P x)
  have hge : disagreementOverlap D c P c₀ ≤ ∑ x : X, min (D x) (P x) := by
    unfold disagreementOverlap
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs
    · exact le_rfl
    · exact le_min (hD x) (hP x)
  linarith

/-- Overlap preservation under direct pivot subtraction `(D - P)_+`:
`Δ((D₁ - P)_+, c₁; (D₂ - P)_+, c₂) ≥ Δ(D₁, c₁; D₂, c₂) - P({c₁ ≠ c₂})`. -/
lemma disagreementOverlap_peelDist_ge (D₁ D₂ P : X → ℝ) (c₁ c₂ : X → Bool) :
    disagreementOverlap D₁ c₁ D₂ c₂ - conceptErr P c₁ c₂ ≤
      disagreementOverlap (peelDist D₁ P) c₁ (peelDist D₂ P) c₂ := by
  have hle : disagreementOverlap D₁ c₁ D₂ c₂ ≤
      disagreementOverlap (peelDist D₁ P) c₁ (peelDist D₂ P) c₂ + conceptErr P c₁ c₂ := by
    unfold disagreementOverlap conceptErr peelDist
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases h12 : c₁ x = c₂ x
    · simp [h12]
    · have h21 : c₂ x ≠ c₁ x := Ne.symm h12
      simp only [h12, h21, ne_eq, not_false_eq_true, ↓reduceIte]
      linarith [min_sub_le_min_posPart (D₁ x) (D₂ x) (P x)]
  linarith

/-- Maximal `δ₀`-net clustering + pigeonhole:
under any probability distribution `Pbar` and single-distribution packing bound `K`,
a nonempty finite family `S` of concepts in `C` contains a nonempty cluster `S' ⊆ S`
of size `|S'| ≥ |S| / K` contained in a single `δ₀`-ball around some center `hstar`. -/
lemma exists_large_cluster {ι : Type*} [DecidableEq ι]
    {C : Finset (X → Bool)} {Pbar : X → ℝ}
    {δ₀ K : ℝ} (hδ₀ : 0 < δ₀) (hpack : ∀ F ⊆ C,
      (∀ h₁ ∈ F, ∀ h₂ ∈ F, h₁ ≠ h₂ → δ₀ < conceptErr Pbar h₁ h₂) → (F.card : ℝ) ≤ K)
    {S : Finset ι} (hSne : S.Nonempty) (c : ι → X → Bool) (hcC : ∀ i ∈ S, c i ∈ C) :
    ∃ (S' : Finset ι) (hstar : X → Bool),
      S' ⊆ S ∧ S'.Nonempty ∧ (S.card : ℝ) ≤ K * (S'.card : ℝ) ∧
      ∀ j ∈ S', conceptErr Pbar (c j) hstar ≤ δ₀ := by
  classical
  let sepSets : Finset (Finset ι) :=
    S.powerset.filter fun U => ∀ a ∈ U, ∀ b ∈ U, a ≠ b → δ₀ < conceptErr Pbar (c a) (c b)
  have hempty_mem : (∅ : Finset ι) ∈ sepSets := by
    simp [sepSets]
  obtain ⟨U, hU_mem, hU_max⟩ := Finset.exists_max_image sepSets Finset.card ⟨∅, hempty_mem⟩
  simp only [sepSets, Finset.mem_filter, Finset.mem_powerset] at hU_mem
  rcases hU_mem with ⟨hUS, hU_sep⟩
  have hcover : ∀ j ∈ S, ∃ a ∈ U, conceptErr Pbar (c j) (c a) ≤ δ₀ := by
    intro j hjS
    by_contra hno
    push Not at hno
    have hj_not_U : j ∉ U := by
      intro hjU
      have h0 := hno j hjU
      rw [conceptErr_self] at h0
      linarith
    have hins_mem : insert j U ∈ sepSets := by
      simp only [sepSets, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.insert_subset_iff.mpr ⟨hjS, hUS⟩, fun a ha b hb hab => ?_⟩
      rcases Finset.mem_insert.mp ha with rfl | haU <;>
        rcases Finset.mem_insert.mp hb with rfl | hbU
      · exact absurd rfl hab
      · exact hno b hbU
      · rw [conceptErr_comm]; exact hno a haU
      · exact hU_sep a haU b hbU hab
    have hcard_le := hU_max (insert j U) hins_mem
    rw [Finset.card_insert_of_notMem hj_not_U] at hcard_le
    omega
  have hU_ne : U.Nonempty := by
    rcases hSne with ⟨j₀, hj₀⟩
    rcases hcover j₀ hj₀ with ⟨a₀, ha₀, _⟩
    exact ⟨a₀, ha₀⟩
  have hc_inj : Set.InjOn c (U : Set ι) := by
    intro a ha b hb hcab
    by_contra hab
    have hgt := hU_sep a ha b hb hab
    rw [hcab, conceptErr_self] at hgt
    linarith
  have hU_card_le_K : (U.card : ℝ) ≤ K := by
    have himg_sub : U.image c ⊆ C := by
      intro h hh
      rcases Finset.mem_image.mp hh with ⟨a, haU, rfl⟩
      exact hcC a (hUS haU)
    have himg_sep : ∀ h₁ ∈ U.image c, ∀ h₂ ∈ U.image c, h₁ ≠ h₂ → δ₀ < conceptErr Pbar h₁ h₂ := by
      intro h₁ hh₁ h₂ hh₂ hne
      rcases Finset.mem_image.mp hh₁ with ⟨a, haU, rfl⟩
      rcases Finset.mem_image.mp hh₂ with ⟨b, hbU, rfl⟩
      exact hU_sep a haU b hbU (fun hab => hne (congrArg c hab))
    have hcard_eq : (U.image c).card = U.card := Finset.card_image_of_injOn hc_inj
    rw [← hcard_eq]
    exact hpack (U.image c) himg_sub himg_sep
  let cluster : ι → Finset ι := fun a => S.filter fun j => conceptErr Pbar (c j) (c a) ≤ δ₀
  obtain ⟨a_star, ha_star_U, ha_star_max⟩ :=
    Finset.exists_max_image U (fun a => (cluster a).card) hU_ne
  have hS_sub_biUnion : S ⊆ U.biUnion cluster := by
    intro j hjS
    rcases hcover j hjS with ⟨a, haU, hle⟩
    exact Finset.mem_biUnion.mpr ⟨a, haU, Finset.mem_filter.mpr ⟨hjS, hle⟩⟩
  have hS_card_le : S.card ≤ U.card * (cluster a_star).card := by
    calc
      S.card ≤ (U.biUnion cluster).card := Finset.card_le_card hS_sub_biUnion
      _ ≤ ∑ a ∈ U, (cluster a).card := Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ U, (cluster a_star).card := Finset.sum_le_sum fun a ha => ha_star_max a ha
      _ = U.card * (cluster a_star).card := by simp
  have hS'_ne : (cluster a_star).Nonempty := by
    have hpos : 0 < S.card := Finset.card_pos.mpr hSne
    have hpos' : 0 < (cluster a_star).card := by
      by_contra h0
      have hzero : (cluster a_star).card = 0 := by omega
      rw [hzero, mul_zero] at hS_card_le
      omega
    exact Finset.card_pos.mp hpos'
  refine ⟨cluster a_star, c a_star, Finset.filter_subset _ S, hS'_ne, ?_, ?_⟩
  · have hcast : (S.card : ℝ) ≤ (U.card : ℝ) * ((cluster a_star).card : ℝ) := by
      exact_mod_cast hS_card_le
    exact hcast.trans (mul_le_mul_of_nonneg_right hU_card_le_K (Nat.cast_nonneg _))
  · intro j hj
    exact (Finset.mem_filter.mp hj).2

/-- One round of the direct pivot-subtraction peeling step `D_j^{(t+1)} := (D_j^{(t)} - P)_+`. -/
lemma pivot_peeling_step {ι : Type*} [DecidableEq ι]
    {C : Finset (X → Bool)} {K δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hpack : ∀ (P : X → ℝ), IsProbDist P → ∀ F ⊆ C,
      (∀ h₁ ∈ F, ∀ h₂ ∈ F, h₁ ≠ h₂ → δ₀ < conceptErr P h₁ h₂) → (F.card : ℝ) ≤ K)
    (c : ι → X → Bool) {S : Finset ι} (hS2 : 2 ≤ S.card)
    (D : ι → X → ℝ) {M_mass γ_cur : ℝ}
    (hcC : ∀ i ∈ S, c i ∈ C)
    (hD_nn : ∀ i ∈ S, ∀ x, 0 ≤ D i x)
    (hD_mass : ∀ i ∈ S, ∑ x : X, D i x ≤ M_mass)
    (hM_le1 : M_mass ≤ 1)
    (hγ_pos : 0 < γ_cur)
    (hoverlap : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → γ_cur ≤ disagreementOverlap (D i) (c i) (D j) (c j)) :
    ∃ (S' : Finset ι) (D' : ι → X → ℝ),
      S' ⊆ S ∧ S'.Nonempty ∧
      (S.card : ℝ) ≤ K * (S'.card : ℝ) + 1 ∧
      (∀ j ∈ S', ∀ x, 0 ≤ D' j x) ∧
      (∀ j ∈ S', ∑ x : X, D' j x ≤ M_mass - γ_cur) ∧
      (∀ j ∈ S', ∀ k ∈ S', j ≠ k →
        γ_cur - 2 * δ₀ ≤ disagreementOverlap (D' j) (c j) (D' k) (c k)) := by
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  rcases hSne with ⟨i₀, hi₀⟩
  let S_rem : Finset ι := S.erase i₀
  have hSrem_card : S_rem.card = S.card - 1 := Finset.card_erase_of_mem hi₀
  have hSrem_ne : S_rem.Nonempty := Finset.card_pos.mp (by omega)
  rcases hSrem_ne with ⟨j₀, hj₀⟩
  have hj₀S : j₀ ∈ S := Finset.mem_of_mem_erase hj₀
  have hj₀_ne : i₀ ≠ j₀ := (Finset.ne_of_mem_erase hj₀).symm
  let P : X → ℝ := D i₀
  let w : ℝ := ∑ x : X, P x
  have hP_nn : ∀ x, 0 ≤ P x := hD_nn i₀ hi₀
  have hw_ge_γ : γ_cur ≤ w :=
    (hoverlap i₀ hi₀ j₀ hj₀S hj₀_ne).trans (disagreementOverlap_le_sum_left hP_nn (c i₀) (c j₀))
  have hw_pos : 0 < w := lt_of_lt_of_le hγ_pos hw_ge_γ
  have hw_le1 : w ≤ 1 := (hD_mass i₀ hi₀).trans hM_le1
  let Pbar : X → ℝ := fun x => P x / w
  have hPbar : IsProbDist Pbar := by
    refine ⟨fun x => div_nonneg (hP_nn x) hw_pos.le, ?_⟩
    simp only [Pbar, ← Finset.sum_div]
    exact div_self hw_pos.ne'
  obtain ⟨S', hstar, hS'_sub_rem, hS'_ne, hSrem_le, hS'_ball⟩ :=
    exists_large_cluster hδ₀ (hpack Pbar hPbar) ⟨j₀, hj₀⟩ c
      (fun j hj => hcC j (Finset.mem_of_mem_erase hj))
  have hS'_sub : S' ⊆ S := hS'_sub_rem.trans (Finset.erase_subset i₀ S)
  let D' : ι → X → ℝ := fun j => peelDist (D j) P
  refine ⟨S', D', hS'_sub, hS'_ne, ?_, ?_, ?_, ?_⟩
  · have hS_eq : (S.card : ℝ) = (S_rem.card : ℝ) + 1 := by
      have : S.card = S_rem.card + 1 := by omega
      exact_mod_cast this
    linarith
  · intro j _ x
    exact peelDist_nonneg (D j) P x
  · intro j hj
    have hj_rem : j ∈ S_rem := hS'_sub_rem hj
    have hjS : j ∈ S := Finset.mem_of_mem_erase hj_rem
    have hji₀ : j ≠ i₀ := Finset.ne_of_mem_erase hj_rem
    have hdrop := sum_peelDist_le (hD_nn j hjS) hP_nn (c j) (c i₀)
    have hmass := hD_mass j hjS
    have hov := hoverlap j hjS i₀ hi₀ hji₀
    linarith
  · intro j hj k hk hjk
    have hjS : j ∈ S := hS'_sub hj
    have hkS : k ∈ S := hS'_sub hk
    have hP_err : conceptErr P (c j) (c k) ≤ 2 * δ₀ := by
      have hP_eq : P = fun x => w * Pbar x := by
        funext x
        simp only [Pbar]
        field_simp [hw_pos.ne']
      have htri : conceptErr Pbar (c j) (c k) ≤ 2 * δ₀ := by
        have h1 := conceptErr_triangle hPbar.1 (c j) hstar (c k)
        have h2 := hS'_ball j hj
        have h3 : conceptErr Pbar hstar (c k) ≤ δ₀ := by
          rw [conceptErr_comm]; exact hS'_ball k hk
        linarith
      calc
        conceptErr P (c j) (c k) = w * conceptErr Pbar (c j) (c k) := by
          conv_lhs => rw [hP_eq]
          exact conceptErr_smul w Pbar (c j) (c k)
        _ ≤ 1 * (2 * δ₀) := by
          have hnn := conceptErr_nonneg hPbar.1 (c j) (c k)
          nlinarith
        _ = 2 * δ₀ := one_mul _
    have hpres := disagreementOverlap_peelDist_ge (D j) (D k) P (c j) (c k)
    have hov := hoverlap j hjS k hkS hjk
    linarith

/-- Core inductive unrolling of the pivot-peeling recursion:
if `r` rounds drive the remaining mass budget below the remaining overlap threshold, then
`|S| ≤ (K^(r+1) - 1) / (K - 1)`. -/
lemma pivot_peeling_induction {ι : Type*} [DecidableEq ι]
    {C : Finset (X → Bool)} {K δ₀ : ℝ} (hK : 2 ≤ K) (hδ₀ : 0 < δ₀)
    (hpack : ∀ (P : X → ℝ), IsProbDist P → ∀ F ⊆ C,
      (∀ h₁ ∈ F, ∀ h₂ ∈ F, h₁ ≠ h₂ → δ₀ < conceptErr P h₁ h₂) → (F.card : ℝ) ≤ K)
    (c : ι → X → Bool) :
    ∀ (r : ℕ) (S : Finset ι) (D : ι → X → ℝ) (M_mass γ_cur : ℝ),
      (∀ i ∈ S, c i ∈ C) →
      (∀ i ∈ S, ∀ x, 0 ≤ D i x) →
      (∀ i ∈ S, ∑ x : X, D i x ≤ M_mass) →
      M_mass ≤ 1 →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → γ_cur ≤ disagreementOverlap (D i) (c i) (D j) (c j)) →
      (∀ s < r, 0 < γ_cur - 2 * (s : ℝ) * δ₀) →
      M_mass - ∑ s ∈ Finset.range r, (γ_cur - 2 * (s : ℝ) * δ₀) <
        γ_cur - 2 * (r : ℝ) * δ₀ →
      (S.card : ℝ) ≤ (K ^ (r + 1) - 1) / (K - 1) := by
  intro r
  induction r with
  | zero =>
    intro S D M_mass γ_cur _ hD_nn hD_mass _ hoverlap _ hterm
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, Nat.cast_zero, mul_zero,
      zero_mul] at hterm
    have hS1 : S.card ≤ 1 := by
      by_contra hgt
      have hS2 : 2 ≤ S.card := by omega
      obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
      have h1 := hoverlap i hi j hj hij
      have h2 := disagreementOverlap_le_sum_left (D₂ := D j) (hD_nn i hi) (c i) (c j)
      have h3 := hD_mass i hi
      linarith
    have hK1 : K - 1 ≠ 0 := by linarith
    have hrhs : (K ^ (0 + 1) - 1) / (K - 1) = 1 := by
      simp only [zero_add, pow_one]
      exact div_self hK1
    rw [hrhs]
    exact_mod_cast hS1
  | succ r ih =>
    intro S D M_mass γ_cur hcC hD_nn hD_mass hM_le1 hoverlap hpos hterm
    have hK1_pos : 0 < K - 1 := by linarith
    by_cases hS2 : S.card < 2
    · have hS1 : (S.card : ℝ) ≤ 1 := by exact_mod_cast (show S.card ≤ 1 by omega)
      have hKpow : (K : ℝ) ≤ K ^ (r + 2) := by
        calc
          K = K ^ 1 := (pow_one K).symm
          _ ≤ K ^ (r + 2) := pow_le_pow_right₀ (by linarith) (by omega)
      have h1_le : (1 : ℝ) ≤ (K ^ (r + 2) - 1) / (K - 1) := by
        rw [le_div_iff₀ hK1_pos]
        linarith
      linarith
    · push Not at hS2
      have hγ_pos : 0 < γ_cur := by
        simpa using hpos 0 (Nat.zero_lt_succ r)
      obtain ⟨S', D', hS'_sub, _, hcard_step, hD'_nn, hD'_mass, hD'_ov⟩ :=
        pivot_peeling_step hδ₀ hpack c hS2 D hcC hD_nn hD_mass hM_le1 hγ_pos hoverlap
      have hpos' : ∀ s < r, 0 < (γ_cur - 2 * δ₀) - 2 * (s : ℝ) * δ₀ := by
        intro s hs
        have h := hpos (s + 1) (Nat.succ_lt_succ hs)
        push_cast at h
        linarith
      have hterm' : (M_mass - γ_cur) -
          ∑ s ∈ Finset.range r, ((γ_cur - 2 * δ₀) - 2 * (s : ℝ) * δ₀) <
          (γ_cur - 2 * δ₀) - 2 * (r : ℝ) * δ₀ := by
        have hsum_shift :
            ∑ s ∈ Finset.range (r + 1), (γ_cur - 2 * (s : ℝ) * δ₀) =
              γ_cur + ∑ s ∈ Finset.range r, ((γ_cur - 2 * δ₀) - 2 * (s : ℝ) * δ₀) := by
          rw [Finset.sum_range_succ']
          simp only [Nat.cast_zero, mul_zero, zero_mul, sub_zero, add_comm]
          congr 1
          refine Finset.sum_congr rfl fun s _ => ?_
          push_cast
          ring
        rw [hsum_shift] at hterm
        push_cast at hterm
        linarith
      have hS'_le := ih S' D' (M_mass - γ_cur) (γ_cur - 2 * δ₀)
        (fun j hj => hcC j (hS'_sub hj)) hD'_nn hD'_mass (by linarith) hD'_ov hpos' hterm'
      calc
        (S.card : ℝ) ≤ K * (S'.card : ℝ) + 1 := hcard_step
        _ ≤ K * ((K ^ (r + 1) - 1) / (K - 1)) + 1 := by
          gcongr
        _ = (K ^ (r + 2) - 1) / (K - 1) := by
          field_simp [hK1_pos.ne']
          ring

/-- Geometric series bound: for `K ≥ 2`, `(K^(r+1) - 1) / (K - 1) ≤ 2 * K^r`. -/
lemma geom_sum_le_two_mul_pow {K : ℝ} (hK : 2 ≤ K) (r : ℕ) :
    (K ^ (r + 1) - 1) / (K - 1) ≤ 2 * K ^ r := by
  have hK1_pos : 0 < K - 1 := by linarith
  rw [div_le_iff₀ hK1_pos]
  have hKr : 0 ≤ K ^ r := pow_nonneg (by linarith) r
  have : K ^ (r + 1) = K ^ r * K := pow_succ K r
  nlinarith

/-- Arithmetic helper: `∑ s ∈ range n, (s : ℝ) = n * (n - 1) / 2`. -/
lemma sum_range_cast_real (n : ℕ) :
    (∑ s ∈ Finset.range n, (s : ℝ)) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- **Proposition 1 (Parametric Pivot-Peeling Recursion, `prop:tight-ub`)**:
for any `γ ∈ (0, 1]`, any `θ ∈ (0, 1/2]`, `T₀ = ⌊1 / ((1 - θ) * γ)⌋₊`, `δ₀ = θ * γ / T₀`,
and any single-distribution `δ₀`-packing bound `K ≥ 2` on `C` (such as Haussler's `K_θ` or
the self-contained Sauer–Shelah estimate `sauer_shelah_single_dist_packing`),
every `γ`-overlap packing over `C` has size at most `2 * K ^ T₀`. -/
theorem prop1_tight_peeling_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Finset (X → Bool)} {γ θ K : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hθ0 : 0 < θ) (hθhalf : θ ≤ 1 / 2) (hK : 2 ≤ K)
    (D : ι → X → ℝ) (c : ι → X → Bool)
    (hD : ∀ i, IsProbDist (D i)) (hcC : ∀ i, c i ∈ C)
    (hsep : ∀ i j, i ≠ j → γ ≤ disagreementOverlap (D i) (c i) (D j) (c j))
    (hpack : ∀ (P : X → ℝ), IsProbDist P → ∀ F ⊆ C,
      (∀ h₁ ∈ F, ∀ h₂ ∈ F, h₁ ≠ h₂ →
        (θ * γ / (⌊1 / ((1 - θ) * γ)⌋₊ : ℝ)) < conceptErr P h₁ h₂) → (F.card : ℝ) ≤ K) :
    (Fintype.card ι : ℝ) ≤ 2 * K ^ ⌊1 / ((1 - θ) * γ)⌋₊ := by
  set T₀ : ℕ := ⌊1 / ((1 - θ) * γ)⌋₊
  have h1mθ : 1 / 2 ≤ 1 - θ := by linarith
  have h1mθ_lt1 : 1 - θ < 1 := by linarith
  have hden_pos : 0 < (1 - θ) * γ := mul_pos (by linarith) hγ0
  have hratio_gt1 : 1 < 1 / ((1 - θ) * γ) := by
    rw [one_lt_div hden_pos]
    nlinarith
  have hT₀_ge1 : 1 ≤ T₀ := Nat.le_floor (by exact_mod_cast hratio_gt1.le)
  have hT₀_pos : (0 : ℝ) < (T₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  set δ₀ : ℝ := θ * γ / (T₀ : ℝ)
  have hδ₀_pos : 0 < δ₀ := div_pos (mul_pos hθ0 hγ0) hT₀_pos
  have hT₀δ₀ : (T₀ : ℝ) * δ₀ = θ * γ := by
    simp only [δ₀]
    field_simp [hT₀_pos.ne']
  have hpos : ∀ s < T₀, 0 < γ - 2 * (s : ℝ) * δ₀ := by
    intro s hs
    have hs_le : (s : ℝ) ≤ (T₀ : ℝ) - 1 := by
      have : s + 1 ≤ T₀ := hs
      have : (s : ℝ) + 1 ≤ (T₀ : ℝ) := by exact_mod_cast this
      linarith
    have hmul : 2 * (s : ℝ) * δ₀ ≤ 2 * ((T₀ : ℝ) - 1) * δ₀ := by nlinarith
    have h2Tδ : 2 * (T₀ : ℝ) * δ₀ ≤ γ := by nlinarith [hT₀δ₀]
    linarith
  have hterm : 1 - ∑ s ∈ Finset.range T₀, (γ - 2 * (s : ℝ) * δ₀) < γ - 2 * (T₀ : ℝ) * δ₀ := by
    have hsum : ∑ s ∈ Finset.range T₀, (γ - 2 * (s : ℝ) * δ₀) =
        (T₀ : ℝ) * γ - (T₀ : ℝ) * ((T₀ : ℝ) - 1) * δ₀ := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hfactor : ∑ s ∈ Finset.range T₀, 2 * (s : ℝ) * δ₀ =
          2 * δ₀ * ∑ s ∈ Finset.range T₀, (s : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => by ring
      rw [hfactor, sum_range_cast_real]
      ring
    rw [hsum]
    have hfloor_lt : 1 / ((1 - θ) * γ) < (T₀ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hprod_gt1 : 1 < ((T₀ : ℝ) + 1) * ((1 - θ) * γ) := (div_lt_iff₀ hden_pos).mp hfloor_lt
    have hdiff : (1 - ((T₀ : ℝ) * γ - (T₀ : ℝ) * ((T₀ : ℝ) - 1) * δ₀)) - (γ - 2 * (T₀ : ℝ) * δ₀) =
        1 - ((T₀ : ℝ) + 1) * (γ - (T₀ : ℝ) * δ₀) := by ring
    rw [hT₀δ₀] at hdiff
    have hsub : γ - θ * γ = (1 - θ) * γ := by ring
    rw [hsub] at hdiff
    linarith
  have hbound := pivot_peeling_induction hK hδ₀_pos hpack c T₀ Finset.univ D 1 γ
    (fun i _ => hcC i)
    (fun i _ x => (hD i).1 x)
    (fun i _ => (hD i).2.le)
    le_rfl
    (fun i _ j _ hij => hsep i j hij)
    hpos hterm
  simpa [Finset.card_univ] using hbound.trans (geom_sum_le_two_mul_pow hK T₀)

/-- **Theorem 1a (Main-Text Parametric Peeling Bound, `thm:packing-ub`)**:
with `T = ⌈2 / γ⌉₊`, `δ₀ = γ / (4 * T)`, and any single-distribution `δ₀`-packing bound `K ≥ 2`,
every `γ`-overlap packing over `C` has size at most `2 * K ^ (T - 1)`. -/
theorem theorem1a_main_peeling_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Finset (X → Bool)} {γ K : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hK : 2 ≤ K)
    (D : ι → X → ℝ) (c : ι → X → Bool)
    (hD : ∀ i, IsProbDist (D i)) (hcC : ∀ i, c i ∈ C)
    (hsep : ∀ i j, i ≠ j → γ ≤ disagreementOverlap (D i) (c i) (D j) (c j))
    (hpack : ∀ (P : X → ℝ), IsProbDist P → ∀ F ⊆ C,
      (∀ h₁ ∈ F, ∀ h₂ ∈ F, h₁ ≠ h₂ →
        (γ / (4 * (⌈2 / γ⌉₊ : ℝ))) < conceptErr P h₁ h₂) → (F.card : ℝ) ≤ K) :
    (Fintype.card ι : ℝ) ≤ 2 * K ^ (⌈2 / γ⌉₊ - 1) := by
  set T : ℕ := ⌈2 / γ⌉₊
  have h2div : (2 : ℝ) ≤ 2 / γ := (le_div_iff₀ hγ0).mpr (by linarith)
  have hT_ge2 : 2 ≤ T := by
    have : (2 : ℝ) ≤ (T : ℝ) := h2div.trans (Nat.le_ceil _)
    exact_mod_cast this
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  set δ₀ : ℝ := γ / (4 * (T : ℝ))
  have hδ₀_pos : 0 < δ₀ := div_pos hγ0 (by linarith)
  have h2Tδ₀ : 2 * (T : ℝ) * δ₀ = γ / 2 := by
    simp only [δ₀]
    field_simp [hT_pos.ne']
    ring
  have hγ_half : ∀ s < T, γ / 2 < γ - 2 * (s : ℝ) * δ₀ := by
    intro s hs
    have hs_lt : (s : ℝ) < (T : ℝ) := Nat.cast_lt.mpr hs
    have : 2 * (s : ℝ) * δ₀ < 2 * (T : ℝ) * δ₀ := by nlinarith
    linarith
  have hpos : ∀ s < T - 1, 0 < γ - 2 * (s : ℝ) * δ₀ := fun s hs => by
    have := hγ_half s (by omega)
    linarith
  have hterm : 1 - ∑ s ∈ Finset.range (T - 1), (γ - 2 * (s : ℝ) * δ₀) <
      γ - 2 * ((T - 1 : ℕ) : ℝ) * δ₀ := by
    have hsplit : ∑ s ∈ Finset.range T, (γ - 2 * (s : ℝ) * δ₀) =
        (∑ s ∈ Finset.range (T - 1), (γ - 2 * (s : ℝ) * δ₀)) +
          (γ - 2 * ((T - 1 : ℕ) : ℝ) * δ₀) := by
      have hTeq : T = (T - 1) + 1 := by omega
      conv_lhs => rw [hTeq, Finset.sum_range_succ]
    have hsum_gt : (T : ℝ) * (γ / 2) < ∑ s ∈ Finset.range T, (γ - 2 * (s : ℝ) * δ₀) := by
      have hne : (Finset.range T).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
      calc
        (T : ℝ) * (γ / 2) = ∑ _s ∈ Finset.range T, (γ / 2) := by simp
        _ < ∑ s ∈ Finset.range T, (γ - 2 * (s : ℝ) * δ₀) :=
            Finset.sum_lt_sum_of_nonempty hne fun s hs => hγ_half s (Finset.mem_range.mp hs)
    have hTγ : 1 ≤ (T : ℝ) * (γ / 2) := by
      have hceil : 2 / γ ≤ (T : ℝ) := Nat.le_ceil _
      have := (div_le_iff₀ hγ0).mp hceil
      linarith
    linarith
  have hbound := pivot_peeling_induction hK hδ₀_pos hpack c (T - 1) Finset.univ D 1 γ
    (fun i _ => hcC i)
    (fun i _ x => (hD i).1 x)
    (fun i _ => (hD i).2.le)
    le_rfl
    (fun i _ j _ hij => hsep i j hij)
    hpos hterm
  simpa [Finset.card_univ] using hbound.trans (geom_sum_le_two_mul_pow hK (T - 1))

/-- **Theorem 1a (`v = 0` case)**:
if `classVCDim C = 0`, then `|C| ≤ 1`, so any `γ`-overlap packing (`γ > 0`) has size at most `1`. -/
theorem theorem1a_vc_zero [DecidableEq X] {ι : Type*} [Fintype ι]
    {C : Finset (X → Bool)} (hvc0 : classVCDim C = 0) {γ : ℝ} (hγ0 : 0 < γ)
    (D : ι → X → ℝ) (c : ι → X → Bool) (hcC : ∀ i, c i ∈ C)
    (hsep : ∀ i j, i ≠ j → γ ≤ disagreementOverlap (D i) (c i) (D j) (c j)) :
    Fintype.card ι ≤ 1 := by
  by_contra hgt
  have h1lt : 1 < Fintype.card ι := by omega
  obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card h1lt
  have hcij : c i ≠ c j := by
    intro heq
    have hov := hsep i j hij
    rw [heq] at hov
    simp [disagreementOverlap] at hov
    linarith
  have hdiff : ∃ x : X, c i x ≠ c j x := by
    by_contra hall
    push Not at hall
    exact hcij (funext hall)
  rcases hdiff with ⟨x, hx⟩
  have hshat : (conceptFamily C).Shatters ({x} : Finset X) := by
    rw [shatters_conceptFamily_iff]
    intro t ht
    rcases Finset.subset_singleton_iff.mp ht with rfl | rfl
    · cases hci : c i x
      · exact ⟨c i, hcC i, fun y hy => by rw [Finset.mem_singleton.mp hy]; simp [hci]⟩
      · have hcj : c j x = false := by
          cases h : c j x
          · rfl
          · exact absurd (hci.trans h.symm) hx
        exact ⟨c j, hcC j, fun y hy => by rw [Finset.mem_singleton.mp hy]; simp [hcj]⟩
    · cases hci : c i x
      · have hcj : c j x = true := by
          cases h : c j x
          · exact absurd (hci.trans h.symm) hx
          · rfl
        exact ⟨c j, hcC j, fun y hy => by rw [Finset.mem_singleton.mp hy]; simp [hcj]⟩
      · exact ⟨c i, hcC i, fun y hy => by rw [Finset.mem_singleton.mp hy]; simp [hci]⟩
  have hle : ({x} : Finset X).card ≤ classVCDim C := hshat.card_le_vcDim
  simp [hvc0] at hle

/-- **Theorem 1a (`thm:packing-ub` — Universal Distributional Packing Upper Bound, Finite Domain)**:
for any finite-domain binary concept class `C` with `classVCDim C ≤ v` (`v ≥ 1`), any `γ ∈ (0, 1]`,
and any family of probability distributions `D_i` and concepts `c_i ∈ C` satisfying
`Δ(D_i, c_i; D_j, c_j) ≥ γ` for all `i ≠ j`,
`|ι| ≤ exp (17 * (v / γ) * log (e / γ))`, independent of `|X|` and `|C|`.
(This achieves Theorem 1a's `exp (O((v / γ) * log (e / γ)))` bound; for the sharper asymptotic
leading constant `2 + o_{γ → 0⁺}(1)` uniformly in `v`, see `prop1_asymptotic_const_two_finite`
and its measurable-domain lifting `prop1_asymptotic_const_two_measurable`.) -/
theorem theorem1a_universal_packing_ub [DecidableEq X] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Finset (X → Bool)} {v : ℕ} (hvc : classVCDim C ≤ v) (hv : 1 ≤ v)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (D : ι → X → ℝ) (c : ι → X → Bool)
    (hD : ∀ i, IsProbDist (D i)) (hcC : ∀ i, c i ∈ C)
    (hsep : ∀ i j, i ≠ j → γ ≤ disagreementOverlap (D i) (c i) (D j) (c j)) :
    (Fintype.card ι : ℝ) ≤ Real.exp (17 * (v : ℝ) / γ * Real.log (Real.exp 1 / γ)) := by
  -- Apply Proposition 1 with θ = 1/2, where T₀ = ⌊2/γ⌋₊ and δ₀ = γ / (2 * T₀)
  have htheta_eq : 1 / ((1 - (1 / 2 : ℝ)) * γ) = 2 / γ := by ring
  set T₀ : ℕ := ⌊1 / ((1 - (1 / 2 : ℝ)) * γ)⌋₊
  have hT₀_eq : T₀ = ⌊2 / γ⌋₊ := by
    dsimp [T₀]
    rw [htheta_eq]
  have h2div : (2 : ℝ) ≤ 2 / γ := (le_div_iff₀ hγ0).mpr (by linarith)
  have hT₀_ge2 : 2 ≤ T₀ := by
    rw [hT₀_eq]
    exact Nat.le_floor h2div
  have hT₀_le : (T₀ : ℝ) ≤ 2 / γ := by
    rw [hT₀_eq]
    exact Nat.floor_le (by positivity)
  have hT₀_pos : (0 : ℝ) < (T₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  set δ₀ : ℝ := (1 / 2 : ℝ) * γ / (T₀ : ℝ)
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hδ₀_le1 : δ₀ ≤ 1 := by
    have : (1 / 2 : ℝ) * γ ≤ (T₀ : ℝ) := by
      have : (2 : ℝ) ≤ (T₀ : ℝ) := by exact_mod_cast hT₀_ge2
      linarith
    exact (div_le_one hT₀_pos).mpr this
  set K : ℝ := (4 * Real.exp 1 / δ₀) ^ (2 * v)
  have he_gt1 : (1 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
    linarith
  have hbase_ge2 : (2 : ℝ) ≤ 4 * Real.exp 1 / δ₀ := by
    rw [le_div_iff₀ hδ₀_pos]
    nlinarith
  have hK_ge2 : 2 ≤ K := by
    have h2v : 1 ≤ 2 * v := by omega
    calc
      (2 : ℝ) ≤ 4 * Real.exp 1 / δ₀ := hbase_ge2
      _ = (4 * Real.exp 1 / δ₀) ^ 1 := (pow_one _).symm
      _ ≤ (4 * Real.exp 1 / δ₀) ^ (2 * v) := pow_le_pow_right₀ (by linarith) h2v
  have hpack : ∀ (P : X → ℝ), IsProbDist P → ∀ F ⊆ C,
      (∀ h₁ ∈ F, ∀ h₂ ∈ F, h₁ ≠ h₂ → δ₀ < conceptErr P h₁ h₂) → (F.card : ℝ) ≤ K :=
    fun P hP F hFC hFsep => sauer_shelah_single_dist_packing_sq hP hFC hvc hv hδ₀_pos hδ₀_le1 hFsep
  have hM_le : (Fintype.card ι : ℝ) ≤ 2 * K ^ T₀ :=
    prop1_tight_peeling_bound hγ0 hγ1 (by norm_num : (0 : ℝ) < 1 / 2) le_rfl hK_ge2
      D c hD hcC hsep hpack
  -- Bound 4 * e / δ₀ ≤ 16 * e / γ^2 and take logs
  have hbase_le : 4 * Real.exp 1 / δ₀ ≤ 16 * Real.exp 1 / γ ^ 2 := by
    have h1 : 4 * Real.exp 1 / δ₀ = 8 * Real.exp 1 * (T₀ : ℝ) / γ := by
      simp only [δ₀]
      field_simp [hT₀_pos.ne', hγ0.ne']
      ring
    rw [h1]
    calc
      8 * Real.exp 1 * (T₀ : ℝ) / γ
        ≤ 8 * Real.exp 1 * (2 / γ) / γ := by gcongr
      _ = 16 * Real.exp 1 / γ ^ 2 := by field_simp [hγ0.ne']; ring
  have hlog_e_div_γ : Real.log (Real.exp 1 / γ) = 1 + Real.log (1 / γ) := by
    rw [Real.log_div (Real.exp_pos 1).ne' hγ0.ne', Real.log_exp, Real.log_div one_ne_zero hγ0.ne',
      Real.log_one, zero_sub]
    ring
  have hlog_inv_nn : 0 ≤ Real.log (1 / γ) :=
    Real.log_nonneg ((one_le_div hγ0).mpr hγ1)
  have hlog_ge1 : 1 ≤ Real.log (Real.exp 1 / γ) := by linarith
  -- Bound log 16 ≤ 3 using 16 ≤ (7/6)^18 ≤ (exp (1/6))^18 = exp 3
  have hlog16_le3 : Real.log 16 ≤ 3 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h76 : (7 / 6 : ℝ) ≤ Real.exp (1 / 6) := by
      have := Real.add_one_le_exp (1 / 6 : ℝ)
      linarith
    calc
      (16 : ℝ) ≤ (7 / 6 : ℝ) ^ 18 := by norm_num
      _ ≤ (Real.exp (1 / 6)) ^ 18 := pow_le_pow_left₀ (by norm_num) h76 18
      _ = Real.exp 3 := by rw [← Real.exp_natCast_mul]; norm_num
  have hlog_base_le : Real.log (4 * Real.exp 1 / δ₀) ≤ 4 * Real.log (Real.exp 1 / γ) := by
    have hpos_l : 0 < 4 * Real.exp 1 / δ₀ := by positivity
    calc
      Real.log (4 * Real.exp 1 / δ₀)
        ≤ Real.log (16 * Real.exp 1 / γ ^ 2) := Real.log_le_log hpos_l hbase_le
      _ = Real.log 16 + 1 + 2 * Real.log (1 / γ) := by
          have h16e : (16 * Real.exp 1 / γ ^ 2 : ℝ) = 16 * Real.exp 1 * (1 / γ) ^ 2 := by
            field_simp [hγ0.ne']
          rw [h16e, Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp, Real.log_pow]
          norm_num
      _ ≤ 4 * (1 + Real.log (1 / γ)) := by linarith
      _ = 4 * Real.log (Real.exp 1 / γ) := by rw [hlog_e_div_γ]
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hlogK_le : Real.log K ≤ 8 * (v : ℝ) * Real.log (Real.exp 1 / γ) := by
    simp only [K]
    rw [Real.log_pow]
    push_cast
    nlinarith
  have h2K_pos : 0 < 2 * K ^ T₀ := by positivity
  have hlog_2KT : Real.log (2 * K ^ T₀) ≤ 17 * (v : ℝ) / γ * Real.log (Real.exp 1 / γ) := by
    rw [Real.log_mul (by norm_num) (pow_pos (by linarith) T₀).ne', Real.log_pow]
    have hTK : (T₀ : ℝ) * Real.log K ≤ (2 / γ) * (8 * (v : ℝ) * Real.log (Real.exp 1 / γ)) := by
      have hlogK_nn : 0 ≤ Real.log K := Real.log_nonneg (by linarith)
      calc
        (T₀ : ℝ) * Real.log K ≤ (2 / γ) * Real.log K :=
          mul_le_mul_of_nonneg_right hT₀_le hlogK_nn
        _ ≤ (2 / γ) * (8 * (v : ℝ) * Real.log (Real.exp 1 / γ)) :=
          mul_le_mul_of_nonneg_left hlogK_le (by positivity)
    have h1_le_term : (1 : ℝ) ≤ (v : ℝ) / γ * Real.log (Real.exp 1 / γ) := by
      have hv1 : (1 : ℝ) ≤ (v : ℝ) := Nat.one_le_cast.mpr hv
      have h1div : (1 : ℝ) ≤ 1 / γ := (one_le_div hγ0).mpr hγ1
      have hvg : (1 : ℝ) ≤ (v : ℝ) / γ := by
        calc
          (1 : ℝ) ≤ 1 * (1 / γ) := by linarith
          _ ≤ (v : ℝ) * (1 / γ) := mul_le_mul_of_nonneg_right hv1 (by positivity)
          _ = (v : ℝ) / γ := by ring
      nlinarith
    have h16eq : (2 / γ) * (8 * (v : ℝ) * Real.log (Real.exp 1 / γ)) =
        16 * (v : ℝ) / γ * Real.log (Real.exp 1 / γ) := by ring
    have h17eq : 17 * (v : ℝ) / γ * Real.log (Real.exp 1 / γ) =
        16 * (v : ℝ) / γ * Real.log (Real.exp 1 / γ) + (v : ℝ) / γ * Real.log (Real.exp 1 / γ) := by
      ring
    linarith
  calc
    (Fintype.card ι : ℝ) ≤ 2 * K ^ T₀ := hM_le
    _ = Real.exp (Real.log (2 * K ^ T₀)) := (Real.exp_log h2K_pos).symm
    _ ≤ Real.exp (17 * (v : ℝ) / γ * Real.log (Real.exp 1 / γ)) := Real.exp_le_exp.mpr hlog_2KT

/-- Explicit uniform-in-`v` remainder `o_{γ → 0⁺}(1)` for Proposition 1(b), arising from
instantiating `prop1_tight_peeling_bound` at `θ = 1 / (1 + log (e / γ))` with the unsquared
single-distribution packing estimate `sauer_shelah_single_dist_packing`. -/
noncomputable def prop1AsymptoticError (γ : ℝ) : ℝ :=
  (15 + 2 * Real.log (1 + Real.log (1 / γ))) / Real.log (1 / γ)

/-- **Proposition 1(b) (Explicit Uniform-in-`v` Tightened Bound, Finite Domain)**:
instantiating `prop1_tight_peeling_bound` at `θ = 1 / (1 + log (e / γ))` with the unsquared
Sauer–Shelah single-distribution packing lemma `sauer_shelah_single_dist_packing` yields,
for all `v ≥ 1` and `γ ∈ (0, 1]`,
`|ι| ≤ exp ((v / γ) * (2 * log (e / γ) + 13 + 2 * log (log (e / γ))))`,
and in particular for `γ ∈ (0, 1)`,
`|ι| ≤ exp ((2 + prop1AsymptoticError γ) * (v / γ) * log (1 / γ))`. -/
theorem prop1_tight_asymptotic_ub_finite [DecidableEq X] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Finset (X → Bool)} {v : ℕ} (hvc : classVCDim C ≤ v) (hv : 1 ≤ v)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (D : ι → X → ℝ) (c : ι → X → Bool)
    (hD : ∀ i, IsProbDist (D i)) (hcC : ∀ i, c i ∈ C)
    (hsep : ∀ i j, i ≠ j → γ ≤ disagreementOverlap (D i) (c i) (D j) (c j)) :
    (Fintype.card ι : ℝ) ≤
      Real.exp (((v : ℝ) / γ) *
        (2 * Real.log (Real.exp 1 / γ) + 13 + 2 * Real.log (Real.log (Real.exp 1 / γ)))) := by
  set L : ℝ := Real.log (Real.exp 1 / γ)
  have hlog_inv_nn : 0 ≤ Real.log (1 / γ) :=
    Real.log_nonneg ((one_le_div hγ0).mpr hγ1)
  have hL_eq : L = 1 + Real.log (1 / γ) := by
    simp only [L]
    rw [Real.log_div (Real.exp_pos 1).ne' hγ0.ne', Real.log_exp, Real.log_div one_ne_zero hγ0.ne',
      Real.log_one, zero_sub]
    ring
  have hL_ge1 : 1 ≤ L := by linarith
  have hL_pos : 0 < L := by linarith
  set θ : ℝ := 1 / (1 + L)
  have hθ0 : 0 < θ := by positivity
  have hθhalf : θ ≤ 1 / 2 := by
    simp only [θ]
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have h1mθ : 1 - θ = L / (1 + L) := by
    simp only [θ]
    field_simp [(by linarith : (1 : ℝ) + L ≠ 0)]
    ring
  set T₀ : ℕ := ⌊1 / ((1 - θ) * γ)⌋₊
  have hden_pos : 0 < (1 - θ) * γ := mul_pos (by linarith) hγ0
  have hratio_gt1 : 1 < 1 / ((1 - θ) * γ) := by
    rw [one_lt_div hden_pos]
    nlinarith
  have hT₀_ge1 : 1 ≤ T₀ := Nat.le_floor (by exact_mod_cast hratio_gt1.le)
  have hT₀_pos : (0 : ℝ) < (T₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT₀_le : (T₀ : ℝ) ≤ (1 + L) / (L * γ) := by
    have hfl : (T₀ : ℝ) ≤ 1 / ((1 - θ) * γ) := Nat.floor_le (by positivity)
    have hrew : 1 / ((1 - θ) * γ) = (1 + L) / (L * γ) := by
      rw [h1mθ]
      field_simp [hL_pos.ne', hγ0.ne', (by linarith : (1 : ℝ) + L ≠ 0)]
    linarith
  set δ₀ : ℝ := θ * γ / (T₀ : ℝ)
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hδ₀_le1 : δ₀ ≤ 1 := by
    have hT1 : (1 : ℝ) ≤ (T₀ : ℝ) := by exact_mod_cast hT₀_ge1
    exact (div_le_one hT₀_pos).mpr (by nlinarith)
  set u : ℝ := 4 * Real.exp 1 / δ₀
  have he_gt1 : (1 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
    linarith
  have hu_ge_4e : 4 * Real.exp 1 ≤ u := by
    simp only [u]
    exact (le_div_iff₀ hδ₀_pos).mpr (by nlinarith)
  have hu_pos : 0 < u := by linarith
  have hlogu_ge1 : 1 ≤ Real.log u := by
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log u := Real.log_le_log (Real.exp_pos 1) (by linarith)
  have hulog_ge2 : 2 ≤ u * Real.log u := by nlinarith
  set K : ℝ := (u * Real.log u) ^ v
  have hK_ge2 : 2 ≤ K := by
    calc
      (2 : ℝ) ≤ u * Real.log u := hulog_ge2
      _ = (u * Real.log u) ^ 1 := (pow_one _).symm
      _ ≤ (u * Real.log u) ^ v := pow_le_pow_right₀ (by linarith) hv
  have hpack : ∀ (P : X → ℝ), IsProbDist P → ∀ F ⊆ C,
      (∀ h₁ ∈ F, ∀ h₂ ∈ F, h₁ ≠ h₂ → δ₀ < conceptErr P h₁ h₂) → (F.card : ℝ) ≤ K :=
    fun P hP F hFC hFsep => sauer_shelah_single_dist_packing hP hFC hvc hv hδ₀_pos hδ₀_le1 hFsep
  have hM_le : (Fintype.card ι : ℝ) ≤ 2 * K ^ T₀ :=
    prop1_tight_peeling_bound hγ0 hγ1 hθ0 hθhalf hK_ge2 D c hD hcC hsep hpack
  have hu_le : u ≤ 16 * Real.exp 1 * L / γ ^ 2 := by
    have h1 : u = 4 * Real.exp 1 * (T₀ : ℝ) * (1 + L) / γ := by
      simp only [u, δ₀, θ]
      field_simp [hT₀_pos.ne', hγ0.ne', (by linarith : (1 : ℝ) + L ≠ 0)]
    have h2 : (T₀ : ℝ) * (1 + L) ≤ (1 + L) ^ 2 / (L * γ) := by
      have := mul_le_mul_of_nonneg_right hT₀_le (by linarith : (0 : ℝ) ≤ 1 + L)
      calc
        (T₀ : ℝ) * (1 + L) ≤ (1 + L) / (L * γ) * (1 + L) := this
        _ = (1 + L) ^ 2 / (L * γ) := by ring
    have h3 : (1 + L) ^ 2 / (L * γ) ≤ 4 * L / γ := by
      rw [div_le_div_iff₀ (mul_pos hL_pos hγ0) hγ0]
      have hsq : (1 + L) ^ 2 ≤ 4 * L ^ 2 := by nlinarith
      nlinarith
    have h4 : (T₀ : ℝ) * (1 + L) ≤ 4 * L / γ := h2.trans h3
    rw [h1]
    calc
      4 * Real.exp 1 * (T₀ : ℝ) * (1 + L) / γ
        = 4 * Real.exp 1 * ((T₀ : ℝ) * (1 + L)) / γ := by ring
      _ ≤ 4 * Real.exp 1 * (4 * L / γ) / γ := by gcongr
      _ = 16 * Real.exp 1 * L / γ ^ 2 := by field_simp [hγ0.ne']; ring
  have hlog16_le3 : Real.log 16 ≤ 3 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h76 : (7 / 6 : ℝ) ≤ Real.exp (1 / 6) := by
      have := Real.add_one_le_exp (1 / 6 : ℝ)
      linarith
    calc
      (16 : ℝ) ≤ (7 / 6 : ℝ) ^ 18 := by norm_num
      _ ≤ (Real.exp (1 / 6)) ^ 18 := pow_le_pow_left₀ (by norm_num) h76 18
      _ = Real.exp 3 := by rw [← Real.exp_natCast_mul]; norm_num
  have hlog5_le2 : Real.log 5 ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h32 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
      have := Real.add_one_le_exp (1 / 2 : ℝ)
      linarith
    calc
      (5 : ℝ) ≤ (3 / 2 : ℝ) ^ 4 := by norm_num
      _ ≤ (Real.exp (1 / 2)) ^ 4 := pow_le_pow_left₀ (by norm_num) h32 4
      _ = Real.exp 2 := by rw [← Real.exp_natCast_mul]; norm_num
  have hlogu_le : Real.log u ≤ 2 * L + 2 + Real.log L := by
    calc
      Real.log u ≤ Real.log (16 * Real.exp 1 * L / γ ^ 2) := Real.log_le_log hu_pos hu_le
      _ = Real.log 16 + 1 + Real.log L + 2 * Real.log (1 / γ) := by
          have hrw : (16 * Real.exp 1 * L / γ ^ 2 : ℝ) = (16 * Real.exp 1 * L) * (1 / γ) ^ 2 := by
            field_simp [hγ0.ne']
          rw [hrw, Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by positivity) hL_pos.ne',
            Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp, Real.log_pow]
          norm_num
      _ ≤ 2 * L + 2 + Real.log L := by linarith
  have hlogL_le_L : Real.log L ≤ L := by linarith [Real.log_le_sub_one_of_pos hL_pos]
  have hlogL_nn : 0 ≤ Real.log L := Real.log_nonneg hL_ge1
  have hlogu_le_5L : Real.log u ≤ 5 * L := by linarith
  have hloglogu_le : Real.log (Real.log u) ≤ 2 + Real.log L := by
    calc
      Real.log (Real.log u) ≤ Real.log (5 * L) := Real.log_le_log (by linarith) hlogu_le_5L
      _ = Real.log 5 + Real.log L := Real.log_mul (by norm_num) hL_pos.ne'
      _ ≤ 2 + Real.log L := by linarith
  have hlog_base_le : Real.log (u * Real.log u) ≤ 2 * L + 4 + 2 * Real.log L := by
    rw [Real.log_mul hu_pos.ne' (by linarith)]
    linarith
  have hlogK_le : Real.log K ≤ (v : ℝ) * (2 * L + 4 + 2 * Real.log L) := by
    simp only [K]
    rw [Real.log_pow]
    exact mul_le_mul_of_nonneg_left hlog_base_le (Nat.cast_nonneg v)
  have hlogK_nn : 0 ≤ Real.log K := Real.log_nonneg (by linarith)
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have h2K_pos : 0 < 2 * K ^ T₀ := by positivity
  have hlog_2KT : Real.log (2 * K ^ T₀) ≤
      ((v : ℝ) / γ) * (2 * L + 13 + 2 * Real.log L) := by
    rw [Real.log_mul (by norm_num) (pow_pos (by linarith) T₀).ne', Real.log_pow]
    have hT_K : (T₀ : ℝ) * Real.log K ≤
        ((1 + L) / (L * γ)) * ((v : ℝ) * (2 * L + 4 + 2 * Real.log L)) := by
      calc
        (T₀ : ℝ) * Real.log K ≤ ((1 + L) / (L * γ)) * Real.log K :=
          mul_le_mul_of_nonneg_right hT₀_le hlogK_nn
        _ ≤ ((1 + L) / (L * γ)) * ((v : ℝ) * (2 * L + 4 + 2 * Real.log L)) :=
          mul_le_mul_of_nonneg_left hlogK_le (by positivity)
    have hfactor : ((1 + L) / (L * γ)) * ((v : ℝ) * (2 * L + 4 + 2 * Real.log L)) =
        ((v : ℝ) / γ) * (2 * L + 6 + 4 / L + 2 * Real.log L + 2 * (Real.log L / L)) := by
      field_simp [hL_pos.ne', hγ0.ne']
      ring
    have h4div : 4 / L ≤ 4 := div_le_self (by norm_num) hL_ge1
    have hlogdiv : Real.log L / L ≤ 1 := (div_le_one hL_pos).mpr hlogL_le_L
    have hvγ_ge1 : (1 : ℝ) ≤ (v : ℝ) / γ := by
      have hv1 : (1 : ℝ) ≤ (v : ℝ) := Nat.one_le_cast.mpr hv
      exact (one_le_div hγ0).mpr (by linarith)
    have hstep1 : ((v : ℝ) / γ) * (2 * L + 6 + 4 / L + 2 * Real.log L + 2 * (Real.log L / L)) ≤
        ((v : ℝ) / γ) * (2 * L + 12 + 2 * Real.log L) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith
    rw [hfactor] at hT_K
    have hstep2 : (T₀ : ℝ) * Real.log K ≤ ((v : ℝ) / γ) * (2 * L + 12 + 2 * Real.log L) :=
      hT_K.trans hstep1
    nlinarith
  calc
    (Fintype.card ι : ℝ) ≤ 2 * K ^ T₀ := hM_le
    _ = Real.exp (Real.log (2 * K ^ T₀)) := (Real.exp_log h2K_pos).symm
    _ ≤ Real.exp (((v : ℝ) / γ) * (2 * L + 13 + 2 * Real.log L)) := Real.exp_le_exp.mpr hlog_2KT

/-- Rewriting `prop1_tight_asymptotic_ub_finite` in `(2 + prop1AsymptoticError γ)` form for
`γ ∈ (0, 1)`. -/
lemma prop1_tight_asymptotic_ub_finite_of_lt_one [DecidableEq X] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {C : Finset (X → Bool)} {v : ℕ} (hvc : classVCDim C ≤ v) (hv : 1 ≤ v)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (D : ι → X → ℝ) (c : ι → X → Bool)
    (hD : ∀ i, IsProbDist (D i)) (hcC : ∀ i, c i ∈ C)
    (hsep : ∀ i j, i ≠ j → γ ≤ disagreementOverlap (D i) (c i) (D j) (c j)) :
    (Fintype.card ι : ℝ) ≤
      Real.exp ((2 + prop1AsymptoticError γ) * ((v : ℝ) / γ) * Real.log (1 / γ)) := by
  have hmain := prop1_tight_asymptotic_ub_finite hvc hv hγ0 hγ1.le D c hD hcC hsep
  have hlog_pos : 0 < Real.log (1 / γ) := Real.log_pos ((one_lt_div hγ0).mpr hγ1)
  have hL_eq : Real.log (Real.exp 1 / γ) = 1 + Real.log (1 / γ) := by
    rw [Real.log_div (Real.exp_pos 1).ne' hγ0.ne', Real.log_exp, Real.log_div one_ne_zero hγ0.ne',
      Real.log_one, zero_sub]
    ring
  have hexp_eq :
      ((v : ℝ) / γ) *
          (2 * Real.log (Real.exp 1 / γ) + 13 + 2 * Real.log (Real.log (Real.exp 1 / γ))) =
        (2 + prop1AsymptoticError γ) * ((v : ℝ) / γ) * Real.log (1 / γ) := by
    rw [hL_eq]
    unfold prop1AsymptoticError
    field_simp [hlog_pos.ne']
    ring
  simpa [hexp_eq] using hmain

/-- The uniform-in-`v` remainder `prop1AsymptoticError γ` vanishes as `γ → 0⁺`. -/
theorem prop1_asymptotic_error_tendsto_zero :
    Filter.Tendsto prop1AsymptoticError (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  let A : ℝ := 8 / η
  have hA_pos : 0 < A := by positivity
  let M : ℝ := max 1 ((15 + 2 * max 0 (Real.log A) + 2 / A) / (η / 2))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨Real.exp (-M), Real.exp_pos (-M), fun γ hγIoi hdist => ?_⟩
  rw [Set.mem_Ioi] at hγIoi
  rw [Real.dist_eq, sub_zero, abs_of_pos hγIoi] at hdist
  have hinv_gt : Real.exp M < 1 / γ := by
    rw [lt_div_iff₀ hγIoi]
    calc
      Real.exp M * γ < Real.exp M * Real.exp (-M) :=
        mul_lt_mul_of_pos_left hdist (Real.exp_pos M)
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  set x : ℝ := Real.log (1 / γ)
  have hx_gt : M < x := by
    calc
      M = Real.log (Real.exp M) := (Real.log_exp M).symm
      _ < Real.log (1 / γ) := Real.log_lt_log (Real.exp_pos M) hinv_gt
  have hx_pos : 0 < x := lt_trans hM_pos hx_gt
  have hlog1x_nn : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith)
  have herr_nn : 0 ≤ prop1AsymptoticError γ := by
    unfold prop1AsymptoticError
    exact div_nonneg (by linarith) hx_pos.le
  have hlog1x_le : Real.log (1 + x) ≤ Real.log A + (1 + x) / A := by
    have hdiv := Real.log_le_sub_one_of_pos (div_pos (by linarith : (0 : ℝ) < 1 + x) hA_pos)
    rw [Real.log_div (by linarith) hA_pos.ne'] at hdiv
    linarith
  have hnum_le : 15 + 2 * Real.log (1 + x) ≤
      (15 + 2 * max 0 (Real.log A) + 2 / A) + (2 / A) * x := by
    have hlogA_le : Real.log A ≤ max 0 (Real.log A) := le_max_right _ _
    have hsplit : 2 * ((1 + x) / A) = 2 / A + (2 / A) * x := by ring
    linarith
  have h2divA : 2 / A = η / 4 := by
    simp only [A]
    field_simp [hη.ne']
    ring
  have hfirst_lt : (15 + 2 * max 0 (Real.log A) + 2 / A) / x < η / 2 := by
    have hM_ge : (15 + 2 * max 0 (Real.log A) + 2 / A) / (η / 2) ≤ M := le_max_right _ _
    have hnum_nn : 0 ≤ 15 + 2 * max 0 (Real.log A) + 2 / A := by
      have : 0 ≤ max 0 (Real.log A) := le_max_left _ _
      positivity
    rw [div_lt_iff₀ hx_pos]
    have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < η / 2)).mp hM_ge
    nlinarith
  have herr_lt : prop1AsymptoticError γ < η := by
    unfold prop1AsymptoticError
    calc
      (15 + 2 * Real.log (1 + x)) / x
        ≤ ((15 + 2 * max 0 (Real.log A) + 2 / A) + (2 / A) * x) / x :=
          div_le_div_of_nonneg_right hnum_le hx_pos.le
      _ = (15 + 2 * max 0 (Real.log A) + 2 / A) / x + 2 / A := by
          field_simp [hx_pos.ne']
      _ < η / 2 + η / 4 := by linarith
      _ < η := by linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg herr_nn]
  exact herr_lt

/-- **Proposition 1(b) (Uniform-in-`v` Leading Constant `2 + o_{γ → 0⁺}(1)`, Finite Domain)**:
for every `η > 0`, there exists `γ₀ ∈ (0, 1)` (independent of `v`, `X`, `C`) such that for all
`γ ∈ (0, γ₀)`, all finite domains `X`, all concept classes `C` with `classVCDim C ≤ v` (`v ≥ 1`),
and all `γ`-overlap packings over `C`,
`|ι| ≤ exp ((2 + η) * (v / γ) * log (1 / γ))` (equivalently `log |ι| ≤ (2 + η) * (v / γ) * log (1 / γ)`). -/
theorem prop1_asymptotic_const_two_finite {η : ℝ} (hη : 0 < η) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ < 1 ∧
      ∀ {γ : ℝ}, 0 < γ → γ < γ₀ →
      ∀ {X' : Type*} [Fintype X'] [DecidableEq X']
        {ι : Type*} [Fintype ι] [DecidableEq ι]
        {C : Finset (X' → Bool)} {v : ℕ},
        classVCDim C ≤ v → 1 ≤ v →
        ∀ (D : ι → X' → ℝ) (c : ι → X' → Bool),
          (∀ i, IsProbDist (D i)) → (∀ i, c i ∈ C) →
          (∀ i j, i ≠ j → γ ≤ disagreementOverlap (D i) (c i) (D j) (c j)) →
          (Fintype.card ι : ℝ) ≤ Real.exp ((2 + η) * ((v : ℝ) / γ) * Real.log (1 / γ)) := by
  have htend := (Metric.tendsto_nhdsWithin_nhds.mp prop1_asymptotic_error_tendsto_zero) η hη
  rcases htend with ⟨δ, hδ_pos, hδ⟩
  let γ₀ : ℝ := min (1 / 2) δ
  refine ⟨γ₀, lt_min (by norm_num) hδ_pos, lt_of_le_of_lt (min_le_left _ _) (by norm_num), ?_⟩
  intro γ hγ0 hγlt X' _ _ ι _ _ C v hvc hv D c hD hcC hsep
  have hγ1 : γ < 1 := lt_trans hγlt (lt_of_le_of_lt (min_le_left _ _) (by norm_num))
  have hγδ : γ < δ := lt_of_lt_of_le hγlt (min_le_right _ _)
  have herr_lt : prop1AsymptoticError γ < η := by
    have hdist : dist (prop1AsymptoticError γ) 0 < η :=
      hδ hγ0 (by rw [Real.dist_eq, sub_zero, abs_of_pos hγ0]; exact hγδ)
    rw [Real.dist_eq, sub_zero] at hdist
    exact (le_abs_self _).trans_lt hdist
  have hlog_pos : 0 < Real.log (1 / γ) := Real.log_pos ((one_lt_div hγ0).mpr hγ1)
  have hmain := prop1_tight_asymptotic_ub_finite_of_lt_one hvc hv hγ0 hγ1 D c hD hcC hsep
  refine hmain.trans (Real.exp_le_exp.mpr ?_)
  have hfac_nn : 0 ≤ ((v : ℝ) / γ) * Real.log (1 / γ) := by positivity
  calc
    (2 + prop1AsymptoticError γ) * ((v : ℝ) / γ) * Real.log (1 / γ)
      = (2 + prop1AsymptoticError γ) * (((v : ℝ) / γ) * Real.log (1 / γ)) := by ring
    _ ≤ (2 + η) * (((v : ℝ) / γ) * Real.log (1 / γ)) :=
      mul_le_mul_of_nonneg_right (by linarith) hfac_nn
    _ = (2 + η) * ((v : ℝ) / γ) * Real.log (1 / γ) := by ring

end Theorem1a

/-! ### Section 4b: General Measurable Domains — Lemma 1, Theorem 1a, & Proposition 1(b) -/

section MeasurableDomains

/-- A binary concept `c : X → Bool` on a measurable space `X` is measurable if its positive set
`{x | c x = true}` is measurable. -/
def MeasurableConcept {X : Type*} [MeasurableSpace X] (c : X → Bool) : Prop :=
  MeasurableSet {x : X | c x = true}

lemma measurableSet_eq_false_of_measurableConcept {X : Type*} [MeasurableSpace X]
    {c : X → Bool} (hc : MeasurableConcept c) :
    MeasurableSet {x : X | c x = false} := by
  have h : {x : X | c x = false} = {x : X | c x = true}ᶜ := by
    ext x; cases hcx : c x <;> simp [hcx]
  rw [h]
  exact hc.compl

lemma measurableSet_eq_bool_of_measurableConcept {X : Type*} [MeasurableSpace X]
    {c : X → Bool} (hc : MeasurableConcept c) (b : Bool) :
    MeasurableSet {x : X | c x = b} := by
  cases b
  · exact measurableSet_eq_false_of_measurableConcept hc
  · exact hc

lemma measurableSet_ne_of_measurableConcept {X : Type*} [MeasurableSpace X]
    {c₁ c₂ : X → Bool} (hc₁ : MeasurableConcept c₁) (hc₂ : MeasurableConcept c₂) :
    MeasurableSet {x : X | c₁ x ≠ c₂ x} := by
  have h : {x : X | c₁ x ≠ c₂ x} =
      ({x : X | c₁ x = true} ∩ {x : X | c₂ x = false}) ∪
      ({x : X | c₁ x = false} ∩ {x : X | c₂ x = true}) := by
    ext x; cases h1 : c₁ x <;> cases h2 : c₂ x <;> simp [h1, h2]
  rw [h]
  exact (hc₁.inter (measurableSet_eq_false_of_measurableConcept hc₂)).union
    ((measurableSet_eq_false_of_measurableConcept hc₁).inter hc₂)

private lemma ac_add_right {X : Type*} [MeasurableSpace X] (D₁ D₂ : Measure X) :
    D₁ ≪ D₁ + D₂ :=
  Measure.AbsolutelyContinuous.mk fun s _ h0 => by
    rw [add_apply, add_eq_zero] at h0
    exact h0.1

private lemma ac_add_left {X : Type*} [MeasurableSpace X] (D₁ D₂ : Measure X) :
    D₂ ≪ D₁ + D₂ :=
  Measure.AbsolutelyContinuous.mk fun s _ h0 => by
    rw [add_apply, add_eq_zero] at h0
    exact h0.2

lemma measurableSet_eq_of_measurableConcept {X : Type*} [MeasurableSpace X]
    {c₁ c₂ : X → Bool} (hc₁ : MeasurableConcept c₁) (hc₂ : MeasurableConcept c₂) :
    MeasurableSet {x : X | c₁ x = c₂ x} := by
  have h : {x : X | c₁ x = c₂ x} = {x : X | c₁ x ≠ c₂ x}ᶜ := by
    ext x; simp
  rw [h]
  exact (measurableSet_ne_of_measurableConcept hc₁ hc₂).compl

/-- General measurable-domain hypothesis error:
`err_{D,c}(h) = (D {x | h x ≠ c x}).toReal`. -/
noncomputable def measConceptErr {X : Type*} [MeasurableSpace X]
    (D : Measure X) (c h : X → Bool) : ℝ :=
  (D {x : X | h x ≠ c x}).toReal

lemma measConceptErr_nonneg {X : Type*} [MeasurableSpace X]
    (D : Measure X) (c h : X → Bool) :
    0 ≤ measConceptErr D c h :=
  ENNReal.toReal_nonneg

/-- Disagreement overlap with respect to an explicit dominating measure `μ`:
`Δ_μ(D₁, c₁; D₂, c₂) = (∫⁻ x in {c₁ ≠ c₂}, min (dD₁/dμ) (dD₂/dμ) ∂μ).toReal`. -/
noncomputable def measDisagreementOverlapWith {X : Type*} [MeasurableSpace X]
    (μ D₁ : Measure X) (c₁ : X → Bool) (D₂ : Measure X) (c₂ : X → Bool) : ℝ :=
  (∫⁻ x in {x : X | c₁ x ≠ c₂ x}, min (D₁.rnDeriv μ x) (D₂.rnDeriv μ x) ∂μ).toReal

/-- Canonical disagreement overlap on a general measurable space, using `μ = D₁ + D₂`.
`measDisagreementOverlap_eq_of_dominating` proves this equals `measDisagreementOverlapWith μ`
for every `σ`-finite dominating measure `μ` with `D₁ ≪ μ` and `D₂ ≪ μ`. -/
noncomputable def measDisagreementOverlap {X : Type*} [MeasurableSpace X]
    (D₁ : Measure X) (c₁ : X → Bool) (D₂ : Measure X) (c₂ : X → Bool) : ℝ :=
  measDisagreementOverlapWith (D₁ + D₂) D₁ c₁ D₂ c₂

/-- General measurable-domain `α`-conflict: no measurable hypothesis `h : X → Bool`
simultaneously achieves error `≤ α` on both `(D₁, c₁)` and `(D₂, c₂)`. -/
def MeasAlphaConflict {X : Type*} [MeasurableSpace X]
    (α : ℝ) (D₁ : Measure X) (c₁ : X → Bool) (D₂ : Measure X) (c₂ : X → Bool) : Prop :=
  ∀ h : X → Bool, MeasurableConcept h →
    ¬ (measConceptErr D₁ c₁ h ≤ α ∧ measConceptErr D₂ c₂ h ≤ α)

/-- Measurable Bayes-optimal hypothesis attaining the infimum in Lemma 1 with respect to
any dominating measure `μ` (choosing the heavier Radon–Nikodym density on `{c₁ ≠ c₂}`). -/
noncomputable def measOptimalHypothesis {X : Type*} [MeasurableSpace X]
    (D₁ D₂ μ : Measure X) (c₁ c₂ : X → Bool) : X → Bool :=
  fun x =>
    if c₁ x = c₂ x then c₁ x
    else if D₂.rnDeriv μ x ≤ D₁.rnDeriv μ x then c₁ x else c₂ x

lemma measurableConcept_measOptimalHypothesis {X : Type*} [MeasurableSpace X]
    (D₁ D₂ μ : Measure X) {c₁ c₂ : X → Bool}
    (hc₁ : MeasurableConcept c₁) (hc₂ : MeasurableConcept c₂) :
    MeasurableConcept (measOptimalHypothesis D₁ D₂ μ c₁ c₂) := by
  unfold MeasurableConcept measOptimalHypothesis
  have hle : MeasurableSet {x : X | D₂.rnDeriv μ x ≤ D₁.rnDeriv μ x} :=
    measurableSet_le (Measure.measurable_rnDeriv D₂ μ) (Measure.measurable_rnDeriv D₁ μ)
  have heq :
      {x : X | (if c₁ x = c₂ x then c₁ x
                else if D₂.rnDeriv μ x ≤ D₁.rnDeriv μ x then c₁ x else c₂ x) = true} =
      ({x : X | c₁ x = c₂ x} ∩ {x : X | c₁ x = true}) ∪
      ({x : X | c₁ x ≠ c₂ x} ∩
        (({x : X | D₂.rnDeriv μ x ≤ D₁.rnDeriv μ x} ∩ {x : X | c₁ x = true}) ∪
         ({x : X | D₂.rnDeriv μ x ≤ D₁.rnDeriv μ x}ᶜ ∩ {x : X | c₂ x = true}))) := by
    ext x
    by_cases h12 : c₁ x = c₂ x
    · simp [h12]
    · by_cases hD : D₂.rnDeriv μ x ≤ D₁.rnDeriv μ x <;> simp [h12, hD]
  rw [heq]
  exact ((measurableSet_eq_of_measurableConcept hc₁ hc₂).inter hc₁).union
    ((measurableSet_ne_of_measurableConcept hc₁ hc₂).inter
      ((hle.inter hc₁).union (hle.compl.inter hc₂)))

lemma measDisagreementOverlapWith_le_err_add {X : Type*} [MeasurableSpace X]
    {D₁ D₂ μ : Measure X} [IsFiniteMeasure D₁] [IsFiniteMeasure D₂] [SigmaFinite μ]
    (h₁ : D₁ ≪ μ) (h₂ : D₂ ≪ μ)
    {c₁ c₂ h : X → Bool} (hc₁ : MeasurableConcept c₁) (hc₂ : MeasurableConcept c₂)
    (hh : MeasurableConcept h) :
    measDisagreementOverlapWith μ D₁ c₁ D₂ c₂ ≤
      measConceptErr D₁ c₁ h + measConceptErr D₂ c₂ h := by
  have hs₁ : MeasurableSet {x : X | h x ≠ c₁ x} := measurableSet_ne_of_measurableConcept hh hc₁
  have hs₂ : MeasurableSet {x : X | h x ≠ c₂ x} := measurableSet_ne_of_measurableConcept hh hc₂
  have hs₁₂ : MeasurableSet {x : X | c₁ x ≠ c₂ x} := measurableSet_ne_of_measurableConcept hc₁ hc₂
  have hD₁_eq : D₁ {x : X | h x ≠ c₁ x} =
      ∫⁻ x, Set.indicator {x : X | h x ≠ c₁ x} (D₁.rnDeriv μ) x ∂μ := by
    rw [lintegral_indicator hs₁, Measure.setLIntegral_rnDeriv' h₁ hs₁]
  have hD₂_eq : D₂ {x : X | h x ≠ c₂ x} =
      ∫⁻ x, Set.indicator {x : X | h x ≠ c₂ x} (D₂.rnDeriv μ) x ∂μ := by
    rw [lintegral_indicator hs₂, Measure.setLIntegral_rnDeriv' h₂ hs₂]
  have hΔ_eq :
      (∫⁻ x in {x : X | c₁ x ≠ c₂ x}, min (D₁.rnDeriv μ x) (D₂.rnDeriv μ x) ∂μ) =
        ∫⁻ x, Set.indicator {x : X | c₁ x ≠ c₂ x}
          (fun x => min (D₁.rnDeriv μ x) (D₂.rnDeriv μ x)) x ∂μ :=
    (lintegral_indicator hs₁₂ _).symm
  have hle_enn :
      (∫⁻ x in {x : X | c₁ x ≠ c₂ x}, min (D₁.rnDeriv μ x) (D₂.rnDeriv μ x) ∂μ) ≤
        D₁ {x : X | h x ≠ c₁ x} + D₂ {x : X | h x ≠ c₂ x} := by
    rw [hΔ_eq, hD₁_eq, hD₂_eq,
      ← lintegral_add_left ((Measure.measurable_rnDeriv D₁ μ).indicator hs₁)]
    refine lintegral_mono fun x => ?_
    simp only [Set.indicator, Set.mem_ofPred_eq]
    by_cases h12 : c₁ x = c₂ x
    · simp [h12]
    · by_cases h1 : h x = c₁ x
      · simp [h12, h1]
      · simp [h12, h1]
  have hfin : D₁ {x : X | h x ≠ c₁ x} + D₂ {x : X | h x ≠ c₂ x} ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨measure_ne_top D₁ _, measure_ne_top D₂ _⟩
  unfold measDisagreementOverlapWith measConceptErr
  rw [← ENNReal.toReal_add (measure_ne_top D₁ _) (measure_ne_top D₂ _)]
  exact ENNReal.toReal_mono hfin hle_enn

lemma meas_err_add_optimalHypothesis {X : Type*} [MeasurableSpace X]
    {D₁ D₂ μ : Measure X} [IsFiniteMeasure D₁] [IsFiniteMeasure D₂] [SigmaFinite μ]
    (h₁ : D₁ ≪ μ) (h₂ : D₂ ≪ μ)
    {c₁ c₂ : X → Bool} (hc₁ : MeasurableConcept c₁) (hc₂ : MeasurableConcept c₂) :
    measConceptErr D₁ c₁ (measOptimalHypothesis D₁ D₂ μ c₁ c₂) +
      measConceptErr D₂ c₂ (measOptimalHypothesis D₁ D₂ μ c₁ c₂) =
      measDisagreementOverlapWith μ D₁ c₁ D₂ c₂ := by
  let hstar := measOptimalHypothesis D₁ D₂ μ c₁ c₂
  have hh : MeasurableConcept hstar :=
    measurableConcept_measOptimalHypothesis D₁ D₂ μ hc₁ hc₂
  have hs₁ : MeasurableSet {x : X | hstar x ≠ c₁ x} := measurableSet_ne_of_measurableConcept hh hc₁
  have hs₂ : MeasurableSet {x : X | hstar x ≠ c₂ x} := measurableSet_ne_of_measurableConcept hh hc₂
  have hs₁₂ : MeasurableSet {x : X | c₁ x ≠ c₂ x} := measurableSet_ne_of_measurableConcept hc₁ hc₂
  have heq_enn :
      D₁ {x : X | hstar x ≠ c₁ x} + D₂ {x : X | hstar x ≠ c₂ x} =
        ∫⁻ x in {x : X | c₁ x ≠ c₂ x}, min (D₁.rnDeriv μ x) (D₂.rnDeriv μ x) ∂μ := by
    rw [← Measure.setLIntegral_rnDeriv' h₁ hs₁, ← Measure.setLIntegral_rnDeriv' h₂ hs₂,
      ← lintegral_indicator hs₁, ← lintegral_indicator hs₂,
      ← lintegral_add_left ((Measure.measurable_rnDeriv D₁ μ).indicator hs₁),
      ← lintegral_indicator hs₁₂]
    refine lintegral_congr fun x => ?_
    simp only [hstar, measOptimalHypothesis, Set.indicator, Set.mem_ofPred_eq]
    by_cases h12 : c₁ x = c₂ x
    · simp [h12]
    · by_cases hD : D₂.rnDeriv μ x ≤ D₁.rnDeriv μ x
      · simp [h12, hD]
      · have hD' : D₁.rnDeriv μ x ≤ D₂.rnDeriv μ x := le_of_not_ge hD
        have h21 : c₂ x ≠ c₁ x := Ne.symm h12
        simp [h12, hD, h21, min_eq_left hD']
  unfold measDisagreementOverlapWith measConceptErr
  rw [← ENNReal.toReal_add (measure_ne_top D₁ _) (measure_ne_top D₂ _), heq_enn]

/-- **Lemma 1 on General Measurable Spaces (Exact Infimum Identity with Arbitrary Dominating
Measure `μ`)**: for any finite measures `D₁, D₂` dominated by a `σ`-finite measure `μ` and any
measurable concepts `c₁, c₂`,
`⨅ (h : {h // MeasurableConcept h}), (err_{D₁,c₁}(h) + err_{D₂,c₂}(h)) = Δ_μ(D₁,c₁; D₂,c₂)`. -/
theorem measLemma1_iInf_err_add_eq_overlapWith {X : Type*} [MeasurableSpace X]
    {D₁ D₂ μ : Measure X} [IsFiniteMeasure D₁] [IsFiniteMeasure D₂] [SigmaFinite μ]
    (h₁ : D₁ ≪ μ) (h₂ : D₂ ≪ μ)
    {c₁ c₂ : X → Bool} (hc₁ : MeasurableConcept c₁) (hc₂ : MeasurableConcept c₂) :
    (⨅ h : {h : X → Bool // MeasurableConcept h},
        (measConceptErr D₁ c₁ h.1 + measConceptErr D₂ c₂ h.1)) =
      measDisagreementOverlapWith μ D₁ c₁ D₂ c₂ := by
  have : Nonempty {h : X → Bool // MeasurableConcept h} :=
    ⟨⟨fun _ => false, by simp [MeasurableConcept]⟩⟩
  apply le_antisymm
  · have hbdd : BddBelow (Set.range fun h : {h : X → Bool // MeasurableConcept h} =>
        measConceptErr D₁ c₁ h.1 + measConceptErr D₂ c₂ h.1) :=
      ⟨measDisagreementOverlapWith μ D₁ c₁ D₂ c₂, by
        rintro _ ⟨h, rfl⟩
        exact measDisagreementOverlapWith_le_err_add h₁ h₂ hc₁ hc₂ h.2⟩
    let hstar : {h : X → Bool // MeasurableConcept h} :=
      ⟨measOptimalHypothesis D₁ D₂ μ c₁ c₂,
        measurableConcept_measOptimalHypothesis D₁ D₂ μ hc₁ hc₂⟩
    calc
      (⨅ h : {h : X → Bool // MeasurableConcept h},
          (measConceptErr D₁ c₁ h.1 + measConceptErr D₂ c₂ h.1))
        ≤ measConceptErr D₁ c₁ hstar.1 + measConceptErr D₂ c₂ hstar.1 := ciInf_le hbdd hstar
      _ = measDisagreementOverlapWith μ D₁ c₁ D₂ c₂ :=
        meas_err_add_optimalHypothesis h₁ h₂ hc₁ hc₂
  · exact le_ciInf fun h => measDisagreementOverlapWith_le_err_add h₁ h₂ hc₁ hc₂ h.2

/-- **Independence of Dominating Measure (`lem:conflict`)**:
for any `σ`-finite measure `μ` dominating finite measures `D₁, D₂` and any measurable concepts
`c₁, c₂`, `Δ_μ(D₁, c₁; D₂, c₂)` equals the canonical overlap `measDisagreementOverlap D₁ c₁ D₂ c₂`
(computed with `D₁ + D₂`). -/
theorem measDisagreementOverlap_eq_of_dominating {X : Type*} [MeasurableSpace X]
    {D₁ D₂ μ : Measure X} [IsFiniteMeasure D₁] [IsFiniteMeasure D₂] [SigmaFinite μ]
    (h₁ : D₁ ≪ μ) (h₂ : D₂ ≪ μ)
    {c₁ c₂ : X → Bool} (hc₁ : MeasurableConcept c₁) (hc₂ : MeasurableConcept c₂) :
    measDisagreementOverlap D₁ c₁ D₂ c₂ = measDisagreementOverlapWith μ D₁ c₁ D₂ c₂ := by
  unfold measDisagreementOverlap
  rw [← measLemma1_iInf_err_add_eq_overlapWith (ac_add_right D₁ D₂) (ac_add_left D₁ D₂) hc₁ hc₂,
    measLemma1_iInf_err_add_eq_overlapWith h₁ h₂ hc₁ hc₂]

/-- **Lemma 1 on General Measurable Spaces (Canonical Infimum Identity)**. -/
theorem measLemma1_iInf_err_add_eq_overlap {X : Type*} [MeasurableSpace X]
    (D₁ D₂ : Measure X) [IsFiniteMeasure D₁] [IsFiniteMeasure D₂]
    {c₁ c₂ : X → Bool} (hc₁ : MeasurableConcept c₁) (hc₂ : MeasurableConcept c₂) :
    (⨅ h : {h : X → Bool // MeasurableConcept h},
        (measConceptErr D₁ c₁ h.1 + measConceptErr D₂ c₂ h.1)) =
      measDisagreementOverlap D₁ c₁ D₂ c₂ :=
  measLemma1_iInf_err_add_eq_overlapWith (ac_add_right D₁ D₂) (ac_add_left D₁ D₂) hc₁ hc₂

/-- **Lemma 1 on General Measurable Spaces (Sufficient Condition)**:
`Δ(D₁, c₁; D₂, c₂) > 2α → MeasAlphaConflict α D₁ c₁ D₂ c₂`. -/
theorem measLemma1_alphaConflict_of_two_mul_lt_overlap {X : Type*} [MeasurableSpace X]
    {α : ℝ} {D₁ D₂ : Measure X} [IsFiniteMeasure D₁] [IsFiniteMeasure D₂]
    {c₁ c₂ : X → Bool} (hc₁ : MeasurableConcept c₁) (hc₂ : MeasurableConcept c₂)
    (hΔ : 2 * α < measDisagreementOverlap D₁ c₁ D₂ c₂) :
    MeasAlphaConflict α D₁ c₁ D₂ c₂ := by
  intro h hh ⟨he₁, he₂⟩
  have hle := measDisagreementOverlapWith_le_err_add
    (ac_add_right D₁ D₂) (ac_add_left D₁ D₂) hc₁ hc₂ hh
  unfold measDisagreementOverlap at hΔ
  linarith

/-- **Lemma 1 on General Measurable Spaces (Necessary Condition)**:
`MeasAlphaConflict α D₁ c₁ D₂ c₂ → Δ(D₁, c₁; D₂, c₂) > α`. -/
theorem measLemma1_alpha_lt_overlap_of_alphaConflict {X : Type*} [MeasurableSpace X]
    {α : ℝ} {D₁ D₂ : Measure X} [IsFiniteMeasure D₁] [IsFiniteMeasure D₂]
    {c₁ c₂ : X → Bool} (hc₁ : MeasurableConcept c₁) (hc₂ : MeasurableConcept c₂)
    (hconf : MeasAlphaConflict α D₁ c₁ D₂ c₂) :
    α < measDisagreementOverlap D₁ c₁ D₂ c₂ := by
  by_contra hle
  push Not at hle
  let hstar := measOptimalHypothesis D₁ D₂ (D₁ + D₂) c₁ c₂
  have hh : MeasurableConcept hstar :=
    measurableConcept_measOptimalHypothesis D₁ D₂ (D₁ + D₂) hc₁ hc₂
  have hsum : measConceptErr D₁ c₁ hstar + measConceptErr D₂ c₂ hstar =
      measDisagreementOverlap D₁ c₁ D₂ c₂ :=
    meas_err_add_optimalHypothesis (ac_add_right D₁ D₂) (ac_add_left D₁ D₂) hc₁ hc₂
  have hn1 := measConceptErr_nonneg D₁ c₁ hstar
  have hn2 := measConceptErr_nonneg D₂ c₂ hstar
  exact hconf hstar hh ⟨by linarith, by linarith⟩

/-- General measurable-domain bridge to `DPTheory.tvProb`:
for any probability measures `D₁, D₂` and measurable concepts `c₁, c₂`,
`measDisagreementOverlap D₁ c₁ D₂ c₂ ≤ 1 - DPTheory.tvProb D₁ D₂`. -/
theorem measDisagreementOverlap_le_one_sub_tvProb {X : Type*} [MeasurableSpace X]
    (D₁ D₂ : Measure X) [IsProbabilityMeasure D₁] [IsProbabilityMeasure D₂]
    {c₁ c₂ : X → Bool} (hc₁ : MeasurableConcept c₁) (hc₂ : MeasurableConcept c₂) :
    measDisagreementOverlap D₁ c₁ D₂ c₂ ≤ 1 - DPTheory.tvProb D₁ D₂ := by
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition D₁ D₂
  have htv : DPTheory.tvProb D₁ D₂ = (D₂ s).toReal - (D₁ s).toReal :=
    DPTheory.tvProb_eq_of_isHahnDecomposition D₁ D₂ hs
  have hD₂_compl : (D₂ sᶜ).toReal = 1 - (D₂ s).toReal := by
    rw [measure_compl hs.measurableSet (measure_ne_top D₂ s), measure_univ,
      ENNReal.toReal_sub_of_le ((measure_mono (Set.subset_univ s)).trans_eq measure_univ)
        ENNReal.one_ne_top, ENNReal.toReal_one]
  classical
  let h : X → Bool := fun x =>
    if c₁ x = c₂ x then c₁ x else if x ∈ s then c₂ x else c₁ x
  have hh : MeasurableConcept h := by
    unfold MeasurableConcept h
    have heq : {x : X | (if c₁ x = c₂ x then c₁ x else if x ∈ s then c₂ x else c₁ x) = true} =
        ({x : X | c₁ x = c₂ x} ∩ {x : X | c₁ x = true}) ∪
        ({x : X | c₁ x ≠ c₂ x} ∩ ((s ∩ {x : X | c₂ x = true}) ∪ (sᶜ ∩ {x : X | c₁ x = true}))) := by
      ext x
      by_cases h12 : c₁ x = c₂ x
      · simp [h12]
      · by_cases hxs : x ∈ s <;> simp [h12, hxs]
    rw [heq]
    exact ((measurableSet_eq_of_measurableConcept hc₁ hc₂).inter hc₁).union
      ((measurableSet_ne_of_measurableConcept hc₁ hc₂).inter
        ((hs.measurableSet.inter hc₂).union (hs.measurableSet.compl.inter hc₁)))
  have hsub1 : {x : X | h x ≠ c₁ x} ⊆ s := by
    intro x hx
    simp only [Set.mem_ofPred_eq, h] at hx
    by_cases h12 : c₁ x = c₂ x
    · simp [h12] at hx
    · by_cases hxs : x ∈ s
      · exact hxs
      · simp [h12, hxs] at hx
  have hsub2 : {x : X | h x ≠ c₂ x} ⊆ sᶜ := by
    intro x hx
    simp only [Set.mem_ofPred_eq, h] at hx
    by_cases h12 : c₁ x = c₂ x
    · simp [h12] at hx
    · by_cases hxs : x ∈ s
      · simp [h12, hxs] at hx
      · exact hxs
  have he1 : measConceptErr D₁ c₁ h ≤ (D₁ s).toReal :=
    ENNReal.toReal_mono (measure_ne_top D₁ s) (measure_mono hsub1)
  have he2 : measConceptErr D₂ c₂ h ≤ (D₂ sᶜ).toReal :=
    ENNReal.toReal_mono (measure_ne_top D₂ sᶜ) (measure_mono hsub2)
  have hle := measDisagreementOverlapWith_le_err_add
    (ac_add_right D₁ D₂) (ac_add_left D₁ D₂) hc₁ hc₂ hh
  unfold measDisagreementOverlap
  linarith

/-- Everywhere-disagreement equality on general measurable domains:
when `c₁ x ≠ c₂ x` for all `x`,
`measDisagreementOverlap D₁ c₁ D₂ c₂ = 1 - DPTheory.tvProb D₁ D₂`. -/
theorem measDisagreementOverlap_eq_one_sub_tvProb_of_ne {X : Type*} [MeasurableSpace X]
    (D₁ D₂ : Measure X) [IsProbabilityMeasure D₁] [IsProbabilityMeasure D₂]
    {c₁ c₂ : X → Bool} (hc₁ : MeasurableConcept c₁) (hc₂ : MeasurableConcept c₂)
    (hne : ∀ x : X, c₁ x ≠ c₂ x) :
    measDisagreementOverlap D₁ c₁ D₂ c₂ = 1 - DPTheory.tvProb D₁ D₂ := by
  apply le_antisymm
  · exact measDisagreementOverlap_le_one_sub_tvProb D₁ D₂ hc₁ hc₂
  · rw [← measLemma1_iInf_err_add_eq_overlap D₁ D₂ hc₁ hc₂]
    have : Nonempty {h : X → Bool // MeasurableConcept h} :=
      ⟨⟨fun _ => false, by simp [MeasurableConcept]⟩⟩
    refine le_ciInf fun h => ?_
    let E : Set X := {x : X | h.1 x = c₁ x}
    have hE : MeasurableSet E := measurableSet_eq_of_measurableConcept h.2 hc₁
    have h1 : {x : X | h.1 x ≠ c₁ x} = Eᶜ := by
      ext x; simp [E]
    have h2 : {x : X | h.1 x ≠ c₂ x} = E := by
      ext x
      have hne_x := hne x
      cases hc1 : c₁ x <;> cases hc2 : c₂ x <;> cases hhx : h.1 x <;> simp_all [E]
    unfold measConceptErr
    rw [h1, h2]
    exact DPTheory.le_cam_two_point D₁ D₂ hE

/-- Shattering of a finite subset `s : Finset X` by an unrestricted concept class
`C : Set (X → Bool)` on an arbitrary (possibly infinite) domain `X`. -/
def SetShatters {X : Type*} (C : Set (X → Bool)) (s : Finset X) : Prop :=
  ∀ f : s → Bool, ∃ c ∈ C, ∀ x : s, c x.1 = f x

/-- General-domain VC dimension bound `d_VC(C) ≤ v` for an arbitrary concept class
`C : Set (X → Bool)` on an arbitrary domain `X`: every shattered finite set has size `≤ v`. -/
def HasVCDimLe {X : Type*} (C : Set (X → Bool)) (v : ℕ) : Prop :=
  ∀ s : Finset X, SetShatters C s → s.card ≤ v

/-- Compatibility on finite domains: `HasVCDimLe (C : Set (X → Bool)) v ↔ classVCDim C ≤ v`. -/
theorem hasVCDimLe_finset_iff {X : Type*} [Fintype X] [DecidableEq X]
    (C : Finset (X → Bool)) (v : ℕ) :
    HasVCDimLe (C : Set (X → Bool)) v ↔ classVCDim C ≤ v := by
  have hshat_iff : ∀ s : Finset X, SetShatters (C : Set (X → Bool)) s ↔
      (conceptFamily C).Shatters s := by
    intro s
    rw [shatters_conceptFamily_iff]
    constructor
    · intro h t _
      obtain ⟨c, hcC, hc⟩ := h (fun x : s => decide (x.1 ∈ t))
      exact ⟨c, hcC, fun x hx => hc ⟨x, hx⟩⟩
    · intro h f
      let t : Finset X := s.filter fun x => if hx : x ∈ s then f ⟨x, hx⟩ = true else false
      obtain ⟨c, hcC, hc⟩ := h t (Finset.filter_subset _ s)
      refine ⟨c, hcC, fun x => ?_⟩
      have hx := hc x.1 x.2
      simp only [t, Finset.mem_filter, x.2, ↓reduceDIte, true_and] at hx
      cases hf : f x <;> simp_all
  constructor
  · intro h
    unfold classVCDim Finset.vcDim
    rw [Finset.sup_le_iff]
    intro s hs
    rw [Finset.mem_shatterer] at hs
    exact h s ((hshat_iff s).mpr hs)
  · intro h s hs
    have hs' : (conceptFamily C).Shatters s := (hshat_iff s).mp hs
    exact hs'.card_le_vcDim.trans h

/-- **Finite Realized Label-Profile Coarsening Lemma**:
for any measurable space `X`, any concept class `C : Set (X → Bool)` with `HasVCDimLe C v`,
and any finite indexed family of probability measures `D_i` and measurable concepts `c_i ∈ C`,
mapping each point `x ∈ X` to its realized label vector `i ↦ c_i(x)` produces a finite domain `Y`,
pushforward probability distributions `D_fin`, and coordinate concepts `c_fin` in a finite class
`C_fin` such that:
1. `classVCDim C_fin ≤ v` (VC dimension cannot increase), and
2. `measDisagreementOverlap (D i) (c i) (D j) (c j) ≤ disagreementOverlap (D_fin i) (c_fin i) (D_fin j) (c_fin j)`
   for all `i, j` (disagreement overlap can only increase). -/
lemma exists_finite_coarsening_of_measurable.{u, v_u} {X : Type u} [MeasurableSpace X]
    {ι : Type v_u} [Fintype ι] [DecidableEq ι]
    {C : Set (X → Bool)} {v : ℕ} (hvc : HasVCDimLe C v)
    (D : ι → Measure X) [∀ i, IsProbabilityMeasure (D i)]
    (c : ι → X → Bool) (hcC : ∀ i, c i ∈ C) (hc_meas : ∀ i, MeasurableConcept (c i)) :
    ∃ (Y : Type v_u) (_ : Fintype Y) (_ : DecidableEq Y)
      (C_fin : Finset (Y → Bool))
      (D_fin : ι → Y → ℝ) (c_fin : ι → Y → Bool),
      classVCDim C_fin ≤ v ∧
      (∀ i, IsProbDist (D_fin i)) ∧
      (∀ i, c_fin i ∈ C_fin) ∧
      (∀ i j, measDisagreementOverlap (D i) (c i) (D j) (c j) ≤
        disagreementOverlap (D_fin i) (c_fin i) (D_fin j) (c_fin j)) := by
  classical
  let φ : X → (ι → Bool) := fun x i => c i x
  let Y := {y : ι → Bool // ∃ x : X, φ x = y}
  let cell : Y → Set X := fun y => {x : X | φ x = y.1}
  have hcell_meas : ∀ y : Y, MeasurableSet (cell y) := by
    intro y
    have heq : cell y = ⋂ i : ι, {x : X | c i x = y.1 i} := by
      ext x
      simp only [cell, φ, Set.mem_ofPred_eq, Set.mem_iInter, funext_iff]
    rw [heq]
    exact MeasurableSet.iInter fun i =>
      measurableSet_eq_bool_of_measurableConcept (hc_meas i) (y.1 i)
  have hcell_disj : Pairwise (fun y₁ y₂ : Y => Disjoint (cell y₁) (cell y₂)) := by
    intro y₁ y₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    apply hne
    apply Subtype.ext
    exact hx₁.symm.trans hx₂
  have hcell_union : (⋃ y : Y, cell y) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨⟨φ x, ⟨x, rfl⟩⟩, rfl⟩
  let D_fin : ι → Y → ℝ := fun i y => (D i (cell y)).toReal
  let c_fin : ι → Y → Bool := fun i y => y.1 i
  let C_fin : Finset (Y → Bool) := Finset.univ.image c_fin
  refine ⟨Y, inferInstance, inferInstance, C_fin, D_fin, c_fin, ?_, ?_, ?_, ?_⟩
  · -- VC dimension cannot increase: lift any shattered set of realized label vectors via representatives
    unfold classVCDim Finset.vcDim
    rw [Finset.sup_le_iff]
    intro S hS
    rw [Finset.mem_shatterer, shatters_conceptFamily_iff] at hS
    let rep : Y → X := fun y => Classical.choose y.2
    have hrep : ∀ y : Y, φ (rep y) = y.1 := fun y => Classical.choose_spec y.2
    have hrep_inj : Function.Injective rep := by
      intro y₁ y₂ h
      apply Subtype.ext
      calc
        y₁.1 = φ (rep y₁) := (hrep y₁).symm
        _ = φ (rep y₂) := congrArg φ h
        _ = y₂.1 := hrep y₂
    let S_X : Finset X := S.image rep
    have hcard : S_X.card = S.card := Finset.card_image_of_injective S hrep_inj
    have hshat_X : SetShatters C S_X := by
      intro f
      let t : Finset Y :=
        S.filter fun y => if hy : rep y ∈ S_X then f ⟨rep y, hy⟩ = true else false
      obtain ⟨cf, hcf_mem, hcf⟩ := hS t (Finset.filter_subset _ S)
      rcases Finset.mem_image.mp hcf_mem with ⟨i, _, rfl⟩
      refine ⟨c i, hcC i, fun x => ?_⟩
      rcases Finset.mem_image.mp x.2 with ⟨y, hyS, hyx⟩
      have hcf_y := hcf y hyS
      have hcy : c i (rep y) = c_fin i y := congrFun (hrep y) i
      have hrepx : rep y = x.1 := hyx
      have hmem : y ∈ t ↔ f x = true := by
        simp only [t, Finset.mem_filter, hyS, true_and]
        have hySX : rep y ∈ S_X := Finset.mem_image_of_mem rep hyS
        have hsub : (⟨rep y, hySX⟩ : S_X) = x := Subtype.ext hrepx
        simp [hySX, hsub]
      rw [← hrepx, hcy, hcf_y]
      cases hf : f x <;> simp_all
    rw [← hcard]
    exact hvc S_X hshat_X
  · -- Each pushforward `D_fin i` is a finite probability distribution on `Y`
    intro i
    refine ⟨fun y => ENNReal.toReal_nonneg, ?_⟩
    unfold D_fin
    have hsum_enn : ∑ y : Y, D i (cell y) = 1 := by
      have h1 : D i (⋃ y : Y, cell y) = ∑' y : Y, D i (cell y) :=
        measure_iUnion hcell_disj hcell_meas
      rw [hcell_union, measure_univ, tsum_fintype] at h1
      exact h1.symm
    rw [← ENNReal.toReal_sum (fun y _ => measure_ne_top (D i) (cell y)), hsum_enn, ENNReal.toReal_one]
  · -- Each `c_fin i` belongs to `C_fin`
    intro i
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  · -- Disagreement overlap can only increase on coarsening
    intro i j
    let μ : Measure X := D i + D j
    have h1sum : D i ≪ μ := ac_add_right (D i) (D j)
    have h2sum : D j ≪ μ := ac_add_left (D i) (D j)
    let Y_dis : Finset Y := Finset.univ.filter fun y => c_fin i y ≠ c_fin j y
    have hdis_eq : {x : X | c i x ≠ c j x} = ⋃ y ∈ (Y_dis : Set Y), cell y := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_coe, Y_dis, Finset.mem_filter,
        Finset.mem_univ, true_and, cell, φ, c_fin]
      constructor
      · intro hne
        exact ⟨⟨φ x, ⟨x, rfl⟩⟩, hne, rfl⟩
      · rintro ⟨y, hne, hy⟩
        have hi : c i x = y.1 i := congrFun hy i
        have hj : c j x = y.1 j := congrFun hy j
        rw [hi, hj]
        exact hne
    have hcell_pw : Set.PairwiseDisjoint (Y_dis : Set Y) cell :=
      fun y₁ _ y₂ _ hne => hcell_disj hne
    have hint_eq :
        (∫⁻ x in {x : X | c i x ≠ c j x},
            min ((D i).rnDeriv μ x) ((D j).rnDeriv μ x) ∂μ) =
          ∑ y ∈ Y_dis,
            ∫⁻ x in cell y, min ((D i).rnDeriv μ x) ((D j).rnDeriv μ x) ∂μ := by
      rw [hdis_eq]
      exact lintegral_biUnion_finset hcell_pw (fun y _ => hcell_meas y) _
    have hcell_le : ∀ y : Y,
        (∫⁻ x in cell y, min ((D i).rnDeriv μ x) ((D j).rnDeriv μ x) ∂μ) ≤
          min (D i (cell y)) (D j (cell y)) := by
      intro y
      refine le_min ?_ ?_
      · calc
          ∫⁻ x in cell y, min ((D i).rnDeriv μ x) ((D j).rnDeriv μ x) ∂μ
            ≤ ∫⁻ x in cell y, (D i).rnDeriv μ x ∂μ := lintegral_mono fun _ => min_le_left _ _
          _ = D i (cell y) := Measure.setLIntegral_rnDeriv' h1sum (hcell_meas y)
      · calc
          ∫⁻ x in cell y, min ((D i).rnDeriv μ x) ((D j).rnDeriv μ x) ∂μ
            ≤ ∫⁻ x in cell y, (D j).rnDeriv μ x ∂μ := lintegral_mono fun _ => min_le_right _ _
          _ = D j (cell y) := Measure.setLIntegral_rnDeriv' h2sum (hcell_meas y)
    have hmin_ne_top : ∀ y : Y, min (D i (cell y)) (D j (cell y)) ≠ ⊤ := fun y =>
      ne_top_of_le_ne_top (measure_ne_top (D i) (cell y)) (min_le_left _ _)
    have hsum_ne_top : ∑ y ∈ Y_dis, min (D i (cell y)) (D j (cell y)) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun y _ => hmin_ne_top y
    have htoReal_min : ∀ y : Y,
        (min (D i (cell y)) (D j (cell y))).toReal = min (D_fin i y) (D_fin j y) := by
      intro y
      unfold D_fin
      rcases le_total (D i (cell y)) (D j (cell y)) with hle | hle
      · rw [min_eq_left hle, min_eq_left (ENNReal.toReal_mono (measure_ne_top (D j) (cell y)) hle)]
      · rw [min_eq_right hle, min_eq_right (ENNReal.toReal_mono (measure_ne_top (D i) (cell y)) hle)]
    unfold measDisagreementOverlap measDisagreementOverlapWith disagreementOverlap
    rw [hint_eq]
    calc
      (∑ y ∈ Y_dis, ∫⁻ x in cell y, min ((D i).rnDeriv μ x) ((D j).rnDeriv μ x) ∂μ).toReal
        ≤ (∑ y ∈ Y_dis, min (D i (cell y)) (D j (cell y))).toReal :=
          ENNReal.toReal_mono hsum_ne_top (Finset.sum_le_sum fun y _ => hcell_le y)
      _ = ∑ y ∈ Y_dis, (min (D i (cell y)) (D j (cell y))).toReal :=
          ENNReal.toReal_sum fun y _ => hmin_ne_top y
      _ = ∑ y ∈ Y_dis, min (D_fin i y) (D_fin j y) :=
          Finset.sum_congr rfl fun y _ => htoReal_min y
      _ = ∑ y : Y, if c_fin i y ≠ c_fin j y then min (D_fin i y) (D_fin j y) else 0 := by
          simp only [Y_dis, Finset.sum_filter]

/-- **Theorem 1a (`v = 0` Case, General Measurable Domain & Unrestricted Class Size)**:
if `HasVCDimLe C 0`, `γ > 0`, and a finite family `(D_i, c_i)` of probability measures and
measurable concepts in `C` has pairwise `measDisagreementOverlap ≥ γ`, then `|ι| ≤ 1`. -/
theorem theorem1a_vc_zero_measurable {X : Type*} [MeasurableSpace X]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Set (X → Bool)} (hvc0 : HasVCDimLe C 0) {γ : ℝ} (hγ0 : 0 < γ)
    (D : ι → Measure X) [∀ i, IsProbabilityMeasure (D i)]
    (c : ι → X → Bool) (hcC : ∀ i, c i ∈ C) (hc_meas : ∀ i, MeasurableConcept (c i))
    (hsep : ∀ i j, i ≠ j → γ ≤ measDisagreementOverlap (D i) (c i) (D j) (c j)) :
    Fintype.card ι ≤ 1 := by
  obtain ⟨Y, _, _, C_fin, D_fin, c_fin, hvc_fin, _, hc_fin, hov_fin⟩ :=
    exists_finite_coarsening_of_measurable hvc0 D c hcC hc_meas
  exact theorem1a_vc_zero (Nat.le_zero.mp hvc_fin) hγ0 D_fin c_fin hc_fin
    (fun i j hij => (hsep i j hij).trans (hov_fin i j))

/-- **Theorem 1a (`thm:packing-ub` — Universal Distributional Packing Upper Bound, General
Measurable Domain & Unrestricted Concept Class)**:
for ANY measurable space `X` (finite or infinite, e.g. `[0, 1]` with Lebesgue measure), ANY
concept class `C : Set (X → Bool)` with `HasVCDimLe C v` (`v ≥ 1`), any `γ ∈ (0, 1]`, and any
finite family of probability measures `D_i` and measurable concepts `c_i ∈ C` with
`measDisagreementOverlap (D i) (c i) (D j) (c j) ≥ γ` for all `i ≠ j`,
`|ι| ≤ exp (17 * (v / γ) * log (e / γ))`. -/
theorem theorem1a_universal_packing_ub_measurable {X : Type*} [MeasurableSpace X]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Set (X → Bool)} {v : ℕ} (hvc : HasVCDimLe C v) (hv : 1 ≤ v)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (D : ι → Measure X) [∀ i, IsProbabilityMeasure (D i)]
    (c : ι → X → Bool) (hcC : ∀ i, c i ∈ C) (hc_meas : ∀ i, MeasurableConcept (c i))
    (hsep : ∀ i j, i ≠ j → γ ≤ measDisagreementOverlap (D i) (c i) (D j) (c j)) :
    (Fintype.card ι : ℝ) ≤ Real.exp (17 * (v : ℝ) / γ * Real.log (Real.exp 1 / γ)) := by
  obtain ⟨Y, _, _, C_fin, D_fin, c_fin, hvc_fin, hD_fin, hc_fin, hov_fin⟩ :=
    exists_finite_coarsening_of_measurable hvc D c hcC hc_meas
  exact theorem1a_universal_packing_ub hvc_fin hv hγ0 hγ1 D_fin c_fin hD_fin hc_fin
    (fun i j hij => (hsep i j hij).trans (hov_fin i j))

/-- **Proposition 1(b) (Explicit Uniform-in-`v` Tightened Bound, General Measurable Domain)**:
for ANY measurable space `X`, ANY concept class `C : Set (X → Bool)` with `HasVCDimLe C v`
(`v ≥ 1`), and any `γ ∈ (0, 1)`,
`|ι| ≤ exp ((2 + prop1AsymptoticError γ) * (v / γ) * log (1 / γ))`. -/
theorem prop1_tight_asymptotic_ub_measurable {X : Type*} [MeasurableSpace X]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Set (X → Bool)} {v : ℕ} (hvc : HasVCDimLe C v) (hv : 1 ≤ v)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (D : ι → Measure X) [∀ i, IsProbabilityMeasure (D i)]
    (c : ι → X → Bool) (hcC : ∀ i, c i ∈ C) (hc_meas : ∀ i, MeasurableConcept (c i))
    (hsep : ∀ i j, i ≠ j → γ ≤ measDisagreementOverlap (D i) (c i) (D j) (c j)) :
    (Fintype.card ι : ℝ) ≤
      Real.exp ((2 + prop1AsymptoticError γ) * ((v : ℝ) / γ) * Real.log (1 / γ)) := by
  obtain ⟨Y, _, _, C_fin, D_fin, c_fin, hvc_fin, hD_fin, hc_fin, hov_fin⟩ :=
    exists_finite_coarsening_of_measurable hvc D c hcC hc_meas
  exact prop1_tight_asymptotic_ub_finite_of_lt_one hvc_fin hv hγ0 hγ1 D_fin c_fin hD_fin hc_fin
    (fun i j hij => (hsep i j hij).trans (hov_fin i j))

/-- **Proposition 1(b) (Uniform-in-`v` Leading Constant `2 + o_{γ → 0⁺}(1)`, General Measurable
Domain)**: for every `η > 0`, there exists `γ₀ ∈ (0, 1)` (independent of `v`, `X`, `C`) such that
for all `γ ∈ (0, γ₀)`, all measurable spaces `X`, all concept classes `C : Set (X → Bool)` with
`HasVCDimLe C v` (`v ≥ 1`), and all `γ`-overlap packings of probability measures and measurable
concepts in `C`, `|ι| ≤ exp ((2 + η) * (v / γ) * log (1 / γ))`. -/
theorem prop1_asymptotic_const_two_measurable.{u, v_u} {η : ℝ} (hη : 0 < η) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ < 1 ∧
      ∀ {γ : ℝ}, 0 < γ → γ < γ₀ →
      ∀ {X : Type u} [MeasurableSpace X]
        {ι : Type v_u} [Fintype ι] [DecidableEq ι]
        {C : Set (X → Bool)} {v : ℕ},
        HasVCDimLe C v → 1 ≤ v →
        ∀ (D : ι → Measure X) [∀ i, IsProbabilityMeasure (D i)]
          (c : ι → X → Bool),
          (∀ i, c i ∈ C) → (∀ i, MeasurableConcept (c i)) →
          (∀ i j, i ≠ j → γ ≤ measDisagreementOverlap (D i) (c i) (D j) (c j)) →
          (Fintype.card ι : ℝ) ≤ Real.exp ((2 + η) * ((v : ℝ) / γ) * Real.log (1 / γ)) := by
  obtain ⟨γ₀, hγ₀0, hγ₀1, hfin⟩ := prop1_asymptotic_const_two_finite.{v_u, v_u} hη
  refine ⟨γ₀, hγ₀0, hγ₀1, ?_⟩
  intro γ hγ0 hγlt X _ ι _ _ C v hvc hv D _ c hcC hc_meas hsep
  obtain ⟨Y, _, _, C_fin, D_fin, c_fin, hvc_fin, hD_fin, hc_fin, hov_fin⟩ :=
    exists_finite_coarsening_of_measurable hvc D c hcC hc_meas
  exact hfin hγ0 hγlt hvc_fin hv D_fin c_fin hD_fin hc_fin
    (fun i j hij => (hsep i j hij).trans (hov_fin i j))

end MeasurableDomains

/-! ### Section 5: Corollary 1 (`cor:barrier`), Fixed-Dataset DP Packing, & Genuine DP-PAC Corollaries -/

section Corollary1

/-- The `sep`-packing number `ℳ(P, sep)` of an arbitrary (possibly infinite) subset `P` of a
pseudometric space `M`, defined as the supremum in `ℝ≥0∞` over cardinalities of all finite
`sep`-separated subsets `P₀ ⊆ P`. -/
noncomputable def metricPackingNumber {M : Type*} [PseudoMetricSpace M]
    (P : Set M) (sep : ℝ) : ℝ≥0∞ :=
  ⨆ (P₀ : Finset M) (_ : (P₀ : Set M) ⊆ P)
    (_ : ∀ x ∈ P₀, ∀ y ∈ P₀, x ≠ y → sep ≤ dist x y), (P₀.card : ℝ≥0∞)

/-- **Corollary 1 (`cor:barrier` — Unique-Decoding / Integral Packing Barrier, General Measurable
Domain & Arbitrary Parameter Set)**:
let `X` be any measurable space, `C : Set (X → Bool)` any concept class with `HasVCDimLe C v`
(`v ≥ 1`), `α ∈ (0, 1/2)`, `r > 0`, and `P : Set M` any (possibly infinite) subset of a
pseudometric measurable space `M`. If each `p ∈ P` has a realizable task `(D p, c p)`
(`IsProbabilityMeasure (D p)`, `c p ∈ C`, `MeasurableConcept (c p)`) and a (possibly randomized)
decoder `Φ : (X → Bool) → Measure M` satisfies `Φ h (Metric.ball p r) > 1/2` for every measurable
`h` with `measConceptErr (D p) (c p) h ≤ α`, then the `2r`-packing number of `P` satisfies
`metricPackingNumber P (2 * r) ≤ ENNReal.ofReal (exp (17 * (v / α) * log (e / α)))`. -/
theorem corollary1_unique_decoding_barrier_measurable
    {X M : Type*} [MeasurableSpace X] [PseudoMetricSpace M] [MeasurableSpace M]
    {C : Set (X → Bool)} {v : ℕ} (hvc : HasVCDimLe C v) (hv : 1 ≤ v)
    {α r : ℝ} (hα0 : 0 < α) (hαhalf : α < 1 / 2) (_hr0 : 0 < r)
    (P : Set M)
    (D : M → Measure X) [∀ p, IsProbabilityMeasure (D p)]
    (c : M → X → Bool) (hcC : ∀ p ∈ P, c p ∈ C) (hc_meas : ∀ p ∈ P, MeasurableConcept (c p))
    (Φ : (X → Bool) → Measure M) [∀ h, IsProbabilityMeasure (Φ h)]
    (hball_meas : ∀ p ∈ P, MeasurableSet (Metric.ball p r))
    (hdecode : ∀ p ∈ P, ∀ (h : X → Bool), MeasurableConcept h →
      measConceptErr (D p) (c p) h ≤ α → ENNReal.ofReal (1 / 2) < Φ h (Metric.ball p r)) :
    metricPackingNumber P (2 * r) ≤
      ENNReal.ofReal (Real.exp (17 * (v : ℝ) / α * Real.log (Real.exp 1 / α))) := by
  classical
  unfold metricPackingNumber
  refine iSup_le fun P₀ => iSup_le fun hP₀_sub => iSup_le fun hP₀_sep => ?_
  have hconf : ∀ a b : P₀, a ≠ b →
      MeasAlphaConflict α (D a.1) (c a.1) (D b.1) (c b.1) := by
    intro a b hab h hh ⟨he1, he2⟩
    have hne : a.1 ≠ b.1 := fun hEq => hab (Subtype.ext hEq)
    have hdisj : Disjoint (Metric.ball a.1 r) (Metric.ball b.1 r) := by
      rw [Set.disjoint_left]
      intro z hza hzb
      rw [Metric.mem_ball] at hza hzb
      have htri := dist_triangle a.1 z b.1
      rw [dist_comm a.1 z] at htri
      linarith [hP₀_sep a.1 a.2 b.1 b.2 hne]
    have hprob1 := hdecode a.1 (hP₀_sub a.2) h hh he1
    have hprob2 := hdecode b.1 (hP₀_sub b.2) h hh he2
    have hunion : Φ h (Metric.ball a.1 r ∪ Metric.ball b.1 r) =
        Φ h (Metric.ball a.1 r) + Φ h (Metric.ball b.1 r) :=
      measure_union hdisj (hball_meas b.1 (hP₀_sub b.2))
    have hle1 : Φ h (Metric.ball a.1 r) + Φ h (Metric.ball b.1 r) ≤ 1 := by
      rw [← hunion]
      exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ
    have hgt1 : (1 : ℝ≥0∞) < Φ h (Metric.ball a.1 r) + Φ h (Metric.ball b.1 r) := by
      have hhalf : (1 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num
      rw [hhalf]
      exact ENNReal.add_lt_add hprob1 hprob2
    exact not_lt_of_ge hle1 hgt1
  have hoverlap : ∀ a b : P₀, a ≠ b →
      α ≤ measDisagreementOverlap (D a.1) (c a.1) (D b.1) (c b.1) := fun a b hab =>
    (measLemma1_alpha_lt_overlap_of_alphaConflict
      (hc_meas a.1 (hP₀_sub a.2)) (hc_meas b.1 (hP₀_sub b.2)) (hconf a b hab)).le
  have hub := theorem1a_universal_packing_ub_measurable hvc hv hα0 (by linarith)
    (fun a : P₀ => D a.1) (fun a : P₀ => c a.1)
    (fun a => hcC a.1 (hP₀_sub a.2)) (fun a => hc_meas a.1 (hP₀_sub a.2)) hoverlap
  rw [Fintype.card_coe] at hub
  rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal hub

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **Corollary 1 (`cor:barrier` — Unique-Decoding / Integral Packing Barrier, Finite Domain)**:
if a family of realizable tasks `{(D_i, c_i)}_{i ∈ ι}` over a VC-dimension-`≤ v` class (`v ≥ 1`),
indexed by `2r`-separated points `p_i` in a pseudometric space `M` (`r > 0`), admits a (possibly
randomized) decoder `Φ : (X → Bool) → Measure M` with `Pr[dist(Φ(h), p_i) < r] > 1/2` whenever
`err_{D_i, c_i}(h) ≤ α` (`α ∈ (0, 1/2)`), then
`|ι| ≤ exp (17 * (v / α) * log (e / α))`. -/
theorem corollary1_unique_decoding_barrier
    {ι M : Type*} [Fintype ι] [DecidableEq ι] [PseudoMetricSpace M] [MeasurableSpace M]
    {C : Finset (X → Bool)} {v : ℕ} (hvc : classVCDim C ≤ v) (hv : 1 ≤ v)
    {α r : ℝ} (hα0 : 0 < α) (hαhalf : α < 1 / 2) (_hr0 : 0 < r)
    (p : ι → M) (hsep_M : ∀ i j, i ≠ j → 2 * r ≤ dist (p i) (p j))
    (D : ι → X → ℝ) (c : ι → X → Bool)
    (hD : ∀ i, IsProbDist (D i)) (hcC : ∀ i, c i ∈ C)
    (Φ : (X → Bool) → Measure M) [∀ h, IsProbabilityMeasure (Φ h)]
    (hball_meas : ∀ i, MeasurableSet (Metric.ball (p i) r))
    (hdecode : ∀ i (h : X → Bool),
      conceptErr (D i) (c i) h ≤ α → ENNReal.ofReal (1 / 2) < Φ h (Metric.ball (p i) r)) :
    (Fintype.card ι : ℝ) ≤ Real.exp (17 * (v : ℝ) / α * Real.log (Real.exp 1 / α)) := by
  have hconf : ∀ i j, i ≠ j → AlphaConflict α (D i) (c i) (D j) (c j) := by
    intro i j hij h ⟨he1, he2⟩
    have hdisj : Disjoint (Metric.ball (p i) r) (Metric.ball (p j) r) := by
      rw [Set.disjoint_left]
      intro z hzi hzj
      rw [Metric.mem_ball] at hzi hzj
      have htri := dist_triangle (p i) z (p j)
      rw [dist_comm (p i) z] at htri
      linarith [hsep_M i j hij]
    have hprob1 := hdecode i h he1
    have hprob2 := hdecode j h he2
    have hunion : Φ h (Metric.ball (p i) r ∪ Metric.ball (p j) r) =
        Φ h (Metric.ball (p i) r) + Φ h (Metric.ball (p j) r) :=
      measure_union hdisj (hball_meas j)
    have hle1 : Φ h (Metric.ball (p i) r) + Φ h (Metric.ball (p j) r) ≤ 1 := by
      rw [← hunion]
      exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ
    have hgt1 : (1 : ℝ≥0∞) < Φ h (Metric.ball (p i) r) + Φ h (Metric.ball (p j) r) := by
      have hhalf : (1 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num
      rw [hhalf]
      exact ENNReal.add_lt_add hprob1 hprob2
    exact not_lt_of_ge hle1 hgt1
  have hoverlap : ∀ i j, i ≠ j → α ≤ disagreementOverlap (D i) (c i) (D j) (c j) :=
    fun i j hij =>
      (lemma1_alpha_lt_overlap_of_alphaConflict (hD i).1 (hD j).1 (hconf i j hij)).le
  exact theorem1a_universal_packing_ub hvc hv hα0 (by linarith) D c hD hcC hoverlap

/-! #### Fixed-Dataset DP Packing Lemmas (Deterministic Witness Datasets, Not PAC Learning) -/

/-- **Fixed-Dataset Pure-DP Packing Inequality & VC Packing Ceiling**:
for a probability-guarded `ε`-PureDP mechanism `A` (`DPTheory.ProbPureDP`), fixed witness datasets
`S i` within Hamming distance `k` of a reference dataset `S₀`, and pairwise `α`-conflicting tasks
`(D i, c i)` over a VC-`≤ v` class (`v ≥ 1`), assuming fixed-dataset accuracy `1 - β_err` on each
`S i` (`0 ≤ β_err < 1`) yields `|ι| * (1 - β_err) ≤ exp (k * ε)`, while Theorem 1a independently
caps the packing size at `|ι| ≤ exp (17 * (v / α) * log (e / α))`.

**Scope note**: This is a deterministic-input packing lemma (no i.i.d. sample expectation over
`D i` is assumed, and `S i` need not be labeled by `c i`; see `fixed_dataset_not_pac_counterexample`).
For genuine DP-PAC learning guarantees, see `IsPureDPPACLearner` and
`dp_pac_packing_lower_bound_pureDP`. -/
theorem fixed_dataset_packing_barrier_pureDP
    {n v k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace (X → Bool)] [DiscreteMeasurableSpace (X → Bool)]
    {C : Finset (X → Bool)} (hvc : classVCDim C ≤ v) (hv : 1 ≤ v)
    {α ε β_err : ℝ} (hα0 : 0 < α) (hαhalf : α < 1 / 2)
    (_hβ0 : 0 ≤ β_err) (_hβ1 : β_err < 1)
    (A : (Fin n → X × Bool) → Measure (X → Bool))
    (hDP : DPTheory.ProbPureDP A DPTheory.HammingAdj ε)
    (S₀ : Fin n → X × Bool)
    (S : ι → Fin n → X × Bool) (hdist : ∀ i, DPTheory.HammingDist (S i) S₀ ≤ k)
    (D : ι → X → ℝ) (c : ι → X → Bool)
    (hD : ∀ i, IsProbDist (D i)) (hcC : ∀ i, c i ∈ C)
    (hconf : ∀ i j, i ≠ j → AlphaConflict α (D i) (c i) (D j) (c j))
    (hacc : ∀ i, ENNReal.ofReal (1 - β_err) ≤ A (S i) (accurateHypotheses α (D i) (c i))) :
    (Fintype.card ι : ℝ) * (1 - β_err) ≤ Real.exp ((k : ℝ) * ε) ∧
      (Fintype.card ι : ℝ) ≤ Real.exp (17 * (v : ℝ) / α * Real.log (Real.exp 1 / α)) := by
  have : IsProbabilityMeasure (A S₀) := hDP.1 S₀
  have hdisj : Pairwise (fun i j =>
      Disjoint (accurateHypotheses α (D i) (c i)) (accurateHypotheses α (D j) (c j))) :=
    fun i j hij => (alphaConflict_iff_disjoint_accurate (D i) (c i) (D j) (c j)).mp (hconf i j hij)
  have hlb := DPTheory.packing_lower_bound_pureDP_hamming hDP.2.2 S₀ k S hdist
    (fun i => accurateHypotheses α (D i) (c i))
    (fun _ => MeasurableSet.of_discrete)
    hdisj hacc
  have hub := theorem1a_universal_packing_ub hvc hv hα0 (by linarith) D c hD hcC
    (fun i j hij =>
      (lemma1_alpha_lt_overlap_of_alphaConflict (hD i).1 (hD j).1 (hconf i j hij)).le)
  exact ⟨hlb, hub⟩

/-- **Fixed-Dataset Approximate-DP Packing Inequality & VC Packing Ceiling**:
for a probability-guarded `(ε, δ)`-ApproxDP mechanism `A` (`DPTheory.ProbApproxDP`, `δ < 1`),
fixed witness datasets `S i` at Hamming distance `≤ k` from `S₀`, and `0 ≤ β_err < 1`,
`|ι| * (1 - β_err - δ_k) ≤ exp (k * ε)` while Theorem 1a caps `|ι|`.
Like `fixed_dataset_packing_barrier_pureDP`, this is a fixed-dataset inequality, not a PAC
theorem (see `dp_pac_packing_lower_bound_approxDP` for genuine DP-PAC learning). -/
theorem fixed_dataset_packing_barrier_approxDP
    {n v k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace (X → Bool)] [DiscreteMeasurableSpace (X → Bool)]
    {C : Finset (X → Bool)} (hvc : classVCDim C ≤ v) (hv : 1 ≤ v)
    {α ε δ β_err : ℝ} (hα0 : 0 < α) (hαhalf : α < 1 / 2)
    (_hδ1 : δ < 1) (_hβ0 : 0 ≤ β_err) (_hβ1 : β_err < 1)
    (A : (Fin n → X × Bool) → Measure (X → Bool))
    (hDP : DPTheory.ProbApproxDP A DPTheory.HammingAdj ε δ)
    (S₀ : Fin n → X × Bool)
    (S : ι → Fin n → X × Bool) (hdist : ∀ i, DPTheory.HammingDist (S i) S₀ ≤ k)
    (D : ι → X → ℝ) (c : ι → X → Bool)
    (hD : ∀ i, IsProbDist (D i)) (hcC : ∀ i, c i ∈ C)
    (hconf : ∀ i j, i ≠ j → AlphaConflict α (D i) (c i) (D j) (c j))
    (hacc : ∀ i, ENNReal.ofReal (1 - β_err) ≤ A (S i) (accurateHypotheses α (D i) (c i))) :
    (Fintype.card ι : ℝ) *
        (1 - β_err - (∑ j ∈ Finset.range k, Real.exp ((j : ℝ) * ε)) * δ) ≤
      Real.exp ((k : ℝ) * ε) ∧
      (Fintype.card ι : ℝ) ≤ Real.exp (17 * (v : ℝ) / α * Real.log (Real.exp 1 / α)) := by
  have : IsProbabilityMeasure (A S₀) := hDP.1 S₀
  have hdisj : Pairwise (fun i j =>
      Disjoint (accurateHypotheses α (D i) (c i)) (accurateHypotheses α (D j) (c j))) :=
    fun i j hij => (alphaConflict_iff_disjoint_accurate (D i) (c i) (D j) (c j)).mp (hconf i j hij)
  have hlb := DPTheory.packing_lower_bound_approxDP_hamming hDP.2.2.2 hDP.2.2.1 S₀ k S hdist
    (fun i => accurateHypotheses α (D i) (c i))
    (fun _ => MeasurableSet.of_discrete)
    hdisj hacc
  have hub := theorem1a_universal_packing_ub hvc hv hα0 (by linarith) D c hD hcC
    (fun i j hij =>
      (lemma1_alpha_lt_overlap_of_alphaConflict (hD i).1 (hD j).1 (hconf i j hij)).le)
  exact ⟨hlb, hub⟩

/-- **Fixed-Dataset Unique-Decoding Post-Processing Packing Lemma**:
composing a `ProbApproxDP` mechanism `A` with a measurable probability kernel `Φ` preserves
`ProbApproxDP`; under an **independent** postprocessed fixed-dataset success premise `hacc_post`,
group privacy yields the packing bound on the disjoint `r`-balls (`r > 0`), while Corollary 1
caps the packing size `|ι|`. For the genuine DP-PAC version that derives postprocessed expected
accuracy `q * (1 - β_err)` from PAC accuracy and a quantitative decoder guarantee `q > 1/2`, see
`dp_pac_unique_decoding_postprocess_approxDP`. -/
theorem fixed_dataset_unique_decoding_postprocess_barrier
    {n v k : ℕ} {ι M : Type*} [Fintype ι] [DecidableEq ι]
    [PseudoMetricSpace M] [MeasurableSpace M]
    [MeasurableSpace (X → Bool)] [DiscreteMeasurableSpace (X → Bool)]
    {C : Finset (X → Bool)} (hvc : classVCDim C ≤ v) (hv : 1 ≤ v)
    {α r ε δ β_err : ℝ} (hα0 : 0 < α) (hαhalf : α < 1 / 2) (hr0 : 0 < r)
    (_hδ1 : δ < 1) (_hβ0 : 0 ≤ β_err) (_hβ1 : β_err < 1)
    (A : (Fin n → X × Bool) → Measure (X → Bool))
    (hDP : DPTheory.ProbApproxDP A DPTheory.HammingAdj ε δ)
    (S₀ : Fin n → X × Bool)
    (S : ι → Fin n → X × Bool) (hdist : ∀ i, DPTheory.HammingDist (S i) S₀ ≤ k)
    (p : ι → M) (hsep_M : ∀ i j, i ≠ j → 2 * r ≤ dist (p i) (p j))
    (D : ι → X → ℝ) (c : ι → X → Bool)
    (hD : ∀ i, IsProbDist (D i)) (hcC : ∀ i, c i ∈ C)
    (Φ : (X → Bool) → Measure M) (hΦ_meas : Measurable Φ)
    [∀ h, IsProbabilityMeasure (Φ h)]
    (hball_meas : ∀ i, MeasurableSet (Metric.ball (p i) r))
    (hdecode : ∀ i (h : X → Bool),
      conceptErr (D i) (c i) h ≤ α → ENNReal.ofReal (1 / 2) < Φ h (Metric.ball (p i) r))
    (hacc_post : ∀ i, ENNReal.ofReal (1 - β_err) ≤ (A (S i)).bind Φ (Metric.ball (p i) r)) :
    DPTheory.ProbApproxDP (fun S' => (A S').bind Φ) DPTheory.HammingAdj ε δ ∧
      (Fintype.card ι : ℝ) *
          (1 - β_err - (∑ j ∈ Finset.range k, Real.exp ((j : ℝ) * ε)) * δ) ≤
        Real.exp ((k : ℝ) * ε) ∧
      (Fintype.card ι : ℝ) ≤ Real.exp (17 * (v : ℝ) / α * Real.log (Real.exp 1 / α)) := by
  have hprob_post_all : ∀ S', IsProbabilityMeasure ((A S').bind Φ) := fun S' => by
    have : IsProbabilityMeasure (A S') := hDP.1 S'
    exact ⟨by rw [Measure.bind_apply MeasurableSet.univ hΦ_meas.aemeasurable]; simp⟩
  have hDP_post : DPTheory.ProbApproxDP (fun S' => (A S').bind Φ) DPTheory.HammingAdj ε δ :=
    ⟨hprob_post_all, hDP.2.1, hDP.2.2.1, hDP.2.2.2.postprocess_bind hΦ_meas⟩
  have : IsProbabilityMeasure ((A S₀).bind Φ) := hprob_post_all S₀
  have hdisj : Pairwise (fun i j => Disjoint (Metric.ball (p i) r) (Metric.ball (p j) r)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro z hzi hzj
    rw [Metric.mem_ball] at hzi hzj
    have htri := dist_triangle (p i) z (p j)
    rw [dist_comm (p i) z] at htri
    linarith [hsep_M i j hij]
  have hlb := DPTheory.packing_lower_bound_approxDP_hamming hDP_post.2.2.2 hDP.2.2.1 S₀ k S hdist
    (fun i => Metric.ball (p i) r) hball_meas hdisj hacc_post
  have hub := corollary1_unique_decoding_barrier hvc hv hα0 hαhalf hr0 p hsep_M D c hD hcC
    Φ hball_meas hdecode
  exact ⟨hDP_post, hlb, hub⟩

/-! #### Genuine DP-PAC Learning Definitions, Counterexample, & Packing Corollaries -/

/-- The i.i.d. labeled product distribution `(D, c)^n` on `Fin n → X × Bool` for a finite-domain
distribution `D : X → ℝ` and target concept `c : X → Bool`. -/
noncomputable def labeledSampleMeasure (n : ℕ) [MeasurableSpace (Fin n → X × Bool)]
    (D : X → ℝ) (c : X → Bool) : Measure (Fin n → X × Bool) :=
  Measure.sum fun xs : Fin n → X =>
    ENNReal.ofReal (∏ i : Fin n, D (xs i)) • Measure.dirac (fun i => (xs i, c (xs i)))

omit [DecidableEq X] in
lemma isProbabilityMeasure_labeledSampleMeasure (n : ℕ) [MeasurableSpace (Fin n → X × Bool)]
    {D : X → ℝ} (hD : IsProbDist D) (c : X → Bool) :
    IsProbabilityMeasure (labeledSampleMeasure n D c) := by
  refine ⟨?_⟩
  unfold labeledSampleMeasure
  rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun xs _ => Finset.prod_nonneg fun i _ => hD.1 (xs i))]
  have hsum : ∑ xs : Fin n → X, ∏ i : Fin n, D (xs i) = 1 := by
    calc
      ∑ xs : Fin n → X, ∏ i : Fin n, D (xs i)
        = ∏ _i : Fin n, ∑ x : X, D x := (Fintype.prod_sum fun _ x => D x).symm
      _ = ∏ _i : Fin n, (1 : ℝ) := by simp [hD.2]
      _ = 1 := by simp
  rw [hsum, ENNReal.ofReal_one]

omit [DecidableEq X] in
lemma lintegral_labeledSampleMeasure (n : ℕ) [MeasurableSpace (Fin n → X × Bool)]
    [DiscreteMeasurableSpace (Fin n → X × Bool)]
    (D : X → ℝ) (c : X → Bool) (F : (Fin n → X × Bool) → ℝ≥0∞) :
    ∫⁻ S, F S ∂(labeledSampleMeasure n D c) =
      ∑ xs : Fin n → X,
        ENNReal.ofReal (∏ i : Fin n, D (xs i)) * F (fun i => (xs i, c (xs i))) := by
  unfold labeledSampleMeasure
  rw [lintegral_sum_measure, tsum_fintype]
  refine Finset.sum_congr rfl fun xs _ => ?_
  rw [lintegral_smul_measure, smul_eq_mul, lintegral_dirac' _ (Measurable.of_discrete)]

/-- A genuine pure `ε`-DP `(α, β)`-PAC learner for a concept class `C` on finite domain `X`,
allowing arbitrary Boolean output hypotheses `X → Bool`, requiring `DPTheory.ProbPureDP`
(probability-measure outputs and `0 ≤ ε`), `0 ≤ β_err < 1`, and expected accuracy at least
`1 - β_err` over `n` i.i.d. labeled examples `(D, c)^n` for EVERY target `c ∈ C` and EVERY
distribution `D` on `X`. -/
def IsPureDPPACLearner (n : ℕ)
    [MeasurableSpace (Fin n → X × Bool)] [DiscreteMeasurableSpace (Fin n → X × Bool)]
    [MeasurableSpace (X → Bool)] [DiscreteMeasurableSpace (X → Bool)]
    (C : Finset (X → Bool)) (ε α β_err : ℝ)
    (A : (Fin n → X × Bool) → Measure (X → Bool)) : Prop :=
  DPTheory.ProbPureDP A DPTheory.HammingAdj ε ∧
  0 ≤ β_err ∧ β_err < 1 ∧
  ∀ c ∈ C, ∀ D : X → ℝ, IsProbDist D →
    ENNReal.ofReal (1 - β_err) ≤
      ∫⁻ S, A S (accurateHypotheses α D c) ∂(labeledSampleMeasure n D c)

/-- A genuine `(ε, δ)`-approximate-DP `(α, β)`-PAC learner for a concept class `C` on finite
domain `X`, allowing arbitrary Boolean output hypotheses `X → Bool`, requiring
`DPTheory.ProbApproxDP` (`0 ≤ ε`, `0 ≤ δ`, probability-measure outputs), `δ < 1`, `0 ≤ β_err < 1`,
and expected accuracy at least `1 - β_err` over `n` i.i.d. labeled examples `(D, c)^n` for EVERY
target `c ∈ C` and EVERY distribution `D` on `X`. -/
def IsApproxDPPACLearner (n : ℕ)
    [MeasurableSpace (Fin n → X × Bool)] [DiscreteMeasurableSpace (Fin n → X × Bool)]
    [MeasurableSpace (X → Bool)] [DiscreteMeasurableSpace (X → Bool)]
    (C : Finset (X → Bool)) (ε δ α β_err : ℝ)
    (A : (Fin n → X × Bool) → Measure (X → Bool)) : Prop :=
  DPTheory.ProbApproxDP A DPTheory.HammingAdj ε δ ∧
  δ < 1 ∧ 0 ≤ β_err ∧ β_err < 1 ∧
  ∀ c ∈ C, ∀ D : X → ℝ, IsProbDist D →
    ENNReal.ofReal (1 - β_err) ≤
      ∫⁻ S, A S (accurateHypotheses α D c) ∂(labeledSampleMeasure n D c)

/-- **Counterexample Separating Fixed-Dataset DP Packing Hypotheses from Genuine DP-PAC Learning**:
on the singleton domain `X = Unit` with both constant concepts `C = {const false, const true}`,
`n = k = 1`, `α = β = 1/4`, `ε = log 3`, `δ = 0`, the label-flipping mechanism `A` that outputs
`const (!b)` with probability `3/4` and `const b` with probability `1/4` on input label `b`:
1. satisfies `ProbPureDP A HammingAdj (Real.log 3)` (genuine probability laws on all inputs),
2. satisfies all fixed-dataset packing hypotheses (`HammingDist (S_wit i) S₀ ≤ 1`, pairwise
   `α`-conflict, and `A (S_wit i) (accurateHypotheses (1/4) D c_i) ≥ 3/4`),
3. yet achieves expected accuracy strictly `1/4` on actual i.i.d. samples from BOTH targets,
   so `¬ IsPureDPPACLearner 1 C (Real.log 3) (1/4) (1/4) A`. -/
theorem fixed_dataset_not_pac_counterexample :
    ∃ (C : Finset (Unit → Bool))
      (A : (Fin 1 → Unit × Bool) → Measure (Unit → Bool))
      (S₀ : Fin 1 → Unit × Bool)
      (S_wit : Bool → Fin 1 → Unit × Bool)
      (D : Bool → Unit → ℝ) (c : Bool → Unit → Bool),
      classVCDim C = 1 ∧
      DPTheory.ProbPureDP A DPTheory.HammingAdj (Real.log 3) ∧
      (∀ i, DPTheory.HammingDist (S_wit i) S₀ ≤ 1) ∧
      (∀ i, IsProbDist (D i) ∧ c i ∈ C) ∧
      (∀ i j, i ≠ j → AlphaConflict (1 / 4) (D i) (c i) (D j) (c j)) ∧
      (∀ i, ENNReal.ofReal (1 - 1 / 4) ≤ A (S_wit i) (accurateHypotheses (1 / 4) (D i) (c i))) ∧
      (∀ i, ∫⁻ S, A S (accurateHypotheses (1 / 4) (D i) (c i))
          ∂(labeledSampleMeasure 1 (D i) (c i)) = ENNReal.ofReal (1 / 4)) ∧
      ¬ IsPureDPPACLearner 1 C (Real.log 3) (1 / 4) (1 / 4) A := by
  let c : Bool → Unit → Bool := fun b _ => b
  let C : Finset (Unit → Bool) := Finset.univ.image c
  let D : Bool → Unit → ℝ := fun _ _ => 1
  let A : (Fin 1 → Unit × Bool) → Measure (Unit → Bool) := fun S =>
    ENNReal.ofReal (3 / 4) • Measure.dirac (c !(S 0).2) +
    ENNReal.ofReal (1 / 4) • Measure.dirac (c (S 0).2)
  let S₀ : Fin 1 → Unit × Bool := fun _ => ((), false)
  let S_wit : Bool → Fin 1 → Unit × Bool := fun i _ => ((), !i)
  have hc_inj : Function.Injective c := fun b₁ b₂ h => congrFun h ()
  have hvc : classVCDim C = 1 := by
    apply le_antisymm
    · unfold classVCDim Finset.vcDim
      rw [Finset.sup_le_iff]
      intro s _
      exact (Finset.card_le_univ s).trans (by simp)
    · have hshat : (conceptFamily C).Shatters ({()} : Finset Unit) := by
        rw [shatters_conceptFamily_iff]
        intro t ht
        rcases Finset.subset_singleton_iff.mp ht with rfl | rfl
        · exact ⟨c false, Finset.mem_image.mpr ⟨false, Finset.mem_univ _, rfl⟩,
            fun x hx => by rw [Finset.mem_singleton.mp hx]; rfl⟩
        · exact ⟨c true, Finset.mem_image.mpr ⟨true, Finset.mem_univ _, rfl⟩,
            fun x hx => by rw [Finset.mem_singleton.mp hx]; rfl⟩
      simpa [classVCDim] using hshat.card_le_vcDim
  have hprobA : ∀ S, IsProbabilityMeasure (A S) := fun S => by
    refine ⟨?_⟩
    simp only [A, FunLike.coe_add, Pi.add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hDP : DPTheory.ProbPureDP A DPTheory.HammingAdj (Real.log 3) := by
    refine ⟨hprobA, Real.log_nonneg (by norm_num), ?_⟩
    intro S₁ S₂ _ s hs
    have hexp3 : ENNReal.ofReal (Real.exp (Real.log 3)) = ENNReal.ofReal 3 := by
      rw [Real.exp_log (by norm_num)]
    rw [hexp3]
    simp only [A, FunLike.coe_add, Pi.add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hs, mul_add, ← mul_assoc]
    have hmul34 : ENNReal.ofReal 3 * ENNReal.ofReal (3 / 4) = ENNReal.ofReal (9 / 4) := by
      rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
    have hmul14 : ENNReal.ofReal 3 * ENNReal.ofReal (1 / 4) = ENNReal.ofReal (3 / 4) := by
      rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
    rw [hmul34, hmul14]
    by_cases heq : (S₁ 0).2 = (S₂ 0).2
    · rw [heq]
      gcongr <;> norm_num
    · have h1 : (!(S₁ 0).2) = (S₂ 0).2 := by cases hb1 : (S₁ 0).2 <;> cases hb2 : (S₂ 0).2 <;> simp_all
      have h2 : (S₁ 0).2 = (!(S₂ 0).2) := by cases hb1 : (S₁ 0).2 <;> cases hb2 : (S₂ 0).2 <;> simp_all
      rw [h1, h2, add_comm (ENNReal.ofReal (9 / 4) * _)]
      gcongr
      norm_num
  have hacc_eq : ∀ i : Bool, accurateHypotheses (1 / 4) (D i) (c i) = {c i} := by
    intro i
    ext h
    simp only [accurateHypotheses, Set.mem_ofPred_eq, Set.mem_singleton_iff, conceptErr,
      Fintype.sum_unique, D, c]
    constructor
    · intro hle
      funext u
      cases u
      by_contra hne
      simp [hne] at hle
      linarith
    · intro heq
      rw [heq]
      simp
  have hA_eval : ∀ (i b : Bool),
      A (fun _ => ((), b)) (accurateHypotheses (1 / 4) (D i) (c i)) =
        if b = i then ENNReal.ofReal (1 / 4) else ENNReal.ofReal (3 / 4) := by
    intro i b
    rw [hacc_eq i]
    simp only [A, FunLike.coe_add, Pi.add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator, Set.mem_singleton_iff,
      Pi.one_apply]
    cases i <;> cases b <;>
      simp [show c true ≠ c false from fun h => by simpa [c] using congrFun h (),
        show c false ≠ c true from fun h => by simpa [c] using congrFun h ()]
  have hpac_avg : ∀ i : Bool,
      ∫⁻ S, A S (accurateHypotheses (1 / 4) (D i) (c i))
        ∂(labeledSampleMeasure 1 (D i) (c i)) = ENNReal.ofReal (1 / 4) := by
    intro i
    rw [lintegral_labeledSampleMeasure]
    have huniq : ∀ xs : Fin 1 → Unit, xs = fun _ => () := fun xs => funext fun _ => rfl
    rw [Fintype.sum_eq_single (fun _ : Fin 1 => ()) (fun xs hne => absurd (huniq xs) hne)]
    simp only [D, Finset.prod_const_one, ENNReal.ofReal_one, one_mul]
    have hfun : (fun _ : Fin 1 => ((), c i ())) = (fun _ : Fin 1 => ((), i)) := rfl
    rw [hfun, hA_eval i i]
    simp
  refine ⟨C, A, S₀, S_wit, D, c, hvc, hDP, ?_, ?_, ?_, ?_, hpac_avg, ?_⟩
  · intro i
    simpa [DPTheory.HammingDist] using hammingDist_le_card_fintype (x := S_wit i) (y := S₀)
  · intro i
    exact ⟨⟨fun _ => by norm_num, by simp [D]⟩,
      Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  · intro i j hij
    rw [alphaConflict_iff_disjoint_accurate, hacc_eq i, hacc_eq j, Set.disjoint_singleton]
    exact fun h => hij (hc_inj h)
  · intro i
    have hwit : S_wit i = fun _ => ((), !i) := rfl
    rw [hwit, hA_eval i (!i)]
    have hne : (!i) ≠ i := by cases i <;> decide
    simp [hne]
    norm_num
  · intro hpac
    have hbound := hpac.2.2.2 (c false) (Finset.mem_image.mpr ⟨false, Finset.mem_univ _, rfl⟩)
      (D false) ⟨fun _ => by norm_num, by simp [D]⟩
    rw [hpac_avg false] at hbound
    have hle : (1 - 1 / 4 : ℝ) ≤ 1 / 4 :=
      (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hbound
    linarith

/-- **Genuine Pure-DP PAC Packing Lower Bound & Separate VC Packing Ceiling**:
for any genuine pure `ε`-DP `(α, β)`-PAC learner `A` (`IsPureDPPACLearner`) for `C` (`classVCDim C ≤ v`,
`v ≥ 1`) using `n` i.i.d. labeled samples, and any finite family of pairwise `α`-conflicting tasks
`(D_i, c_i)_{i ∈ ι}` (`c_i ∈ C`, `IsProbDist (D_i)`):
1. averaging `DPTheory.PureDP.event_lower_bound_avg` over `labeledSampleMeasure n (D i) (c i)`
   gives `|ι| * (1 - β) ≤ exp (n * ε)`,
2. when `1 ≤ |ι|` and `0 < ε`, this rearranges (since `0 < 1 - β`) to the sample-complexity
   lower bound `log (|ι| * (1 - β)) / ε ≤ n`,
3. independently, Theorem 1a caps the packing size itself at
   `|ι| ≤ exp (17 * (v / α) * log (e / α))` (note per Section 5.2 of the paper that this caps
   `log |ι|`, not sample complexity `n` in `1 / ε` when `ε` is small). -/
theorem dp_pac_packing_lower_bound_pureDP
    {n v : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace (Fin n → X × Bool)] [DiscreteMeasurableSpace (Fin n → X × Bool)]
    [MeasurableSpace (X → Bool)] [DiscreteMeasurableSpace (X → Bool)]
    {C : Finset (X → Bool)} (hvc : classVCDim C ≤ v) (hv : 1 ≤ v)
    {α ε β_err : ℝ} (hα0 : 0 < α) (hαhalf : α < 1 / 2)
    {A : (Fin n → X × Bool) → Measure (X → Bool)}
    (hlearner : IsPureDPPACLearner n C ε α β_err A)
    (D : ι → X → ℝ) (c : ι → X → Bool)
    (hD : ∀ i, IsProbDist (D i)) (hcC : ∀ i, c i ∈ C)
    (hconf : ∀ i j, i ≠ j → AlphaConflict α (D i) (c i) (D j) (c j)) :
    (Fintype.card ι : ℝ) * (1 - β_err) ≤ Real.exp ((n : ℝ) * ε) ∧
      (1 ≤ Fintype.card ι → 0 < ε →
        Real.log ((Fintype.card ι : ℝ) * (1 - β_err)) / ε ≤ (n : ℝ)) ∧
      (Fintype.card ι : ℝ) ≤ Real.exp (17 * (v : ℝ) / α * Real.log (Real.exp 1 / α)) := by
  have hub := theorem1a_universal_packing_ub hvc hv hα0 (by linarith) D c hD hcC
    (fun i j hij =>
      (lemma1_alpha_lt_overlap_of_alphaConflict (hD i).1 (hD j).1 (hconf i j hij)).le)
  have hlb : (Fintype.card ι : ℝ) * (1 - β_err) ≤ Real.exp ((n : ℝ) * ε) := by
    by_cases hι : IsEmpty ι
    · simp [(Real.exp_pos _).le]
    · rw [not_isEmpty_iff] at hι
      obtain ⟨i₀⟩ := hι
      have hXne : Nonempty X := by
        by_contra hXemp
        rw [not_nonempty_iff] at hXemp
        have h0 : ∑ x : X, D i₀ x = 0 := by simp
        linarith [(hD i₀).2]
      obtain ⟨x₀⟩ := hXne
      let S₀ : Fin n → X × Bool := fun _ => (x₀, false)
      have : IsProbabilityMeasure (A S₀) := hlearner.1.1 S₀
      let E : ι → Set (X → Bool) := fun i => accurateHypotheses α (D i) (c i)
      have hdisj : Pairwise (fun i j => Disjoint (E i) (E j)) := fun i j hij =>
        (alphaConflict_iff_disjoint_accurate (D i) (c i) (D j) (c j)).mp (hconf i j hij)
      have hsum_le : ∑ i : ι, A S₀ (E i) ≤ 1 := by
        have hunion : A S₀ (⋃ i : ι, E i) = ∑ i : ι, A S₀ (E i) := by
          rw [measure_iUnion hdisj (fun _ => MeasurableSet.of_discrete), tsum_fintype]
        rw [← hunion]
        exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ
      have hstep : ∑ _i : ι, ENNReal.ofReal (1 - β_err) ≤
          ENNReal.ofReal (Real.exp ((n : ℝ) * ε)) := by
        calc
          ∑ _i : ι, ENNReal.ofReal (1 - β_err)
            ≤ ∑ i : ι, ∫⁻ S, A S (E i) ∂(labeledSampleMeasure n (D i) (c i)) :=
              Finset.sum_le_sum fun i _ => hlearner.2.2.2 (c i) (hcC i) (D i) (hD i)
          _ ≤ ∑ i : ι, ENNReal.ofReal (Real.exp ((n : ℝ) * ε)) * A S₀ (E i) := by
              refine Finset.sum_le_sum fun i _ => ?_
              have := isProbabilityMeasure_labeledSampleMeasure n (hD i) (c i)
              exact DPTheory.PureDP.event_lower_bound_avg hlearner.1.2.2
                (labeledSampleMeasure n (D i) (c i)) S₀ MeasurableSet.of_discrete
          _ = ENNReal.ofReal (Real.exp ((n : ℝ) * ε)) * ∑ i : ι, A S₀ (E i) :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ ENNReal.ofReal (Real.exp ((n : ℝ) * ε)) * 1 := by gcongr
          _ = ENNReal.ofReal (Real.exp ((n : ℝ) * ε)) := mul_one _
      have hlhs : ∑ _i : ι, ENNReal.ofReal (1 - β_err) =
          ENNReal.ofReal ((Fintype.card ι : ℝ) * (1 - β_err)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      rw [hlhs] at hstep
      exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg _)).mp hstep
  refine ⟨hlb, ?_, hub⟩
  intro hcard1 hεpos
  have hpos_lhs : 0 < (Fintype.card ι : ℝ) * (1 - β_err) := by
    have h1 : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2 : 0 < 1 - β_err := by linarith [hlearner.2.2.1]
    exact mul_pos h1 h2
  have hlog : Real.log ((Fintype.card ι : ℝ) * (1 - β_err)) ≤ (n : ℝ) * ε := by
    calc
      Real.log ((Fintype.card ι : ℝ) * (1 - β_err))
        ≤ Real.log (Real.exp ((n : ℝ) * ε)) := Real.log_le_log hpos_lhs hlb
      _ = (n : ℝ) * ε := Real.log_exp _
  exact (div_le_iff₀ hεpos).mpr hlog

/-- **Genuine Approximate-DP PAC Packing Lower Bound & Separate VC Packing Ceiling**:
for any genuine `(ε, δ)`-ApproxDP `(α, β)`-PAC learner `A` (`IsApproxDPPACLearner`) using `n`
i.i.d. labeled samples, letting `δ_n := (∑ j ∈ Finset.range n, exp (j * ε)) * δ`:
1. averaging `DPTheory.ApproxDP.event_lower_bound_avg` gives `|ι| * (1 - β - δ_n) ≤ exp (n * ε)`,
2. whenever residual success `0 < 1 - β - δ_n`, `1 ≤ |ι|`, and `0 < ε`, this rearranges to
   `log (|ι| * (1 - β - δ_n)) / ε ≤ n`,
3. independently, Theorem 1a caps `|ι| ≤ exp (17 * (v / α) * log (e / α))`. -/
theorem dp_pac_packing_lower_bound_approxDP
    {n v : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace (Fin n → X × Bool)] [DiscreteMeasurableSpace (Fin n → X × Bool)]
    [MeasurableSpace (X → Bool)] [DiscreteMeasurableSpace (X → Bool)]
    {C : Finset (X → Bool)} (hvc : classVCDim C ≤ v) (hv : 1 ≤ v)
    {α ε δ β_err : ℝ} (hα0 : 0 < α) (hαhalf : α < 1 / 2)
    {A : (Fin n → X × Bool) → Measure (X → Bool)}
    (hlearner : IsApproxDPPACLearner n C ε δ α β_err A)
    (D : ι → X → ℝ) (c : ι → X → Bool)
    (hD : ∀ i, IsProbDist (D i)) (hcC : ∀ i, c i ∈ C)
    (hconf : ∀ i j, i ≠ j → AlphaConflict α (D i) (c i) (D j) (c j)) :
    let δ_n := (∑ j ∈ Finset.range n, Real.exp ((j : ℝ) * ε)) * δ
    (Fintype.card ι : ℝ) * (1 - β_err - δ_n) ≤ Real.exp ((n : ℝ) * ε) ∧
      (1 ≤ Fintype.card ι → 0 < ε → 0 < 1 - β_err - δ_n →
        Real.log ((Fintype.card ι : ℝ) * (1 - β_err - δ_n)) / ε ≤ (n : ℝ)) ∧
      (Fintype.card ι : ℝ) ≤ Real.exp (17 * (v : ℝ) / α * Real.log (Real.exp 1 / α)) := by
  intro δ_n
  have hub := theorem1a_universal_packing_ub hvc hv hα0 (by linarith) D c hD hcC
    (fun i j hij =>
      (lemma1_alpha_lt_overlap_of_alphaConflict (hD i).1 (hD j).1 (hconf i j hij)).le)
  have hδn_nn : 0 ≤ δ_n :=
    mul_nonneg (Finset.sum_nonneg fun _ _ => Real.exp_nonneg _) hlearner.1.2.2.1
  have hlb : (Fintype.card ι : ℝ) * (1 - β_err - δ_n) ≤ Real.exp ((n : ℝ) * ε) := by
    by_cases hι : IsEmpty ι
    · simp [(Real.exp_pos _).le]
    · rw [not_isEmpty_iff] at hι
      obtain ⟨i₀⟩ := hι
      have hXne : Nonempty X := by
        by_contra hXemp
        rw [not_nonempty_iff] at hXemp
        have h0 : ∑ x : X, D i₀ x = 0 := by simp
        linarith [(hD i₀).2]
      obtain ⟨x₀⟩ := hXne
      let S₀ : Fin n → X × Bool := fun _ => (x₀, false)
      have : IsProbabilityMeasure (A S₀) := hlearner.1.1 S₀
      let E : ι → Set (X → Bool) := fun i => accurateHypotheses α (D i) (c i)
      have hdisj : Pairwise (fun i j => Disjoint (E i) (E j)) := fun i j hij =>
        (alphaConflict_iff_disjoint_accurate (D i) (c i) (D j) (c j)).mp (hconf i j hij)
      have hsum_le : ∑ i : ι, A S₀ (E i) ≤ 1 := by
        have hunion : A S₀ (⋃ i : ι, E i) = ∑ i : ι, A S₀ (E i) := by
          rw [measure_iUnion hdisj (fun _ => MeasurableSet.of_discrete), tsum_fintype]
        rw [← hunion]
        exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ
      have hstep : ∑ _i : ι, ENNReal.ofReal (1 - β_err) ≤
          ENNReal.ofReal (Real.exp ((n : ℝ) * ε)) + ∑ _i : ι, ENNReal.ofReal δ_n := by
        calc
          ∑ _i : ι, ENNReal.ofReal (1 - β_err)
            ≤ ∑ i : ι, ∫⁻ S, A S (E i) ∂(labeledSampleMeasure n (D i) (c i)) :=
              Finset.sum_le_sum fun i _ => hlearner.2.2.2.2 (c i) (hcC i) (D i) (hD i)
          _ ≤ ∑ i : ι, (ENNReal.ofReal (Real.exp ((n : ℝ) * ε)) * A S₀ (E i) +
                ENNReal.ofReal δ_n) := by
              refine Finset.sum_le_sum fun i _ => ?_
              have := isProbabilityMeasure_labeledSampleMeasure n (hD i) (c i)
              exact DPTheory.ApproxDP.event_lower_bound_avg hlearner.1.2.2.2 hlearner.1.2.2.1
                (labeledSampleMeasure n (D i) (c i)) S₀ MeasurableSet.of_discrete
          _ = (∑ i : ι, ENNReal.ofReal (Real.exp ((n : ℝ) * ε)) * A S₀ (E i)) +
                ∑ _i : ι, ENNReal.ofReal δ_n := Finset.sum_add_distrib
          _ = ENNReal.ofReal (Real.exp ((n : ℝ) * ε)) * (∑ i : ι, A S₀ (E i)) +
                ∑ _i : ι, ENNReal.ofReal δ_n := by rw [Finset.mul_sum]
          _ ≤ ENNReal.ofReal (Real.exp ((n : ℝ) * ε)) * 1 + ∑ _i : ι, ENNReal.ofReal δ_n := by
              gcongr
          _ = ENNReal.ofReal (Real.exp ((n : ℝ) * ε)) + ∑ _i : ι, ENNReal.ofReal δ_n := by
              rw [mul_one]
      have hlhs : ∑ _i : ι, ENNReal.ofReal (1 - β_err) =
          ENNReal.ofReal ((Fintype.card ι : ℝ) * (1 - β_err)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      have hrhs_sum : ∑ _i : ι, ENNReal.ofReal δ_n =
          ENNReal.ofReal ((Fintype.card ι : ℝ) * δ_n) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      rw [hlhs, hrhs_sum,
        ← ENNReal.ofReal_add (Real.exp_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hδn_nn)] at hstep
      have hreal := (ENNReal.ofReal_le_ofReal_iff
        (add_nonneg (Real.exp_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hδn_nn))).mp hstep
      linarith
  refine ⟨hlb, ?_, hub⟩
  intro hcard1 hεpos hres_pos
  have hpos_lhs : 0 < (Fintype.card ι : ℝ) * (1 - β_err - δ_n) :=
    mul_pos (Nat.cast_pos.mpr (by omega)) hres_pos
  have hlog : Real.log ((Fintype.card ι : ℝ) * (1 - β_err - δ_n)) ≤ (n : ℝ) * ε := by
    calc
      Real.log ((Fintype.card ι : ℝ) * (1 - β_err - δ_n))
        ≤ Real.log (Real.exp ((n : ℝ) * ε)) := Real.log_le_log hpos_lhs hlb
      _ = (n : ℝ) * ε := Real.log_exp _
  exact (div_le_iff₀ hεpos).mpr hlog

/-- **Genuine DP-PAC Quantitative Unique-Decoding Post-Processing Theorem (Approximate DP)**:
given a genuine `(ε, δ)`-ApproxDP `(α, β)`-PAC learner `A` (`IsApproxDPPACLearner`) and a
measurable randomized decoder `Φ : (X → Bool) → Measure M` with quantitative success probability
`q > 1/2` on `α`-accurate hypotheses (`∀ i h, err_{D_i,c_i}(h) ≤ α → q ≤ Φ h (ball (p i) r)`):
1. `S ↦ (A S).bind Φ` is `ProbApproxDP` with the same `(ε, δ)`,
2. expected decoded success on `(D_i, c_i)^n` is **derived** to be at least `q * (1 - β)` (no
   independent `hacc_post` assumption!), yielding
   `|ι| * (q * (1 - β) - δ_n) ≤ exp (n * ε)` (and rearranged sample complexity when positive),
3. Corollary 1 independently caps the packing size `|ι| ≤ exp (17 * (v / α) * log (e / α))`. -/
theorem dp_pac_unique_decoding_postprocess_approxDP
    {n v : ℕ} {ι M : Type*} [Fintype ι] [DecidableEq ι]
    [PseudoMetricSpace M] [MeasurableSpace M]
    [MeasurableSpace (Fin n → X × Bool)] [DiscreteMeasurableSpace (Fin n → X × Bool)]
    [MeasurableSpace (X → Bool)] [DiscreteMeasurableSpace (X → Bool)]
    {C : Finset (X → Bool)} (hvc : classVCDim C ≤ v) (hv : 1 ≤ v)
    {α r q ε δ β_err : ℝ} (hα0 : 0 < α) (hαhalf : α < 1 / 2) (hr0 : 0 < r)
    (hq_half : 1 / 2 < q)
    {A : (Fin n → X × Bool) → Measure (X → Bool)}
    (hlearner : IsApproxDPPACLearner n C ε δ α β_err A)
    (p : ι → M) (hsep_M : ∀ i j, i ≠ j → 2 * r ≤ dist (p i) (p j))
    (D : ι → X → ℝ) (c : ι → X → Bool)
    (hD : ∀ i, IsProbDist (D i)) (hcC : ∀ i, c i ∈ C)
    (Φ : (X → Bool) → Measure M) (hΦ_meas : Measurable Φ)
    [∀ h, IsProbabilityMeasure (Φ h)]
    (hball_meas : ∀ i, MeasurableSet (Metric.ball (p i) r))
    (hdecode : ∀ i (h : X → Bool),
      conceptErr (D i) (c i) h ≤ α → ENNReal.ofReal q ≤ Φ h (Metric.ball (p i) r)) :
    let δ_n := (∑ j ∈ Finset.range n, Real.exp ((j : ℝ) * ε)) * δ
    DPTheory.ProbApproxDP (fun S' => (A S').bind Φ) DPTheory.HammingAdj ε δ ∧
      (∀ i, ENNReal.ofReal (q * (1 - β_err)) ≤
        ∫⁻ S, (A S).bind Φ (Metric.ball (p i) r) ∂(labeledSampleMeasure n (D i) (c i))) ∧
      (Fintype.card ι : ℝ) * (q * (1 - β_err) - δ_n) ≤ Real.exp ((n : ℝ) * ε) ∧
      (1 ≤ Fintype.card ι → 0 < ε → 0 < q * (1 - β_err) - δ_n →
        Real.log ((Fintype.card ι : ℝ) * (q * (1 - β_err) - δ_n)) / ε ≤ (n : ℝ)) ∧
      (Fintype.card ι : ℝ) ≤ Real.exp (17 * (v : ℝ) / α * Real.log (Real.exp 1 / α)) := by
  intro δ_n
  have hprob_post_all : ∀ S', IsProbabilityMeasure ((A S').bind Φ) := fun S' => by
    have : IsProbabilityMeasure (A S') := hlearner.1.1 S'
    exact ⟨by rw [Measure.bind_apply MeasurableSet.univ hΦ_meas.aemeasurable]; simp⟩
  have hDP_post : DPTheory.ProbApproxDP (fun S' => (A S').bind Φ) DPTheory.HammingAdj ε δ :=
    ⟨hprob_post_all, hlearner.1.2.1, hlearner.1.2.2.1, hlearner.1.2.2.2.postprocess_bind hΦ_meas⟩
  have hq0 : 0 ≤ q := by linarith
  have hpost_pointwise : ∀ i S,
      ENNReal.ofReal q * A S (accurateHypotheses α (D i) (c i)) ≤
        (A S).bind Φ (Metric.ball (p i) r) := by
    intro i S
    rw [Measure.bind_apply (hball_meas i) hΦ_meas.aemeasurable]
    calc
      ENNReal.ofReal q * A S (accurateHypotheses α (D i) (c i))
        = ∫⁻ _h in accurateHypotheses α (D i) (c i), ENNReal.ofReal q ∂(A S) := by
            rw [setLIntegral_const]
      _ ≤ ∫⁻ h in accurateHypotheses α (D i) (c i), Φ h (Metric.ball (p i) r) ∂(A S) := by
            refine setLIntegral_mono_ae Measurable.of_discrete.aemeasurable ?_
            exact ae_of_all _ fun h hh => hdecode i h hh
      _ ≤ ∫⁻ h, Φ h (Metric.ball (p i) r) ∂(A S) :=
            setLIntegral_le_lintegral _ _
  have hpost_avg : ∀ i, ENNReal.ofReal (q * (1 - β_err)) ≤
      ∫⁻ S, (A S).bind Φ (Metric.ball (p i) r) ∂(labeledSampleMeasure n (D i) (c i)) := by
    intro i
    rw [ENNReal.ofReal_mul hq0]
    calc
      ENNReal.ofReal q * ENNReal.ofReal (1 - β_err)
        ≤ ENNReal.ofReal q *
            ∫⁻ S, A S (accurateHypotheses α (D i) (c i)) ∂(labeledSampleMeasure n (D i) (c i)) := by
          gcongr
          exact hlearner.2.2.2.2 (c i) (hcC i) (D i) (hD i)
      _ = ∫⁻ S, ENNReal.ofReal q * A S (accurateHypotheses α (D i) (c i))
            ∂(labeledSampleMeasure n (D i) (c i)) :=
          (lintegral_const_mul _ Measurable.of_discrete).symm
      _ ≤ ∫⁻ S, (A S).bind Φ (Metric.ball (p i) r) ∂(labeledSampleMeasure n (D i) (c i)) :=
          lintegral_mono fun S => hpost_pointwise i S
  have hdisj : Pairwise (fun i j => Disjoint (Metric.ball (p i) r) (Metric.ball (p j) r)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro z hzi hzj
    rw [Metric.mem_ball] at hzi hzj
    have htri := dist_triangle (p i) z (p j)
    rw [dist_comm (p i) z] at htri
    linarith [hsep_M i j hij]
  have hδn_nn : 0 ≤ δ_n :=
    mul_nonneg (Finset.sum_nonneg fun _ _ => Real.exp_nonneg _) hlearner.1.2.2.1
  have hlb : (Fintype.card ι : ℝ) * (q * (1 - β_err) - δ_n) ≤ Real.exp ((n : ℝ) * ε) := by
    by_cases hι : IsEmpty ι
    · simp [(Real.exp_pos _).le]
    · rw [not_isEmpty_iff] at hι
      obtain ⟨i₀⟩ := hι
      have hXne : Nonempty X := by
        by_contra hXemp
        rw [not_nonempty_iff] at hXemp
        have h0 : ∑ x : X, D i₀ x = 0 := by simp
        linarith [(hD i₀).2]
      obtain ⟨x₀⟩ := hXne
      let S₀ : Fin n → X × Bool := fun _ => (x₀, false)
      have : IsProbabilityMeasure ((A S₀).bind Φ) := hprob_post_all S₀
      have hsum_le : ∑ i : ι, (A S₀).bind Φ (Metric.ball (p i) r) ≤ 1 := by
        have hunion : (A S₀).bind Φ (⋃ i : ι, Metric.ball (p i) r) =
            ∑ i : ι, (A S₀).bind Φ (Metric.ball (p i) r) := by
          rw [measure_iUnion hdisj hball_meas, tsum_fintype]
        rw [← hunion]
        exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ
      have hstep : ∑ _i : ι, ENNReal.ofReal (q * (1 - β_err)) ≤
          ENNReal.ofReal (Real.exp ((n : ℝ) * ε)) + ∑ _i : ι, ENNReal.ofReal δ_n := by
        calc
          ∑ _i : ι, ENNReal.ofReal (q * (1 - β_err))
            ≤ ∑ i : ι, ∫⁻ S, (A S).bind Φ (Metric.ball (p i) r)
                ∂(labeledSampleMeasure n (D i) (c i)) :=
              Finset.sum_le_sum fun i _ => hpost_avg i
          _ ≤ ∑ i : ι, (ENNReal.ofReal (Real.exp ((n : ℝ) * ε)) *
                (A S₀).bind Φ (Metric.ball (p i) r) + ENNReal.ofReal δ_n) := by
              refine Finset.sum_le_sum fun i _ => ?_
              have := isProbabilityMeasure_labeledSampleMeasure n (hD i) (c i)
              exact DPTheory.ApproxDP.event_lower_bound_avg hDP_post.2.2.2 hlearner.1.2.2.1
                (labeledSampleMeasure n (D i) (c i)) S₀ (hball_meas i)
          _ = (∑ i : ι, ENNReal.ofReal (Real.exp ((n : ℝ) * ε)) *
                (A S₀).bind Φ (Metric.ball (p i) r)) +
                ∑ _i : ι, ENNReal.ofReal δ_n := Finset.sum_add_distrib
          _ = ENNReal.ofReal (Real.exp ((n : ℝ) * ε)) *
                (∑ i : ι, (A S₀).bind Φ (Metric.ball (p i) r)) +
                ∑ _i : ι, ENNReal.ofReal δ_n := by rw [Finset.mul_sum]
          _ ≤ ENNReal.ofReal (Real.exp ((n : ℝ) * ε)) * 1 +
                ∑ _i : ι, ENNReal.ofReal δ_n := by gcongr
          _ = ENNReal.ofReal (Real.exp ((n : ℝ) * ε)) + ∑ _i : ι, ENNReal.ofReal δ_n := by
              rw [mul_one]
      have hlhs : ∑ _i : ι, ENNReal.ofReal (q * (1 - β_err)) =
          ENNReal.ofReal ((Fintype.card ι : ℝ) * (q * (1 - β_err))) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      have hrhs_sum : ∑ _i : ι, ENNReal.ofReal δ_n =
          ENNReal.ofReal ((Fintype.card ι : ℝ) * δ_n) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      rw [hlhs, hrhs_sum,
        ← ENNReal.ofReal_add (Real.exp_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hδn_nn)] at hstep
      have hreal := (ENNReal.ofReal_le_ofReal_iff
        (add_nonneg (Real.exp_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hδn_nn))).mp hstep
      linarith
  have hdecode_strict : ∀ i (h : X → Bool),
      conceptErr (D i) (c i) h ≤ α → ENNReal.ofReal (1 / 2) < Φ h (Metric.ball (p i) r) :=
    fun i h herr =>
      lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hq_half) (hdecode i h herr)
  have hub := corollary1_unique_decoding_barrier hvc hv hα0 hαhalf hr0 p hsep_M D c hD hcC
    Φ hball_meas hdecode_strict
  refine ⟨hDP_post, hpost_avg, hlb, ?_, hub⟩
  intro hcard1 hεpos hres_pos
  have hpos_lhs : 0 < (Fintype.card ι : ℝ) * (q * (1 - β_err) - δ_n) :=
    mul_pos (Nat.cast_pos.mpr (by omega)) hres_pos
  have hlog : Real.log ((Fintype.card ι : ℝ) * (q * (1 - β_err) - δ_n)) ≤ (n : ℝ) * ε := by
    calc
      Real.log ((Fintype.card ι : ℝ) * (q * (1 - β_err) - δ_n))
        ≤ Real.log (Real.exp ((n : ℝ) * ε)) := Real.log_le_log hpos_lhs hlb
      _ = (n : ℝ) * ε := Real.log_exp _
  exact (div_le_iff₀ hεpos).mpr hlog

end Corollary1

/-! ### Section 6: Theorem 1b — Matching Distributional Packing Lower Bound (`thm:packing-lb`) -/

section Theorem1b

/-- Explicit in-order integer coordinate of the internal node at depth `ℓ` and prefix `p`
in the complete binary tree `T_k` of depth `k`:
`m(ℓ, p) = p * 2^(k - ℓ) + 2^(k - ℓ - 1) - 1`. -/
def treeNode (k : ℕ) (ℓ : Fin k) (p : ℕ) : ℕ :=
  p * 2 ^ (k - ℓ.val) + 2 ^ (k - ℓ.val - 1) - 1

lemma treeNode_add_one (k : ℕ) (ℓ : Fin k) (p : ℕ) :
    treeNode k ℓ p + 1 = (2 * p + 1) * 2 ^ (k - ℓ.val - 1) := by
  unfold treeNode
  have hpow_eq : 2 ^ (k - ℓ.val) = 2 * 2 ^ (k - ℓ.val - 1) := by
    have hk : k - ℓ.val = (k - ℓ.val - 1) + 1 := by omega
    conv_lhs => rw [hk]
    rw [pow_succ, mul_comm]
  have hpos : 1 ≤ 2 ^ (k - ℓ.val - 1) := Nat.one_le_pow _ _ (by norm_num)
  have hge1 : 1 ≤ p * 2 ^ (k - ℓ.val) + 2 ^ (k - ℓ.val - 1) := by omega
  rw [Nat.sub_add_cancel hge1, hpow_eq]
  ring

lemma treeNode_lt {k t : ℕ} (ht : t < 2 ^ k) (ℓ : Fin k) :
    treeNode k ℓ (t / 2 ^ (k - ℓ.val)) < 2 ^ k - 1 := by
  have h1 := treeNode_add_one k ℓ (t / 2 ^ (k - ℓ.val))
  have hpow_split : 2 ^ k = 2 ^ ℓ.val * 2 ^ (k - ℓ.val) := by
    rw [← pow_add, Nat.add_sub_of_le ℓ.isLt.le]
  have hp_lt : t / 2 ^ (k - ℓ.val) < 2 ^ ℓ.val := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
    rw [← hpow_split]
    exact ht
  have h2p1_lt : 2 * (t / 2 ^ (k - ℓ.val)) + 1 < 2 ^ (ℓ.val + 1) := by
    rw [pow_succ]
    omega
  have hmul_lt : (2 * (t / 2 ^ (k - ℓ.val)) + 1) * 2 ^ (k - ℓ.val - 1) < 2 ^ k := by
    calc
      (2 * (t / 2 ^ (k - ℓ.val)) + 1) * 2 ^ (k - ℓ.val - 1)
        < 2 ^ (ℓ.val + 1) * 2 ^ (k - ℓ.val - 1) :=
          Nat.mul_lt_mul_of_pos_right h2p1_lt (Nat.two_pow_pos _)
      _ = 2 ^ k := by
          rw [← pow_add]
          congr 1
          omega
  omega

/-- The `ℓ`-th internal node along the root-to-leaf path of leaf `t ∈ Fin (2^k)`. -/
def treePathNode (k : ℕ) (t : Fin (2 ^ k)) (ℓ : Fin k) : Fin (2 ^ k - 1) :=
  ⟨treeNode k ℓ (t.val / 2 ^ (k - ℓ.val)), treeNode_lt t.isLt ℓ⟩

/-- The `k` internal nodes along each root-to-leaf path are pairwise distinct (via 2-adic valuation
of `m(ℓ, p) + 1 = (2p + 1) * 2^(k - ℓ - 1)`). -/
lemma treePathNode_injective (k : ℕ) (t : Fin (2 ^ k)) :
    Function.Injective (treePathNode k t) := by
  intro ℓ₁ ℓ₂ heq
  by_contra hne
  have hval : treeNode k ℓ₁ (t.val / 2 ^ (k - ℓ₁.val)) =
      treeNode k ℓ₂ (t.val / 2 ^ (k - ℓ₂.val)) := congrArg Fin.val heq
  have haux : ∀ a b : Fin k, a.val < b.val →
      treeNode k a (t.val / 2 ^ (k - a.val)) ≠ treeNode k b (t.val / 2 ^ (k - b.val)) := by
    intro a b hab hEq
    have h1 := treeNode_add_one k a (t.val / 2 ^ (k - a.val))
    have h2 := treeNode_add_one k b (t.val / 2 ^ (k - b.val))
    have hmul : (2 * (t.val / 2 ^ (k - a.val)) + 1) * 2 ^ (k - a.val - 1) =
        (2 * (t.val / 2 ^ (k - b.val)) + 1) * 2 ^ (k - b.val - 1) := by
      omega
    have hexp : k - a.val - 1 = (b.val - a.val) + (k - b.val - 1) := by omega
    rw [hexp, pow_add, ← mul_assoc] at hmul
    have hcancel := Nat.mul_right_cancel (Nat.two_pow_pos (k - b.val - 1)) hmul
    have hdvd : 2 ∣ 2 ^ (b.val - a.val) := dvd_pow_self 2 (by omega)
    have heven : 2 ∣ 2 * (t.val / 2 ^ (k - b.val)) + 1 := by
      rw [← hcancel]
      exact dvd_mul_of_dvd_right hdvd _
    omega
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact haux ℓ₁ ℓ₂ hlt hval
  · exact haux ℓ₂ ℓ₁ hgt hval.symm

/-- Root-to-leaf path `P_t ⊆ Fin (2^k - 1)` of size `k`. -/
def treePath (k : ℕ) (t : Fin (2 ^ k)) : Finset (Fin (2 ^ k - 1)) :=
  Finset.univ.image (treePathNode k t)

lemma card_treePath (k : ℕ) (t : Fin (2 ^ k)) : (treePath k t).card = k := by
  unfold treePath
  rw [Finset.card_image_of_injective _ (treePathNode_injective k t), Finset.card_univ,
    Fintype.card_fin]

/-- Uniform distribution `D_t = Unif(P_t)` over the root-to-leaf path of leaf `t`. -/
noncomputable def treeDist (k : ℕ) (t : Fin (2 ^ k)) : Fin (2 ^ k - 1) → ℝ :=
  fun u => if u ∈ treePath k t then 1 / (k : ℝ) else 0

lemma isProbDist_treeDist {k : ℕ} (hk : 1 ≤ k) (t : Fin (2 ^ k)) : IsProbDist (treeDist k t) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨fun u => by unfold treeDist; split_ifs <;> positivity, ?_⟩
  unfold treeDist
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, card_treePath]
  exact mul_one_div_cancel hk_pos.ne'

/-- In-order threshold concept `c_t(u) = 1[u < t]` on the internal nodes `Fin (2^k - 1)`. -/
def treeConcept (k : ℕ) (t : Fin (2 ^ k)) : Fin (2 ^ k - 1) → Bool :=
  fun u => decide (u.val < t.val)

/-- Threshold concept class on the internal nodes of the depth-`k` complete binary tree. -/
def treeClass (k : ℕ) : Finset (Fin (2 ^ k - 1) → Bool) :=
  Finset.univ.image (treeConcept k)

/-- The binary-tree threshold class has exact VC dimension `1` for every `k ≥ 1`. -/
theorem classVCDim_treeClass {k : ℕ} (hk : 1 ≤ k) : classVCDim (treeClass k) = 1 := by
  apply le_antisymm
  · unfold classVCDim Finset.vcDim
    rw [Finset.sup_le_iff]
    intro S hS
    rw [Finset.mem_shatterer, shatters_conceptFamily_iff] at hS
    by_contra hgt
    have h1lt : 1 < S.card := by omega
    obtain ⟨u, hu, w, hw, huw⟩ := Finset.one_lt_card.mp h1lt
    have hno_order : ∀ a ∈ S, ∀ b ∈ S, a.val < b.val → False := by
      intro a ha b hb hab
      obtain ⟨c, hcC, hc⟩ := hS ({b} : Finset _) (Finset.singleton_subset_iff.mpr hb)
      rcases Finset.mem_image.mp hcC with ⟨t, _, rfl⟩
      have ha_eq := hc a ha
      have hb_eq := hc b hb
      have hne_ab : a ≠ b := fun h => by rw [h] at hab; exact lt_irrefl _ hab
      simp only [Finset.mem_singleton, hne_ab, decide_false, treeConcept, decide_eq_false_iff_not,
        decide_true, decide_eq_true_eq] at ha_eq hb_eq
      omega
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huw) with hlt | hgt'
    · exact hno_order u hu w hw hlt
    · exact hno_order w hw u hu hgt'
  · have h2k : 2 ≤ 2 ^ k := by
      calc
        2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    let u₀ : Fin (2 ^ k - 1) := ⟨0, by omega⟩
    have hshat : (conceptFamily (treeClass k)).Shatters ({u₀} : Finset _) := by
      rw [shatters_conceptFamily_iff]
      intro T hT
      rcases Finset.subset_singleton_iff.mp hT with rfl | rfl
      · refine ⟨treeConcept k ⟨0, by omega⟩,
          Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩, fun x hx => ?_⟩
        rw [Finset.mem_singleton.mp hx]
        simp [treeConcept, u₀]
      · refine ⟨treeConcept k ⟨1, by omega⟩,
          Finset.mem_image.mpr ⟨⟨1, by omega⟩, Finset.mem_univ _, rfl⟩, fun x hx => ?_⟩
        rw [Finset.mem_singleton.mp hx]
        simp [treeConcept, u₀]
    have h1 := hshat.card_le_vcDim
    simpa [classVCDim] using h1

/-- Lowest common ancestor lemma: any two distinct leaves `t₁ < t₂` share an internal node on their
root-to-leaf paths where `c_{t₁}` and `c_{t₂}` disagree. -/
lemma tree_lca_disagreement {k : ℕ} {t₁ t₂ : Fin (2 ^ k)} (hlt : t₁.val < t₂.val) :
    ∃ ℓ : Fin k,
      treePathNode k t₁ ℓ = treePathNode k t₂ ℓ ∧
      treeConcept k t₁ (treePathNode k t₁ ℓ) ≠ treeConcept k t₂ (treePathNode k t₁ ℓ) := by
  have hk1 : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    have : t₂.val < 2 ^ 0 := hk0 ▸ t₂.isLt
    omega
  let diffSet : Finset (Fin k) :=
    Finset.univ.filter fun ℓ => t₁.val / 2 ^ (k - ℓ.val - 1) ≠ t₂.val / 2 ^ (k - ℓ.val - 1)
  have hlast_mem : (⟨k - 1, by omega⟩ : Fin k) ∈ diffSet := by
    simp only [diffSet, Finset.mem_filter, Finset.mem_univ, true_and]
    have hsub : k - (k - 1) - 1 = 0 := by omega
    rw [hsub, pow_zero, Nat.div_one, Nat.div_one]
    omega
  let ℓ₀ : Fin k := diffSet.min' ⟨⟨k - 1, by omega⟩, hlast_mem⟩
  have hℓ₀_mem : ℓ₀ ∈ diffSet := Finset.min'_mem diffSet _
  have hℓ₀_ne : t₁.val / 2 ^ (k - ℓ₀.val - 1) ≠ t₂.val / 2 ^ (k - ℓ₀.val - 1) :=
    (Finset.mem_filter.mp hℓ₀_mem).2
  have hprefix_eq : t₁.val / 2 ^ (k - ℓ₀.val) = t₂.val / 2 ^ (k - ℓ₀.val) := by
    by_cases h0 : ℓ₀.val = 0
    · rw [h0, Nat.sub_zero, Nat.div_eq_of_lt t₁.isLt, Nat.div_eq_of_lt t₂.isLt]
    · let ℓp : Fin k := ⟨ℓ₀.val - 1, by omega⟩
      have hℓp_lt : ℓp < ℓ₀ := by
        show ℓ₀.val - 1 < ℓ₀.val
        omega
      have hℓp_not : ℓp ∉ diffSet := fun hmem =>
        not_le_of_gt hℓp_lt (Finset.min'_le diffSet ℓp hmem)
      simp only [diffSet, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hℓp_not
      have hexp : k - ℓp.val - 1 = k - ℓ₀.val := by
        show k - (ℓ₀.val - 1) - 1 = k - ℓ₀.val
        omega
      rw [← hexp]
      exact hℓp_not
  refine ⟨ℓ₀, ?_, ?_⟩
  · apply Fin.ext
    simp only [treePathNode, hprefix_eq]
  · set p : ℕ := t₁.val / 2 ^ (k - ℓ₀.val)
    set s : ℕ := 2 ^ (k - ℓ₀.val - 1)
    have hs_pos : 0 < s := Nat.two_pow_pos _
    have h2s : 2 ^ (k - ℓ₀.val) = 2 * s := by
      have hk : k - ℓ₀.val = (k - ℓ₀.val - 1) + 1 := by omega
      rw [hk, pow_succ, mul_comm]
    have hq1_div2 : (t₁.val / s) / 2 = p := by
      rw [Nat.div_div_eq_div_mul, mul_comm s 2, ← h2s]
    have hq2_div2 : (t₂.val / s) / 2 = p := by
      rw [Nat.div_div_eq_div_mul, mul_comm s 2, ← h2s, ← hprefix_eq]
    have hq_le : t₁.val / s ≤ t₂.val / s := Nat.div_le_div_right hlt.le
    have hq1_eq : t₁.val / s = 2 * p := by omega
    have hq2_eq : t₂.val / s = 2 * p + 1 := by omega
    have hu_succ : treeNode k ℓ₀ p + 1 = (2 * p + 1) * s := treeNode_add_one k ℓ₀ p
    have ht1_lt : t₁.val < (2 * p + 1) * s := by
      rw [← Nat.div_lt_iff_lt_mul hs_pos]
      omega
    have ht2_ge : (2 * p + 1) * s ≤ t₂.val := by
      rw [← Nat.le_div_iff_mul_le hs_pos]
      omega
    have hc1 : treeConcept k t₁ (treePathNode k t₁ ℓ₀) = false := by
      unfold treeConcept treePathNode
      dsimp only
      rw [decide_eq_false_iff_not]
      change ¬ (treeNode k ℓ₀ p < t₁.val)
      omega
    have hc2 : treeConcept k t₂ (treePathNode k t₁ ℓ₀) = true := by
      unfold treeConcept treePathNode
      dsimp only
      rw [decide_eq_true_iff]
      change treeNode k ℓ₀ p < t₂.val
      omega
    rw [hc1, hc2]
    decide

lemma tree_disagreementOverlap_ge {k : ℕ} (hk : 1 ≤ k) {t₁ t₂ : Fin (2 ^ k)} (hne : t₁ ≠ t₂) :
    1 / (k : ℝ) ≤
      disagreementOverlap (treeDist k t₁) (treeConcept k t₁) (treeDist k t₂) (treeConcept k t₂) := by
  have haux : ∀ a b : Fin (2 ^ k), a.val < b.val →
      1 / (k : ℝ) ≤
        disagreementOverlap (treeDist k a) (treeConcept k a) (treeDist k b) (treeConcept k b) := by
    intro a b hab
    obtain ⟨ℓ, hnode_eq, hdisagree⟩ := tree_lca_disagreement hab
    let u : Fin (2 ^ k - 1) := treePathNode k a ℓ
    have hdisagree' : treeConcept k a u ≠ treeConcept k b u := hdisagree
    have hu_a : u ∈ treePath k a := Finset.mem_image.mpr ⟨ℓ, Finset.mem_univ _, rfl⟩
    have hu_b : u ∈ treePath k b := Finset.mem_image.mpr ⟨ℓ, Finset.mem_univ _, hnode_eq.symm⟩
    have hterm_eq : (if treeConcept k a u ≠ treeConcept k b u then
        min (treeDist k a u) (treeDist k b u) else 0) = 1 / (k : ℝ) := by
      simp [hdisagree', treeDist, hu_a, hu_b]
    rw [← hterm_eq]
    unfold disagreementOverlap
    exact Finset.single_le_sum (f := fun x => if treeConcept k a x ≠ treeConcept k b x then
        min (treeDist k a x) (treeDist k b x) else 0)
      (fun x _ => by
        split_ifs
        · exact le_min ((isProbDist_treeDist hk a).1 x) ((isProbDist_treeDist hk b).1 x)
        · exact le_rfl)
      (Finset.mem_univ u)
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact haux t₁ t₂ hlt
  · rw [disagreementOverlap_comm]
    exact haux t₂ t₁ hgt

/-- **Theorem 1b (`v = 1` Exact Tree-Path Lower Bound)**:
for every `γ ∈ (0, 1]`, taking `k = ⌊1 / γ⌋₊`, the VC-dimension-`1` class `treeClass k` admits
`M = 2 ^ ⌊1 / γ⌋₊` pairs `(D_t, c_t)` with pairwise disagreement overlap at least `γ`. -/
theorem theorem1b_vc_one {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    let k := ⌊1 / γ⌋₊
    classVCDim (treeClass k) = 1 ∧
      Fintype.card (Fin (2 ^ k)) = 2 ^ ⌊1 / γ⌋₊ ∧
      (∀ t : Fin (2 ^ k), IsProbDist (treeDist k t) ∧ treeConcept k t ∈ treeClass k) ∧
      (∀ t₁ t₂ : Fin (2 ^ k), t₁ ≠ t₂ →
        γ ≤ disagreementOverlap (treeDist k t₁) (treeConcept k t₁)
          (treeDist k t₂) (treeConcept k t₂)) := by
  intro k
  have hk1 : 1 ≤ k := Nat.le_floor (by simpa using (one_le_div hγ0).mpr hγ1)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hγ_le_invk : γ ≤ 1 / (k : ℝ) := by
    rw [le_div_iff₀ hk_pos]
    have hfl : (k : ℝ) ≤ 1 / γ := Nat.floor_le (by positivity)
    have hmul := (le_div_iff₀ hγ0).mp hfl
    linarith
  refine ⟨classVCDim_treeClass hk1, Fintype.card_fin _, ?_, ?_⟩
  · intro t
    exact ⟨isProbDist_treeDist hk1 t, Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩⟩
  · intro t₁ t₂ hne
    exact hγ_le_invk.trans (tree_disagreementOverlap_ge hk1 hne)

/-- Product-tree concept `c_t(r, u) = treeConcept k (t r) u` on `Fin v × Fin (2^k - 1)`. -/
def prodTreeConcept (k v : ℕ) (t : Fin v → Fin (2 ^ k)) :
    Fin v × Fin (2 ^ k - 1) → Bool :=
  fun p => treeConcept k (t p.1) p.2

/-- Product-tree concept class (of VC dimension `v` whenever `k ≥ 1`; for `k = 0` the domain
`Fin v × Fin (2^0 - 1)` is empty and the VC dimension is `0`). -/
def prodTreeClass (k v : ℕ) : Finset (Fin v × Fin (2 ^ k - 1) → Bool) :=
  Finset.univ.image (prodTreeConcept k v)

/-- Uniform mixture over the `v` coordinate root-to-leaf paths. -/
noncomputable def prodTreeDist (k v : ℕ) (t : Fin v → Fin (2 ^ k)) :
    Fin v × Fin (2 ^ k - 1) → ℝ :=
  fun p => treeDist k (t p.1) p.2 / (v : ℝ)

lemma isProbDist_prodTreeDist {k v : ℕ} (hk : 1 ≤ k) (hv : 1 ≤ v)
    (t : Fin v → Fin (2 ^ k)) : IsProbDist (prodTreeDist k v t) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨fun p => div_nonneg ((isProbDist_treeDist hk (t p.1)).1 p.2) hv_pos.le, ?_⟩
  unfold prodTreeDist
  rw [Fintype.sum_prod_type]
  have hinner : ∀ r : Fin v, ∑ u : Fin (2 ^ k - 1), treeDist k (t r) u / (v : ℝ) = 1 / (v : ℝ) := by
    intro r
    rw [← Finset.sum_div, (isProbDist_treeDist hk (t r)).2]
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_one_div_cancel hv_pos.ne'

/-- Exact VC dimension of the `v`-block product-tree class for every `k ≥ 1`:
`classVCDim (prodTreeClass k v) = v`. -/
theorem classVCDim_prodTreeClass {k v : ℕ} (hk : 1 ≤ k) :
    classVCDim (prodTreeClass k v) = v := by
  apply le_antisymm
  · unfold classVCDim Finset.vcDim
    rw [Finset.sup_le_iff]
    intro S hS
    rw [Finset.mem_shatterer, shatters_conceptFamily_iff] at hS
    by_contra hgt
    have hv_lt : (Finset.univ : Finset (Fin v)).card < S.card := by
      simp [Fintype.card_fin]; omega
    obtain ⟨a, haS, b, hbS, hab, hfst⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hv_lt
        (fun x _ => Finset.mem_univ x.1)
    have hsnd_ne : a.2 ≠ b.2 := fun h => hab (Prod.ext hfst h)
    have hno_order : ∀ x ∈ S, ∀ y ∈ S, x.1 = y.1 → x.2.val < y.2.val → False := by
      intro x hx y hy h1 h2
      obtain ⟨c, hcC, hc⟩ := hS ({y} : Finset _) (Finset.singleton_subset_iff.mpr hy)
      rcases Finset.mem_image.mp hcC with ⟨t, _, rfl⟩
      have hx_eq := hc x hx
      have hy_eq := hc y hy
      have hxy : x ≠ y := fun h => by rw [h] at h2; exact lt_irrefl _ h2
      simp only [Finset.mem_singleton, hxy, decide_false, prodTreeConcept, treeConcept,
        decide_eq_false_iff_not, decide_true, decide_eq_true_eq, h1] at hx_eq hy_eq
      omega
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hsnd_ne) with hlt | hgt'
    · exact hno_order a haS b hbS hfst hlt
    · exact hno_order b hbS a haS hfst.symm hgt'
  · have h2k : 2 ≤ 2 ^ k := by
      calc
        2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    let u₀ : Fin (2 ^ k - 1) := ⟨0, by omega⟩
    let S₀ : Finset (Fin v × Fin (2 ^ k - 1)) := Finset.univ.image (fun r : Fin v => (r, u₀))
    have hS₀_card : S₀.card = v := by
      have hinj : Function.Injective (fun r : Fin v => (r, u₀)) :=
        fun _ _ h => congrArg Prod.fst h
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hshat : (conceptFamily (prodTreeClass k v)).Shatters S₀ := by
      rw [shatters_conceptFamily_iff]
      intro T _
      let t : Fin v → Fin (2 ^ k) :=
        fun r => if (r, u₀) ∈ T then ⟨1, by omega⟩ else ⟨0, by omega⟩
      refine ⟨prodTreeConcept k v t,
        Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩, fun x hx => ?_⟩
      rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
      by_cases hmem : (r, u₀) ∈ T
      · simp [prodTreeConcept, treeConcept, t, hmem, u₀]
      · simp [prodTreeConcept, treeConcept, t, hmem, u₀]
    have hle := hshat.card_le_vcDim
    rw [hS₀_card] at hle
    exact hle

/-- Disagreement overlap on the `v`-block product tree is at least `hammingDist t₁ t₂ / (v * k)`. -/
lemma prodTree_disagreementOverlap_ge {k v : ℕ} (hk : 1 ≤ k) (hv : 1 ≤ v)
    (t₁ t₂ : Fin v → Fin (2 ^ k)) :
    (hammingDist t₁ t₂ : ℝ) / ((v : ℝ) * (k : ℝ)) ≤
      disagreementOverlap (prodTreeDist k v t₁) (prodTreeConcept k v t₁)
        (prodTreeDist k v t₂) (prodTreeConcept k v t₂) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcoord : ∀ r : Fin v,
      (if t₁ r ≠ t₂ r then (1 / ((v : ℝ) * (k : ℝ))) else 0) ≤
        ∑ u : Fin (2 ^ k - 1),
          if prodTreeConcept k v t₁ (r, u) ≠ prodTreeConcept k v t₂ (r, u) then
            min (prodTreeDist k v t₁ (r, u)) (prodTreeDist k v t₂ (r, u))
          else 0 := by
    intro r
    by_cases hr : t₁ r = t₂ r
    · simp only [hr, ne_eq, not_true_eq_false, ↓reduceIte]
      exact Finset.sum_nonneg fun u _ => by
        by_cases hne : prodTreeConcept k v t₁ (r, u) ≠ prodTreeConcept k v t₂ (r, u)
        · rw [ite_eq_left_iff.mpr fun h => absurd hne h]
          exact le_min ((isProbDist_prodTreeDist hk hv t₁).1 (r, u))
            ((isProbDist_prodTreeDist hk hv t₂).1 (r, u))
        · rw [ite_eq_right_iff.mpr fun h => absurd h hne]
    · simp only [hr, ne_eq, not_false_eq_true, ↓reduceIte]
      have hfactor :
          (∑ u : Fin (2 ^ k - 1),
            if prodTreeConcept k v t₁ (r, u) ≠ prodTreeConcept k v t₂ (r, u) then
              min (prodTreeDist k v t₁ (r, u)) (prodTreeDist k v t₂ (r, u))
            else 0) =
          disagreementOverlap (treeDist k (t₁ r)) (treeConcept k (t₁ r))
            (treeDist k (t₂ r)) (treeConcept k (t₂ r)) / (v : ℝ) := by
        unfold disagreementOverlap prodTreeConcept prodTreeDist
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun u _ => ?_
        split_ifs
        · exact min_div_div_right hv_pos.le _ _
        · simp
      rw [hfactor]
      have h1 := tree_disagreementOverlap_ge hk hr
      calc
        1 / ((v : ℝ) * (k : ℝ)) = (1 / (k : ℝ)) / (v : ℝ) := by ring
        _ ≤ disagreementOverlap (treeDist k (t₁ r)) (treeConcept k (t₁ r))
              (treeDist k (t₂ r)) (treeConcept k (t₂ r)) / (v : ℝ) :=
            div_le_div_of_nonneg_right h1 hv_pos.le
  unfold disagreementOverlap
  rw [Fintype.sum_prod_type]
  calc
    (hammingDist t₁ t₂ : ℝ) / ((v : ℝ) * (k : ℝ))
      = ∑ r : Fin v, if t₁ r ≠ t₂ r then (1 / ((v : ℝ) * (k : ℝ))) else 0 := by
          unfold hammingDist
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          ring
    _ ≤ ∑ r : Fin v, ∑ u : Fin (2 ^ k - 1),
          if prodTreeConcept k v t₁ (r, u) ≠ prodTreeConcept k v t₂ (r, u) then
            min (prodTreeDist k v t₁ (r, u)) (prodTreeDist k v t₂ (r, u))
          else 0 := Finset.sum_le_sum fun r _ => hcoord r

/-- Greedy Gilbert–Varshamov packing in `(Fin q)^v`:
for `v ≥ 1`, `q ≥ 1`, and `d_min = (v + 1) / 2`, there exists a code `W ⊆ (Fin v → Fin q)`
of minimum Hamming distance at least `d_min` and size `q^v ≤ |W| * (2^v * q^(d_min - 1))`. -/
lemma exists_gilbert_varshamov_code {v q : ℕ} (hv : 1 ≤ v) (hq : 1 ≤ q) :
    ∃ W : Finset (Fin v → Fin q),
      (∀ t₁ ∈ W, ∀ t₂ ∈ W, t₁ ≠ t₂ → (v + 1) / 2 ≤ hammingDist t₁ t₂) ∧
      q ^ v ≤ W.card * (2 ^ v * q ^ ((v + 1) / 2 - 1)) := by
  classical
  set d_min : ℕ := (v + 1) / 2
  let codes : Finset (Finset (Fin v → Fin q)) :=
    Finset.univ.powerset.filter fun W =>
      ∀ t₁ ∈ W, ∀ t₂ ∈ W, t₁ ≠ t₂ → d_min ≤ hammingDist t₁ t₂
  have hemp : (∅ : Finset (Fin v → Fin q)) ∈ codes := by simp [codes]
  obtain ⟨W, hW_mem, hW_max⟩ := Finset.exists_max_image codes Finset.card ⟨∅, hemp⟩
  simp only [codes, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hW_mem
  let ball : (Fin v → Fin q) → Finset (Fin v → Fin q) :=
    fun t => Finset.univ.filter fun x => hammingDist x t < d_min
  have hcover : ∀ x : Fin v → Fin q, ∃ t ∈ W, x ∈ ball t := by
    intro x
    by_contra hno
    push Not at hno
    have hx_not_W : x ∉ W := by
      intro hxW
      have hmem : x ∈ ball x := by
        simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and, hammingDist_self]
        omega
      exact hno x hxW hmem
    have hins : insert x W ∈ codes := by
      simp only [codes, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
      intro t₁ ht₁ t₂ ht₂ hne
      rcases Finset.mem_insert.mp ht₁ with rfl | ht1W <;>
        rcases Finset.mem_insert.mp ht₂ with rfl | ht2W
      · exact absurd rfl hne
      · have hnb := hno t₂ ht2W
        simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnb
        exact hnb
      · have hnb := hno t₁ ht1W
        simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnb
        rw [hammingDist_comm]
        exact hnb
      · exact hW_mem t₁ ht1W t₂ ht2W hne
    have hle := hW_max (insert x W) hins
    rw [Finset.card_insert_of_notMem hx_not_W] at hle
    omega
  have hball_le : ∀ t : Fin v → Fin q, (ball t).card ≤ 2 ^ v * q ^ (d_min - 1) := by
    intro t
    let smallSubsets : Finset (Finset (Fin v)) :=
      (Finset.univ : Finset (Fin v)).powerset.filter fun I => I.card ≤ d_min - 1
    let slice : Finset (Fin v) → Finset (Fin v → Fin q) :=
      fun I => Finset.univ.filter fun x => ∀ r : Fin v, r ∉ I → x r = t r
    have hball_sub : ball t ⊆ smallSubsets.biUnion slice := by
      intro x hx
      simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      let I : Finset (Fin v) := Finset.univ.filter fun r => x r ≠ t r
      have hI_card : I.card ≤ d_min - 1 := by
        have hhd : I.card = hammingDist x t := rfl
        omega
      refine Finset.mem_biUnion.mpr ⟨I, ?_, ?_⟩
      · simp only [smallSubsets, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
          true_and]
        exact hI_card
      · simp only [slice, Finset.mem_filter, Finset.mem_univ, true_and]
        intro r hr
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hr
        exact hr
    have hslice_le : ∀ I ∈ smallSubsets, (slice I).card ≤ q ^ (d_min - 1) := by
      intro I hI
      have hI_card : I.card ≤ d_min - 1 := (Finset.mem_filter.mp hI).2
      let restrict : (Fin v → Fin q) → (I → Fin q) := fun x r => x r.1
      have hinj : Set.InjOn restrict (slice I : Set (Fin v → Fin q)) := by
        intro x hx y hy hxy
        have hx' : ∀ r : Fin v, r ∉ I → x r = t r := (Finset.mem_filter.mp hx).2
        have hy' : ∀ r : Fin v, r ∉ I → y r = t r := (Finset.mem_filter.mp hy).2
        funext r
        by_cases hr : r ∈ I
        · exact congrFun hxy ⟨r, hr⟩
        · rw [hx' r hr, hy' r hr]
      calc
        (slice I).card = ((slice I).image restrict).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ Fintype.card (I → Fin q) := Finset.card_le_univ _
        _ = q ^ I.card := by simp [Fintype.card_pi, Fintype.card_fin]
        _ ≤ q ^ (d_min - 1) := Nat.pow_le_pow_right hq hI_card
    have hsmall_le : smallSubsets.card ≤ 2 ^ v := by
      calc
        smallSubsets.card ≤ (Finset.univ : Finset (Fin v)).powerset.card :=
          Finset.card_filter_le _ _
        _ = 2 ^ v := by simp [Fintype.card_fin]
    calc
      (ball t).card ≤ (smallSubsets.biUnion slice).card := Finset.card_le_card hball_sub
      _ ≤ ∑ I ∈ smallSubsets, (slice I).card := Finset.card_biUnion_le
      _ ≤ ∑ _I ∈ smallSubsets, q ^ (d_min - 1) := Finset.sum_le_sum hslice_le
      _ = smallSubsets.card * q ^ (d_min - 1) := by simp
      _ ≤ 2 ^ v * q ^ (d_min - 1) := Nat.mul_le_mul_right _ hsmall_le
  have huniv_sub : (Finset.univ : Finset (Fin v → Fin q)) ⊆ W.biUnion ball := by
    intro x _
    rcases hcover x with ⟨t, htW, hxb⟩
    exact Finset.mem_biUnion.mpr ⟨t, htW, hxb⟩
  refine ⟨W, hW_mem, ?_⟩
  calc
    q ^ v = (Finset.univ : Finset (Fin v → Fin q)).card := by
      simp [Finset.card_univ, Fintype.card_pi, Fintype.card_fin]
    _ ≤ (W.biUnion ball).card := Finset.card_le_card huniv_sub
    _ ≤ ∑ t ∈ W, (ball t).card := Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ W, (2 ^ v * q ^ (d_min - 1)) := Finset.sum_le_sum fun t _ => hball_le t
    _ = W.card * (2 ^ v * q ^ (d_min - 1)) := by simp

/-- **Theorem 1b (`thm:packing-lb` — Matching Distributional Packing Lower Bound)**:
for every `v ≥ 1` and every `γ ∈ (0, 1/6]`, taking `k = ⌊1 / (2γ)⌋₊ ≥ 3`, the VC-dimension-`v`
product-tree class `prodTreeClass k v` admits a family `W` of size at least `2 ^ (v / (16 * γ))`
of realizable tasks `(D_t, c_t)` with pairwise disagreement overlap at least `γ`. -/
theorem theorem1b_general {v : ℕ} (hv : 1 ≤ v) {γ : ℝ} (hγ0 : 0 < γ) (hγ6 : γ ≤ 1 / 6) :
    let k := ⌊1 / (2 * γ)⌋₊
    classVCDim (prodTreeClass k v) = v ∧
      ∃ W : Finset (Fin v → Fin (2 ^ k)),
        (2 : ℝ) ^ ((v : ℝ) / (16 * γ)) ≤ (W.card : ℝ) ∧
        (∀ t ∈ W, IsProbDist (prodTreeDist k v t) ∧ prodTreeConcept k v t ∈ prodTreeClass k v) ∧
        (∀ t₁ ∈ W, ∀ t₂ ∈ W, t₁ ≠ t₂ →
          γ ≤ disagreementOverlap (prodTreeDist k v t₁) (prodTreeConcept k v t₁)
            (prodTreeDist k v t₂) (prodTreeConcept k v t₂)) := by
  intro k
  have h2γ_pos : 0 < 2 * γ := by linarith
  have h3_le : (3 : ℝ) ≤ 1 / (2 * γ) := (le_div_iff₀ h2γ_pos).mpr (by linarith)
  have hk3 : 3 ≤ k := Nat.le_floor h3_le
  have hk1 : 1 ≤ k := by omega
  have hq1 : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by norm_num)
  obtain ⟨W, hW_dist, hW_gv⟩ := exists_gilbert_varshamov_code (q := 2 ^ k) hv hq1
  refine ⟨classVCDim_prodTreeClass hk1, W, ?_, ?_, ?_⟩
  · -- Show 2^(v / (16 * γ)) ≤ |W| using Appendix A's identity k/2 - 1 ≥ (k+1)/8 > 1/(16γ)
    have hd_twice : 2 * ((v + 1) / 2 - 1) ≤ v := by omega
    have hq_sq : (2 ^ k) ^ (2 * ((v + 1) / 2 - 1)) ≤ (2 ^ k) ^ v :=
      Nat.pow_le_pow_right hq1 hd_twice
    have hsq_nat : (2 ^ k) ^ v ≤ W.card ^ 2 * 4 ^ v := by
      have h1 : ((2 ^ k) ^ v) ^ 2 ≤ (W.card * (2 ^ v * (2 ^ k) ^ ((v + 1) / 2 - 1))) ^ 2 :=
        Nat.pow_le_pow_left hW_gv 2
      have hrhs : (W.card * (2 ^ v * (2 ^ k) ^ ((v + 1) / 2 - 1))) ^ 2 =
          (W.card ^ 2 * 4 ^ v) * (2 ^ k) ^ (2 * ((v + 1) / 2 - 1)) := by
        have h4 : (2 ^ v) ^ 2 = 4 ^ v := by
          rw [← pow_mul, mul_comm v 2, pow_mul]
          norm_num
        have hp : ((2 ^ k) ^ ((v + 1) / 2 - 1)) ^ 2 = (2 ^ k) ^ (2 * ((v + 1) / 2 - 1)) := by
          rw [← pow_mul, mul_comm]
        calc
          (W.card * (2 ^ v * (2 ^ k) ^ ((v + 1) / 2 - 1))) ^ 2
            = W.card ^ 2 * ((2 ^ v) ^ 2 * ((2 ^ k) ^ ((v + 1) / 2 - 1)) ^ 2) := by ring
          _ = W.card ^ 2 * (4 ^ v * (2 ^ k) ^ (2 * ((v + 1) / 2 - 1))) := by rw [h4, hp]
          _ = (W.card ^ 2 * 4 ^ v) * (2 ^ k) ^ (2 * ((v + 1) / 2 - 1)) := by ring
      have h2 : (W.card ^ 2 * 4 ^ v) * (2 ^ k) ^ (2 * ((v + 1) / 2 - 1)) ≤
          (W.card ^ 2 * 4 ^ v) * (2 ^ k) ^ v := Nat.mul_le_mul_left _ hq_sq
      have hlhs : ((2 ^ k) ^ v) ^ 2 = (2 ^ k) ^ v * (2 ^ k) ^ v := sq _
      have hpos : 0 < (2 ^ k) ^ v := Nat.pow_pos (Nat.two_pow_pos k)
      exact Nat.le_of_mul_le_mul_right (by rw [← hlhs]; exact h1.trans (hrhs ▸ h2)) hpos
    have hpow_le_sq : (2 ^ (k - 2)) ^ v ≤ W.card ^ 2 := by
      have hmul : (2 ^ (k - 2)) ^ v * 4 ^ v = (2 ^ k) ^ v := by
        rw [← mul_pow]
        congr 1
        have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
        rw [h4, ← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ k)]
      have hpos4 : 0 < 4 ^ v := Nat.pow_pos (by norm_num)
      exact Nat.le_of_mul_le_mul_right (by rw [hmul]; exact hsq_nat) hpos4
    have hW_real_sq : (2 : ℝ) ^ (((k : ℝ) - 2) * (v : ℝ)) ≤ (W.card : ℝ) ^ 2 := by
      have hcast : ((2 ^ (k - 2)) ^ v : ℝ) ≤ (W.card : ℝ) ^ 2 := by exact_mod_cast hpow_le_sq
      have heq : ((2 ^ (k - 2)) ^ v : ℝ) = (2 : ℝ) ^ (((k : ℝ) - 2) * (v : ℝ)) := by
        rw [← pow_mul]
        have hsub : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := Nat.cast_sub (by omega)
        rw [← Real.rpow_natCast, Nat.cast_mul, hsub]
      linarith
    have hexp_ge : (v : ℝ) / (16 * γ) ≤ ((k : ℝ) / 2 - 1) * (v : ℝ) := by
      have hk_gt : 1 / (2 * γ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      have hk3_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
      have hhalf_ge : 1 / (16 * γ) ≤ (k : ℝ) / 2 - 1 := by
        have h1 : (k : ℝ) / 2 - 1 = ((k : ℝ) + 1) / 8 + 3 * ((k : ℝ) - 3) / 8 := by ring
        have h2 : 1 / (16 * γ) = (1 / (2 * γ)) / 8 := by ring
        linarith
      have hv_nn : (0 : ℝ) ≤ (v : ℝ) := Nat.cast_nonneg v
      calc
        (v : ℝ) / (16 * γ) = (1 / (16 * γ)) * (v : ℝ) := by ring
        _ ≤ ((k : ℝ) / 2 - 1) * (v : ℝ) := mul_le_mul_of_nonneg_right hhalf_ge hv_nn
    have h2_sq : ((2 : ℝ) ^ ((v : ℝ) / (16 * γ))) ^ 2 ≤ (W.card : ℝ) ^ 2 := by
      calc
        ((2 : ℝ) ^ ((v : ℝ) / (16 * γ))) ^ 2
          = (2 : ℝ) ^ (2 * ((v : ℝ) / (16 * γ))) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
              congr 1; ring
        _ ≤ (2 : ℝ) ^ (((k : ℝ) - 2) * (v : ℝ)) := by
              apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
              linarith
        _ ≤ (W.card : ℝ) ^ 2 := hW_real_sq
    nlinarith [Real.rpow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) ((v : ℝ) / (16 * γ)),
      Nat.cast_nonneg (α := ℝ) W.card]
  · intro t _
    exact ⟨isProbDist_prodTreeDist hk1 hv t, Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩⟩
  · intro t₁ ht₁ t₂ ht₂ hne
    have hhd := hW_dist t₁ ht₁ t₂ ht₂ hne
    have hov := prodTree_disagreementOverlap_ge hk1 hv t₁ t₂
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hv_pos : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdk_ge : 1 / (2 * (k : ℝ)) ≤ (hammingDist t₁ t₂ : ℝ) / ((v : ℝ) * (k : ℝ)) := by
      have h2d : v ≤ 2 * ((v + 1) / 2) := by omega
      have h2d_real : (v : ℝ) ≤ 2 * (hammingDist t₁ t₂ : ℝ) := by
        have : v ≤ 2 * hammingDist t₁ t₂ := h2d.trans (Nat.mul_le_mul_left 2 hhd)
        exact_mod_cast this
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hγ_le : γ ≤ 1 / (2 * (k : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have hfl : (k : ℝ) ≤ 1 / (2 * γ) := Nat.floor_le (by positivity)
      have := (le_div_iff₀ h2γ_pos).mp hfl
      linarith
    exact hγ_le.trans (hdk_ge.trans hov)

end Theorem1b

/-! ### SpecAudit Witnesses & Negative Controls -/

section SpecAuditWitnesses

/-- **Concrete Non-Vacuity Witness 1 (Theorem 1a + Theorem 1b at `v = 1, γ = 1/2`)**:
Instantiates `theorem1b_vc_one` at `γ = 1/2` (`k = 2`, `M = 4` tasks on `Fin 3`) and feeds the
exact constructed family directly into `theorem1a_universal_packing_ub`, certifying that the
hypotheses of both the upper and lower packing bounds are jointly satisfiable with zero
existential hiding. -/
theorem witness_theorem1a_and_1b_vc_one :
    classVCDim (treeClass 2) = 1 ∧
      (∀ t : Fin (2 ^ 2), IsProbDist (treeDist 2 t) ∧ treeConcept 2 t ∈ treeClass 2) ∧
      (∀ t₁ t₂ : Fin (2 ^ 2), t₁ ≠ t₂ →
        (1 / 2 : ℝ) ≤ disagreementOverlap (treeDist 2 t₁) (treeConcept 2 t₁)
          (treeDist 2 t₂) (treeConcept 2 t₂)) ∧
      ((4 : ℝ) ≤ Real.exp (17 * (1 : ℝ) / (1 / 2 : ℝ) * Real.log (Real.exp 1 / (1 / 2 : ℝ)))) := by
  have h1b := theorem1b_vc_one (γ := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hk : ⌊1 / (1 / 2 : ℝ)⌋₊ = 2 := by
    norm_num
  rw [hk] at h1b
  rcases h1b with ⟨hvc, _, hmem, hsep⟩
  have hub := theorem1a_universal_packing_ub
    (C := treeClass 2) (v := 1) (γ := (1 / 2 : ℝ))
    (by omega) le_rfl (by norm_num) (by norm_num)
    (treeDist 2) (treeConcept 2)
    (fun t => (hmem t).1) (fun t => (hmem t).2) hsep
  have hcard : (Fintype.card (Fin (2 ^ 2)) : ℝ) = 4 := by norm_num
  rw [hcard] at hub
  exact ⟨hvc, hmem, hsep, by simpa using hub⟩

/-- **Concrete Non-Vacuity Witness 2 (Theorem 1b General + Theorem 1a at `v = 2, γ = 1/6`)**:
Instantiates `theorem1b_general` at `v = 2, γ = 1/6` (`k = 3`, exact `classVCDim = 2`) and
applies `theorem1a_universal_packing_ub` to the resulting Gilbert–Varshamov packing `W`,
verifying both the matching exponential lower bound and universal upper bound simultaneously. -/
theorem witness_theorem1b_general_and_ub_v2 :
    classVCDim (prodTreeClass 3 2) = 2 ∧
      ∃ W : Finset (Fin 2 → Fin (2 ^ 3)),
        (2 : ℝ) ^ ((2 : ℝ) / (16 * (1 / 6 : ℝ))) ≤ (W.card : ℝ) ∧
        (W.card : ℝ) ≤
          Real.exp (17 * (2 : ℝ) / (1 / 6 : ℝ) * Real.log (Real.exp 1 / (1 / 6 : ℝ))) := by
  have h1b := theorem1b_general (v := 2) (by omega) (γ := (1 / 6 : ℝ)) (by norm_num) le_rfl
  have hk : ⌊1 / (2 * (1 / 6 : ℝ))⌋₊ = 3 := by
    norm_num
  rw [hk] at h1b
  rcases h1b with ⟨hvc, W, hW_lb, hW_mem, hW_sep⟩
  have hub := theorem1a_universal_packing_ub
    (ι := {t // t ∈ W}) (C := prodTreeClass 3 2) (v := 2) (γ := (1 / 6 : ℝ))
    (by omega) (by omega) (by norm_num) (by norm_num)
    (fun t => prodTreeDist 3 2 t.1) (fun t => prodTreeConcept 3 2 t.1)
    (fun t => (hW_mem t.1 t.2).1) (fun t => (hW_mem t.1 t.2).2)
    (fun t₁ t₂ hne => hW_sep t₁.1 t₁.2 t₂.1 t₂.2 (fun h => hne (Subtype.ext h)))
  have hcard : (Fintype.card {t // t ∈ W} : ℝ) = (W.card : ℝ) := by
    simp
  rw [hcard] at hub
  exact ⟨hvc, W, hW_lb, hub⟩

/-- **Concrete Non-Vacuity Witness 3 (Corollary 1 Unique-Decoding Barrier + Genuine DP-PAC Lower Bound)**:
On `X = Unit` with `C = {const false, const true}` (`classVCDim C = 1`), `α = 1/4`, `β = 1/4`,
`ε = log 3`, `n = 1`, constructs an explicit `log 3`-PureDP randomized-response learner `A`
satisfying `IsPureDPPACLearner 1 C (Real.log 3) (1/4) (1/4) A` and an explicit unique decoder
`Φ : (Unit → Bool) → Measure ℝ`, directly instantiating both `corollary1_unique_decoding_barrier`
and `dp_pac_packing_lower_bound_pureDP`. -/
theorem witness_corollary1_and_dp_pac_pureDP :
    let c : Bool → Unit → Bool := fun b _ => b
    let C : Finset (Unit → Bool) := Finset.univ.image c
    let A : (Fin 1 → Unit × Bool) → Measure (Unit → Bool) := fun S =>
      ENNReal.ofReal (3 / 4) • Measure.dirac (c (S 0).2) +
      ENNReal.ofReal (1 / 4) • Measure.dirac (c !(S 0).2)
    classVCDim C = 1 ∧
      IsPureDPPACLearner 1 C (Real.log 3) (1 / 4) (1 / 4) A ∧
      ((2 : ℝ) * (1 - 1 / 4) ≤ Real.exp ((1 : ℝ) * Real.log 3) ∧
        Real.log ((2 : ℝ) * (1 - 1 / 4)) / Real.log 3 ≤ (1 : ℝ) ∧
        (2 : ℝ) ≤ Real.exp (17 * (1 : ℝ) / (1 / 4 : ℝ) * Real.log (Real.exp 1 / (1 / 4 : ℝ)))) := by
  intro c C A
  let D : Bool → Unit → ℝ := fun _ _ => 1
  have hvc : classVCDim C = 1 := by
    apply le_antisymm
    · unfold classVCDim Finset.vcDim
      rw [Finset.sup_le_iff]
      intro s _
      exact (Finset.card_le_univ s).trans (by simp)
    · have hshat : (conceptFamily C).Shatters ({()} : Finset Unit) := by
        rw [shatters_conceptFamily_iff]
        intro t ht
        rcases Finset.subset_singleton_iff.mp ht with rfl | rfl
        · exact ⟨c false, Finset.mem_image.mpr ⟨false, Finset.mem_univ _, rfl⟩,
            fun x hx => by simp [c, Finset.mem_singleton.mp hx]⟩
        · exact ⟨c true, Finset.mem_image.mpr ⟨true, Finset.mem_univ _, rfl⟩,
            fun x hx => by simp [c, Finset.mem_singleton.mp hx]⟩
      change 1 ≤ (conceptFamily C).vcDim
      simpa using hshat.card_le_vcDim
  have hD_prob : ∀ i, IsProbDist (D i) := fun _ => ⟨fun _ => by norm_num, by simp [D]⟩
  have hc_mem : ∀ i, c i ∈ C := fun i => Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hA_prob : ∀ S, IsProbabilityMeasure (A S) := fun S => by
    refine ⟨?_⟩
    simp only [A, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hA_dp : DPTheory.ProbPureDP A DPTheory.HammingAdj (Real.log 3) := by
    refine ⟨hA_prob, Real.log_nonneg (by norm_num), fun S₁ S₂ _ E hE => ?_⟩
    have hexp : ENNReal.ofReal (Real.exp (Real.log 3)) = ENNReal.ofReal 3 := by
      rw [Real.exp_log (by norm_num)]
    rw [hexp]
    simp only [A, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hE]
    by_cases hsame : (S₁ 0).2 = (S₂ 0).2
    · rw [hsame]
      have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 3 := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
      calc
        ENNReal.ofReal (3 / 4) * E.indicator 1 (c (S₂ 0).2) +
          ENNReal.ofReal (1 / 4) * E.indicator 1 (c !(S₂ 0).2)
            = 1 * (ENNReal.ofReal (3 / 4) * E.indicator 1 (c (S₂ 0).2) +
                ENNReal.ofReal (1 / 4) * E.indicator 1 (c !(S₂ 0).2)) := (one_mul _).symm
        _ ≤ ENNReal.ofReal 3 * (ENNReal.ofReal (3 / 4) * E.indicator 1 (c (S₂ 0).2) +
              ENNReal.ofReal (1 / 4) * E.indicator 1 (c !(S₂ 0).2)) := by
            gcongr
    · have hflip : (S₁ 0).2 = !(S₂ 0).2 := by
        cases h1 : (S₁ 0).2 <;> cases h2 : (S₂ 0).2 <;> simp_all
      rw [hflip, Bool.not_not, mul_add, ← mul_assoc, ← mul_assoc,
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
      have hle1 : ENNReal.ofReal (3 / 4) ≤ ENNReal.ofReal (3 * (1 / 4)) :=
        ENNReal.ofReal_le_ofReal (by norm_num)
      have hle2 : ENNReal.ofReal (1 / 4) ≤ ENNReal.ofReal (3 * (3 / 4)) :=
        ENNReal.ofReal_le_ofReal (by norm_num)
      rw [add_comm (ENNReal.ofReal (3 / 4) * _)]
      gcongr
  have hacc_mem : ∀ b : Bool, c b ∈ accurateHypotheses (1 / 4) (D b) (c b) := fun b => by
    simp [accurateHypotheses, conceptErr_self]
  have hlearner : IsPureDPPACLearner 1 C (Real.log 3) (1 / 4) (1 / 4) A := by
    refine ⟨hA_dp, by norm_num, by norm_num, fun c' hc' D' hD' => ?_⟩
    have hD'_eq : D' = D true := by
      funext x
      cases x
      have hsum := hD'.2
      simpa [D] using hsum
    rcases Finset.mem_image.mp hc' with ⟨b, _, rfl⟩
    rw [hD'_eq, lintegral_labeledSampleMeasure]
    have hsum_unit :
        ∑ xs : Fin 1 → Unit,
          ENNReal.ofReal (∏ i : Fin 1, D true (xs i)) *
            A (fun i => (xs i, c b (xs i))) (accurateHypotheses (1 / 4) (D true) (c b)) =
        A (fun _ => ((), b)) (accurateHypotheses (1 / 4) (D true) (c b)) := by
      have huniq : (Finset.univ : Finset (Fin 1 → Unit)) = {fun _ => ()} := by
        ext xs
        simp only [Finset.mem_univ, Finset.mem_singleton]
      rw [huniq, Finset.sum_singleton]
      simp [D, c]
    rw [hsum_unit]
    have hmem : c b ∈ accurateHypotheses (1 / 4) (D true) (c b) := by
      simp [accurateHypotheses, conceptErr_self]
    simp only [A, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (MeasurableSet.of_discrete)]
    rw [Set.indicator_of_mem hmem]
    have hge : ENNReal.ofReal (1 - 1 / 4) = ENNReal.ofReal (3 / 4) * 1 := by norm_num
    rw [hge]
    exact le_self_add
  have hconf : ∀ i j : Bool, i ≠ j → AlphaConflict (1 / 4) (D i) (c i) (D j) (c j) := by
    intro i j hij
    apply lemma1_alphaConflict_of_two_mul_lt_overlap (hD_prob i).1 (hD_prob j).1
    have hne : c i () ≠ c j () := fun h => hij h
    simp [disagreementOverlap, D, hne]
    norm_num
  -- Also instantiate Corollary 1 (`corollary1_unique_decoding_barrier`) on the exact same family
  let p : Bool → ℝ := fun b => if b then 1 else 0
  let Φ : (Unit → Bool) → Measure ℝ := fun h => Measure.dirac (if h () then (1 : ℝ) else 0)
  have hcor1 := corollary1_unique_decoding_barrier (X := Unit) (ι := Bool) (M := ℝ)
    (C := C) (v := 1) (α := 1 / 4) (r := 1 / 2)
    (by omega) le_rfl (by norm_num) (by norm_num) (by norm_num)
    p (fun i j hij => by cases i <;> cases j <;> simp_all [p, Real.dist_eq])
    D c hD_prob hc_mem Φ (fun _ => measurableSet_ball)
    (fun i h herr => by
      have hhi : h () = i := by
        by_contra hne
        have : conceptErr (D i) (c i) h = 1 := by simp [conceptErr, D, c, hne]
        linarith
      have hmem_ball : (if h () then (1 : ℝ) else 0) ∈ Metric.ball (p i) (1 / 2) := by
        simp [p, hhi]
      have hdir : Φ h (Metric.ball (p i) (1 / 2)) = 1 := by
        dsimp only [Φ]
        rw [Measure.dirac_apply' _ measurableSet_ball, Set.indicator_of_mem hmem_ball]
        rfl
      rw [hdir, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num))
  -- Instantiate `dp_pac_packing_lower_bound_pureDP`
  have hpac := dp_pac_packing_lower_bound_pureDP
    (C := C) (v := 1) (by omega) le_rfl (by norm_num) (by norm_num)
    hlearner D c hD_prob hc_mem hconf
  have hcard : (Fintype.card Bool : ℝ) = 2 := by norm_num
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨hvc, hlearner, ?_, ?_, ?_⟩
  · simpa [hcard] using hpac.1
  · have h2 := hpac.2.1 (by decide) hlog3_pos
    simpa [hcard] using h2
  · simpa [hcard] using hcor1

/-- **Anti-Gaming Negative Control 1 (Zero Measure Fails Probability-Guarded DP & PAC Predicates)**:
The zero measure `fun _ => 0` trivially satisfies raw `PureDP` and `ApproxDP` for every `ε, δ`,
but is rejected by `DPTheory.ProbPureDP`, `DPTheory.ProbApproxDP`, `IsPureDPPACLearner`, and
`IsApproxDPPACLearner`. -/
theorem neg_ctrl_zero_measure_not_probDP_or_pac
    (ε δ α β_err : ℝ) (C : Finset (Unit → Bool)) :
    let M0 : (Fin 1 → Unit × Bool) → Measure (Unit → Bool) := fun _ => 0
    DPTheory.PureDP M0 DPTheory.HammingAdj ε ∧
      DPTheory.ApproxDP M0 DPTheory.HammingAdj ε δ ∧
      ¬ DPTheory.ProbPureDP M0 DPTheory.HammingAdj ε ∧
      ¬ DPTheory.ProbApproxDP M0 DPTheory.HammingAdj ε δ ∧
      ¬ IsPureDPPACLearner 1 C ε α β_err M0 ∧
      ¬ IsApproxDPPACLearner 1 C ε δ α β_err M0 := by
  intro M0
  have hnot_prob : ¬ IsProbabilityMeasure (M0 (fun _ => ((), false))) := by
    intro h
    have := h.measure_univ
    simp [M0] at this
  refine ⟨fun _ _ _ _ _ => by simp [M0], fun _ _ _ _ _ => by simp [M0], ?_, ?_, ?_, ?_⟩
  · intro h; exact hnot_prob (h.1 (fun _ => ((), false)))
  · intro h; exact hnot_prob (h.1 (fun _ => ((), false)))
  · intro h; exact hnot_prob (h.1.1 (fun _ => ((), false)))
  · intro h; exact hnot_prob (h.1.1 (fun _ => ((), false)))

/-- **Anti-Gaming Negative Control 2 (Unnoised Deterministic ERM Fails PureDP & ApproxDP)**:
The deterministic learner `A_det S = Measure.dirac (fun _ => (S 0).2)` on `Unit` fails
`DPTheory.ProbPureDP` for every `ε : ℝ` and fails `DPTheory.ProbApproxDP` for every `ε ≥ 0`
and `δ < 1` under `DPTheory.HammingAdj`. -/
theorem neg_ctrl_deterministic_erm_not_dp :
    let A_det : (Fin 1 → Unit × Bool) → Measure (Unit → Bool) :=
      fun S => Measure.dirac (fun _ => (S 0).2)
    (∀ ε : ℝ, ¬ DPTheory.ProbPureDP A_det DPTheory.HammingAdj ε) ∧
      (∀ ε δ : ℝ, δ < 1 → ¬ DPTheory.ProbApproxDP A_det DPTheory.HammingAdj ε δ) := by
  intro A_det
  let S₁ : Fin 1 → Unit × Bool := fun _ => ((), true)
  let S₂ : Fin 1 → Unit × Bool := fun _ => ((), false)
  have hadj : DPTheory.HammingAdj S₁ S₂ :=
    (hammingDist_le_card_fintype (x := S₁) (y := S₂)).trans (by simp)
  let E : Set (Unit → Bool) := {fun _ => true}
  have hE : MeasurableSet E := MeasurableSet.of_discrete
  have h1 : A_det S₁ E = 1 := by simp [A_det, S₁, E]
  have h2 : A_det S₂ E = 0 := by
    have hne : (fun _ : Unit => false) ∉ E := by
      intro h
      have := congrFun h ()
      simp at this
    simp [A_det, S₂, Measure.dirac_apply' _ hE, hne]
  constructor
  · intro ε hdp
    have hineq := hdp.2.2 S₁ S₂ hadj E hE
    rw [h1, h2, mul_zero] at hineq
    simp at hineq
  · intro ε δ hδ1 hdp
    have hineq := hdp.2.2.2 S₁ S₂ hadj E hE
    rw [h1, h2, mul_zero, zero_add] at hineq
    have hlt : ENNReal.ofReal δ < 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr hδ1
    exact not_le_of_gt hlt hineq

/-- **Anti-Gaming Negative Control 3 (VC-0 Packing Barrier Tightness)**:
For a VC-dimension-`0` singleton concept class `C = {const false}`, no two-element family
(`ι = Fin 2`) can have positive pairwise disagreement overlap `γ > 0`, certifying the necessity
of `classVCDim C ≥ 1` for nontrivial packings in `theorem1a_vc_zero`. -/
theorem neg_ctrl_vc_zero_no_two_packing {γ : ℝ} (hγ0 : 0 < γ) :
    let C : Finset (Unit → Bool) := {fun _ => false}
    classVCDim C = 0 ∧
      ¬ ∃ (D : Fin 2 → Unit → ℝ) (c : Fin 2 → Unit → Bool),
          (∀ i, c i ∈ C) ∧
          (∀ i j, i ≠ j → γ ≤ disagreementOverlap (D i) (c i) (D j) (c j)) := by
  intro C
  have hvc0 : classVCDim C = 0 := by
    unfold classVCDim Finset.vcDim
    apply Nat.eq_zero_of_le_zero
    rw [Finset.sup_le_iff]
    intro s hs
    rw [Finset.mem_shatterer, shatters_conceptFamily_iff] at hs
    by_contra hgt
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨x, hx⟩
    obtain ⟨c₁, hc₁, h1⟩ := hs ∅ (Finset.empty_subset s)
    obtain ⟨c₂, hc₂, h2⟩ := hs {x} (Finset.singleton_subset_iff.mpr hx)
    rw [Finset.mem_singleton] at hc₁ hc₂
    have e1 := h1 x hx
    have e2 := h2 x hx
    rw [hc₁] at e1
    rw [hc₂] at e2
    simp at e1 e2
  refine ⟨hvc0, ?_⟩
  rintro ⟨D, c, hcC, hsep⟩
  have hcard := theorem1a_vc_zero hvc0 hγ0 D c hcC hsep
  simp at hcard

end SpecAuditWitnesses

end DPTheory.Paper04

/-! ### Section 7: Selected axiom prints and exhaustive module gate -/

#print axioms DPTheory.Paper04.isProbDist_pmfToDist
#print axioms DPTheory.Paper04.shatters_conceptFamily_iff
#print axioms DPTheory.Paper04.disagreementOverlap_le_one_sub_tvFin
#print axioms DPTheory.Paper04.disagreementOverlap_eq_one_sub_tvFin_of_ne
#print axioms DPTheory.Paper04.disagreementOverlap_pmf_le_one_sub_tvProb
#print axioms DPTheory.Paper04.disagreementOverlap_pmf_eq_one_sub_tvProb_of_ne
#print axioms DPTheory.Paper04.lemma1_iInf_err_add_eq_disagreementOverlap
#print axioms DPTheory.Paper04.lemma1_alphaConflict_of_two_mul_lt_overlap
#print axioms DPTheory.Paper04.lemma1_alpha_lt_overlap_of_alphaConflict
#print axioms DPTheory.Paper04.alphaConflict_iff_disjoint_accurate
#print axioms DPTheory.Paper04.disjoint_accurate_of_two_mul_lt_overlap
#print axioms DPTheory.Paper04.lemma1_sharp_upper
#print axioms DPTheory.Paper04.lemma1_sharp_lower
#print axioms DPTheory.Paper04.sum_choose_le_exp_div_pow
#print axioms DPTheory.Paper04.growth_bound_of_vcDim
#print axioms DPTheory.Paper04.sauer_shelah_single_dist_packing
#print axioms DPTheory.Paper04.sauer_shelah_single_dist_packing_sq
#print axioms DPTheory.Paper04.sum_peelDist_le
#print axioms DPTheory.Paper04.disagreementOverlap_peelDist_ge
#print axioms DPTheory.Paper04.prop1_tight_peeling_bound
#print axioms DPTheory.Paper04.theorem1a_main_peeling_bound
#print axioms DPTheory.Paper04.theorem1a_vc_zero
#print axioms DPTheory.Paper04.theorem1a_universal_packing_ub
#print axioms DPTheory.Paper04.prop1_tight_asymptotic_ub_finite
#print axioms DPTheory.Paper04.prop1_asymptotic_error_tendsto_zero
#print axioms DPTheory.Paper04.prop1_asymptotic_const_two_finite
#print axioms DPTheory.Paper04.measLemma1_iInf_err_add_eq_overlapWith
#print axioms DPTheory.Paper04.measDisagreementOverlap_eq_of_dominating
#print axioms DPTheory.Paper04.measLemma1_iInf_err_add_eq_overlap
#print axioms DPTheory.Paper04.measLemma1_alphaConflict_of_two_mul_lt_overlap
#print axioms DPTheory.Paper04.measLemma1_alpha_lt_overlap_of_alphaConflict
#print axioms DPTheory.Paper04.measDisagreementOverlap_le_one_sub_tvProb
#print axioms DPTheory.Paper04.measDisagreementOverlap_eq_one_sub_tvProb_of_ne
#print axioms DPTheory.Paper04.hasVCDimLe_finset_iff
#print axioms DPTheory.Paper04.theorem1a_vc_zero_measurable
#print axioms DPTheory.Paper04.theorem1a_universal_packing_ub_measurable
#print axioms DPTheory.Paper04.prop1_tight_asymptotic_ub_measurable
#print axioms DPTheory.Paper04.prop1_asymptotic_const_two_measurable
#print axioms DPTheory.Paper04.corollary1_unique_decoding_barrier
#print axioms DPTheory.Paper04.corollary1_unique_decoding_barrier_measurable
#print axioms DPTheory.Paper04.fixed_dataset_packing_barrier_pureDP
#print axioms DPTheory.Paper04.fixed_dataset_packing_barrier_approxDP
#print axioms DPTheory.Paper04.fixed_dataset_unique_decoding_postprocess_barrier
#print axioms DPTheory.Paper04.fixed_dataset_not_pac_counterexample
#print axioms DPTheory.Paper04.dp_pac_packing_lower_bound_pureDP
#print axioms DPTheory.Paper04.dp_pac_packing_lower_bound_approxDP
#print axioms DPTheory.Paper04.dp_pac_unique_decoding_postprocess_approxDP
#print axioms DPTheory.Paper04.classVCDim_treeClass
#print axioms DPTheory.Paper04.theorem1b_vc_one
#print axioms DPTheory.Paper04.classVCDim_prodTreeClass
#print axioms DPTheory.Paper04.theorem1b_general
#print axioms DPTheory.Paper04.witness_theorem1a_and_1b_vc_one
#print axioms DPTheory.Paper04.witness_theorem1b_general_and_ub_v2
#print axioms DPTheory.Paper04.witness_corollary1_and_dp_pac_pureDP
#print axioms DPTheory.Paper04.neg_ctrl_zero_measure_not_probDP_or_pac
#print axioms DPTheory.Paper04.neg_ctrl_deterministic_erm_not_dp
#print axioms DPTheory.Paper04.neg_ctrl_vc_zero_no_two_packing

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  for (c, ci) in env.constants.map₂.toList do
    if ci.isUnsafe then
      throwError "Audit gate failed: unsafe declaration {c}"
    match ci with
    | .axiomInfo _ =>
      if !allowed.contains c then
        throwError "Audit gate failed: custom axiom {c}"
    | _ => pure ()
    let axioms ← liftCoreM <| Lean.collectAxioms c
    for ax in axioms do
      if !allowed.contains ax then
        throwError "Audit gate failed: {c} depends on disallowed axiom {ax}"
    checked := checked + 1
  if checked == 0 then
    throwError "Audit gate failed: no declarations checked"
  logInfo m!"Paper04_VCPacking automated axiom gate PASSED: {checked} declarations checked; all axioms ⊆ \{propext, Classical.choice, Quot.sound}."
