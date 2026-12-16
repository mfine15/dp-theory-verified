/-
Copyright (c) 2026 DPTheory Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DPTheory
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Probability.Moments.SubGaussian
meta import Lean.Util.CollectAxioms

/-!
# Paper 8: Two-Phase Barriers and Core Reductions for Continual Turnstile Count-Distinct
(`DPTheory.Papers.Paper08_TurnstileCountDistinct`)

This module formalizes results from *Two-Phase Barriers and Core Reductions for Continual Turnstile
Count-Distinct under Event-Level Differential Privacy* (`prob10_book.tex`, DP Open Problem #10) on
top of the audited `DPTheory` stack (`PureDP`, `ProbPureDP`, `ApproxDP`, `ProbApproxDP`, `ZCDP`,
`HammingAdj`, `AdjChain`, `gaussianMech`, `discLapMech`, `discLapPMF`).

## Formalized Results

* **Turnstile stream model & adjacency (Section 1)**: `TurnstileStream`, `mult`, `activity`,
  `IsStrictTurnstile`, `PresenceMode` (`threshold` and `nonzero`), `distinctCount`,
  `EventAddRemoveAdj`, `EventReplaceAdj` (`DPTheory.HammingAdj`), `ValidEventAddRemoveAdj`,
  `wipeItem`, `ItemFullAddRemoveAdj`, `ItemOneSidedAddRemoveAdj`, `ItemAddRemoveAdj`,
  item-level and two-step event-level privacy transfers
  (`probApproxDP_itemFull_of_itemAddRemove`, `probPureDP_itemFull_of_itemAddRemove`,
  `eventReplaceAdj_implies_adjChain_two`, `probApproxDP_eventReplace_of_eventAddRemove`,
  `probPureDP_eventReplace_of_eventAddRemove`), plus groundwork definitions `flippancy` and
  `totalFlippancy` with activity and total-variation bounds.
* **Core DP primitives (Section 2)**: Rényi-DP / zCDP to `(ε, δ)`-DP conversion
  (`zcdp_to_approxDP_calibrated`), Gaussian vector mechanism (`gaussianVecMech_zcdp`,
  `gaussianVecMech_probApproxDP`), Gaussian binary-tree mechanism (`gaussianBinaryTreeRaw_accuracy`),
  discrete Laplace AboveThreshold (`aboveThresholdPMF_pureDP`), and good-set adaptive composition
  (`approxDP_bind_good_set`).
* **Lemma 2 (Section 3)**: threshold-indicator sensitivity trick for both add/remove and replacement
  adjacency (`lemma2_threshold_sensitivity_addRemove`, `lemma2_threshold_sensitivity_replace`,
  `lemma2_threshold_sensitivity_tsum_addRemove`). The infinite-sum form covers add/remove adjacency.
* **Theorem 1 (Section 4)**: universal two-phase `T^(1/4)` barrier (`theorem1_twoPhase_privacy`,
  `theorem1_twoPhase_barrier`, and replacement-adjacency corollary `theorem1_twoPhase_barrier_replace`)
  with explicit constant `128`. Note that `twoPhaseMech` reads the fixed oblivious public Phase-2
  stream in advance (offline in the public stream; Remark B.2's online execution is not formalized).
* **Theorem 2 (Section 5)**: equivalence between arbitrary-universe and core `P(⌈T^(1/3)⌉, T)`
  polynomial savings (`theorem2_core_equivalence`, plus replacement-adjacency equivalence
  `theorem2_core_equivalence_replace`) with universe-uniform constant `C` and privacy restricted to
  valid streams (`ValidEventAddRemoveAdj strictOnly`) so strict mode requires privacy only on
  strict turnstile streams.
* **Theorem A.1(1) & A.1(2) (Section 6.1)**: online checkpoint batching under both item-level and
  event-level add/remove adjacency with probability-guarded `ProbApproxDP` and `ProbPureDP`
  (`theoremA1_checkpoint_approxDP`, `theoremA1_checkpoint_pureDP`, plus replacement-adjacency
  corollaries). Explicit additive `+1` and `+2` constants appear in the non-asymptotic bounds
  (absorbed into the paper's `O(·)` for `T ≥ 2` and `ε ≤ 1`, though visible for `T = 1` or large `ε`
  in part (2)).
* **Theorem D.1(1) (Section 6.2)**: exact 3-point discrete Laplace deconvolution unbiasedness
  (`theoremD1_1_discLap_deconv_unbiased`), exact second moment and variance
  (`theoremD1_1_discLap_deconv_variance`, `theoremD1_1_discLap_deconv_variance_exact`),
  explicit `Θ((1 - q)^(-3))` two-sided bounds (`theoremD1_1_discLap_deconv_variance_theta`),
  and the limit `(1 - q)^3 * Var(g(Z)) → 1` as `q → 1⁻` / `α → 0⁺`
  (`theoremD1_1_discLap_deconv_variance_tendsto`).
* **Theorem D.1(2) & Corollary D.2 (Section 6.3)**: parity-Fourier bound for additive continual
  counters (`theoremD1_2_parity_fourier`) and unconditional `< 0.86 ε^(3/2)` truncation bound
  (`corollaryD2_unconditional_parity`).
* **Non-vacuity & sanity witnesses (Section 6.4)**: negative-control witnesses showing zero measure
  fails `ProbPureDP`, strict-only privacy ignores non-strict streams, `¬ CoreAdmitsPolySavings b mode 1`,
  clairvoyant mechanisms fail `IsOnlineMech`, and `IsStepShiftPureDP` is satisfiable for all `T ≥ 1, ε > 0`.

## Formalization Scope & Not Formalized

The following results from `prob10_book.tex` (including three of the four companion results
advertised in the paper's abstract) are **not** formalized in this module:

* **Theorem A.2** (flippancy truncation with a binary tree). `flippancy` and `totalFlippancy` are
  defined in Section 1 only as groundwork for A.2/A.3.
* **Theorem A.3** and **Corollary A.4** (simultaneous tail-flippancy analysis).
* **Theorem A.5** (item-level `Ω(T^(1/3))` lower bound) and **Remark A.6**.
* **Theorem B.1** (`K`-phase barrier) and **Remark B.2** (online two-phase execution without advance
  knowledge of the public Phase-2 stream).
* **Theorem C.1** (quantitative exponent map and `r`-bucket transfer) and **Theorem C.2** (one-item
  sufficient condition).
* **Theorem D.1(3)** (non-additive constant-variance escape on the toy family) and **Remarks D.3–D.4**.
* **Lemma 1(4)** (advanced composition in the paper's form; privacy composition here uses
  zCDP / Rényi-DP conversion and basic composition instead).

### Modeling Notes and Build Wiring

* **Discrete vs. continuous Laplace**: `coreReducedMech` and `checkpointPureMech` use discrete
  Laplace noise (`discLapPMF`) rather than continuous Laplace noise.
* **Item-level adjacency breadth**: The paper's exact item-level relation (`prob10_book.tex`, T125)
  is `ItemFullAddRemoveAdj`, which replaces **all** updates of a single item `u*` with `noop` via
  `wipeItem`. We prove the strict hierarchy
  `ItemFullAddRemoveAdj ⊊ ItemOneSidedAddRemoveAdj ⊊ ItemAddRemoveAdj` (the intermediate relation
  allows one-sided partial removal, and the broadest allows two-sided partial removal). Theorem A.1
  proves privacy under the broadest relation `ItemAddRemoveAdj`, which strengthens the upper bound
  and transfers directly to `ItemFullAddRemoveAdj` (`probApproxDP_itemFull_of_itemAddRemove`,
  `probPureDP_itemFull_of_itemAddRemove`). Any future lower bound (such as Theorem A.5) **must** be
  stated against `ItemFullAddRemoveAdj`, because a lower bound proved for a broader relation
  (stronger privacy requirement) does not automatically transfer back to the paper's narrower
  relation.
* **Deferred library wiring**: `lakefile.toml` and root `DPTheory.lean` import wiring are deferred
  until all 17 paper formalizations in this repository are completed.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal BigOperators

namespace DPTheory.Paper08

/-! ### Section 1: Turnstile Stream Model, Counts, Flippancy, and Adjacency -/

section TurnstileModel

/-- A single turnstile stream update over a universe `U`: insertion, deletion, or no-op (`⊥`). -/
inductive TurnstileEvent (U : Type*)
  | insert (u : U)
  | delete (u : U)
  | noop
  deriving DecidableEq, Repr

/-- A length-`T` turnstile stream over universe `U`, indexed by `Fin T` (0-indexed timestamps
`0, ..., T-1`, corresponding to 1-indexed steps `1, ..., T` in the paper). -/
abbrev TurnstileStream (U : Type*) (T : ℕ) := Fin T → TurnstileEvent U

/-- Presence semantics for turnstile count-distinct:
* `threshold`: `p_t(u) = 1[c_t(u) > 0]` (used in strict turnstile and threshold general turnstile),
* `nonzero`: `p_t(u) = 1[c_t(u) ≠ 0]` (nonzero general turnstile). -/
inductive PresenceMode
  | threshold
  | nonzero
  deriving DecidableEq, Repr

/-- Extract the affected item of a non-noop turnstile event, if any. -/
def TurnstileEvent.item? {U : Type*} : TurnstileEvent U → Option U
  | .insert u => some u
  | .delete u => some u
  | .noop => none

/-- Signed multiplicity change `∈ {-1, 0, +1}` of a single event on item `u`. -/
def deltaEvent {U : Type*} [DecidableEq U] (u : U) : TurnstileEvent U → ℤ
  | .insert v => if v = u then 1 else 0
  | .delete v => if v = u then -1 else 0
  | .noop => 0

/-- Activity indicator `∈ {0, 1}` of a single event on item `u`. -/
def activityEvent {U : Type*} [DecidableEq U] (u : U) : TurnstileEvent U → ℕ
  | .insert v => if v = u then 1 else 0
  | .delete v => if v = u then 1 else 0
  | .noop => 0

lemma abs_deltaEvent_eq_activityEvent {U : Type*} [DecidableEq U] (u : U) (e : TurnstileEvent U) :
    |deltaEvent u e| = (activityEvent u e : ℤ) := by
  cases e with
  | insert v => by_cases h : v = u <;> simp [deltaEvent, activityEvent, h]
  | delete v => by_cases h : v = u <;> simp [deltaEvent, activityEvent, h]
  | noop => simp [deltaEvent, activityEvent]

lemma deltaEvent_eq_zero_of_ne_item {U : Type*} [DecidableEq U] {u : U} {e : TurnstileEvent U}
    (h : e.item? ≠ some u) : deltaEvent u e = 0 := by
  cases e with
  | insert v =>
    simp only [TurnstileEvent.item?, ne_eq, Option.some.injEq] at h
    simp [deltaEvent, h]
  | delete v =>
    simp only [TurnstileEvent.item?, ne_eq, Option.some.injEq] at h
    simp [deltaEvent, h]
  | noop => rfl

lemma activityEvent_eq_zero_of_ne_item {U : Type*} [DecidableEq U] {u : U} {e : TurnstileEvent U}
    (h : e.item? ≠ some u) : activityEvent u e = 0 := by
  cases e with
  | insert v =>
    simp only [TurnstileEvent.item?, ne_eq, Option.some.injEq] at h
    simp [activityEvent, h]
  | delete v =>
    simp only [TurnstileEvent.item?, ne_eq, Option.some.injEq] at h
    simp [activityEvent, h]
  | noop => rfl

/-- Cumulative multiplicity `c_t(u)` of item `u` after the first `t` steps (`s.val < t`).
In particular `mult x 0 u = 0`, and `mult x (s.val + 1) u = mult x s.val u + deltaEvent u (x s)`. -/
def mult {U : Type*} [DecidableEq U] {T : ℕ} (x : TurnstileStream U T) (t : ℕ) (u : U) : ℤ :=
  ∑ s : Fin T, if s.val < t then deltaEvent u (x s) else 0

/-- Cumulative activity `m_t(u)` of item `u` after the first `t` steps (`s.val < t`). -/
def activity {U : Type*} [DecidableEq U] {T : ℕ} (x : TurnstileStream U T) (t : ℕ) (u : U) : ℕ :=
  ∑ s : Fin T, if s.val < t then activityEvent u (x s) else 0

@[simp]
lemma mult_zero {U : Type*} [DecidableEq U] {T : ℕ} (x : TurnstileStream U T) (u : U) :
    mult x 0 u = 0 := by
  simp [mult]

@[simp]
lemma activity_zero {U : Type*} [DecidableEq U] {T : ℕ} (x : TurnstileStream U T) (u : U) :
    activity x 0 u = 0 := by
  simp [activity]

lemma mult_succ {U : Type*} [DecidableEq U] {T : ℕ} (x : TurnstileStream U T) (t : Fin T) (u : U) :
    mult x (t.val + 1) u = mult x t.val u + deltaEvent u (x t) := by
  unfold mult
  have hsplit : ∀ s : Fin T,
      (if s.val < t.val + 1 then deltaEvent u (x s) else 0) =
        (if s.val < t.val then deltaEvent u (x s) else 0) +
          (if s = t then deltaEvent u (x s) else 0) := by
    intro s
    by_cases hst : s = t
    · subst hst; simp
    · have hne : s.val ≠ t.val := fun h => hst (Fin.ext h)
      have hiff : s.val < t.val + 1 ↔ s.val < t.val := by omega
      simp [hst, hiff]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  simp

lemma activity_succ {U : Type*} [DecidableEq U] {T : ℕ} (x : TurnstileStream U T)
    (t : Fin T) (u : U) :
    activity x (t.val + 1) u = activity x t.val u + activityEvent u (x t) := by
  unfold activity
  have hsplit : ∀ s : Fin T,
      (if s.val < t.val + 1 then activityEvent u (x s) else 0) =
        (if s.val < t.val then activityEvent u (x s) else 0) +
          (if s = t then activityEvent u (x s) else 0) := by
    intro s
    by_cases hst : s = t
    · subst hst; simp
    · have hne : s.val ≠ t.val := fun h => hst (Fin.ext h)
      have hiff : s.val < t.val + 1 ↔ s.val < t.val := by omega
      simp [hst, hiff]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  simp

lemma activity_mono {U : Type*} [DecidableEq U] {T : ℕ} (x : TurnstileStream U T) (u : U)
    {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) : activity x t₁ u ≤ activity x t₂ u := by
  unfold activity
  refine Finset.sum_le_sum fun s _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · omega
  · exact Nat.zero_le _
  · exact le_rfl

lemma abs_mult_le_activity {U : Type*} [DecidableEq U] {T : ℕ} (x : TurnstileStream U T)
    (t : ℕ) (u : U) : |mult x t u| ≤ (activity x t u : ℤ) := by
  unfold mult activity
  push_cast
  calc
    |∑ s : Fin T, if s.val < t then deltaEvent u (x s) else 0|
      ≤ ∑ s : Fin T, |if s.val < t then deltaEvent u (x s) else 0| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s : Fin T, if s.val < t then (activityEvent u (x s) : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun s _ => ?_
      split_ifs
      · exact abs_deltaEvent_eq_activityEvent u (x s)
      · simp

/-- A stream is **strict turnstile** if every item's multiplicity stays nonnegative at every step. -/
def IsStrictTurnstile {U : Type*} [DecidableEq U] {T : ℕ} (x : TurnstileStream U T) : Prop :=
  ∀ t : ℕ, ∀ u : U, 0 ≤ mult x t u

/-- Boolean presence predicate of multiplicity `c` under `mode`. -/
def presenceBool (mode : PresenceMode) (c : ℤ) : Bool :=
  match mode with
  | .threshold => decide (0 < c)
  | .nonzero => decide (c ≠ 0)

/-- Natural-number presence indicator `p ∈ {0, 1}`. -/
def presenceNat (mode : PresenceMode) (c : ℤ) : ℕ :=
  if presenceBool mode c then 1 else 0

/-- Real-valued presence indicator `p ∈ {0, 1}`. -/
def presenceInd (mode : PresenceMode) (c : ℤ) : ℝ :=
  if presenceBool mode c then 1 else 0

@[simp]
lemma presenceBool_zero (mode : PresenceMode) : presenceBool mode 0 = false := by
  cases mode <;> simp [presenceBool]

@[simp]
lemma presenceNat_zero (mode : PresenceMode) : presenceNat mode 0 = 0 := by
  simp [presenceNat]

@[simp]
lemma presenceInd_zero (mode : PresenceMode) : presenceInd mode 0 = 0 := by
  simp [presenceInd]

lemma presenceInd_eq_cast_presenceNat (mode : PresenceMode) (c : ℤ) :
    presenceInd mode c = (presenceNat mode c : ℝ) := by
  unfold presenceInd presenceNat
  split_ifs <;> simp

lemma presenceNat_le_one (mode : PresenceMode) (c : ℤ) : presenceNat mode c ≤ 1 := by
  unfold presenceNat; split_ifs <;> omega

/-- The finite set of items appearing at least once in stream `x`. This lets us define
`distinctCount` and `totalFlippancy` over arbitrary (possibly infinite) universes `U`. -/
def activeItems {U : Type*} [DecidableEq U] {T : ℕ} (x : TurnstileStream U T) : Finset U :=
  Finset.univ.biUnion fun s : Fin T =>
    match x s with
    | .insert u => {u}
    | .delete u => {u}
    | .noop => ∅

lemma mem_activeItems_iff {U : Type*} [DecidableEq U] {T : ℕ} (x : TurnstileStream U T) (u : U) :
    u ∈ activeItems x ↔ ∃ s : Fin T, (x s).item? = some u := by
  unfold activeItems
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨s, hs⟩
    cases hxs : x s with
    | insert v =>
      rw [hxs] at hs
      simp only [Finset.mem_singleton] at hs
      exact ⟨s, by simp [TurnstileEvent.item?, hxs, hs]⟩
    | delete v =>
      rw [hxs] at hs
      simp only [Finset.mem_singleton] at hs
      exact ⟨s, by simp [TurnstileEvent.item?, hxs, hs]⟩
    | noop => rw [hxs] at hs; simp at hs
  · rintro ⟨s, hs⟩
    refine ⟨s, ?_⟩
    cases hxs : x s with
    | insert v =>
      rw [hxs] at hs; simp only [TurnstileEvent.item?, Option.some.injEq] at hs
      simp [hs]
    | delete v =>
      rw [hxs] at hs; simp only [TurnstileEvent.item?, Option.some.injEq] at hs
      simp [hs]
    | noop => rw [hxs] at hs; simp [TurnstileEvent.item?] at hs

lemma activeItems_card_le {U : Type*} [DecidableEq U] {T : ℕ} (x : TurnstileStream U T) :
    (activeItems x).card ≤ T := by
  unfold activeItems
  calc
    (Finset.univ.biUnion fun s : Fin T =>
        match x s with | .insert u => ({u} : Finset U) | .delete u => {u} | .noop => ∅).card
      ≤ ∑ s : Fin T, (match x s with | .insert u => ({u} : Finset U) | .delete u => {u} | .noop => ∅).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _s : Fin T, 1 := by
        refine Finset.sum_le_sum fun s _ => ?_
        cases x s <;> simp
    _ = T := by simp

lemma mult_eq_zero_of_not_mem_activeItems {U : Type*} [DecidableEq U] {T : ℕ}
    {x : TurnstileStream U T} {u : U} (hu : u ∉ activeItems x) (t : ℕ) :
    mult x t u = 0 := by
  unfold mult
  refine Finset.sum_eq_zero fun s _ => ?_
  split_ifs
  · refine deltaEvent_eq_zero_of_ne_item fun h => hu ?_
    exact (mem_activeItems_iff x u).mpr ⟨s, h⟩
  · rfl

lemma activity_eq_zero_of_not_mem_activeItems {U : Type*} [DecidableEq U] {T : ℕ}
    {x : TurnstileStream U T} {u : U} (hu : u ∉ activeItems x) (t : ℕ) :
    activity x t u = 0 := by
  unfold activity
  refine Finset.sum_eq_zero fun s _ => ?_
  split_ifs
  · refine activityEvent_eq_zero_of_ne_item fun h => hu ?_
    exact (mem_activeItems_iff x u).mpr ⟨s, h⟩
  · rfl

lemma sum_activity_le_min {U : Type*} [DecidableEq U] {T : ℕ} (x : TurnstileStream U T)
    (S : Finset U) (t : ℕ) :
    ∑ u ∈ S, activity x t u ≤ min t T := by
  unfold activity
  rw [Finset.sum_comm]
  calc
    ∑ s : Fin T, ∑ u ∈ S, (if s.val < t then activityEvent u (x s) else 0)
      ≤ ∑ s : Fin T, (if s.val < t then 1 else 0) := by
        refine Finset.sum_le_sum fun s _ => ?_
        by_cases hst : s.val < t
        · simp only [hst, ↓reduceIte]
          cases hxs : x s with
          | noop => simp [activityEvent]
          | insert v =>
            simp only [activityEvent]
            by_cases hv : v ∈ S <;> simp [hv]
          | delete v =>
            simp only [activityEvent]
            by_cases hv : v ∈ S <;> simp [hv]
        · simp [hst]
    _ ≤ min t T := by
        rw [Finset.sum_boole, Nat.cast_id]
        apply le_min
        · have hsub : (Finset.univ.filter (fun s : Fin T => s.val < t)).image Fin.val ⊆ Finset.range t := by
            intro n hn
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_range] at hn ⊢
            rcases hn with ⟨s, hs, rfl⟩
            exact hs
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_range] at hcard
          exact hcard
        · exact (Finset.card_filter_le _ _).trans (by simp)

/-- The distinct count `D_t(x) = ∑_{u ∈ U} p_t(u)` at step `t`, defined over any arbitrary
universe `U` by summing over `activeItems x`. -/
def distinctCount {U : Type*} [DecidableEq U] {T : ℕ} (mode : PresenceMode)
    (x : TurnstileStream U T) (t : ℕ) : ℕ :=
  ∑ u ∈ activeItems x, presenceNat mode (mult x t u)

/-- For any finite superset `S ⊇ activeItems x`, `distinctCount` equals the sum over `S`. -/
lemma distinctCount_eq_sum_superset {U : Type*} [DecidableEq U] {T : ℕ} (mode : PresenceMode)
    (x : TurnstileStream U T) (t : ℕ) {S : Finset U} (hS : activeItems x ⊆ S) :
    distinctCount mode x t = ∑ u ∈ S, presenceNat mode (mult x t u) := by
  unfold distinctCount
  refine Finset.sum_subset hS fun u _ hu => ?_
  rw [mult_eq_zero_of_not_mem_activeItems hu t, presenceNat_zero]

@[simp]
lemma distinctCount_zero {U : Type*} [DecidableEq U] {T : ℕ} (mode : PresenceMode)
    (x : TurnstileStream U T) : distinctCount mode x 0 = 0 := by
  simp [distinctCount]

/-- Distinct count changes by at most `1` at every single step: `|D_{t+1}(x) - D_t(x)| ≤ 1`. -/
lemma distinctCount_step_change {U : Type*} [DecidableEq U] {T : ℕ} (mode : PresenceMode)
    (x : TurnstileStream U T) (t : Fin T) :
    |(distinctCount mode x (t.val + 1) : ℤ) - (distinctCount mode x t.val : ℤ)| ≤ 1 := by
  unfold distinctCount
  push_cast
  rw [← Finset.sum_sub_distrib]
  have hchange : ∀ u ∈ activeItems x,
      ((presenceNat mode (mult x (t.val + 1) u) : ℤ) - (presenceNat mode (mult x t.val u) : ℤ)) ≠ 0 →
      (x t).item? = some u := by
    intro u _ hne
    by_contra hnot
    apply hne
    rw [mult_succ, deltaEvent_eq_zero_of_ne_item hnot, add_zero, sub_self]
  cases hxt : x t with
  | noop =>
    have h0 : ∑ u ∈ activeItems x,
        ((presenceNat mode (mult x (t.val + 1) u) : ℤ) - (presenceNat mode (mult x t.val u) : ℤ)) = 0 := by
      refine Finset.sum_eq_zero fun u hu => ?_
      rw [mult_succ, hxt]; simp [deltaEvent]
    rw [h0]; simp
  | insert v =>
    have hv : v ∈ activeItems x := (mem_activeItems_iff x v).mpr ⟨t, by simp [TurnstileEvent.item?, hxt]⟩
    rw [Finset.sum_eq_single v]
    · have h1 := presenceNat_le_one mode (mult x (t.val + 1) v)
      have h2 := presenceNat_le_one mode (mult x t.val v)
      rw [abs_le]; constructor <;> omega
    · intro u hu huv
      by_contra hne
      have := hchange u hu hne
      rw [hxt] at this
      simp [TurnstileEvent.item?] at this
      exact huv this.symm
    · intro hnv; exact absurd hv hnv
  | delete v =>
    have hv : v ∈ activeItems x := (mem_activeItems_iff x v).mpr ⟨t, by simp [TurnstileEvent.item?, hxt]⟩
    rw [Finset.sum_eq_single v]
    · have h1 := presenceNat_le_one mode (mult x (t.val + 1) v)
      have h2 := presenceNat_le_one mode (mult x t.val v)
      rw [abs_le]; constructor <;> omega
    · intro u hu huv
      by_contra hne
      have := hchange u hu hne
      rw [hxt] at this
      simp [TurnstileEvent.item?] at this
      exact huv this.symm
    · intro hnv; exact absurd hv hnv

/-- Per-item cumulative flippancy `f_t(u)` up to step `t` (groundwork definition for the
not-yet-formalized Appendix A.2–A.3 flippancy-truncation theorems). -/
def flippancy {U : Type*} [DecidableEq U] {T : ℕ} (mode : PresenceMode)
    (x : TurnstileStream U T) (t : ℕ) (u : U) : ℕ :=
  ∑ s : Fin T,
    if s.val < t ∧ presenceBool mode (mult x (s.val + 1) u) ≠ presenceBool mode (mult x s.val u)
    then 1 else 0

lemma flippancy_le_activity {U : Type*} [DecidableEq U] {T : ℕ} (mode : PresenceMode)
    (x : TurnstileStream U T) (t : ℕ) (u : U) :
    flippancy mode x t u ≤ activity x t u := by
  unfold flippancy activity
  refine Finset.sum_le_sum fun s _ => ?_
  by_cases hst : s.val < t
  · simp only [hst, true_and, ↓reduceIte]
    split_ifs with hflip
    · by_contra hlt
      have ha0 : activityEvent u (x s) = 0 := by omega
      have hd0 : deltaEvent u (x s) = 0 := by
        have := abs_deltaEvent_eq_activityEvent u (x s)
        rw [ha0] at this; simp at this; exact this
      rw [mult_succ, hd0, add_zero] at hflip
      exact hflip rfl
    · exact Nat.zero_le _
  · simp [hst]

/-- Total flippancy `K_t = ∑_{u ∈ U} f_t(u)` up to step `t` (groundwork definition for the
not-yet-formalized Appendix A.2–A.3 flippancy-truncation theorems). -/
def totalFlippancy {U : Type*} [DecidableEq U] {T : ℕ} (mode : PresenceMode)
    (x : TurnstileStream U T) (t : ℕ) : ℕ :=
  ∑ u ∈ activeItems x, flippancy mode x t u

lemma totalFlippancy_le {U : Type*} [DecidableEq U] {T : ℕ} (mode : PresenceMode)
    (x : TurnstileStream U T) (t : ℕ) : totalFlippancy mode x t ≤ min t T := by
  unfold totalFlippancy
  exact (Finset.sum_le_sum fun u _ => flippancy_le_activity mode x t u).trans
    (sum_activity_le_min x (activeItems x) t)

/-- Total flippancy upper-bounds the cumulative total variation of `distinctCount` over the first
`t` steps: `∑_{s < t} |D_{s+1}(x) - D_s(x)| ≤ totalFlippancy mode x t`. -/
lemma sum_abs_distinctCount_change_le_totalFlippancy {U : Type*} [DecidableEq U] {T : ℕ}
    (mode : PresenceMode) (x : TurnstileStream U T) (t : ℕ) :
    (∑ s : Fin T, if s.val < t then
        |(distinctCount mode x (s.val + 1) : ℤ) - (distinctCount mode x s.val : ℤ)| else 0) ≤
      (totalFlippancy mode x t : ℤ) := by
  unfold totalFlippancy flippancy
  push_cast
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun s _ => ?_
  by_cases hst : s.val < t
  · simp only [hst, true_and, ↓reduceIte]
    unfold distinctCount
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)
    unfold presenceNat
    cases h1 : presenceBool mode (mult x (s.val + 1) u) <;>
      cases h2 : presenceBool mode (mult x s.val u) <;> simp
  · simp [hst]

/-! #### Adjacency Relations Bridged to `DPTheory` -/

/-- **Event-level add/remove adjacency (`x ~_ev y`)**: `x` and `y` differ at most at a single
timestamp `t* : Fin T`, and at that timestamp at least one of `x t*`, `y t*` is `noop`. -/
def EventAddRemoveAdj {U : Type*} {T : ℕ} (x y : TurnstileStream U T) : Prop :=
  x = y ∨ ∃ tStar : Fin T, (∀ t ≠ tStar, x t = y t) ∧ (x tStar = .noop ∨ y tStar = .noop)

/-- **Event-level replacement adjacency** on length-`T` turnstile streams, defined as
`DPTheory.HammingAdj`. -/
abbrev EventReplaceAdj {U : Type*} [DecidableEq U] {T : ℕ} (x y : TurnstileStream U T) : Prop :=
  DPTheory.HammingAdj x y

/-- **Symmetric item-level add/remove adjacency (`x ~_item y`)**: all differing timestamps between
`x` and `y` involve a single item `u* : U`, with at least one of `x t`, `y t` equal to `noop` at
each differing timestamp.

Note: This relation is strictly broader than both `ItemOneSidedAddRemoveAdj` (one-sided partial or
full removal) and the paper's exact full-item-deletion relation `ItemFullAddRemoveAdj` (T125).
Using `ItemAddRemoveAdj` strengthens privacy upper bounds (such as Theorem A.1); any future lower
bound (such as Theorem A.5) must use `ItemFullAddRemoveAdj`, since a lower bound for a stronger
privacy requirement need not transfer back to the narrower paper relation. -/
def ItemAddRemoveAdj {U : Type*} {T : ℕ} (x y : TurnstileStream U T) : Prop :=
  ∃ uStar : U, ∀ t : Fin T, x t = y t ∨
    (x t = .noop ∧ (y t).item? = some uStar) ∨
    ((x t).item? = some uStar ∧ y t = .noop)

/-- **One-sided partial-or-full item add/remove adjacency**: one stream is obtained from the other
by replacing some or all events on a single item `u* : U` with `noop`. Strictly sits between
`ItemFullAddRemoveAdj` (which requires replacing **all** events on `u*`) and `ItemAddRemoveAdj`. -/
def ItemOneSidedAddRemoveAdj {U : Type*} {T : ℕ} (x y : TurnstileStream U T) : Prop :=
  ∃ uStar : U,
    (∀ t : Fin T, x t = y t ∨ (x t = .noop ∧ (y t).item? = some uStar)) ∨
    (∀ t : Fin T, x t = y t ∨ ((x t).item? = some uStar ∧ y t = .noop))

/-- Erase **all** updates of item `u` in stream `x`, replacing every occurrence with `noop`. -/
def wipeItem {U : Type*} [DecidableEq U] {T : ℕ} (u : U) (x : TurnstileStream U T) :
    TurnstileStream U T :=
  fun t => if (x t).item? = some u then .noop else x t

/-- **Exact full-item add/remove adjacency** (the paper's exact item-level relation,
`prob10_book.tex`, T125): all updates of a single item `u* : U` in one stream are replaced by
`noop` in the other. Strictly implies `ItemOneSidedAddRemoveAdj` and `ItemAddRemoveAdj`.
Any future item-level lower bound (such as Theorem A.5) must be stated against this relation. -/
def ItemFullAddRemoveAdj {U : Type*} [DecidableEq U] {T : ℕ} (x y : TurnstileStream U T) : Prop :=
  ∃ uStar : U, y = wipeItem uStar x ∨ x = wipeItem uStar y

lemma itemFullAddRemoveAdj_symm {U : Type*} [DecidableEq U] {T : ℕ}
    {x y : TurnstileStream U T} (h : ItemFullAddRemoveAdj x y) :
    ItemFullAddRemoveAdj y x := by
  rcases h with ⟨uStar, hL | hR⟩
  · exact ⟨uStar, Or.inr hL⟩
  · exact ⟨uStar, Or.inl hR⟩

lemma itemFullAddRemoveAdj_implies_itemOneSidedAddRemoveAdj {U : Type*} [DecidableEq U] {T : ℕ}
    {x y : TurnstileStream U T} (h : ItemFullAddRemoveAdj x y) :
    ItemOneSidedAddRemoveAdj x y := by
  rcases h with ⟨uStar, rfl | rfl⟩
  · refine ⟨uStar, Or.inr fun t => ?_⟩
    dsimp only [wipeItem]
    split_ifs with ht
    · exact Or.inr ⟨ht, rfl⟩
    · exact Or.inl rfl
  · refine ⟨uStar, Or.inl fun t => ?_⟩
    dsimp only [wipeItem]
    split_ifs with ht
    · exact Or.inr ⟨rfl, ht⟩
    · exact Or.inl rfl

lemma itemOneSidedAddRemoveAdj_implies_itemAddRemoveAdj {U : Type*} {T : ℕ}
    {x y : TurnstileStream U T} (h : ItemOneSidedAddRemoveAdj x y) :
    ItemAddRemoveAdj x y := by
  rcases h with ⟨uStar, hL | hR⟩
  · exact ⟨uStar, fun t => (hL t).imp_right Or.inl⟩
  · exact ⟨uStar, fun t => (hR t).imp_right Or.inr⟩

lemma itemFullAddRemoveAdj_implies_itemAddRemoveAdj {U : Type*} [DecidableEq U] {T : ℕ}
    {x y : TurnstileStream U T} (h : ItemFullAddRemoveAdj x y) :
    ItemAddRemoveAdj x y :=
  itemOneSidedAddRemoveAdj_implies_itemAddRemoveAdj
    (itemFullAddRemoveAdj_implies_itemOneSidedAddRemoveAdj h)

/-- Separation witness: `ItemOneSidedAddRemoveAdj` is strictly broader than `ItemFullAddRemoveAdj`
(even on strict turnstile streams), because it permits erasing only some occurrences of `u*`. -/
lemma itemOneSidedAddRemoveAdj_not_implies_full :
    ∃ x y : TurnstileStream Unit 2,
      IsStrictTurnstile x ∧ IsStrictTurnstile y ∧
      ItemOneSidedAddRemoveAdj x y ∧ ¬ ItemFullAddRemoveAdj x y := by
  let x : TurnstileStream Unit 2 := fun _ => .insert ()
  let y : TurnstileStream Unit 2 := fun t => if t.val = 0 then .insert () else .noop
  refine ⟨x, y, ?_, ?_, ⟨(), Or.inr fun t => ?_⟩, ?_⟩
  · intro t u
    unfold mult
    refine Finset.sum_nonneg fun s _ => ?_
    split_ifs <;> simp [x, deltaEvent]
  · intro t u
    unfold mult
    refine Finset.sum_nonneg fun s _ => ?_
    split_ifs with h1
    · fin_cases s <;> simp [y, deltaEvent]
    · exact le_rfl
  · fin_cases t
    · left; simp [x, y]
    · right; simp [x, y, TurnstileEvent.item?]
  · rintro ⟨uStar, hL | hR⟩
    · have h0 := congrFun hL ⟨0, by omega⟩
      cases uStar
      simp [x, y, wipeItem, TurnstileEvent.item?] at h0
    · have h0 := congrFun hR ⟨0, by omega⟩
      cases uStar
      simp [x, y, wipeItem, TurnstileEvent.item?] at h0

/-- Separation witness: `ItemAddRemoveAdj` is strictly broader than `ItemOneSidedAddRemoveAdj`. -/
lemma itemAddRemoveAdj_not_implies_oneSided :
    ∃ x y : TurnstileStream Unit 2,
      ItemAddRemoveAdj x y ∧ ¬ ItemOneSidedAddRemoveAdj x y := by
  let x : TurnstileStream Unit 2 := fun t => if t.val = 0 then .insert () else .noop
  let y : TurnstileStream Unit 2 := fun t => if t.val = 0 then .noop else .insert ()
  refine ⟨x, y, ⟨(), fun t => ?_⟩, ?_⟩
  · fin_cases t
    · right; right; simp [x, y, TurnstileEvent.item?]
    · right; left; simp [x, y, TurnstileEvent.item?]
  · rintro ⟨_, hL | hR⟩
    · have h0 := hL ⟨0, by omega⟩
      simp [x, y] at h0
    · have h1 := hR ⟨1, by omega⟩
      simp [x, y] at h1

/-- Transfer from `ItemAddRemoveAdj` `(ε, δ)`-`ProbApproxDP` to the paper's exact
`ItemFullAddRemoveAdj` `(ε, δ)`-`ProbApproxDP` (with zero budget loss). -/
theorem probApproxDP_itemFull_of_itemAddRemove {U : Type*} [DecidableEq U] {T : ℕ}
    {β : Type*} [MeasurableSpace β] {M : TurnstileStream U T → Measure β} {ε δ : ℝ}
    (hdp : ProbApproxDP M ItemAddRemoveAdj ε δ) :
    ProbApproxDP M ItemFullAddRemoveAdj ε δ :=
  ⟨hdp.1, hdp.2.1, hdp.2.2.1, fun _ _ hxy s hs =>
    hdp.2.2.2 _ _ (itemFullAddRemoveAdj_implies_itemAddRemoveAdj hxy) s hs⟩

/-- Transfer from `ItemAddRemoveAdj` `ε`-`ProbPureDP` to the paper's exact
`ItemFullAddRemoveAdj` `ε`-`ProbPureDP` (with zero budget loss). -/
theorem probPureDP_itemFull_of_itemAddRemove {U : Type*} [DecidableEq U] {T : ℕ}
    {β : Type*} [MeasurableSpace β] {M : TurnstileStream U T → Measure β} {ε : ℝ}
    (hdp : ProbPureDP M ItemAddRemoveAdj ε) :
    ProbPureDP M ItemFullAddRemoveAdj ε :=
  ⟨hdp.1, hdp.2.1, fun _ _ hxy s hs =>
    hdp.2.2 _ _ (itemFullAddRemoveAdj_implies_itemAddRemoveAdj hxy) s hs⟩

lemma eventAddRemoveAdj_refl {U : Type*} {T : ℕ} (x : TurnstileStream U T) :
    EventAddRemoveAdj x x := Or.inl rfl

lemma eventAddRemoveAdj_symm {U : Type*} {T : ℕ} {x y : TurnstileStream U T}
    (h : EventAddRemoveAdj x y) : EventAddRemoveAdj y x := by
  rcases h with rfl | ⟨tStar, hne, hnoop⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨tStar, fun t ht => (hne t ht).symm, hnoop.symm⟩

lemma eventAddRemoveAdj_update_noop {U : Type*} {T : ℕ} (x : TurnstileStream U T) (tStar : Fin T) :
    EventAddRemoveAdj x (Function.update x tStar .noop) := by
  right
  refine ⟨tStar, fun t ht => (Function.update_of_ne ht _ x).symm, Or.inr (Function.update_self _ _ _)⟩

/-- Event-level add/remove adjacency implies `DPTheory.HammingAdj` (`EventReplaceAdj`). -/
lemma eventAddRemoveAdj_implies_hammingAdj {U : Type*} [DecidableEq U] {T : ℕ}
    {x y : TurnstileStream U T} (h : EventAddRemoveAdj x y) :
    EventReplaceAdj x y := by
  rcases h with rfl | ⟨tStar, hne, _⟩
  · exact DPTheory.hammingAdj_refl x
  · have hy : y = Function.update x tStar (y tStar) := by
      funext t
      by_cases ht : t = tStar
      · subst ht; simp
      · simp [Function.update_of_ne ht, hne t ht]
    rw [hy]
    exact DPTheory.hammingAdj_update x tStar (y tStar)

/-- Event-level replacement adjacency (`DPTheory.HammingAdj`) is a 2-step chain of
`EventAddRemoveAdj` (delete `x t*` to `noop`, then insert `y t*`). -/
lemma eventReplaceAdj_implies_adjChain_two {U : Type*} [DecidableEq U] {T : ℕ}
    {x y : TurnstileStream U T} (h : EventReplaceAdj x y) :
    DPTheory.AdjChain EventAddRemoveAdj 2 x y := by
  by_cases hxy : x = y
  · subst hxy
    exact DPTheory.AdjChain.step (eventAddRemoveAdj_refl x)
      (DPTheory.AdjChain.single (eventAddRemoveAdj_refl x))
  · have hpos : 0 < DPTheory.HammingDist x y :=
      Nat.pos_of_ne_zero (mt DPTheory.HammingDist_eq_zero.mp hxy)
    have hcard : (Finset.univ.filter (fun t : Fin T => x t ≠ y t)).card = 1 := by
      have hle : (Finset.univ.filter (fun t : Fin T => x t ≠ y t)).card ≤ 1 := h
      have hge : 1 ≤ (Finset.univ.filter (fun t : Fin T => x t ≠ y t)).card := hpos
      omega
    obtain ⟨tStar, htStar⟩ := Finset.card_eq_one.mp hcard
    have hne : ∀ t ≠ tStar, x t = y t := by
      intro t ht
      by_contra hxy_t
      have hmem : t ∈ Finset.univ.filter (fun s : Fin T => x s ≠ y s) := by simp [hxy_t]
      rw [htStar, Finset.mem_singleton] at hmem
      exact ht hmem
    let z : TurnstileStream U T := Function.update x tStar .noop
    have hxz : EventAddRemoveAdj x z := eventAddRemoveAdj_update_noop x tStar
    have hzy : EventAddRemoveAdj z y := by
      right
      refine ⟨tStar, ?_, Or.inl (Function.update_self _ _ _)⟩
      intro t ht
      simp [z, Function.update_of_ne ht, hne t ht]
    exact DPTheory.AdjChain.step hxz (DPTheory.AdjChain.single hzy)

/-- Transfer from event-level add/remove `(ε, δ)`-`ProbApproxDP` to event-level replacement
`(2ε, (1 + e^ε) δ)`-`ProbApproxDP` via the 2-step `AdjChain`. -/
theorem probApproxDP_eventReplace_of_eventAddRemove {U : Type*} [DecidableEq U] {T : ℕ}
    {β : Type*} [MeasurableSpace β] {M : TurnstileStream U T → Measure β} {ε δ : ℝ}
    (hdp : ProbApproxDP M EventAddRemoveAdj ε δ) :
    ProbApproxDP M EventReplaceAdj (2 * ε) ((1 + Real.exp ε) * δ) := by
  refine ⟨hdp.1, by linarith [hdp.2.1], mul_nonneg (by positivity) hdp.2.2.1, ?_⟩
  have hgp := hdp.2.2.2.group_privacy hdp.2.2.1 2
  intro x y hxy s hs
  have h := hgp x y (eventReplaceAdj_implies_adjChain_two hxy) s hs
  have hsum : (∑ j ∈ Finset.range 2, Real.exp ((j : ℝ) * ε)) = 1 + Real.exp ε := by
    simp [Finset.sum_range_succ]
  rw [hsum] at h
  simpa using h

/-- Transfer from event-level add/remove `ε`-`ProbPureDP` to event-level replacement
`(2ε)`-`ProbPureDP` via the 2-step `AdjChain`. -/
theorem probPureDP_eventReplace_of_eventAddRemove {U : Type*} [DecidableEq U] {T : ℕ}
    {β : Type*} [MeasurableSpace β] {M : TurnstileStream U T → Measure β} {ε : ℝ}
    (hdp : ProbPureDP M EventAddRemoveAdj ε) :
    ProbPureDP M EventReplaceAdj (2 * ε) := by
  refine ⟨hdp.1, by linarith [hdp.2.1], ?_⟩
  have hgp := hdp.2.2.group_privacy 2
  intro x y hxy s hs
  have h := hgp x y (eventReplaceAdj_implies_adjChain_two hxy) s hs
  simpa using h

/-- Event-level add/remove adjacency implies item-level add/remove adjacency. -/
lemma eventAddRemoveAdj_implies_itemAddRemoveAdj {U : Type*} [Nonempty U] {T : ℕ}
    {x y : TurnstileStream U T} (h : EventAddRemoveAdj x y) :
    ItemAddRemoveAdj x y := by
  rcases h with rfl | ⟨tStar, hne, hnoop⟩
  · exact ⟨Classical.arbitrary U, fun _ => Or.inl rfl⟩
  · rcases hnoop with hx | hy
    · cases hyt : y tStar with
      | noop => exact ⟨Classical.arbitrary U, fun t => Or.inl (by
          by_cases ht : t = tStar
          · subst ht; rw [hx, hyt]
          · exact hne t ht)⟩
      | insert u =>
        refine ⟨u, fun t => ?_⟩
        by_cases ht : t = tStar
        · subst ht; right; left; exact ⟨hx, by simp [TurnstileEvent.item?, hyt]⟩
        · exact Or.inl (hne t ht)
      | delete u =>
        refine ⟨u, fun t => ?_⟩
        by_cases ht : t = tStar
        · subst ht; right; left; exact ⟨hx, by simp [TurnstileEvent.item?, hyt]⟩
        · exact Or.inl (hne t ht)
    · cases hxt : x tStar with
      | noop => exact ⟨Classical.arbitrary U, fun t => Or.inl (by
          by_cases ht : t = tStar
          · subst ht; rw [hxt, hy]
          · exact hne t ht)⟩
      | insert u =>
        refine ⟨u, fun t => ?_⟩
        by_cases ht : t = tStar
        · subst ht; right; right; exact ⟨by simp [TurnstileEvent.item?, hxt], hy⟩
        · exact Or.inl (hne t ht)
      | delete u =>
        refine ⟨u, fun t => ?_⟩
        by_cases ht : t = tStar
        · subst ht; right; right; exact ⟨by simp [TurnstileEvent.item?, hxt], hy⟩
        · exact Or.inl (hne t ht)

/-- Exact multiplicity difference for two streams differing at most at timestamp `tStar`. -/
lemma mult_sub_of_eq_off_one {U : Type*} [DecidableEq U] {T : ℕ}
    {x y : TurnstileStream U T} {tStar : Fin T} (hne : ∀ t ≠ tStar, x t = y t)
    (t : ℕ) (u : U) :
    mult x t u - mult y t u =
      if tStar.val < t then deltaEvent u (x tStar) - deltaEvent u (y tStar) else 0 := by
  unfold mult
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single tStar]
  · split_ifs <;> ring
  · intro s _ hs
    rw [hne s hs, sub_self]
  · intro h; exact absurd (Finset.mem_univ tStar) h

/-- Exact activity difference for two streams differing at most at timestamp `tStar`. -/
lemma activity_diff_of_eq_off_one {U : Type*} [DecidableEq U] {T : ℕ}
    {x y : TurnstileStream U T} {tStar : Fin T} (hne : ∀ t ≠ tStar, x t = y t)
    (t : ℕ) (u : U) :
    (activity x t u : ℤ) - (activity y t u : ℤ) =
      if tStar.val < t then (activityEvent u (x tStar) : ℤ) - (activityEvent u (y tStar) : ℤ)
      else 0 := by
  unfold activity
  push_cast
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single tStar]
  · split_ifs <;> ring
  · intro s _ hs
    rw [hne s hs, sub_self]
  · intro h; exact absurd (Finset.mem_univ tStar) h

/-- Step-function multiplicity shift under `EventAddRemoveAdj`: either `x = y`, or there exist
`tStar : Fin T`, `uStar : U`, and `σ ∈ {-1, 1}` such that `mult x t u = mult y t u` for all
`u ≠ uStar`, and `mult x t uStar - mult y t uStar = if tStar.val < t then σ else 0`. -/
lemma eventAddRemoveAdj_mult_shift {U : Type*} [DecidableEq U] {T : ℕ}
    {x y : TurnstileStream U T} (h : EventAddRemoveAdj x y) :
    x = y ∨ ∃ (tStar : Fin T) (uStar : U) (σ : ℤ), (σ = 1 ∨ σ = -1) ∧
      (∀ t ≠ tStar, x t = y t) ∧
      (∀ t : ℕ, ∀ u : U,
        mult x t u - mult y t u = if u = uStar ∧ tStar.val < t then σ else 0) ∧
      (∀ t : ℕ, ∀ u : U,
        |(activity x t u : ℤ) - (activity y t u : ℤ)| ≤ if u = uStar ∧ tStar.val < t then 1 else 0) := by
  rcases h with rfl | ⟨tStar, hne, hnoop⟩
  · exact Or.inl rfl
  · by_cases heq : x tStar = y tStar
    · left
      funext t
      by_cases ht : t = tStar
      · subst ht; exact heq
      · exact hne t ht
    · right
      rcases hnoop with hx | hy
      · cases hyt : y tStar with
        | noop => exact absurd (hx.trans hyt.symm) heq
        | insert uStar =>
          refine ⟨tStar, uStar, -1, Or.inr rfl, hne, ?_, ?_⟩
          · intro t u
            rw [mult_sub_of_eq_off_one hne t u, hx, hyt]
            rcases eq_or_ne u uStar with rfl | hu
            · by_cases ht : tStar.val < t <;> simp [deltaEvent, ht]
            · by_cases ht : tStar.val < t <;> simp [deltaEvent, hu, hu.symm, ht]
          · intro t u
            rw [activity_diff_of_eq_off_one hne t u, hx, hyt]
            rcases eq_or_ne u uStar with rfl | hu
            · by_cases ht : tStar.val < t <;> simp [activityEvent, ht]
            · by_cases ht : tStar.val < t <;> simp [activityEvent, hu, hu.symm, ht]
        | delete uStar =>
          refine ⟨tStar, uStar, 1, Or.inl rfl, hne, ?_, ?_⟩
          · intro t u
            rw [mult_sub_of_eq_off_one hne t u, hx, hyt]
            rcases eq_or_ne u uStar with rfl | hu
            · by_cases ht : tStar.val < t <;> simp [deltaEvent, ht]
            · by_cases ht : tStar.val < t <;> simp [deltaEvent, hu, hu.symm, ht]
          · intro t u
            rw [activity_diff_of_eq_off_one hne t u, hx, hyt]
            rcases eq_or_ne u uStar with rfl | hu
            · by_cases ht : tStar.val < t <;> simp [activityEvent, ht]
            · by_cases ht : tStar.val < t <;> simp [activityEvent, hu, hu.symm, ht]
      · cases hxt : x tStar with
        | noop => exact absurd (hxt.trans hy.symm) heq
        | insert uStar =>
          refine ⟨tStar, uStar, 1, Or.inl rfl, hne, ?_, ?_⟩
          · intro t u
            rw [mult_sub_of_eq_off_one hne t u, hxt, hy]
            rcases eq_or_ne u uStar with rfl | hu
            · by_cases ht : tStar.val < t <;> simp [deltaEvent, ht]
            · by_cases ht : tStar.val < t <;> simp [deltaEvent, hu, hu.symm, ht]
          · intro t u
            rw [activity_diff_of_eq_off_one hne t u, hxt, hy]
            rcases eq_or_ne u uStar with rfl | hu
            · by_cases ht : tStar.val < t <;> simp [activityEvent, ht]
            · by_cases ht : tStar.val < t <;> simp [activityEvent, hu, hu.symm, ht]
        | delete uStar =>
          refine ⟨tStar, uStar, -1, Or.inr rfl, hne, ?_, ?_⟩
          · intro t u
            rw [mult_sub_of_eq_off_one hne t u, hxt, hy]
            rcases eq_or_ne u uStar with rfl | hu
            · by_cases ht : tStar.val < t <;> simp [deltaEvent, ht]
            · by_cases ht : tStar.val < t <;> simp [deltaEvent, hu, hu.symm, ht]
          · intro t u
            rw [activity_diff_of_eq_off_one hne t u, hxt, hy]
            rcases eq_or_ne u uStar with rfl | hu
            · by_cases ht : tStar.val < t <;> simp [activityEvent, ht]
            · by_cases ht : tStar.val < t <;> simp [activityEvent, hu, hu.symm, ht]

/-- Distinct count sensitivity under `EventAddRemoveAdj`: `|D_t(x) - D_t(y)| ≤ 1`. -/
lemma distinctCount_sensitivity_eventAddRemove {U : Type*} [DecidableEq U] {T : ℕ}
    (mode : PresenceMode) {x y : TurnstileStream U T} (h : EventAddRemoveAdj x y) (t : ℕ) :
    |(distinctCount mode x t : ℤ) - (distinctCount mode y t : ℤ)| ≤ 1 := by
  rcases eventAddRemoveAdj_mult_shift h with rfl | ⟨tStar, uStar, σ, _, _, hmult, _⟩
  · simp
  · let S : Finset U := activeItems x ∪ activeItems y ∪ {uStar}
    rw [distinctCount_eq_sum_superset mode x t (Finset.subset_union_left.trans Finset.subset_union_left),
        distinctCount_eq_sum_superset mode y t (Finset.subset_union_right.trans Finset.subset_union_left)]
    push_cast
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single uStar]
    · have h1 := presenceNat_le_one mode (mult x t uStar)
      have h2 := presenceNat_le_one mode (mult y t uStar)
      rw [abs_le]; constructor <;> omega
    · intro u _ hu
      have hm := hmult t u
      simp only [hu, false_and, ↓reduceIte] at hm
      have hmeq : mult x t u = mult y t u := sub_eq_zero.mp hm
      rw [hmeq, sub_self]
    · intro hnu; exact absurd (Finset.mem_union_right _ (Finset.mem_singleton_self uStar)) hnu

/-- Distinct count sensitivity under `ItemAddRemoveAdj`: `|D_t(x) - D_t(y)| ≤ 1`. -/
lemma distinctCount_sensitivity_itemAddRemove {U : Type*} [DecidableEq U] {T : ℕ}
    (mode : PresenceMode) {x y : TurnstileStream U T} (h : ItemAddRemoveAdj x y) (t : ℕ) :
    |(distinctCount mode x t : ℤ) - (distinctCount mode y t : ℤ)| ≤ 1 := by
  rcases h with ⟨uStar, hitem⟩
  let S : Finset U := activeItems x ∪ activeItems y ∪ {uStar}
  rw [distinctCount_eq_sum_superset mode x t (Finset.subset_union_left.trans Finset.subset_union_left),
      distinctCount_eq_sum_superset mode y t (Finset.subset_union_right.trans Finset.subset_union_left)]
  push_cast
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single uStar]
  · have h1 := presenceNat_le_one mode (mult x t uStar)
    have h2 := presenceNat_le_one mode (mult y t uStar)
    rw [abs_le]; constructor <;> omega
  · intro u _ hu
    have hmeq : mult x t u = mult y t u := by
      unfold mult
      refine Finset.sum_congr rfl fun s _ => ?_
      split_ifs
      · rcases hitem s with hEq | ⟨hx, hy⟩ | ⟨hx, hy⟩
        · rw [hEq]
        · have hy0 : deltaEvent u (y s) = 0 :=
            deltaEvent_eq_zero_of_ne_item (by rw [hy]; exact fun h => hu (Option.some.inj h).symm)
          rw [hx, hy0]; rfl
        · have hx0 : deltaEvent u (x s) = 0 :=
            deltaEvent_eq_zero_of_ne_item (by rw [hx]; exact fun h => hu (Option.some.inj h).symm)
          rw [hx0, hy]; rfl
      · rfl
    rw [hmeq, sub_self]
  · intro hnu; exact absurd (Finset.mem_union_right _ (Finset.mem_singleton_self uStar)) hnu

end TurnstileModel

/-! ### Section 2: Core DP Primitives Built Directly on `DPTheory` -/

section DPPrimitives

/-! #### 2.1 Rényi DP / zCDP to Approximate DP Conversion (Bun–Steinke 2016) -/

/-- **Rényi-DP to `(ε, δ)`-indistinguishability conversion**: if `P, Q` are probability measures
with `renyiDiv r P Q ≤ γ` (`r > 1`, `γ ≥ 0`), then for every `ε : ℝ`,
`EpsDeltaClose P Q ε (exp (-(r - 1) * (ε - γ)))`. -/
theorem epsDeltaClose_of_renyiDiv_le {β : Type*} [MeasurableSpace β]
    {P Q : Measure β} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {r γ : ℝ} (hr : 1 < r) (hγ : 0 ≤ γ)
    (hrenyi : renyiDiv r P Q ≤ ENNReal.ofReal γ) (ε : ℝ) :
    EpsDeltaClose P Q ε (Real.exp (-(r - 1) * (ε - γ))) := by
  have hr1 : 0 < r - 1 := by linarith
  have hac : P ≪ Q := by
    by_contra hnac
    rw [renyiDiv_of_not_ac hr hnac] at hrenyi
    exact absurd (top_le_iff.mp hrenyi) ENNReal.ofReal_ne_top
  set f : β → ℝ≥0∞ := P.rnDeriv Q
  have hf_meas : Measurable f := Measure.measurable_rnDeriv P Q
  have hI_ne_top : (∫⁻ x, f x ^ r ∂Q) ≠ ⊤ := by
    by_contra htop
    have htop' : renyiDiv r P Q = ⊤ := by
      unfold renyiDiv
      have htop_f : (∫⁻ x, (P.rnDeriv Q x) ^ r ∂Q) = ⊤ := htop
      simp [hr, hac, htop_f]
    rw [htop'] at hrenyi
    exact absurd (top_le_iff.mp hrenyi) ENNReal.ofReal_ne_top
  have hI_le : ∫⁻ x, f x ^ r ∂Q ≤ ENNReal.ofReal (Real.exp ((r - 1) * γ)) := by
    rw [renyiDiv_of_ac hr hac hI_ne_top] at hrenyi
    by_cases hI0 : (∫⁻ x, f x ^ r ∂Q) = 0
    · rw [hI0]; exact zero_le
    · have hI_pos : 0 < (∫⁻ x, f x ^ r ∂Q).toReal := ENNReal.toReal_pos hI0 hI_ne_top
      have hlog_le : Real.log (∫⁻ x, f x ^ r ∂Q).toReal / (r - 1) ≤ γ := by
        have hle' := (ENNReal.ofReal_le_ofReal_iff hγ).mp hrenyi
        rw [div_eq_inv_mul]
        exact hle'
      have hlog_mul : Real.log (∫⁻ x, f x ^ r ∂Q).toReal ≤ (r - 1) * γ := by
        have := (div_le_iff₀ hr1).mp hlog_le
        linarith
      have hexp_le : (∫⁻ x, f x ^ r ∂Q).toReal ≤ Real.exp ((r - 1) * γ) := by
        calc
          (∫⁻ x, f x ^ r ∂Q).toReal = Real.exp (Real.log (∫⁻ x, f x ^ r ∂Q).toReal) :=
            (Real.exp_log hI_pos).symm
          _ ≤ Real.exp ((r - 1) * γ) := Real.exp_le_exp.mpr hlog_mul
      rw [← ENNReal.ofReal_toReal hI_ne_top]
      exact ENNReal.ofReal_le_ofReal hexp_le
  intro S hS
  set t : ℝ≥0∞ := ENNReal.ofReal (Real.exp ε)
  have ht_pos : 0 < t := ENNReal.ofReal_pos.mpr (Real.exp_pos ε)
  have ht_ne_top : t ≠ ⊤ := ENNReal.ofReal_ne_top
  let A : Set β := {x | f x ≤ t}
  let B : Set β := {x | t < f x}
  have hA : MeasurableSet A := measurableSet_le hf_meas measurable_const
  have hB : MeasurableSet B := measurableSet_lt measurable_const hf_meas
  have hP_eq : P S = ∫⁻ x, S.indicator f x ∂Q := by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq P Q hac]
    rw [withDensity_apply _ hS, lintegral_indicator hS]
  have hsplit_ind : ∀ x : β, S.indicator f x = (S ∩ A).indicator f x + (S ∩ B).indicator f x := by
    intro x
    by_cases hxS : x ∈ S
    · rcases le_or_gt (f x) t with hle | hgt
      · have h1 : x ∈ S ∩ A := ⟨hxS, hle⟩
        have h2 : x ∉ S ∩ B := fun h => not_lt_of_ge hle h.2
        simp [hxS, h1, h2]
      · have h1 : x ∉ S ∩ A := fun h => not_lt_of_ge h.2 hgt
        have h2 : x ∈ S ∩ B := ⟨hxS, hgt⟩
        simp [hxS, h1, h2]
    · have h1 : x ∉ S ∩ A := fun h => hxS h.1
      have h2 : x ∉ S ∩ B := fun h => hxS h.1
      simp [hxS, h1, h2]
  have hsplit : P S = (∫⁻ x, (S ∩ A).indicator f x ∂Q) + (∫⁻ x, (S ∩ B).indicator f x ∂Q) := by
    rw [hP_eq]
    simp_rw [hsplit_ind]
    exact lintegral_add_left (hf_meas.indicator (hS.inter hA)) _
  rw [hsplit]
  have hterm1 : ∫⁻ x, (S ∩ A).indicator f x ∂Q ≤ t * Q S := by
    calc
      ∫⁻ x, (S ∩ A).indicator f x ∂Q
        ≤ ∫⁻ x, (S ∩ A).indicator (fun _ => t) x ∂Q := by
          refine lintegral_mono fun x => ?_
          by_cases hx : x ∈ S ∩ A
          · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]; exact hx.2
          · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
      _ = t * Q (S ∩ A) := by
          rw [lintegral_indicator (hS.inter hA), setLIntegral_const]
      _ ≤ t * Q S := by gcongr; exact Set.inter_subset_left
  have hterm2 : ∫⁻ x, (S ∩ B).indicator f x ∂Q ≤
      ENNReal.ofReal (Real.exp (-(r - 1) * (ε - γ))) := by
    have hpoint : ∀ x : β, (S ∩ B).indicator f x ≤ t ^ (-(r - 1)) * f x ^ r := by
      intro x
      by_cases hx : x ∈ S ∩ B
      · rw [Set.indicator_of_mem hx]
        have hlt : t < f x := hx.2
        by_cases htop : f x = ⊤
        · rw [htop, ENNReal.top_rpow_of_pos (by linarith : 0 < r)]
          have hpos_pow : 0 < t ^ (-(r - 1)) := ENNReal.rpow_pos ht_pos ht_ne_top
          rw [ENNReal.mul_top hpos_pow.ne']
        · have hfx_pos : 0 < f x := lt_of_le_of_lt zero_le hlt
          have hmul_pow : t ^ (-(r - 1)) * f x ^ r = (f x / t) ^ (r - 1) * f x := by
            have hfx_r : f x ^ r = f x ^ (r - 1) * f x := by
              conv_lhs => rw [show r = (r - 1) + 1 by ring]
              rw [ENNReal.rpow_add (r - 1) 1 hfx_pos.ne' htop, ENNReal.rpow_one]
            rw [hfx_r, ENNReal.div_rpow_of_nonneg _ _ hr1.le, ENNReal.rpow_neg, div_eq_mul_inv]
            ring
          rw [hmul_pow]
          have h1le : (1 : ℝ≥0∞) ≤ (f x / t) ^ (r - 1) := by
            have hge1 : (1 : ℝ≥0∞) ≤ f x / t := by
              rw [ENNReal.le_div_iff_mul_le (Or.inl ht_pos.ne') (Or.inl ht_ne_top), one_mul]
              exact hlt.le
            exact ENNReal.one_le_rpow hge1 hr1
          calc
            f x = 1 * f x := (one_mul _).symm
            _ ≤ (f x / t) ^ (r - 1) * f x := by gcongr
      · rw [Set.indicator_of_notMem hx]; exact zero_le
    have ht_pow : t ^ (-(r - 1)) = ENNReal.ofReal (Real.exp (-(r - 1) * ε)) := by
      dsimp only [t]
      rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos ε), ← Real.exp_mul]
      congr 2; ring
    calc
      ∫⁻ x, (S ∩ B).indicator f x ∂Q
        ≤ ∫⁻ x, t ^ (-(r - 1)) * f x ^ r ∂Q := lintegral_mono hpoint
      _ = t ^ (-(r - 1)) * ∫⁻ x, f x ^ r ∂Q := lintegral_const_mul _ (hf_meas.pow_const r)
      _ ≤ t ^ (-(r - 1)) * ENNReal.ofReal (Real.exp ((r - 1) * γ)) := by gcongr
      _ = ENNReal.ofReal (Real.exp (-(r - 1) * (ε - γ))) := by
        rw [ht_pow, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        congr 2; ring
  exact add_le_add hterm1 hterm2

/-- **Bun–Steinke `ρ`-zCDP to `(ε, δ)`-ApproxDP conversion**:
if a probability mechanism `M` satisfies `ZCDP M Adj ρ` (`ρ > 0`), then for every `δ ∈ (0, 1)`,
`M` satisfies `ApproxDP M Adj (ρ + 2 * √(ρ * log (1 / δ))) δ`. -/
theorem zcdp_to_approxDP {α β : Type*} [MeasurableSpace β]
    {M : α → Measure β} [∀ x, IsProbabilityMeasure (M x)]
    {Adj : α → α → Prop} {ρ δ : ℝ} (hρ : 0 < ρ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hM : ZCDP M Adj ρ) :
    ApproxDP M Adj (ρ + 2 * Real.sqrt (ρ * Real.log (1 / δ))) δ := by
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  set r : ℝ := 1 + Real.sqrt (Real.log (1 / δ) / ρ)
  have hr : 1 < r := by
    dsimp only [r]
    have : 0 < Real.sqrt (Real.log (1 / δ) / ρ) := Real.sqrt_pos.mpr (div_pos hlog_pos hρ)
    linarith
  have hrγ_nn : 0 ≤ r * ρ := by positivity
  intro x y hxy
  have hclose := epsDeltaClose_of_renyiDiv_le hr hrγ_nn (hM x y hxy r hr)
    (ρ + 2 * Real.sqrt (ρ * Real.log (1 / δ)))
  have hδ_eq : Real.exp (-(r - 1) * ((ρ + 2 * Real.sqrt (ρ * Real.log (1 / δ))) - r * ρ)) = δ := by
    have hrm1 : r - 1 = Real.sqrt (Real.log (1 / δ) / ρ) := by dsimp only [r]; ring
    have hprod1 : Real.sqrt (Real.log (1 / δ) / ρ) * ρ = Real.sqrt (ρ * Real.log (1 / δ)) := by
      rw [Real.sqrt_div hlog_pos.le, div_mul_eq_mul_div,
          Real.sqrt_mul hρ.le, mul_comm (Real.sqrt ρ)]
      have hsq : Real.sqrt ρ * Real.sqrt ρ = ρ := Real.mul_self_sqrt hρ.le
      have hne : Real.sqrt ρ ≠ 0 := (Real.sqrt_pos.mpr hρ).ne'
      field_simp [hne]
      nlinarith [hsq]
    have hprod2 : Real.sqrt (Real.log (1 / δ) / ρ) * Real.sqrt (ρ * Real.log (1 / δ)) =
        Real.log (1 / δ) := by
      rw [← Real.sqrt_mul (div_nonneg hlog_pos.le hρ.le)]
      have hcancel : Real.log (1 / δ) / ρ * (ρ * Real.log (1 / δ)) = Real.log (1 / δ) ^ 2 := by
        field_simp [hρ.ne']
      rw [hcancel, Real.sqrt_sq hlog_pos.le]
    have hexp_arg :
        -(r - 1) * ((ρ + 2 * Real.sqrt (ρ * Real.log (1 / δ))) - r * ρ) = -Real.log (1 / δ) := by
      have hsub : (ρ + 2 * Real.sqrt (ρ * Real.log (1 / δ))) - r * ρ =
          Real.sqrt (ρ * Real.log (1 / δ)) := by
        have hrρ : r * ρ = ρ + (r - 1) * ρ := by ring
        rw [hrρ, hrm1, hprod1]; ring
      rw [hsub, hrm1, neg_mul, hprod2]
    rw [hexp_arg, Real.exp_neg, Real.exp_log (one_div_pos.mpr hδ0), one_div, inv_inv]
  rwa [hδ_eq] at hclose

/-- Calibrated zCDP-to-ApproxDP corollary: for `ε ∈ (0, 1]` and `δ ∈ (0, 1/2)`,
`ρ = ε² / (16 * log (1 / δ))` implies `(ε, δ)`-`ApproxDP`. -/
theorem zcdp_to_approxDP_calibrated {α β : Type*} [MeasurableSpace β]
    {M : α → Measure β} [∀ x, IsProbabilityMeasure (M x)]
    {Adj : α → α → Prop} {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hM : ZCDP M Adj (ε ^ 2 / (16 * Real.log (1 / δ)))) :
    ApproxDP M Adj ε δ := by
  have hlog_ge : Real.log 2 ≤ Real.log (1 / δ) := by
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ hδ0]; linarith
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog_pos : 0 < Real.log (1 / δ) := by linarith
  set ρ : ℝ := ε ^ 2 / (16 * Real.log (1 / δ))
  have hρ_pos : 0 < ρ := by positivity
  have hbase := zcdp_to_approxDP hρ_pos hδ0 (by linarith) hM
  refine hbase.mono ?_ le_rfl
  have hterm1 : ρ ≤ ε / 2 := by
    dsimp only [ρ]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hterm2 : 2 * Real.sqrt (ρ * Real.log (1 / δ)) = ε / 2 := by
    have hmul : ρ * Real.log (1 / δ) = (ε / 4) ^ 2 := by
      dsimp only [ρ]
      field_simp [hlog_pos.ne']
      ring
    rw [hmul, Real.sqrt_sq (by positivity)]
    ring
  linarith

/-! #### 2.2 Product Gaussian Vector Mechanism on `DPTheory.gaussianMech` -/

/-- Helper: product of nonneg `r`-th powers in `ℝ≥0∞`. -/
private lemma ennreal_finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞)
    {r : ℝ} (hr : 0 ≤ r) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ENNReal.mul_rpow_of_nonneg _ _ hr, ih]

/-- Helper: Lebesgue integral of a coordinatewise product over `Measure.pi` on `Fin n`. -/
private lemma lintegral_pi_fin_prod : ∀ {n : ℕ} {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)]
    (f : ∀ i, α i → ℝ≥0∞) (_hf : ∀ i, Measurable (f i)),
    ∫⁻ x, ∏ i : Fin n, f i (x i) ∂(Measure.pi μ) = ∏ i : Fin n, ∫⁻ y, f i y ∂(μ i)
  | 0, _, _, _, _, _, _ => by
    simp
  | n + 1, α, _, μ, _, f, hf => by
    let e := MeasurableEquiv.piFinSuccAbove α 0
    have hmp := measurePreserving_piFinSuccAbove μ 0
    have hmeas_rhs : Measurable (fun p : α 0 × (∀ j : Fin n, α (Fin.succAbove 0 j)) =>
        f 0 p.1 * ∏ j : Fin n, f (Fin.succAbove 0 j) (p.2 j)) := by
      refine (hf 0).comp measurable_fst |>.mul ?_
      refine Finset.measurable_prod Finset.univ fun j _ =>
        (hf (Fin.succAbove 0 j)).comp ((measurable_pi_apply j).comp measurable_snd)
    have hpull :
        ∫⁻ x, ∏ i : Fin (n + 1), f i (x i) ∂(Measure.pi μ) =
          ∫⁻ p, f 0 p.1 * (∏ j : Fin n, f (Fin.succAbove 0 j) (p.2 j))
            ∂((μ 0).prod (Measure.pi fun j : Fin n => μ (Fin.succAbove 0 j))) := by
      rw [← hmp.map_eq, lintegral_map hmeas_rhs e.measurable]
      refine lintegral_congr fun x => ?_
      rw [Fin.prod_univ_succ]
      rfl
    rw [hpull]
    have hprod := MeasureTheory.lintegral_prod_mul (μ := μ 0)
      (ν := Measure.pi fun j : Fin n => μ (Fin.succAbove 0 j))
      (f := f 0)
      (g := fun y => ∏ j : Fin n, f (Fin.succAbove 0 j) (y j))
      (hf 0).aemeasurable
      (Finset.measurable_prod Finset.univ fun j _ =>
        (hf (Fin.succAbove 0 j)).comp (measurable_pi_apply j)).aemeasurable
    rw [hprod, lintegral_pi_fin_prod (fun j => μ (Fin.succAbove 0 j))
        (fun j => f (Fin.succAbove 0 j)) (fun j => hf (Fin.succAbove 0 j)),
        Fin.prod_univ_succ]
    simp only [Fin.succAbove_zero]
    rfl

/-- Helper: Lebesgue integral of a coordinatewise product over `Measure.pi` on any `[Fintype ι]`. -/
private lemma lintegral_pi_prod {ι : Type*} [Fintype ι] {α : Type*} [MeasurableSpace α]
    (μ : ι → Measure α) [∀ i, SigmaFinite (μ i)]
    (f : ι → α → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x, ∏ i : ι, f i (x i) ∂(Measure.pi μ) = ∏ i : ι, ∫⁻ y, f i y ∂(μ i) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let mEquiv : (Fin (Fintype.card ι) → α) ≃ᵐ (ι → α) :=
    MeasurableEquiv.piCongrLeft (fun _ => α) e.symm
  have hmp : MeasurePreserving mEquiv (Measure.pi fun j => μ (e.symm j)) (Measure.pi μ) :=
    measurePreserving_piCongrLeft μ e.symm
  have hmeas_prod : Measurable (fun x : ι → α => ∏ i : ι, f i (x i)) :=
    Finset.measurable_prod Finset.univ fun i _ => (hf i).comp (measurable_pi_apply i)
  have h1 :
      ∫⁻ x, ∏ i : ι, f i (x i) ∂(Measure.pi μ) =
        ∫⁻ z, ∏ j : Fin (Fintype.card ι), f (e.symm j) (z j)
          ∂(Measure.pi fun j => μ (e.symm j)) := by
    rw [← hmp.map_eq, lintegral_map hmeas_prod mEquiv.measurable]
    refine lintegral_congr fun z => ?_
    refine (Fintype.prod_equiv e (fun i => f i (mEquiv z i))
      (fun j => f (e.symm j) (z j)) ?_)
    intro i
    have hval : mEquiv z i = z (e i) := by
      change Equiv.piCongrLeft (fun _ => α) e.symm z i = z (e i)
      conv_lhs => rw [← e.symm_apply_apply i]
      exact Equiv.piCongrLeft_apply_apply (fun _ => α) e.symm z (e i)
    rw [hval, Equiv.symm_apply_apply]
  rw [h1, lintegral_pi_fin_prod (fun j => μ (e.symm j)) (fun j => f (e.symm j))
    (fun j => hf (e.symm j))]
  exact (Fintype.prod_equiv e (fun i => ∫⁻ y, f i y ∂(μ i))
    (fun j => ∫⁻ y, f (e.symm j) y ∂(μ (e.symm j))) (fun i => by simp)).symm

/-- Multidimensional independent Gaussian mechanism on `ι → ℝ` (`[Fintype ι]`), built directly
as the product measure of `DPTheory.gaussianMech` across all coordinates `i : ι`. -/
noncomputable def gaussianVecMech {α ι : Type*} [Fintype ι]
    (q : α → ι → ℝ) (v : ℝ≥0) (x : α) : Measure (ι → ℝ) :=
  Measure.pi (fun i => gaussianMech (fun a => q a i) v x)

instance instIsProbabilityMeasureGaussianVecMech {α ι : Type*} [Fintype ι]
    (q : α → ι → ℝ) (v : ℝ≥0) (x : α) :
    IsProbabilityMeasure (gaussianVecMech q v x) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun i => gaussianMech (fun a => q a i) v x)))

/-- Exact 1D Gaussian Rényi integral:
`∫⁻ y, (gaussianPDF μ₁ v y / gaussianPDF μ₂ v y)^r ∂(gaussianReal μ₂ v) = exp(r(r-1)(μ₁-μ₂)²/(2v))`. -/
private lemma lintegral_gaussianPDF_ratio_rpow (r : ℝ) (μ₁ μ₂ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∫⁻ y, (gaussianPDF μ₁ v y / gaussianPDF μ₂ v y) ^ r ∂(gaussianReal μ₂ v) =
      ENNReal.ofReal (Real.exp (r * (r - 1) * (μ₁ - μ₂) ^ 2 / (2 * (v : ℝ)))) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have h2v_ne : (2 : ℝ) * (v : ℝ) ≠ 0 := by positivity
  let μr : ℝ := r * μ₁ + (1 - r) * μ₂
  let C : ℝ := Real.exp (r * (r - 1) * (μ₁ - μ₂) ^ 2 / (2 * (v : ℝ)))
  have hpoint : ∀ x : ℝ,
      (gaussianPDF μ₁ v x / gaussianPDF μ₂ v x) ^ r * gaussianPDF μ₂ v x =
        ENNReal.ofReal C * gaussianPDF μr v x := by
    intro x
    have hp1 : 0 < gaussianPDFReal μ₁ v x := gaussianPDFReal_pos μ₁ v x hv
    have hp2 : 0 < gaussianPDFReal μ₂ v x := gaussianPDFReal_pos μ₂ v x hv
    simp only [gaussianPDF]
    rw [← ENNReal.ofReal_div_of_pos hp2,
        ENNReal.ofReal_rpow_of_pos (div_pos hp1 hp2),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (div_pos hp1 hp2).le r),
        ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    congr 1
    simp only [gaussianPDFReal]
    have hsqrt_ne : (√(2 * Real.pi * (v : ℝ)))⁻¹ ≠ 0 := by positivity
    rw [mul_div_mul_left _ _ hsqrt_ne, ← Real.exp_sub, ← Real.exp_mul]
    rw [show Real.exp ((-(x - μ₁) ^ 2 / (2 * ↑v) - -(x - μ₂) ^ 2 / (2 * ↑v)) * r) *
          ((√(2 * Real.pi * ↑v))⁻¹ * Real.exp (-(x - μ₂) ^ 2 / (2 * ↑v))) =
          (√(2 * Real.pi * ↑v))⁻¹ *
            (Real.exp ((-(x - μ₁) ^ 2 / (2 * ↑v) - -(x - μ₂) ^ 2 / (2 * ↑v)) * r) *
              Real.exp (-(x - μ₂) ^ 2 / (2 * ↑v))) by ring]
    rw [show C * ((√(2 * Real.pi * ↑v))⁻¹ * Real.exp (-(x - μr) ^ 2 / (2 * ↑v))) =
          (√(2 * Real.pi * ↑v))⁻¹ * (C * Real.exp (-(x - μr) ^ 2 / (2 * ↑v))) by ring]
    congr 1
    dsimp only [C, μr]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp [h2v_ne]
    ring
  calc
    ∫⁻ x, (gaussianPDF μ₁ v x / gaussianPDF μ₂ v x) ^ r ∂(gaussianReal μ₂ v)
      = ∫⁻ x, (gaussianPDF μ₁ v x / gaussianPDF μ₂ v x) ^ r * gaussianPDF μ₂ v x := by
          rw [gaussianReal_of_var_ne_zero μ₂ hv]
          have hm : AEMeasurable (fun x => (gaussianPDF μ₁ v x / gaussianPDF μ₂ v x) ^ r) volume :=
            (((measurable_gaussianPDF μ₁ v).div (measurable_gaussianPDF μ₂ v)).pow_const r).aemeasurable
          rw [lintegral_withDensity_eq_lintegral_mul₀ (measurable_gaussianPDF μ₂ v).aemeasurable hm]
          refine lintegral_congr fun x => mul_comm _ _
    _ = ∫⁻ x, ENNReal.ofReal C * gaussianPDF μr v x := lintegral_congr hpoint
    _ = ENNReal.ofReal C * ∫⁻ x, gaussianPDF μr v x :=
        lintegral_const_mul _ (measurable_gaussianPDF μr v)
    _ = ENNReal.ofReal C := by rw [lintegral_gaussianPDF_eq_one μr hv, mul_one]

/-- Exact Rényi divergence of two product measures of non-degenerate `gaussianReal`s:
`D_r(∏_i N(μ₁ i, v) ‖ ∏_i N(μ₂ i, v)) = ENNReal.ofReal (r * (∑ i, (μ₁ i - μ₂ i)²) / (2 * v))`. -/
theorem renyiDiv_pi_gaussianReal {ι : Type*} [Fintype ι]
    {r : ℝ} (hr : 1 < r) (μ₁ μ₂ : ι → ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    renyiDiv r (Measure.pi fun i => gaussianReal (μ₁ i) v)
      (Measure.pi fun i => gaussianReal (μ₂ i) v) =
      ENNReal.ofReal (r * (∑ i : ι, (μ₁ i - μ₂ i) ^ 2) / (2 * (v : ℝ))) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have h2v_ne : (2 : ℝ) * (v : ℝ) ≠ 0 := by positivity
  have hr1_pos : 0 < r - 1 := by linarith
  let P : Measure (ι → ℝ) := Measure.pi fun i => gaussianReal (μ₁ i) v
  let Q : Measure (ι → ℝ) := Measure.pi fun i => gaussianReal (μ₂ i) v
  let ratio : (ι → ℝ) → ℝ≥0∞ := fun x => ∏ i : ι, (gaussianPDF (μ₁ i) v (x i) / gaussianPDF (μ₂ i) v (x i))
  have hratio_meas : Measurable ratio := by
    refine Finset.measurable_prod Finset.univ fun i _ => ?_
    exact ((measurable_gaussianPDF (μ₁ i) v).comp (measurable_pi_apply i)).div
      ((measurable_gaussianPDF (μ₂ i) v).comp (measurable_pi_apply i))
  have hP_eq : P = Q.withDensity ratio := by
    refine Measure.pi_eq fun s hs => ?_
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
    have hprod_ind :
        ∀ x : ι → ℝ, (Set.univ.pi s).indicator ratio x =
          ∏ i : ι, (s i).indicator (fun y => gaussianPDF (μ₁ i) v y / gaussianPDF (μ₂ i) v y) (x i) := by
      intro x
      by_cases hx : x ∈ Set.univ.pi s
      · rw [Set.indicator_of_mem hx]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Set.indicator_of_mem (hx i trivial)]
      · rw [Set.indicator_of_notMem hx]
        simp only [Set.mem_univ_pi, not_forall] at hx
        rcases hx with ⟨i₀, hi₀⟩
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        rw [Set.indicator_of_notMem hi₀]
    rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
    simp_rw [hprod_ind]
    have hmeas_i : ∀ i : ι, Measurable
        ((s i).indicator (fun y => gaussianPDF (μ₁ i) v y / gaussianPDF (μ₂ i) v y)) := fun i =>
      ((measurable_gaussianPDF (μ₁ i) v).div (measurable_gaussianPDF (μ₂ i) v)).indicator (hs i)
    rw [lintegral_pi_prod (fun i => gaussianReal (μ₂ i) v) _ hmeas_i]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [lintegral_indicator (hs i), ← withDensity_apply _ (hs i)]
    have hwd : (gaussianReal (μ₂ i) v).withDensity
        (gaussianPDF (μ₁ i) v / gaussianPDF (μ₂ i) v) = gaussianReal (μ₁ i) v := by
      rw [gaussianReal_of_var_ne_zero (μ₁ i) hv, gaussianReal_of_var_ne_zero (μ₂ i) hv,
          ← withDensity_mul volume (measurable_gaussianPDF (μ₂ i) v)
            ((measurable_gaussianPDF (μ₁ i) v).div (measurable_gaussianPDF (μ₂ i) v))]
      congr 1; funext y
      have hpos : gaussianPDF (μ₂ i) v y ≠ 0 := (gaussianPDF_pos (μ₂ i) hv y).ne'
      exact ENNReal.mul_div_cancel hpos gaussianPDF_ne_top
    exact congrArg (fun m => m (s i)) hwd
  have hac : P ≪ Q := by rw [hP_eq]; exact withDensity_absolutelyContinuous Q ratio
  have hrn : P.rnDeriv Q =ᵐ[Q] ratio := by
    rw [hP_eq]; exact Measure.rnDeriv_withDensity Q hratio_meas
  let C : ι → ℝ := fun i => Real.exp (r * (r - 1) * (μ₁ i - μ₂ i) ^ 2 / (2 * (v : ℝ)))
  have hI : ∫⁻ x, (P.rnDeriv Q x) ^ r ∂Q =
      ENNReal.ofReal (Real.exp (r * (r - 1) * (∑ i : ι, (μ₁ i - μ₂ i) ^ 2) / (2 * (v : ℝ)))) := by
    have hpow_prod : ∀ x : ι → ℝ,
        (ratio x) ^ r = ∏ i : ι, (gaussianPDF (μ₁ i) v (x i) / gaussianPDF (μ₂ i) v (x i)) ^ r := by
      intro x
      exact ennreal_finset_prod_rpow Finset.univ _ (by linarith)
    calc
      ∫⁻ x, (P.rnDeriv Q x) ^ r ∂Q
        = ∫⁻ x, (ratio x) ^ r ∂Q := lintegral_congr_ae (hrn.mono fun x hx => by simp [hx])
      _ = ∫⁻ x, ∏ i : ι, (gaussianPDF (μ₁ i) v (x i) / gaussianPDF (μ₂ i) v (x i)) ^ r ∂Q :=
            lintegral_congr hpow_prod
      _ = ∏ i : ι, ∫⁻ y, (gaussianPDF (μ₁ i) v y / gaussianPDF (μ₂ i) v y) ^ r ∂(gaussianReal (μ₂ i) v) :=
            lintegral_pi_prod (fun i => gaussianReal (μ₂ i) v) _ (fun i =>
              ((measurable_gaussianPDF (μ₁ i) v).div (measurable_gaussianPDF (μ₂ i) v)).pow_const r)
      _ = ∏ i : ι, ENNReal.ofReal (C i) :=
            Finset.prod_congr rfl fun i _ => lintegral_gaussianPDF_ratio_rpow r (μ₁ i) (μ₂ i) hv
      _ = ENNReal.ofReal (∏ i : ι, C i) := (ENNReal.ofReal_prod_of_nonneg fun i _ => Real.exp_nonneg _).symm
      _ = ENNReal.ofReal (Real.exp (r * (r - 1) * (∑ i : ι, (μ₁ i - μ₂ i) ^ 2) / (2 * (v : ℝ)))) := by
            congr 1
            dsimp only [C]
            rw [← Real.exp_sum, Finset.mul_sum, Finset.sum_div]
  rw [renyiDiv_of_ac hr hac (by rw [hI]; exact ENNReal.ofReal_ne_top), hI,
      ENNReal.toReal_ofReal (Real.exp_nonneg _), Real.log_exp]
  congr 1
  field_simp [hr1_pos.ne', h2v_ne]

/-- **`ρ`-zCDP of the multidimensional Gaussian mechanism `gaussianVecMech`**:
if `∑ i, (q x i - q y i)² ≤ Δ²` for all adjacent `(x, y)` and `Δ² / (2 ρ) ≤ v` (`v ≠ 0`), then
`gaussianVecMech q v` is `ρ`-zCDP. -/
theorem gaussianVecMech_zcdp {α ι : Type*} [Fintype ι] {Adj : α → α → Prop}
    {q : α → ι → ℝ} {Δ ρ : ℝ} (_hΔ : 0 ≤ Δ) (hρ : 0 < ρ)
    (hsens : ∀ x y, Adj x y → ∑ i : ι, (q x i - q y i) ^ 2 ≤ Δ ^ 2)
    {v : ℝ≥0} (hv : v ≠ 0) (hvar : Δ ^ 2 / (2 * ρ) ≤ (v : ℝ)) :
    ZCDP (gaussianVecMech q v) Adj ρ := by
  intro x y hxy r hr
  unfold gaussianVecMech gaussianMech
  rw [renyiDiv_pi_gaussianReal hr (q x) (q y) hv]
  refine ENNReal.ofReal_le_ofReal ?_
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have h2ρv : Δ ^ 2 ≤ 2 * ρ * (v : ℝ) := by
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ρ)).mp hvar
    linarith
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (v : ℝ))]
  have hr_pos : 0 < r := by linarith
  have hsq := hsens x y hxy
  nlinarith

/-- **`(ε, δ)`-ApproxDP of the multidimensional Gaussian mechanism `gaussianVecMech`**
(via `gaussianVecMech_zcdp` + `zcdp_to_approxDP_calibrated`):
for `ε ∈ (0, 1]`, `δ ∈ (0, 1/2)`, and `v ≥ 8 Δ² log(1/δ) / ε²`, `gaussianVecMech q v` is
`ProbApproxDP` at `(ε, δ)`. -/
theorem gaussianVecMech_probApproxDP {α ι : Type*} [Fintype ι] {Adj : α → α → Prop}
    {q : α → ι → ℝ} {Δ ε δ : ℝ} (hΔ : 0 ≤ Δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hsens : ∀ x y, Adj x y → ∑ i : ι, (q x i - q y i) ^ 2 ≤ Δ ^ 2)
    {v : ℝ≥0} (hv : v ≠ 0) (hvar : 8 * Δ ^ 2 * Real.log (1 / δ) / ε ^ 2 ≤ (v : ℝ)) :
    ProbApproxDP (gaussianVecMech q v) Adj ε δ := by
  refine ⟨fun x => inferInstance, hε0.le, hδ0.le, ?_⟩
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr (by linarith))
  have hρ_pos : 0 < ε ^ 2 / (16 * Real.log (1 / δ)) := by positivity
  refine zcdp_to_approxDP_calibrated hε0 hε1 hδ0 hδ1 ?_
  refine gaussianVecMech_zcdp hΔ hρ_pos hsens hv ?_
  have heq : Δ ^ 2 / (2 * (ε ^ 2 / (16 * Real.log (1 / δ)))) =
      8 * Δ ^ 2 * Real.log (1 / δ) / ε ^ 2 := by
    field_simp [hε0.ne', hlog_pos.ne']
    ring
  rw [heq]
  exact hvar

/-- Sub-Gaussian MGF of centered coordinate `ω ↦ ω i - q x i` under `gaussianVecMech q v x`. -/
lemma hasSubgaussianMGF_gaussianVecMech_coord {α ι : Type*} [Fintype ι]
    (q : α → ι → ℝ) (v : ℝ≥0) (x : α) (i : ι) :
    HasSubgaussianMGF (fun ω : ι → ℝ => ω i - q x i) v (gaussianVecMech q v x) := by
  have hmp_eval : MeasurePreserving (fun ω : ι → ℝ => ω i) (gaussianVecMech q v x)
      (gaussianReal (q x i) v) :=
    MeasureTheory.measurePreserving_eval (fun j => gaussianMech (fun a => q a j) v x) i
  have hmp_shift : MeasurePreserving (fun ω : ι → ℝ => ω i - q x i) (gaussianVecMech q v x)
      (gaussianReal 0 v) := by
    have hsub : (fun ω : ι → ℝ => ω i - q x i) = (fun y : ℝ => y + (-q x i)) ∘ (fun ω => ω i) := by
      funext ω; simp [sub_eq_add_neg]
    have hm_add : Measurable (fun y : ℝ => y + (-q x i)) := measurable_id.add_const (-q x i)
    rw [hsub]
    refine ⟨hm_add.comp (measurable_pi_apply i), ?_⟩
    rw [← Measure.map_map hm_add (measurable_pi_apply i),
        hmp_eval.map_eq, gaussianReal_map_add_const, add_neg_cancel]
  constructor
  · intro t
    exact hmp_shift.integrable_comp_of_integrable (integrable_exp_mul_gaussianReal (μ := 0) (v := v) t)
  · intro t
    unfold mgf
    have hmeas : AEStronglyMeasurable (fun y : ℝ => Real.exp (t * y))
        (Measure.map (fun ω : ι → ℝ => ω i - q x i) (gaussianVecMech q v x)) := by
      rw [hmp_shift.map_eq]
      exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
    have hint : ∫ ω, Real.exp (t * (ω i - q x i)) ∂(gaussianVecMech q v x) =
        ∫ y, Real.exp (t * y) ∂(gaussianReal 0 v) := by
      rw [← hmp_shift.map_eq, integral_map hmp_shift.measurable.aemeasurable hmeas]
    have hmgf0 : ∫ y, Real.exp (t * y) ∂(gaussianReal 0 v) = Real.exp ((v : ℝ) * t ^ 2 / 2) := by
      have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := v)) t
      simpa [mgf] using h
    rw [hint, hmgf0]

/-- **Two-sided sub-Gaussian tail bound for any subset sum of coordinates of `gaussianVecMech`**:
for any `S : Finset ι` and `a ≥ 0`,
`Pr[|∑ i ∈ S, (ω i - q x i)| ≥ a] ≤ 2 * exp (-a² / (2 * |S| * v))`. -/
theorem gaussianVecMech_subset_sum_tail {α ι : Type*} [Fintype ι]
    (q : α → ι → ℝ) (v : ℝ≥0) (x : α) (S : Finset ι) {a : ℝ} (ha : 0 ≤ a) :
    gaussianVecMech q v x {ω : ι → ℝ | a ≤ |∑ i ∈ S, (ω i - q x i)|} ≤
      ENNReal.ofReal (2 * Real.exp (-a ^ 2 / (2 * ((S.card : ℝ) * (v : ℝ))))) := by
  have hind : iIndepFun (fun i (ω : ι → ℝ) => ω i - q x i) (gaussianVecMech q v x) :=
    iIndepFun_pi (μ := fun j => gaussianMech (fun a => q a j) v x)
      (X := fun j y => y - q x j) (fun j => (measurable_id.sub_const _).aemeasurable)
  have hsg : HasSubgaussianMGF (fun ω : ι → ℝ => ∑ i ∈ S, (ω i - q x i)) (∑ _i ∈ S, v)
      (gaussianVecMech q v x) :=
    HasSubgaussianMGF.sum_of_iIndepFun hind (fun i _ => hasSubgaussianMGF_gaussianVecMech_coord q v x i)
  have hsg_neg := hsg.neg
  have hsum_v : ((∑ _i ∈ S, v : ℝ≥0) : ℝ) = (S.card : ℝ) * (v : ℝ) := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have hpos_tail := hsg.measure_ge_le ha
  have hneg_tail := hsg_neg.measure_ge_le ha
  rw [hsum_v] at hpos_tail hneg_tail
  have hsub : {ω : ι → ℝ | a ≤ |∑ i ∈ S, (ω i - q x i)|} ⊆
      {ω : ι → ℝ | a ≤ ∑ i ∈ S, (ω i - q x i)} ∪ {ω : ι → ℝ | a ≤ -(∑ i ∈ S, (ω i - q x i))} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rcases le_abs.mp hω with h1 | h2
    · exact Or.inl h1
    · exact Or.inr h2
  have hmeas_le : gaussianVecMech q v x {ω : ι → ℝ | a ≤ |∑ i ∈ S, (ω i - q x i)|} ≤
      ENNReal.ofReal ((gaussianVecMech q v x).real {ω : ι → ℝ | a ≤ ∑ i ∈ S, (ω i - q x i)}) +
        ENNReal.ofReal ((gaussianVecMech q v x).real {ω : ι → ℝ | a ≤ -(∑ i ∈ S, (ω i - q x i))}) := by
    simp only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact (measure_mono hsub).trans (measure_union_le _ _)
  refine hmeas_le.trans ?_
  have hnn1 : 0 ≤ (gaussianVecMech q v x).real {ω : ι → ℝ | a ≤ ∑ i ∈ S, (ω i - q x i)} :=
    ENNReal.toReal_nonneg
  have hnn2 : 0 ≤ (gaussianVecMech q v x).real {ω : ι → ℝ | a ≤ -(∑ i ∈ S, (ω i - q x i))} :=
    ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_add hnn1 hnn2]
  refine ENNReal.ofReal_le_ofReal ?_
  have hneg_eq : {ω : ι → ℝ | a ≤ -(∑ i ∈ S, (ω i - q x i))} =
      {ω : ι → ℝ | a ≤ (-fun ω : ι → ℝ => ∑ i ∈ S, (ω i - q x i)) ω} := rfl
  rw [hneg_eq]
  linarith

/-! #### 2.3 Dyadic Binary Tree Mechanism -/

/-- Node index of a complete dyadic tree of depth `L` (`L + 1` levels): level `lvl : Fin (L + 1)`
partitions `[0, 2^L)` into `2^lvl` disjoint dyadic intervals of length `2^(L - lvl)`. -/
abbrev DyadicNode (L : ℕ) := Σ lvl : Fin (L + 1), Fin (2 ^ lvl.val)

/-- Left endpoint (inclusive) of dyadic node `(lvl, j)` in `[0, 2^L)`. -/
def dyadicLeft (L : ℕ) (node : DyadicNode L) : ℕ :=
  node.2.val * 2 ^ (L - node.1.val)

/-- Right endpoint (exclusive) of dyadic node `(lvl, j)` in `[0, 2^L)`. -/
def dyadicRight (L : ℕ) (node : DyadicNode L) : ℕ :=
  (node.2.val + 1) * 2 ^ (L - node.1.val)

/-- Dyadic interval sum `S_I(Δ) = ∑_{i ∈ [dyadicLeft, dyadicRight), i < N} Δ i`. -/
def dyadicNodeSum {N : ℕ} (L : ℕ) (Δ : Fin N → ℝ) (node : DyadicNode L) : ℝ :=
  ∑ i : Fin N, if dyadicLeft L node ≤ i.val ∧ i.val < dyadicRight L node then Δ i else 0

/-- At a fixed level `lvl`, distinct nodes have disjoint dyadic intervals: every index `i` falls in
at most one node `j = i / 2^(L - lvl)`. -/
lemma dyadicNode_unique_at_level {L : ℕ} (lvl : Fin (L + 1)) (i : ℕ) (j₁ j₂ : Fin (2 ^ lvl.val))
    (h1 : dyadicLeft L ⟨lvl, j₁⟩ ≤ i ∧ i < dyadicRight L ⟨lvl, j₁⟩)
    (h2 : dyadicLeft L ⟨lvl, j₂⟩ ≤ i ∧ i < dyadicRight L ⟨lvl, j₂⟩) :
    j₁ = j₂ := by
  have hpos : 0 < 2 ^ (L - lvl.val) := Nat.pos_of_ne_zero (by positivity)
  have hdiv : ∀ j : Fin (2 ^ lvl.val),
      dyadicLeft L ⟨lvl, j⟩ ≤ i → i < dyadicRight L ⟨lvl, j⟩ → i / 2 ^ (L - lvl.val) = j.val := by
    intro j hle hlt
    have hge' : j.val ≤ i / 2 ^ (L - lvl.val) := (Nat.le_div_iff_mul_le hpos).mpr hle
    have hlt' : i / 2 ^ (L - lvl.val) < j.val + 1 := (Nat.div_lt_iff_lt_mul hpos).mpr hlt
    omega
  exact Fin.ext ((hdiv j₁ h1.1 h1.2).symm.trans (hdiv j₂ h2.1 h2.2))

/-- Recursive dyadic decomposition of `[0, t)` into at most `L + 1` disjoint dyadic nodes
(for `t ≤ 2^L`). We build the finset of nodes from coarsest level `0` down to leaf level `L`. -/
def dyadicPrefixNodesAux (L : ℕ) : (k : ℕ) → k ≤ L → (t : ℕ) → Finset (DyadicNode L)
  | 0, _, t =>
    if 2 ^ L ≤ t then {⟨⟨0, Nat.zero_lt_succ L⟩, ⟨0, by simp⟩⟩} else ∅
  | k + 1, hk, t =>
    let prev := dyadicPrefixNodesAux L k (Nat.le_of_succ_le hk) t
    let step := 2 ^ (L - (k + 1))
    let q := t / step
    if h : q % 2 = 1 ∧ q - 1 < 2 ^ (k + 1) ∧ t < 2 ^ L then
      insert ⟨⟨k + 1, Nat.lt_succ_of_le hk⟩, ⟨q - 1, h.2.1⟩⟩ prev
    else prev

/-- The dyadic prefix cover of `[0, t)` for `t ≤ 2^L`. -/
def dyadicPrefixNodes (L : ℕ) (t : ℕ) : Finset (DyadicNode L) :=
  dyadicPrefixNodesAux L L le_rfl t

lemma dyadicPrefixNodesAux_card_le (L : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ L) (t : ℕ), (dyadicPrefixNodesAux L k hk t).card ≤ k + 1
  | 0, _, t => by
    unfold dyadicPrefixNodesAux
    split_ifs <;> simp
  | k + 1, hk, t => by
    unfold dyadicPrefixNodesAux
    dsimp only
    split_ifs
    · exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (dyadicPrefixNodesAux_card_le L k _ t) 1)
    · exact (dyadicPrefixNodesAux_card_le L k _ t).trans (Nat.le_succ _)

/-- Every prefix `[0, t)` uses at most `L + 1` dyadic tree nodes. -/
lemma dyadicPrefixNodes_card_le (L : ℕ) (t : ℕ) :
    (dyadicPrefixNodes L t).card ≤ L + 1 :=
  dyadicPrefixNodesAux_card_le L L le_rfl t

/-- Exact coverage count: for every `t ≤ 2^L`, `dyadicPrefixNodesAux L k hk t` covers every
`i < (t / 2^(L - k)) * 2^(L - k)` exactly once and covers no `i ≥ (t / 2^(L - k)) * 2^(L - k)`. -/
lemma dyadicPrefixNodesAux_indicator_sum (L : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ L) (t : ℕ), t ≤ 2 ^ L → ∀ (i : ℕ),
      (∑ node ∈ dyadicPrefixNodesAux L k hk t,
        if dyadicLeft L node ≤ i ∧ i < dyadicRight L node then (1 : ℝ) else 0) =
      if i < (t / 2 ^ (L - k)) * 2 ^ (L - k) then 1 else 0
  | 0, _, t, ht, i => by
    unfold dyadicPrefixNodesAux
    have hpow : L - 0 = L := Nat.sub_zero L
    rw [hpow]
    by_cases htl : 2 ^ L ≤ t
    · have hteq : t = 2 ^ L := le_antisymm ht htl
      subst hteq
      have hpos : 0 < 2 ^ L := Nat.pos_of_ne_zero (by positivity)
      simp [dyadicLeft, dyadicRight, Nat.div_self hpos]
    · have hdiv : t / 2 ^ L = 0 := Nat.div_eq_of_lt (Nat.lt_of_not_ge htl)
      simp [htl, hdiv]
  | k + 1, hk, t, ht, i => by
    have hk' : k ≤ L := Nat.le_of_succ_le hk
    have ih := dyadicPrefixNodesAux_indicator_sum L k hk' t ht i
    set step := 2 ^ (L - (k + 1))
    set big := 2 ^ (L - k)
    have hbig : big = 2 * step := by
      dsimp only [big, step]
      have hsub : L - k = (L - (k + 1)) + 1 := by omega
      rw [hsub, pow_succ, mul_comm]
    have hstep_pos : 0 < step := Nat.pos_of_ne_zero (by positivity)
    have hq_div : t / big = (t / step) / 2 := by
      rw [hbig, mul_comm, Nat.div_div_eq_div_mul]
    have hlev : ∀ (m : ℕ) (hm : m ≤ L) (node : DyadicNode L),
        node ∈ dyadicPrefixNodesAux L m hm t → node.1.val ≤ m := by
      intro m
      induction m with
      | zero =>
        intro hm node hmem
        unfold dyadicPrefixNodesAux at hmem
        split_ifs at hmem
        · simp only [Finset.mem_singleton] at hmem; rw [hmem]
        · simp at hmem
      | succ m ih_m =>
        intro hm node hmem
        unfold dyadicPrefixNodesAux at hmem
        dsimp only at hmem
        split_ifs at hmem
        · rcases Finset.mem_insert.mp hmem with rfl | hrest
          · exact le_rfl
          · exact (ih_m (Nat.le_of_succ_le hm) node hrest).trans (Nat.le_succ m)
        · exact (ih_m (Nat.le_of_succ_le hm) node hmem).trans (Nat.le_succ m)
    by_cases hcond : (t / step) % 2 = 1 ∧ t / step - 1 < 2 ^ (k + 1) ∧ t < 2 ^ L
    · have hset : dyadicPrefixNodesAux L (k + 1) hk t =
          insert ⟨⟨k + 1, Nat.lt_succ_of_le hk⟩, ⟨t / step - 1, hcond.2.1⟩⟩
            (dyadicPrefixNodesAux L k hk' t) := by
        conv_lhs => unfold dyadicPrefixNodesAux
        dsimp only
        split_ifs with h
        · rfl
        · exact absurd hcond h
      have hnotmem :
          (⟨⟨k + 1, Nat.lt_succ_of_le hk⟩, ⟨t / step - 1, hcond.2.1⟩⟩ : DyadicNode L) ∉
            dyadicPrefixNodesAux L k hk' t := by
        intro hmem
        have := hlev k hk' _ hmem
        dsimp only at this
        omega
      rw [hset, Finset.sum_insert hnotmem, ih]
      have hq_eq : t / step = 2 * (t / big) + 1 := by
        have hdm := Nat.div_add_mod (t / step) 2
        rw [← hq_div] at hdm
        have hmod1 : (t / step) % 2 = 1 := hcond.1
        omega
      have hleft : dyadicLeft L ⟨⟨k + 1, Nat.lt_succ_of_le hk⟩, ⟨t / step - 1, hcond.2.1⟩⟩ =
          (t / big) * big := by
        dsimp only [dyadicLeft]
        have : t / step - 1 = 2 * (t / big) := by omega
        rw [this, hbig]; ring
      have hright : dyadicRight L ⟨⟨k + 1, Nat.lt_succ_of_le hk⟩, ⟨t / step - 1, hcond.2.1⟩⟩ =
          (t / step) * step := by
        dsimp only [dyadicRight]
        have : t / step - 1 + 1 = t / step := by omega
        rw [this]
      rw [hleft, hright]
      change (if (t / big) * big ≤ i ∧ i < (t / step) * step then (1 : ℝ) else 0) +
          (if i < (t / big) * big then 1 else 0) =
        if i < (t / step) * step then 1 else 0
      by_cases hi1 : i < (t / big) * big
      · have hi2 : i < (t / step) * step := by
          have : (t / big) * big ≤ (t / step) * step := by rw [hq_eq, hbig]; nlinarith
          omega
        have hnot : ¬ ((t / big) * big ≤ i) := by omega
        simp [hi1, hi2, hnot]
      · by_cases hi2 : i < (t / step) * step
        · have hge : (t / big) * big ≤ i := Nat.le_of_not_lt hi1
          simp [hi1, hi2, hge]
        · simp [hi1, hi2]
    · have hset : dyadicPrefixNodesAux L (k + 1) hk t = dyadicPrefixNodesAux L k hk' t := by
        conv_lhs => unfold dyadicPrefixNodesAux
        dsimp only
        split_ifs with h
        · exact absurd h hcond
        · rfl
      rw [hset, ih]
      have heq_bound : (t / big) * big = (t / step) * step := by
        by_cases hlt : t < 2 ^ L
        · have hq_lt : t / step < 2 ^ (k + 1) := by
            rw [Nat.div_lt_iff_lt_mul hstep_pos]
            have hpow_mul : 2 ^ (k + 1) * step = 2 ^ L := by
              dsimp only [step]; rw [← pow_add]; congr 1; omega
            rw [hpow_mul]; exact hlt
          have hmod0 : (t / step) % 2 = 0 := by
            by_contra hne
            have h1 : (t / step) % 2 = 1 := by omega
            exact hcond ⟨h1, (Nat.sub_le (t / step) 1).trans_lt hq_lt, hlt⟩
          have hq_even : t / step = 2 * (t / big) := by
            calc
              t / step = 2 * ((t / step) / 2) + (t / step) % 2 := (Nat.div_add_mod (t / step) 2).symm
              _ = 2 * (t / big) := by rw [hmod0, add_zero, hq_div]
          rw [hq_even, hbig]; ring
        · have hteq : t = 2 ^ L := le_antisymm ht (Nat.le_of_not_lt hlt)
          subst hteq
          have hpow1 : 2 ^ L = 2 ^ k * big := by
            dsimp only [big]; rw [← pow_add]; congr 1; omega
          have hpow2 : 2 ^ L = 2 ^ (k + 1) * step := by
            dsimp only [step]; rw [← pow_add]; congr 1; omega
          have hbig_pos : 0 < big := Nat.pos_of_ne_zero (by positivity)
          rw [hpow1, Nat.mul_div_cancel _ hbig_pos, ← hpow1]
          conv_rhs => rw [hpow2, Nat.mul_div_cancel _ hstep_pos, ← hpow2]
      change (if i < (t / big) * big then (1 : ℝ) else 0) = if i < (t / step) * step then 1 else 0
      rw [heq_bound]

/-- **Exact prefix-sum reconstruction identity** for the dyadic binary tree:
for every `t ≤ N ≤ 2^L`, `∑ node ∈ dyadicPrefixNodes L t, dyadicNodeSum L Δ node = ∑_{i < t} Δ i`. -/
theorem sum_dyadicPrefixNodes_eq_prefixSum {N L : ℕ} (hNL : N ≤ 2 ^ L) (Δ : Fin N → ℝ)
    {t : ℕ} (ht : t ≤ N) :
    ∑ node ∈ dyadicPrefixNodes L t, dyadicNodeSum L Δ node =
      ∑ i : Fin N, if i.val < t then Δ i else 0 := by
  unfold dyadicPrefixNodes dyadicNodeSum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hterm : ∀ node : DyadicNode L,
      (if dyadicLeft L node ≤ i.val ∧ i.val < dyadicRight L node then Δ i else 0) =
        (if dyadicLeft L node ≤ i.val ∧ i.val < dyadicRight L node then (1 : ℝ) else 0) * Δ i := by
    intro node; split_ifs <;> ring
  simp_rw [hterm, ← Finset.sum_mul]
  rw [dyadicPrefixNodesAux_indicator_sum L L le_rfl t (ht.trans hNL) i.val]
  simp

/-- **Lemma 1(2) Tree `ℓ₂`-sensitivity bound**:
if `Δ₁ - Δ₂` has support size at most `s` and every dyadic interval sum differs by at most `B`,
then `∑ node : DyadicNode L, (dyadicNodeSum L Δ₁ node - dyadicNodeSum L Δ₂ node)² ≤ B² * s * (L + 1)`. -/
theorem dyadicTree_l2_sq_le {N L : ℕ} (Δ₁ Δ₂ : Fin N → ℝ) {s : ℕ} {B : ℝ} (_hB : 0 ≤ B)
    (hsupp : (Finset.univ.filter fun i : Fin N => Δ₁ i ≠ Δ₂ i).card ≤ s)
    (hinterval : ∀ node : DyadicNode L, |dyadicNodeSum L Δ₁ node - dyadicNodeSum L Δ₂ node| ≤ B) :
    ∑ node : DyadicNode L, (dyadicNodeSum L Δ₁ node - dyadicNodeSum L Δ₂ node) ^ 2 ≤
      B ^ 2 * (s : ℝ) * ((L + 1 : ℕ) : ℝ) := by
  rw [Fintype.sum_sigma]
  calc
    ∑ lvl : Fin (L + 1), ∑ j : Fin (2 ^ lvl.val),
        (dyadicNodeSum L Δ₁ ⟨lvl, j⟩ - dyadicNodeSum L Δ₂ ⟨lvl, j⟩) ^ 2
      ≤ ∑ _lvl : Fin (L + 1), B ^ 2 * (s : ℝ) := by
        refine Finset.sum_le_sum fun lvl _ => ?_
        let suppSet : Finset (Fin N) := Finset.univ.filter fun i : Fin N => Δ₁ i ≠ Δ₂ i
        let hit : Finset (Fin (2 ^ lvl.val)) :=
          Finset.univ.filter fun j =>
            ∃ i ∈ suppSet, dyadicLeft L ⟨lvl, j⟩ ≤ i.val ∧ i.val < dyadicRight L ⟨lvl, j⟩
        have hzero : ∀ j : Fin (2 ^ lvl.val), j ∉ hit →
            dyadicNodeSum L Δ₁ ⟨lvl, j⟩ - dyadicNodeSum L Δ₂ ⟨lvl, j⟩ = 0 := by
          intro j hj
          simp only [hit, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and] at hj
          unfold dyadicNodeSum
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_eq_zero fun i _ => ?_
          split_ifs with hi
          · by_contra hne
            have hi_mem : i ∈ suppSet := by
              simp only [suppSet, Finset.mem_filter, Finset.mem_univ, true_and]
              exact sub_ne_zero.mp hne
            exact hj i hi_mem hi.1 hi.2
          · ring
        have hhit_card : hit.card ≤ suppSet.card := by
          by_cases hne_hit : hit.Nonempty
          · rcases hne_hit with ⟨j0, hj0⟩
            have hex : ∀ j ∈ hit, ∃ i ∈ suppSet,
                dyadicLeft L ⟨lvl, j⟩ ≤ i.val ∧ i.val < dyadicRight L ⟨lvl, j⟩ := by
              intro j hj; simpa [hit] using hj
            choose wit hwit_mem hwit_in using fun j (hj : j ∈ hit) => hex j hj
            let f : Fin (2 ^ lvl.val) → Fin N :=
              fun j => if hj : j ∈ hit then wit j hj else wit j0 hj0
            have hf_maps : Set.MapsTo f (hit : Set (Fin (2 ^ lvl.val))) (suppSet : Set (Fin N)) := by
              intro j hj
              simp only [f, show j ∈ hit from hj, ↓reduceDIte]
              exact hwit_mem j hj
            have hf_inj : Set.InjOn f (hit : Set (Fin (2 ^ lvl.val))) := by
              intro j₁ hj₁ j₂ hj₂ heq
              simp only [f, show j₁ ∈ hit from hj₁, show j₂ ∈ hit from hj₂, ↓reduceDIte] at heq
              have hi1 := hwit_in j₁ hj₁
              have hi2 := hwit_in j₂ hj₂
              rw [← heq] at hi2
              exact dyadicNode_unique_at_level lvl (wit j₁ hj₁).val j₁ j₂ hi1 hi2
            exact Finset.card_le_card_of_injOn f hf_maps hf_inj
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne_hit, Finset.card_empty]
            exact Nat.zero_le _
        calc
          ∑ j : Fin (2 ^ lvl.val), (dyadicNodeSum L Δ₁ ⟨lvl, j⟩ - dyadicNodeSum L Δ₂ ⟨lvl, j⟩) ^ 2
            = ∑ j ∈ hit, (dyadicNodeSum L Δ₁ ⟨lvl, j⟩ - dyadicNodeSum L Δ₂ ⟨lvl, j⟩) ^ 2 := by
              symm
              refine Finset.sum_subset (Finset.subset_univ hit) fun j _ hj => ?_
              rw [hzero j hj]; ring
          _ ≤ ∑ _j ∈ hit, B ^ 2 := by
              refine Finset.sum_le_sum fun j _ => ?_
              have hle := hinterval ⟨lvl, j⟩
              have hsq : |dyadicNodeSum L Δ₁ ⟨lvl, j⟩ - dyadicNodeSum L Δ₂ ⟨lvl, j⟩| ^ 2 ≤ B ^ 2 := by
                nlinarith [abs_nonneg (dyadicNodeSum L Δ₁ ⟨lvl, j⟩ - dyadicNodeSum L Δ₂ ⟨lvl, j⟩)]
              simpa [sq_abs] using hsq
          _ = (hit.card : ℝ) * B ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (s : ℝ) * B ^ 2 := by
              gcongr
              exact_mod_cast hhit_card.trans hsupp
          _ = B ^ 2 * (s : ℝ) := mul_comm _ _
    _ = B ^ 2 * (s : ℝ) * ((L + 1 : ℕ) : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_comm, mul_assoc]

/-- **Gaussian Binary Tree Mechanism**: adds i.i.d. `N(0, v)` noise to all nodes of the dyadic tree
of depth `L` over an increment stream `Δ : α → Fin N → ℝ`. -/
noncomputable def gaussianBinaryTreeRaw {α : Type*} {N : ℕ} (L : ℕ)
    (Δ : α → Fin N → ℝ) (v : ℝ≥0) (x : α) : Measure (DyadicNode L → ℝ) :=
  gaussianVecMech (fun a node => dyadicNodeSum L (Δ a) node) v x

instance instIsProbabilityMeasureGaussianBinaryTreeRaw {α : Type*} {N : ℕ} (L : ℕ)
    (Δ : α → Fin N → ℝ) (v : ℝ≥0) (x : α) :
    IsProbabilityMeasure (gaussianBinaryTreeRaw L Δ v x) :=
  Measure.pi.instIsProbabilityMeasure _

/-- Prefix-sum estimator map from noisy dyadic tree nodes to `Fin N → ℝ` (at index `t : Fin N`,
estimates `∑_{i < t.val + 1} Δ i`). -/
def dyadicTreeToPrefixes (N L : ℕ) (ω : DyadicNode L → ℝ) : Fin N → ℝ :=
  fun t => ∑ node ∈ dyadicPrefixNodes L (t.val + 1), ω node

lemma measurable_dyadicTreeToPrefixes (N L : ℕ) :
    Measurable (dyadicTreeToPrefixes N L) := by
  rw [measurable_pi_iff]
  intro t
  refine Finset.measurable_sum _ fun node _ => measurable_pi_apply node

/-- High-probability uniform prefix-sum error bound for `gaussianBinaryTreeRaw`:
with probability at least `1 - β`, every prefix sum `t : Fin N` has error at most
`√(2 * (L + 1) * v * log (2 * N / β))`. -/
theorem gaussianBinaryTreeRaw_accuracy {α : Type*} {N L : ℕ} (hN : 0 < N) (hNL : N ≤ 2 ^ L)
    (Δ : α → Fin N → ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : α) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    gaussianBinaryTreeRaw L Δ v x
      {ω : DyadicNode L → ℝ |
        ∃ t : Fin N,
          Real.sqrt (2 * ((L + 1 : ℕ) : ℝ) * (v : ℝ) * Real.log (2 * (N : ℝ) / β)) <
            |dyadicTreeToPrefixes N L ω t - ∑ i : Fin N, if i.val < t.val + 1 then Δ x i else 0|} ≤
      ENNReal.ofReal β := by
  set E : ℝ := Real.sqrt (2 * ((L + 1 : ℕ) : ℝ) * (v : ℝ) * Real.log (2 * (N : ℝ) / β))
  have hE_nn : 0 ≤ E := Real.sqrt_nonneg _
  have hlog_nn : 0 ≤ Real.log (2 * (N : ℝ) / β) := by
    apply Real.log_nonneg
    rw [one_le_div hβ0]
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hsub :
      {ω : DyadicNode L → ℝ |
        ∃ t : Fin N, E < |dyadicTreeToPrefixes N L ω t -
          ∑ i : Fin N, if i.val < t.val + 1 then Δ x i else 0|} ⊆
      ⋃ t : Fin N, {ω : DyadicNode L → ℝ |
        E ≤ |∑ node ∈ dyadicPrefixNodes L (t.val + 1),
          (ω node - dyadicNodeSum L (Δ x) node)|} := by
    intro ω hω
    rcases hω with ⟨t, ht⟩
    refine Set.mem_iUnion.mpr ⟨t, ?_⟩
    simp only [Set.mem_ofPred_eq]
    have heq : dyadicTreeToPrefixes N L ω t -
          (∑ i : Fin N, if i.val < t.val + 1 then Δ x i else 0) =
        ∑ node ∈ dyadicPrefixNodes L (t.val + 1), (ω node - dyadicNodeSum L (Δ x) node) := by
      rw [← sum_dyadicPrefixNodes_eq_prefixSum hNL (Δ x) (Nat.succ_le_of_lt t.isLt),
          dyadicTreeToPrefixes, Finset.sum_sub_distrib]
    rw [← heq]
    exact ht.le
  calc
    gaussianBinaryTreeRaw L Δ v x
        {ω | ∃ t : Fin N, E < |dyadicTreeToPrefixes N L ω t -
          ∑ i : Fin N, if i.val < t.val + 1 then Δ x i else 0|}
      ≤ gaussianBinaryTreeRaw L Δ v x
          (⋃ t : Fin N, {ω | E ≤ |∑ node ∈ dyadicPrefixNodes L (t.val + 1),
            (ω node - dyadicNodeSum L (Δ x) node)|}) := measure_mono hsub
    _ ≤ ∑ t : Fin N, gaussianBinaryTreeRaw L Δ v x
          {ω | E ≤ |∑ node ∈ dyadicPrefixNodes L (t.val + 1),
            (ω node - dyadicNodeSum L (Δ x) node)|} := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _t : Fin N, ENNReal.ofReal (β / (N : ℝ)) := by
        refine Finset.sum_le_sum fun t _ => ?_
        have htail := gaussianVecMech_subset_sum_tail
          (fun a node => dyadicNodeSum L (Δ a) node) v x (dyadicPrefixNodes L (t.val + 1)) hE_nn
        refine htail.trans (ENNReal.ofReal_le_ofReal ?_)
        by_cases hcard0 : (dyadicPrefixNodes L (t.val + 1)).card = 0
        · exfalso
          have hsum0 := dyadicPrefixNodesAux_indicator_sum L L le_rfl (t.val + 1)
            ((Nat.succ_le_of_lt t.isLt).trans hNL) 0
          have hempty : dyadicPrefixNodes L (t.val + 1) = ∅ := Finset.card_eq_zero.mp hcard0
          unfold dyadicPrefixNodes at hempty
          rw [hempty] at hsum0
          simp at hsum0
        · have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
          have hcard_pos : 0 < ((dyadicPrefixNodes L (t.val + 1)).card : ℝ) :=
            Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard0)
          have hcard_le : ((dyadicPrefixNodes L (t.val + 1)).card : ℝ) ≤ ((L + 1 : ℕ) : ℝ) :=
            Nat.cast_le.mpr (dyadicPrefixNodes_card_le L (t.val + 1))
          have hE_sq : E ^ 2 = 2 * ((L + 1 : ℕ) : ℝ) * (v : ℝ) * Real.log (2 * (N : ℝ) / β) :=
            Real.sq_sqrt (by positivity)
          have hdiv_ge : Real.log (2 * (N : ℝ) / β) ≤
              E ^ 2 / (2 * (((dyadicPrefixNodes L (t.val + 1)).card : ℝ) * (v : ℝ))) := by
            rw [le_div_iff₀ (by positivity), hE_sq]
            have h1 : ((dyadicPrefixNodes L (t.val + 1)).card : ℝ) *
                  (2 * (v : ℝ) * Real.log (2 * (N : ℝ) / β)) ≤
                ((L + 1 : ℕ) : ℝ) * (2 * (v : ℝ) * Real.log (2 * (N : ℝ) / β)) :=
              mul_le_mul_of_nonneg_right hcard_le (by positivity)
            linarith
          calc
            2 * Real.exp (-E ^ 2 / (2 * (((dyadicPrefixNodes L (t.val + 1)).card : ℝ) * (v : ℝ))))
              = 2 * Real.exp (-(E ^ 2 / (2 * (((dyadicPrefixNodes L (t.val + 1)).card : ℝ) * (v : ℝ))))) := by
                congr 2; ring
            _ ≤ 2 * Real.exp (-Real.log (2 * (N : ℝ) / β)) := by gcongr
            _ = 2 * (2 * (N : ℝ) / β)⁻¹ := by
                rw [Real.exp_neg, Real.exp_log (by positivity)]
            _ = β / (N : ℝ) := by
                have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
                field_simp [hNne, hβ0.ne']
    _ = ENNReal.ofReal β := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
        congr 1
        have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
        field_simp [hNne]

/-! #### 2.4 Discrete Laplace AboveThreshold (`aboveThresholdPMF`) on `DPTheory.discLapPMF` -/

/-- Deterministic halting rule for AboveThreshold returning `Fin (T + 1)`:
values `< T` represent halting at that step `t : Fin T`, and `Fin.last T` (`val = T`)
represents `∞` (no halt). -/
def aboveThresholdRule {T : ℕ} (q : Fin T → ℤ) (τ : ℤ) (ρ : ℤ) (ν : Fin T → ℤ) : Fin (T + 1) :=
  match (List.finRange T).find? (fun t => decide (τ + ρ ≤ q t + ν t)) with
  | some t => t.castSucc
  | none => Fin.last T

lemma aboveThresholdRule_eq_castSucc_iff {T : ℕ} (q : Fin T → ℤ) (τ : ℤ) (ρ : ℤ)
    (ν : Fin T → ℤ) (tStar : Fin T) :
    aboveThresholdRule q τ ρ ν = tStar.castSucc ↔
      (τ + ρ ≤ q tStar + ν tStar) ∧ ∀ s : Fin T, s < tStar → q s + ν s < τ + ρ := by
  unfold aboveThresholdRule
  have hcast : ∀ a : Fin T, a.castSucc = tStar.castSucc ↔ a = tStar := fun a =>
    Fin.castSucc_inj
  have hlast : Fin.last T ≠ tStar.castSucc := (Fin.castSucc_lt_last tStar).ne'
  cases hf : (List.finRange T).find? (fun t => decide (τ + ρ ≤ q t + ν t)) with
  | none =>
    simp only [hlast, false_iff]
    rw [List.find?_eq_none] at hf
    rintro ⟨hge, _⟩
    have := hf tStar (List.mem_finRange tStar)
    simp only [decide_eq_true_eq, not_le] at this
    omega
  | some a =>
    simp only [hcast]
    rw [List.find?_eq_some_iff_append] at hf
    rcases hf with ⟨hdec, xs, ys, hsplit, hprev⟩
    have ha_ge : τ + ρ ≤ q a + ν a := of_decide_eq_true hdec
    have ha_prev : ∀ s : Fin T, s < a → q s + ν s < τ + ρ := by
      intro s hs
      have hget : ∀ (j : ℕ) (hj : j < (List.finRange T).length),
          (List.finRange T)[j] = ⟨j, by simp at hj; exact hj⟩ := fun j hj => List.getElem_finRange hj
      have ha_idx : xs.length = a.val := by
        have hlt : xs.length < (List.finRange T).length := by rw [hsplit]; simp
        have h1 : (List.finRange T)[xs.length] = a := by simp [hsplit]
        rw [hget _ hlt] at h1
        exact congrArg Fin.val h1
      have hs_lt : s.val < xs.length := by omega
      have h1 : xs[s.val] = s := by
        have hlt : s.val < (List.finRange T).length := by simp
        have hget1 : (List.finRange T)[s.val] = s := hget s.val hlt
        calc
          xs[s.val] = (xs ++ a :: ys)[s.val]'(by simp; omega) := (List.getElem_append_left hs_lt).symm
          _ = (List.finRange T)[s.val] := by simp [hsplit]
          _ = s := hget1
      have hmem : s ∈ xs := by rw [← h1]; exact List.getElem_mem hs_lt
      have hfalse := hprev s hmem
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_le] at hfalse
      exact hfalse
    constructor
    · rintro rfl; exact ⟨ha_ge, ha_prev⟩
    · rintro ⟨ht_ge, ht_prev⟩
      rcases lt_trichotomy a tStar with hlt | heq | hgt
      · exfalso; linarith [ht_prev a hlt]
      · exact heq
      · exfalso; linarith [ha_prev tStar hgt]

lemma aboveThresholdRule_eq_last_iff {T : ℕ} (q : Fin T → ℤ) (τ : ℤ) (ρ : ℤ) (ν : Fin T → ℤ) :
    aboveThresholdRule q τ ρ ν = Fin.last T ↔ ∀ s : Fin T, q s + ν s < τ + ρ := by
  unfold aboveThresholdRule
  cases hf : (List.finRange T).find? (fun t => decide (τ + ρ ≤ q t + ν t)) with
  | none =>
    simp only [true_iff]
    rw [List.find?_eq_none] at hf
    intro s
    have := hf s (List.mem_finRange s)
    simp only [decide_eq_true_eq, not_le] at this
    exact this
  | some a =>
    have hne : a.castSucc ≠ Fin.last T := (Fin.castSucc_lt_last a).ne
    simp only [hne, false_iff, not_forall, not_lt]
    exact ⟨a, of_decide_eq_true (List.find?_eq_some_iff_append.mp hf).1⟩

/-- Independent product `PMF` of `T` Discrete Laplace random variables on `Fin T → ℤ`. -/
noncomputable def discLapVecPMF (T : ℕ) (α : ℝ) (hα : 0 < α) : PMF (Fin T → ℤ) :=
  match T with
  | 0 => PMF.pure Fin.elim0
  | T' + 1 =>
    (discLapPMF α hα).bind fun z =>
      (discLapVecPMF T' α hα).map (Fin.cons z)

lemma discLapVecPMF_apply : ∀ (T : ℕ) (α : ℝ) (hα : 0 < α) (ν : Fin T → ℤ),
    discLapVecPMF T α hα ν = ∏ t : Fin T, discLapPMF α hα (ν t)
  | 0, _, _, ν => by
    unfold discLapVecPMF
    rw [Subsingleton.elim ν Fin.elim0, PMF.pure_apply_self]
    exact (Finset.prod_empty (f := fun t : Fin 0 => discLapPMF _ _ (Fin.elim0 t))).symm
  | T' + 1, α, hα, ν => by
    unfold discLapVecPMF
    rw [PMF.bind_apply, tsum_eq_single (ν 0)]
    · rw [PMF.map_apply, tsum_eq_single (Fin.tail ν)]
      · have hcons : ν = Fin.cons (ν 0) (Fin.tail ν) := (Fin.cons_self_tail ν).symm
        split_ifs
        rw [discLapVecPMF_apply T' α hα (Fin.tail ν), Fin.prod_univ_succ]
        rfl
      · intro w hw
        have hne : ν ≠ Fin.cons (ν 0) w := fun heq => hw (by
          have := congrArg Fin.tail heq
          simpa using this.symm)
        simp [hne]
    · intro z hz
      rw [PMF.map_apply]
      refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun a => ?_)
      have hne : ν ≠ Fin.cons z a := fun heq => hz (by
        have := congrFun heq 0
        simpa using this.symm)
      simp [hne]

/-- **Discrete Laplace AboveThreshold Mechanism** (`PMF (Fin (T + 1))`):
samples `ρ ~ discLapPMF (ε / 2)` and independent `ν_t ~ discLapPMF (ε / 4)` and outputs
`aboveThresholdRule (q x) τ ρ ν`. -/
noncomputable def aboveThresholdPMF {α : Type*} {T : ℕ} (q : α → Fin T → ℤ) (τ : ℤ)
    (ε : ℝ) (hε : 0 < ε) (x : α) : PMF (Fin (T + 1)) :=
  (discLapPMF (ε / 2) (by positivity)).bind fun ρ =>
    (discLapVecPMF T (ε / 4) (by positivity)).map (aboveThresholdRule (q x) τ ρ)

/-- Shift-ratio lemma for `discLapPMF`: `discLapPMF α hα k ≤ exp (α * |d|) * discLapPMF α hα (k + d)`. -/
lemma discLapPMF_shift_le {α : ℝ} (hα : 0 < α) (k d : ℤ) :
    discLapPMF α hα k ≤ ENNReal.ofReal (Real.exp (α * (|d| : ℝ))) * discLapPMF α hα (k + d) := by
  rw [discLapPMF_apply, discLapPMF_apply, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold discLapWeight
  have hlt : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)
  have hcoeff_nn : 0 ≤ (1 - Real.exp (-α)) / (1 + Real.exp (-α)) :=
    div_nonneg (by linarith) (by positivity)
  have hrearr :
      Real.exp (α * (|d| : ℝ)) *
          ((1 - Real.exp (-α)) / (1 + Real.exp (-α)) * Real.exp (-α * (|(k + d : ℤ)| : ℝ))) =
        (1 - Real.exp (-α)) / (1 + Real.exp (-α)) *
          Real.exp (α * (|d| : ℝ) + -α * (|(k + d : ℤ)| : ℝ)) := by
    rw [Real.exp_add]; ring
  rw [hrearr]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hcoeff_nn
  have htri : |k + d| - |k| ≤ |d| := by
    have h := abs_add_le k d
    linarith
  have htri_r : (|(k + d : ℤ)| : ℝ) - (|k| : ℝ) ≤ (|d| : ℝ) := by exact_mod_cast htri
  nlinarith

/-- **Lemma 1(3): Exact `ε`-PureDP of Discrete Laplace `aboveThresholdPMF`** for sensitivity-1
integer query sequences. -/
theorem aboveThresholdPMF_pureDP {α : Type*} {T : ℕ} {Adj : α → α → Prop}
    {q : α → Fin T → ℤ} (τ : ℤ) {ε : ℝ} (hε : 0 < ε)
    (hsens : ∀ x y, Adj x y → ∀ t : Fin T, |q x t - q y t| ≤ 1) :
    PureDP (fun x => (aboveThresholdPMF q τ ε hε x).toMeasure) Adj ε := by
  rw [pureDP_pmf_iff]
  intro x y hxy out
  have happly : ∀ a : α, aboveThresholdPMF q τ ε hε a out =
      ∑' p : ℤ × (Fin T → ℤ),
        if out = aboveThresholdRule (q a) τ p.1 p.2 then
          discLapPMF (ε / 2) (by positivity) p.1 * discLapVecPMF T (ε / 4) (by positivity) p.2
        else 0 := by
    intro a
    unfold aboveThresholdPMF
    rw [PMF.bind_apply, tsum_prod (f := fun ρ ν =>
      if out = aboveThresholdRule (q a) τ ρ ν then
        discLapPMF (ε / 2) (by positivity) ρ * discLapVecPMF T (ε / 4) (by positivity) ν
      else 0)]
    refine tsum_congr fun ρ => ?_
    rw [PMF.map_apply, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun ν => ?_
    split_ifs <;> simp
  rw [happly x, happly y]
  refine Fin.lastCases ?_ ?_ out
  · -- Case `out = Fin.last T` (`∞`): shift ρ ↦ ρ + 1, keep ν unchanged
    let e : (ℤ × (Fin T → ℤ)) ≃ (ℤ × (Fin T → ℤ)) :=
      (Equiv.addRight (1 : ℤ)).prodCongr (Equiv.refl (Fin T → ℤ))
    rw [← e.tsum_eq (fun p => if Fin.last T = aboveThresholdRule (q y) τ p.1 p.2 then
      discLapPMF (ε / 2) (by positivity) p.1 * discLapVecPMF T (ε / 4) (by positivity) p.2 else 0),
      ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum (fun ⟨ρ, ν⟩ => ?_)
    change (if Fin.last T = aboveThresholdRule (q x) τ ρ ν then
        discLapPMF (ε / 2) _ ρ * discLapVecPMF T (ε / 4) _ ν else 0) ≤
      ENNReal.ofReal (Real.exp ε) *
        (if Fin.last T = aboveThresholdRule (q y) τ (ρ + 1) ν then
          discLapPMF (ε / 2) _ (ρ + 1) * discLapVecPMF T (ε / 4) _ ν else 0)
    by_cases hx : Fin.last T = aboveThresholdRule (q x) τ ρ ν
    · simp only [hx, ↓reduceIte]
      have hy : Fin.last T = aboveThresholdRule (q y) τ (ρ + 1) ν := by
        symm
        rw [aboveThresholdRule_eq_last_iff]
        have hx' := (aboveThresholdRule_eq_last_iff (q x) τ ρ ν).mp hx.symm
        intro s
        have hs := hsens x y hxy s
        have hlt := hx' s
        have hdiff : q y s ≤ q x s + 1 := by
          have := (abs_le.mp hs).1
          linarith
        linarith
      rw [ite_eq_left_iff.mpr (fun h => absurd (hx.symm.trans hy) h)]
      have hρ := discLapPMF_shift_le (by positivity : 0 < ε / 2) ρ 1
      have hexp : ENNReal.ofReal (Real.exp (ε / 2 * (|(1 : ℤ)| : ℝ))) ≤ ENNReal.ofReal (Real.exp ε) := by
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        norm_num; linarith
      calc
        discLapPMF (ε / 2) (by positivity) ρ * discLapVecPMF T (ε / 4) (by positivity) ν
          ≤ (ENNReal.ofReal (Real.exp (ε / 2 * (|(1 : ℤ)| : ℝ))) *
              discLapPMF (ε / 2) (by positivity) (ρ + 1)) *
            discLapVecPMF T (ε / 4) (by positivity) ν := by gcongr
        _ ≤ (ENNReal.ofReal (Real.exp ε) * discLapPMF (ε / 2) (by positivity) (ρ + 1)) *
            discLapVecPMF T (ε / 4) (by positivity) ν := by gcongr
        _ = ENNReal.ofReal (Real.exp ε) *
            (discLapPMF (ε / 2) (by positivity) (ρ + 1) * discLapVecPMF T (ε / 4) (by positivity) ν) :=
          mul_assoc _ _ _
    · simp only [hx, ↓reduceIte]; exact zero_le
  · -- Case `out = tStar.castSucc`: shift ρ ↦ ρ + 1 and ν tStar ↦ ν tStar + 2
    intro tStar
    let shiftNu : (Fin T → ℤ) ≃ (Fin T → ℤ) :=
      { toFun := fun ν => Function.update ν tStar (ν tStar + 2)
        invFun := fun ν => Function.update ν tStar (ν tStar - 2)
        left_inv := fun ν => by
          funext s
          by_cases hs : s = tStar
          · subst hs; simp
          · simp [Function.update_of_ne hs]
        right_inv := fun ν => by
          funext s
          by_cases hs : s = tStar
          · subst hs; simp
          · simp [Function.update_of_ne hs] }
    let e : (ℤ × (Fin T → ℤ)) ≃ (ℤ × (Fin T → ℤ)) :=
      (Equiv.addRight (1 : ℤ)).prodCongr shiftNu
    rw [← e.tsum_eq (fun p => if tStar.castSucc = aboveThresholdRule (q y) τ p.1 p.2 then
      discLapPMF (ε / 2) (by positivity) p.1 * discLapVecPMF T (ε / 4) (by positivity) p.2 else 0),
      ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum (fun ⟨ρ, ν⟩ => ?_)
    change (if tStar.castSucc = aboveThresholdRule (q x) τ ρ ν then
        discLapPMF (ε / 2) _ ρ * discLapVecPMF T (ε / 4) _ ν else 0) ≤
      ENNReal.ofReal (Real.exp ε) *
        (if tStar.castSucc = aboveThresholdRule (q y) τ (ρ + 1) (Function.update ν tStar (ν tStar + 2)) then
          discLapPMF (ε / 2) _ (ρ + 1) *
            discLapVecPMF T (ε / 4) _ (Function.update ν tStar (ν tStar + 2)) else 0)
    by_cases hx : tStar.castSucc = aboveThresholdRule (q x) τ ρ ν
    · simp only [hx, ↓reduceIte]
      have hx' := (aboveThresholdRule_eq_castSucc_iff (q x) τ ρ ν tStar).mp hx.symm
      have hy : tStar.castSucc =
          aboveThresholdRule (q y) τ (ρ + 1) (Function.update ν tStar (ν tStar + 2)) := by
        symm
        rw [aboveThresholdRule_eq_castSucc_iff]
        constructor
        · simp only [Function.update_self]
          have hdiff : q x tStar - 1 ≤ q y tStar := by
            have := (abs_le.mp (hsens x y hxy tStar)).2
            linarith
          linarith [hx'.1]
        · intro s hs
          have hne : s ≠ tStar := ne_of_lt hs
          simp only [Function.update_of_ne hne]
          have hdiff : q y s ≤ q x s + 1 := by
            have := (abs_le.mp (hsens x y hxy s)).1
            linarith
          linarith [hx'.2 s hs]
      rw [ite_eq_left_iff.mpr (fun h => absurd (hx.symm.trans hy) h)]
      have hρ := discLapPMF_shift_le (by positivity : 0 < ε / 2) ρ 1
      have hν : discLapVecPMF T (ε / 4) (by positivity) ν ≤
          ENNReal.ofReal (Real.exp (ε / 2)) *
            discLapVecPMF T (ε / 4) (by positivity) (Function.update ν tStar (ν tStar + 2)) := by
        rw [discLapVecPMF_apply, discLapVecPMF_apply]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ tStar),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ tStar)]
        have hrest :
            ∏ s ∈ Finset.univ.erase tStar, discLapPMF (ε / 4) (by positivity) (ν s) =
              ∏ s ∈ Finset.univ.erase tStar,
                discLapPMF (ε / 4) (by positivity) (Function.update ν tStar (ν tStar + 2) s) := by
          refine Finset.prod_congr rfl fun s hs => ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)]
        rw [hrest, Function.update_self, ← mul_assoc]
        have h1 := discLapPMF_shift_le (by positivity : 0 < ε / 4) (ν tStar) 2
        have heq_e : ε / 4 * (|(2 : ℤ)| : ℝ) = ε / 2 := by norm_num; ring
        rw [heq_e] at h1
        gcongr
      have heq_e1 : ε / 2 * (|(1 : ℤ)| : ℝ) = ε / 2 := by norm_num
      rw [heq_e1] at hρ
      calc
        discLapPMF (ε / 2) (by positivity) ρ * discLapVecPMF T (ε / 4) (by positivity) ν
          ≤ (ENNReal.ofReal (Real.exp (ε / 2)) * discLapPMF (ε / 2) (by positivity) (ρ + 1)) *
            (ENNReal.ofReal (Real.exp (ε / 2)) *
              discLapVecPMF T (ε / 4) (by positivity) (Function.update ν tStar (ν tStar + 2))) :=
          mul_le_mul' hρ hν
        _ = (ENNReal.ofReal (Real.exp (ε / 2)) * ENNReal.ofReal (Real.exp (ε / 2))) *
            (discLapPMF (ε / 2) (by positivity) (ρ + 1) *
              discLapVecPMF T (ε / 4) (by positivity) (Function.update ν tStar (ν tStar + 2))) := by
          ring
        _ = ENNReal.ofReal (Real.exp ε) *
            (discLapPMF (ε / 2) (by positivity) (ρ + 1) *
              discLapVecPMF T (ε / 4) (by positivity) (Function.update ν tStar (ν tStar + 2))) := by
          rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, add_halves]
    · simp only [hx, ↓reduceIte]; exact zero_le

/-! #### 2.5 Good-Set Adaptive Composition (Step 4 of Theorem 2) -/

/-- **Good-set adaptive composition lemma** (Step 4 of Theorem 2 in `prob10_book.tex`):
if `M₁` is `(ε₁, δ₁)`-DP, `M₁ x (S_good x)ᶜ ≤ δ_bad`, and for every `s ∈ S_good x`,
`M₂(·, s)` is `(ε₂, δ₂)`-indistinguishable between `x` and `x'`, then the composed mechanism
`x ↦ (M₁ x).bind (M₂ x)` is `(ε₁ + ε₂, δ_bad + δ₂ + exp(ε₂) * δ₁)`-DP. -/
theorem approxDP_bind_good_set {α β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    {Adj : α → α → Prop}
    {M₁ : α → Measure β} [∀ x, IsProbabilityMeasure (M₁ x)]
    {M₂ : α → β → Measure γ} (hM₂ : ∀ x, Measurable (M₂ x))
    [∀ x s, IsProbabilityMeasure (M₂ x s)]
    {Sgood : α → Set β} (hSgood_meas : ∀ x, MeasurableSet (Sgood x))
    {ε₁ ε₂ δ₁ δ₂ δbad : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (hδbad : 0 ≤ δbad)
    (hM₁ : ApproxDP M₁ Adj ε₁ δ₁)
    (hbad : ∀ x, M₁ x (Sgood x)ᶜ ≤ ENNReal.ofReal δbad)
    (hgood : ∀ x y, Adj x y → ∀ s ∈ Sgood x, EpsDeltaClose (M₂ x s) (M₂ y s) ε₂ δ₂) :
    ApproxDP (fun x => (M₁ x).bind (M₂ x)) Adj (ε₁ + ε₂)
      (δbad + δ₂ + Real.exp ε₂ * δ₁) := by
  intro x y hxy E hE
  rw [Measure.bind_apply hE (hM₂ x).aemeasurable, Measure.bind_apply hE (hM₂ y).aemeasurable]
  let f : β → ℝ≥0∞ := (Sgood x).indicator (fun s => M₂ y s E)
  have hf_meas : Measurable f := ((Measure.measurable_coe hE).comp (hM₂ y)).indicator (hSgood_meas x)
  have hf_le1 : ∀ s, f s ≤ 1 := fun s => by
    dsimp only [f]
    by_cases hs : s ∈ Sgood x
    · rw [Set.indicator_of_mem hs]; exact prob_le_one
    · rw [Set.indicator_of_notMem hs]; exact zero_le
  have hpoint : ∀ s, M₂ x s E ≤
      (Sgood x)ᶜ.indicator (1 : β → ℝ≥0∞) s +
        ENNReal.ofReal (Real.exp ε₂) * f s + ENNReal.ofReal δ₂ := by
    intro s
    by_cases hs : s ∈ Sgood x
    · have hnotc : s ∉ (Sgood x)ᶜ := fun h => h hs
      rw [Set.indicator_of_notMem hnotc, zero_add]
      dsimp only [f]
      rw [Set.indicator_of_mem hs]
      exact hgood x y hxy s hs E hE
    · have hc : s ∈ (Sgood x)ᶜ := hs
      rw [Set.indicator_of_mem hc, Pi.one_apply]
      exact prob_le_one.trans (le_add_right (le_add_right le_rfl))
  have hM₁_f := lintegral_le_of_measure_le_mul_add ENNReal.ofReal_ne_top (hM₁ x y hxy) hf_meas hf_le1
  have hf_le_M₂y : ∫⁻ s, f s ∂(M₁ y) ≤ ∫⁻ s, M₂ y s E ∂(M₁ y) :=
    lintegral_mono fun s => Set.indicator_le_self _ _ s
  calc
    ∫⁻ s, M₂ x s E ∂(M₁ x)
      ≤ ∫⁻ s, ((Sgood x)ᶜ.indicator (1 : β → ℝ≥0∞) s +
          ENNReal.ofReal (Real.exp ε₂) * f s + ENNReal.ofReal δ₂) ∂(M₁ x) :=
        lintegral_mono hpoint
    _ = M₁ x (Sgood x)ᶜ + ENNReal.ofReal (Real.exp ε₂) * (∫⁻ s, f s ∂(M₁ x)) + ENNReal.ofReal δ₂ := by
        rw [lintegral_add_right _ measurable_const,
            lintegral_add_left (measurable_one.indicator (hSgood_meas x).compl),
            lintegral_indicator_one (hSgood_meas x).compl,
            lintegral_const_mul _ hf_meas,
            lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal δbad +
          ENNReal.ofReal (Real.exp ε₂) *
            (ENNReal.ofReal (Real.exp ε₁) * (∫⁻ s, f s ∂(M₁ y)) + ENNReal.ofReal δ₁) +
          ENNReal.ofReal δ₂ := by
        gcongr
        exact hbad x
    _ ≤ ENNReal.ofReal δbad +
          ENNReal.ofReal (Real.exp ε₂) *
            (ENNReal.ofReal (Real.exp ε₁) * (∫⁻ s, M₂ y s E ∂(M₁ y)) + ENNReal.ofReal δ₁) +
          ENNReal.ofReal δ₂ := by
        gcongr
    _ = ENNReal.ofReal (Real.exp (ε₁ + ε₂)) * (∫⁻ s, M₂ y s E ∂(M₁ y)) +
          ENNReal.ofReal (δbad + δ₂ + Real.exp ε₂ * δ₁) := by
        rw [mul_add, ← mul_assoc,
            ← ENNReal.ofReal_mul (Real.exp_nonneg ε₂), ← Real.exp_add, add_comm ε₂ ε₁,
            ← ENNReal.ofReal_mul (Real.exp_nonneg ε₂)]
        have hrhs :
            ENNReal.ofReal (δbad + δ₂ + Real.exp ε₂ * δ₁) =
              ENNReal.ofReal δbad + ENNReal.ofReal δ₂ + ENNReal.ofReal (Real.exp ε₂ * δ₁) := by
          rw [ENNReal.ofReal_add (add_nonneg hδbad hδ₂) (mul_nonneg (Real.exp_nonneg ε₂) hδ₁),
              ENNReal.ofReal_add hδbad hδ₂]
        rw [hrhs]
        ring

end DPPrimitives

/-! ### Section 3: Lemma 2 (`lem:threshold-trick`) — Threshold-Indicator Sensitivity Trick -/

section ThresholdTrick

/-- The infinite threshold-indicator array `Y(x) = {Y(u, k)}_{(u, k) ∈ U × ℤ}` of Lemma 2
evaluated at Phase-1 endpoint `t₁`:
* under `threshold` presence: `Y(u, k) = 1[c_{t₁}(u) > k]`,
* under `nonzero` presence: `Y(u, k) = 1[c_{t₁}(u) ≠ k]`. -/
def thresholdArray {U : Type*} [DecidableEq U] {T : ℕ} (mode : PresenceMode)
    (x : TurnstileStream U T) (t₁ : ℕ) (u : U) (k : ℤ) : ℝ :=
  match mode with
  | .threshold => if k < mult x t₁ u then 1 else 0
  | .nonzero => if mult x t₁ u ≠ k then 1 else 0

/-- Exact Phase-2 presence identity: for any item `u`, step `t`, and Phase-1 endpoint `t₁`,
letting `a_t(u) = c_t(u) - c_{t₁}(u)` be the Phase-2 offset,
`p_t(u) = Y(u, -a_t(u))` identically for both threshold and nonzero presence. -/
lemma phase2_presence_eq_thresholdArray {U : Type*} [DecidableEq U] {T : ℕ}
    (mode : PresenceMode) (x : TurnstileStream U T) (t₁ t : ℕ) (u : U) :
    presenceInd mode (mult x t u) =
      thresholdArray mode x t₁ u (-(mult x t u - mult x t₁ u)) := by
  cases mode with
  | threshold =>
    unfold presenceInd presenceBool thresholdArray
    by_cases h : 0 < mult x t u
    · simp [h]
    · simp [h]
  | nonzero =>
    unfold presenceInd thresholdArray
    by_cases h : mult x t u = 0
    · have h1 : mult x t₁ u = -(mult x t u - mult x t₁ u) := by omega
      have hb : presenceBool .nonzero (mult x t u) = false := by simp [presenceBool, h]
      rw [hb]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact (ite_eq_right_iff.mpr fun hc => absurd h1 hc).symm
    · have h1 : mult x t₁ u ≠ -(mult x t u - mult x t₁ u) := by omega
      have hb : presenceBool .nonzero (mult x t u) = true := by simp [presenceBool, h]
      rw [hb]
      simp only [↓reduceIte]
      exact (ite_eq_left_iff.mpr fun hc => absurd h1 hc).symm

/-- Helper 1D sensitivity of `k ↦ 1[c > k]` under `|c₁ - c₂| ≤ 1`: squared `ℓ₂` difference is
at most `1` (exact support of size at most `1`). -/
private lemma threshold_1d_sq_le_one {c₁ c₂ : ℤ} (h : |c₁ - c₂| ≤ 1) (S : Finset ℤ) :
    ∑ k ∈ S, ((if k < c₁ then (1 : ℝ) else 0) - (if k < c₂ then 1 else 0)) ^ 2 ≤ 1 := by
  have hcases : c₁ = c₂ ∨ c₁ = c₂ + 1 ∨ c₂ = c₁ + 1 := by
    have := abs_le.mp h; omega
  rcases hcases with rfl | rfl | rfl
  · simp
  · calc
      ∑ k ∈ S, ((if k < c₂ + 1 then (1 : ℝ) else 0) - (if k < c₂ then 1 else 0)) ^ 2
        ≤ ∑ k ∈ S ∪ {c₂}, ((if k < c₂ + 1 then (1 : ℝ) else 0) - (if k < c₂ then 1 else 0)) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun _ _ _ => sq_nonneg _)
      _ = ((if c₂ < c₂ + 1 then (1 : ℝ) else 0) - (if c₂ < c₂ then 1 else 0)) ^ 2 := by
          refine Finset.sum_eq_single c₂ (fun k _ hk => ?_) (fun hn => absurd (by simp) hn)
          have hiff : k < c₂ + 1 ↔ k < c₂ := by omega
          simp [hiff]
      _ = 1 := by norm_num
  · calc
      ∑ k ∈ S, ((if k < c₁ then (1 : ℝ) else 0) - (if k < c₁ + 1 then 1 else 0)) ^ 2
        ≤ ∑ k ∈ S ∪ {c₁}, ((if k < c₁ then (1 : ℝ) else 0) - (if k < c₁ + 1 then 1 else 0)) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun _ _ _ => sq_nonneg _)
      _ = ((if c₁ < c₁ then (1 : ℝ) else 0) - (if c₁ < c₁ + 1 then 1 else 0)) ^ 2 := by
          refine Finset.sum_eq_single c₁ (fun k _ hk => ?_) (fun hn => absurd (by simp) hn)
          have hiff : k < c₁ + 1 ↔ k < c₁ := by omega
          simp [hiff]
      _ = 1 := by norm_num

/-- Helper 1D sensitivity of `k ↦ 1[c > k]` under `|c₁ - c₂| ≤ 2`: squared `ℓ₂` difference is
at most `2`. -/
private lemma threshold_1d_sq_le_two {c₁ c₂ : ℤ} (h : |c₁ - c₂| ≤ 2) (S : Finset ℤ) :
    ∑ k ∈ S, ((if k < c₁ then (1 : ℝ) else 0) - (if k < c₂ then 1 else 0)) ^ 2 ≤ 2 := by
  have hcases : |c₁ - c₂| ≤ 1 ∨ c₁ = c₂ + 2 ∨ c₂ = c₁ + 2 := by
    have := abs_le.mp h
    rcases le_or_gt |c₁ - c₂| 1 with h1 | h2
    · exact Or.inl h1
    · right
      have := lt_abs.mp h2
      omega
  rcases hcases with h1 | rfl | rfl
  · exact (threshold_1d_sq_le_one h1 S).trans (by norm_num)
  · have hsub : ∀ k ∈ S, k ∉ ({c₂, c₂ + 1} : Finset ℤ) →
        ((if k < c₂ + 2 then (1 : ℝ) else 0) - (if k < c₂ then 1 else 0)) ^ 2 = 0 := by
      intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      have hiff : k < c₂ + 2 ↔ k < c₂ := by omega
      simp [hiff]
    calc
      ∑ k ∈ S, ((if k < c₂ + 2 then (1 : ℝ) else 0) - (if k < c₂ then 1 else 0)) ^ 2
        ≤ ∑ k ∈ S ∪ {c₂, c₂ + 1}, ((if k < c₂ + 2 then (1 : ℝ) else 0) - (if k < c₂ then 1 else 0)) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun _ _ _ => sq_nonneg _)
      _ = ∑ k ∈ ({c₂, c₂ + 1} : Finset ℤ),
            ((if k < c₂ + 2 then (1 : ℝ) else 0) - (if k < c₂ then 1 else 0)) ^ 2 := by
          symm
          refine Finset.sum_subset Finset.subset_union_right fun k _ hk => ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          have hiff : k < c₂ + 2 ↔ k < c₂ := by omega
          simp [hiff]
      _ ≤ ∑ _k ∈ ({c₂, c₂ + 1} : Finset ℤ), (1 : ℝ) := by
          refine Finset.sum_le_sum fun k _ => ?_
          split_ifs <;> norm_num
      _ ≤ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          have hcard : ({c₂, c₂ + 1} : Finset ℤ).card ≤ 2 := Finset.card_le_two
          exact_mod_cast hcard
  · calc
      ∑ k ∈ S, ((if k < c₁ then (1 : ℝ) else 0) - (if k < c₁ + 2 then 1 else 0)) ^ 2
        ≤ ∑ k ∈ S ∪ {c₁, c₁ + 1}, ((if k < c₁ then (1 : ℝ) else 0) - (if k < c₁ + 2 then 1 else 0)) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun _ _ _ => sq_nonneg _)
      _ = ∑ k ∈ ({c₁, c₁ + 1} : Finset ℤ),
            ((if k < c₁ then (1 : ℝ) else 0) - (if k < c₁ + 2 then 1 else 0)) ^ 2 := by
          symm
          refine Finset.sum_subset Finset.subset_union_right fun k _ hk => ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          have hiff : k < c₁ + 2 ↔ k < c₁ := by omega
          simp [hiff]
      _ ≤ ∑ _k ∈ ({c₁, c₁ + 1} : Finset ℤ), (1 : ℝ) := by
          refine Finset.sum_le_sum fun k _ => ?_
          split_ifs <;> norm_num
      _ ≤ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          have hcard : ({c₁, c₁ + 1} : Finset ℤ).card ≤ 2 := Finset.card_le_two
          exact_mod_cast hcard

/-- Helper 1D sensitivity of `k ↦ 1[c ≠ k]` for ANY two integers `c₁, c₂ : ℤ`.
They differ only at `k ∈ {c₁, c₂}`, so the squared `ℓ₂` difference is ALWAYS at most `2`. -/
private lemma nonzero_1d_sq_le_two (c₁ c₂ : ℤ) (S : Finset ℤ) :
    ∑ k ∈ S, ((if c₁ ≠ k then (1 : ℝ) else 0) - (if c₂ ≠ k then 1 else 0)) ^ 2 ≤ 2 := by
  calc
    ∑ k ∈ S, ((if c₁ ≠ k then (1 : ℝ) else 0) - (if c₂ ≠ k then 1 else 0)) ^ 2
      ≤ ∑ k ∈ S ∪ {c₁, c₂}, ((if c₁ ≠ k then (1 : ℝ) else 0) - (if c₂ ≠ k then 1 else 0)) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun _ _ _ => sq_nonneg _)
    _ = ∑ k ∈ ({c₁, c₂} : Finset ℤ),
          ((if c₁ ≠ k then (1 : ℝ) else 0) - (if c₂ ≠ k then 1 else 0)) ^ 2 := by
        symm
        refine Finset.sum_subset Finset.subset_union_right fun k _ hk => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        have h1 : c₁ ≠ k := Ne.symm hk.1
        have h2 : c₂ ≠ k := Ne.symm hk.2
        simp [h1, h2]
    _ ≤ ∑ _k ∈ ({c₁, c₂} : Finset ℤ), (1 : ℝ) := by
        refine Finset.sum_le_sum fun k _ => ?_
        split_ifs <;> norm_num
    _ ≤ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        have hcard : ({c₁, c₂} : Finset ℤ).card ≤ 2 := Finset.card_le_two
        exact_mod_cast hcard

/-- Helper: bound a finite sum over `S : Finset (U × ℤ)` by summing over `S.image Prod.fst` and
`S.image Prod.snd`. -/
private lemma sum_prod_finset_le {U : Type*} [DecidableEq U]
    (S : Finset (U × ℤ)) (g : U → ℤ → ℝ) (hg : ∀ u k, 0 ≤ g u k) :
    ∑ p ∈ S, g p.1 p.2 ≤ ∑ u ∈ S.image Prod.fst, ∑ k ∈ S.image Prod.snd, g u k := by
  rw [← Finset.sum_product']
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => hg p.1 p.2)
  intro p hp
  exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem Prod.fst hp, Finset.mem_image_of_mem Prod.snd hp⟩

/-- **Lemma 2 (Threshold-Indicator Sensitivity Trick — Add/Remove Adjacency)**:
For ANY streams `x, y` under `EventAddRemoveAdj` over an arbitrary (possibly infinite) universe `U`
and ANY finite query subset `S : Finset (U × ℤ)`, the squared `ℓ₂`-sensitivity of `thresholdArray`
is bounded independently of `|U|` and of the multiplicity range:
* `≤ 1` under `threshold` presence (`ℓ₂`-norm `≤ 1`),
* `≤ 2` under `nonzero` presence (`ℓ₂`-norm `≤ √2`). -/
theorem lemma2_threshold_sensitivity_addRemove {U : Type*} [DecidableEq U] {T : ℕ}
    (mode : PresenceMode) {x y : TurnstileStream U T} (hxy : EventAddRemoveAdj x y)
    (t₁ : ℕ) (S : Finset (U × ℤ)) :
    ∑ p ∈ S, (thresholdArray mode x t₁ p.1 p.2 - thresholdArray mode y t₁ p.1 p.2) ^ 2 ≤
      match mode with | .threshold => 1 | .nonzero => 2 := by
  rcases eventAddRemoveAdj_mult_shift hxy with rfl | ⟨tStar, uStar, σ, hσ, _, hmult, _⟩
  · cases mode <;> simp
  · refine (sum_prod_finset_le S
      (fun u k => (thresholdArray mode x t₁ u k - thresholdArray mode y t₁ u k) ^ 2)
      (fun _ _ => sq_nonneg _)).trans ?_
    have hzero : ∀ u ∈ S.image Prod.fst, u ≠ uStar →
        ∑ k ∈ S.image Prod.snd, (thresholdArray mode x t₁ u k - thresholdArray mode y t₁ u k) ^ 2 = 0 := by
      intro u _ hu
      refine Finset.sum_eq_zero fun k _ => ?_
      have hm := hmult t₁ u
      simp only [hu, false_and, ↓reduceIte] at hm
      have heq : mult x t₁ u = mult y t₁ u := sub_eq_zero.mp hm
      cases mode <;> simp [thresholdArray, heq]
    by_cases huStar : uStar ∈ S.image Prod.fst
    · rw [Finset.sum_eq_single uStar hzero (fun hn => absurd huStar hn)]
      have hdiff : |mult x t₁ uStar - mult y t₁ uStar| ≤ 1 := by
        have hm := hmult t₁ uStar
        simp only [true_and] at hm
        rw [hm]
        split_ifs
        · rcases hσ with rfl | rfl <;> norm_num
        · norm_num
      cases mode with
      | threshold => exact threshold_1d_sq_le_one hdiff (S.image Prod.snd)
      | nonzero => exact nonzero_1d_sq_le_two (mult x t₁ uStar) (mult y t₁ uStar) (S.image Prod.snd)
    · have hsum0 :
          ∑ u ∈ S.image Prod.fst, ∑ k ∈ S.image Prod.snd,
            (thresholdArray mode x t₁ u k - thresholdArray mode y t₁ u k) ^ 2 = 0 :=
        Finset.sum_eq_zero fun u hu => hzero u hu (fun h => huStar (h ▸ hu))
      rw [hsum0]
      cases mode <;> norm_num

/-- **Lemma 2 (Threshold-Indicator Sensitivity Trick — Replacement / `HammingAdj`)**:
For ANY streams `x, y` under `EventReplaceAdj` (`DPTheory.HammingAdj`) over an arbitrary universe `U`
and ANY finite query subset `S : Finset (U × ℤ)`, the squared `ℓ₂`-sensitivity of `thresholdArray`
is bounded independently of `|U|` and of the multiplicity range:
* `≤ 2` under `threshold` presence (`ℓ₂`-norm `≤ √2`),
* `≤ 4` under `nonzero` presence (`ℓ₂`-norm `≤ 2`). -/
theorem lemma2_threshold_sensitivity_replace {U : Type*} [DecidableEq U] {T : ℕ}
    (mode : PresenceMode) {x y : TurnstileStream U T} (hxy : EventReplaceAdj x y)
    (t₁ : ℕ) (S : Finset (U × ℤ)) :
    ∑ p ∈ S, (thresholdArray mode x t₁ p.1 p.2 - thresholdArray mode y t₁ p.1 p.2) ^ 2 ≤
      match mode with | .threshold => 2 | .nonzero => 4 := by
  by_cases heq : x = y
  · subst heq; cases mode <;> simp
  · have hpos : 0 < DPTheory.HammingDist x y :=
      Nat.pos_of_ne_zero (mt DPTheory.HammingDist_eq_zero.mp heq)
    have hcard : (Finset.univ.filter fun t : Fin T => x t ≠ y t).card = 1 := by
      have hle : (Finset.univ.filter fun t : Fin T => x t ≠ y t).card ≤ 1 := hxy
      have hge : 1 ≤ (Finset.univ.filter fun t : Fin T => x t ≠ y t).card := hpos
      omega
    obtain ⟨tStar, htStar⟩ := Finset.card_eq_one.mp hcard
    have hne : ∀ t ≠ tStar, x t = y t := by
      intro t ht
      by_contra hxy_t
      have hmem : t ∈ Finset.univ.filter fun s : Fin T => x s ≠ y s := by simp [hxy_t]
      rw [htStar, Finset.mem_singleton] at hmem
      exact ht hmem
    refine (sum_prod_finset_le S
      (fun u k => (thresholdArray mode x t₁ u k - thresholdArray mode y t₁ u k) ^ 2)
      (fun _ _ => sq_nonneg _)).trans ?_
    let affected : Finset U :=
      (match (x tStar).item? with | some u => {u} | none => ∅) ∪
      (match (y tStar).item? with | some u => {u} | none => ∅)
    have hzero : ∀ u, u ∉ affected →
        ∑ k ∈ S.image Prod.snd, (thresholdArray mode x t₁ u k - thresholdArray mode y t₁ u k) ^ 2 = 0 := by
      intro u hu
      have hnotx : (x tStar).item? ≠ some u := by
        intro hx
        apply hu
        refine Finset.mem_union_left _ ?_
        rw [hx]; exact Finset.mem_singleton_self u
      have hnoty : (y tStar).item? ≠ some u := by
        intro hy
        apply hu
        refine Finset.mem_union_right _ ?_
        rw [hy]; exact Finset.mem_singleton_self u
      have hmeq : mult x t₁ u = mult y t₁ u := by
        have hm := mult_sub_of_eq_off_one hne t₁ u
        rw [deltaEvent_eq_zero_of_ne_item hnotx, deltaEvent_eq_zero_of_ne_item hnoty] at hm
        simp at hm
        exact sub_eq_zero.mp hm
      refine Finset.sum_eq_zero fun k _ => ?_
      cases mode <;> simp [thresholdArray, hmeq]
    have hred :
        ∑ u ∈ S.image Prod.fst, ∑ k ∈ S.image Prod.snd,
            (thresholdArray mode x t₁ u k - thresholdArray mode y t₁ u k) ^ 2 ≤
          ∑ u ∈ affected, ∑ k ∈ S.image Prod.snd,
            (thresholdArray mode x t₁ u k - thresholdArray mode y t₁ u k) ^ 2 := by
      calc
        ∑ u ∈ S.image Prod.fst, ∑ k ∈ S.image Prod.snd,
            (thresholdArray mode x t₁ u k - thresholdArray mode y t₁ u k) ^ 2
          ≤ ∑ u ∈ (S.image Prod.fst) ∪ affected, ∑ k ∈ S.image Prod.snd,
              (thresholdArray mode x t₁ u k - thresholdArray mode y t₁ u k) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
              (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        _ = ∑ u ∈ affected, ∑ k ∈ S.image Prod.snd,
              (thresholdArray mode x t₁ u k - thresholdArray mode y t₁ u k) ^ 2 := by
            symm
            exact Finset.sum_subset Finset.subset_union_right fun u _ hu => hzero u hu
    refine hred.trans ?_
    have hdiff_bound : ∀ u : U, |mult x t₁ u - mult y t₁ u| ≤ 2 := by
      intro u
      rw [mult_sub_of_eq_off_one hne t₁ u]
      split_ifs
      · have h1 : |deltaEvent u (x tStar)| ≤ 1 := by
          cases x tStar with | insert v => by_cases h : v = u <;> simp [deltaEvent, h] | delete v => by_cases h : v = u <;> simp [deltaEvent, h] | noop => simp [deltaEvent]
        have h2 : |deltaEvent u (y tStar)| ≤ 1 := by
          cases y tStar with | insert v => by_cases h : v = u <;> simp [deltaEvent, h] | delete v => by_cases h : v = u <;> simp [deltaEvent, h] | noop => simp [deltaEvent]
        have := abs_sub (deltaEvent u (x tStar)) (deltaEvent u (y tStar))
        linarith
      · norm_num
    -- Case split on whether (x tStar).item? and (y tStar).item? are distinct items or not
    cases hx : (x tStar).item? with
    | none =>
      cases hy : (y tStar).item? with
      | none =>
        have haff : affected = ∅ := by simp [affected, hx, hy]
        rw [haff, Finset.sum_empty]; cases mode <;> norm_num
      | some v =>
        have haff : affected = {v} := by simp [affected, hx, hy]
        rw [haff, Finset.sum_singleton]
        cases mode with
        | threshold => exact threshold_1d_sq_le_two (hdiff_bound v) (S.image Prod.snd)
        | nonzero => exact (nonzero_1d_sq_le_two _ _ _).trans (by norm_num)
    | some u =>
      cases hy : (y tStar).item? with
      | none =>
        have haff : affected = {u} := by simp [affected, hx, hy]
        rw [haff, Finset.sum_singleton]
        cases mode with
        | threshold => exact threshold_1d_sq_le_two (hdiff_bound u) (S.image Prod.snd)
        | nonzero => exact (nonzero_1d_sq_le_two _ _ _).trans (by norm_num)
      | some v =>
        by_cases huv : u = v
        · subst huv
          have haff : affected = {u} := by simp [affected, hx, hy]
          rw [haff, Finset.sum_singleton]
          cases mode with
          | threshold => exact threshold_1d_sq_le_two (hdiff_bound u) (S.image Prod.snd)
          | nonzero => exact (nonzero_1d_sq_le_two _ _ _).trans (by norm_num)
        · -- Two distinct items u ≠ v: each shifts by at most 1!
          have haff : affected = {u, v} := by simp [affected, hx, hy]
          rw [haff, Finset.sum_pair huv]
          have hdu : |mult x t₁ u - mult y t₁ u| ≤ 1 := by
            rw [mult_sub_of_eq_off_one hne t₁ u]
            split_ifs
            · have hy0 : deltaEvent u (y tStar) = 0 :=
                deltaEvent_eq_zero_of_ne_item (by rw [hy]; exact fun h => huv (Option.some.inj h).symm)
              rw [hy0, sub_zero]
              cases x tStar with | insert w => by_cases h : w = u <;> simp [deltaEvent, h] | delete w => by_cases h : w = u <;> simp [deltaEvent, h] | noop => simp [deltaEvent]
            · norm_num
          have hdv : |mult x t₁ v - mult y t₁ v| ≤ 1 := by
            rw [mult_sub_of_eq_off_one hne t₁ v]
            split_ifs
            · have hx0 : deltaEvent v (x tStar) = 0 :=
                deltaEvent_eq_zero_of_ne_item (by rw [hx]; exact fun h => huv (Option.some.inj h))
              rw [hx0, zero_sub, abs_neg]
              cases y tStar with | insert w => by_cases h : w = v <;> simp [deltaEvent, h] | delete w => by_cases h : w = v <;> simp [deltaEvent, h] | noop => simp [deltaEvent]
            · norm_num
          cases mode with
          | threshold =>
            have hu1 := threshold_1d_sq_le_one hdu (S.image Prod.snd)
            have hv1 := threshold_1d_sq_le_one hdv (S.image Prod.snd)
            dsimp only [thresholdArray]
            linarith
          | nonzero =>
            have hu2 := nonzero_1d_sq_le_two (mult x t₁ u) (mult y t₁ u) (S.image Prod.snd)
            have hv2 := nonzero_1d_sq_le_two (mult x t₁ v) (mult y t₁ v) (S.image Prod.snd)
            dsimp only [thresholdArray]
            linarith

/-- **Global `tsum` form of Lemma 2 over ALL of `U × ℤ`**:
`∑' p : U × ℤ, (Y(x)(p) - Y(y)(p))² ≤ 1` (threshold + add/remove), `≤ 2` (nonzero + add/remove
or threshold + replace), `≤ 4` (nonzero + replace), completely independent of `|U|` and the
multiplicity range. -/
theorem lemma2_threshold_sensitivity_tsum_addRemove {U : Type*} [DecidableEq U] {T : ℕ}
    (mode : PresenceMode) {x y : TurnstileStream U T} (hxy : EventAddRemoveAdj x y) (t₁ : ℕ) :
    ∑' p : U × ℤ, (thresholdArray mode x t₁ p.1 p.2 - thresholdArray mode y t₁ p.1 p.2) ^ 2 ≤
      match mode with | .threshold => 1 | .nonzero => 2 := by
  rcases eventAddRemoveAdj_mult_shift hxy with rfl | ⟨tStar, uStar, σ, _, _, hmult, _⟩
  · cases mode <;> simp
  · let S : Finset (U × ℤ) :=
      ({uStar} : Finset U) ×ˢ
        ({mult x t₁ uStar, mult y t₁ uStar, mult x t₁ uStar - 1, mult y t₁ uStar - 1} : Finset ℤ)
    have hzero : ∀ p : U × ℤ, p ∉ S →
        (thresholdArray mode x t₁ p.1 p.2 - thresholdArray mode y t₁ p.1 p.2) ^ 2 = 0 := by
      rintro ⟨u, k⟩ hp
      by_cases hu : u = uStar
      · subst hu
        have hk : k ∉ ({mult x t₁ u, mult y t₁ u, mult x t₁ u - 1, mult y t₁ u - 1} : Finset ℤ) :=
          fun hk' => hp (Finset.mem_product.mpr ⟨Finset.mem_singleton_self u, hk'⟩)
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        have hm := hmult t₁ u
        simp only [true_and] at hm
        cases mode with
        | threshold =>
          unfold thresholdArray
          have hiff : k < mult x t₁ u ↔ k < mult y t₁ u := by
            split_ifs at hm <;> omega
          simp [hiff]
        | nonzero =>
          unfold thresholdArray
          have h1 : mult x t₁ u ≠ k := Ne.symm hk.1
          have h2 : mult y t₁ u ≠ k := Ne.symm hk.2.1
          simp [h1, h2]
      · have hm := hmult t₁ u
        simp only [hu, false_and, ↓reduceIte] at hm
        have heq : mult x t₁ u = mult y t₁ u := sub_eq_zero.mp hm
        cases mode <;> simp [thresholdArray, heq]
    rw [tsum_eq_sum hzero]
    exact lemma2_threshold_sensitivity_addRemove mode hxy t₁ S

end ThresholdTrick

/-! ### Section 4: Theorem 1 (`thm:twophase`) — Universal Two-Phase `T^(1/4)` Barrier -/

section TwoPhaseBarrier

/-- Concatenate a private Phase-1 stream `priv : TurnstileStream U t₁` and an oblivious public
Phase-2 stream `pub : TurnstileStream U T₂` into a length-`T` turnstile stream (where `t₁ + T₂ = T`). -/
def twoPhaseStream {U : Type*} {t₁ T₂ : ℕ}
    (priv : TurnstileStream U t₁) (pub : TurnstileStream U T₂) : TurnstileStream U (t₁ + T₂) :=
  fun s =>
    if h : s.val < t₁ then priv ⟨s.val, h⟩
    else pub ⟨s.val - t₁, by omega⟩

/-- Private-phase event-level adjacency on length-`t₁ + T₂` streams: streams are `EventAddRemoveAdj`
and agree on all Phase-2 timestamps (`s.val ≥ t₁`). -/
def PrivatePhaseAdj {U : Type*} (t₁ T₂ : ℕ) (x y : TurnstileStream U (t₁ + T₂)) : Prop :=
  EventAddRemoveAdj x y ∧ ∀ s : Fin (t₁ + T₂), t₁ ≤ s.val → x s = y s

/-- Concatenating adjacent Phase-1 streams with a fixed public Phase-2 stream preserves
`EventAddRemoveAdj` (and satisfies `PrivatePhaseAdj`). -/
lemma twoPhaseStream_privatePhaseAdj {U : Type*} {t₁ T₂ : ℕ}
    {priv priv' : TurnstileStream U t₁} (h : EventAddRemoveAdj priv priv')
    (pub : TurnstileStream U T₂) :
    PrivatePhaseAdj t₁ T₂ (twoPhaseStream priv pub) (twoPhaseStream priv' pub) := by
  refine ⟨?_, fun s hs => by
    unfold twoPhaseStream
    have hnot : ¬ s.val < t₁ := Nat.not_lt.mpr hs
    simp [hnot]⟩
  rcases h with rfl | ⟨tStar, hne, hnoop⟩
  · exact Or.inl rfl
  · right
    refine ⟨⟨tStar.val, by omega⟩, ?_, ?_⟩
    · intro s hs
      unfold twoPhaseStream
      by_cases hlt : s.val < t₁
      · simp only [hlt, ↓reduceDIte]
        exact hne ⟨s.val, hlt⟩ (fun heq => hs (Fin.ext (by simpa using congrArg Fin.val heq)))
      · simp [hlt]
    · unfold twoPhaseStream
      simp [tStar.isLt, hnoop]

/-- Exact Phase-1 multiplicity of `twoPhaseStream priv pub`: equals `mult priv t₁ u`. -/
lemma mult_twoPhaseStream_phase1 {U : Type*} [DecidableEq U] {t₁ T₂ : ℕ}
    (priv : TurnstileStream U t₁) (pub : TurnstileStream U T₂) (u : U) :
    mult (twoPhaseStream priv pub) t₁ u = mult priv t₁ u := by
  unfold mult
  have h1 :
      ∑ s : Fin (t₁ + T₂), (if s.val < t₁ then deltaEvent u (twoPhaseStream priv pub s) else 0) =
        ∑ s : Fin t₁, deltaEvent u (priv s) := by
    rw [Fin.sum_univ_add]
    have hright :
        ∑ j : Fin T₂,
          (if (Fin.natAdd t₁ j).val < t₁ then deltaEvent u (twoPhaseStream priv pub (Fin.natAdd t₁ j)) else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      simp
    rw [hright, add_zero]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [twoPhaseStream, s.isLt]
  rw [h1]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp [s.isLt]

/-- Exact Phase-2 multiplicity decomposition: for `j ≤ T₂`,
`mult (twoPhaseStream priv pub) (t₁ + j) u = mult priv t₁ u + mult pub j u`. -/
lemma mult_twoPhaseStream_phase2 {U : Type*} [DecidableEq U] {t₁ T₂ : ℕ}
    (priv : TurnstileStream U t₁) (pub : TurnstileStream U T₂) (j : ℕ) (u : U) :
    mult (twoPhaseStream priv pub) (t₁ + j) u = mult priv t₁ u + mult pub j u := by
  unfold mult
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun s _ => ?_
    have hlt1 : s.val < t₁ + j := Nat.lt_of_lt_of_le s.isLt (Nat.le_add_right t₁ j)
    simp [twoPhaseStream, hlt1, s.isLt]
  · refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : s.val < j
    · simp [twoPhaseStream, hs]
    · simp [hs]

/-- Public high-activity set `H = {u ∈ activeItems pub | w < activity pub T₂ u}` (depends ONLY
on the public stream `pub` and threshold `w`). -/
def twoPhaseHighSet {U : Type*} [DecidableEq U] {T₂ : ℕ}
    (pub : TurnstileStream U T₂) (w : ℕ) : Finset U :=
  (activeItems pub).filter (fun u => w < activity pub T₂ u)

/-- Cardinality bound on `H`: `|H| * (w + 1) ≤ T₂`. -/
lemma twoPhaseHighSet_card_mul_le {U : Type*} [DecidableEq U] {T₂ : ℕ}
    (pub : TurnstileStream U T₂) (w : ℕ) :
    (twoPhaseHighSet pub w).card * (w + 1) ≤ T₂ := by
  calc
    (twoPhaseHighSet pub w).card * (w + 1)
      = ∑ _u ∈ twoPhaseHighSet pub w, (w + 1) := by simp [Finset.sum_const]
    _ ≤ ∑ u ∈ twoPhaseHighSet pub w, activity pub T₂ u := by
        refine Finset.sum_le_sum fun u hu => ?_
        have hlt : w < activity pub T₂ u := (Finset.mem_filter.mp hu).2
        omega
    _ ≤ min T₂ T₂ := sum_activity_le_min pub (twoPhaseHighSet pub w) T₂
    _ = T₂ := min_self T₂

/-- High-activity distinct count `D_t^H(x) = ∑ u ∈ H, presenceInd mode (mult x t u)`. -/
def twoPhaseHighCount {U : Type*} [DecidableEq U] {t₁ T₂ : ℕ}
    (mode : PresenceMode) (pub : TurnstileStream U T₂) (w : ℕ)
    (priv : TurnstileStream U t₁) (t : ℕ) : ℝ :=
  ∑ u ∈ twoPhaseHighSet pub w, presenceInd mode (mult (twoPhaseStream priv pub) t u)

/-- Low-activity distinct count `D_t^L(x) = D_t(x) - D_t^H(x)`. -/
def twoPhaseLowCount {U : Type*} [DecidableEq U] {t₁ T₂ : ℕ}
    (mode : PresenceMode) (pub : TurnstileStream U T₂) (w : ℕ)
    (priv : TurnstileStream U t₁) (t : ℕ) : ℝ :=
  (distinctCount mode (twoPhaseStream priv pub) t : ℝ) -
    twoPhaseHighCount mode pub w priv t

/-- Exact decomposition `D_t(x) = D_t^L(x) + D_t^H(x)`. -/
lemma twoPhase_count_decomp {U : Type*} [DecidableEq U] {t₁ T₂ : ℕ}
    (mode : PresenceMode) (pub : TurnstileStream U T₂) (w : ℕ)
    (priv : TurnstileStream U t₁) (t : ℕ) :
    (distinctCount mode (twoPhaseStream priv pub) t : ℝ) =
      twoPhaseLowCount mode pub w priv t + twoPhaseHighCount mode pub w priv t := by
  unfold twoPhaseLowCount; ring

/-- Low-activity distinct count as an explicit sum over any finite superset `S \ H`. -/
lemma twoPhaseLowCount_eq_sum_sdiff {U : Type*} [DecidableEq U] {t₁ T₂ : ℕ}
    (mode : PresenceMode) (pub : TurnstileStream U T₂) (w : ℕ)
    (priv : TurnstileStream U t₁) (t : ℕ) {S : Finset U}
    (hS : activeItems (twoPhaseStream priv pub) ∪ twoPhaseHighSet pub w ⊆ S) :
    twoPhaseLowCount mode pub w priv t =
      ∑ u ∈ S \ twoPhaseHighSet pub w, presenceInd mode (mult (twoPhaseStream priv pub) t u) := by
  unfold twoPhaseLowCount twoPhaseHighCount
  rw [distinctCount_eq_sum_superset mode (twoPhaseStream priv pub) t
        (Finset.subset_union_left.trans hS)]
  push_cast
  simp_rw [← presenceInd_eq_cast_presenceNat]
  have hHsub : twoPhaseHighSet pub w ⊆ S := Finset.subset_union_right.trans hS
  rw [← Finset.sum_sdiff hHsub]
  ring

/-- Phase-2 increments of `D^L`: `Δ_j^L = D_{t₁ + j + 1}^L - D_{t₁ + j}^L` for `j : Fin T₂`. -/
def twoPhaseLowDelta {U : Type*} [DecidableEq U] {t₁ T₂ : ℕ}
    (mode : PresenceMode) (pub : TurnstileStream U T₂) (w : ℕ)
    (priv : TurnstileStream U t₁) (j : Fin T₂) : ℝ :=
  twoPhaseLowCount mode pub w priv (t₁ + j.val + 1) -
    twoPhaseLowCount mode pub w priv (t₁ + j.val)

/-- Telescoping prefix sum of `twoPhaseLowDelta`:
`D_{t₁}^L + ∑_{j < k} Δ_j^L = D_{t₁ + k}^L` for all `k ≤ T₂`. -/
lemma twoPhaseLowDelta_prefix_sum {U : Type*} [DecidableEq U] {t₁ T₂ : ℕ}
    (mode : PresenceMode) (pub : TurnstileStream U T₂) (w : ℕ)
    (priv : TurnstileStream U t₁) :
    ∀ k : ℕ, k ≤ T₂ →
      twoPhaseLowCount mode pub w priv t₁ +
        (∑ j : Fin T₂, if j.val < k then twoPhaseLowDelta mode pub w priv j else 0) =
      twoPhaseLowCount mode pub w priv (t₁ + k)
  | 0, _ => by simp
  | k + 1, hk => by
    have ih := twoPhaseLowDelta_prefix_sum mode pub w priv k (Nat.le_of_succ_le hk)
    let fk : Fin T₂ := ⟨k, hk⟩
    have hsplit : ∀ j : Fin T₂,
        (if j.val < k + 1 then twoPhaseLowDelta mode pub w priv j else 0) =
          (if j.val < k then twoPhaseLowDelta mode pub w priv j else 0) +
            (if j = fk then twoPhaseLowDelta mode pub w priv j else 0) := by
      intro j
      by_cases hjk : j = fk
      · subst hjk; simp [fk]
      · have hne : j.val ≠ k := fun h => hjk (Fin.ext h)
        have hiff : j.val < k + 1 ↔ j.val < k := by omega
        simp [hjk, hiff]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    unfold twoPhaseLowDelta at *
    dsimp only [fk]
    rw [show t₁ + (k + 1) = t₁ + k + 1 by omega]
    linarith

/-- Telescoping dyadic interval sum of `twoPhaseLowDelta`:
for any `a ≤ b`, `∑_{a ≤ j < b} Δ_j^L = D_{t₁ + min b T₂}^L - D_{t₁ + min a T₂}^L`. -/
lemma twoPhaseLowDelta_interval_sum {U : Type*} [DecidableEq U] {t₁ T₂ : ℕ}
    (mode : PresenceMode) (pub : TurnstileStream U T₂) (w : ℕ)
    (priv : TurnstileStream U t₁) {a b : ℕ} (hab : a ≤ b) :
    (∑ j : Fin T₂, if a ≤ j.val ∧ j.val < b then twoPhaseLowDelta mode pub w priv j else 0) =
      twoPhaseLowCount mode pub w priv (t₁ + min b T₂) -
        twoPhaseLowCount mode pub w priv (t₁ + min a T₂) := by
  have hb := twoPhaseLowDelta_prefix_sum mode pub w priv (min b T₂) (min_le_right b T₂)
  have ha := twoPhaseLowDelta_prefix_sum mode pub w priv (min a T₂) (min_le_right a T₂)
  have hsub :
      (∑ j : Fin T₂, if j.val < min b T₂ then twoPhaseLowDelta mode pub w priv j else 0) -
        (∑ j : Fin T₂, if j.val < min a T₂ then twoPhaseLowDelta mode pub w priv j else 0) =
      ∑ j : Fin T₂, if a ≤ j.val ∧ j.val < b then twoPhaseLowDelta mode pub w priv j else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hjlt : j.val < T₂ := j.isLt
    by_cases h1 : j.val < b
    · by_cases h2 : j.val < a
      · have h1m : j.val < min b T₂ := lt_min h1 hjlt
        have h2m : j.val < min a T₂ := lt_min h2 hjlt
        have hnot : ¬ (a ≤ j.val ∧ j.val < b) := by omega
        simp [h1m, h2m, hnot]
      · have h1m : j.val < min b T₂ := lt_min h1 hjlt
        have h2m : ¬ j.val < min a T₂ := by omega
        have hmid : a ≤ j.val ∧ j.val < b := ⟨Nat.le_of_not_lt h2, h1⟩
        simp [h1m, h2m, hmid]
    · have h1m : ¬ j.val < min b T₂ := by omega
      have h2m : ¬ j.val < min a T₂ := by omega
      have hnot : ¬ (a ≤ j.val ∧ j.val < b) := by omega
      simp [h1m, h2m, hnot]
  linarith

/-- Joint low-activity query vector `(D_{t₁}^L, Tree(Δ^L))` indexed by `Unit ⊕ DyadicNode L`. -/
def twoPhaseLowQuery {U : Type*} [DecidableEq U] {t₁ T₂ : ℕ}
    (mode : PresenceMode) (pub : TurnstileStream U T₂) (w L : ℕ)
    (priv : TurnstileStream U t₁) : Unit ⊕ DyadicNode L → ℝ
  | Sum.inl () => twoPhaseLowCount mode pub w priv t₁
  | Sum.inr node => dyadicNodeSum L (twoPhaseLowDelta mode pub w priv) node

/-- **Step 1 of Theorem 1: Exact `ℓ₂`-sensitivity of the low-activity joint query**
`(D_{t₁}^L, Tree(Δ^L))`: squared `ℓ₂`-sensitivity is at most `1 + 4 * w * (L + 1)`. -/
theorem twoPhaseLowQuery_l2_sq_le {U : Type*} [DecidableEq U] {t₁ T₂ : ℕ}
    (mode : PresenceMode) (pub : TurnstileStream U T₂) (w L : ℕ)
    {priv priv' : TurnstileStream U t₁} (h : EventAddRemoveAdj priv priv') :
    ∑ idx : Unit ⊕ DyadicNode L,
        (twoPhaseLowQuery mode pub w L priv idx - twoPhaseLowQuery mode pub w L priv' idx) ^ 2 ≤
      1 + 4 * (w : ℝ) * ((L + 1 : ℕ) : ℝ) := by
  rw [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
  dsimp only [twoPhaseLowQuery]
  rcases eventAddRemoveAdj_mult_shift h with rfl | ⟨tStar, uStar, σ, _, _, hmult_priv, _⟩
  · simp; positivity
  · let x := twoPhaseStream priv pub
    let x' := twoPhaseStream priv' pub
    let S : Finset U := activeItems x ∪ activeItems x' ∪ twoPhaseHighSet pub w ∪ {uStar}
    have hlow_diff : ∀ t : ℕ, t₁ ≤ t →
        twoPhaseLowCount mode pub w priv t - twoPhaseLowCount mode pub w priv' t =
          if uStar ∈ twoPhaseHighSet pub w then 0
          else presenceInd mode (mult x t uStar) - presenceInd mode (mult x' t uStar) := by
      intro t ht
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
      rw [twoPhaseLowCount_eq_sum_sdiff mode pub w priv (t₁ + k)
            (Finset.union_subset (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))
              (Finset.subset_union_right.trans Finset.subset_union_left)),
          twoPhaseLowCount_eq_sum_sdiff mode pub w priv' (t₁ + k)
            (Finset.union_subset (Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left))
              (Finset.subset_union_right.trans Finset.subset_union_left)),
          ← Finset.sum_sub_distrib]
      have hterm_off : ∀ u ∈ S \ twoPhaseHighSet pub w, u ≠ uStar →
          presenceInd mode (mult x (t₁ + k) u) - presenceInd mode (mult x' (t₁ + k) u) = 0 := by
        intro u _ hu
        have heq : mult x (t₁ + k) u = mult x' (t₁ + k) u := by
          change mult (twoPhaseStream priv pub) (t₁ + k) u = mult (twoPhaseStream priv' pub) (t₁ + k) u
          rw [mult_twoPhaseStream_phase2, mult_twoPhaseStream_phase2]
          have hm := hmult_priv t₁ u
          simp only [hu, false_and, ↓reduceIte] at hm
          rw [sub_eq_zero.mp hm]
        rw [heq, sub_self]
      by_cases huH : uStar ∈ twoPhaseHighSet pub w
      · simp only [huH, ↓reduceIte]
        refine Finset.sum_eq_zero fun u hu => ?_
        have hne_u : u ≠ uStar := fun heq => (Finset.mem_sdiff.mp hu).2 (heq ▸ huH)
        exact hterm_off u hu hne_u
      · simp only [huH, ↓reduceIte]
        have hmem : uStar ∈ S \ twoPhaseHighSet pub w :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_singleton_self uStar), huH⟩
        exact Finset.sum_eq_single uStar hterm_off (fun hn => absurd hmem hn)
    have hlow_abs_le_one : ∀ t : ℕ, t₁ ≤ t →
        |twoPhaseLowCount mode pub w priv t - twoPhaseLowCount mode pub w priv' t| ≤ 1 := by
      intro t ht
      rw [hlow_diff t ht]
      split_ifs
      · norm_num
      · unfold presenceInd; split_ifs <;> norm_num
    have hhead : (twoPhaseLowCount mode pub w priv t₁ - twoPhaseLowCount mode pub w priv' t₁) ^ 2 ≤ 1 := by
      have h1 := hlow_abs_le_one t₁ le_rfl
      have hsq : |twoPhaseLowCount mode pub w priv t₁ - twoPhaseLowCount mode pub w priv' t₁| ^ 2 ≤ 1 ^ 2 := by
        nlinarith [abs_nonneg (twoPhaseLowCount mode pub w priv t₁ - twoPhaseLowCount mode pub w priv' t₁)]
      simpa [sq_abs] using hsq
    have htree :
        ∑ node : DyadicNode L,
            (dyadicNodeSum L (twoPhaseLowDelta mode pub w priv) node -
              dyadicNodeSum L (twoPhaseLowDelta mode pub w priv') node) ^ 2 ≤
          (2 : ℝ) ^ 2 * (w : ℝ) * ((L + 1 : ℕ) : ℝ) := by
      refine dyadicTree_l2_sq_le _ _ (by norm_num : (0 : ℝ) ≤ 2) ?_ ?_
      · -- Support size of Δ^L(priv) - Δ^L(priv') is at most w
        by_cases huH : uStar ∈ twoPhaseHighSet pub w
        · have hempty : (Finset.univ.filter fun j : Fin T₂ =>
              twoPhaseLowDelta mode pub w priv j ≠ twoPhaseLowDelta mode pub w priv' j) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro j _
            push Not
            unfold twoPhaseLowDelta
            have h1 := hlow_diff (t₁ + j.val + 1) (by omega)
            have h2 := hlow_diff (t₁ + j.val) (by omega)
            simp only [huH, ↓reduceIte] at h1 h2
            linarith
          rw [hempty, Finset.card_empty]
          exact Nat.zero_le w
        · have hm2_le : activity pub T₂ uStar ≤ w := by
            by_cases hact : uStar ∈ activeItems pub
            · by_contra hgt
              exact huH (Finset.mem_filter.mpr ⟨hact, Nat.lt_of_not_ge hgt⟩)
            · rw [activity_eq_zero_of_not_mem_activeItems hact T₂]; exact Nat.zero_le w
          have hsub_act :
              (Finset.univ.filter fun j : Fin T₂ =>
                twoPhaseLowDelta mode pub w priv j ≠ twoPhaseLowDelta mode pub w priv' j) ⊆
              Finset.univ.filter fun j : Fin T₂ => activityEvent uStar (pub j) = 1 := by
            intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            by_contra hne1
            have ha0 : activityEvent uStar (pub j) = 0 := by
              cases hpub : pub j with
              | insert v =>
                rw [hpub] at hne1
                by_cases hv : v = uStar <;> simp [activityEvent, hv] at hne1 ⊢
              | delete v =>
                rw [hpub] at hne1
                by_cases hv : v = uStar <;> simp [activityEvent, hv] at hne1 ⊢
              | noop => rfl
            have hd0 : deltaEvent uStar (pub j) = 0 := by
              have := abs_deltaEvent_eq_activityEvent uStar (pub j)
              rw [ha0] at this; simp at this; exact this
            have hm1 : mult x (t₁ + j.val + 1) uStar = mult x (t₁ + j.val) uStar := by
              change mult (twoPhaseStream priv pub) (t₁ + (j.val + 1)) uStar =
                mult (twoPhaseStream priv pub) (t₁ + j.val) uStar
              rw [mult_twoPhaseStream_phase2, mult_twoPhaseStream_phase2, mult_succ, hd0, add_zero]
            have hm2 : mult x' (t₁ + j.val + 1) uStar = mult x' (t₁ + j.val) uStar := by
              change mult (twoPhaseStream priv' pub) (t₁ + (j.val + 1)) uStar =
                mult (twoPhaseStream priv' pub) (t₁ + j.val) uStar
              rw [mult_twoPhaseStream_phase2, mult_twoPhaseStream_phase2, mult_succ, hd0, add_zero]
            apply hj
            unfold twoPhaseLowDelta
            have h1 := hlow_diff (t₁ + j.val + 1) (by omega)
            have h2 := hlow_diff (t₁ + j.val) (by omega)
            simp only [huH, ↓reduceIte] at h1 h2
            rw [hm1, hm2] at h1
            linarith
          calc
            (Finset.univ.filter fun j : Fin T₂ =>
                twoPhaseLowDelta mode pub w priv j ≠ twoPhaseLowDelta mode pub w priv' j).card
              ≤ (Finset.univ.filter fun j : Fin T₂ => activityEvent uStar (pub j) = 1).card :=
                Finset.card_le_card hsub_act
            _ = activity pub T₂ uStar := by
                unfold activity
                rw [Finset.card_filter]
                refine Finset.sum_congr rfl fun j _ => ?_
                simp only [j.isLt, ↓reduceIte]
                cases pub j with
                | insert v => by_cases hv : v = uStar <;> simp [activityEvent, hv]
                | delete v => by_cases hv : v = uStar <;> simp [activityEvent, hv]
                | noop => simp [activityEvent]
            _ ≤ w := hm2_le
      · -- Every dyadic interval sum differs by at most 2
        intro node
        have hlr : dyadicLeft L node ≤ dyadicRight L node := by
          unfold dyadicLeft dyadicRight
          exact Nat.mul_le_mul_right _ (Nat.le_succ _)
        unfold dyadicNodeSum
        rw [twoPhaseLowDelta_interval_sum mode pub w priv hlr,
            twoPhaseLowDelta_interval_sum mode pub w priv' hlr]
        have h1 := hlow_abs_le_one (t₁ + min (dyadicRight L node) T₂) (by omega)
        have h2 := hlow_abs_le_one (t₁ + min (dyadicLeft L node) T₂) (by omega)
        have hrearr :
            (twoPhaseLowCount mode pub w priv (t₁ + min (dyadicRight L node) T₂) -
              twoPhaseLowCount mode pub w priv (t₁ + min (dyadicLeft L node) T₂)) -
            (twoPhaseLowCount mode pub w priv' (t₁ + min (dyadicRight L node) T₂) -
              twoPhaseLowCount mode pub w priv' (t₁ + min (dyadicLeft L node) T₂)) =
            (twoPhaseLowCount mode pub w priv (t₁ + min (dyadicRight L node) T₂) -
              twoPhaseLowCount mode pub w priv' (t₁ + min (dyadicRight L node) T₂)) -
            (twoPhaseLowCount mode pub w priv (t₁ + min (dyadicLeft L node) T₂) -
              twoPhaseLowCount mode pub w priv' (t₁ + min (dyadicLeft L node) T₂)) := by ring
        rw [hrearr]
        exact (abs_sub _ _).trans (by linarith)
    linarith

/-- Public finite index set of `(u, k)` pairs queried on Phase 2 for high-activity items `u ∈ H`:
`K_H = {(u, -mult pub (j + 1) u) | u ∈ H, j ∈ Fin T₂}`. Completely independent of Phase 1. -/
def twoPhaseHighQuerySet {U : Type*} [DecidableEq U] {T₂ : ℕ}
    (pub : TurnstileStream U T₂) (w : ℕ) : Finset (U × ℤ) :=
  (twoPhaseHighSet pub w).biUnion fun u =>
    Finset.univ.image fun j : Fin T₂ => (u, -mult pub (j.val + 1) u)

/-- Subtype of queried `(u, k)` pairs for the high-activity threshold array. -/
abbrev TwoPhaseHighIdx {U : Type*} [DecidableEq U] {T₂ : ℕ}
    (pub : TurnstileStream U T₂) (w : ℕ) :=
  {p : U × ℤ // p ∈ twoPhaseHighQuerySet pub w}

/-- High-activity threshold-indicator query vector evaluated on `twoPhaseHighQuerySet pub w`. -/
def twoPhaseHighQuery {U : Type*} [DecidableEq U] {t₁ T₂ : ℕ}
    (mode : PresenceMode) (pub : TurnstileStream U T₂) (w : ℕ)
    (priv : TurnstileStream U t₁) (p : TwoPhaseHighIdx pub w) : ℝ :=
  thresholdArray mode (twoPhaseStream priv pub) t₁ p.val.1 p.val.2

/-- **Step 2 of Theorem 1: Constant `ℓ₂`-sensitivity of the high-activity threshold array**
(direct corollary of Lemma 2): squared `ℓ₂`-sensitivity is at most `2` (for both threshold and
nonzero presence), completely independent of `|U|` and the multiplicity range. -/
theorem twoPhaseHighQuery_l2_sq_le {U : Type*} [DecidableEq U] {t₁ T₂ : ℕ}
    (mode : PresenceMode) (pub : TurnstileStream U T₂) (w : ℕ)
    {priv priv' : TurnstileStream U t₁} (h : EventAddRemoveAdj priv priv') :
    ∑ p : TwoPhaseHighIdx pub w,
        (twoPhaseHighQuery mode pub w priv p - twoPhaseHighQuery mode pub w priv' p) ^ 2 ≤ 2 := by
  unfold twoPhaseHighQuery
  rw [Finset.univ_eq_attach, Finset.sum_attach (twoPhaseHighQuerySet pub w)
    (fun p => (thresholdArray mode (twoPhaseStream priv pub) t₁ p.1 p.2 -
      thresholdArray mode (twoPhaseStream priv' pub) t₁ p.1 p.2) ^ 2)]
  have h2 := lemma2_threshold_sensitivity_addRemove mode (twoPhaseStream_privatePhaseAdj h pub).1
    t₁ (twoPhaseHighQuerySet pub w)
  cases mode with
  | threshold => exact h2.trans (by norm_num)
  | nonzero => exact h2

/-- The exact slice of `|H|` distinct queried entries summed at Phase-2 step `j : Fin T₂`. -/
def twoPhaseHighSlice {U : Type*} [DecidableEq U] {T₂ : ℕ}
    (pub : TurnstileStream U T₂) (w : ℕ) (j : Fin T₂) : Finset (TwoPhaseHighIdx pub w) :=
  (twoPhaseHighSet pub w).attach.image fun u =>
    ⟨(u.val, -mult pub (j.val + 1) u.val), by
      unfold twoPhaseHighQuerySet
      refine Finset.mem_biUnion.mpr ⟨u.val, u.property, ?_⟩
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩

lemma twoPhaseHighSlice_card {U : Type*} [DecidableEq U] {T₂ : ℕ}
    (pub : TurnstileStream U T₂) (w : ℕ) (j : Fin T₂) :
    (twoPhaseHighSlice pub w j).card = (twoPhaseHighSet pub w).card := by
  unfold twoPhaseHighSlice
  rw [Finset.card_image_of_injective]
  · exact Finset.card_attach
  · intro u₁ u₂ h
    have h1 := congrArg (fun p => p.val.1) h
    exact Subtype.ext h1

/-- Exact Phase-2 high-activity reconstruction identity:
`∑ p ∈ twoPhaseHighSlice pub w j, twoPhaseHighQuery mode pub w priv p = D_{t₁ + j + 1}^H(x)`. -/
lemma sum_twoPhaseHighSlice_eq {U : Type*} [DecidableEq U] {t₁ T₂ : ℕ}
    (mode : PresenceMode) (pub : TurnstileStream U T₂) (w : ℕ)
    (priv : TurnstileStream U t₁) (j : Fin T₂) :
    ∑ p ∈ twoPhaseHighSlice pub w j, twoPhaseHighQuery mode pub w priv p =
      twoPhaseHighCount mode pub w priv (t₁ + j.val + 1) := by
  unfold twoPhaseHighSlice twoPhaseHighCount twoPhaseHighQuery
  rw [Finset.sum_image (by
    intro u₁ _ u₂ _ h
    exact Subtype.ext (congrArg (fun p => p.val.1) h))]
  rw [← Finset.sum_attach (twoPhaseHighSet pub w)]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hdiff : mult (twoPhaseStream priv pub) (t₁ + j.val + 1) u.val -
      mult (twoPhaseStream priv pub) t₁ u.val = mult pub (j.val + 1) u.val := by
    have h1 := mult_twoPhaseStream_phase2 priv pub (j.val + 1) u.val
    have h2 := mult_twoPhaseStream_phase1 priv pub u.val
    rw [show t₁ + j.val + 1 = t₁ + (j.val + 1) by omega, h1, h2]
    ring
  dsimp only
  rw [← hdiff]
  exact (phase2_presence_eq_thresholdArray mode (twoPhaseStream priv pub) t₁ (t₁ + j.val + 1) u.val).symm

/-- Balancing threshold `w = ⌈√T / (L + 1)⌉` for Theorem 1 (`L = Nat.clog 2 T`). -/
noncomputable def twoPhaseThreshold (T : ℕ) : ℕ :=
  Nat.ceil (Real.sqrt (T : ℝ) / ((Nat.clog 2 T + 1 : ℕ) : ℝ))

/-- Low-activity Gaussian variance for Theorem 1 at `(ε/2, δ/2)`-DP. -/
noncomputable def twoPhaseVarLow (T : ℕ) (ε δ : ℝ) : ℝ≥0 :=
  Real.toNNReal
    (8 * (1 + 4 * (twoPhaseThreshold T : ℝ) * ((Nat.clog 2 T + 1 : ℕ) : ℝ)) *
      Real.log (2 / δ) / (ε / 2) ^ 2)

/-- High-activity Gaussian variance for Theorem 1 at `(ε/2, δ/2)`-DP (independent of `|U|` and
multiplicity range, by Lemma 2). -/
noncomputable def twoPhaseVarHigh (ε δ : ℝ) : ℝ≥0 :=
  Real.toNNReal (8 * 2 * Real.log (2 / δ) / (ε / 2) ^ 2)

/-- Reconstruction map from `(ωL, ωH)` to Phase-2 distinct-count estimates `Fin T₂ → ℝ`. -/
def twoPhaseReconstruct {U : Type*} [DecidableEq U] {T₂ : ℕ}
    (pub : TurnstileStream U T₂) (w L : ℕ)
    (p : (Unit ⊕ DyadicNode L → ℝ) × (TwoPhaseHighIdx pub w → ℝ)) : Fin T₂ → ℝ :=
  fun j =>
    (p.1 (Sum.inl ()) + ∑ node ∈ dyadicPrefixNodes L (j.val + 1), p.1 (Sum.inr node)) +
      ∑ q ∈ twoPhaseHighSlice pub w j, p.2 q

lemma measurable_twoPhaseReconstruct {U : Type*} [DecidableEq U] {T₂ : ℕ}
    (pub : TurnstileStream U T₂) (w L : ℕ) :
    Measurable (twoPhaseReconstruct pub w L) := by
  rw [measurable_pi_iff]
  intro j
  refine (((measurable_pi_apply (Sum.inl ())).comp measurable_fst).add
    (Finset.measurable_sum _ fun node _ =>
      (measurable_pi_apply (Sum.inr node)).comp measurable_fst)).add
    (Finset.measurable_sum _ fun q _ => (measurable_pi_apply q).comp measurable_snd)

/-- **The Universal Two-Phase Mechanism (`twoPhaseMech`)** of Theorem 1:
independently runs the low-activity Gaussian Binary Tree (`twoPhaseLowQuery`) and the high-activity
noisy threshold-indicator array (`twoPhaseHighQuery`), then sums their Phase-2 estimates.

Note: This mechanism is **offline** in the fixed oblivious public Phase-2 stream `pub` (it reads
`pub` in advance to partition low- and high-activity items). The online variant without advance
knowledge of Phase 2 (Remark B.2 in the paper) is not formalized here. -/
noncomputable def twoPhaseMech {U : Type*} [DecidableEq U] {t₁ T₂ : ℕ}
    (mode : PresenceMode) (pub : TurnstileStream U T₂) (ε δ : ℝ)
    (priv : TurnstileStream U t₁) : Measure (Fin T₂ → ℝ) :=
  let T := t₁ + T₂
  let L := Nat.clog 2 T
  let w := twoPhaseThreshold T
  let mL := gaussianVecMech (twoPhaseLowQuery mode pub w L) (twoPhaseVarLow T ε δ) priv
  let mH := gaussianVecMech (twoPhaseHighQuery mode pub w) (twoPhaseVarHigh ε δ) priv
  (mL.prod mH).map (twoPhaseReconstruct pub w L)

instance instIsProbabilityMeasureTwoPhaseMech {U : Type*} [DecidableEq U] {t₁ T₂ : ℕ}
    (mode : PresenceMode) (pub : TurnstileStream U T₂) (ε δ : ℝ)
    (priv : TurnstileStream U t₁) :
    IsProbabilityMeasure (twoPhaseMech mode pub ε δ priv) :=
  ⟨by
    unfold twoPhaseMech
    rw [Measure.map_apply (measurable_twoPhaseReconstruct pub _ _) MeasurableSet.univ]
    simp⟩

/-- Elementary integer growth bound: `(m + 2)² ≤ 16 * 2^m` for all `m : ℕ`. -/
private lemma sq_add_two_le_sixteen_mul_two_pow (m : ℕ) : (m + 2) ^ 2 ≤ 16 * 2 ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    cases m with
    | zero => norm_num
    | succ m' =>
      have h1 : (m' + 1 + 1 + 2) ^ 2 ≤ 2 * (m' + 1 + 2) ^ 2 := by
        zify; nlinarith [Nat.cast_nonneg (α := ℤ) m']
      calc
        (m' + 1 + 1 + 2) ^ 2 ≤ 2 * (m' + 1 + 2) ^ 2 := h1
        _ ≤ 2 * (16 * 2 ^ (m' + 1)) := Nat.mul_le_mul_left 2 ih
        _ = 16 * 2 ^ (m' + 1 + 1) := by rw [pow_succ]; ring

/-- For every `T ≥ 2`, `Nat.clog 2 T + 1 ≤ 4 * √T` (so `w = ⌈√T / (L + 1)⌉` balances both
terms at `O(T^(1/4) √(L + 1))`). -/
lemma clog_add_one_le_four_sqrt {T : ℕ} (hT : 2 ≤ T) :
    ((Nat.clog 2 T + 1 : ℕ) : ℝ) ≤ 4 * Real.sqrt (T : ℝ) := by
  set L := Nat.clog 2 T
  have hL1 : 1 ≤ L := by
    have : 0 < Nat.clog 2 T := (Nat.lt_clog_iff_pow_lt (by norm_num)).mpr (by omega)
    omega
  have hpow : 2 ^ (L - 1) < T :=
    (Nat.lt_clog_iff_pow_lt (by norm_num)).mp (by omega)
  have hnat : (L + 1) ^ 2 ≤ 16 * T := by
    have hsq := sq_add_two_le_sixteen_mul_two_pow (L - 1)
    have hL_eq : L - 1 + 2 = L + 1 := by omega
    rw [hL_eq] at hsq
    exact hsq.trans (Nat.mul_le_mul_left 16 hpow.le)
  have hreal : ((L + 1 : ℕ) : ℝ) ^ 2 ≤ (4 * Real.sqrt (T : ℝ)) ^ 2 := by
    have hT0 : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
    calc
      ((L + 1 : ℕ) : ℝ) ^ 2 = (((L + 1) ^ 2 : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ ((16 * T : ℕ) : ℝ) := Nat.cast_le.mpr hnat
      _ = 16 * (T : ℝ) := by push_cast; rfl
      _ = (4 * Real.sqrt (T : ℝ)) ^ 2 := by rw [mul_pow, Real.sq_sqrt hT0]; ring
  nlinarith [Real.sqrt_nonneg (T : ℝ)]

/-- **Theorem 1 (Part 1 — Privacy)**:
For every `T = t₁ + T₂ ≥ 2`, `ε ∈ (0, 1]`, `δ ∈ (0, 1/2)`, and any oblivious public Phase-2 stream
`pub`, `twoPhaseMech` is `ProbApproxDP` at `(ε, δ)` with respect to private-phase event-level
add/remove adjacency `EventAddRemoveAdj` on `TurnstileStream U t₁`. -/
theorem theorem1_twoPhase_privacy {U : Type*} [DecidableEq U] (t₁ : ℕ) {T₂ : ℕ}
    (mode : PresenceMode) (pub : TurnstileStream U T₂)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ProbApproxDP (twoPhaseMech (t₁ := t₁) mode pub ε δ) EventAddRemoveAdj ε δ := by
  set T := t₁ + T₂
  set L := Nat.clog 2 T
  set w := twoPhaseThreshold T
  have hlog_pos : 0 < Real.log (2 / δ) :=
    Real.log_pos ((one_lt_div hδ0).mpr (by linarith))
  have hε2_0 : 0 < ε / 2 := by linarith
  have hε2_1 : ε / 2 ≤ 1 := by linarith
  have hδ2_0 : 0 < δ / 2 := by linarith
  have hδ2_1 : δ / 2 < 1 / 2 := by linarith
  have h1div : 1 / (δ / 2) = 2 / δ := by field_simp
  -- Low-activity component is (ε/2, δ/2)-ProbApproxDP
  have hΔL_pos : 0 < 1 + 4 * (w : ℝ) * ((L + 1 : ℕ) : ℝ) := by positivity
  have hvL_val : (twoPhaseVarLow T ε δ : ℝ) =
      8 * (1 + 4 * (w : ℝ) * ((L + 1 : ℕ) : ℝ)) * Real.log (2 / δ) / (ε / 2) ^ 2 := by
    unfold twoPhaseVarLow
    exact Real.coe_toNNReal _ (by positivity)
  have hvL_ne : twoPhaseVarLow T ε δ ≠ 0 := by
    intro h0
    have hval : (twoPhaseVarLow T ε δ : ℝ) = 0 := congrArg NNReal.toReal h0
    rw [hvL_val] at hval
    have hpos : 0 < 8 * (1 + 4 * (w : ℝ) * ((L + 1 : ℕ) : ℝ)) * Real.log (2 / δ) / (ε / 2) ^ 2 := by
      positivity
    linarith
  have hdpL : ProbApproxDP
      (gaussianVecMech (twoPhaseLowQuery (t₁ := t₁) mode pub w L) (twoPhaseVarLow T ε δ))
      EventAddRemoveAdj (ε / 2) (δ / 2) := by
    refine gaussianVecMech_probApproxDP (Δ := Real.sqrt (1 + 4 * (w : ℝ) * ((L + 1 : ℕ) : ℝ)))
      (Real.sqrt_nonneg _) hε2_0 hε2_1 hδ2_0 hδ2_1 ?_ hvL_ne ?_
    · intro priv priv' h
      rw [Real.sq_sqrt hΔL_pos.le]
      exact twoPhaseLowQuery_l2_sq_le mode pub w L h
    · rw [Real.sq_sqrt hΔL_pos.le, h1div, hvL_val]
  -- High-activity component is (ε/2, δ/2)-ProbApproxDP (by Lemma 2!)
  have hvH_val : (twoPhaseVarHigh ε δ : ℝ) = 8 * 2 * Real.log (2 / δ) / (ε / 2) ^ 2 := by
    unfold twoPhaseVarHigh
    exact Real.coe_toNNReal _ (by positivity)
  have hvH_ne : twoPhaseVarHigh ε δ ≠ 0 := by
    intro h0
    have hval : (twoPhaseVarHigh ε δ : ℝ) = 0 := congrArg NNReal.toReal h0
    rw [hvH_val] at hval
    have hpos : 0 < 8 * 2 * Real.log (2 / δ) / (ε / 2) ^ 2 := by positivity
    linarith
  have hdpH : ProbApproxDP
      (gaussianVecMech (twoPhaseHighQuery (t₁ := t₁) mode pub w) (twoPhaseVarHigh ε δ))
      EventAddRemoveAdj (ε / 2) (δ / 2) := by
    refine gaussianVecMech_probApproxDP (Δ := Real.sqrt 2)
      (Real.sqrt_nonneg _) hε2_0 hε2_1 hδ2_0 hδ2_1 ?_ hvH_ne ?_
    · intro priv priv' h
      rw [Real.sq_sqrt (by norm_num)]
      exact twoPhaseHighQuery_l2_sq_le mode pub w h
    · rw [Real.sq_sqrt (by norm_num), h1div, hvH_val]
  -- Product composition + post-processing map via DPTheory
  refine ⟨fun priv => inferInstance, hε0.le, hδ0.le, ?_⟩
  have hprod := ApproxDP.prod_comp hδ2_0.le hδ2_0.le hdpL.2.2.2 hdpH.2.2.2
  have hmap := hprod.postprocess_map (measurable_twoPhaseReconstruct pub w L)
  rw [add_halves, add_halves] at hmap
  exact hmap

/-- **Theorem 1 (Universal Two-Phase `T^(1/4)` Barrier — Privacy + Explicit Accuracy)**:
For any total length `T = t₁ + T₂ ≥ 2`, `ε ∈ (0, 1]`, `δ ∈ (0, 1/2)`, `β ∈ (0, 1)`, any universe
`U`, any presence mode (`threshold` or `nonzero`), and any fixed oblivious public Phase-2 stream
`pub : TurnstileStream U T₂`:
1. `twoPhaseMech mode pub ε δ` is event-level `ProbApproxDP` at `(ε, δ)` with respect to private-phase
   add/remove adjacency; and
2. For every private Phase-1 stream `priv`, the Phase-2 additive error satisfies, with probability
   at least `1 - β`,
   `∀ j : Fin T₂, |D̂_j - D_{t₁ + j + 1}(x)| ≤ 128 * T^(1/4) * √(Nat.clog 2 T + 1) * √(log (2/δ) * log (4*T/β)) / ε`.

Note: `twoPhaseMech` reads the oblivious public stream `pub` in advance (offline in `pub`); the
online variant of Remark B.2 is not formalized. See `theorem1_twoPhase_barrier_replace` for the
replacement-adjacency counterpart. -/
theorem theorem1_twoPhase_barrier {U : Type*} [DecidableEq U] {t₁ T₂ : ℕ}
    (hT : 2 ≤ t₁ + T₂) (mode : PresenceMode) (pub : TurnstileStream U T₂)
    {ε δ β : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ProbApproxDP (twoPhaseMech (t₁ := t₁) mode pub ε δ) EventAddRemoveAdj ε δ ∧
    ∀ priv : TurnstileStream U t₁,
      twoPhaseMech mode pub ε δ priv
        {f : Fin T₂ → ℝ |
          ∃ j : Fin T₂,
            128 * ((t₁ + T₂ : ℕ) : ℝ) ^ ((1 : ℝ) / 4) *
                Real.sqrt ((Nat.clog 2 (t₁ + T₂) + 1 : ℕ) : ℝ) *
                Real.sqrt (Real.log (2 / δ) * Real.log (4 * ((t₁ + T₂ : ℕ) : ℝ) / β)) / ε <
              |f j - (distinctCount mode (twoPhaseStream priv pub) (t₁ + j.val + 1) : ℝ)|} ≤
        ENNReal.ofReal β := by
  refine ⟨theorem1_twoPhase_privacy t₁ mode pub hε0 hε1 hδ0 hδ1, fun priv => ?_⟩
  set T := t₁ + T₂
  set L := Nat.clog 2 T
  set w := twoPhaseThreshold T
  set mL := gaussianVecMech (twoPhaseLowQuery mode pub w L) (twoPhaseVarLow T ε δ) priv
  set mH := gaussianVecMech (twoPhaseHighQuery mode pub w) (twoPhaseVarHigh ε δ) priv
  have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
  have hT_ge2 : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hL1_pos : (0 : ℝ) < ((L + 1 : ℕ) : ℝ) := by positivity
  have hL1_ge2 : (2 : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by
    have hL_ge1 : 1 ≤ L := by
      have : 0 < L := (Nat.lt_clog_iff_pow_lt (by norm_num)).mpr (by omega)
      omega
    exact_mod_cast (show 2 ≤ L + 1 by omega)
  have hlogδ_pos : 0 < Real.log (2 / δ) :=
    Real.log_pos ((one_lt_div hδ0).mpr (by linarith))
  have hlogβ_pos : 0 < Real.log (4 * (T : ℝ) / β) :=
    Real.log_pos ((one_lt_div hβ0).mpr (by linarith))
  -- Bounds on w = ⌈√T / (L + 1)⌉
  have hw_ge : Real.sqrt (T : ℝ) / ((L + 1 : ℕ) : ℝ) ≤ (w : ℝ) := Nat.le_ceil _
  have hw_pos : (0 : ℝ) < (w : ℝ) := lt_of_lt_of_le (by positivity) hw_ge
  have hw_ge1 : (1 : ℝ) ≤ (w : ℝ) := by
    have h1 : 1 ≤ w := Nat.ceil_pos.mpr (by positivity)
    exact_mod_cast h1
  have hw_le : (w : ℝ) ≤ 5 * Real.sqrt (T : ℝ) / ((L + 1 : ℕ) : ℝ) := by
    have hlt : (w : ℝ) < Real.sqrt (T : ℝ) / ((L + 1 : ℕ) : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h1le : (1 : ℝ) ≤ 4 * Real.sqrt (T : ℝ) / ((L + 1 : ℕ) : ℝ) := by
      rw [one_le_div hL1_pos]
      exact clog_add_one_le_four_sqrt hT
    have hadd : Real.sqrt (T : ℝ) / ((L + 1 : ℕ) : ℝ) +
        4 * Real.sqrt (T : ℝ) / ((L + 1 : ℕ) : ℝ) =
        5 * Real.sqrt (T : ℝ) / ((L + 1 : ℕ) : ℝ) := by ring
    linarith
  -- Variance identities
  have hvL_val : (twoPhaseVarLow T ε δ : ℝ) =
      8 * (1 + 4 * (w : ℝ) * ((L + 1 : ℕ) : ℝ)) * Real.log (2 / δ) / (ε / 2) ^ 2 :=
    Real.coe_toNNReal _ (by positivity)
  have hvH_val : (twoPhaseVarHigh ε δ : ℝ) = 8 * 2 * Real.log (2 / δ) / (ε / 2) ^ 2 :=
    Real.coe_toNNReal _ (by positivity)
  have hvL_pos : 0 < (twoPhaseVarLow T ε δ : ℝ) := by rw [hvL_val]; positivity
  have hvH_pos : 0 < (twoPhaseVarHigh ε δ : ℝ) := by rw [hvH_val]; positivity
  -- Define component error thresholds E_L and E_H
  set E_L : ℝ := Real.sqrt (2 * ((L + 2 : ℕ) : ℝ) * (twoPhaseVarLow T ε δ : ℝ) *
      Real.log (4 * (T : ℝ) / β))
  set E_H : ℝ := Real.sqrt (2 * (((twoPhaseHighSet pub w).card : ℝ) + 1) *
      (twoPhaseVarHigh ε δ : ℝ) * Real.log (4 * (T : ℝ) / β))
  set E_tot : ℝ := 128 * (T : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt ((L + 1 : ℕ) : ℝ) *
      Real.sqrt (Real.log (2 / δ) * Real.log (4 * (T : ℝ) / β)) / ε
  have hEL_nn : 0 ≤ E_L := Real.sqrt_nonneg _
  have hEH_nn : 0 ≤ E_H := Real.sqrt_nonneg _
  -- Step A: Show E_L + E_H ≤ E_tot via clean algebraic bounds!
  have hT_quarter : Real.sqrt (Real.sqrt (T : ℝ)) = (T : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hT_pos.le]
    norm_num
  have hEL_bound : E_L ≤ 64 * (T : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt ((L + 1 : ℕ) : ℝ) *
      Real.sqrt (Real.log (2 / δ) * Real.log (4 * (T : ℝ) / β)) / ε := by
    have hinner :
        2 * ((L + 2 : ℕ) : ℝ) * (twoPhaseVarLow T ε δ : ℝ) * Real.log (4 * (T : ℝ) / β) ≤
          (64 * (T : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt ((L + 1 : ℕ) : ℝ) *
            Real.sqrt (Real.log (2 / δ) * Real.log (4 * (T : ℝ) / β)) / ε) ^ 2 := by
      have hL2 : ((L + 2 : ℕ) : ℝ) ≤ 2 * ((L + 1 : ℕ) : ℝ) := by push_cast; linarith
      have h14w : 1 + 4 * (w : ℝ) * ((L + 1 : ℕ) : ℝ) ≤ 25 * Real.sqrt (T : ℝ) := by
        have hwl : (w : ℝ) * ((L + 1 : ℕ) : ℝ) ≤ 5 * Real.sqrt (T : ℝ) := by
          have := (le_div_iff₀ hL1_pos).mp hw_le
          linarith
        have h1sq : (1 : ℝ) ≤ Real.sqrt (T : ℝ) := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
        linarith
      have hrhs_sq :
          (64 * (T : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt ((L + 1 : ℕ) : ℝ) *
            Real.sqrt (Real.log (2 / δ) * Real.log (4 * (T : ℝ) / β)) / ε) ^ 2 =
          4096 * Real.sqrt (T : ℝ) * ((L + 1 : ℕ) : ℝ) *
            (Real.log (2 / δ) * Real.log (4 * (T : ℝ) / β)) / ε ^ 2 := by
        rw [div_pow, mul_pow, mul_pow, mul_pow,
            ← hT_quarter, Real.sq_sqrt (Real.sqrt_nonneg _),
            Real.sq_sqrt hL1_pos.le,
            Real.sq_sqrt (mul_nonneg hlogδ_pos.le hlogβ_pos.le)]
        ring
      rw [hrhs_sq, hvL_val]
      have hlhs_eq :
          2 * ((L + 2 : ℕ) : ℝ) *
              (8 * (1 + 4 * (w : ℝ) * ((L + 1 : ℕ) : ℝ)) * Real.log (2 / δ) / (ε / 2) ^ 2) *
              Real.log (4 * (T : ℝ) / β) =
          64 * ((L + 2 : ℕ) : ℝ) * (1 + 4 * (w : ℝ) * ((L + 1 : ℕ) : ℝ)) *
              (Real.log (2 / δ) * Real.log (4 * (T : ℝ) / β)) / ε ^ 2 := by
        field_simp [hε0.ne']
        ring
      rw [hlhs_eq]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg ε)
      have hprod : ((L + 2 : ℕ) : ℝ) * (1 + 4 * (w : ℝ) * ((L + 1 : ℕ) : ℝ)) ≤
          2 * ((L + 1 : ℕ) : ℝ) * (25 * Real.sqrt (T : ℝ)) :=
        mul_le_mul hL2 h14w (by positivity) (by positivity)
      have hconst : 64 * (((L + 2 : ℕ) : ℝ) * (1 + 4 * (w : ℝ) * ((L + 1 : ℕ) : ℝ))) ≤
          4096 * (Real.sqrt (T : ℝ) * ((L + 1 : ℕ) : ℝ)) := by
        have hnn : 0 ≤ Real.sqrt (T : ℝ) * ((L + 1 : ℕ) : ℝ) := by positivity
        nlinarith
      have hlog_nn : 0 ≤ Real.log (2 / δ) * Real.log (4 * (T : ℝ) / β) := by positivity
      calc
        64 * ((L + 2 : ℕ) : ℝ) * (1 + 4 * (w : ℝ) * ((L + 1 : ℕ) : ℝ)) *
            (Real.log (2 / δ) * Real.log (4 * (T : ℝ) / β))
          = (64 * (((L + 2 : ℕ) : ℝ) * (1 + 4 * (w : ℝ) * ((L + 1 : ℕ) : ℝ)))) *
              (Real.log (2 / δ) * Real.log (4 * (T : ℝ) / β)) := by ring
        _ ≤ (4096 * (Real.sqrt (T : ℝ) * ((L + 1 : ℕ) : ℝ))) *
              (Real.log (2 / δ) * Real.log (4 * (T : ℝ) / β)) :=
            mul_le_mul_of_nonneg_right hconst hlog_nn
        _ = 4096 * Real.sqrt (T : ℝ) * ((L + 1 : ℕ) : ℝ) *
              (Real.log (2 / δ) * Real.log (4 * (T : ℝ) / β)) := by ring
    exact (Real.sqrt_le_sqrt hinner).trans_eq (Real.sqrt_sq (by positivity))
  have hEH_bound : E_H ≤ 64 * (T : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt ((L + 1 : ℕ) : ℝ) *
      Real.sqrt (Real.log (2 / δ) * Real.log (4 * (T : ℝ) / β)) / ε := by
    have hH_le : ((twoPhaseHighSet pub w).card : ℝ) ≤ Real.sqrt (T : ℝ) * ((L + 1 : ℕ) : ℝ) := by
      have hcm := twoPhaseHighSet_card_mul_le pub w
      have hle_T : ((twoPhaseHighSet pub w).card : ℝ) * (w : ℝ) ≤ (T : ℝ) := by
        have h1 : (twoPhaseHighSet pub w).card * w ≤ T := by
          calc
            (twoPhaseHighSet pub w).card * w ≤ (twoPhaseHighSet pub w).card * (w + 1) :=
              Nat.mul_le_mul_left _ (Nat.le_succ w)
            _ ≤ T₂ := hcm
            _ ≤ T := Nat.le_add_left T₂ t₁
        exact_mod_cast h1
      have hdiv : ((twoPhaseHighSet pub w).card : ℝ) ≤ (T : ℝ) / (w : ℝ) :=
        (le_div_iff₀ hw_pos).mpr hle_T
      refine hdiv.trans ?_
      rw [div_le_iff₀ hw_pos]
      have hmul := (div_le_iff₀ hL1_pos).mp hw_ge
      calc
        (T : ℝ) = Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ) := (Real.mul_self_sqrt hT_pos.le).symm
        _ ≤ Real.sqrt (T : ℝ) * ((w : ℝ) * ((L + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hmul (Real.sqrt_nonneg _)
        _ = Real.sqrt (T : ℝ) * ((L + 1 : ℕ) : ℝ) * (w : ℝ) := by ring
    have hH1_le : ((twoPhaseHighSet pub w).card : ℝ) + 1 ≤
        2 * Real.sqrt (T : ℝ) * ((L + 1 : ℕ) : ℝ) := by
      have h1le : (1 : ℝ) ≤ Real.sqrt (T : ℝ) * ((L + 1 : ℕ) : ℝ) := by
        have hsq1 : (1 : ℝ) ≤ Real.sqrt (T : ℝ) := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
        nlinarith
      linarith
    have hinner :
        2 * (((twoPhaseHighSet pub w).card : ℝ) + 1) * (twoPhaseVarHigh ε δ : ℝ) *
            Real.log (4 * (T : ℝ) / β) ≤
          (64 * (T : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt ((L + 1 : ℕ) : ℝ) *
            Real.sqrt (Real.log (2 / δ) * Real.log (4 * (T : ℝ) / β)) / ε) ^ 2 := by
      have hrhs_sq :
          (64 * (T : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt ((L + 1 : ℕ) : ℝ) *
            Real.sqrt (Real.log (2 / δ) * Real.log (4 * (T : ℝ) / β)) / ε) ^ 2 =
          4096 * Real.sqrt (T : ℝ) * ((L + 1 : ℕ) : ℝ) *
            (Real.log (2 / δ) * Real.log (4 * (T : ℝ) / β)) / ε ^ 2 := by
        rw [div_pow, mul_pow, mul_pow, mul_pow,
            ← hT_quarter, Real.sq_sqrt (Real.sqrt_nonneg _),
            Real.sq_sqrt hL1_pos.le,
            Real.sq_sqrt (mul_nonneg hlogδ_pos.le hlogβ_pos.le)]
        ring
      rw [hrhs_sq, hvH_val]
      have hlhs_eq :
          2 * (((twoPhaseHighSet pub w).card : ℝ) + 1) *
              (8 * 2 * Real.log (2 / δ) / (ε / 2) ^ 2) * Real.log (4 * (T : ℝ) / β) =
          128 * (((twoPhaseHighSet pub w).card : ℝ) + 1) *
              (Real.log (2 / δ) * Real.log (4 * (T : ℝ) / β)) / ε ^ 2 := by
        field_simp [hε0.ne']
        ring
      rw [hlhs_eq]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg ε)
      have hlog_nn : 0 ≤ Real.log (2 / δ) * Real.log (4 * (T : ℝ) / β) := by positivity
      have hconst : 128 * (((twoPhaseHighSet pub w).card : ℝ) + 1) ≤
          4096 * (Real.sqrt (T : ℝ) * ((L + 1 : ℕ) : ℝ)) := by nlinarith
      calc
        128 * (((twoPhaseHighSet pub w).card : ℝ) + 1) *
            (Real.log (2 / δ) * Real.log (4 * (T : ℝ) / β))
          ≤ (4096 * (Real.sqrt (T : ℝ) * ((L + 1 : ℕ) : ℝ))) *
              (Real.log (2 / δ) * Real.log (4 * (T : ℝ) / β)) :=
            mul_le_mul_of_nonneg_right hconst hlog_nn
        _ = 4096 * Real.sqrt (T : ℝ) * ((L + 1 : ℕ) : ℝ) *
              (Real.log (2 / δ) * Real.log (4 * (T : ℝ) / β)) := by ring
    exact (Real.sqrt_le_sqrt hinner).trans_eq (Real.sqrt_sq (by positivity))
  have hsum_E : E_L + E_H ≤ E_tot := by
    have hadd :
        64 * (T : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt ((L + 1 : ℕ) : ℝ) *
            Real.sqrt (Real.log (2 / δ) * Real.log (4 * (T : ℝ) / β)) / ε +
          64 * (T : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt ((L + 1 : ℕ) : ℝ) *
            Real.sqrt (Real.log (2 / δ) * Real.log (4 * (T : ℝ) / β)) / ε = E_tot := by
      dsimp only [E_tot]; ring
    linarith
  -- Step B: Split the failure event into low-activity failure (≤ β/2) and high-activity failure (≤ β/2)
  let badL : Set (Unit ⊕ DyadicNode L → ℝ) :=
    {ωL | ∃ j : Fin T₂, E_L < |(ωL (Sum.inl ()) +
      ∑ node ∈ dyadicPrefixNodes L (j.val + 1), ωL (Sum.inr node)) -
      twoPhaseLowCount mode pub w priv (t₁ + j.val + 1)|}
  let badH : Set (TwoPhaseHighIdx pub w → ℝ) :=
    {ωH | ∃ j : Fin T₂, E_H < |(∑ q ∈ twoPhaseHighSlice pub w j, ωH q) -
      twoPhaseHighCount mode pub w priv (t₁ + j.val + 1)|}
  have hbad_meas : MeasurableSet
      {f : Fin T₂ → ℝ | ∃ j : Fin T₂, E_tot <
        |f j - (distinctCount mode (twoPhaseStream priv pub) (t₁ + j.val + 1) : ℝ)|} := by
    rw [Set.ofPred_exists]
    refine MeasurableSet.iUnion fun j => ?_
    exact measurableSet_lt measurable_const
      (continuous_abs.measurable.comp ((measurable_pi_apply j).sub measurable_const))
  have hpre_sub :
      twoPhaseReconstruct pub w L ⁻¹'
        {f : Fin T₂ → ℝ | ∃ j : Fin T₂, E_tot <
          |f j - (distinctCount mode (twoPhaseStream priv pub) (t₁ + j.val + 1) : ℝ)|} ⊆
      (badL ×ˢ Set.univ) ∪ (Set.univ ×ˢ badH) := by
    rintro ⟨ωL, ωH⟩ hmem
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hmem
    rcases hmem with ⟨j, hj⟩
    by_contra hnot
    simp only [Set.mem_union, Set.mem_prod, Set.mem_univ, and_true, true_and, not_or] at hnot
    have hL_le : |(ωL (Sum.inl ()) + ∑ node ∈ dyadicPrefixNodes L (j.val + 1), ωL (Sum.inr node)) -
        twoPhaseLowCount mode pub w priv (t₁ + j.val + 1)| ≤ E_L := by
      by_contra hgt; exact hnot.1 ⟨j, not_le.mp hgt⟩
    have hH_le : |(∑ q ∈ twoPhaseHighSlice pub w j, ωH q) -
        twoPhaseHighCount mode pub w priv (t₁ + j.val + 1)| ≤ E_H := by
      by_contra hgt; exact hnot.2 ⟨j, not_le.mp hgt⟩
    have htri : |twoPhaseReconstruct pub w L (ωL, ωH) j -
        (distinctCount mode (twoPhaseStream priv pub) (t₁ + j.val + 1) : ℝ)| ≤ E_L + E_H := by
      unfold twoPhaseReconstruct
      rw [twoPhase_count_decomp mode pub w priv (t₁ + j.val + 1)]
      have hrearr :
          ((ωL (Sum.inl ()) + ∑ node ∈ dyadicPrefixNodes L (j.val + 1), ωL (Sum.inr node)) +
            ∑ q ∈ twoPhaseHighSlice pub w j, ωH q) -
          (twoPhaseLowCount mode pub w priv (t₁ + j.val + 1) +
            twoPhaseHighCount mode pub w priv (t₁ + j.val + 1)) =
          ((ωL (Sum.inl ()) + ∑ node ∈ dyadicPrefixNodes L (j.val + 1), ωL (Sum.inr node)) -
            twoPhaseLowCount mode pub w priv (t₁ + j.val + 1)) +
          ((∑ q ∈ twoPhaseHighSlice pub w j, ωH q) -
            twoPhaseHighCount mode pub w priv (t₁ + j.val + 1)) := by ring
      rw [hrearr]
      exact (abs_add_le _ _).trans (add_le_add hL_le hH_le)
    linarith
  -- Bound mL badL ≤ β / 2
  have hmL_bad : mL badL ≤ ENNReal.ofReal (β / 2) := by
    have hT₂L : T₂ ≤ 2 ^ L := (Nat.le_add_left T₂ t₁).trans (Nat.le_pow_clog (by norm_num) T)
    let sliceL : Fin T₂ → Finset (Unit ⊕ DyadicNode L) := fun j =>
      insert (Sum.inl ()) ((dyadicPrefixNodes L (j.val + 1)).image Sum.inr)
    have hsubL : badL ⊆ ⋃ j : Fin T₂,
        {ωL | E_L ≤ |∑ idx ∈ sliceL j, (ωL idx - twoPhaseLowQuery mode pub w L priv idx)|} := by
      intro ωL hωL
      rcases hωL with ⟨j, hj⟩
      refine Set.mem_iUnion.mpr ⟨j, ?_⟩
      simp only [Set.mem_ofPred_eq]
      have hnotmem : Sum.inl () ∉ (dyadicPrefixNodes L (j.val + 1)).image (Sum.inr : DyadicNode L → Unit ⊕ DyadicNode L) := by
        simp
      have heq_sum :
          ∑ idx ∈ sliceL j, (ωL idx - twoPhaseLowQuery mode pub w L priv idx) =
            (ωL (Sum.inl ()) + ∑ node ∈ dyadicPrefixNodes L (j.val + 1), ωL (Sum.inr node)) -
            twoPhaseLowCount mode pub w priv (t₁ + j.val + 1) := by
        dsimp only [sliceL]
        rw [Finset.sum_insert hnotmem, Finset.sum_image (by intro a _ b _ h; exact Sum.inr.inj h)]
        dsimp only [twoPhaseLowQuery]
        rw [Finset.sum_sub_distrib,
            sum_dyadicPrefixNodes_eq_prefixSum hT₂L (twoPhaseLowDelta mode pub w priv) (Nat.succ_le_of_lt j.isLt)]
        have hpref := twoPhaseLowDelta_prefix_sum mode pub w priv (j.val + 1) (Nat.succ_le_of_lt j.isLt)
        rw [show t₁ + j.val + 1 = t₁ + (j.val + 1) by omega]
        linarith
      rw [heq_sum]
      exact hj.le
    calc
      mL badL ≤ mL (⋃ j : Fin T₂,
            {ωL | E_L ≤ |∑ idx ∈ sliceL j, (ωL idx - twoPhaseLowQuery mode pub w L priv idx)|}) :=
          measure_mono hsubL
      _ ≤ ∑ j : Fin T₂, mL
            {ωL | E_L ≤ |∑ idx ∈ sliceL j, (ωL idx - twoPhaseLowQuery mode pub w L priv idx)|} :=
          measure_iUnion_fintype_le _ _
      _ ≤ ∑ _j : Fin T₂, ENNReal.ofReal (β / (2 * (T : ℝ))) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have htail := gaussianVecMech_subset_sum_tail
            (twoPhaseLowQuery mode pub w L) (twoPhaseVarLow T ε δ) priv (sliceL j) hEL_nn
          refine htail.trans (ENNReal.ofReal_le_ofReal ?_)
          have hcard_pos : 0 < ((sliceL j).card : ℝ) := by
            have : 0 < (sliceL j).card := Finset.card_pos.mpr ⟨Sum.inl (), Finset.mem_insert_self _ _⟩
            exact_mod_cast this
          have hcard_le : ((sliceL j).card : ℝ) ≤ ((L + 2 : ℕ) : ℝ) := by
            have h1 : (sliceL j).card ≤ L + 2 := by
              dsimp only [sliceL]
              calc
                (insert (Sum.inl ()) ((dyadicPrefixNodes L (j.val + 1)).image Sum.inr)).card
                  ≤ ((dyadicPrefixNodes L (j.val + 1)).image Sum.inr).card + 1 := Finset.card_insert_le _ _
                _ ≤ (dyadicPrefixNodes L (j.val + 1)).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
                _ ≤ (L + 1) + 1 := Nat.add_le_add_right (dyadicPrefixNodes_card_le L (j.val + 1)) 1
            exact_mod_cast h1
          have hEL_sq : E_L ^ 2 = 2 * ((L + 2 : ℕ) : ℝ) * (twoPhaseVarLow T ε δ : ℝ) *
              Real.log (4 * (T : ℝ) / β) := Real.sq_sqrt (by positivity)
          have hdiv_ge : Real.log (4 * (T : ℝ) / β) ≤
              E_L ^ 2 / (2 * (((sliceL j).card : ℝ) * (twoPhaseVarLow T ε δ : ℝ))) := by
            rw [le_div_iff₀ (by positivity), hEL_sq]
            have h1 := mul_le_mul_of_nonneg_right hcard_le
              (show 0 ≤ 2 * (twoPhaseVarLow T ε δ : ℝ) * Real.log (4 * (T : ℝ) / β) by positivity)
            linarith
          calc
            2 * Real.exp (-E_L ^ 2 / (2 * (((sliceL j).card : ℝ) * (twoPhaseVarLow T ε δ : ℝ))))
              = 2 * Real.exp (-(E_L ^ 2 / (2 * (((sliceL j).card : ℝ) * (twoPhaseVarLow T ε δ : ℝ))))) := by
                congr 2; ring
            _ ≤ 2 * Real.exp (-Real.log (4 * (T : ℝ) / β)) := by gcongr
            _ = 2 * (4 * (T : ℝ) / β)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
            _ = β / (2 * (T : ℝ)) := by field_simp [hT_pos.ne', hβ0.ne']; ring
      _ ≤ ENNReal.ofReal (β / 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg T₂)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hT₂_le : (T₂ : ℝ) ≤ (T : ℝ) := by exact_mod_cast Nat.le_add_left T₂ t₁
          calc
            (T₂ : ℝ) * (β / (2 * (T : ℝ))) ≤ (T : ℝ) * (β / (2 * (T : ℝ))) :=
              mul_le_mul_of_nonneg_right hT₂_le (by positivity)
            _ = β / 2 := by field_simp [hT_pos.ne']
  -- Bound mH badH ≤ β / 2
  have hmH_bad : mH badH ≤ ENNReal.ofReal (β / 2) := by
    have hsubH : badH ⊆ ⋃ j : Fin T₂,
        {ωH | E_H ≤ |∑ q ∈ twoPhaseHighSlice pub w j,
          (ωH q - twoPhaseHighQuery mode pub w priv q)|} := by
      intro ωH hωH
      rcases hωH with ⟨j, hj⟩
      refine Set.mem_iUnion.mpr ⟨j, ?_⟩
      simp only [Set.mem_ofPred_eq]
      rw [Finset.sum_sub_distrib, sum_twoPhaseHighSlice_eq mode pub w priv j]
      exact hj.le
    calc
      mH badH ≤ mH (⋃ j : Fin T₂,
            {ωH | E_H ≤ |∑ q ∈ twoPhaseHighSlice pub w j,
              (ωH q - twoPhaseHighQuery mode pub w priv q)|}) := measure_mono hsubH
      _ ≤ ∑ j : Fin T₂, mH
            {ωH | E_H ≤ |∑ q ∈ twoPhaseHighSlice pub w j,
              (ωH q - twoPhaseHighQuery mode pub w priv q)|} := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _j : Fin T₂, ENNReal.ofReal (β / (2 * (T : ℝ))) := by
          refine Finset.sum_le_sum fun j _ => ?_
          by_cases hH0 : (twoPhaseHighSet pub w).card = 0
          · have hempty : twoPhaseHighSlice pub w j = ∅ :=
              Finset.card_eq_zero.mp ((twoPhaseHighSlice_card pub w j).trans hH0)
            have hEH_pos : 0 < E_H := by
              dsimp only [E_H]; exact Real.sqrt_pos.mpr (by positivity)
            have hset_empty :
                {ωH : TwoPhaseHighIdx pub w → ℝ |
                  E_H ≤ |∑ q ∈ twoPhaseHighSlice pub w j,
                    (ωH q - twoPhaseHighQuery mode pub w priv q)|} = ∅ := by
              ext ωH
              simp only [hempty, Finset.sum_empty, abs_zero, Set.mem_ofPred_eq,
                Set.mem_empty_iff_false, iff_false, not_le]
              exact hEH_pos
            rw [hset_empty, measure_empty]
            exact zero_le
          · have htail := gaussianVecMech_subset_sum_tail
              (twoPhaseHighQuery mode pub w) (twoPhaseVarHigh ε δ) priv
              (twoPhaseHighSlice pub w j) hEH_nn
            refine htail.trans (ENNReal.ofReal_le_ofReal ?_)
            have hcard_eq : ((twoPhaseHighSlice pub w j).card : ℝ) = ((twoPhaseHighSet pub w).card : ℝ) := by
              exact_mod_cast twoPhaseHighSlice_card pub w j
            rw [hcard_eq]
            have hH_pos : 0 < ((twoPhaseHighSet pub w).card : ℝ) :=
              Nat.cast_pos.mpr (Nat.pos_of_ne_zero hH0)
            have hEH_sq : E_H ^ 2 = 2 * (((twoPhaseHighSet pub w).card : ℝ) + 1) *
                (twoPhaseVarHigh ε δ : ℝ) * Real.log (4 * (T : ℝ) / β) :=
              Real.sq_sqrt (by positivity)
            have hdiv_ge : Real.log (4 * (T : ℝ) / β) ≤
                E_H ^ 2 / (2 * (((twoPhaseHighSet pub w).card : ℝ) * (twoPhaseVarHigh ε δ : ℝ))) := by
              rw [le_div_iff₀ (by positivity), hEH_sq]
              have hle1 : ((twoPhaseHighSet pub w).card : ℝ) ≤ ((twoPhaseHighSet pub w).card : ℝ) + 1 := by linarith
              have h1 := mul_le_mul_of_nonneg_right hle1
                (show 0 ≤ 2 * (twoPhaseVarHigh ε δ : ℝ) * Real.log (4 * (T : ℝ) / β) by positivity)
              linarith
            calc
              2 * Real.exp (-E_H ^ 2 / (2 * (((twoPhaseHighSet pub w).card : ℝ) * (twoPhaseVarHigh ε δ : ℝ))))
                = 2 * Real.exp (-(E_H ^ 2 / (2 * (((twoPhaseHighSet pub w).card : ℝ) * (twoPhaseVarHigh ε δ : ℝ))))) := by
                  congr 2; ring
              _ ≤ 2 * Real.exp (-Real.log (4 * (T : ℝ) / β)) := by gcongr
              _ = 2 * (4 * (T : ℝ) / β)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
              _ = β / (2 * (T : ℝ)) := by field_simp [hT_pos.ne', hβ0.ne']; ring
      _ ≤ ENNReal.ofReal (β / 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg T₂)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hT₂_le : (T₂ : ℝ) ≤ (T : ℝ) := by exact_mod_cast Nat.le_add_left T₂ t₁
          calc
            (T₂ : ℝ) * (β / (2 * (T : ℝ))) ≤ (T : ℝ) * (β / (2 * (T : ℝ))) :=
              mul_le_mul_of_nonneg_right hT₂_le (by positivity)
            _ = β / 2 := by field_simp [hT_pos.ne']
  -- Combine via union bound on mL.prod mH
  unfold twoPhaseMech
  dsimp only
  rw [Measure.map_apply (measurable_twoPhaseReconstruct pub w L) hbad_meas]
  calc
    (mL.prod mH) (twoPhaseReconstruct pub w L ⁻¹'
        {f | ∃ j : Fin T₂, E_tot < |f j - (distinctCount mode (twoPhaseStream priv pub) (t₁ + j.val + 1) : ℝ)|})
      ≤ (mL.prod mH) ((badL ×ˢ Set.univ) ∪ (Set.univ ×ˢ badH)) := measure_mono hpre_sub
    _ ≤ (mL.prod mH) (badL ×ˢ Set.univ) + (mL.prod mH) (Set.univ ×ˢ badH) := measure_union_le _ _
    _ = mL badL * mH Set.univ + mL Set.univ * mH badH := by
        rw [Measure.prod_prod, Measure.prod_prod]
    _ = mL badL + mH badH := by simp
    _ ≤ ENNReal.ofReal (β / 2) + ENNReal.ofReal (β / 2) := add_le_add hmL_bad hmH_bad
    _ = ENNReal.ofReal β := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-- **Theorem 1 (Replacement-Adjacency Corollary)**:
By the 2-step `AdjChain` transfer (`probApproxDP_eventReplace_of_eventAddRemove`), `twoPhaseMech`
satisfies `(2ε, (1 + e^ε) δ)`-`ProbApproxDP` under event-level replacement adjacency
`EventReplaceAdj` (`DPTheory.HammingAdj`) with the same explicit Phase-2 accuracy bound. -/
theorem theorem1_twoPhase_barrier_replace {U : Type*} [DecidableEq U] {t₁ T₂ : ℕ}
    (hT : 2 ≤ t₁ + T₂) (mode : PresenceMode) (pub : TurnstileStream U T₂)
    {ε δ β : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ProbApproxDP (twoPhaseMech (t₁ := t₁) mode pub ε δ) EventReplaceAdj
      (2 * ε) ((1 + Real.exp ε) * δ) ∧
    ∀ priv : TurnstileStream U t₁,
      twoPhaseMech mode pub ε δ priv
        {f : Fin T₂ → ℝ |
          ∃ j : Fin T₂,
            128 * ((t₁ + T₂ : ℕ) : ℝ) ^ ((1 : ℝ) / 4) *
                Real.sqrt ((Nat.clog 2 (t₁ + T₂) + 1 : ℕ) : ℝ) *
                Real.sqrt (Real.log (2 / δ) * Real.log (4 * ((t₁ + T₂ : ℕ) : ℝ) / β)) / ε <
              |f j - (distinctCount mode (twoPhaseStream priv pub) (t₁ + j.val + 1) : ℝ)|} ≤
        ENNReal.ofReal β := by
  have h := theorem1_twoPhase_barrier hT mode pub hε0 hε1 hδ0 hδ1 hβ0 hβ1
  exact ⟨probApproxDP_eventReplace_of_eventAddRemove h.1, h.2⟩

end TwoPhaseBarrier

/-! ### Section 5: Theorem 2 (`thm:core`) — Core Small-Universe Equivalence `P(⌈T^(1/3)⌉, T)` -/

section CoreEquivalence

/-! #### 5.1 Online Causality, Stream Validity, and Core Equivalence Predicates -/

/-- Valid turnstile stream predicate: strict turnstile when `strictOnly = true`, arbitrary signed
multiplicities when `strictOnly = false`. -/
def ValidStream {U : Type*} [DecidableEq U] {T : ℕ}
    (strictOnly : Bool) (x : TurnstileStream U T) : Prop :=
  if strictOnly then IsStrictTurnstile x else True

/-- Event-level add/remove adjacency restricted to valid streams for the chosen turnstile model:
for `strictOnly = true`, both streams must be strict turnstile streams (matching the paper's strict
turnstile privacy domain); for `strictOnly = false`, this reduces to unrestricted
`EventAddRemoveAdj`. -/
def ValidEventAddRemoveAdj {U : Type*} [DecidableEq U] {T : ℕ}
    (strictOnly : Bool) (x y : TurnstileStream U T) : Prop :=
  EventAddRemoveAdj x y ∧ ValidStream strictOnly x ∧ ValidStream strictOnly y

/-- Event-level replacement adjacency restricted to valid streams for the chosen turnstile model. -/
def ValidEventReplaceAdj {U : Type*} [DecidableEq U] {T : ℕ}
    (strictOnly : Bool) (x y : TurnstileStream U T) : Prop :=
  EventReplaceAdj x y ∧ ValidStream strictOnly x ∧ ValidStream strictOnly y

lemma validEventAddRemoveAdj_implies_validEventReplaceAdj {U : Type*} [DecidableEq U] {T : ℕ}
    {strictOnly : Bool} {x y : TurnstileStream U T}
    (h : ValidEventAddRemoveAdj strictOnly x y) :
    ValidEventReplaceAdj strictOnly x y :=
  ⟨eventAddRemoveAdj_implies_hammingAdj h.1, h.2.1, h.2.2⟩

/-- Replacing one event between two valid (including strict) streams decomposes as a 2-step chain
of valid add/remove steps through `Function.update x tStar .noop` (which stays strict whenever both
`x` and `y` are strict). -/
lemma validEventReplaceAdj_implies_adjChain_two {U : Type*} [DecidableEq U] {T : ℕ}
    {strictOnly : Bool} {x y : TurnstileStream U T}
    (h : ValidEventReplaceAdj strictOnly x y) :
    DPTheory.AdjChain (ValidEventAddRemoveAdj strictOnly) 2 x y := by
  by_cases hxy : x = y
  · subst hxy
    exact DPTheory.AdjChain.step ⟨eventAddRemoveAdj_refl x, h.2.1, h.2.1⟩
      (DPTheory.AdjChain.single ⟨eventAddRemoveAdj_refl x, h.2.1, h.2.1⟩)
  · have hpos : 0 < DPTheory.HammingDist x y :=
      Nat.pos_of_ne_zero (mt DPTheory.HammingDist_eq_zero.mp hxy)
    have hcard : (Finset.univ.filter (fun t : Fin T => x t ≠ y t)).card = 1 := by
      have hle : (Finset.univ.filter (fun t : Fin T => x t ≠ y t)).card ≤ 1 := h.1
      have hge : 1 ≤ (Finset.univ.filter (fun t : Fin T => x t ≠ y t)).card := hpos
      omega
    obtain ⟨tStar, htStar⟩ := Finset.card_eq_one.mp hcard
    have hne : ∀ t ≠ tStar, x t = y t := by
      intro t ht
      by_contra hxy_t
      have hmem : t ∈ Finset.univ.filter (fun s : Fin T => x s ≠ y s) := by simp [hxy_t]
      rw [htStar, Finset.mem_singleton] at hmem
      exact ht hmem
    have hxt_ne : x tStar ≠ y tStar := by
      intro heq; apply hxy; funext t
      by_cases ht : t = tStar
      · subst ht; exact heq
      · exact hne t ht
    let z : TurnstileStream U T := Function.update x tStar .noop
    have hxz : EventAddRemoveAdj x z := eventAddRemoveAdj_update_noop x tStar
    have hzy : EventAddRemoveAdj z y := by
      right
      refine ⟨tStar, ?_, Or.inl (Function.update_self _ _ _)⟩
      intro t ht
      simp [z, Function.update_of_ne ht, hne t ht]
    have hvz : ValidStream strictOnly z := by
      cases strictOnly
      · simp [ValidStream]
      · simp only [ValidStream, ↓reduceIte] at h ⊢
        intro t w
        have hx0 : 0 ≤ mult x t w := h.2.1 t w
        have hy0 : 0 ≤ mult y t w := h.2.2 t w
        have hzx : mult z t w - mult x t w =
            if tStar.val < t then deltaEvent w .noop - deltaEvent w (x tStar) else 0 := by
          have h1 := mult_sub_of_eq_off_one (x := z) (y := x) (tStar := tStar)
            (fun s hs => Function.update_of_ne hs _ x) t w
          simpa [z] using h1
        have hzy_m : mult z t w - mult y t w =
            if tStar.val < t then deltaEvent w .noop - deltaEvent w (y tStar) else 0 := by
          have h1 := mult_sub_of_eq_off_one (x := z) (y := y) (tStar := tStar)
            (fun s hs => by simp [z, Function.update_of_ne hs, hne s hs]) t w
          simpa [z] using h1
        by_cases ht : tStar.val < t
        · have hnoop0 : deltaEvent w .noop = 0 := rfl
          simp only [ht, ↓reduceIte, hnoop0] at hzx hzy_m
          have hle0 : deltaEvent w (x tStar) ≤ 0 ∨ deltaEvent w (y tStar) ≤ 0 := by
            cases hxs : x tStar <;> cases hys : y tStar <;> simp only [deltaEvent]
            · rename_i u₁ u₂
              by_cases hu1 : u₁ = w
              · right
                have hu2 : u₂ ≠ w := by
                  intro h2; exact hxt_ne (by rw [hxs, hys, hu1, h2])
                simp [hu2]
              · left; simp [hu1]
            · right; split_ifs <;> norm_num
            · right; norm_num
            · left; split_ifs <;> norm_num
            · left; split_ifs <;> norm_num
            · left; split_ifs <;> norm_num
            · left; norm_num
            · left; norm_num
            · left; norm_num
          rcases hle0 with hdx | hdy <;> linarith
        · simp only [ht, ↓reduceIte] at hzx
          linarith
    exact DPTheory.AdjChain.step ⟨hxz, h.2.1, hvz⟩
      (DPTheory.AdjChain.single ⟨hzy, hvz, h.2.2⟩)

/-- Transfer from valid-stream add/remove `(ε, δ)`-`ProbApproxDP` to valid-stream replacement
`(2ε, (1 + e^ε) δ)`-`ProbApproxDP` via the 2-step valid `AdjChain`. -/
theorem probApproxDP_validEventReplace_of_validEventAddRemove {U : Type*} [DecidableEq U] {T : ℕ}
    {β : Type*} [MeasurableSpace β] {strictOnly : Bool}
    {M : TurnstileStream U T → Measure β} {ε δ : ℝ}
    (hdp : ProbApproxDP M (ValidEventAddRemoveAdj strictOnly) ε δ) :
    ProbApproxDP M (ValidEventReplaceAdj strictOnly) (2 * ε) ((1 + Real.exp ε) * δ) := by
  refine ⟨hdp.1, by linarith [hdp.2.1], mul_nonneg (by positivity) hdp.2.2.1, ?_⟩
  have hgp := hdp.2.2.2.group_privacy hdp.2.2.1 2
  intro x y hxy s hs
  have h := hgp x y (validEventReplaceAdj_implies_adjChain_two hxy) s hs
  have hsum : (∑ j ∈ Finset.range 2, Real.exp ((j : ℝ) * ε)) = 1 + Real.exp ε := by
    simp [Finset.sum_range_succ]
  rw [hsum] at h
  simpa using h

/-- Prefix projection of a length-`T` output transcript onto its first `k` coordinates (`k ≤ T`). -/
def prefixProj {T : ℕ} (k : ℕ) (hk : k ≤ T) (f : Fin T → ℝ) : Fin k → ℝ :=
  fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩

lemma measurable_prefixProj {T : ℕ} (k : ℕ) (hk : k ≤ T) :
    Measurable (prefixProj (T := T) k hk) := by
  rw [measurable_pi_iff]
  intro i
  exact measurable_pi_apply (⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ : Fin T)

/-- **Online causality (`IsOnlineMech`)**: a continual-observation mechanism `M` is online if for
every prefix length `k ≤ T` and any two streams `x, y` agreeing on all steps `s < k`, the
pushforward distributions of the first `k` outputs coincide identically. -/
def IsOnlineMech {U : Type*} {T : ℕ} (M : TurnstileStream U T → Measure (Fin T → ℝ)) : Prop :=
  ∀ (k : ℕ) (hk : k ≤ T) (x y : TurnstileStream U T),
    (∀ s : Fin T, s.val < k → x s = y s) →
    (M x).map (prefixProj k hk) = (M y).map (prefixProj k hk)

/-- Additive error guarantee `≤ α` with failure probability `≤ β` on all valid streams. -/
def HasAddError {U : Type*} [DecidableEq U] {T : ℕ}
    (M : TurnstileStream U T → Measure (Fin T → ℝ))
    (mode : PresenceMode) (strictOnly : Bool) (α β : ℝ) : Prop :=
  ∀ x : TurnstileStream U T, ValidStream strictOnly x →
    M x {f : Fin T → ℝ |
      ∃ t : Fin T, α < |f t - (distinctCount mode x (t.val + 1) : ℝ)|} ≤
      ENNReal.ofReal β

/-- Condition (i) of Theorem 2: arbitrary-universe turnstile count-distinct admits polynomial
savings `O_{ε,d,β}(T^(1/3 - c))` (with constant `C` uniform across all linearly ordered universes
`U`) under online event-level `(ε, T^(-d))`-DP on valid streams (`ValidEventAddRemoveAdj`). -/
def AdmitsPolySavings (strictOnly : Bool) (mode : PresenceMode) (c : ℝ) : Prop :=
  0 < c ∧
  ∀ (ε β d : ℝ),
    0 < ε → ε ≤ 1 → 0 < β → β < 1 → 0 < d →
    ∃ C > 0, ∀ (U : Type) [LinearOrder U] (T : ℕ), 2 ≤ T →
      ∃ M : TurnstileStream U T → Measure (Fin T → ℝ),
        IsOnlineMech M ∧
        ProbApproxDP M (ValidEventAddRemoveAdj strictOnly) ε ((T : ℝ) ^ (-d)) ∧
        HasAddError M mode strictOnly (C * (T : ℝ) ^ ((1 : ℝ) / 3 - c)) β

/-- Condition (ii) of Theorem 2: the fixed small-universe core `P(⌈T^(1/3)⌉, T)` admits polynomial
savings `O_{ε,d,β}(T^(1/3 - c'))` under online event-level `(ε, T^(-d))`-DP on valid streams
(`ValidEventAddRemoveAdj`). -/
def CoreAdmitsPolySavings (strictOnly : Bool) (mode : PresenceMode) (c' : ℝ) : Prop :=
  0 < c' ∧
  ∀ (ε β d : ℝ),
    0 < ε → ε ≤ 1 → 0 < β → β < 1 → 0 < d →
    ∃ C > 0, ∀ T : ℕ, 2 ≤ T →
      ∃ M : TurnstileStream (Fin (Nat.ceil ((T : ℝ) ^ ((1 : ℝ) / 3)))) T → Measure (Fin T → ℝ),
        IsOnlineMech M ∧
        ProbApproxDP M (ValidEventAddRemoveAdj strictOnly) ε ((T : ℝ) ^ (-d)) ∧
        HasAddError M mode strictOnly (C * (T : ℝ) ^ ((1 : ℝ) / 3 - c')) β

/-- Replacement-adjacency counterpart of `AdmitsPolySavings`. -/
def AdmitsPolySavingsReplace (strictOnly : Bool) (mode : PresenceMode) (c : ℝ) : Prop :=
  0 < c ∧
  ∀ (ε β d : ℝ),
    0 < ε → ε ≤ 1 → 0 < β → β < 1 → 0 < d →
    ∃ C > 0, ∀ (U : Type) [LinearOrder U] (T : ℕ), 2 ≤ T →
      ∃ M : TurnstileStream U T → Measure (Fin T → ℝ),
        IsOnlineMech M ∧
        ProbApproxDP M (ValidEventReplaceAdj strictOnly) ε ((T : ℝ) ^ (-d)) ∧
        HasAddError M mode strictOnly (C * (T : ℝ) ^ ((1 : ℝ) / 3 - c)) β

/-- Replacement-adjacency counterpart of `CoreAdmitsPolySavings`. -/
def CoreAdmitsPolySavingsReplace (strictOnly : Bool) (mode : PresenceMode) (c' : ℝ) : Prop :=
  0 < c' ∧
  ∀ (ε β d : ℝ),
    0 < ε → ε ≤ 1 → 0 < β → β < 1 → 0 < d →
    ∃ C > 0, ∀ T : ℕ, 2 ≤ T →
      ∃ M : TurnstileStream (Fin (Nat.ceil ((T : ℝ) ^ ((1 : ℝ) / 3)))) T → Measure (Fin T → ℝ),
        IsOnlineMech M ∧
        ProbApproxDP M (ValidEventReplaceAdj strictOnly) ε ((T : ℝ) ^ (-d)) ∧
        HasAddError M mode strictOnly (C * (T : ℝ) ^ ((1 : ℝ) / 3 - c')) β

/-! #### 5.2 Step 1: Zero-Suppressed AboveThreshold (`lazyAT` & `lazyATVector`) -/

/-- Zero-suppressed AboveThreshold deterministic halting rule for item `u`:
halts at the first step `t : Fin T` where BOTH `0 < activity x (t.val + 1) u` (suppressing any
halt while `m_t(u) = 0`) AND `τ + ρ ≤ activity x (t.val + 1) u + ν t`, else `Fin.last T` (`∞`). -/
def lazyATRule {U : Type*} [DecidableEq U] {T : ℕ}
    (x : TurnstileStream U T) (u : U) (τ ρ : ℤ) (ν : Fin T → ℤ) : Fin (T + 1) :=
  match (List.finRange T).find?
      (fun t => decide (0 < activity x (t.val + 1) u ∧ τ + ρ ≤ (activity x (t.val + 1) u : ℤ) + ν t)) with
  | some t => t.castSucc
  | none => Fin.last T

lemma lazyATRule_eq_last_of_not_mem {U : Type*} [DecidableEq U] {T : ℕ}
    {x : TurnstileStream U T} {u : U} (hu : u ∉ activeItems x) (τ ρ : ℤ) (ν : Fin T → ℤ) :
    lazyATRule x u τ ρ ν = Fin.last T := by
  unfold lazyATRule
  have hnone : (List.finRange T).find?
      (fun t => decide (0 < activity x (t.val + 1) u ∧ τ + ρ ≤ (activity x (t.val + 1) u : ℤ) + ν t)) = none := by
    rw [List.find?_eq_none]
    intro t _
    rw [activity_eq_zero_of_not_mem_activeItems hu (t.val + 1)]
    simp
  rw [hnone]

lemma lazyATRule_eq_castSucc_iff {U : Type*} [DecidableEq U] {T : ℕ}
    (x : TurnstileStream U T) (u : U) (τ ρ : ℤ) (ν : Fin T → ℤ) (tStar : Fin T) :
    lazyATRule x u τ ρ ν = tStar.castSucc ↔
      (0 < activity x (tStar.val + 1) u ∧ τ + ρ ≤ (activity x (tStar.val + 1) u : ℤ) + ν tStar) ∧
      ∀ s : Fin T, s < tStar →
        ¬ (0 < activity x (s.val + 1) u ∧ τ + ρ ≤ (activity x (s.val + 1) u : ℤ) + ν s) := by
  unfold lazyATRule
  have hcast : ∀ a : Fin T, a.castSucc = tStar.castSucc ↔ a = tStar := fun _ => Fin.castSucc_inj
  have hlast : Fin.last T ≠ tStar.castSucc := (Fin.castSucc_lt_last tStar).ne'
  cases hf : (List.finRange T).find?
      (fun t => decide (0 < activity x (t.val + 1) u ∧ τ + ρ ≤ (activity x (t.val + 1) u : ℤ) + ν t)) with
  | none =>
    simp only [hlast, false_iff]
    rw [List.find?_eq_none] at hf
    rintro ⟨hge, _⟩
    have := hf tStar (List.mem_finRange tStar)
    simp only [decide_eq_true_eq] at this
    exact this hge
  | some a =>
    simp only [hcast]
    rw [List.find?_eq_some_iff_append] at hf
    rcases hf with ⟨hdec, xs, ys, hsplit, hprev⟩
    have ha_ok : 0 < activity x (a.val + 1) u ∧ τ + ρ ≤ (activity x (a.val + 1) u : ℤ) + ν a :=
      of_decide_eq_true hdec
    have ha_prev : ∀ s : Fin T, s < a →
        ¬ (0 < activity x (s.val + 1) u ∧ τ + ρ ≤ (activity x (s.val + 1) u : ℤ) + ν s) := by
      intro s hs
      have hget : ∀ (j : ℕ) (hj : j < (List.finRange T).length),
          (List.finRange T)[j] = ⟨j, by simp at hj; exact hj⟩ := fun j hj => List.getElem_finRange hj
      have ha_idx : xs.length = a.val := by
        have hlt : xs.length < (List.finRange T).length := by rw [hsplit]; simp
        have h1 : (List.finRange T)[xs.length] = a := by simp [hsplit]
        rw [hget _ hlt] at h1
        exact congrArg Fin.val h1
      have hs_lt : s.val < xs.length := by omega
      have h1 : xs[s.val] = s := by
        have hlt : s.val < (List.finRange T).length := by simp
        have hget1 : (List.finRange T)[s.val] = s := hget s.val hlt
        calc
          xs[s.val] = (xs ++ a :: ys)[s.val]'(by simp; omega) := (List.getElem_append_left hs_lt).symm
          _ = (List.finRange T)[s.val] := by simp [hsplit]
          _ = s := hget1
      have hmem : s ∈ xs := by rw [← h1]; exact List.getElem_mem hs_lt
      have hfalse := hprev s hmem
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hfalse
      exact hfalse
    constructor
    · rintro rfl; exact ⟨ha_ok, ha_prev⟩
    · rintro ⟨ht_ok, ht_prev⟩
      rcases lt_trichotomy a tStar with hlt | heq | hgt
      · exact absurd ha_ok (ht_prev a hlt)
      · exact heq
      · exact absurd ht_ok (ha_prev tStar hgt)

lemma lazyATRule_eq_last_iff {U : Type*} [DecidableEq U] {T : ℕ}
    (x : TurnstileStream U T) (u : U) (τ ρ : ℤ) (ν : Fin T → ℤ) :
    lazyATRule x u τ ρ ν = Fin.last T ↔
      ∀ s : Fin T, ¬ (0 < activity x (s.val + 1) u ∧ τ + ρ ≤ (activity x (s.val + 1) u : ℤ) + ν s) := by
  unfold lazyATRule
  cases hf : (List.finRange T).find?
      (fun t => decide (0 < activity x (t.val + 1) u ∧ τ + ρ ≤ (activity x (t.val + 1) u : ℤ) + ν t)) with
  | none =>
    simp only [true_iff]
    rw [List.find?_eq_none] at hf
    intro s
    have := hf s (List.mem_finRange s)
    simp only [decide_eq_true_eq] at this
    exact this
  | some a =>
    have hne : a.castSucc ≠ Fin.last T := (Fin.castSucc_lt_last a).ne
    simp only [hne, false_iff, not_forall, not_not]
    exact ⟨a, of_decide_eq_true (List.find?_eq_some_iff_append.mp hf).1⟩

/-- Coupling lemma: `lazyATRule` and `aboveThresholdRule` agree whenever `∀ t, ν t < τ + ρ`
(no false halt while `activity = 0`). -/
lemma lazyATRule_eq_ideal_of_no_zero_halt {U : Type*} [DecidableEq U] {T : ℕ}
    (x : TurnstileStream U T) (u : U) (τ ρ : ℤ) (ν : Fin T → ℤ)
    (hno : ∀ t : Fin T, ν t < τ + ρ) :
    lazyATRule x u τ ρ ν =
      aboveThresholdRule (fun t : Fin T => (activity x (t.val + 1) u : ℤ)) τ ρ ν := by
  unfold lazyATRule aboveThresholdRule
  have hpred : (fun t : Fin T =>
      decide (0 < activity x (t.val + 1) u ∧ τ + ρ ≤ (activity x (t.val + 1) u : ℤ) + ν t)) =
      (fun t : Fin T => decide (τ + ρ ≤ (activity x (t.val + 1) u : ℤ) + ν t)) := by
    funext t
    by_cases ha : activity x (t.val + 1) u = 0
    · have hnot : ¬ (τ + ρ ≤ ν t) := by linarith [hno t]
      simp [ha, hnot]
    · have hpos : 0 < activity x (t.val + 1) u := Nat.pos_of_ne_zero ha
      simp [hpos]
  rw [hpred]

/-- Zero-suppressed AboveThreshold `PMF` for a single item `u`. -/
noncomputable def lazyATPMF {U : Type*} [DecidableEq U] {T : ℕ}
    (x : TurnstileStream U T) (u : U) (τ : ℤ) (ε₁ : ℝ) (hε₁ : 0 < ε₁) : PMF (Fin (T + 1)) :=
  (discLapPMF (ε₁ / 2) (by positivity)).bind fun ρ =>
    (discLapVecPMF T (ε₁ / 4) (by positivity)).map (lazyATRule x u τ ρ)

lemma lazyATPMF_eq_pure_last_of_not_mem {U : Type*} [DecidableEq U] {T : ℕ}
    {x : TurnstileStream U T} {u : U} (hu : u ∉ activeItems x) (τ : ℤ) (ε₁ : ℝ) (hε₁ : 0 < ε₁) :
    lazyATPMF x u τ ε₁ hε₁ = PMF.pure (Fin.last T) := by
  ext out
  unfold lazyATPMF
  have hconst : ∀ ρ, (discLapVecPMF T (ε₁ / 4) (by positivity)).map (lazyATRule x u τ ρ) =
      PMF.pure (Fin.last T) := by
    intro ρ
    ext a
    rw [PMF.map_apply, PMF.pure_apply]
    simp_rw [lazyATRule_eq_last_of_not_mem hu τ ρ]
    by_cases ha : a = Fin.last T
    · subst ha; simp [PMF.tsum_coe]
    · simp [ha]
  simp_rw [hconst, PMF.bind_const]

/-- Helper: tail probability of a single coordinate `ν t` in `discLapVecPMF T α hα`. -/
lemma discLapVecPMF_coord_tail {T : ℕ} {α : ℝ} (hα : 0 < α) (t : Fin T) (k : ℕ) :
    (discLapVecPMF T α hα).toMeasure {ν : Fin T → ℤ | (k : ℤ) < |ν t|} ≤
      ENNReal.ofReal (Real.exp (-α * (k : ℝ))) := by
  have hmap : ((discLapVecPMF T α hα).map (fun ν : Fin T → ℤ => ν t)) = discLapPMF α hα := by
    ext z
    rw [PMF.map_apply]
    have hsplit : ∀ ν : Fin T → ℤ,
        (if z = ν t then discLapVecPMF T α hα ν else 0) =
          (if z = ν t then discLapPMF α hα z else 0) *
            ∏ s ∈ Finset.univ.erase t, discLapPMF α hα (ν s) := by
      intro ν
      rw [discLapVecPMF_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t)]
      by_cases hz : z = ν t
      · subst hz; simp
      · simp [hz]
    -- Use equivalence (Fin T → ℤ) ≃ ℤ × ({s : Fin T // s ≠ t} → ℤ)
    let e : (Fin T → ℤ) ≃ ℤ × ({s : Fin T // s ≠ t} → ℤ) :=
      { toFun := fun ν => (ν t, fun s => ν s.1)
        invFun := fun p s => if h : s = t then p.1 else p.2 ⟨s, h⟩
        left_inv := fun ν => by funext s; by_cases h : s = t <;> simp [h]
        right_inv := fun ⟨a, g⟩ => by
          ext
          · simp
          · rename_i s; simp [s.2] }
    rw [← e.symm.tsum_eq]
    trans (∑' c : ℤ × ({s : Fin T // s ≠ t} → ℤ),
      (fun a g => if z = (e.symm (a, g)) t then discLapVecPMF T α hα (e.symm (a, g)) else 0) c.1 c.2)
    · exact tsum_congr fun ⟨_, _⟩ => by dsimp only; split_ifs <;> rfl
    rw [tsum_prod (f := fun a g =>
      if z = (e.symm (a, g)) t then discLapVecPMF T α hα (e.symm (a, g)) else 0)]
    rw [tsum_eq_single z]
    · simp only [e, Equiv.coe_fn_symm_mk, ↓reduceDIte, ↓reduceIte]
      have hfactor : ∀ g : {s : Fin T // s ≠ t} → ℤ,
          discLapVecPMF T α hα (fun s => if h : s = t then z else g ⟨s, h⟩) =
            discLapPMF α hα z *
              ∏ s : {s : Fin T // s ≠ t}, discLapPMF α hα (g s) := by
        intro g
        rw [discLapVecPMF_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t)]
        simp only [↓reduceDIte]
        congr 1
        refine Finset.prod_bij (fun s hs => (⟨s, (Finset.mem_erase.mp hs).1⟩ : {s : Fin T // s ≠ t}))
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun s _ => ⟨s.1, Finset.mem_erase.mpr ⟨s.2, Finset.mem_univ _⟩, by ext; rfl⟩)
          (fun s hs => by
            have hne : s ≠ t := (Finset.mem_erase.mp hs).1
            simp [hne])
      simp_rw [hfactor, ENNReal.tsum_mul_left]
      have hsum1 : ∑' g : {s : Fin T // s ≠ t} → ℤ, ∏ s : {s : Fin T // s ≠ t}, discLapPMF α hα (g s) = 1 := by
        have hpi : ∀ (ι : Type) [Fintype ι] (p : ι → PMF ℤ),
            ∑' g : ι → ℤ, ∏ i : ι, p i (g i) = 1 := by
          intro ι _ p
          let eqv := Fintype.equivFin ι
          have hfin : ∀ (n : ℕ) (q : Fin n → PMF ℤ),
              ∑' g : Fin n → ℤ, ∏ i : Fin n, q i (g i) = 1 := by
            intro n
            induction n with
            | zero =>
              intro q
              rw [tsum_eq_single Fin.elim0]
              · simp
              · intro g hg; exact absurd (Subsingleton.elim g Fin.elim0) hg
            | succ n ih =>
              intro q
              let econs : (ℤ × (Fin n → ℤ)) ≃ (Fin (n + 1) → ℤ) :=
                { toFun := fun p => Fin.cons p.1 p.2
                  invFun := fun g => (g 0, Fin.tail g)
                  left_inv := fun ⟨a, g⟩ => by ext <;> simp
                  right_inv := fun g => Fin.cons_self_tail g }
              rw [← econs.tsum_eq]
              have hcons_eq :
                  (∑' p : ℤ × (Fin n → ℤ), ∏ i : Fin (n + 1), q i (econs p i)) =
                  ∑' p : ℤ × (Fin n → ℤ),
                    (fun a g => ∏ i : Fin (n + 1), q i (econs (a, g) i)) p.1 p.2 :=
                tsum_congr fun ⟨_, _⟩ => rfl
              rw [hcons_eq, tsum_prod (f := fun a g => ∏ i : Fin (n + 1), q i (econs (a, g) i))]
              have hstep : ∀ a : ℤ,
                  ∑' g : Fin n → ℤ, ∏ i : Fin (n + 1), q i (econs (a, g) i) =
                    q 0 a * ∑' g : Fin n → ℤ, ∏ j : Fin n, q j.succ (g j) := by
                intro a
                rw [← ENNReal.tsum_mul_left]
                refine tsum_congr fun g => ?_
                rw [Fin.prod_univ_succ]
                rfl
              simp_rw [hstep, ih (fun j => q j.succ), mul_one, PMF.tsum_coe]
          let eqvFun : (Fin (Fintype.card ι) → ℤ) ≃ (ι → ℤ) :=
            Equiv.piCongrLeft (fun _ => ℤ) eqv.symm
          rw [← eqvFun.tsum_eq]
          have hprod_eq : ∀ g : Fin (Fintype.card ι) → ℤ,
              ∏ i : ι, p i (eqvFun g i) = ∏ j : Fin (Fintype.card ι), p (eqv.symm j) (g j) := by
            intro g
            refine Fintype.prod_equiv eqv _ _ fun i => ?_
            have hval : eqvFun g i = g (eqv i) := by
              change Equiv.piCongrLeft (fun _ => ℤ) eqv.symm g i = g (eqv i)
              conv_lhs => rw [← eqv.symm_apply_apply i]
              exact Equiv.piCongrLeft_apply_apply (fun _ => ℤ) eqv.symm g (eqv i)
            rw [hval, Equiv.symm_apply_apply]
          simp_rw [hprod_eq]
          exact hfin (Fintype.card ι) (fun j => p (eqv.symm j))
        exact hpi {s : Fin T // s ≠ t} (fun _ => discLapPMF α hα)
      rw [hsum1, mul_one]
    · intro a ha
      refine tsum_eq_zero_iff.mpr fun g => ?_
      simp [e, ha.symm]
  have hmeas_eq : (discLapVecPMF T α hα).toMeasure {ν : Fin T → ℤ | (k : ℤ) < |ν t|} =
      (discLapPMF α hα).toMeasure {z : ℤ | (k : ℤ) < |z|} := by
    rw [← hmap, pmf_map_toMeasure, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
    rfl
  rw [hmeas_eq]
  exact discLapPMF_tail_le hα k

/-- Helper: joint noise `PMF` for AboveThreshold (`(ρ, ν)`). -/
noncomputable def atNoisePMF (T : ℕ) (ε₁ : ℝ) (hε₁ : 0 < ε₁) : PMF (ℤ × (Fin T → ℤ)) :=
  (discLapPMF (ε₁ / 2) (by positivity)).bind fun ρ =>
    (discLapVecPMF T (ε₁ / 4) (by positivity)).map fun ν => (ρ, ν)

lemma atNoisePMF_apply (T : ℕ) (ε₁ : ℝ) (hε₁ : 0 < ε₁) (p : ℤ × (Fin T → ℤ)) :
    atNoisePMF T ε₁ hε₁ p =
      discLapPMF (ε₁ / 2) (by positivity) p.1 * discLapVecPMF T (ε₁ / 4) (by positivity) p.2 := by
  rcases p with ⟨ρ, ν⟩
  unfold atNoisePMF
  rw [PMF.bind_apply, tsum_eq_single ρ]
  · rw [PMF.map_apply, tsum_eq_single ν]
    · simp
    · intro ν' hν'; simp [hν'.symm]
  · intro ρ' hρ'
    rw [PMF.map_apply]
    refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun ν' => ?_)
    simp [hρ'.symm]

lemma lazyATPMF_eq_map_atNoise {U : Type*} [DecidableEq U] {T : ℕ}
    (x : TurnstileStream U T) (u : U) (τ : ℤ) (ε₁ : ℝ) (hε₁ : 0 < ε₁) :
    lazyATPMF x u τ ε₁ hε₁ = (atNoisePMF T ε₁ hε₁).map (fun p => lazyATRule x u τ p.1 p.2) := by
  unfold lazyATPMF atNoisePMF
  rw [PMF.map_bind]
  congr 1; funext ρ
  rw [PMF.map_comp]
  rfl

lemma aboveThresholdPMF_eq_map_atNoise {α : Type*} {T : ℕ}
    (q : α → Fin T → ℤ) (τ : ℤ) (ε₁ : ℝ) (hε₁ : 0 < ε₁) (x : α) :
    aboveThresholdPMF q τ ε₁ hε₁ x =
      (atNoisePMF T ε₁ hε₁).map (fun p => aboveThresholdRule (q x) τ p.1 p.2) := by
  unfold aboveThresholdPMF atNoisePMF
  rw [PMF.map_bind]
  congr 1; funext ρ
  rw [PMF.map_comp]
  rfl

/-- Helper: bound `atNoisePMF` probability of `{|ρ| > a} ∪ ⋃ t, {|ν t| > b}`. -/
lemma atNoisePMF_bad_le (T : ℕ) {ε₁ : ℝ} (hε₁ : 0 < ε₁) (a b : ℕ) :
    (atNoisePMF T ε₁ hε₁).toMeasure
      {p : ℤ × (Fin T → ℤ) | (a : ℤ) < |p.1| ∨ ∃ t : Fin T, (b : ℤ) < |p.2 t|} ≤
      ENNReal.ofReal (Real.exp (-(ε₁ / 2) * (a : ℝ)) + (T : ℝ) * Real.exp (-(ε₁ / 4) * (b : ℝ))) := by
  have hsub : {p : ℤ × (Fin T → ℤ) | (a : ℤ) < |p.1| ∨ ∃ t : Fin T, (b : ℤ) < |p.2 t|} ⊆
      {p : ℤ × (Fin T → ℤ) | (a : ℤ) < |p.1|} ∪
        ⋃ t : Fin T, {p : ℤ × (Fin T → ℤ) | (b : ℤ) < |p.2 t|} := by
    intro p hp
    rcases hp with h1 | ⟨t, ht⟩
    · exact Or.inl h1
    · exact Or.inr (Set.mem_iUnion.mpr ⟨t, ht⟩)
  have hfst : (atNoisePMF T ε₁ hε₁).map Prod.fst = discLapPMF (ε₁ / 2) (by positivity) := by
    unfold atNoisePMF
    rw [PMF.map_bind]
    have hconst : ∀ ρ : ℤ, ((discLapVecPMF T (ε₁ / 4) (by positivity)).map fun ν => (ρ, ν)).map Prod.fst =
        PMF.pure ρ := by
      intro ρ; rw [PMF.map_comp]; exact PMF.map_const _ _
    simp_rw [hconst]
    exact PMF.bind_pure _
  have hsnd : (atNoisePMF T ε₁ hε₁).map Prod.snd = discLapVecPMF T (ε₁ / 4) (by positivity) := by
    unfold atNoisePMF
    rw [PMF.map_bind]
    have hconst : ∀ ρ : ℤ, ((discLapVecPMF T (ε₁ / 4) (by positivity)).map fun ν => (ρ, ν)).map Prod.snd =
        discLapVecPMF T (ε₁ / 4) (by positivity) := by
      intro ρ; rw [PMF.map_comp]; exact PMF.map_id _
    simp_rw [hconst]
    exact PMF.bind_const _ _
  have h1 : (atNoisePMF T ε₁ hε₁).toMeasure {p : ℤ × (Fin T → ℤ) | (a : ℤ) < |p.1|} ≤
      ENNReal.ofReal (Real.exp (-(ε₁ / 2) * (a : ℝ))) := by
    have heq : (atNoisePMF T ε₁ hε₁).toMeasure {p : ℤ × (Fin T → ℤ) | (a : ℤ) < |p.1|} =
        (discLapPMF (ε₁ / 2) (by positivity)).toMeasure {ρ : ℤ | (a : ℤ) < |ρ|} := by
      rw [← hfst, pmf_map_toMeasure, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
      rfl
    rw [heq]
    exact discLapPMF_tail_le (by positivity) a
  have h2 : ∀ t : Fin T, (atNoisePMF T ε₁ hε₁).toMeasure {p : ℤ × (Fin T → ℤ) | (b : ℤ) < |p.2 t|} ≤
      ENNReal.ofReal (Real.exp (-(ε₁ / 4) * (b : ℝ))) := by
    intro t
    have heq : (atNoisePMF T ε₁ hε₁).toMeasure {p : ℤ × (Fin T → ℤ) | (b : ℤ) < |p.2 t|} =
        (discLapVecPMF T (ε₁ / 4) (by positivity)).toMeasure {ν : Fin T → ℤ | (b : ℤ) < |ν t|} := by
      rw [← hsnd, pmf_map_toMeasure, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
      rfl
    rw [heq]
    exact discLapVecPMF_coord_tail (by positivity) t b
  calc
    (atNoisePMF T ε₁ hε₁).toMeasure
        {p : ℤ × (Fin T → ℤ) | (a : ℤ) < |p.1| ∨ ∃ t : Fin T, (b : ℤ) < |p.2 t|}
      ≤ (atNoisePMF T ε₁ hε₁).toMeasure {p | (a : ℤ) < |p.1|} +
          (atNoisePMF T ε₁ hε₁).toMeasure (⋃ t : Fin T, {p | (b : ℤ) < |p.2 t|}) :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (Real.exp (-(ε₁ / 2) * (a : ℝ))) +
          ∑ t : Fin T, (atNoisePMF T ε₁ hε₁).toMeasure {p | (b : ℤ) < |p.2 t|} :=
        add_le_add h1 (measure_iUnion_fintype_le _ _)
    _ ≤ ENNReal.ofReal (Real.exp (-(ε₁ / 2) * (a : ℝ))) +
          ∑ _t : Fin T, ENNReal.ofReal (Real.exp (-(ε₁ / 4) * (b : ℝ))) :=
        add_le_add le_rfl (Finset.sum_le_sum fun t _ => h2 t)
    _ = ENNReal.ofReal (Real.exp (-(ε₁ / 2) * (a : ℝ)) + (T : ℝ) * Real.exp (-(ε₁ / 4) * (b : ℝ))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg T),
            ← ENNReal.ofReal_add (Real.exp_nonneg _) (by positivity)]

/-- **Step 1 (Single-Item Coupling & Approximate DP)**:
For `w = 8 * m` with `m ≥ 2` and threshold `τ = 6 * m = (3/4) w`, setting
`δ_act = (T + 1) * exp(ε₁ / 2) * exp(-ε₁ * w / 8)`, for every item `u` the zero-suppressed
AboveThreshold `lazyATPMF · u (6 * m) ε₁` is `(ε₁, (exp ε₁ + 1) * δ_act)`-ApproxDP under
`EventAddRemoveAdj`. -/
theorem lazyATPMF_approxDP {U : Type*} [DecidableEq U] {T : ℕ} (u : U)
    {m : ℕ} (hm : 2 ≤ m) {ε₁ : ℝ} (hε₁ : 0 < ε₁) :
    ApproxDP (fun x : TurnstileStream U T => (lazyATPMF x u (6 * (m : ℤ)) ε₁ hε₁).toMeasure)
      EventAddRemoveAdj ε₁
      ((Real.exp ε₁ + 1) * (((T : ℝ) + 1) * Real.exp (ε₁ / 2) * Real.exp (-ε₁ * ((8 * m : ℕ) : ℝ) / 8))) := by
  set δact : ℝ := ((T : ℝ) + 1) * Real.exp (ε₁ / 2) * Real.exp (-ε₁ * ((8 * m : ℕ) : ℝ) / 8)
  have hδact_nn : 0 ≤ δact := by positivity
  -- First show coupling bound for any stream x: lazy E ≤ ideal E + δact and ideal E ≤ lazy E + δact
  let ideal := fun x : TurnstileStream U T =>
    aboveThresholdPMF (fun a : TurnstileStream U T => fun t : Fin T => (activity a (t.val + 1) u : ℤ))
      (6 * (m : ℤ)) ε₁ hε₁ x
  have hcouple : ∀ (x : TurnstileStream U T) (E : Set (Fin (T + 1))),
      (lazyATPMF x u (6 * (m : ℤ)) ε₁ hε₁).toMeasure E ≤ (ideal x).toMeasure E + ENNReal.ofReal δact ∧
      (ideal x).toMeasure E ≤ (lazyATPMF x u (6 * (m : ℤ)) ε₁ hε₁).toMeasure E + ENNReal.ofReal δact := by
    intro x E
    let badNoise : Set (ℤ × (Fin T → ℤ)) :=
      {p | ((2 * m - 1 : ℕ) : ℤ) < |p.1| ∨ ∃ t : Fin T, ((4 * m - 1 : ℕ) : ℤ) < |p.2 t|}
    have hagree : ∀ p : ℤ × (Fin T → ℤ), p ∉ badNoise →
        lazyATRule x u (6 * (m : ℤ)) p.1 p.2 =
          aboveThresholdRule (fun t : Fin T => (activity x (t.val + 1) u : ℤ)) (6 * (m : ℤ)) p.1 p.2 := by
      intro p hp
      simp only [badNoise, Set.mem_ofPred_eq, not_or, not_exists, not_lt] at hp
      refine lazyATRule_eq_ideal_of_no_zero_halt x u (6 * (m : ℤ)) p.1 p.2 fun t => ?_
      have hρ : |p.1| ≤ ((2 * m - 1 : ℕ) : ℤ) := hp.1
      have hν : |p.2 t| ≤ ((4 * m - 1 : ℕ) : ℤ) := hp.2 t
      have hρ1 := (abs_le.mp hρ).1
      have hν2 := (abs_le.mp hν).2
      omega
    have hbad_le : (atNoisePMF T ε₁ hε₁).toMeasure badNoise ≤ ENNReal.ofReal δact := by
      refine (atNoisePMF_bad_le T hε₁ (2 * m - 1) (4 * m - 1)).trans (ENNReal.ofReal_le_ofReal ?_)
      have h1 : Real.exp (-(ε₁ / 2) * ((2 * m - 1 : ℕ) : ℝ)) =
          Real.exp (ε₁ / 2) * Real.exp (-ε₁ * ((8 * m : ℕ) : ℝ) / 8) := by
        rw [← Real.exp_add]
        congr 1
        have hcast : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [hcast]; push_cast; ring
      have h2 : Real.exp (-(ε₁ / 4) * ((4 * m - 1 : ℕ) : ℝ)) ≤
          Real.exp (ε₁ / 2) * Real.exp (-ε₁ * ((8 * m : ℕ) : ℝ) / 8) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hcast : ((4 * m - 1 : ℕ) : ℝ) = 4 * (m : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [hcast]; push_cast; linarith
      dsimp only [δact]
      have hTnn : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
      nlinarith
    have hrewL : (lazyATPMF x u (6 * (m : ℤ)) ε₁ hε₁).toMeasure E =
        (atNoisePMF T ε₁ hε₁).toMeasure ((fun p : ℤ × (Fin T → ℤ) => lazyATRule x u (6 * (m : ℤ)) p.1 p.2) ⁻¹' E) := by
      rw [lazyATPMF_eq_map_atNoise, pmf_map_toMeasure,
          Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
    have hrewI : (ideal x).toMeasure E =
        (atNoisePMF T ε₁ hε₁).toMeasure
          ((fun p : ℤ × (Fin T → ℤ) =>
            aboveThresholdRule (fun t : Fin T => (activity x (t.val + 1) u : ℤ)) (6 * (m : ℤ)) p.1 p.2) ⁻¹' E) := by
      dsimp only [ideal]
      rw [aboveThresholdPMF_eq_map_atNoise, pmf_map_toMeasure,
          Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
    constructor
    · rw [hrewL, hrewI]
      have hsub : (fun p : ℤ × (Fin T → ℤ) => lazyATRule x u (6 * (m : ℤ)) p.1 p.2) ⁻¹' E ⊆
          ((fun p : ℤ × (Fin T → ℤ) =>
            aboveThresholdRule (fun t : Fin T => (activity x (t.val + 1) u : ℤ)) (6 * (m : ℤ)) p.1 p.2) ⁻¹' E) ∪ badNoise := by
        intro p hp
        by_cases hb : p ∈ badNoise
        · exact Or.inr hb
        · left; simp only [Set.mem_preimage] at hp ⊢; rwa [← hagree p hb]
      exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add le_rfl hbad_le))
    · rw [hrewL, hrewI]
      have hsub :
          (fun p : ℤ × (Fin T → ℤ) =>
            aboveThresholdRule (fun t : Fin T => (activity x (t.val + 1) u : ℤ)) (6 * (m : ℤ)) p.1 p.2) ⁻¹' E ⊆
          ((fun p : ℤ × (Fin T → ℤ) => lazyATRule x u (6 * (m : ℤ)) p.1 p.2) ⁻¹' E) ∪ badNoise := by
        intro p hp
        by_cases hb : p ∈ badNoise
        · exact Or.inr hb
        · left; simp only [Set.mem_preimage] at hp ⊢; rwa [hagree p hb]
      exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add le_rfl hbad_le))
  -- Ideal AboveThreshold is ε₁-PureDP since activity has sensitivity 1
  have hideal_dp : PureDP (fun x => (ideal x).toMeasure) EventAddRemoveAdj ε₁ := by
    refine aboveThresholdPMF_pureDP (6 * (m : ℤ)) hε₁ fun x y hxy t => ?_
    rcases eventAddRemoveAdj_mult_shift hxy with rfl | ⟨tStar, uStar, _, _, _, _, hact⟩
    · simp
    · exact (hact (t.val + 1) u).trans (by split_ifs <;> norm_num)
  -- Combine via triangle inequality
  intro x y hxy E hE
  have hc1 := (hcouple x E).1
  have hc2 := (hcouple y E).2
  have hdp := hideal_dp x y hxy E hE
  calc
    (lazyATPMF x u (6 * (m : ℤ)) ε₁ hε₁).toMeasure E
      ≤ (ideal x).toMeasure E + ENNReal.ofReal δact := hc1
    _ ≤ ENNReal.ofReal (Real.exp ε₁) * (ideal y).toMeasure E + ENNReal.ofReal δact :=
        add_le_add hdp le_rfl
    _ ≤ ENNReal.ofReal (Real.exp ε₁) *
          ((lazyATPMF y u (6 * (m : ℤ)) ε₁ hε₁).toMeasure E + ENNReal.ofReal δact) +
        ENNReal.ofReal δact := by gcongr
    _ = ENNReal.ofReal (Real.exp ε₁) * (lazyATPMF y u (6 * (m : ℤ)) ε₁ hε₁).toMeasure E +
          ENNReal.ofReal ((Real.exp ε₁ + 1) * δact) := by
        rw [mul_add, add_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg ε₁),
            ← ENNReal.ofReal_add (mul_nonneg (Real.exp_nonneg ε₁) hδact_nn) hδact_nn]
        congr 2; ring

/-- Finitely-supported activation vector `s : U → Fin (T + 1)` where only finitely many items
have `s u ≠ Fin.last T` (`s_u < ∞`). -/
abbrev ActVec (U : Type*) (T : ℕ) := {s : U → Fin (T + 1) // Set.Finite {u : U | s u ≠ Fin.last T}}

/-- Discrete measurable space on `ActVec U T` (every subset is measurable, matching discrete `PMF`). -/
instance instMeasurableSpaceActVec (U : Type*) (T : ℕ) : MeasurableSpace (ActVec U T) := ⊤

instance instDiscreteMeasurableSpaceActVec (U : Type*) (T : ℕ) :
    DiscreteMeasurableSpace (ActVec U T) := ⟨fun _ => trivial⟩

/-- Helper: extend a finite-domain assignment `g : A → Fin (T + 1)` to an `ActVec U T` by setting
`u ∉ A` to `Fin.last T` (`∞`). -/
def extendActVec {U : Type*} [DecidableEq U] {T : ℕ} (A : Finset U) (g : A → Fin (T + 1)) :
    ActVec U T :=
  ⟨fun u => if h : u ∈ A then g ⟨u, h⟩ else Fin.last T,
    A.finite_toSet.subset (fun u hu => by
      simp only [Set.mem_ofPred_eq] at hu
      by_contra hnot
      exact hu (by simp [show u ∉ A from hnot]))⟩

lemma extendActVec_injective {U : Type*} [DecidableEq U] {T : ℕ} (A : Finset U) :
    Function.Injective (extendActVec (T := T) A) := by
  intro g₁ g₂ h
  funext ⟨u, hu⟩
  have h1 := congrFun (congrArg Subtype.val h) u
  simp [extendActVec, hu] at h1
  exact h1

open Classical in
/-- **Full-universe zero-suppressed AboveThreshold vector (`lazyATVector`)**:
independently runs `lazyATPMF` on every `u ∈ activeItems x` and deterministically outputs
`Fin.last T` (`∞`) for every unseen item `u ∉ activeItems x`. Works over ANY arbitrary (possibly
infinite) universe `U`. -/
noncomputable def lazyATVector {U : Type*} [DecidableEq U] {T : ℕ}
    (x : TurnstileStream U T) (τ : ℤ) (ε₁ : ℝ) (hε₁ : 0 < ε₁) : PMF (ActVec U T) :=
  let A := activeItems x
  let p : ActVec U T → ℝ≥0∞ := fun s =>
    if ∀ u : U, u ∉ A → s.1 u = Fin.last T then
      ∏ u ∈ A, lazyATPMF x u τ ε₁ hε₁ (s.1 u)
    else 0
  ⟨p, by
    let supp : Finset (ActVec U T) := Finset.univ.image (extendActVec A)
    have hzero : ∀ s : ActVec U T, s ∉ supp → p s = 0 := by
      intro s hs
      dsimp only [p]
      split_ifs with h
      · exfalso
        apply hs
        refine Finset.mem_image.mpr ⟨fun u : A => s.1 u.1, Finset.mem_univ _, ?_⟩
        apply Subtype.ext; funext u
        by_cases hu : u ∈ A
        · simp [extendActVec, hu]
        · simp [extendActVec, hu, h u hu]
      · rfl
    have htsum : ∑' s : ActVec U T, p s = 1 := by
      rw [tsum_eq_sum hzero, Finset.sum_image (fun a _ b _ hab => extendActVec_injective A hab)]
      have hval : ∀ g : A → Fin (T + 1),
          p (extendActVec A g) = ∏ u : A, lazyATPMF x u.1 τ ε₁ hε₁ (g u) := by
        intro g
        dsimp only [p]
        rw [ite_eq_left_iff.mpr (fun hn => absurd (fun u hu => by simp [extendActVec, hu]) hn)]
        rw [← Finset.prod_attach A]
        refine Finset.prod_congr rfl fun u _ => ?_
        simp [extendActVec, u.2]
      simp_rw [hval]
      rw [← Fintype.prod_sum (fun (u : A) (k : Fin (T + 1)) => lazyATPMF x u.1 τ ε₁ hε₁ k)]
      refine Finset.prod_eq_one fun u _ => ?_
      simpa [tsum_fintype] using (lazyATPMF x u.1 τ ε₁ hε₁).tsum_coe
    rw [← htsum]
    exact Summable.hasSum CompleteLattice.summable⟩

open Classical in
lemma lazyATVector_apply_superset {U : Type*} [DecidableEq U] {T : ℕ}
    (x : TurnstileStream U T) (τ : ℤ) (ε₁ : ℝ) (hε₁ : 0 < ε₁)
    {S : Finset U} (hS : activeItems x ⊆ S) (s : ActVec U T) :
    lazyATVector x τ ε₁ hε₁ s =
      if ∀ u : U, u ∉ S → s.1 u = Fin.last T then
        ∏ u ∈ S, lazyATPMF x u τ ε₁ hε₁ (s.1 u)
      else 0 := by
  unfold lazyATVector
  change (if ∀ u : U, u ∉ activeItems x → s.1 u = Fin.last T then
      ∏ u ∈ activeItems x, lazyATPMF x u τ ε₁ hε₁ (s.1 u) else 0) = _
  split_ifs with hA hS' hS'
  · refine Finset.prod_subset hS fun u _ hu => ?_
    rw [lazyATPMF_eq_pure_last_of_not_mem hu τ ε₁ hε₁, hA u hu, PMF.pure_apply_self]
  · exact absurd (fun u hu => hA u (fun ha => hu (hS ha))) hS'
  · push Not at hA
    rcases hA with ⟨u0, hu0A, hu0_ne⟩
    have hu0S : u0 ∈ S := by
      by_contra hnot; exact hu0_ne (hS' u0 hnot)
    symm
    refine Finset.prod_eq_zero hu0S ?_
    rw [lazyATPMF_eq_pure_last_of_not_mem hu0A τ ε₁ hε₁, PMF.pure_apply]
    simp [hu0_ne]
  · rfl

/-- **Step 1 (Full-Universe Parallel Composition with ZERO `|U|`-Dependence)**:
Releasing the full activation vector `lazyATVector x (6*m) ε₁` over ANY arbitrary (possibly
infinite) universe `U` is `(ε₁, (exp ε₁ + 1) * δ_act)`-ApproxDP under `EventAddRemoveAdj`. -/
theorem lazyATVector_approxDP {U : Type*} [DecidableEq U] {T : ℕ}
    {m : ℕ} (hm : 2 ≤ m) {ε₁ : ℝ} (hε₁ : 0 < ε₁) :
    ApproxDP (fun x : TurnstileStream U T => (lazyATVector x (6 * (m : ℤ)) ε₁ hε₁).toMeasure)
      EventAddRemoveAdj ε₁
      ((Real.exp ε₁ + 1) * (((T : ℝ) + 1) * Real.exp (ε₁ / 2) * Real.exp (-ε₁ * ((8 * m : ℕ) : ℝ) / 8))) := by
  classical
  intro x y hxy E hE
  set δ1 : ℝ := (Real.exp ε₁ + 1) * (((T : ℝ) + 1) * Real.exp (ε₁ / 2) * Real.exp (-ε₁ * ((8 * m : ℕ) : ℝ) / 8))
  rcases eventAddRemoveAdj_mult_shift hxy with rfl | ⟨tStar, uStar, _, _, _, _, hact⟩
  · have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp ε₁) := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hε₁.le)
    calc
      (lazyATVector x (6 * (m : ℤ)) ε₁ hε₁).toMeasure E
        = 1 * (lazyATVector x (6 * (m : ℤ)) ε₁ hε₁).toMeasure E := (one_mul _).symm
      _ ≤ ENNReal.ofReal (Real.exp ε₁) * (lazyATVector x (6 * (m : ℤ)) ε₁ hε₁).toMeasure E := by gcongr
      _ ≤ ENNReal.ofReal (Real.exp ε₁) * (lazyATVector x (6 * (m : ℤ)) ε₁ hε₁).toMeasure E +
            ENNReal.ofReal δ1 := le_self_add
  · let S : Finset U := activeItems x ∪ activeItems y ∪ {uStar}
    have hxS : activeItems x ⊆ S := Finset.subset_union_left.trans Finset.subset_union_left
    have hyS : activeItems y ⊆ S := Finset.subset_union_right.trans Finset.subset_union_left
    have huStarS : uStar ∈ S := Finset.mem_union_right _ (Finset.mem_singleton_self uStar)
    let Srest : Finset U := S.erase uStar
    -- For every u ≠ uStar, lazyATPMF x u = lazyATPMF y u!
    have hrest_eq : ∀ u : U, u ≠ uStar →
        lazyATPMF x u (6 * (m : ℤ)) ε₁ hε₁ = lazyATPMF y u (6 * (m : ℤ)) ε₁ hε₁ := by
      intro u hu
      have hact_eq : ∀ t : ℕ, activity x t u = activity y t u := by
        intro t
        have h1 := hact t u
        simp only [hu, false_and, ↓reduceIte] at h1
        have h0 : (activity x t u : ℤ) - (activity y t u : ℤ) = 0 := abs_nonpos_iff.mp h1
        omega
      unfold lazyATPMF
      congr 1; funext ρ; congr 1; funext ν
      unfold lazyATRule
      simp_rw [hact_eq]
    -- Represent both measures on the finite product `(Fin (T+1)) × (Srest → Fin (T+1))`
    let embed : Fin (T + 1) × (Srest → Fin (T + 1)) → ActVec U T := fun ⟨a, g⟩ =>
      extendActVec S (fun u => if h : u.1 = uStar then a else g ⟨u.1, Finset.mem_erase.mpr ⟨h, u.2⟩⟩)
    have hmeas_eq : ∀ (z : TurnstileStream U T), activeItems z ⊆ S →
        (∀ u ∈ Srest, lazyATPMF z u (6 * (m : ℤ)) ε₁ hε₁ = lazyATPMF x u (6 * (m : ℤ)) ε₁ hε₁) →
        (lazyATVector z (6 * (m : ℤ)) ε₁ hε₁).toMeasure E =
          ∑ g : Srest → Fin (T + 1),
            (∏ u : Srest, lazyATPMF x u.1 (6 * (m : ℤ)) ε₁ hε₁ (g u)) *
              (lazyATPMF z uStar (6 * (m : ℤ)) ε₁ hε₁).toMeasure {a : Fin (T + 1) | embed (a, g) ∈ E} := by
      intro z hzS hz_rest
      rw [PMF.toMeasure_apply _ hE]
      let suppS : Finset (ActVec U T) := Finset.univ.image (extendActVec S)
      have hzero : ∀ s : ActVec U T, s ∉ suppS →
          E.indicator (⇑(lazyATVector z (6 * (m : ℤ)) ε₁ hε₁)) s = 0 := by
        intro s hs
        by_cases hsE : s ∈ E
        · rw [Set.indicator_of_mem hsE, lazyATVector_apply_superset z _ _ _ hzS]
          split_ifs with h
          · exfalso; apply hs
            refine Finset.mem_image.mpr ⟨fun u : S => s.1 u.1, Finset.mem_univ _, ?_⟩
            apply Subtype.ext; funext u
            by_cases hu : u ∈ S <;> simp [extendActVec, hu, h]
          · rfl
        · exact Set.indicator_of_notMem hsE _
      rw [tsum_eq_sum hzero,
          Finset.sum_image (fun f₁ _ f₂ _ hf => extendActVec_injective S hf)]
      let eSplit : (Fin (T + 1) × (Srest → Fin (T + 1))) ≃ (S → Fin (T + 1)) :=
        { toFun := fun ⟨a, g⟩ u => if h : u.1 = uStar then a else g ⟨u.1, Finset.mem_erase.mpr ⟨h, u.2⟩⟩
          invFun := fun f => (f ⟨uStar, huStarS⟩, fun u => f ⟨u.1, Finset.mem_of_mem_erase u.2⟩)
          left_inv := fun ⟨a, g⟩ => by
            ext
            · simp
            · rename_i u
              have hne : u.1 ≠ uStar := Finset.ne_of_mem_erase u.2
              simp [hne]
          right_inv := fun f => by
            funext u
            by_cases h : u.1 = uStar
            · simp only [h, ↓reduceDIte]
              congr 1; exact Subtype.ext h.symm
            · simp [h] }
      rw [← Fintype.sum_equiv eSplit _ _ (fun _ => rfl), Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [PMF.toMeasure_apply _ MeasurableSet.of_discrete, tsum_fintype, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      change E.indicator (⇑(lazyATVector z (6 * (m : ℤ)) ε₁ hε₁)) (embed (a, g)) = _
      by_cases hmem : embed (a, g) ∈ E
      · rw [Set.indicator_of_mem hmem,
            Set.indicator_of_mem (show a ∈ {a | embed (a, g) ∈ E} from hmem)]
        rw [lazyATVector_apply_superset z _ _ _ hzS]
        rw [ite_eq_left_iff.mpr (fun hn => absurd (fun u hu => by simp [embed, extendActVec, hu]) hn)]
        rw [← Finset.mul_prod_erase S _ huStarS]
        have hhead : (embed (a, g)).1 uStar = a := by simp [embed, extendActVec, huStarS]
        rw [hhead, mul_comm]
        congr 1
        rw [← Finset.prod_attach Srest]
        refine Finset.prod_congr rfl fun u _ => ?_
        have hne : u.1 ≠ uStar := Finset.ne_of_mem_erase u.2
        have huS : u.1 ∈ S := Finset.mem_of_mem_erase u.2
        have hval : (embed (a, g)).1 u.1 = g u := by
          simp [embed, extendActVec, huS, hne]
        rw [hval, hz_rest u.1 u.2]
      · rw [Set.indicator_of_notMem hmem,
            Set.indicator_of_notMem (show a ∉ {a | embed (a, g) ∈ E} from hmem), mul_zero]
    rw [hmeas_eq x hxS (fun _ _ => rfl),
        hmeas_eq y hyS (fun u hu => (hrest_eq u (Finset.ne_of_mem_erase hu)).symm)]
    have hsum_weights :
        ∑ g : Srest → Fin (T + 1), ∏ u : Srest, lazyATPMF x u.1 (6 * (m : ℤ)) ε₁ hε₁ (g u) = 1 := by
      rw [← Fintype.prod_sum (fun (u : Srest) (k : Fin (T + 1)) => lazyATPMF x u.1 (6 * (m : ℤ)) ε₁ hε₁ k)]
      refine Finset.prod_eq_one fun u _ => ?_
      simpa [tsum_fintype] using (lazyATPMF x u.1 (6 * (m : ℤ)) ε₁ hε₁).tsum_coe
    calc
      ∑ g : Srest → Fin (T + 1),
          (∏ u : Srest, lazyATPMF x u.1 (6 * (m : ℤ)) ε₁ hε₁ (g u)) *
            (lazyATPMF x uStar (6 * (m : ℤ)) ε₁ hε₁).toMeasure {a | embed (a, g) ∈ E}
        ≤ ∑ g : Srest → Fin (T + 1),
            (∏ u : Srest, lazyATPMF x u.1 (6 * (m : ℤ)) ε₁ hε₁ (g u)) *
              (ENNReal.ofReal (Real.exp ε₁) *
                (lazyATPMF y uStar (6 * (m : ℤ)) ε₁ hε₁).toMeasure {a | embed (a, g) ∈ E} +
                ENNReal.ofReal δ1) := by
          refine Finset.sum_le_sum fun g _ => ?_
          gcongr
          exact lazyATPMF_approxDP uStar hm hε₁ x y hxy _ MeasurableSet.of_discrete
      _ = ENNReal.ofReal (Real.exp ε₁) *
            (∑ g : Srest → Fin (T + 1),
              (∏ u : Srest, lazyATPMF x u.1 (6 * (m : ℤ)) ε₁ hε₁ (g u)) *
                (lazyATPMF y uStar (6 * (m : ℤ)) ε₁ hε₁).toMeasure {a | embed (a, g) ∈ E}) +
            (∑ g : Srest → Fin (T + 1), ∏ u : Srest, lazyATPMF x u.1 (6 * (m : ℤ)) ε₁ hε₁ (g u)) *
              ENNReal.ofReal δ1 := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun g _ => ?_; ring
      _ = ENNReal.ofReal (Real.exp ε₁) *
            (∑ g : Srest → Fin (T + 1),
              (∏ u : Srest, lazyATPMF x u.1 (6 * (m : ℤ)) ε₁ hε₁ (g u)) *
                (lazyATPMF y uStar (6 * (m : ℤ)) ε₁ hε₁).toMeasure {a | embed (a, g) ∈ E}) +
            ENNReal.ofReal δ1 := by
          rw [hsum_weights, one_mul]

/-- The good-activation event `S_good(x)` of Theorem 2 Step 1 (for `w = 8 * m`):
* every activated item `u` (`s_u < T`) has `5 * m ≤ activity x (s_u + 1) u ≤ 7 * m`, and
* every unactivated item `u` (`s_u = T`) has `activity x T u < 7 * m`. -/
def goodActSet {U : Type*} [DecidableEq U] {T : ℕ}
    (x : TurnstileStream U T) (m : ℕ) : Set (ActVec U T) :=
  {s : ActVec U T |
    ∀ u : U,
      (s.1 u ≠ Fin.last T →
        5 * m ≤ activity x ((s.1 u).val + 1) u ∧ activity x ((s.1 u).val + 1) u ≤ 7 * m) ∧
      (s.1 u = Fin.last T → activity x T u < 7 * m)}

/-- **Step 1 (High-Probability Concentration on `S_good(x)`)**:
For `w = 8 * m` (`m ≥ 2`), `τ = 6 * m`,
`Pr_{s ~ lazyATVector x}[s ∉ S_good(x)] ≤ (T² + T) * exp(ε₁ / 2) * exp(-ε₁ * (8 * m) / 64)`. -/
theorem lazyATVector_bad_prob_le {U : Type*} [DecidableEq U] {T : ℕ}
    (x : TurnstileStream U T) {m : ℕ} (hm : 2 ≤ m) {ε₁ : ℝ} (hε₁ : 0 < ε₁) :
    (lazyATVector x (6 * (m : ℤ)) ε₁ hε₁).toMeasure (goodActSet x m)ᶜ ≤
      ENNReal.ofReal (((T : ℝ) ^ 2 + (T : ℝ)) * Real.exp (ε₁ / 2) *
        Real.exp (-ε₁ * ((8 * m : ℕ) : ℝ) / 64)) := by
  classical
  let A := activeItems x
  -- Bound Pr[s_u violates goodAct] for u ∈ A using |ρ| ≤ (m - 1) / 2 and |ν_t| ≤ (m - 1) / 2.
  -- Since (m - 1) / 2 ≥ m / 2 - 1, both ρ (rate ε₁/2) and ν_t (rate ε₁/4) contribute
  -- -(ε₁/4) * ((m - 1)/2) ≤ -(ε₁/4) * (m/2 - 1) = -ε₁ * (8*m) / 64 + ε₁ / 4.
  let badItem : U → Set (Fin (T + 1)) := fun u =>
    {k : Fin (T + 1) |
      ¬ ((k ≠ Fin.last T → 5 * m ≤ activity x (k.val + 1) u ∧ activity x (k.val + 1) u ≤ 7 * m) ∧
         (k = Fin.last T → activity x T u < 7 * m))}
  have hbad_single : ∀ u ∈ A,
      (lazyATPMF x u (6 * (m : ℤ)) ε₁ hε₁).toMeasure (badItem u) ≤
        ENNReal.ofReal (((T : ℝ) + 1) * Real.exp (ε₁ / 2) *
          Real.exp (-ε₁ * ((8 * m : ℕ) : ℝ) / 64)) := by
    intro u _
    let b : ℕ := (m - 1) / 2
    have hb_two : 2 * b < m := by omega
    have hb_ge : (m : ℝ) / 2 - 1 ≤ (b : ℝ) := by
      have hnat : m ≤ 2 * b + 2 := by omega
      have hreal : (m : ℝ) ≤ 2 * (b : ℝ) + 2 := by exact_mod_cast hnat
      linarith
    let badNoise : Set (ℤ × (Fin T → ℤ)) :=
      {p | (b : ℤ) < |p.1| ∨ ∃ t : Fin T, (b : ℤ) < |p.2 t|}
    have hgood_impl : ∀ p : ℤ × (Fin T → ℤ), p ∉ badNoise →
        lazyATRule x u (6 * (m : ℤ)) p.1 p.2 ∉ badItem u := by
      intro ⟨ρ, ν⟩ hp
      simp only [badNoise, Set.mem_ofPred_eq, not_or, not_exists, not_lt] at hp
      have hρ_le : |ρ| ≤ (b : ℤ) := hp.1
      have hν_le : ∀ t : Fin T, |ν t| ≤ (b : ℤ) := hp.2
      simp only [badItem, Set.mem_ofPred_eq, not_not]
      constructor
      · intro hne
        have hlt_T : (lazyATRule x u (6 * (m : ℤ)) ρ ν).val < T :=
          Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (lazyATRule x u (6 * (m : ℤ)) ρ ν).isLt)
            (fun h => hne (Fin.ext h))
        let tStar : Fin T := ⟨(lazyATRule x u (6 * (m : ℤ)) ρ ν).val, hlt_T⟩
        have hcs : lazyATRule x u (6 * (m : ℤ)) ρ ν = tStar.castSucc := Fin.ext rfl
        have hr := (lazyATRule_eq_castSucc_iff x u (6 * (m : ℤ)) ρ ν tStar).mp hcs
        have hρb := abs_le.mp hρ_le
        have hνb := abs_le.mp (hν_le tStar)
        rw [hcs]
        simp only [Fin.val_castSucc]
        constructor
        · -- Lower bound: 5 * m ≤ activity x (tStar.val + 1) u
          have : 6 * (m : ℤ) + ρ ≤ (activity x (tStar.val + 1) u : ℤ) + ν tStar := hr.1.2
          omega
        · -- Upper bound: activity x (tStar.val + 1) u ≤ 7 * m
          by_cases ht0 : tStar.val = 0
          · have ha1 : activity x (tStar.val + 1) u ≤ 1 := by
              rw [ht0]
              calc
                activity x 1 u = activity x 0 u + activityEvent u (x ⟨0, by omega⟩) :=
                  activity_succ x ⟨0, by omega⟩ u
                _ ≤ 0 + 1 := by
                  simp only [activity_zero, zero_add]
                  cases x ⟨0, by omega⟩ <;> simp [activityEvent] <;> split_ifs <;> omega
                _ = 1 := by omega
            omega
          · let prev : Fin T := ⟨tStar.val - 1, by omega⟩
            have hprev_lt : prev < tStar := by change tStar.val - 1 < tStar.val; omega
            have hnot_prev := hr.2 prev hprev_lt
            have hstep : activity x (tStar.val + 1) u ≤ activity x (prev.val + 1) u + 1 := by
              have hpeq : prev.val + 1 = tStar.val := by dsimp only [prev]; omega
              rw [hpeq, activity_succ x tStar u]
              have : activityEvent u (x tStar) ≤ 1 := by
                cases x tStar <;> simp [activityEvent] <;> split_ifs <;> omega
              omega
            by_cases hap : activity x (prev.val + 1) u = 0
            · omega
            · have hpos_prev : 0 < activity x (prev.val + 1) u := Nat.pos_of_ne_zero hap
              have hlt_prev : (activity x (prev.val + 1) u : ℤ) + ν prev < 6 * (m : ℤ) + ρ := by
                by_contra hge
                exact hnot_prev ⟨hpos_prev, not_lt.mp hge⟩
              have hνp := abs_le.mp (hν_le prev)
              omega
      · intro hlast
        have hr := (lazyATRule_eq_last_iff x u (6 * (m : ℤ)) ρ ν).mp hlast
        by_cases hT0 : T = 0
        · subst hT0; simp; omega
        · let tLast : Fin T := ⟨T - 1, by omega⟩
          have hTeq : tLast.val + 1 = T := by dsimp only [tLast]; omega
          have hnot := hr tLast
          rw [hTeq] at hnot
          by_cases ha0 : activity x T u = 0
          · omega
          · have hpos : 0 < activity x T u := Nat.pos_of_ne_zero ha0
            have hlt : (activity x T u : ℤ) + ν tLast < 6 * (m : ℤ) + ρ := by
              by_contra hge; exact hnot ⟨hpos, not_lt.mp hge⟩
            have hρb := abs_le.mp hρ_le
            have hνl := abs_le.mp (hν_le tLast)
            omega
    have hpre : (fun p : ℤ × (Fin T → ℤ) => lazyATRule x u (6 * (m : ℤ)) p.1 p.2) ⁻¹' badItem u ⊆ badNoise := by
      intro p hp
      by_contra hnot
      exact hgood_impl p hnot hp
    rw [lazyATPMF_eq_map_atNoise, pmf_map_toMeasure,
        Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
    refine (measure_mono hpre).trans ((atNoisePMF_bad_le T hε₁ b b).trans (ENNReal.ofReal_le_ofReal ?_))
    have hexp1 : Real.exp (-(ε₁ / 2) * (b : ℝ)) ≤
        Real.exp (ε₁ / 2) * Real.exp (-ε₁ * ((8 * m : ℕ) : ℝ) / 64) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      push_cast; nlinarith
    have hexp2 : Real.exp (-(ε₁ / 4) * (b : ℝ)) ≤
        Real.exp (ε₁ / 2) * Real.exp (-ε₁ * ((8 * m : ℕ) : ℝ) / 64) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      push_cast; nlinarith
    have hTnn : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
    nlinarith
  -- Union bound over u ∈ A (card A ≤ T)!
  have hsub_union :
      (goodActSet x m)ᶜ ∩ {s : ActVec U T | ∀ u, u ∉ A → s.1 u = Fin.last T} ⊆
        ⋃ u ∈ A, {s : ActVec U T | s.1 u ∈ badItem u} := by
    rintro s ⟨hnot_good, hsupp⟩
    simp only [Set.mem_compl_iff, goodActSet, Set.mem_ofPred_eq, not_forall] at hnot_good
    rcases hnot_good with ⟨u, hu⟩
    have huA : u ∈ A := by
      by_contra hnotA
      apply hu
      have hlast : s.1 u = Fin.last T := hsupp u hnotA
      refine ⟨fun hne => absurd hlast hne, fun _ => ?_⟩
      rw [activity_eq_zero_of_not_mem_activeItems hnotA T]; omega
    exact Set.mem_biUnion huA hu
  -- Marginal of lazyATVector at coordinate u ∈ A equals lazyATPMF x u!
  have hmarg : ∀ u ∈ A,
      (lazyATVector x (6 * (m : ℤ)) ε₁ hε₁).toMeasure {s : ActVec U T | s.1 u ∈ badItem u} =
        (lazyATPMF x u (6 * (m : ℤ)) ε₁ hε₁).toMeasure (badItem u) := by
    intro u huA
    let Arest : Finset U := A.erase u
    rw [PMF.toMeasure_apply _ MeasurableSet.of_discrete,
        PMF.toMeasure_apply _ MeasurableSet.of_discrete]
    let suppA : Finset (ActVec U T) := Finset.univ.image (extendActVec A)
    have hzero : ∀ s : ActVec U T, s ∉ suppA →
        ({s : ActVec U T | s.1 u ∈ badItem u}).indicator (⇑(lazyATVector x (6 * (m : ℤ)) ε₁ hε₁)) s = 0 := by
      intro s hs
      by_cases hsB : s.1 u ∈ badItem u
      · rw [Set.indicator_of_mem (show s ∈ {s | s.1 u ∈ badItem u} from hsB),
            lazyATVector_apply_superset x _ _ _ (Finset.Subset.refl A)]
        split_ifs with h
        · exfalso; apply hs
          refine Finset.mem_image.mpr ⟨fun v : A => s.1 v.1, Finset.mem_univ _, ?_⟩
          apply Subtype.ext; funext v
          by_cases hv : v ∈ A <;> simp [extendActVec, hv, h]
        · rfl
      · exact Set.indicator_of_notMem (show s ∉ {s | s.1 u ∈ badItem u} from hsB) _
    rw [tsum_eq_sum hzero, Finset.sum_image (fun f₁ _ f₂ _ hf => extendActVec_injective A hf),
        tsum_fintype]
    let eSplit : (Fin (T + 1) × (Arest → Fin (T + 1))) ≃ (A → Fin (T + 1)) :=
      { toFun := fun ⟨a, g⟩ v => if h : v.1 = u then a else g ⟨v.1, Finset.mem_erase.mpr ⟨h, v.2⟩⟩
        invFun := fun f => (f ⟨u, huA⟩, fun v => f ⟨v.1, Finset.mem_of_mem_erase v.2⟩)
        left_inv := fun ⟨a, g⟩ => by
          ext
          · simp
          · rename_i v; simp [Finset.ne_of_mem_erase v.2]
        right_inv := fun f => by
          funext v
          by_cases h : v.1 = u
          · simp only [h, ↓reduceDIte]; congr 1; exact Subtype.ext h.symm
          · simp [h] }
    rw [← Fintype.sum_equiv eSplit _ _ (fun _ => rfl), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hsum_w : ∑ g : Arest → Fin (T + 1), ∏ v : Arest, lazyATPMF x v.1 (6 * (m : ℤ)) ε₁ hε₁ (g v) = 1 := by
      rw [← Fintype.prod_sum (fun (v : Arest) (k : Fin (T + 1)) => lazyATPMF x v.1 (6 * (m : ℤ)) ε₁ hε₁ k)]
      refine Finset.prod_eq_one fun v _ => ?_
      simpa [tsum_fintype] using (lazyATPMF x v.1 (6 * (m : ℤ)) ε₁ hε₁).tsum_coe
    by_cases ha : a ∈ badItem u
    · rw [Set.indicator_of_mem ha]
      have hterm : ∀ g : Arest → Fin (T + 1),
          ({s : ActVec U T | s.1 u ∈ badItem u}).indicator (⇑(lazyATVector x (6 * (m : ℤ)) ε₁ hε₁))
            (extendActVec A (eSplit (a, g))) =
          lazyATPMF x u (6 * (m : ℤ)) ε₁ hε₁ a *
            ∏ v : Arest, lazyATPMF x v.1 (6 * (m : ℤ)) ε₁ hε₁ (g v) := by
        intro g
        have hval_u : (extendActVec A (eSplit (a, g))).1 u = a := by simp [extendActVec, huA, eSplit]
        rw [Set.indicator_of_mem (show extendActVec A (eSplit (a, g)) ∈ {s : ActVec U T | s.1 u ∈ badItem u} by
          show (extendActVec A (eSplit (a, g))).1 u ∈ badItem u; rw [hval_u]; exact ha)]
        rw [lazyATVector_apply_superset x _ _ _ (Finset.Subset.refl A)]
        rw [ite_eq_left_iff.mpr (fun hn => absurd (fun v hv => by simp [extendActVec, hv]) hn)]
        rw [← Finset.mul_prod_erase A _ huA, hval_u]
        congr 1
        rw [← Finset.prod_attach Arest]
        refine Finset.prod_congr rfl fun v _ => ?_
        have hne : v.1 ≠ u := Finset.ne_of_mem_erase v.2
        have hvA : v.1 ∈ A := Finset.mem_of_mem_erase v.2
        have hval_v : (extendActVec A (eSplit (a, g))).1 v.1 = g v := by
          simp [extendActVec, hvA, eSplit, hne]
        rw [hval_v]
      simp_rw [hterm, ← Finset.mul_sum, hsum_w, mul_one]
    · rw [Set.indicator_of_notMem ha]
      refine Finset.sum_eq_zero fun g _ => ?_
      have hval_u : (extendActVec A (eSplit (a, g))).1 u = a := by simp [extendActVec, huA, eSplit]
      exact Set.indicator_of_notMem (show extendActVec A (eSplit (a, g)) ∉ {s : ActVec U T | s.1 u ∈ badItem u} by
        show (extendActVec A (eSplit (a, g))).1 u ∉ badItem u; rw [hval_u]; exact ha) _
  -- Support has measure 1 so intersecting with support preserves measure
  have hsupp_zero : (lazyATVector x (6 * (m : ℤ)) ε₁ hε₁).toMeasure
      {s : ActVec U T | ∀ u, u ∉ A → s.1 u = Fin.last T}ᶜ = 0 := by
    rw [PMF.toMeasure_apply _ MeasurableSet.of_discrete]
    refine tsum_eq_zero_iff.mpr fun s => ?_
    by_cases hs : ∀ u, u ∉ A → s.1 u = Fin.last T
    · exact Set.indicator_of_notMem (show s ∉ {s : ActVec U T | ∀ u, u ∉ A → s.1 u = Fin.last T}ᶜ from
        fun hc => hc hs) _
    · rw [Set.indicator_of_mem (Set.mem_compl hs),
          lazyATVector_apply_superset x _ _ _ (Finset.Subset.refl A),
          ite_eq_right_iff.mpr (fun h => absurd h hs)]
  have hinter_eq : (lazyATVector x (6 * (m : ℤ)) ε₁ hε₁).toMeasure (goodActSet x m)ᶜ ≤
      (lazyATVector x (6 * (m : ℤ)) ε₁ hε₁).toMeasure
        ((goodActSet x m)ᶜ ∩ {s : ActVec U T | ∀ u, u ∉ A → s.1 u = Fin.last T}) := by
    have hcov : (goodActSet x m)ᶜ ⊆
        ((goodActSet x m)ᶜ ∩ {s : ActVec U T | ∀ u, u ∉ A → s.1 u = Fin.last T}) ∪
          {s : ActVec U T | ∀ u, u ∉ A → s.1 u = Fin.last T}ᶜ := by
      intro s hs
      by_cases h : ∀ u, u ∉ A → s.1 u = Fin.last T
      · exact Or.inl ⟨hs, h⟩
      · exact Or.inr h
    calc
      (lazyATVector x (6 * (m : ℤ)) ε₁ hε₁).toMeasure (goodActSet x m)ᶜ
        ≤ (lazyATVector x (6 * (m : ℤ)) ε₁ hε₁).toMeasure
            ((goodActSet x m)ᶜ ∩ {s | ∀ u, u ∉ A → s.1 u = Fin.last T}) +
          (lazyATVector x (6 * (m : ℤ)) ε₁ hε₁).toMeasure
            {s | ∀ u, u ∉ A → s.1 u = Fin.last T}ᶜ :=
          (measure_mono hcov).trans (measure_union_le _ _)
      _ = _ := by rw [hsupp_zero, add_zero]
  calc
    (lazyATVector x (6 * (m : ℤ)) ε₁ hε₁).toMeasure (goodActSet x m)ᶜ
      ≤ (lazyATVector x (6 * (m : ℤ)) ε₁ hε₁).toMeasure
          (⋃ u ∈ A, {s : ActVec U T | s.1 u ∈ badItem u}) :=
        hinter_eq.trans (measure_mono hsub_union)
    _ ≤ ∑ u ∈ A, (lazyATVector x (6 * (m : ℤ)) ε₁ hε₁).toMeasure {s : ActVec U T | s.1 u ∈ badItem u} :=
        measure_biUnion_finset_le A _
    _ = ∑ u ∈ A, (lazyATPMF x u (6 * (m : ℤ)) ε₁ hε₁).toMeasure (badItem u) :=
        Finset.sum_congr rfl fun u hu => hmarg u hu
    _ ≤ ∑ _u ∈ A, ENNReal.ofReal (((T : ℝ) + 1) * Real.exp (ε₁ / 2) *
          Real.exp (-ε₁ * ((8 * m : ℕ) : ℝ) / 64)) :=
        Finset.sum_le_sum fun u hu => hbad_single u hu
    _ ≤ ENNReal.ofReal (((T : ℝ) ^ 2 + (T : ℝ)) * Real.exp (ε₁ / 2) *
          Real.exp (-ε₁ * ((8 * m : ℕ) : ℝ) / 64)) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hA_le : (A.card : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr (activeItems_card_le x)
        have hpos_r : 0 ≤ ((T : ℝ) + 1) * Real.exp (ε₁ / 2) * Real.exp (-ε₁ * ((8 * m : ℕ) : ℝ) / 64) := by
          positivity
        calc
          (A.card : ℝ) * (((T : ℝ) + 1) * Real.exp (ε₁ / 2) * Real.exp (-ε₁ * ((8 * m : ℕ) : ℝ) / 64))
            ≤ (T : ℝ) * (((T : ℝ) + 1) * Real.exp (ε₁ / 2) * Real.exp (-ε₁ * ((8 * m : ℕ) : ℝ) / 64)) :=
              mul_le_mul_of_nonneg_right hA_le hpos_r
          _ = ((T : ℝ) ^ 2 + (T : ℝ)) * Real.exp (ε₁ / 2) * Real.exp (-ε₁ * ((8 * m : ℕ) : ℝ) / 64) := by
              ring

/-- Finite set of activated items `H_act(s) = {u | s u ≠ Fin.last T}` for `s : ActVec U T`. -/
noncomputable def actHeavySet {U : Type*} {T : ℕ} (s : ActVec U T) : Finset U :=
  s.2.toFinset

lemma mem_actHeavySet {U : Type*} {T : ℕ} (s : ActVec U T) (u : U) :
    u ∈ actHeavySet s ↔ s.1 u ≠ Fin.last T := by
  simp [actHeavySet]

/-- **Deterministic properties (a) and (b) of `S_good(x)` for BOTH `x` and every `EventAddRemoveAdj`
neighbor `y`** (Step 1 of Theorem 2):
for `s ∈ goodActSet x m` (`w = 8 * m`, `m ≥ 2`) and `EventAddRemoveAdj x y`:
* (a1) every `u ∈ actHeavySet s` has `4 * m ≤ activity y ((s.1 u).val + 1) u ≤ 8 * m`,
* (a2) `(actHeavySet s).card * (4 * m) ≤ T` (so `|H_act(s)| ≤ 2 * T / w`),
* (b) every `u` and `k : Fin T` with `k.val < (s.1 u).val` has `activity y (k.val + 1) u ≤ 8 * m`. -/
lemma goodActSet_neighbor_props {U : Type*} [DecidableEq U] {T : ℕ}
    {x y : TurnstileStream U T} (hxy : EventAddRemoveAdj x y)
    {m : ℕ} (hm : 2 ≤ m) {s : ActVec U T} (hs : s ∈ goodActSet x m) :
    (∀ u ∈ actHeavySet s,
      4 * m ≤ activity y ((s.1 u).val + 1) u ∧ activity y ((s.1 u).val + 1) u ≤ 8 * m) ∧
    (actHeavySet s).card * (4 * m) ≤ T ∧
    (∀ u : U, ∀ k : Fin T, k.val < (s.1 u).val → activity y (k.val + 1) u ≤ 8 * m) := by
  have hact_diff : ∀ t u, |(activity x t u : ℤ) - (activity y t u : ℤ)| ≤ 1 := by
    intro t u
    rcases eventAddRemoveAdj_mult_shift hxy with rfl | ⟨_, _, _, _, _, _, hact⟩
    · simp
    · exact (hact t u).trans (by split_ifs <;> norm_num)
  have ha1 : ∀ u ∈ actHeavySet s,
      4 * m ≤ activity y ((s.1 u).val + 1) u ∧ activity y ((s.1 u).val + 1) u ≤ 8 * m := by
    intro u hu
    have hne : s.1 u ≠ Fin.last T := (mem_actHeavySet s u).mp hu
    have hgx := (hs u).1 hne
    have hd := abs_le.mp (hact_diff ((s.1 u).val + 1) u)
    omega
  have ha2 : (actHeavySet s).card * (4 * m) ≤ T := by
    calc
      (actHeavySet s).card * (4 * m)
        = ∑ _u ∈ actHeavySet s, (4 * m) := by simp [Finset.sum_const]
      _ ≤ ∑ u ∈ actHeavySet s, activity y T u := by
          refine Finset.sum_le_sum fun u hu => ?_
          have hne : s.1 u ≠ Fin.last T := (mem_actHeavySet s u).mp hu
          have hle_T : (s.1 u).val + 1 ≤ T := by
            have hlt : (s.1 u).val < T :=
              Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (s.1 u).isLt) (fun h => hne (Fin.ext h))
            omega
          exact (ha1 u hu).1.trans (activity_mono y u hle_T)
      _ ≤ min T T := sum_activity_le_min y (actHeavySet s) T
      _ = T := min_self T
  have hb : ∀ u : U, ∀ k : Fin T, k.val < (s.1 u).val → activity y (k.val + 1) u ≤ 8 * m := by
    intro u k hk
    have hd := abs_le.mp (hact_diff (k.val + 1) u)
    by_cases hlast : s.1 u = Fin.last T
    · have hgx := (hs u).2 hlast
      have hmono : activity x (k.val + 1) u ≤ activity x T u :=
        activity_mono x u (Nat.succ_le_of_lt k.isLt)
      omega
    · have hgx := (hs u).1 hlast
      have hmono := activity_mono x u (show k.val + 1 ≤ (s.1 u).val + 1 by omega)
      omega
  exact ⟨ha1, ha2, hb⟩

/-! #### 5.3 Step 2: Light Binary Tree Split (`coreLightCount`, `coreLightDelta`, `coreHeavyCount`) -/

/-- Light presence indicator `q_t(u; s) = 1[p_t(u) = 1 ∧ t ≤ (s u).val ∧ m_t(u) ≤ w]`
(note: for 1-indexed step `t = k.val + 1`, `t ≤ (s u).val ↔ k.val < (s u).val`). -/
def coreLightInd {U : Type*} [DecidableEq U] {T : ℕ} (mode : PresenceMode)
    (x : TurnstileStream U T) (s : ActVec U T) (w : ℕ) (t : ℕ) (u : U) : ℝ :=
  if presenceBool mode (mult x t u) ∧ t ≤ (s.1 u).val ∧ activity x t u ≤ w then 1 else 0

/-- Light distinct count `D_t^L(x; s) = ∑_{u ∈ activeItems x} q_t(u; s)`. -/
def coreLightCount {U : Type*} [DecidableEq U] {T : ℕ} (mode : PresenceMode)
    (x : TurnstileStream U T) (s : ActVec U T) (w : ℕ) (t : ℕ) : ℝ :=
  ∑ u ∈ activeItems x, coreLightInd mode x s w t u

/-- Heavy distinct count `D_t^H(x; s) = ∑_{u ∈ actHeavySet s, (s u).val < t} p_t(u)`. -/
noncomputable def coreHeavyCount {U : Type*} [DecidableEq U] {T : ℕ} (mode : PresenceMode)
    (x : TurnstileStream U T) (s : ActVec U T) (t : ℕ) : ℝ :=
  ∑ u ∈ actHeavySet s, if (s.1 u).val < t then presenceInd mode (mult x t u) else 0

@[simp]
lemma coreLightCount_zero {U : Type*} [DecidableEq U] {T : ℕ} (mode : PresenceMode)
    (x : TurnstileStream U T) (s : ActVec U T) (w : ℕ) :
    coreLightCount mode x s w 0 = 0 := by
  simp [coreLightCount, coreLightInd]

/-- Exact light/heavy decomposition on `goodActSet x m` (`w = 8 * m`):
for every step `k : Fin T`, `D_{k+1}(x) = D_{k+1}^L(x; s) + D_{k+1}^H(x; s)`. -/
lemma core_count_decomp_on_good {U : Type*} [DecidableEq U] {T : ℕ} (mode : PresenceMode)
    {x : TurnstileStream U T} {m : ℕ} (hm : 2 ≤ m) {s : ActVec U T} (hs : s ∈ goodActSet x m)
    (k : Fin T) :
    (distinctCount mode x (k.val + 1) : ℝ) =
      coreLightCount mode x s (8 * m) (k.val + 1) + coreHeavyCount mode x s (k.val + 1) := by
  have hprops := goodActSet_neighbor_props (eventAddRemoveAdj_refl x) hm hs
  let S : Finset U := activeItems x ∪ actHeavySet s
  rw [distinctCount_eq_sum_superset mode x (k.val + 1) Finset.subset_union_left]
  push_cast
  simp_rw [← presenceInd_eq_cast_presenceNat]
  have hL : coreLightCount mode x s (8 * m) (k.val + 1) =
      ∑ u ∈ S, coreLightInd mode x s (8 * m) (k.val + 1) u := by
    unfold coreLightCount
    refine Finset.sum_subset Finset.subset_union_left fun u _ hu => ?_
    unfold coreLightInd
    rw [mult_eq_zero_of_not_mem_activeItems hu, presenceBool_zero]
    simp
  have hH : coreHeavyCount mode x s (k.val + 1) =
      ∑ u ∈ S, if (s.1 u).val < k.val + 1 then presenceInd mode (mult x (k.val + 1) u) else 0 := by
    unfold coreHeavyCount
    refine Finset.sum_subset Finset.subset_union_right fun u _ hu => ?_
    have hlast : s.1 u = Fin.last T := by
      by_contra hne; exact hu ((mem_actHeavySet s u).mpr hne)
    have hnot : ¬ (s.1 u).val < k.val + 1 := by rw [hlast]; simp
    simp [hnot]
  rw [hL, hH, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hk : k.val < (s.1 u).val
  · have hle : k.val + 1 ≤ (s.1 u).val := hk
    have hnot : ¬ (s.1 u).val < k.val + 1 := by omega
    have hact_le : activity x (k.val + 1) u ≤ 8 * m := hprops.2.2 u k hk
    unfold coreLightInd presenceInd
    simp [hle, hnot, hact_le]
  · have hlt : (s.1 u).val < k.val + 1 := by omega
    have hnot : ¬ k.val + 1 ≤ (s.1 u).val := by omega
    unfold coreLightInd
    simp [hlt, hnot]

/-- Light increment stream `Δ_k D^L(x; s) = D_{k+1}^L(x; s) - D_k^L(x; s)` for `k : Fin T`. -/
def coreLightDelta {U : Type*} [DecidableEq U] {T : ℕ} (mode : PresenceMode)
    (s : ActVec U T) (w : ℕ) (x : TurnstileStream U T) (k : Fin T) : ℝ :=
  coreLightCount mode x s w (k.val + 1) - coreLightCount mode x s w k.val

lemma coreLightDelta_prefix_sum {U : Type*} [DecidableEq U] {T : ℕ} (mode : PresenceMode)
    (s : ActVec U T) (w : ℕ) (x : TurnstileStream U T) :
    ∀ k : ℕ, k ≤ T →
      (∑ i : Fin T, if i.val < k then coreLightDelta mode s w x i else 0) =
        coreLightCount mode x s w k
  | 0, _ => by simp
  | k + 1, hk => by
    have ih := coreLightDelta_prefix_sum mode s w x k (Nat.le_of_succ_le hk)
    let fk : Fin T := ⟨k, hk⟩
    have hsplit : ∀ i : Fin T,
        (if i.val < k + 1 then coreLightDelta mode s w x i else 0) =
          (if i.val < k then coreLightDelta mode s w x i else 0) +
            (if i = fk then coreLightDelta mode s w x i else 0) := by
      intro i
      by_cases hik : i = fk
      · subst hik; simp [fk]
      · have hne : i.val ≠ k := fun h => hik (Fin.ext h)
        have hiff : i.val < k + 1 ↔ i.val < k := by omega
        simp [hik, hiff]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    unfold coreLightDelta at *
    dsimp only [fk]
    linarith

lemma coreLightDelta_interval_sum {U : Type*} [DecidableEq U] {T : ℕ} (mode : PresenceMode)
    (s : ActVec U T) (w : ℕ) (x : TurnstileStream U T) {a b : ℕ} (hab : a ≤ b) :
    (∑ i : Fin T, if a ≤ i.val ∧ i.val < b then coreLightDelta mode s w x i else 0) =
      coreLightCount mode x s w (min b T) - coreLightCount mode x s w (min a T) := by
  have hb := coreLightDelta_prefix_sum mode s w x (min b T) (min_le_right b T)
  have ha := coreLightDelta_prefix_sum mode s w x (min a T) (min_le_right a T)
  have hsub :
      (∑ i : Fin T, if i.val < min b T then coreLightDelta mode s w x i else 0) -
        (∑ i : Fin T, if i.val < min a T then coreLightDelta mode s w x i else 0) =
      ∑ i : Fin T, if a ≤ i.val ∧ i.val < b then coreLightDelta mode s w x i else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hilt : i.val < T := i.isLt
    by_cases h1 : i.val < b
    · by_cases h2 : i.val < a
      · have h1m : i.val < min b T := lt_min h1 hilt
        have h2m : i.val < min a T := lt_min h2 hilt
        have hnot : ¬ (a ≤ i.val ∧ i.val < b) := by omega
        simp [h1m, h2m, hnot]
      · have h1m : i.val < min b T := lt_min h1 hilt
        have h2m : ¬ i.val < min a T := by omega
        have hmid : a ≤ i.val ∧ i.val < b := ⟨Nat.le_of_not_lt h2, h1⟩
        simp [h1m, h2m, hmid]
    · have h1m : ¬ i.val < min b T := by omega
      have h2m : ¬ i.val < min a T := by omega
      have hnot : ¬ (a ≤ i.val ∧ i.val < b) := by omega
      simp [h1m, h2m, hnot]
  linarith

/-- **Step 2 (Unconditional Tree `ℓ₂`-Sensitivity Bound for `coreLightDelta`)**:
For EVERY `s : ActVec U T` (no `S_good` condition needed) and every `EventAddRemoveAdj x y`,
the depth-`L` dyadic tree on `coreLightDelta mode s w` has squared `ℓ₂`-sensitivity at most
`4 * (w + 3) * (L + 1)`. -/
theorem coreLightTree_l2_sq_le {U : Type*} [DecidableEq U] {T : ℕ} (mode : PresenceMode)
    (s : ActVec U T) (w L : ℕ) {x y : TurnstileStream U T} (hxy : EventAddRemoveAdj x y) :
    ∑ node : DyadicNode L,
        (dyadicNodeSum L (coreLightDelta mode s w x) node -
          dyadicNodeSum L (coreLightDelta mode s w y) node) ^ 2 ≤
      (2 : ℝ) ^ 2 * ((w + 3 : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ) := by
  rcases eventAddRemoveAdj_mult_shift hxy with rfl | ⟨tStar, uStar, σ, _, hne, hmult, hact⟩
  · simp; positivity
  · let S : Finset U := activeItems x ∪ activeItems y ∪ {uStar}
    have hlight_diff : ∀ t : ℕ,
        coreLightCount mode x s w t - coreLightCount mode y s w t =
          coreLightInd mode x s w t uStar - coreLightInd mode y s w t uStar := by
      intro t
      have hL_x : coreLightCount mode x s w t = ∑ u ∈ S, coreLightInd mode x s w t u := by
        unfold coreLightCount
        refine Finset.sum_subset (Finset.subset_union_left.trans Finset.subset_union_left) fun u _ hu => ?_
        unfold coreLightInd; rw [mult_eq_zero_of_not_mem_activeItems hu, presenceBool_zero]; simp
      have hL_y : coreLightCount mode y s w t = ∑ u ∈ S, coreLightInd mode y s w t u := by
        unfold coreLightCount
        refine Finset.sum_subset (Finset.subset_union_right.trans Finset.subset_union_left) fun u _ hu => ?_
        unfold coreLightInd; rw [mult_eq_zero_of_not_mem_activeItems hu, presenceBool_zero]; simp
      rw [hL_x, hL_y, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_single uStar (fun u _ hu => ?_)
        (fun hn => absurd (Finset.mem_union_right _ (Finset.mem_singleton_self uStar)) hn)
      have hm : mult x t u = mult y t u := by
        have h1 := hmult t u; simp only [hu, false_and, ↓reduceIte] at h1; exact sub_eq_zero.mp h1
      have ha : activity x t u = activity y t u := by
        have h1 := hact t u; simp only [hu, false_and, ↓reduceIte] at h1
        have h0 := abs_nonpos_iff.mp h1; omega
      simp [coreLightInd, hm, ha]
    have hlight_abs : ∀ t : ℕ, |coreLightCount mode x s w t - coreLightCount mode y s w t| ≤ 1 := by
      intro t; rw [hlight_diff t]; unfold coreLightInd; split_ifs <;> norm_num
    refine dyadicTree_l2_sq_le _ _ (by norm_num : (0 : ℝ) ≤ 2) ?_ ?_
    · -- Exact support bound `≤ w + 3`: pick `z ∈ {x, y}` with `activity z ≤ activity (other)`!
      have hsmall : ∃ z : TurnstileStream U T,
          (∀ t, activity z t uStar ≤ activity x t uStar ∧ activity z t uStar ≤ activity y t uStar) ∧
          (∀ k ≠ tStar, z k = x k ∧ z k = y k) := by
        rcases hxy with rfl | ⟨tS, hneS, hnoop⟩
        · exact ⟨x, fun _ => ⟨le_rfl, le_rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩
        · have htS_eq : tS = tStar := by
            by_contra hne_ts
            have h1 := hneS tStar (Ne.symm hne_ts)
            have h2 := hmult (tStar.val + 1) uStar
            have h3 := hmult tStar.val uStar
            rw [mult_succ, mult_succ, h1] at h2
            simp only [true_and, Nat.lt_succ_self, lt_irrefl, ↓reduceIte] at h2 h3
            omega
          subst htS_eq
          rcases hnoop with hx0 | hy0
          · refine ⟨x, fun t => ⟨le_rfl, ?_⟩, fun k hk => ⟨rfl, hne k hk⟩⟩
            have hd := activity_diff_of_eq_off_one hne t uStar
            rw [hx0] at hd
            simp only [activityEvent, Nat.cast_zero, zero_sub] at hd
            split_ifs at hd <;> omega
          · refine ⟨y, fun t => ⟨?_, le_rfl⟩, fun k hk => ⟨(hne k hk).symm, rfl⟩⟩
            have hd := activity_diff_of_eq_off_one hne t uStar
            rw [hy0] at hd
            simp only [activityEvent, Nat.cast_zero, sub_zero] at hd
            split_ifs at hd <;> omega
      rcases hsmall with ⟨z, hz_le, hz_eq⟩
      let actZ : Finset (Fin T) :=
        Finset.univ.filter fun k : Fin T => activityEvent uStar (z k) = 1 ∧ activity z (k.val + 1) uStar ≤ w + 1
      let actS : Finset (Fin T) :=
        Finset.univ.filter fun k : Fin T => k.val = (s.1 uStar).val
      have hsub : (Finset.univ.filter fun k : Fin T =>
            coreLightDelta mode s w x k ≠ coreLightDelta mode s w y k) ⊆
          actZ ∪ {tStar} ∪ actS := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        by_contra hnot
        simp only [Finset.mem_union, Finset.mem_singleton, actZ, actS, Finset.mem_filter,
          Finset.mem_univ, true_and, not_or, not_and] at hnot
        rcases hnot with ⟨⟨hnotZ, hne_tStar⟩, hne_s⟩
        have hzk_x : z k = x k := (hz_eq k hne_tStar).1
        have hzk_y : z k = y k := (hz_eq k hne_tStar).2
        have hks_iff : k.val + 1 ≤ (s.1 uStar).val ↔ k.val ≤ (s.1 uStar).val := by omega
        apply hk
        unfold coreLightDelta
        have hd1 := hlight_diff (k.val + 1)
        have hd0 := hlight_diff k.val
        by_cases ha_ev : activityEvent uStar (z k) = 1
        · have hgt : w + 1 < activity z (k.val + 1) uStar := Nat.lt_of_not_ge (hnotZ ha_ev)
          have hzk_gt : w < activity z k.val uStar := by
            rw [activity_succ z k uStar, ha_ev] at hgt; omega
          have hxk_gt : w < activity x k.val uStar := lt_of_lt_of_le hzk_gt (hz_le k.val).1
          have hyk_gt : w < activity y k.val uStar := lt_of_lt_of_le hzk_gt (hz_le k.val).2
          have hxk1_gt : w < activity x (k.val + 1) uStar :=
            lt_of_lt_of_le hxk_gt (activity_mono x uStar (Nat.le_succ _))
          have hyk1_gt : w < activity y (k.val + 1) uStar :=
            lt_of_lt_of_le hyk_gt (activity_mono y uStar (Nat.le_succ _))
          have h01 : coreLightInd mode x s w (k.val + 1) uStar = 0 := by
            unfold coreLightInd; simp [Nat.not_le.mpr hxk1_gt]
          have h02 : coreLightInd mode y s w (k.val + 1) uStar = 0 := by
            unfold coreLightInd; simp [Nat.not_le.mpr hyk1_gt]
          have h03 : coreLightInd mode x s w k.val uStar = 0 := by
            unfold coreLightInd; simp [Nat.not_le.mpr hxk_gt]
          have h04 : coreLightInd mode y s w k.val uStar = 0 := by
            unfold coreLightInd; simp [Nat.not_le.mpr hyk_gt]
          rw [h01, h02] at hd1; rw [h03, h04] at hd0
          linarith
        · have ha0 : activityEvent uStar (z k) = 0 := by
            cases hzk : z k with
            | insert v => rw [hzk] at ha_ev; by_cases hv : v = uStar <;> simp [activityEvent, hv] at ha_ev ⊢
            | delete v => rw [hzk] at ha_ev; by_cases hv : v = uStar <;> simp [activityEvent, hv] at ha_ev ⊢
            | noop => rfl
          have hd0_ev : deltaEvent uStar (z k) = 0 := by
            have := abs_deltaEvent_eq_activityEvent uStar (z k)
            rw [ha0] at this; simp at this; exact this
          have hmx : mult x (k.val + 1) uStar = mult x k.val uStar := by
            rw [mult_succ, ← hzk_x, hd0_ev, add_zero]
          have hmy : mult y (k.val + 1) uStar = mult y k.val uStar := by
            rw [mult_succ, ← hzk_y, hd0_ev, add_zero]
          have hax : activity x (k.val + 1) uStar = activity x k.val uStar := by
            rw [activity_succ, ← hzk_x, ha0, add_zero]
          have hay : activity y (k.val + 1) uStar = activity y k.val uStar := by
            rw [activity_succ, ← hzk_y, ha0, add_zero]
          have heqx : coreLightInd mode x s w (k.val + 1) uStar = coreLightInd mode x s w k.val uStar := by
            unfold coreLightInd; rw [hmx, hax]
            by_cases h1 : k.val ≤ (s.1 uStar).val <;> simp [h1, hks_iff]
          have heqy : coreLightInd mode y s w (k.val + 1) uStar = coreLightInd mode y s w k.val uStar := by
            unfold coreLightInd; rw [hmy, hay]
            by_cases h1 : k.val ≤ (s.1 uStar).val <;> simp [h1, hks_iff]
          rw [heqx, heqy] at hd1
          linarith
      have hcard_actZ : actZ.card ≤ w + 1 := by
        -- Map k ∈ actZ to activity z (k.val + 1) uStar ∈ Icc 1 (w + 1); strictly increasing hence injective!
        let f : Fin T → ℕ := fun k => activity z (k.val + 1) uStar
        have hf_maps : Set.MapsTo f (actZ : Set (Fin T)) (Finset.Icc 1 (w + 1) : Set ℕ) := by
          intro k hk
          simp only [Finset.mem_coe, actZ, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_Icc] at hk ⊢
          refine ⟨?_, hk.2⟩
          dsimp only [f]
          rw [activity_succ z k uStar, hk.1]; omega
        have hf_inj : Set.InjOn f (actZ : Set (Fin T)) := by
          intro k₁ hk₁ k₂ hk₂ heq
          simp only [Finset.mem_coe, actZ, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
          by_contra hne_k
          rcases lt_or_gt_of_ne hne_k with hlt | hgt
          · have hmono : activity z (k₁.val + 1) uStar ≤ activity z k₂.val uStar :=
              activity_mono z uStar hlt
            have hstep : activity z (k₂.val + 1) uStar = activity z k₂.val uStar + 1 := by
              rw [activity_succ z k₂ uStar, hk₂.1]
            dsimp only [f] at heq
            omega
          · have hmono : activity z (k₂.val + 1) uStar ≤ activity z k₁.val uStar :=
              activity_mono z uStar hgt
            have hstep : activity z (k₁.val + 1) uStar = activity z k₁.val uStar + 1 := by
              rw [activity_succ z k₁ uStar, hk₁.1]
            dsimp only [f] at heq
            omega
        calc
          actZ.card ≤ (Finset.Icc 1 (w + 1)).card := Finset.card_le_card_of_injOn f hf_maps hf_inj
          _ = w + 1 := by simp
      have hcard_actS : actS.card ≤ 1 := by
        refine Finset.card_le_one.mpr fun k₁ hk₁ k₂ hk₂ => ?_
        simp only [actS, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
        exact Fin.ext (hk₁.trans hk₂.symm)
      calc
        (Finset.univ.filter fun k : Fin T =>
            coreLightDelta mode s w x k ≠ coreLightDelta mode s w y k).card
          ≤ (actZ ∪ {tStar} ∪ actS).card := Finset.card_le_card hsub
        _ ≤ (actZ ∪ {tStar}).card + actS.card := Finset.card_union_le _ _
        _ ≤ actZ.card + ({tStar} : Finset (Fin T)).card + actS.card :=
            Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ (w + 1) + 1 + 1 := by simp only [Finset.card_singleton]; omega
        _ = w + 3 := by omega
    · -- Dyadic interval sum sensitivity ≤ 2
      intro node
      have hlr : dyadicLeft L node ≤ dyadicRight L node :=
        Nat.mul_le_mul_right _ (Nat.le_succ _)
      unfold dyadicNodeSum
      rw [coreLightDelta_interval_sum mode s w x hlr,
          coreLightDelta_interval_sum mode s w y hlr]
      have h1 := hlight_abs (min (dyadicRight L node) T)
      have h2 := hlight_abs (min (dyadicLeft L node) T)
      have hrearr :
          (coreLightCount mode x s w (min (dyadicRight L node) T) -
            coreLightCount mode x s w (min (dyadicLeft L node) T)) -
          (coreLightCount mode y s w (min (dyadicRight L node) T) -
            coreLightCount mode y s w (min (dyadicLeft L node) T)) =
          (coreLightCount mode x s w (min (dyadicRight L node) T) -
            coreLightCount mode y s w (min (dyadicRight L node) T)) -
          (coreLightCount mode x s w (min (dyadicLeft L node) T) -
            coreLightCount mode y s w (min (dyadicLeft L node) T)) := by ring
      rw [hrearr]
      exact (abs_sub _ _).trans (by linarith)

/-! #### 5.4 Step 3: Fixed-Length Unary State Handoff and Horizon Padding -/

/-- Deterministic tie-broken activation order `(s_u, u)` on `U` for assigning heavy slots. -/
def actOrder {U : Type*} [LinearOrder U] {T : ℕ} (s : ActVec U T) (u v : U) : Prop :=
  (s.1 u).val < (s.1 v).val ∨ ((s.1 u).val = (s.1 v).val ∧ u ≤ v)

instance instDecidableRelActOrder {U : Type*} [LinearOrder U] {T : ℕ} (s : ActVec U T) :
    DecidableRel (actOrder s) := fun u v =>
  inferInstanceAs (Decidable ((s.1 u).val < (s.1 v).val ∨ ((s.1 u).val = (s.1 v).val ∧ u ≤ v)))

instance instIsTransActOrder {U : Type*} [LinearOrder U] {T : ℕ} (s : ActVec U T) :
    IsTrans U (actOrder s) where
  trans a b c h1 h2 := by
    rcases h1 with h1 | ⟨he1, hl1⟩ <;> rcases h2 with h2 | ⟨he2, hl2⟩
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl (he2 ▸ h1)
    · exact Or.inl (he1.symm ▸ h2)
    · exact Or.inr ⟨he1.trans he2, le_trans hl1 hl2⟩

instance instAntisymmActOrder {U : Type*} [LinearOrder U] {T : ℕ} (s : ActVec U T) :
    Std.Antisymm (actOrder s) where
  antisymm a b h1 h2 := by
    rcases h1 with h1 | ⟨_, hl1⟩ <;> rcases h2 with h2 | ⟨he2, hl2⟩
    · exact absurd (lt_trans h1 h2) (lt_irrefl _)
    · exact absurd (he2 ▸ h1) (lt_irrefl _)
    · omega
    · exact le_antisymm hl1 hl2

instance instTotalActOrder {U : Type*} [LinearOrder U] {T : ℕ} (s : ActVec U T) :
    Std.Total (actOrder s) where
  total a b := by
    rcases lt_trichotomy (s.1 a).val (s.1 b).val with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases le_total a b with hle | hge
      · exact Or.inl (Or.inr ⟨heq, hle⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, hge⟩)
    · exact Or.inr (Or.inl hgt)

/-- Prefix truncation of an activation vector `s : ActVec U T` at time `k`: keeps all activations
strictly before `k` and sets all later (or unactivated) items to `Fin.last T`. -/
def truncFin {T : ℕ} (k : ℕ) (a : Fin (T + 1)) : Fin (T + 1) :=
  if a.val < k ∧ a ≠ Fin.last T then a else Fin.last T

def truncAct {U : Type*} {T : ℕ} (k : ℕ) (s : ActVec U T) : ActVec U T :=
  ⟨fun u => truncFin k (s.1 u),
    s.2.subset fun u hu => by
      simp only [Set.mem_ofPred_eq, truncFin] at hu ⊢
      intro hlast
      exact hu (by simp [hlast])⟩

lemma truncAct_apply_of_lt {U : Type*} {T : ℕ} (k : ℕ) (s : ActVec U T) {u : U}
    (hlt : (s.1 u).val < k) (hne : s.1 u ≠ Fin.last T) :
    (truncAct k s).1 u = s.1 u := by
  simp [truncAct, truncFin, hlt, hne]

lemma truncAct_apply_of_ge {U : Type*} {T : ℕ} (k : ℕ) (s : ActVec U T) {u : U}
    (hge : k ≤ (s.1 u).val) :
    (truncAct k s).1 u = Fin.last T := by
  have hnot : ¬ (s.1 u).val < k := Nat.not_lt.mpr hge
  simp [truncAct, truncFin, hnot]

lemma mem_actHeavySet_truncAct {U : Type*} {T : ℕ} (k : ℕ) (s : ActVec U T) (u : U) :
    u ∈ actHeavySet (truncAct k s) ↔ (s.1 u).val < k ∧ s.1 u ≠ Fin.last T := by
  rw [mem_actHeavySet]
  unfold truncAct truncFin
  by_cases h : (s.1 u).val < k ∧ s.1 u ≠ Fin.last T
  · simp [h]
  · simp [h]

private lemma list_eq_of_pairwise_nodup {α : Type*} {r : α → α → Prop}
    [Std.Antisymm r] {l₁ l₂ : List α}
    (h₁ : l₁.Pairwise r) (h₂ : l₂.Pairwise r)
    (hnd₁ : l₁.Nodup) (hnd₂ : l₂.Nodup)
    (hmem : ∀ a, a ∈ l₁ ↔ a ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b bs => exact absurd ((hmem b).mpr (List.mem_cons_self ..)) (by simp)
  | cons a as ih =>
    cases l₂ with
    | nil => exact absurd ((hmem a).mp (List.mem_cons_self ..)) (by simp)
    | cons b bs =>
      have ha_mem : a ∈ b :: bs := (hmem a).mp (List.mem_cons_self ..)
      have hb_mem : b ∈ a :: as := (hmem b).mpr (List.mem_cons_self ..)
      have hab : a = b := by
        rcases List.mem_cons.mp ha_mem with rfl | ha_bs
        · rfl
        · rcases List.mem_cons.mp hb_mem with rfl | hb_as
          · rfl
          · exact Std.Antisymm.antisymm a b
              ((List.pairwise_cons.mp h₁).1 b hb_as)
              ((List.pairwise_cons.mp h₂).1 a ha_bs)
      subst hab
      congr 1
      refine ih (List.pairwise_cons.mp h₁).2 (List.pairwise_cons.mp h₂).2
        (List.nodup_cons.mp hnd₁).2 (List.nodup_cons.mp hnd₂).2 fun x => ?_
      have hna := (List.nodup_cons.mp hnd₁).1
      have hnb := (List.nodup_cons.mp hnd₂).1
      constructor
      · intro hx
        have hne : x ≠ a := fun h => hna (h ▸ hx)
        exact (List.mem_cons.mp ((hmem x).mp (List.mem_cons_of_mem a hx))).resolve_left hne
      · intro hx
        have hne : x ≠ a := fun h => hnb (h ▸ hx)
        exact (List.mem_cons.mp ((hmem x).mpr (List.mem_cons_of_mem a hx))).resolve_left hne

private lemma list_idxOf_append_left {α : Type*} [BEq α] [LawfulBEq α]
    {l₁ l₂ : List α} {a : α} (ha : a ∈ l₁) :
    (l₁ ++ l₂).idxOf a = l₁.idxOf a := by
  induction l₁ with
  | nil => cases ha
  | cons x xs ih =>
    rw [List.cons_append, List.idxOf_cons, List.idxOf_cons]
    by_cases h : x == a
    · simp [h]
    · have ha' : a ∈ xs := by
        rcases List.mem_cons.mp ha with rfl | hxs
        · exact absurd (beq_self_eq_true a) h
        · exact hxs
      simp [h, ih ha']

/-- Sorted list of activated heavy items `H_act(s)` ordered by `(s_u, u)`. -/
noncomputable def slotList {U : Type*} [LinearOrder U] {T : ℕ} (s : ActVec U T) : List U :=
  (actHeavySet s).sort (actOrder s)

lemma mem_slotList {U : Type*} [LinearOrder U] {T : ℕ} (s : ActVec U T) (u : U) :
    u ∈ slotList s ↔ u ∈ actHeavySet s :=
  Finset.mem_sort (actOrder s)

lemma slotList_length {U : Type*} [LinearOrder U] {T : ℕ} (s : ActVec U T) :
    (slotList s).length = (actHeavySet s).card :=
  Finset.length_sort (actOrder s)

lemma slotList_nodup {U : Type*} [LinearOrder U] {T : ℕ} (s : ActVec U T) :
    (slotList s).Nodup :=
  Finset.sort_nodup (actHeavySet s) (actOrder s)

lemma slotList_pairwise {U : Type*} [LinearOrder U] {T : ℕ} (s : ActVec U T) :
    (slotList s).Pairwise (actOrder s) :=
  Finset.pairwise_sort (actHeavySet s) (actOrder s)

/-- Prefix invariance of `slotList`: items activated before step `k` form an exact prefix of
`slotList s`. -/
lemma slotList_eq_truncAct_append {U : Type*} [LinearOrder U] {T : ℕ}
    (k : ℕ) (s : ActVec U T) :
    slotList s = slotList (truncAct k s) ++ (slotList s).filter (fun u => decide (k ≤ (s.1 u).val)) := by
  set l₁ := slotList (truncAct k s)
  set l₂ := (slotList s).filter (fun u => decide (k ≤ (s.1 u).val))
  have hl₁_mem : ∀ u, u ∈ l₁ ↔ (s.1 u).val < k ∧ s.1 u ≠ Fin.last T := fun u => by
    rw [mem_slotList, mem_actHeavySet_truncAct]
  have hl₁_pw : l₁.Pairwise (actOrder s) := by
    have hpw := slotList_pairwise (truncAct k s)
    refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab => ?_) hpw
    have ha' := (hl₁_mem a).mp ha
    have hb' := (hl₁_mem b).mp hb
    unfold actOrder at hab ⊢
    rw [truncAct_apply_of_lt k s ha'.1 ha'.2, truncAct_apply_of_lt k s hb'.1 hb'.2] at hab
    exact hab
  have hl₂_pw : l₂.Pairwise (actOrder s) := (slotList_pairwise s).filter _
  have hcross : ∀ a ∈ l₁, ∀ b ∈ l₂, actOrder s a b := by
    intro a ha b hb
    have ha' := (hl₁_mem a).mp ha
    have hb' : k ≤ (s.1 b).val := of_decide_eq_true (List.mem_filter.mp hb).2
    exact Or.inl (lt_of_lt_of_le ha'.1 hb')
  have hpw_app : (l₁ ++ l₂).Pairwise (actOrder s) :=
    List.pairwise_append.mpr ⟨hl₁_pw, hl₂_pw, hcross⟩
  have hnd_app : (l₁ ++ l₂).Nodup := by
    refine List.nodup_append.mpr ⟨slotList_nodup _, (slotList_nodup s).filter _, fun a ha b hb heq => ?_⟩
    subst heq
    have ha' := (hl₁_mem a).mp ha
    have hb' : k ≤ (s.1 a).val := of_decide_eq_true (List.mem_filter.mp hb).2
    omega
  refine list_eq_of_pairwise_nodup (slotList_pairwise s) hpw_app (slotList_nodup s) hnd_app fun u => ?_
  rw [List.mem_append, hl₁_mem, List.mem_filter, mem_slotList, mem_actHeavySet, decide_eq_true_eq]
  constructor
  · intro hne
    by_cases hlt : (s.1 u).val < k
    · exact Or.inl ⟨hlt, hne⟩
    · exact Or.inr ⟨hne, Nat.le_of_not_lt hlt⟩
  · rintro (⟨_, hne⟩ | ⟨hne, _⟩) <;> exact hne

/-- Slot assignment map `π_s : U → Option (Fin n')` assigning the first `min(|H_act(s)|, n')`
items of `slotList s` to slots in `Fin n'`. -/
noncomputable def slotOf? {U : Type*} [LinearOrder U] {T : ℕ}
    (s : ActVec U T) (n' : ℕ) (u : U) : Option (Fin n') :=
  if u ∈ slotList s then
    let idx := (slotList s).idxOf u
    if hlt : idx < n' then some ⟨idx, hlt⟩ else none
  else none

lemma slotOf?_eq_none_of_not_mem {U : Type*} [LinearOrder U] {T : ℕ}
    (s : ActVec U T) (n' : ℕ) {u : U} (hu : u ∉ actHeavySet s) :
    slotOf? s n' u = none := by
  have hnot : u ∉ slotList s := fun h => hu ((mem_slotList s u).mp h)
  simp [slotOf?, hnot]

lemma slotOf?_mem_of_eq_some {U : Type*} [LinearOrder U] {T : ℕ}
    {s : ActVec U T} {n' : ℕ} {u : U} {j : Fin n'} (h : slotOf? s n' u = some j) :
    u ∈ actHeavySet s ∧ (slotList s).idxOf u = j.val := by
  unfold slotOf? at h
  by_cases hu : u ∈ slotList s
  · simp only [hu, ↓reduceIte] at h
    split_ifs at h with hlt
    · injection h with hj
      exact ⟨(mem_slotList s u).mp hu, congrArg Fin.val hj⟩
  · simp [hu] at h

lemma slotOf?_inj {U : Type*} [LinearOrder U] {T : ℕ}
    {s : ActVec U T} {n' : ℕ} {u v : U} {j : Fin n'}
    (hu : slotOf? s n' u = some j) (hv : slotOf? s n' v = some j) :
    u = v := by
  obtain ⟨huH, huIdx⟩ := slotOf?_mem_of_eq_some hu
  obtain ⟨hvH, hvIdx⟩ := slotOf?_mem_of_eq_some hv
  have huL : u ∈ slotList s := (mem_slotList s u).mpr huH
  have hvL : v ∈ slotList s := (mem_slotList s v).mpr hvH
  have huLt : (slotList s).idxOf u < (slotList s).length := List.idxOf_lt_length_of_mem huL
  have hvLt : (slotList s).idxOf v < (slotList s).length := List.idxOf_lt_length_of_mem hvL
  have h1 : (slotList s)[(slotList s).idxOf u]'huLt = u := List.getElem_idxOf huLt
  have h2 : (slotList s)[(slotList s).idxOf v]'hvLt = v := List.getElem_idxOf hvLt
  rw [← h1, ← h2]
  congr 1
  exact huIdx.trans hvIdx.symm

lemma slotOf?_eq_some_of_mem {U : Type*} [LinearOrder U] {T : ℕ}
    {s : ActVec U T} {n' : ℕ} (hcard : (actHeavySet s).card ≤ n')
    {u : U} (hu : u ∈ actHeavySet s) :
    ∃ j : Fin n', slotOf? s n' u = some j := by
  have huL : u ∈ slotList s := (mem_slotList s u).mpr hu
  have hlt : (slotList s).idxOf u < n' :=
    lt_of_lt_of_le (List.idxOf_lt_length_of_mem huL) (by rw [slotList_length]; exact hcard)
  exact ⟨⟨(slotList s).idxOf u, hlt⟩, by simp [slotOf?, huL, hlt]⟩

lemma slotOf?_truncAct_eq {U : Type*} [LinearOrder U] {T : ℕ}
    (k n' : ℕ) (s : ActVec U T) {u : U} (hlt : (s.1 u).val < k) (hne : s.1 u ≠ Fin.last T) :
    slotOf? (truncAct k s) n' u = slotOf? s n' u := by
  have hu1 : u ∈ slotList (truncAct k s) :=
    (mem_slotList _ _).mpr ((mem_actHeavySet_truncAct k s u).mpr ⟨hlt, hne⟩)
  have hu2 : u ∈ slotList s := (mem_slotList _ _).mpr ((mem_actHeavySet s u).mpr hne)
  have hidx : (slotList s).idxOf u = (slotList (truncAct k s)).idxOf u := by
    rw [slotList_eq_truncAct_append k s]
    exact list_idxOf_append_left hu1
  unfold slotOf?
  simp only [hu1, hu2, ↓reduceIte, hidx]

/-- Fixed-length unary state-handoff block of exact length `w`:
if `|c| ≤ w`, emits `|c|` copies of `insert slot` (if `c ≥ 0`) or `delete slot` (if `c < 0`)
followed by `w - |c|` copies of `noop`; otherwise emits `w` copies of `noop`. -/
def unaryBlock {n' : ℕ} (slot : Fin n') (c : ℤ) (w : ℕ) : List (TurnstileEvent (Fin n')) :=
  if c.natAbs ≤ w then
    if 0 ≤ c then
      List.replicate c.natAbs (TurnstileEvent.insert slot) ++
        List.replicate (w - c.natAbs) TurnstileEvent.noop
    else
      List.replicate c.natAbs (TurnstileEvent.delete slot) ++
        List.replicate (w - c.natAbs) TurnstileEvent.noop
  else
    List.replicate w TurnstileEvent.noop

lemma unaryBlock_length {n' : ℕ} (slot : Fin n') (c : ℤ) (w : ℕ) :
    (unaryBlock slot c w).length = w := by
  unfold unaryBlock
  split_ifs with h1 h2 <;> simp <;> omega

private lemma list_getD_eq_getElem {α : Type*} (l : List α) (d : α) {n : ℕ} (hn : n < l.length) :
    l.getD n d = l[n] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn]; rfl

private lemma list_getD_eq_default {α : Type*} (l : List α) (d : α) {n : ℕ} (hn : l.length ≤ n) :
    l.getD n d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hn]; rfl

private lemma replicate_append_noop_getD {α : Type*} (e : TurnstileEvent α)
    {a w : ℕ} (_haw : a ≤ w) (i : ℕ) :
    (List.replicate a e ++ List.replicate (w - a) TurnstileEvent.noop).getD i TurnstileEvent.noop =
      if i < a then e else TurnstileEvent.noop := by
  by_cases hi : i < a
  · have hlt : i < (List.replicate a e ++ List.replicate (w - a) TurnstileEvent.noop).length := by
      simp; omega
    rw [list_getD_eq_getElem _ _ hlt, List.getElem_append_left (by simp; exact hi),
        List.getElem_replicate]
    simp [hi]
  · simp only [hi, ↓reduceIte]
    by_cases hlt : i < (List.replicate a e ++ List.replicate (w - a) TurnstileEvent.noop).length
    · rw [list_getD_eq_getElem _ _ hlt, List.getElem_append_right (by simp; omega),
          List.getElem_replicate]
    · exact list_getD_eq_default _ _ (Nat.le_of_not_lt hlt)

lemma unaryBlock_delta_sum {n' : ℕ} (slot : Fin n') {c : ℤ} {w : ℕ} (hcw : c.natAbs ≤ w)
    (v : Fin n') :
    ((unaryBlock slot c w).map (deltaEvent v)).sum = if v = slot then c else 0 := by
  unfold unaryBlock
  simp only [hcw, ↓reduceIte]
  by_cases h0 : 0 ≤ c
  · simp only [h0, ↓reduceIte]
    rw [List.map_append, List.sum_append, List.map_replicate, List.map_replicate,
        List.sum_replicate, List.sum_replicate]
    by_cases hv : v = slot
    · subst hv
      simp only [deltaEvent, ↓reduceIte, nsmul_eq_mul, mul_one, mul_zero, add_zero]
      exact Int.natAbs_of_nonneg h0
    · simp [deltaEvent, hv, Ne.symm hv]
  · simp only [h0, ↓reduceIte]
    rw [List.map_append, List.sum_append, List.map_replicate, List.map_replicate,
        List.sum_replicate, List.sum_replicate]
    by_cases hv : v = slot
    · subst hv
      simp only [deltaEvent, ↓reduceIte, nsmul_eq_mul, mul_neg, mul_one, mul_zero, add_zero]
      have hneg : c < 0 := lt_of_not_ge h0
      omega
    · simp [deltaEvent, hv, Ne.symm hv]

lemma unaryBlock_take_delta_nonneg {n' : ℕ} (slot : Fin n') {c : ℤ} (hc0 : 0 ≤ c) (w p : ℕ)
    (v : Fin n') :
    0 ≤ (((unaryBlock slot c w).take p).map (deltaEvent v)).sum := by
  have hmem : ∀ e ∈ (unaryBlock slot c w).take p, (0 : ℤ) ≤ deltaEvent v e := by
    intro e he
    have he' := List.mem_of_mem_take he
    unfold unaryBlock at he'
    by_cases hcw : c.natAbs ≤ w
    · simp only [hcw, hc0, ↓reduceIte] at he'
      rcases List.mem_append.mp he' with h_ins | h_noop
      · rw [List.eq_of_mem_replicate h_ins]; dsimp only [deltaEvent]; split_ifs <;> norm_num
      · rw [List.eq_of_mem_replicate h_noop]; simp [deltaEvent]
    · simp only [hcw, ↓reduceIte] at he'
      rw [List.eq_of_mem_replicate he']; simp [deltaEvent]
  have hsum_nn : ∀ l : List (TurnstileEvent (Fin n')), (∀ e ∈ l, (0 : ℤ) ≤ deltaEvent v e) →
      0 ≤ (l.map (deltaEvent v)).sum := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a as ih =>
      intro h
      rw [List.map_cons, List.sum_cons]
      have h1 := h a (List.mem_cons_self ..)
      have h2 := ih (fun e he => h e (List.mem_cons_of_mem a he))
      linarith
  exact hsum_nn _ hmem

/-- Exact 1-index add/remove adjacency on lists of turnstile events. -/
def ListAddRemoveAdj {α : Type*} (l₁ l₂ : List (TurnstileEvent α)) : Prop :=
  l₁.length = l₂.length ∧
  (l₁ = l₂ ∨
    ∃ j : ℕ, j < l₁.length ∧
      (∀ i, i ≠ j → l₁.getD i .noop = l₂.getD i .noop) ∧
      (l₁.getD j .noop = .noop ∨ l₂.getD j .noop = .noop))

lemma listAddRemoveAdj_refl {α : Type*} (l : List (TurnstileEvent α)) :
    ListAddRemoveAdj l l := ⟨rfl, Or.inl rfl⟩

lemma listAddRemoveAdj_append_left {α : Type*} (p : List (TurnstileEvent α))
    {l₁ l₂ : List (TurnstileEvent α)} (h : ListAddRemoveAdj l₁ l₂) :
    ListAddRemoveAdj (p ++ l₁) (p ++ l₂) := by
  rcases h with ⟨hlen, rfl | ⟨j, hj, hne, hnoop⟩⟩
  · exact listAddRemoveAdj_refl _
  · refine ⟨by simp [hlen], Or.inr ⟨p.length + j, by simp; omega, fun i hi => ?_, ?_⟩⟩
    · by_cases hip : i < p.length
      · have h1 : i < (p ++ l₁).length := by simp; omega
        have h2 : i < (p ++ l₂).length := by simp; omega
        rw [list_getD_eq_getElem _ _ h1, list_getD_eq_getElem _ _ h2,
            List.getElem_append_left hip, List.getElem_append_left hip]
      · have hge : p.length ≤ i := Nat.le_of_not_lt hip
        have hne' : i - p.length ≠ j := by omega
        have h1 : (p ++ l₁).getD i .noop = l₁.getD (i - p.length) .noop := by
          by_cases hlt : i < (p ++ l₁).length
          · rw [list_getD_eq_getElem _ _ hlt, List.getElem_append_right hge,
                list_getD_eq_getElem _ _ (by simp at hlt; omega)]
          · rw [list_getD_eq_default _ _ (Nat.le_of_not_lt hlt),
                list_getD_eq_default _ _ (by simp at hlt; omega)]
        have h2 : (p ++ l₂).getD i .noop = l₂.getD (i - p.length) .noop := by
          by_cases hlt : i < (p ++ l₂).length
          · rw [list_getD_eq_getElem _ _ hlt, List.getElem_append_right hge,
                list_getD_eq_getElem _ _ (by simp at hlt; omega)]
          · rw [list_getD_eq_default _ _ (Nat.le_of_not_lt hlt),
                list_getD_eq_default _ _ (by simp at hlt; omega)]
        rw [h1, h2, hne _ hne']
    · have h1 : (p ++ l₁).getD (p.length + j) .noop = l₁.getD j .noop := by
        rw [list_getD_eq_getElem _ _ (by simp; omega),
            List.getElem_append_right (Nat.le_add_right _ _),
            list_getD_eq_getElem _ _ hj]
        simp
      have h2 : (p ++ l₂).getD (p.length + j) .noop = l₂.getD j .noop := by
        rw [list_getD_eq_getElem _ _ (by simp; omega),
            List.getElem_append_right (Nat.le_add_right _ _),
            list_getD_eq_getElem _ _ (by omega)]
        simp
      rw [h1, h2]
      exact hnoop

lemma listAddRemoveAdj_append_right {α : Type*} (q : List (TurnstileEvent α))
    {l₁ l₂ : List (TurnstileEvent α)} (h : ListAddRemoveAdj l₁ l₂) :
    ListAddRemoveAdj (l₁ ++ q) (l₂ ++ q) := by
  rcases h with ⟨hlen, rfl | ⟨j, hj, hne, hnoop⟩⟩
  · exact listAddRemoveAdj_refl _
  · refine ⟨by simp [hlen], Or.inr ⟨j, by simp; omega, fun i hi => ?_, ?_⟩⟩
    · by_cases hil : i < l₁.length
      · have hil2 : i < l₂.length := by omega
        rw [list_getD_eq_getElem _ _ (by simp; omega), list_getD_eq_getElem _ _ (by simp; omega),
            List.getElem_append_left hil, List.getElem_append_left hil2,
            ← list_getD_eq_getElem _ _ hil, ← list_getD_eq_getElem _ _ hil2, hne i hi]
      · have hge1 : l₁.length ≤ i := Nat.le_of_not_lt hil
        have hge2 : l₂.length ≤ i := by omega
        by_cases hlt : i < (l₁ ++ q).length
        · have hlt2 : i < (l₂ ++ q).length := by simp [← hlen] at hlt ⊢; exact hlt
          rw [list_getD_eq_getElem _ _ hlt, list_getD_eq_getElem _ _ hlt2,
              List.getElem_append_right hge1, List.getElem_append_right hge2]
          congr 1; omega
        · have hlt2 : ¬ i < (l₂ ++ q).length := by simp [← hlen] at hlt ⊢; exact hlt
          rw [list_getD_eq_default _ _ (Nat.le_of_not_lt hlt),
              list_getD_eq_default _ _ (Nat.le_of_not_lt hlt2)]
    · have hj2 : j < l₂.length := by omega
      rw [list_getD_eq_getElem _ _ (by simp; omega), list_getD_eq_getElem _ _ (by simp; omega),
          List.getElem_append_left hj, List.getElem_append_left hj2,
          ← list_getD_eq_getElem _ _ hj, ← list_getD_eq_getElem _ _ hj2]
      exact hnoop

lemma listAddRemoveAdj_flatMap_one {α β : Type*} [DecidableEq β]
    (L : List β) (hnd : L.Nodup) (f g : β → List (TurnstileEvent α)) (bStar : β)
    (heq : ∀ b ∈ L, b ≠ bStar → f b = g b)
    (hadj : bStar ∈ L → ListAddRemoveAdj (f bStar) (g bStar)) :
    ListAddRemoveAdj (L.flatMap f) (L.flatMap g) := by
  induction L with
  | nil => exact listAddRemoveAdj_refl []
  | cons a as ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    have hnd_a := List.nodup_cons.mp hnd
    by_cases ha : a = bStar
    · subst ha
      have hrest : as.flatMap f = as.flatMap g := by
        refine List.flatMap_congr fun b hb => heq b (List.mem_cons_of_mem a hb) (fun h => hnd_a.1 (h ▸ hb))
      rw [hrest]
      exact listAddRemoveAdj_append_right _ (hadj (List.mem_cons_self ..))
    · have hhead : f a = g a := heq a (List.mem_cons_self ..) ha
      rw [hhead]
      exact listAddRemoveAdj_append_left _
        (ih hnd_a.2 (fun b hb hne => heq b (List.mem_cons_of_mem a hb) hne)
          (fun hmem => hadj (List.mem_cons_of_mem a hmem)))

/-- Exact 1-index `ListAddRemoveAdj` for `unaryBlock` across ALL sign cases
(`k ↔ k+1`, `0 ↔ -1`, `-k ↔ -(k+1)`). -/
lemma unaryBlock_adj {n' : ℕ} (slot : Fin n') {c₁ c₂ : ℤ} {w : ℕ}
    (hc1 : c₁.natAbs ≤ w) (hc2 : c₂.natAbs ≤ w) (hdiff : |c₁ - c₂| ≤ 1) :
    ListAddRemoveAdj (unaryBlock slot c₁ w) (unaryBlock slot c₂ w) := by
  by_cases heq : c₁ = c₂
  · subst heq; exact listAddRemoveAdj_refl _
  · refine ⟨by rw [unaryBlock_length, unaryBlock_length], Or.inr ?_⟩
    have hlen : (unaryBlock slot c₁ w).length = w := unaryBlock_length slot c₁ w
    rw [hlen]
    have hget : ∀ c : ℤ, c.natAbs ≤ w → ∀ i : ℕ,
        (unaryBlock slot c w).getD i .noop =
          if i < c.natAbs then (if 0 ≤ c then .insert slot else .delete slot) else .noop := by
      intro c hcw i
      unfold unaryBlock
      simp only [hcw, ↓reduceIte]
      by_cases h0 : 0 ≤ c
      · simp only [h0, ↓reduceIte]
        exact replicate_append_noop_getD _ hcw i
      · simp only [h0, ↓reduceIte]
        exact replicate_append_noop_getD _ hcw i
    have habs : c₁ - c₂ = 1 ∨ c₂ - c₁ = 1 := by
      have := abs_le.mp hdiff; omega
    -- In every case, min c₁.natAbs c₂.natAbs is the unique differing index!
    let j := min c₁.natAbs c₂.natAbs
    have hj_lt : j < w := by omega
    refine ⟨j, hj_lt, fun i hi => ?_, ?_⟩
    · rw [hget c₁ hc1 i, hget c₂ hc2 i]
      by_cases h1 : i < c₁.natAbs <;> by_cases h2 : i < c₂.natAbs
      · have hsign : (0 ≤ c₁) ↔ (0 ≤ c₂) := by omega
        simp [h1, h2, hsign]
      · exfalso; omega
      · exfalso; omega
      · simp [h1, h2]
    · rw [hget c₁ hc1 j, hget c₂ hc2 j]
      by_cases hle : c₁.natAbs ≤ c₂.natAbs
      · left; have : ¬ j < c₁.natAbs := by dsimp only [j]; omega
        simp [this]
      · right; have : ¬ j < c₂.natAbs := by dsimp only [j]; omega
        simp [this]

lemma listAddRemoveAdj_to_eventAddRemoveAdj {α : Type*} {T' : ℕ}
    {l₁ l₂ : List (TurnstileEvent α)} (h : ListAddRemoveAdj l₁ l₂) :
    EventAddRemoveAdj (fun i : Fin T' => l₁.getD i.val .noop)
      (fun i : Fin T' => l₂.getD i.val .noop) := by
  rcases h with ⟨_, rfl | ⟨j, _, hne, hnoop⟩⟩
  · exact Or.inl rfl
  · by_cases hj : j < T'
    · exact Or.inr ⟨⟨j, hj⟩, fun i hi => hne i.val (fun hv => hi (Fin.ext hv)), hnoop⟩
    · left
      funext i
      exact hne i.val (by omega)

/-- Operation 1 of Step 3: at step `k : Fin T`, for each `u` in `slotList s` activating at `k`,
emit its fixed-length `w` unary block. -/
noncomputable def handoffOp1 {U : Type*} [LinearOrder U] {T : ℕ}
    (s : ActVec U T) (w n' : ℕ) (x : TurnstileStream U T) (k : Fin T) :
    List (TurnstileEvent (Fin n')) :=
  ((slotList s).filter (fun u => decide ((s.1 u).val = k.val))).flatMap fun u =>
    match slotOf? s n' u with
    | some j => unaryBlock j (mult x (k.val + 1) u) w
    | none => []

/-- Operation 2 of Step 3: at step `k : Fin T`, forward `x k` to `slotOf? s n' u` if `(s.1 u).val < k.val`,
else emit `noop`. -/
noncomputable def handoffOp2 {U : Type*} [LinearOrder U] {T : ℕ}
    (s : ActVec U T) (n' : ℕ) (x : TurnstileStream U T) (k : Fin T) :
    TurnstileEvent (Fin n') :=
  match x k with
  | .insert u =>
      if (s.1 u).val < k.val then
        match slotOf? s n' u with
        | some j => .insert j
        | none => .noop
      else .noop
  | .delete u =>
      if (s.1 u).val < k.val then
        match slotOf? s n' u with
        | some j => .delete j
        | none => .noop
      else .noop
  | .noop => .noop

/-- Combined step-`k` event block of the unary handoff stream. -/
noncomputable def handoffStepEvents {U : Type*} [LinearOrder U] {T : ℕ}
    (s : ActVec U T) (w n' : ℕ) (x : TurnstileStream U T) (k : Fin T) :
    List (TurnstileEvent (Fin n')) :=
  handoffOp1 s w n' x k ++ [handoffOp2 s n' x k]

/-- Deterministic length of `handoffOp1 s w n' x k` (independent of `x`). -/
noncomputable def handoffOp1Len {U : Type*} [LinearOrder U] {T : ℕ}
    (s : ActVec U T) (w n' : ℕ) (k : Fin T) : ℕ :=
  (((slotList s).filter (fun u => decide ((s.1 u).val = k.val))).map fun u =>
    match slotOf? s n' u with
    | some _ => w
    | none => 0).sum

lemma handoffOp1_length {U : Type*} [LinearOrder U] {T : ℕ}
    (s : ActVec U T) (w n' : ℕ) (x : TurnstileStream U T) (k : Fin T) :
    (handoffOp1 s w n' x k).length = handoffOp1Len s w n' k := by
  unfold handoffOp1 handoffOp1Len
  rw [List.length_flatMap]
  congr 1
  refine List.map_congr_left fun u _ => ?_
  cases slotOf? s n' u with
  | none => rfl
  | some j => exact unaryBlock_length j _ w

lemma handoffStepEvents_length {U : Type*} [LinearOrder U] {T : ℕ}
    (s : ActVec U T) (w n' : ℕ) (x : TurnstileStream U T) (k : Fin T) :
    (handoffStepEvents s w n' x k).length = handoffOp1Len s w n' k + 1 := by
  unfold handoffStepEvents
  rw [List.length_append, handoffOp1_length]
  rfl

/-- Prefix of the unpadded handoff event list through the first `t` original steps. -/
noncomputable def handoffPrefixEvents {U : Type*} [LinearOrder U] {T : ℕ}
    (s : ActVec U T) (w n' : ℕ) (x : TurnstileStream U T) (t : ℕ) :
    List (TurnstileEvent (Fin n')) :=
  ((List.finRange T).take t).flatMap (handoffStepEvents s w n' x)

/-- Full unpadded handoff event list across all `T` original steps. -/
noncomputable def handoffEvents {U : Type*} [LinearOrder U] {T : ℕ}
    (s : ActVec U T) (w n' : ℕ) (x : TurnstileStream U T) :
    List (TurnstileEvent (Fin n')) :=
  handoffPrefixEvents s w n' x T

/-- Deterministic query position (1-indexed prefix length) in `handoffStream` corresponding to
original step `k : Fin T` (independent of `x`). -/
noncomputable def handoffQueryPos {U : Type*} [LinearOrder U] {T : ℕ}
    (s : ActVec U T) (w n' : ℕ) (k : Fin T) : ℕ :=
  (((List.finRange T).take (k.val + 1)).map fun i => handoffOp1Len s w n' i + 1).sum

lemma handoffPrefixEvents_length {U : Type*} [LinearOrder U] {T : ℕ}
    (s : ActVec U T) (w n' : ℕ) (x : TurnstileStream U T) (k : Fin T) :
    (handoffPrefixEvents s w n' x (k.val + 1)).length = handoffQueryPos s w n' k := by
  unfold handoffPrefixEvents handoffQueryPos
  rw [List.length_flatMap]
  congr 1
  refine List.map_congr_left fun i _ => handoffStepEvents_length s w n' x i

lemma handoffQueryPos_pos {U : Type*} [LinearOrder U] {T : ℕ}
    (s : ActVec U T) (w n' : ℕ) (k : Fin T) :
    1 ≤ handoffQueryPos s w n' k := by
  rw [← handoffPrefixEvents_length s w n' (fun _ => .noop) k]
  unfold handoffPrefixEvents
  have htake : (List.finRange T).take (k.val + 1) = (List.finRange T).take k.val ++ [k] := by
    rw [List.take_succ_eq_append_getElem (by simp)]
    simp [List.getElem_finRange]
  rw [htake, List.flatMap_append, List.flatMap_singleton, List.length_append, handoffStepEvents_length]
  omega

lemma handoffQueryPos_mono {U : Type*} [LinearOrder U] {T : ℕ}
    (s : ActVec U T) (w n' : ℕ) {k₁ k₂ : Fin T} (h : k₁ ≤ k₂) :
    handoffQueryPos s w n' k₁ ≤ handoffQueryPos s w n' k₂ := by
  let x0 : TurnstileStream U T := fun _ => .noop
  rw [← handoffPrefixEvents_length s w n' x0 k₁, ← handoffPrefixEvents_length s w n' x0 k₂]
  unfold handoffPrefixEvents
  have hle : k₁.val + 1 ≤ k₂.val + 1 := Nat.succ_le_succ h
  have hsplit : (List.finRange T).take (k₁.val + 1) <+: (List.finRange T).take (k₂.val + 1) := by
    refine ⟨((List.finRange T).take (k₂.val + 1)).drop (k₁.val + 1), ?_⟩
    have h1 : (List.finRange T).take (k₁.val + 1) =
        ((List.finRange T).take (k₂.val + 1)).take (k₁.val + 1) := by
      rw [List.take_take, min_eq_left hle]
    rw [h1, List.take_append_drop]
  rcases hsplit with ⟨rest, hrest⟩
  rw [← hrest, List.flatMap_append, List.length_append]
  exact Nat.le_add_right _ _

/-- Padded fixed-horizon handoff stream `y(x; s)` of length `T'` over `Fin n'`. -/
noncomputable def handoffStream {U : Type*} [LinearOrder U] {T : ℕ}
    (s : ActVec U T) (w n' T' : ℕ) (x : TurnstileStream U T) :
    TurnstileStream (Fin n') T' :=
  fun i => (handoffEvents s w n' x).getD i.val TurnstileEvent.noop

/-- Length bound on `handoffEvents`: `≤ |H_act(s)| * w + T`. -/
lemma handoffEvents_length_le_card {U : Type*} [LinearOrder U] {T : ℕ}
    (s : ActVec U T) (w n' : ℕ) (x : TurnstileStream U T) :
    (handoffEvents s w n' x).length ≤ (actHeavySet s).card * w + T := by
  unfold handoffEvents handoffPrefixEvents
  have htake : (List.finRange T).take T = List.finRange T := by simp
  rw [htake, List.length_flatMap]
  have hstep : ∀ k : Fin T, (handoffStepEvents s w n' x k).length ≤
      ((slotList s).filter (fun u => decide ((s.1 u).val = k.val))).length * w + 1 := by
    intro k
    rw [handoffStepEvents_length]
    unfold handoffOp1Len
    have hle : ∀ l : List U,
        (l.map fun u => match slotOf? s n' u with | some _ => w | none => 0).sum ≤ l.length * w := by
      intro l
      induction l with
      | nil => simp
      | cons a as ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
        cases slotOf? s n' a <;> dsimp only <;> omega
    have := hle ((slotList s).filter (fun u => decide ((s.1 u).val = k.val)))
    omega
  have hsum_le :
      ((List.finRange T).map fun k => (handoffStepEvents s w n' x k).length).sum ≤
        ∑ k : Fin T, (((slotList s).filter (fun u => decide ((s.1 u).val = k.val))).length * w + 1) := by
    have hfin_sum : ∀ f : Fin T → ℕ, ((List.finRange T).map f).sum = ∑ k : Fin T, f k := fun f => by
      rw [Fin.sum_univ_def]
    rw [hfin_sum]
    exact Finset.sum_le_sum fun k _ => hstep k
  refine hsum_le.trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
  refine Nat.add_le_add_right (Nat.mul_le_mul_right w ?_) T
  -- Each u ∈ slotList s has a unique k : Fin T with (s.1 u).val = k.val!
  have hcount : ∑ k : Fin T, ((slotList s).filter (fun u => decide ((s.1 u).val = k.val))).length =
      (slotList s).length := by
    have hgen : ∀ l : List U, (∀ u ∈ l, (s.1 u).val < T) →
        ∑ k : Fin T, (l.filter (fun u => decide ((s.1 u).val = k.val))).length = l.length := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a as ih =>
        intro hl
        have ha_lt : (s.1 a).val < T := hl a (List.mem_cons_self ..)
        have hstep_f : ∀ k : Fin T,
            ((a :: as).filter (fun u => decide ((s.1 u).val = k.val))).length =
              (if k = ⟨(s.1 a).val, ha_lt⟩ then 1 else 0) +
                (as.filter (fun u => decide ((s.1 u).val = k.val))).length := by
          intro k
          rw [List.filter_cons]
          by_cases hk : k = ⟨(s.1 a).val, ha_lt⟩
          · subst hk; simp [Nat.add_comm]
          · have hne : (s.1 a).val ≠ k.val := fun h => hk (Fin.ext h.symm)
            simp [hk, hne]
        simp_rw [hstep_f, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
        rw [ih (fun u hu => hl u (List.mem_cons_of_mem a hu)), List.length_cons, Nat.add_comm]
    refine hgen (slotList s) fun u hu => ?_
    have hne : s.1 u ≠ Fin.last T := (mem_actHeavySet s u).mp ((mem_slotList s u).mp hu)
    exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (s.1 u).isLt) (fun h => hne (Fin.ext h))
  rw [hcount, slotList_length]

/-- On `goodActSet x m` with `w = 8 * m`, `(handoffEvents s (8 * m) n' x).length ≤ 3 * T`. -/
lemma handoffEvents_length_le_three_mul {U : Type*} [LinearOrder U] {T : ℕ}
    {x : TurnstileStream U T} {m : ℕ} (hm : 2 ≤ m) {s : ActVec U T} (hs : s ∈ goodActSet x m)
    (n' : ℕ) :
    (handoffEvents s (8 * m) n' x).length ≤ 3 * T := by
  have hprops := goodActSet_neighbor_props (eventAddRemoveAdj_refl x) hm hs
  have h1 := handoffEvents_length_le_card s (8 * m) n' x
  have h2 : (actHeavySet s).card * (8 * m) ≤ 2 * T := by
    have := hprops.2.1; linarith
  omega

/-- Bridge lemma: multiplicity of a stream built from `L.getD i.val .noop` equals the prefix sum
of `deltaEvent` over `L.take p`. -/
lemma mult_ofList {α : Type*} [DecidableEq α] {T' : ℕ} (L : List (TurnstileEvent α))
    (v : α) : ∀ (p : ℕ), p ≤ T' →
      mult (fun i : Fin T' => L.getD i.val .noop) p v = ((L.take p).map (deltaEvent v)).sum
  | 0, _ => by simp
  | p + 1, hp => by
    have ih := mult_ofList L v p (Nat.le_of_succ_le hp)
    rw [mult_succ (fun i : Fin T' => L.getD i.val .noop) ⟨p, hp⟩ v, ih]
    by_cases hlt : p < L.length
    · rw [List.take_succ_eq_append_getElem hlt, List.map_append, List.sum_append,
          List.map_singleton, List.sum_singleton, list_getD_eq_getElem _ _ hlt]
    · have hge : L.length ≤ p := Nat.le_of_not_lt hlt
      rw [List.take_of_length_le (Nat.le_succ_of_le hge), List.take_of_length_le hge,
          list_getD_eq_default _ _ hge]
      simp [deltaEvent]

/-- Inductive invariant of Step 3: after `t ≤ T` steps, every slot `j` holds exact multiplicity
`mult x t u` if `u` was assigned slot `j` with `(s.1 u).val < t`, and `0` otherwise. -/
lemma handoffPrefixEvents_delta_sum {U : Type*} [LinearOrder U] {T : ℕ}
    {s : ActVec U T} {w n' : ℕ} {x : TurnstileStream U T}
    (habs : ∀ u ∈ actHeavySet s, (mult x ((s.1 u).val + 1) u).natAbs ≤ w)
    (j : Fin n') :
    ∀ t : ℕ, t ≤ T →
      ((handoffPrefixEvents s w n' x t).map (deltaEvent j)).sum =
        match (slotList s).find? (fun u => decide (slotOf? s n' u = some j)) with
        | some u => if (s.1 u).val < t then mult x t u else 0
        | none => 0
  | 0, _ => by
    unfold handoffPrefixEvents
    cases (slotList s).find? (fun u => decide (slotOf? s n' u = some j)) <;> simp
  | t + 1, ht => by
    have ih := handoffPrefixEvents_delta_sum habs j t (Nat.le_of_succ_le ht)
    let k : Fin T := ⟨t, ht⟩
    have htake : (List.finRange T).take (t + 1) = (List.finRange T).take t ++ [k] := by
      rw [List.take_succ_eq_append_getElem (by simp; omega)]
      simp [k, List.getElem_finRange]
    unfold handoffPrefixEvents at ih ⊢
    rw [htake, List.flatMap_append, List.flatMap_singleton, List.map_append, List.sum_append, ih]
    unfold handoffStepEvents
    rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    -- Compute Op1 contribution at step k
    have hop1 : ((handoffOp1 s w n' x k).map (deltaEvent j)).sum =
        match (slotList s).find? (fun u => decide (slotOf? s n' u = some j)) with
        | some u => if (s.1 u).val = t then mult x (t + 1) u else 0
        | none => 0 := by
      unfold handoffOp1
      have hflat : ∀ l : List U, l.Nodup → (∀ u ∈ l, u ∈ actHeavySet s ∧ (s.1 u).val = t) →
          ((l.flatMap fun u => match slotOf? s n' u with
              | some j' => unaryBlock j' (mult x (t + 1) u) w
              | none => []).map (deltaEvent j)).sum =
            match l.find? (fun u => decide (slotOf? s n' u = some j)) with
            | some u => mult x (t + 1) u
            | none => 0 := by
        intro l
        induction l with
        | nil => intro _ _; simp
        | cons a as ihL =>
          intro hnd hall
          have hnd' := List.nodup_cons.mp hnd
          have haH := (hall a (List.mem_cons_self ..)).1
          have haS := (hall a (List.mem_cons_self ..)).2
          rw [List.flatMap_cons, List.map_append, List.sum_append,
              ihL hnd'.2 (fun u hu => hall u (List.mem_cons_of_mem a hu))]
          rw [List.find?_cons]
          cases hslot : slotOf? s n' a with
          | none => simp
          | some j' =>
            have hcw : (mult x (t + 1) a).natAbs ≤ w := by
              rw [← haS]; exact habs a haH
            rw [unaryBlock_delta_sum j' hcw j]
            by_cases hjj : j = j'
            · subst hjj
              simp only [↓reduceIte, decide_true]
              have hnone : as.find? (fun u => decide (slotOf? s n' u = some j)) = none := by
                rw [List.find?_eq_none]
                intro b hb
                simp only [decide_eq_true_eq]
                intro hbs
                exact hnd'.1 (slotOf?_inj hslot hbs ▸ hb)
              rw [hnone, add_zero]
            · have hne : ¬ (some j' = some j) := fun h => hjj (Option.some.inj h).symm
              simp [hjj, hne]
      have hfilt_nd := (slotList_nodup s).filter (fun u => decide ((s.1 u).val = k.val))
      have hfilt_all : ∀ u ∈ (slotList s).filter (fun u => decide ((s.1 u).val = k.val)),
          u ∈ actHeavySet s ∧ (s.1 u).val = t := by
        intro u hu
        rcases List.mem_filter.mp hu with ⟨huL, huK⟩
        exact ⟨(mem_slotList s u).mp huL, of_decide_eq_true huK⟩
      rw [hflat _ hfilt_nd hfilt_all]
      cases hfind : (slotList s).find? (fun u => decide (slotOf? s n' u = some j)) with
      | none =>
        have hnone_f : ((slotList s).filter (fun u => decide ((s.1 u).val = k.val))).find?
            (fun u => decide (slotOf? s n' u = some j)) = none := by
          rw [List.find?_eq_none] at hfind ⊢
          intro u hu
          exact hfind u (List.mem_filter.mp hu).1
        rw [hnone_f]
      | some u =>
        have hu_mem : u ∈ slotList s := List.mem_of_find?_eq_some hfind
        have hu_slot : slotOf? s n' u = some j :=
          of_decide_eq_true (List.find?_some (p := fun u => decide (slotOf? s n' u = some j)) hfind)
        by_cases hut : (s.1 u).val = t
        · simp only [hut, ↓reduceIte]
          have hmem_f : u ∈ (slotList s).filter (fun v => decide ((s.1 v).val = k.val)) :=
            List.mem_filter.mpr ⟨hu_mem, decide_eq_true hut⟩
          cases hfind2 : ((slotList s).filter (fun v => decide ((s.1 v).val = k.val))).find?
              (fun v => decide (slotOf? s n' v = some j)) with
          | none =>
            rw [List.find?_eq_none] at hfind2
            exact absurd (decide_eq_true hu_slot) (hfind2 u hmem_f)
          | some v =>
            have hv_slot : slotOf? s n' v = some j :=
              of_decide_eq_true (List.find?_some (p := fun v => decide (slotOf? s n' v = some j)) hfind2)
            rw [slotOf?_inj hv_slot hu_slot]
        · simp only [hut, ↓reduceIte]
          have hnone_f : ((slotList s).filter (fun v => decide ((s.1 v).val = k.val))).find?
              (fun v => decide (slotOf? s n' v = some j)) = none := by
            rw [List.find?_eq_none]
            intro v hv
            simp only [decide_eq_true_eq]
            intro hv_slot
            have heq : v = u := slotOf?_inj hv_slot hu_slot
            subst heq
            exact hut (of_decide_eq_true (List.mem_filter.mp hv).2)
          rw [hnone_f]
    -- Compute Op2 contribution at step k
    have hop2 : deltaEvent j (handoffOp2 s n' x k) =
        match (slotList s).find? (fun u => decide (slotOf? s n' u = some j)) with
        | some u => if (s.1 u).val < t then deltaEvent u (x k) else 0
        | none => 0 := by
      cases hfind : (slotList s).find? (fun u => decide (slotOf? s n' u = some j)) with
      | none =>
        rw [List.find?_eq_none] at hfind
        unfold handoffOp2
        cases x k with
        | noop => rfl
        | insert v =>
          by_cases hlt : (s.1 v).val < k.val
          · simp only [hlt, ↓reduceIte]
            cases hvs : slotOf? s n' v with
            | none => rfl
            | some j' =>
              have hne : j ≠ j' := by
                intro heq; subst heq
                have hvL : v ∈ slotList s := (mem_slotList s v).mpr (slotOf?_mem_of_eq_some hvs).1
                exact hfind v hvL (decide_eq_true hvs)
              simp [deltaEvent, hne.symm]
          · simp [hlt, deltaEvent]
        | delete v =>
          by_cases hlt : (s.1 v).val < k.val
          · simp only [hlt, ↓reduceIte]
            cases hvs : slotOf? s n' v with
            | none => rfl
            | some j' =>
              have hne : j ≠ j' := by
                intro heq; subst heq
                have hvL : v ∈ slotList s := (mem_slotList s v).mpr (slotOf?_mem_of_eq_some hvs).1
                exact hfind v hvL (decide_eq_true hvs)
              simp [deltaEvent, hne.symm]
          · simp [hlt, deltaEvent]
      | some u =>
        have hu_slot : slotOf? s n' u = some j :=
          of_decide_eq_true (List.find?_some (p := fun u => decide (slotOf? s n' u = some j)) hfind)
        unfold handoffOp2
        cases hxk : x k with
        | noop => simp [deltaEvent]
        | insert v =>
          dsimp only
          by_cases hvu : v = u
          · subst hvu
            by_cases hlt : (s.1 v).val < t
            · simp [k, hlt, hu_slot, deltaEvent]
            · simp [k, hlt, deltaEvent]
          · have hneq_slot : slotOf? s n' v ≠ some j := fun hv => hvu (slotOf?_inj hv hu_slot)
            have h0 : deltaEvent u (TurnstileEvent.insert v) = 0 := by
              simp [deltaEvent, hvu]
            rw [h0, ite_self]
            by_cases hlt : (s.1 v).val < k.val
            · simp only [hlt, ↓reduceIte]
              cases hvs : slotOf? s n' v with
              | none => rfl
              | some j' =>
                have hne : j ≠ j' := fun h => hneq_slot (h ▸ hvs)
                simp [deltaEvent, hne.symm]
            · simp [hlt, deltaEvent]
        | delete v =>
          dsimp only
          by_cases hvu : v = u
          · subst hvu
            by_cases hlt : (s.1 v).val < t
            · simp [k, hlt, hu_slot, deltaEvent]
            · simp [k, hlt, deltaEvent]
          · have hneq_slot : slotOf? s n' v ≠ some j := fun hv => hvu (slotOf?_inj hv hu_slot)
            have h0 : deltaEvent u (TurnstileEvent.delete v) = 0 := by
              simp [deltaEvent, hvu]
            rw [h0, ite_self]
            by_cases hlt : (s.1 v).val < k.val
            · simp only [hlt, ↓reduceIte]
              cases hvs : slotOf? s n' v with
              | none => rfl
              | some j' =>
                have hne : j ≠ j' := fun h => hneq_slot (h ▸ hvs)
                simp [deltaEvent, hne.symm]
            · simp [hlt, deltaEvent]
    rw [hop1, hop2]
    cases (slotList s).find? (fun u => decide (slotOf? s n' u = some j)) with
    | none => simp
    | some u =>
      by_cases hlt : (s.1 u).val < t
      · have hne : (s.1 u).val ≠ t := by omega
        have hlt1 : (s.1 u).val < t + 1 := by omega
        simp only [hlt, hne, hlt1, ↓reduceIte, zero_add]
        rw [mult_succ x k u]
      · by_cases heq : (s.1 u).val = t
        · simp [heq]
        · have hnot1 : ¬ (s.1 u).val < t + 1 := by omega
          simp [hlt, heq, hnot1]

/-- **Step 3 (Exact Heavy-Count Fidelity on `goodActSet`)**:
for `s ∈ goodActSet x m` (`w = 8 * m`, `m ≥ 2`), `3 * T ≤ T'`, and `(actHeavySet s).card ≤ n'`,
at every original step `k : Fin T`,
`distinctCount mode (handoffStream s (8 * m) n' T' x) (handoffQueryPos s (8 * m) n' k) = coreHeavyCount mode x s (k.val + 1)`. -/
theorem handoffStream_count_fidelity {U : Type*} [LinearOrder U] {T : ℕ} (mode : PresenceMode)
    {x : TurnstileStream U T} {m n' T' : ℕ} (hm : 2 ≤ m)
    {s : ActVec U T} (hs : s ∈ goodActSet x m)
    (hcard : (actHeavySet s).card ≤ n') (hT' : 3 * T ≤ T') (k : Fin T) :
    (distinctCount mode (handoffStream s (8 * m) n' T' x) (handoffQueryPos s (8 * m) n' k) : ℝ) =
      coreHeavyCount mode x s (k.val + 1) := by
  have hprops := goodActSet_neighbor_props (eventAddRemoveAdj_refl x) hm hs
  have habs : ∀ u ∈ actHeavySet s, (mult x ((s.1 u).val + 1) u).natAbs ≤ 8 * m := fun u hu => by
    have h1 := abs_mult_le_activity x ((s.1 u).val + 1) u
    have h2 : (activity x ((s.1 u).val + 1) u : ℤ) ≤ ((8 * m : ℕ) : ℤ) := by
      exact_mod_cast (hprops.1 u hu).2
    have h3 := abs_le.mp (h1.trans h2)
    omega
  have hlen_le : (handoffEvents s (8 * m) n' x).length ≤ T' :=
    (handoffEvents_length_le_three_mul hm hs n').trans hT'
  have hq_le_len : handoffQueryPos s (8 * m) n' k ≤ (handoffEvents s (8 * m) n' x).length := by
    rw [← handoffPrefixEvents_length s (8 * m) n' x k]
    unfold handoffEvents handoffPrefixEvents
    have hsplit : (List.finRange T).take (k.val + 1) <+: (List.finRange T).take T := by
      refine ⟨((List.finRange T).take T).drop (k.val + 1), ?_⟩
      have h1 : (List.finRange T).take (k.val + 1) =
          ((List.finRange T).take T).take (k.val + 1) := by
        rw [List.take_take, min_eq_left (Nat.succ_le_of_lt k.isLt)]
      rw [h1, List.take_append_drop]
    rcases hsplit with ⟨rest, hrest⟩
    rw [← hrest, List.flatMap_append, List.length_append]
    exact Nat.le_add_right _ _
  have hq_le_T' : handoffQueryPos s (8 * m) n' k ≤ T' := hq_le_len.trans hlen_le
  have htake_eq : (handoffEvents s (8 * m) n' x).take (handoffQueryPos s (8 * m) n' k) =
      handoffPrefixEvents s (8 * m) n' x (k.val + 1) := by
    rw [← handoffPrefixEvents_length s (8 * m) n' x k]
    unfold handoffEvents handoffPrefixEvents
    have hsplit : (List.finRange T).take T =
        (List.finRange T).take (k.val + 1) ++ ((List.finRange T).take T).drop (k.val + 1) := by
      have := (List.take_append_drop (k.val + 1) ((List.finRange T).take T)).symm
      rwa [List.take_take, min_eq_left (Nat.succ_le_of_lt k.isLt)] at this
    conv_lhs => rw [hsplit, List.flatMap_append, List.take_left]
  -- Evaluate distinctCount over Finset.univ : Finset (Fin n')
  rw [distinctCount_eq_sum_superset mode _ _ (Finset.subset_univ _)]
  push_cast
  simp_rw [← presenceInd_eq_cast_presenceNat]
  have hmult_j : ∀ j : Fin n',
      mult (handoffStream s (8 * m) n' T' x) (handoffQueryPos s (8 * m) n' k) j =
        match (slotList s).find? (fun u => decide (slotOf? s n' u = some j)) with
        | some u => if (s.1 u).val < k.val + 1 then mult x (k.val + 1) u else 0
        | none => 0 := by
    intro j
    unfold handoffStream
    rw [mult_ofList _ j _ hq_le_T', htake_eq]
    exact handoffPrefixEvents_delta_sum habs j (k.val + 1) (Nat.succ_le_of_lt k.isLt)
  simp_rw [hmult_j]
  -- Reindex sum over j ∈ Finset.univ to sum over u ∈ actHeavySet s via slotOf?
  unfold coreHeavyCount
  let Simg : Finset (Fin n') :=
    Finset.univ.filter fun j : Fin n' =>
      ((slotList s).find? (fun u => decide (slotOf? s n' u = some j))).isSome
  have hsum_img :
      (∑ j : Fin n', presenceInd mode
          (match (slotList s).find? (fun u => decide (slotOf? s n' u = some j)) with
          | some u => if (s.1 u).val < k.val + 1 then mult x (k.val + 1) u else 0
          | none => 0)) =
      ∑ j ∈ Simg, presenceInd mode
          (match (slotList s).find? (fun u => decide (slotOf? s n' u = some j)) with
          | some u => if (s.1 u).val < k.val + 1 then mult x (k.val + 1) u else 0
          | none => 0) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
    cases hfind : (slotList s).find? (fun u => decide (slotOf? s n' u = some j)) with
    | none => simp [presenceInd, presenceBool_zero]
    | some u =>
      exfalso; apply hj
      simp only [Simg, Finset.mem_filter, Finset.mem_univ, true_and, hfind]; rfl
  rw [hsum_img]
  symm
  refine Finset.sum_bij (fun u hu => (slotOf?_eq_some_of_mem hcard hu).choose) ?_ ?_ ?_ ?_
  · intro u hu
    set j := (slotOf?_eq_some_of_mem hcard hu).choose
    have hj_eq : slotOf? s n' u = some j := (slotOf?_eq_some_of_mem hcard hu).choose_spec
    simp only [Simg, Finset.mem_filter, Finset.mem_univ, true_and]
    cases hfind : (slotList s).find? (fun v => decide (slotOf? s n' v = some j)) with
    | some _ => rfl
    | none =>
      rw [List.find?_eq_none] at hfind
      exact absurd (decide_eq_true hj_eq) (hfind u ((mem_slotList s u).mpr hu))
  · intro u₁ hu₁ u₂ hu₂ heq
    have h1 : slotOf? s n' u₁ = some (slotOf?_eq_some_of_mem hcard hu₁).choose :=
      (slotOf?_eq_some_of_mem hcard hu₁).choose_spec
    have h2 : slotOf? s n' u₂ = some (slotOf?_eq_some_of_mem hcard hu₂).choose :=
      (slotOf?_eq_some_of_mem hcard hu₂).choose_spec
    rw [heq] at h1
    exact slotOf?_inj h1 h2
  · intro j hj
    simp only [Simg, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    cases hfind : (slotList s).find? (fun v => decide (slotOf? s n' v = some j)) with
    | none => simp [hfind] at hj
    | some u =>
      have huH : u ∈ actHeavySet s := (mem_slotList s u).mp (List.mem_of_find?_eq_some hfind)
      have huSlot : slotOf? s n' u = some j :=
        of_decide_eq_true (List.find?_some (p := fun v => decide (slotOf? s n' v = some j)) hfind)
      refine ⟨u, huH, ?_⟩
      have hc := (slotOf?_eq_some_of_mem hcard huH).choose_spec
      exact Option.some.inj (hc.symm.trans huSlot)
  · intro u hu
    set j := (slotOf?_eq_some_of_mem hcard hu).choose
    have hj_eq : slotOf? s n' u = some j := (slotOf?_eq_some_of_mem hcard hu).choose_spec
    cases hfind : (slotList s).find? (fun v => decide (slotOf? s n' v = some j)) with
    | none =>
      rw [List.find?_eq_none] at hfind
      exact absurd (decide_eq_true hj_eq) (hfind u ((mem_slotList s u).mpr hu))
    | some v =>
      have hv_slot : slotOf? s n' v = some j :=
        of_decide_eq_true (List.find?_some (p := fun v => decide (slotOf? s n' v = some j)) hfind)
      have hvu : v = u := slotOf?_inj hv_slot hj_eq
      subst hvu
      by_cases hlt : (s.1 v).val < k.val + 1
      · simp [hlt]
      · simp [hlt, presenceInd, presenceBool_zero]

/-- Helper for strict-turnstile preservation under any activation vector whose heavy items
have activation-time multiplicity bounded by `8 * m`. -/
lemma handoffStream_strict_of_bound {U : Type*} [LinearOrder U] {T : ℕ}
    {x : TurnstileStream U T} (hstrict : IsStrictTurnstile x)
    {m n' T' : ℕ} {s : ActVec U T}
    (habs : ∀ u ∈ actHeavySet s, (mult x ((s.1 u).val + 1) u).natAbs ≤ 8 * m) :
    IsStrictTurnstile (handoffStream s (8 * m) n' T' x) := by
  have hprefix_nn : ∀ (j : Fin n') (t : ℕ), t ≤ T → ∀ p : ℕ,
      0 ≤ (((handoffPrefixEvents s (8 * m) n' x t).take p).map (deltaEvent j)).sum := by
    intro j t
    induction t with
    | zero => intro _ p; simp [handoffPrefixEvents]
    | succ t ih =>
      intro ht p
      let k : Fin T := ⟨t, ht⟩
      have htake_r : (List.finRange T).take (t + 1) = (List.finRange T).take t ++ [k] := by
        rw [List.take_succ_eq_append_getElem (by simp; omega)]
        simp [k, List.getElem_finRange]
      set P := handoffPrefixEvents s (8 * m) n' x t
      have hP_eq : handoffPrefixEvents s (8 * m) n' x (t + 1) =
          P ++ handoffOp1 s (8 * m) n' x k ++ [handoffOp2 s n' x k] := by
        dsimp only [P, handoffPrefixEvents]
        rw [htake_r, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
        rfl
      rw [hP_eq]
      by_cases hp1 : p ≤ P.length
      · rw [List.append_assoc, List.take_append_of_le_length hp1]
        exact ih (Nat.le_of_succ_le ht) p
      · by_cases hp2 : p ≤ P.length + (handoffOp1 s (8 * m) n' x k).length
        · have hle_app : p ≤ (P ++ handoffOp1 s (8 * m) n' x k).length := by simp; omega
          rw [List.take_append_of_le_length hle_app, List.take_append, List.take_of_length_le (by omega),
              List.map_append, List.sum_append]
          have hP_nn : 0 ≤ (P.map (deltaEvent j)).sum := by
            rw [handoffPrefixEvents_delta_sum habs j t (Nat.le_of_succ_le ht)]
            cases (slotList s).find? (fun u => decide (slotOf? s n' u = some j)) with
            | none => exact le_rfl
            | some u =>
              dsimp only
              split_ifs
              · exact hstrict t u
              · exact le_rfl
          have hop1_nn : ∀ e ∈ (handoffOp1 s (8 * m) n' x k).take (p - P.length),
              (0 : ℤ) ≤ deltaEvent j e := by
            intro e he
            have he' := List.mem_of_mem_take he
            unfold handoffOp1 at he'
            rcases List.mem_flatMap.mp he' with ⟨u, _, hu_mem⟩
            cases hslot : slotOf? s n' u with
            | none => simp [hslot] at hu_mem
            | some j' =>
              simp only [hslot] at hu_mem
              have hc_nn : 0 ≤ mult x (k.val + 1) u := hstrict (k.val + 1) u
              unfold unaryBlock at hu_mem
              by_cases hcw : (mult x (k.val + 1) u).natAbs ≤ 8 * m
              · simp only [hcw, hc_nn, ↓reduceIte] at hu_mem
                rcases List.mem_append.mp hu_mem with h_ins | h_noop
                · rw [List.eq_of_mem_replicate h_ins]; dsimp only [deltaEvent]; split_ifs <;> norm_num
                · rw [List.eq_of_mem_replicate h_noop]; simp [deltaEvent]
              · simp only [hcw, ↓reduceIte] at hu_mem
                rw [List.eq_of_mem_replicate hu_mem]; simp [deltaEvent]
          have hsum_nn : ∀ l : List (TurnstileEvent (Fin n')),
              (∀ e ∈ l, (0 : ℤ) ≤ deltaEvent j e) → 0 ≤ (l.map (deltaEvent j)).sum := by
            intro l
            induction l with
            | nil => intro _; simp
            | cons a as ihL =>
              intro hl
              rw [List.map_cons, List.sum_cons]
              have := hl a (List.mem_cons_self ..)
              have := ihL (fun e he => hl e (List.mem_cons_of_mem a he))
              linarith
          have h2_nn := hsum_nn _ hop1_nn
          linarith
        · have hge_full : (P ++ handoffOp1 s (8 * m) n' x k ++ [handoffOp2 s n' x k]).length ≤ p := by
            simp; omega
          rw [List.take_of_length_le hge_full, ← hP_eq, handoffPrefixEvents_delta_sum habs j (t + 1) ht]
          cases (slotList s).find? (fun u => decide (slotOf? s n' u = some j)) with
          | none => exact le_rfl
          | some u =>
            dsimp only
            split_ifs
            · exact hstrict (t + 1) u
            · exact le_rfl
  intro p j
  have hmin : mult (handoffStream s (8 * m) n' T' x) p j =
      mult (handoffStream s (8 * m) n' T' x) (min p T') j := by
    unfold mult
    refine Finset.sum_congr rfl fun i _ => ?_
    have hiT : i.val < T' := i.isLt
    have hiff : i.val < min p T' ↔ i.val < p := by omega
    by_cases hp : i.val < p <;> simp [hp, hiff]
  rw [hmin]
  unfold handoffStream
  rw [mult_ofList _ j (min p T') (min_le_right p T')]
  exact hprefix_nn j T le_rfl (min p T')

/-- **Step 3 (Strict-Turnstile Validity Preservation on `goodActSet`)**:
if `x` is a strict turnstile stream (`IsStrictTurnstile x`) and `s ∈ goodActSet x m` (`m ≥ 2`),
then `handoffStream s (8 * m) n' T' x` is also a strict turnstile stream. -/
theorem handoffStream_strict {U : Type*} [LinearOrder U] {T : ℕ}
    {x : TurnstileStream U T} (hstrict : IsStrictTurnstile x)
    {m n' T' : ℕ} (hm : 2 ≤ m) {s : ActVec U T} (hs : s ∈ goodActSet x m) :
    IsStrictTurnstile (handoffStream s (8 * m) n' T' x) := by
  have hprops := goodActSet_neighbor_props (eventAddRemoveAdj_refl x) hm hs
  refine handoffStream_strict_of_bound hstrict fun u hu => ?_
  have h1 := abs_mult_le_activity x ((s.1 u).val + 1) u
  have h2 : (activity x ((s.1 u).val + 1) u : ℤ) ≤ ((8 * m : ℕ) : ℤ) := by
    exact_mod_cast (hprops.1 u hu).2
  have h3 := abs_le.mp (h1.trans h2)
  omega

/-- **Step 3 (Neighbor Strict-Turnstile Validity Preservation on `goodActSet`)**:
if `EventAddRemoveAdj x y`, `y` is a strict turnstile stream, and `s ∈ goodActSet x m` (`m ≥ 2`),
then `handoffStream s (8 * m) n' T' y` is also a strict turnstile stream. -/
theorem handoffStream_strict_of_adj {U : Type*} [LinearOrder U] {T : ℕ}
    {x y : TurnstileStream U T} (hxy : EventAddRemoveAdj x y) (hstrict : IsStrictTurnstile y)
    {m n' T' : ℕ} (hm : 2 ≤ m) {s : ActVec U T} (hs : s ∈ goodActSet x m) :
    IsStrictTurnstile (handoffStream s (8 * m) n' T' y) := by
  have hprops := goodActSet_neighbor_props hxy hm hs
  refine handoffStream_strict_of_bound hstrict fun u hu => ?_
  have h1 := abs_mult_le_activity y ((s.1 u).val + 1) u
  have h2 : (activity y ((s.1 u).val + 1) u : ℤ) ≤ ((8 * m : ℕ) : ℤ) := by
    exact_mod_cast (hprops.1 u hu).2
  have h3 := abs_le.mp (h1.trans h2)
  omega

/-- **Step 3 (Exact 1-Event Adjacency Preservation on `goodActSet`)**:
if `EventAddRemoveAdj x y` and `s ∈ goodActSet x m` (`w = 8 * m`, `m ≥ 2`), then
`EventAddRemoveAdj (handoffStream s (8 * m) n' T' x) (handoffStream s (8 * m) n' T' y)`. -/
theorem handoffStream_eventAddRemoveAdj {U : Type*} [LinearOrder U] {T : ℕ}
    {x y : TurnstileStream U T} (hxy : EventAddRemoveAdj x y)
    {m n' T' : ℕ} (hm : 2 ≤ m) {s : ActVec U T} (hs : s ∈ goodActSet x m) :
    EventAddRemoveAdj (handoffStream s (8 * m) n' T' x) (handoffStream s (8 * m) n' T' y) := by
  refine listAddRemoveAdj_to_eventAddRemoveAdj ?_
  rcases hxy with rfl | ⟨tStar, hne_tStar, hnoop_tStar⟩
  · exact listAddRemoveAdj_refl _
  · have hxy' : EventAddRemoveAdj x y := Or.inr ⟨tStar, hne_tStar, hnoop_tStar⟩
    have hpx := goodActSet_neighbor_props (eventAddRemoveAdj_refl x) hm hs
    have hpy := goodActSet_neighbor_props hxy' hm hs
    have habs_x : ∀ u ∈ actHeavySet s, (mult x ((s.1 u).val + 1) u).natAbs ≤ 8 * m := fun u hu => by
      have h1 := abs_mult_le_activity x ((s.1 u).val + 1) u
      have h2 : (activity x ((s.1 u).val + 1) u : ℤ) ≤ ((8 * m : ℕ) : ℤ) := by
        exact_mod_cast (hpx.1 u hu).2
      have h3 := abs_le.mp (h1.trans h2)
      omega
    have habs_y : ∀ u ∈ actHeavySet s, (mult y ((s.1 u).val + 1) u).natAbs ≤ 8 * m := fun u hu => by
      have h1 := abs_mult_le_activity y ((s.1 u).val + 1) u
      have h2 : (activity y ((s.1 u).val + 1) u : ℤ) ≤ ((8 * m : ℕ) : ℤ) := by
        exact_mod_cast (hpy.1 u hu).2
      have h3 := abs_le.mp (h1.trans h2)
      omega
    -- Identify the single differing item uStar (if any) from x tStar / y tStar
    rcases eventAddRemoveAdj_mult_shift hxy' with rfl | ⟨tS, uStar, σ, hσ, hneS, hmult_s, _⟩
    · exact listAddRemoveAdj_refl _
    · -- Note tS = tStar!
      have htS_eq : tS = tStar := by
        by_contra hne_ts
        have h1 := hne_tStar tS hne_ts
        have h2 := hmult_s (tS.val + 1) uStar
        have h3 := hmult_s tS.val uStar
        rw [mult_succ, mult_succ, h1] at h2
        simp only [true_and, Nat.lt_succ_self, lt_irrefl, ↓reduceIte] at h2 h3
        omega
      subst htS_eq
      have hmult_eq_off : ∀ (t : ℕ) (u : U), u ≠ uStar → mult x t u = mult y t u := by
        intro t u hu
        have h1 := hmult_s t u; simp only [hu, false_and, ↓reduceIte] at h1; exact sub_eq_zero.mp h1
      have hmult_eq_before : ∀ (t : ℕ) (u : U), t ≤ tS.val → mult x t u = mult y t u := by
        intro t u ht
        have h1 := hmult_s t u
        have hnot : ¬ tS.val < t := by omega
        simp only [hnot, and_false, ↓reduceIte] at h1
        exact sub_eq_zero.mp h1
      have hmult_diff_le : ∀ (t : ℕ) (u : U), |mult x t u - mult y t u| ≤ 1 := by
        intro t u
        rw [hmult_s t u]
        split_ifs
        · rcases hσ with rfl | rfl <;> norm_num
        · norm_num
      have hrange_nd : ((List.finRange T).take T).Nodup := by
        rw [List.take_of_length_le (by simp)]; exact List.nodup_finRange T
      by_cases huH : uStar ∈ actHeavySet s
      · have hsu_lt : (s.1 uStar).val < T := by
          have hne_last : s.1 uStar ≠ Fin.last T := (mem_actHeavySet s uStar).mp huH
          exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (s.1 uStar).isLt) (fun h => hne_last (Fin.ext h))
        by_cases hle_act : tS.val ≤ (s.1 uStar).val
        · -- Case 2: tS ≤ s_{uStar}. Only step kAct = ⟨(s.1 uStar).val, hsu_lt⟩ differs (in Op1)!
          let kAct : Fin T := ⟨(s.1 uStar).val, hsu_lt⟩
          have hop2_eq : ∀ k : Fin T, handoffOp2 s n' x k = handoffOp2 s n' y k := by
            intro k
            by_cases hk : k = tS
            · subst k
              -- Both x tS and y tS either are noop or have item uStar with ¬ (s.1 uStar).val < tS.val!
              have hnot_lt : ¬ (s.1 uStar).val < tS.val := by omega
              have hx_only : ∀ v, x tS = .insert v ∨ x tS = .delete v → v = uStar := by
                intro v hv
                by_contra hvu
                have hm1 := hmult_eq_off (tS.val + 1) v hvu
                have hm0 := hmult_eq_off tS.val v hvu
                rw [mult_succ, mult_succ] at hm1
                have hd : deltaEvent v (x tS) = deltaEvent v (y tS) := by omega
                rcases hnoop_tStar with hx0 | hy0
                · rcases hv with hv | hv <;> rw [hx0] at hv <;> cases hv
                · rw [hy0] at hd
                  rcases hv with hv | hv <;> rw [hv] at hd <;> simp [deltaEvent] at hd
              have hy_only : ∀ v, y tS = .insert v ∨ y tS = .delete v → v = uStar := by
                intro v hv
                by_contra hvu
                have hm1 := hmult_eq_off (tS.val + 1) v hvu
                have hm0 := hmult_eq_off tS.val v hvu
                rw [mult_succ, mult_succ] at hm1
                have hd : deltaEvent v (x tS) = deltaEvent v (y tS) := by omega
                rcases hnoop_tStar with hx0 | hy0
                · rw [hx0] at hd
                  rcases hv with hv | hv <;> rw [hv] at hd <;> simp [deltaEvent] at hd
                · rcases hv with hv | hv <;> rw [hy0] at hv <;> cases hv
              have hop2_x : handoffOp2 s n' x tS = .noop := by
                unfold handoffOp2
                cases hx : x tS with
                | noop => rfl
                | insert v => rw [hx_only v (Or.inl hx)]; simp [hnot_lt]
                | delete v => rw [hx_only v (Or.inr hx)]; simp [hnot_lt]
              have hop2_y : handoffOp2 s n' y tS = .noop := by
                unfold handoffOp2
                cases hy : y tS with
                | noop => rfl
                | insert v => rw [hy_only v (Or.inl hy)]; simp [hnot_lt]
                | delete v => rw [hy_only v (Or.inr hy)]; simp [hnot_lt]
              rw [hop2_x, hop2_y]
            · unfold handoffOp2; rw [hne_tStar k hk]
          unfold handoffEvents handoffPrefixEvents
          refine listAddRemoveAdj_flatMap_one _ hrange_nd _ _ kAct (fun k _ hk => ?_) (fun _ => ?_)
          · unfold handoffStepEvents
            rw [hop2_eq k]
            congr 1
            unfold handoffOp1
            refine List.flatMap_congr fun u hu => ?_
            have hu_eq : (s.1 u).val = k.val := of_decide_eq_true (List.mem_filter.mp hu).2
            have hu_ne : u ≠ uStar := by
              intro h; subst h; exact hk (Fin.ext hu_eq.symm)
            rw [hmult_eq_off (k.val + 1) u hu_ne]
          · unfold handoffStepEvents
            rw [hop2_eq kAct]
            refine listAddRemoveAdj_append_right _ ?_
            unfold handoffOp1
            refine listAddRemoveAdj_flatMap_one _ ((slotList_nodup s).filter _) _ _ uStar
              (fun u _ hu => by rw [hmult_eq_off (kAct.val + 1) u hu]) (fun _ => ?_)
            cases hslot : slotOf? s n' uStar with
            | none => exact listAddRemoveAdj_refl []
            | some j =>
              exact unaryBlock_adj j (habs_x uStar huH) (habs_y uStar huH)
                (hmult_diff_le (kAct.val + 1) uStar)
        · -- Case 3: s_{uStar} < tS. All Op1 match; only Op2 at step tS differs!
          have hop1_eq : ∀ k : Fin T, handoffOp1 s (8 * m) n' x k = handoffOp1 s (8 * m) n' y k := by
            intro k
            unfold handoffOp1
            refine List.flatMap_congr fun u hu => ?_
            have hu_eq : (s.1 u).val = k.val := of_decide_eq_true (List.mem_filter.mp hu).2
            by_cases hu_eq_u : u = uStar
            · subst hu_eq_u
              have hle : k.val + 1 ≤ tS.val := by omega
              rw [hmult_eq_before (k.val + 1) u hle]
            · rw [hmult_eq_off (k.val + 1) u hu_eq_u]
          unfold handoffEvents handoffPrefixEvents
          refine listAddRemoveAdj_flatMap_one _ hrange_nd _ _ tS (fun k _ hk => ?_) (fun _ => ?_)
          · unfold handoffStepEvents
            rw [hop1_eq k]
            congr 1
            unfold handoffOp2; rw [hne_tStar k hk]
          · unfold handoffStepEvents
            rw [hop1_eq tS]
            refine listAddRemoveAdj_append_left _ ?_
            refine ⟨rfl, Or.inr ⟨0, by simp, fun i hi => ?_, ?_⟩⟩
            · have hi1 : 1 ≤ i := by omega
              rw [list_getD_eq_default _ _ hi1, list_getD_eq_default _ _ hi1]
            · simp only [List.getD_cons_zero]
              rcases hnoop_tStar with hx0 | hy0
              · left; unfold handoffOp2; rw [hx0]
              · right; unfold handoffOp2; rw [hy0]
      · -- Case 1: uStar ∉ actHeavySet s. Both handoffEvents are literally identical!
        have heq_all : handoffEvents s (8 * m) n' x = handoffEvents s (8 * m) n' y := by
          unfold handoffEvents handoffPrefixEvents
          refine List.flatMap_congr fun k _ => ?_
          unfold handoffStepEvents
          congr 1
          · unfold handoffOp1
            refine List.flatMap_congr fun u hu => ?_
            have huH' : u ∈ actHeavySet s := (mem_slotList s u).mp (List.mem_filter.mp hu).1
            have hne_u : u ≠ uStar := fun h => huH (h ▸ huH')
            rw [hmult_eq_off (k.val + 1) u hne_u]
          · congr 1
            by_cases hk : k = tS
            · subst k
              have hslot_none : slotOf? s n' uStar = none := slotOf?_eq_none_of_not_mem s n' huH
              have hx_only : ∀ v, x tS = .insert v ∨ x tS = .delete v → v = uStar := by
                intro v hv
                by_contra hvu
                have hm1 := hmult_eq_off (tS.val + 1) v hvu
                have hm0 := hmult_eq_off tS.val v hvu
                rw [mult_succ, mult_succ] at hm1
                have hd : deltaEvent v (x tS) = deltaEvent v (y tS) := by omega
                rcases hnoop_tStar with hx0 | hy0
                · rcases hv with hv | hv <;> rw [hx0] at hv <;> cases hv
                · rw [hy0] at hd
                  rcases hv with hv | hv <;> rw [hv] at hd <;> simp [deltaEvent] at hd
              have hy_only : ∀ v, y tS = .insert v ∨ y tS = .delete v → v = uStar := by
                intro v hv
                by_contra hvu
                have hm1 := hmult_eq_off (tS.val + 1) v hvu
                have hm0 := hmult_eq_off tS.val v hvu
                rw [mult_succ, mult_succ] at hm1
                have hd : deltaEvent v (x tS) = deltaEvent v (y tS) := by omega
                rcases hnoop_tStar with hx0 | hy0
                · rw [hx0] at hd
                  rcases hv with hv | hv <;> rw [hv] at hd <;> simp [deltaEvent] at hd
                · rcases hv with hv | hv <;> rw [hy0] at hv <;> cases hv
              have hop2_x : handoffOp2 s n' x tS = .noop := by
                unfold handoffOp2
                cases hx : x tS with
                | noop => rfl
                | insert v => dsimp only; rw [hx_only v (Or.inl hx), hslot_none]; simp
                | delete v => dsimp only; rw [hx_only v (Or.inr hx), hslot_none]; simp
              have hop2_y : handoffOp2 s n' y tS = .noop := by
                unfold handoffOp2
                cases hy : y tS with
                | noop => rfl
                | insert v => dsimp only; rw [hy_only v (Or.inl hy), hslot_none]; simp
                | delete v => dsimp only; rw [hy_only v (Or.inr hy), hslot_none]; simp
              rw [hop2_x, hop2_y]
            · unfold handoffOp2; rw [hne_tStar k hk]
        rw [heq_all]
        exact listAddRemoveAdj_refl _

/-- **Step 3 (Online Prefix Invariance of `handoffStepEvents`, `handoffQueryPos`, and `handoffStream`)**:
for any prefix length `k ≤ T`, if `x` and `y` agree on steps `< k`, then `handoffQueryPos` and the
prefix of `handoffStream` through step `k - 1` depend ONLY on `x_0..x_{k-1}` and `truncAct k s`. -/
lemma handoffStepEvents_truncAct_eq {U : Type*} [LinearOrder U] {T : ℕ}
    (k w n' : ℕ) (s : ActVec U T) {x y : TurnstileStream U T}
    (hxy : ∀ i : Fin T, i.val < k → x i = y i) {j : Fin T} (hj : j.val < k) :
    handoffStepEvents s w n' x j = handoffStepEvents (truncAct k s) w n' y j := by
  have hfilt : (slotList s).filter (fun u => decide ((s.1 u).val = j.val)) =
      (slotList (truncAct k s)).filter (fun u => decide (((truncAct k s).1 u).val = j.val)) := by
    rw [slotList_eq_truncAct_append k s, List.filter_append]
    have hright : ((slotList s).filter (fun u => decide (k ≤ (s.1 u).val))).filter
        (fun u => decide ((s.1 u).val = j.val)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro u hu
      have hge : k ≤ (s.1 u).val := of_decide_eq_true (List.mem_filter.mp hu).2
      simp only [decide_eq_true_eq]
      omega
    rw [hright, List.append_nil]
    refine List.filter_congr fun u hu => ?_
    have hu' := (mem_actHeavySet_truncAct k s u).mp ((mem_slotList _ u).mp hu)
    rw [truncAct_apply_of_lt k s hu'.1 hu'.2]
  have hmult_eq : ∀ u, mult x (j.val + 1) u = mult y (j.val + 1) u := by
    intro u
    unfold mult
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · rw [hxy i (by omega)]
    · rfl
  unfold handoffStepEvents
  congr 1
  · unfold handoffOp1
    rw [hfilt]
    refine List.flatMap_congr fun u hu => ?_
    have hu' := (mem_actHeavySet_truncAct k s u).mp ((mem_slotList _ u).mp (List.mem_filter.mp hu).1)
    rw [slotOf?_truncAct_eq k n' s hu'.1 hu'.2, hmult_eq u]
  · congr 1
    unfold handoffOp2
    rw [hxy j hj]
    cases y j with
    | noop => rfl
    | insert u =>
      dsimp only
      by_cases hlt : (s.1 u).val < j.val
      · have hlt_k : (s.1 u).val < k := lt_trans hlt hj
        have hne_last : s.1 u ≠ Fin.last T := fun h => by
          have := congrArg Fin.val h; simp at this; omega
        rw [truncAct_apply_of_lt k s hlt_k hne_last, slotOf?_truncAct_eq k n' s hlt_k hne_last]
      · have hnot' : ¬ ((truncAct k s).1 u).val < j.val := by
          unfold truncAct truncFin
          dsimp only
          split_ifs
          · exact hlt
          · simp
        simp [hlt, hnot']
    | delete u =>
      dsimp only
      by_cases hlt : (s.1 u).val < j.val
      · have hlt_k : (s.1 u).val < k := lt_trans hlt hj
        have hne_last : s.1 u ≠ Fin.last T := fun h => by
          have := congrArg Fin.val h; simp at this; omega
        rw [truncAct_apply_of_lt k s hlt_k hne_last, slotOf?_truncAct_eq k n' s hlt_k hne_last]
      · have hnot' : ¬ ((truncAct k s).1 u).val < j.val := by
          unfold truncAct truncFin
          dsimp only
          split_ifs
          · exact hlt
          · simp
        simp [hlt, hnot']

lemma handoffQueryPos_truncAct_eq {U : Type*} [LinearOrder U] {T : ℕ}
    (k w n' : ℕ) (s : ActVec U T) {j : Fin T} (hj : j.val < k) :
    handoffQueryPos s w n' j = handoffQueryPos (truncAct k s) w n' j := by
  let x0 : TurnstileStream U T := fun _ => .noop
  rw [← handoffPrefixEvents_length s w n' x0 j, ← handoffPrefixEvents_length (truncAct k s) w n' x0 j]
  unfold handoffPrefixEvents
  congr 1
  refine List.flatMap_congr fun i hi => ?_
  rcases List.mem_iff_getElem.mp hi with ⟨idx, hidx, hget⟩
  have hlen : ((List.finRange T).take (j.val + 1)).length ≤ j.val + 1 :=
    List.length_take_le (j.val + 1) (List.finRange T)
  rw [List.getElem_take, List.getElem_finRange] at hget
  have hi_val : i.val = idx := by simp [← hget]
  exact handoffStepEvents_truncAct_eq k w n' s (fun _ _ => rfl) (by omega)

lemma handoffStream_prefix_truncAct_eq {U : Type*} [LinearOrder U] {T : ℕ}
    (k w n' T' : ℕ) (s : ActVec U T) {x y : TurnstileStream U T}
    (hxy : ∀ i : Fin T, i.val < k → x i = y i)
    {j : Fin T} (hj : j.val < k) {p : Fin T'} (hp : p.val < handoffQueryPos s w n' j) :
    handoffStream s w n' T' x p = handoffStream (truncAct k s) w n' T' y p := by
  have hpref_eq : handoffPrefixEvents s w n' x (j.val + 1) =
      handoffPrefixEvents (truncAct k s) w n' y (j.val + 1) := by
    unfold handoffPrefixEvents
    refine List.flatMap_congr fun i hi => ?_
    rcases List.mem_iff_getElem.mp hi with ⟨idx, hidx, hget⟩
    have hlen : ((List.finRange T).take (j.val + 1)).length ≤ j.val + 1 :=
      List.length_take_le (j.val + 1) (List.finRange T)
    rw [List.getElem_take, List.getElem_finRange] at hget
    have hi_val : i.val = idx := by simp [← hget]
    exact handoffStepEvents_truncAct_eq k w n' s hxy (by omega)
  have hsplit : ∀ (s' : ActVec U T) (z : TurnstileStream U T),
      handoffEvents s' w n' z =
        handoffPrefixEvents s' w n' z (j.val + 1) ++
          (((List.finRange T).take T).drop (j.val + 1)).flatMap (handoffStepEvents s' w n' z) := by
    intro s' z
    unfold handoffEvents handoffPrefixEvents
    have ht : (List.finRange T).take T =
        (List.finRange T).take (j.val + 1) ++ ((List.finRange T).take T).drop (j.val + 1) := by
      have := (List.take_append_drop (j.val + 1) ((List.finRange T).take T)).symm
      rwa [List.take_take, min_eq_left (Nat.succ_le_of_lt j.isLt)] at this
    conv_lhs => rw [ht, List.flatMap_append]
  have hp_len1 : p.val < (handoffPrefixEvents s w n' x (j.val + 1)).length := by
    rw [handoffPrefixEvents_length]; exact hp
  have hp_len2 : p.val < (handoffPrefixEvents (truncAct k s) w n' y (j.val + 1)).length := by
    rw [← hpref_eq]; exact hp_len1
  unfold handoffStream
  rw [hsplit s x, hsplit (truncAct k s) y,
      list_getD_eq_getElem _ _ (by simp; omega),
      list_getD_eq_getElem _ _ (by simp; omega),
      List.getElem_append_left hp_len1,
      List.getElem_append_left hp_len2]
  simp only [hpref_eq]

/-! #### 5.5 Step 4: Online Causality, Adaptive Composition, Horizon Padding, and Theorem 2 -/

private lemma dyadicPrefixNodesAux_right_le (L : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ L) (t : ℕ) (node : DyadicNode L),
      node ∈ dyadicPrefixNodesAux L k hk t → dyadicRight L node ≤ t
  | 0, _, t, node, hmem => by
    unfold dyadicPrefixNodesAux at hmem
    split_ifs at hmem with ht
    · simp only [Finset.mem_singleton] at hmem
      subst hmem; simpa [dyadicRight] using ht
    · simp at hmem
  | k + 1, hk, t, node, hmem => by
    unfold dyadicPrefixNodesAux at hmem
    dsimp only at hmem
    split_ifs at hmem with hc
    · rcases Finset.mem_insert.mp hmem with rfl | hprev
      · dsimp only [dyadicRight]
        have hpos : 1 ≤ t / 2 ^ (L - (k + 1)) := by
          have hmod : (t / 2 ^ (L - (k + 1))) % 2 = 1 := hc.1
          exact Nat.pos_of_ne_zero fun h0 => by simp [h0] at hmod
        have hsub : t / 2 ^ (L - (k + 1)) - 1 + 1 = t / 2 ^ (L - (k + 1)) := by omega
        rw [hsub]
        exact Nat.div_mul_le_self t _
      · exact dyadicPrefixNodesAux_right_le L k (Nat.le_of_succ_le hk) t node hprev
    · exact dyadicPrefixNodesAux_right_le L k (Nat.le_of_succ_le hk) t node hmem

private lemma dyadicPrefixNodes_right_le (L t : ℕ) {node : DyadicNode L}
    (hmem : node ∈ dyadicPrefixNodes L t) : dyadicRight L node ≤ t :=
  dyadicPrefixNodesAux_right_le L L le_rfl t node hmem

private lemma isProbabilityMeasure_map_of_measurable {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) [IsProbabilityMeasure μ]
    {f : α → β} (hf : Measurable f) : IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma measure_pi_map_restrict {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (ν : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] :
    (Measure.pi ν).map (fun f : ι → ℝ => fun i : S => f i.1) =
      Measure.pi (fun i : S => ν i.1) := by
  have hmeas_res : Measurable (fun f : ι → ℝ => fun i : S => f i.1) := by
    rw [measurable_pi_iff]; intro i; exact measurable_pi_apply i.1
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hmeas_res (MeasurableSet.univ_pi hs)]
  have hpre : (fun f : ι → ℝ => fun i : S => f i.1) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i : ι => if h : i ∈ S then s ⟨i, h⟩ else Set.univ) := by
    ext f
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · intro hf i; split_ifs with h
      · exact hf ⟨i, h⟩
      · trivial
    · intro hf ⟨i, hi⟩; simpa [hi] using hf i
  rw [hpre, Measure.pi_pi]
  rw [← Finset.prod_subset (Finset.subset_univ S) (fun i _ hi => by simp [hi])]
  rw [← Finset.prod_attach S]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [i.2]

private lemma measure_prod_map_prodMap {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : α → γ} {g : β → δ} (hf : Measurable f) (hg : Measurable g) :
    (μ.prod ν).map (Prod.map f g) = (μ.map f).prod (ν.map g) := by
  have : IsProbabilityMeasure (μ.map f) := isProbabilityMeasure_map_of_measurable μ hf
  have : IsProbabilityMeasure (ν.map g) := isProbabilityMeasure_map_of_measurable ν hg
  symm
  refine Measure.prod_eq fun s t hs ht => ?_
  have hpre : Prod.map f g ⁻¹' (s ×ˢ t) = (f ⁻¹' s) ×ˢ (g ⁻¹' t) := by
    ext ⟨a, b⟩; rfl
  rw [Measure.map_apply (hf.prodMap hg) (hs.prod ht), hpre,
      Measure.prod_prod, Measure.map_apply hf hs, Measure.map_apply hg ht]

/-- Prefix invariance of `lazyATRule`: for `x, y` agreeing on steps `< k`, the `k`-truncated
halting time agrees pointwise for every noise realization `(ρ, ν)`. -/
lemma lazyATRule_truncFin_eq {U : Type*} [DecidableEq U] {T : ℕ}
    (k : ℕ) {x y : TurnstileStream U T} (hxy : ∀ i : Fin T, i.val < k → x i = y i)
    (u : U) (τ ρ : ℤ) (ν : Fin T → ℤ) :
    truncFin k (lazyATRule x u τ ρ ν) = truncFin k (lazyATRule y u τ ρ ν) := by
  have hact : ∀ i : Fin T, i.val < k → activity x (i.val + 1) u = activity y (i.val + 1) u := by
    intro i hi
    unfold activity
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · rw [hxy j (by omega)]
    · rfl
  have hfwd : ∀ (a b : TurnstileStream U T),
      (∀ i : Fin T, i.val < k → activity a (i.val + 1) u = activity b (i.val + 1) u) →
      (lazyATRule a u τ ρ ν).val < k → lazyATRule a u τ ρ ν ≠ Fin.last T →
      lazyATRule a u τ ρ ν = lazyATRule b u τ ρ ν := by
    intro a b hab hlt hne
    have hlt_T : (lazyATRule a u τ ρ ν).val < T :=
      Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (lazyATRule a u τ ρ ν).isLt) (fun h => hne (Fin.ext h))
    let tStar : Fin T := ⟨(lazyATRule a u τ ρ ν).val, hlt_T⟩
    have hcs : lazyATRule a u τ ρ ν = tStar.castSucc := Fin.ext rfl
    have hr := (lazyATRule_eq_castSucc_iff a u τ ρ ν tStar).mp hcs
    have hts_lt : tStar.val < k := hlt
    rw [hcs]
    symm
    refine (lazyATRule_eq_castSucc_iff b u τ ρ ν tStar).mpr ⟨?_, ?_⟩
    · rw [← hab tStar hts_lt]; exact hr.1
    · intro s hs
      have hs_lt : s.val < k := lt_trans hs hts_lt
      rw [← hab s hs_lt]; exact hr.2 s hs
  by_cases hx : (lazyATRule x u τ ρ ν).val < k ∧ lazyATRule x u τ ρ ν ≠ Fin.last T
  · rw [hfwd x y hact hx.1 hx.2]
  · by_cases hy : (lazyATRule y u τ ρ ν).val < k ∧ lazyATRule y u τ ρ ν ≠ Fin.last T
    · rw [← hfwd y x (fun i hi => (hact i hi).symm) hy.1 hy.2]
    · unfold truncFin; simp [hx, hy]

lemma lazyATPMF_map_truncFin_eq {U : Type*} [DecidableEq U] {T : ℕ}
    (k : ℕ) {x y : TurnstileStream U T} (hxy : ∀ i : Fin T, i.val < k → x i = y i)
    (u : U) (τ : ℤ) (ε₁ : ℝ) (hε₁ : 0 < ε₁) :
    (lazyATPMF x u τ ε₁ hε₁).map (truncFin k) =
      (lazyATPMF y u τ ε₁ hε₁).map (truncFin k) := by
  rw [lazyATPMF_eq_map_atNoise, lazyATPMF_eq_map_atNoise, PMF.map_comp, PMF.map_comp]
  congr 1; funext p
  exact lazyATRule_truncFin_eq k hxy u τ p.1 p.2

/-- Prefix invariance of the full-universe activation vector `lazyATVector`:
if `x` and `y` agree on steps `< k`, the pushed-forward distributions under `truncAct k` are identical. -/
lemma lazyATVector_map_truncAct_eq {U : Type*} [DecidableEq U] {T : ℕ}
    (k : ℕ) {x y : TurnstileStream U T} (hxy : ∀ i : Fin T, i.val < k → x i = y i)
    (τ : ℤ) (ε₁ : ℝ) (hε₁ : 0 < ε₁) :
    (lazyATVector x τ ε₁ hε₁).map (truncAct k) =
      (lazyATVector y τ ε₁ hε₁).map (truncAct k) := by
  classical
  let S : Finset U := activeItems x ∪ activeItems y
  have hxS : activeItems x ⊆ S := Finset.subset_union_left
  have hyS : activeItems y ⊆ S := Finset.subset_union_right
  have heval : ∀ (z : TurnstileStream U T), activeItems z ⊆ S → ∀ t : ActVec U T,
      ((lazyATVector z τ ε₁ hε₁).map (truncAct k)) t =
        if ∀ u : U, u ∉ S → t.1 u = Fin.last T then
          ∏ u ∈ S, ((lazyATPMF z u τ ε₁ hε₁).map (truncFin k)) (t.1 u)
        else 0 := by
    intro z hzS t
    rw [PMF.map_apply]
    let suppS : Finset (ActVec U T) := Finset.univ.image (extendActVec S)
    have hzero : ∀ s : ActVec U T, s ∉ suppS →
        (if t = truncAct k s then lazyATVector z τ ε₁ hε₁ s else 0) = 0 := by
      intro s hs
      split_ifs with ht
      · rw [lazyATVector_apply_superset z τ ε₁ hε₁ hzS]
        split_ifs with h
        · exfalso; apply hs
          refine Finset.mem_image.mpr ⟨fun u : S => s.1 u.1, Finset.mem_univ _, ?_⟩
          apply Subtype.ext; funext u
          by_cases hu : u ∈ S <;> simp [extendActVec, hu, h]
        · rfl
      · rfl
    rw [tsum_eq_sum (s := suppS) (fun s hs => by convert hzero s hs),
        Finset.sum_image (fun f₁ _ f₂ _ hf => extendActVec_injective S hf)]
    have htrunc_ext : ∀ g : S → Fin (T + 1),
        truncAct k (extendActVec S g) = extendActVec S (fun u => truncFin k (g u)) := by
      intro g
      apply Subtype.ext; funext u
      by_cases hu : u ∈ S
      · simp [truncAct, extendActVec, hu]
      · simp [truncAct, extendActVec, hu, truncFin]
    by_cases htS : ∀ u : U, u ∉ S → t.1 u = Fin.last T
    · rw [ite_eq_left_iff.mpr (fun hn => absurd htS hn)]
      have ht_eq : t = extendActVec S (fun u => t.1 u.1) := by
        apply Subtype.ext; funext u
        by_cases hu : u ∈ S <;> simp [extendActVec, hu, htS]
      have hterm : ∀ g : S → Fin (T + 1),
          (if t = truncAct k (extendActVec S g) then lazyATVector z τ ε₁ hε₁ (extendActVec S g) else 0) =
            ∏ u : S, if t.1 u.1 = truncFin k (g u) then lazyATPMF z u.1 τ ε₁ hε₁ (g u) else 0 := by
        intro g
        rw [htrunc_ext g]
        have hiff : t = extendActVec S (fun u => truncFin k (g u)) ↔
            ∀ u : S, t.1 u.1 = truncFin k (g u) := by
          conv_lhs => rw [ht_eq]
          constructor
          · intro h u; have := extendActVec_injective S h; exact congrFun this u
          · intro h; congr 1; funext u; exact h u
        by_cases hall : ∀ u : S, t.1 u.1 = truncFin k (g u)
        · have heq : t = extendActVec S (fun u => truncFin k (g u)) := hiff.mpr hall
          simp only [heq, ↓reduceIte]
          rw [lazyATVector_apply_superset z τ ε₁ hε₁ hzS]
          rw [ite_eq_left_iff.mpr (fun hn => absurd (fun u hu => by simp [extendActVec, hu]) hn)]
          rw [← Finset.prod_attach S]
          refine Finset.prod_congr rfl fun u _ => ?_
          simp [extendActVec, u.2]
        · have hne : t ≠ extendActVec S (fun u => truncFin k (g u)) := fun h => hall (hiff.mp h)
          simp only [hne, ↓reduceIte]
          push Not at hall
          rcases hall with ⟨u0, hu0⟩
          symm
          refine Finset.prod_eq_zero (Finset.mem_univ u0) ?_
          simp [hu0]
      trans (∑ g : S → Fin (T + 1),
        ∏ u : S, if t.1 u.1 = truncFin k (g u) then lazyATPMF z u.1 τ ε₁ hε₁ (g u) else 0)
      · exact Finset.sum_congr rfl fun g _ => by convert hterm g
      rw [← Fintype.prod_sum (fun (u : S) (a : Fin (T + 1)) =>
        if t.1 u.1 = truncFin k a then lazyATPMF z u.1 τ ε₁ hε₁ a else 0)]
      rw [← Finset.prod_attach S]
      refine Finset.prod_congr rfl fun u _ => ?_
      rw [PMF.map_apply, tsum_fintype]
      exact Finset.sum_congr rfl fun a _ => by split_ifs <;> rfl
    · rw [ite_eq_right_iff.mpr (fun h => absurd h htS)]
      refine Finset.sum_eq_zero fun g _ => ?_
      have hne : t ≠ truncAct k (extendActVec S g) := by
        intro h
        apply htS
        intro u hu
        rw [h, htrunc_ext g]
        simp [extendActVec, hu]
      simp [hne]
  ext t
  rw [heval x hxS t, heval y hyS t]
  split_ifs with h
  · refine Finset.prod_congr rfl fun u _ => ?_
    rw [lazyATPMF_map_truncFin_eq k hxy u τ ε₁ hε₁]
  · rfl

/-- Step 2 + Step 3 light Binary Tree mechanism conditioned on `s : ActVec U T`. -/
noncomputable def coreLightTreeMech {U : Type*} [DecidableEq U] {T : ℕ}
    (mode : PresenceMode) (w : ℕ) (vL : ℝ≥0) (x : TurnstileStream U T) (s : ActVec U T) :
    Measure (Fin T → ℝ) :=
  (gaussianBinaryTreeRaw (Nat.clog 2 T) (coreLightDelta mode s w) vL x).map
    (dyadicTreeToPrefixes T (Nat.clog 2 T))

/-- Deterministic extraction map from the core oracle's output `g : Fin T' → ℝ` to `Fin T → ℝ`
at query positions `handoffQueryPos s w n' k - 1`. -/
noncomputable def coreHeavyExtract {U : Type*} [LinearOrder U] {T : ℕ}
    (s : ActVec U T) (w n' T' : ℕ) (g : Fin T' → ℝ) : Fin T → ℝ :=
  fun k =>
    if h : handoffQueryPos s w n' k ≤ T' then
      g ⟨handoffQueryPos s w n' k - 1, by
        have hp := handoffQueryPos_pos s w n' k; omega⟩
    else 0

lemma measurable_coreHeavyExtract {U : Type*} [LinearOrder U] {T : ℕ}
    (s : ActVec U T) (w n' T' : ℕ) :
    Measurable (coreHeavyExtract s w n' T') := by
  rw [measurable_pi_iff]
  intro k
  unfold coreHeavyExtract
  split_ifs with h
  · exact measurable_pi_apply _
  · exact measurable_const

/-- Step 3 heavy oracle mechanism conditioned on `s : ActVec U T`. -/
noncomputable def coreHeavyMech {U : Type*} [LinearOrder U] {T : ℕ}
    (w n' T' : ℕ) (oracle : TurnstileStream (Fin n') T' → Measure (Fin T' → ℝ))
    (x : TurnstileStream U T) (s : ActVec U T) : Measure (Fin T → ℝ) :=
  (oracle (handoffStream s w n' T' x)).map (coreHeavyExtract s w n' T')

/-- **Full Composed Reduction Mechanism of Theorem 2 (`coreReducedMech`)**:
1. Sample `s ~ lazyATVector x (6 * m) (ε / 3)` (zero-suppressed AboveThreshold).
2. Conditioned on `s`, independently run `coreLightTreeMech` (`w = 8 * m`, variance `vL`) and
   `coreHeavyMech` (core oracle on fixed-length unary handoff stream `handoffStream s (8 * m) n' T' x`).
3. Output `f_L + f_H : Fin T → ℝ`. -/
noncomputable def coreReducedMech {U : Type*} [LinearOrder U] {T : ℕ}
    (mode : PresenceMode) (m n' T' : ℕ) (ε₁ : ℝ) (hε₁ : 0 < ε₁) (vL : ℝ≥0)
    (oracle : TurnstileStream (Fin n') T' → Measure (Fin T' → ℝ))
    (x : TurnstileStream U T) : Measure (Fin T → ℝ) :=
  (lazyATVector x (6 * (m : ℤ)) ε₁ hε₁).toMeasure.bind fun s =>
    ((coreLightTreeMech mode (8 * m) vL x s).prod
      (coreHeavyMech (8 * m) n' T' oracle x s)).map (fun p t => p.1 t + p.2 t)

/-- Online prefix invariance of `coreLightTreeMech`:
`(coreLightTreeMech ... x s).map (prefixProj k hk)` depends ONLY on `x_0..x_{k-1}` and `truncAct k s`. -/
lemma coreLightTreeMech_prefix_eq {U : Type*} [DecidableEq U] {T : ℕ}
    (mode : PresenceMode) (w : ℕ) (vL : ℝ≥0) (k : ℕ) (hk : k ≤ T) (s : ActVec U T)
    {x y : TurnstileStream U T} (hxy : ∀ i : Fin T, i.val < k → x i = y i) :
    (coreLightTreeMech mode w vL x s).map (prefixProj k hk) =
      (coreLightTreeMech mode w vL y (truncAct k s)).map (prefixProj k hk) := by
  let L := Nat.clog 2 T
  let S : Finset (DyadicNode L) := Finset.univ.filter fun node : DyadicNode L => dyadicRight L node ≤ k
  let projS : (DyadicNode L → ℝ) → (S → ℝ) := fun ω node => ω node.1
  let evalS : (S → ℝ) → (Fin k → ℝ) := fun f i =>
    ∑ node ∈ (dyadicPrefixNodes L (i.val + 1)).attach,
      f ⟨node.1, by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (dyadicPrefixNodes_right_le L (i.val + 1) node.2).trans (Nat.succ_le_of_lt i.isLt)⟩
  have hmeas_projS : Measurable projS := by
    rw [measurable_pi_iff]; intro node; exact measurable_pi_apply node.1
  have hmeas_evalS : Measurable evalS := by
    rw [measurable_pi_iff]
    intro i
    exact Finset.measurable_sum _ fun node _ => measurable_pi_apply _
  have hcomp : prefixProj k hk ∘ dyadicTreeToPrefixes T L = evalS ∘ projS := by
    funext ω i
    simp only [Function.comp_apply, prefixProj, dyadicTreeToPrefixes, evalS, projS]
    exact (Finset.sum_attach (dyadicPrefixNodes L (i.val + 1)) ω).symm
  -- Check that for every node ∈ S, dyadicNodeSum agrees between (x, s) and (y, truncAct k s)
  have hnode_eq : ∀ node ∈ S,
      dyadicNodeSum L (coreLightDelta mode s w x) node =
        dyadicNodeSum L (coreLightDelta mode (truncAct k s) w y) node := by
    intro node hnode
    have hright : dyadicRight L node ≤ k := (Finset.mem_filter.mp hnode).2
    have hlight_eq : ∀ t : ℕ, t ≤ k →
        coreLightCount mode x s w t = coreLightCount mode y (truncAct k s) w t := by
      intro t ht
      let A := activeItems x ∪ activeItems y
      have hxA : coreLightCount mode x s w t = ∑ u ∈ A, coreLightInd mode x s w t u := by
        unfold coreLightCount
        refine Finset.sum_subset Finset.subset_union_left fun u _ hu => ?_
        unfold coreLightInd; rw [mult_eq_zero_of_not_mem_activeItems hu, presenceBool_zero]; simp
      have hyA : coreLightCount mode y (truncAct k s) w t =
          ∑ u ∈ A, coreLightInd mode y (truncAct k s) w t u := by
        unfold coreLightCount
        refine Finset.sum_subset Finset.subset_union_right fun u _ hu => ?_
        unfold coreLightInd; rw [mult_eq_zero_of_not_mem_activeItems hu, presenceBool_zero]; simp
      rw [hxA, hyA]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hm : mult x t u = mult y t u := by
        unfold mult
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs with hi
        · rw [hxy i (lt_of_lt_of_le hi ht)]
        · rfl
      have ha : activity x t u = activity y t u := by
        unfold activity
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs with hi
        · rw [hxy i (lt_of_lt_of_le hi ht)]
        · rfl
      have hs_iff : t ≤ (s.1 u).val ↔ t ≤ ((truncAct k s).1 u).val := by
        unfold truncAct truncFin
        dsimp only
        by_cases hlt : (s.1 u).val < k ∧ s.1 u ≠ Fin.last T
        · simp [hlt]
        · simp only [hlt, ↓reduceIte, Fin.val_last]
          have hge : k ≤ (s.1 u).val := by
            by_cases hlast : s.1 u = Fin.last T
            · rw [hlast]; simp; exact hk
            · exact Nat.le_of_not_lt fun hc => hlt ⟨hc, hlast⟩
          have h1 : t ≤ (s.1 u).val := ht.trans hge
          have h2 : t ≤ T := ht.trans hk
          simp [h1, h2]
      unfold coreLightInd
      rw [hm, ha]
      by_cases h1 : t ≤ (s.1 u).val
      · have h2 : t ≤ ((truncAct k s).1 u).val := hs_iff.mp h1
        simp [h1, h2]
      · have h2 : ¬ t ≤ ((truncAct k s).1 u).val := fun h => h1 (hs_iff.mpr h)
        simp [h1, h2]
    unfold dyadicNodeSum
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · have hi_lt : i.val < k := lt_of_lt_of_le hi.2 hright
      unfold coreLightDelta
      rw [hlight_eq (i.val + 1) hi_lt, hlight_eq i.val (Nat.le_of_lt hi_lt)]
    · rfl
  unfold coreLightTreeMech
  rw [Measure.map_map (measurable_prefixProj k hk) (measurable_dyadicTreeToPrefixes T L),
      Measure.map_map (measurable_prefixProj k hk) (measurable_dyadicTreeToPrefixes T L),
      hcomp,
      ← Measure.map_map hmeas_evalS hmeas_projS,
      ← Measure.map_map hmeas_evalS hmeas_projS]
  congr 1
  unfold gaussianBinaryTreeRaw gaussianVecMech
  rw [measure_pi_map_restrict S, measure_pi_map_restrict S]
  congr 1; funext node
  unfold gaussianMech
  dsimp only
  rw [hnode_eq node.1 node.2]

/-- Online prefix invariance of `coreHeavyMech`:
if `oracle` is online (`IsOnlineMech oracle`), then `(coreHeavyMech ... x s).map (prefixProj k hk)`
depends ONLY on `x_0..x_{k-1}` and `truncAct k s`. -/
lemma coreHeavyMech_prefix_eq {U : Type*} [LinearOrder U] {T : ℕ}
    (w n' T' : ℕ) {oracle : TurnstileStream (Fin n') T' → Measure (Fin T' → ℝ)}
    (honline : IsOnlineMech oracle)
    (k : ℕ) (hk : k ≤ T) (s : ActVec U T)
    {x y : TurnstileStream U T} (hxy : ∀ i : Fin T, i.val < k → x i = y i) :
    (coreHeavyMech w n' T' oracle x s).map (prefixProj k hk) =
      (coreHeavyMech w n' T' oracle y (truncAct k s)).map (prefixProj k hk) := by
  by_cases hk0 : k = 0
  · subst hk0
    have hcomp : ∀ s' : ActVec U T,
        prefixProj 0 hk ∘ coreHeavyExtract s' w n' T' = id ∘ prefixProj 0 (Nat.zero_le T') := by
      intro s'; funext g i; exact Fin.elim0 i
    unfold coreHeavyMech
    rw [Measure.map_map (measurable_prefixProj 0 hk) (measurable_coreHeavyExtract s w n' T'),
        Measure.map_map (measurable_prefixProj 0 hk) (measurable_coreHeavyExtract (truncAct 0 s) w n' T'),
        hcomp s, hcomp (truncAct 0 s),
        ← Measure.map_map measurable_id (measurable_prefixProj 0 (Nat.zero_le T')),
        ← Measure.map_map measurable_id (measurable_prefixProj 0 (Nat.zero_le T'))]
    congr 1
    exact honline 0 (Nat.zero_le T') _ _ (fun p hp => by omega)
  · let lastK : Fin T := ⟨k - 1, by omega⟩
    let P : ℕ := min (handoffQueryPos s w n' lastK) T'
    have hP_le : P ≤ T' := min_le_right _ _
    let extractP : (Fin P → ℝ) → (Fin k → ℝ) := fun g i =>
      let j : Fin T := ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩
      if h : handoffQueryPos s w n' j ≤ T' then
        g ⟨handoffQueryPos s w n' j - 1, by
          have hpos := handoffQueryPos_pos s w n' j
          have hmono : handoffQueryPos s w n' j ≤ handoffQueryPos s w n' lastK :=
            handoffQueryPos_mono s w n' (show j ≤ lastK by
              change i.val ≤ k - 1; omega)
          dsimp only [P]
          omega⟩
      else 0
    have hmeas_extP : Measurable extractP := by
      rw [measurable_pi_iff]
      intro i
      dsimp only [extractP]
      split_ifs with h
      · exact measurable_pi_apply _
      · exact measurable_const
    have hcomp1 : prefixProj k hk ∘ coreHeavyExtract s w n' T' = extractP ∘ prefixProj P hP_le := by
      funext g i
      simp only [Function.comp_apply, prefixProj, coreHeavyExtract, extractP]
    have hcomp2 : prefixProj k hk ∘ coreHeavyExtract (truncAct k s) w n' T' =
        extractP ∘ prefixProj P hP_le := by
      funext g i
      simp only [Function.comp_apply, prefixProj, coreHeavyExtract, extractP]
      have hj_lt : (⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ : Fin T).val < k := i.isLt
      have hq_eq : handoffQueryPos (truncAct k s) w n' ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ =
          handoffQueryPos s w n' ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ :=
        (handoffQueryPos_truncAct_eq k w n' s hj_lt).symm
      by_cases h : handoffQueryPos s w n' ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ ≤ T'
      · have h' : handoffQueryPos (truncAct k s) w n' ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ ≤ T' := by
          rwa [hq_eq]
        simp only [h, h', ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp only; rw [hq_eq]
      · have h' : ¬ handoffQueryPos (truncAct k s) w n' ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ ≤ T' := by
          rwa [hq_eq]
        simp [h, h']
    unfold coreHeavyMech
    rw [Measure.map_map (measurable_prefixProj k hk) (measurable_coreHeavyExtract s w n' T'),
        Measure.map_map (measurable_prefixProj k hk) (measurable_coreHeavyExtract (truncAct k s) w n' T'),
        hcomp1, hcomp2,
        ← Measure.map_map hmeas_extP (measurable_prefixProj P hP_le),
        ← Measure.map_map hmeas_extP (measurable_prefixProj P hP_le)]
    congr 1
    refine honline P hP_le (handoffStream s w n' T' x) (handoffStream (truncAct k s) w n' T' y) ?_
    intro p hp
    have hp_q : p.val < handoffQueryPos s w n' lastK := lt_of_lt_of_le hp (min_le_left _ _)
    exact handoffStream_prefix_truncAct_eq k w n' T' s hxy (show lastK.val < k by dsimp only [lastK]; omega) hp_q

/-- **Online Causality of `coreReducedMech`**:
if the core oracle `oracle` is online (`IsOnlineMech oracle`) and probability-valued, then the
entire composed reduction mechanism `coreReducedMech` is strictly online (`IsOnlineMech`). -/
theorem coreReducedMech_isOnline {U : Type*} [LinearOrder U] {T : ℕ}
    (mode : PresenceMode) (m n' T' : ℕ) (ε₁ : ℝ) (hε₁ : 0 < ε₁) (vL : ℝ≥0)
    {oracle : TurnstileStream (Fin n') T' → Measure (Fin T' → ℝ)}
    [∀ y, IsProbabilityMeasure (oracle y)] (honline : IsOnlineMech oracle) :
    IsOnlineMech (coreReducedMech (U := U) (T := T) mode m n' T' ε₁ hε₁ vL oracle) := by
  intro k hk x y hxy
  have hmeas_add : Measurable (fun p : (Fin T → ℝ) × (Fin T → ℝ) => fun t => p.1 t + p.2 t) := by
    rw [measurable_pi_iff]; intro t
    exact ((measurable_pi_apply t).comp measurable_fst).add ((measurable_pi_apply t).comp measurable_snd)
  have hmeas_addK : Measurable (fun p : (Fin k → ℝ) × (Fin k → ℝ) => fun t => p.1 t + p.2 t) := by
    rw [measurable_pi_iff]; intro t
    exact ((measurable_pi_apply t).comp measurable_fst).add ((measurable_pi_apply t).comp measurable_snd)
  let K : TurnstileStream U T → ActVec U T → Measure (Fin k → ℝ) := fun z s =>
    (((coreLightTreeMech mode (8 * m) vL z s).prod
      (coreHeavyMech (8 * m) n' T' oracle z s)).map (fun p t => p.1 t + p.2 t)).map (prefixProj k hk)
  have hK_eq : ∀ s : ActVec U T, K x s = K y (truncAct k s) := by
    intro s
    have hcomp : ∀ z (s' : ActVec U T),
        K z s' = (((coreLightTreeMech mode (8 * m) vL z s').map (prefixProj k hk)).prod
          ((coreHeavyMech (8 * m) n' T' oracle z s').map (prefixProj k hk))).map
          (fun p t => p.1 t + p.2 t) := by
      intro z s'
      have : IsProbabilityMeasure (coreLightTreeMech mode (8 * m) vL z s') :=
        isProbabilityMeasure_map_of_measurable _ (measurable_dyadicTreeToPrefixes T (Nat.clog 2 T))
      have : IsProbabilityMeasure (coreHeavyMech (8 * m) n' T' oracle z s') :=
        isProbabilityMeasure_map_of_measurable _ (measurable_coreHeavyExtract s' (8 * m) n' T')
      dsimp only [K]
      rw [Measure.map_map (measurable_prefixProj k hk) hmeas_add]
      have hfun : prefixProj k hk ∘ (fun p : (Fin T → ℝ) × (Fin T → ℝ) => fun t => p.1 t + p.2 t) =
          (fun p : (Fin k → ℝ) × (Fin k → ℝ) => fun t => p.1 t + p.2 t) ∘
            Prod.map (prefixProj k hk) (prefixProj k hk) := by
        funext ⟨f, g⟩ i; rfl
      rw [hfun, ← Measure.map_map hmeas_addK ((measurable_prefixProj k hk).prodMap (measurable_prefixProj k hk)),
          measure_prod_map_prodMap _ _ (measurable_prefixProj k hk) (measurable_prefixProj k hk)]
    rw [hcomp x s, hcomp y (truncAct k s),
        coreLightTreeMech_prefix_eq mode (8 * m) vL k hk s hxy,
        coreHeavyMech_prefix_eq (8 * m) n' T' honline k hk s hxy]
  have hK_y_trunc : ∀ s : ActVec U T, K y s = K y (truncAct k s) := by
    intro s
    have hsym : ∀ i : Fin T, i.val < k → y i = y i := fun _ _ => rfl
    have : IsProbabilityMeasure (coreLightTreeMech mode (8 * m) vL y s) :=
      isProbabilityMeasure_map_of_measurable _ (measurable_dyadicTreeToPrefixes T (Nat.clog 2 T))
    have : IsProbabilityMeasure (coreHeavyMech (8 * m) n' T' oracle y s) :=
      isProbabilityMeasure_map_of_measurable _ (measurable_coreHeavyExtract s (8 * m) n' T')
    have : IsProbabilityMeasure (coreLightTreeMech mode (8 * m) vL y (truncAct k s)) :=
      isProbabilityMeasure_map_of_measurable _ (measurable_dyadicTreeToPrefixes T (Nat.clog 2 T))
    have : IsProbabilityMeasure (coreHeavyMech (8 * m) n' T' oracle y (truncAct k s)) :=
      isProbabilityMeasure_map_of_measurable _ (measurable_coreHeavyExtract (truncAct k s) (8 * m) n' T')
    dsimp only [K]
    rw [Measure.map_map (measurable_prefixProj k hk) hmeas_add,
        Measure.map_map (measurable_prefixProj k hk) hmeas_add]
    have hfun : prefixProj k hk ∘ (fun p : (Fin T → ℝ) × (Fin T → ℝ) => fun t => p.1 t + p.2 t) =
        (fun p : (Fin k → ℝ) × (Fin k → ℝ) => fun t => p.1 t + p.2 t) ∘
          Prod.map (prefixProj k hk) (prefixProj k hk) := by
      funext ⟨f, g⟩ i; rfl
    rw [hfun,
        ← Measure.map_map hmeas_addK ((measurable_prefixProj k hk).prodMap (measurable_prefixProj k hk)),
        ← Measure.map_map hmeas_addK ((measurable_prefixProj k hk).prodMap (measurable_prefixProj k hk)),
        measure_prod_map_prodMap _ _ (measurable_prefixProj k hk) (measurable_prefixProj k hk),
        measure_prod_map_prodMap _ _ (measurable_prefixProj k hk) (measurable_prefixProj k hk),
        coreLightTreeMech_prefix_eq mode (8 * m) vL k hk s hsym,
        coreHeavyMech_prefix_eq (8 * m) n' T' honline k hk s hsym]
  unfold coreReducedMech
  rw [Measure.map_bind (Measurable.of_discrete).aemeasurable (measurable_prefixProj k hk).aemeasurable,
      Measure.map_bind (Measurable.of_discrete).aemeasurable (measurable_prefixProj k hk).aemeasurable]
  change (lazyATVector x (6 * (m : ℤ)) ε₁ hε₁).toMeasure.bind (K x) =
    (lazyATVector y (6 * (m : ℤ)) ε₁ hε₁).toMeasure.bind (K y)
  have h1 : (lazyATVector x (6 * (m : ℤ)) ε₁ hε₁).toMeasure.bind (K x) =
      ((lazyATVector x (6 * (m : ℤ)) ε₁ hε₁).toMeasure.map (truncAct k)).bind (K y) := by
    rw [Measure.bind_map (Measurable.of_discrete).aemeasurable (Measurable.of_discrete).aemeasurable]
    congr 1; funext s; exact hK_eq s
  have h2 : (lazyATVector y (6 * (m : ℤ)) ε₁ hε₁).toMeasure.bind (K y) =
      ((lazyATVector y (6 * (m : ℤ)) ε₁ hε₁).toMeasure.map (truncAct k)).bind (K y) := by
    rw [Measure.bind_map (Measurable.of_discrete).aemeasurable (Measurable.of_discrete).aemeasurable]
    congr 1; funext s; exact hK_y_trunc s
  rw [h1, h2, ← pmf_map_toMeasure, ← pmf_map_toMeasure,
      lazyATVector_map_truncAct_eq k hxy (6 * (m : ℤ)) ε₁ hε₁]

/-- Elementary logarithm-vs-power bound: for all `x > 0` and `α > 0`, `Real.log x ≤ x ^ α / α`. -/
lemma log_le_rpow_div {x α : ℝ} (hx : 0 < x) (hα : 0 < α) :
    Real.log x ≤ x ^ α / α := by
  have h1 : Real.log (x ^ α) ≤ x ^ α - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx α)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hα]
  linarith

/-- Elementary inequality `Real.exp (2 / 3) ≤ 2` (used in Step 4 of Theorem 2). -/
lemma exp_two_thirds_le_two : Real.exp ((2 : ℝ) / 3) ≤ 2 := by
  have hcube : (Real.exp ((2 : ℝ) / 3)) ^ (3 : ℕ) ≤ (2 : ℝ) ^ (3 : ℕ) := by
    rw [← Real.exp_natCast_mul]
    have hmul : ((3 : ℕ) : ℝ) * ((2 : ℝ) / 3) = 2 := by norm_num
    rw [hmul]
    have he1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [he2]
    nlinarith [Real.exp_pos 1]
  nlinarith [Real.exp_pos ((2 : ℝ) / 3), sq_nonneg (Real.exp ((2 : ℝ) / 3) - 2)]

/-- Modular Step 4 privacy theorem for `coreReducedMech` (`ProbApproxDP` at `(ε, δ)` on valid
streams `ValidEventAddRemoveAdj strictOnly`). -/
theorem coreReducedMech_probApproxDP {U : Type*} [LinearOrder U] {T : ℕ}
    (strictOnly : Bool) (mode : PresenceMode) {m n' T' : ℕ} (hm2 : 2 ≤ m)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {vL : ℝ≥0} (hvL_ne0 : vL ≠ 0)
    (hvL_ge : 8 * ((2 : ℝ) ^ 2 * (((8 * m) + 3 : ℕ) : ℝ) * ((Nat.clog 2 T + 1 : ℕ) : ℝ)) *
        Real.log (1 / (δ / 4)) / (ε / 3) ^ 2 ≤ (vL : ℝ))
    {oracle : TurnstileStream (Fin n') T' → Measure (Fin T' → ℝ)}
    {δ_or : ℝ} (hOrDP : ProbApproxDP oracle (ValidEventAddRemoveAdj strictOnly) (ε / 3) δ_or)
    (hδ_or : δ_or ≤ δ / 4)
    (hexp_tail : 24 * (T : ℝ) ^ 2 * Real.exp (-ε * (m : ℝ) / 24) ≤ δ / 12)
    (hT2 : 2 ≤ T) :
    ProbApproxDP (coreReducedMech (U := U) (T := T) mode m n' T' (ε / 3) (by positivity) vL oracle)
      (ValidEventAddRemoveAdj strictOnly) ε δ := by
  have : ∀ y, IsProbabilityMeasure (oracle y) := hOrDP.1
  let L : ℕ := Nat.clog 2 T
  let ΔL_sq : ℝ := (2 : ℝ) ^ 2 * (((8 * m) + 3 : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ)
  have hΔL_pos : 0 < ΔL_sq := by positivity
  have hδ4_pos : 0 < δ / 4 := by positivity
  have hδ4_lt1 : δ / 4 < 1 := by linarith
  have hT_ge2_r : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT2
  have hmeas_add : Measurable (fun p : (Fin T → ℝ) × (Fin T → ℝ) => fun t => p.1 t + p.2 t) := by
    rw [measurable_pi_iff]; intro t
    exact ((measurable_pi_apply t).comp measurable_fst).add ((measurable_pi_apply t).comp measurable_snd)
  have hprob_M2 : ∀ (x : TurnstileStream U T) (s : ActVec U T),
      IsProbabilityMeasure (((coreLightTreeMech mode (8 * m) vL x s).prod
        (coreHeavyMech (8 * m) n' T' oracle x s)).map (fun p t => p.1 t + p.2 t)) := by
    intro x s
    have : IsProbabilityMeasure (coreLightTreeMech mode (8 * m) vL x s) :=
      isProbabilityMeasure_map_of_measurable _ (measurable_dyadicTreeToPrefixes T L)
    have : IsProbabilityMeasure (coreHeavyMech (8 * m) n' T' oracle x s) :=
      isProbabilityMeasure_map_of_measurable _ (measurable_coreHeavyExtract s (8 * m) n' T')
    exact isProbabilityMeasure_map_of_measurable _ hmeas_add
  have hprob_M : ∀ x, IsProbabilityMeasure
      (coreReducedMech (U := U) (T := T) mode m n' T' (ε / 3) (by positivity) vL oracle x) := by
    intro x
    refine ⟨?_⟩
    unfold coreReducedMech
    rw [Measure.bind_apply MeasurableSet.univ (Measurable.of_discrete).aemeasurable]
    have h1 : ∀ s : ActVec U T,
        (((coreLightTreeMech mode (8 * m) vL x s).prod
          (coreHeavyMech (8 * m) n' T' oracle x s)).map (fun p t => p.1 t + p.2 t)) Set.univ = 1 :=
      fun s => @measure_univ _ _ _ (hprob_M2 x s)
    simp_rw [h1]
    simp
  refine ⟨hprob_M, hε0.le, hδ0.le, ?_⟩
  have hM1_dp : ApproxDP (fun x : TurnstileStream U T =>
      (lazyATVector x (6 * (m : ℤ)) (ε / 3) (by positivity)).toMeasure)
      EventAddRemoveAdj (ε / 3) (δ / 8) := by
    refine (lazyATVector_approxDP hm2 (by positivity : (0 : ℝ) < ε / 3)).mono le_rfl ?_
    have hexp1 : Real.exp (ε / 3) + 1 ≤ 4 := by
      have : Real.exp (ε / 3) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
      linarith [Real.exp_one_lt_d9]
    have hexp2 : Real.exp ((ε / 3) / 2) ≤ 3 := by
      have : Real.exp ((ε / 3) / 2) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
      linarith [Real.exp_one_lt_d9]
    have hexp3 : Real.exp (-(ε / 3) * ((8 * m : ℕ) : ℝ) / 8) ≤ Real.exp (-ε * (m : ℝ) / 24) := by
      refine Real.exp_le_exp.mpr ?_
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      push_cast; nlinarith
    have hT1 : (T : ℝ) + 1 ≤ 2 * (T : ℝ) ^ 2 := by nlinarith
    have hstep1 : (Real.exp (ε / 3) + 1) * ((T : ℝ) + 1) * Real.exp ((ε / 3) / 2) ≤
        24 * (T : ℝ) ^ 2 := by
      have ha : (Real.exp (ε / 3) + 1) * ((T : ℝ) + 1) ≤ 8 * (T : ℝ) ^ 2 := by
        nlinarith [Real.exp_pos (ε / 3)]
      nlinarith [Real.exp_pos ((ε / 3) / 2)]
    have hprod : (Real.exp (ε / 3) + 1) * (((T : ℝ) + 1) * Real.exp ((ε / 3) / 2) *
        Real.exp (-(ε / 3) * ((8 * m : ℕ) : ℝ) / 8)) ≤
        24 * (T : ℝ) ^ 2 * Real.exp (-ε * (m : ℝ) / 24) := by
      calc
        (Real.exp (ε / 3) + 1) * (((T : ℝ) + 1) * Real.exp ((ε / 3) / 2) *
            Real.exp (-(ε / 3) * ((8 * m : ℕ) : ℝ) / 8))
          = ((Real.exp (ε / 3) + 1) * ((T : ℝ) + 1) * Real.exp ((ε / 3) / 2)) *
              Real.exp (-(ε / 3) * ((8 * m : ℕ) : ℝ) / 8) := by ring
        _ ≤ (24 * (T : ℝ) ^ 2) * Real.exp (-ε * (m : ℝ) / 24) :=
            mul_le_mul hstep1 hexp3 (Real.exp_nonneg _) (by positivity)
    linarith
  have hbad_le : ∀ x : TurnstileStream U T,
      (lazyATVector x (6 * (m : ℤ)) (ε / 3) (by positivity)).toMeasure (goodActSet x m)ᶜ ≤
        ENNReal.ofReal (δ / 12) := by
    intro x
    refine (lazyATVector_bad_prob_le x hm2 (by positivity : (0 : ℝ) < ε / 3)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hexp2 : Real.exp ((ε / 3) / 2) ≤ 3 := by
      have : Real.exp ((ε / 3) / 2) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
      linarith [Real.exp_one_lt_d9]
    have hexp3 : Real.exp (-(ε / 3) * ((8 * m : ℕ) : ℝ) / 64) = Real.exp (-ε * (m : ℝ) / 24) := by
      congr 1; push_cast; ring
    have hstep : ((T : ℝ) ^ 2 + (T : ℝ)) * Real.exp ((ε / 3) / 2) *
        Real.exp (-(ε / 3) * ((8 * m : ℕ) : ℝ) / 64) ≤
        24 * (T : ℝ) ^ 2 * Real.exp (-ε * (m : ℝ) / 24) := by
      rw [hexp3]
      have : ((T : ℝ) ^ 2 + (T : ℝ)) * Real.exp ((ε / 3) / 2) ≤ 24 * (T : ℝ) ^ 2 := by
        nlinarith [Real.exp_pos ((ε / 3) / 2)]
      exact mul_le_mul_of_nonneg_right this (Real.exp_nonneg _)
    linarith
  have hM1_dp_valid : ApproxDP (fun x : TurnstileStream U T =>
      (lazyATVector x (6 * (m : ℤ)) (ε / 3) (by positivity)).toMeasure)
      (ValidEventAddRemoveAdj strictOnly) (ε / 3) (δ / 8) :=
    fun x y hxy => hM1_dp x y hxy.1
  have hgood_M2 : ∀ (x y : TurnstileStream U T), ValidEventAddRemoveAdj strictOnly x y →
      ∀ s ∈ goodActSet x m,
      EpsDeltaClose
        (((coreLightTreeMech mode (8 * m) vL x s).prod
            (coreHeavyMech (8 * m) n' T' oracle x s)).map (fun p t => p.1 t + p.2 t))
        (((coreLightTreeMech mode (8 * m) vL y s).prod
            (coreHeavyMech (8 * m) n' T' oracle y s)).map (fun p t => p.1 t + p.2 t))
        (2 * ε / 3) (δ / 2) := by
    intro x y hxy s hs E hE
    have hL_dp : ApproxDP (fun z => coreLightTreeMech mode (8 * m) vL z s)
        EventAddRemoveAdj (ε / 3) (δ / 4) := by
      refine (gaussianVecMech_probApproxDP (Δ := Real.sqrt ΔL_sq) (Real.sqrt_nonneg _)
        (by linarith) (by linarith) hδ4_pos (by linarith [hδ1])
        (fun a b hab => by
          rw [Real.sq_sqrt hΔL_pos.le]
          exact coreLightTree_l2_sq_le mode s (8 * m) L hab)
        hvL_ne0 (by
          rw [Real.sq_sqrt hΔL_pos.le]
          exact hvL_ge)).2.2.2.postprocess_map
        (measurable_dyadicTreeToPrefixes T L)
    have hH_xy : ∀ A : Set (Fin T → ℝ), MeasurableSet A →
        coreHeavyMech (8 * m) n' T' oracle x s A ≤
          ENNReal.ofReal (Real.exp (ε / 3)) * coreHeavyMech (8 * m) n' T' oracle y s A +
            ENNReal.ofReal (δ / 4) := by
      intro A hA
      unfold coreHeavyMech
      rw [Measure.map_apply (measurable_coreHeavyExtract s (8 * m) n' T') hA,
          Measure.map_apply (measurable_coreHeavyExtract s (8 * m) n' T') hA]
      have hadj := handoffStream_eventAddRemoveAdj (n' := n') (T' := T') hxy.1 hm2 hs
      have hvx : ValidStream strictOnly (handoffStream s (8 * m) n' T' x) := by
        cases strictOnly
        · simp [ValidStream]
        · exact handoffStream_strict hxy.2.1 hm2 hs
      have hvy : ValidStream strictOnly (handoffStream s (8 * m) n' T' y) := by
        cases strictOnly
        · simp [ValidStream]
        · exact handoffStream_strict_of_adj hxy.1 hxy.2.2 hm2 hs
      exact (hOrDP.2.2.2 _ _ ⟨hadj, hvx, hvy⟩ _ (measurable_coreHeavyExtract s (8 * m) n' T' hA)).trans
        (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hδ_or))
    have : ∀ z, IsProbabilityMeasure (coreLightTreeMech mode (8 * m) vL z s) := fun z =>
      isProbabilityMeasure_map_of_measurable _ (measurable_dyadicTreeToPrefixes T L)
    have : ∀ z, IsProbabilityMeasure (coreHeavyMech (8 * m) n' T' oracle z s) := fun z =>
      isProbabilityMeasure_map_of_measurable _ (measurable_coreHeavyExtract s (8 * m) n' T')
    rw [Measure.map_apply hmeas_add hE, Measure.map_apply hmeas_add hE]
    let Adj2 : TurnstileStream U T → TurnstileStream U T → Prop := fun a b => a = x ∧ b = y
    have h1_adj : ApproxDP (fun z => coreLightTreeMech mode (8 * m) vL z s) Adj2 (ε / 3) (δ / 4) := by
      rintro a b ⟨rfl, rfl⟩ S hS; exact hL_dp a b hxy.1 S hS
    have h2_adj : ApproxDP (fun z => coreHeavyMech (8 * m) n' T' oracle z s) Adj2 (ε / 3) (δ / 4) := by
      rintro a b ⟨rfl, rfl⟩ S hS; exact hH_xy S hS
    have hprod_dp := ApproxDP.adaptive_compProd (Adj := Adj2)
      (M₁ := fun z => coreLightTreeMech mode (8 * m) vL z s)
      (κ₂ := fun z => Kernel.const _ (coreHeavyMech (8 * m) n' T' oracle z s))
      hδ4_pos.le hδ4_pos.le h1_adj (fun _ => h2_adj)
    have hstep := hprod_dp x y ⟨rfl, rfl⟩ _ (hmeas_add hE)
    simp only [Measure.compProd_const] at hstep
    have heps : ε / 3 + ε / 3 = 2 * ε / 3 := by ring
    have hdel : δ / 4 + δ / 4 = δ / 2 := by ring
    rwa [heps, hdel] at hstep
  have hcomp := approxDP_bind_good_set (Adj := ValidEventAddRemoveAdj strictOnly)
    (M₁ := fun x : TurnstileStream U T => (lazyATVector x (6 * (m : ℤ)) (ε / 3) (by positivity)).toMeasure)
    (M₂ := fun x s => ((coreLightTreeMech mode (8 * m) vL x s).prod
        (coreHeavyMech (8 * m) n' T' oracle x s)).map (fun p t => p.1 t + p.2 t))
    (fun _ => Measurable.of_discrete)
    (Sgood := fun x => goodActSet x m) (fun _ => MeasurableSet.of_discrete)
    (by positivity : (0 : ℝ) ≤ δ / 8) (by positivity : (0 : ℝ) ≤ δ / 2)
    (by positivity : (0 : ℝ) ≤ δ / 12)
    hM1_dp_valid hbad_le hgood_M2
  refine hcomp.mono (by linarith) ?_
  have hexp23 : Real.exp (2 * ε / 3) ≤ 2 :=
    (Real.exp_le_exp.mpr (by linarith)).trans exp_two_thirds_le_two
  nlinarith [hδ0]

/-- Modular Step 4 accuracy theorem for `coreReducedMech` (`HasAddError`). -/
theorem coreReducedMech_hasAddError {U : Type*} [LinearOrder U] {T : ℕ}
    (strictOnly : Bool) (mode : PresenceMode) {m n' T' : ℕ} (hm2 : 2 ≤ m)
    (hT2 : 2 ≤ T) (h3T : 3 * T ≤ T') (h4mn' : T ≤ 4 * m * n')
    {ε β E_L E_H E_tot : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    {vL : ℝ≥0} (hvL_ne0 : vL ≠ 0)
    (hEL_def : E_L = Real.sqrt (2 * ((Nat.clog 2 T + 1 : ℕ) : ℝ) * (vL : ℝ) * Real.log (2 * (T : ℝ) / (β / 3))))
    (hEtot : E_L + E_H ≤ E_tot)
    {oracle : TurnstileStream (Fin n') T' → Measure (Fin T' → ℝ)}
    [∀ y, IsProbabilityMeasure (oracle y)]
    (hOrErr : HasAddError oracle mode strictOnly E_H (β / 3))
    (hexp_tail : 24 * (T : ℝ) ^ 2 * Real.exp (-ε * (m : ℝ) / 24) ≤ β / 12) :
    HasAddError (coreReducedMech (U := U) (T := T) mode m n' T' (ε / 3) (by positivity) vL oracle)
      mode strictOnly E_tot β := by
  intro x hxValid
  let L : ℕ := Nat.clog 2 T
  have hTL : T ≤ 2 ^ L := Nat.le_pow_clog (by norm_num) T
  have hT_ge2_r : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT2
  let badEvent : Set (Fin T → ℝ) :=
    {f : Fin T → ℝ | ∃ t : Fin T, E_tot < |f t - (distinctCount mode x (t.val + 1) : ℝ)|}
  have hbad_meas : MeasurableSet badEvent := by
    have : badEvent = ⋃ t : Fin T,
        {f : Fin T → ℝ | E_tot < |f t - (distinctCount mode x (t.val + 1) : ℝ)|} := by
      ext f; simp [badEvent]
    rw [this]
    refine MeasurableSet.iUnion fun t =>
      measurableSet_lt measurable_const
        (continuous_abs.measurable.comp ((measurable_pi_apply t).sub measurable_const))
  have hmeas_add : Measurable (fun p : (Fin T → ℝ) × (Fin T → ℝ) => fun t => p.1 t + p.2 t) := by
    rw [measurable_pi_iff]; intro t
    exact ((measurable_pi_apply t).comp measurable_fst).add ((measurable_pi_apply t).comp measurable_snd)
  have hM2_bad : ∀ s ∈ goodActSet x m,
      (((coreLightTreeMech mode (8 * m) vL x s).prod
          (coreHeavyMech (8 * m) n' T' oracle x s)).map (fun p t => p.1 t + p.2 t)) badEvent ≤
        ENNReal.ofReal (β / 3) + ENNReal.ofReal (β / 3) := by
    intro s hs
    have hprops := goodActSet_neighbor_props (eventAddRemoveAdj_refl x) hm2 hs
    have hcard_le : (actHeavySet s).card ≤ n' := by
      have h1 : (actHeavySet s).card * (4 * m) ≤ n' * (4 * m) := by
        have := hprops.2.1; nlinarith
      exact Nat.le_of_mul_le_mul_right h1 (by omega)
    let badL : Set (Fin T → ℝ) :=
      {fL | ∃ t : Fin T, E_L < |fL t - coreLightCount mode x s (8 * m) (t.val + 1)|}
    let badH : Set (Fin T → ℝ) :=
      {fH | ∃ t : Fin T, E_H < |fH t - coreHeavyCount mode x s (t.val + 1)|}
    have hsub : (fun p : (Fin T → ℝ) × (Fin T → ℝ) => fun t => p.1 t + p.2 t) ⁻¹' badEvent ⊆
        (badL ×ˢ Set.univ) ∪ (Set.univ ×ˢ badH) := by
      rintro ⟨fL, fH⟩ ⟨t, ht⟩
      by_contra hnot
      simp only [Set.mem_union, Set.mem_prod, Set.mem_univ, and_true, true_and, not_or,
        badL, badH, Set.mem_ofPred_eq, not_exists, not_lt] at hnot
      have hL_t := hnot.1 t
      have hH_t := hnot.2 t
      have hdecomp := core_count_decomp_on_good mode hm2 hs t
      have htri : |(fL t + fH t) - (distinctCount mode x (t.val + 1) : ℝ)| ≤ E_L + E_H := by
        rw [hdecomp]
        have hre : (fL t + fH t) - (coreLightCount mode x s (8 * m) (t.val + 1) +
            coreHeavyCount mode x s (t.val + 1)) =
            (fL t - coreLightCount mode x s (8 * m) (t.val + 1)) +
            (fH t - coreHeavyCount mode x s (t.val + 1)) := by ring
        rw [hre]
        exact (abs_add_le _ _).trans (add_le_add hL_t hH_t)
      linarith
    have : IsProbabilityMeasure (coreLightTreeMech mode (8 * m) vL x s) :=
      isProbabilityMeasure_map_of_measurable _ (measurable_dyadicTreeToPrefixes T L)
    have : IsProbabilityMeasure (coreHeavyMech (8 * m) n' T' oracle x s) :=
      isProbabilityMeasure_map_of_measurable _ (measurable_coreHeavyExtract s (8 * m) n' T')
    have hL_le : coreLightTreeMech mode (8 * m) vL x s badL ≤ ENNReal.ofReal (β / 3) := by
      have hbadL_meas : MeasurableSet badL := by
        have : badL = ⋃ t : Fin T,
            {fL : Fin T → ℝ | E_L < |fL t - coreLightCount mode x s (8 * m) (t.val + 1)|} := by
          ext f; simp [badL]
        rw [this]
        refine MeasurableSet.iUnion fun t =>
          measurableSet_lt measurable_const
            (continuous_abs.measurable.comp ((measurable_pi_apply t).sub measurable_const))
      unfold coreLightTreeMech
      rw [Measure.map_apply (measurable_dyadicTreeToPrefixes T L) hbadL_meas]
      have hpre_eq : dyadicTreeToPrefixes T L ⁻¹' badL =
          {ω : DyadicNode L → ℝ |
            ∃ t : Fin T, E_L < |dyadicTreeToPrefixes T L ω t -
              ∑ i : Fin T, if i.val < t.val + 1 then coreLightDelta mode s (8 * m) x i else 0|} := by
        ext ω
        simp only [Set.mem_preimage, badL, Set.mem_ofPred_eq]
        refine exists_congr fun t => ?_
        rw [coreLightDelta_prefix_sum mode s (8 * m) x (t.val + 1) (Nat.succ_le_of_lt t.isLt)]
      rw [hpre_eq, hEL_def]
      exact gaussianBinaryTreeRaw_accuracy (show 0 < T by omega) hTL
        (coreLightDelta mode s (8 * m)) hvL_ne0 x (by positivity) (by linarith)
    have hH_le : coreHeavyMech (8 * m) n' T' oracle x s badH ≤ ENNReal.ofReal (β / 3) := by
      have hbadH_meas : MeasurableSet badH := by
        have : badH = ⋃ t : Fin T,
            {fH : Fin T → ℝ | E_H < |fH t - coreHeavyCount mode x s (t.val + 1)|} := by
          ext f; simp [badH]
        rw [this]
        refine MeasurableSet.iUnion fun t =>
          measurableSet_lt measurable_const
            (continuous_abs.measurable.comp ((measurable_pi_apply t).sub measurable_const))
      unfold coreHeavyMech
      rw [Measure.map_apply (measurable_coreHeavyExtract s (8 * m) n' T') hbadH_meas]
      have hsubH : coreHeavyExtract s (8 * m) n' T' ⁻¹' badH ⊆
          {g : Fin T' → ℝ |
            ∃ j : Fin T', E_H < |g j - (distinctCount mode (handoffStream s (8 * m) n' T' x) (j.val + 1) : ℝ)|} := by
        rintro g ⟨t, ht⟩
        have hq_le_len : handoffQueryPos s (8 * m) n' t ≤ (handoffEvents s (8 * m) n' x).length := by
          rw [← handoffPrefixEvents_length s (8 * m) n' x t]
          unfold handoffEvents handoffPrefixEvents
          have hsp : (List.finRange T).take T =
              (List.finRange T).take (t.val + 1) ++ ((List.finRange T).take T).drop (t.val + 1) := by
            have := (List.take_append_drop (t.val + 1) ((List.finRange T).take T)).symm
            rwa [List.take_take, min_eq_left (Nat.succ_le_of_lt t.isLt)] at this
          conv_rhs => rw [hsp, List.flatMap_append, List.length_append]
          exact Nat.le_add_right _ _
        have hq_le_T' : handoffQueryPos s (8 * m) n' t ≤ T' :=
          hq_le_len.trans ((handoffEvents_length_le_three_mul hm2 hs n').trans h3T)
        have hq_pos : 1 ≤ handoffQueryPos s (8 * m) n' t := handoffQueryPos_pos s (8 * m) n' t
        let j : Fin T' := ⟨handoffQueryPos s (8 * m) n' t - 1, by omega⟩
        refine ⟨j, ?_⟩
        have hj1 : j.val + 1 = handoffQueryPos s (8 * m) n' t := by dsimp only [j]; omega
        rw [hj1, handoffStream_count_fidelity mode hm2 hs hcard_le h3T t]
        simpa [coreHeavyExtract, hq_le_T', j] using ht
      have hvalid_y : ValidStream strictOnly (handoffStream s (8 * m) n' T' x) := by
        cases strictOnly
        · simp [ValidStream]
        · simp only [ValidStream, ↓reduceIte] at hxValid ⊢
          exact handoffStream_strict hxValid hm2 hs
      exact (measure_mono hsubH).trans (hOrErr (handoffStream s (8 * m) n' T' x) hvalid_y)
    rw [Measure.map_apply hmeas_add hbad_meas]
    calc
      ((coreLightTreeMech mode (8 * m) vL x s).prod
          (coreHeavyMech (8 * m) n' T' oracle x s))
          ((fun p : (Fin T → ℝ) × (Fin T → ℝ) => fun t => p.1 t + p.2 t) ⁻¹' badEvent)
        ≤ ((coreLightTreeMech mode (8 * m) vL x s).prod
            (coreHeavyMech (8 * m) n' T' oracle x s))
            ((badL ×ˢ Set.univ) ∪ (Set.univ ×ˢ badH)) := measure_mono hsub
      _ ≤ ((coreLightTreeMech mode (8 * m) vL x s).prod
            (coreHeavyMech (8 * m) n' T' oracle x s)) (badL ×ˢ Set.univ) +
          ((coreLightTreeMech mode (8 * m) vL x s).prod
            (coreHeavyMech (8 * m) n' T' oracle x s)) (Set.univ ×ˢ badH) :=
          measure_union_le _ _
      _ = coreLightTreeMech mode (8 * m) vL x s badL +
          coreHeavyMech (8 * m) n' T' oracle x s badH := by
          rw [Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, mul_one, one_mul]
      _ ≤ ENNReal.ofReal (β / 3) + ENNReal.ofReal (β / 3) := add_le_add hL_le hH_le
  have hbad_β : (lazyATVector x (6 * (m : ℤ)) (ε / 3) (by positivity)).toMeasure (goodActSet x m)ᶜ ≤
      ENNReal.ofReal (β / 12) := by
    refine (lazyATVector_bad_prob_le x hm2 (by positivity : (0 : ℝ) < ε / 3)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hexp2 : Real.exp ((ε / 3) / 2) ≤ 3 := by
      have : Real.exp ((ε / 3) / 2) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
      linarith [Real.exp_one_lt_d9]
    have hexp3 : Real.exp (-(ε / 3) * ((8 * m : ℕ) : ℝ) / 64) = Real.exp (-ε * (m : ℝ) / 24) := by
      congr 1; push_cast; ring
    have hstep : ((T : ℝ) ^ 2 + (T : ℝ)) * Real.exp ((ε / 3) / 2) *
        Real.exp (-(ε / 3) * ((8 * m : ℕ) : ℝ) / 64) ≤
        24 * (T : ℝ) ^ 2 * Real.exp (-ε * (m : ℝ) / 24) := by
      rw [hexp3]
      have : ((T : ℝ) ^ 2 + (T : ℝ)) * Real.exp ((ε / 3) / 2) ≤ 24 * (T : ℝ) ^ 2 := by
        nlinarith [Real.exp_pos ((ε / 3) / 2)]
      exact mul_le_mul_of_nonneg_right this (Real.exp_nonneg _)
    linarith
  change coreReducedMech (U := U) (T := T) mode m n' T' (ε / 3) (by positivity) vL oracle x badEvent ≤
    ENNReal.ofReal β
  unfold coreReducedMech
  rw [Measure.bind_apply hbad_meas (Measurable.of_discrete).aemeasurable]
  have hpt : ∀ s : ActVec U T,
      (((coreLightTreeMech mode (8 * m) vL x s).prod
          (coreHeavyMech (8 * m) n' T' oracle x s)).map (fun p t => p.1 t + p.2 t)) badEvent ≤
        (goodActSet x m)ᶜ.indicator (1 : ActVec U T → ℝ≥0∞) s +
          (ENNReal.ofReal (β / 3) + ENNReal.ofReal (β / 3)) := by
    intro s
    by_cases hs : s ∈ goodActSet x m
    · rw [Set.indicator_of_notMem (show s ∉ (goodActSet x m)ᶜ from fun h => h hs), zero_add]
      exact hM2_bad s hs
    · have : IsProbabilityMeasure (coreLightTreeMech mode (8 * m) vL x s) :=
        isProbabilityMeasure_map_of_measurable _ (measurable_dyadicTreeToPrefixes T L)
      have : IsProbabilityMeasure (coreHeavyMech (8 * m) n' T' oracle x s) :=
        isProbabilityMeasure_map_of_measurable _ (measurable_coreHeavyExtract s (8 * m) n' T')
      have : IsProbabilityMeasure (((coreLightTreeMech mode (8 * m) vL x s).prod
          (coreHeavyMech (8 * m) n' T' oracle x s)).map (fun p t => p.1 t + p.2 t)) :=
        isProbabilityMeasure_map_of_measurable _ hmeas_add
      rw [Set.indicator_of_mem (show s ∈ (goodActSet x m)ᶜ from hs), Pi.one_apply]
      exact prob_le_one.trans le_self_add
  calc
    ∫⁻ s, (((coreLightTreeMech mode (8 * m) vL x s).prod
        (coreHeavyMech (8 * m) n' T' oracle x s)).map (fun p t => p.1 t + p.2 t)) badEvent
        ∂(lazyATVector x (6 * (m : ℤ)) (ε / 3) (by positivity)).toMeasure
      ≤ ∫⁻ s, ((goodActSet x m)ᶜ.indicator (1 : ActVec U T → ℝ≥0∞) s +
          (ENNReal.ofReal (β / 3) + ENNReal.ofReal (β / 3)))
          ∂(lazyATVector x (6 * (m : ℤ)) (ε / 3) (by positivity)).toMeasure :=
        lintegral_mono hpt
    _ = (lazyATVector x (6 * (m : ℤ)) (ε / 3) (by positivity)).toMeasure (goodActSet x m)ᶜ +
          (ENNReal.ofReal (β / 3) + ENNReal.ofReal (β / 3)) := by
        rw [lintegral_add_right _ measurable_const,
            lintegral_indicator_one MeasurableSet.of_discrete,
            lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal (β / 12) + (ENNReal.ofReal (β / 3) + ENNReal.ofReal (β / 3)) :=
        add_le_add hbad_β le_rfl
    _ = ENNReal.ofReal (β / 12 + (β / 3 + β / 3)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal β := ENNReal.ofReal_le_ofReal (by linarith)

/-- Modular parameter & stretched-exponential tail helper for Theorem 2. -/
private lemma theorem2_exp_tail {ε β d : ℝ} {T m : ℕ}
    (hε0 : 0 < ε) (hβ0 : 0 < β) (hβ1 : β < 1) (hd0 : 0 < d) (hT2 : 2 ≤ T)
    (hm_ge : (1 : ℝ) / 32 * (T : ℝ) ^ ((1 : ℝ) / 2) ≤ (m : ℝ))
    (hT_ge : ((768 / ε) * (max 0 (Real.log (288 / β)) + 4 * (d + 2))) ^ (4 : ℕ) ≤ (T : ℝ)) :
    24 * (T : ℝ) ^ 2 * Real.exp (-ε * (m : ℝ) / 24) ≤ min ((T : ℝ) ^ (-d)) β / 12 := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
  have hT_ge1_r : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (show 1 ≤ T by omega)
  have hT_ge2_r : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT2
  let δ : ℝ := (T : ℝ) ^ (-d)
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hT_pos (-d)
  have hδ_lt1 : δ < 1 := by
    dsimp only [δ]
    rw [Real.rpow_neg hT_pos.le]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by linarith) hd0)
  let M_log : ℝ := max 0 (Real.log (288 / β)) + 4 * (d + 2)
  have hMlog_pos : 0 < M_log := by
    have : (0 : ℝ) ≤ max 0 (Real.log (288 / β)) := le_max_left _ _
    linarith
  have hT14_ge : (768 / ε) * M_log ≤ (T : ℝ) ^ ((1 : ℝ) / 4) := by
    have hnn : 0 ≤ (768 / ε) * M_log := by positivity
    calc
      (768 / ε) * M_log = (((768 / ε) * M_log) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]; norm_num
      _ ≤ (T : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) hT_ge (by norm_num)
  have hlogT : Real.log (T : ℝ) ≤ 4 * (T : ℝ) ^ ((1 : ℝ) / 4) := by
    have := log_le_rpow_div hT_pos (by norm_num : (0 : ℝ) < 1 / 4)
    linarith
  have hT14_ge1 : (1 : ℝ) ≤ (T : ℝ) ^ ((1 : ℝ) / 4) := Real.one_le_rpow hT_ge1_r (by norm_num)
  have hT14_sq : (T : ℝ) ^ ((1 : ℝ) / 4) * (T : ℝ) ^ ((1 : ℝ) / 4) = (T : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_add hT_pos]; norm_num
  have hbound_log : Real.log (288 / β) + (d + 2) * Real.log (T : ℝ) ≤ ε * (m : ℝ) / 24 := by
    have h1 : Real.log (288 / β) + (d + 2) * Real.log (T : ℝ) ≤ M_log * (T : ℝ) ^ ((1 : ℝ) / 4) := by
      have hmax : Real.log (288 / β) ≤ max 0 (Real.log (288 / β)) := le_max_right _ _
      have hmax_nn : (0 : ℝ) ≤ max 0 (Real.log (288 / β)) := le_max_left _ _
      dsimp only [M_log]
      nlinarith
    have hmul : M_log ≤ (ε / 768) * (T : ℝ) ^ ((1 : ℝ) / 4) := by
      have h1' : (768 * M_log) / ε ≤ (T : ℝ) ^ ((1 : ℝ) / 4) := by
        simpa [div_mul_eq_mul_div] using hT14_ge
      have h2' : 768 * M_log ≤ (T : ℝ) ^ ((1 : ℝ) / 4) * ε := (div_le_iff₀ hε0).mp h1'
      linarith
    have h2 : M_log * (T : ℝ) ^ ((1 : ℝ) / 4) ≤ (ε / 768) * (T : ℝ) ^ ((1 : ℝ) / 2) := by
      calc
        M_log * (T : ℝ) ^ ((1 : ℝ) / 4)
          ≤ ((ε / 768) * (T : ℝ) ^ ((1 : ℝ) / 4)) * (T : ℝ) ^ ((1 : ℝ) / 4) :=
            mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hT_pos.le _)
        _ = (ε / 768) * ((T : ℝ) ^ ((1 : ℝ) / 4) * (T : ℝ) ^ ((1 : ℝ) / 4)) := by ring
        _ = (ε / 768) * (T : ℝ) ^ ((1 : ℝ) / 2) := by rw [hT14_sq]
    have h3 : (ε / 768) * (T : ℝ) ^ ((1 : ℝ) / 2) ≤ ε * (m : ℝ) / 24 := by
      calc
        (ε / 768) * (T : ℝ) ^ ((1 : ℝ) / 2)
          = (ε / 24) * ((1 : ℝ) / 32 * (T : ℝ) ^ ((1 : ℝ) / 2)) := by ring
        _ ≤ (ε / 24) * (m : ℝ) := mul_le_mul_of_nonneg_left hm_ge (by positivity)
        _ = ε * (m : ℝ) / 24 := by ring
    linarith
  have h288_le : 288 * (T : ℝ) ^ (d + 2) / β ≤ Real.exp (ε * (m : ℝ) / 24) := by
    have hpos_lhs : 0 < 288 * (T : ℝ) ^ (d + 2) / β := by positivity
    rw [← Real.exp_log hpos_lhs]
    refine Real.exp_le_exp.mpr ?_
    have hlog_eq : Real.log (288 * (T : ℝ) ^ (d + 2) / β) =
        Real.log (288 / β) + (d + 2) * Real.log (T : ℝ) := by
      have hre : 288 * (T : ℝ) ^ (d + 2) / β = (288 / β) * (T : ℝ) ^ (d + 2) := by ring
      rw [hre, Real.log_mul (by positivity) (by positivity), Real.log_rpow hT_pos]
    rw [hlog_eq]
    exact hbound_log
  have hmin_ge : β * δ ≤ min δ β :=
    le_min (by nlinarith [hδ_pos, hβ1]) (by nlinarith [hβ0, hδ_lt1])
  have hmain : 24 * (T : ℝ) ^ 2 * Real.exp (-ε * (m : ℝ) / 24) ≤ β * δ / 12 := by
    have hneg_exp : -ε * (m : ℝ) / 24 = -(ε * (m : ℝ) / 24) := by ring
    rw [hneg_exp, Real.exp_neg]
    have hexp_pos : 0 < Real.exp (ε * (m : ℝ) / 24) := Real.exp_pos _
    have hpow_split : (T : ℝ) ^ (d + 2) = (T : ℝ) ^ d * (T : ℝ) ^ 2 := by
      rw [Real.rpow_add hT_pos, Real.rpow_two]
    have hδ_inv : δ * (T : ℝ) ^ d = 1 := by
      dsimp only [δ]
      rw [← Real.rpow_add hT_pos, neg_add_cancel, Real.rpow_zero]
    have hmul : 24 * (T : ℝ) ^ 2 ≤ (β * δ / 12) * Real.exp (ε * (m : ℝ) / 24) := by
      have h1 : (β * δ / 12) * (288 * (T : ℝ) ^ (d + 2) / β) = 24 * (T : ℝ) ^ 2 := by
        rw [hpow_split]
        have : (β * δ / 12) * (288 * ((T : ℝ) ^ d * (T : ℝ) ^ 2) / β) =
            24 * (δ * (T : ℝ) ^ d) * (T : ℝ) ^ 2 := by field_simp [hβ0.ne']; ring
        rw [this, hδ_inv, mul_one]
      calc
        24 * (T : ℝ) ^ 2 = (β * δ / 12) * (288 * (T : ℝ) ^ (d + 2) / β) := h1.symm
        _ ≤ (β * δ / 12) * Real.exp (ε * (m : ℝ) / 24) :=
          mul_le_mul_of_nonneg_left h288_le (by positivity)
    calc
      24 * (T : ℝ) ^ 2 * (Real.exp (ε * (m : ℝ) / 24))⁻¹
        = (24 * (T : ℝ) ^ 2) / Real.exp (ε * (m : ℝ) / 24) := (div_eq_mul_inv _ _).symm
      _ ≤ β * δ / 12 := (div_le_iff₀ hexp_pos).mpr (by linarith)
  linarith

/-- Modular light-tree error algebra helper for Theorem 2. -/
private lemma theorem2_light_error_le {ε β d c₀ : ℝ} {T m : ℕ}
    (hε0 : 0 < ε) (hβ0 : 0 < β) (hβ1 : β < 1) (hd0 : 0 < d)
    (hc₀_pos : 0 < c₀) (hc₀_le : c₀ ≤ (1 : ℝ) / 3) (hT2 : 2 ≤ T)
    (hm_le : (m : ℝ) ≤ 3 * (T : ℝ) ^ ((2 : ℝ) / 3 - c₀ / 2)) :
    Real.sqrt (2 * ((Nat.clog 2 T + 1 : ℕ) : ℝ) *
      (8 * ((2 : ℝ) ^ 2 * ((8 * m + 3 : ℕ) : ℝ) * ((Nat.clog 2 T + 1 : ℕ) : ℝ)) *
        Real.log (1 / ((T : ℝ) ^ (-d) / 4)) / (ε / 3) ^ 2) *
      Real.log (2 * (T : ℝ) / (β / 3))) ≤
      (Real.sqrt (576 * 27 * (4 / (c₀ / 60) + 2) ^ 2 * (2 + d / (c₀ / 60)) *
        (max 0 (Real.log (6 / β)) + 1 / (c₀ / 60)) / (ε / 3) ^ 2) + 1) *
        (T : ℝ) ^ ((1 : ℝ) / 3 - c₀ / 5) := by
  let L : ℕ := Nat.clog 2 T
  let α : ℝ := c₀ / 60
  let ξ : ℝ := c₀ / 2
  let c : ℝ := c₀ / 5
  have hα_pos : 0 < α := by positivity
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
  have hT_ge1_r : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (show 1 ≤ T by omega)
  let K_L1 : ℝ := 4 / α + 2
  let K_L2 : ℝ := 2 + d / α
  let K_L3 : ℝ := max 0 (Real.log (6 / β)) + 1 / α
  let C_L : ℝ := Real.sqrt (576 * 27 * K_L1 ^ 2 * K_L2 * K_L3 / (ε / 3) ^ 2) + 1
  have hL_le : ((L + 1 : ℕ) : ℝ) ≤ K_L1 * (T : ℝ) ^ α := by
    have hclog_le : (L : ℝ) ≤ Real.log (T : ℝ) / Real.log 2 + 1 := by
      have hpow : 2 ^ L.pred < T := Nat.pow_pred_clog_lt_self 2 (by omega)
      have hpow_r : (2 : ℝ) ^ L.pred < (T : ℝ) := by exact_mod_cast hpow
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlog_lt : (L.pred : ℝ) * Real.log 2 < Real.log (T : ℝ) := by
        have := Real.log_lt_log (by positivity) hpow_r
        rwa [Real.log_pow] at this
      have hLge1 : 1 ≤ L := Nat.clog_pos (by norm_num) (by omega)
      have hcast : (L.pred : ℝ) = (L : ℝ) - 1 := by
        have : L.pred = L - 1 := rfl
        rw [this, Nat.cast_sub hLge1]; simp
      rw [hcast] at hlog_lt
      have hdiv : (L : ℝ) - 1 < Real.log (T : ℝ) / Real.log 2 := (lt_div_iff₀ hlog2_pos).mpr hlog_lt
      linarith
    have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlogT_le : Real.log (T : ℝ) ≤ (T : ℝ) ^ α / α := log_le_rpow_div hT_pos hα_pos
    have hdiv_le : Real.log (T : ℝ) / Real.log 2 ≤ 2 * (T : ℝ) ^ α / α := by
      have hlogT_nn : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg hT_ge1_r
      calc
        Real.log (T : ℝ) / Real.log 2 ≤ Real.log (T : ℝ) / (1 / 2) :=
          div_le_div_of_nonneg_left hlogT_nn (by norm_num) hlog2_ge
        _ = 2 * Real.log (T : ℝ) := by ring
        _ ≤ 2 * ((T : ℝ) ^ α / α) := by linarith
        _ = 2 * (T : ℝ) ^ α / α := by ring
    have hTα_ge1 : (1 : ℝ) ≤ (T : ℝ) ^ α := Real.one_le_rpow hT_ge1_r hα_pos.le
    have h1 : 2 * (T : ℝ) ^ α / α = 2 * ((T : ℝ) ^ α / α) := by ring
    have h2 : K_L1 * (T : ℝ) ^ α = 4 * ((T : ℝ) ^ α / α) + 2 * (T : ℝ) ^ α := by
      dsimp only [K_L1]; ring
    have hpos_div : 0 < (T : ℝ) ^ α / α := div_pos (Real.rpow_pos_of_pos hT_pos α) hα_pos
    push_cast
    linarith
  have hlogδ_le : Real.log (1 / ((T : ℝ) ^ (-d) / 4)) ≤ K_L2 * (T : ℝ) ^ α := by
    have hrew : 1 / ((T : ℝ) ^ (-d) / 4) = 4 * (T : ℝ) ^ d := by
      rw [Real.rpow_neg hT_pos.le]
      field_simp [(Real.rpow_pos_of_pos hT_pos d).ne']
    rw [hrew, Real.log_mul (by norm_num) (by positivity), Real.log_rpow hT_pos]
    have hlog4 : Real.log 4 ≤ 2 := by
      have h4 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
      rw [h4, Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9]
    have hlogT_le : Real.log (T : ℝ) ≤ (T : ℝ) ^ α / α := log_le_rpow_div hT_pos hα_pos
    have hTα_ge1 : (1 : ℝ) ≤ (T : ℝ) ^ α := Real.one_le_rpow hT_ge1_r hα_pos.le
    dsimp only [K_L2]
    have hmul : d * ((T : ℝ) ^ α / α) = (d / α) * (T : ℝ) ^ α := by ring
    nlinarith
  have hlogβ_le : Real.log (2 * (T : ℝ) / (β / 3)) ≤ K_L3 * (T : ℝ) ^ α := by
    have hrew : 2 * (T : ℝ) / (β / 3) = (6 / β) * (T : ℝ) := by ring
    rw [hrew, Real.log_mul (by positivity) hT_pos.ne']
    have hlogT_le : Real.log (T : ℝ) ≤ (T : ℝ) ^ α / α := log_le_rpow_div hT_pos hα_pos
    have hTα_ge1 : (1 : ℝ) ≤ (T : ℝ) ^ α := Real.one_le_rpow hT_ge1_r hα_pos.le
    have hmax : Real.log (6 / β) ≤ max 0 (Real.log (6 / β)) := le_max_right _ _
    have hmax_nn : 0 ≤ max 0 (Real.log (6 / β)) := le_max_left _ _
    dsimp only [K_L3]
    have hmul : (T : ℝ) ^ α / α = (1 / α) * (T : ℝ) ^ α := by ring
    nlinarith
  have hw3_le : ((8 * m + 3 : ℕ) : ℝ) ≤ 27 * (T : ℝ) ^ ((2 : ℝ) / 3 - ξ) := by
    have hpow_ge1 : (1 : ℝ) ≤ (T : ℝ) ^ ((2 : ℝ) / 3 - ξ) :=
      Real.one_le_rpow hT_ge1_r (by dsimp only [ξ]; linarith)
    push_cast
    linarith [hm_le]
  have hrad_le : 2 * ((L + 1 : ℕ) : ℝ) *
      (8 * ((2 : ℝ) ^ 2 * ((8 * m + 3 : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ)) *
        Real.log (1 / ((T : ℝ) ^ (-d) / 4)) / (ε / 3) ^ 2) *
      Real.log (2 * (T : ℝ) / (β / 3)) ≤
      (576 * 27 * K_L1 ^ 2 * K_L2 * K_L3 / (ε / 3) ^ 2) * ((T : ℝ) ^ ((1 : ℝ) / 3 - c)) ^ 2 := by
    have hKL1_nn : 0 ≤ K_L1 := by positivity
    have hKL2_nn : 0 ≤ K_L2 := by positivity
    have hKL3_nn : 0 ≤ K_L3 := by
      have : 0 ≤ max 0 (Real.log (6 / β)) := le_max_left _ _
      positivity
    have hlogβ_nn : 0 ≤ Real.log (2 * (T : ℝ) / (β / 3)) := by
      apply Real.log_nonneg; rw [one_le_div (by positivity)]; linarith
    have hlogδ_nn : 0 ≤ Real.log (1 / ((T : ℝ) ^ (-d) / 4)) := by
      apply Real.log_nonneg
      rw [one_le_div (by positivity)]
      have h1 : (T : ℝ) ^ (-d) ≤ 1 := by
        rw [Real.rpow_neg hT_pos.le]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow hT_ge1_r hd0.le)
      linarith
    have hexp_mul :
        (T : ℝ) ^ ((2 : ℝ) / 3 - ξ) * ((T : ℝ) ^ α) ^ 2 * (T : ℝ) ^ α * (T : ℝ) ^ α ≤
          ((T : ℝ) ^ ((1 : ℝ) / 3 - c)) ^ 2 := by
      have hlhs :
          (T : ℝ) ^ ((2 : ℝ) / 3 - ξ) * ((T : ℝ) ^ α) ^ 2 * (T : ℝ) ^ α * (T : ℝ) ^ α =
            (T : ℝ) ^ (((2 : ℝ) / 3 - ξ) + 4 * α) := by
        rw [sq, ← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos,
            ← Real.rpow_add hT_pos]
        congr 1; ring
      have hrhs : ((T : ℝ) ^ ((1 : ℝ) / 3 - c)) ^ 2 = (T : ℝ) ^ (2 * ((1 : ℝ) / 3 - c)) := by
        rw [sq, ← Real.rpow_add hT_pos]; congr 1; ring
      rw [hlhs, hrhs]
      refine Real.rpow_le_rpow_of_exponent_le hT_ge1_r ?_
      dsimp only [ξ, c, α]; linarith
    have hLsq : ((L + 1 : ℕ) : ℝ) ^ 2 ≤ K_L1 ^ 2 * ((T : ℝ) ^ α) ^ 2 := by
      have h1 := mul_le_mul hL_le hL_le (by positivity) (by positivity)
      nlinarith
    have p1 : ((8 * m + 3 : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ) ^ 2 ≤
        (27 * K_L1 ^ 2) * ((T : ℝ) ^ ((2 : ℝ) / 3 - ξ) * ((T : ℝ) ^ α) ^ 2) := by
      have := mul_le_mul hw3_le hLsq (by positivity) (by positivity)
      linarith
    have p2 : Real.log (1 / ((T : ℝ) ^ (-d) / 4)) * Real.log (2 * (T : ℝ) / (β / 3)) ≤
        (K_L2 * K_L3) * ((T : ℝ) ^ α * (T : ℝ) ^ α) := by
      have := mul_le_mul hlogδ_le hlogβ_le hlogβ_nn (by positivity)
      linarith
    have p3 : ((8 * m + 3 : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ) ^ 2 *
        Real.log (1 / ((T : ℝ) ^ (-d) / 4)) * Real.log (2 * (T : ℝ) / (β / 3)) ≤
        (27 * K_L1 ^ 2 * K_L2 * K_L3) * ((T : ℝ) ^ ((1 : ℝ) / 3 - c)) ^ 2 := by
      have hmul := mul_le_mul p1 p2 (mul_nonneg hlogδ_nn hlogβ_nn) (by positivity)
      have h1 : (27 * K_L1 ^ 2) * ((T : ℝ) ^ ((2 : ℝ) / 3 - ξ) * ((T : ℝ) ^ α) ^ 2) *
          ((K_L2 * K_L3) * ((T : ℝ) ^ α * (T : ℝ) ^ α)) =
          (27 * K_L1 ^ 2 * K_L2 * K_L3) *
            ((T : ℝ) ^ ((2 : ℝ) / 3 - ξ) * ((T : ℝ) ^ α) ^ 2 * (T : ℝ) ^ α * (T : ℝ) ^ α) := by ring
      have h2 := mul_le_mul_of_nonneg_left hexp_mul (show 0 ≤ 27 * K_L1 ^ 2 * K_L2 * K_L3 by positivity)
      linarith
    have hlhs_eq : 2 * ((L + 1 : ℕ) : ℝ) *
        (8 * ((2 : ℝ) ^ 2 * ((8 * m + 3 : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ)) *
          Real.log (1 / ((T : ℝ) ^ (-d) / 4)) / (ε / 3) ^ 2) *
        Real.log (2 * (T : ℝ) / (β / 3)) =
        (64 / (ε / 3) ^ 2) * (((8 * m + 3 : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ) ^ 2 *
          Real.log (1 / ((T : ℝ) ^ (-d) / 4)) * Real.log (2 * (T : ℝ) / (β / 3))) := by ring
    rw [hlhs_eq]
    calc
      (64 / (ε / 3) ^ 2) * (((8 * m + 3 : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ) ^ 2 *
          Real.log (1 / ((T : ℝ) ^ (-d) / 4)) * Real.log (2 * (T : ℝ) / (β / 3)))
        ≤ (576 / (ε / 3) ^ 2) * ((27 * K_L1 ^ 2 * K_L2 * K_L3) * ((T : ℝ) ^ ((1 : ℝ) / 3 - c)) ^ 2) :=
          mul_le_mul (div_le_div_of_nonneg_right (by norm_num) (by positivity)) p3
            (by positivity) (by positivity)
      _ = (576 * 27 * K_L1 ^ 2 * K_L2 * K_L3 / (ε / 3) ^ 2) * ((T : ℝ) ^ ((1 : ℝ) / 3 - c)) ^ 2 := by
          ring
  have hKL3_nn : 0 ≤ K_L3 := by
    have : 0 ≤ max 0 (Real.log (6 / β)) := le_max_left _ _
    positivity
  calc
    Real.sqrt (2 * ((L + 1 : ℕ) : ℝ) *
        (8 * ((2 : ℝ) ^ 2 * ((8 * m + 3 : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ)) *
          Real.log (1 / ((T : ℝ) ^ (-d) / 4)) / (ε / 3) ^ 2) *
        Real.log (2 * (T : ℝ) / (β / 3)))
      ≤ Real.sqrt ((576 * 27 * K_L1 ^ 2 * K_L2 * K_L3 / (ε / 3) ^ 2) *
            ((T : ℝ) ^ ((1 : ℝ) / 3 - c)) ^ 2) := Real.sqrt_le_sqrt hrad_le
    _ = Real.sqrt (576 * 27 * K_L1 ^ 2 * K_L2 * K_L3 / (ε / 3) ^ 2) *
          (T : ℝ) ^ ((1 : ℝ) / 3 - c) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    _ ≤ C_L * (T : ℝ) ^ ((1 : ℝ) / 3 - c) := by
        dsimp only [C_L]
        nlinarith [Real.rpow_nonneg hT_pos.le ((1 : ℝ) / 3 - c)]

/-- **Theorem 2 (`thm:core` — Core Small-Universe Equivalence `P(⌈T^(1/3)⌉, T)`)**:
Fix the turnstile model (`strictOnly : Bool`) and presence semantics (`mode : PresenceMode`).
Breaking `T^(1/3)` polynomially under online event-level `(ε, T^(-d))`-DP on valid streams
(`ValidEventAddRemoveAdj strictOnly`) over arbitrary linearly ordered universes (with constant `C`
uniform across universes) is equivalent to breaking `T^(1/3)` polynomially on the single fixed
small-universe core `P(⌈T^(1/3)⌉, T)`. -/
theorem theorem2_core_equivalence (strictOnly : Bool) (mode : PresenceMode) :
    (∃ c : ℝ, AdmitsPolySavings strictOnly mode c) ↔
    (∃ c' : ℝ, CoreAdmitsPolySavings strictOnly mode c') := by
  constructor
  · -- Direction (i) ⇒ (ii): instantiate `AdmitsPolySavings` on `U = ℕ` and embed `Fin n ↪ ℕ` via `Fin.val`.
    rintro ⟨c, hc0, hadmit⟩
    refine ⟨c, hc0, fun ε β d hε0 hε1 hβ0 hβ1 hd0 => ?_⟩
    obtain ⟨C, hC0, hM⟩ := hadmit ε β d hε0 hε1 hβ0 hβ1 hd0
    refine ⟨C, hC0, fun T hT => ?_⟩
    obtain ⟨M, hMonline, hMdp, hMerr⟩ := hM ℕ T hT
    let n : ℕ := Nat.ceil ((T : ℝ) ^ ((1 : ℝ) / 3))
    let liftEvent : TurnstileEvent (Fin n) → TurnstileEvent ℕ := fun e =>
      match e with
      | .insert i => .insert i.val
      | .delete i => .delete i.val
      | .noop => .noop
    let liftStream : TurnstileStream (Fin n) T → TurnstileStream ℕ T := fun x t => liftEvent (x t)
    have hmult_lift : ∀ (x : TurnstileStream (Fin n) T) (t : ℕ) (u : ℕ),
        mult (liftStream x) t u =
          if h : u < n then mult x t ⟨u, h⟩ else 0 := by
      intro x t u
      unfold mult
      by_cases hu : u < n
      · simp only [hu, ↓reduceDIte]
        refine Finset.sum_congr rfl fun s _ => ?_
        unfold liftStream liftEvent deltaEvent
        cases x s with
        | noop => rfl
        | insert i =>
          by_cases hi : i.val = u
          · have hi' : i = ⟨u, hu⟩ := Fin.ext hi
            simp [hi']
          · have hi' : i ≠ ⟨u, hu⟩ := fun h => hi (congrArg Fin.val h)
            simp [hi, hi']
        | delete i =>
          by_cases hi : i.val = u
          · have hi' : i = ⟨u, hu⟩ := Fin.ext hi
            simp [hi']
          · have hi' : i ≠ ⟨u, hu⟩ := fun h => hi (congrArg Fin.val h)
            simp [hi, hi']
      · simp only [hu, ↓reduceDIte]
        refine Finset.sum_eq_zero fun s _ => ?_
        unfold liftStream liftEvent deltaEvent
        cases x s with
        | noop => simp
        | insert i =>
          have hne : i.val ≠ u := fun h => hu (h ▸ i.isLt)
          simp [hne]
        | delete i =>
          have hne : i.val ≠ u := fun h => hu (h ▸ i.isLt)
          simp [hne]
    have hstrict_lift : ∀ x : TurnstileStream (Fin n) T,
        ValidStream strictOnly x → ValidStream strictOnly (liftStream x) := by
      intro x hx
      cases strictOnly
      · simp [ValidStream]
      · simp only [ValidStream, ↓reduceIte] at hx ⊢
        intro t u
        rw [hmult_lift x t u]
        split_ifs with hu
        · exact hx t ⟨u, hu⟩
        · exact le_rfl
    refine ⟨fun x => M (liftStream x), ?_, ?_, ?_⟩
    · intro k hk x y hxy
      exact hMonline k hk (liftStream x) (liftStream y) (fun s hs => by simp [liftStream, hxy s hs])
    · refine ⟨fun x => hMdp.1 (liftStream x), hMdp.2.1, hMdp.2.2.1, fun x y hxy E hE => ?_⟩
      refine hMdp.2.2.2 (liftStream x) (liftStream y)
        ⟨?_, hstrict_lift x hxy.2.1, hstrict_lift y hxy.2.2⟩ E hE
      rcases hxy.1 with rfl | ⟨tStar, hne, hnoop⟩
      · exact Or.inl rfl
      · refine Or.inr ⟨tStar, fun s hs => by simp [liftStream, hne s hs], ?_⟩
        rcases hnoop with hx0 | hy0
        · left; simp [liftStream, liftEvent, hx0]
        · right; simp [liftStream, liftEvent, hy0]
    · have hdistinct_lift : ∀ (x : TurnstileStream (Fin n) T) (t : ℕ),
          distinctCount mode (liftStream x) t = distinctCount mode x t := by
        intro x t
        let S : Finset ℕ := (Finset.univ : Finset (Fin n)).image Fin.val
        have hsub : activeItems (liftStream x) ⊆ S := by
          intro u hu
          rw [mem_activeItems_iff] at hu
          rcases hu with ⟨s, hs⟩
          simp only [liftStream, liftEvent] at hs
          cases hx : x s with
          | noop => simp [hx, TurnstileEvent.item?] at hs
          | insert i =>
            simp only [hx, TurnstileEvent.item?, Option.some.injEq] at hs
            subst hs; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
          | delete i =>
            simp only [hx, TurnstileEvent.item?, Option.some.injEq] at hs
            subst hs; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
        rw [distinctCount_eq_sum_superset mode (liftStream x) t hsub,
            distinctCount_eq_sum_superset mode x t (Finset.subset_univ _),
            Finset.sum_image (fun a _ b _ hab => Fin.ext hab)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hmult_lift x t i.val]; simp [i.isLt]
      intro x hx
      have h1 := hMerr (liftStream x) (hstrict_lift x hx)
      simpa [hdistinct_lift] using h1
  · -- Direction (ii) ⇒ (i): the full 4-step reduction with universe-uniform constant `C_tot`.
    rintro ⟨c', hc'0, hcore⟩
    let c₀ : ℝ := min c' ((1 : ℝ) / 3)
    have hc₀_pos : 0 < c₀ := lt_min hc'0 (by norm_num)
    have hc₀_le_c' : c₀ ≤ c' := min_le_left _ _
    have hc₀_le_third : c₀ ≤ (1 : ℝ) / 3 := min_le_right _ _
    let ξ : ℝ := c₀ / 2
    have hξ_pos : 0 < ξ := by positivity
    have hξ_le : ξ ≤ (1 : ℝ) / 6 := by dsimp only [ξ]; linarith
    let c : ℝ := c₀ / 5
    have hc_pos : 0 < c := by positivity
    refine ⟨c, hc_pos, fun ε β d hε0 hε1 hβ0 hβ1 hd0 => ?_⟩
    obtain ⟨C_B, hCB0, hOracle⟩ := hcore (ε / 3) (β / 3) d
      (by linarith) (by linarith) (by linarith) (by linarith) hd0
    let M_log : ℝ := max 0 (Real.log (288 / β)) + 4 * (d + 2)
    let T_thresh : ℕ := max 2 (max (Nat.ceil ((4 : ℝ) ^ ((1 : ℝ) / (3 * ξ * d))))
      (Nat.ceil (((768 / ε) * M_log) ^ (4 : ℕ))))
    have hTthresh_ge2 : 2 ≤ T_thresh := le_max_left _ _
    let α : ℝ := c₀ / 60
    let K_L1 : ℝ := 4 / α + 2
    let K_L2 : ℝ := 2 + d / α
    let K_L3 : ℝ := max 0 (Real.log (6 / β)) + 1 / α
    let C_L : ℝ := Real.sqrt (576 * 27 * K_L1 ^ 2 * K_L2 * K_L3 / (ε / 3) ^ 2) + 1
    let C_H : ℝ := C_B * (2 * (3 : ℝ) ^ (1 + 3 * ξ)) ^ ((1 : ℝ) / 3 - c₀)
    let C_tot : ℝ := max (C_L + C_H) (T_thresh : ℝ)
    have hCtot_pos : 0 < C_tot := by
      have : (0 : ℝ) < (T_thresh : ℝ) := by exact_mod_cast (show 0 < T_thresh by omega)
      exact lt_of_lt_of_le this (le_max_right _ _)
    refine ⟨C_tot, hCtot_pos, fun U _ T hT => ?_⟩
    by_cases hsmall : T < T_thresh
    · -- Small T < T_thresh: trivial zero mechanism
      let M0 : TurnstileStream U T → Measure (Fin T → ℝ) := fun _ => Measure.dirac (fun _ => 0)
      refine ⟨M0, fun _ _ _ _ _ => rfl, ?_, ?_⟩
      · refine ⟨fun _ => Measure.dirac.isProbabilityMeasure, hε0.le,
          Real.rpow_nonneg (Nat.cast_nonneg T) (-d), fun x y _ E _ => ?_⟩
        have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp ε) := by
          rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hε0.le)
        calc
          M0 x E = 1 * M0 y E := (one_mul _).symm
          _ ≤ ENNReal.ofReal (Real.exp ε) * M0 y E := by gcongr
          _ ≤ ENNReal.ofReal (Real.exp ε) * M0 y E + ENNReal.ofReal ((T : ℝ) ^ (-d)) := le_self_add
      · intro x _
        have hempty : {f : Fin T → ℝ |
            ∃ t : Fin T, C_tot * (T : ℝ) ^ ((1 : ℝ) / 3 - c) <
              |f t - (distinctCount mode x (t.val + 1) : ℝ)|} ⊆
            {f : Fin T → ℝ | f ≠ (fun _ => 0)} := by
          intro f hf heq
          rw [heq] at hf
          rcases hf with ⟨t, ht⟩
          have hdc : (distinctCount mode x (t.val + 1) : ℝ) ≤ (T : ℝ) := by
            have h1 : distinctCount mode x (t.val + 1) ≤ (activeItems x).card := by
              unfold distinctCount
              exact (Finset.sum_le_sum fun u _ => presenceNat_le_one mode _).trans (by simp)
            exact_mod_cast h1.trans (activeItems_card_le x)
          have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (show 1 ≤ T by omega)
          have hrpow_ge1 : (1 : ℝ) ≤ (T : ℝ) ^ ((1 : ℝ) / 3 - c) :=
            Real.one_le_rpow hT1 (by dsimp only [c]; linarith)
          have hC_ge : (T_thresh : ℝ) ≤ C_tot := le_max_right _ _
          have hT_le : (T : ℝ) ≤ (T_thresh : ℝ) := by exact_mod_cast hsmall.le
          have habs : |(0 : ℝ) - (distinctCount mode x (t.val + 1) : ℝ)| =
              (distinctCount mode x (t.val + 1) : ℝ) := by
            rw [zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
          rw [habs] at ht
          have hbound : (T : ℝ) ≤ C_tot * (T : ℝ) ^ ((1 : ℝ) / 3 - c) := by
            calc
              (T : ℝ) ≤ (T_thresh : ℝ) := hT_le
              _ ≤ C_tot := hC_ge
              _ = C_tot * 1 := (mul_one _).symm
              _ ≤ C_tot * (T : ℝ) ^ ((1 : ℝ) / 3 - c) :=
                  mul_le_mul_of_nonneg_left hrpow_ge1 hCtot_pos.le
          linarith
        calc
          M0 x _ ≤ M0 x {f : Fin T → ℝ | f ≠ (fun _ => 0)} := measure_mono hempty
          _ = 0 := by simp [M0]
          _ ≤ ENNReal.ofReal β := zero_le
    · -- Large T ≥ T_thresh: assemble the 4-step reduction!
      have hT_ge : T_thresh ≤ T := Nat.le_of_not_lt hsmall
      have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
      have hT_ge2_r : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
      have hT_ge1_r : (1 : ℝ) ≤ (T : ℝ) := by linarith
      let δ : ℝ := (T : ℝ) ^ (-d)
      have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hT_pos (-d)
      have hδ_lt1 : δ < 1 := by
        dsimp only [δ]; rw [Real.rpow_neg hT_pos.le]
        exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by linarith) hd0)
      let T' : ℕ := Nat.ceil ((3 * (T : ℝ)) ^ (1 + 3 * ξ))
      let n' : ℕ := Nat.ceil ((T' : ℝ) ^ ((1 : ℝ) / 3))
      have h3T_pos : (0 : ℝ) < 3 * (T : ℝ) := by positivity
      have h3T_ge1 : (1 : ℝ) ≤ 3 * (T : ℝ) := by linarith
      have hT'_ge_rpow : (3 * (T : ℝ)) ^ (1 + 3 * ξ) ≤ (T' : ℝ) := Nat.le_ceil _
      have h3T_le_T' : 3 * T ≤ T' := by
        have h1 : (3 * (T : ℝ)) ≤ (3 * (T : ℝ)) ^ (1 + 3 * ξ) := by
          calc
            3 * (T : ℝ) = (3 * (T : ℝ)) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ (3 * (T : ℝ)) ^ (1 + 3 * ξ) := Real.rpow_le_rpow_of_exponent_le h3T_ge1 (by linarith)
        have h2 : ((3 * T : ℕ) : ℝ) ≤ (T' : ℝ) := by push_cast; linarith
        exact_mod_cast h2
      have hT'_ge2 : 2 ≤ T' := by omega
      have hT'_pos : (0 : ℝ) < (T' : ℝ) := by exact_mod_cast (show 0 < T' by omega)
      have hT'_le_2rpow : (T' : ℝ) ≤ 2 * (3 * (T : ℝ)) ^ (1 + 3 * ξ) := by
        have h1 : (T' : ℝ) < (3 * (T : ℝ)) ^ (1 + 3 * ξ) + 1 := Nat.ceil_lt_add_one (by positivity)
        have hge1 : (1 : ℝ) ≤ (3 * (T : ℝ)) ^ (1 + 3 * ξ) := Real.one_le_rpow h3T_ge1 (by positivity)
        linarith
      have hn'_ge_rpow : (3 * (T : ℝ)) ^ ((1 : ℝ) / 3 + ξ) ≤ (n' : ℝ) := by
        have hpow : ((3 * (T : ℝ)) ^ (1 + 3 * ξ)) ^ ((1 : ℝ) / 3) =
            (3 * (T : ℝ)) ^ ((1 : ℝ) / 3 + ξ) := by
          rw [← Real.rpow_mul h3T_pos.le]; congr 1; ring
        calc
          (3 * (T : ℝ)) ^ ((1 : ℝ) / 3 + ξ)
            = ((3 * (T : ℝ)) ^ (1 + 3 * ξ)) ^ ((1 : ℝ) / 3) := hpow.symm
          _ ≤ (T' : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow (by positivity) hT'_ge_rpow (by norm_num)
          _ ≤ (n' : ℝ) := Nat.le_ceil _
      have hn'_ge_Trpow : (T : ℝ) ^ ((1 : ℝ) / 3 + ξ) ≤ (n' : ℝ) :=
        (Real.rpow_le_rpow hT_pos.le (by linarith) (by positivity)).trans hn'_ge_rpow
      have hn'_pos : (0 : ℝ) < (n' : ℝ) := lt_of_lt_of_le (by positivity) hn'_ge_Trpow
      have hn'_le_8rpow : (n' : ℝ) ≤ 8 * (T : ℝ) ^ ((1 : ℝ) / 3 + ξ) := by
        have h1 : (n' : ℝ) < (T' : ℝ) ^ ((1 : ℝ) / 3) + 1 := Nat.ceil_lt_add_one (by positivity)
        have hT'1 : (1 : ℝ) ≤ (T' : ℝ) ^ ((1 : ℝ) / 3) :=
          Real.one_le_rpow (by exact_mod_cast (show 1 ≤ T' by omega)) (by norm_num)
        have h2 : (T' : ℝ) ^ ((1 : ℝ) / 3) ≤
            (2 * (3 * (T : ℝ)) ^ (1 + 3 * ξ)) ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow hT'_pos.le hT'_le_2rpow (by norm_num)
        have h3 : (2 * (3 * (T : ℝ)) ^ (1 + 3 * ξ)) ^ ((1 : ℝ) / 3) =
            (2 : ℝ) ^ ((1 : ℝ) / 3) * (3 : ℝ) ^ ((1 : ℝ) / 3 + ξ) * (T : ℝ) ^ ((1 : ℝ) / 3 + ξ) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul h3T_pos.le]
          have heq : (1 + 3 * ξ) * ((1 : ℝ) / 3) = (1 : ℝ) / 3 + ξ := by ring
          rw [heq, Real.mul_rpow (by norm_num) hT_pos.le, mul_assoc]
        have h2c : (2 : ℝ) ^ ((1 : ℝ) / 3) ≤ 2 := by
          calc
            (2 : ℝ) ^ ((1 : ℝ) / 3) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
        have h3c : (3 : ℝ) ^ ((1 : ℝ) / 3 + ξ) ≤ 2 := by
          have hsq : ((3 : ℝ) ^ ((1 : ℝ) / 3 + ξ)) ^ (2 : ℕ) ≤ (2 : ℝ) ^ (2 : ℕ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
            have hexp : ((1 : ℝ) / 3 + ξ) * (2 : ℕ) ≤ 1 := by push_cast; linarith
            calc
              (3 : ℝ) ^ (((1 : ℝ) / 3 + ξ) * (2 : ℕ)) ≤ (3 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
              _ = 3 := Real.rpow_one 3
              _ ≤ 2 ^ (2 : ℕ) := by norm_num
          nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) ((1 : ℝ) / 3 + ξ)]
        have hprod : (2 : ℝ) ^ ((1 : ℝ) / 3) * (3 : ℝ) ^ ((1 : ℝ) / 3 + ξ) ≤ 4 := by
          nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) ((1 : ℝ) / 3),
                     Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) ((1 : ℝ) / 3 + ξ)]
        have hTpow_nn : 0 ≤ (T : ℝ) ^ ((1 : ℝ) / 3 + ξ) := by positivity
        nlinarith
      let m : ℕ := max 2 (Nat.ceil ((T : ℝ) / (4 * (n' : ℝ))))
      have hm2 : 2 ≤ m := le_max_left _ _
      have hm_ge_div : (T : ℝ) / (4 * (n' : ℝ)) ≤ (m : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 2 _))
      have h4mn'_ge : T ≤ 4 * m * n' := by
        have h2 : (T : ℝ) ≤ (m : ℝ) * (4 * (n' : ℝ)) := (div_le_iff₀ (by positivity)).mp hm_ge_div
        have h3 : (T : ℝ) ≤ ((4 * m * n' : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast h3
      have hm_ge_sqrt : (1 : ℝ) / 32 * (T : ℝ) ^ ((1 : ℝ) / 2) ≤ (m : ℝ) := by
        have h2 : (T : ℝ) / (32 * (T : ℝ) ^ ((1 : ℝ) / 3 + ξ)) ≤ (T : ℝ) / (4 * (n' : ℝ)) :=
          div_le_div_of_nonneg_left hT_pos.le (by positivity) (by linarith)
        have h3 : (T : ℝ) / (32 * (T : ℝ) ^ ((1 : ℝ) / 3 + ξ)) =
            (1 : ℝ) / 32 * (T : ℝ) ^ ((2 : ℝ) / 3 - ξ) := by
          rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg hT_pos.le]
          calc
            (T : ℝ) * ((32 : ℝ)⁻¹ * (T : ℝ) ^ (-((1 : ℝ) / 3 + ξ)))
              = (1 : ℝ) / 32 * ((T : ℝ) ^ (1 : ℝ) * (T : ℝ) ^ (-((1 : ℝ) / 3 + ξ))) := by
                rw [Real.rpow_one]; ring
            _ = (1 : ℝ) / 32 * (T : ℝ) ^ ((2 : ℝ) / 3 - ξ) := by
                rw [← Real.rpow_add hT_pos]; congr 2; ring
        have h4 : (T : ℝ) ^ ((1 : ℝ) / 2) ≤ (T : ℝ) ^ ((2 : ℝ) / 3 - ξ) :=
          Real.rpow_le_rpow_of_exponent_le hT_ge1_r (by linarith)
        linarith
      have hm_le_3rpow : (m : ℝ) ≤ 3 * (T : ℝ) ^ ((2 : ℝ) / 3 - ξ) := by
        have hceil : (Nat.ceil ((T : ℝ) / (4 * (n' : ℝ))) : ℝ) < (T : ℝ) / (4 * (n' : ℝ)) + 1 :=
          Nat.ceil_lt_add_one (by positivity)
        have hdiv : (T : ℝ) / (4 * (n' : ℝ)) ≤ (1 : ℝ) / 4 * (T : ℝ) ^ ((2 : ℝ) / 3 - ξ) := by
          have h1 : (T : ℝ) / (4 * (n' : ℝ)) ≤ (T : ℝ) / (4 * (T : ℝ) ^ ((1 : ℝ) / 3 + ξ)) :=
            div_le_div_of_nonneg_left hT_pos.le (by positivity) (by linarith)
          have h2 : (T : ℝ) / (4 * (T : ℝ) ^ ((1 : ℝ) / 3 + ξ)) =
              (1 : ℝ) / 4 * (T : ℝ) ^ ((2 : ℝ) / 3 - ξ) := by
            rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg hT_pos.le]
            calc
              (T : ℝ) * ((4 : ℝ)⁻¹ * (T : ℝ) ^ (-((1 : ℝ) / 3 + ξ)))
                = (1 : ℝ) / 4 * ((T : ℝ) ^ (1 : ℝ) * (T : ℝ) ^ (-((1 : ℝ) / 3 + ξ))) := by
                  rw [Real.rpow_one]; ring
              _ = (1 : ℝ) / 4 * (T : ℝ) ^ ((2 : ℝ) / 3 - ξ) := by
                  rw [← Real.rpow_add hT_pos]; congr 2; ring
          linarith
        have hpow_ge1 : (1 : ℝ) ≤ (T : ℝ) ^ ((2 : ℝ) / 3 - ξ) :=
          Real.one_le_rpow hT_ge1_r (by linarith)
        have hcast : (m : ℝ) = max (2 : ℝ) (Nat.ceil ((T : ℝ) / (4 * (n' : ℝ))) : ℝ) := by
          simp only [m, Nat.cast_max, Nat.cast_ofNat]
        rw [hcast]
        exact max_le (by linarith) (by linarith)
      have hT'_delta_le : (T' : ℝ) ^ (-d) ≤ δ / 4 := by
        have hT_ge_4 : (4 : ℝ) ^ ((1 : ℝ) / (3 * ξ * d)) ≤ (T : ℝ) :=
          (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_left _ _).trans ((le_max_right 2 _).trans hT_ge)))
        have hT_3ξd : (4 : ℝ) ≤ (T : ℝ) ^ (3 * ξ * d) := by
          have hpos : 0 < 3 * ξ * d := by positivity
          calc
            (4 : ℝ) = ((4 : ℝ) ^ ((1 : ℝ) / (3 * ξ * d))) ^ (3 * ξ * d) := by
              rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4), one_div_mul_cancel hpos.ne', Real.rpow_one]
            _ ≤ (T : ℝ) ^ (3 * ξ * d) := Real.rpow_le_rpow (by positivity) hT_ge_4 hpos.le
        have hT'_ge_T : (T : ℝ) ^ (1 + 3 * ξ) ≤ (T' : ℝ) :=
          (Real.rpow_le_rpow hT_pos.le (by linarith) (by positivity)).trans hT'_ge_rpow
        calc
          (T' : ℝ) ^ (-d) ≤ ((T : ℝ) ^ (1 + 3 * ξ)) ^ (-d) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hT'_ge_T (by linarith)
          _ = (T : ℝ) ^ (-d) * ((T : ℝ) ^ (3 * ξ * d))⁻¹ := by
            rw [← Real.rpow_mul hT_pos.le, ← Real.rpow_neg hT_pos.le, ← Real.rpow_add hT_pos]
            congr 1; ring
          _ ≤ δ * (4 : ℝ)⁻¹ := by gcongr
          _ = δ / 4 := by ring
      have hexp_tail : 24 * (T : ℝ) ^ 2 * Real.exp (-ε * (m : ℝ) / 24) ≤ min δ β / 12 :=
        theorem2_exp_tail hε0 hβ0 hβ1 hd0 hT hm_ge_sqrt
          ((Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans ((le_max_right 2 _).trans hT_ge))))
      obtain ⟨oracle, hOrOnline, hOrDP, hOrErr⟩ := hOracle T' hT'_ge2
      have : ∀ y, IsProbabilityMeasure (oracle y) := hOrDP.1
      let L : ℕ := Nat.clog 2 T
      let ΔL_sq : ℝ := (2 : ℝ) ^ 2 * (((8 * m) + 3 : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ)
      have hlogδ4_pos : 0 < Real.log (1 / (δ / 4)) := Real.log_pos ((one_lt_div (by positivity)).mpr (by linarith))
      let vL_real : ℝ := 8 * ΔL_sq * Real.log (1 / (δ / 4)) / (ε / 3) ^ 2
      have hvL_pos : 0 < vL_real := by positivity
      let vL : ℝ≥0 := ⟨vL_real, hvL_pos.le⟩
      have hvL_ne0 : vL ≠ 0 := by
        intro h
        have h0 : vL_real = 0 := congrArg NNReal.toReal h
        linarith
      refine ⟨coreReducedMech (U := U) (T := T) mode m n' T' (ε / 3) (by positivity) vL oracle,
        coreReducedMech_isOnline mode m n' T' (ε / 3) (by positivity) vL hOrOnline,
        coreReducedMech_probApproxDP strictOnly mode hm2 hε0 hε1 hδ_pos hδ_lt1 hvL_ne0 le_rfl hOrDP
          hT'_delta_le (hexp_tail.trans (by linarith [min_le_left δ β])) hT,
        coreReducedMech_hasAddError strictOnly mode hm2 hT h3T_le_T' h4mn'_ge hε0 hε1 hβ0 hβ1
          hvL_ne0 rfl ?_ hOrErr (hexp_tail.trans (by linarith [min_le_right δ β]))⟩
      -- Final 10-line accuracy sum bound E_L + E_H ≤ C_tot * T^(1/3 - c)
      have hEL_le : Real.sqrt (2 * ((Nat.clog 2 T + 1 : ℕ) : ℝ) * (vL : ℝ) *
          Real.log (2 * (T : ℝ) / (β / 3))) ≤ C_L * (T : ℝ) ^ ((1 : ℝ) / 3 - c) := by
        dsimp only [vL, vL_real, ΔL_sq, L, δ, C_L, K_L1, K_L2, K_L3, α, c]
        exact theorem2_light_error_le hε0 hβ0 hβ1 hd0 hc₀_pos hc₀_le_third hT hm_le_3rpow
      have hEH_le : C_B * (T' : ℝ) ^ ((1 : ℝ) / 3 - c') ≤ C_H * (T : ℝ) ^ ((1 : ℝ) / 3 - c) := by
        have hT'1 : (1 : ℝ) ≤ (T' : ℝ) := by exact_mod_cast (show 1 ≤ T' by omega)
        have h1 : (T' : ℝ) ^ ((1 : ℝ) / 3 - c') ≤ (T' : ℝ) ^ ((1 : ℝ) / 3 - c₀) :=
          Real.rpow_le_rpow_of_exponent_le hT'1 (by linarith)
        have h2 : (T' : ℝ) ^ ((1 : ℝ) / 3 - c₀) ≤
            (2 * (3 * (T : ℝ)) ^ (1 + 3 * ξ)) ^ ((1 : ℝ) / 3 - c₀) :=
          Real.rpow_le_rpow hT'_pos.le hT'_le_2rpow (by linarith)
        have h3 : (2 * (3 * (T : ℝ)) ^ (1 + 3 * ξ)) ^ ((1 : ℝ) / 3 - c₀) =
            (2 * (3 : ℝ) ^ (1 + 3 * ξ)) ^ ((1 : ℝ) / 3 - c₀) *
              (T : ℝ) ^ ((1 + 3 * ξ) * ((1 : ℝ) / 3 - c₀)) := by
          rw [Real.mul_rpow (by norm_num) hT_pos.le, ← mul_assoc,
              Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hT_pos.le]
        have h4 : (T : ℝ) ^ ((1 + 3 * ξ) * ((1 : ℝ) / 3 - c₀)) ≤ (T : ℝ) ^ ((1 : ℝ) / 3 - c) := by
          refine Real.rpow_le_rpow_of_exponent_le hT_ge1_r ?_
          dsimp only [ξ, c]; nlinarith [sq_nonneg c₀]
        dsimp only [C_H]
        calc
          C_B * (T' : ℝ) ^ ((1 : ℝ) / 3 - c')
            ≤ C_B * (T' : ℝ) ^ ((1 : ℝ) / 3 - c₀) := mul_le_mul_of_nonneg_left h1 hCB0.le
          _ ≤ C_B * ((2 * (3 : ℝ) ^ (1 + 3 * ξ)) ^ ((1 : ℝ) / 3 - c₀) *
                (T : ℝ) ^ ((1 + 3 * ξ) * ((1 : ℝ) / 3 - c₀))) := by
              rw [← h3]; exact mul_le_mul_of_nonneg_left h2 hCB0.le
          _ ≤ C_B * ((2 * (3 : ℝ) ^ (1 + 3 * ξ)) ^ ((1 : ℝ) / 3 - c₀) *
                (T : ℝ) ^ ((1 : ℝ) / 3 - c)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 (by positivity)) hCB0.le
          _ = C_B * (2 * (3 : ℝ) ^ (1 + 3 * ξ)) ^ ((1 : ℝ) / 3 - c₀) *
                (T : ℝ) ^ ((1 : ℝ) / 3 - c) := by ring
      have hC_ge : C_L + C_H ≤ C_tot := le_max_left _ _
      have hpow_nn : 0 ≤ (T : ℝ) ^ ((1 : ℝ) / 3 - c) := by positivity
      calc
        Real.sqrt (2 * ((Nat.clog 2 T + 1 : ℕ) : ℝ) * (vL : ℝ) *
            Real.log (2 * (T : ℝ) / (β / 3))) + C_B * (T' : ℝ) ^ ((1 : ℝ) / 3 - c')
          ≤ C_L * (T : ℝ) ^ ((1 : ℝ) / 3 - c) + C_H * (T : ℝ) ^ ((1 : ℝ) / 3 - c) :=
            add_le_add hEL_le hEH_le
        _ = (C_L + C_H) * (T : ℝ) ^ ((1 : ℝ) / 3 - c) := (add_mul _ _ _).symm
        _ ≤ C_tot * (T : ℝ) ^ ((1 : ℝ) / 3 - c) := mul_le_mul_of_nonneg_right hC_ge hpow_nn

/-- Polynomial savings under valid-stream add/remove adjacency is equivalent to polynomial savings
under valid-stream replacement adjacency (with the exact same exponent `c`). -/
theorem admitsPolySavings_iff_replace (strictOnly : Bool) (mode : PresenceMode) (c : ℝ) :
    AdmitsPolySavings strictOnly mode c ↔ AdmitsPolySavingsReplace strictOnly mode c := by
  constructor
  · rintro ⟨hc, hadmit⟩
    refine ⟨hc, fun ε β d hε0 hε1 hβ0 hβ1 hd0 => ?_⟩
    obtain ⟨C, hC0, hM⟩ := hadmit (ε / 2) β (d + 2) (by linarith) (by linarith) hβ0 hβ1 (by linarith)
    refine ⟨C, hC0, fun U _ T hT => ?_⟩
    obtain ⟨M, hMonline, hMdp, hMerr⟩ := hM U T hT
    refine ⟨M, hMonline, ?_, hMerr⟩
    have hrep := probApproxDP_validEventReplace_of_validEventAddRemove hMdp
    have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
    have hT_ge2 : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    have hδ_le : (1 + Real.exp (ε / 2)) * (T : ℝ) ^ (-(d + 2)) ≤ (T : ℝ) ^ (-d) := by
      have hexp : 1 + Real.exp (ε / 2) ≤ (T : ℝ) ^ (2 : ℝ) := by
        have h1 : Real.exp (ε / 2) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
        have h2 : (4 : ℝ) ≤ (T : ℝ) ^ (2 : ℝ) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          nlinarith
        linarith [Real.exp_one_lt_d9]
      calc
        (1 + Real.exp (ε / 2)) * (T : ℝ) ^ (-(d + 2))
          ≤ (T : ℝ) ^ (2 : ℝ) * (T : ℝ) ^ (-(d + 2)) :=
            mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg hT_pos.le _)
        _ = (T : ℝ) ^ ((2 : ℝ) + -(d + 2)) := (Real.rpow_add hT_pos _ _).symm
        _ = (T : ℝ) ^ (-d) := by congr 1; ring
    refine ⟨hrep.1, hε0.le, Real.rpow_nonneg hT_pos.le (-d), ?_⟩
    have heps : 2 * (ε / 2) = ε := by ring
    have hmono := hrep.2.2.2.mono (show 2 * (ε / 2) ≤ ε by linarith) hδ_le
    exact hmono
  · rintro ⟨hc, hrep⟩
    refine ⟨hc, fun ε β d hε0 hε1 hβ0 hβ1 hd0 => ?_⟩
    obtain ⟨C, hC0, hM⟩ := hrep ε β d hε0 hε1 hβ0 hβ1 hd0
    refine ⟨C, hC0, fun U _ T hT => ?_⟩
    obtain ⟨M, hMonline, hMdp, hMerr⟩ := hM U T hT
    exact ⟨M, hMonline,
      ⟨hMdp.1, hMdp.2.1, hMdp.2.2.1,
        fun x y hxy => hMdp.2.2.2 x y (validEventAddRemoveAdj_implies_validEventReplaceAdj hxy)⟩,
      hMerr⟩

/-- Core polynomial savings under valid-stream add/remove adjacency is equivalent to core polynomial
savings under valid-stream replacement adjacency (with the exact same exponent `c'`). -/
theorem coreAdmitsPolySavings_iff_replace (strictOnly : Bool) (mode : PresenceMode) (c' : ℝ) :
    CoreAdmitsPolySavings strictOnly mode c' ↔ CoreAdmitsPolySavingsReplace strictOnly mode c' := by
  constructor
  · rintro ⟨hc, hcore⟩
    refine ⟨hc, fun ε β d hε0 hε1 hβ0 hβ1 hd0 => ?_⟩
    obtain ⟨C, hC0, hM⟩ := hcore (ε / 2) β (d + 2) (by linarith) (by linarith) hβ0 hβ1 (by linarith)
    refine ⟨C, hC0, fun T hT => ?_⟩
    obtain ⟨M, hMonline, hMdp, hMerr⟩ := hM T hT
    refine ⟨M, hMonline, ?_, hMerr⟩
    have hrep := probApproxDP_validEventReplace_of_validEventAddRemove hMdp
    have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
    have hT_ge2 : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    have hδ_le : (1 + Real.exp (ε / 2)) * (T : ℝ) ^ (-(d + 2)) ≤ (T : ℝ) ^ (-d) := by
      have hexp : 1 + Real.exp (ε / 2) ≤ (T : ℝ) ^ (2 : ℝ) := by
        have h1 : Real.exp (ε / 2) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
        have h2 : (4 : ℝ) ≤ (T : ℝ) ^ (2 : ℝ) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          nlinarith
        linarith [Real.exp_one_lt_d9]
      calc
        (1 + Real.exp (ε / 2)) * (T : ℝ) ^ (-(d + 2))
          ≤ (T : ℝ) ^ (2 : ℝ) * (T : ℝ) ^ (-(d + 2)) :=
            mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg hT_pos.le _)
        _ = (T : ℝ) ^ ((2 : ℝ) + -(d + 2)) := (Real.rpow_add hT_pos _ _).symm
        _ = (T : ℝ) ^ (-d) := by congr 1; ring
    exact ⟨hrep.1, hε0.le, Real.rpow_nonneg hT_pos.le (-d),
      hrep.2.2.2.mono (show 2 * (ε / 2) ≤ ε by linarith) hδ_le⟩
  · rintro ⟨hc, hrep⟩
    refine ⟨hc, fun ε β d hε0 hε1 hβ0 hβ1 hd0 => ?_⟩
    obtain ⟨C, hC0, hM⟩ := hrep ε β d hε0 hε1 hβ0 hβ1 hd0
    refine ⟨C, hC0, fun T hT => ?_⟩
    obtain ⟨M, hMonline, hMdp, hMerr⟩ := hM T hT
    exact ⟨M, hMonline,
      ⟨hMdp.1, hMdp.2.1, hMdp.2.2.1,
        fun x y hxy => hMdp.2.2.2 x y (validEventAddRemoveAdj_implies_validEventReplaceAdj hxy)⟩,
      hMerr⟩

/-- **Theorem 2 (Replacement-Adjacency Core Equivalence)**:
`theorem2_core_equivalence` holds identically under event-level replacement adjacency
(`ValidEventReplaceAdj strictOnly`). -/
theorem theorem2_core_equivalence_replace (strictOnly : Bool) (mode : PresenceMode) :
    (∃ c : ℝ, AdmitsPolySavingsReplace strictOnly mode c) ↔
    (∃ c' : ℝ, CoreAdmitsPolySavingsReplace strictOnly mode c') := by
  calc
    (∃ c : ℝ, AdmitsPolySavingsReplace strictOnly mode c)
      ↔ (∃ c : ℝ, AdmitsPolySavings strictOnly mode c) :=
        exists_congr fun c => (admitsPolySavings_iff_replace strictOnly mode c).symm
    _ ↔ (∃ c' : ℝ, CoreAdmitsPolySavings strictOnly mode c') :=
        theorem2_core_equivalence strictOnly mode
    _ ↔ (∃ c' : ℝ, CoreAdmitsPolySavingsReplace strictOnly mode c') :=
        exists_congr fun c' => coreAdmitsPolySavings_iff_replace strictOnly mode c'

end CoreEquivalence

/-! ### Section 6: Companion Appendix Theorems (Checkpoint Batching, Deconvolution, Parity-Fourier) -/

section CompanionAppendix

/-! #### Section 6.1: Theorem A.1 (`thm:app-batching` — Checkpoint Batching) -/

/-- Distinct-count change over any interval `[a, b]` with `b ≤ T` is at most `b - a`. -/
lemma distinctCount_diff_le_sub {U : Type*} [DecidableEq U] {T : ℕ}
    (mode : PresenceMode) (x : TurnstileStream U T) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ T) :
    |(distinctCount mode x b : ℝ) - (distinctCount mode x a : ℝ)| ≤ ((b - a : ℕ) : ℝ) := by
  induction b with
  | zero =>
    have ha : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha; simp
  | succ n ih =>
    by_cases hle : a ≤ n
    · have hstep : |(distinctCount mode x (n + 1) : ℝ) - (distinctCount mode x n : ℝ)| ≤ 1 := by
        exact_mod_cast distinctCount_step_change mode x ⟨n, by omega⟩
      have hih := ih hle (by omega)
      have hsub : ((n + 1 - a : ℕ) : ℝ) = ((n - a : ℕ) : ℝ) + 1 := by
        have : n + 1 - a = (n - a) + 1 := by omega
        rw [this]; push_cast; ring
      rw [hsub]
      calc
        |(distinctCount mode x (n + 1) : ℝ) - (distinctCount mode x a : ℝ)|
          = |((distinctCount mode x (n + 1) : ℝ) - (distinctCount mode x n : ℝ)) +
              ((distinctCount mode x n : ℝ) - (distinctCount mode x a : ℝ))| := by ring_nf
        _ ≤ |(distinctCount mode x (n + 1) : ℝ) - (distinctCount mode x n : ℝ)| +
              |(distinctCount mode x n : ℝ) - (distinctCount mode x a : ℝ)| := abs_add_le _ _
        _ ≤ 1 + ((n - a : ℕ) : ℝ) := add_le_add hstep hih
        _ = ((n - a : ℕ) : ℝ) + 1 := by ring
    · have ha : a = n + 1 := by omega
      subst ha; simp

/-- Real-valued checkpoint query vector `(D_{B}(x), D_{2B}(x), ..., D_{MB}(x))` where `M = ⌊T/B⌋`. -/
noncomputable def checkpointQuery {U : Type*} [DecidableEq U] {T : ℕ}
    (mode : PresenceMode) (B : ℕ) (x : TurnstileStream U T) : Fin (T / B) → ℝ :=
  fun k => (distinctCount mode x ((k.val + 1) * B) : ℝ)

/-- Integer-valued checkpoint query vector `(D_{B}(x), D_{2B}(x), ..., D_{MB}(x))`. -/
def checkpointQueryInt {U : Type*} [DecidableEq U] {T : ℕ}
    (mode : PresenceMode) (B : ℕ) (x : TurnstileStream U T) : Fin (T / B) → ℤ :=
  fun k => (distinctCount mode x ((k.val + 1) * B) : ℤ)

/-- Step-and-hold post-processing map from `M = ⌊T/B⌋` checkpoint releases to all `T` timesteps. -/
def checkpointHold (T B : ℕ) (z : Fin (T / B) → ℝ) : Fin T → ℝ :=
  fun t =>
    if h : (t.val + 1) / B = 0 then 0
    else z ⟨(t.val + 1) / B - 1,
      Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.zero_lt_one)
        (Nat.div_le_div_right (Nat.succ_le_of_lt t.isLt))⟩

lemma measurable_checkpointHold (T B : ℕ) : Measurable (checkpointHold T B) := by
  rw [measurable_pi_iff]
  intro t
  unfold checkpointHold
  split_ifs with h
  · exact measurable_const
  · exact measurable_pi_apply _

/-- Deterministic accuracy transfer: if every checkpoint release has error at most `E`, then the
held estimate has error at most `B + E` at every timestep `t : Fin T`. -/
lemma checkpointHold_error_le {U : Type*} [DecidableEq U] {T B : ℕ} (hB : 1 ≤ B)
    (mode : PresenceMode) (x : TurnstileStream U T)
    (z : Fin (T / B) → ℝ) {E : ℝ} (hE0 : 0 ≤ E)
    (hnoise : ∀ k : Fin (T / B), |z k - checkpointQuery mode B x k| ≤ E) :
    ∀ t : Fin T, |checkpointHold T B z t - (distinctCount mode x (t.val + 1) : ℝ)| ≤ (B : ℝ) + E := by
  intro t
  unfold checkpointHold
  split_ifs with h0
  · have hlt : t.val + 1 < B := (Nat.div_eq_zero_iff.mp h0).resolve_left (by omega)
    have hdiff' := distinctCount_diff_le_sub mode x (Nat.zero_le (t.val + 1)) (Nat.succ_le_of_lt t.isLt)
    rw [distinctCount_zero, Nat.sub_zero, Nat.cast_zero, sub_zero,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] at hdiff'
    have hleB : ((t.val + 1 : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast hlt.le
    rw [zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
    linarith
  · let k : Fin (T / B) := ⟨(t.val + 1) / B - 1,
      Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.pos_of_ne_zero h0) Nat.zero_lt_one)
        (Nat.div_le_div_right (Nat.succ_le_of_lt t.isLt))⟩
    have htk_eq : (k.val + 1) * B = ((t.val + 1) / B) * B := by
      dsimp only [k]; rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]
    have hdiv_mod := Nat.div_add_mod (t.val + 1) B
    have htk_le : (k.val + 1) * B ≤ t.val + 1 := by
      rw [htk_eq, mul_comm]; omega
    have hsub_lt : t.val + 1 - (k.val + 1) * B < B := by
      have hmod_lt : (t.val + 1) % B < B := Nat.mod_lt _ (by omega)
      rw [htk_eq, mul_comm]; omega
    have hdrift : |(distinctCount mode x (t.val + 1) : ℝ) -
        (distinctCount mode x ((k.val + 1) * B) : ℝ)| ≤ (B : ℝ) := by
      calc
        |(distinctCount mode x (t.val + 1) : ℝ) - (distinctCount mode x ((k.val + 1) * B) : ℝ)|
          ≤ ((t.val + 1 - (k.val + 1) * B : ℕ) : ℝ) :=
            distinctCount_diff_le_sub mode x htk_le (Nat.succ_le_of_lt t.isLt)
        _ ≤ (B : ℝ) := by exact_mod_cast hsub_lt.le
    have hk := hnoise k
    unfold checkpointQuery at hk
    calc
      |z k - (distinctCount mode x (t.val + 1) : ℝ)|
        = |(z k - (distinctCount mode x ((k.val + 1) * B) : ℝ)) -
            ((distinctCount mode x (t.val + 1) : ℝ) -
              (distinctCount mode x ((k.val + 1) * B) : ℝ))| := by ring_nf
      _ ≤ |z k - (distinctCount mode x ((k.val + 1) * B) : ℝ)| +
            |(distinctCount mode x (t.val + 1) : ℝ) -
              (distinctCount mode x ((k.val + 1) * B) : ℝ)| := abs_sub _ _
      _ ≤ E + (B : ℝ) := add_le_add hk hdrift
      _ = (B : ℝ) + E := by ring

/-- Prefix-dependence of `distinctCount`: if `x` and `y` agree on `{j | j.val < t}`, then
`distinctCount mode x t = distinctCount mode y t`. -/
lemma distinctCount_prefix_eq {U : Type*} [DecidableEq U] {T : ℕ}
    (mode : PresenceMode) {x y : TurnstileStream U T} {t : ℕ}
    (hpre : ∀ j : Fin T, j.val < t → x j = y j) :
    distinctCount mode x t = distinctCount mode y t := by
  have hmult : ∀ u : U, mult x t u = mult y t u := by
    intro u
    unfold mult
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · rw [hpre j hj]
    · rfl
  unfold distinctCount
  calc
    ∑ u ∈ activeItems x, presenceNat mode (mult x t u)
      = ∑ u ∈ activeItems x ∪ activeItems y, presenceNat mode (mult x t u) := by
        refine Finset.sum_subset Finset.subset_union_left fun u _ hu => ?_
        rw [mult_eq_zero_of_not_mem_activeItems hu t]; cases mode <;> rfl
    _ = ∑ u ∈ activeItems x ∪ activeItems y, presenceNat mode (mult y t u) :=
        Finset.sum_congr rfl fun u _ => by rw [hmult u]
    _ = ∑ u ∈ activeItems y, presenceNat mode (mult y t u) := by
        refine (Finset.sum_subset Finset.subset_union_right fun u _ hu => ?_).symm
        rw [mult_eq_zero_of_not_mem_activeItems hu t]; cases mode <;> rfl

/-- Online Checkpoint Batching Gaussian Mechanism (used in Theorem A.1(1)). -/
noncomputable def checkpointApproxMech {U : Type*} [DecidableEq U] {T : ℕ}
    (mode : PresenceMode) (B : ℕ) (v : ℝ≥0) (x : TurnstileStream U T) : Measure (Fin T → ℝ) :=
  (gaussianVecMech (checkpointQuery mode B) v x).map (checkpointHold T B)

lemma checkpointApproxMech_isOnline {U : Type*} [DecidableEq U] {T : ℕ}
    (mode : PresenceMode) (B : ℕ) (v : ℝ≥0) :
    IsOnlineMech (checkpointApproxMech (U := U) (T := T) mode B v) := by
  intro k hk x y hxy
  unfold checkpointApproxMech gaussianVecMech gaussianMech
  rw [Measure.map_map (measurable_prefixProj k hk) (measurable_checkpointHold T B),
      Measure.map_map (measurable_prefixProj k hk) (measurable_checkpointHold T B)]
  let S : Finset (Fin (T / B)) := Finset.univ.filter (fun i => (i.val + 1) * B ≤ k)
  let h : (S → ℝ) → Fin k → ℝ := fun w s =>
    if hz : (s.val + 1) / B = 0 then 0
    else w ⟨⟨(s.val + 1) / B - 1,
      Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.pos_of_ne_zero hz) Nat.zero_lt_one)
        (Nat.div_le_div_right (Nat.succ_le_of_lt (Nat.lt_of_lt_of_le s.isLt hk)))⟩, by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hz), mul_comm]
      exact (Nat.mul_div_le (s.val + 1) B).trans (Nat.succ_le_of_lt s.isLt)⟩
  have hh_meas : Measurable h := by
    rw [measurable_pi_iff]
    intro s; dsimp only [h]
    split_ifs with hz
    · exact measurable_const
    · exact measurable_pi_apply _
  have hcomp : prefixProj k hk ∘ checkpointHold T B = h ∘ (fun z (i : S) => z i.1) := by
    funext z s
    simp only [Function.comp_apply, prefixProj, checkpointHold, h]
  rw [hcomp,
      ← Measure.map_map hh_meas (by rw [measurable_pi_iff]; intro i; exact measurable_pi_apply i.1),
      ← Measure.map_map hh_meas (by rw [measurable_pi_iff]; intro i; exact measurable_pi_apply i.1),
      measure_pi_map_restrict S, measure_pi_map_restrict S]
  congr 1
  congr 1
  funext i
  dsimp only
  have hi_le : (i.1.val + 1) * B ≤ k := (Finset.mem_filter.mp i.2).2
  have hq : checkpointQuery mode B x i.1 = checkpointQuery mode B y i.1 := by
    unfold checkpointQuery
    congr 1
    exact distinctCount_prefix_eq mode fun j hj => hxy j (by omega)
  rw [hq]

/-- Pure-DP Discrete Laplace vector mechanism `x ↦ (k ↦ q x k + ν k)` with `ν ~ discLapVecPMF`. -/
noncomputable def discLapVecAddPMF {α : Type*} {M : ℕ}
    (q : α → Fin M → ℤ) (scale : ℝ) (hscale : 0 < scale) (x : α) : PMF (Fin M → ℤ) :=
  (discLapVecPMF M scale hscale).map (fun ν k => q x k + ν k)

/-- Exact `ε`-PureDP of `discLapVecAddPMF` under an `ℓ₁`-sensitivity bound `∑ k, |q x k - q y k| ≤ Δ₁`. -/
theorem discLapVecAddPMF_pureDP {α : Type*} {M : ℕ} {Adj : α → α → Prop}
    {q : α → Fin M → ℤ} {Δ₁ scale ε : ℝ} (hscale : 0 < scale) (_hε : 0 ≤ ε)
    (hcal : scale * Δ₁ ≤ ε)
    (hsens : ∀ x y, Adj x y → ∑ k : Fin M, (|q x k - q y k| : ℝ) ≤ Δ₁) :
    PureDP (fun x => (discLapVecAddPMF q scale hscale x).toMeasure) Adj ε := by
  rw [pureDP_pmf_iff]
  intro x y hxy z
  have hval : ∀ a : α, discLapVecAddPMF q scale hscale a z =
      discLapVecPMF M scale hscale (fun k => z k - q a k) := by
    intro a
    unfold discLapVecAddPMF
    rw [PMF.map_apply]
    rw [tsum_eq_single (fun k => z k - q a k)]
    · have heq : z = (fun k => q a k + (z k - q a k)) := by funext k; ring
      split_ifs with h
      · rfl
      · exact absurd heq h
    · intro ν hν
      have hne : z ≠ (fun k => q a k + ν k) := by
        intro heq; apply hν; funext k; have hk := congrFun heq k; omega
      split_ifs with h
      · exact absurd h hne
      · rfl
  rw [hval x, hval y, discLapVecPMF_apply, discLapVecPMF_apply]
  have hprod_le :
      (∏ k : Fin M, discLapPMF scale hscale (z k - q x k)) ≤
        (∏ k : Fin M, ENNReal.ofReal (Real.exp (scale * (|q x k - q y k| : ℝ)))) *
          (∏ k : Fin M, discLapPMF scale hscale (z k - q y k)) := by
    rw [← Finset.prod_mul_distrib]
    gcongr with k _
    have hratio := discLapPMF_shift_le hscale (z k - q x k) (q x k - q y k)
    have hadd : (z k - q x k) + (q x k - q y k) = z k - q y k := by ring
    rw [hadd] at hratio
    simpa [Int.cast_sub] using hratio
  refine hprod_le.trans (mul_le_mul_of_nonneg_right ?_ zero_le)
  rw [← ENNReal.ofReal_prod_of_nonneg (fun k _ => Real.exp_nonneg _), ← Real.exp_sum]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (hsens x y hxy) hscale.le).trans hcal

/-- Online Checkpoint Batching Discrete Laplace Mechanism (used in Theorem A.1(2)). -/
noncomputable def checkpointPureMech {U : Type*} [DecidableEq U] {T : ℕ}
    (mode : PresenceMode) (B : ℕ) (scale : ℝ) (hscale : 0 < scale)
    (x : TurnstileStream U T) : Measure (Fin T → ℝ) :=
  (discLapVecAddPMF (checkpointQueryInt mode B) scale hscale x).toMeasure.map
    (fun z => checkpointHold T B (fun k => (z k : ℝ)))

lemma checkpointPureMech_isProbabilityMeasure {U : Type*} [DecidableEq U] {T : ℕ}
    (mode : PresenceMode) (B : ℕ) (scale : ℝ) (hscale : 0 < scale)
    (x : TurnstileStream U T) :
    IsProbabilityMeasure (checkpointPureMech (U := U) (T := T) mode B scale hscale x) := by
  unfold checkpointPureMech
  have hmeas_hold : Measurable (fun z : Fin (T / B) → ℤ => checkpointHold T B (fun k => (z k : ℝ))) :=
    (measurable_checkpointHold T B).comp
      (by rw [measurable_pi_iff]; intro k; exact Measurable.of_discrete)
  exact isProbabilityMeasure_map_of_measurable _ hmeas_hold

lemma checkpointPureMech_isOnline {U : Type*} [DecidableEq U] {T : ℕ}
    (mode : PresenceMode) (B : ℕ) (scale : ℝ) (hscale : 0 < scale) :
    IsOnlineMech (checkpointPureMech (U := U) (T := T) mode B scale hscale) := by
  intro k hk x y hxy
  unfold checkpointPureMech discLapVecAddPMF
  have hmeas_hold : Measurable (fun z : Fin (T / B) → ℤ => checkpointHold T B (fun i => (z i : ℝ))) :=
    (measurable_checkpointHold T B).comp
      (by rw [measurable_pi_iff]; intro i; exact Measurable.of_discrete)
  have hmeas_add : ∀ a : TurnstileStream U T,
      Measurable (fun ν : Fin (T / B) → ℤ => fun i => checkpointQueryInt mode B a i + ν i) :=
    fun _ => Measurable.of_discrete
  rw [← PMF.toMeasure_map _ _ (hmeas_add x), ← PMF.toMeasure_map _ _ (hmeas_add y),
      Measure.map_map hmeas_hold (hmeas_add x), Measure.map_map hmeas_hold (hmeas_add y),
      Measure.map_map (measurable_prefixProj k hk) (hmeas_hold.comp (hmeas_add x)),
      Measure.map_map (measurable_prefixProj k hk) (hmeas_hold.comp (hmeas_add y))]
  congr 1
  funext ν s
  simp only [Function.comp_apply, prefixProj, checkpointHold]
  split_ifs with h0
  · rfl
  · have hi_le : ((s.val + 1) / B - 1 + 1) * B ≤ k := by
      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h0), mul_comm]
      exact (Nat.mul_div_le (s.val + 1) B).trans (Nat.succ_le_of_lt s.isLt)
    congr 1
    dsimp only [checkpointQueryInt]
    congr 2
    exact distinctCount_prefix_eq mode fun j hj => hxy j (by omega)

/-- **Theorem A.1(1) (`thm:app-batching`, Approximate DP Checkpoint Batching):**
For any `T ≥ 1`, `ε ∈ (0, 1]`, `δ ∈ (0, 1/2)`, and `β ∈ (0, 1)`, there is an **online** mechanism
that is `ProbApproxDP` at `(ε, δ)` under **both** `ItemAddRemoveAdj` and `EventAddRemoveAdj`, and
achieves uniform additive error `5 * ((T * log(1/δ) * log(2T/β)) / ε²)^(1/3) + 1` with probability
at least `1 - β` on every turnstile stream (strict or general).

Note: The explicit additive `+ 1` arises from integer rounding of the batch size `B = ⌈A⌉` and is
absorbed into the paper's `O(·)` bound for `T ≥ 2` and `ε ≤ 1` (though visible when `T = 1`).
See `theoremA1_checkpoint_approxDP_replace` for event-level replacement adjacency. -/
theorem theoremA1_checkpoint_approxDP {U : Type*} [DecidableEq U] {T : ℕ}
    (mode : PresenceMode) (hT : 1 ≤ T)
    {ε δ β : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ M : TurnstileStream U T → Measure (Fin T → ℝ),
      IsOnlineMech M ∧
      ProbApproxDP M ItemAddRemoveAdj ε δ ∧
      ProbApproxDP M EventAddRemoveAdj ε δ ∧
      HasAddError M mode false
        (5 * ((T : ℝ) * Real.log (1 / δ) * Real.log (2 * (T : ℝ) / β) / ε ^ 2) ^ ((1 : ℝ) / 3) + 1)
        β := by
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hT_pos : (0 : ℝ) < (T : ℝ) := by linarith
  have hlogδ_pos : 0 < Real.log (1 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  have h2Tβ_gt1 : 1 < 2 * (T : ℝ) / β := by rw [one_lt_div hβ0]; linarith
  have hlogβ_pos : 0 < Real.log (2 * (T : ℝ) / β) := Real.log_pos h2Tβ_gt1
  let A : ℝ := ((T : ℝ) * Real.log (1 / δ) * Real.log (2 * (T : ℝ) / β) / ε ^ 2) ^ ((1 : ℝ) / 3)
  have hA_pos : 0 < A := Real.rpow_pos_of_pos (by positivity) _
  by_cases hAT : (T : ℝ) ≤ A
  · -- Trivial regime `T ≤ A`: constant-zero mechanism is `(0, 0)`-DP and has error `≤ T ≤ A`.
    refine ⟨fun _ => Measure.dirac 0, ?_, ?_, ?_, ?_⟩
    · intro k hk x y _; rfl
    · refine ⟨inferInstance, hε0.le, hδ0.le, fun x y _ E _ => ?_⟩
      have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp ε) := by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hε0.le)
      calc
        Measure.dirac (0 : Fin T → ℝ) E
          = 1 * Measure.dirac (0 : Fin T → ℝ) E := (one_mul _).symm
        _ ≤ ENNReal.ofReal (Real.exp ε) * Measure.dirac (0 : Fin T → ℝ) E :=
              mul_le_mul_of_nonneg_right h1 zero_le
        _ ≤ ENNReal.ofReal (Real.exp ε) * Measure.dirac (0 : Fin T → ℝ) E + ENNReal.ofReal δ :=
              le_self_add
    · refine ⟨inferInstance, hε0.le, hδ0.le, fun x y _ E _ => ?_⟩
      have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp ε) := by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hε0.le)
      calc
        Measure.dirac (0 : Fin T → ℝ) E
          = 1 * Measure.dirac (0 : Fin T → ℝ) E := (one_mul _).symm
        _ ≤ ENNReal.ofReal (Real.exp ε) * Measure.dirac (0 : Fin T → ℝ) E :=
              mul_le_mul_of_nonneg_right h1 zero_le
        _ ≤ ENNReal.ofReal (Real.exp ε) * Measure.dirac (0 : Fin T → ℝ) E + ENNReal.ofReal δ :=
              le_self_add
    · intro x _
      have hnot_bad : (0 : Fin T → ℝ) ∉
          {out : Fin T → ℝ | ∃ t : Fin T, 5 * A + 1 < |out t - (distinctCount mode x (t.val + 1) : ℝ)|} := by
        rintro ⟨t, ht⟩
        simp only [Pi.zero_apply, zero_sub, abs_neg,
          abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] at ht
        have h1 := distinctCount_diff_le_sub mode x (Nat.zero_le (t.val + 1)) (Nat.succ_le_of_lt t.isLt)
        rw [distinctCount_zero, Nat.sub_zero, Nat.cast_zero, sub_zero,
          abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] at h1
        have htT : ((t.val + 1 : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast Nat.succ_le_of_lt t.isLt
        linarith
      have hmeas_bad : MeasurableSet
          {out : Fin T → ℝ | ∃ t : Fin T, 5 * A + 1 < |out t - (distinctCount mode x (t.val + 1) : ℝ)|} := by
        have : {out : Fin T → ℝ | ∃ t : Fin T,
            5 * A + 1 < |out t - (distinctCount mode x (t.val + 1) : ℝ)|} =
            ⋃ t : Fin T, {out : Fin T → ℝ |
              5 * A + 1 < |out t - (distinctCount mode x (t.val + 1) : ℝ)|} := by
          ext out; simp
        rw [this]
        refine MeasurableSet.iUnion fun t => measurableSet_lt measurable_const
          (continuous_abs.measurable.comp ((measurable_pi_apply t).sub measurable_const))
      rw [Measure.dirac_apply' _ hmeas_bad, Set.indicator_of_notMem hnot_bad]
      exact zero_le
  · -- Main regime `A < T`: Checkpoint Batching with `B := max 1 ⌈A⌉₊ ≤ T`.
    push Not at hAT
    let B : ℕ := max 1 (Nat.ceil A)
    have hB1 : 1 ≤ B := le_max_left _ _
    have hBT : B ≤ T := max_le hT (Nat.ceil_le.mpr hAT.le)
    have hA_le_B : A ≤ (B : ℝ) := (Nat.le_ceil A).trans (by exact_mod_cast le_max_right 1 (Nat.ceil A))
    have hB_le_A1 : (B : ℝ) ≤ A + 1 := by
      dsimp only [B]; push_cast
      have h1 : (1 : ℝ) ≤ A + 1 := by linarith
      have h2 : (Nat.ceil A : ℝ) ≤ A + 1 := (Nat.ceil_lt_add_one hA_pos.le).le
      exact max_le h1 h2
    have hM1 : 1 ≤ T / B := Nat.div_pos hBT (by omega)
    have hM_pos : (0 : ℝ) < ((T / B : ℕ) : ℝ) := by exact_mod_cast hM1
    have hM_le_T : (T / B : ℕ) ≤ T := Nat.div_le_self T B
    have hM_le_div : ((T / B : ℕ) : ℝ) ≤ (T : ℝ) / (B : ℝ) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (B : ℝ))]
      exact_mod_cast Nat.div_mul_le_self T B
    let v_real : ℝ := 8 * ((T / B : ℕ) : ℝ) * Real.log (1 / δ) / ε ^ 2
    have hv_pos : 0 < v_real := by positivity
    let v : ℝ≥0 := ⟨v_real, hv_pos.le⟩
    have hv_ne0 : v ≠ 0 := by intro h; have : v_real = 0 := congrArg NNReal.toReal h; linarith
    have hsens_item : ∀ (x y : TurnstileStream U T), ItemAddRemoveAdj x y →
        ∑ k : Fin (T / B), (checkpointQuery mode B x k - checkpointQuery mode B y k) ^ 2 ≤
          ((T / B : ℕ) : ℝ) := by
      intro x y hxy
      calc
        ∑ k : Fin (T / B), (checkpointQuery mode B x k - checkpointQuery mode B y k) ^ 2
          ≤ ∑ _k : Fin (T / B), (1 : ℝ) := by
            refine Finset.sum_le_sum fun k _ => ?_
            have h1 : |checkpointQuery mode B x k - checkpointQuery mode B y k| ≤ 1 := by
              unfold checkpointQuery
              exact_mod_cast distinctCount_sensitivity_itemAddRemove mode hxy ((k.val + 1) * B)
            have hsq : |checkpointQuery mode B x k - checkpointQuery mode B y k| ^ 2 ≤ 1 ^ 2 := by
              nlinarith [abs_nonneg (checkpointQuery mode B x k - checkpointQuery mode B y k)]
            simpa [sq_abs] using hsq
        _ = ((T / B : ℕ) : ℝ) := by simp
    have hsens_event : ∀ (x y : TurnstileStream U T), EventAddRemoveAdj x y →
        ∑ k : Fin (T / B), (checkpointQuery mode B x k - checkpointQuery mode B y k) ^ 2 ≤
          ((T / B : ℕ) : ℝ) := by
      intro x y hxy
      calc
        ∑ k : Fin (T / B), (checkpointQuery mode B x k - checkpointQuery mode B y k) ^ 2
          ≤ ∑ _k : Fin (T / B), (1 : ℝ) := by
            refine Finset.sum_le_sum fun k _ => ?_
            have h1 : |checkpointQuery mode B x k - checkpointQuery mode B y k| ≤ 1 := by
              unfold checkpointQuery
              exact_mod_cast distinctCount_sensitivity_eventAddRemove mode hxy ((k.val + 1) * B)
            have hsq : |checkpointQuery mode B x k - checkpointQuery mode B y k| ^ 2 ≤ 1 ^ 2 := by
              nlinarith [abs_nonneg (checkpointQuery mode B x k - checkpointQuery mode B y k)]
            simpa [sq_abs] using hsq
        _ = ((T / B : ℕ) : ℝ) := by simp
    have hdp_raw_item : ProbApproxDP (gaussianVecMech (checkpointQuery mode B) v) ItemAddRemoveAdj ε δ :=
      gaussianVecMech_probApproxDP (Real.sqrt_nonneg _) hε0 hε1 hδ0 hδ1
        (fun x y hxy => by rw [Real.sq_sqrt hM_pos.le]; exact hsens_item x y hxy)
        hv_ne0 (by rw [Real.sq_sqrt hM_pos.le]; exact le_rfl)
    have hdp_raw_event : ProbApproxDP (gaussianVecMech (checkpointQuery mode B) v) EventAddRemoveAdj ε δ :=
      gaussianVecMech_probApproxDP (Real.sqrt_nonneg _) hε0 hε1 hδ0 hδ1
        (fun x y hxy => by rw [Real.sq_sqrt hM_pos.le]; exact hsens_event x y hxy)
        hv_ne0 (by rw [Real.sq_sqrt hM_pos.le]; exact le_rfl)
    refine ⟨checkpointApproxMech mode B v, checkpointApproxMech_isOnline mode B v,
      ⟨fun x => isProbabilityMeasure_map_of_measurable _ (measurable_checkpointHold T B),
        hε0.le, hδ0.le, hdp_raw_item.2.2.2.postprocess_map (measurable_checkpointHold T B)⟩,
      ⟨fun x => isProbabilityMeasure_map_of_measurable _ (measurable_checkpointHold T B),
        hε0.le, hδ0.le, hdp_raw_event.2.2.2.postprocess_map (measurable_checkpointHold T B)⟩, ?_⟩
    -- Accuracy bound
    intro x _
    let E_noise : ℝ := Real.sqrt (2 * (v : ℝ) * Real.log (2 * (T : ℝ) / β))
    have hE_noise_nn : 0 ≤ E_noise := Real.sqrt_nonneg _
    have hA3 : A ^ 3 = (T : ℝ) * Real.log (1 / δ) * Real.log (2 * (T : ℝ) / β) / ε ^ 2 := by
      dsimp only [A]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have hE_noise_le : E_noise ≤ 4 * A := by
      have hsq : 2 * (v : ℝ) * Real.log (2 * (T : ℝ) / β) ≤ (4 * A) ^ 2 := by
        change 2 * (8 * ((T / B : ℕ) : ℝ) * Real.log (1 / δ) / ε ^ 2) *
            Real.log (2 * (T : ℝ) / β) ≤ (4 * A) ^ 2
        have hM_le_TA : ((T / B : ℕ) : ℝ) ≤ (T : ℝ) / A :=
          hM_le_div.trans (div_le_div_of_nonneg_left hT_pos.le hA_pos hA_le_B)
        calc
          2 * (8 * ((T / B : ℕ) : ℝ) * Real.log (1 / δ) / ε ^ 2) * Real.log (2 * (T : ℝ) / β)
            = 16 * ((T / B : ℕ) : ℝ) * (Real.log (1 / δ) * Real.log (2 * (T : ℝ) / β) / ε ^ 2) := by ring
          _ ≤ 16 * ((T : ℝ) / A) * (Real.log (1 / δ) * Real.log (2 * (T : ℝ) / β) / ε ^ 2) := by
                refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_le_TA (by norm_num))
                  (by positivity)
          _ = 16 * (((T : ℝ) * Real.log (1 / δ) * Real.log (2 * (T : ℝ) / β) / ε ^ 2) / A) := by ring
          _ = 16 * (A ^ 3 / A) := by rw [hA3]
          _ = (4 * A) ^ 2 := by field_simp [hA_pos.ne']; ring
      calc
        E_noise ≤ Real.sqrt ((4 * A) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 4 * A := Real.sqrt_sq (by positivity)
    have hBE_le : (B : ℝ) + E_noise ≤ 5 * A + 1 := by linarith
    unfold checkpointApproxMech
    have hbad_meas : MeasurableSet {out : Fin T → ℝ | ∃ t : Fin T,
        5 * A + 1 < |out t - (distinctCount mode x (t.val + 1) : ℝ)|} := by
      have : {out : Fin T → ℝ | ∃ t : Fin T,
          5 * A + 1 < |out t - (distinctCount mode x (t.val + 1) : ℝ)|} =
          ⋃ t : Fin T, {out : Fin T → ℝ |
            5 * A + 1 < |out t - (distinctCount mode x (t.val + 1) : ℝ)|} := by
        ext out; simp
      rw [this]
      refine MeasurableSet.iUnion fun t => measurableSet_lt measurable_const
        (continuous_abs.measurable.comp ((measurable_pi_apply t).sub measurable_const))
    rw [Measure.map_apply (measurable_checkpointHold T B) hbad_meas]
    let BadK : Fin (T / B) → Set (Fin (T / B) → ℝ) := fun k =>
      {z | E_noise < |z k - checkpointQuery mode B x k|}
    have hsub : (checkpointHold T B) ⁻¹' {out : Fin T → ℝ | ∃ t : Fin T,
        5 * A + 1 < |out t - (distinctCount mode x (t.val + 1) : ℝ)|} ⊆
        ⋃ k : Fin (T / B), BadK k := by
      intro z hz
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hz
      by_contra hnot
      simp only [Set.mem_iUnion, BadK, Set.mem_ofPred_eq, not_exists, not_lt] at hnot
      rcases hz with ⟨t, ht⟩
      have hle := (checkpointHold_error_le hB1 mode x z hE_noise_nn hnot t).trans hBE_le
      linarith
    calc
      gaussianVecMech (checkpointQuery mode B) v x
          ((checkpointHold T B) ⁻¹' {out : Fin T → ℝ | ∃ t : Fin T,
            5 * A + 1 < |out t - (distinctCount mode x (t.val + 1) : ℝ)|})
        ≤ gaussianVecMech (checkpointQuery mode B) v x (⋃ k : Fin (T / B), BadK k) :=
            measure_mono hsub
      _ ≤ ∑ k : Fin (T / B), gaussianVecMech (checkpointQuery mode B) v x (BadK k) :=
            measure_iUnion_fintype_le _ _
      _ ≤ ∑ _k : Fin (T / B), ENNReal.ofReal (β / (T : ℝ)) := by
            refine Finset.sum_le_sum fun k _ => ?_
            have htail := gaussianVecMech_subset_sum_tail (checkpointQuery mode B) v x {k} hE_noise_nn
            simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, one_mul] at htail
            have hle_tail : gaussianVecMech (checkpointQuery mode B) v x (BadK k) ≤
                gaussianVecMech (checkpointQuery mode B) v x
                  {z | E_noise ≤ |z k - checkpointQuery mode B x k|} :=
              measure_mono fun z (hz : E_noise < |z k - checkpointQuery mode B x k|) => le_of_lt hz
            refine hle_tail.trans (htail.trans (ENNReal.ofReal_le_ofReal ?_))
            have hE_sq : E_noise ^ 2 = 2 * (v : ℝ) * Real.log (2 * (T : ℝ) / β) :=
              Real.sq_sqrt (by positivity)
            rw [hE_sq]
            have hfrac : -(2 * (v : ℝ) * Real.log (2 * (T : ℝ) / β)) / (2 * (v : ℝ)) =
                -Real.log (2 * (T : ℝ) / β) := by
              field_simp [hv_pos.ne']
            rw [hfrac, Real.exp_neg, Real.exp_log (by positivity)]
            have : 2 * (2 * (T : ℝ) / β)⁻¹ = β / (T : ℝ) := by
              field_simp [hT_pos.ne', hβ0.ne']
            exact this.le
      _ = ((T / B : ℕ) : ℝ≥0∞) * ENNReal.ofReal (β / (T : ℝ)) := by simp
      _ = ENNReal.ofReal (((T / B : ℕ) : ℝ) * (β / (T : ℝ))) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal β := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hMT : ((T / B : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast hM_le_T
            calc
              ((T / B : ℕ) : ℝ) * (β / (T : ℝ))
                ≤ (T : ℝ) * (β / (T : ℝ)) := mul_le_mul_of_nonneg_right hMT (by positivity)
              _ = β := by field_simp [hT_pos.ne']

/-- **Theorem A.1(2) (`thm:app-batching`, Pure DP Checkpoint Batching):**
For any `T ≥ 1`, `ε > 0`, and `β ∈ (0, 1)`, there is an **online** mechanism that is `ProbPureDP`
(probability-measure certified) at `ε` under **both** `ItemAddRemoveAdj` and `EventAddRemoveAdj`,
and achieves uniform additive error `2 * √(T * log(T / β) / ε) + 2` with probability at least
`1 - β` on every turnstile stream (strict or general).

Note: The explicit additive `+ 2` arises from integer rounding of both the batch size `B = ⌈A⌉` and
the discrete Laplace tail threshold `k_tail = ⌈(T/B) log(T/β) / ε⌉`; it is absorbed into the paper's
`O(·)` bound for `T ≥ 2` and `ε ≤ 1`, though not for `T = 1` or arbitrarily large `ε`.
See `theoremA1_checkpoint_pureDP_replace` for event-level replacement adjacency. -/
theorem theoremA1_checkpoint_pureDP {U : Type*} [DecidableEq U] {T : ℕ}
    (mode : PresenceMode) (hT : 1 ≤ T)
    {ε β : ℝ} (hε0 : 0 < ε) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ M : TurnstileStream U T → Measure (Fin T → ℝ),
      IsOnlineMech M ∧
      ProbPureDP M ItemAddRemoveAdj ε ∧
      ProbPureDP M EventAddRemoveAdj ε ∧
      HasAddError M mode false
        (2 * Real.sqrt ((T : ℝ) * Real.log ((T : ℝ) / β) / ε) + 2) β := by
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hT_pos : (0 : ℝ) < (T : ℝ) := by linarith
  have hTβ_gt1 : 1 < (T : ℝ) / β := by rw [one_lt_div hβ0]; linarith
  have hlog_pos : 0 < Real.log ((T : ℝ) / β) := Real.log_pos hTβ_gt1
  let A : ℝ := Real.sqrt ((T : ℝ) * Real.log ((T : ℝ) / β) / ε)
  have hA_pos : 0 < A := Real.sqrt_pos.mpr (by positivity)
  by_cases hAT : (T : ℝ) ≤ A
  · refine ⟨fun _ => Measure.dirac 0, fun _ _ _ _ _ => rfl, ?_, ?_, ?_⟩
    · refine ⟨fun _ => inferInstance, hε0.le, fun x y _ E _ => ?_⟩
      have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp ε) := by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hε0.le)
      simpa using mul_le_mul_of_nonneg_right h1 (zero_le (a := Measure.dirac (0 : Fin T → ℝ) E))
    · refine ⟨fun _ => inferInstance, hε0.le, fun x y _ E _ => ?_⟩
      have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp ε) := by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hε0.le)
      simpa using mul_le_mul_of_nonneg_right h1 (zero_le (a := Measure.dirac (0 : Fin T → ℝ) E))
    · intro x _
      have hnot_bad : (0 : Fin T → ℝ) ∉
          {out : Fin T → ℝ | ∃ t : Fin T, 2 * A + 2 < |out t - (distinctCount mode x (t.val + 1) : ℝ)|} := by
        rintro ⟨t, ht⟩
        simp only [Pi.zero_apply, zero_sub, abs_neg,
          abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] at ht
        have h1 := distinctCount_diff_le_sub mode x (Nat.zero_le (t.val + 1)) (Nat.succ_le_of_lt t.isLt)
        rw [distinctCount_zero, Nat.sub_zero, Nat.cast_zero, sub_zero,
          abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] at h1
        have htT : ((t.val + 1 : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast Nat.succ_le_of_lt t.isLt
        linarith
      have hmeas_bad : MeasurableSet
          {out : Fin T → ℝ | ∃ t : Fin T, 2 * A + 2 < |out t - (distinctCount mode x (t.val + 1) : ℝ)|} := by
        have : {out : Fin T → ℝ | ∃ t : Fin T,
            2 * A + 2 < |out t - (distinctCount mode x (t.val + 1) : ℝ)|} =
            ⋃ t : Fin T, {out : Fin T → ℝ |
              2 * A + 2 < |out t - (distinctCount mode x (t.val + 1) : ℝ)|} := by
          ext out; simp
        rw [this]
        refine MeasurableSet.iUnion fun t => measurableSet_lt measurable_const
          (continuous_abs.measurable.comp ((measurable_pi_apply t).sub measurable_const))
      rw [Measure.dirac_apply' _ hmeas_bad, Set.indicator_of_notMem hnot_bad]
      exact zero_le
  · push Not at hAT
    let B : ℕ := max 1 (Nat.ceil A)
    have hB1 : 1 ≤ B := le_max_left _ _
    have hBT : B ≤ T := max_le hT (Nat.ceil_le.mpr hAT.le)
    have hA_le_B : A ≤ (B : ℝ) := (Nat.le_ceil A).trans (by exact_mod_cast le_max_right 1 (Nat.ceil A))
    have hB_le_A1 : (B : ℝ) ≤ A + 1 := by
      dsimp only [B]; push_cast
      exact max_le (by linarith) (Nat.ceil_lt_add_one hA_pos.le).le
    have hM1 : 1 ≤ T / B := Nat.div_pos hBT (by omega)
    have hM_pos : (0 : ℝ) < ((T / B : ℕ) : ℝ) := by exact_mod_cast hM1
    have hM_le_T : (T / B : ℕ) ≤ T := Nat.div_le_self T B
    have hM_le_div : ((T / B : ℕ) : ℝ) ≤ (T : ℝ) / (B : ℝ) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (B : ℝ))]
      exact_mod_cast Nat.div_mul_le_self T B
    let scale : ℝ := ε / ((T / B : ℕ) : ℝ)
    have hscale_pos : 0 < scale := by positivity
    have hcal : scale * ((T / B : ℕ) : ℝ) ≤ ε := by
      dsimp only [scale]; rw [div_mul_cancel₀ _ hM_pos.ne']
    have hsens_item : ∀ (x y : TurnstileStream U T), ItemAddRemoveAdj x y →
        ∑ k : Fin (T / B), (|checkpointQueryInt mode B x k - checkpointQueryInt mode B y k| : ℝ) ≤
          ((T / B : ℕ) : ℝ) := by
      intro x y hxy
      calc
        ∑ k : Fin (T / B), (|checkpointQueryInt mode B x k - checkpointQueryInt mode B y k| : ℝ)
          ≤ ∑ _k : Fin (T / B), (1 : ℝ) := by
            refine Finset.sum_le_sum fun k _ => ?_
            unfold checkpointQueryInt
            exact_mod_cast distinctCount_sensitivity_itemAddRemove mode hxy ((k.val + 1) * B)
        _ = ((T / B : ℕ) : ℝ) := by simp
    have hsens_event : ∀ (x y : TurnstileStream U T), EventAddRemoveAdj x y →
        ∑ k : Fin (T / B), (|checkpointQueryInt mode B x k - checkpointQueryInt mode B y k| : ℝ) ≤
          ((T / B : ℕ) : ℝ) := by
      intro x y hxy
      calc
        ∑ k : Fin (T / B), (|checkpointQueryInt mode B x k - checkpointQueryInt mode B y k| : ℝ)
          ≤ ∑ _k : Fin (T / B), (1 : ℝ) := by
            refine Finset.sum_le_sum fun k _ => ?_
            unfold checkpointQueryInt
            exact_mod_cast distinctCount_sensitivity_eventAddRemove mode hxy ((k.val + 1) * B)
        _ = ((T / B : ℕ) : ℝ) := by simp
    have hmeas_hold : Measurable (fun z : Fin (T / B) → ℤ => checkpointHold T B (fun k => (z k : ℝ))) :=
      (measurable_checkpointHold T B).comp
        (by rw [measurable_pi_iff]; intro k; exact Measurable.of_discrete)
    have hdp_item : ProbPureDP (checkpointPureMech mode B scale hscale_pos) ItemAddRemoveAdj ε :=
      ⟨checkpointPureMech_isProbabilityMeasure mode B scale hscale_pos, hε0.le,
        (discLapVecAddPMF_pureDP hscale_pos hε0.le hcal hsens_item).postprocess_map hmeas_hold⟩
    have hdp_event : ProbPureDP (checkpointPureMech mode B scale hscale_pos) EventAddRemoveAdj ε :=
      ⟨checkpointPureMech_isProbabilityMeasure mode B scale hscale_pos, hε0.le,
        (discLapVecAddPMF_pureDP hscale_pos hε0.le hcal hsens_event).postprocess_map hmeas_hold⟩
    refine ⟨checkpointPureMech mode B scale hscale_pos,
      checkpointPureMech_isOnline mode B scale hscale_pos, hdp_item, hdp_event, ?_⟩
    -- Accuracy bound via `discLapVecPMF_coord_tail`
    intro x _
    let k_tail : ℕ := Nat.ceil (((T / B : ℕ) : ℝ) * Real.log ((T : ℝ) / β) / ε)
    have hk_ge : ((T / B : ℕ) : ℝ) * Real.log ((T : ℝ) / β) / ε ≤ (k_tail : ℝ) := Nat.le_ceil _
    have hk_le : (k_tail : ℝ) ≤ A + 1 := by
      have h1 : (k_tail : ℝ) ≤ ((T / B : ℕ) : ℝ) * Real.log ((T : ℝ) / β) / ε + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      have hM_le_TA : ((T / B : ℕ) : ℝ) ≤ (T : ℝ) / A :=
        hM_le_div.trans (div_le_div_of_nonneg_left hT_pos.le hA_pos hA_le_B)
      have hA_sq : A ^ 2 = (T : ℝ) * Real.log ((T : ℝ) / β) / ε := Real.sq_sqrt (by positivity)
      have h2 : ((T / B : ℕ) : ℝ) * Real.log ((T : ℝ) / β) / ε ≤ A := by
        calc
          ((T / B : ℕ) : ℝ) * Real.log ((T : ℝ) / β) / ε
            ≤ ((T : ℝ) / A) * Real.log ((T : ℝ) / β) / ε := by
              exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hM_le_TA hlog_pos.le) hε0.le
          _ = ((T : ℝ) * Real.log ((T : ℝ) / β) / ε) / A := by ring
          _ = A ^ 2 / A := by rw [hA_sq]
          _ = A := by field_simp [hA_pos.ne']
      linarith
    have hBk_le : (B : ℝ) + (k_tail : ℝ) ≤ 2 * A + 2 := by linarith
    unfold checkpointPureMech discLapVecAddPMF
    have hmeas_add : Measurable (fun ν : Fin (T / B) → ℤ =>
        fun k => checkpointQueryInt mode B x k + ν k) := Measurable.of_discrete
    rw [← PMF.toMeasure_map _ _ hmeas_add, Measure.map_map hmeas_hold hmeas_add]
    have hbad_meas : MeasurableSet {out : Fin T → ℝ | ∃ t : Fin T,
        2 * A + 2 < |out t - (distinctCount mode x (t.val + 1) : ℝ)|} := by
      have : {out : Fin T → ℝ | ∃ t : Fin T,
          2 * A + 2 < |out t - (distinctCount mode x (t.val + 1) : ℝ)|} =
          ⋃ t : Fin T, {out : Fin T → ℝ |
            2 * A + 2 < |out t - (distinctCount mode x (t.val + 1) : ℝ)|} := by
        ext out; simp
      rw [this]
      refine MeasurableSet.iUnion fun t => measurableSet_lt measurable_const
        (continuous_abs.measurable.comp ((measurable_pi_apply t).sub measurable_const))
    rw [Measure.map_apply (hmeas_hold.comp hmeas_add) hbad_meas]
    let BadK : Fin (T / B) → Set (Fin (T / B) → ℤ) := fun k =>
      {ν | (k_tail : ℤ) < |ν k|}
    have hsub : ((fun z : Fin (T / B) → ℤ => checkpointHold T B (fun k => (z k : ℝ))) ∘
        (fun ν k => checkpointQueryInt mode B x k + ν k)) ⁻¹'
        {out : Fin T → ℝ | ∃ t : Fin T,
          2 * A + 2 < |out t - (distinctCount mode x (t.val + 1) : ℝ)|} ⊆
        ⋃ k : Fin (T / B), BadK k := by
      intro ν hν
      simp only [Set.mem_preimage, Function.comp_apply, Set.mem_ofPred_eq] at hν
      by_contra hnot
      simp only [Set.mem_iUnion, BadK, Set.mem_ofPred_eq, not_exists, not_lt] at hnot
      rcases hν with ⟨t, ht⟩
      have hnoise : ∀ k : Fin (T / B),
          |((checkpointQueryInt mode B x k + ν k : ℤ) : ℝ) - checkpointQuery mode B x k| ≤
            (k_tail : ℝ) := by
        intro k
        have hdiff : ((checkpointQueryInt mode B x k + ν k : ℤ) : ℝ) - checkpointQuery mode B x k =
            (ν k : ℝ) := by
          unfold checkpointQueryInt checkpointQuery; push_cast; ring
        rw [hdiff]
        have hk := hnot k
        exact_mod_cast hk
      have hle := (checkpointHold_error_le hB1 mode x
        (fun k => ((checkpointQueryInt mode B x k + ν k : ℤ) : ℝ))
        (Nat.cast_nonneg k_tail) hnoise t).trans hBk_le
      linarith
    calc
      (discLapVecPMF (T / B) scale hscale_pos).toMeasure _
        ≤ (discLapVecPMF (T / B) scale hscale_pos).toMeasure (⋃ k : Fin (T / B), BadK k) :=
            measure_mono hsub
      _ ≤ ∑ k : Fin (T / B), (discLapVecPMF (T / B) scale hscale_pos).toMeasure (BadK k) :=
            measure_iUnion_fintype_le _ _
      _ ≤ ∑ _k : Fin (T / B), ENNReal.ofReal (β / (T : ℝ)) := by
            refine Finset.sum_le_sum fun k _ => ?_
            refine (discLapVecPMF_coord_tail hscale_pos k k_tail).trans (ENNReal.ofReal_le_ofReal ?_)
            have h1 : Real.log ((T : ℝ) / β) ≤ scale * (k_tail : ℝ) := by
              dsimp only [scale]
              calc
                Real.log ((T : ℝ) / β)
                  = (ε / ((T / B : ℕ) : ℝ)) * (((T / B : ℕ) : ℝ) * Real.log ((T : ℝ) / β) / ε) := by
                    field_simp [hM_pos.ne', hε0.ne']
                _ ≤ (ε / ((T / B : ℕ) : ℝ)) * (k_tail : ℝ) :=
                    mul_le_mul_of_nonneg_left hk_ge (by positivity)
            calc
              Real.exp (-scale * (k_tail : ℝ))
                = Real.exp (-(scale * (k_tail : ℝ))) := by ring_nf
              _ ≤ Real.exp (-Real.log ((T : ℝ) / β)) := Real.exp_le_exp.mpr (neg_le_neg h1)
              _ = β / (T : ℝ) := by
                    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
      _ = ((T / B : ℕ) : ℝ≥0∞) * ENNReal.ofReal (β / (T : ℝ)) := by simp
      _ = ENNReal.ofReal (((T / B : ℕ) : ℝ) * (β / (T : ℝ))) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal β := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hMT : ((T / B : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast hM_le_T
            calc
              ((T / B : ℕ) : ℝ) * (β / (T : ℝ))
                ≤ (T : ℝ) * (β / (T : ℝ)) := mul_le_mul_of_nonneg_right hMT (by positivity)
              _ = β := by field_simp [hT_pos.ne']

/-- **Theorem A.1(1) (Replacement-Adjacency Corollary)**:
By `probApproxDP_eventReplace_of_eventAddRemove`, the online checkpoint batching mechanism achieves
`(2ε, (1 + e^ε) δ)`-`ProbApproxDP` under event-level replacement adjacency `EventReplaceAdj` with
the same accuracy bound. -/
theorem theoremA1_checkpoint_approxDP_replace {U : Type*} [DecidableEq U] {T : ℕ}
    (mode : PresenceMode) (hT : 1 ≤ T)
    {ε δ β : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ M : TurnstileStream U T → Measure (Fin T → ℝ),
      IsOnlineMech M ∧
      ProbApproxDP M EventReplaceAdj (2 * ε) ((1 + Real.exp ε) * δ) ∧
      HasAddError M mode false
        (5 * ((T : ℝ) * Real.log (1 / δ) * Real.log (2 * (T : ℝ) / β) / ε ^ 2) ^ ((1 : ℝ) / 3) + 1)
        β := by
  obtain ⟨M, honline, _, hdp_ev, herr⟩ :=
    theoremA1_checkpoint_approxDP (U := U) mode hT hε0 hε1 hδ0 hδ1 hβ0 hβ1
  exact ⟨M, honline, probApproxDP_eventReplace_of_eventAddRemove hdp_ev, herr⟩

/-- **Theorem A.1(2) (Replacement-Adjacency Corollary)**:
By `probPureDP_eventReplace_of_eventAddRemove`, the online pure-DP checkpoint batching mechanism
achieves `(2ε)`-`ProbPureDP` under event-level replacement adjacency `EventReplaceAdj` with the
same accuracy bound. -/
theorem theoremA1_checkpoint_pureDP_replace {U : Type*} [DecidableEq U] {T : ℕ}
    (mode : PresenceMode) (hT : 1 ≤ T)
    {ε β : ℝ} (hε0 : 0 < ε) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ M : TurnstileStream U T → Measure (Fin T → ℝ),
      IsOnlineMech M ∧
      ProbPureDP M EventReplaceAdj (2 * ε) ∧
      HasAddError M mode false
        (2 * Real.sqrt ((T : ℝ) * Real.log ((T : ℝ) / β) / ε) + 2) β := by
  obtain ⟨M, honline, _, hdp_ev, herr⟩ :=
    theoremA1_checkpoint_pureDP (U := U) mode hT hε0 hβ0 hβ1
  exact ⟨M, honline, probPureDP_eventReplace_of_eventAddRemove hdp_ev, herr⟩

/-! #### Section 6.2: Theorem D.1(1) (`thm:app-deconv` Part 1 — Exact 3-Point Discrete Laplace Deconvolution) -/

/-- Exact 3-point Discrete Laplace deconvolution kernel `g(y)` for `q = exp (-α) ∈ (0, 1)`. -/
noncomputable def discLapDeconv (q : ℝ) (y : ℤ) : ℝ :=
  if y ≤ -1 then 0
  else if y = 0 then -(q / (1 - q) ^ 2)
  else if y = 1 then 1 + q / (1 - q) ^ 2
  else 1

/-- Explicit algebraic form of `discLapWeight α k` in terms of `q = exp (-α)`. -/
lemma discLapWeight_eq_q {α : ℝ} (k : ℤ) :
    discLapWeight α k = ((1 - Real.exp (-α)) / (1 + Real.exp (-α))) * Real.exp (-α) ^ k.natAbs := by
  unfold discLapWeight
  have hexp : Real.exp (-α * (|k| : ℝ)) = Real.exp (-α) ^ k.natAbs := by
    rw [← Real.exp_natCast_mul]
    congr 1
    have hk : (|k| : ℝ) = (k.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [hk]; ring
  rw [hexp]

/-- Key 3-point annihilation identity for the Discrete Laplace PMF:
`(1 + q²) p_k - q p_{k-1} - q p_{k+1} = (1 - q)² · 1_{k = 0}` where `q = exp (-α)`. -/
lemma discLapWeight_three_point {α : ℝ} (_hα : 0 < α) (k : ℤ) :
    (1 + Real.exp (-α) ^ 2) * discLapWeight α k -
      Real.exp (-α) * discLapWeight α (k - 1) -
      Real.exp (-α) * discLapWeight α (k + 1) =
    if k = 0 then (1 - Real.exp (-α)) ^ 2 else 0 := by
  set q : ℝ := Real.exp (-α)
  have hq0 : 0 < q := Real.exp_pos (-α)
  have h1pq : 1 + q ≠ 0 := by linarith
  simp_rw [discLapWeight_eq_q]
  by_cases hk0 : k = 0
  · subst hk0
    simp only [↓reduceIte, zero_sub, zero_add, Int.natAbs_zero, pow_zero, mul_one,
      Int.natAbs_neg, Int.natAbs_one, pow_one]
    field_simp [h1pq]
    ring
  · simp only [hk0, ↓reduceIte]
    rcases lt_or_gt_of_ne hk0 with hlt | hgt
    · -- `k < 0`: write `k = -n` with `1 ≤ n`
      obtain ⟨n, hn⟩ := Int.exists_eq_neg_ofNat (show k ≤ 0 by omega)
      have hn1 : 1 ≤ n := by omega
      have ha0 : k.natAbs = n := by omega
      have ha1 : (k - 1).natAbs = n + 1 := by omega
      have ha2 : (k + 1).natAbs = n - 1 := by omega
      rw [ha0, ha1, ha2]
      have hpow0 : q ^ n = q * q ^ (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
      have hpow1 : q ^ (n + 1) = q ^ 2 * q ^ (n - 1) := by
        rw [show n + 1 = (n - 1) + 2 by omega, pow_add]; ring
      rw [hpow0, hpow1]; ring
    · -- `k > 0`: write `k = n` with `1 ≤ n`
      obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k by omega)
      have hn1 : 1 ≤ n := by omega
      have ha0 : k.natAbs = n := by omega
      have ha1 : (k - 1).natAbs = n - 1 := by omega
      have ha2 : (k + 1).natAbs = n + 1 := by omega
      rw [ha0, ha1, ha2]
      have hpow0 : q ^ n = q * q ^ (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
      have hpow1 : q ^ (n + 1) = q ^ 2 * q ^ (n - 1) := by
        rw [show n + 1 = (n - 1) + 2 by omega, pow_add]; ring
      rw [hpow0, hpow1]; ring

/-- Representation of `discLapDeconv q` as the 3-point difference operator `L_q` applied to `1_{· > 0}`. -/
lemma discLapDeconv_eq_diff_op {q : ℝ} (hq : q ≠ 1) (y : ℤ) :
    discLapDeconv q y =
      ((1 + q ^ 2) * (if 0 < y then (1 : ℝ) else 0) -
        q * (if 0 < y - 1 then (1 : ℝ) else 0) -
        q * (if 0 < y + 1 then (1 : ℝ) else 0)) / (1 - q) ^ 2 := by
  have h1mq : 1 - q ≠ 0 := sub_ne_zero.mpr hq.symm
  unfold discLapDeconv
  by_cases h1 : y ≤ -1
  · have ha : ¬ (0 < y) := by omega
    have hb : ¬ (0 < y - 1) := by omega
    have hc : ¬ (0 < y + 1) := by omega
    simp only [h1, ha, hb, hc, ↓reduceIte, mul_zero, sub_self, zero_div]
  · by_cases h2 : y = 0
    · subst h2
      simp only [show ¬ ((0 : ℤ) ≤ -1) by omega, ↓reduceIte,
        show ¬ ((0 : ℤ) < 0) by omega, show ¬ ((0 : ℤ) < 0 - 1) by omega,
        show (0 : ℤ) < 0 + 1 by omega]
      ring
    · by_cases h3 : y = 1
      · subst h3; simp only [show ¬ ((1 : ℤ) ≤ -1) by omega, ↓reduceIte,
          show (1 : ℤ) ≠ 0 by omega, show (0 : ℤ) < 1 by omega,
          show ¬ ((0 : ℤ) < 1 - 1) by omega, show (0 : ℤ) < 1 + 1 by omega]
        field_simp [h1mq]; ring
      · have hy2 : 2 ≤ y := by omega
        have ha : 0 < y := by omega
        have hb : 0 < y - 1 := by omega
        have hc : 0 < y + 1 := by omega
        simp only [h1, h2, h3, ha, hb, hc, ↓reduceIte]
        field_simp [h1mq]; ring

private def intEquivNatSumNatLocal : ℤ ≃ ℕ ⊕ ℕ where
  toFun
    | Int.ofNat n => Sum.inl n
    | Int.negSucc n => Sum.inr n
  invFun
    | Sum.inl n => Int.ofNat n
    | Sum.inr n => Int.negSucc n
  left_inv k := by cases k <;> rfl
  right_inv s := by cases s <;> rfl

/-- **Theorem D.1(1a) (`thm:app-deconv` Part 1 — Exact Unbiasedness):**
For every `α > 0` (with `q = exp (-α) ∈ (0, 1)`) and every integer `c : ℤ`,
`E_{Z ~ DLap(α)}[discLapDeconv q (c + Z)] = 1_{c > 0}` identically. -/
theorem theoremD1_1_discLap_deconv_unbiased {α : ℝ} (hα : 0 < α) (c : ℤ) :
    ∫ z : ℤ, discLapDeconv (Real.exp (-α)) (c + z) ∂(discLapPMF α hα).toMeasure =
      if 0 < c then 1 else 0 := by
  set q : ℝ := Real.exp (-α)
  have hq0 : 0 < q := Real.exp_pos (-α)
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)
  have h1mq : 1 - q ≠ 0 := by linarith
  have hbound : ∀ y : ℤ, |discLapDeconv q y| ≤ 1 + q / (1 - q) ^ 2 := by
    intro y
    unfold discLapDeconv
    split_ifs
    · rw [abs_zero]; positivity
    · rw [abs_neg, abs_of_nonneg (by positivity)]; linarith
    · rw [abs_of_nonneg (by positivity)]
    · rw [abs_one]; linarith [show 0 ≤ q / (1 - q) ^ 2 by positivity]
  have hint : Integrable (fun z : ℤ => discLapDeconv q (c + z)) (discLapPMF α hα).toMeasure :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable (1 + q / (1 - q) ^ 2)
      (Filter.Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hbound (c + z))
  rw [PMF.integral_eq_tsum _ _ hint]
  have htoReal : ∀ z : ℤ, (discLapPMF α hα z).toReal = discLapWeight α z := fun z => by
    rw [discLapPMF_apply, ENNReal.toReal_ofReal (discLapWeight_nonneg hα z)]
  simp_rw [smul_eq_mul, htoReal]
  let h : ℤ → ℝ := fun m => if 0 < m then 1 else 0
  have hsum_w : Summable (fun z : ℤ => discLapWeight α z) := by
    have h1 : Summable (fun z : ℤ => (discLapPMF α hα z).toReal) :=
      ENNReal.summable_toReal (by rw [(discLapPMF α hα).tsum_coe]; exact ENNReal.one_ne_top)
    exact h1.congr htoReal
  have hsum_h : ∀ d : ℤ, Summable (fun z : ℤ => discLapWeight α z * h (c + z + d)) := by
    intro d
    refine Summable.of_norm_bounded hsum_w fun z => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (discLapWeight_nonneg hα z)]
    have hh1 : |h (c + z + d)| ≤ 1 := by dsimp only [h]; split_ifs <;> norm_num
    nlinarith [discLapWeight_nonneg hα z]
  have hterm : ∀ z : ℤ,
      discLapWeight α z * discLapDeconv q (c + z) =
        (((1 + q ^ 2) * (discLapWeight α z * h (c + z)) -
          q * (discLapWeight α z * h (c + z - 1))) -
          q * (discLapWeight α z * h (c + z + 1))) / (1 - q) ^ 2 := by
    intro z
    rw [discLapDeconv_eq_diff_op hq1.ne]
    dsimp only [h]; ring
  simp_rw [hterm]
  rw [tsum_div_const]
  have h0 : Summable (fun z : ℤ => (1 + q ^ 2) * (discLapWeight α z * h (c + z))) := by
    simpa [add_zero] using (hsum_h 0).mul_left (1 + q ^ 2)
  have hm1 : Summable (fun z : ℤ => q * (discLapWeight α z * h (c + z - 1))) := by
    simpa [sub_eq_add_neg] using (hsum_h (-1)).mul_left q
  have hp1 : Summable (fun z : ℤ => q * (discLapWeight α z * h (c + z + 1))) :=
    (hsum_h 1).mul_left q
  rw [Summable.tsum_sub (h0.sub hm1) hp1, Summable.tsum_sub h0 hm1]
  have hshift_m1 :
      (∑' z : ℤ, q * (discLapWeight α z * h (c + z - 1))) =
        ∑' z : ℤ, q * (discLapWeight α (z + 1) * h (c + z)) := by
    rw [← (Equiv.addRight (1 : ℤ)).tsum_eq]
    refine tsum_congr fun z => ?_
    simp only [Equiv.coe_addRight]
    rw [show c + (z + 1) - 1 = c + z by ring]
  have hshift_p1 :
      (∑' z : ℤ, q * (discLapWeight α z * h (c + z + 1))) =
        ∑' z : ℤ, q * (discLapWeight α (z - 1) * h (c + z)) := by
    rw [← (Equiv.addRight (-1 : ℤ)).tsum_eq]
    refine tsum_congr fun z => ?_
    simp only [Equiv.coe_addRight]
    rw [show c + (z + -1) + 1 = c + z by ring, show z + -1 = z - 1 by ring]
  have hm1' : Summable (fun z : ℤ => q * (discLapWeight α (z + 1) * h (c + z))) := by
    have h1 := ((Equiv.addRight (1 : ℤ)).summable_iff).mpr hm1
    exact h1.congr fun z => by simp only [Function.comp_apply, Equiv.coe_addRight]; ring_nf
  have hp1' : Summable (fun z : ℤ => q * (discLapWeight α (z - 1) * h (c + z))) := by
    have h1 := ((Equiv.addRight (-1 : ℤ)).summable_iff).mpr hp1
    exact h1.congr fun z => by
      simp only [Function.comp_apply, Equiv.coe_addRight]
      rw [show c + (z + -1) + 1 = c + z by ring, show z + -1 = z - 1 by ring]
  rw [hshift_m1, hshift_p1, ← Summable.tsum_sub h0 hm1', ← Summable.tsum_sub (h0.sub hm1') hp1']
  have hcomb : ∀ z : ℤ,
      ((1 + q ^ 2) * (discLapWeight α z * h (c + z)) -
        q * (discLapWeight α (z + 1) * h (c + z))) -
        q * (discLapWeight α (z - 1) * h (c + z)) =
      (if z = 0 then (1 - q) ^ 2 else 0) * h (c + z) := by
    intro z
    have h3 := discLapWeight_three_point hα z
    rw [← h3]; ring
  simp_rw [hcomb]
  rw [tsum_eq_single (0 : ℤ)]
  · simp only [↓reduceIte, add_zero]
    rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 h1mq)]
  · intro z hz; simp [hz]

private lemma discLapDeconv_var_alg {q : ℝ} (h1mq : 1 - q ≠ 0) (h1pq : 1 + q ≠ 0) :
    ((1 - q) / (1 + q)) * (q / (1 - q) ^ 2) ^ 2 +
      ((1 - q) / (1 + q)) * q * (1 + q / (1 - q) ^ 2) ^ 2 +
      ((1 - q) / (1 + q)) * q ^ 2 / (1 - q) =
    q * (1 - q + q ^ 2) / (1 - q) ^ 3 := by
  field_simp [h1mq, h1pq]
  ring

/-- **Theorem D.1(1b) (`thm:app-deconv` Part 1 — Exact Variance at `c = 0`):**
For every `α > 0` (with `q = exp (-α) ∈ (0, 1)`), since `E[g(Z)] = 0`,
`Var(g(Z)) = E[g(Z)²] = q (1 - q + q²) / (1 - q)³`. -/
theorem theoremD1_1_discLap_deconv_variance {α : ℝ} (hα : 0 < α) :
    ∫ z : ℤ, (discLapDeconv (Real.exp (-α)) z) ^ 2 ∂(discLapPMF α hα).toMeasure =
      Real.exp (-α) * (1 - Real.exp (-α) + Real.exp (-α) ^ 2) / (1 - Real.exp (-α)) ^ 3 := by
  let q : ℝ := Real.exp (-α)
  have hq0 : 0 < q := Real.exp_pos (-α)
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)
  have h1mq : 1 - q ≠ 0 := by linarith
  have h1pq : 1 + q ≠ 0 := by linarith
  have hbound : ∀ y : ℤ, |(discLapDeconv q y) ^ 2| ≤ (1 + q / (1 - q) ^ 2) ^ 2 := by
    intro y
    rw [abs_of_nonneg (sq_nonneg _)]
    have hy : |discLapDeconv q y| ≤ 1 + q / (1 - q) ^ 2 := by
      unfold discLapDeconv
      split_ifs
      · rw [abs_zero]; positivity
      · rw [abs_neg, abs_of_nonneg (by positivity)]; linarith
      · rw [abs_of_nonneg (by positivity)]
      · rw [abs_one]; linarith [show 0 ≤ q / (1 - q) ^ 2 by positivity]
    have hsq : |discLapDeconv q y| ^ 2 ≤ (1 + q / (1 - q) ^ 2) ^ 2 := by
      nlinarith [abs_nonneg (discLapDeconv q y), show (0 : ℝ) ≤ 1 + q / (1 - q) ^ 2 by positivity]
    simpa [sq_abs] using hsq
  have hint : Integrable (fun z : ℤ => (discLapDeconv q z) ^ 2) (discLapPMF α hα).toMeasure :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable ((1 + q / (1 - q) ^ 2) ^ 2)
      (Filter.Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hbound z)
  rw [PMF.integral_eq_tsum _ _ hint]
  have htoReal : ∀ z : ℤ, (discLapPMF α hα z).toReal = discLapWeight α z := fun z => by
    rw [discLapPMF_apply, ENNReal.toReal_ofReal (discLapWeight_nonneg hα z)]
  simp_rw [smul_eq_mul, htoReal]
  rw [← intEquivNatSumNatLocal.symm.tsum_eq]
  have hsum_geom : Summable (fun n : ℕ => q ^ n) := summable_geometric_of_lt_one hq0.le hq1
  have hL_summable : Summable (fun n : ℕ =>
      discLapWeight α (Int.ofNat n) * (discLapDeconv q (Int.ofNat n)) ^ 2) := by
    refine Summable.of_norm_bounded (hsum_geom.mul_left
        (((1 - q) / (1 + q)) * (1 + q / (1 - q) ^ 2) ^ 2)) fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (discLapWeight_nonneg hα _), discLapWeight_eq_q]
    have habs : (Int.ofNat n).natAbs = n := rfl
    rw [habs]
    have hb := hbound (Int.ofNat n)
    have hcoeff_nn : 0 ≤ (1 - q) / (1 + q) * q ^ n := by positivity
    calc
      (1 - q) / (1 + q) * q ^ n * |(discLapDeconv q (Int.ofNat n)) ^ 2|
        ≤ (1 - q) / (1 + q) * q ^ n * (1 + q / (1 - q) ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_left hb hcoeff_nn
      _ = (1 - q) / (1 + q) * (1 + q / (1 - q) ^ 2) ^ 2 * q ^ n := by ring
  have hR_zero : ∀ n : ℕ,
      discLapWeight α (Int.negSucc n) * (discLapDeconv q (Int.negSucc n)) ^ 2 = 0 := by
    intro n
    have hle : Int.negSucc n ≤ -1 := by omega
    unfold discLapDeconv
    simp [hle]
  have hR_summable : Summable (fun n : ℕ =>
      discLapWeight α (Int.negSucc n) * (discLapDeconv q (Int.negSucc n)) ^ 2) := by
    simp_rw [hR_zero]; exact summable_zero
  have hsumL : Summable ((fun s : ℕ ⊕ ℕ =>
      discLapWeight α (intEquivNatSumNatLocal.symm s) *
        (discLapDeconv q (intEquivNatSumNatLocal.symm s)) ^ 2) ∘ Sum.inl) := hL_summable
  have hsumR : Summable ((fun s : ℕ ⊕ ℕ =>
      discLapWeight α (intEquivNatSumNatLocal.symm s) *
        (discLapDeconv q (intEquivNatSumNatLocal.symm s)) ^ 2) ∘ Sum.inr) := hR_summable
  rw [Summable.tsum_sum hsumL hsumR]
  change (∑' n : ℕ, discLapWeight α (Int.ofNat n) * (discLapDeconv q (Int.ofNat n)) ^ 2) +
    (∑' n : ℕ, discLapWeight α (Int.negSucc n) * (discLapDeconv q (Int.negSucc n)) ^ 2) = _
  simp_rw [hR_zero, tsum_zero, add_zero]
  rw [← hL_summable.sum_add_tsum_nat_add 2]
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  have ht0 : discLapWeight α (Int.ofNat 0) * (discLapDeconv q (Int.ofNat 0)) ^ 2 =
      ((1 - q) / (1 + q)) * (q / (1 - q) ^ 2) ^ 2 := by
    rw [discLapWeight_eq_q]
    unfold discLapDeconv
    simp only [Int.ofNat_eq_natCast, Nat.cast_zero, show ¬ ((0 : ℤ) ≤ -1) by omega, ↓reduceIte,
      Int.natAbs_zero, pow_zero, mul_one, neg_sq]
    rfl
  have ht1 : discLapWeight α (Int.ofNat 1) * (discLapDeconv q (Int.ofNat 1)) ^ 2 =
      ((1 - q) / (1 + q)) * q * (1 + q / (1 - q) ^ 2) ^ 2 := by
    rw [discLapWeight_eq_q]
    unfold discLapDeconv
    simp only [Int.ofNat_eq_natCast, Nat.cast_one, show ¬ ((1 : ℤ) ≤ -1) by omega, ↓reduceIte,
      show (1 : ℤ) ≠ 0 by omega, Int.natAbs_one, pow_one]
    rfl
  have htail :
      (∑' n : ℕ, discLapWeight α (Int.ofNat (n + 2)) * (discLapDeconv q (Int.ofNat (n + 2))) ^ 2) =
        ((1 - q) / (1 + q)) * q ^ 2 / (1 - q) := by
    have hterm : ∀ n : ℕ,
        discLapWeight α (Int.ofNat (n + 2)) * (discLapDeconv q (Int.ofNat (n + 2))) ^ 2 =
          (((1 - q) / (1 + q)) * q ^ 2) * q ^ n := by
      intro n
      rw [discLapWeight_eq_q]
      unfold discLapDeconv
      rw [Int.ofNat_eq_natCast]
      have hge2 : ¬ (((n + 2 : ℕ) : ℤ) ≤ -1) ∧
          ((n + 2 : ℕ) : ℤ) ≠ 0 ∧ ((n + 2 : ℕ) : ℤ) ≠ 1 := by omega
      simp only [hge2.1, hge2.2.1, hge2.2.2, ↓reduceIte, one_pow, mul_one, Int.natAbs_natCast]
      rw [pow_add]; change ((1 - q) / (1 + q)) * (q ^ n * q ^ 2) = _; ring
    simp_rw [hterm, tsum_mul_left, tsum_geometric_of_lt_one hq0.le hq1]
    ring
  rw [ht0, ht1, htail]
  exact discLapDeconv_var_alg h1mq h1pq

/-- **Theorem D.1(1c) (`thm:app-deconv` Part 1 — Exact `ProbabilityTheory.variance` at `c = 0`):**
Combining unbiasedness at `c = 0` (`E[g(Z)] = 0`) with the second moment formula gives
`ProbabilityTheory.variance (discLapDeconv q) (discLapPMF α).toMeasure = q(1 - q + q²) / (1 - q)³`. -/
theorem theoremD1_1_discLap_deconv_variance_exact {α : ℝ} (hα : 0 < α) :
    ProbabilityTheory.variance (discLapDeconv (Real.exp (-α))) (discLapPMF α hα).toMeasure =
      Real.exp (-α) * (1 - Real.exp (-α) + Real.exp (-α) ^ 2) / (1 - Real.exp (-α)) ^ 3 := by
  rw [ProbabilityTheory.variance_eq_integral Measurable.of_discrete.aemeasurable]
  have hmean : ∫ z : ℤ, discLapDeconv (Real.exp (-α)) z ∂(discLapPMF α hα).toMeasure = 0 := by
    simpa using theoremD1_1_discLap_deconv_unbiased hα 0
  simp only [hmean, sub_zero]
  exact theoremD1_1_discLap_deconv_variance hα

/-- **Theorem D.1(1d) (`thm:app-deconv` Part 1 — Explicit `Θ((1 - q)^(-3))` Bounds):**
For `q = exp (-α) ∈ (0, 1)`, `Var(g(Z))` satisfies `(3/4) q / (1 - q)^3 ≤ Var(g(Z)) ≤ 1 / (1 - q)^3`,
and for `q ∈ [1/2, 1)` (i.e. `0 < α ≤ log 2`), `(3/8) / (1 - q)^3 ≤ Var(g(Z)) ≤ 1 / (1 - q)^3`. -/
theorem theoremD1_1_discLap_deconv_variance_theta {α : ℝ} (hα : 0 < α) :
    (3 / 4 : ℝ) * Real.exp (-α) / (1 - Real.exp (-α)) ^ 3 ≤
      ProbabilityTheory.variance (discLapDeconv (Real.exp (-α))) (discLapPMF α hα).toMeasure ∧
    ProbabilityTheory.variance (discLapDeconv (Real.exp (-α))) (discLapPMF α hα).toMeasure ≤
      1 / (1 - Real.exp (-α)) ^ 3 ∧
    (α ≤ Real.log 2 →
      (3 / 8 : ℝ) / (1 - Real.exp (-α)) ^ 3 ≤
        ProbabilityTheory.variance (discLapDeconv (Real.exp (-α))) (discLapPMF α hα).toMeasure) := by
  rw [theoremD1_1_discLap_deconv_variance_exact hα]
  set q : ℝ := Real.exp (-α)
  have hq0 : 0 < q := Real.exp_pos (-α)
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)
  have hden : 0 < (1 - q) ^ 3 := pow_pos (by linarith) 3
  have hpoly_lo : (3 / 4 : ℝ) ≤ 1 - q + q ^ 2 := by nlinarith [sq_nonneg (q - 1 / 2)]
  have hpoly_hi : q * (1 - q + q ^ 2) ≤ 1 := by
    have h1 : 1 - q + q ^ 2 ≤ 1 := by nlinarith
    nlinarith
  refine ⟨div_le_div_of_nonneg_right (by nlinarith) hden.le,
    div_le_div_of_nonneg_right hpoly_hi hden.le, fun hα2 => ?_⟩
  have hq_half : (1 / 2 : ℝ) ≤ q := by
    dsimp only [q]
    have hneg : -Real.log 2 ≤ -α := neg_le_neg hα2
    calc
      (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
        rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
      _ ≤ Real.exp (-α) := Real.exp_le_exp.mpr hneg
  exact div_le_div_of_nonneg_right (by nlinarith) hden.le

/-- **Theorem D.1(1e) (`thm:app-deconv` Part 1 — Asymptotic Limit as `q → 1⁻` / `α → 0⁺`):**
`(1 - q)^3 * Var(g(Z)) → 1` as `α → 0⁺` (equivalently `q = exp (-α) → 1⁻`). -/
theorem theoremD1_1_discLap_deconv_variance_tendsto :
    Filter.Tendsto
      (fun α : ℝ =>
        if hα : 0 < α then
          (1 - Real.exp (-α)) ^ 3 *
            ProbabilityTheory.variance (discLapDeconv (Real.exp (-α))) (discLapPMF α hα).toMeasure
        else 1)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hcont : Continuous (fun α : ℝ =>
      Real.exp (-α) * (1 - Real.exp (-α) + Real.exp (-α) ^ 2)) := by
    fun_prop
  have hlim : Filter.Tendsto
      (fun α : ℝ => Real.exp (-α) * (1 - Real.exp (-α) + Real.exp (-α) ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    simpa using (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α hα
  have hα_pos : 0 < α := hα
  simp only [hα_pos, ↓reduceDIte, theoremD1_1_discLap_deconv_variance_exact hα_pos]
  have hq1 : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα_pos)
  have hden : (1 - Real.exp (-α)) ^ 3 ≠ 0 := pow_ne_zero 3 (by linarith)
  field_simp [hden]

/-! #### Section 6.3: Theorem D.1(2) & Corollary D.2 (`eq:app-parity`, `cor:app-trunc-parity` — Parity-Fourier Bound) -/

/-- Step-shift operator `(z + 1_{≥ k})` on an integer noise vector `z : Fin T → ℤ`. -/
def stepShift {T : ℕ} (k : Fin T) (z : Fin T → ℤ) : Fin T → ℤ :=
  fun t => z t + if k ≤ t then 1 else 0

/-- Equivalence `(z ↦ z + 1_{≥ k})` on `Fin T → ℤ`. -/
def stepShiftEquiv {T : ℕ} (k : Fin T) : (Fin T → ℤ) ≃ (Fin T → ℤ) where
  toFun := stepShift k
  invFun z t := z t - if k ≤ t then 1 else 0
  left_inv z := by funext t; unfold stepShift; ring
  right_inv z := by funext t; unfold stepShift; ring

/-- Pure `ε`-DP under all step shifts `Z ≈_{ε,0} Z + 1_{≥ k}` (`k : Fin T`). -/
def IsStepShiftPureDP {T : ℕ} (Z : PMF (Fin T → ℤ)) (ε : ℝ) : Prop :=
  ∀ k : Fin T, ∀ z : Fin T → ℤ,
    Z z ≤ ENNReal.ofReal (Real.exp ε) * Z (stepShift k z) ∧
    Z (stepShift k z) ≤ ENNReal.ofReal (Real.exp ε) * Z z

/-- Bridge to `DPTheory.PureDP`: `IsStepShiftPureDP Z ε` is equivalent to `PureDP` of the
additive mechanism `x ↦ x + Z` under single-step event adjacency `x' = x + 1_{≥ k}`. -/
lemma isStepShiftPureDP_iff_pureDP {T : ℕ} (Z : PMF (Fin T → ℤ)) (ε : ℝ) :
    IsStepShiftPureDP Z ε ↔
      PureDP (fun x : Fin T → ℤ => (Z.map (fun z t => x t + z t)).toMeasure)
        (fun x y => ∃ k : Fin T, y = stepShift k x ∨ x = stepShift k y) ε := by
  rw [pureDP_pmf_iff]
  have hval : ∀ (x z : Fin T → ℤ), Z.map (fun ν t => x t + ν t) z = Z (fun t => z t - x t) := by
    intro x z
    rw [PMF.map_apply, tsum_eq_single (fun t => z t - x t)]
    · have : z = (fun t => x t + (z t - x t)) := by funext t; ring
      split_ifs with h
      · rfl
      · exact absurd this h
    · intro ν hν
      have hne : z ≠ (fun t => x t + ν t) := by
        intro h; apply hν; funext t; have ht := congrFun h t; omega
      split_ifs with h
      · exact absurd h hne
      · rfl
  constructor
  · intro h x y ⟨k, hk⟩ z
    rw [hval x z, hval y z]
    rcases hk with rfl | rfl
    · have heq : (fun t => z t - x t) = stepShift k (fun t => z t - stepShift k x t) := by
        funext t; unfold stepShift; by_cases hkt : k ≤ t <;> simp [hkt]
        ring
      rw [heq]; exact (h k _).2
    · have heq : (fun t => z t - y t) = stepShift k (fun t => z t - stepShift k y t) := by
        funext t; unfold stepShift; by_cases hkt : k ≤ t <;> simp [hkt]
        ring
      rw [heq]; exact (h k _).1
  · intro h k z
    constructor
    · have h1 := h (stepShift k 0) 0 ⟨k, Or.inr rfl⟩ (stepShift k z)
      rw [hval, hval] at h1
      have ha : (fun t => stepShift k z t - stepShift k 0 t) = z := by
        funext t; unfold stepShift; simp
      have hb : (fun t => stepShift k z t - (0 : Fin T → ℤ) t) = stepShift k z := by
        funext t; simp
      rwa [ha, hb] at h1
    · have h1 := h 0 (stepShift k 0) ⟨k, Or.inl rfl⟩ (stepShift k z)
      rw [hval, hval] at h1
      have ha : (fun t => stepShift k z t - (0 : Fin T → ℤ) t) = stepShift k z := by
        funext t; simp
      have hb : (fun t => stepShift k z t - stepShift k 0 t) = z := by
        funext t; unfold stepShift; simp
      rwa [ha, hb] at h1

/-- Parity sign `(-1)^z ∈ {-1, +1}` for `z : ℤ`. -/
def paritySign (z : ℤ) : ℝ :=
  if z % 2 = 0 then 1 else -1

/-- Sign `±1` of a `Bool` (`true ↦ 1`, `false ↦ -1`). -/
def boolSign (b : Bool) : ℝ :=
  if b then 1 else -1

/-- Adjacent-difference parity encoding `w_0 = parity(z_0)`, `w_t = parity(z_t - z_{t-1})`. -/
def toDiffBits {T : ℕ} (z : Fin T → ℤ) : Fin T → Bool :=
  fun t =>
    if h : t.val = 0 then decide (z t % 2 = 0)
    else decide ((z t - z ⟨t.val - 1, by omega⟩) % 2 = 0)

/-- Flip a single coordinate `k` of a boolean vector `w : Fin T → Bool`. -/
def flipBit {T : ℕ} (k : Fin T) (w : Fin T → Bool) : Fin T → Bool :=
  Function.update w k (!(w k))

/-- Prefix-parity Fourier character `χ_{S_t}(w) = ∏_{j ≤ t} boolSign (w j)`. -/
def prefixChar {T : ℕ} (t : Fin T) (w : Fin T → Bool) : ℝ :=
  ∏ j ∈ Finset.univ.filter (fun j : Fin T => j ≤ t), boolSign (w j)

lemma flipBit_involutive {T : ℕ} (k : Fin T) (w : Fin T → Bool) :
    flipBit k (flipBit k w) = w := by
  funext j
  unfold flipBit
  by_cases hj : j = k
  · subst hj; simp
  · simp [hj]

lemma toDiffBits_stepShift {T : ℕ} (k : Fin T) (z : Fin T → ℤ) :
    toDiffBits (stepShift k z) = flipBit k (toDiffBits z) := by
  funext t
  unfold toDiffBits flipBit stepShift
  by_cases htk : t = k
  · subst htk
    simp only [Function.update_self]
    by_cases h0 : t.val = 0
    · simp only [h0, ↓reduceDIte, le_refl, ↓reduceIte]
      have hmod : (z t + 1) % 2 = 0 ↔ ¬ (z t % 2 = 0) := by omega
      cases h : decide (z t % 2 = 0) <;> simp_all
    · simp only [h0, ↓reduceDIte, le_refl, ↓reduceIte]
      have hnot : ¬ (t ≤ ⟨t.val - 1, by omega⟩) := by
        intro hle; have : t.val ≤ t.val - 1 := hle; omega
      simp only [hnot, ↓reduceIte, add_zero]
      have hmod : (z t + 1 - z ⟨t.val - 1, by omega⟩) % 2 = 0 ↔
          ¬ ((z t - z ⟨t.val - 1, by omega⟩) % 2 = 0) := by omega
      cases h : decide ((z t - z ⟨t.val - 1, by omega⟩) % 2 = 0) <;> simp_all
  · simp only [Function.update_of_ne htk]
    by_cases h0 : t.val = 0
    · simp only [h0, ↓reduceDIte]
      have hnot : ¬ (k ≤ t) := by
        intro hle
        have : k.val = 0 := by have := Fin.le_iff_val_le_val.mp hle; omega
        exact htk (Fin.ext (by omega))
      simp [hnot]
    · simp only [h0, ↓reduceDIte]
      by_cases hkt : k ≤ t
      · have hkt1 : k ≤ ⟨t.val - 1, by omega⟩ := by
          rw [Fin.le_iff_val_le_val] at hkt ⊢
          dsimp only
          have hne : t.val ≠ k.val := fun h => htk (Fin.ext h)
          omega
        simp only [hkt, hkt1, ↓reduceIte]
        rw [show z t + 1 - (z ⟨t.val - 1, by omega⟩ + 1) = z t - z ⟨t.val - 1, by omega⟩ by ring]
      · have hkt1 : ¬ (k ≤ ⟨t.val - 1, by omega⟩) := by
          intro hle; apply hkt
          rw [Fin.le_iff_val_le_val] at hle ⊢
          dsimp only at hle
          omega
        simp [hkt, hkt1]

lemma paritySign_eq_prefixChar_toDiffBits {T : ℕ} (z : Fin T → ℤ) (t : Fin T) :
    paritySign (z t) = prefixChar t (toDiffBits z) := by
  have haux : ∀ n (hn : n < T), paritySign (z ⟨n, hn⟩) = prefixChar ⟨n, hn⟩ (toDiffBits z) := by
    intro n
    induction n with
    | zero =>
      intro hn
      unfold prefixChar toDiffBits paritySign boolSign
      have hfilt : Finset.univ.filter (fun j : Fin T => j ≤ ⟨0, hn⟩) = {⟨0, hn⟩} := by
        ext j; simp [Fin.ext_iff, Fin.le_iff_val_le_val]
      rw [hfilt, Finset.prod_singleton]
      simp only [↓reduceDIte]
      by_cases h : z ⟨0, hn⟩ % 2 = 0 <;> simp [h]
    | succ m ih =>
      intro hn
      have hm : m < T := Nat.lt_of_succ_lt hn
      have hfilt : Finset.univ.filter (fun j : Fin T => j ≤ ⟨m + 1, hn⟩) =
          insert ⟨m + 1, hn⟩ (Finset.univ.filter (fun j : Fin T => j ≤ ⟨m, hm⟩)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, Fin.le_iff_val_le_val]
        omega
      have hnotmem : (⟨m + 1, hn⟩ : Fin T) ∉ Finset.univ.filter (fun j : Fin T => j ≤ ⟨m, hm⟩) := by
        simp [Fin.le_iff_val_le_val]
      unfold prefixChar
      rw [hfilt, Finset.prod_insert hnotmem]
      change paritySign (z ⟨m + 1, hn⟩) =
        boolSign (toDiffBits z ⟨m + 1, hn⟩) * prefixChar ⟨m, hm⟩ (toDiffBits z)
      rw [← ih hm]
      unfold toDiffBits paritySign boolSign
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
      by_cases ha : z ⟨m + 1, hn⟩ % 2 = 0 <;> by_cases hb : z ⟨m, hm⟩ % 2 = 0
      · have hd : (z ⟨m + 1, hn⟩ - z ⟨m, hm⟩) % 2 = 0 := by omega
        simp [ha, hb, hd]
      · have hd : ¬ ((z ⟨m + 1, hn⟩ - z ⟨m, hm⟩) % 2 = 0) := by omega
        simp [ha, hb, hd]
      · have hd : ¬ ((z ⟨m + 1, hn⟩ - z ⟨m, hm⟩) % 2 = 0) := by omega
        simp [ha, hb, hd]
      · have hd : (z ⟨m + 1, hn⟩ - z ⟨m, hm⟩) % 2 = 0 := by omega
        simp [ha, hb, hd]
  exact haux t.val t.isLt

/-- Elementary 4-line inequality: if `a, b ≥ 0` satisfy `a ≤ e^ε b` and `b ≤ e^ε a`, then
`(a - b)² ≤ 4 sinh(ε/2)² · a · b`. -/
lemma sq_sub_le_four_sinh_sq_mul {a b ε : ℝ}
    (hab : a ≤ Real.exp ε * b) (hba : b ≤ Real.exp ε * a) :
    (a - b) ^ 2 ≤ 4 * Real.sinh (ε / 2) ^ 2 * (a * b) := by
  have h1 : a - Real.exp ε * b ≤ 0 := by linarith
  have h2 : 0 ≤ a - Real.exp (-ε) * b := by
    have hmul := mul_le_mul_of_nonneg_left hba (Real.exp_nonneg (-ε))
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
    linarith
  have hprod : (a - Real.exp ε * b) * (a - Real.exp (-ε) * b) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg h1 h2
  have hexp_mul : Real.exp ε * Real.exp (-ε) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hsinh : 4 * Real.sinh (ε / 2) ^ 2 = Real.exp ε + Real.exp (-ε) - 2 := by
    rw [Real.sinh_eq]
    have hp : Real.exp (ε / 2) ^ 2 = Real.exp ε := by
      rw [sq, ← Real.exp_add, add_halves]
    have hm : Real.exp (-(ε / 2)) ^ 2 = Real.exp (-ε) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hpm : Real.exp (ε / 2) * Real.exp (-(ε / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc
      4 * ((Real.exp (ε / 2) - Real.exp (-(ε / 2))) / 2) ^ 2
        = Real.exp (ε / 2) ^ 2 - 2 * (Real.exp (ε / 2) * Real.exp (-(ε / 2))) +
            Real.exp (-(ε / 2)) ^ 2 := by ring
      _ = Real.exp ε + Real.exp (-ε) - 2 := by rw [hp, hm, hpm]; ring
  rw [hsinh]
  have hexpand : (a - Real.exp ε * b) * (a - Real.exp (-ε) * b) =
      (a - b) ^ 2 - (Real.exp ε + Real.exp (-ε) - 2) * (a * b) := by
    calc
      (a - Real.exp ε * b) * (a - Real.exp (-ε) * b)
        = a ^ 2 - (Real.exp ε + Real.exp (-ε)) * (a * b) +
            (Real.exp ε * Real.exp (-ε)) * b ^ 2 := by ring
      _ = a ^ 2 - (Real.exp ε + Real.exp (-ε)) * (a * b) + 1 * b ^ 2 := by rw [hexp_mul]
      _ = (a - b) ^ 2 - (Real.exp ε + Real.exp (-ε) - 2) * (a * b) := by ring
  linarith

/-- Orthonormality of the prefix-parity characters `{prefixChar t}_{t : Fin T}` on `{Bool}^T`. -/
lemma sum_prefixChar_mul {T : ℕ} (t₁ t₂ : Fin T) :
    ∑ w : Fin T → Bool, prefixChar t₁ w * prefixChar t₂ w =
      if t₁ = t₂ then (2 : ℝ) ^ T else 0 := by
  have hpoint : ∀ w : Fin T → Bool,
      prefixChar t₁ w * prefixChar t₂ w =
        ∏ k : Fin T, (if (k ≤ t₁) = (k ≤ t₂) then (1 : ℝ) else boolSign (w k)) := by
    intro w
    have hrewrite : ∀ t : Fin T,
        prefixChar t w = ∏ k : Fin T, (if k ≤ t then boolSign (w k) else 1) := by
      intro t
      unfold prefixChar
      rw [Finset.prod_filter]
    rw [hrewrite t₁, hrewrite t₂, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    by_cases h1 : k ≤ t₁ <;> by_cases h2 : k ≤ t₂
    · simp only [h1, h2, ↓reduceIte]
      unfold boolSign; cases w k <;> norm_num
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  simp_rw [hpoint]
  rw [← Fintype.prod_sum (fun (k : Fin T) (b : Bool) =>
      if (k ≤ t₁) = (k ≤ t₂) then (1 : ℝ) else boolSign b)]
  by_cases heq : t₁ = t₂
  · subst heq
    simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul,
      mul_one, Finset.prod_const, Fintype.card_fin]
    norm_cast
  · simp only [heq, ↓reduceIte]
    refine Finset.prod_eq_zero (Finset.mem_univ (max t₁ t₂)) ?_
    have hneq : (max t₁ t₂ ≤ t₁) ≠ (max t₁ t₂ ≤ t₂) := by
      rcases lt_or_gt_of_ne heq with hlt | hgt
      · rw [max_eq_right hlt.le]; simp [not_le.mpr hlt]
      · rw [max_eq_left hgt.le]; simp [not_le.mpr hgt]
    simp only [hneq, ↓reduceIte]
    unfold boolSign
    simp

/-- **Theorem D.1(2) (`eq:app-parity` — Parity-Fourier Bound for Additive Continual Counters):**
For any `T ≥ 1`, `ε > 0`, and any integer noise distribution `Z : PMF (Fin T → ℤ)` satisfying
`IsStepShiftPureDP Z ε`, there exists `t : Fin T` such that
`|E[(-1)^{Z_t}]| ≤ (sinh(ε/2) / √T) * (2 / (1 + e^{-ε}))^{T/2} ≤ sinh(ε/2) * e^{Tε/4} / √T`. -/
theorem theoremD1_2_parity_fourier {T : ℕ} (hT : 1 ≤ T) {ε : ℝ} (hε : 0 < ε)
    (Z : PMF (Fin T → ℤ)) (hdp : IsStepShiftPureDP Z ε) :
    ∃ t : Fin T,
      |∫ z, paritySign (z t) ∂Z.toMeasure| ≤
        (Real.sinh (ε / 2) / Real.sqrt (T : ℝ)) * (2 / (1 + Real.exp (-ε))) ^ ((T : ℝ) / 2) ∧
      (Real.sinh (ε / 2) / Real.sqrt (T : ℝ)) * (2 / (1 + Real.exp (-ε))) ^ ((T : ℝ) / 2) ≤
        Real.sinh (ε / 2) * Real.exp ((T : ℝ) * ε / 4) / Real.sqrt (T : ℝ) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have h2T_pos : (0 : ℝ) < (2 : ℝ) ^ T := by positivity
  let W : PMF (Fin T → Bool) := Z.map toDiffBits
  let p : (Fin T → Bool) → ℝ := fun w => (W w).toReal
  have hp_nn : ∀ w, 0 ≤ p w := fun _ => ENNReal.toReal_nonneg
  have hp_sum : ∑ w : Fin T → Bool, p w = 1 := by
    have h1 := W.tsum_coe
    rw [tsum_fintype] at h1
    have htr := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_sum (fun w _ => PMF.apply_ne_top W w), ENNReal.toReal_one] at htr
    exact htr
  -- Step 1: DP ratio on adjacent hypercube vertices
  have hp_ratio : ∀ (k : Fin T) (w : Fin T → Bool), p w ≤ Real.exp ε * p (flipBit k w) := by
    intro k w
    have hpmf : W w ≤ ENNReal.ofReal (Real.exp ε) * W (flipBit k w) := by
      dsimp only [W]
      rw [PMF.map_apply, PMF.map_apply, ← ENNReal.tsum_mul_left]
      have hle :
          (∑' a : Fin T → ℤ, @ite ℝ≥0∞ (w = toDiffBits a) (Classical.propDecidable _) (Z a) 0) ≤
          ∑' z : Fin T → ℤ, ENNReal.ofReal (Real.exp ε) *
            @ite ℝ≥0∞ (flipBit k w = toDiffBits (stepShift k z)) (Classical.propDecidable _)
              (Z (stepShift k z)) 0 := by
        refine tsum_le_tsum fun z => ?_
        have hiff : w = toDiffBits z ↔ flipBit k w = toDiffBits (stepShift k z) := by
          rw [toDiffBits_stepShift]
          constructor
          · intro h; rw [h]
          · intro h; have := congrArg (flipBit k) h; simpa [flipBit_involutive] using this
        split_ifs with h1 h2
        · exact (hdp k z).1
        · exact absurd (hiff.mp h1) h2
        · exact zero_le
        · simp
      exact hle.trans_eq ((stepShiftEquiv k).tsum_eq
        (fun z => ENNReal.ofReal (Real.exp ε) *
          @ite ℝ≥0∞ (flipBit k w = toDiffBits z) (Classical.propDecidable _) (Z z) 0))
    have htop : ENNReal.ofReal (Real.exp ε) * W (flipBit k w) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top W _)
    have htr := ENNReal.toReal_mono htop hpmf
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg ε)] at htr
    exact htr
  -- Step 2: Pointwise upper bound `2^T * p w ≤ (2 / (1 + e^{-ε}))^T`
  have hp_hamming : ∀ (n : ℕ) (w w' : Fin T → Bool),
      (Finset.univ.filter fun k : Fin T => w k ≠ w' k).card = n →
      p w * Real.exp (-ε * (n : ℝ)) ≤ p w' := by
    intro n
    induction n with
    | zero =>
      intro w w' hcard
      have heq : w = w' := by
        funext k
        by_contra hne
        have hmem : k ∈ Finset.univ.filter fun j : Fin T => w j ≠ w' j := by simp [hne]
        rw [Finset.card_eq_zero.mp hcard] at hmem
        exact Finset.notMem_empty k hmem
      subst heq; simp
    | succ m ih =>
      intro w w' hcard
      have hne_empty : (Finset.univ.filter fun k : Fin T => w k ≠ w' k).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨k, hk⟩ := hne_empty
      have hwk : w k ≠ w' k := (Finset.mem_filter.mp hk).2
      let w₁ : Fin T → Bool := flipBit k w'
      have hw1k : w₁ k = w k := by
        dsimp only [w₁, flipBit]; rw [Function.update_self]
        cases hw : w k <;> cases hw' : w' k <;> simp_all
      have hfilt_eq : (Finset.univ.filter fun j : Fin T => w j ≠ w₁ j) =
          (Finset.univ.filter fun j : Fin T => w j ≠ w' j).erase k := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        by_cases hjk : j = k
        · subst hjk; simp [hw1k]
        · dsimp only [w₁, flipBit]; simp [hjk]
      have hcard1 : (Finset.univ.filter fun j : Fin T => w j ≠ w₁ j).card = m := by
        rw [hfilt_eq, Finset.card_erase_of_mem hk, hcard]; omega
      have hih := ih w w₁ hcard1
      have hstep : p w₁ * Real.exp (-ε) ≤ p w' := by
        have h1 := hp_ratio k w₁
        rw [show flipBit k w₁ = w' from flipBit_involutive k w'] at h1
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (-ε))
        have h3 : Real.exp ε * p w' * Real.exp (-ε) = p w' := by
          calc
            Real.exp ε * p w' * Real.exp (-ε)
              = (Real.exp ε * Real.exp (-ε)) * p w' := by ring
            _ = 1 * p w' := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
            _ = p w' := one_mul _
        linarith
      calc
        p w * Real.exp (-ε * ((m + 1 : ℕ) : ℝ))
          = (p w * Real.exp (-ε * (m : ℝ))) * Real.exp (-ε) := by
              rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, Real.exp_add]; ring
        _ ≤ p w₁ * Real.exp (-ε) := mul_le_mul_of_nonneg_right hih (Real.exp_nonneg (-ε))
        _ ≤ p w' := hstep
  let M : ℝ := (2 / (1 + Real.exp (-ε))) ^ T
  have hM_pos : 0 < M := by positivity
  have hf_le_M : ∀ w : Fin T → Bool, (2 : ℝ) ^ T * p w ≤ M := by
    intro w
    have hsum_le : p w * (1 + Real.exp (-ε)) ^ T ≤ 1 := by
      have hexp_sum :
          ∑ w' : Fin T → Bool, Real.exp (-ε * ((Finset.univ.filter fun k : Fin T => w k ≠ w' k).card : ℝ)) =
            (1 + Real.exp (-ε)) ^ T := by
        have hterm : ∀ w' : Fin T → Bool,
            Real.exp (-ε * ((Finset.univ.filter fun k : Fin T => w k ≠ w' k).card : ℝ)) =
              ∏ k : Fin T, (if w k = w' k then (1 : ℝ) else Real.exp (-ε)) := by
          intro w'
          rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const,
              ← Real.exp_natCast_mul]
          congr 1
          have hfilt : (Finset.univ.filter fun k : Fin T => ¬ w k = w' k) =
              (Finset.univ.filter fun k : Fin T => w k ≠ w' k) := rfl
          rw [hfilt]; ring
        simp_rw [hterm]
        rw [← Fintype.prod_sum (fun (k : Fin T) (b : Bool) =>
            if w k = b then (1 : ℝ) else Real.exp (-ε))]
        have hfac : ∀ k : Fin T, (∑ b : Bool, if w k = b then (1 : ℝ) else Real.exp (-ε)) =
            1 + Real.exp (-ε) := fun k => by
          cases w k <;> simp [add_comm]
        simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← hexp_sum, Finset.mul_sum, ← hp_sum]
      exact Finset.sum_le_sum fun w' _ => hp_hamming _ w w' rfl
    have hdenom_pos : 0 < (1 + Real.exp (-ε)) ^ T := by positivity
    have hdiv : p w ≤ 1 / (1 + Real.exp (-ε)) ^ T :=
      (le_div_iff₀ hdenom_pos).mpr hsum_le
    dsimp only [M]
    rw [div_pow]
    calc
      (2 : ℝ) ^ T * p w
        ≤ (2 : ℝ) ^ T * (1 / (1 + Real.exp (-ε)) ^ T) := mul_le_mul_of_nonneg_left hdiv h2T_pos.le
      _ = (2 : ℝ) ^ T / (1 + Real.exp (-ε)) ^ T := by ring
  -- Step 3: Dirichlet energy bound at coordinate `i0 = 0`
  let i0 : Fin T := ⟨0, hT⟩
  let f : (Fin T → Bool) → ℝ := fun w => (2 : ℝ) ^ T * p w
  let g : (Fin T → Bool) → ℝ := fun w => (f w - f (flipBit i0 w)) / 2
  have hg_sq_sum :
      (1 / (2 : ℝ) ^ T) * ∑ w : Fin T → Bool, g w ^ 2 ≤ Real.sinh (ε / 2) ^ 2 * M := by
    have hpoint : ∀ w : Fin T → Bool, g w ^ 2 ≤ Real.sinh (ε / 2) ^ 2 * M * f w := by
      intro w
      have h1 : f w ≤ Real.exp ε * f (flipBit i0 w) := by
        dsimp only [f]
        calc
          (2 : ℝ) ^ T * p w ≤ (2 : ℝ) ^ T * (Real.exp ε * p (flipBit i0 w)) :=
            mul_le_mul_of_nonneg_left (hp_ratio i0 w) h2T_pos.le
          _ = Real.exp ε * ((2 : ℝ) ^ T * p (flipBit i0 w)) := by ring
      have h2 : f (flipBit i0 w) ≤ Real.exp ε * f w := by
        have hratio' := hp_ratio i0 (flipBit i0 w)
        rw [flipBit_involutive] at hratio'
        dsimp only [f]
        calc
          (2 : ℝ) ^ T * p (flipBit i0 w) ≤ (2 : ℝ) ^ T * (Real.exp ε * p w) :=
            mul_le_mul_of_nonneg_left hratio' h2T_pos.le
          _ = Real.exp ε * ((2 : ℝ) ^ T * p w) := by ring
      have hsq := sq_sub_le_four_sinh_sq_mul h1 h2
      have hbound_b : f (flipBit i0 w) ≤ M := hf_le_M (flipBit i0 w)
      have hprod : f w * f (flipBit i0 w) ≤ M * f w := by
        calc
          f w * f (flipBit i0 w) ≤ f w * M :=
            mul_le_mul_of_nonneg_left hbound_b (mul_nonneg h2T_pos.le (hp_nn w))
          _ = M * f w := mul_comm _ _
      dsimp only [g]
      have hg4 : ((f w - f (flipBit i0 w)) / 2) ^ 2 = (f w - f (flipBit i0 w)) ^ 2 / 4 := by ring
      rw [hg4, div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
      calc
        (f w - f (flipBit i0 w)) ^ 2
          ≤ 4 * Real.sinh (ε / 2) ^ 2 * (f w * f (flipBit i0 w)) := hsq
        _ ≤ 4 * Real.sinh (ε / 2) ^ 2 * (M * f w) :=
            mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = Real.sinh (ε / 2) ^ 2 * M * f w * 4 := by ring
    have hf_sum : ∑ w : Fin T → Bool, f w = (2 : ℝ) ^ T := by
      dsimp only [f]; rw [← Finset.mul_sum, hp_sum, mul_one]
    calc
      (1 / (2 : ℝ) ^ T) * ∑ w : Fin T → Bool, g w ^ 2
        ≤ (1 / (2 : ℝ) ^ T) * ∑ w : Fin T → Bool, (Real.sinh (ε / 2) ^ 2 * M * f w) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => hpoint w) (by positivity)
      _ = (1 / (2 : ℝ) ^ T) * (Real.sinh (ε / 2) ^ 2 * M * ∑ w : Fin T → Bool, f w) := by
          rw [← Finset.mul_sum]
      _ = Real.sinh (ε / 2) ^ 2 * M := by rw [hf_sum]; field_simp [h2T_pos.ne']
  -- Step 4: Fourier coefficients & Bessel inequality over the `T` prefix-parity characters
  let c : Fin T → ℝ := fun t => ∫ z, paritySign (z t) ∂Z.toMeasure
  have hc_eq : ∀ t : Fin T, c t = (1 / (2 : ℝ) ^ T) * ∑ w : Fin T → Bool, g w * prefixChar t w := by
    intro t
    have hct_p : c t = ∑ w : Fin T → Bool, p w * prefixChar t w := by
      dsimp only [c, p, W]
      have h1 : (fun z : Fin T → ℤ => paritySign (z t)) = fun z => prefixChar t (toDiffBits z) :=
        funext fun z => paritySign_eq_prefixChar_toDiffBits z t
      rw [h1]
      have hmap : ∫ w, prefixChar t w ∂(Z.map toDiffBits).toMeasure =
          ∫ z, prefixChar t (toDiffBits z) ∂Z.toMeasure := by
        rw [← PMF.toMeasure_map _ _ Measurable.of_discrete]
        exact integral_map Measurable.of_discrete.aemeasurable
          Measurable.of_discrete.aestronglyMeasurable
      rw [← hmap, PMF.integral_eq_sum]
      simp_rw [smul_eq_mul]
    have hchar_flip : ∀ w : Fin T → Bool, prefixChar t (flipBit i0 w) = -prefixChar t w := by
      intro w
      have hi0_mem : i0 ∈ Finset.univ.filter (fun j : Fin T => j ≤ t) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, i0, Fin.le_def]
        exact Nat.zero_le _
      unfold prefixChar
      rw [← Finset.mul_prod_erase _ _ hi0_mem, ← Finset.mul_prod_erase _ _ hi0_mem]
      have hhead : boolSign (flipBit i0 w i0) = -boolSign (w i0) := by
        unfold flipBit boolSign; simp only [Function.update_self]; cases w i0 <;> norm_num
      have htail :
          ∏ j ∈ (Finset.univ.filter (fun j : Fin T => j ≤ t)).erase i0, boolSign (flipBit i0 w j) =
          ∏ j ∈ (Finset.univ.filter (fun j : Fin T => j ≤ t)).erase i0, boolSign (w j) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        unfold flipBit
        rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
      rw [hhead, htail]; ring
    let eFlip : (Fin T → Bool) ≃ (Fin T → Bool) :=
      { toFun := flipBit i0, invFun := flipBit i0,
        left_inv := flipBit_involutive i0, right_inv := flipBit_involutive i0 }
    have hsum_flip :
        ∑ w : Fin T → Bool, f (flipBit i0 w) * prefixChar t w =
          -(∑ w : Fin T → Bool, f w * prefixChar t w) := by
      calc
        ∑ w : Fin T → Bool, f (flipBit i0 w) * prefixChar t w
          = ∑ w : Fin T → Bool, f (flipBit i0 (flipBit i0 w)) * prefixChar t (flipBit i0 w) :=
              (Equiv.sum_comp eFlip (fun w => f (flipBit i0 w) * prefixChar t w)).symm
        _ = ∑ w : Fin T → Bool, -(f w * prefixChar t w) := by
              refine Finset.sum_congr rfl fun w _ => ?_
              rw [flipBit_involutive, hchar_flip w]; ring
        _ = -(∑ w : Fin T → Bool, f w * prefixChar t w) :=
              Finset.sum_neg_distrib (f := fun w => f w * prefixChar t w)
    have hg_sum : ∑ w : Fin T → Bool, g w * prefixChar t w =
        ∑ w : Fin T → Bool, f w * prefixChar t w := by
      have hdecomp : ∀ w : Fin T → Bool,
          g w * prefixChar t w =
            (f w * prefixChar t w - f (flipBit i0 w) * prefixChar t w) / 2 := fun w => by
        dsimp only [g]; ring
      simp_rw [hdecomp, ← Finset.sum_div, Finset.sum_sub_distrib, hsum_flip]
      ring
    rw [hg_sum, hct_p]
    dsimp only [f]
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    field_simp [h2T_pos.ne']
  have hbessel : ∑ t : Fin T, c t ^ 2 ≤ (1 / (2 : ℝ) ^ T) * ∑ w : Fin T → Bool, g w ^ 2 := by
    have hnn : 0 ≤ (1 / (2 : ℝ) ^ T) *
        ∑ w : Fin T → Bool, (g w - ∑ t : Fin T, c t * prefixChar t w) ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ => sq_nonneg _)
    have hexpand :
        (1 / (2 : ℝ) ^ T) * ∑ w : Fin T → Bool, (g w - ∑ t : Fin T, c t * prefixChar t w) ^ 2 =
          (1 / (2 : ℝ) ^ T) * ∑ w : Fin T → Bool, g w ^ 2 - ∑ t : Fin T, c t ^ 2 := by
      have hsq : ∀ w : Fin T → Bool,
          (g w - ∑ t : Fin T, c t * prefixChar t w) ^ 2 =
            g w ^ 2 - 2 * ∑ t : Fin T, c t * (g w * prefixChar t w) +
              ∑ t₁ : Fin T, ∑ t₂ : Fin T, (c t₁ * c t₂) * (prefixChar t₁ w * prefixChar t₂ w) := by
        intro w
        have h1 : (∑ t : Fin T, c t * prefixChar t w) ^ 2 =
            ∑ t₁ : Fin T, ∑ t₂ : Fin T, (c t₁ * c t₂) * (prefixChar t₁ w * prefixChar t₂ w) := by
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun t₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t₂ _ => by ring
        have h2 : 2 * g w * (∑ t : Fin T, c t * prefixChar t w) =
            2 * ∑ t : Fin T, c t * (g w * prefixChar t w) := by
          rw [mul_assoc, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun t _ => by ring
        linarith [sub_sq (g w) (∑ t : Fin T, c t * prefixChar t w)]
      simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hcross :
          (1 / (2 : ℝ) ^ T) * (2 * ∑ w : Fin T → Bool, ∑ t : Fin T, c t * (g w * prefixChar t w)) =
            2 * ∑ t : Fin T, c t ^ 2 := by
        rw [Finset.sum_comm]
        have hinner : ∀ t : Fin T,
            ∑ w : Fin T → Bool, c t * (g w * prefixChar t w) =
              c t * ((2 : ℝ) ^ T * c t) := by
          intro t
          rw [← Finset.mul_sum]
          congr 1
          have hct := hc_eq t
          field_simp [h2T_pos.ne'] at hct ⊢
          linarith
        simp_rw [hinner]
        have : ∑ t : Fin T, c t * ((2 : ℝ) ^ T * c t) = (2 : ℝ) ^ T * ∑ t : Fin T, c t ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
        rw [this]; field_simp [h2T_pos.ne']
      have hquad :
          (1 / (2 : ℝ) ^ T) *
              ∑ w : Fin T → Bool, ∑ t₁ : Fin T, ∑ t₂ : Fin T,
                (c t₁ * c t₂) * (prefixChar t₁ w * prefixChar t₂ w) =
            ∑ t : Fin T, c t ^ 2 := by
        rw [Finset.sum_comm]
        have hinner1 : ∀ t₁ : Fin T,
            ∑ w : Fin T → Bool, ∑ t₂ : Fin T,
                (c t₁ * c t₂) * (prefixChar t₁ w * prefixChar t₂ w) =
              (2 : ℝ) ^ T * c t₁ ^ 2 := by
          intro t₁
          rw [Finset.sum_comm]
          have hinner2 : ∀ t₂ : Fin T,
              ∑ w : Fin T → Bool, (c t₁ * c t₂) * (prefixChar t₁ w * prefixChar t₂ w) =
                if t₁ = t₂ then (2 : ℝ) ^ T * c t₁ ^ 2 else 0 := by
            intro t₂
            rw [← Finset.mul_sum, sum_prefixChar_mul t₁ t₂]
            split_ifs with heq
            · subst heq; ring
            · ring
          simp only [hinner2, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        simp_rw [hinner1, ← Finset.mul_sum]
        field_simp [h2T_pos.ne']
      rw [mul_add, mul_sub, hcross, hquad]; ring
    linarith
  have hsum_bound : ∑ t : Fin T, c t ^ 2 ≤ Real.sinh (ε / 2) ^ 2 * M :=
    hbessel.trans hg_sq_sum
  -- Step 5: Pigeonhole minimum over `t : Fin T`
  have hne : (Finset.univ : Finset (Fin T)).Nonempty := ⟨i0, Finset.mem_univ i0⟩
  have havg : ∑ t ∈ (Finset.univ : Finset (Fin T)), c t ^ 2 ≤
      ∑ _t ∈ (Finset.univ : Finset (Fin T)), (Real.sinh (ε / 2) ^ 2 * M / (T : ℝ)) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ hT_pos.ne']
    exact hsum_bound
  obtain ⟨t, -, ht⟩ := Finset.exists_le_of_sum_le hne havg
  have hsinh_nn : 0 ≤ Real.sinh (ε / 2) := by
    rw [Real.sinh_eq]
    have h1 : Real.exp (-(ε / 2)) ≤ Real.exp (ε / 2) := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hM_sqrt : Real.sqrt M = (2 / (1 + Real.exp (-ε))) ^ ((T : ℝ) / 2) := by
    dsimp only [M]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  have hbound1 : |c t| ≤
      (Real.sinh (ε / 2) / Real.sqrt (T : ℝ)) * (2 / (1 + Real.exp (-ε))) ^ ((T : ℝ) / 2) := by
    have h1 : |c t| = Real.sqrt (c t ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    rw [h1]
    calc
      Real.sqrt (c t ^ 2)
        ≤ Real.sqrt (Real.sinh (ε / 2) ^ 2 * M / (T : ℝ)) := Real.sqrt_le_sqrt ht
      _ = Real.sqrt (Real.sinh (ε / 2) ^ 2) * Real.sqrt M / Real.sqrt (T : ℝ) := by
            rw [Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg _)]
      _ = Real.sinh (ε / 2) * (2 / (1 + Real.exp (-ε))) ^ ((T : ℝ) / 2) / Real.sqrt (T : ℝ) := by
            rw [Real.sqrt_sq hsinh_nn, hM_sqrt]
      _ = (Real.sinh (ε / 2) / Real.sqrt (T : ℝ)) * (2 / (1 + Real.exp (-ε))) ^ ((T : ℝ) / 2) := by
            ring
  have hbase_le : 2 / (1 + Real.exp (-ε)) ≤ Real.exp (ε / 2) := by
    rw [div_le_iff₀ (by positivity)]
    have hsq : 0 ≤ (Real.exp (ε / 4) - Real.exp (-(ε / 4))) ^ 2 := sq_nonneg _
    have hp : Real.exp (ε / 4) ^ 2 = Real.exp (ε / 2) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hm : Real.exp (-(ε / 4)) ^ 2 = Real.exp (-(ε / 2)) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hpm : Real.exp (ε / 4) * Real.exp (-(ε / 4)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hmul : Real.exp (ε / 2) * Real.exp (-ε) = Real.exp (-(ε / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    nlinarith
  have hbound2 :
      (Real.sinh (ε / 2) / Real.sqrt (T : ℝ)) * (2 / (1 + Real.exp (-ε))) ^ ((T : ℝ) / 2) ≤
        Real.sinh (ε / 2) * Real.exp ((T : ℝ) * ε / 4) / Real.sqrt (T : ℝ) := by
    have hpow : (2 / (1 + Real.exp (-ε))) ^ ((T : ℝ) / 2) ≤ Real.exp ((T : ℝ) * ε / 4) := by
      calc
        (2 / (1 + Real.exp (-ε))) ^ ((T : ℝ) / 2)
          ≤ (Real.exp (ε / 2)) ^ ((T : ℝ) / 2) :=
            Real.rpow_le_rpow (by positivity) hbase_le (by positivity)
        _ = Real.exp ((ε / 2) * ((T : ℝ) / 2)) := (Real.exp_mul _ _).symm
        _ = Real.exp ((T : ℝ) * ε / 4) := by congr 1; ring
    calc
      (Real.sinh (ε / 2) / Real.sqrt (T : ℝ)) * (2 / (1 + Real.exp (-ε))) ^ ((T : ℝ) / 2)
        ≤ (Real.sinh (ε / 2) / Real.sqrt (T : ℝ)) * Real.exp ((T : ℝ) * ε / 4) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = Real.sinh (ε / 2) * Real.exp ((T : ℝ) * ε / 4) / Real.sqrt (T : ℝ) := by ring
  exact ⟨t, hbound1, hbound2⟩

private lemma hasDerivAt_sinh_local (x : ℝ) : HasDerivAt Real.sinh (Real.cosh x) x := by
  have h1 : HasDerivAt (fun t : ℝ => (Real.exp t - Real.exp (-t)) / 2)
      ((Real.exp x - Real.exp (-x) * (-1)) / 2) x :=
    ((Real.hasDerivAt_exp x).sub ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x))).div_const 2
  have hfn : (fun t : ℝ => (Real.exp t - Real.exp (-t)) / 2) = Real.sinh := by
    funext t; exact (Real.sinh_eq t).symm
  rw [hfn] at h1
  convert h1 using 1
  rw [Real.cosh_eq]; ring

private lemma hasDerivAt_cosh_local (x : ℝ) : HasDerivAt Real.cosh (Real.sinh x) x := by
  have h1 : HasDerivAt (fun t : ℝ => (Real.exp t + Real.exp (-t)) / 2)
      ((Real.exp x + Real.exp (-x) * (-1)) / 2) x :=
    ((Real.hasDerivAt_exp x).add ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x))).div_const 2
  have hfn : (fun t : ℝ => (Real.exp t + Real.exp (-t)) / 2) = Real.cosh := by
    funext t; exact (Real.cosh_eq t).symm
  rw [hfn] at h1
  convert h1 using 1
  rw [Real.sinh_eq]; ring

private lemma sinh_half_mul_le {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    Real.sinh (ε / 2) ≤ ε * Real.sinh (1 / 2) := by
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) Real.sinh := by
    refine convexOn_of_deriv2_nonneg (convex_Ici 0) ?_ ?_ ?_ ?_
    · exact (continuous_iff_continuousAt.mpr fun x => (hasDerivAt_sinh_local x).continuousAt).continuousOn
    · intro x _; exact (hasDerivAt_sinh_local x).differentiableAt.differentiableWithinAt
    · intro x _
      have hd : deriv Real.sinh = Real.cosh := funext fun t => (hasDerivAt_sinh_local t).deriv
      rw [hd]
      exact (hasDerivAt_cosh_local x).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
      have hd1 : deriv Real.sinh = Real.cosh := funext fun t => (hasDerivAt_sinh_local t).deriv
      have hd2 : deriv (deriv Real.sinh) x = Real.sinh x := by
        rw [hd1]; exact (hasDerivAt_cosh_local x).deriv
      change 0 ≤ deriv (deriv Real.sinh) x
      rw [hd2, Real.sinh_eq]
      have hle : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
      linarith
  have hpt := hconv.2 (show (0 : ℝ) ∈ Set.Ici (0 : ℝ) by norm_num)
    (show (1 / 2 : ℝ) ∈ Set.Ici (0 : ℝ) by norm_num) (show 0 ≤ 1 - ε by linarith) hε0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.sinh_zero] at hpt
  simpa [div_eq_mul_inv] using hpt

/-- **Corollary D.2 (`cor:app-trunc-parity` — Unconditional `< 0.86 ε^(3/2)` Truncation Bound):**
For every `ε ∈ (0, 1]`, every `T ≥ 1 / ε` (with no upper bound on `T ε`), and any `Z : PMF (Fin T → ℤ)`
satisfying `IsStepShiftPureDP Z ε`, there exists `t : Fin T` such that
`|E[(-1)^{Z_t}]| ≤ sinh(1/2) * exp(1/2) * ε^(3/2) < 0.86 * ε^(3/2)`. -/
theorem corollaryD2_unconditional_parity {T : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hT : 1 / ε ≤ (T : ℝ))
    (Z : PMF (Fin T → ℤ)) (hdp : IsStepShiftPureDP Z ε) :
    ∃ t : Fin T,
      |∫ z, paritySign (z t) ∂Z.toMeasure| ≤
        Real.sinh (1 / 2) * Real.exp (1 / 2) * ε ^ ((3 : ℝ) / 2) ∧
      Real.sinh (1 / 2) * Real.exp (1 / 2) * ε ^ ((3 : ℝ) / 2) <
        (0.86 : ℝ) * ε ^ ((3 : ℝ) / 2) := by
  let T₀ : ℕ := Nat.ceil (1 / ε)
  have hT₀_pos : 1 ≤ T₀ := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have h1 : 1 / ε ≤ (T₀ : ℝ) := Nat.le_ceil (1 / ε)
    rw [h0, Nat.cast_zero] at h1
    have hpos : (0 : ℝ) < 1 / ε := by positivity
    linarith)
  have hT₀_le_T : T₀ ≤ T := Nat.ceil_le.mpr hT
  have hT₀_ge : 1 / ε ≤ (T₀ : ℝ) := Nat.le_ceil (1 / ε)
  have hT₀_lt : (T₀ : ℝ) < 1 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
  have hT₀_ε : (T₀ : ℝ) * ε ≤ 2 := by
    have h1 : (T₀ : ℝ) * ε ≤ (1 / ε + 1) * ε := mul_le_mul_of_nonneg_right hT₀_lt.le hε0.le
    have h2 : (1 / ε + 1) * ε = 1 + ε := by field_simp [hε0.ne']
    linarith
  let proj : (Fin T → ℤ) → (Fin T₀ → ℤ) := fun z t => z ⟨t.val, lt_of_lt_of_le t.isLt hT₀_le_T⟩
  let Z₀ : PMF (Fin T₀ → ℤ) := Z.map proj
  have hdp₀ : IsStepShiftPureDP Z₀ ε := by
    intro k₀ w
    let k : Fin T := ⟨k₀.val, lt_of_lt_of_le k₀.isLt hT₀_le_T⟩
    have hproj_shift : ∀ z : Fin T → ℤ, proj (stepShift k z) = stepShift k₀ (proj z) := by
      intro z; funext t
      dsimp only [proj, stepShift, k]
      congr 1
    constructor
    · dsimp only [Z₀]
      rw [PMF.map_apply, PMF.map_apply, ← ENNReal.tsum_mul_left]
      have hle :
          (∑' a : Fin T → ℤ, @ite ℝ≥0∞ (w = proj a) (Classical.propDecidable _) (Z a) 0) ≤
          ∑' z : Fin T → ℤ, ENNReal.ofReal (Real.exp ε) *
            @ite ℝ≥0∞ (stepShift k₀ w = proj (stepShift k z)) (Classical.propDecidable _)
              (Z (stepShift k z)) 0 := by
        refine tsum_le_tsum fun z => ?_
        have hiff : w = proj z ↔ stepShift k₀ w = proj (stepShift k z) := by
          rw [hproj_shift]
          exact ⟨fun h => by rw [h], fun h => (stepShiftEquiv k₀).injective h⟩
        split_ifs with h1 h2
        · exact (hdp k z).1
        · exact absurd (hiff.mp h1) h2
        · exact zero_le
        · simp
      exact hle.trans_eq ((stepShiftEquiv k).tsum_eq
        (fun z => ENNReal.ofReal (Real.exp ε) *
          @ite ℝ≥0∞ (stepShift k₀ w = proj z) (Classical.propDecidable _) (Z z) 0))
    · dsimp only [Z₀]
      rw [PMF.map_apply, PMF.map_apply, ← ENNReal.tsum_mul_left]
      have heq :
          (∑' a : Fin T → ℤ, @ite ℝ≥0∞ (stepShift k₀ w = proj a) (Classical.propDecidable _) (Z a) 0) =
          ∑' z : Fin T → ℤ,
            @ite ℝ≥0∞ (stepShift k₀ w = proj (stepShift k z)) (Classical.propDecidable _)
              (Z (stepShift k z)) 0 :=
        ((stepShiftEquiv k).tsum_eq
          (fun z => @ite ℝ≥0∞ (stepShift k₀ w = proj z) (Classical.propDecidable _) (Z z) 0)).symm
      rw [heq]
      refine tsum_le_tsum fun z => ?_
      have hiff : w = proj z ↔ stepShift k₀ w = proj (stepShift k z) := by
        rw [hproj_shift]
        exact ⟨fun h => by rw [h], fun h => (stepShiftEquiv k₀).injective h⟩
      split_ifs with h1 h2
      · exact (hdp k z).2
      · exact absurd (hiff.mpr h1) h2
      · exact zero_le
      · simp
  obtain ⟨t₀, h1, h2⟩ := theoremD1_2_parity_fourier hT₀_pos hε0 Z₀ hdp₀
  let t : Fin T := ⟨t₀.val, lt_of_lt_of_le t₀.isLt hT₀_le_T⟩
  have hint_eq : ∫ z, paritySign (z t) ∂Z.toMeasure = ∫ z, paritySign (z t₀) ∂Z₀.toMeasure := by
    dsimp only [Z₀]
    rw [← PMF.toMeasure_map _ _ Measurable.of_discrete]
    have hcomp : (fun z : Fin T → ℤ => paritySign (z t)) = fun z => paritySign (proj z t₀) := rfl
    rw [hcomp]
    exact (integral_map (f := fun w : Fin T₀ → ℤ => paritySign (w t₀))
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable).symm
  have hsinh_le : Real.sinh (ε / 2) ≤ ε * Real.sinh (1 / 2) := sinh_half_mul_le hε0.le hε1
  have hexp_le : Real.exp ((T₀ : ℝ) * ε / 4) ≤ Real.exp (1 / 2) :=
    Real.exp_le_exp.mpr (by linarith)
  have hinv_sqrt : 1 / Real.sqrt (T₀ : ℝ) ≤ Real.sqrt ε := by
    have hsqrt_ge : 1 / Real.sqrt ε ≤ Real.sqrt (T₀ : ℝ) := by
      rw [← Real.sqrt_one, ← Real.sqrt_div zero_le_one]
      exact Real.sqrt_le_sqrt hT₀_ge
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (by exact_mod_cast hT₀_pos))]
    have hmul := mul_le_mul_of_nonneg_left hsqrt_ge (Real.sqrt_nonneg ε)
    rw [mul_one_div_cancel (Real.sqrt_pos.mpr hε0).ne'] at hmul
    linarith
  have hε32 : ε * Real.sqrt ε = ε ^ ((3 : ℝ) / 2) := by
    calc
      ε * Real.sqrt ε
        = ε ^ (1 : ℝ) * ε ^ ((1 : ℝ) / 2) := by rw [Real.rpow_one, Real.sqrt_eq_rpow]
      _ = ε ^ ((1 : ℝ) + (1 : ℝ) / 2) := (Real.rpow_add hε0 _ _).symm
      _ = ε ^ ((3 : ℝ) / 2) := by norm_num
  have hsinh12_nn : 0 ≤ Real.sinh (1 / 2) := by
    rw [Real.sinh_eq]
    linarith [Real.exp_le_exp.mpr (show -(1 / 2 : ℝ) ≤ 1 / 2 by norm_num)]
  have hmain : |∫ z, paritySign (z t) ∂Z.toMeasure| ≤
      Real.sinh (1 / 2) * Real.exp (1 / 2) * ε ^ ((3 : ℝ) / 2) := by
    rw [hint_eq]
    refine (h1.trans h2).trans ?_
    have hsinh0 : 0 ≤ Real.sinh (ε / 2) := by
      rw [Real.sinh_eq]; linarith [Real.exp_le_exp.mpr (show -(ε / 2) ≤ ε / 2 by linarith)]
    calc
      Real.sinh (ε / 2) * Real.exp ((T₀ : ℝ) * ε / 4) / Real.sqrt (T₀ : ℝ)
        = (Real.sinh (ε / 2) * Real.exp ((T₀ : ℝ) * ε / 4)) * (1 / Real.sqrt (T₀ : ℝ)) := by ring
      _ ≤ (ε * Real.sinh (1 / 2) * Real.exp (1 / 2)) * Real.sqrt ε := by
            refine mul_le_mul
              (mul_le_mul hsinh_le hexp_le (Real.exp_nonneg _) (mul_nonneg hε0.le hsinh12_nn))
              hinv_sqrt (by positivity)
              (mul_nonneg (mul_nonneg hε0.le hsinh12_nn) (Real.exp_nonneg _))
      _ = Real.sinh (1 / 2) * Real.exp (1 / 2) * (ε * Real.sqrt ε) := by ring
      _ = Real.sinh (1 / 2) * Real.exp (1 / 2) * ε ^ ((3 : ℝ) / 2) := by rw [hε32]
  have hconst_lt : Real.sinh (1 / 2) * Real.exp (1 / 2) < 0.86 := by
    have hident : Real.sinh (1 / 2) * Real.exp (1 / 2) = (Real.exp 1 - 1) / 2 := by
      rw [Real.sinh_eq]
      have h1 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      have h2 : Real.exp (-(1 / 2 : ℝ)) * Real.exp (1 / 2) = 1 := by
        rw [← Real.exp_add]; norm_num
      linarith
    rw [hident]
    linarith [Real.exp_one_lt_d9]
  exact ⟨t, hmain, mul_lt_mul_of_pos_right hconst_lt (Real.rpow_pos_of_pos hε0 _)⟩

/-! #### Section 6.4: Non-Vacuity, Negative-Control, and Satisfiability Witnesses -/

/-- Negative-control witness (P0-1): the zero measure never satisfies `ProbPureDP` on any nonempty
input domain, demonstrating that `ProbPureDP` rules out the zero-measure vacuity of raw `PureDP`. -/
theorem zero_measure_not_probPureDP {α β : Type*} [Nonempty α] [MeasurableSpace β]
    (Adj : α → α → Prop) (ε : ℝ) :
    ¬ ProbPureDP (fun _ : α => (0 : Measure β)) Adj ε := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty α›
  have hprob : IsProbabilityMeasure (0 : Measure β) := h.1 x
  have h1 : (0 : Measure β) Set.univ = 1 := hprob.measure_univ
  simp at h1

/-- Strict-mode privacy witness (P1-2): for `strictOnly = true`, a mechanism that outputs
`Measure.dirac 0` on all strict streams and `Measure.dirac 1` on non-strict streams satisfies
`ProbApproxDP M (ValidEventAddRemoveAdj true) ε δ` for all `ε, δ ≥ 0`, even though it violates
unrestricted `EventAddRemoveAdj` on non-strict streams. -/
theorem strictOnly_nonStrict_ignored_witness {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    ∃ M : TurnstileStream Unit 1 → Measure (Fin 1 → ℝ),
      ProbApproxDP M (ValidEventAddRemoveAdj true) ε δ ∧
      (∀ δ' < 1, ¬ ProbApproxDP M EventAddRemoveAdj ε δ') := by
  classical
  let M : TurnstileStream Unit 1 → Measure (Fin 1 → ℝ) := fun x =>
    if IsStrictTurnstile x then Measure.dirac (fun _ => 0) else Measure.dirac (fun _ => 1)
  refine ⟨M, ?_, ?_⟩
  · refine ⟨fun x => by dsimp only [M]; split_ifs <;> infer_instance, hε, hδ, fun x y hxy E _ => ?_⟩
    have hx : IsStrictTurnstile x := hxy.2.1
    have hy : IsStrictTurnstile y := hxy.2.2
    simp only [M, hx, hy, ↓reduceIte]
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp ε) := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hε)
    calc
      Measure.dirac (fun _ : Fin 1 => (0 : ℝ)) E
        = 1 * Measure.dirac (fun _ : Fin 1 => (0 : ℝ)) E := (one_mul _).symm
      _ ≤ ENNReal.ofReal (Real.exp ε) * Measure.dirac (fun _ : Fin 1 => (0 : ℝ)) E := by gcongr
      _ ≤ ENNReal.ofReal (Real.exp ε) * Measure.dirac (fun _ : Fin 1 => (0 : ℝ)) E +
            ENNReal.ofReal δ := le_self_add
  · intro δ' hδ' hdp
    let xStrict : TurnstileStream Unit 1 := fun _ => .noop
    let xNonStrict : TurnstileStream Unit 1 := fun _ => .delete ()
    have hxS : IsStrictTurnstile xStrict := fun t u => by simp [xStrict, mult, deltaEvent]
    have hxN : ¬ IsStrictTurnstile xNonStrict := by
      intro h
      have h1 := h 1 ()
      simp [xNonStrict, mult, deltaEvent] at h1
    have hadj : EventAddRemoveAdj xNonStrict xStrict :=
      Or.inr ⟨⟨0, by omega⟩, fun t ht => absurd (Fin.ext (by omega)) ht, Or.inr rfl⟩
    let E : Set (Fin 1 → ℝ) := {f | f ⟨0, by omega⟩ = 1}
    have hE : MeasurableSet E := measurableSet_eq_fun (measurable_pi_apply _) measurable_const
    have hbound := hdp.2.2.2 xNonStrict xStrict hadj E hE
    simp only [M, hxN, hxS, ↓reduceIte] at hbound
    have hL : Measure.dirac (fun _ : Fin 1 => (1 : ℝ)) E = 1 := by
      rw [Measure.dirac_apply' _ hE]; simp [E]
    have hR : Measure.dirac (fun _ : Fin 1 => (0 : ℝ)) E = 0 := by
      rw [Measure.dirac_apply' _ hE]; simp [E]
    rw [hL, hR, mul_zero, zero_add] at hbound
    have h1lt : ENNReal.ofReal δ' < 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr hδ'
    exact not_le_of_gt h1lt hbound

/-- Non-degeneracy witness for Theorem 2: `CoreAdmitsPolySavings strictOnly mode 1` is false for
every turnstile model `strictOnly` and presence semantics `mode`. -/
theorem not_coreAdmitsPolySavings_one (strictOnly : Bool) (mode : PresenceMode) :
    ¬ CoreAdmitsPolySavings strictOnly mode 1 := by
  rintro ⟨_, hcore⟩
  obtain ⟨C, hC0, hM⟩ := hcore (1 / 4) (1 / 10) 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let T : ℕ := max 10 (Nat.ceil ((4 * C + 1) ^ (3 : ℕ)))
  have hT2 : 2 ≤ T := le_trans (by norm_num) (le_max_left _ _)
  have hT10 : 10 ≤ T := le_max_left _ _
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
  have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (show 1 ≤ T by omega)
  obtain ⟨M, _, hMdp, hMerr⟩ := hM T hT2
  let n : ℕ := Nat.ceil ((T : ℝ) ^ ((1 : ℝ) / 3))
  have hn_pos : 0 < n := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hT_pos _)
  let u0 : Fin n := ⟨0, hn_pos⟩
  let x0 : TurnstileStream (Fin n) T := fun _ => .noop
  let x1 : TurnstileStream (Fin n) T := fun t => if t.val = 0 then .insert u0 else .noop
  have hx0_strict : IsStrictTurnstile x0 := fun t u => by simp [x0, mult, deltaEvent]
  have hx1_strict : IsStrictTurnstile x1 := fun t u => by
    unfold mult
    refine Finset.sum_nonneg fun s _ => ?_
    split_ifs with hs
    · dsimp only [x1]; split_ifs <;> simp [deltaEvent]
      split_ifs <;> norm_num
    · exact le_rfl
  have hv0 : ValidStream strictOnly x0 := by cases strictOnly <;> simp [ValidStream, hx0_strict]
  have hv1 : ValidStream strictOnly x1 := by cases strictOnly <;> simp [ValidStream, hx1_strict]
  have hadj : ValidEventAddRemoveAdj strictOnly x0 x1 := by
    refine ⟨Or.inr ⟨⟨0, by omega⟩, fun t ht => ?_, Or.inl rfl⟩, hv0, hv1⟩
    have ht0 : t.val ≠ 0 := fun h => ht (Fin.ext h)
    simp [x0, x1, ht0]
  have hα_lt : C * (T : ℝ) ^ ((1 : ℝ) / 3 - 1) < 1 / 4 := by
    have hceil : (4 * C + 1) ^ (3 : ℕ) ≤ (T : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 10 _))
    have hT13 : 4 * C + 1 ≤ (T : ℝ) ^ ((1 : ℝ) / 3) := by
      have h1 : ((4 * C + 1) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) ≤ (T : ℝ) ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow (by positivity) hceil (by norm_num)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
      simpa using h1
    have hT23 : 4 * C + 1 ≤ (T : ℝ) ^ ((2 : ℝ) / 3) :=
      hT13.trans (Real.rpow_le_rpow_of_exponent_le hT_ge1 (by norm_num))
    have hpow : (T : ℝ) ^ ((1 : ℝ) / 3 - 1) = ((T : ℝ) ^ ((2 : ℝ) / 3))⁻¹ := by
      rw [← Real.rpow_neg hT_pos.le]; congr 1; ring
    rw [hpow, ← div_eq_mul_inv, div_lt_iff₀ (Real.rpow_pos_of_pos hT_pos _)]
    linarith
  have hd0 : distinctCount mode x0 1 = 0 := by
    have hmult0 : ∀ u : Fin n, mult x0 1 u = 0 := fun u => by simp [x0, mult, deltaEvent]
    unfold distinctCount
    exact Finset.sum_eq_zero fun u _ => by rw [hmult0 u, presenceNat_zero]
  have hd1 : distinctCount mode x1 1 = 1 := by
    have hu0 : u0 ∈ activeItems x1 :=
      (mem_activeItems_iff x1 u0).mpr ⟨⟨0, by omega⟩, by simp [x1, TurnstileEvent.item?]⟩
    have hsub : activeItems x1 ⊆ {u0} := by
      intro u hu
      rcases (mem_activeItems_iff x1 u).mp hu with ⟨s, hs⟩
      dsimp only [x1] at hs
      split_ifs at hs with hs0
      · simp only [TurnstileEvent.item?, Option.some.injEq] at hs
        simp [hs]
      · simp [TurnstileEvent.item?] at hs
    have hact : activeItems x1 = {u0} := Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hu0)
    unfold distinctCount
    rw [hact, Finset.sum_singleton]
    have hm1 : mult x1 1 u0 = 1 := by
      unfold mult
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin T)]
      · simp [x1, deltaEvent]
      · intro s _ hs
        have hs0 : s.val ≠ 0 := fun h => hs (Fin.ext h)
        have hlt : ¬ (s.val < 1) := by omega
        simp [hlt]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hm1]
    cases mode <;> simp [presenceNat, presenceBool]
  let t0 : Fin T := ⟨0, by omega⟩
  let E : Set (Fin T → ℝ) := {f | |f t0| ≤ 1 / 4}
  have hE : MeasurableSet E :=
    measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply t0)) measurable_const
  have hbad0 : Eᶜ ⊆ {f : Fin T → ℝ | ∃ t : Fin T,
      C * (T : ℝ) ^ ((1 : ℝ) / 3 - 1) < |f t - (distinctCount mode x0 (t.val + 1) : ℝ)|} := by
    intro f hf
    simp only [Set.mem_compl_iff, E, Set.mem_ofPred_eq, not_le] at hf
    refine ⟨t0, ?_⟩
    have : t0.val + 1 = 1 := rfl
    rw [this, hd0, Nat.cast_zero, sub_zero]
    linarith
  have hbad1 : E ⊆ {f : Fin T → ℝ | ∃ t : Fin T,
      C * (T : ℝ) ^ ((1 : ℝ) / 3 - 1) < |f t - (distinctCount mode x1 (t.val + 1) : ℝ)|} := by
    intro f hf
    simp only [E, Set.mem_ofPred_eq] at hf
    refine ⟨t0, ?_⟩
    have : t0.val + 1 = 1 := rfl
    rw [this, hd1, Nat.cast_one]
    have hge : 3 / 4 ≤ |f t0 - 1| := by
      have habs := abs_le.mp hf
      rw [le_abs]
      right; linarith
    linarith
  have hMx0_compl : M x0 Eᶜ ≤ ENNReal.ofReal (1 / 10) :=
    (measure_mono hbad0).trans (hMerr x0 hv0)
  have hMx1_E : M x1 E ≤ ENNReal.ofReal (1 / 10) :=
    (measure_mono hbad1).trans (hMerr x1 hv1)
  have hprob0 : IsProbabilityMeasure (M x0) := hMdp.1 x0
  have hMx0_E : ENNReal.ofReal (9 / 10) ≤ M x0 E := by
    have huniv : M x0 E + M x0 Eᶜ = 1 := by
      rw [← measure_union disjoint_compl_right hE.compl, Set.union_compl_self, hprob0.measure_univ]
    have hsum : ENNReal.ofReal (9 / 10) + ENNReal.ofReal (1 / 10) = 1 := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    have hle : M x0 E + M x0 Eᶜ ≤ M x0 E + ENNReal.ofReal (1 / 10) := add_le_add le_rfl hMx0_compl
    rw [huniv, ← hsum] at hle
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hle
  have hdp_E := hMdp.2.2.2 x0 x1 hadj E hE
  have hT_inv : (T : ℝ) ^ (-(1 : ℝ)) ≤ 1 / 10 := by
    rw [Real.rpow_neg hT_pos.le, Real.rpow_one, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hT10)
  have hexp14 : Real.exp (1 / 4) ≤ 2 := by
    have h1 : Real.exp (1 / 4) ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr (by norm_num)
    have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
    have h2 : Real.exp (1 / 2) ≤ 2 := by nlinarith [Real.exp_pos (1 / 2), Real.exp_one_lt_d9]
    linarith
  have hrhs : ENNReal.ofReal (Real.exp (1 / 4)) * M x1 E + ENNReal.ofReal ((T : ℝ) ^ (-(1 : ℝ))) ≤
      ENNReal.ofReal (3 / 10) := by
    calc
      ENNReal.ofReal (Real.exp (1 / 4)) * M x1 E + ENNReal.ofReal ((T : ℝ) ^ (-(1 : ℝ)))
        ≤ ENNReal.ofReal 2 * ENNReal.ofReal (1 / 10) + ENNReal.ofReal (1 / 10) :=
          add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal hexp14) hMx1_E)
            (ENNReal.ofReal_le_ofReal hT_inv)
      _ = ENNReal.ofReal (3 / 10) := by
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          norm_num
  have hcontra : ENNReal.ofReal (9 / 10) ≤ ENNReal.ofReal (3 / 10) :=
    hMx0_E.trans (hdp_E.trans hrhs)
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 3 / 10)).mp hcontra
  linarith

/-- Causality witness: a clairvoyant mechanism that peeks at step `1` when outputting at step `0`
violates `IsOnlineMech`. -/
theorem clairvoyantMech_not_online :
    ∃ M : TurnstileStream Unit 2 → Measure (Fin 2 → ℝ), ¬ IsOnlineMech M := by
  let M : TurnstileStream Unit 2 → Measure (Fin 2 → ℝ) := fun x =>
    Measure.dirac (fun _ => if x ⟨1, by omega⟩ = .insert () then (1 : ℝ) else 0)
  refine ⟨M, fun honline => ?_⟩
  let x : TurnstileStream Unit 2 := fun _ => .noop
  let y : TurnstileStream Unit 2 := fun t => if t.val = 1 then .insert () else .noop
  have hpre : ∀ s : Fin 2, s.val < 1 → x s = y s := by
    intro s hs
    have hsne : s.val ≠ 1 := by omega
    simp [x, y, hsne]
  have hk : (1 : ℕ) ≤ 2 := by omega
  have heq := honline 1 hk x y hpre
  let E : Set (Fin 1 → ℝ) := {f | f ⟨0, by omega⟩ = 0}
  have hE : MeasurableSet E := measurableSet_eq_fun (measurable_pi_apply _) measurable_const
  have hval := congrArg (fun μ => μ E) heq
  simp only [M, Measure.map_apply (measurable_prefixProj (T := 2) 1 hk) hE,
    Measure.dirac_apply' _ (measurable_prefixProj (T := 2) 1 hk hE)] at hval
  simp [x, y, E, prefixProj] at hval

/-- Satisfiability witness for Theorem D.1(2) and Corollary D.2: for every `T ≥ 1` and `ε > 0`,
i.i.d. discrete Laplace noise at rate `ε / T` satisfies `IsStepShiftPureDP`. -/
theorem isStepShiftPureDP_iid_discLap {T : ℕ} (hT : 1 ≤ T) {ε : ℝ} (hε : 0 < ε) :
    IsStepShiftPureDP (discLapVecPMF T (ε / (T : ℝ)) (by positivity)) ε := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hscale : 0 < ε / (T : ℝ) := by positivity
  rw [isStepShiftPureDP_iff_pureDP]
  have hcal : (ε / (T : ℝ)) * (T : ℝ) ≤ ε := by rw [div_mul_cancel₀ _ hT_pos.ne']
  refine discLapVecAddPMF_pureDP (q := id) (Δ₁ := (T : ℝ)) hscale hε.le hcal ?_
  intro x y ⟨k, hk⟩
  calc
    ∑ t : Fin T, (|x t - y t| : ℝ) ≤ ∑ _t : Fin T, (1 : ℝ) := by
      refine Finset.sum_le_sum fun t _ => ?_
      rcases hk with rfl | rfl <;> unfold stepShift <;> split_ifs <;> simp
    _ = (T : ℝ) := by simp

end CompanionAppendix

/-! ### Section 6.5: SpecAudit Non-Vacuity Witnesses & Anti-Gaming Negative Controls -/

section SpecAuditWitnesses

/-- **Non-Vacuity Witness for Lemma 2 (`lemma2_threshold_sensitivity_addRemove`)**:
Concrete adjacent pair of streams `x, y : TurnstileStream (Fin 2) 2` (`EventAddRemoveAdj x y`)
with `x ≠ y`, instantiating both `.threshold` (`≤ 1`) and `.nonzero` (`≤ 2`) sensitivity bounds. -/
theorem witness_lemma2_threshold_sensitivity :
    let x : TurnstileStream (Fin 2) 2 := fun t => if t.val = 0 then .insert 0 else .noop
    let y : TurnstileStream (Fin 2) 2 := fun _ => .noop
    let S : Finset (Fin 2 × ℤ) := Finset.univ ×ˢ ({0, 1} : Finset ℤ)
    x ≠ y ∧ EventAddRemoveAdj x y ∧
    (∑ p ∈ S, (thresholdArray .threshold x 2 p.1 p.2 - thresholdArray .threshold y 2 p.1 p.2) ^ 2 ≤ 1) ∧
    (∑ p ∈ S, (thresholdArray .nonzero x 2 p.1 p.2 - thresholdArray .nonzero y 2 p.1 p.2) ^ 2 ≤ 2) := by
  intro x y S
  have hne : x ≠ y := fun h => by
    have h0 := congrFun h ⟨0, by omega⟩
    simp [x, y] at h0
  have hadj : EventAddRemoveAdj x y := by
    right
    refine ⟨⟨0, by omega⟩, fun t ht => ?_, Or.inr rfl⟩
    have ht' : t ≠ 0 := ht
    simp [x, y, ht']
  exact ⟨hne, hadj,
    lemma2_threshold_sensitivity_addRemove .threshold hadj 2 S,
    lemma2_threshold_sensitivity_addRemove .nonzero hadj 2 S⟩

/-- **Non-Vacuity Witness for Theorem 1 (`theorem1_twoPhase_barrier` & `theorem1_twoPhase_barrier_replace`)**:
Concrete instantiation on `U = Fin 2`, `t₁ = 2`, `T₂ = 2` (`T = 4 ≥ 2`), `mode = .threshold`,
`ε = 1/2`, `δ = 1/4`, `β = 1/2`, with explicit nontrivial private and public streams `priv, pub`
(checking exact ground-truth count `distinctCount .threshold (twoPhaseStream priv pub) 3 = 2`),
instantiating both add/remove and replacement-adjacency privacy and explicit Phase-2 accuracy bounds. -/
theorem witness_theorem1_twoPhase_barrier :
    let priv : TurnstileStream (Fin 2) 2 := fun t => if t.val = 0 then .insert 1 else .insert 0
    let pub : TurnstileStream (Fin 2) 2 := fun t => if t.val = 0 then .insert 0 else .delete 0
    distinctCount .threshold (twoPhaseStream priv pub) 3 = 2 ∧
    ProbApproxDP (twoPhaseMech (t₁ := 2) .threshold pub (1 / 2) (1 / 4)) EventAddRemoveAdj (1 / 2) (1 / 4) ∧
    ProbApproxDP (twoPhaseMech (t₁ := 2) .threshold pub (1 / 2) (1 / 4)) EventReplaceAdj
      (2 * (1 / 2)) ((1 + Real.exp (1 / 2)) * (1 / 4)) ∧
    twoPhaseMech .threshold pub (1 / 2) (1 / 4) priv
      {f : Fin 2 → ℝ |
        ∃ j : Fin 2,
          128 * ((2 + 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) *
              Real.sqrt ((Nat.clog 2 (2 + 2) + 1 : ℕ) : ℝ) *
              Real.sqrt (Real.log (2 / (1 / 4)) * Real.log (4 * ((2 + 2 : ℕ) : ℝ) / (1 / 2))) / (1 / 2) <
            |f j - (distinctCount .threshold (twoPhaseStream priv pub) (2 + j.val + 1) : ℝ)|} ≤
      ENNReal.ofReal (1 / 2) := by
  intro priv pub
  have h1 := theorem1_twoPhase_barrier (U := Fin 2) (t₁ := 2) (T₂ := 2) (by omega)
    .threshold pub (ε := 1 / 2) (δ := 1 / 4) (β := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1r := theorem1_twoPhase_barrier_replace (U := Fin 2) (t₁ := 2) (T₂ := 2) (by omega)
    .threshold pub (ε := 1 / 2) (δ := 1 / 4) (β := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hcnt : distinctCount .threshold (twoPhaseStream priv pub) 3 = 2 := by
    rw [distinctCount_eq_sum_superset .threshold (twoPhaseStream priv pub) 3 (Finset.subset_univ _)]
    have hm0 : mult (twoPhaseStream priv pub) 3 (0 : Fin 2) = 2 := by
      simp [mult, twoPhaseStream, priv, pub, Fin.sum_univ_four, deltaEvent]
    have hm1 : mult (twoPhaseStream priv pub) 3 (1 : Fin 2) = 1 := by
      simp [mult, twoPhaseStream, priv, pub, Fin.sum_univ_four, deltaEvent]
    rw [Fin.sum_univ_two, hm0, hm1]
    simp [presenceNat, presenceBool]
  exact ⟨hcnt, h1.1, h1r.1, h1.2 priv⟩

/-- **Non-Vacuity Witness for Theorem 2 (`theorem2_core_equivalence` & `theorem2_core_equivalence_replace`)**:
Instantiates both core-equivalence biconditionals on concrete turnstile models `(true, .threshold)`
and `(false, .nonzero)` and pairs them with the concrete impossibility `¬ CoreAdmitsPolySavings true .threshold 1`. -/
theorem witness_theorem2_core_equivalence :
    ((∃ c : ℝ, AdmitsPolySavings true .threshold c) ↔
     (∃ c' : ℝ, CoreAdmitsPolySavings true .threshold c')) ∧
    ((∃ c : ℝ, AdmitsPolySavings false .nonzero c) ↔
     (∃ c' : ℝ, CoreAdmitsPolySavings false .nonzero c')) ∧
    ((∃ c : ℝ, AdmitsPolySavingsReplace true .threshold c) ↔
     (∃ c' : ℝ, CoreAdmitsPolySavingsReplace true .threshold c')) ∧
    ¬ CoreAdmitsPolySavings true .threshold 1 :=
  ⟨theorem2_core_equivalence true .threshold,
   theorem2_core_equivalence false .nonzero,
   theorem2_core_equivalence_replace true .threshold,
   not_coreAdmitsPolySavings_one true .threshold⟩

/-- **Non-Vacuity Witness for Theorem A.1 (`theoremA1_checkpoint_approxDP` & `theoremA1_checkpoint_pureDP`)**:
Concrete instantiation at `U = Fin 2`, `T = 4`, `mode = .threshold`, `ε = 1/2`, `δ = 1/4`, `β = 1/2`
for both add/remove and replacement adjacency, together with direct online-causality certificates
for the concrete mechanisms `checkpointApproxMech` and `checkpointPureMech` at `B = 2`. -/
theorem witness_theoremA1_checkpoint :
    (IsOnlineMech (checkpointApproxMech (U := Fin 2) (T := 4) .threshold 2 1)) ∧
    (IsOnlineMech (checkpointPureMech (U := Fin 2) (T := 4) .threshold 2 (1 / 4) (by norm_num))) ∧
    (∃ M : TurnstileStream (Fin 2) 4 → Measure (Fin 4 → ℝ),
      IsOnlineMech M ∧
      ProbApproxDP M ItemAddRemoveAdj (1 / 2) (1 / 4) ∧
      ProbApproxDP M EventAddRemoveAdj (1 / 2) (1 / 4) ∧
      HasAddError M .threshold false
        (5 * ((4 : ℝ) * Real.log (1 / (1 / 4)) * Real.log (2 * (4 : ℝ) / (1 / 2)) / (1 / 2) ^ 2) ^ ((1 : ℝ) / 3) + 1)
        (1 / 2)) ∧
    (∃ M : TurnstileStream (Fin 2) 4 → Measure (Fin 4 → ℝ),
      IsOnlineMech M ∧
      ProbPureDP M ItemAddRemoveAdj (1 / 2) ∧
      ProbPureDP M EventAddRemoveAdj (1 / 2) ∧
      HasAddError M .threshold false
        (2 * Real.sqrt ((4 : ℝ) * Real.log ((4 : ℝ) / (1 / 2)) / (1 / 2)) + 2)
        (1 / 2)) ∧
    (∃ M : TurnstileStream (Fin 2) 4 → Measure (Fin 4 → ℝ),
      IsOnlineMech M ∧
      ProbApproxDP M EventReplaceAdj (2 * (1 / 2)) ((1 + Real.exp (1 / 2)) * (1 / 4)) ∧
      HasAddError M .threshold false
        (5 * ((4 : ℝ) * Real.log (1 / (1 / 4)) * Real.log (2 * (4 : ℝ) / (1 / 2)) / (1 / 2) ^ 2) ^ ((1 : ℝ) / 3) + 1)
        (1 / 2)) ∧
    (∃ M : TurnstileStream (Fin 2) 4 → Measure (Fin 4 → ℝ),
      IsOnlineMech M ∧
      ProbPureDP M EventReplaceAdj (2 * (1 / 2)) ∧
      HasAddError M .threshold false
        (2 * Real.sqrt ((4 : ℝ) * Real.log ((4 : ℝ) / (1 / 2)) / (1 / 2)) + 2)
        (1 / 2)) :=
  ⟨checkpointApproxMech_isOnline .threshold 2 1,
   checkpointPureMech_isOnline .threshold 2 (1 / 4) (by norm_num),
   theoremA1_checkpoint_approxDP (U := Fin 2) (T := 4) .threshold (by omega)
     (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
   theoremA1_checkpoint_pureDP (U := Fin 2) (T := 4) .threshold (by omega)
     (by norm_num) (by norm_num) (by norm_num),
   theoremA1_checkpoint_approxDP_replace (U := Fin 2) (T := 4) .threshold (by omega)
     (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
   theoremA1_checkpoint_pureDP_replace (U := Fin 2) (T := 4) .threshold (by omega)
     (by norm_num) (by norm_num) (by norm_num)⟩

/-- **Non-Vacuity Witness for Theorem D.1(1) (`theoremD1_1_discLap_deconv_*`)**:
Concrete instantiation at `α = Real.log 2` (`q = exp(-log 2) = 1/2`), confirming exact unbiasedness
at `c = 0` (`= 0`) and `c = 1` (`= 1`), exact variance `= 3`, and the two-sided `Θ((1 - q)^(-3))`
bounds `(3 / 8) * 8 ≤ 3 ≤ 8`. -/
theorem witness_theoremD1_1_discLap_deconv :
    let hα : 0 < Real.log 2 := Real.log_pos (by norm_num)
    (∫ z : ℤ, discLapDeconv (1 / 2) (0 + z) ∂(discLapPMF (Real.log 2) hα).toMeasure = 0) ∧
    (∫ z : ℤ, discLapDeconv (1 / 2) (1 + z) ∂(discLapPMF (Real.log 2) hα).toMeasure = 1) ∧
    ProbabilityTheory.variance (discLapDeconv (1 / 2)) (discLapPMF (Real.log 2) hα).toMeasure = 3 ∧
    ((3 / 8 : ℝ) / (1 - (1 / 2 : ℝ)) ^ 3 ≤
        ProbabilityTheory.variance (discLapDeconv (1 / 2)) (discLapPMF (Real.log 2) hα).toMeasure ∧
      ProbabilityTheory.variance (discLapDeconv (1 / 2)) (discLapPMF (Real.log 2) hα).toMeasure ≤
        1 / (1 - (1 / 2 : ℝ)) ^ 3) := by
  intro hα
  have hq : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
  have hu0 := theoremD1_1_discLap_deconv_unbiased hα 0
  have hu1 := theoremD1_1_discLap_deconv_unbiased hα 1
  have hvar := theoremD1_1_discLap_deconv_variance_exact hα
  have hth := theoremD1_1_discLap_deconv_variance_theta hα
  rw [hq] at hu0 hu1 hvar hth
  refine ⟨by simpa using hu0, by simpa using hu1, ?_, hth.2.2 le_rfl, hth.2.1⟩
  rw [hvar]; norm_num

/-- **Non-Vacuity Witness for Theorem D.1(2) & Corollary D.2 (`theoremD1_2_parity_fourier`, `corollaryD2_unconditional_parity`)**:
Concrete instantiation at `T = 4`, `ε = 1/2` (`1 / ε = 2 ≤ 4`) on the concrete step-shift-private
i.i.d. discrete Laplace noise vector `Z = discLapVecPMF 4 (1/8) _`. -/
theorem witness_theoremD1_2_and_corD2_parity :
    let hscale : 0 < ((1 / 2 : ℝ) / (4 : ℕ)) := by norm_num
    let Z : PMF (Fin 4 → ℤ) := discLapVecPMF 4 ((1 / 2 : ℝ) / (4 : ℕ)) hscale
    IsStepShiftPureDP Z (1 / 2) ∧
    (∃ t : Fin 4,
      |∫ z, paritySign (z t) ∂Z.toMeasure| ≤
        (Real.sinh ((1 / 2 : ℝ) / 2) / Real.sqrt (4 : ℝ)) * (2 / (1 + Real.exp (-(1 / 2 : ℝ)))) ^ ((4 : ℝ) / 2) ∧
      (Real.sinh ((1 / 2 : ℝ) / 2) / Real.sqrt (4 : ℝ)) * (2 / (1 + Real.exp (-(1 / 2 : ℝ)))) ^ ((4 : ℝ) / 2) ≤
        Real.sinh ((1 / 2 : ℝ) / 2) * Real.exp ((4 : ℝ) * (1 / 2) / 4) / Real.sqrt (4 : ℝ)) ∧
    (∃ t : Fin 4,
      |∫ z, paritySign (z t) ∂Z.toMeasure| ≤
        Real.sinh (1 / 2) * Real.exp (1 / 2) * (1 / 2 : ℝ) ^ ((3 : ℝ) / 2) ∧
      Real.sinh (1 / 2) * Real.exp (1 / 2) * (1 / 2 : ℝ) ^ ((3 : ℝ) / 2) <
        (0.86 : ℝ) * (1 / 2 : ℝ) ^ ((3 : ℝ) / 2)) := by
  intro hscale Z
  have hdp : IsStepShiftPureDP Z (1 / 2) :=
    isStepShiftPureDP_iid_discLap (T := 4) (by omega) (ε := 1 / 2) (by norm_num)
  refine ⟨hdp, ?_, ?_⟩
  · simpa using theoremD1_2_parity_fourier (T := 4) (by omega) (ε := 1 / 2) (by norm_num) Z hdp
  · exact corollaryD2_unconditional_parity (T := 4) (ε := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) Z hdp

/-- **Anti-Gaming Negative Control (`zero_measure_not_probApproxDP`)**:
The zero measure never satisfies `ProbApproxDP` on any nonempty domain, matching `zero_measure_not_probPureDP`. -/
theorem zero_measure_not_probApproxDP {α β : Type*} [Nonempty α] [MeasurableSpace β]
    (Adj : α → α → Prop) (ε δ : ℝ) :
    ¬ ProbApproxDP (fun _ : α => (0 : Measure β)) Adj ε δ := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty α›
  have h1 : (0 : Measure β) Set.univ = 1 := (h.1 x).measure_univ
  simp at h1

/-- **Anti-Gaming Negative Control (`unnoised_distinctCount_fails_dp`)**:
The exact noiseless mechanism releasing `distinctCount` is online and achieves 0 error, yet
fails `ProbPureDP` for every `ε ≥ 0` and fails `ProbApproxDP` for every `ε ≥ 0, δ < 1` under
event-level add/remove adjacency `EventAddRemoveAdj`. -/
theorem unnoised_distinctCount_fails_dp (mode : PresenceMode) :
    let M : TurnstileStream Unit 1 → Measure (Fin 1 → ℝ) :=
      fun x => Measure.dirac (fun t => (distinctCount mode x (t.val + 1) : ℝ))
    IsOnlineMech M ∧
    HasAddError M mode false 0 0 ∧
    (∀ ε : ℝ, ¬ ProbPureDP M EventAddRemoveAdj ε) ∧
    (∀ ε δ : ℝ, δ < 1 → ¬ ProbApproxDP M EventAddRemoveAdj ε δ) := by
  intro M
  have honline : IsOnlineMech M := by
    intro k hk x y hxy
    have hpre : prefixProj k hk (fun t => (distinctCount mode x (t.val + 1) : ℝ)) =
        prefixProj k hk (fun t => (distinctCount mode y (t.val + 1) : ℝ)) := by
      funext s
      simp only [prefixProj]
      congr 1
      exact distinctCount_prefix_eq mode fun j hj => hxy j (by omega)
    dsimp only [M]
    rw [Measure.map_dirac' (measurable_prefixProj k hk),
        Measure.map_dirac' (measurable_prefixProj k hk), hpre]
  have herr : HasAddError M mode false 0 0 := by
    intro x _
    have hmeas : MeasurableSet {out : Fin 1 → ℝ | ∃ t : Fin 1, (0 : ℝ) < |out t - (distinctCount mode x (t.val + 1) : ℝ)|} := by
      have : {out : Fin 1 → ℝ | ∃ t : Fin 1, (0 : ℝ) < |out t - (distinctCount mode x (t.val + 1) : ℝ)|} =
          ⋃ t : Fin 1, {out : Fin 1 → ℝ | (0 : ℝ) < |out t - (distinctCount mode x (t.val + 1) : ℝ)|} := by
        ext out; simp
      rw [this]
      exact MeasurableSet.iUnion fun t =>
        measurableSet_lt measurable_const
          (continuous_abs.measurable.comp ((measurable_pi_apply t).sub measurable_const))
    dsimp only [M]
    rw [Measure.dirac_apply' _ hmeas]
    simp
  let x0 : TurnstileStream Unit 1 := fun _ => .noop
  let x1 : TurnstileStream Unit 1 := fun _ => .insert ()
  have hadj : EventAddRemoveAdj x1 x0 :=
    Or.inr ⟨⟨0, by omega⟩, fun t ht => absurd (Fin.ext (by omega)) ht, Or.inr rfl⟩
  have hd0 : distinctCount mode x0 1 = 0 := by
    rw [distinctCount_eq_sum_superset mode x0 1 (Finset.subset_univ _)]
    simp [x0, mult, deltaEvent]
  have hd1 : distinctCount mode x1 1 = 1 := by
    rw [distinctCount_eq_sum_superset mode x1 1 (Finset.subset_univ _)]
    have hm : mult x1 1 () = 1 := by simp [x1, mult, deltaEvent]
    rw [Fintype.sum_unique, hm]
    cases mode <;> simp [presenceNat, presenceBool]
  let E : Set (Fin 1 → ℝ) := {f | f ⟨0, by omega⟩ = 1}
  have hE : MeasurableSet E := measurableSet_eq_fun (measurable_pi_apply _) measurable_const
  have hMx1 : M x1 E = 1 := by
    dsimp only [M]; rw [Measure.dirac_apply' _ hE]; simp [E, hd1]
  have hMx0 : M x0 E = 0 := by
    dsimp only [M]; rw [Measure.dirac_apply' _ hE]; simp [E, hd0]
  refine ⟨honline, herr, fun ε hdp => ?_, fun ε δ hδ hdp => ?_⟩
  · have hb := hdp.2.2 x1 x0 hadj E hE
    rw [hMx1, hMx0, mul_zero] at hb
    exact absurd hb (by simp)
  · have hb := hdp.2.2.2 x1 x0 hadj E hE
    rw [hMx1, hMx0, mul_zero, zero_add] at hb
    have hlt : ENNReal.ofReal δ < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hδ
    exact not_le_of_gt hlt hb

end SpecAuditWitnesses

end DPTheory.Paper08

/-! ### Section 7: Key-Theorem `#print axioms` and Automated Full-Module Axiom Allowlist Gate -/

#print axioms DPTheory.Paper08.distinctCount_sensitivity_eventAddRemove
#print axioms DPTheory.Paper08.distinctCount_sensitivity_itemAddRemove
#print axioms DPTheory.Paper08.eventAddRemoveAdj_implies_hammingAdj
#print axioms DPTheory.Paper08.eventReplaceAdj_implies_adjChain_two
#print axioms DPTheory.Paper08.probApproxDP_eventReplace_of_eventAddRemove
#print axioms DPTheory.Paper08.probPureDP_eventReplace_of_eventAddRemove
#print axioms DPTheory.Paper08.zcdp_to_approxDP_calibrated
#print axioms DPTheory.Paper08.gaussianVecMech_zcdp
#print axioms DPTheory.Paper08.gaussianVecMech_probApproxDP
#print axioms DPTheory.Paper08.gaussianBinaryTreeRaw_accuracy
#print axioms DPTheory.Paper08.aboveThresholdPMF_pureDP
#print axioms DPTheory.Paper08.approxDP_bind_good_set
#print axioms DPTheory.Paper08.lemma2_threshold_sensitivity_addRemove
#print axioms DPTheory.Paper08.lemma2_threshold_sensitivity_replace
#print axioms DPTheory.Paper08.lemma2_threshold_sensitivity_tsum_addRemove
#print axioms DPTheory.Paper08.theorem1_twoPhase_privacy
#print axioms DPTheory.Paper08.theorem1_twoPhase_barrier
#print axioms DPTheory.Paper08.theorem1_twoPhase_barrier_replace
#print axioms DPTheory.Paper08.lazyATVector_approxDP
#print axioms DPTheory.Paper08.coreLightTree_l2_sq_le
#print axioms DPTheory.Paper08.handoffStream_count_fidelity
#print axioms DPTheory.Paper08.handoffStream_strict
#print axioms DPTheory.Paper08.handoffStream_strict_of_adj
#print axioms DPTheory.Paper08.handoffStream_eventAddRemoveAdj
#print axioms DPTheory.Paper08.coreReducedMech_isOnline
#print axioms DPTheory.Paper08.coreReducedMech_probApproxDP
#print axioms DPTheory.Paper08.coreReducedMech_hasAddError
#print axioms DPTheory.Paper08.theorem2_core_equivalence
#print axioms DPTheory.Paper08.theorem2_core_equivalence_replace
#print axioms DPTheory.Paper08.theoremA1_checkpoint_approxDP
#print axioms DPTheory.Paper08.theoremA1_checkpoint_approxDP_replace
#print axioms DPTheory.Paper08.theoremA1_checkpoint_pureDP
#print axioms DPTheory.Paper08.theoremA1_checkpoint_pureDP_replace
#print axioms DPTheory.Paper08.theoremD1_1_discLap_deconv_unbiased
#print axioms DPTheory.Paper08.theoremD1_1_discLap_deconv_variance
#print axioms DPTheory.Paper08.theoremD1_1_discLap_deconv_variance_exact
#print axioms DPTheory.Paper08.theoremD1_1_discLap_deconv_variance_theta
#print axioms DPTheory.Paper08.theoremD1_1_discLap_deconv_variance_tendsto
#print axioms DPTheory.Paper08.theoremD1_2_parity_fourier
#print axioms DPTheory.Paper08.corollaryD2_unconditional_parity
#print axioms DPTheory.Paper08.zero_measure_not_probPureDP
#print axioms DPTheory.Paper08.strictOnly_nonStrict_ignored_witness
#print axioms DPTheory.Paper08.not_coreAdmitsPolySavings_one
#print axioms DPTheory.Paper08.clairvoyantMech_not_online
#print axioms DPTheory.Paper08.isStepShiftPureDP_iid_discLap
#print axioms DPTheory.Paper08.witness_lemma2_threshold_sensitivity
#print axioms DPTheory.Paper08.witness_theorem1_twoPhase_barrier
#print axioms DPTheory.Paper08.witness_theorem2_core_equivalence
#print axioms DPTheory.Paper08.witness_theoremA1_checkpoint
#print axioms DPTheory.Paper08.witness_theoremD1_1_discLap_deconv
#print axioms DPTheory.Paper08.witness_theoremD1_2_and_corD2_parity
#print axioms DPTheory.Paper08.zero_measure_not_probApproxDP
#print axioms DPTheory.Paper08.unnoised_distinctCount_fails_dp

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  let mut unsafeExempted : Nat := 0
  let mut partialExempted : Nat := 0
  let isGenCtorIdxImpl (c : Name) (ci : ConstantInfo) : Bool :=
    match c with
    | .str (.str indName "ctorIdx") "_impl" =>
      match env.find? indName, ci with
      | some (.inductInfo _), .defnInfo _ =>
        Lean.Compiler.getImplementedBy? env (.str indName "ctorIdx") == some c
      | _, _ => false
    | _ => false
  let isGenPartialRecHelper (c : Name) (ci : ConstantInfo) : CoreM Bool := do
    match c, ci with
    | .str parent "_unsafe_rec", .defnInfo d =>
      if d.safety != .partial then return false
      match env.find? parent with
      | some (.defnInfo pd) =>
        if pd.safety != .safe || pd.type != d.type || pd.levelParams != d.levelParams then
          return false
        Lean.Meta.isRecursiveDefinition parent
      | _ => return false
    | _, _ => return false
  for (c, ci) in env.constants.map₂.toList do
    if ci.isUnsafe then
      if isGenCtorIdxImpl c ci then
        unsafeExempted := unsafeExempted + 1
      else
        throwError "Audit gate failed: unsafe declaration {c}"
    if ci.isPartial then
      if ← liftCoreM <| isGenPartialRecHelper c ci then
        partialExempted := partialExempted + 1
      else
        throwError "Audit gate failed: unexpected partial declaration {c}"
    match ci with
    | .axiomInfo _ =>
      if !allowed.contains c then
        throwError "Audit gate failed: custom axiom {c}"
    | .opaqueInfo _ =>
      throwError "Audit gate failed: opaque declaration {c}"
    | _ => pure ()
    if Lean.isExtern env c then
      throwError "Audit gate failed: extern declaration {c}"
    if let some impl := Lean.Compiler.getImplementedBy? env c then
      let ok := match c with
        | .str indName "ctorIdx" =>
          match env.find? indName with
          | some (.inductInfo _) => impl == .str c "_impl"
          | _ => false
        | _ => false
      if !ok then
        throwError "Audit gate failed: user implemented_by on {c} -> {impl}"
    let axioms ← liftCoreM <| Lean.collectAxioms c
    for ax in axioms do
      if !allowed.contains ax then
        throwError "Audit gate failed: {c} depends on disallowed axiom {ax}"
    checked := checked + 1
  if checked == 0 then
    throwError "Audit gate failed: no declarations checked"
  let unsafeNoun := if unsafeExempted == 1 then "helper" else "helpers"
  let partialNoun := if partialExempted == 1 then "helper" else "helpers"
  logInfo m!"Paper08_TurnstileCountDistinct automated axiom gate PASSED: {checked} declarations axiom-checked ({unsafeExempted} compiler-generated ctorIdx._impl unsafe {unsafeNoun} and {partialExempted} compiler-generated _unsafe_rec partial {partialNoun} verified and still axiom-checked); 0 custom axioms, 0 opaque declarations, 0 user partial definitions, 0 user unsafe/extern/implemented_by; all axioms ⊆ \{propext, Classical.choice, Quot.sound}."
