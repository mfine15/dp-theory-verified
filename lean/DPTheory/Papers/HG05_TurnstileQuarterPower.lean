/-
Copyright (c) 2026 DPTheory Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DPTheory
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Basic
meta import Lean.Util.CollectAxioms

/-!
# Continual Turnstile Count-Distinct in $\widetilde{O}(T^{1/4}/\varepsilon^{3/4})$ via Nested Online Prediction
(`DPTheory.Papers.HG05_TurnstileQuarterPower`)

This module gives a 100% machine-checked Lean 4 formalization of the matching
$\widetilde{O}(\min\{T, T^{1/4}\varepsilon^{-3/4}\})$ continual event-level $(\varepsilon,\delta)$-DP
upper bound for strict and general Turnstile Count-Distinct (under both threshold presence
$\mathbf{1}_{c > 0}$ and nonzero presence $\mathbf{1}_{c \ne 0}$), built directly on top of
the audited `DPTheory` stack (`ProbApproxDP`, `ApproxDP`, `HammingAdj`, `discLapPMF`,
`ApproxDP.postprocess_map`).

## Formalized Results

1. **Turnstile stream model, adjacency & online causality (Section 1)**:
   `TurnstileEvent`, `TurnstileStream`, `PresenceMode` (`threshold`, `nonzero`), `prefixCount`,
   `prefixActivity`, `distinctCount`, `IsStrictTurnstile`, `EventReplaceAdj` (`DPTheory.HammingAdj`),
   `EventAddRemoveAdj`, `FixedStream`, `FixedSlotReplaceAdj`, and `IsOnline`.
2. **Shift-equivariant Hilbert embedding on $\mathbb{Z}_N$ (Section 2)**:
   `HilbVec`, weighted inner product `ip`, `normSq`, `hNorm`, Cauchy–Schwarz, `embedVec` ($e_c$),
   isometric shift `shiftOp` ($U_z e_c = e_{c+z}$), dyadic-origin readout vector `readoutVec` ($v$)
   satisfying exact readout $\langle v, e_c\rangle = f(c)$ for all $-T \le c \le T$ and
   $\|v\|_2 \le \sqrt{2} H \le 2H = B$ for both presence rules, plus nonexpansive radial unit-ball
   projection `projBall` and its single-step potential progress inequality.
3. **One-atom censored-Laplace supermartingale privacy accounting (Section 3)**:
   `censoredDiscLapPMF`, `adaptivePMF`, single-step MGF contraction
   $\mathbb{E}_P[e^{a\ell - bI}] \le 1$ (`oneAtom_step_mgf_le_one`), multi-step adaptive
   supermartingale bound (`adaptivePMF_mgf_le_one`), and exact `EpsDeltaClose` transfer
   (`adaptivePMF_epsDeltaClose`).
4. **Nested binary-tree bottom-up online learner on a fixed universe (Section 4)**:
   `learnerState`, norm invariant, slotwise permutation equivariance, block locality, discrepancy
   sensitivity $\le 8B$, deterministic potential drop $\ge 1/\varepsilon$ per non-null, good-noise
   uncapped accuracy bound $D(A + 2(h+1))$, online causality, and `ProbApproxDP` under
   `FixedSlotReplaceAdj`.
5. **Deterministic light/heavy split, light binary tree & global slot matching (Section 5)**:
   `lightCount`, `heavyStream`, exact count-distinct decomposition `light_add_heavy_eq_distinctCount`,
   light dyadic node sensitivity $\le 4$ and differing-node count $\le 2(w+1)D$, named-jump
   difference count $\le 4$, and global slot permutation matching (`exists_slot_perm_matching`)
   bounding differing paired slots by $\le 2$.
6. **End-to-end calibrated theorems & $\widetilde{O}(T^{1/4}/\varepsilon^{3/4})$ rates (Section 6)**:
   Explicit parameter calibration (`fixedUniverse_main_theorem`, `fixedErrorBound_rate`,
   `arbitraryUniverse_quarterPower_theorem`, `arbErrorBound_quarterPower_rate`, plus
   `EventAddRemoveAdj` and strict-turnstile corollaries).
7. **Non-vacuity & negative-control checks (Section 7)**:
   `zero_measure_not_probApproxDP`, `deterministic_distinctCount_not_probApproxDP`,
   `clairvoyant_not_isOnline`, `embedVec_nonvacuity_witness`, `nonvacuity_arbitraryUniverse_witness`.
   The subsequent Hadamard reconstruction proves the matching event-level lower bound
   on strict streams for both presence modes. See `Reconstruction.event_quarter_lower`,
   `Reconstruction.event_linear_lower`, `Reconstruction.turnstile_two_sided`, and
   `Reconstruction.event_lower_witness`.
8. **Exhaustive axiom audit gate (Section 8)**:
   `#print axioms` and automated `run_cmd` gate verifying all local declarations depend only on
   `{propext, Classical.choice, Quot.sound}`.

### Modeling Note on Discrete vs. Continuous Laplace

Following the `DPTheory` convention (cf. `DPTheory.Mechanisms.discLapPMF`), the mechanism uses
discrete Laplace noise `DPTheory.discLapPMF` on $\mathbb{Z}$ with floor rounding $\lfloor d_j\rfloor$
of the real discrepancy center. Because $8B = 16H \in \mathbb{N}$ is integral, floor rounding
preserves sensitivity $|d_j - d_j'| \le 8B \implies |\lfloor d_j\rfloor - \lfloor d_j'\rfloor| \le 8B$
with zero sensitivity loss, adds at most $1$ to the per-level noise margin, and produces exact
`PMF`-backed probability measures (`IsProbabilityMeasure`) with pointwise log-likelihood ratios and
exact censored-atom sums.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal BigOperators

namespace DPTheory.HG05

/-! ### Section 1: Turnstile Stream Model, Counts, Adjacency, and Online Causality -/

section TurnstileModel

/-- A single turnstile stream update over universe `U`: insertion, deletion, or no-op. -/
inductive TurnstileEvent (U : Type*)
  | insert (u : U)
  | delete (u : U)
  | noop
  deriving DecidableEq, Repr

/-- Length-`T` turnstile stream over universe `U` (0-indexed timestamps `0, ..., T-1`). -/
abbrev TurnstileStream (U : Type*) (T : ℕ) := Fin T → TurnstileEvent U

/-- Presence semantics for turnstile count-distinct:
* `threshold`: `1_{c > 0}` (strict turnstile and threshold general turnstile),
* `nonzero`: `1_{c ≠ 0}` (nonzero general turnstile). -/
inductive PresenceMode
  | threshold
  | nonzero
  deriving DecidableEq, Repr

/-- Extract the affected item of a non-noop event, if any. -/
def TurnstileEvent.item? {U : Type*} : TurnstileEvent U → Option U
  | .insert u => some u
  | .delete u => some u
  | .noop => none

/-- Signed unit change `∈ {-1, 0, +1}` of a single event on item `u`. -/
def deltaEvent {U : Type*} [DecidableEq U] (u : U) : TurnstileEvent U → ℤ
  | .insert v => if v = u then 1 else 0
  | .delete v => if v = u then -1 else 0
  | .noop => 0

lemma deltaEvent_eq_zero_of_item_ne {U : Type*} [DecidableEq U] {u : U} {e : TurnstileEvent U}
    (h : e.item? ≠ some u) : deltaEvent u e = 0 := by
  cases e with
  | insert v =>
    simp only [TurnstileEvent.item?, ne_eq, Option.some.injEq] at h
    simp [deltaEvent, h]
  | delete v =>
    simp only [TurnstileEvent.item?, ne_eq, Option.some.injEq] at h
    simp [deltaEvent, h]
  | noop => rfl

lemma abs_deltaEvent_le_one {U : Type*} [DecidableEq U] (u : U) (e : TurnstileEvent U) :
    |deltaEvent u e| ≤ 1 := by
  cases e with
  | insert v => by_cases h : v = u <;> simp [deltaEvent, h]
  | delete v => by_cases h : v = u <;> simp [deltaEvent, h]
  | noop => simp [deltaEvent]

/-- Integer presence indicator `∈ {0, 1}`. -/
def presenceInt (mode : PresenceMode) (c : ℤ) : ℤ :=
  match mode with
  | .threshold => if 0 < c then 1 else 0
  | .nonzero => if c ≠ 0 then 1 else 0

/-- Real presence indicator `∈ {0, 1}`. -/
def presence (mode : PresenceMode) (c : ℤ) : ℝ :=
  (presenceInt mode c : ℝ)

@[simp]
lemma presenceInt_zero (mode : PresenceMode) : presenceInt mode 0 = 0 := by
  cases mode <;> simp [presenceInt]

@[simp]
lemma presence_zero (mode : PresenceMode) : presence mode 0 = 0 := by
  simp [presence]

lemma presenceInt_nonneg (mode : PresenceMode) (c : ℤ) : 0 ≤ presenceInt mode c := by
  cases mode <;> unfold presenceInt <;> split_ifs <;> norm_num

lemma presenceInt_le_one (mode : PresenceMode) (c : ℤ) : presenceInt mode c ≤ 1 := by
  cases mode <;> unfold presenceInt <;> split_ifs <;> norm_num

lemma presence_nonneg (mode : PresenceMode) (c : ℤ) : 0 ≤ presence mode c := by
  unfold presence
  exact_mod_cast presenceInt_nonneg mode c

lemma presence_le_one (mode : PresenceMode) (c : ℤ) : presence mode c ≤ 1 := by
  unfold presence
  exact_mod_cast presenceInt_le_one mode c

/-- Signed prefix sum `c_t(u)` over the first `t` steps (`s < t`). -/
def prefixCount {U : Type*} [DecidableEq U] {T : ℕ}
    (x : TurnstileStream U T) (t : ℕ) (u : U) : ℤ :=
  ∑ s : Fin T, if s.val < t then deltaEvent u (x s) else 0

/-- Prefix activity `m_t(u)`: number of occurrences of item `u` in the first `t` steps (`s < t`). -/
def prefixActivity {U : Type*} [DecidableEq U] {T : ℕ}
    (x : TurnstileStream U T) (t : ℕ) (u : U) : ℕ :=
  ∑ s : Fin T, if s.val < t ∧ (x s).item? = some u then 1 else 0

@[simp]
lemma prefixCount_zero {U : Type*} [DecidableEq U] {T : ℕ}
    (x : TurnstileStream U T) (u : U) : prefixCount x 0 u = 0 := by
  simp [prefixCount]

@[simp]
lemma prefixActivity_zero {U : Type*} [DecidableEq U] {T : ℕ}
    (x : TurnstileStream U T) (u : U) : prefixActivity x 0 u = 0 := by
  simp [prefixActivity]

lemma prefixCount_succ {U : Type*} [DecidableEq U] {T : ℕ}
    (x : TurnstileStream U T) (t : Fin T) (u : U) :
    prefixCount x (t.val + 1) u = prefixCount x t.val u + deltaEvent u (x t) := by
  unfold prefixCount
  have hterm : ∀ s : Fin T,
      (if s.val < t.val + 1 then deltaEvent u (x s) else 0) =
        (if s.val < t.val then deltaEvent u (x s) else 0) +
          (if s = t then deltaEvent u (x s) else 0) := by
    intro s
    by_cases hlt : s.val < t.val
    · have hne : s ≠ t := fun h => by subst h; omega
      have hlt1 : s.val < t.val + 1 := by omega
      simp [hlt, hne, hlt1]
    · by_cases heq : s = t
      · subst heq; simp
      · have hne_val : s.val ≠ t.val := fun h => heq (Fin.ext h)
        have hnot1 : ¬ s.val < t.val + 1 := by omega
        simp [hlt, heq, hnot1]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

lemma prefixActivity_succ {U : Type*} [DecidableEq U] {T : ℕ}
    (x : TurnstileStream U T) (t : Fin T) (u : U) :
    prefixActivity x (t.val + 1) u =
      prefixActivity x t.val u + if (x t).item? = some u then 1 else 0 := by
  unfold prefixActivity
  have hterm : ∀ s : Fin T,
      (if s.val < t.val + 1 ∧ (x s).item? = some u then 1 else 0) =
        (if s.val < t.val ∧ (x s).item? = some u then 1 else 0) +
          (if s = t then (if (x s).item? = some u then 1 else 0) else 0) := by
    intro s
    by_cases hlt : s.val < t.val
    · have hne : s ≠ t := fun h => by subst h; omega
      have hlt1 : s.val < t.val + 1 := by omega
      simp [hlt, hne, hlt1]
    · by_cases heq : s = t
      · subst heq; simp
      · have hne_val : s.val ≠ t.val := fun h => heq (Fin.ext h)
        have hnot1 : ¬ s.val < t.val + 1 := by omega
        simp [hlt, heq, hnot1]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

lemma prefixActivity_mono {U : Type*} [DecidableEq U] {T : ℕ}
    (x : TurnstileStream U T) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) (u : U) :
    prefixActivity x t₁ u ≤ prefixActivity x t₂ u := by
  unfold prefixActivity
  refine Finset.sum_le_sum fun s _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso; exact h2 ⟨lt_of_lt_of_le h1.1 h, h1.2⟩
  · exact Nat.zero_le _
  · exact le_rfl

lemma abs_prefixCount_le_activity {U : Type*} [DecidableEq U] {T : ℕ}
    (x : TurnstileStream U T) (t : ℕ) (u : U) :
    |prefixCount x t u| ≤ (prefixActivity x t u : ℤ) := by
  unfold prefixCount prefixActivity
  push_cast
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  by_cases hlt : s.val < t
  · by_cases hu : (x s).item? = some u
    · simp only [hlt, hu, and_self, ↓reduceIte]
      exact abs_deltaEvent_le_one u (x s)
    · simp [hlt, hu, deltaEvent_eq_zero_of_item_ne hu]
  · simp [hlt]

lemma prefixActivity_le_min {U : Type*} [DecidableEq U] {T : ℕ}
    (x : TurnstileStream U T) (t : ℕ) (u : U) :
    prefixActivity x t u ≤ T := by
  unfold prefixActivity
  calc
    (∑ s : Fin T, if s.val < t ∧ (x s).item? = some u then 1 else 0)
      ≤ ∑ _s : Fin T, 1 := Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
    _ = T := by simp

lemma abs_prefixCount_le_T {U : Type*} [DecidableEq U] {T : ℕ}
    (x : TurnstileStream U T) (t : ℕ) (u : U) :
    |prefixCount x t u| ≤ (T : ℤ) :=
  (abs_prefixCount_le_activity x t u).trans (by exact_mod_cast prefixActivity_le_min x t u)

/-- Finite set of all items touched by stream `x`. -/
def activeUniverse {U : Type*} [DecidableEq U] {T : ℕ}
    (x : TurnstileStream U T) : Finset U :=
  Finset.univ.biUnion fun s : Fin T =>
    match (x s).item? with
    | some u => {u}
    | none => ∅

lemma mem_activeUniverse_iff {U : Type*} [DecidableEq U] {T : ℕ}
    (x : TurnstileStream U T) (u : U) :
    u ∈ activeUniverse x ↔ ∃ s : Fin T, (x s).item? = some u := by
  unfold activeUniverse
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨s, hs⟩
    cases h : (x s).item? with
    | none => simp [h] at hs
    | some v =>
      simp only [h, Finset.mem_singleton] at hs
      exact ⟨s, by rw [h, hs]⟩
  · rintro ⟨s, hs⟩
    exact ⟨s, by simp [hs]⟩

lemma prefixCount_eq_zero_of_not_mem_activeUniverse {U : Type*} [DecidableEq U] {T : ℕ}
    (x : TurnstileStream U T) (t : ℕ) {u : U} (hu : u ∉ activeUniverse x) :
    prefixCount x t u = 0 := by
  unfold prefixCount
  refine Finset.sum_eq_zero fun s _ => ?_
  split_ifs
  · apply deltaEvent_eq_zero_of_item_ne
    intro h
    exact hu ((mem_activeUniverse_iff x u).mpr ⟨s, h⟩)
  · rfl

lemma prefixActivity_eq_zero_of_not_mem_activeUniverse {U : Type*} [DecidableEq U] {T : ℕ}
    (x : TurnstileStream U T) (t : ℕ) {u : U} (hu : u ∉ activeUniverse x) :
    prefixActivity x t u = 0 := by
  unfold prefixActivity
  refine Finset.sum_eq_zero fun s _ => ?_
  split_ifs with h
  · exfalso
    exact hu ((mem_activeUniverse_iff x u).mpr ⟨s, h.2⟩)
  · rfl

lemma sum_prefixActivity_le_T {U : Type*} [DecidableEq U] {T : ℕ}
    (x : TurnstileStream U T) (t : ℕ) :
    ∑ u ∈ activeUniverse x, prefixActivity x t u ≤ T := by
  unfold prefixActivity
  rw [Finset.sum_comm]
  calc
    ∑ s : Fin T, ∑ u ∈ activeUniverse x, (if s.val < t ∧ (x s).item? = some u then 1 else 0)
      ≤ ∑ _s : Fin T, 1 := by
        refine Finset.sum_le_sum fun s _ => ?_
        cases h : (x s).item? with
        | none => simp
        | some v =>
          by_cases hlt : s.val < t
          · have hv : v ∈ activeUniverse x := (mem_activeUniverse_iff x v).mpr ⟨s, h⟩
            have heq : (∑ u ∈ activeUniverse x, if s.val < t ∧ some v = some u then 1 else 0) = 1 := by
              simp [hlt, hv]
            omega
          · simp [hlt]
    _ = T := by simp

/-- True integer count-distinct `D_t` after the first `t` steps. -/
def distinctCountInt {U : Type*} [DecidableEq U] {T : ℕ}
    (mode : PresenceMode) (x : TurnstileStream U T) (t : ℕ) : ℤ :=
  ∑ u ∈ activeUniverse x, presenceInt mode (prefixCount x t u)

/-- True real-valued count-distinct `D_t` after the first `t` steps. -/
def distinctCount {U : Type*} [DecidableEq U] {T : ℕ}
    (mode : PresenceMode) (x : TurnstileStream U T) (t : ℕ) : ℝ :=
  (distinctCountInt mode x t : ℝ)

lemma distinctCountInt_eq_sum_superset {U : Type*} [DecidableEq U] {T : ℕ}
    (mode : PresenceMode) (x : TurnstileStream U T) (t : ℕ) {S : Finset U}
    (hS : activeUniverse x ⊆ S) :
    distinctCountInt mode x t = ∑ u ∈ S, presenceInt mode (prefixCount x t u) := by
  unfold distinctCountInt
  refine Finset.sum_subset hS fun u _ hu => ?_
  rw [prefixCount_eq_zero_of_not_mem_activeUniverse x t hu, presenceInt_zero]

lemma distinctCount_nonneg {U : Type*} [DecidableEq U] {T : ℕ}
    (mode : PresenceMode) (x : TurnstileStream U T) (t : ℕ) :
    0 ≤ distinctCount mode x t := by
  unfold distinctCount distinctCountInt
  push_cast
  exact Finset.sum_nonneg fun u _ => by exact_mod_cast presenceInt_nonneg mode _

lemma distinctCount_le_T {U : Type*} [DecidableEq U] {T : ℕ}
    (mode : PresenceMode) (x : TurnstileStream U T) (t : ℕ) :
    distinctCount mode x t ≤ (T : ℝ) := by
  unfold distinctCount distinctCountInt
  have hcard : (activeUniverse x).card ≤ T := by
    have hsum := sum_prefixActivity_le_T x T
    have hge : ∀ u ∈ activeUniverse x, 1 ≤ prefixActivity x T u := by
      intro u hu
      obtain ⟨s, hs⟩ := (mem_activeUniverse_iff x u).mp hu
      have hterm : (1 : ℕ) ≤ ∑ r : Fin T, if r.val < T ∧ (x r).item? = some u then 1 else 0 := by
        calc
          1 = (if s.val < T ∧ (x s).item? = some u then 1 else 0) := by simp [s.isLt, hs]
          _ ≤ ∑ r : Fin T, if r.val < T ∧ (x r).item? = some u then 1 else 0 :=
            Finset.single_le_sum (f := fun r : Fin T => if r.val < T ∧ (x r).item? = some u then 1 else 0)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
      exact hterm
    calc
      (activeUniverse x).card = ∑ _u ∈ activeUniverse x, 1 := by simp
      _ ≤ ∑ u ∈ activeUniverse x, prefixActivity x T u := Finset.sum_le_sum hge
      _ ≤ T := hsum
  have hle : (∑ u ∈ activeUniverse x, presenceInt mode (prefixCount x t u)) ≤ (activeUniverse x).card := by
    calc
      ∑ u ∈ activeUniverse x, presenceInt mode (prefixCount x t u)
        ≤ ∑ _u ∈ activeUniverse x, (1 : ℤ) := Finset.sum_le_sum fun u _ => presenceInt_le_one mode _
      _ = (activeUniverse x).card := by simp
  have hle' : (∑ u ∈ activeUniverse x, presenceInt mode (prefixCount x t u)) ≤ (T : ℤ) :=
    hle.trans (by exact_mod_cast hcard)
  exact_mod_cast hle'

/-- Strict turnstile stream: all signed multiplicities stay nonnegative at all times. -/
def IsStrictTurnstile {U : Type*} [DecidableEq U] {T : ℕ} (x : TurnstileStream U T) : Prop :=
  ∀ (t : ℕ) (u : U), 0 ≤ prefixCount x t u

/-- Event-level replacement adjacency on length-`T` turnstile streams: `DPTheory.HammingAdj`. -/
abbrev EventReplaceAdj {U : Type*} [DecidableEq U] {T : ℕ}
    (x y : TurnstileStream U T) : Prop :=
  DPTheory.HammingAdj x y

/-- Event-level add/remove adjacency on length-`T` turnstile streams. -/
def EventAddRemoveAdj {U : Type*} {T : ℕ} (x y : TurnstileStream U T) : Prop :=
  x = y ∨ ∃ tStar : Fin T, (∀ t ≠ tStar, x t = y t) ∧ (x tStar = .noop ∨ y tStar = .noop)

/-- Characterization of `EventReplaceAdj` valid for all `T : ℕ` (including `T = 0`). -/
lemma eventReplaceAdj_iff_eq_or_exists {U : Type*} [DecidableEq U] {T : ℕ}
    {x y : TurnstileStream U T} :
    EventReplaceAdj x y ↔ x = y ∨ ∃ tStar : Fin T, ∀ t ≠ tStar, x t = y t := by
  constructor
  · intro h
    by_cases hxy : x = y
    · exact Or.inl hxy
    · right
      have hpos : 0 < DPTheory.HammingDist x y :=
        Nat.pos_of_ne_zero (mt DPTheory.HammingDist_eq_zero.mp hxy)
      have hcard : (Finset.univ.filter (fun t : Fin T => x t ≠ y t)).card = 1 := by
        unfold EventReplaceAdj DPTheory.HammingAdj DPTheory.HammingDist hammingDist at h
        unfold DPTheory.HammingDist hammingDist at hpos
        omega
      obtain ⟨tStar, htStar⟩ := Finset.card_eq_one.mp hcard
      refine ⟨tStar, fun t ht => ?_⟩
      by_contra hne
      have hmem : t ∈ Finset.univ.filter (fun s : Fin T => x s ≠ y s) := by simp [hne]
      rw [htStar, Finset.mem_singleton] at hmem
      exact ht hmem
  · rintro (rfl | ⟨tStar, htStar⟩)
    · exact DPTheory.hammingAdj_refl x
    · unfold EventReplaceAdj DPTheory.HammingAdj DPTheory.HammingDist hammingDist
      have hsub : Finset.univ.filter (fun t : Fin T => x t ≠ y t) ⊆ {tStar} := by
        intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at ht ⊢
        by_contra hne
        exact ht (htStar t hne)
      exact (Finset.card_le_card hsub).trans (by simp)

lemma eventAddRemoveAdj_implies_eventReplaceAdj {U : Type*} [DecidableEq U] {T : ℕ}
    {x y : TurnstileStream U T} (h : EventAddRemoveAdj x y) : EventReplaceAdj x y := by
  rw [eventReplaceAdj_iff_eq_or_exists]
  rcases h with rfl | ⟨tStar, htStar, _⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨tStar, htStar⟩

/-- Fixed-universe stream of signed slot increments `z_{t, i} : ℤ`. -/
abbrev FixedStream (n T : ℕ) := Fin T → Fin n → ℤ

/-- Prefix sum of slot `i` in a fixed-universe stream over steps `< t`. -/
def fixedPrefixCount {n T : ℕ} (z : FixedStream n T) (t : ℕ) (i : Fin n) : ℤ :=
  ∑ s : Fin T, if s.val < t then z s i else 0

@[simp]
lemma fixedPrefixCount_zero {n T : ℕ} (z : FixedStream n T) (i : Fin n) :
    fixedPrefixCount z 0 i = 0 := by
  simp [fixedPrefixCount]

lemma fixedPrefixCount_succ {n T : ℕ} (z : FixedStream n T) (t : Fin T) (i : Fin n) :
    fixedPrefixCount z (t.val + 1) i = fixedPrefixCount z t.val i + z t i := by
  unfold fixedPrefixCount
  have hterm : ∀ s : Fin T,
      (if s.val < t.val + 1 then z s i else 0) =
        (if s.val < t.val then z s i else 0) + (if s = t then z s i else 0) := by
    intro s
    by_cases hlt : s.val < t.val
    · have hne : s ≠ t := fun h => by subst h; omega
      have hlt1 : s.val < t.val + 1 := by omega
      simp [hlt, hne, hlt1]
    · by_cases heq : s = t
      · subst heq; simp
      · have hne_val : s.val ≠ t.val := fun h => heq (Fin.ext h)
        have hnot1 : ¬ s.val < t.val + 1 := by omega
        simp [hlt, heq, hnot1]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

/-- Bounded-count precondition for fixed-universe streams: all queried slot counts stay in `[-T, T]`. -/
def FixedStreamBounded {n T : ℕ} (z : FixedStream n T) : Prop :=
  ∀ (t : ℕ), t ≤ T → ∀ i : Fin n, |fixedPrefixCount z t i| ≤ (T : ℤ)

/-- True count-distinct for a fixed-universe stream after the first `t` steps. -/
def fixedDistinctCount {n T : ℕ} (mode : PresenceMode) (z : FixedStream n T) (t : ℕ) : ℝ :=
  ∑ i : Fin n, presence mode (fixedPrefixCount z t i)

/-- Fixed-universe event-level replacement adjacency: two streams agree at all timestamps except
at most one `t*`, and at `t*` differ on at most `2` slots (which includes replacing a single-slot
update `(i, Δ)` by `(j, Δ')`, or adding/removing a single-slot update). -/
def FixedSlotReplaceAdj {n T : ℕ} (z₁ z₂ : FixedStream n T) : Prop :=
  z₁ = z₂ ∨ ∃ tStar : Fin T,
    (∀ t ≠ tStar, z₁ t = z₂ t) ∧
    (Finset.univ.filter (fun i : Fin n => z₁ tStar i ≠ z₂ tStar i)).card ≤ 2

lemma fixedSlotReplaceAdj_symm {n T : ℕ} {z₁ z₂ : FixedStream n T}
    (h : FixedSlotReplaceAdj z₁ z₂) : FixedSlotReplaceAdj z₂ z₁ := by
  rcases h with rfl | ⟨tStar, ht, hcard⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨tStar, fun t hne => (ht t hne).symm, ?_⟩
    have heq : (Finset.univ.filter (fun i : Fin n => z₂ tStar i ≠ z₁ tStar i)) =
        (Finset.univ.filter (fun i : Fin n => z₁ tStar i ≠ z₂ tStar i)) := by
      ext i; simp [ne_comm]
    rw [heq]; exact hcard

/-- Prefix projection of a length-`T` output sequence onto its first `k` coordinates (`k ≤ T`). -/
def prefixProj {T : ℕ} (k : ℕ) (hk : k ≤ T) (f : Fin T → ℝ) : Fin k → ℝ :=
  fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩

lemma measurable_prefixProj {T : ℕ} (k : ℕ) (hk : k ≤ T) :
    Measurable (prefixProj (T := T) k hk) := by
  rw [measurable_pi_iff]
  intro i
  exact measurable_pi_apply (⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ : Fin T)

/-- **Online causality (`IsOnline`)**: a continual-observation mechanism `M` on length-`T` streams
is online if for every prefix length `k ≤ T` and any two streams `x, y` agreeing on all steps
`s < k`, the pushforward distributions of the first `k` outputs coincide identically. -/
def IsOnline {X : Type*} {T : ℕ} (M : (Fin T → X) → Measure (Fin T → ℝ)) : Prop :=
  ∀ (k : ℕ) (hk : k ≤ T) (x y : Fin T → X),
    (∀ s : Fin T, s.val < k → x s = y s) →
    (M x).map (prefixProj k hk) = (M y).map (prefixProj k hk)

end TurnstileModel

/-! ### Section 2: Shift-Equivariant Hilbert Embedding on $\mathbb{Z}_N$ -/

section HilbertEmbedding

/-- Ambient Hilbert space vectors indexed by dyadic scale `k : Fin H` (length `2^k`) and
cyclic start `s : ZMod (2 ^ H)`. -/
abbrev HilbVec (H : ℕ) := Fin H → ZMod (2 ^ H) → ℝ

/-- Weighted inner product `⟨x, y⟩ = ∑_{k, s} x(k, s) y(k, s) / (H * 2^k)`. -/
noncomputable def ip (H : ℕ) (x y : HilbVec H) : ℝ :=
  ∑ k : Fin H, (∑ s : ZMod (2 ^ H), x k s * y k s) / ((H : ℝ) * (2 ^ k.val : ℝ))

/-- Squared Hilbert norm `‖x‖² = ⟨x, x⟩`. -/
noncomputable def normSq (H : ℕ) (x : HilbVec H) : ℝ :=
  ip H x x

/-- Hilbert norm `‖x‖ = √⟨x, x⟩`. -/
noncomputable def hNorm (H : ℕ) (x : HilbVec H) : ℝ :=
  Real.sqrt (normSq H x)

lemma ip_comm (H : ℕ) (x y : HilbVec H) : ip H x y = ip H y x := by
  unfold ip
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun s _ => mul_comm _ _

lemma ip_zero_left (H : ℕ) (y : HilbVec H) : ip H 0 y = 0 := by
  simp [ip]

lemma ip_zero_right (H : ℕ) (x : HilbVec H) : ip H x 0 = 0 := by
  simp [ip]

lemma ip_add_left (H : ℕ) (x y z : HilbVec H) :
    ip H (x + y) z = ip H x z + ip H y z := by
  unfold ip
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun s _ => by simp [add_mul]

lemma ip_add_right (H : ℕ) (x y z : HilbVec H) :
    ip H x (y + z) = ip H x y + ip H x z := by
  rw [ip_comm, ip_add_left, ip_comm, ip_comm H z x]

lemma ip_smul_left (H : ℕ) (c : ℝ) (x y : HilbVec H) :
    ip H (c • x) y = c * ip H x y := by
  unfold ip
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun s _ => by simp [mul_assoc]

lemma ip_smul_right (H : ℕ) (c : ℝ) (x y : HilbVec H) :
    ip H x (c • y) = c * ip H x y := by
  rw [ip_comm, ip_smul_left, ip_comm]

lemma ip_neg_left (H : ℕ) (x y : HilbVec H) : ip H (-x) y = -ip H x y := by
  have h : -x = (-1 : ℝ) • x := by ext k s; simp
  rw [h, ip_smul_left]; ring

lemma ip_neg_right (H : ℕ) (x y : HilbVec H) : ip H x (-y) = -ip H x y := by
  rw [ip_comm, ip_neg_left, ip_comm]

lemma ip_sub_left (H : ℕ) (x y z : HilbVec H) :
    ip H (x - y) z = ip H x z - ip H y z := by
  rw [sub_eq_add_neg, ip_add_left, ip_neg_left, ← sub_eq_add_neg]

lemma ip_sub_right (H : ℕ) (x y z : HilbVec H) :
    ip H x (y - z) = ip H x y - ip H x z := by
  rw [sub_eq_add_neg, ip_add_right, ip_neg_right, ← sub_eq_add_neg]

lemma normSq_zero (H : ℕ) : normSq H 0 = 0 := ip_zero_left H 0

lemma normSq_nonneg (H : ℕ) (x : HilbVec H) : 0 ≤ normSq H x := by
  unfold normSq ip
  refine Finset.sum_nonneg fun k _ => ?_
  refine div_nonneg ?_ (by positivity)
  exact Finset.sum_nonneg fun s _ => mul_self_nonneg (x k s)

lemma normSq_add (H : ℕ) (x y : HilbVec H) :
    normSq H (x + y) = normSq H x + 2 * ip H x y + normSq H y := by
  unfold normSq
  rw [ip_add_left, ip_add_right, ip_add_right, ip_comm H y x]
  ring

lemma normSq_sub (H : ℕ) (x y : HilbVec H) :
    normSq H (x - y) = normSq H x - 2 * ip H x y + normSq H y := by
  unfold normSq
  rw [ip_sub_left, ip_sub_right, ip_sub_right, ip_comm H y x]
  ring

lemma normSq_smul (H : ℕ) (c : ℝ) (x : HilbVec H) :
    normSq H (c • x) = c ^ 2 * normSq H x := by
  unfold normSq
  rw [ip_smul_left, ip_smul_right]
  ring

lemma hNorm_nonneg (H : ℕ) (x : HilbVec H) : 0 ≤ hNorm H x :=
  Real.sqrt_nonneg _

lemma hNorm_sq (H : ℕ) (x : HilbVec H) : (hNorm H x) ^ 2 = normSq H x :=
  Real.sq_sqrt (normSq_nonneg H x)

/-- Cauchy–Schwarz inequality for `ip` and `normSq`. -/
theorem ip_sq_le_normSq_mul (H : ℕ) (x y : HilbVec H) :
    (ip H x y) ^ 2 ≤ normSq H x * normSq H y := by
  by_cases hx : normSq H x = 0
  · have hquad : ∀ t : ℝ, 0 ≤ 2 * t * ip H x y + normSq H y := by
      intro t
      have h := normSq_nonneg H (t • x + y)
      rw [normSq_add, normSq_smul, ip_smul_left, hx] at h
      linarith
    have hip0 : ip H x y = 0 := by
      by_contra hne
      have h := hquad (-(normSq H y + 1) / (2 * ip H x y))
      have h2 : 2 * (-(normSq H y + 1) / (2 * ip H x y)) * ip H x y = -(normSq H y + 1) := by
        field_simp [hne]
      linarith
    rw [hip0, hx]; norm_num
  · have hxpos : 0 < normSq H x := lt_of_le_of_ne (normSq_nonneg H x) (Ne.symm hx)
    have h := normSq_nonneg H ((-(ip H x y) / normSq H x) • x + y)
    rw [normSq_add, normSq_smul, ip_smul_left] at h
    have hsimp :
        (-(ip H x y) / normSq H x) ^ 2 * normSq H x +
            2 * (-(ip H x y) / normSq H x * ip H x y) + normSq H y =
          (normSq H x * normSq H y - (ip H x y) ^ 2) / normSq H x := by
      field_simp [hxpos.ne']
      ring
    rw [hsimp, div_nonneg_iff] at h
    rcases h with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith

/-- Cauchy–Schwarz in norm form: `|⟨x, y⟩| ≤ ‖x‖ * ‖y‖`. -/
theorem abs_ip_le_hNorm_mul (H : ℕ) (x y : HilbVec H) :
    |ip H x y| ≤ hNorm H x * hNorm H y := by
  have hsq : |ip H x y| ^ 2 ≤ (hNorm H x * hNorm H y) ^ 2 := by
    rw [sq_abs, mul_pow, hNorm_sq, hNorm_sq]
    exact ip_sq_le_normSq_mul H x y
  nlinarith [abs_nonneg (ip H x y), mul_nonneg (hNorm_nonneg H x) (hNorm_nonneg H y)]

/-- Radial projection onto the closed unit ball `{x | normSq H x ≤ 1}`. -/
noncomputable def projBall (H : ℕ) (x : HilbVec H) : HilbVec H :=
  if normSq H x ≤ 1 then x else (1 / hNorm H x) • x

lemma normSq_projBall_le_one (H : ℕ) (x : HilbVec H) :
    normSq H (projBall H x) ≤ 1 := by
  unfold projBall
  split_ifs with h
  · exact h
  · have hgt : 1 < normSq H x := not_le.mp h
    have hrpos : 0 < hNorm H x := Real.sqrt_pos.mpr (by linarith)
    rw [normSq_smul, one_div, inv_pow, hNorm_sq, inv_mul_cancel₀ (by linarith)]

lemma projBall_eq_self_of_normSq_le_one (H : ℕ) {x : HilbVec H} (h : normSq H x ≤ 1) :
    projBall H x = x := by
  simp [projBall, h]

/-- Variational inequality for radial unit-ball projection:
`⟨x - Px, z - Px⟩ ≤ 0` for all `z` with `‖z‖² ≤ 1`. -/
lemma projBall_variational (H : ℕ) (x z : HilbVec H) (hz : normSq H z ≤ 1) :
    ip H (x - projBall H x) (z - projBall H x) ≤ 0 := by
  unfold projBall
  split_ifs with hx
  · simp [ip_zero_left]
  · have hgt : 1 < normSq H x := not_le.mp hx
    have hr_gt_one : 1 < hNorm H x := by
      unfold hNorm
      rw [Real.lt_sqrt (by norm_num)]
      linarith
    have hrpos : 0 < hNorm H x := by linarith
    have hcoeff : x - (1 / hNorm H x) • x = (1 - 1 / hNorm H x) • x := by
      ext k s; simp [sub_mul]
    rw [hcoeff, ip_smul_left, ip_sub_right, ip_smul_right]
    have hfac_nonneg : 0 ≤ 1 - 1 / hNorm H x := by
      rw [sub_nonneg, div_le_one hrpos]
      exact hr_gt_one.le
    have hcs : ip H x z ≤ hNorm H x * hNorm H z :=
      (le_abs_self _).trans (abs_ip_le_hNorm_mul H x z)
    have hz_norm : hNorm H z ≤ 1 := by
      unfold hNorm
      exact Real.sqrt_le_one.mpr hz
    have hinner : ip H x z - 1 / hNorm H x * ip H x x ≤ 0 := by
      have hxx : 1 / hNorm H x * ip H x x = hNorm H x := by
        change 1 / hNorm H x * normSq H x = hNorm H x
        rw [← hNorm_sq]
        field_simp [hrpos.ne']
      rw [hxx]
      nlinarith
    exact mul_nonpos_of_nonneg_of_nonpos hfac_nonneg hinner

/-- Nonexpansiveness of radial projection onto the closed unit ball. -/
theorem projBall_nonexpansive (H : ℕ) (x y : HilbVec H) :
    normSq H (projBall H x - projBall H y) ≤ normSq H (x - y) := by
  have h1 := projBall_variational H x (projBall H y) (normSq_projBall_le_one H y)
  have h2 := projBall_variational H y (projBall H x) (normSq_projBall_le_one H x)
  have hsub :
      normSq H (projBall H x - projBall H y) ≤ ip H (x - y) (projBall H x - projBall H y) := by
    have hcomb :
        ip H (x - projBall H x) (projBall H y - projBall H x) +
          ip H (y - projBall H y) (projBall H x - projBall H y) ≤ 0 := add_nonpos h1 h2
    have hident :
        ip H (x - projBall H x) (projBall H y - projBall H x) +
          ip H (y - projBall H y) (projBall H x - projBall H y) =
          normSq H (projBall H x - projBall H y) - ip H (x - y) (projBall H x - projBall H y) := by
      have hneg : projBall H y - projBall H x = -(projBall H x - projBall H y) := by abel
      rw [hneg, ip_neg_right]
      unfold normSq
      simp only [ip_sub_left]
      ring
    linarith
  have hcs := ip_sq_le_normSq_mul H (x - y) (projBall H x - projBall H y)
  have hnn : 0 ≤ normSq H (projBall H x - projBall H y) := normSq_nonneg H _
  by_cases hzero : normSq H (projBall H x - projBall H y) = 0
  · rw [hzero]; exact normSq_nonneg H _
  · have hpos : 0 < normSq H (projBall H x - projBall H y) := lt_of_le_of_ne hnn (Ne.symm hzero)
    nlinarith

/-- Joint translation + projection contracts pairwise distances weakly. -/
theorem projBall_step_nonexpansive (H : ℕ) (x y w : HilbVec H) :
    normSq H (projBall H (x + w) - projBall H (y + w)) ≤ normSq H (x - y) := by
  have h := projBall_nonexpansive H (x + w) (y + w)
  have heq : (x + w) - (y + w) = x - y := by abel
  rwa [heq] at h

/-- Single-step potential progress inequality against any target `z` in the closed unit ball. -/
theorem projBall_progress_le (H : ℕ) {z : HilbVec H} (hz : normSq H z ≤ 1)
    (x w : HilbVec H) :
    normSq H (z - projBall H (x + w)) ≤
      normSq H (z - x) - 2 * ip H (z - x) w + normSq H w := by
  calc
    normSq H (z - projBall H (x + w))
      = normSq H (projBall H z - projBall H (x + w)) := by
          rw [projBall_eq_self_of_normSq_le_one H hz]
    _ ≤ normSq H (z - (x + w)) := projBall_nonexpansive H z (x + w)
    _ = normSq H ((z - x) - w) := by congr 1; abel
    _ = normSq H (z - x) - 2 * ip H (z - x) w + normSq H w := normSq_sub H (z - x) w

/-- Cyclic interval membership: `x ∈ I_{2^k, s}` on `ZMod (2 ^ H)`. -/
def inCyclicInterval (H : ℕ) (k : Fin H) (s x : ZMod (2 ^ H)) : Bool :=
  decide ((x - s).val < 2 ^ k.val)

/-- Unit feature vector `e_c` encoding integer `c : ℤ` on the circle `ZMod (2 ^ H)`. -/
def embedVec (H : ℕ) (c : ℤ) : HilbVec H :=
  fun k s => if inCyclicInterval H k s (c : ZMod (2 ^ H)) then 1 else 0

/-- Cyclic shift operator `(U_z x)(k, s) = x(k, s - z)`. -/
def shiftOp (H : ℕ) (z : ℤ) (x : HilbVec H) : HilbVec H :=
  fun k s => x k (s - (z : ZMod (2 ^ H)))

@[simp]
lemma shiftOp_zero (H : ℕ) (x : HilbVec H) : shiftOp H 0 x = x := by
  ext k s; simp [shiftOp]

@[simp]
lemma shiftOp_zero_vec (H : ℕ) (z : ℤ) : shiftOp H z 0 = 0 := by
  ext k s; simp [shiftOp]

lemma shiftOp_sub (H : ℕ) (z : ℤ) (x y : HilbVec H) :
    shiftOp H z (x - y) = shiftOp H z x - shiftOp H z y := by
  ext k s; rfl

/-- Exact shift equivariance: `U_z e_c = e_{c + z}`. -/
theorem shiftOp_embedVec (H : ℕ) (z c : ℤ) :
    shiftOp H z (embedVec H c) = embedVec H (c + z) := by
  ext k s
  have h : (c : ZMod (2 ^ H)) - (s - (z : ZMod (2 ^ H))) =
      (((c + z : ℤ) : ZMod (2 ^ H)) - s) := by push_cast; ring
  simp only [shiftOp, embedVec, inCyclicInterval, h]
  rfl

/-- Exact isometry of `shiftOp` on the Hilbert inner product. -/
theorem ip_shiftOp (H : ℕ) (z : ℤ) (x y : HilbVec H) :
    ip H (shiftOp H z x) (shiftOp H z y) = ip H x y := by
  unfold ip shiftOp
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  exact Fintype.sum_equiv (Equiv.subRight (z : ZMod (2 ^ H))) _ _ (fun _ => rfl)

/-- Exact isometry of `shiftOp` on `normSq`. -/
theorem normSq_shiftOp (H : ℕ) (z : ℤ) (x : HilbVec H) :
    normSq H (shiftOp H z x) = normSq H x :=
  ip_shiftOp H z x x

/-- Every embedded integer vector `e_c` has exact unit norm `‖e_c‖² = 1` (for `H ≥ 1`). -/
theorem normSq_embedVec {H : ℕ} (hH : 1 ≤ H) (c : ℤ) :
    normSq H (embedVec H c) = 1 := by
  unfold normSq ip embedVec inCyclicInterval
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hterm : ∀ k : Fin H,
      (∑ s : ZMod (2 ^ H),
        (if decide (((c : ZMod (2 ^ H)) - s).val < 2 ^ k.val) then (1 : ℝ) else 0) *
        (if decide (((c : ZMod (2 ^ H)) - s).val < 2 ^ k.val) then (1 : ℝ) else 0)) /
        ((H : ℝ) * (2 ^ k.val : ℝ)) = 1 / (H : ℝ) := by
    intro k
    have hpow_lt : 2 ^ k.val < 2 ^ H := Nat.pow_lt_pow_right (by norm_num) k.isLt
    have hreidx :
        (∑ s : ZMod (2 ^ H),
          (if decide (((c : ZMod (2 ^ H)) - s).val < 2 ^ k.val) then (1 : ℝ) else 0) *
          (if decide (((c : ZMod (2 ^ H)) - s).val < 2 ^ k.val) then (1 : ℝ) else 0)) =
          ∑ d : ZMod (2 ^ H), if d.val < 2 ^ k.val then (1 : ℝ) else 0 := by
      refine Fintype.sum_equiv (Equiv.subLeft (c : ZMod (2 ^ H))) _ _ fun s => ?_
      simp only [Equiv.subLeft_apply, decide_eq_true_eq]
      split_ifs <;> norm_num
    rw [hreidx]
    have hcard :
        (Finset.univ.filter (fun d : ZMod (2 ^ H) => d.val < 2 ^ k.val)).card = 2 ^ k.val := by
      let f : Fin (2 ^ k.val) → ZMod (2 ^ H) := fun i => (i.val : ZMod (2 ^ H))
      have hf_inj : Function.Injective f := by
        intro a b hab
        have ha : (f a).val = a.val := ZMod.val_natCast_of_lt (lt_trans a.isLt hpow_lt)
        have hb : (f b).val = b.val := ZMod.val_natCast_of_lt (lt_trans b.isLt hpow_lt)
        exact Fin.ext (by rw [← ha, ← hb, hab])
      have hset :
          Finset.univ.filter (fun d : ZMod (2 ^ H) => d.val < 2 ^ k.val) =
            Finset.univ.image f := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hd
          refine ⟨⟨d.val, hd⟩, ?_⟩
          simp [f]
        · rintro ⟨i, rfl⟩
          rw [ZMod.val_natCast_of_lt (lt_trans i.isLt hpow_lt)]
          exact i.isLt
      rw [hset, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_boole, hcard]
    have hpow_pos : (2 ^ k.val : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hHpos.ne', hpow_pos]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hHpos.ne']

/-! #### Dyadic-Origin Readout Vector Construction -/

/-- Target subset `F ⊆ ZMod (2 ^ H)` for presence mode `mode` at horizon `T`.
* `threshold`: `{1, ..., T}` (cyclic interval of length `T` starting at `1`)
* `nonzero`: `{1, ..., 2^H - 1}` (cyclic interval of length `2^H - 1` starting at `1`) -/
def targetLen (T H : ℕ) (mode : PresenceMode) : ℕ :=
  match mode with
  | .threshold => T
  | .nonzero => 2 ^ H - 1

/-- Membership in the target subset `F ⊆ ZMod (2 ^ H)`. -/
def inTarget (T H : ℕ) (mode : PresenceMode) (x : ZMod (2 ^ H)) : Bool :=
  decide ((x - 1).val < targetLen T H mode)

private lemma zmod_val_neg_one {N : ℕ} (hN : 1 ≤ N) : ((-1 : ZMod N)).val = N - 1 := by
  have : NeZero N := ⟨by omega⟩
  have h1 : ((N - 1 : ℕ) : ZMod N) + ((1 : ℕ) : ZMod N) = 0 := by
    rw [← Nat.cast_add, Nat.sub_add_cancel hN, ZMod.natCast_self]
  have hneg : (-1 : ZMod N) = ((N - 1 : ℕ) : ZMod N) := by
    push_cast at h1
    linear_combination -h1
  rw [hneg, ZMod.val_natCast_of_lt (by omega)]

lemma inTarget_zero_false {T H : ℕ} (hN : 2 * T + 1 ≤ 2 ^ H) (mode : PresenceMode) :
    inTarget T H mode 0 = false := by
  unfold inTarget targetLen
  have hN1 : 1 ≤ 2 ^ H := by omega
  have hval : ((0 : ZMod (2 ^ H)) - 1).val = 2 ^ H - 1 := by
    rw [zero_sub, zmod_val_neg_one hN1]
  rw [hval]
  cases mode <;> simp only [decide_eq_false_iff_not, not_lt] <;> omega

/-- Exact agreement between `inTarget` and `presence mode c` on `[-T, T]` when `2T + 1 ≤ 2^H`. -/
lemma inTarget_eq_presence {T H : ℕ} (hN : 2 * T + 1 ≤ 2 ^ H) (mode : PresenceMode)
    {c : ℤ} (hc : |c| ≤ (T : ℤ)) :
    (if inTarget T H mode (c : ZMod (2 ^ H)) then (1 : ℝ) else 0) = presence mode c := by
  have : NeZero (2 ^ H) := ⟨by positivity⟩
  have hN1 : 1 ≤ 2 ^ H := by omega
  have hc_lo : -(T : ℤ) ≤ c := (abs_le.mp hc).1
  have hc_hi : c ≤ (T : ℤ) := (abs_le.mp hc).2
  unfold inTarget targetLen presence presenceInt
  cases mode with
  | threshold =>
    by_cases hpos : 0 < c
    · have hnat : ∃ m : ℕ, c = (m + 1 : ℤ) ∧ m < T := by
        refine ⟨(c - 1).toNat, ?_, ?_⟩ <;> omega
      rcases hnat with ⟨m, rfl, hm⟩
      have h1 : (((m : ℤ) + 1 : ℤ) : ZMod (2 ^ H)) - 1 = (m : ZMod (2 ^ H)) := by
        push_cast; ring
      have hval : ((((m : ℤ) + 1 : ℤ) : ZMod (2 ^ H)) - 1).val = m := by
        rw [h1, ZMod.val_natCast_of_lt (by omega)]
      rw [hval]
      simp [hpos, hm]
    · by_cases hzero : c = 0
      · subst hzero
        have hval : (((0 : ℤ) : ZMod (2 ^ H)) - 1).val = 2 ^ H - 1 := by
          rw [Int.cast_zero, zero_sub, zmod_val_neg_one hN1]
        have hnot : ¬ (2 ^ H - 1 < T) := by omega
        rw [hval]
        simp [hnot]
      · have hneg : c < 0 := lt_of_le_of_ne (not_lt.mp hpos) hzero
        have hm : ∃ m : ℕ, c = -(m : ℤ) ∧ 1 ≤ m ∧ m ≤ T := by
          refine ⟨(-c).toNat, ?_, ?_, ?_⟩ <;> omega
        rcases hm with ⟨m, rfl, hm1, hmT⟩
        have hsub : ((-(m : ℤ) : ℤ) : ZMod (2 ^ H)) - 1 = ((2 ^ H - 1 - m : ℕ) : ZMod (2 ^ H)) := by
          have h1 : (2 ^ H - 1 - m : ℕ) + (m + 1) = 2 ^ H := by omega
          have h2 : ((2 ^ H - 1 - m : ℕ) : ZMod (2 ^ H)) + ((m + 1 : ℕ) : ZMod (2 ^ H)) = 0 := by
            rw [← Nat.cast_add, h1, ZMod.natCast_self]
          push_cast at h2 ⊢
          linear_combination -h2
        have hval : (((-(m : ℤ) : ℤ) : ZMod (2 ^ H)) - 1).val = 2 ^ H - 1 - m := by
          rw [hsub, ZMod.val_natCast_of_lt (by omega)]
        have hnot : ¬ (2 ^ H - 1 - m < T) := by omega
        rw [hval]
        simp [hnot]
  | nonzero =>
    by_cases hzero : c = 0
    · subst hzero
      have hval : (((0 : ℤ) : ZMod (2 ^ H)) - 1).val = 2 ^ H - 1 := by
        rw [Int.cast_zero, zero_sub, zmod_val_neg_one hN1]
      rw [hval]
      simp
    · have hne_zmod : (c : ZMod (2 ^ H)) ≠ 0 := by
        intro h0
        have hdvd : ((2 ^ H : ℕ) : ℤ) ∣ c := (ZMod.intCast_zmod_eq_zero_iff_dvd c (2 ^ H)).mp h0
        have hdvd_abs : ((2 ^ H : ℕ) : ℤ) ∣ |c| := by
          rcases hdvd with ⟨q, rfl⟩
          exact ⟨|q|, by rw [abs_mul, abs_of_nonneg (by positivity)]⟩
        have hle : ((2 ^ H : ℕ) : ℤ) ≤ |c| := Int.le_of_dvd (abs_pos.mpr hzero) hdvd_abs
        omega
      have hne_neg1 : (c : ZMod (2 ^ H)) - 1 ≠ -1 := by
        intro h; apply hne_zmod; linear_combination h
      have hlt : ((c : ZMod (2 ^ H)) - 1).val < 2 ^ H - 1 := by
        have hltN : ((c : ZMod (2 ^ H)) - 1).val < 2 ^ H := ZMod.val_lt _
        have hne : ((c : ZMod (2 ^ H)) - 1).val ≠ 2 ^ H - 1 := by
          intro heq
          apply hne_neg1
          have h1 := ZMod.natCast_zmod_val ((c : ZMod (2 ^ H)) - 1)
          rw [heq] at h1
          have h2 : ((2 ^ H - 1 : ℕ) : ZMod (2 ^ H)) + ((1 : ℕ) : ZMod (2 ^ H)) = 0 := by
            rw [← Nat.cast_add, Nat.sub_add_cancel hN1, ZMod.natCast_self]
          push_cast at h2
          linear_combination -h1 + h2
        omega
      simp [hzero, hlt]

/-- Whether a cyclic interval of length `len` starting at `s` is contained in `F`. -/
def intervalInTarget (T H : ℕ) (mode : PresenceMode) (len : ℕ) (s : ZMod (2 ^ H)) : Bool :=
  decide (∀ a : Fin len, inTarget T H mode (s + (a.val : ZMod (2 ^ H))) = true)

/-- For a fixed origin `o : ZMod (2 ^ H)`, the unique scale-`k` dyadic tree cell containing `x`
starts at `o + (⌊(x - o).val / 2^k⌋ * 2^k)`. -/
def cellStart (H : ℕ) (k : ℕ) (o x : ZMod (2 ^ H)) : ZMod (2 ^ H) :=
  o + (((x - o).val / 2 ^ k * 2 ^ k : ℕ) : ZMod (2 ^ H))

/-- Whether cyclic interval `I_{2^k, s}` is a **selected** (maximal contained in `F`) dyadic cell
for origin `o`. -/
def isSelectedCell (T H : ℕ) (mode : PresenceMode) (o : ZMod (2 ^ H))
    (k : Fin H) (s : ZMod (2 ^ H)) : Bool :=
  decide (2 ^ k.val ∣ (s - o).val) &&
  intervalInTarget T H mode (2 ^ k.val) s &&
  !(intervalInTarget T H mode (2 ^ (k.val + 1)) (cellStart H (k.val + 1) o s))

lemma cellStart_eq_self_of_dvd {H : ℕ} {k : ℕ} (o s : ZMod (2 ^ H))
    (hdvd : 2 ^ k ∣ (s - o).val) :
    cellStart H k o s = s := by
  unfold cellStart
  have hmul : (s - o).val / 2 ^ k * 2 ^ k = (s - o).val := Nat.div_mul_cancel hdvd
  rw [hmul, ZMod.natCast_zmod_val, add_sub_cancel]

lemma mem_cyclicInterval_iff_cellStart {H : ℕ} (k : Fin H) (o s x : ZMod (2 ^ H))
    (hdvd : 2 ^ k.val ∣ (s - o).val) :
    inCyclicInterval H k s x = true ↔ cellStart H k.val o x = s := by
  have : NeZero (2 ^ H) := ⟨by positivity⟩
  have hpow_pos : 0 < 2 ^ k.val := by positivity
  have hpow_le : 2 ^ k.val ≤ 2 ^ H := Nat.pow_le_pow_right (by norm_num) k.isLt.le
  have hs_lt : (s - o).val < 2 ^ H := ZMod.val_lt _
  have hx_lt : (x - o).val < 2 ^ H := ZMod.val_lt _
  have hpow_dvd_N : 2 ^ k.val ∣ 2 ^ H := Nat.pow_dvd_pow 2 k.isLt.le
  have hs_end : (s - o).val + 2 ^ k.val ≤ 2 ^ H := by
    rcases hdvd with ⟨q, hq⟩
    rcases hpow_dvd_N with ⟨Q, hQ⟩
    have hqQ : q < Q := by nlinarith
    have : (q + 1) * 2 ^ k.val ≤ Q * 2 ^ k.val := Nat.mul_le_mul_right _ hqQ
    linarith
  unfold inCyclicInterval cellStart
  simp only [decide_eq_true_eq]
  constructor
  · intro hlt
    have hsum_lt : (s - o).val + (x - s).val < 2 ^ H := by omega
    have hval_xo : (x - o).val = (s - o).val + (x - s).val := by
      have heq : x - o = (((s - o).val + (x - s).val : ℕ) : ZMod (2 ^ H)) := by
        push_cast
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        ring
      rw [heq, ZMod.val_natCast_of_lt hsum_lt]
    rw [hval_xo]
    rcases hdvd with ⟨q, hq⟩
    rw [hq, Nat.mul_add_div hpow_pos, Nat.div_eq_of_lt hlt, add_zero,
        mul_comm q (2 ^ k.val), ← hq, ZMod.natCast_zmod_val, add_sub_cancel]
  · intro heq
    have hsub : (((x - o).val / 2 ^ k.val * 2 ^ k.val : ℕ) : ZMod (2 ^ H)) = s - o := by
      linear_combination heq
    have hmul_le : (x - o).val / 2 ^ k.val * 2 ^ k.val ≤ (x - o).val := Nat.div_mul_le_self _ _
    have hmul_lt : (x - o).val / 2 ^ k.val * 2 ^ k.val < 2 ^ H := lt_of_le_of_lt hmul_le hx_lt
    have hval_eq : (s - o).val = (x - o).val / 2 ^ k.val * 2 ^ k.val := by
      rw [← hsub, ZMod.val_natCast_of_lt hmul_lt]
    have hdiff : x - s = (((x - o).val % 2 ^ k.val : ℕ) : ZMod (2 ^ H)) := by
      have hdivmod : (x - o).val = (x - o).val / 2 ^ k.val * 2 ^ k.val + (x - o).val % 2 ^ k.val := by
        rw [mul_comm]; exact (Nat.div_add_mod _ _).symm
      have hx_cast : x - o = ((s - o).val + (x - o).val % 2 ^ k.val : ℕ) := by
        rw [hval_eq, ← hdivmod, ZMod.natCast_zmod_val]
      push_cast at hx_cast
      rw [ZMod.natCast_zmod_val] at hx_cast
      linear_combination hx_cast
    rw [hdiff, ZMod.val_natCast_of_lt (lt_of_lt_of_le (Nat.mod_lt _ hpow_pos) hpow_le)]
    exact Nat.mod_lt _ hpow_pos

lemma cellStart_parent_eq {H : ℕ} (k : Fin H) (o x : ZMod (2 ^ H)) :
    cellStart H (k.val + 1) o (cellStart H k.val o x) = cellStart H (k.val + 1) o x := by
  have : NeZero (2 ^ H) := ⟨by positivity⟩
  unfold cellStart
  have hmul_le : (x - o).val / 2 ^ k.val * 2 ^ k.val ≤ (x - o).val := Nat.div_mul_le_self _ _
  have hmul_lt : (x - o).val / 2 ^ k.val * 2 ^ k.val < 2 ^ H := lt_of_le_of_lt hmul_le (ZMod.val_lt _)
  have hsub : (o + (((x - o).val / 2 ^ k.val * 2 ^ k.val : ℕ) : ZMod (2 ^ H)) - o).val =
      (x - o).val / 2 ^ k.val * 2 ^ k.val := by
    rw [add_sub_cancel_left, ZMod.val_natCast_of_lt hmul_lt]
  rw [hsub]
  congr 2
  have hdiv : ((x - o).val / 2 ^ k.val * 2 ^ k.val) / 2 ^ (k.val + 1) =
      (x - o).val / 2 ^ (k.val + 1) := by
    rw [pow_succ, ← Nat.div_div_eq_div_mul,
        Nat.mul_div_cancel _ (by positivity : 0 < 2 ^ k.val),
        Nat.div_div_eq_div_mul]
  rw [hdiv]

/-- For every origin `o` and every point `x`, the number of selected dyadic cells covering `x` is
**exact**: `1` if `x ∈ F` and `0` if `x ∉ F`. -/
lemma sum_isSelectedCell_covering {T H : ℕ} (hN : 2 * T + 1 ≤ 2 ^ H)
    (mode : PresenceMode) (o x : ZMod (2 ^ H)) :
    (∑ k : Fin H, ∑ s : ZMod (2 ^ H),
      if isSelectedCell T H mode o k s && inCyclicInterval H k s x then (1 : ℝ) else 0) =
      if inTarget T H mode x then 1 else 0 := by
  have : NeZero (2 ^ H) := ⟨by positivity⟩
  -- For each `k : Fin H`, at most one `s` (namely `cellStart H k.val o x`) can have both
  -- `2^k ∣ (s - o).val` and `inCyclicInterval H k s x = true`.
  have hinner : ∀ k : Fin H,
      (∑ s : ZMod (2 ^ H),
        if isSelectedCell T H mode o k s && inCyclicInterval H k s x then (1 : ℝ) else 0) =
        if intervalInTarget T H mode (2 ^ k.val) (cellStart H k.val o x) &&
           !(intervalInTarget T H mode (2 ^ (k.val + 1)) (cellStart H (k.val + 1) o x))
        then 1 else 0 := by
    intro k
    have hmul_lt : (x - o).val / 2 ^ k.val * 2 ^ k.val < 2 ^ H :=
      lt_of_le_of_lt (Nat.div_mul_le_self _ _) (ZMod.val_lt _)
    have hdvd_cs : 2 ^ k.val ∣ (cellStart H k.val o x - o).val := by
      unfold cellStart
      rw [add_sub_cancel_left, ZMod.val_natCast_of_lt hmul_lt]
      exact dvd_mul_left _ _
    have hsingle : ∀ s : ZMod (2 ^ H), s ≠ cellStart H k.val o x →
        (if isSelectedCell T H mode o k s && inCyclicInterval H k s x then (1 : ℝ) else 0) = 0 := by
      intro s hs
      simp only [ite_eq_right_iff, one_ne_zero, imp_false, Bool.and_eq_true, not_and]
      intro hsel hcov
      unfold isSelectedCell at hsel
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hsel
      exact hs ((mem_cyclicInterval_iff_cellStart k o s x hsel.1.1).mp hcov).symm
    rw [Finset.sum_eq_single (cellStart H k.val o x) (fun s _ hs => hsingle s hs) (by simp)]
    have hcov_cs : inCyclicInterval H k (cellStart H k.val o x) x = true :=
      (mem_cyclicInterval_iff_cellStart k o _ x hdvd_cs).mpr rfl
    unfold isSelectedCell
    rw [hcov_cs, Bool.and_true, cellStart_parent_eq k o x]
    simp [hdvd_cs]
  simp_rw [hinner]
  -- Define `g k := intervalInTarget T H mode (2^k) (cellStart H k o x)` for `0 ≤ k ≤ H`.
  let g : ℕ → Bool := fun k => intervalInTarget T H mode (2 ^ k) (cellStart H k o x)
  -- `g` is antitone (`g (k+1) = true → g k = true`) because the `k`-cell is contained in the `(k+1)`-cell.
  have hg_anti : ∀ k : Fin H, g (k.val + 1) = true → g k.val = true := by
    intro k hk1
    unfold g intervalInTarget at hk1 ⊢
    simp only [decide_eq_true_eq] at hk1 ⊢
    intro a
    have hpow_pos : 0 < 2 ^ k.val := by positivity
    have hrem : (x - o).val / 2 ^ k.val =
        2 * ((x - o).val / 2 ^ (k.val + 1)) + ((x - o).val / 2 ^ k.val) % 2 := by
      have h1 : (x - o).val / 2 ^ (k.val + 1) = ((x - o).val / 2 ^ k.val) / 2 := by
        rw [pow_succ, Nat.div_div_eq_div_mul]
      rw [h1]
      exact (Nat.div_add_mod _ 2).symm
    let b : ℕ := ((x - o).val / 2 ^ k.val) % 2 * 2 ^ k.val + a.val
    have hb_lt : b < 2 ^ (k.val + 1) := by
      have hmod_le : ((x - o).val / 2 ^ k.val) % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num))
      dsimp only [b]
      rw [pow_succ']
      have ha_lt := a.isLt
      nlinarith
    have hshift :
        cellStart H k.val o x + (a.val : ZMod (2 ^ H)) =
          cellStart H (k.val + 1) o x + (b : ZMod (2 ^ H)) := by
      unfold cellStart
      have hnat : (x - o).val / 2 ^ k.val * 2 ^ k.val + a.val =
          (x - o).val / 2 ^ (k.val + 1) * 2 ^ (k.val + 1) + b := by
        have hstep : (x - o).val / 2 ^ k.val * 2 ^ k.val =
            (2 * ((x - o).val / 2 ^ (k.val + 1)) + (x - o).val / 2 ^ k.val % 2) * 2 ^ k.val :=
          congrArg (· * 2 ^ k.val) hrem
        calc
          (x - o).val / 2 ^ k.val * 2 ^ k.val + a.val
            = (2 * ((x - o).val / 2 ^ (k.val + 1)) + (x - o).val / 2 ^ k.val % 2) * 2 ^ k.val + a.val := by
                rw [hstep]
          _ = (x - o).val / 2 ^ (k.val + 1) * (2 * 2 ^ k.val) + b := by dsimp only [b]; ring
          _ = (x - o).val / 2 ^ (k.val + 1) * 2 ^ (k.val + 1) + b := by rw [← pow_succ']
      have hcast := congrArg (fun m : ℕ => o + (m : ZMod (2 ^ H))) hnat
      push_cast at hcast
      simpa [add_assoc] using hcast
    rw [hshift]
    exact hk1 ⟨b, hb_lt⟩
  -- `g 0 = inTarget T H mode x`
  have hg0 : g 0 = inTarget T H mode x := by
    unfold g intervalInTarget cellStart
    simp only [pow_zero, Nat.div_one, mul_one, ZMod.natCast_zmod_val, add_sub_cancel]
    cases hx : inTarget T H mode x <;> simp [hx]
  -- `g H = false` because the root covers all of `ZMod (2^H)`, including `0 ∉ F`.
  have hgH : g H = false := by
    unfold g intervalInTarget
    simp only [decide_eq_false_iff_not, not_forall]
    let a0 : Fin (2 ^ H) := ⟨(0 - cellStart H H o x).val, ZMod.val_lt _⟩
    refine ⟨a0, ?_⟩
    have hsum0 : cellStart H H o x + (a0.val : ZMod (2 ^ H)) = 0 := by
      dsimp only [a0]
      rw [ZMod.natCast_zmod_val]
      ring
    rw [hsum0, inTarget_zero_false hN mode]
    decide
  -- Telescoping: for any `g : ℕ → Bool` antitone on `Fin H`,
  -- `∑ k : Fin H, (if g k && !g (k+1) then 1 else 0) = (if g 0 then 1 else 0) - (if g H then 1 else 0)`.
  have htelesc : ∀ m : ℕ, m ≤ H →
      (∑ k : Fin m, if g k.val && !(g (k.val + 1)) then (1 : ℝ) else 0) =
        (if g 0 then (1 : ℝ) else 0) - (if g m then 1 else 0) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hm)]
      have hanti := hg_anti ⟨m, hm⟩
      by_cases hm0 : g m = true <;> by_cases hm1 : g (m + 1) = true
      · simp [hm0, hm1]
      · simp [hm0, hm1]
      · exfalso; exact hm0 (hanti hm1)
      · simp [hm0, hm1]
  have hmain := htelesc H le_rfl
  rw [hg0, hgH] at hmain
  simpa [g] using hmain

/-- Alignment bound: at most `2 ^ (H - k)` origins `o` align with a given scale-`k` start `s`. -/
lemma card_aligned_origins {H : ℕ} (k : Fin H) (s : ZMod (2 ^ H)) :
    (Finset.univ.filter (fun o : ZMod (2 ^ H) => 2 ^ k.val ∣ (s - o).val)).card =
      2 ^ (H - k.val) := by
  have : NeZero (2 ^ H) := ⟨by positivity⟩
  have hpow_pos : 0 < 2 ^ k.val := by positivity
  have hprod : 2 ^ (H - k.val) * 2 ^ k.val = 2 ^ H := by
    rw [← pow_add, Nat.sub_add_cancel k.isLt.le]
  let f : Fin (2 ^ (H - k.val)) → ZMod (2 ^ H) := fun q => s - ((q.val * 2 ^ k.val : ℕ) : ZMod (2 ^ H))
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hsub : ((a.val * 2 ^ k.val : ℕ) : ZMod (2 ^ H)) = ((b.val * 2 ^ k.val : ℕ) : ZMod (2 ^ H)) := by
      dsimp only [f] at hab
      linear_combination -hab
    have ha_lt : a.val * 2 ^ k.val < 2 ^ H := by
      calc a.val * 2 ^ k.val < 2 ^ (H - k.val) * 2 ^ k.val := Nat.mul_lt_mul_of_pos_right a.isLt hpow_pos
        _ = 2 ^ H := hprod
    have hb_lt : b.val * 2 ^ k.val < 2 ^ H := by
      calc b.val * 2 ^ k.val < 2 ^ (H - k.val) * 2 ^ k.val := Nat.mul_lt_mul_of_pos_right b.isLt hpow_pos
        _ = 2 ^ H := hprod
    have hval := congrArg ZMod.val hsub
    rw [ZMod.val_natCast_of_lt ha_lt, ZMod.val_natCast_of_lt hb_lt] at hval
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hpow_pos hval)
  have hset :
      Finset.univ.filter (fun o : ZMod (2 ^ H) => 2 ^ k.val ∣ (s - o).val) =
        Finset.univ.image f := by
    ext o
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨q, hq⟩
      have hq_lt : q < 2 ^ (H - k.val) := by
        have hlt : (s - o).val < 2 ^ H := ZMod.val_lt _
        rw [hq, ← hprod] at hlt
        nlinarith
      refine ⟨⟨q, hq_lt⟩, ?_⟩
      dsimp only [f]
      rw [mul_comm q (2 ^ k.val), ← hq, ZMod.natCast_zmod_val]
      ring
    · rintro ⟨q, rfl⟩
      dsimp only [f]
      have hq_lt : q.val * 2 ^ k.val < 2 ^ H := by
        calc q.val * 2 ^ k.val < 2 ^ (H - k.val) * 2 ^ k.val := Nat.mul_lt_mul_of_pos_right q.isLt hpow_pos
          _ = 2 ^ H := hprod
      rw [sub_sub_cancel, ZMod.val_natCast_of_lt hq_lt]
      exact dvd_mul_left _ _
  rw [hset, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]

/-- For every origin `o` and every scale `k : Fin H`, at most **2** scale-`k` cells are selected. -/
lemma card_selected_cells_le_two {T H : ℕ} (hT : 1 ≤ T) (hN : 2 * T + 1 ≤ 2 ^ H)
    (mode : PresenceMode) (o : ZMod (2 ^ H)) (k : Fin H) :
    (Finset.univ.filter (fun s : ZMod (2 ^ H) => isSelectedCell T H mode o k s = true)).card ≤ 2 := by
  have : NeZero (2 ^ H) := ⟨by positivity⟩
  have hpow_pos : 0 < 2 ^ k.val := by positivity
  have hL_pos : 0 < targetLen T H mode := by
    cases mode
    · exact hT
    · dsimp only [targetLen]; omega
  have hL_lt : targetLen T H mode < 2 ^ H := by
    cases mode
    · dsimp only [targetLen]; omega
    · dsimp only [targetLen]; omega
  -- If `k.val = H - 1`, there are only `2^(H - k) = 2` aligned starts `s` in total!
  by_cases htop : k.val + 1 = H
  · have hsub :
        Finset.univ.filter (fun s : ZMod (2 ^ H) => isSelectedCell T H mode o k s = true) ⊆
          Finset.univ.filter (fun s : ZMod (2 ^ H) => 2 ^ k.val ∣ (s - o).val) := by
      intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, isSelectedCell, Bool.and_eq_true,
        decide_eq_true_eq] at hs ⊢
      exact hs.1.1
    calc
      (Finset.univ.filter (fun s : ZMod (2 ^ H) => isSelectedCell T H mode o k s = true)).card
        ≤ (Finset.univ.filter (fun s : ZMod (2 ^ H) => 2 ^ k.val ∣ (s - o).val)).card :=
          Finset.card_le_card hsub
      _ = (Finset.univ.filter (fun o' : ZMod (2 ^ H) => 2 ^ k.val ∣ (o - o').val)).card := by
          -- Bijection `s ↦ 2*o - s` maps `s - o` to `o - (2*o - s) = s - o`
          refine Finset.card_bij (fun s _ => o + o - s) ?_ ?_ ?_
          · intro s hs
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
            have : o - (o + o - s) = s - o := by ring
            rw [this]; exact hs
          · intro a _ b _ h; linear_combination -h
          · intro o' ho'
            refine ⟨o + o - o', ?_, by ring⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ho' ⊢
            have : o + o - o' - o = o - o' := by ring
            rw [this]; exact ho'
      _ = 2 ^ (H - k.val) := card_aligned_origins k o
      _ = 2 := by rw [show H - k.val = 1 by omega]; norm_num
  -- Otherwise `k.val + 1 < H`, so parent cells have length `2^(k+1) < 2^H`.
  -- Every selected scale-`k` cell `s` has a unique parent `p = cellStart H (k+1) o s`,
  -- and at most ONE of the two children of `p` can be selected (else `p ⊆ F`).
  -- Moreover, every such parent `p` contains a boundary transition `i ∈ {0, ..., 2^H - 2}`
  -- where `inTarget (o + i) ≠ inTarget (o + i + 1)`, and there are at most 2 such `i`!
  have hk1_lt : k.val + 1 < H := by omega
  let S := Finset.univ.filter (fun s : ZMod (2 ^ H) => isSelectedCell T H mode o k s = true)
  -- Step 1: `cellStart H (k.val + 1) o` is injective on `S`.
  have hparent_inj : Set.InjOn (cellStart H (k.val + 1) o) (S : Set (ZMod (2 ^ H))) := by
    intro s₁ hs₁ s₂ hs₂ hpeq
    simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and, isSelectedCell,
      Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hs₁ hs₂
    by_contra hne
    -- Both `s₁` and `s₂` are aligned at `2^k` and have the same parent `p`, so one is `p` and
    -- the other is `p + 2^k`. Since both are contained in `F`, their union `p` is contained in `F`!
    have hval1 : (s₁ - o).val / 2 ^ (k.val + 1) * 2 ^ (k.val + 1) = (cellStart H (k.val + 1) o s₁ - o).val := by
      unfold cellStart
      rw [add_sub_cancel_left, ZMod.val_natCast_of_lt (lt_of_le_of_lt (Nat.div_mul_le_self _ _) (ZMod.val_lt _))]
    have hval2 : (s₂ - o).val / 2 ^ (k.val + 1) * 2 ^ (k.val + 1) = (cellStart H (k.val + 1) o s₂ - o).val := by
      unfold cellStart
      rw [add_sub_cancel_left, ZMod.val_natCast_of_lt (lt_of_le_of_lt (Nat.div_mul_le_self _ _) (ZMod.val_lt _))]
    have hqeq : (s₁ - o).val / 2 ^ (k.val + 1) = (s₂ - o).val / 2 ^ (k.val + 1) := by
      have hm : (s₁ - o).val / 2 ^ (k.val + 1) * 2 ^ (k.val + 1) =
          (s₂ - o).val / 2 ^ (k.val + 1) * 2 ^ (k.val + 1) := by rw [hval1, hval2, hpeq]
      exact Nat.eq_of_mul_eq_mul_right (by positivity) hm
    -- Each `(s_i - o).val` equals `q * 2^(k+1) + b_i * 2^k` with `b_i ∈ {0, 1}`.
    have hdecomp : ∀ s : ZMod (2 ^ H), 2 ^ k.val ∣ (s - o).val →
        s = cellStart H (k.val + 1) o s ∨
          s = cellStart H (k.val + 1) o s + ((2 ^ k.val : ℕ) : ZMod (2 ^ H)) := by
      intro s hdvd
      rcases hdvd with ⟨m, hm⟩
      have hdiv : (s - o).val / 2 ^ (k.val + 1) = m / 2 := by
        rw [hm, pow_succ, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel_left _ hpow_pos]
      have hmod_cases : m % 2 = 0 ∨ m % 2 = 1 := Nat.mod_two_eq_zero_or_one m
      rcases hmod_cases with h0 | h1
      · left
        have heq_m : m = 2 * (m / 2) := by omega
        unfold cellStart
        rw [hdiv]
        have hnat : (m / 2) * 2 ^ (k.val + 1) = (s - o).val := by
          rw [hm, pow_succ]
          have h2 : 2 * (m / 2) = m := heq_m.symm
          linarith [congrArg (· * 2 ^ k.val) h2]
        rw [hnat, ZMod.natCast_zmod_val, add_sub_cancel]
      · right
        have heq_m : m = 2 * (m / 2) + 1 := by omega
        unfold cellStart
        rw [hdiv]
        have hnat : (m / 2) * 2 ^ (k.val + 1) + 2 ^ k.val = (s - o).val := by
          rw [hm, pow_succ]
          have h2 : 2 * (m / 2) + 1 = m := heq_m.symm
          linarith [congrArg (· * 2 ^ k.val) h2]
        have hcast := congrArg (fun n : ℕ => o + (n : ZMod (2 ^ H))) hnat
        push_cast at hcast
        rw [ZMod.natCast_zmod_val, add_sub_cancel] at hcast
        simpa [add_assoc] using hcast.symm
    have h1 := hdecomp s₁ hs₁.1.1
    have h2 := hdecomp s₂ hs₂.1.1
    rw [← hpeq] at h2
    -- Therefore `{s₁, s₂} = {p, p + 2^k}`, so `intervalInTarget (2^(k+1)) p = true`, contradicting `hs₁.2`.
    have hboth : intervalInTarget T H mode (2 ^ k.val) (cellStart H (k.val + 1) o s₁) = true ∧
        intervalInTarget T H mode (2 ^ k.val)
          (cellStart H (k.val + 1) o s₁ + ((2 ^ k.val : ℕ) : ZMod (2 ^ H))) = true := by
      rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
      · exact absurd (h1a.trans h2a.symm) hne
      · exact ⟨h1a ▸ hs₁.1.2, h2b ▸ hs₂.1.2⟩
      · exact ⟨h2a ▸ hs₂.1.2, h1b ▸ hs₁.1.2⟩
      · exact absurd (h1b.trans h2b.symm) hne
    have hparent_in : intervalInTarget T H mode (2 ^ (k.val + 1)) (cellStart H (k.val + 1) o s₁) = true := by
      unfold intervalInTarget at hboth ⊢
      simp only [decide_eq_true_eq] at hboth ⊢
      intro a
      by_cases ha : a.val < 2 ^ k.val
      · exact hboth.1 ⟨a.val, ha⟩
      · have ha' : a.val - 2 ^ k.val < 2 ^ k.val := by
          have ha_lt : a.val < 2 * 2 ^ k.val := by simpa [pow_succ'] using a.isLt
          omega
        have hsum : cellStart H (k.val + 1) o s₁ + (a.val : ZMod (2 ^ H)) =
            (cellStart H (k.val + 1) o s₁ + ((2 ^ k.val : ℕ) : ZMod (2 ^ H))) +
              ((a.val - 2 ^ k.val : ℕ) : ZMod (2 ^ H)) := by
          have hnat : 2 ^ k.val + (a.val - 2 ^ k.val) = a.val := by omega
          rw [add_assoc, ← Nat.cast_add, hnat]
        rw [hsum]
        exact hboth.2 ⟨a.val - 2 ^ k.val, ha'⟩
    rw [hparent_in] at hs₁
    simp at hs₁
  -- Step 2: Every parent `p` in `S.image (cellStart H (k+1) o)` contains a boundary point
  -- `b ∈ {0, 1 + targetLen T H mode - 1} = {1 - 1, targetLen T H mode}` (at most 2 points!).
  -- Specifically, `p` contains some element in `F` and some element not in `F`, so there exists
  -- `a < 2^(k+1) - 1` with `inTarget (p + a) ≠ inTarget (p + a + 1)`, which forces
  -- `p + a ∈ {0, (targetLen T H mode : ZMod (2^H))}`!
  let Bpts : Finset (ZMod (2 ^ H)) := {0, ((targetLen T H mode : ℕ) : ZMod (2 ^ H))}
  have hBcard : Bpts.card ≤ 2 := Finset.card_le_two
  have hmap_into : ∀ p ∈ S.image (cellStart H (k.val + 1) o),
      ∃ b ∈ Bpts, cellStart H (k.val + 1) o b = p := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨s, hs, rfl⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, isSelectedCell, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_true_eq] at hs
    -- There exists `a₁ < 2^(k+1)` with `inTarget (p + a₁) = true` (since `s ⊆ p` and `s ⊆ F`)
    -- and `a₂ < 2^(k+1)` with `inTarget (p + a₂) = false` (since `p ⊄ F`).
    have hex_true : ∃ a : Fin (2 ^ (k.val + 1)),
        inTarget T H mode (cellStart H (k.val + 1) o s + (a.val : ZMod (2 ^ H))) = true := by
      have h0 : inTarget T H mode s = true := by
        unfold intervalInTarget at hs
        have h := (decide_eq_true_eq.mp hs.1.2) ⟨0, hpow_pos⟩
        simpa using h
      have hcov : inCyclicInterval H ⟨k.val + 1, hk1_lt⟩ (cellStart H (k.val + 1) o s) s = true := by
        have hmul_lt : (s - o).val / 2 ^ (k.val + 1) * 2 ^ (k.val + 1) < 2 ^ H :=
          lt_of_le_of_lt (Nat.div_mul_le_self _ _) (ZMod.val_lt _)
        have hdvd_p : 2 ^ (k.val + 1) ∣ (cellStart H (k.val + 1) o s - o).val := by
          unfold cellStart
          rw [add_sub_cancel_left, ZMod.val_natCast_of_lt hmul_lt]
          exact dvd_mul_left _ _
        exact (mem_cyclicInterval_iff_cellStart ⟨k.val + 1, hk1_lt⟩ o _ s hdvd_p).mpr rfl
      unfold inCyclicInterval at hcov
      simp only [decide_eq_true_eq] at hcov
      refine ⟨⟨(s - cellStart H (k.val + 1) o s).val, hcov⟩, ?_⟩
      rw [ZMod.natCast_zmod_val, add_sub_cancel]
      exact h0
    have hex_false : ∃ a : Fin (2 ^ (k.val + 1)),
        inTarget T H mode (cellStart H (k.val + 1) o s + (a.val : ZMod (2 ^ H))) = false := by
      unfold intervalInTarget at hs
      have hnf : ¬ ∀ a : Fin (2 ^ (k.val + 1)),
          inTarget T H mode (cellStart H (k.val + 1) o s + (a.val : ZMod (2 ^ H))) = true := by
        simpa [decide_eq_false_iff_not] using hs.2
      push Not at hnf
      rcases hnf with ⟨a, ha⟩
      exact ⟨a, Bool.eq_false_iff.mpr ha⟩
    -- Any non-constant Bool function on `{0, ..., m - 1}` has an index `a < m - 1` where `f a ≠ f (a+1)`.
    have hex_step : ∃ a : ℕ, a + 1 < 2 ^ (k.val + 1) ∧
        inTarget T H mode (cellStart H (k.val + 1) o s + (a : ZMod (2 ^ H))) ≠
          inTarget T H mode (cellStart H (k.val + 1) o s + ((a + 1 : ℕ) : ZMod (2 ^ H))) := by
      by_contra hall
      push Not at hall
      have hconst : ∀ a : ℕ, a < 2 ^ (k.val + 1) →
          inTarget T H mode (cellStart H (k.val + 1) o s + (a : ZMod (2 ^ H))) =
            inTarget T H mode (cellStart H (k.val + 1) o s) := by
        intro a
        induction a with
        | zero => intro _; simp
        | succ a ih =>
          intro ha
          rw [← hall a ha, ih (by omega)]
      rcases hex_true with ⟨a₁, ha₁⟩
      rcases hex_false with ⟨a₂, ha₂⟩
      rw [hconst a₁.val a₁.isLt] at ha₁
      rw [hconst a₂.val a₂.isLt] at ha₂
      rw [ha₁] at ha₂
      cases ha₂
    rcases hex_step with ⟨a, ha_lt, hdiff⟩
    let b : ZMod (2 ^ H) := cellStart H (k.val + 1) o s + (a : ZMod (2 ^ H))
    -- Show `b ∈ Bpts`!
    have hb_mem : b ∈ Bpts := by
      have hb_next : cellStart H (k.val + 1) o s + ((a + 1 : ℕ) : ZMod (2 ^ H)) = b + 1 := by
        dsimp only [b]; push_cast; ring
      rw [hb_next] at hdiff
      change inTarget T H mode b ≠ inTarget T H mode (b + 1) at hdiff
      dsimp only [Bpts]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hneither
      push Not at hneither
      rcases hneither with ⟨hb0, hbL⟩
      -- If `b ≠ 0`, then `(b - 1).val < 2^H - 1`, so `((b + 1) - 1).val = (b - 1).val + 1`!
      have hbm1_lt : (b - 1).val < 2 ^ H - 1 := by
        have hlt := ZMod.val_lt (b - 1)
        have hne : (b - 1).val ≠ 2 ^ H - 1 := by
          intro heq
          apply hb0
          have h1 := ZMod.natCast_zmod_val (b - 1)
          rw [heq] at h1
          have h2 : ((2 ^ H - 1 : ℕ) : ZMod (2 ^ H)) + ((1 : ℕ) : ZMod (2 ^ H)) = 0 := by
            rw [← Nat.cast_add, Nat.sub_add_cancel (by omega : 1 ≤ 2 ^ H), ZMod.natCast_self]
          push_cast at h2
          linear_combination -h1 + h2
        omega
      have hval_b : ((b + 1) - 1).val = (b - 1).val + 1 := by
        have heq : (b + 1) - 1 = (((b - 1).val + 1 : ℕ) : ZMod (2 ^ H)) := by
          push_cast; rw [ZMod.natCast_zmod_val]; ring
        rw [heq, ZMod.val_natCast_of_lt (by omega)]
      have hne_L : (b - 1).val + 1 ≠ targetLen T H mode := by
        intro heq
        apply hbL
        have h1 : b = ((b + 1) - 1) := by ring
        rw [h1, ← ZMod.natCast_zmod_val ((b + 1) - 1), hval_b, heq]
      apply hdiff
      unfold inTarget
      rw [hval_b]
      by_cases hlt : (b - 1).val < targetLen T H mode
      · have hlt2 : (b - 1).val + 1 < targetLen T H mode := by omega
        simp [hlt, hlt2]
      · have hnot2 : ¬ (b - 1).val + 1 < targetLen T H mode := by omega
        simp [hlt, hnot2]
    -- Show `cellStart H (k.val + 1) o b = cellStart H (k.val + 1) o s`!
    have hb_cs : cellStart H (k.val + 1) o b = cellStart H (k.val + 1) o s := by
      have hmul_lt : (s - o).val / 2 ^ (k.val + 1) * 2 ^ (k.val + 1) < 2 ^ H :=
        lt_of_le_of_lt (Nat.div_mul_le_self _ _) (ZMod.val_lt _)
      have hdvd_p : 2 ^ (k.val + 1) ∣ (cellStart H (k.val + 1) o s - o).val := by
        unfold cellStart
        rw [add_sub_cancel_left, ZMod.val_natCast_of_lt hmul_lt]
        exact dvd_mul_left _ _
      rw [← mem_cyclicInterval_iff_cellStart ⟨k.val + 1, hk1_lt⟩ o _ b hdvd_p]
      unfold inCyclicInterval
      simp only [decide_eq_true_eq, b, add_sub_cancel_left]
      have ha_ltN : a < 2 ^ H := lt_trans (by omega) (Nat.pow_lt_pow_right (by norm_num) hk1_lt)
      rw [ZMod.val_natCast_of_lt ha_ltN]
      omega
    exact ⟨b, hb_mem, hb_cs⟩
  -- Conclude `S.card = (S.image parent).card ≤ (Bpts.image parent).card ≤ Bpts.card ≤ 2`.
  have hsub : S.image (cellStart H (k.val + 1) o) ⊆ Bpts.image (cellStart H (k.val + 1) o) := by
    intro p hp
    rcases hmap_into p hp with ⟨b, hb, rfl⟩
    exact Finset.mem_image_of_mem _ hb
  calc
    S.card = (S.image (cellStart H (k.val + 1) o)).card :=
      (Finset.card_image_of_injOn hparent_inj).symm
    _ ≤ (Bpts.image (cellStart H (k.val + 1) o)).card := Finset.card_le_card hsub
    _ ≤ Bpts.card := Finset.card_image_le
    _ ≤ 2 := hBcard

/-- Selection probability `p_{k, s}` over a uniformly random origin `o ∈ ZMod (2 ^ H)`. -/
noncomputable def selProb (T H : ℕ) (mode : PresenceMode) (k : Fin H) (s : ZMod (2 ^ H)) : ℝ :=
  ((Finset.univ.filter (fun o : ZMod (2 ^ H) => isSelectedCell T H mode o k s = true)).card : ℝ) /
    (2 ^ H : ℝ)

lemma selProb_nonneg (T H : ℕ) (mode : PresenceMode) (k : Fin H) (s : ZMod (2 ^ H)) :
    0 ≤ selProb T H mode k s := by
  unfold selProb; positivity

lemma selProb_le_inv_pow (T H : ℕ) (mode : PresenceMode) (k : Fin H) (s : ZMod (2 ^ H)) :
    selProb T H mode k s ≤ 1 / (2 ^ k.val : ℝ) := by
  unfold selProb
  have hsub :
      Finset.univ.filter (fun o : ZMod (2 ^ H) => isSelectedCell T H mode o k s = true) ⊆
        Finset.univ.filter (fun o : ZMod (2 ^ H) => 2 ^ k.val ∣ (s - o).val) := by
    intro o ho
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isSelectedCell, Bool.and_eq_true,
      decide_eq_true_eq] at ho ⊢
    exact ho.1.1
  have hcard :
      ((Finset.univ.filter (fun o : ZMod (2 ^ H) => isSelectedCell T H mode o k s = true)).card : ℝ) ≤
        (2 ^ (H - k.val) : ℝ) := by
    have h1 := (Finset.card_le_card hsub).trans_eq (card_aligned_origins k s)
    exact_mod_cast h1
  have hprod : (2 ^ (H - k.val) : ℝ) * (2 ^ k.val : ℝ) = (2 ^ H : ℝ) := by
    rw [← pow_add, Nat.sub_add_cancel k.isLt.le]
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  linarith [mul_le_mul_of_nonneg_right hcard (by positivity : (0 : ℝ) ≤ 2 ^ k.val)]

lemma sum_selProb_le_two {T H : ℕ} (hT : 1 ≤ T) (hN : 2 * T + 1 ≤ 2 ^ H)
    (mode : PresenceMode) (k : Fin H) :
    ∑ s : ZMod (2 ^ H), selProb T H mode k s ≤ 2 := by
  unfold selProb
  rw [← Finset.sum_div]
  have hswap :
      (∑ s : ZMod (2 ^ H),
        ((Finset.univ.filter (fun o : ZMod (2 ^ H) => isSelectedCell T H mode o k s = true)).card : ℝ)) =
      ∑ o : ZMod (2 ^ H),
        ((Finset.univ.filter (fun s : ZMod (2 ^ H) => isSelectedCell T H mode o k s = true)).card : ℝ) := by
    simp_rw [Finset.card_filter, Nat.cast_sum]
    rw [Finset.sum_comm]
  rw [hswap]
  have hle :
      (∑ o : ZMod (2 ^ H),
        ((Finset.univ.filter (fun s : ZMod (2 ^ H) => isSelectedCell T H mode o k s = true)).card : ℝ)) ≤
      ∑ _o : ZMod (2 ^ H), (2 : ℝ) := by
    refine Finset.sum_le_sum fun o _ => ?_
    exact_mod_cast card_selected_cells_le_two hT hN mode o k
  have : NeZero (2 ^ H) := ⟨by positivity⟩
  have hsum2 : (∑ _o : ZMod (2 ^ H), (2 : ℝ)) = 2 * (2 ^ H : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_comm]
    push_cast; rfl
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- Deterministic readout vector `v(k, s) = H * 2^k * p_{k, s}`. -/
noncomputable def readoutVec (T H : ℕ) (mode : PresenceMode) : HilbVec H :=
  fun k s => (H : ℝ) * (2 ^ k.val : ℝ) * selProb T H mode k s

/-- **Exact linear readout theorem**: `⟨v, e_c⟩ = f(c)` for all `-T ≤ c ≤ T` and both presence
modes (`threshold` and `nonzero`), whenever `2T + 1 ≤ 2^H`. -/
theorem ip_readoutVec_embedVec {T H : ℕ} (hH : 1 ≤ H) (hN : 2 * T + 1 ≤ 2 ^ H)
    (mode : PresenceMode) {c : ℤ} (hc : |c| ≤ (T : ℤ)) :
    ip H (readoutVec T H mode) (embedVec H c) = presence mode c := by
  have : NeZero (2 ^ H) := ⟨by positivity⟩
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  unfold ip readoutVec embedVec
  have hcancel : ∀ k : Fin H,
      (∑ s : ZMod (2 ^ H),
        (H : ℝ) * (2 ^ k.val : ℝ) * selProb T H mode k s *
          (if inCyclicInterval H k s (c : ZMod (2 ^ H)) then (1 : ℝ) else 0)) /
        ((H : ℝ) * (2 ^ k.val : ℝ)) =
      ∑ s : ZMod (2 ^ H),
        selProb T H mode k s *
          (if inCyclicInterval H k s (c : ZMod (2 ^ H)) then (1 : ℝ) else 0) := by
    intro k
    have hden : (H : ℝ) * (2 ^ k.val : ℝ) ≠ 0 := by positivity
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    field_simp [hden]
  simp_rw [hcancel]
  unfold selProb
  have hexpand :
      (∑ k : Fin H, ∑ s : ZMod (2 ^ H),
        ((Finset.univ.filter (fun o : ZMod (2 ^ H) => isSelectedCell T H mode o k s = true)).card : ℝ) /
          (2 ^ H : ℝ) *
          (if inCyclicInterval H k s (c : ZMod (2 ^ H)) then (1 : ℝ) else 0)) =
      (∑ o : ZMod (2 ^ H), ∑ k : Fin H, ∑ s : ZMod (2 ^ H),
        if isSelectedCell T H mode o k s && inCyclicInterval H k s (c : ZMod (2 ^ H))
        then (1 : ℝ) else 0) / (2 ^ H : ℝ) := by
    have hstep1 :
        ∀ k : Fin H, ∀ s : ZMod (2 ^ H),
          ((Finset.univ.filter (fun o : ZMod (2 ^ H) => isSelectedCell T H mode o k s = true)).card : ℝ) /
            (2 ^ H : ℝ) *
            (if inCyclicInterval H k s (c : ZMod (2 ^ H)) then (1 : ℝ) else 0) =
          (∑ o : ZMod (2 ^ H),
            if isSelectedCell T H mode o k s && inCyclicInterval H k s (c : ZMod (2 ^ H))
            then (1 : ℝ) else 0) / (2 ^ H : ℝ) := by
      intro k s
      rw [Finset.card_filter, Nat.cast_sum, div_mul_eq_mul_div, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun o _ => ?_
      cases isSelectedCell T H mode o k s <;> cases inCyclicInterval H k s (c : ZMod (2 ^ H)) <;> simp
    simp_rw [hstep1, ← Finset.sum_div]
    congr 1
    calc
      (∑ k : Fin H, ∑ s : ZMod (2 ^ H), ∑ o : ZMod (2 ^ H),
        if isSelectedCell T H mode o k s && inCyclicInterval H k s (c : ZMod (2 ^ H))
        then (1 : ℝ) else 0)
        = ∑ k : Fin H, ∑ o : ZMod (2 ^ H), ∑ s : ZMod (2 ^ H),
            if isSelectedCell T H mode o k s && inCyclicInterval H k s (c : ZMod (2 ^ H))
            then (1 : ℝ) else 0 := by
              refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = ∑ o : ZMod (2 ^ H), ∑ k : Fin H, ∑ s : ZMod (2 ^ H),
            if isSelectedCell T H mode o k s && inCyclicInterval H k s (c : ZMod (2 ^ H))
            then (1 : ℝ) else 0 := Finset.sum_comm
  rw [hexpand]
  simp_rw [sum_isSelectedCell_covering hN mode _ (c : ZMod (2 ^ H))]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have hNpos : (2 ^ H : ℝ) ≠ 0 := by positivity
  push_cast
  rw [mul_div_cancel_left₀ _ hNpos]
  exact inTarget_eq_presence hN mode hc

/-- **Readout norm bound**: `‖v‖² ≤ 2 H²` (hence `‖v‖ ≤ √2 H ≤ 2 H = B`). -/
theorem normSq_readoutVec_le {T H : ℕ} (hT : 1 ≤ T) (hN : 2 * T + 1 ≤ 2 ^ H)
    (mode : PresenceMode) :
    normSq H (readoutVec T H mode) ≤ 2 * (H : ℝ) ^ 2 := by
  have hH : 1 ≤ H := by
    by_contra h0
    have : H = 0 := by omega
    subst this; norm_num at hN; omega
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  unfold normSq ip readoutVec
  have hterm : ∀ k : Fin H,
      (∑ s : ZMod (2 ^ H),
        ((H : ℝ) * (2 ^ k.val : ℝ) * selProb T H mode k s) *
        ((H : ℝ) * (2 ^ k.val : ℝ) * selProb T H mode k s)) /
        ((H : ℝ) * (2 ^ k.val : ℝ)) ≤ 2 * (H : ℝ) := by
    intro k
    have hden : (H : ℝ) * (2 ^ k.val : ℝ) ≠ 0 := by positivity
    have hsimp :
        (∑ s : ZMod (2 ^ H),
          ((H : ℝ) * (2 ^ k.val : ℝ) * selProb T H mode k s) *
          ((H : ℝ) * (2 ^ k.val : ℝ) * selProb T H mode k s)) /
          ((H : ℝ) * (2 ^ k.val : ℝ)) =
        (H : ℝ) * ∑ s : ZMod (2 ^ H),
          ((2 ^ k.val : ℝ) * selProb T H mode k s) * selProb T H mode k s := by
      rw [Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      field_simp [hden]
    rw [hsimp]
    have hle1 :
        ∑ s : ZMod (2 ^ H), ((2 ^ k.val : ℝ) * selProb T H mode k s) * selProb T H mode k s ≤
          ∑ s : ZMod (2 ^ H), selProb T H mode k s := by
      refine Finset.sum_le_sum fun s _ => ?_
      have h1 : (2 ^ k.val : ℝ) * selProb T H mode k s ≤ 1 := by
        have hp := selProb_le_inv_pow T H mode k s
        have hpow : (0 : ℝ) < (2 ^ k.val : ℝ) := by positivity
        have hmul := mul_le_mul_of_nonneg_left hp hpow.le
        rwa [mul_one_div_cancel hpow.ne'] at hmul
      nlinarith [selProb_nonneg T H mode k s]
    have hle2 := hle1.trans (sum_selProb_le_two hT hN mode k)
    nlinarith
  calc
    (∑ k : Fin H,
      (∑ s : ZMod (2 ^ H),
        ((H : ℝ) * (2 ^ k.val : ℝ) * selProb T H mode k s) *
        ((H : ℝ) * (2 ^ k.val : ℝ) * selProb T H mode k s)) /
        ((H : ℝ) * (2 ^ k.val : ℝ)))
      ≤ ∑ _k : Fin H, 2 * (H : ℝ) := Finset.sum_le_sum fun k _ => hterm k
    _ = 2 * (H : ℝ) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- Corollary: `‖v‖ ≤ √2 * H`. -/
theorem hNorm_readoutVec_le_sqrt_two_mul {T H : ℕ} (hT : 1 ≤ T) (hN : 2 * T + 1 ≤ 2 ^ H)
    (mode : PresenceMode) :
    hNorm H (readoutVec T H mode) ≤ Real.sqrt 2 * (H : ℝ) := by
  unfold hNorm
  calc
    Real.sqrt (normSq H (readoutVec T H mode))
      ≤ Real.sqrt (2 * (H : ℝ) ^ 2) := Real.sqrt_le_sqrt (normSq_readoutVec_le hT hN mode)
    _ = Real.sqrt 2 * Real.sqrt ((H : ℝ) ^ 2) := Real.sqrt_mul (by norm_num) _
    _ = Real.sqrt 2 * (H : ℝ) := by rw [Real.sqrt_sq (Nat.cast_nonneg H)]

/-- Corollary: `‖v‖² ≤ (2 H)²` and `‖v‖ ≤ 2 H = B`. -/
theorem normSq_readoutVec_le_B_sq {T H : ℕ} (hT : 1 ≤ T) (hN : 2 * T + 1 ≤ 2 ^ H)
    (mode : PresenceMode) :
    normSq H (readoutVec T H mode) ≤ ((2 * H : ℕ) : ℝ) ^ 2 := by
  have h := normSq_readoutVec_le hT hN mode
  push_cast
  nlinarith

theorem hNorm_readoutVec_le_B {T H : ℕ} (hT : 1 ≤ T) (hN : 2 * T + 1 ≤ 2 ^ H)
    (mode : PresenceMode) :
    hNorm H (readoutVec T H mode) ≤ ((2 * H : ℕ) : ℝ) := by
  unfold hNorm
  calc
    Real.sqrt (normSq H (readoutVec T H mode))
      ≤ Real.sqrt (((2 * H : ℕ) : ℝ) ^ 2) := Real.sqrt_le_sqrt (normSq_readoutVec_le_B_sq hT hN mode)
    _ = ((2 * H : ℕ) : ℝ) := Real.sqrt_sq (by positivity)

end HilbertEmbedding

/-! ### Section 3: One-Atom Censored-Laplace Supermartingale Privacy Accounting -/

section PrivacyAccounting

/-! #### Elementary Real Inequalities and Floor Sensitivity -/

/-- Quadratic exponential upper bound: `exp x ≤ 1 + x + x^2` for `|x| ≤ 1`. -/
lemma exp_le_one_add_add_sq {x : ℝ} (hx : |x| ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  have hb := Real.exp_bound hx (n := 2) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    Nat.succ_eq_add_one, Nat.factorial_two, Nat.cast_ofNat] at hb
  norm_num at hb
  have hle : Real.exp x - (1 + x) ≤ x ^ 2 * (3 / 4 : ℝ) :=
    (le_abs_self _).trans hb
  nlinarith [sq_nonneg x]

lemma one_sub_exp_neg_ge_half {b : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ 1 / 4) :
    b / 2 ≤ 1 - Real.exp (-b) := by
  have habs : |-b| ≤ 1 := by rw [abs_neg, abs_of_nonneg hb0]; linarith
  have h := exp_le_one_add_add_sq habs
  nlinarith

lemma exp_neg_ge_half {u : ℝ} (hu : u ≤ 1 / 16) :
    (1 : ℝ) / 2 ≤ Real.exp (-u) := by
  have h := Real.add_one_le_exp (-u)
  linarith

lemma exp_sub_one_le_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) :
    Real.exp u - 1 ≤ 2 * u := by
  have habs : |u| ≤ 1 := by rw [abs_of_nonneg hu0]; linarith
  have h := exp_le_one_add_add_sq habs
  nlinarith

lemma abs_one_sub_exp_neg_le {ℓ lam : ℝ} (hℓ : |ℓ| ≤ lam) :
    |1 - Real.exp (-ℓ)| ≤ Real.exp lam - 1 := by
  have hlo : -lam ≤ ℓ := (abs_le.mp hℓ).1
  have hhi : ℓ ≤ lam := (abs_le.mp hℓ).2
  by_cases h0 : 0 ≤ ℓ
  · have hge : Real.exp (-ℓ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [abs_of_nonneg (by linarith)]
    have hprod : 1 - Real.exp (-ℓ) = Real.exp (-ℓ) * (Real.exp ℓ - 1) := by
      rw [mul_sub, mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [hprod]
    have h1 : Real.exp ℓ - 1 ≤ Real.exp lam - 1 := by linarith [Real.exp_le_exp.mpr hhi]
    have h2 : 0 ≤ Real.exp ℓ - 1 := by linarith [Real.one_le_exp h0]
    nlinarith [Real.exp_pos (-ℓ)]
  · push Not at h0
    have hge : 1 ≤ Real.exp (-ℓ) := Real.one_le_exp (by linarith)
    rw [abs_of_nonpos (by linarith), neg_sub]
    linarith [Real.exp_le_exp.mpr (show -ℓ ≤ lam by linarith)]

lemma sq_le_mul_abs_one_sub_exp_neg {ℓ lam : ℝ} (hlam : 0 ≤ lam) (hℓ : |ℓ| ≤ lam) :
    ℓ ^ 2 ≤ lam * Real.exp lam * |1 - Real.exp (-ℓ)| := by
  have hlo : -lam ≤ ℓ := (abs_le.mp hℓ).1
  have hhi : ℓ ≤ lam := (abs_le.mp hℓ).2
  have hlin : |ℓ| ≤ Real.exp lam * |1 - Real.exp (-ℓ)| := by
    by_cases h0 : 0 ≤ ℓ
    · rw [abs_of_nonneg h0, abs_of_nonneg (by linarith [Real.exp_le_one_iff.mpr (show -ℓ ≤ 0 by linarith)])]
      have hprod : 1 - Real.exp (-ℓ) = Real.exp (-ℓ) * (Real.exp ℓ - 1) := by
        rw [mul_sub, mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
      rw [hprod, ← mul_assoc, ← Real.exp_add]
      have hexp1 : 1 ≤ Real.exp (lam + -ℓ) := Real.one_le_exp (by linarith)
      have hexp2 : ℓ ≤ Real.exp ℓ - 1 := by linarith [Real.add_one_le_exp ℓ]
      nlinarith
    · push Not at h0
      rw [abs_of_neg h0, abs_of_nonpos (by linarith [Real.one_le_exp (show 0 ≤ -ℓ by linarith)]),
          neg_sub]
      have hexp1 : 1 ≤ Real.exp lam := Real.one_le_exp hlam
      have hexp2 : -ℓ ≤ Real.exp (-ℓ) - 1 := by linarith [Real.add_one_le_exp (-ℓ)]
      nlinarith
  calc
    ℓ ^ 2 = |ℓ| * |ℓ| := by rw [← sq, sq_abs]
    _ ≤ lam * (Real.exp lam * |1 - Real.exp (-ℓ)|) :=
        mul_le_mul hℓ hlin (abs_nonneg _) hlam
    _ = lam * Real.exp lam * |1 - Real.exp (-ℓ)| := by ring

/-- Exact integer-sensitivity preservation of `Int.floor`:
if `|x - y| ≤ Δ` for `Δ : ℕ`, then `|⌊x⌋ - ⌊y⌋| ≤ Δ` with zero loss. -/
lemma abs_floor_sub_floor_le {x y : ℝ} {Δ : ℕ} (h : |x - y| ≤ (Δ : ℝ)) :
    |⌊x⌋ - ⌊y⌋| ≤ (Δ : ℤ) := by
  have h1 : x - y ≤ (Δ : ℝ) := (abs_le.mp h).2
  have h2 : -(Δ : ℝ) ≤ x - y := (abs_le.mp h).1
  rw [abs_le]
  constructor
  · have hlt : (⌊y⌋ : ℝ) < ((⌊x⌋ + (Δ : ℤ) + 1 : ℤ) : ℝ) := by
      push_cast
      linarith [Int.floor_le y, Int.lt_floor_add_one x]
    have hlt_int : ⌊y⌋ < ⌊x⌋ + (Δ : ℤ) + 1 := by exact_mod_cast hlt
    omega
  · have hlt : (⌊x⌋ : ℝ) < ((⌊y⌋ + (Δ : ℤ) + 1 : ℤ) : ℝ) := by
      push_cast
      linarith [Int.floor_le x, Int.lt_floor_add_one y]
    have hlt_int : ⌊x⌋ < ⌊y⌋ + (Δ : ℤ) + 1 := by exact_mod_cast hlt
    omega

/-! #### Censored and Uncensored Discrete Laplace Distributions on `Option ℤ` -/

/-- Two-sided ratio bound `e^{-λ} Q(x) ≤ P(x) ≤ e^λ Q(x)` for two `PMF`s. -/
def PMFRatioBounded {Ω : Type*} (P Q : PMF Ω) (lam : ℝ) : Prop :=
  ∀ x : Ω,
    ENNReal.ofReal (Real.exp (-lam)) * Q x ≤ P x ∧
    P x ≤ ENNReal.ofReal (Real.exp lam) * Q x

lemma pmfRatioBounded_refl {Ω : Type*} (P : PMF Ω) {lam : ℝ} (hlam : 0 ≤ lam) :
    PMFRatioBounded P P lam := by
  intro x
  constructor
  · calc
      ENNReal.ofReal (Real.exp (-lam)) * P x
        ≤ ENNReal.ofReal 1 * P x := by gcongr; exact Real.exp_le_one_iff.mpr (by linarith)
      _ = P x := by simp
  · calc
      P x = ENNReal.ofReal 1 * P x := by simp
      _ ≤ ENNReal.ofReal (Real.exp lam) * P x := by gcongr; exact Real.one_le_exp hlam

lemma pmfRatioBounded_symm {Ω : Type*} {P Q : PMF Ω} {lam : ℝ}
    (h : PMFRatioBounded P Q lam) : PMFRatioBounded Q P lam := by
  intro x
  have hx := h x
  have hcancel : ENNReal.ofReal (Real.exp (-lam)) * ENNReal.ofReal (Real.exp lam) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, neg_add_cancel, Real.exp_zero,
        ENNReal.ofReal_one]
  have hcancel' : ENNReal.ofReal (Real.exp lam) * ENNReal.ofReal (Real.exp (-lam)) = 1 := by
    rw [mul_comm, hcancel]
  constructor
  · calc
      ENNReal.ofReal (Real.exp (-lam)) * P x
        ≤ ENNReal.ofReal (Real.exp (-lam)) * (ENNReal.ofReal (Real.exp lam) * Q x) := by
            gcongr; exact hx.2
      _ = (ENNReal.ofReal (Real.exp (-lam)) * ENNReal.ofReal (Real.exp lam)) * Q x :=
            (mul_assoc _ _ _).symm
      _ = Q x := by rw [hcancel, one_mul]
  · calc
      Q x = (ENNReal.ofReal (Real.exp lam) * ENNReal.ofReal (Real.exp (-lam))) * Q x := by
            rw [hcancel', one_mul]
      _ = ENNReal.ofReal (Real.exp lam) * (ENNReal.ofReal (Real.exp (-lam)) * Q x) :=
            mul_assoc _ _ _
      _ ≤ ENNReal.ofReal (Real.exp lam) * P x := by gcongr; exact hx.1

/-- Censoring map `y ↦ none` if `|y| < τ`, else `some y`. -/
noncomputable def censorInt (τ : ℝ) (y : ℤ) : Option ℤ :=
  if |(y : ℝ)| < τ then none else some y

/-- Censored discrete Laplace distribution centered at `c : ℤ` with rate `α > 0` and threshold `τ`. -/
noncomputable def censoredDiscLapPMF (α : ℝ) (hα : 0 < α) (τ : ℝ) (c : ℤ) : PMF (Option ℤ) :=
  (DPTheory.discLapPMF α hα).map (fun z => censorInt τ (c + z))

/-- Uncensored discrete Laplace distribution wrapped in `some` (never emits `none`). -/
noncomputable def someDiscLapPMF (α : ℝ) (hα : 0 < α) (c : ℤ) : PMF (Option ℤ) :=
  (DPTheory.discLapPMF α hα).map (fun z => some (c + z))

/-- Pointwise ratio bound for shifted discrete Laplace weights. -/
lemma discLapPMF_shift_ratio_le {α : ℝ} (hα : 0 < α) {Δ lam : ℝ}
    {c₁ c₂ : ℤ} (hdiff : (|c₁ - c₂| : ℝ) ≤ Δ) (hcal : α * Δ ≤ lam) (y : ℤ) :
    DPTheory.discLapPMF α hα (y - c₁) ≤
      ENNReal.ofReal (Real.exp lam) * DPTheory.discLapPMF α hα (y - c₂) := by
  rw [DPTheory.discLapPMF_apply, DPTheory.discLapPMF_apply,
      ← ENNReal.ofReal_mul (Real.exp_nonneg lam)]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold DPTheory.discLapWeight
  have hden_pos : 0 < 1 + Real.exp (-α) := by positivity
  have hnum_nonneg : 0 ≤ 1 - Real.exp (-α) := by
    linarith [Real.exp_le_one_iff.mpr (show -α ≤ 0 by linarith)]
  have htri : (|(y - c₂ : ℤ)| : ℝ) - (|(y - c₁ : ℤ)| : ℝ) ≤ (|c₁ - c₂| : ℝ) := by
    have htri_int : |y - c₂| - |y - c₁| ≤ |c₁ - c₂| := by
      have h1 : y - c₂ = (y - c₁) + (c₁ - c₂) := by ring
      have h2 := abs_add_le (y - c₁) (c₁ - c₂)
      rw [← h1] at h2
      linarith
    exact_mod_cast htri_int
  have hexp :
      Real.exp (-α * (|(y - c₁ : ℤ)| : ℝ)) ≤
        Real.exp lam * Real.exp (-α * (|(y - c₂ : ℤ)| : ℝ)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 : α * ((|(y - c₂ : ℤ)| : ℝ) - (|(y - c₁ : ℤ)| : ℝ)) ≤ α * Δ :=
      mul_le_mul_of_nonneg_left (htri.trans hdiff) hα.le
    linarith
  have hfac_nonneg : 0 ≤ (1 - Real.exp (-α)) / (1 + Real.exp (-α)) :=
    div_nonneg hnum_nonneg hden_pos.le
  calc
    (1 - Real.exp (-α)) / (1 + Real.exp (-α)) * Real.exp (-α * (|(y - c₁ : ℤ)| : ℝ))
      ≤ (1 - Real.exp (-α)) / (1 + Real.exp (-α)) *
          (Real.exp lam * Real.exp (-α * (|(y - c₂ : ℤ)| : ℝ))) :=
        mul_le_mul_of_nonneg_left hexp hfac_nonneg
    _ = Real.exp lam *
          ((1 - Real.exp (-α)) / (1 + Real.exp (-α)) * Real.exp (-α * (|(y - c₂ : ℤ)| : ℝ))) := by
        ring

/-- Any post-processing `f : ℤ → Ω` applied to shifted `discLapPMF` preserves the exact two-sided
`PMFRatioBounded` guarantee (covering both censored and uncensored Laplace steps!). -/
lemma discLap_map_ratioBounded {Ω : Type*} {α : ℝ} (hα : 0 < α) {Δ lam : ℝ}
    (f : ℤ → Ω) {c₁ c₂ : ℤ} (hdiff : (|c₁ - c₂| : ℝ) ≤ Δ) (hcal : α * Δ ≤ lam) :
    PMFRatioBounded
      ((DPTheory.discLapPMF α hα).map (fun z => f (c₁ + z)))
      ((DPTheory.discLapPMF α hα).map (fun z => f (c₂ + z))) lam := by
  classical
  have hone : ∀ a b : ℤ, (|a - b| : ℝ) ≤ Δ → ∀ o : Ω,
      ((DPTheory.discLapPMF α hα).map (fun z => f (a + z))) o ≤
        ENNReal.ofReal (Real.exp lam) *
          ((DPTheory.discLapPMF α hα).map (fun z => f (b + z))) o := by
    intro a b hab o
    rw [PMF.map_apply, PMF.map_apply]
    have hreidx : ∀ c : ℤ,
        (∑' z : ℤ, if o = f (c + z) then DPTheory.discLapPMF α hα z else 0) =
          ∑' y : ℤ, if o = f y then DPTheory.discLapPMF α hα (y - c) else 0 := by
      intro c
      calc
        (∑' z : ℤ, if o = f (c + z) then DPTheory.discLapPMF α hα z else 0)
          = ∑' z : ℤ, if o = f ((Equiv.addLeft c) z) then
              DPTheory.discLapPMF α hα ((Equiv.addLeft c) z - c) else 0 :=
            tsum_congr fun z => by simp
        _ = ∑' y : ℤ, if o = f y then DPTheory.discLapPMF α hα (y - c) else 0 :=
            (Equiv.addLeft c).tsum_eq (fun y : ℤ => if o = f y then DPTheory.discLapPMF α hα (y - c) else 0)
    rw [hreidx a, hreidx b, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun y => ?_
    split_ifs
    · exact discLapPMF_shift_ratio_le hα hab hcal y
    · simp
  intro o
  have h12 := hone c₁ c₂ hdiff o
  have h21 := hone c₂ c₁ (by rwa [abs_sub_comm]) o
  have hcancel : ENNReal.ofReal (Real.exp (-lam)) * ENNReal.ofReal (Real.exp lam) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, neg_add_cancel, Real.exp_zero,
        ENNReal.ofReal_one]
  refine ⟨?_, h12⟩
  calc
    ENNReal.ofReal (Real.exp (-lam)) *
        ((DPTheory.discLapPMF α hα).map (fun z => f (c₂ + z))) o
      ≤ ENNReal.ofReal (Real.exp (-lam)) *
          (ENNReal.ofReal (Real.exp lam) *
            ((DPTheory.discLapPMF α hα).map (fun z => f (c₁ + z))) o) := by gcongr
    _ = ((DPTheory.discLapPMF α hα).map (fun z => f (c₁ + z))) o := by
          rw [← mul_assoc, hcancel, one_mul]

/-- Censored discrete Laplace satisfies `PMFRatioBounded` on BOTH `none` and `some y`. -/
theorem censoredDiscLapPMF_ratioBounded {α : ℝ} (hα : 0 < α) (τ : ℝ) {Δ lam : ℝ}
    {c₁ c₂ : ℤ} (hdiff : (|c₁ - c₂| : ℝ) ≤ Δ) (hcal : α * Δ ≤ lam) :
    PMFRatioBounded (censoredDiscLapPMF α hα τ c₁) (censoredDiscLapPMF α hα τ c₂) lam :=
  discLap_map_ratioBounded hα (censorInt τ) hdiff hcal

/-- Uncensored discrete Laplace wrapped in `some` satisfies `PMFRatioBounded`. -/
theorem someDiscLapPMF_ratioBounded {α : ℝ} (hα : 0 < α) {Δ lam : ℝ}
    {c₁ c₂ : ℤ} (hdiff : (|c₁ - c₂| : ℝ) ≤ Δ) (hcal : α * Δ ≤ lam) :
    PMFRatioBounded (someDiscLapPMF α hα c₁) (someDiscLapPMF α hα c₂) lam :=
  discLap_map_ratioBounded hα some hdiff hcal

/-! #### Single-Step One-Atom MGF Contraction Lemma -/

/-- Pointwise log-likelihood ratio `log (P(x) / Q(x))` (`0` outside the support of `P`). -/
noncomputable def pmfLLR {Ω : Type*} (P Q : PMF Ω) (x : Ω) : ℝ :=
  if P x = 0 then 0 else Real.log ((P x).toReal / (Q x).toReal)

lemma pmf_toReal_summable {Ω : Type*} (P : PMF Ω) :
    Summable (fun x : Ω => (P x).toReal) := by
  have htsum : ∑' x : Ω, P x = 1 := P.tsum_coe
  exact ENNReal.summable_toReal (by rw [htsum]; exact ENNReal.one_ne_top)

lemma pmf_tsum_toReal {Ω : Type*} (P : PMF Ω) :
    ∑' x : Ω, (P x).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq (fun x => P.apply_ne_top x), P.tsum_coe, ENNReal.toReal_one]

lemma pmfRatioBounded_support_iff {Ω : Type*} {P Q : PMF Ω} {lam : ℝ}
    (h : PMFRatioBounded P Q lam) (x : Ω) : P x = 0 ↔ Q x = 0 := by
  have hx := h x
  have hexp_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (Real.exp (-lam)) :=
    ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  constructor
  · intro hP
    rw [hP] at hx
    have h0 : ENNReal.ofReal (Real.exp (-lam)) * Q x = 0 := le_antisymm hx.1 zero_le
    rcases mul_eq_zero.mp h0 with hbad | hQ
    · exact absurd hbad hexp_pos.ne'
    · exact hQ
  · intro hQ
    have hle : P x ≤ 0 := by simpa [hQ] using hx.2
    exact le_antisymm hle zero_le

lemma pmfRatioBounded_abs_llr_le {Ω : Type*} {P Q : PMF Ω} {lam : ℝ}
    (hlam : 0 ≤ lam) (h : PMFRatioBounded P Q lam) (x : Ω) :
    |pmfLLR P Q x| ≤ lam := by
  unfold pmfLLR
  split_ifs with hP
  · simpa using hlam
  · have hQ : Q x ≠ 0 := mt (pmfRatioBounded_support_iff h x).mpr hP
    have hPpos : 0 < (P x).toReal := ENNReal.toReal_pos hP (P.apply_ne_top x)
    have hQpos : 0 < (Q x).toReal := ENNReal.toReal_pos hQ (Q.apply_ne_top x)
    have hx := h x
    have hlo : Real.exp (-lam) * (Q x).toReal ≤ (P x).toReal := by
      have htr := ENNReal.toReal_mono (P.apply_ne_top x) hx.1
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)] at htr
    have hhi : (P x).toReal ≤ Real.exp lam * (Q x).toReal := by
      have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Q.apply_ne_top x)) hx.2
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)] at htr
    rw [abs_le]
    constructor
    · rw [Real.le_log_iff_exp_le (div_pos hPpos hQpos), le_div_iff₀ hQpos]
      exact hlo
    · rw [Real.log_le_iff_le_exp (div_pos hPpos hQpos), div_le_iff₀ hQpos]
      exact hhi

lemma pmfRatioBounded_mul_exp_neg_llr {Ω : Type*} {P Q : PMF Ω} {lam : ℝ}
    (h : PMFRatioBounded P Q lam) (x : Ω) :
    (P x).toReal * Real.exp (-(pmfLLR P Q x)) = (Q x).toReal := by
  unfold pmfLLR
  split_ifs with hP
  · have hQ : Q x = 0 := (pmfRatioBounded_support_iff h x).mp hP
    simp [hP, hQ]
  · have hQ : Q x ≠ 0 := mt (pmfRatioBounded_support_iff h x).mpr hP
    have hPpos : 0 < (P x).toReal := ENNReal.toReal_pos hP (P.apply_ne_top x)
    have hQpos : 0 < (Q x).toReal := ENNReal.toReal_pos hQ (Q.apply_ne_top x)
    rw [Real.exp_neg, Real.exp_log (div_pos hPpos hQpos), inv_div]
    field_simp [hPpos.ne']

/-- **Single-Step One-Atom MGF Contraction Lemma**:
For any `P, Q : PMF Ω` with `e^{-λ} Q ≤ P ≤ e^λ Q`, any predicate `isNull : Ω → Bool` holding
on at most ONE element of `Ω`, and `a ≥ 1`, `λ ≥ 0`, `a λ ≤ 1/16`, putting `b = 64 a² λ²`:
`∑' x, P(x) * exp(a * ℓ(x) - b * 1_{¬ isNull x}) ≤ 1`. -/
theorem oneAtom_step_mgf_le_one {Ω : Type*} {P Q : PMF Ω}
    {isNull : Ω → Bool} (hAtom : ∀ x y : Ω, isNull x = true → isNull y = true → x = y)
    {a lam : ℝ} (ha : 1 ≤ a) (hlam : 0 ≤ lam) (hal : a * lam ≤ 1 / 16)
    (hRatio : PMFRatioBounded P Q lam) :
    ∑' x : Ω, P x *
      ENNReal.ofReal (Real.exp (a * pmfLLR P Q x -
        (64 * a ^ 2 * lam ^ 2) * (if isNull x then 0 else 1))) ≤ 1 := by
  set b : ℝ := 64 * a ^ 2 * lam ^ 2
  have hlam_le : lam ≤ 1 / 16 := by nlinarith
  have hb0 : 0 ≤ b := by positivity
  have hb_le : b ≤ 1 / 4 := by
    have hal0 : 0 ≤ a * lam := mul_nonneg (by linarith) hlam
    have h1 : (a * lam) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by nlinarith
    have h2 : b = 64 * (a * lam) ^ 2 := by dsimp only [b]; ring
    linarith
  have hsumP : Summable (fun x : Ω => (P x).toReal) := pmf_toReal_summable P
  have hsumQ : Summable (fun x : Ω => (Q x).toReal) := pmf_toReal_summable Q
  -- Non-null mass `p` under `P`
  let nonNullP : Ω → ℝ := fun x => if isNull x then 0 else (P x).toReal
  have hsum_nonNullP : Summable nonNullP := by
    refine Summable.of_nonneg_of_le (fun x => by dsimp [nonNullP]; split_ifs <;> positivity)
      (fun x => by dsimp [nonNullP]; split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
      hsumP
  set p : ℝ := ∑' x : Ω, nonNullP x
  have hp0 : 0 ≤ p := tsum_nonneg fun x => by dsimp [nonNullP]; split_ifs <;> positivity
  -- Helper: pointwise `|(P x).toReal - (Q x).toReal| ≤ (P x).toReal * (exp lam - 1)`.
  have hdiff_pt : ∀ x : Ω, |(P x).toReal - (Q x).toReal| ≤ (P x).toReal * (Real.exp lam - 1) := by
    intro x
    have h1 : (P x).toReal - (Q x).toReal = (P x).toReal * (1 - Real.exp (-(pmfLLR P Q x))) := by
      rw [mul_sub, mul_one, pmfRatioBounded_mul_exp_neg_llr hRatio x]
    rw [h1, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left
      (abs_one_sub_exp_neg_le (pmfRatioBounded_abs_llr_le hlam hRatio x))
      ENNReal.toReal_nonneg
  have hsum_abs_diff : Summable (fun x : Ω => |(P x).toReal - (Q x).toReal|) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hdiff_pt ?_
    exact hsumP.mul_right _
  have hsum_off_abs : Summable (fun x : Ω => if isNull x then 0 else |(P x).toReal - (Q x).toReal|) := by
    refine Summable.of_nonneg_of_le (fun x => by split_ifs <;> positivity)
      (fun x => by split_ifs <;> [exact abs_nonneg _; exact le_rfl]) hsum_abs_diff
  have hsum_off_diff : Summable (fun x : Ω => if isNull x then 0 else (P x).toReal - (Q x).toReal) :=
    Summable.of_abs (by
      have heq : (fun x : Ω => |if isNull x then (0 : ℝ) else (P x).toReal - (Q x).toReal|) =
          (fun x : Ω => if isNull x then 0 else |(P x).toReal - (Q x).toReal|) := by
        ext x; split_ifs <;> simp
      rw [heq]; exact hsum_off_abs)
  -- Step 1: Total variation bound `∑' x, |P x - Q x| ≤ 2 p (exp lam - 1) ≤ 4 p lam`.
  have hoff_le :
      (∑' x : Ω, if isNull x then 0 else |(P x).toReal - (Q x).toReal|) ≤
        p * (Real.exp lam - 1) := by
    calc
      (∑' x : Ω, if isNull x then 0 else |(P x).toReal - (Q x).toReal|)
        ≤ ∑' x : Ω, nonNullP x * (Real.exp lam - 1) := by
          refine Summable.tsum_le_tsum (fun x => ?_) hsum_off_abs (hsum_nonNullP.mul_right _)
          dsimp only [nonNullP]
          split_ifs
          · simp
          · exact hdiff_pt x
      _ = p * (Real.exp lam - 1) := tsum_mul_right
  have htv_le : (∑' x : Ω, |(P x).toReal - (Q x).toReal|) ≤ 4 * p * lam := by
    have hsplit :
        (∑' x : Ω, |(P x).toReal - (Q x).toReal|) =
          (∑' x : Ω, if isNull x then |(P x).toReal - (Q x).toReal| else 0) +
          (∑' x : Ω, if isNull x then 0 else |(P x).toReal - (Q x).toReal|) := by
      have hsum_on : Summable (fun x : Ω => if isNull x then |(P x).toReal - (Q x).toReal| else 0) :=
        Summable.of_nonneg_of_le (fun x => by split_ifs <;> positivity)
          (fun x => by split_ifs <;> [exact le_rfl; exact abs_nonneg _]) hsum_abs_diff
      rw [← hsum_on.tsum_add hsum_off_abs]
      refine tsum_congr fun x => ?_
      split_ifs <;> ring
    have hon_le :
        (∑' x : Ω, if isNull x then |(P x).toReal - (Q x).toReal| else 0) ≤
          p * (Real.exp lam - 1) := by
      by_cases hex : ∃ x₀ : Ω, isNull x₀ = true
      · rcases hex with ⟨x₀, hx₀⟩
        have htsum_single :
            (∑' x : Ω, if isNull x then |(P x).toReal - (Q x).toReal| else 0) =
              |(P x₀).toReal - (Q x₀).toReal| := by
          rw [tsum_eq_single x₀]
          · simp [hx₀]
          · intro x hx
            have hfalse : isNull x = false := by
              cases hix : isNull x
              · rfl
              · exact absurd (hAtom x x₀ hix hx₀) hx
            simp [hfalse]
        rw [htsum_single]
        -- Since `∑' x, (P x - Q x) = 1 - 1 = 0`, we have `P x₀ - Q x₀ = - ∑'_{x ≠ x₀} (P x - Q x)`.
        have hzero_sum : ∑' x : Ω, ((P x).toReal - (Q x).toReal) = 0 := by
          rw [hsumP.tsum_sub hsumQ, pmf_tsum_toReal, pmf_tsum_toReal, sub_self]
        have hsum_on_diff :
            Summable (fun x : Ω => if isNull x then (P x).toReal - (Q x).toReal else 0) := by
          refine Summable.of_abs ?_
          have heq : (fun x : Ω => |if isNull x then (P x).toReal - (Q x).toReal else 0|) =
              (fun x : Ω => if isNull x then |(P x).toReal - (Q x).toReal| else 0) := by
            ext x; split_ifs <;> simp
          rw [heq]
          exact Summable.of_nonneg_of_le (fun x => by split_ifs <;> positivity)
            (fun x => by split_ifs <;> [exact le_rfl; exact abs_nonneg _]) hsum_abs_diff
        have hsplit_diff :
            (∑' x : Ω, ((P x).toReal - (Q x).toReal)) =
              ((P x₀).toReal - (Q x₀).toReal) +
                (∑' x : Ω, if isNull x then 0 else (P x).toReal - (Q x).toReal) := by
          have hs1 :
              (∑' x : Ω, if isNull x then (P x).toReal - (Q x).toReal else 0) =
                (P x₀).toReal - (Q x₀).toReal := by
            rw [tsum_eq_single x₀]
            · simp [hx₀]
            · intro x hx
              have hfalse : isNull x = false := by
                cases hix : isNull x
                · rfl
                · exact absurd (hAtom x x₀ hix hx₀) hx
              simp [hfalse]
          rw [← hs1, ← hsum_on_diff.tsum_add hsum_off_diff]
          refine tsum_congr fun x => ?_
          split_ifs <;> ring
        have heq_neg :
            (P x₀).toReal - (Q x₀).toReal =
              -(∑' x : Ω, if isNull x then 0 else (P x).toReal - (Q x).toReal) := by
          linarith
        rw [heq_neg, abs_neg]
        have habs_tsum :
            |∑' x : Ω, if isNull x then 0 else (P x).toReal - (Q x).toReal| ≤
              ∑' x : Ω, |if isNull x then (0 : ℝ) else (P x).toReal - (Q x).toReal| := by
          have hnorm := norm_tsum_le_tsum_norm (by
            have heq : (fun x : Ω => ‖if isNull x then (0 : ℝ) else (P x).toReal - (Q x).toReal‖) =
                (fun x : Ω => if isNull x then 0 else |(P x).toReal - (Q x).toReal|) := by
              ext x; simp [Real.norm_eq_abs]; split_ifs <;> simp
            rw [heq]; exact hsum_off_abs)
          simpa only [Real.norm_eq_abs] using hnorm
        have heq_abs :
            (∑' x : Ω, |if isNull x then (0 : ℝ) else (P x).toReal - (Q x).toReal|) =
              ∑' x : Ω, if isNull x then 0 else |(P x).toReal - (Q x).toReal| := by
          refine tsum_congr fun x => ?_; split_ifs <;> simp
        rw [heq_abs] at habs_tsum
        exact habs_tsum.trans hoff_le
      · push Not at hex
        have hzero : (∑' x : Ω, if isNull x then |(P x).toReal - (Q x).toReal| else 0) = 0 := by
          exact (tsum_congr fun x => by simp [Bool.eq_false_iff.mpr (hex x)]).trans tsum_zero
        rw [hzero]
        exact mul_nonneg hp0 (by linarith [Real.one_le_exp hlam])
    have hexp_bound : Real.exp lam - 1 ≤ 2 * lam :=
      exp_sub_one_le_two_mul hlam (by linarith)
    nlinarith
  -- Step 2: Second moment bound `E[ℓ²] ≤ 8 p λ²`.
  have hsum_sq : Summable (fun x : Ω => (P x).toReal * (pmfLLR P Q x) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun x => by positivity) (fun x => ?_) (hsumP.mul_right (lam ^ 2))
    have hℓ := pmfRatioBounded_abs_llr_le hlam hRatio x
    have hsq : (pmfLLR P Q x) ^ 2 ≤ lam ^ 2 := by rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (pmfLLR P Q x)]) hℓ
    exact mul_le_mul_of_nonneg_left hsq ENNReal.toReal_nonneg
  have hsq_le : (∑' x : Ω, (P x).toReal * (pmfLLR P Q x) ^ 2) ≤ 8 * p * lam ^ 2 := by
    have hpt : ∀ x : Ω,
        (P x).toReal * (pmfLLR P Q x) ^ 2 ≤
          (lam * Real.exp lam) * |(P x).toReal - (Q x).toReal| := by
      intro x
      have h1 : (P x).toReal - (Q x).toReal = (P x).toReal * (1 - Real.exp (-(pmfLLR P Q x))) := by
        rw [mul_sub, mul_one, pmfRatioBounded_mul_exp_neg_llr hRatio x]
      rw [h1, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      have h2 := sq_le_mul_abs_one_sub_exp_neg hlam (pmfRatioBounded_abs_llr_le hlam hRatio x)
      have h3 := mul_le_mul_of_nonneg_left h2 (ENNReal.toReal_nonneg (a := P x))
      linarith
    have htsum_le :
        (∑' x : Ω, (P x).toReal * (pmfLLR P Q x) ^ 2) ≤
          (lam * Real.exp lam) * (∑' x : Ω, |(P x).toReal - (Q x).toReal|) := by
      rw [← tsum_mul_left]
      exact Summable.tsum_le_tsum hpt hsum_sq (hsum_abs_diff.mul_left _)
    have hexp_le_two : Real.exp lam ≤ 2 := by
      have := exp_sub_one_le_two_mul hlam (by linarith)
      linarith
    have hstep1 :
        (lam * Real.exp lam) * (∑' x : Ω, |(P x).toReal - (Q x).toReal|) ≤
          (lam * Real.exp lam) * (4 * p * lam) :=
      mul_le_mul_of_nonneg_left htv_le (by positivity)
    have hstep2 : (lam * Real.exp lam) * (4 * p * lam) ≤ (lam * 2) * (4 * p * lam) := by
      have : 0 ≤ 4 * p * lam * lam := by positivity
      nlinarith
    linarith
  -- Step 3: First moment bound `E[ℓ] ≤ E[ℓ²]`.
  have hsum_lin : Summable (fun x : Ω => (P x).toReal * pmfLLR P Q x) := by
    refine Summable.of_abs ?_
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun x => ?_) (hsumP.mul_right lam)
    rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (pmfRatioBounded_abs_llr_le hlam hRatio x) ENNReal.toReal_nonneg
  have hlin_le : (∑' x : Ω, (P x).toReal * pmfLLR P Q x) ≤
      ∑' x : Ω, (P x).toReal * (pmfLLR P Q x) ^ 2 := by
    have hpt : ∀ x : Ω,
        (Q x).toReal ≤ (P x).toReal - (P x).toReal * pmfLLR P Q x +
          (P x).toReal * (pmfLLR P Q x) ^ 2 := by
      intro x
      rw [← pmfRatioBounded_mul_exp_neg_llr hRatio x]
      have hℓ : |-(pmfLLR P Q x)| ≤ 1 := by
        rw [abs_neg]; exact (pmfRatioBounded_abs_llr_le hlam hRatio x).trans (by linarith)
      have hexp := exp_le_one_add_add_sq hℓ
      have hmul := mul_le_mul_of_nonneg_left hexp (ENNReal.toReal_nonneg (a := P x))
      linarith
    have htsum_rhs := (hsumP.sub hsum_lin).add hsum_sq
    have hle := Summable.tsum_le_tsum hpt hsumQ htsum_rhs
    rw [pmf_tsum_toReal, (hsumP.sub hsum_lin).tsum_add hsum_sq, hsumP.tsum_sub hsum_lin,
        pmf_tsum_toReal] at hle
    linarith
  -- Step 4: MGF upper bound `E[exp(a ℓ)] ≤ 1 + 16 a² λ² p`.
  have hsum_expA : Summable (fun x : Ω => (P x).toReal * Real.exp (a * pmfLLR P Q x)) := by
    refine Summable.of_nonneg_of_le (fun x => by positivity) (fun x => ?_)
      (hsumP.mul_right (Real.exp (a * lam)))
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ENNReal.toReal_nonneg
    have hℓ := (abs_le.mp (pmfRatioBounded_abs_llr_le hlam hRatio x)).2
    nlinarith
  have hexpA_le :
      (∑' x : Ω, (P x).toReal * Real.exp (a * pmfLLR P Q x)) ≤
        1 + 16 * a ^ 2 * lam ^ 2 * p := by
    have hpt : ∀ x : Ω,
        (P x).toReal * Real.exp (a * pmfLLR P Q x) ≤
          (P x).toReal + a * ((P x).toReal * pmfLLR P Q x) +
            a ^ 2 * ((P x).toReal * (pmfLLR P Q x) ^ 2) := by
      intro x
      have hax : |a * pmfLLR P Q x| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg (by linarith)]
        have hℓ := pmfRatioBounded_abs_llr_le hlam hRatio x
        nlinarith
      have h1 := exp_le_one_add_add_sq hax
      have h2 := mul_le_mul_of_nonneg_left h1 (ENNReal.toReal_nonneg (a := P x))
      linarith
    have hsum_rhs := (hsumP.add (hsum_lin.mul_left a)).add (hsum_sq.mul_left (a ^ 2))
    have hle := Summable.tsum_le_tsum hpt hsum_expA hsum_rhs
    rw [(hsumP.add (hsum_lin.mul_left a)).tsum_add (hsum_sq.mul_left (a ^ 2)),
        hsumP.tsum_add (hsum_lin.mul_left a), pmf_tsum_toReal,
        tsum_mul_left, tsum_mul_left] at hle
    have hsq_nn : 0 ≤ ∑' x : Ω, (P x).toReal * (pmfLLR P Q x) ^ 2 :=
      tsum_nonneg fun x => by positivity
    have ha_le_sq : a ≤ a ^ 2 := by nlinarith
    nlinarith
  -- Step 5: Penalized MGF bound `E[exp(a ℓ - b I)] ≤ 1` in `ℝ`, then lift to `ℝ≥0∞`.
  have hsum_pen : Summable (fun x : Ω =>
      (P x).toReal * Real.exp (a * pmfLLR P Q x - b * (if isNull x then 0 else 1))) := by
    refine Summable.of_nonneg_of_le (fun x => by positivity) (fun x => ?_) hsum_expA
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ENNReal.toReal_nonneg
    split_ifs <;> linarith
  have hpen_real :
      (∑' x : Ω, (P x).toReal *
        Real.exp (a * pmfLLR P Q x - b * (if isNull x then 0 else 1))) ≤ 1 := by
    let cpen : ℝ := (1 - Real.exp (-b)) * Real.exp (-(a * lam))
    have hpt : ∀ x : Ω,
        (P x).toReal * Real.exp (a * pmfLLR P Q x - b * (if isNull x then 0 else 1)) ≤
          (P x).toReal * Real.exp (a * pmfLLR P Q x) - cpen * nonNullP x := by
      intro x
      dsimp only [nonNullP, cpen]
      split_ifs with hx
      · simp
      · have hdecomp :
            Real.exp (a * pmfLLR P Q x - b * 1) =
              Real.exp (a * pmfLLR P Q x) - (1 - Real.exp (-b)) * Real.exp (a * pmfLLR P Q x) := by
          rw [mul_one, sub_eq_add_neg, Real.exp_add]
          ring
        rw [hdecomp, mul_sub]
        have hlo : -(a * lam) ≤ a * pmfLLR P Q x := by
          have := (abs_le.mp (pmfRatioBounded_abs_llr_le hlam hRatio x)).1
          nlinarith
        have hexp_ge : Real.exp (-(a * lam)) ≤ Real.exp (a * pmfLLR P Q x) :=
          Real.exp_le_exp.mpr hlo
        have h1b_nn : 0 ≤ 1 - Real.exp (-b) := by
          linarith [Real.exp_le_one_iff.mpr (show -b ≤ 0 by linarith)]
        have hterm :
            (1 - Real.exp (-b)) * Real.exp (-(a * lam)) * (P x).toReal ≤
              (P x).toReal * ((1 - Real.exp (-b)) * Real.exp (a * pmfLLR P Q x)) := by
          have hmul := mul_le_mul_of_nonneg_left hexp_ge h1b_nn
          have hmul2 := mul_le_mul_of_nonneg_right hmul (ENNReal.toReal_nonneg (a := P x))
          linarith
        linarith
    have hle := Summable.tsum_le_tsum hpt hsum_pen (hsum_expA.sub (hsum_nonNullP.mul_left cpen))
    rw [hsum_expA.tsum_sub (hsum_nonNullP.mul_left cpen), tsum_mul_left] at hle
    have h1b : b / 2 ≤ 1 - Real.exp (-b) := one_sub_exp_neg_ge_half hb0 hb_le
    have heal : (1 : ℝ) / 2 ≤ Real.exp (-(a * lam)) := exp_neg_ge_half hal
    have hcpen : b / 4 ≤ cpen := by
      dsimp only [cpen]
      nlinarith
    have hcancel : 16 * a ^ 2 * lam ^ 2 * p ≤ cpen * p := by
      have : b / 4 = 16 * a ^ 2 * lam ^ 2 := by dsimp only [b]; ring
      nlinarith
    linarith
  -- Lift from `ℝ` to `ℝ≥0∞`.
  have hlift :
      (∑' x : Ω, P x *
        ENNReal.ofReal (Real.exp (a * pmfLLR P Q x - b * (if isNull x then 0 else 1)))) =
      ENNReal.ofReal (∑' x : Ω, (P x).toReal *
        Real.exp (a * pmfLLR P Q x - b * (if isNull x then 0 else 1))) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun x => by positivity) hsum_pen]
    refine tsum_congr fun x => ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (P.apply_ne_top x)]
  rw [hlift]
  exact (ENNReal.ofReal_le_ofReal hpen_real).trans_eq ENNReal.ofReal_one

/-! #### Adaptive `m`-Step Transcript Process and Supermartingale Privacy Theorem -/

/-- Discrete measurable space on `Option ℤ` (used for censored/uncensored discrete Laplace steps). -/
instance instMeasurableSpaceOptionInt : MeasurableSpace (Option ℤ) := ⊤

instance instDiscreteMeasurableSpaceOptionInt : DiscreteMeasurableSpace (Option ℤ) :=
  ⟨fun _ => trivial⟩

/-- Prefix of a length-`m` transcript on its first `k` coordinates (`k ≤ m`). -/
def transcriptPrefix {Ω : Type*} {m : ℕ} (k : ℕ) (hk : k ≤ m) (ω : Fin m → Ω) : Fin k → Ω :=
  fun i => ω ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩

/-- Adaptive `m`-step transcript distribution built sequentially via `PMF.bind` and `Fin.snoc`. -/
noncomputable def adaptivePMF (step : (k : ℕ) → (Fin k → Option ℤ) → PMF (Option ℤ)) :
    (m : ℕ) → PMF (Fin m → Option ℤ)
  | 0 => PMF.pure Fin.elim0
  | m + 1 => (adaptivePMF step m).bind fun hist => (step m hist).map (Fin.snoc hist)

/-- Exact product formula for `adaptivePMF` at step `m + 1`. -/
lemma adaptivePMF_apply_succ (step : (k : ℕ) → (Fin k → Option ℤ) → PMF (Option ℤ))
    (m : ℕ) (ω : Fin (m + 1) → Option ℤ) :
    adaptivePMF step (m + 1) ω =
      adaptivePMF step m (Fin.init ω) * step m (Fin.init ω) (ω (Fin.last m)) := by
  classical
  change ((adaptivePMF step m).bind fun hist => (step m hist).map (Fin.snoc hist)) ω = _
  rw [PMF.bind_apply]
  have hsingle : ∀ hist : Fin m → Option ℤ, hist ≠ Fin.init ω →
      adaptivePMF step m hist * ((step m hist).map (Fin.snoc hist)) ω = 0 := by
    intro hist hne
    have hmap0 : ((step m hist).map (Fin.snoc hist)) ω = 0 := by
      rw [PMF.map_apply]
      refine (tsum_congr fun y => ?_).trans tsum_zero
      split_ifs with heq
      · exfalso
        apply hne
        have hinit := congrArg Fin.init heq
        simpa [Fin.init_snoc] using hinit.symm
      · rfl
    rw [hmap0, mul_zero]
  rw [tsum_eq_single (Fin.init ω) hsingle]
  congr 1
  rw [PMF.map_apply]
  have hsingle_y : ∀ y : Option ℤ, y ≠ ω (Fin.last m) →
      (if ω = Fin.snoc (Fin.init ω) y then step m (Fin.init ω) y else 0) = 0 := by
    intro y hy
    split_ifs with heq
    · exfalso
      apply hy
      have hlast := congrArg (fun f => f (Fin.last m)) heq
      simpa [Fin.snoc_last] using hlast.symm
    · rfl
  refine (tsum_eq_single (ω (Fin.last m)) fun y hy => ?_).trans ?_
  · convert hsingle_y y hy
  · split_ifs with h
    · rfl
    · exact absurd (Fin.snoc_init_self ω).symm h

/-- Marginalizing `adaptivePMF` at `m + 1` onto `Fin.init` recovers `adaptivePMF` at `m`. -/
lemma adaptivePMF_map_init (step : (k : ℕ) → (Fin k → Option ℤ) → PMF (Option ℤ)) (m : ℕ) :
    (adaptivePMF step (m + 1)).map Fin.init = adaptivePMF step m := by
  classical
  ext hist
  rw [PMF.map_apply]
  let e : (Fin m → Option ℤ) × Option ℤ ≃ (Fin (m + 1) → Option ℤ) :=
    { toFun := fun q => Fin.snoc q.1 q.2
      invFun := fun ω => (Fin.init ω, ω (Fin.last m))
      left_inv := fun q => by ext <;> simp [Fin.init_snoc, Fin.snoc_last]
      right_inv := fun ω => Fin.snoc_init_self ω }
  rw [← e.tsum_eq, tsum_prod']
  simp_rw [e, Equiv.coe_fn_mk, Fin.init_snoc]
  rw [tsum_eq_single hist]
  · simp only [↓reduceIte, adaptivePMF_apply_succ, Fin.init_snoc, Fin.snoc_last]
    rw [ENNReal.tsum_mul_left, (step m hist).tsum_coe, mul_one]
  · intro h hne
    exact (tsum_congr fun y => by simp [hne.symm]).trans tsum_zero

/-- Prefix marginal of `adaptivePMF`: projecting to the first `k₀ ≤ m` steps yields `adaptivePMF`
at `k₀`. -/
lemma adaptivePMF_map_prefix (step : (k : ℕ) → (Fin k → Option ℤ) → PMF (Option ℤ))
    {k₀ m : ℕ} (hk : k₀ ≤ m) :
    (adaptivePMF step m).map (transcriptPrefix k₀ hk) = adaptivePMF step k₀ := by
  induction m with
  | zero =>
    have hk0 : k₀ = 0 := Nat.le_zero.mp hk
    subst hk0
    have hid : transcriptPrefix (Ω := Option ℤ) 0 (le_refl 0) = id := by
      ext f i; exact Fin.elim0 i
    rw [hid, PMF.map_id]
  | succ m ih =>
    by_cases heq : k₀ = m + 1
    · subst heq
      have hid : transcriptPrefix (Ω := Option ℤ) (m + 1) (le_refl (m + 1)) = id := by
        ext f i; rfl
      rw [hid, PMF.map_id]
    · have hk' : k₀ ≤ m := by omega
      have hcomp : transcriptPrefix (Ω := Option ℤ) k₀ hk =
          transcriptPrefix k₀ hk' ∘ Fin.init := by
        ext f i
        simp [transcriptPrefix, Fin.init]
      rw [hcomp, ← PMF.map_comp, adaptivePMF_map_init, ih hk']

/-- Online causality of `adaptivePMF`: if two step kernels agree on all `k < k₀`, their
`k₀`-step prefix distributions are identical. -/
theorem adaptivePMF_prefix_eq
    {step₁ step₂ : (k : ℕ) → (Fin k → Option ℤ) → PMF (Option ℤ)}
    {k₀ m : ℕ} (hk : k₀ ≤ m)
    (hagree : ∀ k < k₀, step₁ k = step₂ k) :
    (adaptivePMF step₁ m).map (transcriptPrefix k₀ hk) =
      (adaptivePMF step₂ m).map (transcriptPrefix k₀ hk) := by
  rw [adaptivePMF_map_prefix step₁ hk, adaptivePMF_map_prefix step₂ hk]
  clear hk m
  induction k₀ with
  | zero => rfl
  | succ k ih =>
    simp only [adaptivePMF]
    rw [ih (fun j hj => hagree j (by omega)), hagree k (Nat.lt_succ_self k)]

/-- Adaptive union bound for `adaptivePMF`: if each step `k < m` violates a history-dependent
goodness predicate with probability at most `p`, the probability that ANY step violates it is
at most `m * p`. -/
theorem adaptivePMF_union_bound
    (step : (k : ℕ) → (Fin k → Option ℤ) → PMF (Option ℤ))
    (bad : (k : ℕ) → (Fin k → Option ℤ) → Option ℤ → Prop)
    (m : ℕ) {p : ℝ≥0∞}
    (hstep : ∀ (k : ℕ), k < m → ∀ hist : Fin k → Option ℤ,
      (step k hist).toMeasure {y | bad k hist y} ≤ p) :
    (adaptivePMF step m).toMeasure
      {ω : Fin m → Option ℤ | ∃ k : Fin m, bad k.val (transcriptPrefix k.val k.isLt.le ω) (ω k)} ≤
      (m : ℝ≥0∞) * p := by
  induction m with
  | zero =>
    have hempty : {ω : Fin 0 → Option ℤ |
        ∃ k : Fin 0, bad k.val (transcriptPrefix k.val k.isLt.le ω) (ω k)} = ∅ := by
      ext ω; simp
    rw [hempty, measure_empty, Nat.cast_zero, zero_mul]
  | succ m ih =>
    let Eprev : Set (Fin (m + 1) → Option ℤ) :=
      {ω | ∃ k : Fin m, bad k.val (transcriptPrefix k.val k.isLt.le (Fin.init ω)) (Fin.init ω k)}
    let Elast : Set (Fin (m + 1) → Option ℤ) :=
      {ω | bad m (Fin.init ω) (ω (Fin.last m))}
    have hsub :
        {ω : Fin (m + 1) → Option ℤ |
          ∃ k : Fin (m + 1), bad k.val (transcriptPrefix k.val k.isLt.le ω) (ω k)} ⊆
        Eprev ∪ Elast := by
      intro ω ⟨k, hk⟩
      by_cases hlast : k = Fin.last m
      · right
        subst hlast
        have hpre : transcriptPrefix m (Nat.le_succ m) ω = Fin.init ω := by
          ext i; rfl
        simpa [Elast, hpre] using hk
      · left
        have hlt : k.val < m := by
          have := k.isLt
          have hne : k.val ≠ m := fun h => hlast (Fin.ext h)
          omega
        refine ⟨⟨k.val, hlt⟩, ?_⟩
        have hpre : transcriptPrefix k.val hlt.le (Fin.init ω) =
            transcriptPrefix k.val k.isLt.le ω := by
          ext i; rfl
        rw [hpre]
        simpa [Fin.init] using hk
    have hprev_le : (adaptivePMF step (m + 1)).toMeasure Eprev ≤ (m : ℝ≥0∞) * p := by
      have hpre_eq :
          Eprev = Fin.init ⁻¹'
            {hist : Fin m → Option ℤ |
              ∃ k : Fin m, bad k.val (transcriptPrefix k.val k.isLt.le hist) (hist k)} := rfl
      rw [hpre_eq, ← Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
          ← DPTheory.pmf_map_toMeasure, adaptivePMF_map_init]
      exact ih (fun k hk => hstep k (Nat.lt_succ_of_lt hk))
    have hlast_le : (adaptivePMF step (m + 1)).toMeasure Elast ≤ p := by
      rw [PMF.toMeasure_apply _ MeasurableSet.of_discrete]
      -- Reindex `ω : Fin (m + 1) → Option ℤ` by `(Fin.init ω, ω (Fin.last m))`.
      let e : (Fin m → Option ℤ) × Option ℤ ≃ (Fin (m + 1) → Option ℤ) :=
        { toFun := fun q => Fin.snoc q.1 q.2
          invFun := fun ω => (Fin.init ω, ω (Fin.last m))
          left_inv := fun q => by ext <;> simp [Fin.init_snoc, Fin.snoc_last]
          right_inv := fun ω => Fin.snoc_init_self ω }
      rw [← e.tsum_eq, tsum_prod']
      calc
        ∑' hist : Fin m → Option ℤ, ∑' y : Option ℤ,
            Elast.indicator (⇑(adaptivePMF step (m + 1))) (Fin.snoc hist y)
          = ∑' hist : Fin m → Option ℤ,
              adaptivePMF step m hist * (step m hist).toMeasure {y | bad m hist y} := by
            refine tsum_congr fun hist => ?_
            rw [PMF.toMeasure_apply _ MeasurableSet.of_discrete, ← ENNReal.tsum_mul_left]
            refine tsum_congr fun y => ?_
            by_cases hby : bad m hist y
            · have hmem : Fin.snoc hist y ∈ Elast := by
                simp [Elast, Fin.init_snoc, Fin.snoc_last, hby]
              rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hby,
                  adaptivePMF_apply_succ, Fin.init_snoc, Fin.snoc_last]
            · have hnmem : Fin.snoc hist y ∉ Elast := by
                simp [Elast, Fin.init_snoc, Fin.snoc_last, hby]
              rw [Set.indicator_of_notMem hnmem, Set.indicator_of_notMem hby, mul_zero]
        _ ≤ ∑' hist : Fin m → Option ℤ, adaptivePMF step m hist * p :=
            tsum_le_tsum fun hist =>
              mul_le_mul_of_nonneg_left (hstep m (Nat.lt_succ_self m) hist) zero_le
        _ = (∑' hist : Fin m → Option ℤ, adaptivePMF step m hist) * p := ENNReal.tsum_mul_right
        _ = p := by rw [(adaptivePMF step m).tsum_coe, one_mul]
    calc
      (adaptivePMF step (m + 1)).toMeasure
          {ω | ∃ k : Fin (m + 1), bad k.val (transcriptPrefix k.val k.isLt.le ω) (ω k)}
        ≤ (adaptivePMF step (m + 1)).toMeasure (Eprev ∪ Elast) := measure_mono hsub
      _ ≤ (adaptivePMF step (m + 1)).toMeasure Eprev +
            (adaptivePMF step (m + 1)).toMeasure Elast := measure_union_le _ _
      _ ≤ (m : ℝ≥0∞) * p + p := add_le_add hprev_le hlast_le
      _ = ((m + 1 : ℕ) : ℝ≥0∞) * p := by push_cast; ring

/-- Total non-null charge on marked steps along transcript `ω : Fin m → Option ℤ`. -/
def totalCharge (mark : (k : ℕ) → (Fin k → Option ℤ) → Bool) (m : ℕ)
    (ω : Fin m → Option ℤ) : ℕ :=
  ∑ k : Fin m, if mark k.val (transcriptPrefix k.val k.isLt.le ω) && !(ω k).isNone then 1 else 0

lemma totalCharge_snoc (mark : (k : ℕ) → (Fin k → Option ℤ) → Bool) (m : ℕ)
    (hist : Fin m → Option ℤ) (y : Option ℤ) :
    totalCharge mark (m + 1) (Fin.snoc hist y) =
      totalCharge mark m hist + (if mark m hist && !y.isNone then 1 else 0) := by
  unfold totalCharge
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    have hpre : transcriptPrefix k.val (Nat.le_of_lt (Nat.lt_succ_of_lt k.isLt)) (Fin.snoc hist y) =
        transcriptPrefix k.val k.isLt.le hist := by
      ext i
      simp [transcriptPrefix, Fin.snoc, i.isLt.trans_le k.isLt.le]
    have hval : Fin.snoc (α := fun _ => Option ℤ) hist y k.castSucc = hist k := by
      simp [Fin.snoc_castSucc]
    simp [hpre, hval]
  · have hpre : transcriptPrefix m (Nat.le_succ m) (Fin.snoc hist y) = hist := by
      ext i
      simp [transcriptPrefix, Fin.snoc, i.isLt]
    simp [hpre, Fin.snoc_last]

/-- Same-support invariant for two `adaptivePMF`s under predictable marks. -/
lemma adaptivePMF_support_iff
    {stepP stepQ : (k : ℕ) → (Fin k → Option ℤ) → PMF (Option ℤ)}
    (mark : (k : ℕ) → (Fin k → Option ℤ) → Bool)
    {lam : ℝ} (m : ℕ)
    (hstep : ∀ k < m, ∀ hist : Fin k → Option ℤ,
      if mark k hist then PMFRatioBounded (stepP k hist) (stepQ k hist) lam
      else stepP k hist = stepQ k hist) :
    ∀ ω : Fin m → Option ℤ, adaptivePMF stepP m ω = 0 ↔ adaptivePMF stepQ m ω = 0 := by
  induction m with
  | zero =>
    intro ω; simp [adaptivePMF]
  | succ m ih =>
    intro ω
    rw [adaptivePMF_apply_succ, adaptivePMF_apply_succ, mul_eq_zero, mul_eq_zero]
    have h1 := ih (fun k hk => hstep k (Nat.lt_succ_of_lt hk)) (Fin.init ω)
    have h2 : stepP m (Fin.init ω) (ω (Fin.last m)) = 0 ↔
        stepQ m (Fin.init ω) (ω (Fin.last m)) = 0 := by
      have hm := hstep m (Nat.lt_succ_self m) (Fin.init ω)
      by_cases hmk : mark m (Fin.init ω) = true
      · simp only [hmk, ↓reduceIte] at hm
        exact pmfRatioBounded_support_iff hm _
      · simp only [hmk, Bool.false_eq_true, ↓reduceIte] at hm
        rw [hm]
    rw [h1, h2]

/-- **Multi-Step Adaptive One-Atom Supermartingale Bound**:
`E_P[exp(a * L(ω) - b * totalCharge(ω))] ≤ 1` with `b = 64 a² λ²`. -/
theorem adaptivePMF_mgf_le_one
    {stepP stepQ : (k : ℕ) → (Fin k → Option ℤ) → PMF (Option ℤ)}
    (mark : (k : ℕ) → (Fin k → Option ℤ) → Bool)
    {a lam : ℝ} (ha : 1 ≤ a) (hlam : 0 ≤ lam) (hal : a * lam ≤ 1 / 16) (m : ℕ)
    (hstep : ∀ k < m, ∀ hist : Fin k → Option ℤ,
      if mark k hist then PMFRatioBounded (stepP k hist) (stepQ k hist) lam
      else stepP k hist = stepQ k hist) :
    ∑' ω : Fin m → Option ℤ, adaptivePMF stepP m ω *
      ENNReal.ofReal (Real.exp (a * pmfLLR (adaptivePMF stepP m) (adaptivePMF stepQ m) ω -
        (64 * a ^ 2 * lam ^ 2) * (totalCharge mark m ω : ℝ))) ≤ 1 := by
  set b : ℝ := 64 * a ^ 2 * lam ^ 2
  induction m with
  | zero =>
    rw [tsum_eq_single Fin.elim0]
    · simp [adaptivePMF, pmfLLR, totalCharge]
    · intro ω hω
      exact absurd (funext fun i => Fin.elim0 i) hω
  | succ m ih =>
    have hstep_prev : ∀ k < m, ∀ hist : Fin k → Option ℤ,
        if mark k hist then PMFRatioBounded (stepP k hist) (stepQ k hist) lam
        else stepP k hist = stepQ k hist := fun k hk => hstep k (Nat.lt_succ_of_lt hk)
    have hsupp_prev := adaptivePMF_support_iff mark m hstep_prev
    let e : (Fin m → Option ℤ) × Option ℤ ≃ (Fin (m + 1) → Option ℤ) :=
      { toFun := fun q => Fin.snoc q.1 q.2
        invFun := fun ω => (Fin.init ω, ω (Fin.last m))
        left_inv := fun q => by ext <;> simp [Fin.init_snoc, Fin.snoc_last]
        right_inv := fun ω => Fin.snoc_init_self ω }
    rw [← e.tsum_eq, tsum_prod']
    -- Factor each `(hist, y)` term into `(hist-factor) * (y-factor)`.
    have hfactor : ∀ (hist : Fin m → Option ℤ) (y : Option ℤ),
        adaptivePMF stepP (m + 1) (Fin.snoc hist y) *
          ENNReal.ofReal (Real.exp (a * pmfLLR (adaptivePMF stepP (m + 1)) (adaptivePMF stepQ (m + 1)) (Fin.snoc hist y) -
            b * (totalCharge mark (m + 1) (Fin.snoc hist y) : ℝ))) =
        (adaptivePMF stepP m hist *
          ENNReal.ofReal (Real.exp (a * pmfLLR (adaptivePMF stepP m) (adaptivePMF stepQ m) hist -
            b * (totalCharge mark m hist : ℝ)))) *
        (stepP m hist y *
          ENNReal.ofReal (Real.exp (a * pmfLLR (stepP m hist) (stepQ m hist) y -
            b * (if mark m hist && !y.isNone then (1 : ℝ) else 0)))) := by
      intro hist y
      rw [adaptivePMF_apply_succ, Fin.init_snoc, Fin.snoc_last]
      by_cases hP0 : adaptivePMF stepP m hist = 0 ∨ stepP m hist y = 0
      · rcases hP0 with h1 | h2
        · simp [h1]
        · simp [h2]
      · push Not at hP0
        rcases hP0 with ⟨hPh, hPy⟩
        have hQh : adaptivePMF stepQ m hist ≠ 0 := mt (hsupp_prev hist).mpr hPh
        have hQy : stepQ m hist y ≠ 0 := by
          have hm := hstep m (Nat.lt_succ_self m) hist
          by_cases hmk : mark m hist = true
          · simp only [hmk, ↓reduceIte] at hm
            exact mt (pmfRatioBounded_support_iff hm y).mpr hPy
          · simp only [hmk, Bool.false_eq_true, ↓reduceIte] at hm
            rwa [← hm]
        have hPh_pos : 0 < (adaptivePMF stepP m hist).toReal :=
          ENNReal.toReal_pos hPh (PMF.apply_ne_top _ _)
        have hPy_pos : 0 < (stepP m hist y).toReal :=
          ENNReal.toReal_pos hPy (PMF.apply_ne_top _ _)
        have hQh_pos : 0 < (adaptivePMF stepQ m hist).toReal :=
          ENNReal.toReal_pos hQh (PMF.apply_ne_top _ _)
        have hQy_pos : 0 < (stepQ m hist y).toReal :=
          ENNReal.toReal_pos hQy (PMF.apply_ne_top _ _)
        have hllr_add :
            pmfLLR (adaptivePMF stepP (m + 1)) (adaptivePMF stepQ (m + 1)) (Fin.snoc hist y) =
              pmfLLR (adaptivePMF stepP m) (adaptivePMF stepQ m) hist +
                pmfLLR (stepP m hist) (stepQ m hist) y := by
          unfold pmfLLR
          rw [adaptivePMF_apply_succ, adaptivePMF_apply_succ, Fin.init_snoc, Fin.snoc_last]
          have hPmul : adaptivePMF stepP m hist * stepP m hist y ≠ 0 := mul_ne_zero hPh hPy
          simp only [hPmul, hPh, hPy, ↓reduceIte, ENNReal.toReal_mul]
          rw [mul_div_mul_comm, Real.log_mul (div_pos hPh_pos hQh_pos).ne' (div_pos hPy_pos hQy_pos).ne']
        rw [hllr_add, totalCharge_snoc]
        have hcast : ((totalCharge mark m hist + (if mark m hist && !y.isNone then 1 else 0) : ℕ) : ℝ) =
            (totalCharge mark m hist : ℝ) + (if mark m hist && !y.isNone then 1 else 0) := by
          push_cast; split_ifs <;> simp
        rw [hcast]
        have hexp_split :
            Real.exp (a * (pmfLLR (adaptivePMF stepP m) (adaptivePMF stepQ m) hist +
                pmfLLR (stepP m hist) (stepQ m hist) y) -
              b * ((totalCharge mark m hist : ℝ) + (if mark m hist && !y.isNone then 1 else 0))) =
            Real.exp (a * pmfLLR (adaptivePMF stepP m) (adaptivePMF stepQ m) hist -
                b * (totalCharge mark m hist : ℝ)) *
            Real.exp (a * pmfLLR (stepP m hist) (stepQ m hist) y -
                b * (if mark m hist && !y.isNone then 1 else 0)) := by
          rw [← Real.exp_add]
          congr 1; ring
        rw [hexp_split, ENNReal.ofReal_mul (Real.exp_nonneg _)]
        ring
    simp_rw [e, Equiv.coe_fn_mk, hfactor, ENNReal.tsum_mul_left]
    -- Bound each inner `y`-sum by `1`.
    have hinner : ∀ hist : Fin m → Option ℤ,
        (∑' y : Option ℤ, stepP m hist y *
          ENNReal.ofReal (Real.exp (a * pmfLLR (stepP m hist) (stepQ m hist) y -
            b * (if mark m hist && !y.isNone then (1 : ℝ) else 0)))) ≤ 1 := by
      intro hist
      have hm := hstep m (Nat.lt_succ_self m) hist
      by_cases hmk : mark m hist = true
      · simp only [hmk, ↓reduceIte, Bool.true_and] at hm ⊢
        have heq : ∀ y : Option ℤ,
            (if (!y.isNone) = true then (1 : ℝ) else 0) = (if y.isNone = true then 0 else 1) := by
          intro y; cases y <;> simp
        simp_rw [heq]
        exact oneAtom_step_mgf_le_one (isNull := Option.isNone)
          (fun x y hx hy => by cases x <;> cases y <;> simp at hx hy ⊢)
          ha hlam hal hm
      · simp only [hmk, Bool.false_eq_true, ↓reduceIte, Bool.false_and] at hm ⊢
        rw [hm]
        have hllr0 : ∀ y : Option ℤ, pmfLLR (stepQ m hist) (stepQ m hist) y = 0 := by
          intro y
          unfold pmfLLR
          split_ifs with h0
          · rfl
          · have hpos : (stepQ m hist y).toReal ≠ 0 :=
              (ENNReal.toReal_pos h0 (PMF.apply_ne_top _ _)).ne'
            rw [div_self hpos, Real.log_one]
        simp_rw [hllr0]
        simp [(stepQ m hist).tsum_coe]
    calc
      ∑' hist : Fin m → Option ℤ,
          (adaptivePMF stepP m hist *
            ENNReal.ofReal (Real.exp (a * pmfLLR (adaptivePMF stepP m) (adaptivePMF stepQ m) hist -
              b * (totalCharge mark m hist : ℝ)))) *
          (∑' y : Option ℤ, stepP m hist y *
            ENNReal.ofReal (Real.exp (a * pmfLLR (stepP m hist) (stepQ m hist) y -
              b * (if mark m hist && !y.isNone then (1 : ℝ) else 0))))
        ≤ ∑' hist : Fin m → Option ℤ,
            (adaptivePMF stepP m hist *
              ENNReal.ofReal (Real.exp (a * pmfLLR (adaptivePMF stepP m) (adaptivePMF stepQ m) hist -
                b * (totalCharge mark m hist : ℝ)))) * 1 :=
          tsum_le_tsum fun hist =>
            mul_le_mul_of_nonneg_left (hinner hist) zero_le
      _ = ∑' hist : Fin m → Option ℤ,
            adaptivePMF stepP m hist *
              ENNReal.ofReal (Real.exp (a * pmfLLR (adaptivePMF stepP m) (adaptivePMF stepQ m) hist -
                b * (totalCharge mark m hist : ℝ))) := by simp
      _ ≤ 1 := ih hstep_prev

/-- **Full-Transcript `(ε, δ)`-Indistinguishability from One-Atom Supermartingale Accounting**:
Given deterministic charge cap `totalCharge mark m ω ≤ K` on the support of `P`, and calibration
`64 a² λ² K - a ε ≤ log δ`, the full transcript laws satisfy `DPTheory.EpsDeltaClose`. -/
theorem adaptivePMF_epsDeltaClose
    {stepP stepQ : (k : ℕ) → (Fin k → Option ℤ) → PMF (Option ℤ)}
    (mark : (k : ℕ) → (Fin k → Option ℤ) → Bool)
    {a lam ε δ : ℝ} {K m : ℕ}
    (ha : 1 ≤ a) (hlam : 0 ≤ lam) (hal : a * lam ≤ 1 / 16)
    (hδ : 0 < δ)
    (hcal : 64 * a ^ 2 * lam ^ 2 * (K : ℝ) - a * ε ≤ Real.log δ)
    (hstep : ∀ k < m, ∀ hist : Fin k → Option ℤ,
      if mark k hist then PMFRatioBounded (stepP k hist) (stepQ k hist) lam
      else stepP k hist = stepQ k hist)
    (hcap : ∀ ω : Fin m → Option ℤ, adaptivePMF stepP m ω ≠ 0 → totalCharge mark m ω ≤ K) :
    DPTheory.EpsDeltaClose (adaptivePMF stepP m).toMeasure (adaptivePMF stepQ m).toMeasure ε δ := by
  set P := adaptivePMF stepP m
  set Q := adaptivePMF stepQ m
  set b : ℝ := 64 * a ^ 2 * lam ^ 2
  have hmgf :
      ∑' ω : Fin m → Option ℤ, P ω *
        ENNReal.ofReal (Real.exp (a * pmfLLR P Q ω - b * (totalCharge mark m ω : ℝ))) ≤ 1 :=
    adaptivePMF_mgf_le_one mark ha hlam hal m hstep
  have hsupp := adaptivePMF_support_iff mark m hstep
  -- Bad-LLR tail event `B = {ω | ε < pmfLLR P Q ω}`.
  let B : Set (Fin m → Option ℤ) := {ω | ε < pmfLLR P Q ω}
  have hPB_le : P.toMeasure B ≤ ENNReal.ofReal δ := by
    rw [PMF.toMeasure_apply _ MeasurableSet.of_discrete]
    have hmul_le :
        ENNReal.ofReal (Real.exp (a * ε - b * (K : ℝ))) *
            (∑' ω : Fin m → Option ℤ, B.indicator (⇑P) ω) ≤ 1 := by
      rw [← ENNReal.tsum_mul_left]
      refine (tsum_le_tsum fun ω => ?_).trans hmgf
      by_cases hmem : ω ∈ B
      · rw [Set.indicator_of_mem hmem]
        by_cases hP0 : P ω = 0
        · simp [hP0]
        · rw [mul_comm]
          refine mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) zero_le
          have hC : (totalCharge mark m ω : ℝ) ≤ (K : ℝ) := by exact_mod_cast hcap ω hP0
          have hL : ε < pmfLLR P Q ω := hmem
          have hb0 : 0 ≤ b := by positivity
          nlinarith
      · rw [Set.indicator_of_notMem hmem, mul_zero]
        exact zero_le
    have hcancel :
        ENNReal.ofReal (Real.exp (b * (K : ℝ) - a * ε)) *
          ENNReal.ofReal (Real.exp (a * ε - b * (K : ℝ))) = 1 := by
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      have h0 : b * (K : ℝ) - a * ε + (a * ε - b * (K : ℝ)) = 0 := by ring
      rw [h0, Real.exp_zero, ENNReal.ofReal_one]
    calc
      ∑' ω : Fin m → Option ℤ, B.indicator (⇑P) ω
        = ENNReal.ofReal (Real.exp (b * (K : ℝ) - a * ε)) *
            (ENNReal.ofReal (Real.exp (a * ε - b * (K : ℝ))) *
              ∑' ω : Fin m → Option ℤ, B.indicator (⇑P) ω) := by
          rw [← mul_assoc, hcancel, one_mul]
      _ ≤ ENNReal.ofReal (Real.exp (b * (K : ℝ) - a * ε)) * 1 := by gcongr
      _ = ENNReal.ofReal (Real.exp (b * (K : ℝ) - a * ε)) := mul_one _
      _ ≤ ENNReal.ofReal (Real.exp (Real.log δ)) :=
          ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hcal)
      _ = ENNReal.ofReal δ := by rw [Real.exp_log hδ]
  -- Conclude `P(E) ≤ e^ε Q(E) + δ` for every event `E`.
  intro E _
  have hgood_le : P.toMeasure (E ∩ Bᶜ) ≤ ENNReal.ofReal (Real.exp ε) * Q.toMeasure E := by
    rw [PMF.toMeasure_apply _ MeasurableSet.of_discrete,
        PMF.toMeasure_apply _ MeasurableSet.of_discrete, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun ω => ?_
    by_cases hmem : ω ∈ E ∩ Bᶜ
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem.1]
      by_cases hP0 : P ω = 0
      · simp [hP0]
      · have hQ0 : Q ω ≠ 0 := mt (hsupp ω).mpr hP0
        have hPpos : 0 < (P ω).toReal := ENNReal.toReal_pos hP0 (PMF.apply_ne_top _ _)
        have hQpos : 0 < (Q ω).toReal := ENNReal.toReal_pos hQ0 (PMF.apply_ne_top _ _)
        have hLle : pmfLLR P Q ω ≤ ε := not_lt.mp hmem.2
        unfold pmfLLR at hLle
        simp only [hP0, ↓reduceIte] at hLle
        have hdiv : (P ω).toReal / (Q ω).toReal ≤ Real.exp ε :=
          (Real.log_le_iff_le_exp (div_pos hPpos hQpos)).mp hLle
        have hreal : (P ω).toReal ≤ Real.exp ε * (Q ω).toReal :=
          (div_le_iff₀ hQpos).mp hdiv
        rw [← ENNReal.ofReal_toReal (P.apply_ne_top ω),
            ← ENNReal.ofReal_toReal (Q.apply_ne_top ω),
            ← ENNReal.ofReal_mul (Real.exp_nonneg ε)]
        exact ENNReal.ofReal_le_ofReal hreal
    · rw [Set.indicator_of_notMem hmem]
      exact zero_le
  have hcover : E ⊆ (E ∩ Bᶜ) ∪ B := by
    intro ω hω
    by_cases hB : ω ∈ B
    · exact Or.inr hB
    · exact Or.inl ⟨hω, hB⟩
  calc
    P.toMeasure E ≤ P.toMeasure ((E ∩ Bᶜ) ∪ B) := measure_mono hcover
    _ ≤ P.toMeasure (E ∩ Bᶜ) + P.toMeasure B := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp ε) * Q.toMeasure E + ENNReal.ofReal δ :=
        add_le_add hgood_le hPB_le

end PrivacyAccounting

/-! ### Section 4: Nested Binary-Tree Bottom-Up Online Learner (Fixed Universe) -/

section NestedLearner

/-- Binary time-tree depth `D = 1 + ⌈log₂ T⌉`. -/
def treeDepth (T : ℕ) : ℕ := Nat.clog 2 T + 1

/-- Cyclic Hilbert embedding dimension `H = ⌈log₂(2T + 1)⌉`. -/
def embedDim (T : ℕ) : ℕ := Nat.clog 2 (2 * T + 1)

/-- Readout norm bound `B = 2 H`. -/
def embedB (T : ℕ) : ℕ := 2 * embedDim T

lemma one_le_treeDepth (T : ℕ) : 1 ≤ treeDepth T := by
  unfold treeDepth; omega

lemma le_pow_treeDepth_sub_one (T : ℕ) : T ≤ 2 ^ (treeDepth T - 1) := by
  unfold treeDepth
  simpa using Nat.le_pow_clog (by norm_num : 1 < 2) T

lemma two_mul_add_one_le_pow_embedDim (T : ℕ) : 2 * T + 1 ≤ 2 ^ (embedDim T) :=
  Nat.le_pow_clog (by norm_num : 1 < 2) (2 * T + 1)

lemma one_le_embedDim {T : ℕ} (hT : 1 ≤ T) : 1 ≤ embedDim T := by
  have h := two_mul_add_one_le_pow_embedDim T
  by_contra h0
  have heq : embedDim T = 0 := by omega
  rw [heq] at h
  norm_num at h
  omega

lemma two_le_embedB {T : ℕ} (hT : 1 ≤ T) : 2 ≤ embedB T := by
  unfold embedB
  have := one_le_embedDim hT
  omega

/-- Block length `2^(D - 1 - idx)` for level index `idx : Fin D`
(`idx = 0` is root level 1; `idx = D - 1` is singleton leaf level `D`). -/
def blockLen (D : ℕ) (idx : Fin D) : ℕ := 2 ^ (D - 1 - idx.val)

lemma blockLen_pos (D : ℕ) (idx : Fin D) : 0 < blockLen D idx := by
  unfold blockLen; positivity

lemma blockLen_last (D : ℕ) (hD : 1 ≤ D) :
    blockLen D ⟨D - 1, by omega⟩ = 1 := by
  unfold blockLen
  simp

lemma blockLen_parent (D : ℕ) {idx : Fin D} (hidx : 0 < idx.val) :
    blockLen D ⟨idx.val - 1, by omega⟩ = 2 * blockLen D idx := by
  unfold blockLen
  have hsub : D - 1 - (idx.val - 1) = (D - 1 - idx.val) + 1 := by omega
  rw [hsub, pow_succ']

/-- Start time of the level-`idx` block containing `t`. -/
def blockStart (D : ℕ) (idx : Fin D) (t : ℕ) : ℕ :=
  t / blockLen D idx * blockLen D idx

lemma blockStart_le (D : ℕ) (idx : Fin D) (t : ℕ) : blockStart D idx t ≤ t :=
  Nat.div_mul_le_self t (blockLen D idx)

lemma lt_blockStart_add (D : ℕ) (idx : Fin D) (t : ℕ) :
    t < blockStart D idx t + blockLen D idx := by
  unfold blockStart
  have hpos := blockLen_pos D idx
  have hmod := Nat.mod_lt t hpos
  have hdm := Nat.div_add_mod t (blockLen D idx)
  rw [mul_comm] at hdm
  omega

lemma blockStart_eq_self_iff (D : ℕ) (idx : Fin D) (t : ℕ) :
    blockStart D idx t = t ↔ t % blockLen D idx = 0 := by
  unfold blockStart
  have hdm := Nat.div_add_mod t (blockLen D idx)
  rw [mul_comm] at hdm
  omega

lemma blockStart_pred_eq_of_mod_ne_zero (D : ℕ) (idx : Fin D) {t : ℕ}
    (hmod : t % blockLen D idx ≠ 0) :
    blockStart D idx (t - 1) = blockStart D idx t := by
  unfold blockStart
  have hpos := blockLen_pos D idx
  have hlt := Nat.mod_lt t hpos
  have hdm := Nat.div_add_mod t (blockLen D idx)
  rw [mul_comm] at hdm
  have ht1 : t - 1 = t / blockLen D idx * blockLen D idx + (t % blockLen D idx - 1) := by omega
  have hdiv : (t - 1) / blockLen D idx = t / blockLen D idx := by
    rw [ht1, mul_comm (t / blockLen D idx), Nat.mul_add_div hpos,
        Nat.div_eq_of_lt (by omega : t % blockLen D idx - 1 < blockLen D idx), add_zero]
  rw [hdiv]

lemma mod_child_eq_zero_of_mod_parent_eq_zero (D : ℕ) {idx : Fin D} (hidx : 0 < idx.val)
    {t : ℕ} (h : t % blockLen D ⟨idx.val - 1, by omega⟩ = 0) :
    t % blockLen D idx = 0 := by
  rw [blockLen_parent D hidx] at h
  have hdvd : 2 * blockLen D idx ∣ t := Nat.dvd_of_mod_eq_zero h
  exact Nat.mod_eq_zero_of_dvd (dvd_trans (dvd_mul_left _ 2) hdvd)

/-- Start time of the parent block containing `t` (for root `idx = 0`, this is `0`). -/
def parentBlockStart (D : ℕ) (idx : Fin D) (t : ℕ) : ℕ :=
  if h : 0 < idx.val then blockStart D ⟨idx.val - 1, by omega⟩ t else 0

lemma parentBlockStart_le_blockStart (D : ℕ) (idx : Fin D) (t : ℕ) :
    parentBlockStart D idx t ≤ blockStart D idx t := by
  unfold parentBlockStart
  split_ifs with h
  · unfold blockStart
    rw [blockLen_parent D h, ← Nat.div_div_eq_div_mul]
    have hmul := Nat.div_mul_le_self (t / 2) (blockLen D idx)
    have hmul2 : t / 2 / blockLen D idx * 2 ≤ t / blockLen D idx := by
      rw [Nat.div_div_eq_div_mul, mul_comm 2 (blockLen D idx), ← Nat.div_div_eq_div_mul]
      have h1 := Nat.div_mul_le_self (t / blockLen D idx) 2
      linarith
    have hpos := blockLen_pos D idx
    calc
      t / 2 / blockLen D idx * (2 * blockLen D idx)
        = (t / 2 / blockLen D idx * 2) * blockLen D idx := by ring
      _ ≤ t / blockLen D idx * blockLen D idx := Nat.mul_le_mul_right _ hmul2
  · exact Nat.zero_le _

lemma parentBlockStart_le (D : ℕ) (idx : Fin D) (t : ℕ) :
    parentBlockStart D idx t ≤ t :=
  (parentBlockStart_le_blockStart D idx t).trans (blockStart_le D idx t)

/-- At level `idx`, a parent block containing `s` covers at most 2 child blocks `b = t / blockLen D idx`. -/
lemma child_block_index_mem_of_parentBlock_contains {D : ℕ}
    {T : ℕ} (hTD : T ≤ 2 ^ (D - 1))
    (idx : Fin D) {s t : ℕ} (ht : t < T)
    (hs_lo : parentBlockStart D idx t ≤ s) (hs_hi : s ≤ t) :
    t / blockLen D idx = s / blockLen D idx ∨
      t / blockLen D idx = s / blockLen D idx + 1 := by
  unfold parentBlockStart at hs_lo
  split_ifs at hs_lo with hidx
  · have hpos := blockLen_pos D idx
    have hpar := blockLen_parent D hidx
    have hle : s / blockLen D idx ≤ t / blockLen D idx := Nat.div_le_div_right hs_hi
    -- `t < blockStart parent t + 2 * blockLen idx ≤ s + 2 * blockLen idx`
    have hlt_par := lt_blockStart_add D ⟨idx.val - 1, by omega⟩ t
    rw [hpar] at hlt_par
    have ht_lt : t < s + 2 * blockLen D idx := by omega
    have hdiv_lt : t / blockLen D idx < s / blockLen D idx + 2 := by
      rw [Nat.div_lt_iff_lt_mul hpos]
      have hdm := Nat.div_add_mod s (blockLen D idx)
      rw [mul_comm] at hdm
      have hmod := Nat.mod_lt s hpos
      have : s < (s / blockLen D idx + 1) * blockLen D idx := by
        rw [add_mul, one_mul]; omega
      -- Actually `t < blockStart parent t + 2 * L` and `blockStart parent t = (t / (2L)) * (2L) ≤ s`
      -- so `s / L ≥ 2 * (t / (2L))`, while `t / L ≤ 2 * (t / (2L)) + 1`!
      have hpar_div : t / (2 * blockLen D idx) * 2 ≤ s / blockLen D idx := by
        have h1 : t / (2 * blockLen D idx) * (2 * blockLen D idx) ≤ s := by
          simpa [blockStart, hpar] using hs_lo
        have h2 : (t / (2 * blockLen D idx) * 2) * blockLen D idx ≤ s := by
          linarith
        exact (Nat.le_div_iff_mul_le hpos).mpr h2
      have ht_div : t / blockLen D idx ≤ t / (2 * blockLen D idx) * 2 + 1 := by
        have h3 : t < (t / (2 * blockLen D idx) + 1) * (2 * blockLen D idx) := by
          have := lt_blockStart_add D ⟨idx.val - 1, by omega⟩ t
          unfold blockStart at this
          rw [hpar] at this
          linarith
        have h4 : t < (t / (2 * blockLen D idx) * 2 + 2) * blockLen D idx := by linarith
        have h5 : t / blockLen D idx < t / (2 * blockLen D idx) * 2 + 2 :=
          (Nat.div_lt_iff_lt_mul hpos).mpr h4
        omega
      have h6 : t / blockLen D idx ≤ s / blockLen D idx + 1 := by omega
      have h7 : t / blockLen D idx * blockLen D idx ≤ t := Nat.div_mul_le_self t _
      have h8 : t < (t / blockLen D idx + 1) * blockLen D idx := by
        have := lt_blockStart_add D idx t
        unfold blockStart at this
        linarith
      nlinarith
    omega
  · -- Root level `idx = 0`: `blockLen D 0 = 2^(D-1) ≥ T > t, s`, so both quotients are `0`!
    have hidx0 : idx.val = 0 := by omega
    have hlen : blockLen D idx = 2 ^ (D - 1) := by unfold blockLen; simp [hidx0]
    have ht0 : t / blockLen D idx = 0 := Nat.div_eq_of_lt (by omega)
    have hs0 : s / blockLen D idx = 0 := Nat.div_eq_of_lt (by omega)
    left; rw [ht0, hs0]

/-- Level index visited at sub-step `r < D` (bottom-up order: `r = 0` is leaf `D - 1`, `r = D - 1` is root `0`). -/
def levelOfSubstep (D : ℕ) (hD : 1 ≤ D) (r : ℕ) : Fin D :=
  if h : r < D then ⟨D - 1 - r, by omega⟩ else ⟨0, by omega⟩

lemma levelOfSubstep_val {D : ℕ} (hD : 1 ≤ D) {r : ℕ} (hr : r < D) :
    (levelOfSubstep D hD r).val = D - 1 - r := by
  simp [levelOfSubstep, hr]

/-- Deterministic state of the nested binary-tree learner. -/
structure LearnerState (H n D : ℕ) where
  counts : Fin n → ℤ
  pred : Fin D → Fin n → HilbVec H
  counter : Fin D → ℕ

/-- Initial all-zero state before time `0`. -/
def initLearnerState (H n D : ℕ) : LearnerState H n D where
  counts := fun _ => 0
  pred := fun _ _ => 0
  counter := fun _ => 0

/-- Time-step advance: update counts, reset starting blocks to zero, and shift all predictors by `U_{z_{t,i}}`. -/
def advanceTimeState {T H n D : ℕ} (z : FixedStream n T) (t : Fin T)
    (st : LearnerState H n D) : LearnerState H n D where
  counts := fun i => st.counts i + z t i
  pred := fun idx i =>
    shiftOp H (z t i) (if t.val % blockLen D idx = 0 then (0 : HilbVec H) else st.pred idx i)
  counter := fun idx =>
    if t.val % blockLen D idx = 0 then 0 else st.counter idx

/-- Parent vector at level `idx`: true embedding `e_{c_i}` for root (`idx = 0`), or `pred (idx - 1)`. -/
def parentVec {H n D : ℕ} (st : LearnerState H n D) (idx : Fin D) (i : Fin n) : HilbVec H :=
  if h : 0 < idx.val then st.pred ⟨idx.val - 1, by omega⟩ i else embedVec H (st.counts i)

/-- Aggregated linear discrepancy `d_j = ∑_i ⟨v, x_{j-1, i} - x_{j, i}⟩`. -/
noncomputable def levelDiscrepancy {H n D : ℕ} (v : HilbVec H)
    (st : LearnerState H n D) (idx : Fin D) : ℝ :=
  ∑ i : Fin n, ip H v (parentVec st idx i - st.pred idx i)

/-- Shared-correction state update after emitting `o : Option ℤ` at level `idx`:
on `some y`, increment `counter idx` and apply `x ↦ P(x + sgn(y) η v)` to every slot and every
level `idx' ≥ idx` (this level and every deeper level). -/
noncomputable def applyEmission {H n D : ℕ} (v : HilbVec H) (η : ℝ)
    (idx : Fin D) (o : Option ℤ) (st : LearnerState H n D) : LearnerState H n D :=
  match o with
  | none => st
  | some y =>
    let sgn : ℝ := if 0 ≤ y then 1 else -1
    { counts := st.counts
      pred := fun idx' i =>
        if idx.val ≤ idx'.val then projBall H (st.pred idx' i + (sgn * η) • v)
        else st.pred idx' i
      counter := fun idx' =>
        if idx' = idx then st.counter idx' + 1 else st.counter idx' }

/-- Deterministic replay of the learner state AFTER processing `k` steps of emission history `hist`. -/
noncomputable def replayStateAfter {T H n D : ℕ} (hD : 1 ≤ D)
    (z : FixedStream n T) (v : HilbVec H) (η : ℝ) :
    (k : ℕ) → (Fin k → Option ℤ) → LearnerState H n D
  | 0, _ => initLearnerState H n D
  | k + 1, hist =>
    let stPrev := replayStateAfter hD z v η k (Fin.init hist)
    let stPre :=
      if h : k % D = 0 ∧ k / D < T then
        advanceTimeState z ⟨k / D, h.2⟩ stPrev
      else stPrev
    applyEmission v η (levelOfSubstep D hD (k % D)) (hist (Fin.last k)) stPre

/-- Learner state right BEFORE making the test at step `k` (after any time-start reset & shift). -/
noncomputable def stateBeforeStep {T H n D : ℕ} (hD : 1 ≤ D)
    (z : FixedStream n T) (v : HilbVec H) (η : ℝ)
    (k : ℕ) (hist : Fin k → Option ℤ) : LearnerState H n D :=
  let stPrev := replayStateAfter hD z v η k hist
  if h : k % D = 0 ∧ k / D < T then
    advanceTimeState z ⟨k / D, h.2⟩ stPrev
  else stPrev

lemma replayStateAfter_succ {T H n D : ℕ} (hD : 1 ≤ D)
    (z : FixedStream n T) (v : HilbVec H) (η : ℝ)
    (k : ℕ) (hist : Fin (k + 1) → Option ℤ) :
    replayStateAfter hD z v η (k + 1) hist =
      applyEmission v η (levelOfSubstep D hD (k % D)) (hist (Fin.last k))
        (stateBeforeStep hD z v η k (Fin.init hist)) := rfl

/-! #### Structural Invariants: Unit-Ball Norm, Counter Independence, Permutation & Locality -/

lemma normSq_advanceTimeState_le_one {T H n D : ℕ} (z : FixedStream n T) (t : Fin T)
    {st : LearnerState H n D} (hst : ∀ idx i, normSq H (st.pred idx i) ≤ 1) :
    ∀ idx i, normSq H ((advanceTimeState z t st).pred idx i) ≤ 1 := by
  intro idx i
  simp only [advanceTimeState, normSq_shiftOp]
  split_ifs
  · rw [normSq_zero]; norm_num
  · exact hst idx i

lemma normSq_applyEmission_le_one {H n D : ℕ} (v : HilbVec H) (η : ℝ)
    (idx₀ : Fin D) (o : Option ℤ) {st : LearnerState H n D}
    (hst : ∀ idx i, normSq H (st.pred idx i) ≤ 1) :
    ∀ idx i, normSq H ((applyEmission v η idx₀ o st).pred idx i) ≤ 1 := by
  intro idx i
  cases o with
  | none => exact hst idx i
  | some y =>
    by_cases hle : idx₀.val ≤ idx.val
    · simp only [applyEmission, hle, ↓reduceIte]
      exact normSq_projBall_le_one H _
    · simp only [applyEmission, hle, ↓reduceIte]
      exact hst idx i

/-- Every predictor vector stays in the closed unit ball along ALL histories (even bad noise). -/
theorem replayStateAfter_normSq_le_one {T H n D : ℕ} (hD : 1 ≤ D)
    (z : FixedStream n T) (v : HilbVec H) (η : ℝ)
    (k : ℕ) (hist : Fin k → Option ℤ) (idx : Fin D) (i : Fin n) :
    normSq H ((replayStateAfter hD z v η k hist).pred idx i) ≤ 1 := by
  revert hist idx i
  induction k with
  | zero =>
    intro hist idx i
    simp [replayStateAfter, initLearnerState, normSq_zero]
  | succ k ih =>
    intro hist idx i
    rw [replayStateAfter_succ]
    refine normSq_applyEmission_le_one v η _ _ (fun j m => ?_) idx i
    unfold stateBeforeStep
    split_ifs with h
    · exact normSq_advanceTimeState_le_one z ⟨k / D, h.2⟩ (ih (Fin.init hist)) j m
    · exact ih (Fin.init hist) j m

theorem stateBeforeStep_normSq_le_one {T H n D : ℕ} (hD : 1 ≤ D)
    (z : FixedStream n T) (v : HilbVec H) (η : ℝ)
    (k : ℕ) (hist : Fin k → Option ℤ) (idx : Fin D) (i : Fin n) :
    normSq H ((stateBeforeStep hD z v η k hist).pred idx i) ≤ 1 := by
  unfold stateBeforeStep
  split_ifs with h
  · exact normSq_advanceTimeState_le_one z ⟨k / D, h.2⟩
      (replayStateAfter_normSq_le_one hD z v η k hist) idx i
  · exact replayStateAfter_normSq_le_one hD z v η k hist idx i

lemma normSq_parentVec_le_one {H n D : ℕ} (hH : 1 ≤ H) {st : LearnerState H n D}
    (hst : ∀ idx i, normSq H (st.pred idx i) ≤ 1) (idx : Fin D) (i : Fin n) :
    normSq H (parentVec st idx i) ≤ 1 := by
  unfold parentVec
  split_ifs with h
  · exact hst ⟨idx.val - 1, by omega⟩ i
  · rw [normSq_embedVec hH]

/-- Block counters depend ONLY on the public emission history `hist`, NEVER on the input stream `z`. -/
theorem replayStateAfter_counter_indep {T H n D : ℕ} (hD : 1 ≤ D)
    (z₁ z₂ : FixedStream n T) (v : HilbVec H) (η : ℝ)
    (k : ℕ) (hist : Fin k → Option ℤ) :
    (replayStateAfter hD z₁ v η k hist).counter =
      (replayStateAfter hD z₂ v η k hist).counter := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [replayStateAfter_succ, replayStateAfter_succ]
    have hpre : (stateBeforeStep hD z₁ v η k (Fin.init hist)).counter =
        (stateBeforeStep hD z₂ v η k (Fin.init hist)).counter := by
      unfold stateBeforeStep
      split_ifs
      · ext idx; simp [advanceTimeState, ih (Fin.init hist)]
      · exact ih (Fin.init hist)
    cases ho : hist (Fin.last k) with
    | none => simpa [applyEmission] using hpre
    | some y =>
      ext idx; simp [applyEmission, hpre]

theorem stateBeforeStep_counter_indep {T H n D : ℕ} (hD : 1 ≤ D)
    (z₁ z₂ : FixedStream n T) (v : HilbVec H) (η : ℝ)
    (k : ℕ) (hist : Fin k → Option ℤ) :
    (stateBeforeStep hD z₁ v η k hist).counter =
      (stateBeforeStep hD z₂ v η k hist).counter := by
  unfold stateBeforeStep
  split_ifs
  · ext idx; simp [advanceTimeState, replayStateAfter_counter_indep hD z₁ z₂ v η k hist]
  · exact replayStateAfter_counter_indep hD z₁ z₂ v η k hist

private lemma div_pos_of_pos_of_mod_eq_zero {k D : ℕ} (hD : 0 < D) (hk : 0 < k) (hmod : k % D = 0) :
    0 < k / D :=
  Nat.div_pos (Nat.le_of_dvd hk (Nat.dvd_of_mod_eq_zero hmod)) hD

private lemma div_pred_of_mod_eq_zero {k D : ℕ} (hD : 0 < D) (hk : 0 < k) (hmod : k % D = 0) :
    (k - 1) / D = k / D - 1 := by
  have hdm := Nat.div_add_mod k D
  rw [hmod, add_zero] at hdm
  have hqpos : 0 < k / D := div_pos_of_pos_of_mod_eq_zero hD hk hmod
  have hk_eq : k = D * (k / D - 1) + D := by
    have h1 : D * (k / D - 1) + D = D * (k / D - 1 + 1) := by ring
    rw [h1, Nat.sub_add_cancel hqpos, hdm]
  have hk1 : k - 1 = D * (k / D - 1) + (D - 1) := by omega
  rw [hk1, Nat.mul_add_div hD, Nat.div_eq_of_lt (by omega : D - 1 < D), add_zero]

private lemma div_pred_of_mod_ne_zero {k D : ℕ} (hD : 0 < D) (hmod : k % D ≠ 0) :
    (k - 1) / D = k / D := by
  have hdm := Nat.div_add_mod k D
  have hlt := Nat.mod_lt k hD
  have hk1 : k - 1 = D * (k / D) + (k % D - 1) := by omega
  rw [hk1, Nat.mul_add_div hD, Nat.div_eq_of_lt (by omega : k % D - 1 < D), add_zero]

/-- Exact tracking of true slot counts by `replayStateAfter`. -/
lemma replayStateAfter_counts {T H n D : ℕ} (hD : 1 ≤ D)
    (z : FixedStream n T) (v : HilbVec H) (η : ℝ)
    (k : ℕ) (hk : k ≤ T * D) (hist : Fin k → Option ℤ) (i : Fin n) :
    (replayStateAfter hD z v η k hist).counts i =
      fixedPrefixCount z (if k = 0 then 0 else (k - 1) / D + 1) i := by
  induction k with
  | zero => simp [replayStateAfter, initLearnerState]
  | succ k ih =>
    rw [replayStateAfter_succ]
    have happly : ∀ st : LearnerState H n D, ∀ idx o,
        (applyEmission v η idx o st).counts i = st.counts i := by
      intro st idx o; cases o <;> rfl
    rw [happly]
    unfold stateBeforeStep
    have hprev := ih (by omega) (Fin.init hist)
    by_cases hmod : k % D = 0
    · have hkT : k / D < T :=
        (Nat.div_lt_iff_lt_mul (by omega : 0 < D)).mpr (by omega)
      simp only [hmod, hkT, and_self, ↓reduceDIte, advanceTimeState, hprev]
      have hidx_eq : (if k = 0 then 0 else (k - 1) / D + 1) = k / D := by
        by_cases hk0 : k = 0
        · subst hk0; simp
        · simp only [hk0, ↓reduceIte]
          have hdiv := div_pred_of_mod_eq_zero (by omega) (Nat.pos_of_ne_zero hk0) hmod
          have hqpos := div_pos_of_pos_of_mod_eq_zero (by omega) (Nat.pos_of_ne_zero hk0) hmod
          omega
      rw [hidx_eq, ← fixedPrefixCount_succ z ⟨k / D, hkT⟩ i]
      simp
    · simp only [hmod, false_and, ↓reduceDIte, hprev]
      have hk0 : k ≠ 0 := by intro h; subst h; simp at hmod
      have hdiv := div_pred_of_mod_ne_zero (by omega : 0 < D) hmod
      simp [hk0, hdiv]

lemma stateBeforeStep_counts {T H n D : ℕ} (hD : 1 ≤ D)
    (z : FixedStream n T) (v : HilbVec H) (η : ℝ)
    {k : ℕ} (hk : k < T * D) (hist : Fin k → Option ℤ) (i : Fin n) :
    (stateBeforeStep hD z v η k hist).counts i = fixedPrefixCount z (k / D + 1) i := by
  have hlt : k / D < T := (Nat.div_lt_iff_lt_mul (by omega : 0 < D)).mpr hk
  unfold stateBeforeStep
  have hprev := replayStateAfter_counts hD z v η k hk.le hist i
  by_cases hmod : k % D = 0
  · simp only [hmod, hlt, and_self, ↓reduceDIte, advanceTimeState, hprev]
    have hidx_eq : (if k = 0 then 0 else (k - 1) / D + 1) = k / D := by
      by_cases hk0 : k = 0
      · subst hk0; simp
      · simp only [hk0, ↓reduceIte]
        have hdiv := div_pred_of_mod_eq_zero (by omega) (Nat.pos_of_ne_zero hk0) hmod
        have hqpos := div_pos_of_pos_of_mod_eq_zero (by omega) (Nat.pos_of_ne_zero hk0) hmod
        omega
    rw [hidx_eq, ← fixedPrefixCount_succ z ⟨k / D, hlt⟩ i]
  · simp only [hmod, false_and, ↓reduceDIte, hprev]
    have hk0 : k ≠ 0 := by intro h; subst h; simp at hmod
    have hdiv := div_pred_of_mod_ne_zero (by omega : 0 < D) hmod
    simp [hk0, hdiv]

/-- Slot-permutation equivariance of `replayStateAfter` on a fixed common transcript. -/
theorem replayStateAfter_slot_perm {T H n D : ℕ} (hD : 1 ≤ D)
    (z : FixedStream n T) (π : Equiv.Perm (Fin n)) (v : HilbVec H) (η : ℝ)
    (k : ℕ) (hist : Fin k → Option ℤ) :
    (∀ i, (replayStateAfter hD (fun t j => z t (π j)) v η k hist).counts i =
      (replayStateAfter hD z v η k hist).counts (π i)) ∧
    (∀ idx i, (replayStateAfter hD (fun t j => z t (π j)) v η k hist).pred idx i =
      (replayStateAfter hD z v η k hist).pred idx (π i)) := by
  induction k with
  | zero => exact ⟨fun _ => rfl, fun _ _ => rfl⟩
  | succ k ih =>
    rcases ih (Fin.init hist) with ⟨ih_c, ih_p⟩
    rw [replayStateAfter_succ, replayStateAfter_succ]
    have hpre_c : ∀ i, (stateBeforeStep hD (fun t j => z t (π j)) v η k (Fin.init hist)).counts i =
        (stateBeforeStep hD z v η k (Fin.init hist)).counts (π i) := by
      intro i
      unfold stateBeforeStep
      split_ifs
      · simp [advanceTimeState, ih_c i]
      · exact ih_c i
    have hpre_p : ∀ idx i, (stateBeforeStep hD (fun t j => z t (π j)) v η k (Fin.init hist)).pred idx i =
        (stateBeforeStep hD z v η k (Fin.init hist)).pred idx (π i) := by
      intro idx i
      unfold stateBeforeStep
      split_ifs
      · simp only [advanceTimeState, ih_p idx i]
      · exact ih_p idx i
    cases ho : hist (Fin.last k) with
    | none => exact ⟨hpre_c, hpre_p⟩
    | some y =>
      constructor
      · intro i; exact hpre_c i
      · intro idx i
        by_cases hle : (levelOfSubstep D hD (k % D)).val ≤ idx.val
        · simp only [applyEmission, hle, ↓reduceIte, hpre_p idx i]
        · simp only [applyEmission, hle, ↓reduceIte, hpre_p idx i]

/-- Discrepancy invariance under arbitrary slot permutations on a fixed transcript. -/
theorem levelDiscrepancy_slot_perm {T H n D : ℕ} (hD : 1 ≤ D)
    (z : FixedStream n T) (π : Equiv.Perm (Fin n)) (v : HilbVec H) (η : ℝ)
    (k : ℕ) (hist : Fin k → Option ℤ) (idx : Fin D) :
    levelDiscrepancy v (stateBeforeStep hD (fun t j => z t (π j)) v η k hist) idx =
      levelDiscrepancy v (stateBeforeStep hD z v η k hist) idx := by
  have ⟨hc, hp⟩ := replayStateAfter_slot_perm hD z π v η k hist
  have hpre_c : ∀ i, (stateBeforeStep hD (fun t j => z t (π j)) v η k hist).counts i =
      (stateBeforeStep hD z v η k hist).counts (π i) := by
    intro i; unfold stateBeforeStep; split_ifs
    · simp [advanceTimeState, hc i]
    · exact hc i
  have hpre_p : ∀ idx' i, (stateBeforeStep hD (fun t j => z t (π j)) v η k hist).pred idx' i =
      (stateBeforeStep hD z v η k hist).pred idx' (π i) := by
    intro idx' i; unfold stateBeforeStep; split_ifs
    · simp [advanceTimeState, hp idx' i]
    · exact hp idx' i
  unfold levelDiscrepancy
  refine Fintype.sum_equiv π _ _ fun i => ?_
  congr 1
  have hpar : parentVec (stateBeforeStep hD (fun t j => z t (π j)) v η k hist) idx i =
      parentVec (stateBeforeStep hD z v η k hist) idx (π i) := by
    unfold parentVec
    split_ifs
    · exact hpre_p _ i
    · rw [hpre_c i]
  rw [hpar, hpre_p idx i]

/-- **Slotwise Block Locality**: on a common transcript `hist`, the level-`idx` predictor of slot `i`
depends ONLY on the increments `z s i` inside the current level-`idx` block `[blockStart D idx t, t]`. -/
theorem replayStateAfter_slot_locality {T H n D : ℕ} (hD : 1 ≤ D)
    (z₁ z₂ : FixedStream n T) (v : HilbVec H) (η : ℝ)
    (idx : Fin D) (i : Fin n) (k : ℕ) (hk : k ≤ T * D) (hist : Fin k → Option ℤ)
    (hagree : ∀ s : Fin T,
      (k ≠ 0 → blockStart D idx ((k - 1) / D) ≤ s.val ∧ s.val ≤ (k - 1) / D) →
      z₁ s i = z₂ s i) :
    (replayStateAfter hD z₁ v η k hist).pred idx i =
      (replayStateAfter hD z₂ v η k hist).pred idx i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [replayStateAfter_succ, replayStateAfter_succ]
    have hpre : (stateBeforeStep hD z₁ v η k (Fin.init hist)).pred idx i =
        (stateBeforeStep hD z₂ v η k (Fin.init hist)).pred idx i := by
      unfold stateBeforeStep
      by_cases hmod : k % D = 0
      · have hkT : k / D < T := (Nat.div_lt_iff_lt_mul (by omega : 0 < D)).mpr (by omega)
        simp only [hmod, hkT, and_self, ↓reduceDIte, advanceTimeState]
        have hzt : z₁ ⟨k / D, hkT⟩ i = z₂ ⟨k / D, hkT⟩ i :=
          hagree ⟨k / D, hkT⟩ (fun _ => ⟨blockStart_le D idx (k / D), le_rfl⟩)
        rw [hzt]
        by_cases hreset : (k / D) % blockLen D idx = 0
        · simp [hreset]
        · simp only [hreset, ↓reduceIte]
          congr 1
          refine ih (by omega) (Fin.init hist) fun s hs => ?_
          apply hagree s
          intro _
          have hk0 : k ≠ 0 := by intro h; subst h; simp at hreset
          rcases hs hk0 with ⟨hs_lo, hs_hi⟩
          have hpred_t := div_pred_of_mod_eq_zero (by omega : 0 < D) (Nat.pos_of_ne_zero hk0) hmod
          rw [hpred_t, blockStart_pred_eq_of_mod_ne_zero D idx hreset] at hs_lo
          rw [hpred_t] at hs_hi
          exact ⟨hs_lo, hs_hi.trans (Nat.sub_le _ _)⟩
      · simp only [hmod, false_and, ↓reduceDIte]
        refine ih (by omega) (Fin.init hist) fun s hs => ?_
        apply hagree s
        intro _
        have hk0 : k ≠ 0 := by intro h; subst h; simp at hmod
        rcases hs hk0 with ⟨hs_lo, hs_hi⟩
        have hdiv := div_pred_of_mod_ne_zero (by omega : 0 < D) hmod
        rw [hdiv] at hs_lo hs_hi
        exact ⟨hs_lo, hs_hi⟩
    cases ho : hist (Fin.last k) with
    | none => exact hpre
    | some y =>
      by_cases hle : (levelOfSubstep D hD (k % D)).val ≤ idx.val
      · simp only [applyEmission, hle, ↓reduceIte, hpre]
      · simp only [applyEmission, hle, ↓reduceIte, hpre]

lemma stateBeforeStep_slot_locality {T H n D : ℕ} (hD : 1 ≤ D)
    (z₁ z₂ : FixedStream n T) (v : HilbVec H) (η : ℝ)
    (idx : Fin D) (i : Fin n) {k : ℕ} (hk : k < T * D) (hist : Fin k → Option ℤ)
    (hagree : ∀ s : Fin T,
      blockStart D idx (k / D) ≤ s.val → s.val ≤ k / D → z₁ s i = z₂ s i) :
    (stateBeforeStep hD z₁ v η k hist).pred idx i =
      (stateBeforeStep hD z₂ v η k hist).pred idx i := by
  have hkT : k / D < T := (Nat.div_lt_iff_lt_mul (by omega : 0 < D)).mpr hk
  unfold stateBeforeStep
  by_cases hmod : k % D = 0
  · simp only [hmod, hkT, and_self, ↓reduceDIte, advanceTimeState]
    have hzt : z₁ ⟨k / D, hkT⟩ i = z₂ ⟨k / D, hkT⟩ i :=
      hagree ⟨k / D, hkT⟩ (blockStart_le D idx (k / D)) le_rfl
    rw [hzt]
    by_cases hreset : (k / D) % blockLen D idx = 0
    · simp [hreset]
    · simp only [hreset, ↓reduceIte]
      congr 1
      refine replayStateAfter_slot_locality hD z₁ z₂ v η idx i k hk.le hist fun s hs => ?_
      have hk0 : k ≠ 0 := by intro h; subst h; simp at hreset
      rcases hs hk0 with ⟨hs_lo, hs_hi⟩
      have hpred_t := div_pred_of_mod_eq_zero (by omega : 0 < D) (Nat.pos_of_ne_zero hk0) hmod
      rw [hpred_t, blockStart_pred_eq_of_mod_ne_zero D idx hreset] at hs_lo
      rw [hpred_t] at hs_hi
      exact hagree s hs_lo (hs_hi.trans (Nat.sub_le _ _))
  · simp only [hmod, false_and, ↓reduceDIte]
    refine replayStateAfter_slot_locality hD z₁ z₂ v η idx i k hk.le hist fun s hs => ?_
    have hk0 : k ≠ 0 := by intro h; subst h; simp at hmod
    rcases hs hk0 with ⟨hs_lo, hs_hi⟩
    have hdiv := div_pred_of_mod_ne_zero (by omega : 0 < D) hmod
    rw [hdiv] at hs_lo hs_hi
    exact hagree s hs_lo hs_hi

/-- **Discrepancy locality**: if after a slot permutation `π`, two streams agree on all steps in
the parent block `[parentBlockStart D idx (k / D), k / D]`, their conditional discrepancies agree
IDENTICALLY on the common transcript `hist`. -/
theorem levelDiscrepancy_eq_of_parentBlock_eq {T H n D : ℕ} (hD : 1 ≤ D)
    (z₁ z₂ : FixedStream n T) (π : Equiv.Perm (Fin n)) (v : HilbVec H) (η : ℝ)
    {k : ℕ} (hk : k < T * D) (hist : Fin k → Option ℤ) (idx : Fin D)
    (hagree : ∀ (i : Fin n) (s : Fin T),
      parentBlockStart D idx (k / D) ≤ s.val → s.val ≤ k / D → z₁ s i = z₂ s (π i)) :
    levelDiscrepancy v (stateBeforeStep hD z₁ v η k hist) idx =
      levelDiscrepancy v (stateBeforeStep hD z₂ v η k hist) idx := by
  rw [← levelDiscrepancy_slot_perm hD z₂ π v η k hist idx]
  set z₂' : FixedStream n T := fun t j => z₂ t (π j)
  unfold levelDiscrepancy
  refine Finset.sum_congr rfl fun i _ => ?_
  have hpred : (stateBeforeStep hD z₁ v η k hist).pred idx i =
      (stateBeforeStep hD z₂' v η k hist).pred idx i :=
    stateBeforeStep_slot_locality hD z₁ z₂' v η idx i hk hist fun s hs_lo hs_hi =>
      hagree i s ((parentBlockStart_le_blockStart D idx (k / D)).trans hs_lo) hs_hi
  have hpar : parentVec (stateBeforeStep hD z₁ v η k hist) idx i =
      parentVec (stateBeforeStep hD z₂' v η k hist) idx i := by
    unfold parentVec
    split_ifs with hidx
    · exact stateBeforeStep_slot_locality hD z₁ z₂' v η ⟨idx.val - 1, by omega⟩ i hk hist
        fun s hs_lo hs_hi => hagree i s (by simpa [parentBlockStart, hidx] using hs_lo) hs_hi
    · rw [stateBeforeStep_counts hD z₁ v η hk hist i, stateBeforeStep_counts hD z₂' v η hk hist i]
      congr 1
      unfold fixedPrefixCount
      refine Finset.sum_congr rfl fun s _ => ?_
      split_ifs with hlt
      · exact hagree i s (by simp [parentBlockStart, hidx]) (by omega)
      · rfl
  rw [hpar, hpred]

/-- **Discrepancy sensitivity (`≤ 8 B`)**: if after a slot permutation `π`, two streams differ on
at most `2` slots up through time `k / D`, then on any common history `hist` their conditional
discrepancies differ by at most `8 * B` (whenever `‖v‖ ≤ B`). -/
theorem abs_levelDiscrepancy_sub_le {T H n D : ℕ} (hD : 1 ≤ D) (hH : 1 ≤ H)
    (z₁ z₂ : FixedStream n T) (π : Equiv.Perm (Fin n)) (v : HilbVec H) {B : ℝ}
    (hv : hNorm H v ≤ B) (η : ℝ)
    {k : ℕ} (hk : k < T * D) (hist : Fin k → Option ℤ) (idx : Fin D)
    {badSlots : Finset (Fin n)} (hbad_card : badSlots.card ≤ 2)
    (hgood : ∀ i : Fin n, i ∉ badSlots → ∀ s : Fin T, s.val ≤ k / D → z₁ s i = z₂ s (π i)) :
    |levelDiscrepancy v (stateBeforeStep hD z₁ v η k hist) idx -
      levelDiscrepancy v (stateBeforeStep hD z₂ v η k hist) idx| ≤ 8 * B := by
  rw [← levelDiscrepancy_slot_perm hD z₂ π v η k hist idx]
  set z₂' : FixedStream n T := fun t j => z₂ t (π j)
  unfold levelDiscrepancy
  rw [← Finset.sum_sub_distrib]
  have hB0 : 0 ≤ B := (hNorm_nonneg H v).trans hv
  have hslot_zero : ∀ i : Fin n, i ∉ badSlots →
      ip H v (parentVec (stateBeforeStep hD z₁ v η k hist) idx i -
          (stateBeforeStep hD z₁ v η k hist).pred idx i) -
      ip H v (parentVec (stateBeforeStep hD z₂' v η k hist) idx i -
          (stateBeforeStep hD z₂' v η k hist).pred idx i) = 0 := by
    intro i hi
    have hpred : (stateBeforeStep hD z₁ v η k hist).pred idx i =
        (stateBeforeStep hD z₂' v η k hist).pred idx i :=
      stateBeforeStep_slot_locality hD z₁ z₂' v η idx i hk hist fun s _ hs_hi => hgood i hi s hs_hi
    have hpar : parentVec (stateBeforeStep hD z₁ v η k hist) idx i =
        parentVec (stateBeforeStep hD z₂' v η k hist) idx i := by
      unfold parentVec
      split_ifs with hidx
      · exact stateBeforeStep_slot_locality hD z₁ z₂' v η ⟨idx.val - 1, by omega⟩ i hk hist
          fun s _ hs_hi => hgood i hi s hs_hi
      · rw [stateBeforeStep_counts hD z₁ v η hk hist i, stateBeforeStep_counts hD z₂' v η hk hist i]
        congr 1
        unfold fixedPrefixCount
        refine Finset.sum_congr rfl fun s _ => ?_
        split_ifs with hlt
        · exact hgood i hi s (by omega)
        · rfl
    rw [hpar, hpred, sub_self]
  have hslot_bound : ∀ i : Fin n,
      |ip H v (parentVec (stateBeforeStep hD z₁ v η k hist) idx i -
          (stateBeforeStep hD z₁ v η k hist).pred idx i) -
      ip H v (parentVec (stateBeforeStep hD z₂' v η k hist) idx i -
          (stateBeforeStep hD z₂' v η k hist).pred idx i)| ≤ 4 * B := by
    intro i
    have hip_unit : ∀ x : HilbVec H, normSq H x ≤ 1 → |ip H v x| ≤ B := by
      intro x hx
      have h1 := abs_ip_le_hNorm_mul H v x
      have hxnorm : hNorm H x ≤ 1 := Real.sqrt_le_one.mpr hx
      have h2 : hNorm H v * hNorm H x ≤ B * 1 :=
        mul_le_mul hv hxnorm (hNorm_nonneg H x) hB0
      linarith
    have h1 := hip_unit _ (normSq_parentVec_le_one hH (stateBeforeStep_normSq_le_one hD z₁ v η k hist) idx i)
    have h2 := hip_unit _ (stateBeforeStep_normSq_le_one hD z₁ v η k hist idx i)
    have h3 := hip_unit _ (normSq_parentVec_le_one hH (stateBeforeStep_normSq_le_one hD z₂' v η k hist) idx i)
    have h4 := hip_unit _ (stateBeforeStep_normSq_le_one hD z₂' v η k hist idx i)
    rw [ip_sub_right, ip_sub_right]
    have habs : ∀ a b c d : ℝ, |a| ≤ B → |b| ≤ B → |c| ≤ B → |d| ≤ B → |(a - b) - (c - d)| ≤ 4 * B := by
      intro a b c d ha hb hc hd
      rw [abs_le] at ha hb hc hd ⊢
      constructor <;> linarith
    exact habs _ _ _ _ h1 h2 h3 h4
  calc
    |∑ i : Fin n,
        (ip H v (parentVec (stateBeforeStep hD z₁ v η k hist) idx i -
            (stateBeforeStep hD z₁ v η k hist).pred idx i) -
         ip H v (parentVec (stateBeforeStep hD z₂' v η k hist) idx i -
            (stateBeforeStep hD z₂' v η k hist).pred idx i))|
      ≤ ∑ i : Fin n,
          |ip H v (parentVec (stateBeforeStep hD z₁ v η k hist) idx i -
              (stateBeforeStep hD z₁ v η k hist).pred idx i) -
           ip H v (parentVec (stateBeforeStep hD z₂' v η k hist) idx i -
              (stateBeforeStep hD z₂' v η k hist).pred idx i)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ badSlots,
          |ip H v (parentVec (stateBeforeStep hD z₁ v η k hist) idx i -
              (stateBeforeStep hD z₁ v η k hist).pred idx i) -
           ip H v (parentVec (stateBeforeStep hD z₂' v η k hist) idx i -
              (stateBeforeStep hD z₂' v η k hist).pred idx i)| := by
          symm
          refine Finset.sum_subset (Finset.subset_univ badSlots) fun i _ hi => ?_
          rw [hslot_zero i hi, abs_zero]
    _ ≤ ∑ _i ∈ badSlots, 4 * B := Finset.sum_le_sum fun i _ => hslot_bound i
    _ = (badSlots.card : ℝ) * (4 * B) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) * (4 * B) := by
          have hcard : (badSlots.card : ℝ) ≤ 2 := by exact_mod_cast hbad_card
          nlinarith
    _ = 8 * B := by ring

/-! #### Deterministic Good-Noise Potential Drop & Accuracy Theorem -/

/-- Potential `V_j = ∑_i ‖x_{j-1, i} - x_{j, i}‖²` at level `idx : Fin D`. -/
noncomputable def levelPotential {H n D : ℕ} (st : LearnerState H n D) (idx : Fin D) : ℝ :=
  ∑ i : Fin n, normSq H (parentVec st idx i - st.pred idx i)

lemma levelPotential_nonneg {H n D : ℕ} (st : LearnerState H n D) (idx : Fin D) :
    0 ≤ levelPotential st idx :=
  Finset.sum_nonneg fun _i _ => normSq_nonneg H _

/-- Good-noise emission condition at a single learner test with true discrepancy `d`,
threshold parameter `A`, and noise cutoff `h` (with `+ 1` for floor rounding). -/
def isGoodEmission (d A h : ℝ) : Option ℤ → Prop
  | none => |d| ≤ A + 2 * (h + 1)
  | some y => |(y : ℝ) - d| ≤ h + 1 ∧ A + h + 1 ≤ |(y : ℝ)|

/-- Any integer noise draw `|z| ≤ h` produces a good emission under `censorInt (A + h + 1)`. -/
lemma isGoodEmission_of_noise_le {d A h : ℝ}
    {z : ℤ} (hz : |(z : ℝ)| ≤ h) :
    isGoodEmission d A h (censorInt (A + h + 1) (⌊d⌋ + z)) := by
  have herr : |((⌊d⌋ + z : ℤ) : ℝ) - d| ≤ h + 1 := by
    have hfl1 : (⌊d⌋ : ℝ) ≤ d := Int.floor_le d
    have hfl2 : d < (⌊d⌋ : ℝ) + 1 := Int.lt_floor_add_one d
    have hz1 : -h ≤ (z : ℝ) := (abs_le.mp hz).1
    have hz2 : (z : ℝ) ≤ h := (abs_le.mp hz).2
    push_cast
    rw [abs_le]
    constructor <;> linarith
  unfold censorInt
  split_ifs with hlt
  · simp only [isGoodEmission]
    have htri : |d| ≤ |((⌊d⌋ + z : ℤ) : ℝ)| + |((⌊d⌋ + z : ℤ) : ℝ) - d| := by
      have h1 := abs_sub_le d ((⌊d⌋ + z : ℤ) : ℝ) 0
      simp only [sub_zero] at h1
      rw [abs_sub_comm] at h1
      linarith
    linarith
  · simp only [isGoodEmission]
    exact ⟨herr, not_lt.mp hlt⟩

/-- For any good non-null emission `some y`, the sign matches `d` and `sgn(y) * d ≥ A`. -/
lemma goodEmission_some_progress {d A h : ℝ} {y : ℤ}
    (hgood : isGoodEmission d A h (some y)) :
    (if 0 ≤ y then (1 : ℝ) else -1) * d ≥ A := by
  rcases hgood with ⟨herr, hy⟩
  have h1 : (y : ℝ) - d ≤ h + 1 := (abs_le.mp herr).2
  have h2 : -(h + 1) ≤ (y : ℝ) - d := (abs_le.mp herr).1
  by_cases hy0 : 0 ≤ y
  · have hyr : 0 ≤ (y : ℝ) := by exact_mod_cast hy0
    rw [abs_of_nonneg hyr] at hy
    simp only [hy0, ↓reduceIte, one_mul]
    linarith
  · push Not at hy0
    have hyr : (y : ℝ) < 0 := by exact_mod_cast hy0
    rw [abs_of_neg hyr] at hy
    have hnot : ¬ (0 ≤ y) := not_le.mpr hy0
    simp only [hnot, ↓reduceIte]
    linarith

/-- Numeric value of an emission (`none ↦ 0`, `some y ↦ (y : ℝ)`). -/
def emissionVal : Option ℤ → ℝ
  | none => 0
  | some y => (y : ℝ)

lemma abs_emissionVal_sub_le_of_good {d A h : ℝ} (hA : 0 ≤ A) (hh : 0 ≤ h) {o : Option ℤ}
    (hgood : isGoodEmission d A h o) :
    |emissionVal o - d| ≤ A + 2 * (h + 1) := by
  cases o with
  | none =>
    unfold isGoodEmission at hgood
    simpa [emissionVal, abs_neg] using hgood
  | some y =>
    exact hgood.1.trans (by linarith)

/-- **Core Potential-Drop & Uncappedness Invariant**:
On any transcript satisfying `isGoodEmission` at every uncapped step, for EVERY prefix `k ≤ T * D`
and EVERY level `idx : Fin D`,
`levelPotential st idx + (st.counter idx : ℝ) / ε ≤ n`.
In particular, since `M = ⌈n ε⌉₊ + 1 > n ε`, the block cap NEVER intervenes on any good-noise path! -/
theorem learner_potential_invariant {T H n D M : ℕ} (hD : 1 ≤ D) (hH : 1 ≤ H) (hn : 1 ≤ n)
    (z : FixedStream n T) (v : HilbVec H) {B ε A η h : ℝ}
    (hB : 0 < B) (hv : normSq H v ≤ B ^ 2)
    (hε : 0 < ε) (hA : A = B * Real.sqrt ((n : ℝ) / ε))
    (hη : η = A / ((n : ℝ) * B ^ 2))
    (hM : (n : ℝ) * ε < (M : ℝ))
    (ω : Fin (T * D) → Option ℤ)
    (hgood : ∀ k : Fin (T * D),
      (stateBeforeStep hD z v η k.val (transcriptPrefix k.val k.isLt.le ω)).counter
        (levelOfSubstep D hD (k.val % D)) < M →
      isGoodEmission
        (levelDiscrepancy v (stateBeforeStep hD z v η k.val (transcriptPrefix k.val k.isLt.le ω))
          (levelOfSubstep D hD (k.val % D))) A h (ω k)) :
    ∀ (k : ℕ) (hk : k ≤ T * D) (idx : Fin D),
      levelPotential (replayStateAfter hD z v η k (transcriptPrefix k hk ω)) idx +
        ((replayStateAfter hD z v η k (transcriptPrefix k hk ω)).counter idx : ℝ) / ε ≤ (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hA_pos : 0 < A := by rw [hA]; positivity
  have hη_pos : 0 < η := by rw [hη]; positivity
  -- Helper: time advance preserves `levelPotential + counter / ε ≤ n`.
  have hadvance : ∀ (t : Fin T) (st : LearnerState H n D),
      (∀ j i, normSq H (st.pred j i) ≤ 1) →
      (∀ j, levelPotential st j + (st.counter j : ℝ) / ε ≤ (n : ℝ)) →
      ∀ idx : Fin D,
        levelPotential (advanceTimeState z t st) idx +
          ((advanceTimeState z t st).counter idx : ℝ) / ε ≤ (n : ℝ) := by
    intro t st hnorm hinv idx
    by_cases hreset : t.val % blockLen D idx = 0
    · -- Reset at level `idx`: `pred idx = 0` and `counter idx = 0`, so `levelPotential ≤ n`.
      have hc0 : (advanceTimeState z t st).counter idx = 0 := by simp [advanceTimeState, hreset]
      rw [hc0, Nat.cast_zero, zero_div, add_zero]
      unfold levelPotential
      calc
        ∑ i : Fin n, normSq H (parentVec (advanceTimeState z t st) idx i -
            (advanceTimeState z t st).pred idx i)
          = ∑ i : Fin n, normSq H (parentVec (advanceTimeState z t st) idx i) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              simp [advanceTimeState, hreset]
        _ ≤ ∑ _i : Fin n, (1 : ℝ) := by
              refine Finset.sum_le_sum fun i _ => ?_
              exact normSq_parentVec_le_one hH (normSq_advanceTimeState_le_one z t hnorm) idx i
        _ = (n : ℝ) := by simp
    · -- No reset at level `idx`: by nesting, parent does NOT reset either; both shift by isometry!
      have hc_eq : (advanceTimeState z t st).counter idx = st.counter idx := by
        simp [advanceTimeState, hreset]
      have hpot_eq : levelPotential (advanceTimeState z t st) idx = levelPotential st idx := by
        unfold levelPotential
        refine Finset.sum_congr rfl fun i _ => ?_
        have hpred_eq : (advanceTimeState z t st).pred idx i = shiftOp H (z t i) (st.pred idx i) := by
          simp [advanceTimeState, hreset]
        have hpar_eq : parentVec (advanceTimeState z t st) idx i = shiftOp H (z t i) (parentVec st idx i) := by
          unfold parentVec
          split_ifs with hidx
          · have hpar_noreset : t.val % blockLen D ⟨idx.val - 1, by omega⟩ ≠ 0 :=
              fun h => hreset (mod_child_eq_zero_of_mod_parent_eq_zero D hidx h)
            simp [advanceTimeState, hpar_noreset]
          · simp only [advanceTimeState]
            exact (shiftOp_embedVec H (z t i) (st.counts i)).symm
        rw [hpar_eq, hpred_eq, ← shiftOp_sub, normSq_shiftOp]
      rw [hc_eq, hpot_eq]
      exact hinv idx
  intro k
  induction k with
  | zero =>
    intro _ idx
    simp only [replayStateAfter, initLearnerState, Nat.cast_zero, zero_div, add_zero]
    unfold levelPotential
    calc
      ∑ i : Fin n, normSq H (parentVec (initLearnerState H n D) idx i - 0)
        = ∑ i : Fin n, normSq H (parentVec (initLearnerState H n D) idx i) := by simp
      _ ≤ ∑ _i : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ =>
            normSq_parentVec_le_one hH (fun _ _ => by simp [initLearnerState, normSq_zero]) idx i
      _ = (n : ℝ) := by simp
  | succ k ih =>
    intro hk idx
    have hk_lt : k < T * D := by omega
    have hinit_pre : Fin.init (transcriptPrefix (k + 1) hk ω) =
        transcriptPrefix k hk_lt.le ω := by
      ext i; rfl
    have hlast_pre : transcriptPrefix (k + 1) hk ω (Fin.last k) = ω ⟨k, hk_lt⟩ := rfl
    rw [replayStateAfter_succ, hinit_pre, hlast_pre]
    set stPre := stateBeforeStep hD z v η k (transcriptPrefix k hk_lt.le ω)
    set idx₀ := levelOfSubstep D hD (k % D)
    have hpre_inv : ∀ j : Fin D, levelPotential stPre j + (stPre.counter j : ℝ) / ε ≤ (n : ℝ) := by
      dsimp only [stPre]; unfold stateBeforeStep
      split_ifs with h
      · exact hadvance ⟨k / D, h.2⟩ _
          (replayStateAfter_normSq_le_one hD z v η k _) (ih hk_lt.le)
      · exact ih hk_lt.le
    have hpre_norm : ∀ j i, normSq H (stPre.pred j i) ≤ 1 :=
      stateBeforeStep_normSq_le_one hD z v η k _
    -- From `hpre_inv idx₀`, the counter at `idx₀` is strictly less than `M`!
    have huncapped : stPre.counter idx₀ < M := by
      have h1 := hpre_inv idx₀
      have hpot0 : 0 ≤ levelPotential stPre idx₀ := levelPotential_nonneg stPre idx₀
      have hdiv : (stPre.counter idx₀ : ℝ) / ε ≤ (n : ℝ) := by linarith
      have hmul : (stPre.counter idx₀ : ℝ) ≤ (n : ℝ) * ε := (div_le_iff₀ hε).mp hdiv
      have hlt : (stPre.counter idx₀ : ℝ) < (M : ℝ) := hmul.trans_lt hM
      exact_mod_cast hlt
    have hgood_k : isGoodEmission (levelDiscrepancy v stPre idx₀) A h (ω ⟨k, hk_lt⟩) :=
      hgood ⟨k, hk_lt⟩ huncapped
    cases ho : ω ⟨k, hk_lt⟩ with
    | none =>
      simpa [applyEmission] using hpre_inv idx
    | some y =>
      rw [ho] at hgood_k
      let sgn : ℝ := if 0 ≤ y then 1 else -1
      have hsgn_sq : sgn ^ 2 = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
      have hprog : sgn * levelDiscrepancy v stPre idx₀ ≥ A :=
        goodEmission_some_progress hgood_k
      by_cases hlt_idx : idx.val < idx₀.val
      · -- Shallower level `idx < idx₀`: untouched!
        have hne : idx ≠ idx₀ := fun h => by subst h; omega
        have hnotle : ¬ idx₀.val ≤ idx.val := by omega
        have hc : (applyEmission v η idx₀ (some y) stPre).counter idx = stPre.counter idx := by
          simp [applyEmission, hne]
        have hpot : levelPotential (applyEmission v η idx₀ (some y) stPre) idx = levelPotential stPre idx := by
          unfold levelPotential
          refine Finset.sum_congr rfl fun i _ => ?_
          have hp1 : (applyEmission v η idx₀ (some y) stPre).pred idx i = stPre.pred idx i := by
            simp only [applyEmission, hnotle, ↓reduceIte]
          have hpar1 : parentVec (applyEmission v η idx₀ (some y) stPre) idx i = parentVec stPre idx i := by
            unfold parentVec
            split_ifs with hidx
            · have hnotle_p : ¬ idx₀.val ≤ idx.val - 1 := by omega
              simp only [applyEmission, hnotle_p, ↓reduceIte]
            · rfl
          rw [hp1, hpar1]
        rw [hc, hpot]
        exact hpre_inv idx
      · by_cases heq_idx : idx = idx₀
        · -- Exact level `idx = idx₀`: parent untouched, child updated, potential drops by `≥ 1/ε`!
          rw [heq_idx]
          have hc : (applyEmission v η idx₀ (some y) stPre).counter idx₀ = stPre.counter idx₀ + 1 := by
            simp [applyEmission]
          have hpot_drop :
              levelPotential (applyEmission v η idx₀ (some y) stPre) idx₀ ≤
                levelPotential stPre idx₀ - 1 / ε := by
            have hterm : ∀ i : Fin n,
                normSq H (parentVec (applyEmission v η idx₀ (some y) stPre) idx₀ i -
                    (applyEmission v η idx₀ (some y) stPre).pred idx₀ i) ≤
                  normSq H (parentVec stPre idx₀ i - stPre.pred idx₀ i) -
                    2 * (sgn * η) * ip H v (parentVec stPre idx₀ i - stPre.pred idx₀ i) +
                    η ^ 2 * normSq H v := by
              intro i
              have hp1 : (applyEmission v η idx₀ (some y) stPre).pred idx₀ i =
                  projBall H (stPre.pred idx₀ i + (sgn * η) • v) := by
                simp only [applyEmission, le_refl, ↓reduceIte, sgn]
              have hpar1 : parentVec (applyEmission v η idx₀ (some y) stPre) idx₀ i = parentVec stPre idx₀ i := by
                unfold parentVec
                split_ifs with hidx
                · have hnotle_p : ¬ idx₀.val ≤ idx₀.val - 1 := by omega
                  simp only [applyEmission, hnotle_p, ↓reduceIte]
                · rfl
              rw [hp1, hpar1]
              have hstep := projBall_progress_le H (normSq_parentVec_le_one hH hpre_norm idx₀ i)
                (stPre.pred idx₀ i) ((sgn * η) • v)
              rw [ip_smul_right, ip_comm H (parentVec stPre idx₀ i - stPre.pred idx₀ i) v,
                  normSq_smul, mul_pow, hsgn_sq, one_mul] at hstep
              linarith
            have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
            have hsum' : levelPotential (applyEmission v η idx₀ (some y) stPre) idx₀ ≤
                levelPotential stPre idx₀ - 2 * (sgn * η) * levelDiscrepancy v stPre idx₀ +
                  (n : ℝ) * (η ^ 2 * normSq H v) := by
              unfold levelPotential levelDiscrepancy
              linarith [hsum]
            have h1 : 2 * η * A ≤ 2 * (sgn * η) * levelDiscrepancy v stPre idx₀ := by
              have : 2 * (sgn * η) * levelDiscrepancy v stPre idx₀ =
                  2 * η * (sgn * levelDiscrepancy v stPre idx₀) := by ring
              rw [this]
              exact mul_le_mul_of_nonneg_left hprog (by positivity)
            have h2 : (n : ℝ) * (η ^ 2 * normSq H v) ≤ (n : ℝ) * η ^ 2 * B ^ 2 := by
              have hmul := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (n : ℝ) * η ^ 2)
              linarith
            have h3 : 2 * η * A - (n : ℝ) * η ^ 2 * B ^ 2 = 1 / ε := by
              have hAsq : A ^ 2 * ε = B ^ 2 * (n : ℝ) := by
                rw [hA, mul_pow, Real.sq_sqrt (by positivity), mul_div_assoc',
                    div_mul_cancel₀ _ hε.ne']
              rw [hη]
              have hBne : B ≠ 0 := hB.ne'
              have hnne : (n : ℝ) ≠ 0 := hn_pos.ne'
              have hεne : ε ≠ 0 := hε.ne'
              field_simp [hBne, hnne, hεne]
              linarith
            linarith
          rw [hc]
          have hcast : ((stPre.counter idx₀ + 1 : ℕ) : ℝ) / ε = (stPre.counter idx₀ : ℝ) / ε + 1 / ε := by
            push_cast; ring
          rw [hcast]
          linarith [hpre_inv idx₀]
        · -- Deeper level `idx > idx₀`: shared correction contracts pairwise distance weakly!
          have hgt : idx₀.val < idx.val := by
            have hne_val : idx.val ≠ idx₀.val := fun h => heq_idx (Fin.ext h)
            omega
          have hidx_pos : 0 < idx.val := by omega
          have hle_c : idx₀.val ≤ idx.val := hgt.le
          have hle_p : idx₀.val ≤ idx.val - 1 := by omega
          have hc : (applyEmission v η idx₀ (some y) stPre).counter idx = stPre.counter idx := by
            simp [applyEmission, heq_idx]
          have hpot : levelPotential (applyEmission v η idx₀ (some y) stPre) idx ≤
              levelPotential stPre idx := by
            unfold levelPotential
            refine Finset.sum_le_sum fun i _ => ?_
            have hp1 : (applyEmission v η idx₀ (some y) stPre).pred idx i =
                projBall H (stPre.pred idx i + (sgn * η) • v) := by
              simp only [applyEmission, hle_c, ↓reduceIte, sgn]
            have hpar1 : parentVec (applyEmission v η idx₀ (some y) stPre) idx i =
                projBall H (parentVec stPre idx i + (sgn * η) • v) := by
              unfold parentVec
              simp only [hidx_pos, ↓reduceDIte, applyEmission, hle_p, ↓reduceIte, sgn]
            rw [hp1, hpar1]
            exact projBall_step_nonexpansive H (parentVec stPre idx i) (stPre.pred idx i) ((sgn * η) • v)
          rw [hc]
          linarith [hpre_inv idx]

/-- **Telescoping & Simultaneous Good-Noise Accuracy Bound for the Fixed-Universe Learner**:
On any transcript satisfying `isGoodEmission` at every uncapped step, for EVERY time `t : Fin T`,
the sum of the `D` emitted values at time `t` approximates `fixedDistinctCount mode z (t + 1)`
within `D * (A + 2 * (h + 1))`. -/
theorem learner_good_noise_accuracy {T H n D M : ℕ} (hD : 1 ≤ D)
    (hH : 1 ≤ H) (hN : 2 * T + 1 ≤ 2 ^ H) (hn : 1 ≤ n) (mode : PresenceMode)
    (z : FixedStream n T) (hz : FixedStreamBounded z)
    {B ε A η h : ℝ} (hB : 0 < B) (hv : normSq H (readoutVec T H mode) ≤ B ^ 2)
    (hε : 0 < ε) (hA : A = B * Real.sqrt ((n : ℝ) / ε))
    (hη : η = A / ((n : ℝ) * B ^ 2)) (hh : 0 ≤ h)
    (hM : (n : ℝ) * ε < (M : ℝ))
    (ω : Fin (T * D) → Option ℤ)
    (hgood : ∀ k : Fin (T * D),
      (stateBeforeStep hD z (readoutVec T H mode) η k.val (transcriptPrefix k.val k.isLt.le ω)).counter
        (levelOfSubstep D hD (k.val % D)) < M →
      isGoodEmission
        (levelDiscrepancy (readoutVec T H mode)
          (stateBeforeStep hD z (readoutVec T H mode) η k.val (transcriptPrefix k.val k.isLt.le ω))
          (levelOfSubstep D hD (k.val % D))) A h (ω k)) :
    ∀ t : Fin T,
      |(∑ r : Fin D, emissionVal (ω ⟨t.val * D + r.val, by nlinarith [t.isLt, r.isLt]⟩)) -
        fixedDistinctCount mode z (t.val + 1)| ≤
      (D : ℝ) * (A + 2 * (h + 1)) := by
  set v := readoutVec T H mode
  have hA_nn : 0 ≤ A := by rw [hA]; positivity
  have hinv := learner_potential_invariant hD hH hn z v hB hv hε hA hη hM ω hgood
  intro t
  have htD_lt : t.val * D < T * D := by nlinarith [t.isLt]
  set st0 := stateBeforeStep hD z v η (t.val * D) (transcriptPrefix (t.val * D) htD_lt.le ω)
  have hpre_eq : ∀ (r : Fin D),
      (∀ idx : Fin D, idx.val ≤ D - 1 - r.val →
        (stateBeforeStep hD z v η (t.val * D + r.val)
          (transcriptPrefix (t.val * D + r.val) (by nlinarith [t.isLt, r.isLt]) ω)).pred idx =
        st0.pred idx) ∧
      (stateBeforeStep hD z v η (t.val * D + r.val)
        (transcriptPrefix (t.val * D + r.val) (by nlinarith [t.isLt, r.isLt]) ω)).counts =
        st0.counts := by
    intro r
    rcases r with ⟨r, hr⟩
    induction r with
    | zero =>
      exact ⟨fun _ _ => rfl, rfl⟩
    | succ r ih =>
      have hr' : r < D := by omega
      rcases ih hr' with ⟨ih_p, ih_c⟩
      have hstep_mod : (t.val * D + (r + 1)) % D ≠ 0 := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]
        omega
      have hprev_eq :
          stateBeforeStep hD z v η (t.val * D + (r + 1))
            (transcriptPrefix (t.val * D + (r + 1)) (by nlinarith [t.isLt]) ω) =
          applyEmission v η (levelOfSubstep D hD r)
            (ω ⟨t.val * D + r, by nlinarith [t.isLt]⟩)
            (stateBeforeStep hD z v η (t.val * D + r)
              (transcriptPrefix (t.val * D + r) (by nlinarith [t.isLt]) ω)) := by
        unfold stateBeforeStep
        simp only [hstep_mod, false_and, ↓reduceDIte]
        have h1 :
            replayStateAfter hD z v η (t.val * D + (r + 1))
              (transcriptPrefix (t.val * D + (r + 1)) (by nlinarith [t.isLt]) ω) =
            applyEmission v η (levelOfSubstep D hD ((t.val * D + r) % D))
              (ω ⟨t.val * D + r, by nlinarith [t.isLt]⟩)
              (stateBeforeStep hD z v η (t.val * D + r)
                (transcriptPrefix (t.val * D + r) (by nlinarith [t.isLt]) ω)) := by
          change replayStateAfter hD z v η ((t.val * D + r) + 1)
            (transcriptPrefix ((t.val * D + r) + 1) _ ω) = _
          rw [replayStateAfter_succ]
          rfl
        have hmod_r : (t.val * D + r) % D = r := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr']
        rwa [hmod_r] at h1
      rw [hprev_eq]
      constructor
      · intro idx hidx
        have hidx' : idx.val ≤ D - 1 - (r + 1) := hidx
        have hlt_sub : idx.val < (levelOfSubstep D hD r).val := by
          rw [levelOfSubstep_val hD hr']; omega
        have hnotle : ¬ (levelOfSubstep D hD r).val ≤ idx.val := by omega
        have hsame : (applyEmission v η (levelOfSubstep D hD r)
            (ω ⟨t.val * D + r, by nlinarith [t.isLt]⟩)
            (stateBeforeStep hD z v η (t.val * D + r)
              (transcriptPrefix (t.val * D + r) (by nlinarith [t.isLt]) ω))).pred idx =
            (stateBeforeStep hD z v η (t.val * D + r)
              (transcriptPrefix (t.val * D + r) (by nlinarith [t.isLt]) ω)).pred idx := by
          cases ω ⟨t.val * D + r, by nlinarith [t.isLt]⟩ with
          | none => rfl
          | some y => ext i; simp only [applyEmission, hnotle, ↓reduceIte]
        rw [hsame]
        exact ih_p idx (by show idx.val ≤ D - 1 - r; omega)
      · have hsame_c : (applyEmission v η (levelOfSubstep D hD r)
            (ω ⟨t.val * D + r, by nlinarith [t.isLt]⟩)
            (stateBeforeStep hD z v η (t.val * D + r)
              (transcriptPrefix (t.val * D + r) (by nlinarith [t.isLt]) ω))).counts =
            (stateBeforeStep hD z v η (t.val * D + r)
              (transcriptPrefix (t.val * D + r) (by nlinarith [t.isLt]) ω)).counts := by
          cases ω ⟨t.val * D + r, by nlinarith [t.isLt]⟩ <;> rfl
        rw [hsame_c, ih_c]
  let R : ℕ → ℝ := fun j =>
    if h0 : j = 0 then ∑ i : Fin n, ip H v (embedVec H (st0.counts i))
    else if hj : j ≤ D then ∑ i : Fin n, ip H v (st0.pred ⟨j - 1, by omega⟩ i)
    else 0
  have hdisc_eq : ∀ r : Fin D,
      levelDiscrepancy v
        (stateBeforeStep hD z v η (t.val * D + r.val)
          (transcriptPrefix (t.val * D + r.val) (by nlinarith [t.isLt, r.isLt]) ω))
        (levelOfSubstep D hD ((t.val * D + r.val) % D)) =
      R (D - 1 - r.val) - R (D - r.val) := by
    intro r
    have hmod_r : (t.val * D + r.val) % D = r.val := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r.isLt]
    rw [hmod_r]
    rcases hpre_eq r with ⟨hp_eq, hc_eq⟩
    set idx := levelOfSubstep D hD r.val
    have hidx_val : idx.val = D - 1 - r.val := levelOfSubstep_val hD r.isLt
    unfold levelDiscrepancy
    simp_rw [ip_sub_right, Finset.sum_sub_distrib]
    congr 1
    · by_cases h0 : D - 1 - r.val = 0
      · have hnotpos : ¬ 0 < idx.val := by omega
        dsimp only [R]
        simp only [h0, ↓reduceDIte]
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold parentVec
        simp only [hnotpos, ↓reduceDIte, hc_eq]
      · have hpos : 0 < idx.val := by omega
        have hleD : D - 1 - r.val ≤ D := by omega
        dsimp only [R]
        simp only [h0, ↓reduceDIte, hleD]
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold parentVec
        simp only [hpos, ↓reduceDIte]
        have hp' := congrFun (hp_eq ⟨idx.val - 1, by omega⟩ (by show idx.val - 1 ≤ D - 1 - r.val; omega)) i
        rw [hp']
        congr 2
        exact Fin.ext (by show idx.val - 1 = D - 1 - r.val - 1; omega)
    · have hne0 : D - r.val ≠ 0 := by omega
      have hleD : D - r.val ≤ D := by omega
      dsimp only [R]
      simp only [hne0, ↓reduceDIte, hleD]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hp' := congrFun (hp_eq idx (by omega)) i
      rw [hp']
      congr 2
      exact Fin.ext (by show idx.val = D - r.val - 1; omega)
  have htelesc : (∑ r : Fin D, (R (D - 1 - r.val) - R (D - r.val))) = R 0 - R D := by
    have hreidx :
        (∑ r : Fin D, (R (D - 1 - r.val) - R (D - r.val))) =
          ∑ j : Fin D, (R j.val - R (j.val + 1)) := by
      let rev : Fin D ≃ Fin D :=
        { toFun := fun r => ⟨D - 1 - r.val, by omega⟩
          invFun := fun j => ⟨D - 1 - j.val, by omega⟩
          left_inv := fun r => Fin.ext (by dsimp only; omega)
          right_inv := fun j => Fin.ext (by dsimp only; omega) }
      refine Fintype.sum_equiv rev _ _ fun r => ?_
      have h1 : D - r.val = D - 1 - r.val + 1 := by omega
      simp [rev, h1]
    rw [hreidx]
    have hsum : ∀ m : ℕ, (∑ j : Fin m, (R j.val - R (j.val + 1))) = R 0 - R m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih]; ring
    exact hsum D
  have hRD : R D = 0 := by
    have hDne : D ≠ 0 := by omega
    dsimp only [R]
    simp only [hDne, ↓reduceDIte, le_refl]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h0 : st0.pred ⟨D - 1, by omega⟩ i = 0 := by
      dsimp only [st0]; unfold stateBeforeStep
      have hmod0 : (t.val * D) % D = 0 := Nat.mul_mod_left t.val D
      have hdiv0 : (t.val * D) / D = t.val := Nat.mul_div_cancel t.val (by omega)
      have hdivlt : (t.val * D) / D < T := by rw [hdiv0]; exact t.isLt
      simp only [hmod0, hdivlt, and_self, ↓reduceDIte, advanceTimeState, blockLen_last D hD,
        Nat.mod_one, ↓reduceIte, shiftOp_zero_vec]
    rw [h0, ip_zero_right]
  have hR0 : R 0 = fixedDistinctCount mode z (t.val + 1) := by
    dsimp only [R]
    simp only [↓reduceDIte]
    unfold fixedDistinctCount
    refine Finset.sum_congr rfl fun i _ => ?_
    have hcnt : st0.counts i = fixedPrefixCount z (t.val + 1) i := by
      dsimp only [st0]
      rw [stateBeforeStep_counts hD z v η htD_lt _ i, Nat.mul_div_cancel t.val (by omega)]
    rw [hcnt]
    exact ip_readoutVec_embedVec hH hN mode (hz (t.val + 1) (by omega) i)
  have hstep_err : ∀ r : Fin D,
      |emissionVal (ω ⟨t.val * D + r.val, by nlinarith [t.isLt, r.isLt]⟩) -
        (R (D - 1 - r.val) - R (D - r.val))| ≤ A + 2 * (h + 1) := by
    intro r
    let k : Fin (T * D) := ⟨t.val * D + r.val, by nlinarith [t.isLt, r.isLt]⟩
    have huncap :
        (stateBeforeStep hD z v η k.val (transcriptPrefix k.val k.isLt.le ω)).counter
          (levelOfSubstep D hD (k.val % D)) < M := by
      have hprev_inv := hinv k.val k.isLt.le (levelOfSubstep D hD (k.val % D))
      have hcnt_le :
          ((stateBeforeStep hD z v η k.val (transcriptPrefix k.val k.isLt.le ω)).counter
            (levelOfSubstep D hD (k.val % D)) : ℝ) / ε ≤ (n : ℝ) := by
        unfold stateBeforeStep
        split_ifs with h
        · simp only [advanceTimeState]
          split_ifs
          · simp
          · linarith [levelPotential_nonneg (replayStateAfter hD z v η k.val (transcriptPrefix k.val k.isLt.le ω))
              (levelOfSubstep D hD (k.val % D))]
        · linarith [levelPotential_nonneg (replayStateAfter hD z v η k.val (transcriptPrefix k.val k.isLt.le ω))
            (levelOfSubstep D hD (k.val % D))]
      have hmul :
          ((stateBeforeStep hD z v η k.val (transcriptPrefix k.val k.isLt.le ω)).counter
            (levelOfSubstep D hD (k.val % D)) : ℝ) ≤ (n : ℝ) * ε := (div_le_iff₀ hε).mp hcnt_le
      exact_mod_cast (hmul.trans_lt hM)
    have hgood_r := hgood k huncap
    rw [hdisc_eq r] at hgood_r
    exact abs_emissionVal_sub_le_of_good hA_nn hh hgood_r
  -- Combine by triangle inequality!
  have hsum_disc : (∑ r : Fin D, (R (D - 1 - r.val) - R (D - r.val))) =
      fixedDistinctCount mode z (t.val + 1) := by
    rw [htelesc, hR0, hRD, sub_zero]
  rw [← hsum_disc, ← Finset.sum_sub_distrib]
  calc
    |∑ r : Fin D,
        (emissionVal (ω ⟨t.val * D + r.val, by nlinarith [t.isLt, r.isLt]⟩) -
          (R (D - 1 - r.val) - R (D - r.val)))|
      ≤ ∑ r : Fin D,
          |emissionVal (ω ⟨t.val * D + r.val, by nlinarith [t.isLt, r.isLt]⟩) -
            (R (D - 1 - r.val) - R (D - r.val))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r : Fin D, (A + 2 * (h + 1)) := Finset.sum_le_sum fun r _ => hstep_err r
    _ = (D : ℝ) * (A + 2 * (h + 1)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! #### Learner Step Kernel, Transcript Mechanism, Charge Cap, Online Causality & Privacy -/

/-- Single step distribution of the fixed-universe nested learner at step `k`. -/
noncomputable def learnerStepPMF {T H n D : ℕ} (hD : 1 ≤ D)
    (v : HilbVec H) (η : ℝ) (M : ℕ) (α : ℝ) (hα : 0 < α) (τ : ℝ)
    (z : FixedStream n T) (k : ℕ) (hist : Fin k → Option ℤ) : PMF (Option ℤ) :=
  let st := stateBeforeStep hD z v η k hist
  let idx := levelOfSubstep D hD (k % D)
  if st.counter idx < M then
    censoredDiscLapPMF α hα τ ⌊levelDiscrepancy v st idx⌋
  else
    PMF.pure none

/-- Full transcript `PMF` of the fixed-universe learner (`T * D` steps). -/
noncomputable def fixedLearnerTranscriptPMF {T H n D : ℕ} (hD : 1 ≤ D)
    (v : HilbVec H) (η : ℝ) (M : ℕ) (α : ℝ) (hα : 0 < α) (τ : ℝ)
    (z : FixedStream n T) : PMF (Fin (T * D) → Option ℤ) :=
  adaptivePMF (learnerStepPMF hD v η M α hα τ z) (T * D)

/-- Clip a real number into `[lo, hi]`. -/
def clipReal (lo hi x : ℝ) : ℝ := max lo (min hi x)

lemma abs_clipReal_sub_le {lo hi x y : ℝ} (hlo : lo ≤ y) (hhi : y ≤ hi) :
    |clipReal lo hi x - y| ≤ |x - y| := by
  unfold clipReal
  rw [abs_le]
  have h1 : -|x - y| ≤ x - y := neg_abs_le (x - y)
  have h2 : x - y ≤ |x - y| := le_abs_self (x - y)
  constructor
  · have : y - |x - y| ≤ max lo (min hi x) := by
      by_cases hx : x ≤ hi
      · rw [min_eq_right hx]
        exact le_trans (by linarith) (le_max_right lo x)
      · rw [min_eq_left (le_of_not_ge hx)]
        exact le_trans (by linarith [abs_nonneg (x - y)]) (le_max_right lo hi)
    linarith
  · have : max lo (min hi x) ≤ y + |x - y| := by
      refine max_le (by linarith [abs_nonneg (x - y)]) ?_
      exact (min_le_right hi x).trans (by linarith)
    linarith

/-- Post-processing map from fixed-universe transcript to clipped `Fin T → ℝ` estimates in `[0, n]`. -/
def fixedDecodeOutput (T n D : ℕ) (ω : Fin (T * D) → Option ℤ) : Fin T → ℝ :=
  fun t =>
    clipReal 0 (n : ℝ)
      (∑ r : Fin D, emissionVal (ω ⟨t.val * D + r.val, by nlinarith [t.isLt, r.isLt]⟩))

lemma measurable_fixedDecodeOutput (T n D : ℕ) :
    Measurable (fixedDecodeOutput T n D) :=
  Measurable.of_discrete

/-- Fixed-universe continual count-distinct mechanism (outputting `Measure (Fin T → ℝ)`). -/
noncomputable def fixedLearnerMech {T H n D : ℕ} (hD : 1 ≤ D)
    (v : HilbVec H) (η : ℝ) (M : ℕ) (α : ℝ) (hα : 0 < α) (τ : ℝ)
    (z : FixedStream n T) : Measure (Fin T → ℝ) :=
  (fixedLearnerTranscriptPMF hD v η M α hα τ z).toMeasure.map (fixedDecodeOutput T n D)

lemma fixedLearnerMech_isProbabilityMeasure {T H n D : ℕ} (hD : 1 ≤ D)
    (v : HilbVec H) (η : ℝ) (M : ℕ) (α : ℝ) (hα : 0 < α) (τ : ℝ)
    (z : FixedStream n T) :
    IsProbabilityMeasure (fixedLearnerMech hD v η M α hα τ z) :=
  ⟨by
    unfold fixedLearnerMech
    rw [Measure.map_apply (measurable_fixedDecodeOutput T n D) MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩

/-- **Online causality of `fixedLearnerMech`**: the first `k` outputs depend ONLY on `z 0, ..., z (k-1)`. -/
theorem fixedLearnerMech_isOnline {T H n D : ℕ} (hD : 1 ≤ D)
    (v : HilbVec H) (η : ℝ) (M : ℕ) (α : ℝ) (hα : 0 < α) (τ : ℝ) :
    IsOnline (fixedLearnerMech (T := T) (H := H) (n := n) (D := D) hD v η M α hα τ) := by
  intro k hk z₁ z₂ hpre
  unfold fixedLearnerMech
  rw [Measure.map_map (measurable_prefixProj k hk) (measurable_fixedDecodeOutput T n D),
      Measure.map_map (measurable_prefixProj k hk) (measurable_fixedDecodeOutput T n D)]
  have hkD : k * D ≤ T * D := Nat.mul_le_mul_right D hk
  let decodePre : (Fin (k * D) → Option ℤ) → (Fin k → ℝ) := fun ωp t =>
    clipReal 0 (n : ℝ)
      (∑ r : Fin D, emissionVal (ωp ⟨t.val * D + r.val, by nlinarith [t.isLt, r.isLt]⟩))
  have hfact : prefixProj k hk ∘ fixedDecodeOutput T n D =
      decodePre ∘ transcriptPrefix (k * D) hkD := by
    ext ω t
    rfl
  rw [hfact, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
      ← Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  congr 1
  rw [← DPTheory.pmf_map_toMeasure, ← DPTheory.pmf_map_toMeasure]
  congr 1
  refine adaptivePMF_prefix_eq hkD fun stepIdx hstep => ?_
  ext hist o
  unfold learnerStepPMF
  have hlt_T : stepIdx / D < k := (Nat.div_lt_iff_lt_mul (by omega : 0 < D)).mpr hstep
  have hstep_lt : stepIdx < T * D := lt_of_lt_of_le hstep hkD
  have hc_eq := stateBeforeStep_counter_indep hD z₁ z₂ v η stepIdx hist
  have hd_eq :
      levelDiscrepancy v (stateBeforeStep hD z₁ v η stepIdx hist) (levelOfSubstep D hD (stepIdx % D)) =
      levelDiscrepancy v (stateBeforeStep hD z₂ v η stepIdx hist) (levelOfSubstep D hD (stepIdx % D)) :=
    levelDiscrepancy_eq_of_parentBlock_eq hD z₁ z₂ (Equiv.refl _) v η hstep_lt hist _
      fun i s _ hs_hi => by
        have hs_lt : s.val < k := by omega
        exact congrFun (hpre s hs_lt) i
  dsimp only
  rw [hc_eq, hd_eq]

/-- **Deterministic Block-Counter Non-Null Cap**: on ANY transcript `ω` in the support of
`fixedLearnerTranscriptPMF`, for every level `idx : Fin D` and every child block index `b`,
at most `M` non-null emissions occur in block `b` at level `idx`. -/
lemma learner_block_nonnull_cap {T H n D : ℕ} (hD : 1 ≤ D)
    (v : HilbVec H) (η : ℝ) (M : ℕ) (α : ℝ) (hα : 0 < α) (τ : ℝ)
    (z : FixedStream n T)
    (ω : Fin (T * D) → Option ℤ)
    (hsupp : fixedLearnerTranscriptPMF hD v η M α hα τ z ω ≠ 0) :
    ∀ (idx : Fin D) (b : ℕ),
      (Finset.univ.filter fun k : Fin (T * D) =>
        levelOfSubstep D hD (k.val % D) = idx ∧
        (k.val / D) / blockLen D idx = b ∧
        (ω k).isSome = true).card ≤ M := by
  classical
  have hprefix_supp : ∀ (m : ℕ) (hm : m ≤ T * D),
      adaptivePMF (learnerStepPMF hD v η M α hα τ z) m (transcriptPrefix m hm ω) ≠ 0 := by
    intro m hm
    have hmap := adaptivePMF_map_prefix (learnerStepPMF hD v η M α hα τ z) hm
    intro hzero
    have h0 : ((adaptivePMF (learnerStepPMF hD v η M α hα τ z) (T * D)).map (transcriptPrefix m hm))
        (transcriptPrefix m hm ω) = 0 := by
      rwa [hmap]
    rw [PMF.map_apply] at h0
    have hle : fixedLearnerTranscriptPMF hD v η M α hα τ z ω ≤
        ∑' a : Fin (T * D) → Option ℤ,
          if transcriptPrefix m hm ω = transcriptPrefix m hm a then
            adaptivePMF (learnerStepPMF hD v η M α hα τ z) (T * D) a else 0 := by
      calc
        fixedLearnerTranscriptPMF hD v η M α hα τ z ω
          = (if transcriptPrefix m hm ω = transcriptPrefix m hm ω then
              adaptivePMF (learnerStepPMF hD v η M α hα τ z) (T * D) ω else 0) := by
                simp [fixedLearnerTranscriptPMF]
        _ ≤ _ := le_tsum (f := fun a =>
              if transcriptPrefix m hm ω = transcriptPrefix m hm a then
                adaptivePMF (learnerStepPMF hD v η M α hα τ z) (T * D) a else 0) ω
    have h0' :
        (∑' a : Fin (T * D) → Option ℤ,
          if transcriptPrefix m hm ω = transcriptPrefix m hm a then
            adaptivePMF (learnerStepPMF hD v η M α hα τ z) (T * D) a else 0) = 0 := by
      refine (tsum_congr fun a => ?_).trans h0
      by_cases h : transcriptPrefix m hm ω = transcriptPrefix m hm a <;> simp [h]
    have hle' : fixedLearnerTranscriptPMF hD v η M α hα τ z ω ≤ 0 := hle.trans_eq h0'
    exact hsupp (le_antisymm hle' zero_le)
  let countInBlock (m : ℕ) (idx : Fin D) (b : ℕ) : ℕ :=
    (Finset.univ.filter fun k : Fin (T * D) =>
      k.val < m ∧
      levelOfSubstep D hD (k.val % D) = idx ∧
      (k.val / D) / blockLen D idx = b ∧
      (ω k).isSome = true).card
  have hmain : ∀ (m : ℕ) (hm : m ≤ T * D) (idx : Fin D),
      (∀ b : ℕ, countInBlock m idx b ≤ M) ∧
      (∀ b : ℕ, (m > 0 → (m - 1) / D / blockLen D idx = b) →
        (m = 0 → countInBlock m idx b = 0) ∧
        (m > 0 → countInBlock m idx b =
          (replayStateAfter hD z v η m (transcriptPrefix m hm ω)).counter idx)) := by
    intro m
    induction m with
    | zero =>
      intro _ idx
      have h0 : ∀ b, countInBlock 0 idx b = 0 := by
        intro b; simp [countInBlock]
      exact ⟨fun b => by rw [h0 b]; exact Nat.zero_le M, fun b _ => ⟨fun _ => h0 b, fun h => by omega⟩⟩
    | succ m ih =>
      intro hm idx
      have hm_lt : m < T * D := by omega
      rcases ih hm_lt.le idx with ⟨ih_le, ih_eq⟩
      have hstep_supp :
          learnerStepPMF hD v η M α hα τ z m (transcriptPrefix m hm_lt.le ω) (ω ⟨m, hm_lt⟩) ≠ 0 := by
        have hs := hprefix_supp (m + 1) hm
        have hinit : Fin.init (transcriptPrefix (m + 1) hm ω) = transcriptPrefix m hm_lt.le ω := by
          ext i; rfl
        have hlast : transcriptPrefix (m + 1) hm ω (Fin.last m) = ω ⟨m, hm_lt⟩ := rfl
        rw [adaptivePMF_apply_succ, hinit, hlast] at hs
        exact right_ne_zero_of_mul hs
      set stPre := stateBeforeStep hD z v η m (transcriptPrefix m hm_lt.le ω)
      set idx₀ := levelOfSubstep D hD (m % D)
      have hinc : ∀ b : ℕ,
          countInBlock (m + 1) idx b =
            countInBlock m idx b +
              if idx₀ = idx ∧ (m / D) / blockLen D idx = b ∧ (ω ⟨m, hm_lt⟩).isSome = true
              then 1 else 0 := by
        intro b
        dsimp only [countInBlock]
        have hsplit :
            (Finset.univ.filter fun k : Fin (T * D) =>
              k.val < m + 1 ∧ levelOfSubstep D hD (k.val % D) = idx ∧
              (k.val / D) / blockLen D idx = b ∧ (ω k).isSome = true) =
            (Finset.univ.filter fun k : Fin (T * D) =>
              k.val < m ∧ levelOfSubstep D hD (k.val % D) = idx ∧
              (k.val / D) / blockLen D idx = b ∧ (ω k).isSome = true) ∪
            (if idx₀ = idx ∧ (m / D) / blockLen D idx = b ∧ (ω ⟨m, hm_lt⟩).isSome = true
             then {⟨m, hm_lt⟩} else ∅) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          by_cases hkm : k = ⟨m, hm_lt⟩
          · subst hkm
            by_cases hc : idx₀ = idx ∧ m / D / blockLen D idx = b ∧ (ω ⟨m, hm_lt⟩).isSome = true
            · simp [idx₀, hc]
            · simp only [hc, ↓reduceIte, Finset.notMem_empty, or_false]
              constructor
              · rintro ⟨_, h1, h2, h3⟩; exact absurd ⟨h1, h2, h3⟩ hc
              · rintro ⟨hlt, _⟩; omega
          · have hne : k.val ≠ m := fun h => hkm (Fin.ext h)
            split_ifs with hc
            · simp only [Finset.mem_singleton, hkm, or_false]
              constructor <;> rintro ⟨hlt, rest⟩ <;> exact ⟨by omega, rest⟩
            · simp only [Finset.notMem_empty, or_false]
              constructor <;> rintro ⟨hlt, rest⟩ <;> exact ⟨by omega, rest⟩
        rw [hsplit, Finset.card_union_of_disjoint]
        · split_ifs <;> simp
        · split_ifs
          · simp [Finset.disjoint_singleton_right]
          · exact Finset.disjoint_empty_right _
      have hpre_eq : countInBlock m idx ((m / D) / blockLen D idx) = stPre.counter idx := by
        dsimp only [stPre]; unfold stateBeforeStep
        by_cases hmod : m % D = 0
        · have hmT : m / D < T := (Nat.div_lt_iff_lt_mul (by omega : 0 < D)).mpr hm_lt
          simp only [hmod, hmT, and_self, ↓reduceDIte, advanceTimeState]
          by_cases hreset : (m / D) % blockLen D idx = 0
          · simp only [hreset, ↓reduceIte]
            refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun k _ hc => ?_)
            have hk_div_lt : k.val / D < m / D := by
              have hdm := Nat.div_add_mod m D
              rw [hmod, add_zero] at hdm
              have h1 : k.val < (m / D) * D := by linarith [hc.1]
              exact (Nat.div_lt_iff_lt_mul (by omega : 0 < D)).mpr h1
            have hstart : (m / D) / blockLen D idx * blockLen D idx = m / D :=
              (blockStart_eq_self_iff D idx (m / D)).mpr hreset
            have hk_le : k.val / D / blockLen D idx * blockLen D idx ≤ k.val / D :=
              Nat.div_mul_le_self _ _
            rw [hc.2.2.1, hstart] at hk_le
            omega
          · simp only [hreset, ↓reduceIte]
            have hm0 : 0 < m := by
              by_contra h0; have h0' : m = 0 := by omega
              subst h0'; simp at hreset
            have hpred_t := div_pred_of_mod_eq_zero (by omega : 0 < D) hm0 hmod
            have hsame_b : (m - 1) / D / blockLen D idx = (m / D) / blockLen D idx := by
              rw [hpred_t]
              have hbs := blockStart_pred_eq_of_mod_ne_zero D idx hreset
              unfold blockStart at hbs
              exact Nat.eq_of_mul_eq_mul_right (blockLen_pos D idx) hbs
            exact (ih_eq _ (fun _ => hsame_b)).2 hm0
        · simp only [hmod, false_and, ↓reduceDIte]
          have hm0 : 0 < m := by
            by_contra h0; have h0' : m = 0 := by omega
            subst h0'; simp at hmod
          have hdiv := div_pred_of_mod_ne_zero (by omega : 0 < D) hmod
          exact (ih_eq _ (fun _ => by rw [hdiv])).2 hm0
      have hif_nonnull :
          idx₀ = idx → (ω ⟨m, hm_lt⟩).isSome = true → stPre.counter idx < M := by
        intro hidx_eq hnn
        unfold learnerStepPMF at hstep_supp
        change (if stPre.counter idx₀ < M then _ else PMF.pure none) (ω ⟨m, hm_lt⟩) ≠ 0 at hstep_supp
        rw [hidx_eq] at hstep_supp
        by_contra hge
        simp only [hge, ↓reduceIte, PMF.pure_apply] at hstep_supp
        cases ho : ω ⟨m, hm_lt⟩ with
        | none => simp [ho] at hnn
        | some y => simp [ho] at hstep_supp
      constructor
      · intro b
        rw [hinc b]
        split_ifs with hc
        · rcases hc with ⟨h1, h2, h3⟩
          have hltM := hif_nonnull h1 h3
          rw [← h2, hpre_eq]
          omega
        · rw [add_zero]; exact ih_le b
      · intro b hb
        refine ⟨fun h0 => by omega, fun _ => ?_⟩
        have hb_eq : (m / D) / blockLen D idx = b := by simpa using hb (Nat.succ_pos m)
        rw [hinc b, ← hb_eq, hpre_eq]
        have hinit : Fin.init (transcriptPrefix (m + 1) hm ω) = transcriptPrefix m hm_lt.le ω := by
          ext i; rfl
        have hlast : transcriptPrefix (m + 1) hm ω (Fin.last m) = ω ⟨m, hm_lt⟩ := rfl
        rw [replayStateAfter_succ, hinit, hlast]
        cases ho : ω ⟨m, hm_lt⟩ with
        | none => simp [applyEmission, stPre]
        | some y =>
          simp only [applyEmission, Option.isSome_some, and_true, stPre, idx₀]
          by_cases hidx_eq : idx = levelOfSubstep D hD (m % D)
          · simp [hidx_eq]
          · have hne' : levelOfSubstep D hD (m % D) ≠ idx := Ne.symm hidx_eq
            simp [hidx_eq, hne']
  intro idx b
  have h1 := (hmain (T * D) le_rfl idx).1 b
  dsimp only [countInBlock] at h1
  have heq :
      (Finset.univ.filter fun k : Fin (T * D) =>
        k.val < T * D ∧ levelOfSubstep D hD (k.val % D) = idx ∧
        (k.val / D) / blockLen D idx = b ∧ (ω k).isSome = true) =
      (Finset.univ.filter fun k : Fin (T * D) =>
        levelOfSubstep D hD (k.val % D) = idx ∧
        (k.val / D) / blockLen D idx = b ∧ (ω k).isSome = true) := by
    ext k; simp
  rwa [heq] at h1

/-- **Total Marked Learner Charge Cap (`≤ 2 * |changedTimes| * M * D`)**:
Given a set `changedTimes : Finset (Fin T)`, marking step `k` iff its parent block
`[parentBlockStart D idx (k / D), k / D]` contains some `s ∈ changedTimes`, every transcript
in the support of `fixedLearnerTranscriptPMF` incurs total charge at most
`2 * changedTimes.card * M * D`. -/
lemma learner_marked_charge_le {T H n D : ℕ} (hD : 1 ≤ D) (hTD : T ≤ 2 ^ (D - 1))
    (v : HilbVec H) (η : ℝ) (M : ℕ) (α : ℝ) (hα : 0 < α) (τ : ℝ)
    (z : FixedStream n T) (changedTimes : Finset (Fin T))
    (ω : Fin (T * D) → Option ℤ)
    (hsupp : fixedLearnerTranscriptPMF hD v η M α hα τ z ω ≠ 0) :
    let mark : (k : ℕ) → (Fin k → Option ℤ) → Bool := fun k _ =>
      decide (∃ s ∈ changedTimes,
        parentBlockStart D (levelOfSubstep D hD (k % D)) (k / D) ≤ s.val ∧ s.val ≤ k / D)
    totalCharge mark (T * D) ω ≤ 2 * changedTimes.card * M * D := by
  intro mark
  have hcap := learner_block_nonnull_cap hD v η M α hα τ z ω hsupp
  unfold totalCharge
  rw [Finset.sum_boole, Nat.cast_id]
  let S : Finset (Fin (T * D)) := Finset.univ.filter fun k : Fin (T * D) =>
    (mark k.val (transcriptPrefix k.val k.isLt.le ω) && !(ω k).isNone) = true
  let bucket (idx : Fin D) (b : ℕ) : Finset (Fin (T * D)) :=
    Finset.univ.filter fun k : Fin (T * D) =>
      levelOfSubstep D hD (k.val % D) = idx ∧
      (k.val / D) / blockLen D idx = b ∧
      (ω k).isSome = true
  have hcover : S ⊆
      Finset.univ.biUnion fun idx : Fin D =>
        changedTimes.biUnion fun s : Fin T =>
          bucket idx (s.val / blockLen D idx) ∪ bucket idx (s.val / blockLen D idx + 1) := by
    intro k hk
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, mark,
      decide_eq_true_eq] at hk
    rcases hk with ⟨⟨s, hs, hs_lo, hs_hi⟩, hnn⟩
    have hsome : (ω k).isSome = true := by cases ho : ω k <;> simp [ho] at hnn ⊢
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
    refine ⟨levelOfSubstep D hD (k.val % D), s, hs, ?_⟩
    have ht_lt : k.val / D < T := (Nat.div_lt_iff_lt_mul (by omega : 0 < D)).mpr k.isLt
    have hor := child_block_index_mem_of_parentBlock_contains hTD
      (levelOfSubstep D hD (k.val % D)) ht_lt hs_lo hs_hi
    rcases hor with hb | hb
    · left; simp [bucket, hb, hsome]
    · right; simp [bucket, hb, hsome]
  calc
    S.card
      ≤ (Finset.univ.biUnion fun idx : Fin D =>
          changedTimes.biUnion fun s : Fin T =>
            bucket idx (s.val / blockLen D idx) ∪ bucket idx (s.val / blockLen D idx + 1)).card :=
        Finset.card_le_card hcover
    _ ≤ ∑ idx : Fin D,
          (changedTimes.biUnion fun s : Fin T =>
            bucket idx (s.val / blockLen D idx) ∪ bucket idx (s.val / blockLen D idx + 1)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ idx : Fin D, ∑ s ∈ changedTimes,
          (bucket idx (s.val / blockLen D idx) ∪ bucket idx (s.val / blockLen D idx + 1)).card :=
        Finset.sum_le_sum fun idx _ => Finset.card_biUnion_le
    _ ≤ ∑ _idx : Fin D, ∑ _s ∈ changedTimes, (M + M) := by
        refine Finset.sum_le_sum fun idx _ => Finset.sum_le_sum fun s _ => ?_
        exact (Finset.card_union_le _ _).trans (Nat.add_le_add (hcap idx _) (hcap idx _))
    _ = 2 * changedTimes.card * M * D := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        ring

/-- **Full-Transcript `(ε, δ)`-ProbApproxDP of the Fixed-Universe Nested Learner** under
`FixedSlotReplaceAdj` (one changed timestamp, at most 2 changed slots). -/
theorem fixedLearnerTranscript_probApproxDP {T H n D M : ℕ} (hD : 1 ≤ D) (hH : 1 ≤ H)
    (hTD : T ≤ 2 ^ (D - 1)) (v : HilbVec H) {B : ℕ} (hB : 1 ≤ B)
    (hv : hNorm H v ≤ (B : ℝ)) (η τ : ℝ)
    {a lam ε δ : ℝ}
    (ha : 1 ≤ a) (hlam : 0 < lam) (hal : a * lam ≤ 1 / 16)
    (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hcal : 64 * a ^ 2 * lam ^ 2 * ((2 * M * D : ℕ) : ℝ) - a * ε ≤ Real.log δ) :
    let α := lam / ((8 * B : ℕ) : ℝ)
    let hα : 0 < α := div_pos hlam (by exact_mod_cast (show 0 < 8 * B by omega))
    DPTheory.ProbApproxDP
      (fun z : FixedStream n T => (fixedLearnerTranscriptPMF hD v η M α hα τ z).toMeasure)
      FixedSlotReplaceAdj ε δ := by
  intro α hα
  refine ⟨fun _ => inferInstance, hε, hδ.le, ?_⟩
  intro z₁ z₂ hadj
  rcases hadj with rfl | ⟨tStar, htStar, hbad_card⟩
  · exact DPTheory.EpsDeltaClose.refl _ hε
  let changedTimes : Finset (Fin T) := {tStar}
  let badSlots : Finset (Fin n) := Finset.univ.filter fun i : Fin n => z₁ tStar i ≠ z₂ tStar i
  let mark : (k : ℕ) → (Fin k → Option ℤ) → Bool := fun k _ =>
    decide (∃ s ∈ changedTimes,
      parentBlockStart D (levelOfSubstep D hD (k % D)) (k / D) ≤ s.val ∧ s.val ≤ k / D)
  refine adaptivePMF_epsDeltaClose mark ha hlam.le hal hδ hcal ?_ ?_
  · intro k hk hist
    dsimp only [learnerStepPMF]
    have hc_eq := stateBeforeStep_counter_indep hD z₁ z₂ v η k hist
    rw [hc_eq]
    by_cases hmk : mark k hist = true
    · simp only [hmk, ↓reduceIte]
      split_ifs
      · refine censoredDiscLapPMF_ratioBounded hα τ (Δ := ((8 * B : ℕ) : ℝ)) ?_ ?_
        · have hdiff :
              |levelDiscrepancy v (stateBeforeStep hD z₁ v η k hist) (levelOfSubstep D hD (k % D)) -
                levelDiscrepancy v (stateBeforeStep hD z₂ v η k hist) (levelOfSubstep D hD (k % D))| ≤
                ((8 * B : ℕ) : ℝ) := by
            have h1 := abs_levelDiscrepancy_sub_le hD hH z₁ z₂ (Equiv.refl _) v hv η hk hist
              (levelOfSubstep D hD (k % D)) (badSlots := badSlots) hbad_card (fun i hi s _ => by
                by_cases hst : s = tStar
                · subst hst
                  simp only [badSlots, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
                  exact hi
                · exact congrFun (htStar s hst) i)
            push_cast; linarith
          exact_mod_cast abs_floor_sub_floor_le hdiff
        · dsimp only [α]
          have hpos : ((8 * B : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show 8 * B ≠ 0 by omega)
          rw [div_mul_cancel₀ _ hpos]
      · exact pmfRatioBounded_refl (PMF.pure none) hlam.le
    · simp only [hmk, Bool.false_eq_true, ↓reduceIte]
      have hnot_in : ¬ (parentBlockStart D (levelOfSubstep D hD (k % D)) (k / D) ≤ tStar.val ∧
          tStar.val ≤ k / D) := by
        intro hmem
        apply hmk
        simp [mark, changedTimes, hmem]
      have hd_eq :
          levelDiscrepancy v (stateBeforeStep hD z₁ v η k hist) (levelOfSubstep D hD (k % D)) =
          levelDiscrepancy v (stateBeforeStep hD z₂ v η k hist) (levelOfSubstep D hD (k % D)) :=
        levelDiscrepancy_eq_of_parentBlock_eq hD z₁ z₂ (Equiv.refl _) v η hk hist _
          fun i s hs_lo hs_hi => by
            have hne : s ≠ tStar := by
              intro h; subst h; exact hnot_in ⟨hs_lo, hs_hi⟩
            exact congrFun (htStar s hne) i
      rw [hd_eq]
  · intro ω hsupp
    have hle := learner_marked_charge_le hD hTD v η M α hα τ z₁ changedTimes ω hsupp
    have hcard1 : changedTimes.card = 1 := Finset.card_singleton tStar
    rw [hcard1, mul_one] at hle
    exact hle

/-- **Per-Step Good-Noise Failure Probability Bound** for a learner step using `discLapPMF`. -/
lemma censoredDiscLapPMF_bad_le {α : ℝ} (hα : 0 < α) {d A h : ℝ} (hh : 0 ≤ h) :
    (censoredDiscLapPMF α hα (A + h + 1) ⌊d⌋).toMeasure {o | ¬ isGoodEmission d A h o} ≤
      ENNReal.ofReal (Real.exp (-α * (Nat.floor h : ℝ))) := by
  unfold censoredDiscLapPMF
  rw [DPTheory.pmf_map_toMeasure, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
  have hsub :
      (fun z : ℤ => censorInt (A + h + 1) (⌊d⌋ + z)) ⁻¹' {o | ¬ isGoodEmission d A h o} ⊆
        {z : ℤ | (Nat.floor h : ℤ) < |z|} := by
    intro z hz
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hz ⊢
    by_contra hle
    push Not at hle
    apply hz
    have hzr : |(z : ℝ)| ≤ h := by
      have h1 : |(z : ℝ)| ≤ (Nat.floor h : ℝ) := by exact_mod_cast hle
      exact h1.trans (Nat.floor_le hh)
    exact isGoodEmission_of_noise_le hzr
  exact (measure_mono hsub).trans (DPTheory.discLapPMF_tail_le hα (Nat.floor h))

end NestedLearner

/-! ### Section 5: Arbitrary-Universe Deterministic Split, Light Binary Tree & Global Slot Matching -/

section ArbitraryUniverseSplit

/-- Integer light contribution `Q_t = ∑_u 1_{m_t(u) < w} f(c_t(u))`. -/
def lightCountInt {U : Type*} [DecidableEq U] {T : ℕ}
    (w : ℕ) (mode : PresenceMode) (x : TurnstileStream U T) (t : ℕ) : ℤ :=
  ∑ u ∈ activeUniverse x,
    if prefixActivity x t u < w then presenceInt mode (prefixCount x t u) else 0

@[simp]
lemma lightCountInt_zero {U : Type*} [DecidableEq U] {T : ℕ}
    (w : ℕ) (mode : PresenceMode) (x : TurnstileStream U T) :
    lightCountInt w mode x 0 = 0 := by
  simp [lightCountInt]

lemma lightCountInt_eq_sum_superset {U : Type*} [DecidableEq U] {T : ℕ}
    (w : ℕ) (mode : PresenceMode) (x : TurnstileStream U T) (t : ℕ) {S : Finset U}
    (hS : activeUniverse x ⊆ S) :
    lightCountInt w mode x t =
      ∑ u ∈ S, if prefixActivity x t u < w then presenceInt mode (prefixCount x t u) else 0 := by
  unfold lightCountInt
  refine Finset.sum_subset hS fun u _ hu => ?_
  rw [prefixCount_eq_zero_of_not_mem_activeUniverse x t hu, presenceInt_zero]
  split_ifs <;> rfl

/-- Whether timestamp `s` is the exact `w`-th occurrence (threshold crossing) of its item. -/
def isCrossingTime {U : Type*} [DecidableEq U] {T : ℕ}
    (w : ℕ) (x : TurnstileStream U T) (s : Fin T) : Bool :=
  match (x s).item? with
  | none => false
  | some u => decide (prefixActivity x (s.val + 1) u = w)

/-- Each item crosses threshold `w` at most once. -/
lemma crossingTime_unique_for_item {U : Type*} [DecidableEq U] {T : ℕ}
    {w : ℕ} {x : TurnstileStream U T} {u : U} {s₁ s₂ : Fin T}
    (h1 : (x s₁).item? = some u) (ha1 : prefixActivity x (s₁.val + 1) u = w)
    (h2 : (x s₂).item? = some u) (ha2 : prefixActivity x (s₂.val + 1) u = w) :
    s₁ = s₂ := by
  by_contra hne
  have hlt_or : s₁.val < s₂.val ∨ s₂.val < s₁.val := by
    have hval : s₁.val ≠ s₂.val := fun h => hne (Fin.ext h)
    omega
  rcases hlt_or with hlt | hlt
  · have hmono : prefixActivity x (s₁.val + 1) u ≤ prefixActivity x s₂.val u :=
      prefixActivity_mono x (by omega) u
    have hsucc := prefixActivity_succ x s₂ u
    simp only [h2, ↓reduceIte] at hsucc
    omega
  · have hmono : prefixActivity x (s₂.val + 1) u ≤ prefixActivity x s₁.val u :=
      prefixActivity_mono x (by omega) u
    have hsucc := prefixActivity_succ x s₁ u
    simp only [h1, ↓reduceIte] at hsucc
    omega

/-- Any item with `w ≤ prefixActivity x t u` (for `w ≥ 1`) has a threshold crossing strictly before `t`. -/
lemma exists_crossingTime_of_le_activity {U : Type*} [DecidableEq U] {T : ℕ}
    {w : ℕ} (hw : 1 ≤ w) (x : TurnstileStream U T) {u : U} {t : ℕ} (ht : t ≤ T)
    (hle : w ≤ prefixActivity x t u) :
    ∃ s : Fin T, s.val < t ∧ (x s).item? = some u ∧ prefixActivity x (s.val + 1) u = w := by
  induction t with
  | zero =>
    simp at hle; omega
  | succ t ih =>
    by_cases hprev : w ≤ prefixActivity x t u
    · rcases ih (by omega) hprev with ⟨s, hs_lt, hs_item, hs_act⟩
      exact ⟨s, by omega, hs_item, hs_act⟩
    · have ht_lt : t < T := by omega
      have hsucc := prefixActivity_succ x ⟨t, ht_lt⟩ u
      by_cases hitem : (x ⟨t, ht_lt⟩).item? = some u
      · simp only [hitem, ↓reduceIte] at hsucc
        exact ⟨⟨t, ht_lt⟩, Nat.lt_succ_self t, hitem, by show prefixActivity x (t + 1) u = w; omega⟩
      · simp only [hitem, ↓reduceIte, add_zero] at hsucc
        omega

/-- Total number of threshold crossings in stream `x` is at most `T / w`. -/
lemma card_crossingTimes_le {U : Type*} [DecidableEq U] {T : ℕ}
    {w : ℕ} (hw : 1 ≤ w) (x : TurnstileStream U T) :
    (Finset.univ.filter fun s : Fin T => isCrossingTime w x s = true).card ≤ T / w := by
  let S := Finset.univ.filter fun s : Fin T => isCrossingTime w x s = true
  have hmul : S.card * w ≤ T := by
    have hitem_ex : ∀ s ∈ S, ∃ u : U, (x s).item? = some u ∧ prefixActivity x (s.val + 1) u = w := by
      intro s hs
      have hs' : isCrossingTime w x s = true := (Finset.mem_filter.mp hs).2
      unfold isCrossingTime at hs'
      cases h : (x s).item? with
      | none => rw [h] at hs'; cases hs'
      | some u =>
        rw [h] at hs'
        exact ⟨u, rfl, decide_eq_true_eq.mp hs'⟩
    let f : Fin T → Option U := fun s => (x s).item?
    have hinj : Set.InjOn f (S : Set (Fin T)) := by
      intro s₁ hs₁ s₂ hs₂ hfeq
      rcases hitem_ex s₁ hs₁ with ⟨u₁, hu₁, ha₁⟩
      rcases hitem_ex s₂ hs₂ with ⟨u₂, hu₂, ha₂⟩
      dsimp only [f] at hfeq
      rw [hu₁, hu₂, Option.some.injEq] at hfeq
      subst hfeq
      exact crossingTime_unique_for_item hu₁ ha₁ hu₂ ha₂
    have hcard_img : (S.image f).card = S.card := Finset.card_image_of_injOn hinj
    -- Every `some u ∈ S.image f` has `u ∈ activeUniverse x` and `w ≤ prefixActivity x T u`.
    have hsum_le : (S.image f).card * w ≤ ∑ u ∈ activeUniverse x, prefixActivity x T u := by
      have hact_ge : ∀ o ∈ S.image f, w ≤ match o with | none => 0 | some u => prefixActivity x T u := by
        intro o ho
        rcases Finset.mem_image.mp ho with ⟨s, hs, rfl⟩
        rcases hitem_ex s hs with ⟨u, hu, ha⟩
        dsimp only [f]
        rw [hu, ← ha]
        exact prefixActivity_mono x s.isLt u
      have hsub_img : S.image f ⊆ (activeUniverse x).image some := by
        intro o ho
        rcases Finset.mem_image.mp ho with ⟨s, hs, rfl⟩
        rcases hitem_ex s hs with ⟨u, hu, _⟩
        dsimp only [f]
        rw [hu]
        exact Finset.mem_image_of_mem some ((mem_activeUniverse_iff x u).mpr ⟨s, hu⟩)
      calc
        (S.image f).card * w = ∑ _o ∈ S.image f, w := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ o ∈ S.image f, match o with | none => 0 | some u => prefixActivity x T u :=
            Finset.sum_le_sum hact_ge
        _ ≤ ∑ o ∈ (activeUniverse x).image some,
              match o with | none => 0 | some u => prefixActivity x T u :=
            Finset.sum_le_sum_of_subset hsub_img
        _ = ∑ u ∈ activeUniverse x, prefixActivity x T u := by
            rw [Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
    rw [hcard_img] at hsum_le
    exact hsum_le.trans (sum_prefixActivity_le_T x T)
  exact (Nat.le_div_iff_mul_le hw).mpr hmul

/-- Online slot index assigned to a threshold-crossing timestamp `s`: the number of strictly
earlier threshold-crossing timestamps. -/
def slotIndexOfTime {U : Type*} [DecidableEq U] {T : ℕ}
    (w : ℕ) (x : TurnstileStream U T) (s : Fin T) : ℕ :=
  (Finset.univ.filter fun r : Fin T => r.val < s.val ∧ isCrossingTime w x r = true).card

lemma slotIndexOfTime_lt {U : Type*} [DecidableEq U] {T : ℕ}
    {w : ℕ} (hw : 1 ≤ w) (x : TurnstileStream U T) {s : Fin T}
    (hs : isCrossingTime w x s = true) :
    slotIndexOfTime w x s < T / w := by
  let A := Finset.univ.filter fun r : Fin T => r.val < s.val ∧ isCrossingTime w x r = true
  let B := Finset.univ.filter fun r : Fin T => isCrossingTime w x r = true
  have hssub : A ⊂ B := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun r hr => by simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; exact hr.2,
      fun heq => ?_⟩
    have hmemB : s ∈ B := by simp [B, hs]
    rw [← heq] at hmemB
    simp [A] at hmemB
  exact (Finset.card_lt_card hssub).trans_le (card_crossingTimes_le hw x)

lemma slotIndexOfTime_strictMono {U : Type*} [DecidableEq U] {T : ℕ}
    (w : ℕ) (x : TurnstileStream U T) {s₁ s₂ : Fin T}
    (h1 : isCrossingTime w x s₁ = true) (hlt : s₁.val < s₂.val) :
    slotIndexOfTime w x s₁ < slotIndexOfTime w x s₂ := by
  let A₁ := Finset.univ.filter fun r : Fin T => r.val < s₁.val ∧ isCrossingTime w x r = true
  let A₂ := Finset.univ.filter fun r : Fin T => r.val < s₂.val ∧ isCrossingTime w x r = true
  have hssub : A₁ ⊂ A₂ := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun r hr => by
        simp only [A₁, A₂, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        exact ⟨lt_trans hr.1 hlt, hr.2⟩,
      fun heq => ?_⟩
    have hmem2 : s₁ ∈ A₂ := by
      simp only [A₂, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hlt, h1⟩
    rw [← heq] at hmem2
    simp [A₁] at hmem2
  exact Finset.card_lt_card hssub

/-- Deterministic slot assigned to item `u` (if it crosses threshold `w` in `x`). -/
noncomputable def itemSlot? {U : Type*} [DecidableEq U] {T : ℕ}
    (w : ℕ) (hw : 1 ≤ w) (x : TurnstileStream U T) (u : U) : Option (Fin (T / w)) :=
  if h : ∃ s : Fin T, (x s).item? = some u ∧ prefixActivity x (s.val + 1) u = w then
    let s := Classical.choose h
    have hs : isCrossingTime w x s = true := by
      have hspec := Classical.choose_spec h
      dsimp only [s, isCrossingTime]
      rw [hspec.1]
      exact decide_eq_true hspec.2
    some ⟨slotIndexOfTime w x s, slotIndexOfTime_lt hw x hs⟩
  else none

lemma itemSlot?_eq_some_of_crossing {U : Type*} [DecidableEq U] {T : ℕ}
    {w : ℕ} (hw : 1 ≤ w) (x : TurnstileStream U T) {u : U} {s : Fin T}
    (hu : (x s).item? = some u) (ha : prefixActivity x (s.val + 1) u = w) :
    itemSlot? w hw x u =
      some ⟨slotIndexOfTime w x s, slotIndexOfTime_lt hw x (by simp [isCrossingTime, hu, ha])⟩ := by
  have hex : ∃ r : Fin T, (x r).item? = some u ∧ prefixActivity x (r.val + 1) u = w := ⟨s, hu, ha⟩
  unfold itemSlot?
  simp only [hex, ↓reduceDIte, Option.some.injEq]
  have hspec := Classical.choose_spec hex
  have heq : Classical.choose hex = s := crossingTime_unique_for_item hspec.1 hspec.2 hu ha
  exact Fin.ext (show slotIndexOfTime w x (Classical.choose hex) = slotIndexOfTime w x s by rw [heq])

lemma itemSlot?_eq_none_iff {U : Type*} [DecidableEq U] {T : ℕ}
    {w : ℕ} (hw : 1 ≤ w) (x : TurnstileStream U T) (u : U) :
    itemSlot? w hw x u = none ↔ prefixActivity x T u < w := by
  constructor
  · intro hnone
    by_contra hge
    push Not at hge
    rcases exists_crossingTime_of_le_activity hw x le_rfl hge with ⟨s, _, hu, ha⟩
    rw [itemSlot?_eq_some_of_crossing hw x hu ha] at hnone
    cases hnone
  · intro hlt
    unfold itemSlot?
    split_ifs with hex
    · exfalso
      rcases hex with ⟨s, _, ha⟩
      have hmono := prefixActivity_mono x (show s.val + 1 ≤ T from s.isLt) u
      omega
    · rfl

lemma itemSlot?_isSome_iff {U : Type*} [DecidableEq U] {T : ℕ}
    {w : ℕ} (hw : 1 ≤ w) (x : TurnstileStream U T) (u : U) :
    (itemSlot? w hw x u).isSome = true ↔ w ≤ prefixActivity x T u := by
  cases h : itemSlot? w hw x u with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_le]
    exact (itemSlot?_eq_none_iff hw x u).mp h
  | some i =>
    simp only [Option.isSome_some, true_iff]
    by_contra hlt
    push Not at hlt
    rw [(itemSlot?_eq_none_iff hw x u).mpr hlt] at h
    cases h

/-- Slot assignment is injective: distinct heavy items receive distinct slots. -/
lemma itemSlot?_injective {U : Type*} [DecidableEq U] {T : ℕ}
    {w : ℕ} (hw : 1 ≤ w) (x : TurnstileStream U T) {u₁ u₂ : U} {i : Fin (T / w)}
    (h1 : itemSlot? w hw x u₁ = some i) (h2 : itemSlot? w hw x u₂ = some i) :
    u₁ = u₂ := by
  have hex1 : ∃ s : Fin T, (x s).item? = some u₁ ∧ prefixActivity x (s.val + 1) u₁ = w := by
    by_contra h; unfold itemSlot? at h1; simp [h] at h1
  have hex2 : ∃ s : Fin T, (x s).item? = some u₂ ∧ prefixActivity x (s.val + 1) u₂ = w := by
    by_contra h; unfold itemSlot? at h2; simp [h] at h2
  rcases hex1 with ⟨s₁, hu₁, ha₁⟩
  rcases hex2 with ⟨s₂, hu₂, ha₂⟩
  rw [itemSlot?_eq_some_of_crossing hw x hu₁ ha₁, Option.some.injEq] at h1
  rw [itemSlot?_eq_some_of_crossing hw x hu₂ ha₂, Option.some.injEq] at h2
  have hidx_eq : slotIndexOfTime w x s₁ = slotIndexOfTime w x s₂ := by
    have hval := congrArg Fin.val (h1.trans h2.symm)
    simpa using hval
  have hs_eq : s₁ = s₂ := by
    by_contra hne
    have hlt_or : s₁.val < s₂.val ∨ s₂.val < s₁.val := by
      have : s₁.val ≠ s₂.val := fun h => hne (Fin.ext h)
      omega
    rcases hlt_or with hlt | hlt
    · have := slotIndexOfTime_strictMono w x (by simp [isCrossingTime, hu₁, ha₁]) hlt
      omega
    · have := slotIndexOfTime_strictMono w x (by simp [isCrossingTime, hu₂, ha₂]) hlt
      omega
  subst hs_eq
  rw [hu₁] at hu₂
  exact Option.some.inj hu₂

/-- Online causality of `itemSlot?`: if `u` has crossed threshold `w` by time `t`, its assigned
slot depends only on the stream prefix up to `t`. -/
lemma itemSlot?_causal {U : Type*} [DecidableEq U] {T : ℕ}
    {w : ℕ} (hw : 1 ≤ w) {x y : TurnstileStream U T} {t : Fin T}
    (hpre : ∀ r : Fin T, r.val ≤ t.val → x r = y r)
    {u : U} (hle : w ≤ prefixActivity x (t.val + 1) u) :
    itemSlot? w hw x u = itemSlot? w hw y u := by
  have hact_eq : ∀ (r : ℕ) (hr : r ≤ t.val + 1) (v : U), prefixActivity x r v = prefixActivity y r v := by
    intro r hr v
    unfold prefixActivity
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hlt : s.val < r
    · rw [hpre s (by omega)]
    · simp [hlt]
  have hcross_eq : ∀ s : Fin T, s.val ≤ t.val → isCrossingTime w x s = isCrossingTime w y s := by
    intro s hs
    unfold isCrossingTime
    rw [hpre s hs]
    cases h : (y s).item? with
    | none => rfl
    | some v => simp [hact_eq (s.val + 1) (by omega) v]
  rcases exists_crossingTime_of_le_activity hw x t.isLt hle with ⟨s, hs_lt, hs_item, hs_act⟩
  have hs_le : s.val ≤ t.val := by omega
  have hs_item_y : (y s).item? = some u := by rw [← hpre s hs_le]; exact hs_item
  have hs_act_y : prefixActivity y (s.val + 1) u = w := by
    rw [← hact_eq (s.val + 1) (by omega) u]; exact hs_act
  rw [itemSlot?_eq_some_of_crossing hw x hs_item hs_act,
      itemSlot?_eq_some_of_crossing hw y hs_item_y hs_act_y]
  congr 1
  apply Fin.ext
  show slotIndexOfTime w x s = slotIndexOfTime w y s
  unfold slotIndexOfTime
  congr 1
  ext r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hr : r.val < s.val
  · simp [hr, hcross_eq r (by omega)]
  · simp [hr]

/-- Named heavy jump sequence for item `u` at timestamp `s`:
`0` before crossing `w`, the full prefix count `c_{s+1}(u)` at the `w`-th occurrence, and
`deltaEvent u (x s)` thereafter. -/
def namedJump {U : Type*} [DecidableEq U] {T : ℕ}
    (w : ℕ) (x : TurnstileStream U T) (u : U) (s : Fin T) : ℤ :=
  if (x s).item? = some u then
    if prefixActivity x (s.val + 1) u < w then 0
    else if prefixActivity x (s.val + 1) u = w then prefixCount x (s.val + 1) u
    else deltaEvent u (x s)
  else 0

/-- Exact cumulative sum of `namedJump` up to time `t`: equals `c_t(u)` once `m_t(u) ≥ w`, else `0`. -/
lemma sum_namedJump_eq {U : Type*} [DecidableEq U] {T : ℕ}
    {w : ℕ} (_hw : 1 ≤ w) (x : TurnstileStream U T) (u : U) :
    ∀ t : ℕ, t ≤ T →
      (∑ s : Fin T, if s.val < t then namedJump w x u s else 0) =
        if w ≤ prefixActivity x t u then prefixCount x t u else 0 := by
  intro t
  induction t with
  | zero =>
    intro _
    simp only [Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero, prefixActivity_zero,
      prefixCount_zero]
    split_ifs <;> rfl
  | succ t ih =>
    intro ht
    have ht_lt : t < T := by omega
    have hsplit :
        (∑ s : Fin T, if s.val < t + 1 then namedJump w x u s else 0) =
          (∑ s : Fin T, if s.val < t then namedJump w x u s else 0) +
            namedJump w x u ⟨t, ht_lt⟩ := by
      have hterm : ∀ s : Fin T,
          (if s.val < t + 1 then namedJump w x u s else 0) =
            (if s.val < t then namedJump w x u s else 0) +
              (if s = ⟨t, ht_lt⟩ then namedJump w x u s else 0) := by
        intro s
        by_cases hlt : s.val < t
        · have hne : s ≠ ⟨t, ht_lt⟩ := fun h => by subst h; simp at hlt
          simp [hlt, hne, show s.val < t + 1 by omega]
        · by_cases heq : s = ⟨t, ht_lt⟩
          · subst heq; simp
          · have hne_val : s.val ≠ t := fun h => heq (Fin.ext h)
            have hnot1 : ¬ s.val < t + 1 := by omega
            simp [hlt, heq, hnot1]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
    rw [hsplit, ih (by omega)]
    have hact := prefixActivity_succ x ⟨t, ht_lt⟩ u
    have hcnt := prefixCount_succ x ⟨t, ht_lt⟩ u
    unfold namedJump
    by_cases hitem : (x ⟨t, ht_lt⟩).item? = some u
    · simp only [hitem, ↓reduceIte] at hact ⊢
      by_cases hlt : prefixActivity x (t + 1) u < w
      · have hnot1 : ¬ w ≤ prefixActivity x t u := by omega
        have hnot2 : ¬ w ≤ prefixActivity x (t + 1) u := by omega
        simp [hlt, hnot1, hnot2]
      · by_cases heq : prefixActivity x (t + 1) u = w
        · have hnot1 : ¬ w ≤ prefixActivity x t u := by omega
          simp [heq, hnot1]
        · have hge1 : w ≤ prefixActivity x t u := by omega
          have hge2 : w ≤ prefixActivity x (t + 1) u := by omega
          simp [hlt, heq, hge1, hge2, hcnt]
    · simp only [hitem, ↓reduceIte, add_zero] at hact ⊢
      rw [hact, hcnt, deltaEvent_eq_zero_of_item_ne hitem, add_zero]

/-- Fixed-universe heavy jump stream produced by the deterministic split (`n = T / w` slots). -/
noncomputable def heavyStream {U : Type*} [DecidableEq U] {T : ℕ}
    (w : ℕ) (hw : 1 ≤ w) (x : TurnstileStream U T) : FixedStream (T / w) T :=
  fun t i =>
    match (x t).item? with
    | none => 0
    | some u => if itemSlot? w hw x u = some i then namedJump w x u t else 0

/-- Online causality of `heavyStream`: `heavyStream w hw x t` depends ONLY on `x 0, ..., x t`. -/
lemma heavyStream_causal {U : Type*} [DecidableEq U] {T : ℕ}
    {w : ℕ} (hw : 1 ≤ w) {x y : TurnstileStream U T} {t : Fin T}
    (hpre : ∀ r : Fin T, r.val ≤ t.val → x r = y r) :
    heavyStream w hw x t = heavyStream w hw y t := by
  ext i
  unfold heavyStream
  rw [hpre t le_rfl]
  cases h : (y t).item? with
  | none => rfl
  | some u =>
    dsimp only
    have hact_eq : prefixActivity x (t.val + 1) u = prefixActivity y (t.val + 1) u := by
      unfold prefixActivity
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hlt : s.val < t.val + 1
      · rw [hpre s (by omega)]
      · simp [hlt]
    have hcnt_eq : prefixCount x (t.val + 1) u = prefixCount y (t.val + 1) u := by
      unfold prefixCount
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hlt : s.val < t.val + 1
      · rw [hpre s (by omega)]
      · simp [hlt]
    have hnj_eq : namedJump w x u t = namedJump w y u t := by
      unfold namedJump
      rw [hpre t le_rfl, hact_eq, hcnt_eq]
    by_cases hlt : prefixActivity y (t.val + 1) u < w
    · have h0y : namedJump w y u t = 0 := by simp [namedJump, h, hlt]
      rw [hnj_eq, h0y]
      split_ifs <;> rfl
    · have hge_x : w ≤ prefixActivity x (t.val + 1) u := by omega
      rw [itemSlot?_causal hw hpre hge_x, hnj_eq]

/-- Exact prefix counts in every slot of `heavyStream`. -/
lemma fixedPrefixCount_heavyStream_of_slot {U : Type*} [DecidableEq U] {T : ℕ}
    {w : ℕ} (hw : 1 ≤ w) (x : TurnstileStream U T) {u : U} {i : Fin (T / w)}
    (hslot : itemSlot? w hw x u = some i) {t : ℕ} (ht : t ≤ T) :
    fixedPrefixCount (heavyStream w hw x) t i =
      if w ≤ prefixActivity x t u then prefixCount x t u else 0 := by
  rw [← sum_namedJump_eq hw x u t ht]
  unfold fixedPrefixCount heavyStream
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hlt : s.val < t
  · simp only [hlt, ↓reduceIte]
    cases h : (x s).item? with
    | none => simp [namedJump, h]
    | some v =>
      by_cases huv : v = u
      · subst huv; simp [hslot]
      · have hne_slot : itemSlot? w hw x v ≠ some i := by
          intro hvs
          exact huv (itemSlot?_injective hw x hvs hslot)
        simp [hne_slot, namedJump, h, huv]
  · simp [hlt]

lemma fixedPrefixCount_heavyStream_unused {U : Type*} [DecidableEq U] {T : ℕ}
    {w : ℕ} (hw : 1 ≤ w) (x : TurnstileStream U T) {i : Fin (T / w)}
    (hunused : ∀ u : U, itemSlot? w hw x u ≠ some i) (t : ℕ) :
    fixedPrefixCount (heavyStream w hw x) t i = 0 := by
  unfold fixedPrefixCount heavyStream
  refine Finset.sum_eq_zero fun s _ => ?_
  split_ifs
  · cases h : (x s).item? with
    | none => rfl
    | some v => simp [hunused v]
  · rfl

/-- Every slot count of `heavyStream w hw x` stays in `[-T, T]`. -/
lemma heavyStream_bounded {U : Type*} [DecidableEq U] {T : ℕ}
    {w : ℕ} (hw : 1 ≤ w) (x : TurnstileStream U T) :
    FixedStreamBounded (heavyStream w hw x) := by
  intro t ht i
  by_cases hex : ∃ u : U, itemSlot? w hw x u = some i
  · rcases hex with ⟨u, hu⟩
    rw [fixedPrefixCount_heavyStream_of_slot hw x hu ht]
    split_ifs
    · exact abs_prefixCount_le_T x t u
    · simp
  · push Not at hex
    rw [fixedPrefixCount_heavyStream_unused hw x hex t]
    simp

/-- **Exact Light + Heavy Count-Distinct Decomposition**:
At every time `t ≤ T`, the light count plus the fixed-universe heavy distinct count equals
the exact true `distinctCount mode x t`. -/
theorem light_add_heavy_eq_distinctCount {U : Type*} [DecidableEq U] {T : ℕ}
    {w : ℕ} (hw : 1 ≤ w) (mode : PresenceMode) (x : TurnstileStream U T)
    {t : ℕ} (ht : t ≤ T) :
    (lightCountInt w mode x t : ℝ) + fixedDistinctCount mode (heavyStream w hw x) t =
      distinctCount mode x t := by
  unfold distinctCount distinctCountInt lightCountInt fixedDistinctCount
  push_cast
  -- Partition `activeUniverse x` into light (`< w`) and heavy (`≥ w`) at time `t`.
  -- Show `fixedDistinctCount` equals `∑ u ∈ activeUniverse x, if w ≤ prefixActivity x t u then presence mode (prefixCount x t u) else 0`.
  have hheavy_eq :
      (∑ i : Fin (T / w), presence mode (fixedPrefixCount (heavyStream w hw x) t i)) =
        ∑ u ∈ activeUniverse x,
          if w ≤ prefixActivity x t u then presence mode (prefixCount x t u) else 0 := by
    let Hset : Finset U := (activeUniverse x).filter fun u => w ≤ prefixActivity x T u
    by_cases hHne : Hset.Nonempty
    · have hslot_ex : ∀ u ∈ Hset, ∃ i : Fin (T / w), itemSlot? w hw x u = some i := by
        intro u hu
        simp only [Hset, Finset.mem_filter] at hu
        exact Option.isSome_iff_exists.mp ((itemSlot?_isSome_iff hw x u).mpr hu.2)
      -- Every assigned slot comes from a unique `u ∈ Hset`.
      have hsum_slots :
          (∑ i : Fin (T / w), presence mode (fixedPrefixCount (heavyStream w hw x) t i)) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin (T / w) => ∃ u ∈ Hset, itemSlot? w hw x u = some i),
              presence mode (fixedPrefixCount (heavyStream w hw x) t i) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and] at hi
        have hunused : ∀ u : U, itemSlot? w hw x u ≠ some i := by
          intro u hu
          have hge : w ≤ prefixActivity x T u := (itemSlot?_isSome_iff hw x u).mp (by simp [hu])
          have hmem : u ∈ activeUniverse x := by
            rcases exists_crossingTime_of_le_activity hw x le_rfl hge with ⟨s, _, hitem, _⟩
            exact (mem_activeUniverse_iff x u).mpr ⟨s, hitem⟩
          exact hi u (Finset.mem_filter.mpr ⟨hmem, hge⟩) hu
        rw [fixedPrefixCount_heavyStream_unused hw x hunused t, presence_zero]
      rw [hsum_slots]
      -- Bijection between `Hset` and `usedSlots` via `u ↦ i` with `itemSlot? w hw x u = some i`.
      have hbij :
          (∑ i ∈ Finset.univ.filter (fun i : Fin (T / w) => ∃ u ∈ Hset, itemSlot? w hw x u = some i),
              presence mode (fixedPrefixCount (heavyStream w hw x) t i)) =
          ∑ u ∈ Hset, if w ≤ prefixActivity x t u then presence mode (prefixCount x t u) else 0 := by
        symm
        refine Finset.sum_nbij'
          (fun u => if h : ∃ i, itemSlot? w hw x u = some i then Classical.choose h else
            Classical.choose (hslot_ex _ hHne.choose_spec))
          (fun i => if h : ∃ u ∈ Hset, itemSlot? w hw x u = some i then Classical.choose h else hHne.choose)
          ?_ ?_ ?_ ?_ ?_
        · intro u hu
          have hex := hslot_ex u hu
          simp only [hex, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨u, hu, Classical.choose_spec hex⟩
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          simp only [hi, ↓reduceDIte]
          exact (Classical.choose_spec hi).1
        · intro u hu
          have hex := hslot_ex u hu
          have hex_i : ∃ v ∈ Hset, itemSlot? w hw x v = some (Classical.choose hex) :=
            ⟨u, hu, Classical.choose_spec hex⟩
          simp only [hex, ↓reduceDIte, hex_i]
          exact itemSlot?_injective hw x (Classical.choose_spec hex_i).2 (Classical.choose_spec hex)
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have hu_spec := Classical.choose_spec hi
          have hex_u : ∃ j, itemSlot? w hw x (Classical.choose hi) = some j := ⟨i, hu_spec.2⟩
          simp only [hi, ↓reduceDIte, hex_u]
          have hEq := (Classical.choose_spec hex_u).symm.trans hu_spec.2
          exact Option.some.inj hEq
        · intro u hu
          have hex := hslot_ex u hu
          simp only [hex, ↓reduceDIte]
          rw [fixedPrefixCount_heavyStream_of_slot hw x (Classical.choose_spec hex) ht]
          split_ifs <;> simp
      rw [hbij]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun u hu hnot => ?_
      simp only [Hset, Finset.mem_filter, hu, true_and, not_le] at hnot
      have hlt_t : prefixActivity x t u < w :=
        lt_of_le_of_lt (prefixActivity_mono x ht u) hnot
      have hnot_t : ¬ w ≤ prefixActivity x t u := by omega
      simp [hnot_t]
    · -- `Hset` is empty: no item ever reaches activity `w`, so both sides are `0`!
      have hall_lt : ∀ u : U, prefixActivity x T u < w := by
        intro u
        by_cases hu : u ∈ activeUniverse x
        · by_contra hge; push Not at hge
          exact hHne ⟨u, Finset.mem_filter.mpr ⟨hu, hge⟩⟩
        · rw [prefixActivity_eq_zero_of_not_mem_activeUniverse x T hu]; omega
      have hunused : ∀ (i : Fin (T / w)) (u : U), itemSlot? w hw x u ≠ some i := by
        intro i u hu
        have hge := (itemSlot?_isSome_iff hw x u).mp (by simp [hu])
        have := hall_lt u; omega
      have hlhs : (∑ i : Fin (T / w), presence mode (fixedPrefixCount (heavyStream w hw x) t i)) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [fixedPrefixCount_heavyStream_unused hw x (hunused i) t, presence_zero]
      have hrhs :
          (∑ u ∈ activeUniverse x, if w ≤ prefixActivity x t u then presence mode (prefixCount x t u) else 0) = 0 := by
        refine Finset.sum_eq_zero fun u _ => ?_
        have hlt := lt_of_le_of_lt (prefixActivity_mono x ht u) (hall_lt u)
        simp [not_le.mpr hlt]
      rw [hlhs, hrhs]
  rw [hheavy_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  unfold presence
  by_cases hlt : prefixActivity x t u < w
  · have hnot : ¬ w ≤ prefixActivity x t u := by omega
    simp [hlt, hnot]
  · have hge : w ≤ prefixActivity x t u := by omega
    simp [hlt, hge]

/-! #### Light Binary Tree: Dyadic Nodes, Online Prefix Reconstruction & Single-Replacement Bounds -/

/-- Completed dyadic light-tree node value at time `t : Fin T` and scale `k : Fin D`:
emits `Q_{t+1} - Q_{t+1-2^k}` when `2^k ∣ (t + 1)`, else `0`. -/
def lightNodeVal {U : Type*} [DecidableEq U] {T D : ℕ}
    (w : ℕ) (mode : PresenceMode) (x : TurnstileStream U T) (t : Fin T) (k : Fin D) : ℤ :=
  if 2 ^ k.val ∣ (t.val + 1) then
    lightCountInt w mode x (t.val + 1) - lightCountInt w mode x (t.val + 1 - 2 ^ k.val)
  else 0

lemma lightNodeVal_causal {U : Type*} [DecidableEq U] {T D : ℕ}
    (w : ℕ) (mode : PresenceMode) {x y : TurnstileStream U T} {t : Fin T}
    (hpre : ∀ r : Fin T, r.val ≤ t.val → x r = y r) (k : Fin D) :
    lightNodeVal w mode x t k = lightNodeVal w mode y t k := by
  have hQ : ∀ r : ℕ, r ≤ t.val + 1 → lightCountInt w mode x r = lightCountInt w mode y r := by
    intro r hr
    let S := activeUniverse x ∪ activeUniverse y
    rw [lightCountInt_eq_sum_superset w mode x r Finset.subset_union_left,
        lightCountInt_eq_sum_superset w mode y r Finset.subset_union_right]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hact : prefixActivity x r u = prefixActivity y r u := by
      unfold prefixActivity; refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hlt : s.val < r
      · rw [hpre s (by omega)]
      · simp [hlt]
    have hcnt : prefixCount x r u = prefixCount y r u := by
      unfold prefixCount; refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hlt : s.val < r
      · rw [hpre s (by omega)]
      · simp [hlt]
    rw [hact, hcnt]
  unfold lightNodeVal
  split_ifs
  · rw [hQ (t.val + 1) le_rfl, hQ (t.val + 1 - 2 ^ k.val) (Nat.sub_le _ _)]
  · rfl

/-- Recursive top-down dyadic prefix decomposition of `(0, target]` using scales `< m`.
Returns `(finalPos, list of (endPos, scale))` with `endPos ≤ target` and `2^scale ∣ endPos`. -/
def dyadicDecompAux (target : ℕ) : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | m + 1, pos =>
    if pos + 2 ^ m ≤ target then
      (pos + 2 ^ m, m) :: dyadicDecompAux target m (pos + 2 ^ m)
    else
      dyadicDecompAux target m pos

lemma dyadicDecompAux_spec (target : ℕ) (m : ℕ) :
    ∀ (pos : ℕ), 2 ^ m ∣ pos → pos ≤ target → target < pos + 2 ^ m →
      (dyadicDecompAux target m pos).length ≤ m ∧
      (∀ p ∈ dyadicDecompAux target m pos,
        1 ≤ p.1 ∧ p.1 ≤ target ∧ p.2 < m ∧ 2 ^ p.2 ∣ p.1) ∧
      (∀ f : ℕ → ℤ,
        ((dyadicDecompAux target m pos).map fun p => f p.1 - f (p.1 - 2 ^ p.2)).sum =
          f target - f pos) := by
  induction m with
  | zero =>
    intro pos _ hle hlt
    have heq : pos = target := by simp at hlt; omega
    subst heq
    simp [dyadicDecompAux]
  | succ m ih =>
    intro pos hdvd hle hlt
    have hpow2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ]; omega
    unfold dyadicDecompAux
    split_ifs with htake
    · have hdvd' : 2 ^ m ∣ pos + 2 ^ m :=
        dvd_add (dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ m)) hdvd) (dvd_refl _)
      have hlt' : target < (pos + 2 ^ m) + 2 ^ m := by omega
      rcases ih (pos + 2 ^ m) hdvd' htake hlt' with ⟨hlen, hmem, hsum⟩
      refine ⟨by simp; omega, ?_, ?_⟩
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp'
        · have hpos : 0 < 2 ^ m := by positivity
          exact ⟨by dsimp only; omega, htake, Nat.lt_succ_self m, hdvd'⟩
        · rcases hmem p hp' with ⟨h1, h2, h3, h4⟩
          exact ⟨h1, h2, Nat.lt_succ_of_lt h3, h4⟩
      · intro f
        simp only [List.map_cons, List.sum_cons, Nat.add_sub_cancel, hsum f]
        ring
    · have hdvd' : 2 ^ m ∣ pos := dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ m)) hdvd
      have hlt' : target < pos + 2 ^ m := by omega
      rcases ih pos hdvd' hle hlt' with ⟨hlen, hmem, hsum⟩
      refine ⟨by omega, ?_, hsum⟩
      intro p hp
      rcases hmem p hp with ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, Nat.lt_succ_of_lt h3, h4⟩

/-- Online dyadic prefix decomposition for `t : Fin T` (given `T ≤ 2 ^ (D - 1)`):
produces a list of at most `D` completed dyadic nodes `(s, k)` with `s.val ≤ t.val`
and `2^k ∣ (s + 1)` whose light-node values telescope to `lightCountInt w mode x (t + 1)`. -/
def lightPrefixNodes {T D : ℕ} (hD : 1 ≤ D) (hTD : T ≤ 2 ^ (D - 1)) (t : Fin T) :
    List (Fin T × Fin D) :=
  (dyadicDecompAux (t.val + 1) D 0).pmap
    (P := fun p : ℕ × ℕ => 1 ≤ p.1 ∧ p.1 ≤ t.val + 1 ∧ p.2 < D)
    (fun p hp => (⟨p.1 - 1, by have := t.isLt; omega⟩, ⟨p.2, hp.2.2⟩))
    (fun p hp => by
      have hlt : t.val + 1 < 0 + 2 ^ D := by
        have h1 : 2 ^ (D - 1) < 2 ^ D := Nat.pow_lt_pow_right (by norm_num) (by omega)
        have := t.isLt; omega
      have hspec := (dyadicDecompAux_spec (t.val + 1) D 0 (dvd_zero _) (Nat.zero_le _) hlt).2.1 p hp
      exact ⟨hspec.1, hspec.2.1, hspec.2.2.1⟩)

lemma lightPrefixNodes_length_le {T D : ℕ} (hD : 1 ≤ D) (hTD : T ≤ 2 ^ (D - 1)) (t : Fin T) :
    (lightPrefixNodes hD hTD t).length ≤ D := by
  unfold lightPrefixNodes
  rw [List.length_pmap]
  have hlt : t.val + 1 < 0 + 2 ^ D := by
    have h1 : 2 ^ (D - 1) < 2 ^ D := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have := t.isLt; omega
  exact (dyadicDecompAux_spec (t.val + 1) D 0 (dvd_zero _) (Nat.zero_le _) hlt).1

lemma lightPrefixNodes_mem_spec {T D : ℕ} (hD : 1 ≤ D) (hTD : T ≤ 2 ^ (D - 1)) (t : Fin T)
    {p : Fin T × Fin D} (hp : p ∈ lightPrefixNodes hD hTD t) :
    p.1.val ≤ t.val ∧ 2 ^ p.2.val ∣ (p.1.val + 1) := by
  unfold lightPrefixNodes at hp
  rcases List.mem_pmap.mp hp with ⟨q, hq, rfl⟩
  have hlt : t.val + 1 < 0 + 2 ^ D := by
    have h1 : 2 ^ (D - 1) < 2 ^ D := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have := t.isLt; omega
  have hspec := (dyadicDecompAux_spec (t.val + 1) D 0 (dvd_zero _) (Nat.zero_le _) hlt).2.1 q hq
  refine ⟨by show q.1 - 1 ≤ t.val; omega, ?_⟩
  show 2 ^ q.2 ∣ (q.1 - 1 + 1)
  rw [Nat.sub_add_cancel hspec.1]
  exact hspec.2.2.2

lemma lightPrefixNodes_sum_eq {U : Type*} [DecidableEq U] {T D : ℕ}
    (hD : 1 ≤ D) (hTD : T ≤ 2 ^ (D - 1))
    (w : ℕ) (mode : PresenceMode) (x : TurnstileStream U T) (t : Fin T) :
    ((lightPrefixNodes hD hTD t).map fun p => lightNodeVal w mode x p.1 p.2).sum =
      lightCountInt w mode x (t.val + 1) := by
  have hlt : t.val + 1 < 0 + 2 ^ D := by
    have h1 : 2 ^ (D - 1) < 2 ^ D := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have := t.isLt; omega
  have hspec := dyadicDecompAux_spec (t.val + 1) D 0 (dvd_zero _) (Nat.zero_le _) hlt
  have hmap_eq :
      (lightPrefixNodes hD hTD t).map (fun p => lightNodeVal w mode x p.1 p.2) =
        (dyadicDecompAux (t.val + 1) D 0).map
          (fun q => lightCountInt w mode x q.1 - lightCountInt w mode x (q.1 - 2 ^ q.2)) := by
    unfold lightPrefixNodes
    refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    have hi : i < (dyadicDecompAux (t.val + 1) D 0).length := by simpa using hi2
    simp only [List.getElem_map, List.getElem_pmap]
    have hq_spec := hspec.2.1 ((dyadicDecompAux (t.val + 1) D 0)[i]'hi) (List.getElem_mem hi)
    unfold lightNodeVal
    have hsub1 : ((dyadicDecompAux (t.val + 1) D 0)[i]'hi).1 - 1 + 1 =
        ((dyadicDecompAux (t.val + 1) D 0)[i]'hi).1 := Nat.sub_add_cancel hq_spec.1
    simp only [hsub1, hq_spec.2.2.2, ↓reduceIte]
  rw [hmap_eq, hspec.2.2 (lightCountInt w mode x), lightCountInt_zero, sub_zero]

/-- **Light-node sensitivity `≤ 4`** under single-event replacement `EventReplaceAdj x y`. -/
lemma abs_lightNodeVal_sub_le_four {U : Type*} [DecidableEq U] {T D : ℕ}
    (w : ℕ) (mode : PresenceMode) {x y : TurnstileStream U T}
    {tStar : Fin T} (htStar : ∀ t ≠ tStar, x t = y t) (t : Fin T) (k : Fin D) :
    |lightNodeVal w mode x t k - lightNodeVal w mode y t k| ≤ 4 := by
  -- At any time `r`, `|lightCountInt x r - lightCountInt y r| ≤ 2` since at most 2 items differ!
  let S_chg : Finset U :=
    (match (x tStar).item? with | some u => {u} | none => ∅) ∪
    (match (y tStar).item? with | some u => {u} | none => ∅)
  have hS_card : S_chg.card ≤ 2 := by
    refine (Finset.card_union_le _ _).trans ?_
    have h1 : (match (x tStar).item? with | some u => ({u} : Finset U) | none => ∅).card ≤ 1 := by
      cases (x tStar).item? <;> simp
    have h2 : (match (y tStar).item? with | some u => ({u} : Finset U) | none => ∅).card ≤ 1 := by
      cases (y tStar).item? <;> simp
    omega
  have hQ_diff : ∀ r : ℕ, |lightCountInt w mode x r - lightCountInt w mode y r| ≤ 2 := by
    intro r
    let S := activeUniverse x ∪ activeUniverse y ∪ S_chg
    rw [lightCountInt_eq_sum_superset w mode x r (Finset.subset_union_left.trans Finset.subset_union_left),
        lightCountInt_eq_sum_superset w mode y r (Finset.subset_union_right.trans Finset.subset_union_left),
        ← Finset.sum_sub_distrib]
    have hzero : ∀ u ∈ S, u ∉ S_chg →
        (if prefixActivity x r u < w then presenceInt mode (prefixCount x r u) else 0) -
        (if prefixActivity y r u < w then presenceInt mode (prefixCount y r u) else 0) = 0 := by
      intro u _ hu
      have hne_x : (x tStar).item? ≠ some u := by
        intro h; apply hu; simp [S_chg, h]
      have hne_y : (y tStar).item? ≠ some u := by
        intro h; apply hu; simp [S_chg, h]
      have hact : prefixActivity x r u = prefixActivity y r u := by
        unfold prefixActivity; refine Finset.sum_congr rfl fun s _ => ?_
        by_cases hst : s = tStar
        · subst hst; simp [hne_x, hne_y]
        · rw [htStar s hst]
      have hcnt : prefixCount x r u = prefixCount y r u := by
        unfold prefixCount; refine Finset.sum_congr rfl fun s _ => ?_
        by_cases hst : s = tStar
        · subst hst
          simp [deltaEvent_eq_zero_of_item_ne hne_x, deltaEvent_eq_zero_of_item_ne hne_y]
        · rw [htStar s hst]
      rw [hact, hcnt, sub_self]
    calc
      |∑ u ∈ S,
          ((if prefixActivity x r u < w then presenceInt mode (prefixCount x r u) else 0) -
           (if prefixActivity y r u < w then presenceInt mode (prefixCount y r u) else 0))|
        ≤ ∑ u ∈ S,
            |(if prefixActivity x r u < w then presenceInt mode (prefixCount x r u) else 0) -
             (if prefixActivity y r u < w then presenceInt mode (prefixCount y r u) else 0)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ u ∈ S_chg,
            |(if prefixActivity x r u < w then presenceInt mode (prefixCount x r u) else 0) -
             (if prefixActivity y r u < w then presenceInt mode (prefixCount y r u) else 0)| := by
          symm
          refine Finset.sum_subset Finset.subset_union_right fun u hu hnot => ?_
          rw [hzero u hu hnot, abs_zero]
      _ ≤ ∑ _u ∈ S_chg, (1 : ℤ) := by
          refine Finset.sum_le_sum fun u _ => ?_
          have ha0 : 0 ≤ (if prefixActivity x r u < w then presenceInt mode (prefixCount x r u) else 0) := by
            split_ifs; exact presenceInt_nonneg _ _; rfl
          have ha1 : (if prefixActivity x r u < w then presenceInt mode (prefixCount x r u) else 0) ≤ 1 := by
            split_ifs; exact presenceInt_le_one _ _; norm_num
          have hb0 : 0 ≤ (if prefixActivity y r u < w then presenceInt mode (prefixCount y r u) else 0) := by
            split_ifs; exact presenceInt_nonneg _ _; rfl
          have hb1 : (if prefixActivity y r u < w then presenceInt mode (prefixCount y r u) else 0) ≤ 1 := by
            split_ifs; exact presenceInt_le_one _ _; norm_num
          rw [abs_le]; constructor <;> omega
      _ = (S_chg.card : ℤ) := by simp
      _ ≤ 2 := by exact_mod_cast hS_card
  unfold lightNodeVal
  split_ifs
  · have h1 := hQ_diff (t.val + 1)
    have h2 := hQ_diff (t.val + 1 - 2 ^ k.val)
    rw [abs_le] at h1 h2 ⊢
    constructor <;> omega
  · simp

/-- **Number of differing light dyadic nodes is at most `2 * (w + 1) * D`** under single-event
replacement `EventReplaceAdj x y`. -/
lemma card_diff_lightNodes_le {U : Type*} [DecidableEq U] {T D : ℕ}
    (w : ℕ) (mode : PresenceMode) {x y : TurnstileStream U T}
    {tStar : Fin T} (htStar : ∀ t ≠ tStar, x t = y t) :
    (Finset.univ.filter fun p : Fin T × Fin D =>
      lightNodeVal w mode x p.1 p.2 ≠ lightNodeVal w mode y p.1 p.2).card ≤
      2 * (w + 1) * D := by
  let S_chg : Finset U :=
    (match (x tStar).item? with | some u => {u} | none => ∅) ∪
    (match (y tStar).item? with | some u => {u} | none => ∅)
  have hS_card : S_chg.card ≤ 2 := by
    refine (Finset.card_union_le _ _).trans ?_
    have h1 : (match (x tStar).item? with | some u => ({u} : Finset U) | none => ∅).card ≤ 1 := by
      cases (x tStar).item? <;> simp
    have h2 : (match (y tStar).item? with | some u => ({u} : Finset U) | none => ∅).card ≤ 1 := by
      cases (y tStar).item? <;> simp
    omega
  -- Define the set of timestamps `s` where the difference path `Δ_{s+1} ≠ Δ_s`.
  let diffSteps : Finset (Fin T) := Finset.univ.filter fun s : Fin T =>
    (lightCountInt w mode x (s.val + 1) - lightCountInt w mode y (s.val + 1)) ≠
      (lightCountInt w mode x s.val - lightCountInt w mode y s.val)
  -- Step 1: `diffSteps.card ≤ 2 * (w + 1)`.
  have hdiffSteps_card : diffSteps.card ≤ 2 * (w + 1) := by
    -- For each `u ∈ S_chg`, define its first `w + 1` union occurrences:
    -- `occSet u := {s : Fin T | ((x s).item? = some u ∨ (y s).item? = some u) ∧ (prefixActivity x s.val u < w ∨ prefixActivity y s.val u < w)}`.
    let occSet (u : U) : Finset (Fin T) := Finset.univ.filter fun s : Fin T =>
      ((x s).item? = some u ∨ (y s).item? = some u) ∧
      (prefixActivity x s.val u < w ∨ prefixActivity y s.val u < w)
    have hcover_steps : diffSteps ⊆ S_chg.biUnion occSet := by
      intro s hs
      simp only [diffSteps, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      by_contra hnot
      simp only [Finset.mem_biUnion, not_exists, not_and] at hnot
      apply hs
      -- Every item `u` has the same light increment at step `s` in `x` and `y`!
      let Uall := activeUniverse x ∪ activeUniverse y ∪ S_chg
      rw [lightCountInt_eq_sum_superset w mode x (s.val + 1) (Finset.subset_union_left.trans Finset.subset_union_left),
          lightCountInt_eq_sum_superset w mode y (s.val + 1) (Finset.subset_union_right.trans Finset.subset_union_left),
          lightCountInt_eq_sum_superset w mode x s.val (Finset.subset_union_left.trans Finset.subset_union_left),
          lightCountInt_eq_sum_superset w mode y s.val (Finset.subset_union_right.trans Finset.subset_union_left)]
      have hterm : ∀ u ∈ Uall,
          ((if prefixActivity x (s.val + 1) u < w then presenceInt mode (prefixCount x (s.val + 1) u) else 0) -
           (if prefixActivity y (s.val + 1) u < w then presenceInt mode (prefixCount y (s.val + 1) u) else 0)) =
          ((if prefixActivity x s.val u < w then presenceInt mode (prefixCount x s.val u) else 0) -
           (if prefixActivity y s.val u < w then presenceInt mode (prefixCount y s.val u) else 0)) := by
        intro u _
        by_cases hu : u ∈ S_chg
        · have hns := hnot u hu
          simp only [occSet, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_or,
            not_lt] at hns
          rcases hns with ⟨hnx, hny⟩ | ⟨hgx, hgy⟩
          · -- Neither `x s` nor `y s` touches `u`!
            rw [prefixActivity_succ x s u, prefixActivity_succ y s u,
                prefixCount_succ x s u, prefixCount_succ y s u]
            simp [hnx, hny, deltaEvent_eq_zero_of_item_ne hnx, deltaEvent_eq_zero_of_item_ne hny]
          · have hgx1 : ¬ prefixActivity x (s.val + 1) u < w := by
              have := prefixActivity_mono x (show s.val ≤ s.val + 1 by omega) u; omega
            have hgy1 : ¬ prefixActivity y (s.val + 1) u < w := by
              have := prefixActivity_mono y (show s.val ≤ s.val + 1 by omega) u; omega
            simp [not_lt.mpr hgx, not_lt.mpr hgy, hgx1, hgy1]
        · -- `u ∉ S_chg`: `x` and `y` have identical `prefixActivity` and `prefixCount` on `u` everywhere!
          have hne_x : (x tStar).item? ≠ some u := fun h => hu (by simp [S_chg, h])
          have hne_y : (y tStar).item? ≠ some u := fun h => hu (by simp [S_chg, h])
          have hact : ∀ r : ℕ, prefixActivity x r u = prefixActivity y r u := fun r => by
            unfold prefixActivity; refine Finset.sum_congr rfl fun r' _ => ?_
            by_cases hst : r' = tStar
            · subst hst; simp [hne_x, hne_y]
            · rw [htStar r' hst]
          have hcnt : ∀ r : ℕ, prefixCount x r u = prefixCount y r u := fun r => by
            unfold prefixCount; refine Finset.sum_congr rfl fun r' _ => ?_
            by_cases hst : r' = tStar
            · subst hst; simp [deltaEvent_eq_zero_of_item_ne hne_x, deltaEvent_eq_zero_of_item_ne hne_y]
            · rw [htStar r' hst]
          simp [hact, hcnt]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl hterm
    -- For each `u`, `(occSet u).card ≤ w + 1`:
    -- Every `s ∈ occSet u` is either `tStar` (at most 1) or has `(x s).item? = some u` and `(y s).item? = some u`
    -- AND `min(prefixActivity x s u, prefixActivity y s u) < w`.
    -- Actually even simpler: the map `s ↦ (occSet u).filter (r < s)` has image in `Fin (w + 1)`!
    -- Why? If `s₁ < s₂ < ... < s_{w+2}` are ALL in `occSet u`, then among the `w + 1` elements `< s_{w+2}`,
    -- at most ONE is `tStar`, so at least `w` of them occur in BOTH `x` and `y` (Wait: `tStar` can occur in `x` or `y` or both,
    -- so at least `w` of the `w + 1` elements occur in `x` AND at least `w` occur in `y`!),
    -- meaning BOTH `prefixActivity x s_{w+2} u ≥ w` AND `prefixActivity y s_{w+2} u ≥ w`, contradiction!
    have hocc_card : ∀ u : U, (occSet u).card ≤ w + 1 := by
      intro u
      by_contra hgt
      push Not at hgt
      -- Let `sMax` be the maximum element of `occSet u`.
      have hne : (occSet u).Nonempty := Finset.card_pos.mp (by omega)
      let sMax := (occSet u).max' hne
      have hsMax_mem : sMax ∈ occSet u := Finset.max'_mem (occSet u) hne
      have hprev_card : ((occSet u).erase sMax).card ≥ w + 1 := by
        rw [Finset.card_erase_of_mem hsMax_mem]; omega
      have hlt_max : ∀ r ∈ (occSet u).erase sMax, r.val < sMax.val := by
        intro r hr
        have hne_r := (Finset.mem_erase.mp hr).1
        have hle_r : r ≤ sMax := Finset.le_max' (occSet u) r (Finset.mem_erase.mp hr).2
        exact lt_of_le_of_ne hle_r (fun h => hne_r (Fin.ext h))
      -- Every `r ∈ ((occSet u).erase sMax).erase tStar` satisfies `r.val < sMax.val` AND BOTH `(x r).item? = some u` and `(y r).item? = some u`!
      let common := ((occSet u).erase sMax).erase tStar
      have hcommon_card : w ≤ common.card := by
        dsimp only [common]
        by_cases ht : tStar ∈ (occSet u).erase sMax
        · rw [Finset.card_erase_of_mem ht]; omega
        · rw [Finset.erase_eq_of_notMem ht]; omega
      have hcommon_sub_x : common ⊆ Finset.univ.filter fun r : Fin T => r.val < sMax.val ∧ (x r).item? = some u := by
        intro r hr
        have hr_ne : r ≠ tStar := (Finset.mem_erase.mp hr).1
        have hr_er : r ∈ (occSet u).erase sMax := (Finset.mem_erase.mp hr).2
        have hr_occ : r ∈ occSet u := (Finset.mem_erase.mp hr_er).2
        simp only [occSet, Finset.mem_filter, Finset.mem_univ, true_and] at hr_occ
        have hxy : x r = y r := htStar r hr_ne
        have hxr : (x r).item? = some u := by
          rcases hr_occ.1 with hx | hy
          · exact hx
          · rwa [hxy]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hlt_max r hr_er, hxr⟩
      have hcommon_sub_y : common ⊆ Finset.univ.filter fun r : Fin T => r.val < sMax.val ∧ (y r).item? = some u := by
        intro r hr
        have hr_ne : r ≠ tStar := (Finset.mem_erase.mp hr).1
        have hr_er : r ∈ (occSet u).erase sMax := (Finset.mem_erase.mp hr).2
        have hr_occ : r ∈ occSet u := (Finset.mem_erase.mp hr_er).2
        simp only [occSet, Finset.mem_filter, Finset.mem_univ, true_and] at hr_occ
        have hxy : x r = y r := htStar r hr_ne
        have hyr : (y r).item? = some u := by
          rcases hr_occ.1 with hx | hy
          · rwa [← hxy]
          · exact hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hlt_max r hr_er, hyr⟩
      have hact_x : w ≤ prefixActivity x sMax.val u := by
        unfold prefixActivity; rw [Finset.sum_boole, Nat.cast_id]
        exact hcommon_card.trans (Finset.card_le_card hcommon_sub_x)
      have hact_y : w ≤ prefixActivity y sMax.val u := by
        unfold prefixActivity; rw [Finset.sum_boole, Nat.cast_id]
        exact hcommon_card.trans (Finset.card_le_card hcommon_sub_y)
      simp only [occSet, Finset.mem_filter, Finset.mem_univ, true_and] at hsMax_mem
      rcases hsMax_mem.2 with hlt | hlt <;> omega
    calc
      diffSteps.card ≤ (S_chg.biUnion occSet).card := Finset.card_le_card hcover_steps
      _ ≤ ∑ u ∈ S_chg, (occSet u).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ S_chg, (w + 1) := Finset.sum_le_sum fun u _ => hocc_card u
      _ = S_chg.card * (w + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 2 * (w + 1) := Nat.mul_le_mul_right _ hS_card
  -- Step 2: Every differing dyadic node `(t, k)` has `2^k ∣ (t + 1)` and contains some `s ∈ diffSteps`
  -- with `t + 1 - 2^k ≤ s < t + 1`, which UNIQUELY determines `t = (s / 2^k + 1) * 2^k - 1`!
  let mapNode : Fin T × Fin D → Fin T × Fin D := fun p =>
    let r := (p.1.val / 2 ^ p.2.val + 1) * 2 ^ p.2.val - 1
    if h : r < T then (⟨r, h⟩, p.2) else p
  have hnode_sub :
      (Finset.univ.filter fun p : Fin T × Fin D =>
        lightNodeVal w mode x p.1 p.2 ≠ lightNodeVal w mode y p.1 p.2) ⊆
      (diffSteps ×ˢ (Finset.univ : Finset (Fin D))).image mapNode := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    unfold lightNodeVal at hp
    have hdvd : 2 ^ p.2.val ∣ (p.1.val + 1) := by
      by_contra hndvd; simp [hndvd] at hp
    simp only [hdvd, ↓reduceIte] at hp
    -- There must exist `s : Fin T` with `p.1 + 1 - 2^k ≤ s < p.1 + 1` in `diffSteps`!
    have hex_s : ∃ s : Fin T, p.1.val + 1 - 2 ^ p.2.val ≤ s.val ∧ s.val < p.1.val + 1 ∧ s ∈ diffSteps := by
      by_contra hnone
      push Not at hnone
      -- By induction, `Δ(p.1 + 1 - 2^k + j) = Δ(p.1 + 1 - 2^k)` for all `j ≤ 2^k`!
      have hpow_le : 2 ^ p.2.val ≤ p.1.val + 1 := Nat.le_of_dvd (Nat.succ_pos _) hdvd
      have hconst : ∀ j : ℕ, j ≤ 2 ^ p.2.val →
          lightCountInt w mode x (p.1.val + 1 - 2 ^ p.2.val + j) -
            lightCountInt w mode y (p.1.val + 1 - 2 ^ p.2.val + j) =
          lightCountInt w mode x (p.1.val + 1 - 2 ^ p.2.val) -
            lightCountInt w mode y (p.1.val + 1 - 2 ^ p.2.val) := by
        intro j
        induction j with
        | zero => intro _; simp
        | succ j ih =>
          intro hj
          have hs_lt : p.1.val + 1 - 2 ^ p.2.val + j < T := by have := p.1.isLt; omega
          let s : Fin T := ⟨p.1.val + 1 - 2 ^ p.2.val + j, hs_lt⟩
          have hns := hnone s (by dsimp only [s]; omega) (by dsimp only [s]; omega)
          simp only [diffSteps, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hns
          have heq1 : p.1.val + 1 - 2 ^ p.2.val + (j + 1) = s.val + 1 := by dsimp only [s]; omega
          rw [heq1, hns, ← ih (by omega)]
      have hfull := hconst (2 ^ p.2.val) le_rfl
      rw [Nat.sub_add_cancel hpow_le] at hfull
      apply hp
      omega
    rcases hex_s with ⟨s, hs_lo, hs_hi, hs_mem⟩
    refine Finset.mem_image.mpr ⟨(s, p.2), Finset.mem_product.mpr ⟨hs_mem, Finset.mem_univ _⟩, ?_⟩
    have hpow_pos : 0 < 2 ^ p.2.val := by positivity
    have hpow_le : 2 ^ p.2.val ≤ p.1.val + 1 := Nat.le_of_dvd (Nat.succ_pos _) hdvd
    rcases hdvd with ⟨q, hq⟩
    have hq_pos : 1 ≤ q := by nlinarith
    have hs_div : s.val / 2 ^ p.2.val = q - 1 := by
      have hcomm : 2 ^ p.2.val * q = q * 2 ^ p.2.val := mul_comm _ _
      have h1 : (q - 1) * 2 ^ p.2.val ≤ s.val := by
        have : (q - 1) * 2 ^ p.2.val + 2 ^ p.2.val = q * 2 ^ p.2.val := by
          rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel]; nlinarith
        omega
      have h2 : s.val < q * 2 ^ p.2.val := by linarith
      have hrem : s.val = 2 ^ p.2.val * (q - 1) + (s.val - (q - 1) * 2 ^ p.2.val) := by
        have := mul_comm (q - 1) (2 ^ p.2.val); omega
      rw [hrem, Nat.mul_add_div hpow_pos,
          Nat.div_eq_of_lt (by
            have : (q - 1) * 2 ^ p.2.val + 2 ^ p.2.val = q * 2 ^ p.2.val := by
              rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel]; nlinarith
            omega), add_zero]
    have hr_eq : (s.val / 2 ^ p.2.val + 1) * 2 ^ p.2.val - 1 = p.1.val := by
      rw [hs_div, Nat.sub_add_cancel hq_pos, mul_comm q, ← hq]
      omega
    dsimp only [mapNode]
    rw [hr_eq]
    simp [p.1.isLt]
  calc
    (Finset.univ.filter fun p : Fin T × Fin D =>
        lightNodeVal w mode x p.1 p.2 ≠ lightNodeVal w mode y p.1 p.2).card
      ≤ ((diffSteps ×ˢ (Finset.univ : Finset (Fin D))).image mapNode).card :=
        Finset.card_le_card hnode_sub
    _ ≤ (diffSteps ×ˢ (Finset.univ : Finset (Fin D))).card := Finset.card_image_le
    _ = diffSteps.card * D := by rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    _ ≤ 2 * (w + 1) * D := Nat.mul_le_mul_right D hdiffSteps_card

/-! #### Named-Jump Difference Count (`≤ 4`) & Global Slot Permutation Matching (`≤ 2` bad slots) -/

/-- For a single item `u`, under single-event replacement at `tStar`, `namedJump w x u s ≠ namedJump w y u s`
occurs at **at most 2** timestamps `s : Fin T`. -/
lemma card_diff_namedJump_single_le_two {U : Type*} [DecidableEq U] {T : ℕ}
    {w : ℕ} (_hw : 1 ≤ w) {x y : TurnstileStream U T}
    {tStar : Fin T} (htStar : ∀ t ≠ tStar, x t = y t) (u : U) :
    (Finset.univ.filter fun s : Fin T => namedJump w x u s ≠ namedJump w y u s).card ≤ 2 := by
  let S := Finset.univ.filter fun s : Fin T => namedJump w x u s ≠ namedJump w y u s
  -- Key: at any `s ≠ tStar` in `S`, we MUST have `(x s).item? = some u` and either
  -- `prefixActivity x (s+1) u = w` OR `prefixActivity y (s+1) u = w`!
  -- And each of those two equations has AT MOST ONE solution `s : Fin T` (by `crossingTime_unique_for_item`)!
  let Cx : Finset (Fin T) := Finset.univ.filter fun s : Fin T =>
    (x s).item? = some u ∧ prefixActivity x (s.val + 1) u = w
  let Cy : Finset (Fin T) := Finset.univ.filter fun s : Fin T =>
    (y s).item? = some u ∧ prefixActivity y (s.val + 1) u = w
  have hCx_le : Cx.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
    simp only [Cx, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact crossingTime_unique_for_item ha.1 ha.2 hb.1 hb.2
  have hCy_le : Cy.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
    simp only [Cy, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact crossingTime_unique_for_item ha.1 ha.2 hb.1 hb.2
  have hne_tStar_mem : ∀ s ∈ S, s ≠ tStar → s ∈ Cx ∪ Cy := by
    intro s hs hne
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    have hxy_s : x s = y s := htStar s hne
    unfold namedJump at hs
    rw [hxy_s] at hs
    by_cases hitem : (y s).item? = some u
    · simp only [hitem, ↓reduceIte] at hs
      have hitem_x : (x s).item? = some u := by rwa [hxy_s]
      by_cases hax : prefixActivity x (s.val + 1) u = w
      · exact Finset.mem_union_left _ (by simp [Cx, hitem_x, hax])
      · by_cases hay : prefixActivity y (s.val + 1) u = w
        · exact Finset.mem_union_right _ (by simp [Cy, hitem, hay])
        · -- Neither equals `w`. Since `x` and `y` differ only at `tStar`,
          -- `|prefixActivity x (s+1) u - prefixActivity y (s+1) u| ≤ 1`,
          -- so they are EITHER both `< w` or both `> w`, contradicting `hs`!
          have hdiff_act :
              (prefixActivity x (s.val + 1) u : ℤ) - (prefixActivity y (s.val + 1) u : ℤ) =
                (if tStar.val < s.val + 1 ∧ (x tStar).item? = some u then 1 else 0) -
                (if tStar.val < s.val + 1 ∧ (y tStar).item? = some u then 1 else 0) := by
            unfold prefixActivity
            push_cast
            rw [← Finset.sum_sub_distrib, Finset.sum_eq_single tStar]
            · intro r _ hr; rw [htStar r hr, sub_self]
            · simp
          have hsame_lt : (prefixActivity x (s.val + 1) u < w) ↔ (prefixActivity y (s.val + 1) u < w) := by
            have : |(prefixActivity x (s.val + 1) u : ℤ) - (prefixActivity y (s.val + 1) u : ℤ)| ≤ 1 := by
              rw [hdiff_act]; split_ifs <;> norm_num
            rw [abs_le] at this
            constructor <;> intro h <;> omega
          by_cases hlt : prefixActivity x (s.val + 1) u < w
          · have hlt_y := hsame_lt.mp hlt
            simp [hlt, hlt_y] at hs
          · have hlt_y : ¬ prefixActivity y (s.val + 1) u < w := mt hsame_lt.mpr hlt
            simp [hlt, hlt_y, hax, hay] at hs
    · simp [hitem] at hs
  -- Now split into 3 cases on whether `(x tStar).item? = some u` and `(y tStar).item? = some u`!
  by_cases hxt : (x tStar).item? = some u
  · by_cases hyt : (y tStar).item? = some u
    · -- Subcase 1: BOTH touch `u` at `tStar` → `prefixActivity x = prefixActivity y` everywhere, so `Cx = Cy`!
      have hact_eq : ∀ r : ℕ, prefixActivity x r u = prefixActivity y r u := fun r => by
        unfold prefixActivity; refine Finset.sum_congr rfl fun s _ => ?_
        by_cases hst : s = tStar
        · subst hst; simp [hxt, hyt]
        · rw [htStar s hst]
      have hCxCy : Cy = Cx := by
        ext s; simp only [Cx, Cy, Finset.mem_filter, Finset.mem_univ, true_and, hact_eq]
        by_cases hst : s = tStar
        · subst hst; simp [hxt, hyt]
        · rw [htStar s hst]
      have hsub : S ⊆ insert tStar Cx := by
        intro s hs
        by_cases hst : s = tStar
        · subst hst; exact Finset.mem_insert_self _ _
        · have hm := hne_tStar_mem s hs hst
          rw [hCxCy, Finset.union_self] at hm
          exact Finset.mem_insert_of_mem hm
      exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by omega))
    · -- Subcase 2: `x tStar` touches `u`, `y tStar` does not.
      by_cases hlt_t : prefixActivity x (tStar.val + 1) u < w
      · have hnot_t : tStar ∉ S := by
          intro hmem
          have hne := (Finset.mem_filter.mp hmem).2
          apply hne
          simp [namedJump, hxt, hyt, hlt_t]
        have hsub : S ⊆ Cx ∪ Cy := fun s hs => hne_tStar_mem s hs (fun h => hnot_t (h ▸ hs))
        exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
      · by_cases heq_t : prefixActivity x (tStar.val + 1) u = w
        · -- `tStar ∈ Cx`, so `S ⊆ Cx ∪ Cy` directly!
          have ht_in : tStar ∈ Cx := by simp [Cx, hxt, heq_t]
          have hsub : S ⊆ Cx ∪ Cy := fun s hs => by
            by_cases hst : s = tStar
            · subst hst; exact Finset.mem_union_left _ ht_in
            · exact hne_tStar_mem s hs hst
          exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
        · -- `prefixActivity x (tStar + 1) u > w`, so `prefixActivity y (tStar + 1) u ≥ w`, hence
          -- for ALL `s > tStar`, BOTH `prefixActivity > w`; and for `s < tStar`, prefixes agree!
          -- Thus `S ⊆ {tStar}` (size ≤ 1 ≤ 2)!
          have hsub : S ⊆ {tStar} := by
            intro s hs
            simp only [Finset.mem_singleton]
            by_contra hne
            have hlt_or : s.val < tStar.val ∨ tStar.val < s.val := by
              have : s.val ≠ tStar.val := fun h => hne (Fin.ext h); omega
            rcases hlt_or with hlt | hlt
            · -- `s < tStar`: prefixes up to `s + 1` agree identically!
              have hpre : ∀ r : Fin T, r.val < s.val + 1 → x r = y r := fun r hr =>
                htStar r (fun h => by subst h; omega)
              have hact : prefixActivity x (s.val + 1) u = prefixActivity y (s.val + 1) u := by
                unfold prefixActivity; refine Finset.sum_congr rfl fun r _ => ?_
                by_cases hr : r.val < s.val + 1 <;> [rw [hpre r hr]; simp [hr]]
              have hcnt : prefixCount x (s.val + 1) u = prefixCount y (s.val + 1) u := by
                unfold prefixCount; refine Finset.sum_congr rfl fun r _ => ?_
                by_cases hr : r.val < s.val + 1 <;> [rw [hpre r hr]; simp [hr]]
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hs
              apply hs; unfold namedJump; rw [htStar s hne, hact, hcnt]
            · -- `s > tStar`: `prefixActivity y s u ≥ prefixActivity y tStar u = prefixActivity x tStar u ≥ w`!
              have hact_tStar_eq : prefixActivity x tStar.val u = prefixActivity y tStar.val u := by
                unfold prefixActivity; refine Finset.sum_congr rfl fun r _ => ?_
                by_cases hr : r.val < tStar.val
                · rw [htStar r (fun h => by subst h; omega)]
                · simp [hr]
              have hsucc_x := prefixActivity_succ x tStar u
              simp only [hxt, ↓reduceIte] at hsucc_x
              have hge_x_t : w ≤ prefixActivity x tStar.val u := by omega
              have hge_y_t : w ≤ prefixActivity y tStar.val u := by omega
              have hsucc_s_x := prefixActivity_succ x s u
              have hsucc_s_y := prefixActivity_succ y s u
              have hmono_x : prefixActivity x tStar.val u ≤ prefixActivity x s.val u :=
                prefixActivity_mono x (by omega) u
              have hmono_y : prefixActivity y tStar.val u ≤ prefixActivity y s.val u :=
                prefixActivity_mono y (by omega) u
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hs
              apply hs; unfold namedJump; rw [htStar s hne]
              by_cases hitem : (y s).item? = some u
              · have hitem_x : (x s).item? = some u := by rw [htStar s hne]; exact hitem
                simp only [hitem_x, ↓reduceIte] at hsucc_s_x
                simp only [hitem, ↓reduceIte] at hsucc_s_y ⊢
                have hgx : w < prefixActivity x (s.val + 1) u := by omega
                have hgy : w < prefixActivity y (s.val + 1) u := by omega
                simp [not_lt.mpr hgx.le, ne_of_gt hgx, not_lt.mpr hgy.le, ne_of_gt hgy]
              · simp [hitem]
          exact (Finset.card_le_card hsub).trans (by simp)
  · by_cases hyt : (y tStar).item? = some u
    · -- Subcase 3: `y tStar` touches `u`, `x tStar` does not (exact mirror of Subcase 2).
      by_cases hlt_t : prefixActivity y (tStar.val + 1) u < w
      · have hnot_t : tStar ∉ S := by
          intro hmem
          have hne := (Finset.mem_filter.mp hmem).2
          apply hne
          simp [namedJump, hxt, hyt, hlt_t]
        have hsub : S ⊆ Cx ∪ Cy := fun s hs => hne_tStar_mem s hs (fun h => hnot_t (h ▸ hs))
        exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
      · by_cases heq_t : prefixActivity y (tStar.val + 1) u = w
        · have ht_in : tStar ∈ Cy := by simp [Cy, hyt, heq_t]
          have hsub : S ⊆ Cx ∪ Cy := fun s hs => by
            by_cases hst : s = tStar
            · subst hst; exact Finset.mem_union_right _ ht_in
            · exact hne_tStar_mem s hs hst
          exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
        · have hsub : S ⊆ {tStar} := by
            intro s hs
            simp only [Finset.mem_singleton]
            by_contra hne
            have hlt_or : s.val < tStar.val ∨ tStar.val < s.val := by
              have : s.val ≠ tStar.val := fun h => hne (Fin.ext h); omega
            rcases hlt_or with hlt | hlt
            · have hpre : ∀ r : Fin T, r.val < s.val + 1 → x r = y r := fun r hr =>
                htStar r (fun h => by subst h; omega)
              have hact : prefixActivity x (s.val + 1) u = prefixActivity y (s.val + 1) u := by
                unfold prefixActivity; refine Finset.sum_congr rfl fun r _ => ?_
                by_cases hr : r.val < s.val + 1 <;> [rw [hpre r hr]; simp [hr]]
              have hcnt : prefixCount x (s.val + 1) u = prefixCount y (s.val + 1) u := by
                unfold prefixCount; refine Finset.sum_congr rfl fun r _ => ?_
                by_cases hr : r.val < s.val + 1 <;> [rw [hpre r hr]; simp [hr]]
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hs
              apply hs; unfold namedJump; rw [htStar s hne, hact, hcnt]
            · have hact_tStar_eq : prefixActivity x tStar.val u = prefixActivity y tStar.val u := by
                unfold prefixActivity; refine Finset.sum_congr rfl fun r _ => ?_
                by_cases hr : r.val < tStar.val
                · rw [htStar r (fun h => by subst h; omega)]
                · simp [hr]
              have hsucc_y := prefixActivity_succ y tStar u
              simp only [hyt, ↓reduceIte] at hsucc_y
              have hge_y_t : w ≤ prefixActivity y tStar.val u := by omega
              have hge_x_t : w ≤ prefixActivity x tStar.val u := by omega
              have hsucc_s_x := prefixActivity_succ x s u
              have hsucc_s_y := prefixActivity_succ y s u
              have hmono_x : prefixActivity x tStar.val u ≤ prefixActivity x s.val u :=
                prefixActivity_mono x (by omega) u
              have hmono_y : prefixActivity y tStar.val u ≤ prefixActivity y s.val u :=
                prefixActivity_mono y (by omega) u
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hs
              apply hs; unfold namedJump; rw [htStar s hne]
              by_cases hitem : (y s).item? = some u
              · have hitem_x : (x s).item? = some u := by rw [htStar s hne]; exact hitem
                simp only [hitem_x, ↓reduceIte] at hsucc_s_x
                simp only [hitem, ↓reduceIte] at hsucc_s_y ⊢
                have hgx : w < prefixActivity x (s.val + 1) u := by omega
                have hgy : w < prefixActivity y (s.val + 1) u := by omega
                simp [not_lt.mpr hgx.le, ne_of_gt hgx, not_lt.mpr hgy.le, ne_of_gt hgy]
              · simp [hitem]
          exact (Finset.card_le_card hsub).trans (by simp)
    · -- Subcase 4: Neither `x tStar` nor `y tStar` touches `u` → `S = ∅`!
      have hempty : S = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr fun s _ => ?_
        push Not
        have hact : prefixActivity x (s.val + 1) u = prefixActivity y (s.val + 1) u := by
          unfold prefixActivity; refine Finset.sum_congr rfl fun r _ => ?_
          by_cases hr : r = tStar
          · subst hr; simp [hxt, hyt]
          · rw [htStar r hr]
        have hcnt : prefixCount x (s.val + 1) u = prefixCount y (s.val + 1) u := by
          unfold prefixCount; refine Finset.sum_congr rfl fun r _ => ?_
          by_cases hr : r = tStar
          · subst hr; simp [deltaEvent_eq_zero_of_item_ne hxt, deltaEvent_eq_zero_of_item_ne hyt]
          · rw [htStar r hr]
        unfold namedJump
        by_cases hst : s = tStar
        · subst hst; simp [hxt, hyt]
        · rw [htStar s hst, hact, hcnt]
      change S.card ≤ 2
      rw [hempty]; simp

/-- **Global Slot-Permutation Matching Theorem**:
For any two turnstile streams `x, y` differing at at most one timestamp `tStar`, there exists
a slot permutation `π : Equiv.Perm (Fin (T / w))`, a set `badSlots` of size `≤ 2`, and a set
`changedTimes` of size `≤ 4` such that:
1. Outside `badSlots`, `heavyStream x` and `heavyStream y ∘ π` agree at ALL timestamps `s : Fin T`.
2. Outside `changedTimes`, `heavyStream x` and `heavyStream y ∘ π` agree on ALL slots `i : Fin (T / w)`. -/
theorem exists_slot_perm_matching {U : Type*} [DecidableEq U] {T : ℕ}
    {w : ℕ} (hw : 1 ≤ w) {x y : TurnstileStream U T}
    {tStar : Fin T} (htStar : ∀ t ≠ tStar, x t = y t) :
    ∃ (π : Equiv.Perm (Fin (T / w)))
      (badSlots : Finset (Fin (T / w)))
      (changedTimes : Finset (Fin T)),
      badSlots.card ≤ 2 ∧
      changedTimes.card ≤ 4 ∧
      (∀ i : Fin (T / w), i ∉ badSlots → ∀ s : Fin T,
        heavyStream w hw x s i = heavyStream w hw y s (π i)) ∧
      (∀ s : Fin T, s ∉ changedTimes → ∀ i : Fin (T / w),
        heavyStream w hw x s i = heavyStream w hw y s (π i)) := by
  classical
  let S_chg : Finset U :=
    (match (x tStar).item? with | some u => {u} | none => ∅) ∪
    (match (y tStar).item? with | some u => {u} | none => ∅)
  have hS_card : S_chg.card ≤ 2 := by
    refine (Finset.card_union_le _ _).trans ?_
    have h1 : (match (x tStar).item? with | some u => ({u} : Finset U) | none => ∅).card ≤ 1 := by
      cases (x tStar).item? <;> simp
    have h2 : (match (y tStar).item? with | some u => ({u} : Finset U) | none => ∅).card ≤ 1 := by
      cases (y tStar).item? <;> simp
    omega
  -- Common heavy items `C`, and slots occupied by `C` in `x` (`Cx`) and in `y` (`Cy`).
  let heavyX : Finset U := (activeUniverse x).filter fun u => w ≤ prefixActivity x T u
  let heavyY : Finset U := (activeUniverse y).filter fun u => w ≤ prefixActivity y T u
  let C : Finset U := heavyX ∩ heavyY
  let onlyX : Finset U := heavyX \ C
  let onlyY : Finset U := heavyY \ C
  -- Unchanged items have identical `prefixActivity` and `namedJump` in `x` and `y`.
  have hunchanged_eq : ∀ u : U, u ∉ S_chg →
      (∀ r : ℕ, prefixActivity x r u = prefixActivity y r u) ∧
      (∀ s : Fin T, namedJump w x u s = namedJump w y u s) ∧
      (u ∈ activeUniverse x ↔ u ∈ activeUniverse y) := by
    intro u hu
    have hnx : (x tStar).item? ≠ some u := fun h => hu (by simp [S_chg, h])
    have hny : (y tStar).item? ≠ some u := fun h => hu (by simp [S_chg, h])
    have hact : ∀ r : ℕ, prefixActivity x r u = prefixActivity y r u := fun r => by
      unfold prefixActivity; refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hst : s = tStar
      · subst hst; simp [hnx, hny]
      · rw [htStar s hst]
    have hcnt : ∀ r : ℕ, prefixCount x r u = prefixCount y r u := fun r => by
      unfold prefixCount; refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hst : s = tStar
      · subst hst; simp [deltaEvent_eq_zero_of_item_ne hnx, deltaEvent_eq_zero_of_item_ne hny]
      · rw [htStar s hst]
    refine ⟨hact, fun s => ?_, ?_⟩
    · unfold namedJump
      by_cases hst : s = tStar
      · subst hst; simp [hnx, hny]
      · rw [htStar s hst, hact, hcnt]
    · simp only [mem_activeUniverse_iff]
      constructor
      · rintro ⟨s, hs⟩
        have hne : s ≠ tStar := fun h => hnx (h ▸ hs)
        exact ⟨s, by rw [← htStar s hne]; exact hs⟩
      · rintro ⟨s, hs⟩
        have hne : s ≠ tStar := fun h => hny (h ▸ hs)
        exact ⟨s, by rw [htStar s hne]; exact hs⟩
  have honlyX_sub : onlyX ⊆ S_chg := by
    intro u hu
    by_contra hnot
    simp only [onlyX, C, Finset.mem_sdiff, Finset.mem_inter, heavyX, heavyY, Finset.mem_filter] at hu
    rcases hunchanged_eq u hnot with ⟨hact, _, huniv⟩
    exact hu.2 ⟨hu.1, huniv.mp hu.1.1, by rw [← hact T]; exact hu.1.2⟩
  have honlyY_sub : onlyY ⊆ S_chg := by
    intro u hu
    by_contra hnot
    simp only [onlyY, C, Finset.mem_sdiff, Finset.mem_inter, heavyX, heavyY, Finset.mem_filter] at hu
    rcases hunchanged_eq u hnot with ⟨hact, _, huniv⟩
    exact hu.2 ⟨⟨huniv.mpr hu.1.1, by rw [hact T]; exact hu.1.2⟩, hu.1⟩
  -- Slot functions on `heavyX` and `heavyY` (as partial maps via `Finset.biUnion`).
  let slotSetX (S : Finset U) : Finset (Fin (T / w)) :=
    S.biUnion fun u => match itemSlot? w hw x u with | some i => {i} | none => ∅
  let slotSetY (S : Finset U) : Finset (Fin (T / w)) :=
    S.biUnion fun u => match itemSlot? w hw y u with | some j => {j} | none => ∅
  have hslot_x_ex : ∀ u ∈ heavyX, ∃ i : Fin (T / w), itemSlot? w hw x u = some i := fun u hu => by
    simp only [heavyX, Finset.mem_filter] at hu
    exact Option.isSome_iff_exists.mp ((itemSlot?_isSome_iff hw x u).mpr hu.2)
  have hslot_y_ex : ∀ u ∈ heavyY, ∃ j : Fin (T / w), itemSlot? w hw y u = some j := fun u hu => by
    simp only [heavyY, Finset.mem_filter] at hu
    exact Option.isSome_iff_exists.mp ((itemSlot?_isSome_iff hw y u).mpr hu.2)
  have hmem_slotSetX : ∀ {S : Finset U} (_hS : S ⊆ heavyX) (i : Fin (T / w)),
      i ∈ slotSetX S ↔ ∃ u ∈ S, itemSlot? w hw x u = some i := by
    intro S _ i
    simp only [slotSetX, Finset.mem_biUnion]
    constructor
    · rintro ⟨u, hu, hi⟩
      cases h : itemSlot? w hw x u with
      | none => simp [h] at hi
      | some i' =>
        simp only [h, Finset.mem_singleton] at hi
        exact ⟨u, hu, by rw [h, hi]⟩
    · rintro ⟨u, hu, hi⟩
      exact ⟨u, hu, by simp [hi]⟩
  have hmem_slotSetY : ∀ {S : Finset U} (_hS : S ⊆ heavyY) (j : Fin (T / w)),
      j ∈ slotSetY S ↔ ∃ u ∈ S, itemSlot? w hw y u = some j := by
    intro S _ j
    simp only [slotSetY, Finset.mem_biUnion]
    constructor
    · rintro ⟨u, hu, hj⟩
      cases h : itemSlot? w hw y u with
      | none => simp [h] at hj
      | some j' =>
        simp only [h, Finset.mem_singleton] at hj
        exact ⟨u, hu, by rw [h, hj]⟩
    · rintro ⟨u, hu, hj⟩
      exact ⟨u, hu, by simp [hj]⟩
  have hcard_slotSetX : ∀ {S : Finset U}, S ⊆ heavyX → (slotSetX S).card = S.card := by
    intro S hS
    refine Finset.card_bij'
      (fun i hi => Classical.choose ((hmem_slotSetX hS i).mp hi))
      (fun u hu => Classical.choose (hslot_x_ex u (hS hu)))
      ?_ ?_ ?_ ?_
    · intro i hi; exact (Classical.choose_spec ((hmem_slotSetX hS i).mp hi)).1
    · intro u hu; exact (hmem_slotSetX hS _).mpr ⟨u, hu, Classical.choose_spec (hslot_x_ex u (hS hu))⟩
    · intro i hi
      have hsp := Classical.choose_spec ((hmem_slotSetX hS i).mp hi)
      have h2 := Classical.choose_spec (hslot_x_ex _ (hS hsp.1))
      exact Option.some.inj (h2.symm.trans hsp.2)
    · intro u hu
      have hi := (hmem_slotSetX hS _).mpr ⟨u, hu, Classical.choose_spec (hslot_x_ex u (hS hu))⟩
      have hsp := Classical.choose_spec ((hmem_slotSetX hS _).mp hi)
      exact itemSlot?_injective hw x hsp.2 (Classical.choose_spec (hslot_x_ex u (hS hu)))
  have hcard_slotSetY : ∀ {S : Finset U}, S ⊆ heavyY → (slotSetY S).card = S.card := by
    intro S hS
    refine Finset.card_bij'
      (fun j hj => Classical.choose ((hmem_slotSetY hS j).mp hj))
      (fun u hu => Classical.choose (hslot_y_ex u (hS hu)))
      ?_ ?_ ?_ ?_
    · intro j hj; exact (Classical.choose_spec ((hmem_slotSetY hS j).mp hj)).1
    · intro u hu; exact (hmem_slotSetY hS _).mpr ⟨u, hu, Classical.choose_spec (hslot_y_ex u (hS hu))⟩
    · intro j hj
      have hsp := Classical.choose_spec ((hmem_slotSetY hS j).mp hj)
      have h2 := Classical.choose_spec (hslot_y_ex _ (hS hsp.1))
      exact Option.some.inj (h2.symm.trans hsp.2)
    · intro u hu
      have hj := (hmem_slotSetY hS _).mpr ⟨u, hu, Classical.choose_spec (hslot_y_ex u (hS hu))⟩
      have hsp := Classical.choose_spec ((hmem_slotSetY hS _).mp hj)
      exact itemSlot?_injective hw y hsp.2 (Classical.choose_spec (hslot_y_ex u (hS hu)))
  let Cx := slotSetX C
  let Cy := slotSetY C
  let Ax := slotSetX onlyX
  let Ay := slotSetY onlyY
  have hCx_disj_Ax : Disjoint Cx Ax := by
    rw [Finset.disjoint_left]
    intro i hiC hiA
    rcases (hmem_slotSetX Finset.inter_subset_left i).mp hiC with ⟨u₁, hu₁, h1⟩
    rcases (hmem_slotSetX Finset.sdiff_subset i).mp hiA with ⟨u₂, hu₂, h2⟩
    have heq := itemSlot?_injective hw x h1 h2
    subst heq
    exact (Finset.mem_sdiff.mp hu₂).2 hu₁
  have hCy_disj_Ay : Disjoint Cy Ay := by
    rw [Finset.disjoint_left]
    intro j hjC hjA
    rcases (hmem_slotSetY Finset.inter_subset_right j).mp hjC with ⟨u₁, hu₁, h1⟩
    rcases (hmem_slotSetY Finset.sdiff_subset j).mp hjA with ⟨u₂, hu₂, h2⟩
    have heq := itemSlot?_injective hw y h1 h2
    subst heq
    exact (Finset.mem_sdiff.mp hu₂).2 hu₁
  -- Build a bijection `eC : Cx ≃ Cy` mapping `slot_x u ↦ slot_y u` for `u ∈ C`.
  let eC : {i : Fin (T / w) // i ∈ Cx} ≃ {j : Fin (T / w) // j ∈ Cy} :=
    { toFun := fun i =>
        let u := Classical.choose ((hmem_slotSetX Finset.inter_subset_left i.1).mp i.2)
        have huC : u ∈ C := (Classical.choose_spec ((hmem_slotSetX Finset.inter_subset_left i.1).mp i.2)).1
        let j := Classical.choose (hslot_y_ex u (Finset.inter_subset_right huC))
        ⟨j, (hmem_slotSetY Finset.inter_subset_right j).mpr
          ⟨u, huC, Classical.choose_spec (hslot_y_ex u (Finset.inter_subset_right huC))⟩⟩
      invFun := fun j =>
        let u := Classical.choose ((hmem_slotSetY Finset.inter_subset_right j.1).mp j.2)
        have huC : u ∈ C := (Classical.choose_spec ((hmem_slotSetY Finset.inter_subset_right j.1).mp j.2)).1
        let i := Classical.choose (hslot_x_ex u (Finset.inter_subset_left huC))
        ⟨i, (hmem_slotSetX Finset.inter_subset_left i).mpr
          ⟨u, huC, Classical.choose_spec (hslot_x_ex u (Finset.inter_subset_left huC))⟩⟩
      left_inv := fun i => by
        apply Subtype.ext
        set u₁ := Classical.choose ((hmem_slotSetX Finset.inter_subset_left i.1).mp i.2)
        have hu₁ := Classical.choose_spec ((hmem_slotSetX Finset.inter_subset_left i.1).mp i.2)
        set j := Classical.choose (hslot_y_ex u₁ (Finset.inter_subset_right hu₁.1))
        have hj := Classical.choose_spec (hslot_y_ex u₁ (Finset.inter_subset_right hu₁.1))
        have hj_mem : j ∈ Cy := (hmem_slotSetY Finset.inter_subset_right j).mpr ⟨u₁, hu₁.1, hj⟩
        set u₂ := Classical.choose ((hmem_slotSetY Finset.inter_subset_right j).mp hj_mem)
        have hu₂ := Classical.choose_spec ((hmem_slotSetY Finset.inter_subset_right j).mp hj_mem)
        have hu_eq : u₂ = u₁ := itemSlot?_injective hw y hu₂.2 hj
        have hix := Classical.choose_spec (hslot_x_ex u₂ (Finset.inter_subset_left hu₂.1))
        have hslot_eq : itemSlot? w hw x u₂ = itemSlot? w hw x u₁ := congrArg (itemSlot? w hw x) hu_eq
        exact Option.some.inj (hix.symm.trans (hslot_eq.trans hu₁.2))
      right_inv := fun j => by
        apply Subtype.ext
        set u₁ := Classical.choose ((hmem_slotSetY Finset.inter_subset_right j.1).mp j.2)
        have hu₁ := Classical.choose_spec ((hmem_slotSetY Finset.inter_subset_right j.1).mp j.2)
        set i := Classical.choose (hslot_x_ex u₁ (Finset.inter_subset_left hu₁.1))
        have hi := Classical.choose_spec (hslot_x_ex u₁ (Finset.inter_subset_left hu₁.1))
        have hi_mem : i ∈ Cx := (hmem_slotSetX Finset.inter_subset_left i).mpr ⟨u₁, hu₁.1, hi⟩
        set u₂ := Classical.choose ((hmem_slotSetX Finset.inter_subset_left i).mp hi_mem)
        have hu₂ := Classical.choose_spec ((hmem_slotSetX Finset.inter_subset_left i).mp hi_mem)
        have hu_eq : u₂ = u₁ := itemSlot?_injective hw x hu₂.2 hi
        have hjy := Classical.choose_spec (hslot_y_ex u₂ (Finset.inter_subset_right hu₂.1))
        have hslot_eq : itemSlot? w hw y u₂ = itemSlot? w hw y u₁ := congrArg (itemSlot? w hw y) hu_eq
        exact Option.some.inj (hjy.symm.trans (hslot_eq.trans hu₁.2)) }
  -- Now construct a bijection `eR : {i // i ∉ Cx} ≃ {j // j ∉ Cy}` pairing `Ax` and `Ay` with max overlap!
  -- Specifically, `k := min Ax.card Ay.card`. Pick `Ax_k ⊆ Ax` and `Ay_k ⊆ Ay` of size `k`,
  -- match `Ax_k ≃ Ay_k`, and match `(Cxᶜ \ Ax_k) ≃ (Cyᶜ \ Ay_k)` arbitrarily!
  have hcard_Cx_Cy : Cx.card = Cy.card := by
    rw [hcard_slotSetX Finset.inter_subset_left, hcard_slotSetY Finset.inter_subset_right]
  let k : ℕ := min Ax.card Ay.card
  obtain ⟨Ax_k, hAx_k_sub, hAx_k_card⟩ := Finset.exists_subset_card_eq (Nat.min_le_left Ax.card Ay.card)
  obtain ⟨Ay_k, hAy_k_sub, hAy_k_card⟩ := Finset.exists_subset_card_eq (Nat.min_le_right Ax.card Ay.card)
  have hAx_k_disj : Disjoint Cx Ax_k := Disjoint.mono_right hAx_k_sub hCx_disj_Ax
  have hAy_k_disj : Disjoint Cy Ay_k := Disjoint.mono_right hAy_k_sub hCy_disj_Ay
  -- Bijection `Ax_k ≃ Ay_k`
  have heA : Nonempty ({i : Fin (T / w) // i ∈ Ax_k} ≃ {j : Fin (T / w) // j ∈ Ay_k}) := by
    rw [← Fintype.card_eq, Fintype.card_coe, Fintype.card_coe, hAx_k_card, hAy_k_card]
  obtain ⟨eA⟩ := heA
  -- Bijection on the remaining complement `(Cx ∪ Ax_k)ᶜ ≃ (Cy ∪ Ay_k)ᶜ`
  let U_x := Cx ∪ Ax_k
  let U_y := Cy ∪ Ay_k
  have hcard_U : U_x.card = U_y.card := by
    rw [Finset.card_union_of_disjoint hAx_k_disj, Finset.card_union_of_disjoint hAy_k_disj,
        hcard_Cx_Cy, hAx_k_card, hAy_k_card]
  have heRem : Nonempty ({i : Fin (T / w) // i ∉ U_x} ≃ {j : Fin (T / w) // j ∉ U_y}) := by
    rw [← Fintype.card_eq]
    have h1 : Fintype.card {i : Fin (T / w) // i ∉ U_x} = (U_xᶜ : Finset (Fin (T / w))).card := by
      rw [← Fintype.card_coe]; exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => by simp)
    have h2 : Fintype.card {j : Fin (T / w) // j ∉ U_y} = (U_yᶜ : Finset (Fin (T / w))).card := by
      rw [← Fintype.card_coe]; exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => by simp)
    rw [h1, h2, Finset.card_compl, Finset.card_compl, hcard_U]
  obtain ⟨eRem⟩ := heRem
  -- Glue `eC`, `eA`, `eRem` into a global permutation `π : Equiv.Perm (Fin (T / w))`!
  let fwd : Fin (T / w) → Fin (T / w) := fun i =>
    if hC : i ∈ Cx then (eC ⟨i, hC⟩).1
    else if hA : i ∈ Ax_k then (eA ⟨i, hA⟩).1
    else (eRem ⟨i, by simp [U_x, hC, hA]⟩).1
  let bwd : Fin (T / w) → Fin (T / w) := fun j =>
    if hC : j ∈ Cy then (eC.symm ⟨j, hC⟩).1
    else if hA : j ∈ Ay_k then (eA.symm ⟨j, hA⟩).1
    else (eRem.symm ⟨j, by simp [U_y, hC, hA]⟩).1
  have hfwd_bwd : Function.LeftInverse bwd fwd := by
    intro i
    dsimp only [fwd, bwd]
    by_cases hC : i ∈ Cx
    · simp only [hC, ↓reduceDIte, (eC ⟨i, hC⟩).2]
      exact congrArg Subtype.val (eC.symm_apply_apply ⟨i, hC⟩)
    · by_cases hA : i ∈ Ax_k
      · have hnotC : (eA ⟨i, hA⟩).1 ∉ Cy :=
          Finset.disjoint_right.mp hAy_k_disj (eA ⟨i, hA⟩).2
        simp only [hC, hA, ↓reduceDIte, hnotC, (eA ⟨i, hA⟩).2]
        exact congrArg Subtype.val (eA.symm_apply_apply ⟨i, hA⟩)
      · have hnotU := (eRem ⟨i, by simp [U_x, hC, hA]⟩).2
        simp only [U_y, Finset.mem_union, not_or] at hnotU
        simp only [hC, hA, ↓reduceDIte, hnotU.1, hnotU.2]
        exact congrArg Subtype.val (eRem.symm_apply_apply ⟨i, by simp [U_x, hC, hA]⟩)
  have hbwd_fwd : Function.RightInverse bwd fwd := by
    intro j
    dsimp only [fwd, bwd]
    by_cases hC : j ∈ Cy
    · simp only [hC, ↓reduceDIte, (eC.symm ⟨j, hC⟩).2]
      exact congrArg Subtype.val (eC.apply_symm_apply ⟨j, hC⟩)
    · by_cases hA : j ∈ Ay_k
      · have hnotC : (eA.symm ⟨j, hA⟩).1 ∉ Cx :=
          Finset.disjoint_right.mp hAx_k_disj (eA.symm ⟨j, hA⟩).2
        simp only [hC, hA, ↓reduceDIte, hnotC, (eA.symm ⟨j, hA⟩).2]
        exact congrArg Subtype.val (eA.apply_symm_apply ⟨j, hA⟩)
      · have hnotU := (eRem.symm ⟨j, by simp [U_y, hC, hA]⟩).2
        simp only [U_x, Finset.mem_union, not_or] at hnotU
        simp only [hC, hA, ↓reduceDIte, hnotU.1, hnotU.2]
        exact congrArg Subtype.val (eRem.apply_symm_apply ⟨j, by simp [U_y, hC, hA]⟩)
  let π : Equiv.Perm (Fin (T / w)) := ⟨fwd, bwd, hfwd_bwd, hbwd_fwd⟩
  -- Key property of `π` on `C`: for every `u ∈ C`, `itemSlot? x u = some i → itemSlot? y u = some (π i)`.
  have hπ_common : ∀ {u : U} {i : Fin (T / w)}, u ∈ C →
      itemSlot? w hw x u = some i → itemSlot? w hw y u = some (π i) := by
    intro u i huC hi
    have hiCx : i ∈ Cx := (hmem_slotSetX Finset.inter_subset_left i).mpr ⟨u, huC, hi⟩
    have hπi : π i = (eC ⟨i, hiCx⟩).1 := by simp [π, fwd, hiCx]
    rw [hπi]
    dsimp only [eC, Equiv.coe_fn_mk]
    have hsp := Classical.choose_spec ((hmem_slotSetX Finset.inter_subset_left i).mp hiCx)
    have hu_eq : Classical.choose ((hmem_slotSetX Finset.inter_subset_left i).mp hiCx) = u :=
      itemSlot?_injective hw x hsp.2 hi
    have hj := Classical.choose_spec (hslot_y_ex _ (Finset.inter_subset_right hsp.1))
    exact (congrArg (itemSlot? w hw y) hu_eq.symm).trans hj
  -- Define `badSlots` and `changedTimes`.
  let badSlots : Finset (Fin (T / w)) := slotSetX (C ∩ S_chg) ∪ Ax ∪ (Ay.image π.symm)
  let changedTimes : Finset (Fin T) :=
    S_chg.biUnion fun u => Finset.univ.filter fun s : Fin T => namedJump w x u s ≠ namedJump w y u s
  refine ⟨π, badSlots, changedTimes, ?_, ?_, ?_, ?_⟩
  · -- Prove `badSlots.card ≤ 2`!
    have hoverlap : (Ax ∪ Ay.image π.symm).card ≤ max Ax.card Ay.card := by
      by_cases hle : Ax.card ≤ Ay.card
      · have hk_eq : k = Ax.card := min_eq_left hle
        have hAx_eq : Ax_k = Ax := Finset.eq_of_subset_of_card_le hAx_k_sub (by omega)
        have hsub : Ax ⊆ Ay.image π.symm := by
          intro i hi
          rw [← hAx_eq] at hi
          have hnotC : i ∉ Cx := Finset.disjoint_right.mp hAx_k_disj hi
          have hπi : π i = (eA ⟨i, hi⟩).1 := by simp [π, fwd, hnotC, hi]
          have hmemAy : π i ∈ Ay := hAy_k_sub (hπi ▸ (eA ⟨i, hi⟩).2)
          exact Finset.mem_image.mpr ⟨π i, hmemAy, π.symm_apply_apply i⟩
        rw [Finset.union_eq_right.mpr hsub, Finset.card_image_of_injective _ π.symm.injective]
        exact le_max_right _ _
      · push Not at hle
        have hk_eq : k = Ay.card := min_eq_right hle.le
        have hAy_eq : Ay_k = Ay := Finset.eq_of_subset_of_card_le hAy_k_sub (by omega)
        have hsub : Ay.image π.symm ⊆ Ax := by
          intro i hi
          rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
          rw [← hAy_eq] at hj
          have hnotC : j ∉ Cy := Finset.disjoint_right.mp hAy_k_disj hj
          have hπj : π.symm j = (eA.symm ⟨j, hj⟩).1 := by simp [π, bwd, hnotC, hj]
          exact hAx_k_sub (hπj ▸ (eA.symm ⟨j, hj⟩).2)
        rw [Finset.union_eq_left.mpr hsub]
        exact le_max_left _ _
    have hdisj_C : Disjoint (C ∩ S_chg) onlyX := by
      rw [Finset.disjoint_left]; intro u hu1 hu2
      exact (Finset.mem_sdiff.mp hu2).2 (Finset.mem_inter.mp hu1).1
    have hdisj_CY : Disjoint (C ∩ S_chg) onlyY := by
      rw [Finset.disjoint_left]; intro u hu1 hu2
      exact (Finset.mem_sdiff.mp hu2).2 (Finset.mem_inter.mp hu1).1
    have hboundX : (C ∩ S_chg).card + Ax.card ≤ 2 := by
      rw [hcard_slotSetX Finset.sdiff_subset, ← Finset.card_union_of_disjoint hdisj_C]
      have hsub : (C ∩ S_chg) ∪ onlyX ⊆ S_chg := Finset.union_subset Finset.inter_subset_right honlyX_sub
      exact (Finset.card_le_card hsub).trans hS_card
    have hboundY : (C ∩ S_chg).card + Ay.card ≤ 2 := by
      rw [hcard_slotSetY Finset.sdiff_subset, ← Finset.card_union_of_disjoint hdisj_CY]
      have hsub : (C ∩ S_chg) ∪ onlyY ⊆ S_chg := Finset.union_subset Finset.inter_subset_right honlyY_sub
      exact (Finset.card_le_card hsub).trans hS_card
    have hcard_CS : (slotSetX (C ∩ S_chg)).card = (C ∩ S_chg).card :=
      hcard_slotSetX (Finset.inter_subset_left.trans Finset.inter_subset_left)
    calc
      badSlots.card = (slotSetX (C ∩ S_chg) ∪ (Ax ∪ Ay.image π.symm)).card := by
        dsimp only [badSlots]; rw [Finset.union_assoc]
      _ ≤ (slotSetX (C ∩ S_chg)).card + (Ax ∪ Ay.image π.symm).card := Finset.card_union_le _ _
      _ ≤ (C ∩ S_chg).card + max Ax.card Ay.card := by rw [hcard_CS]; omega
      _ ≤ 2 := by
        rcases le_total Ax.card Ay.card with h | h
        · rw [max_eq_right h]; exact hboundY
        · rw [max_eq_left h]; exact hboundX
  · -- Prove `changedTimes.card ≤ 4`!
    calc
      changedTimes.card
        ≤ ∑ u ∈ S_chg, (Finset.univ.filter fun s : Fin T => namedJump w x u s ≠ namedJump w y u s).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ S_chg, 2 := Finset.sum_le_sum fun u _ => card_diff_namedJump_single_le_two hw htStar u
      _ = S_chg.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 4 := by omega
  · -- Outside `badSlots`, `heavyStream x s i = heavyStream y s (π i)` for ALL `s`.
    intro i hi s
    simp only [badSlots, Finset.mem_union, not_or] at hi
    rcases hi with ⟨⟨hiCS, hiAx⟩, hiAy⟩
    by_cases hiCx : i ∈ Cx
    · rcases (hmem_slotSetX Finset.inter_subset_left i).mp hiCx with ⟨u, huC, hu_slot_x⟩
      have hu_not_chg : u ∉ S_chg := by
        intro huS
        exact hiCS ((hmem_slotSetX (Finset.inter_subset_left.trans Finset.inter_subset_left) i).mpr
          ⟨u, Finset.mem_inter.mpr ⟨huC, huS⟩, hu_slot_x⟩)
      have hu_slot_y : itemSlot? w hw y u = some (π i) := hπ_common huC hu_slot_x
      have hnj := (hunchanged_eq u hu_not_chg).2.1 s
      -- Show `heavyStream w hw x s i = namedJump w x u s` and `heavyStream w hw y s (π i) = namedJump w y u s`!
      have hx_eq : heavyStream w hw x s i = namedJump w x u s := by
        unfold heavyStream
        cases h : (x s).item? with
        | none => simp [namedJump, h]
        | some v =>
          by_cases huv : v = u
          · subst huv; simp [hu_slot_x]
          · have hne : itemSlot? w hw x v ≠ some i := fun hv => huv (itemSlot?_injective hw x hv hu_slot_x)
            simp [hne, namedJump, h, huv]
      have hy_eq : heavyStream w hw y s (π i) = namedJump w y u s := by
        unfold heavyStream
        cases h : (y s).item? with
        | none => simp [namedJump, h]
        | some v =>
          by_cases huv : v = u
          · subst huv; simp [hu_slot_y]
          · have hne : itemSlot? w hw y v ≠ some (π i) := fun hv => huv (itemSlot?_injective hw y hv hu_slot_y)
            simp [hne, namedJump, h, huv]
      rw [hx_eq, hy_eq, hnj]
    · -- `i ∉ Cx` and `i ∉ Ax` and `π i ∉ Ay` (and `π i ∉ Cy` since `i ∉ Cx`):
      -- Both `i` in `x` and `π i` in `y` are UNUSED slots → both are `0`!
      have hi_unused_x : ∀ u : U, itemSlot? w hw x u ≠ some i := by
        intro u hu
        have hge := (itemSlot?_isSome_iff hw x u).mp (by simp [hu])
        have hmem : u ∈ heavyX := by
          rcases exists_crossingTime_of_le_activity hw x le_rfl hge with ⟨r, _, hr, _⟩
          exact Finset.mem_filter.mpr ⟨(mem_activeUniverse_iff x u).mpr ⟨r, hr⟩, hge⟩
        by_cases huC : u ∈ C
        · exact hiCx ((hmem_slotSetX Finset.inter_subset_left i).mpr ⟨u, huC, hu⟩)
        · exact hiAx ((hmem_slotSetX Finset.sdiff_subset i).mpr ⟨u, Finset.mem_sdiff.mpr ⟨hmem, huC⟩, hu⟩)
      have hπi_notCy : π i ∉ Cy := by
        intro hCy
        have hsymm : π.symm (π i) ∈ Cx := by
          have : π.symm (π i) = (eC.symm ⟨π i, hCy⟩).1 := by
            change bwd (π i) = _; simp only [bwd, hCy, ↓reduceDIte]
          rw [this]; exact (eC.symm ⟨π i, hCy⟩).2
        rw [π.symm_apply_apply] at hsymm
        exact hiCx hsymm
      have hπi_notAy : π i ∉ Ay := fun hAy =>
        hiAy (Finset.mem_image.mpr ⟨π i, hAy, π.symm_apply_apply i⟩)
      have hπi_unused_y : ∀ u : U, itemSlot? w hw y u ≠ some (π i) := by
        intro u hu
        have hge := (itemSlot?_isSome_iff hw y u).mp (by simp [hu])
        have hmem : u ∈ heavyY := by
          rcases exists_crossingTime_of_le_activity hw y le_rfl hge with ⟨r, _, hr, _⟩
          exact Finset.mem_filter.mpr ⟨(mem_activeUniverse_iff y u).mpr ⟨r, hr⟩, hge⟩
        by_cases huC : u ∈ C
        · exact hπi_notCy ((hmem_slotSetY Finset.inter_subset_right (π i)).mpr ⟨u, huC, hu⟩)
        · exact hπi_notAy ((hmem_slotSetY Finset.sdiff_subset (π i)).mpr ⟨u, Finset.mem_sdiff.mpr ⟨hmem, huC⟩, hu⟩)
      have hx0 : heavyStream w hw x s i = 0 := by
        unfold heavyStream; cases (x s).item? with | none => rfl | some v => simp [hi_unused_x v]
      have hy0 : heavyStream w hw y s (π i) = 0 := by
        unfold heavyStream; cases (y s).item? with | none => rfl | some v => simp [hπi_unused_y v]
      rw [hx0, hy0]
  · -- Outside `changedTimes`, `heavyStream x s i = heavyStream y s (π i)` for ALL `i`.
    intro s hs i
    have hnj_all : ∀ u : U, namedJump w x u s = namedJump w y u s := by
      intro u
      by_cases huS : u ∈ S_chg
      · by_contra hne
        exact hs (Finset.mem_biUnion.mpr ⟨u, huS, by simp [hne]⟩)
      · exact (hunchanged_eq u huS).2.1 s
    by_cases hiCx : i ∈ Cx
    · rcases (hmem_slotSetX Finset.inter_subset_left i).mp hiCx with ⟨u, huC, hu_slot_x⟩
      have hu_slot_y : itemSlot? w hw y u = some (π i) := hπ_common huC hu_slot_x
      have hx_eq : heavyStream w hw x s i = namedJump w x u s := by
        unfold heavyStream
        cases h : (x s).item? with
        | none => simp [namedJump, h]
        | some v =>
          by_cases huv : v = u
          · subst huv; simp [hu_slot_x]
          · have hne : itemSlot? w hw x v ≠ some i := fun hv => huv (itemSlot?_injective hw x hv hu_slot_x)
            simp [hne, namedJump, h, huv]
      have hy_eq : heavyStream w hw y s (π i) = namedJump w y u s := by
        unfold heavyStream
        cases h : (y s).item? with
        | none => simp [namedJump, h]
        | some v =>
          by_cases huv : v = u
          · subst huv; simp [hu_slot_y]
          · have hne : itemSlot? w hw y v ≠ some (π i) := fun hv => huv (itemSlot?_injective hw y hv hu_slot_y)
            simp [hne, namedJump, h, huv]
      rw [hx_eq, hy_eq, hnj_all u]
    · -- `i ∉ Cx` and `π i ∉ Cy`: any item assigned to `i` is in `onlyX` (NOT heavy in `y`, so `namedJump y = 0`),
      -- and any item assigned to `π i` is in `onlyY` (NOT heavy in `x`, so `namedJump x = 0`)!
      -- Since `namedJump x = namedJump y` at `s`, BOTH `heavyStream x s i` and `heavyStream y s (π i)` are `0`!
      have hx0 : heavyStream w hw x s i = 0 := by
        unfold heavyStream
        cases h : (x s).item? with
        | none => rfl
        | some u =>
          dsimp only
          split_ifs with hslot
          · have hge := (itemSlot?_isSome_iff hw x u).mp (by simp [hslot])
            have hu_hx : u ∈ heavyX := by
              rcases exists_crossingTime_of_le_activity hw x le_rfl hge with ⟨r, _, hr, _⟩
              exact Finset.mem_filter.mpr ⟨(mem_activeUniverse_iff x u).mpr ⟨r, hr⟩, hge⟩
            have hu_notC : u ∉ C := fun huC =>
              hiCx ((hmem_slotSetX Finset.inter_subset_left i).mpr ⟨u, huC, hslot⟩)
            have hu_notY : prefixActivity y T u < w := by
              by_contra hgeY; push Not at hgeY
              rcases exists_crossingTime_of_le_activity hw y le_rfl hgeY with ⟨r, _, hr, _⟩
              have hu_hy : u ∈ heavyY :=
                Finset.mem_filter.mpr ⟨(mem_activeUniverse_iff y u).mpr ⟨r, hr⟩, hgeY⟩
              exact hu_notC (Finset.mem_inter.mpr ⟨hu_hx, hu_hy⟩)
            rw [hnj_all u]
            unfold namedJump
            have hlt_s : prefixActivity y (s.val + 1) u < w :=
              lt_of_le_of_lt (prefixActivity_mono y s.isLt u) hu_notY
            simp [hlt_s]
          · rfl
      have hπi_notCy : π i ∉ Cy := by
        intro hCy
        have hsymm : π.symm (π i) ∈ Cx := by
          have : π.symm (π i) = (eC.symm ⟨π i, hCy⟩).1 := by
            change bwd (π i) = _; simp only [bwd, hCy, ↓reduceDIte]
          rw [this]; exact (eC.symm ⟨π i, hCy⟩).2
        rw [π.symm_apply_apply] at hsymm
        exact hiCx hsymm
      have hy0 : heavyStream w hw y s (π i) = 0 := by
        unfold heavyStream
        cases h : (y s).item? with
        | none => rfl
        | some u =>
          dsimp only
          split_ifs with hslot
          · have hge := (itemSlot?_isSome_iff hw y u).mp (by simp [hslot])
            have hu_hy : u ∈ heavyY := by
              rcases exists_crossingTime_of_le_activity hw y le_rfl hge with ⟨r, _, hr, _⟩
              exact Finset.mem_filter.mpr ⟨(mem_activeUniverse_iff y u).mpr ⟨r, hr⟩, hge⟩
            have hu_notC : u ∉ C := fun huC =>
              hπi_notCy ((hmem_slotSetY Finset.inter_subset_right (π i)).mpr ⟨u, huC, hslot⟩)
            have hu_notX : prefixActivity x T u < w := by
              by_contra hgeX; push Not at hgeX
              rcases exists_crossingTime_of_le_activity hw x le_rfl hgeX with ⟨r, _, hr, _⟩
              have hu_hx : u ∈ heavyX :=
                Finset.mem_filter.mpr ⟨(mem_activeUniverse_iff x u).mpr ⟨r, hr⟩, hgeX⟩
              exact hu_notC (Finset.mem_inter.mpr ⟨hu_hx, hu_hy⟩)
            rw [← hnj_all u]
            unfold namedJump
            have hlt_s : prefixActivity x (s.val + 1) u < w :=
              lt_of_le_of_lt (prefixActivity_mono x s.isLt u) hu_notX
            simp [hlt_s]
          · rfl
      rw [hx0, hy0]

end ArbitraryUniverseSplit

/-! ### Section 6: Unified Arbitrary-Universe Mechanism, Calibration & Quarter-Power Rate Theorems -/

section CalibrationAndMainTheorems

/-! #### Explicit Parameter Calibration -/

/-- Moment exponent `a = 2 log(1/δ) / ε`. -/
noncomputable def calA (ε δ : ℝ) : ℝ :=
  2 * Real.log (1 / δ) / ε

/-- Per-step log-likelihood ratio scale `λ = min(1/(16 a), √(ε/(128 a K)))`. -/
noncomputable def calLam (ε δ : ℝ) (K : ℕ) : ℝ :=
  min (1 / (16 * calA ε δ)) (Real.sqrt (ε / (128 * calA ε δ * (K : ℝ))))

/-- Simultaneous tail logarithm `L = log(2 T D / β)`. -/
noncomputable def calL (T : ℕ) (β : ℝ) : ℝ :=
  Real.log (2 * (T : ℝ) * (treeDepth T : ℝ) / β)

/-- Learner noise cutoff `h = 8 B L / λ + 1` (`+ 1` ensures `⌊h⌋₊ ≥ 8 B L / λ`). -/
noncomputable def calH (T : ℕ) (lam β : ℝ) : ℝ :=
  8 * (embedB T : ℝ) * calL T β / lam + 1

/-- Light binary-tree noise cutoff `h₀ = 4 L / λ + 1` (`+ 1` ensures `⌊h₀⌋₊ ≥ 4 L / λ`). -/
noncomputable def calH0 (T : ℕ) (lam β : ℝ) : ℝ :=
  4 * calL T β / lam + 1

/-- Fixed-universe per-block cap `M = ⌈n ε⌉₊ + 1`. -/
noncomputable def fixedM (n : ℕ) (ε : ℝ) : ℕ :=
  Nat.ceil ((n : ℝ) * ε) + 1

/-- Fixed-universe discrepancy threshold `A = B √(n / ε)`. -/
noncomputable def fixedA (T n : ℕ) (ε : ℝ) : ℝ :=
  (embedB T : ℝ) * Real.sqrt ((n : ℝ) / ε)

/-- Fixed-universe step size `η = A / (n B²)`. -/
noncomputable def fixedEta (T n : ℕ) (ε : ℝ) : ℝ :=
  fixedA T n ε / ((n : ℝ) * (embedB T : ℝ) ^ 2)

/-- Fixed-universe total charge budget `K = 2 M D`. -/
noncomputable def fixedK (T n : ℕ) (ε : ℝ) : ℕ :=
  2 * fixedM n ε * treeDepth T

/-- Explicit fixed-universe simultaneous error bound `D * (A + 2 * (h + 1))`. -/
noncomputable def fixedErrorBound (T n : ℕ) (ε δ β : ℝ) : ℝ :=
  (treeDepth T : ℝ) *
    (fixedA T n ε + 2 * (calH T (calLam ε δ (fixedK T n ε)) β + 1))

/-- Arbitrary-universe activity threshold `w = ⌈√(T ε)⌉₊`. -/
noncomputable def arbW (T : ℕ) (ε : ℝ) : ℕ :=
  Nat.ceil (Real.sqrt ((T : ℝ) * ε))

/-- Arbitrary-universe reserved slot count `n = ⌊T / w⌋`. -/
noncomputable def arbN (T : ℕ) (ε : ℝ) : ℕ :=
  T / arbW T ε

/-- Arbitrary-universe per-block cap `M = ⌈n ε⌉₊ + 1`. -/
noncomputable def arbM (T : ℕ) (ε : ℝ) : ℕ :=
  fixedM (arbN T ε) ε

/-- Arbitrary-universe total charge budget `K = D * (8 M + 2 (w + 1))`. -/
noncomputable def arbK (T : ℕ) (ε : ℝ) : ℕ :=
  treeDepth T * (8 * arbM T ε + 2 * (arbW T ε + 1))

/-- Explicit arbitrary-universe clipped simultaneous error bound
`min(T, D * (A + 2 * (h + 1) + h₀))`. -/
noncomputable def arbErrorBound (T : ℕ) (ε δ β : ℝ) : ℝ :=
  min (T : ℝ)
    ((treeDepth T : ℝ) *
      (fixedA T (arbN T ε) ε +
        2 * (calH T (calLam ε δ (arbK T ε)) β + 1) +
        calH0 T (calLam ε δ (arbK T ε)) β))

/-! #### Calibration Positivity & Privacy Budget Lemmas -/

lemma half_lt_log_inv_delta {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    (1 : ℝ) / 2 < Real.log (1 / δ) := by
  have hge2 : (2 : ℝ) ≤ 1 / δ := by
    rw [le_div_iff₀ hδ0]; linarith
  have hlog2 : Real.log 2 ≤ Real.log (1 / δ) := Real.log_le_log (by norm_num) hge2
  linarith [Real.log_two_gt_d9]

lemma one_le_calA {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    1 ≤ calA ε δ := by
  unfold calA
  rw [one_le_div hε0]
  have hlog := half_lt_log_inv_delta hδ0 hδ
  linarith

lemma calLam_pos {ε δ : ℝ} {K : ℕ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) (hK : 1 ≤ K) :
    0 < calLam ε δ K := by
  have ha1 : 1 ≤ calA ε δ := one_le_calA hε0 hε1 hδ0 hδ
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  unfold calLam
  exact lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))

lemma calA_mul_calLam_le {ε δ : ℝ} {K : ℕ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    calA ε δ * calLam ε δ K ≤ 1 / 16 := by
  have ha1 : 1 ≤ calA ε δ := one_le_calA hε0 hε1 hδ0 hδ
  have ha_pos : 0 < calA ε δ := by linarith
  calc
    calA ε δ * calLam ε δ K ≤ calA ε δ * (1 / (16 * calA ε δ)) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) ha_pos.le
    _ = 1 / 16 := by field_simp [ha_pos.ne']

lemma cal_privacy_budget_le {ε δ : ℝ} {K : ℕ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) (hK : 1 ≤ K) :
    64 * (calA ε δ) ^ 2 * (calLam ε δ K) ^ 2 * (K : ℝ) - calA ε δ * ε ≤ Real.log δ := by
  have ha1 : 1 ≤ calA ε δ := one_le_calA hε0 hε1 hδ0 hδ
  have ha_pos : 0 < calA ε δ := by linarith
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hlam_pos : 0 < calLam ε δ K := calLam_pos hε0 hε1 hδ0 hδ hK
  have hlam_sq : (calLam ε δ K) ^ 2 ≤ ε / (128 * calA ε δ * (K : ℝ)) := by
    have h1 : calLam ε δ K ≤ Real.sqrt (ε / (128 * calA ε δ * (K : ℝ))) := min_le_right _ _
    calc
      (calLam ε δ K) ^ 2 ≤ (Real.sqrt (ε / (128 * calA ε δ * (K : ℝ)))) ^ 2 :=
        sq_le_sq' (by linarith) h1
      _ = ε / (128 * calA ε δ * (K : ℝ)) := Real.sq_sqrt (by positivity)
  have hterm :
      64 * (calA ε δ) ^ 2 * (calLam ε δ K) ^ 2 * (K : ℝ) ≤ calA ε δ * ε / 2 := by
    calc
      64 * (calA ε δ) ^ 2 * (calLam ε δ K) ^ 2 * (K : ℝ)
        ≤ 64 * (calA ε δ) ^ 2 * (ε / (128 * calA ε δ * (K : ℝ))) * (K : ℝ) := by
          have hnn : 0 ≤ 64 * (calA ε δ) ^ 2 := by positivity
          have h1 := mul_le_mul_of_nonneg_left hlam_sq hnn
          exact mul_le_mul_of_nonneg_right h1 hKpos.le
      _ = calA ε δ * ε / 2 := by field_simp [ha_pos.ne', hKpos.ne']; ring
  have hlog : -(calA ε δ * ε / 2) = Real.log δ := by
    unfold calA
    rw [div_mul_cancel₀ _ hε0.ne', mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
        one_div, Real.log_inv, neg_neg]
  linarith

lemma calL_pos {T : ℕ} (hT : 1 ≤ T) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    0 < calL T β := by
  unfold calL
  refine Real.log_pos ?_
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hD1 : (1 : ℝ) ≤ (treeDepth T : ℝ) := by exact_mod_cast one_le_treeDepth T
  rw [one_lt_div hβ0]
  nlinarith

lemma one_le_arbW {T : ℕ} (hT : 1 ≤ T) {ε : ℝ} (hε0 : 0 < ε) :
    1 ≤ arbW T ε := by
  unfold arbW
  have hpos : 0 < Real.sqrt ((T : ℝ) * ε) := Real.sqrt_pos.mpr (by positivity)
  exact Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have : Real.sqrt ((T : ℝ) * ε) ≤ 0 := by simpa [Nat.ceil_eq_zero] using h0
    linarith)

lemma arbW_le_T {T : ℕ} (hT : 1 ≤ T) {ε : ℝ} (_hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    arbW T ε ≤ T := by
  unfold arbW
  rw [Nat.ceil_le]
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hsq : (T : ℝ) * ε ≤ (T : ℝ) ^ 2 := by nlinarith
  calc
    Real.sqrt ((T : ℝ) * ε) ≤ Real.sqrt ((T : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = (T : ℝ) := Real.sqrt_sq (by positivity)

lemma one_le_arbN {T : ℕ} (hT : 1 ≤ T) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    1 ≤ arbN T ε := by
  unfold arbN
  exact Nat.div_pos (arbW_le_T hT hε0 hε1) (one_le_arbW hT hε0)

lemma one_le_fixedK {T n : ℕ} (_hn : 1 ≤ n) (ε : ℝ) : 1 ≤ fixedK T n ε := by
  unfold fixedK fixedM
  have hD := one_le_treeDepth T
  have : 1 ≤ Nat.ceil ((n : ℝ) * ε) + 1 := by omega
  nlinarith

lemma one_le_arbK {T : ℕ} (ε : ℝ) : 1 ≤ arbK T ε := by
  unfold arbK arbM fixedM
  have hD := one_le_treeDepth T
  nlinarith

/-! #### End-to-End Fixed-Universe Main Theorem & Rate Bound -/

/-- **Fixed-Universe Main Theorem**:
For every horizon `T ≥ 1`, universe size `n ≥ 1`, `0 < ε ≤ 1`, `0 < δ ≤ 1/2`, `0 < β < 1`, and
presence mode (`1_{c>0}` or `1_{c≠0}`), the calibrated nested binary-tree learner is:
1. Online causal (`IsOnline`),
2. Probability-guarded `(ε, δ)`-DP (`DPTheory.ProbApproxDP`) under `FixedSlotReplaceAdj` (and
   already on the full internal transcript before post-processing), and
3. Simultaneously accurate within `fixedErrorBound T n ε δ β` across ALL `t : Fin T` with
   failure probability at most `β` on every bounded-count fixed-universe stream. -/
theorem fixedUniverse_main_theorem {T n : ℕ} (hT : 1 ≤ T) (hn : 1 ≤ n)
    {ε δ β : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2)
    (hβ0 : 0 < β) (hβ1 : β < 1) (mode : PresenceMode) :
    ∃ M_mech : FixedStream n T → Measure (Fin T → ℝ),
      IsOnline M_mech ∧
      DPTheory.ProbApproxDP M_mech FixedSlotReplaceAdj ε δ ∧
      ∀ z : FixedStream n T, FixedStreamBounded z →
        M_mech z {y : Fin T → ℝ |
          ∃ t : Fin T, fixedErrorBound T n ε δ β < |y t - fixedDistinctCount mode z (t.val + 1)|} ≤
          ENNReal.ofReal β := by
  set D := treeDepth T
  set H := embedDim T
  set B := embedB T
  have hD : 1 ≤ D := one_le_treeDepth T
  have hTD : T ≤ 2 ^ (D - 1) := le_pow_treeDepth_sub_one T
  have hH : 1 ≤ H := one_le_embedDim hT
  have hN : 2 * T + 1 ≤ 2 ^ H := two_mul_add_one_le_pow_embedDim T
  have hB : 1 ≤ B := le_trans (by norm_num) (two_le_embedB hT)
  set M := fixedM n ε
  set A := fixedA T n ε
  set η := fixedEta T n ε
  set K := fixedK T n ε
  have hK : 1 ≤ K := one_le_fixedK hn ε
  set a := calA ε δ
  set lam := calLam ε δ K
  have ha : 1 ≤ a := one_le_calA hε0 hε1 hδ0 hδ
  have hlam : 0 < lam := calLam_pos hε0 hε1 hδ0 hδ hK
  have hal : a * lam ≤ 1 / 16 := calA_mul_calLam_le hε0 hε1 hδ0 hδ
  have hcal : 64 * a ^ 2 * lam ^ 2 * ((2 * M * D : ℕ) : ℝ) - a * ε ≤ Real.log δ :=
    cal_privacy_budget_le hε0 hε1 hδ0 hδ hK
  set h := calH T lam β
  set α := lam / ((8 * B : ℕ) : ℝ)
  have hα : 0 < α := div_pos hlam (by exact_mod_cast (show 0 < 8 * B by omega))
  set v := readoutVec T H mode
  have hv_norm : hNorm H v ≤ (B : ℝ) := hNorm_readoutVec_le_B hT hN mode
  have hv_sq : normSq H v ≤ (B : ℝ) ^ 2 := normSq_readoutVec_le_B_sq hT hN mode
  refine ⟨fixedLearnerMech hD v η M α hα (A + h + 1), ?_, ?_, ?_⟩
  · exact fixedLearnerMech_isOnline hD v η M α hα (A + h + 1)
  · have htr := fixedLearnerTranscript_probApproxDP (n := n) hD hH hTD v hB hv_norm η (A + h + 1)
      ha hlam hal hε0.le hδ0 hcal
    exact ⟨fun z => fixedLearnerMech_isProbabilityMeasure hD v η M α hα (A + h + 1) z,
      hε0.le, hδ0.le, htr.2.2.2.postprocess_map (measurable_fixedDecodeOutput T n D)⟩
  · intro z hz
    have hLpos : 0 < calL T β := calL_pos hT hβ0 hβ1
    have hh_nn : 0 ≤ h := by dsimp only [h, calH]; positivity
    have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
    have hM_gt : (n : ℝ) * ε < (M : ℝ) := by
      dsimp only [M, fixedM]; push_cast; linarith [Nat.le_ceil ((n : ℝ) * ε)]
    -- Map bad output event back to bad transcript event.
    unfold fixedLearnerMech
    rw [Measure.map_apply (measurable_fixedDecodeOutput T n D) (by
      -- Measurability of `{y : Fin T → ℝ | ∃ t, ...}` via finite union!
      have heq : {y : Fin T → ℝ |
          ∃ t : Fin T, fixedErrorBound T n ε δ β < |y t - fixedDistinctCount mode z (t.val + 1)|} =
          ⋃ t : Fin T, {y : Fin T → ℝ |
            fixedErrorBound T n ε δ β < |y t - fixedDistinctCount mode z (t.val + 1)|} := by
        ext y; simp
      rw [heq]
      refine MeasurableSet.iUnion fun t => measurableSet_lt measurable_const ?_
      exact continuous_abs.measurable.comp ((measurable_pi_apply t).sub measurable_const))]
    let badStep : (k : ℕ) → (Fin k → Option ℤ) → Option ℤ → Prop := fun k hist o =>
      (stateBeforeStep hD z v η k hist).counter (levelOfSubstep D hD (k % D)) < M ∧
      ¬ isGoodEmission
        (levelDiscrepancy v (stateBeforeStep hD z v η k hist) (levelOfSubstep D hD (k % D))) A h o
    let badTranscript : Set (Fin (T * D) → Option ℤ) :=
      {ω | ∃ k : Fin (T * D), badStep k.val (transcriptPrefix k.val k.isLt.le ω) (ω k)}
    have hsub :
        fixedDecodeOutput T n D ⁻¹' {y : Fin T → ℝ |
          ∃ t : Fin T, fixedErrorBound T n ε δ β < |y t - fixedDistinctCount mode z (t.val + 1)|} ⊆
        badTranscript := by
      intro ω hω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hω
      by_contra hgood
      simp only [badTranscript, Set.mem_ofPred_eq, not_exists, badStep, not_and, not_not] at hgood
      have hacc := learner_good_noise_accuracy hD hH hN hn mode z hz hB_pos hv_sq hε0 rfl rfl hh_nn hM_gt ω hgood
      rcases hω with ⟨t, ht⟩
      have htrue_lo : 0 ≤ fixedDistinctCount mode z (t.val + 1) :=
        Finset.sum_nonneg fun i _ => presence_nonneg mode _
      have htrue_hi : fixedDistinctCount mode z (t.val + 1) ≤ (n : ℝ) := by
        calc
          fixedDistinctCount mode z (t.val + 1)
            ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => presence_le_one mode _
          _ = (n : ℝ) := by simp
      have hclip : |fixedDecodeOutput T n D ω t - fixedDistinctCount mode z (t.val + 1)| ≤
          |(∑ r : Fin D, emissionVal (ω ⟨t.val * D + r.val, by nlinarith [t.isLt, r.isLt]⟩)) -
            fixedDistinctCount mode z (t.val + 1)| :=
        abs_clipReal_sub_le htrue_lo htrue_hi
      have hle : |fixedDecodeOutput T n D ω t - fixedDistinctCount mode z (t.val + 1)| ≤
          fixedErrorBound T n ε δ β := hclip.trans (hacc t)
      linarith
    have hstep_p : ∀ k < T * D, ∀ hist : Fin k → Option ℤ,
        (learnerStepPMF hD v η M α hα (A + h + 1) z k hist).toMeasure {o | badStep k hist o} ≤
          ENNReal.ofReal (β / (2 * (T : ℝ) * (D : ℝ))) := by
      intro k _ hist
      dsimp only [learnerStepPMF, badStep]
      by_cases hcap : (stateBeforeStep hD z v η k hist).counter (levelOfSubstep D hD (k % D)) < M
      · simp only [hcap, ↓reduceIte, true_and]
        have htail := censoredDiscLapPMF_bad_le hα
          (d := levelDiscrepancy v (stateBeforeStep hD z v η k hist) (levelOfSubstep D hD (k % D)))
          (A := A) (h := h) hh_nn
        refine htail.trans (ENNReal.ofReal_le_ofReal ?_)
        -- `α * ⌊h⌋₊ ≥ calL T β`, so `exp(-α * ⌊h⌋₊) ≤ exp(-calL T β) = β / (2 * T * D)`!
        have hfl : 8 * (B : ℝ) * calL T β / lam ≤ (Nat.floor h : ℝ) := by
          have h1 : h - 1 < (Nat.floor h : ℝ) := by linarith [Nat.lt_floor_add_one h]
          have hh_eq : h = 8 * (B : ℝ) * calL T β / lam + 1 := rfl
          linarith
        have hmul : calL T β ≤ α * (Nat.floor h : ℝ) := by
          have h1 : α * (8 * (B : ℝ) * calL T β / lam) = calL T β := by
            dsimp only [α]; push_cast
            have hBne : (B : ℝ) ≠ 0 := hB_pos.ne'
            field_simp [hBne, hlam.ne']
          rw [← h1]
          exact mul_le_mul_of_nonneg_left hfl hα.le
        calc
          Real.exp (-α * (Nat.floor h : ℝ))
            ≤ Real.exp (-(calL T β)) := Real.exp_le_exp.mpr (by linarith)
          _ = β / (2 * (T : ℝ) * (D : ℝ)) := by
              unfold calL
              rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
      · have hempty : {o : Option ℤ | (stateBeforeStep hD z v η k hist).counter (levelOfSubstep D hD (k % D)) < M ∧
            ¬ isGoodEmission (levelDiscrepancy v (stateBeforeStep hD z v η k hist) (levelOfSubstep D hD (k % D))) A h o} = ∅ := by
          ext o; simp [hcap]
        rw [hempty, measure_empty]; exact zero_le
    have hunion := adaptivePMF_union_bound (learnerStepPMF hD v η M α hα (A + h + 1) z) badStep (T * D) hstep_p
    refine (measure_mono hsub).trans (hunion.trans ?_)
    have hTD_pos : (0 : ℝ) < (T : ℝ) * (D : ℝ) := by
      have : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
      have : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
      positivity
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    push_cast
    have heq : (T : ℝ) * (D : ℝ) * (β / (2 * (T : ℝ) * (D : ℝ))) = β / 2 := by
      field_simp [hTD_pos.ne']
    rw [heq]
    linarith

/-- Explicit closed-form `Õ(√(n / ε) + 1 / ε)` rate bound for `fixedErrorBound`. -/
theorem fixedErrorBound_rate {T n : ℕ} (hT : 1 ≤ T) (hn : 1 ≤ n)
    {ε δ β : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2)
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    fixedErrorBound T n ε δ β ≤
      2000 * (treeDepth T : ℝ) * Real.sqrt (treeDepth T : ℝ) * (embedB T : ℝ) *
        (calL T β + 1) * Real.log (1 / δ) * (Real.sqrt ((n : ℝ) / ε) + 1 / ε) := by
  set D := treeDepth T
  set B := embedB T
  set s := Real.log (1 / δ)
  set L := calL T β
  set K := fixedK T n ε
  set lam := calLam ε δ K
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast one_le_treeDepth T
  have hB2 : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast two_le_embedB hT
  have hs : (1 : ℝ) / 2 < s := half_lt_log_inv_delta hδ0 hδ
  have hL : 0 < L := calL_pos hT hβ0 hβ1
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hK1 : 1 ≤ K := one_le_fixedK hn ε
  have hlam_pos : 0 < lam := calLam_pos hε0 hε1 hδ0 hδ hK1
  have hsqrtD1 : 1 ≤ Real.sqrt (D : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  -- Bound `1 / lam ≤ 64 * s * √D * (√(n / ε) + 1 / ε)`.
  have hinv_lam : 1 / lam ≤ 64 * s * Real.sqrt (D : ℝ) * (Real.sqrt ((n : ℝ) / ε) + 1 / ε) := by
    have hmax : 1 / lam = max (16 * calA ε δ) (Real.sqrt (128 * calA ε δ * (K : ℝ) / ε)) := by
      unfold lam calLam
      have hca_pos : 0 < calA ε δ := lt_of_lt_of_le zero_lt_one (one_le_calA hε0 hε1 hδ0 hδ)
      have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
      have ha_pos : 0 < 1 / (16 * calA ε δ) := by positivity
      have hb_pos : 0 < Real.sqrt (ε / (128 * calA ε δ * (K : ℝ))) :=
        Real.sqrt_pos.mpr (by positivity)
      have hmin : 1 / min (1 / (16 * calA ε δ)) (Real.sqrt (ε / (128 * calA ε δ * (K : ℝ)))) =
          max (1 / (1 / (16 * calA ε δ))) (1 / Real.sqrt (ε / (128 * calA ε δ * (K : ℝ)))) := by
        rcases le_total (1 / (16 * calA ε δ)) (Real.sqrt (ε / (128 * calA ε δ * (K : ℝ)))) with hle | hle
        · rw [min_eq_left hle, max_eq_left (one_div_le_one_div_of_le ha_pos hle)]
        · rw [min_eq_right hle, max_eq_right (one_div_le_one_div_of_le hb_pos hle)]
      rw [hmin, one_div_one_div, one_div, ← Real.sqrt_inv, inv_div]
    rw [hmax]
    refine max_le ?_ ?_
    · -- `16 * calA = 32 * s / ε ≤ 64 * s * √D * (√(n/ε) + 1/ε)`
      have h1 : 16 * calA ε δ = 32 * s * (1 / ε) := by unfold calA; ring
      rw [h1]
      have h1e : 0 < 1 / ε := by positivity
      have ha1 : 32 * s * (1 / ε) ≤ 64 * s * (1 / ε) := by nlinarith
      have ha2 : 64 * s * (1 / ε) ≤ 64 * s * Real.sqrt (D : ℝ) * (1 / ε) := by
        have hnn : 0 ≤ 64 * s * (1 / ε) := by positivity
        nlinarith
      have ha3 : 64 * s * Real.sqrt (D : ℝ) * (1 / ε) ≤
          64 * s * Real.sqrt (D : ℝ) * (Real.sqrt ((n : ℝ) / ε) + 1 / ε) :=
        mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg ((n : ℝ) / ε)]) (by positivity)
      linarith
    · -- `√(128 * calA * K / ε) ≤ 64 * s * √D * (√(n/ε) + 1/ε)`
      have hK_le : (K : ℝ) ≤ 4 * (D : ℝ) * ((n : ℝ) * ε + 1) := by
        change ((2 * (Nat.ceil ((n : ℝ) * ε) + 1) * D : ℕ) : ℝ) ≤ 4 * (D : ℝ) * ((n : ℝ) * ε + 1)
        push_cast
        have hceil : (Nat.ceil ((n : ℝ) * ε) : ℝ) < (n : ℝ) * ε + 1 :=
          Nat.ceil_lt_add_one (by positivity)
        have hne_nn : 0 ≤ (n : ℝ) * ε := by positivity
        nlinarith
      have hinside :
          128 * calA ε δ * (K : ℝ) / ε ≤
            (64 * s * Real.sqrt (D : ℝ) * (Real.sqrt ((n : ℝ) / ε) + 1 / ε)) ^ 2 := by
        have hcalA : 128 * calA ε δ / ε = 256 * s / ε ^ 2 := by
          unfold calA; field_simp [hε0.ne']; ring
        have hstep1 : 128 * calA ε δ * (K : ℝ) / ε ≤ 1024 * s * (D : ℝ) * ((n : ℝ) * ε + 1) / ε ^ 2 := by
          have : 128 * calA ε δ * (K : ℝ) / ε = (128 * calA ε δ / ε) * (K : ℝ) := by ring
          rw [this, hcalA]
          have h1 := mul_le_mul_of_nonneg_left hK_le (by positivity : 0 ≤ 256 * s / ε ^ 2)
          exact h1.trans_eq (by ring)
        have hsum_sq :
            ((n : ℝ) * ε + 1) / ε ^ 2 ≤ (Real.sqrt ((n : ℝ) / ε) + 1 / ε) ^ 2 := by
          rw [add_sq, Real.sq_sqrt (by positivity)]
          have hcross : 0 ≤ 2 * Real.sqrt ((n : ℝ) / ε) * (1 / ε) := by positivity
          have heq : ((n : ℝ) * ε + 1) / ε ^ 2 = (n : ℝ) / ε + (1 / ε) ^ 2 := by
            field_simp [hε0.ne']
          linarith
        have hs_sq : s ≤ 2 * s ^ 2 := by nlinarith
        have hrhs :
            (64 * s * Real.sqrt (D : ℝ) * (Real.sqrt ((n : ℝ) / ε) + 1 / ε)) ^ 2 =
              4096 * s ^ 2 * (D : ℝ) * (Real.sqrt ((n : ℝ) / ε) + 1 / ε) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by linarith)]; ring
        rw [hrhs]
        have h1 : 1024 * s * (D : ℝ) * (((n : ℝ) * ε + 1) / ε ^ 2) ≤
            1024 * (2 * s ^ 2) * (D : ℝ) * (Real.sqrt ((n : ℝ) / ε) + 1 / ε) ^ 2 := by
          have ha : 0 ≤ 1024 * s * (D : ℝ) := by positivity
          have hb : 1024 * s * (D : ℝ) ≤ 1024 * (2 * s ^ 2) * (D : ℝ) := by nlinarith
          calc
            1024 * s * (D : ℝ) * (((n : ℝ) * ε + 1) / ε ^ 2)
              ≤ 1024 * s * (D : ℝ) * (Real.sqrt ((n : ℝ) / ε) + 1 / ε) ^ 2 :=
                mul_le_mul_of_nonneg_left hsum_sq ha
            _ ≤ 1024 * (2 * s ^ 2) * (D : ℝ) * (Real.sqrt ((n : ℝ) / ε) + 1 / ε) ^ 2 :=
                mul_le_mul_of_nonneg_right hb (sq_nonneg _)
        have h2 : 1024 * s * (D : ℝ) * ((n : ℝ) * ε + 1) / ε ^ 2 =
            1024 * s * (D : ℝ) * (((n : ℝ) * ε + 1) / ε ^ 2) := by ring
        rw [h2] at hstep1
        nlinarith [sq_nonneg (Real.sqrt ((n : ℝ) / ε) + 1 / ε)]
      exact (Real.sqrt_le_sqrt hinside).trans_eq (Real.sqrt_sq (by positivity))
  -- Assemble `fixedErrorBound = D * (A + 2 * (h + 1))`.
  unfold fixedErrorBound fixedA calH
  set R : ℝ := Real.sqrt ((n : ℝ) / ε) + 1 / ε
  have hR_ge : 1 ≤ R := by
    dsimp only [R]
    have h1e : 1 ≤ 1 / ε := (one_le_div hε0).mpr hε1
    linarith [Real.sqrt_nonneg ((n : ℝ) / ε)]
  have h1 : (B : ℝ) * Real.sqrt ((n : ℝ) / ε) ≤ (B : ℝ) * R := by
    have : Real.sqrt ((n : ℝ) / ε) ≤ R := by dsimp only [R]; linarith [show 0 < 1 / ε by positivity]
    nlinarith
  have h2 : 2 * (8 * (B : ℝ) * L / lam + 1 + 1) = 16 * (B : ℝ) * L * (1 / lam) + 4 := by ring
  rw [h2]
  have h3 : 16 * (B : ℝ) * L * (1 / lam) ≤ 1024 * Real.sqrt (D : ℝ) * (B : ℝ) * (L + 1) * s * R := by
    have hmul := mul_le_mul_of_nonneg_left hinv_lam (by positivity : 0 ≤ 16 * (B : ℝ) * L)
    have hcoeff : 0 ≤ 1024 * Real.sqrt (D : ℝ) * (B : ℝ) * s * R := by positivity
    have hLle : 1024 * Real.sqrt (D : ℝ) * (B : ℝ) * L * s * R ≤
        1024 * Real.sqrt (D : ℝ) * (B : ℝ) * (L + 1) * s * R := by nlinarith
    linarith
  have h4 : (B : ℝ) * R + 4 ≤ 16 * Real.sqrt (D : ℝ) * (B : ℝ) * (L + 1) * s * R := by
    have h2s : 1 ≤ 2 * s := by linarith
    have hDL : 1 ≤ Real.sqrt (D : ℝ) * (L + 1) := by nlinarith
    have hprod1 : 1 ≤ 2 * Real.sqrt (D : ℝ) * (L + 1) * s := by nlinarith
    have hBR_nn : 0 ≤ (B : ℝ) * R := by positivity
    have hBLs : (B : ℝ) * R ≤ 2 * Real.sqrt (D : ℝ) * (B : ℝ) * (L + 1) * s * R := by
      have := mul_le_mul_of_nonneg_right hprod1 hBR_nn
      linarith
    have hBR2 : 2 ≤ (B : ℝ) * R := by nlinarith
    have h4le : (4 : ℝ) ≤ 4 * Real.sqrt (D : ℝ) * (B : ℝ) * (L + 1) * s * R := by
      have : 1 ≤ Real.sqrt (D : ℝ) * (B : ℝ) * (L + 1) * s * R := by nlinarith
      linarith
    linarith
  have hinner_tot :
      (B : ℝ) * Real.sqrt ((n : ℝ) / ε) + (16 * (B : ℝ) * L * (1 / lam) + 4) ≤
        2000 * Real.sqrt (D : ℝ) * (B : ℝ) * (L + 1) * s * R := by
    nlinarith
  have hmulD := mul_le_mul_of_nonneg_left hinner_tot (by linarith : (0 : ℝ) ≤ (D : ℝ))
  linarith

/-! #### Unified Arbitrary-Universe Transcript Mechanism (Light Binary Tree + Heavy Learner) -/

/-- Step kernel for the light binary tree (`T * D` steps: step `k` handles time `t = k / D` and
scale `j = k % D`, emitting `some (lightNodeVal + Z)` when `2^j ∣ (t + 1)` and `PMF.pure none` otherwise). -/
noncomputable def lightStepPMF {U : Type*} [DecidableEq U] {T D : ℕ} (hD : 1 ≤ D)
    (w : ℕ) (mode : PresenceMode) (α0 : ℝ) (hα0 : 0 < α0)
    (x : TurnstileStream U T) (k : ℕ) (_hist : Fin k → Option ℤ) : PMF (Option ℤ) :=
  if ht : k / D < T then
    let t : Fin T := ⟨k / D, ht⟩
    let j : Fin D := ⟨k % D, Nat.mod_lt k (by omega)⟩
    if 2 ^ j.val ∣ (t.val + 1) then
      someDiscLapPMF α0 hα0 (lightNodeVal w mode x t j)
    else PMF.pure none
  else PMF.pure none

/-- Extract the learner-phase suffix from a combined history of length `k ≥ T * D`. -/
def dropPrefix {Ω : Type*} (m k : ℕ) (h : m ≤ k) (hist : Fin k → Ω) : Fin (k - m) → Ω :=
  fun i => hist ⟨m + i.val, by omega⟩

/-- Combined `2 * T * D`-step kernel: first `T * D` steps emit the light binary-tree nodes,
next `T * D` steps run the fixed-universe nested learner on `heavyStream w hw x`. -/
noncomputable def combinedStepPMF {U : Type*} [DecidableEq U] {T H D : ℕ} (hD : 1 ≤ D)
    (w : ℕ) (hw : 1 ≤ w) (mode : PresenceMode) (v : HilbVec H) (η : ℝ) (M : ℕ)
    (α0 : ℝ) (hα0 : 0 < α0) (α : ℝ) (hα : 0 < α) (τ : ℝ)
    (x : TurnstileStream U T) (k : ℕ) (hist : Fin k → Option ℤ) : PMF (Option ℤ) :=
  if hk : k < T * D then
    lightStepPMF hD w mode α0 hα0 x k hist
  else
    learnerStepPMF hD v η M α hα τ (heavyStream w hw x) (k - T * D)
      (dropPrefix (T * D) k (not_lt.mp hk) hist)

/-- Full combined transcript `PMF` of length `T * D + T * D`. -/
noncomputable def arbTranscriptPMF {U : Type*} [DecidableEq U] {T H D : ℕ} (hD : 1 ≤ D)
    (w : ℕ) (hw : 1 ≤ w) (mode : PresenceMode) (v : HilbVec H) (η : ℝ) (M : ℕ)
    (α0 : ℝ) (hα0 : 0 < α0) (α : ℝ) (hα : 0 < α) (τ : ℝ)
    (x : TurnstileStream U T) : PMF (Fin (T * D + T * D) → Option ℤ) :=
  adaptivePMF (combinedStepPMF hD w hw mode v η M α0 hα0 α hα τ x) (T * D + T * D)

/-- Concatenate two transcripts `ωL : Fin m → Ω` and `ωH : Fin r → Ω`. -/
def concatFin {Ω : Type*} {m r : ℕ} (ωL : Fin m → Ω) (ωH : Fin r → Ω) : Fin (m + r) → Ω :=
  fun i => if h : i.val < m then ωL ⟨i.val, h⟩ else ωH ⟨i.val - m, by omega⟩

/-- Product factorization of concatenated `adaptivePMF`: when the second phase only reads the
suffix `dropPrefix m`, the joint `adaptivePMF` is the independent product of both phases! -/
lemma adaptivePMF_concat_prod
    (step₁ step₂ : (k : ℕ) → (Fin k → Option ℤ) → PMF (Option ℤ)) (m r : ℕ) :
    adaptivePMF (fun k hist =>
        if hk : k < m then step₁ k hist
        else step₂ (k - m) (dropPrefix m k (not_lt.mp hk) hist)) (m + r) =
      (adaptivePMF step₁ m).bind fun ωL =>
        (adaptivePMF step₂ r).map (concatFin ωL) := by
  let stepC : (k : ℕ) → (Fin k → Option ℤ) → PMF (Option ℤ) := fun k hist =>
    if hk : k < m then step₁ k hist
    else step₂ (k - m) (dropPrefix m k (not_lt.mp hk) hist)
  induction r with
  | zero =>
    have h1 : adaptivePMF stepC m = adaptivePMF step₁ m := by
      have h := adaptivePMF_prefix_eq (step₁ := stepC) (step₂ := step₁) (k₀ := m) (m := m) le_rfl
        (fun k hk => by ext hist o; simp [stepC, hk])
      simpa [adaptivePMF_map_prefix] using h
    change adaptivePMF stepC m = _
    rw [h1]
    have hce : ∀ ωL : Fin m → Option ℤ, concatFin ωL Fin.elim0 = ωL := by
      intro ωL; ext i; simp [concatFin]
    have hstep0 : ∀ ωL : Fin m → Option ℤ,
        (adaptivePMF step₂ 0).map (concatFin ωL) = PMF.pure ωL := by
      intro ωL
      change (PMF.pure Fin.elim0).map (concatFin ωL) = PMF.pure ωL
      rw [PMF.map, PMF.pure_bind, Function.comp_apply, hce]
    simp_rw [hstep0]
    exact (PMF.bind_pure _).symm
  | succ r ih =>
    have hEq : ∀ {a b : ℕ} (h : a = b) (f : Fin a → Option ℤ),
        step₂ a f = step₂ b (fun i => f ⟨i.val, h ▸ i.isLt⟩) := by
      rintro a _ rfl f; rfl
    have hstep_r : stepC (m + r) = fun hist => step₂ r (fun i => hist ⟨m + i.val, by omega⟩) := by
      ext hist o
      have hnot : ¬ m + r < m := by omega
      dsimp only [stepC]
      rw [dite_eq_right hnot, hEq (Nat.add_sub_cancel_left m r)]
      rfl
    change (adaptivePMF stepC (m + r)).bind (fun hist => (stepC (m + r) hist).map (Fin.snoc (α := fun _ => Option ℤ) hist)) = _
    rw [ih, hstep_r, PMF.bind_bind]
    congr 1
    funext ωL
    change ((adaptivePMF step₂ r).map (concatFin ωL)).bind _ =
      ((adaptivePMF step₂ r).bind (fun hist => (step₂ r hist).map (Fin.snoc (α := fun _ => Option ℤ) hist))).map (concatFin ωL)
    rw [PMF.map_bind, PMF.bind_map]
    congr 1
    funext ωH
    have hdrop : (fun i : Fin r => concatFin ωL ωH ⟨m + i.val, by omega⟩) = ωH := by
      funext i
      simp [concatFin]
    dsimp only [Function.comp_apply]
    rw [hdrop, PMF.map_comp]
    congr 1
    funext y
    funext i
    simp only [Function.comp_apply]
    by_cases hlast : i = Fin.last (m + r)
    · subst hlast
      have hnot : ¬ (m + r) < m := by omega
      have hsub : m + r - m = r := Nat.add_sub_cancel_left m r
      rw [Fin.snoc_last]
      simp only [concatFin, Fin.val_last, hnot, ↓reduceDIte]
      have hfin : (⟨m + r - m, by omega⟩ : Fin (r + 1)) = Fin.last r := Fin.ext hsub
      rw [hfin, Fin.snoc_last]
    · have hlt : i.val < m + r := by
        have := i.isLt
        have hne : i.val ≠ m + r := fun h => hlast (Fin.ext h)
        omega
      have hi_eq : i = (⟨i.val, hlt⟩ : Fin (m + r)).castSucc := Fin.ext rfl
      rw [hi_eq, Fin.snoc_castSucc]
      simp only [concatFin, Fin.val_castSucc]
      by_cases hm : i.val < m
      · simp only [hm, ↓reduceDIte]
      · simp only [hm, ↓reduceDIte]
        have hlt_r : i.val - m < r := by omega
        have hfin : (⟨i.val - m, by omega⟩ : Fin (r + 1)) = (⟨i.val - m, hlt_r⟩ : Fin r).castSucc :=
          Fin.ext rfl
        rw [hfin, Fin.snoc_castSucc]

/-- Product-level support projection: if `ω` is in the support of `arbTranscriptPMF`, then its
learner suffix `dropPrefix (T * D)` is in the support of `fixedLearnerTranscriptPMF`! -/
lemma arbTranscriptPMF_learner_support {U : Type*} [DecidableEq U] {T H D : ℕ} (hD : 1 ≤ D)
    (w : ℕ) (hw : 1 ≤ w) (mode : PresenceMode) (v : HilbVec H) (η : ℝ) (M : ℕ)
    (α0 : ℝ) (hα0 : 0 < α0) (α : ℝ) (hα : 0 < α) (τ : ℝ)
    (x : TurnstileStream U T) (ω : Fin (T * D + T * D) → Option ℤ)
    (hsupp : arbTranscriptPMF hD w hw mode v η M α0 hα0 α hα τ x ω ≠ 0) :
    fixedLearnerTranscriptPMF hD v η M α hα τ (heavyStream w hw x)
      (fun i => ω ⟨T * D + i.val, by omega⟩) ≠ 0 := by
  unfold arbTranscriptPMF combinedStepPMF at hsupp
  rw [adaptivePMF_concat_prod] at hsupp
  rw [PMF.bind_apply] at hsupp
  intro hzero
  apply hsupp
  refine (tsum_congr fun ωL => ?_).trans tsum_zero
  have hmap0 : ((fixedLearnerTranscriptPMF hD v η M α hα τ (heavyStream w hw x)).map (concatFin ωL)) ω = 0 := by
    rw [PMF.map_apply]
    refine (tsum_congr fun ωH => ?_).trans tsum_zero
    split_ifs with heq
    · have hωH : ωH = fun i => ω ⟨T * D + i.val, by omega⟩ := by
        funext i
        have hval := congrFun heq ⟨T * D + i.val, by omega⟩
        have hnot : ¬ T * D + i.val < T * D := by omega
        simp only [concatFin, hnot, ↓reduceDIte, Nat.add_sub_cancel_left] at hval
        exact hval.symm
      rw [hωH]; exact hzero
    · rfl
  change _ * ((fixedLearnerTranscriptPMF hD v η M α hα τ (heavyStream w hw x)).map (concatFin ωL)) ω = 0
  rw [hmap0, mul_zero]

/-- Online output decoder for the arbitrary-universe mechanism: at time `t : Fin T`, sums the
at-most-`D` completed dyadic light nodes covering `(0, t + 1]` plus the `D` learner emissions at
time `t`, and clips to `[0, T]`. -/
def arbDecodeOutput {T D : ℕ} (hD : 1 ≤ D) (hTD : T ≤ 2 ^ (D - 1))
    (ω : Fin (T * D + T * D) → Option ℤ) : Fin T → ℝ :=
  fun t =>
    let lightEst : ℝ :=
      ((lightPrefixNodes hD hTD t).map fun p =>
        emissionVal (ω ⟨p.1.val * D + p.2.val, by nlinarith [p.1.isLt, p.2.isLt]⟩)).sum
    let heavyEst : ℝ :=
      ∑ r : Fin D, emissionVal (ω ⟨T * D + (t.val * D + r.val), by nlinarith [t.isLt, r.isLt]⟩)
    clipReal 0 (T : ℝ) (lightEst + heavyEst)

lemma measurable_arbDecodeOutput {T D : ℕ} (hD : 1 ≤ D) (hTD : T ≤ 2 ^ (D - 1)) :
    Measurable (arbDecodeOutput hD hTD) :=
  Measurable.of_discrete

/-- The arbitrary-universe continual count-distinct mechanism (`Measure (Fin T → ℝ)`). -/
noncomputable def arbMech {U : Type*} [DecidableEq U] {T H D : ℕ}
    (hD : 1 ≤ D) (hTD : T ≤ 2 ^ (D - 1))
    (w : ℕ) (hw : 1 ≤ w) (mode : PresenceMode) (v : HilbVec H) (η : ℝ) (M : ℕ)
    (α0 : ℝ) (hα0 : 0 < α0) (α : ℝ) (hα : 0 < α) (τ : ℝ)
    (x : TurnstileStream U T) : Measure (Fin T → ℝ) :=
  (arbTranscriptPMF hD w hw mode v η M α0 hα0 α hα τ x).toMeasure.map (arbDecodeOutput hD hTD)

lemma arbMech_isProbabilityMeasure {U : Type*} [DecidableEq U] {T H D : ℕ}
    (hD : 1 ≤ D) (hTD : T ≤ 2 ^ (D - 1))
    (w : ℕ) (hw : 1 ≤ w) (mode : PresenceMode) (v : HilbVec H) (η : ℝ) (M : ℕ)
    (α0 : ℝ) (hα0 : 0 < α0) (α : ℝ) (hα : 0 < α) (τ : ℝ)
    (x : TurnstileStream U T) :
    IsProbabilityMeasure (arbMech hD hTD w hw mode v η M α0 hα0 α hα τ x) :=
  ⟨by
    unfold arbMech
    rw [Measure.map_apply (measurable_arbDecodeOutput hD hTD) MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩

/-- **Online Causality (`IsOnline`) of `arbMech`**: for every prefix `k ≤ T`, the joint
distribution of the first `k` outputs depends ONLY on `x 0, ..., x (k - 1)`. -/
theorem arbMech_isOnline {U : Type*} [DecidableEq U] {T H D : ℕ}
    (hD : 1 ≤ D) (hTD : T ≤ 2 ^ (D - 1))
    (w : ℕ) (hw : 1 ≤ w) (mode : PresenceMode) (v : HilbVec H) (η : ℝ) (M : ℕ)
    (α0 : ℝ) (hα0 : 0 < α0) (α : ℝ) (hα : 0 < α) (τ : ℝ) :
    IsOnline (arbMech (U := U) (T := T) (H := H) (D := D) hD hTD w hw mode v η M α0 hα0 α hα τ) := by
  intro k hk x y hpre
  have hkD : k * D ≤ T * D := Nat.mul_le_mul_right D hk
  -- Factor `prefixProj k hk ∘ arbDecodeOutput` through `(lightPrefix (k*D), learnerPrefix (k*D))`!
  let projPair : (Fin (T * D + T * D) → Option ℤ) → (Fin (k * D) → Option ℤ) × (Fin (k * D) → Option ℤ) :=
    fun ω => (fun i => ω ⟨i.val, by omega⟩, fun i => ω ⟨T * D + i.val, by omega⟩)
  let decodePair : (Fin (k * D) → Option ℤ) × (Fin (k * D) → Option ℤ) → (Fin k → ℝ) :=
    fun pq t =>
      let tT : Fin T := ⟨t.val, Nat.lt_of_lt_of_le t.isLt hk⟩
      let lightEst : ℝ :=
        ((lightPrefixNodes hD hTD tT).attach.map fun ⟨p, hp⟩ =>
          have hple := (lightPrefixNodes_mem_spec hD hTD tT hp).1
          emissionVal (pq.1 ⟨p.1.val * D + p.2.val, by
            have : p.1.val < k := lt_of_le_of_lt hple t.isLt
            nlinarith [p.2.isLt]⟩)).sum
      let heavyEst : ℝ :=
        ∑ r : Fin D, emissionVal (pq.2 ⟨t.val * D + r.val, by nlinarith [t.isLt, r.isLt]⟩)
      clipReal 0 (T : ℝ) (lightEst + heavyEst)
  have hfact : prefixProj k hk ∘ arbDecodeOutput hD hTD = decodePair ∘ projPair := by
    ext ω t
    simp only [Function.comp_apply, prefixProj, arbDecodeOutput, decodePair, projPair]
    congr 2
    rw [List.map_attach_eq_pmap]
    congr 1
    refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    simp
  unfold arbMech
  rw [Measure.map_map (measurable_prefixProj k hk) (measurable_arbDecodeOutput hD hTD),
      Measure.map_map (measurable_prefixProj k hk) (measurable_arbDecodeOutput hD hTD),
      hfact]
  rw [← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
      ← Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  congr 1
  rw [← DPTheory.pmf_map_toMeasure, ← DPTheory.pmf_map_toMeasure]
  congr 1
  -- By `adaptivePMF_concat_prod`, `projPair` pushes `arbTranscriptPMF` to the product of
  -- `(lightTranscriptPMF).map (transcriptPrefix (k*D))` and `(learnerTranscriptPMF).map (transcriptPrefix (k*D))`!
  have hproj_eq : ∀ z : TurnstileStream U T,
      (arbTranscriptPMF hD w hw mode v η M α0 hα0 α hα τ z).map projPair =
      ((adaptivePMF (lightStepPMF hD w mode α0 hα0 z) (T * D)).map (transcriptPrefix (k * D) hkD)).bind fun pL =>
      ((fixedLearnerTranscriptPMF hD v η M α hα τ (heavyStream w hw z)).map (transcriptPrefix (k * D) hkD)).map
        fun pH => (pL, pH) := by
    intro z
    unfold arbTranscriptPMF combinedStepPMF fixedLearnerTranscriptPMF
    rw [adaptivePMF_concat_prod, PMF.map_bind, PMF.bind_map]
    congr 1; funext ωL
    dsimp only [Function.comp_apply]
    rw [PMF.map_comp, PMF.map_comp]
    congr 1; funext ωH
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · simp [projPair, concatFin, transcriptPrefix, lt_of_lt_of_le i.isLt hkD]
    · simp [projPair, concatFin, transcriptPrefix]
  rw [hproj_eq x, hproj_eq y]
  have hL_eq :
      (adaptivePMF (lightStepPMF hD w mode α0 hα0 x) (T * D)).map (transcriptPrefix (k * D) hkD) =
      (adaptivePMF (lightStepPMF hD w mode α0 hα0 y) (T * D)).map (transcriptPrefix (k * D) hkD) := by
    refine adaptivePMF_prefix_eq hkD fun stepIdx hstep => ?_
    ext hist o
    unfold lightStepPMF
    have hlt_k : stepIdx / D < k := (Nat.div_lt_iff_lt_mul (by omega : 0 < D)).mpr hstep
    have hlt_T : stepIdx / D < T := lt_of_lt_of_le hlt_k hk
    simp only [hlt_T, ↓reduceDIte]
    have hnv := lightNodeVal_causal w mode (t := ⟨stepIdx / D, hlt_T⟩)
      (fun r hr => hpre r (lt_of_le_of_lt hr hlt_k)) ⟨stepIdx % D, Nat.mod_lt stepIdx (by omega)⟩
    rw [hnv]
  have hH_eq :
      (fixedLearnerTranscriptPMF hD v η M α hα τ (heavyStream w hw x)).map (transcriptPrefix (k * D) hkD) =
      (fixedLearnerTranscriptPMF hD v η M α hα τ (heavyStream w hw y)).map (transcriptPrefix (k * D) hkD) := by
    refine adaptivePMF_prefix_eq hkD fun stepIdx hstep => ?_
    ext hist o
    unfold learnerStepPMF
    have hlt_k : stepIdx / D < k := (Nat.div_lt_iff_lt_mul (by omega : 0 < D)).mpr hstep
    have hstep_lt : stepIdx < T * D := lt_of_lt_of_le hstep hkD
    have hc_eq := stateBeforeStep_counter_indep hD (heavyStream w hw x) (heavyStream w hw y) v η stepIdx hist
    have hd_eq :
        levelDiscrepancy v (stateBeforeStep hD (heavyStream w hw x) v η stepIdx hist)
          (levelOfSubstep D hD (stepIdx % D)) =
        levelDiscrepancy v (stateBeforeStep hD (heavyStream w hw y) v η stepIdx hist)
          (levelOfSubstep D hD (stepIdx % D)) :=
      levelDiscrepancy_eq_of_parentBlock_eq hD (heavyStream w hw x) (heavyStream w hw y)
        (Equiv.refl _) v η hstep_lt hist _ fun i s _ hs_hi => by
          have hs_lt : s.val < k := by omega
          exact congrFun (heavyStream_causal hw (fun r hr => hpre r (by omega))) i
    dsimp only
    rw [hc_eq, hd_eq]
  rw [hL_eq, hH_eq]

/-- **Full-Transcript `(ε, δ)`-ProbApproxDP of the Arbitrary-Universe Mechanism** under
`EventReplaceAdj` (single-event arbitrary replacement, including sign flips and add/remove). -/
theorem arbTranscript_probApproxDP {U : Type*} [DecidableEq U] {T H D M : ℕ}
    (hD : 1 ≤ D) (hH : 1 ≤ H) (hTD : T ≤ 2 ^ (D - 1))
    (w : ℕ) (hw : 1 ≤ w) (mode : PresenceMode)
    (v : HilbVec H) {B : ℕ} (hB : 1 ≤ B) (hv : hNorm H v ≤ (B : ℝ)) (η τ : ℝ)
    {a lam ε δ : ℝ}
    (ha : 1 ≤ a) (hlam : 0 < lam) (hal : a * lam ≤ 1 / 16)
    (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hcal : 64 * a ^ 2 * lam ^ 2 * ((D * (8 * M + 2 * (w + 1)) : ℕ) : ℝ) - a * ε ≤ Real.log δ) :
    let α0 := lam / 4
    let hα0 : 0 < α0 := by positivity
    let α := lam / ((8 * B : ℕ) : ℝ)
    let hα : 0 < α := div_pos hlam (by exact_mod_cast (show 0 < 8 * B by omega))
    DPTheory.ProbApproxDP
      (fun x : TurnstileStream U T =>
        (arbTranscriptPMF hD w hw mode v η M α0 hα0 α hα τ x).toMeasure)
      EventReplaceAdj ε δ := by
  intro α0 hα0 α hα
  refine ⟨fun _ => inferInstance, hε, hδ.le, ?_⟩
  intro x y hadj
  rw [eventReplaceAdj_iff_eq_or_exists] at hadj
  rcases hadj with rfl | ⟨tStar, htStar⟩
  · exact DPTheory.EpsDeltaClose.refl _ hε
  -- Obtain global slot-permutation matching `(π, badSlots (≤ 2), changedTimes (≤ 4))`!
  obtain ⟨π, badSlots, changedTimes, hbad_card, hchg_card, hgood_slots, hgood_times⟩ :=
    exists_slot_perm_matching hw htStar
  -- Predictable mark on the combined `2 * T * D`-step transcript:
  -- * On light steps `k < T * D`: marked iff `lightNodeVal x (k/D) (k%D) ≠ lightNodeVal y (k/D) (k%D)`
  -- * On learner steps `k ≥ T * D`: marked iff parent block of `(k - T*D)` contains some `s ∈ changedTimes`.
  let markL : (k : ℕ) → Bool := fun k =>
    if ht : k / D < T then
      decide (lightNodeVal w mode x ⟨k / D, ht⟩ ⟨k % D, Nat.mod_lt k (by omega)⟩ ≠
              lightNodeVal w mode y ⟨k / D, ht⟩ ⟨k % D, Nat.mod_lt k (by omega)⟩)
    else false
  let markH : (k : ℕ) → (Fin k → Option ℤ) → Bool := fun k _ =>
    decide (∃ s ∈ changedTimes,
      parentBlockStart D (levelOfSubstep D hD (k % D)) (k / D) ≤ s.val ∧ s.val ≤ k / D)
  let mark : (k : ℕ) → (Fin k → Option ℤ) → Bool := fun k hist =>
    if hk : k < T * D then markL k
    else markH (k - T * D) (dropPrefix (T * D) k (not_lt.mp hk) hist)
  refine adaptivePMF_epsDeltaClose mark ha hlam.le hal hδ hcal ?_ ?_
  · intro k hk hist
    unfold combinedStepPMF
    by_cases hlt : k < T * D
    · -- Light phase step `k < T * D`
      have hkt : k / D < T := (Nat.div_lt_iff_lt_mul (by omega : 0 < D)).mpr hlt
      simp only [hlt, ↓reduceDIte, mark, markL, hkt, lightStepPMF]
      by_cases hdiff :
          lightNodeVal w mode x ⟨k / D, hkt⟩ ⟨k % D, Nat.mod_lt k (by omega)⟩ ≠
          lightNodeVal w mode y ⟨k / D, hkt⟩ ⟨k % D, Nat.mod_lt k (by omega)⟩
      · simp only [decide_eq_true hdiff, ↓reduceIte]
        split_ifs
        · refine someDiscLapPMF_ratioBounded hα0 (Δ := 4) ?_ ?_
          · have h4 : |lightNodeVal w mode x ⟨k / D, hkt⟩ ⟨k % D, Nat.mod_lt k (by omega)⟩ -
                lightNodeVal w mode y ⟨k / D, hkt⟩ ⟨k % D, Nat.mod_lt k (by omega)⟩| ≤ 4 :=
              abs_lightNodeVal_sub_le_four w mode htStar ⟨k / D, hkt⟩ ⟨k % D, Nat.mod_lt k (by omega)⟩
            exact_mod_cast h4
          · dsimp only [α0]; linarith
        · exact pmfRatioBounded_refl (PMF.pure none) hlam.le
      · push Not at hdiff
        simp only [hdiff, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
    · -- Learner phase step `T * D ≤ k < 2 * T * D`
      have hkH : k - T * D < T * D := by omega
      simp only [hlt, ↓reduceDIte, mark]
      set k' := k - T * D
      set hist' := dropPrefix (T * D) k (not_lt.mp hlt) hist
      dsimp only [learnerStepPMF]
      have hc_eq := stateBeforeStep_counter_indep hD (heavyStream w hw x) (heavyStream w hw y) v η k' hist'
      rw [hc_eq]
      by_cases hmk : markH k' hist' = true
      · change if markH k' hist' = true then _ else _
        simp only [hmk, ↓reduceIte]
        split_ifs
        · refine censoredDiscLapPMF_ratioBounded hα τ (Δ := ((8 * B : ℕ) : ℝ)) ?_ ?_
          · have hdiff :
                |levelDiscrepancy v (stateBeforeStep hD (heavyStream w hw x) v η k' hist')
                    (levelOfSubstep D hD (k' % D)) -
                  levelDiscrepancy v (stateBeforeStep hD (heavyStream w hw y) v η k' hist')
                    (levelOfSubstep D hD (k' % D))| ≤ ((8 * B : ℕ) : ℝ) := by
              have h1 := abs_levelDiscrepancy_sub_le hD hH (heavyStream w hw x) (heavyStream w hw y)
                π v hv η hkH hist' (levelOfSubstep D hD (k' % D)) (badSlots := badSlots) hbad_card
                (fun i hi s _ => hgood_slots i hi s)
              push_cast; linarith
            exact_mod_cast abs_floor_sub_floor_le hdiff
          · dsimp only [α]
            have hpos : ((8 * B : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show 8 * B ≠ 0 by omega)
            rw [div_mul_cancel₀ _ hpos]
        · exact pmfRatioBounded_refl (PMF.pure none) hlam.le
      · change if markH k' hist' = true then _ else _
        simp only [hmk, Bool.false_eq_true, ↓reduceIte]
        have hnot_in : ∀ s ∈ changedTimes,
            ¬ (parentBlockStart D (levelOfSubstep D hD (k' % D)) (k' / D) ≤ s.val ∧ s.val ≤ k' / D) := by
          intro s hs hmem
          apply hmk
          simp [markH]; exact ⟨s, hs, hmem⟩
        have hd_eq :
            levelDiscrepancy v (stateBeforeStep hD (heavyStream w hw x) v η k' hist')
              (levelOfSubstep D hD (k' % D)) =
            levelDiscrepancy v (stateBeforeStep hD (heavyStream w hw y) v η k' hist')
              (levelOfSubstep D hD (k' % D)) :=
          levelDiscrepancy_eq_of_parentBlock_eq hD (heavyStream w hw x) (heavyStream w hw y)
            π v η hkH hist' _ fun i s hs_lo hs_hi =>
              hgood_times s (fun hs => hnot_in s hs ⟨hs_lo, hs_hi⟩) i
        rw [hd_eq]
  · -- Deterministic total charge bound `≤ D * (8 * M + 2 * (w + 1))` on the support!
    intro ω hsupp
    -- Split `totalCharge mark (T * D + T * D) ω` into light half + learner half!
    have hsplit :
        totalCharge mark (T * D + T * D) ω =
          (∑ k : Fin (T * D), if markL k.val && !(ω ⟨k.val, by omega⟩).isNone then 1 else 0) +
          totalCharge markH (T * D) (fun i => ω ⟨T * D + i.val, by omega⟩) := by
      unfold totalCharge
      rw [Fin.sum_univ_add]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => ?_
        have hlt : k.val < T * D := k.isLt
        simp [mark, hlt, Fin.castAdd]; rfl
      · refine Finset.sum_congr rfl fun k _ => ?_
        have hnot : ¬ (T * D + k.val) < T * D := by omega
        have hsub : T * D + k.val - T * D = k.val := Nat.add_sub_cancel_left _ _
        simp only [Fin.natAdd, Fin.val_mk, mark, hnot, ↓reduceDIte]
        congr 1
        simp only [markH, hsub]
    rw [hsplit]
    -- Bound light half by `2 * (w + 1) * D`!
    have hlight_le :
        (∑ k : Fin (T * D), if markL k.val && !(ω ⟨k.val, by omega⟩).isNone then 1 else 0) ≤
          2 * (w + 1) * D := by
      let e : Fin (T * D) ≃ Fin T × Fin D :=
        { toFun := fun k => (⟨k.val / D, (Nat.div_lt_iff_lt_mul (by omega : 0 < D)).mpr k.isLt⟩,
                             ⟨k.val % D, Nat.mod_lt k.val (by omega)⟩)
          invFun := fun p => ⟨p.1.val * D + p.2.val, by nlinarith [p.1.isLt, p.2.isLt]⟩
          left_inv := fun k => Fin.ext (by
            have hdm := Nat.div_add_mod k.val D
            rw [mul_comm] at hdm; exact hdm)
          right_inv := fun p => Prod.ext
            (Fin.ext (by
              show (p.1.val * D + p.2.val) / D = p.1.val
              rw [mul_comm p.1.val D, Nat.mul_add_div (by omega : 0 < D),
                  Nat.div_eq_of_lt p.2.isLt, add_zero]))
            (Fin.ext (by
              show (p.1.val * D + p.2.val) % D = p.2.val
              rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt p.2.isLt])) }
      calc
        (∑ k : Fin (T * D), if markL k.val && !(ω ⟨k.val, by omega⟩).isNone then 1 else 0)
          ≤ ∑ k : Fin (T * D), if markL k.val = true then 1 else 0 := by
              refine Finset.sum_le_sum fun k _ => ?_
              cases markL k.val <;> simp
              split_ifs <;> omega
        _ = ∑ p : Fin T × Fin D,
              if lightNodeVal w mode x p.1 p.2 ≠ lightNodeVal w mode y p.1 p.2 then 1 else 0 := by
              refine Fintype.sum_equiv e _ _ fun k => ?_
              have hkt : k.val / D < T := (Nat.div_lt_iff_lt_mul (by omega : 0 < D)).mpr k.isLt
              simp [markL, hkt, e]
        _ = (Finset.univ.filter fun p : Fin T × Fin D =>
              lightNodeVal w mode x p.1 p.2 ≠ lightNodeVal w mode y p.1 p.2).card := by
              rw [Finset.sum_boole, Nat.cast_id]
        _ ≤ 2 * (w + 1) * D := card_diff_lightNodes_le w mode htStar
    -- Bound learner half by `8 * M * D`!
    have hsupp_H := arbTranscriptPMF_learner_support hD w hw mode v η M α0 hα0 α hα τ x ω hsupp
    have hlearner_le :
        totalCharge markH (T * D) (fun i => ω ⟨T * D + i.val, by omega⟩) ≤ 8 * M * D := by
      have hle := learner_marked_charge_le hD hTD v η M α hα τ (heavyStream w hw x) changedTimes
        (fun i => ω ⟨T * D + i.val, by omega⟩) hsupp_H
      calc
        totalCharge markH (T * D) (fun i => ω ⟨T * D + i.val, by omega⟩)
          ≤ 2 * changedTimes.card * M * D := hle
        _ ≤ 2 * 4 * M * D := by
            have : 2 * changedTimes.card ≤ 2 * 4 := Nat.mul_le_mul_left 2 hchg_card
            exact Nat.mul_le_mul_right D (Nat.mul_le_mul_right M this)
        _ = 8 * M * D := by ring
    have htot : 2 * (w + 1) * D + 8 * M * D = D * (8 * M + 2 * (w + 1)) := by ring
    omega

/-! #### End-to-End Arbitrary-Universe Quarter-Power Main Theorem & Rate Bound -/

/-- **MAIN THEOREM — Continual Turnstile Count-Distinct in $\widetilde{O}(T^{1/4}/\varepsilon^{3/4})$**:
For ANY universe `U` with `[DecidableEq U]`, ANY horizon `T ≥ 1`, `0 < ε ≤ 1`, `0 < δ ≤ 1/2`,
`0 < β < 1`, and EITHER presence mode (`1_{c > 0}` or `1_{c ≠ 0}`), there exists an explicit
online mechanism `M : TurnstileStream U T → Measure (Fin T → ℝ)` satisfying:
1. **Online causality** (`IsOnline M`),
2. **Probability-guarded `(ε, δ)`-DP under arbitrary event-level replacement** (`ProbApproxDP M EventReplaceAdj ε δ`),
3. **Probability-guarded `(ε, δ)`-DP under event-level add/remove** (`ProbApproxDP M EventAddRemoveAdj ε δ`), and
4. **Simultaneous high-probability accuracy across ALL `t : Fin T`** on EVERY turnstile stream `x`
   (both strict and general) within `arbErrorBound T ε δ β` (which is $\widetilde{O}(\min\{T, T^{1/4}\varepsilon^{-3/4}\})$)! -/
theorem arbitraryUniverse_quarterPower_theorem {U : Type*} [DecidableEq U] {T : ℕ} (hT : 1 ≤ T)
    {ε δ β : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2)
    (hβ0 : 0 < β) (hβ1 : β < 1) (mode : PresenceMode) :
    ∃ M_mech : TurnstileStream U T → Measure (Fin T → ℝ),
      IsOnline M_mech ∧
      DPTheory.ProbApproxDP M_mech EventReplaceAdj ε δ ∧
      DPTheory.ProbApproxDP M_mech EventAddRemoveAdj ε δ ∧
      ∀ x : TurnstileStream U T,
        M_mech x {y : Fin T → ℝ |
          ∃ t : Fin T, arbErrorBound T ε δ β < |y t - distinctCount mode x (t.val + 1)|} ≤
          ENNReal.ofReal β := by
  set D := treeDepth T
  set H := embedDim T
  set B := embedB T
  have hD : 1 ≤ D := one_le_treeDepth T
  have hTD : T ≤ 2 ^ (D - 1) := le_pow_treeDepth_sub_one T
  have hH : 1 ≤ H := one_le_embedDim hT
  have hN : 2 * T + 1 ≤ 2 ^ H := two_mul_add_one_le_pow_embedDim T
  have hB : 1 ≤ B := le_trans (by norm_num) (two_le_embedB hT)
  set w := arbW T ε
  have hw : 1 ≤ w := one_le_arbW hT hε0
  set n := arbN T ε
  have hn : 1 ≤ n := one_le_arbN hT hε0 hε1
  set M := arbM T ε
  set A := fixedA T n ε
  set η := fixedEta T n ε
  set K := arbK T ε
  have hK : 1 ≤ K := one_le_arbK ε
  set a := calA ε δ
  set lam := calLam ε δ K
  have ha : 1 ≤ a := one_le_calA hε0 hε1 hδ0 hδ
  have hlam : 0 < lam := calLam_pos hε0 hε1 hδ0 hδ hK
  have hal : a * lam ≤ 1 / 16 := calA_mul_calLam_le hε0 hε1 hδ0 hδ
  have hcal : 64 * a ^ 2 * lam ^ 2 * ((D * (8 * M + 2 * (w + 1)) : ℕ) : ℝ) - a * ε ≤ Real.log δ :=
    cal_privacy_budget_le hε0 hε1 hδ0 hδ hK
  set h := calH T lam β
  set h0 := calH0 T lam β
  set α0 := lam / 4
  have hα0 : 0 < α0 := by positivity
  set α := lam / ((8 * B : ℕ) : ℝ)
  have hα : 0 < α := div_pos hlam (by exact_mod_cast (show 0 < 8 * B by omega))
  set v := readoutVec T H mode
  have hv_norm : hNorm H v ≤ (B : ℝ) := hNorm_readoutVec_le_B hT hN mode
  have hv_sq : normSq H v ≤ (B : ℝ) ^ 2 := normSq_readoutVec_le_B_sq hT hN mode
  let M_mech := arbMech (U := U) hD hTD w hw mode v η M α0 hα0 α hα (A + h + 1)
  have hdp_rep : DPTheory.ProbApproxDP M_mech EventReplaceAdj ε δ := by
    have htr := arbTranscript_probApproxDP (U := U) hD hH hTD w hw mode v hB hv_norm η (A + h + 1)
      ha hlam hal hε0.le hδ0 hcal
    exact ⟨fun x => arbMech_isProbabilityMeasure hD hTD w hw mode v η M α0 hα0 α hα (A + h + 1) x,
      hε0.le, hδ0.le, htr.2.2.2.postprocess_map (measurable_arbDecodeOutput hD hTD)⟩
  have hdp_ar : DPTheory.ProbApproxDP M_mech EventAddRemoveAdj ε δ :=
    ⟨hdp_rep.1, hdp_rep.2.1, hdp_rep.2.2.1,
      fun x y hxy => hdp_rep.2.2.2 x y (eventAddRemoveAdj_implies_eventReplaceAdj hxy)⟩
  refine ⟨M_mech, arbMech_isOnline hD hTD w hw mode v η M α0 hα0 α hα (A + h + 1), hdp_rep, hdp_ar, ?_⟩
  intro x
  have hLpos : 0 < calL T β := calL_pos hT hβ0 hβ1
  have hh_nn : 0 ≤ h := by dsimp only [h, calH]; positivity
  have hh0_nn : 0 ≤ h0 := by dsimp only [h0, calH0]; positivity
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hM_gt : (n : ℝ) * ε < (M : ℝ) := by
    dsimp only [M, arbM, fixedM]; push_cast; linarith [Nat.le_ceil ((n : ℝ) * ε)]
  dsimp only [M_mech]; unfold arbMech
  rw [Measure.map_apply (measurable_arbDecodeOutput hD hTD) (by
    have heq : {y : Fin T → ℝ |
        ∃ t : Fin T, arbErrorBound T ε δ β < |y t - distinctCount mode x (t.val + 1)|} =
        ⋃ t : Fin T, {y : Fin T → ℝ |
          arbErrorBound T ε δ β < |y t - distinctCount mode x (t.val + 1)|} := by
      ext y; simp
    rw [heq]
    refine MeasurableSet.iUnion fun t => measurableSet_lt measurable_const ?_
    exact continuous_abs.measurable.comp ((measurable_pi_apply t).sub measurable_const))]
  -- Define bad-step predicate across the `2 * T * D` steps!
  let badStep : (k : ℕ) → (Fin k → Option ℤ) → Option ℤ → Prop := fun k hist o =>
    if hk : k < T * D then
      have hkt : k / D < T := (Nat.div_lt_iff_lt_mul (by omega : 0 < D)).mpr hk
      let t : Fin T := ⟨k / D, hkt⟩
      let j : Fin D := ⟨k % D, Nat.mod_lt k (by omega)⟩
      2 ^ j.val ∣ (t.val + 1) ∧ h0 < |emissionVal o - (lightNodeVal w mode x t j : ℝ)|
    else
      let k' := k - T * D
      let hist' := dropPrefix (T * D) k (not_lt.mp hk) hist
      (stateBeforeStep hD (heavyStream w hw x) v η k' hist').counter (levelOfSubstep D hD (k' % D)) < M ∧
      ¬ isGoodEmission
        (levelDiscrepancy v (stateBeforeStep hD (heavyStream w hw x) v η k' hist')
          (levelOfSubstep D hD (k' % D))) A h o
  let badTranscript : Set (Fin (T * D + T * D) → Option ℤ) :=
    {ω | ∃ k : Fin (T * D + T * D), badStep k.val (transcriptPrefix k.val k.isLt.le ω) (ω k)}
  -- Show bad output implies `ω ∈ badTranscript`!
  have hsub :
      arbDecodeOutput hD hTD ⁻¹' {y : Fin T → ℝ |
        ∃ t : Fin T, arbErrorBound T ε δ β < |y t - distinctCount mode x (t.val + 1)|} ⊆
      badTranscript := by
    intro ω hω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hω
    by_contra hgood
    simp only [badTranscript, Set.mem_ofPred_eq, not_exists] at hgood
    -- Extract learner good-noise condition on `ωH`!
    let ωH : Fin (T * D) → Option ℤ := fun i => ω ⟨T * D + i.val, by omega⟩
    have hgood_H : ∀ k : Fin (T * D),
        (stateBeforeStep hD (heavyStream w hw x) v η k.val (transcriptPrefix k.val k.isLt.le ωH)).counter
          (levelOfSubstep D hD (k.val % D)) < M →
        isGoodEmission
          (levelDiscrepancy v
            (stateBeforeStep hD (heavyStream w hw x) v η k.val (transcriptPrefix k.val k.isLt.le ωH))
            (levelOfSubstep D hD (k.val % D))) A h (ωH k) := by
      intro k hcap
      have hgk := hgood ⟨T * D + k.val, by omega⟩
      have hnot : ¬ (T * D + k.val) < T * D := by omega
      simp only [badStep, hnot, ↓reduceDIte] at hgk
      have hst_eq :
          stateBeforeStep hD (heavyStream w hw x) v η (T * D + k.val - T * D)
            (dropPrefix (T * D) (T * D + k.val) (not_lt.mp hnot) (transcriptPrefix (T * D + k.val) (by omega) ω)) =
          stateBeforeStep hD (heavyStream w hw x) v η k.val (transcriptPrefix k.val k.isLt.le ωH) := by
        have hEq : ∀ {a b : ℕ} (h : a = b) (f : Fin a → Option ℤ),
            stateBeforeStep hD (heavyStream w hw x) v η a f =
            stateBeforeStep hD (heavyStream w hw x) v η b (fun i => f ⟨i.val, h ▸ i.isLt⟩) := by
          rintro a _ rfl f; rfl
        rw [hEq (Nat.add_sub_cancel_left (T * D) k.val)]
        rfl
      have hsub : T * D + k.val - T * D = k.val := Nat.add_sub_cancel_left _ _
      rw [hst_eq, hsub] at hgk
      by_contra hbad
      exact hgk ⟨hcap, hbad⟩
    have hacc_H := learner_good_noise_accuracy hD hH hN hn mode (heavyStream w hw x)
      (heavyStream_bounded hw x) hB_pos hv_sq hε0 rfl rfl hh_nn hM_gt ωH hgood_H
    -- Extract light good-noise error bound at every `t : Fin T`!
    rcases hω with ⟨t, ht⟩
    have hlight_err :
        |((lightPrefixNodes hD hTD t).map fun p =>
            emissionVal (ω ⟨p.1.val * D + p.2.val, by nlinarith [p.1.isLt, p.2.isLt]⟩)).sum -
          (lightCountInt w mode x (t.val + 1) : ℝ)| ≤ (D : ℝ) * h0 := by
      rw [← lightPrefixNodes_sum_eq hD hTD w mode x t]
      have hcast_sum :
          (((lightPrefixNodes hD hTD t).map fun p => lightNodeVal w mode x p.1 p.2).sum : ℝ) =
          ((lightPrefixNodes hD hTD t).map fun p => (lightNodeVal w mode x p.1 p.2 : ℝ)).sum := by
        induction lightPrefixNodes hD hTD t with
        | nil => simp
        | cons a tl ih => simp [ih]
      rw [hcast_sum]
      let f_est : Fin T × Fin D → ℝ := fun p =>
        emissionVal (ω ⟨p.1.val * D + p.2.val, by nlinarith [p.1.isLt, p.2.isLt]⟩)
      let f_true : Fin T × Fin D → ℝ := fun p => (lightNodeVal w mode x p.1 p.2 : ℝ)
      have hlist_err : ∀ (l : List (Fin T × Fin D)),
          (∀ p ∈ l, 2 ^ p.2.val ∣ (p.1.val + 1)) →
          |(l.map f_est).sum - (l.map f_true).sum| ≤ (l.length : ℝ) * h0 := by
        intro l hl
        induction l with
        | nil => simp
        | cons p tl ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          have h1 : |f_est p - f_true p| ≤ h0 := by
            let idx : Fin (T * D + T * D) := ⟨p.1.val * D + p.2.val, by nlinarith [p.1.isLt, p.2.isLt]⟩
            have hgp := hgood idx
            have hlt_TD : idx.val < T * D := by dsimp only [idx]; nlinarith [p.1.isLt, p.2.isLt]
            simp only [badStep, hlt_TD, ↓reduceDIte] at hgp
            have hdiv : idx.val / D = p.1.val := by
              dsimp only [idx]
              rw [mul_comm p.1.val D, Nat.mul_add_div (by omega : 0 < D), Nat.div_eq_of_lt p.2.isLt, add_zero]
            have hmod : idx.val % D = p.2.val := by
              dsimp only [idx]
              rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt p.2.isLt]
            have hp1 : (⟨idx.val / D, (Nat.div_lt_iff_lt_mul (by omega : 0 < D)).mpr hlt_TD⟩ : Fin T) = p.1 :=
              Fin.ext hdiv
            have hp2 : (⟨idx.val % D, Nat.mod_lt idx.val (by omega)⟩ : Fin D) = p.2 := Fin.ext hmod
            rw [hp1, hp2] at hgp
            have hdvd : 2 ^ (idx.val % D) ∣ (idx.val / D + 1) := by
              rw [hdiv, hmod]; exact hl p List.mem_cons_self
            by_contra hgt; push Not at hgt
            exact hgp ⟨hdvd, hgt⟩
          have h2 := ih (fun q hq => hl q (List.mem_cons_of_mem p hq))
          have htri : |(f_est p + (tl.map f_est).sum) - (f_true p + (tl.map f_true).sum)| ≤
              |f_est p - f_true p| + |(tl.map f_est).sum - (tl.map f_true).sum| := by
            have heq : (f_est p + (tl.map f_est).sum) - (f_true p + (tl.map f_true).sum) =
                (f_est p - f_true p) + ((tl.map f_est).sum - (tl.map f_true).sum) := by ring
            rw [heq]; exact abs_add_le _ _
          linarith
      have hlen : ((lightPrefixNodes hD hTD t).length : ℝ) ≤ (D : ℝ) := by
        exact_mod_cast lightPrefixNodes_length_le hD hTD t
      exact (hlist_err _ (fun p hp => (lightPrefixNodes_mem_spec hD hTD t hp).2)).trans
        (mul_le_mul_of_nonneg_right hlen hh0_nn)
    -- Combine light + heavy errors and clipping!
    have htrue_lo : 0 ≤ distinctCount mode x (t.val + 1) := distinctCount_nonneg mode x (t.val + 1)
    have htrue_hi : distinctCount mode x (t.val + 1) ≤ (T : ℝ) := distinctCount_le_T mode x (t.val + 1)
    let lightEst : ℝ :=
      ((lightPrefixNodes hD hTD t).map fun p =>
        emissionVal (ω ⟨p.1.val * D + p.2.val, by nlinarith [p.1.isLt, p.2.isLt]⟩)).sum
    let heavyEst : ℝ :=
      ∑ r : Fin D, emissionVal (ω ⟨T * D + (t.val * D + r.val), by nlinarith [t.isLt, r.isLt]⟩)
    have hdec_eq : arbDecodeOutput hD hTD ω t = clipReal 0 (T : ℝ) (lightEst + heavyEst) := rfl
    have hclip_T : |arbDecodeOutput hD hTD ω t - distinctCount mode x (t.val + 1)| ≤ (T : ℝ) := by
      rw [hdec_eq]
      unfold clipReal
      have hlo : 0 ≤ max 0 (min (T : ℝ) (lightEst + heavyEst)) := le_max_left _ _
      have hhi : max 0 (min (T : ℝ) (lightEst + heavyEst)) ≤ (T : ℝ) :=
        max_le (Nat.cast_nonneg T) (min_le_left _ _)
      rw [abs_le]; constructor <;> linarith
    have hclip_err :
        |arbDecodeOutput hD hTD ω t - distinctCount mode x (t.val + 1)| ≤
          (D : ℝ) * (A + 2 * (h + 1) + h0) := by
      rw [hdec_eq]
      have h1 : |clipReal 0 (T : ℝ) (lightEst + heavyEst) - distinctCount mode x (t.val + 1)| ≤
          |(lightEst + heavyEst) - distinctCount mode x (t.val + 1)| :=
        abs_clipReal_sub_le htrue_lo htrue_hi
      have hdecomp := light_add_heavy_eq_distinctCount hw mode x t.isLt
      have htri :
          |(lightEst + heavyEst) - distinctCount mode x (t.val + 1)| ≤
          |lightEst - (lightCountInt w mode x (t.val + 1) : ℝ)| +
          |heavyEst - fixedDistinctCount mode (heavyStream w hw x) (t.val + 1)| := by
        rw [← hdecomp]
        have heq :
            (lightEst + heavyEst) -
              ((lightCountInt w mode x (t.val + 1) : ℝ) +
                fixedDistinctCount mode (heavyStream w hw x) (t.val + 1)) =
            (lightEst - (lightCountInt w mode x (t.val + 1) : ℝ)) +
            (heavyEst - fixedDistinctCount mode (heavyStream w hw x) (t.val + 1)) := by ring
        rw [heq]; exact abs_add_le _ _
      have hH_err : |heavyEst - fixedDistinctCount mode (heavyStream w hw x) (t.val + 1)| ≤
          (D : ℝ) * (A + 2 * (h + 1)) := hacc_H t
      have hL_err : |lightEst - (lightCountInt w mode x (t.val + 1) : ℝ)| ≤ (D : ℝ) * h0 := hlight_err
      calc
        |clipReal 0 (T : ℝ) (lightEst + heavyEst) - distinctCount mode x (t.val + 1)|
          ≤ |(lightEst + heavyEst) - distinctCount mode x (t.val + 1)| := h1
        _ ≤ (D : ℝ) * h0 + (D : ℝ) * (A + 2 * (h + 1)) := htri.trans (add_le_add hL_err hH_err)
        _ = (D : ℝ) * (A + 2 * (h + 1) + h0) := by ring
    have hmin_le : |arbDecodeOutput hD hTD ω t - distinctCount mode x (t.val + 1)| ≤
        arbErrorBound T ε δ β := le_min hclip_T hclip_err
    linarith
  -- Bound each of the `2 * T * D` steps by `β / (2 * T * D)` via `adaptivePMF_union_bound`!
  have hstep_p : ∀ k < T * D + T * D, ∀ hist : Fin k → Option ℤ,
      (combinedStepPMF hD w hw mode v η M α0 hα0 α hα (A + h + 1) x k hist).toMeasure
        {o | badStep k hist o} ≤ ENNReal.ofReal (β / (2 * (T : ℝ) * (D : ℝ))) := by
    intro k hk hist
    unfold combinedStepPMF
    by_cases hlt : k < T * D
    · -- Light step failure prob `≤ β / (2 * T * D)`
      have hkt : k / D < T := (Nat.div_lt_iff_lt_mul (by omega : 0 < D)).mpr hlt
      simp only [hlt, ↓reduceDIte, lightStepPMF, hkt, badStep]
      by_cases hdvd : 2 ^ (k % D) ∣ (k / D + 1)
      · simp only [hdvd, ↓reduceIte, true_and]
        unfold someDiscLapPMF
        rw [DPTheory.pmf_map_toMeasure, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
        have hsub_z :
            (fun z : ℤ => some (lightNodeVal w mode x ⟨k / D, hkt⟩ ⟨k % D, Nat.mod_lt k (by omega)⟩ + z)) ⁻¹'
              {o | h0 < |emissionVal o - (lightNodeVal w mode x ⟨k / D, hkt⟩ ⟨k % D, Nat.mod_lt k (by omega)⟩ : ℝ)|} ⊆
            {z : ℤ | (Nat.floor h0 : ℤ) < |z|} := by
          intro z hz
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, emissionVal] at hz ⊢
          have hsimp : ((lightNodeVal w mode x ⟨k / D, hkt⟩ ⟨k % D, Nat.mod_lt k (by omega)⟩ + z : ℤ) : ℝ) -
              (lightNodeVal w mode x ⟨k / D, hkt⟩ ⟨k % D, Nat.mod_lt k (by omega)⟩ : ℝ) = (z : ℝ) := by
            push_cast; ring
          rw [hsimp] at hz
          have hfl : (Nat.floor h0 : ℝ) ≤ h0 := Nat.floor_le hh0_nn
          have hgt : (Nat.floor h0 : ℝ) < |(z : ℝ)| := lt_of_le_of_lt hfl hz
          exact_mod_cast hgt
        refine ((measure_mono hsub_z).trans (DPTheory.discLapPMF_tail_le hα0 (Nat.floor h0))).trans
          (ENNReal.ofReal_le_ofReal ?_)
        have hfl : 4 * calL T β / lam ≤ (Nat.floor h0 : ℝ) := by
          have h1 : h0 - 1 < (Nat.floor h0 : ℝ) := by linarith [Nat.lt_floor_add_one h0]
          have hh0_eq : h0 = 4 * calL T β / lam + 1 := rfl
          linarith
        have hmul : calL T β ≤ α0 * (Nat.floor h0 : ℝ) := by
          have h1 : α0 * (4 * calL T β / lam) = calL T β := by
            dsimp only [α0]; field_simp [hlam.ne']
          rw [← h1]
          exact mul_le_mul_of_nonneg_left hfl hα0.le
        calc
          Real.exp (-α0 * (Nat.floor h0 : ℝ))
            ≤ Real.exp (-(calL T β)) := Real.exp_le_exp.mpr (by linarith)
          _ = β / (2 * (T : ℝ) * (D : ℝ)) := by
              unfold calL
              rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
      · have hempty : {o : Option ℤ | 2 ^ (k % D) ∣ (k / D + 1) ∧
            h0 < |emissionVal o - (lightNodeVal w mode x ⟨k / D, hkt⟩ ⟨k % D, Nat.mod_lt k (by omega)⟩ : ℝ)|} = ∅ := by
          ext o; simp [hdvd]
        rw [hempty, measure_empty]; exact zero_le
    · -- Learner step failure prob `≤ β / (2 * T * D)`
      simp only [hlt, ↓reduceDIte, badStep]
      set k' := k - T * D
      set hist' := dropPrefix (T * D) k (not_lt.mp hlt) hist
      change (if (stateBeforeStep hD (heavyStream w hw x) v η k' hist').counter (levelOfSubstep D hD (k' % D)) < M then
          censoredDiscLapPMF α hα (A + h + 1)
            ⌊levelDiscrepancy v (stateBeforeStep hD (heavyStream w hw x) v η k' hist') (levelOfSubstep D hD (k' % D))⌋
        else PMF.pure none).toMeasure
          {o | (stateBeforeStep hD (heavyStream w hw x) v η k' hist').counter (levelOfSubstep D hD (k' % D)) < M ∧
            ¬ isGoodEmission
              (levelDiscrepancy v (stateBeforeStep hD (heavyStream w hw x) v η k' hist') (levelOfSubstep D hD (k' % D)))
              A h o} ≤ _
      by_cases hcap :
          (stateBeforeStep hD (heavyStream w hw x) v η k' hist').counter (levelOfSubstep D hD (k' % D)) < M
      · simp only [hcap, ↓reduceIte, true_and]
        have htail := censoredDiscLapPMF_bad_le hα
          (d := levelDiscrepancy v (stateBeforeStep hD (heavyStream w hw x) v η k' hist')
            (levelOfSubstep D hD (k' % D))) (A := A) (h := h) hh_nn
        refine htail.trans (ENNReal.ofReal_le_ofReal ?_)
        have hfl : 8 * (B : ℝ) * calL T β / lam ≤ (Nat.floor h : ℝ) := by
          have h1 : h - 1 < (Nat.floor h : ℝ) := by linarith [Nat.lt_floor_add_one h]
          have hh_eq : h = 8 * (B : ℝ) * calL T β / lam + 1 := rfl
          linarith
        have hmul : calL T β ≤ α * (Nat.floor h : ℝ) := by
          have h1 : α * (8 * (B : ℝ) * calL T β / lam) = calL T β := by
            dsimp only [α]; push_cast
            field_simp [hB_pos.ne', hlam.ne']
          rw [← h1]
          exact mul_le_mul_of_nonneg_left hfl hα.le
        calc
          Real.exp (-α * (Nat.floor h : ℝ))
            ≤ Real.exp (-(calL T β)) := Real.exp_le_exp.mpr (by linarith)
          _ = β / (2 * (T : ℝ) * (D : ℝ)) := by
              unfold calL
              rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
      · have hempty : {o : Option ℤ |
            (stateBeforeStep hD (heavyStream w hw x) v η k' hist').counter (levelOfSubstep D hD (k' % D)) < M ∧
            ¬ isGoodEmission (levelDiscrepancy v (stateBeforeStep hD (heavyStream w hw x) v η k' hist')
              (levelOfSubstep D hD (k' % D))) A h o} = ∅ := by
          ext o; simp [hcap]
        rw [hempty, measure_empty]; exact zero_le
  have hunion := adaptivePMF_union_bound
    (combinedStepPMF hD w hw mode v η M α0 hα0 α hα (A + h + 1) x) badStep (T * D + T * D) hstep_p
  refine (measure_mono hsub).trans (hunion.trans ?_)
  have hTD_pos : (0 : ℝ) < (T : ℝ) * (D : ℝ) := by
    have : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
    have : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
    positivity
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  push_cast
  have heq : ((T : ℝ) * (D : ℝ) + (T : ℝ) * (D : ℝ)) * (β / (2 * (T : ℝ) * (D : ℝ))) = β := by
    field_simp [hTD_pos.ne']; ring
  linarith

/-- **Explicit Quarter-Power Rate Theorem ($\widetilde{O}(T^{1/4} / \varepsilon^{3/4})$)**:
For EVERY horizon `T ≥ 1`, `0 < ε ≤ 1`, `0 < δ ≤ 1/2`, `0 < β < 1`, in BOTH regimes
(`T ε < 1` via clipping and `T ε ≥ 1` via the nested learner + light tree):
`arbErrorBound T ε δ β ≤ 4000 * D * √D * B * (L + 1) * log(1/δ) * (T^(1/4) / ε^(3/4))`! -/
theorem arbErrorBound_quarterPower_rate {T : ℕ} (hT : 1 ≤ T)
    {ε δ β : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2)
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    arbErrorBound T ε δ β ≤
      4000 * (treeDepth T : ℝ) * Real.sqrt (treeDepth T : ℝ) * (embedB T : ℝ) *
        (calL T β + 1) * Real.log (1 / δ) *
        ((T : ℝ) ^ ((1 : ℝ) / 4) / ε ^ ((3 : ℝ) / 4)) := by
  set D := treeDepth T
  set B := embedB T
  set s := Real.log (1 / δ)
  set L := calL T β
  set Q : ℝ := (T : ℝ) ^ ((1 : ℝ) / 4) / ε ^ ((3 : ℝ) / 4)
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast one_le_treeDepth T
  have hB2 : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast two_le_embedB hT
  have hs : (1 : ℝ) / 2 < s := half_lt_log_inv_delta hδ0 hδ
  have hL : 0 < L := calL_pos hT hβ0 hβ1
  have hsqrtD1 : 1 ≤ Real.sqrt (D : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hQpos : 0 < Q := by dsimp only [Q]; positivity
  -- Helper: `Q ^ 4 = T / ε ^ 3`.
  have hQ4 : Q ^ 4 = (T : ℝ) / ε ^ 3 := by
    dsimp only [Q]
    rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hTpos.le,
        ← Real.rpow_natCast, ← Real.rpow_mul hε0.le]
    norm_num
  -- Helper: `4000 * D * √D * B * (L + 1) * s ≥ 1`.
  have hpref_ge : (1 : ℝ) ≤ 4000 * (D : ℝ) * Real.sqrt (D : ℝ) * (B : ℝ) * (L + 1) * s := by
    have h1 : (1 : ℝ) ≤ (D : ℝ) * Real.sqrt (D : ℝ) := by nlinarith
    have h2 : (1 : ℝ) ≤ (B : ℝ) * s := by nlinarith
    have h3 : (1 : ℝ) ≤ (D : ℝ) * Real.sqrt (D : ℝ) * ((B : ℝ) * s) := by nlinarith
    have h4 : (1 : ℝ) ≤ (D : ℝ) * Real.sqrt (D : ℝ) * ((B : ℝ) * s) * (L + 1) := by nlinarith
    linarith
  by_cases hTe : (T : ℝ) * ε < 1
  · -- Regime 1 (`T * ε < 1`): clipping gives `arbErrorBound ≤ T ≤ Q`!
    have hT_le_Q : (T : ℝ) ≤ Q := by
      have h4 : (T : ℝ) ^ 4 ≤ Q ^ 4 := by
        rw [hQ4, le_div_iff₀ (by positivity : 0 < ε ^ 3)]
        have hTe3 : ((T : ℝ) * ε) ^ 3 ≤ 1 := by
          have : (T : ℝ) * ε ≤ 1 := hTe.le
          have hnn : 0 ≤ (T : ℝ) * ε := by positivity
          nlinarith [sq_nonneg ((T : ℝ) * ε)]
        have heq : (T : ℝ) ^ 4 * ε ^ 3 = (T : ℝ) * ((T : ℝ) * ε) ^ 3 := by ring
        rw [heq]
        nlinarith
      by_contra hlt; push Not at hlt
      have : Q ^ 4 < (T : ℝ) ^ 4 := pow_lt_pow_left₀ hlt hQpos.le (by norm_num)
      linarith
    exact (min_le_left _ _).trans (hT_le_Q.trans (by nlinarith))
  · -- Regime 2 (`1 ≤ T * ε`): full nested-learner + light-tree bound!
    push Not at hTe
    set w := arbW T ε
    set n := arbN T ε
    set K := arbK T ε
    set lam := calLam ε δ K
    have hK1 : 1 ≤ K := one_le_arbK ε
    -- Key bounds: `√(Tε) ≥ 1`, `n ≤ T / √(Tε) = √(T / ε)`, `√(n / ε) ≤ Q`, `1 / ε ≤ Q`.
    have hsqrtTe_ge : 1 ≤ Real.sqrt ((T : ℝ) * ε) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
    have hn_le : (n : ℝ) ≤ (T : ℝ) / Real.sqrt ((T : ℝ) * ε) := by
      have h1 : (n : ℝ) * (w : ℝ) ≤ (T : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self T w
      have h2 : Real.sqrt ((T : ℝ) * ε) ≤ (w : ℝ) := Nat.le_ceil _
      rw [le_div_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n)).trans h1
    have hne_le : (n : ℝ) * ε ≤ Real.sqrt ((T : ℝ) * ε) := by
      calc
        (n : ℝ) * ε ≤ ((T : ℝ) / Real.sqrt ((T : ℝ) * ε)) * ε :=
          mul_le_mul_of_nonneg_right hn_le hε0.le
        _ = ((T : ℝ) * ε) / Real.sqrt ((T : ℝ) * ε) := by ring
        _ = Real.sqrt ((T : ℝ) * ε) := by
          have hpos : 0 < Real.sqrt ((T : ℝ) * ε) := by positivity
          rw [div_eq_iff hpos.ne', Real.mul_self_sqrt (by positivity)]
    have hsqrt_ne_le_Q : Real.sqrt ((n : ℝ) / ε) ≤ Q := by
      have h4 : (Real.sqrt ((n : ℝ) / ε)) ^ 4 ≤ Q ^ 4 := by
        rw [hQ4]
        have hsq : (Real.sqrt ((n : ℝ) / ε)) ^ 4 = ((n : ℝ) / ε) ^ 2 := by
          have : (Real.sqrt ((n : ℝ) / ε)) ^ 4 = ((Real.sqrt ((n : ℝ) / ε)) ^ 2) ^ 2 := by ring
          rw [this, Real.sq_sqrt (by positivity)]
        rw [hsq, div_pow]
        have hn2 : (n : ℝ) ^ 2 ≤ (T : ℝ) / ε := by
          calc
            (n : ℝ) ^ 2 ≤ ((T : ℝ) / Real.sqrt ((T : ℝ) * ε)) ^ 2 :=
              sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) n, show 0 < (T : ℝ) / Real.sqrt ((T : ℝ) * ε) by positivity]) hn_le
            _ = (T : ℝ) ^ 2 / ((T : ℝ) * ε) := by rw [div_pow, Real.sq_sqrt (by positivity)]
            _ = (T : ℝ) / ε := by field_simp [hTpos.ne', hε0.ne']
        have hdiv := div_le_div_of_nonneg_right hn2 (sq_nonneg ε)
        have heq : (T : ℝ) / ε / ε ^ 2 = (T : ℝ) / ε ^ 3 := by field_simp [hε0.ne']
        rwa [heq] at hdiv
      by_contra hlt; push Not at hlt
      have : Q ^ 4 < (Real.sqrt ((n : ℝ) / ε)) ^ 4 := pow_lt_pow_left₀ hlt hQpos.le (by norm_num)
      linarith
    have h1e_le_Q : 1 / ε ≤ Q := by
      have h4 : (1 / ε) ^ 4 ≤ Q ^ 4 := by
        rw [hQ4, div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        have : ε ^ 3 ≤ (T : ℝ) * ε ^ 4 := by nlinarith [pow_pos hε0 3]
        linarith
      by_contra hlt; push Not at hlt
      have : Q ^ 4 < (1 / ε) ^ 4 := pow_lt_pow_left₀ hlt hQpos.le (by norm_num)
      linarith
    have hQ_ge_one : 1 ≤ Q :=
      ((one_le_div hε0).mpr hε1).trans h1e_le_Q
    -- Bound `K ≤ 30 * D * √(Tε)` and `1 / lam ≤ 128 * s * √D * Q`.
    have hK_le : (K : ℝ) ≤ 30 * (D : ℝ) * Real.sqrt ((T : ℝ) * ε) := by
      change ((D * (8 * (Nat.ceil ((n : ℝ) * ε) + 1) + 2 * (w + 1)) : ℕ) : ℝ) ≤
        30 * (D : ℝ) * Real.sqrt ((T : ℝ) * ε)
      push_cast
      have hM_le : (Nat.ceil ((n : ℝ) * ε) : ℝ) < (n : ℝ) * ε + 1 := Nat.ceil_lt_add_one (by positivity)
      have hw_le : (w : ℝ) < Real.sqrt ((T : ℝ) * ε) + 1 := Nat.ceil_lt_add_one (by positivity)
      nlinarith
    have hinv_lam : 1 / lam ≤ 128 * s * Real.sqrt (D : ℝ) * Q := by
      have hmax : 1 / lam = max (16 * calA ε δ) (Real.sqrt (128 * calA ε δ * (K : ℝ) / ε)) := by
        unfold lam calLam
        have hca_pos : 0 < calA ε δ := lt_of_lt_of_le zero_lt_one (one_le_calA hε0 hε1 hδ0 hδ)
        have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
        have ha_pos : 0 < 1 / (16 * calA ε δ) := by positivity
        have hb_pos : 0 < Real.sqrt (ε / (128 * calA ε δ * (K : ℝ))) :=
          Real.sqrt_pos.mpr (by positivity)
        have hmin : 1 / min (1 / (16 * calA ε δ)) (Real.sqrt (ε / (128 * calA ε δ * (K : ℝ)))) =
            max (1 / (1 / (16 * calA ε δ))) (1 / Real.sqrt (ε / (128 * calA ε δ * (K : ℝ)))) := by
          rcases le_total (1 / (16 * calA ε δ)) (Real.sqrt (ε / (128 * calA ε δ * (K : ℝ)))) with hle | hle
          · rw [min_eq_left hle, max_eq_left (one_div_le_one_div_of_le ha_pos hle)]
          · rw [min_eq_right hle, max_eq_right (one_div_le_one_div_of_le hb_pos hle)]
        rw [hmin, one_div_one_div, one_div, ← Real.sqrt_inv, inv_div]
      rw [hmax]
      refine max_le ?_ ?_
      · have h1 : 16 * calA ε δ = 32 * s * (1 / ε) := by unfold calA; ring
        rw [h1]
        have h2 : 32 * s * (1 / ε) ≤ 32 * s * Q := mul_le_mul_of_nonneg_left h1e_le_Q (by positivity)
        have h3 : 32 * s * Q ≤ 128 * s * Real.sqrt (D : ℝ) * Q := by
          have hsQ : 0 ≤ s * Q := by positivity
          have : 32 ≤ 128 * Real.sqrt (D : ℝ) := by linarith
          have := mul_le_mul_of_nonneg_right this hsQ
          linarith
        linarith
      · -- Show `128 * calA * K / ε ≤ (128 * s * √D * Q) ^ 2`!
        have hinside : 128 * calA ε δ * (K : ℝ) / ε ≤ (128 * s * Real.sqrt (D : ℝ) * Q) ^ 2 := by
          have hcalA : 128 * calA ε δ / ε = 256 * s / ε ^ 2 := by
            unfold calA; field_simp [hε0.ne']; ring
          have hstep1 :
              128 * calA ε δ * (K : ℝ) / ε ≤ 7680 * s * (D : ℝ) * (Real.sqrt ((T : ℝ) * ε) / ε ^ 2) := by
            have heq : 128 * calA ε δ * (K : ℝ) / ε = (128 * calA ε δ / ε) * (K : ℝ) := by ring
            rw [heq, hcalA]
            have h1 := mul_le_mul_of_nonneg_left hK_le (by positivity : 0 ≤ 256 * s / ε ^ 2)
            exact h1.trans_eq (by ring)
          have hQ2 : Real.sqrt ((T : ℝ) * ε) / ε ^ 2 = Q ^ 2 := by
            have hsq : (Real.sqrt ((T : ℝ) * ε) / ε ^ 2) ^ 2 = (Q ^ 2) ^ 2 := by
              have hQ4' : (Q ^ 2) ^ 2 = (T : ℝ) / ε ^ 3 := by
                rw [← pow_mul, show 2 * 2 = 4 by norm_num, hQ4]
              rw [hQ4', div_pow, Real.sq_sqrt (by positivity)]
              field_simp [hε0.ne']
            nlinarith [show 0 ≤ Real.sqrt ((T : ℝ) * ε) / ε ^ 2 by positivity, sq_nonneg Q]
          rw [hQ2] at hstep1
          have hrhs : (128 * s * Real.sqrt (D : ℝ) * Q) ^ 2 = 16384 * s ^ 2 * (D : ℝ) * Q ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by linarith)]; ring
          rw [hrhs]
          have hs_sq : 7680 * s ≤ 16384 * s ^ 2 := by nlinarith
          have hDQ : 0 ≤ (D : ℝ) * Q ^ 2 := by positivity
          have hmul := mul_le_mul_of_nonneg_right hs_sq hDQ
          linarith
        exact (Real.sqrt_le_sqrt hinside).trans_eq (Real.sqrt_sq (by positivity))
    -- Combine `min(T, D * (A + 2*(h+1) + h0)) ≤ D * (A + 2*(h+1) + h0) ≤ 4000 * D * √D * B * (L+1) * s * Q`.
    refine (min_le_right _ _).trans ?_
    change (D : ℝ) * ((B : ℝ) * Real.sqrt ((n : ℝ) / ε) +
      2 * (8 * (B : ℝ) * L / lam + 1 + 1) + (4 * L / lam + 1)) ≤
      4000 * (D : ℝ) * Real.sqrt (D : ℝ) * (B : ℝ) * (L + 1) * s * Q
    have hA_le : (B : ℝ) * Real.sqrt ((n : ℝ) / ε) ≤ (B : ℝ) * Q :=
      mul_le_mul_of_nonneg_left hsqrt_ne_le_Q (by linarith)
    have hcomb :
        (B : ℝ) * Real.sqrt ((n : ℝ) / ε) + 2 * (8 * (B : ℝ) * L / lam + 1 + 1) + (4 * L / lam + 1) =
          (B : ℝ) * Real.sqrt ((n : ℝ) / ε) + ((16 * (B : ℝ) + 4) * L * (1 / lam) + 5) := by ring
    rw [hcomb]
    have h16B : (16 * (B : ℝ) + 4) * L * (1 / lam) ≤
        2560 * Real.sqrt (D : ℝ) * (B : ℝ) * (L + 1) * s * Q := by
      have hB20 : 16 * (B : ℝ) + 4 ≤ 20 * (B : ℝ) := by linarith
      have hLlam : 0 ≤ L * (1 / lam) := by
        have := calLam_pos hε0 hε1 hδ0 hδ hK1; positivity
      have h1a : (16 * (B : ℝ) + 4) * L * (1 / lam) ≤ 20 * (B : ℝ) * L * (1 / lam) := by
        have h := mul_le_mul_of_nonneg_right hB20 hLlam
        calc
          (16 * (B : ℝ) + 4) * L * (1 / lam)
            = (16 * (B : ℝ) + 4) * (L * (1 / lam)) := by ring
          _ ≤ (20 * (B : ℝ)) * (L * (1 / lam)) := h
          _ = 20 * (B : ℝ) * L * (1 / lam) := by ring
      have h1b : 20 * (B : ℝ) * L * (1 / lam) ≤ 2560 * Real.sqrt (D : ℝ) * (B : ℝ) * L * s * Q :=
        (mul_le_mul_of_nonneg_left hinv_lam (by positivity)).trans_eq (by ring)
      have hcoeff : 0 ≤ 2560 * Real.sqrt (D : ℝ) * (B : ℝ) * s * Q := by positivity
      have hLle : 2560 * Real.sqrt (D : ℝ) * (B : ℝ) * L * s * Q ≤
          2560 * Real.sqrt (D : ℝ) * (B : ℝ) * (L + 1) * s * Q := by
        have h := mul_le_mul_of_nonneg_right (show L ≤ L + 1 by linarith) hcoeff
        calc
          2560 * Real.sqrt (D : ℝ) * (B : ℝ) * L * s * Q
            = L * (2560 * Real.sqrt (D : ℝ) * (B : ℝ) * s * Q) := by ring
          _ ≤ (L + 1) * (2560 * Real.sqrt (D : ℝ) * (B : ℝ) * s * Q) := h
          _ = 2560 * Real.sqrt (D : ℝ) * (B : ℝ) * (L + 1) * s * Q := by ring
      exact h1a.trans (h1b.trans hLle)
    have hrest : (B : ℝ) * Q + 5 ≤ 100 * Real.sqrt (D : ℝ) * (B : ℝ) * (L + 1) * s * Q := by
      have h2s : (1 : ℝ) ≤ 2 * s := by linarith
      have hDL : (1 : ℝ) ≤ Real.sqrt (D : ℝ) * (L + 1) := by
        have := mul_le_mul hsqrtD1 (show (1 : ℝ) ≤ L + 1 by linarith) (by norm_num) (by positivity)
        linarith
      have hprod1 : (1 : ℝ) ≤ 2 * Real.sqrt (D : ℝ) * (L + 1) * s := by
        have h := mul_le_mul hDL h2s (by norm_num) (by positivity)
        calc
          (1 : ℝ) = 1 * 1 := by ring
          _ ≤ (Real.sqrt (D : ℝ) * (L + 1)) * (2 * s) := h
          _ = 2 * Real.sqrt (D : ℝ) * (L + 1) * s := by ring
      have hBQ_nn : 0 ≤ (B : ℝ) * Q := by positivity
      have h1 : (B : ℝ) * Q ≤ 2 * Real.sqrt (D : ℝ) * (B : ℝ) * (L + 1) * s * Q := by
        have h := mul_le_mul_of_nonneg_right hprod1 hBQ_nn
        calc
          (B : ℝ) * Q = 1 * ((B : ℝ) * Q) := by ring
          _ ≤ (2 * Real.sqrt (D : ℝ) * (L + 1) * s) * ((B : ℝ) * Q) := h
          _ = 2 * Real.sqrt (D : ℝ) * (B : ℝ) * (L + 1) * s * Q := by ring
      have hBQ2 : (2 : ℝ) ≤ (B : ℝ) * Q := by
        have h := mul_le_mul hB2 hQ_ge_one (by norm_num) (by positivity)
        linarith
      have h2 : (5 : ℝ) ≤ 10 * Real.sqrt (D : ℝ) * (B : ℝ) * (L + 1) * s * Q := by linarith
      linarith
    have hbig_nn : 0 ≤ Real.sqrt (D : ℝ) * (B : ℝ) * (L + 1) * s * Q := by positivity
    have hinner_tot :
        (B : ℝ) * Real.sqrt ((n : ℝ) / ε) + ((16 * (B : ℝ) + 4) * L * (1 / lam) + 5) ≤
          4000 * Real.sqrt (D : ℝ) * (B : ℝ) * (L + 1) * s * Q := by
      linarith
    have hmulD := mul_le_mul_of_nonneg_left hinner_tot (by linarith : (0 : ℝ) ≤ (D : ℝ))
    exact hmulD.trans_eq (by ring)

/-- **Strict-Turnstile Corollary**: specializing `arbitraryUniverse_quarterPower_theorem` +
`arbErrorBound_quarterPower_rate` to strict turnstile streams (`IsStrictTurnstile x`, where
`prefixCount x t u ≥ 0` always) with threshold presence `1_{c > 0}`. -/
theorem strictTurnstile_quarterPower_corollary {U : Type*} [DecidableEq U] {T : ℕ} (hT : 1 ≤ T)
    {ε δ β : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2)
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ M_mech : TurnstileStream U T → Measure (Fin T → ℝ),
      IsOnline M_mech ∧
      DPTheory.ProbApproxDP M_mech EventReplaceAdj ε δ ∧
      DPTheory.ProbApproxDP M_mech EventAddRemoveAdj ε δ ∧
      ∀ x : TurnstileStream U T, IsStrictTurnstile x →
        M_mech x {y : Fin T → ℝ |
          ∃ t : Fin T,
            4000 * (treeDepth T : ℝ) * Real.sqrt (treeDepth T : ℝ) * (embedB T : ℝ) *
              (calL T β + 1) * Real.log (1 / δ) * ((T : ℝ) ^ ((1 : ℝ) / 4) / ε ^ ((3 : ℝ) / 4)) <
              |y t - distinctCount .threshold x (t.val + 1)|} ≤
          ENNReal.ofReal β := by
  obtain ⟨M_mech, honline, hrep, har, hacc⟩ :=
    arbitraryUniverse_quarterPower_theorem (U := U) hT hε0 hε1 hδ0 hδ hβ0 hβ1 .threshold
  refine ⟨M_mech, honline, hrep, har, fun x _ => ?_⟩
  have hrate := arbErrorBound_quarterPower_rate hT hε0 hε1 hδ0 hδ hβ0 hβ1
  refine (measure_mono ?_).trans (hacc x)
  intro y hy
  simp only [Set.mem_ofPred_eq] at hy ⊢
  rcases hy with ⟨t, ht⟩
  exact ⟨t, lt_of_le_of_lt hrate ht⟩

end CalibrationAndMainTheorems

/-! ## Section 7: Non-Vacuity Witnesses and Negative-Control Checks

We verify explicitly that our definitions and main theorems are non-vacuous and cannot be
satisfied by trivial/cheating mechanisms:
1. `zero_measure_not_probApproxDP`: the zero measure fails `DPTheory.ProbApproxDP` (ruling out
   zero-measure vacuity).
2. `deterministic_distinctCount_not_probApproxDP`: releasing exact `distinctCount` deterministically
   fails `DPTheory.ProbApproxDP` for every `ε : ℝ` and `δ < 1`, under both `EventAddRemoveAdj` and
   `EventReplaceAdj` and for both presence modes.
3. `clairvoyant_not_isOnline`: a future-peeking mechanism that outputs the final time-`2` count at
   time `0` fails `IsOnline`.
4. `embedVec_nonvacuity_witness`: explicit verification that `.threshold` and `.nonzero` linear
   readouts reproduce `1_{c>0}` and `1_{c≠0}` on `c ∈ {0, 1, -1}` and distinguish `c = -1`.
5. `projBall_needed_witness`: explicit witness showing unprojected gradient steps leave the unit
   ball (`normSq > 1`), whereas `projBall` enforces `normSq ≤ 1`.
6. `nonvacuity_arbitraryUniverse_witness`: concrete end-to-end instantiation at `U = Unit`,
   `T = 2`, `ε = 1`, `δ = 1/2`, `β = 1/2` with explicit `M_mech x Set.univ = 1`. -/

section NonVacuityAndNegativeControls

/-- **Negative Control 1**: The zero measure NEVER satisfies `DPTheory.ProbApproxDP` on any
nonempty input domain, for any `ε, δ : ℝ`. -/
theorem zero_measure_not_probApproxDP {α β : Type*} [Nonempty α] [MeasurableSpace β]
    (Adj : α → α → Prop) (ε δ : ℝ) :
    ¬ DPTheory.ProbApproxDP (fun _ : α => (0 : Measure β)) Adj ε δ := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty α›
  have h1 : (0 : Measure β) Set.univ = 1 := (h.1 x).measure_univ
  simp at h1

/-- **Negative Control 2**: Releasing exact `distinctCount mode` deterministically FAILS
`DPTheory.ProbApproxDP` for EVERY `ε : ℝ` and EVERY `δ < 1`, under BOTH `EventAddRemoveAdj` and
`EventReplaceAdj` (and for both presence modes `.threshold` and `.nonzero`). -/
theorem deterministic_distinctCount_not_probApproxDP (mode : PresenceMode)
    (ε : ℝ) {δ : ℝ} (hδ : δ < 1) :
    ¬ DPTheory.ProbApproxDP
        (fun x : TurnstileStream Unit 1 =>
          Measure.dirac (fun t : Fin 1 => distinctCount mode x (t.val + 1)))
        EventAddRemoveAdj ε δ ∧
    ¬ DPTheory.ProbApproxDP
        (fun x : TurnstileStream Unit 1 =>
          Measure.dirac (fun t : Fin 1 => distinctCount mode x (t.val + 1)))
        EventReplaceAdj ε δ := by
  let x₀ : TurnstileStream Unit 1 := fun _ => .noop
  let x₁ : TurnstileStream Unit 1 := fun _ => .insert ()
  have hadj_ar : EventAddRemoveAdj x₀ x₁ :=
    Or.inr ⟨0, fun t ht => absurd (Subsingleton.elim t 0) ht, Or.inl rfl⟩
  have hadj_rep : EventReplaceAdj x₀ x₁ := eventAddRemoveAdj_implies_eventReplaceAdj hadj_ar
  have hne : (fun t : Fin 1 => distinctCount mode x₀ (t.val + 1)) ≠
      (fun t : Fin 1 => distinctCount mode x₁ (t.val + 1)) := by
    intro heq
    have h0 : distinctCount mode x₀ 1 = distinctCount mode x₁ 1 := congrFun heq 0
    have hval0 : distinctCount mode x₀ 1 = 0 := by
      unfold distinctCount distinctCountInt activeUniverse
      simp [x₀, TurnstileEvent.item?]
    have hval1 : distinctCount mode x₁ 1 = 1 := by
      unfold distinctCount distinctCountInt
      have hact : activeUniverse x₁ = {()} := by
        ext u
        cases u
        simp [activeUniverse, x₁, TurnstileEvent.item?]
      have hcnt : prefixCount x₁ 1 () = 1 := by
        simp [prefixCount, x₁, deltaEvent]
      rw [hact, Finset.sum_singleton, hcnt]
      cases mode <;> simp [presenceInt]
    rw [hval0, hval1] at h0
    norm_num at h0
  constructor
  · intro hdp
    exact DPTheory.deterministic_not_approxDP hadj_ar hne ε hδ hdp.2.2.2
  · intro hdp
    exact DPTheory.deterministic_not_approxDP hadj_rep hne ε hδ hdp.2.2.2

/-- **Negative Control 3**: A clairvoyant mechanism that peeks at time `1` to produce its time-`0`
output FAILS `IsOnline`. -/
theorem clairvoyant_not_isOnline :
    ¬ IsOnline (fun x : TurnstileStream Unit 2 =>
      Measure.dirac (fun _ : Fin 2 => distinctCount .threshold x 2)) := by
  intro honline
  let x₀ : TurnstileStream Unit 2 := fun _ => .noop
  let x₁ : TurnstileStream Unit 2 := fun t => if t.val = 0 then .noop else .insert ()
  have hpre : ∀ t : Fin 2, t.val < 1 → x₀ t = x₁ t := by
    intro t ht
    have ht0 : t = 0 := Fin.ext (by omega)
    subst ht0
    simp [x₀, x₁]
  have hmeq := honline 1 (by omega) x₀ x₁ hpre
  dsimp only at hmeq
  have hval0 : distinctCount .threshold x₀ 2 = 0 := by
    have hact : activeUniverse x₀ = ∅ := by
      ext u; simp [activeUniverse, x₀, TurnstileEvent.item?]
    unfold distinctCount distinctCountInt
    rw [hact]
    simp
  have hval1 : distinctCount .threshold x₁ 2 = 1 := by
    have hact : activeUniverse x₁ = {()} := by
      ext u; cases u
      simp [activeUniverse, Finset.mem_biUnion, Fin.exists_fin_two, x₁, TurnstileEvent.item?]
    have hcnt : prefixCount x₁ 2 () = 1 := by
      rw [prefixCount, Fin.sum_univ_two]
      simp [x₁, deltaEvent]
    unfold distinctCount distinctCountInt
    rw [hact, Finset.sum_singleton, hcnt]
    simp [presenceInt]
  let S : Set (Fin 1 → ℝ) := {fun _ => 0}
  have hS : MeasurableSet S := measurableSet_singleton _
  have hm := measurable_prefixProj (T := 2) 1 (by omega)
  have happly := congrArg (fun μ : Measure (Fin 1 → ℝ) => μ S) hmeq
  rw [Measure.map_apply hm hS, Measure.map_apply hm hS,
      Measure.dirac_apply' _ (hm hS), Measure.dirac_apply' _ (hm hS)] at happly
  have hmem0 : (fun _ : Fin 2 => distinctCount .threshold x₀ 2) ∈ prefixProj 1 (by omega) ⁻¹' S := by
    ext _; simp [prefixProj, hval0]
  have hmem1 : (fun _ : Fin 2 => distinctCount .threshold x₁ 2) ∉ prefixProj 1 (by omega) ⁻¹' S := by
    intro hmem
    have h0 := congrFun hmem 0
    simp [prefixProj, hval1] at h0
  simp [hmem0, hmem1] at happly

/-- **Non-Vacuity Witness 1 (Hilbert Embedding Readouts)**: at `T = 2`, the linear readouts
`readoutVec 2 (embedDim 2)` reproduce `1_{c>0}` and `1_{c≠0}` exactly on `c ∈ {0, 1, -1}` and
genuinely distinguish negative counts `c = -1`. -/
theorem embedVec_nonvacuity_witness :
    let H := embedDim 2
    ip H (readoutVec 2 H .threshold) (embedVec H (0 : ℤ)) = 0 ∧
    ip H (readoutVec 2 H .threshold) (embedVec H (1 : ℤ)) = 1 ∧
    ip H (readoutVec 2 H .threshold) (embedVec H (-1 : ℤ)) = 0 ∧
    ip H (readoutVec 2 H .nonzero) (embedVec H (0 : ℤ)) = 0 ∧
    ip H (readoutVec 2 H .nonzero) (embedVec H (1 : ℤ)) = 1 ∧
    ip H (readoutVec 2 H .nonzero) (embedVec H (-1 : ℤ)) = 1 := by
  intro H
  have hH : 1 ≤ H := one_le_embedDim (by norm_num)
  have hN : 2 * 2 + 1 ≤ 2 ^ H := two_mul_add_one_le_pow_embedDim 2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ip_readoutVec_embedVec hH hN .threshold (by norm_num)]; simp [presence, presenceInt]
  · rw [ip_readoutVec_embedVec hH hN .threshold (by norm_num)]; simp [presence, presenceInt]
  · rw [ip_readoutVec_embedVec hH hN .threshold (by norm_num)]; simp [presence, presenceInt]
  · rw [ip_readoutVec_embedVec hH hN .nonzero (by norm_num)]; simp [presence, presenceInt]
  · rw [ip_readoutVec_embedVec hH hN .nonzero (by norm_num)]; simp [presence, presenceInt]
  · rw [ip_readoutVec_embedVec hH hN .nonzero (by norm_num)]; simp [presence, presenceInt]

/-- **Non-Vacuity Witness 2 (Unit-Ball Projection Necessity)**: an unprojected step from `e_0`
(`normSq = 1`) leaves the closed unit ball (`normSq (e_0 + e_0) = 4 > 1`), whereas `projBall`
enforces `normSq ≤ 1`. -/
theorem projBall_needed_witness :
    let x : HilbVec 1 := embedVec 1 0
    let y : HilbVec 1 := x + x
    normSq 1 x = 1 ∧ 1 < normSq 1 y ∧ normSq 1 (projBall 1 y) ≤ 1 := by
  intro x y
  have hx : normSq 1 x = 1 := normSq_embedVec (by norm_num) 0
  refine ⟨hx, ?_, normSq_projBall_le_one 1 y⟩
  have hy : normSq 1 y = 4 := by
    have hadd := normSq_add 1 x x
    change normSq 1 (x + x) = 4
    rw [hadd]
    unfold normSq at hx ⊢
    linarith
  linarith

/-- **Small-horizon smoke test.** At `T = 2` the tolerance is `2`, so even the zero transcript
satisfies the accuracy guarantee. For accuracy non-vacuity this test is superseded by
`witness_hg05_sublinear_nontrivial`.

Concrete instantiation of
`arbitraryUniverse_quarterPower_theorem` at `U = Unit`, `T = 2`, `ε = 1`, `δ = 1 / 2`, `β = 1 / 2`
certifying total probability mass `1`, online causality, `(1, 1/2)`-ProbApproxDP under both
replacement and add/remove adjacency, and simultaneous high-probability accuracy. -/
theorem nonvacuity_arbitraryUniverse_witness :
    ∃ M_mech : TurnstileStream Unit 2 → Measure (Fin 2 → ℝ),
      (∀ x, M_mech x Set.univ = 1) ∧
      IsOnline M_mech ∧
      DPTheory.ProbApproxDP M_mech EventReplaceAdj 1 (1 / 2) ∧
      DPTheory.ProbApproxDP M_mech EventAddRemoveAdj 1 (1 / 2) ∧
      ∀ x : TurnstileStream Unit 2,
        M_mech x {y : Fin 2 → ℝ |
          ∃ t : Fin 2, arbErrorBound 2 1 (1 / 2) (1 / 2) < |y t - distinctCount .threshold x (t.val + 1)|} ≤
          ENNReal.ofReal (1 / 2) := by
  obtain ⟨M_mech, honline, hrep, har, hacc⟩ :=
    arbitraryUniverse_quarterPower_theorem (U := Unit) (T := 2) (by norm_num)
      (ε := 1) (δ := 1 / 2) (β := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) .threshold
  exact ⟨M_mech, fun x => (hrep.1 x).measure_univ, honline, hrep, har, hacc⟩

/-- At the witness parameters even the general rate estimate beats half the horizon. -/
theorem arbErrorBound_lt_half_witness :
    let T : ℕ := 2 ^ 100
    arbErrorBound T 1 ((T : ℝ) ^ (-2 : ℤ)) (1 / 4) < (T : ℝ) / 2 := by
  intro T
  have hT : 1 ≤ T := by norm_num [T]
  have hD : (treeDepth T : ℝ) ≤ 101 := by
    have h : Nat.clog 2 T ≤ 100 := Nat.clog_le_of_le_pow le_rfl
    exact_mod_cast Nat.add_le_add_right h 1
  have hB : (embedB T : ℝ) ≤ 204 := by
    have h : Nat.clog 2 (2 * T + 1) ≤ 102 := Nat.clog_le_of_le_pow (by norm_num [T])
    exact_mod_cast Nat.mul_le_mul_left 2 h
  have hsqrt : Real.sqrt (treeDepth T : ℝ) ≤ 11 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, hD.trans (by norm_num)⟩
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hL : calL T (1 / 4) + 1 ≤ 111 := by
    have hpos : (0 : ℝ) < treeDepth T := by exact_mod_cast one_le_treeDepth T
    have harg : 2 * (T : ℝ) * treeDepth T / (1 / 4) ≤ (2 : ℝ) ^ 110 := by
      calc
        _ ≤ 2 * (T : ℝ) * 101 / (1 / 4) := by gcongr
        _ ≤ _ := by norm_num [T]
    unfold calL
    have h := Real.log_le_log (by positivity) harg
    rw [Real.log_pow] at h
    norm_num at h
    linarith
  have hδ : Real.log (1 / ((T : ℝ) ^ (-2 : ℤ))) ≤ 200 := by
    rw [one_div, ← zpow_neg, neg_neg, Real.log_zpow]
    simp only [T, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    norm_num
    linarith
  have hQ : (T : ℝ) ^ ((1 : ℝ) / 4) / (1 : ℝ) ^ ((3 : ℝ) / 4) = 2 ^ 25 := by
    rw [Real.one_rpow, div_one]
    simp only [T, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hLpos := calL_pos hT (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
  refine lt_of_le_of_lt (arbErrorBound_quarterPower_rate hT (by norm_num) le_rfl
    (by norm_num [T]) (by norm_num [T]) (by norm_num) (by norm_num)) ?_
  rw [hQ]
  calc
    _ ≤ 4000 * (101 : ℝ) * 11 * 204 * 111 * 200 * 2 ^ 25 := by gcongr
    _ < _ := by norm_num [T]

/-- No item is ever active. -/
def allNoOps (T : ℕ) : TurnstileStream (Fin T) T := fun _ => .noop

/-- Timestamp `t` inserts the fresh name `t`. -/
def allDistinctInserts (T : ℕ) : TurnstileStream (Fin T) T := fun t => .insert t

lemma distinctCount_allNoOps (T : ℕ) :
    distinctCount .threshold (allNoOps T) T = 0 := by
  simp [distinctCount, distinctCountInt, prefixCount, allNoOps, deltaEvent]

lemma distinctCount_allDistinctInserts (T : ℕ) :
    distinctCount .threshold (allDistinctInserts T) T = T := by
  have ha : activeUniverse (allDistinctInserts T) = Finset.univ := by
    ext u
    simp [activeUniverse, allDistinctInserts, TurnstileEvent.item?]
  have hc (u : Fin T) : prefixCount (allDistinctInserts T) T u = 1 := by
    simp [prefixCount, allDistinctInserts, deltaEvent]
  simp [distinctCount, distinctCountInt, ha, hc, presenceInt]

/-- The two open half-horizon intervals at the final timestamp are disjoint. -/
theorem no_common_final_law {T : ℕ} (t : Fin T) (μ : Measure (Fin T → ℝ))
    [IsProbabilityMeasure μ] :
    ¬ (ENNReal.ofReal (3 / 4) ≤ μ {y | |y t - (0 : ℝ)| < (T : ℝ) / 2} ∧
       ENNReal.ofReal (3 / 4) ≤ μ {y | |y t - (T : ℝ)| < (T : ℝ) / 2}) := by
  intro ⟨h₀, h₁⟩
  have hd : Disjoint {y : Fin T → ℝ | |y t - (0 : ℝ)| < (T : ℝ) / 2}
      {y | |y t - (T : ℝ)| < (T : ℝ) / 2} := by
    refine Set.disjoint_left.mpr fun y hy₀ hy₁ => ?_
    simp only [Set.mem_ofPred_eq] at hy₀ hy₁
    linarith [(abs_lt.mp hy₀).2, (abs_lt.mp hy₁).1]
  have h := add_le_add h₀ h₁
  rw [← measure_union hd (isOpen_lt
    (((continuous_apply t).sub continuous_const).abs) continuous_const).measurableSet,
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)] at h
  have hle := h.trans prob_le_one
  norm_num [ENNReal.ofReal_le_one] at hle

/-- A common transcript law cannot even meet the simultaneous failure guarantee
on the two extreme streams, for any radius strictly below half the horizon. -/
theorem no_input_independent_law {T : ℕ} (hT : 1 ≤ T) {r : ℝ} (hr : r < (T : ℝ) / 2) :
    ¬ ∃ μ : Measure (Fin T → ℝ), IsProbabilityMeasure μ ∧
      ∀ x : TurnstileStream (Fin T) T,
        μ {y | ∃ t : Fin T, r < |y t - distinctCount .threshold x (t.val + 1)|} ≤
          ENNReal.ofReal (1 / 4) := by
  rintro ⟨μ, hμ, hacc⟩
  let t : Fin T := ⟨T - 1, by omega⟩
  have ht : t.val + 1 = T := Nat.sub_add_cancel hT
  have good (x : TurnstileStream (Fin T) T) :
      ENNReal.ofReal (3 / 4) ≤ μ {y | |y t - distinctCount .threshold x T| < (T : ℝ) / 2} := by
    let A := {y : Fin T → ℝ | |y t - distinctCount .threshold x T| < (T : ℝ) / 2}
    let B := {y : Fin T → ℝ | ∃ s : Fin T, r < |y s - distinctCount .threshold x (s.val + 1)|}
    have cover : Set.univ ⊆ A ∪ B := by
      intro y _
      by_cases hy : |y t - distinctCount .threshold x T| < (T : ℝ) / 2
      · exact Or.inl hy
      · exact Or.inr ⟨t, by rw [ht]; exact hr.trans_le (le_of_not_gt hy)⟩
    apply ENNReal.le_of_add_le_add_right (ENNReal.ofReal_ne_top (r := 1 / 4))
    calc
      _ = μ Set.univ := by rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
      _ ≤ μ (A ∪ B) := measure_mono cover
      _ ≤ μ A + μ B := measure_union_le _ _
      _ ≤ _ := add_le_add le_rfl (hacc x)
  exact no_common_final_law t μ
    ⟨by simpa only [distinctCount_allNoOps] using good (allNoOps T),
     by simpa only [distinctCount_allDistinctInserts] using good (allDistinctInserts T)⟩

/-- **Accuracy non-vacuity at a concrete horizon.** The published bound is strictly
below half the horizon. An online mechanism meets it under both privacy relations,
whereas no input-independent probability law meets the same simultaneous guarantee. -/
theorem witness_hg05_sublinear_nontrivial :
    let T : ℕ := 2 ^ 100
    let δ := (T : ℝ) ^ (-2 : ℤ)
    let r := arbErrorBound T 1 δ (1 / 4)
    r < (T : ℝ) / 2 ∧
    (∃ M : TurnstileStream (Fin T) T → Measure (Fin T → ℝ),
      IsOnline M ∧
      DPTheory.ProbApproxDP M EventReplaceAdj 1 δ ∧
      DPTheory.ProbApproxDP M EventAddRemoveAdj 1 δ ∧
      ∀ x, M x {y | ∃ t : Fin T, r < |y t - distinctCount .threshold x (t.val + 1)|} ≤
        ENNReal.ofReal (1 / 4)) ∧
    ¬ ∃ μ : Measure (Fin T → ℝ), IsProbabilityMeasure μ ∧
      ∀ x : TurnstileStream (Fin T) T,
        μ {y | ∃ t : Fin T, r < |y t - distinctCount .threshold x (t.val + 1)|} ≤
          ENNReal.ofReal (1 / 4) := by
  intro T δ r
  have hT : 1 ≤ T := by norm_num [T]
  have hr : r < (T : ℝ) / 2 := arbErrorBound_lt_half_witness
  refine ⟨hr, ?_, no_input_independent_law hT hr⟩
  exact arbitraryUniverse_quarterPower_theorem (U := Fin T) hT
    (ε := 1) (δ := δ) (β := 1 / 4) (by norm_num) le_rfl
    (by norm_num [δ, T]) (by norm_num [δ, T]) (by norm_num) (by norm_num) .threshold

end NonVacuityAndNegativeControls

/-! ### Event-level lower bounds by Hadamard reconstruction

The secret bits encode absence. For each Hadamard row, two consecutive
public masks force the positive and negative groups present in turn.
Updating only changed mask entries combines the deletion and insertion
phases. Unused blocks restore the empty mask and then emit no-ops.
The two distinct counts differ by the signed sum of absence bits. -/

noncomputable section
namespace Reconstruction

open Fintype
variable {U : Type} [Fintype U] [DecidableEq U] [Nonempty U] {T k d : ℕ}

/-- Block zero encodes absence bits. Later blocks change the public mask,
one item per slot. Each transition is a signed unit update or a no-op. -/
def blocks (T : ℕ) (q : ℕ → U → Bool) (b : U → Bool) : TurnstileStream U T :=
  fun s =>
    let n := s.val / card U
    let u := (equivFin U).symm ⟨s.val % card U, Nat.mod_lt _ card_pos⟩
    if n = 0 then if b u then .noop else .insert u
    else if q n u then (if q (n-1) u then .noop else .insert u)
    else if q (n-1) u then .delete u else .noop

def state (q : ℕ → U → Bool) (b : U → Bool) (n : ℕ) (u : U) : ℤ :=
  if n = 0 then 0 else (if b u then 0 else 1) + (if q (n-1) u then 1 else 0)

lemma block_step (q : ℕ → U → Bool) (hq : ∀ u, q 0 u = false) (b : U → Bool)
    (n j : ℕ) (hj : j < card U) (ht : card U * n + j < T) (u : U) :
    deltaEvent u (blocks T q b ⟨_, ht⟩) =
      if (equivFin U u).val = j then state q b (n+1) u - state q b n u else 0 := by
  let v : Fin (card U) := ⟨j, hj⟩
  have he : (equivFin U).symm v = u ↔ (equivFin U u).val = j := by
    rw [Equiv.symm_apply_eq, eq_comm, Fin.ext_iff]
  unfold blocks
  simp only [Nat.mul_add_div card_pos, Nat.div_eq_of_lt hj, add_zero, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hj]
  by_cases h : (equivFin U u).val = j
  · rw [ite_eq_left h, show (equivFin U).symm ⟨j, hj⟩ = u from he.mpr h]
    cases n <;> simp [state, hq] <;> split_ifs <;> simp [deltaEvent]
  · have hv : (equivFin U).symm ⟨j, hj⟩ ≠ u := mt he.mp h
    split_ifs <;> simp_all [deltaEvent]

lemma block_prefix (q : ℕ → U → Bool) (hq : ∀ u, q 0 u = false) (b : U → Bool)
    (n j : ℕ) (hj : j ≤ card U) (ht : card U * n + j ≤ T) (u : U) :
    prefixCount (blocks T q b) (card U * n + j) u =
      state q b (if (equivFin U u).val < j then n+1 else n) u := by
  induction n generalizing j with
  | zero | succ n ih =>
    induction j with
    | zero =>
      first
      | solve | simp [state]
      | rw [Nat.mul_succ, add_zero] at ht ⊢
        rw [ih _ le_rfl ht]
        simp [(equivFin U u).isLt]
    | succ j ihj =>
      rw [← Nat.add_assoc] at ht ⊢
      rw [prefixCount_succ _ ⟨_, Nat.lt_of_succ_le ht⟩,
        ihj (by omega) (by omega), block_step q hq b _ _ (by omega)]
      split_ifs <;> omega

lemma blocks_strict (q : ℕ → U → Bool) (hq : ∀ u, q 0 u = false) (b : U → Bool) :
    IsStrictTurnstile (blocks T q b) := by
  intro t u
  have he : prefixCount (blocks T q b) t u = prefixCount (blocks T q b) (min t T) u := by
    unfold prefixCount
    simp [lt_min_iff]
  rw [he]
  have h := Nat.div_add_mod (min t T) (card U)
  rw [← h, block_prefix q hq b _ _ (Nat.mod_lt _ card_pos).le (by omega)]
  unfold state
  split_ifs <;> omega

lemma read_block (q : ℕ → U → Bool) (hq : ∀ u, q 0 u = false) (b : U → Bool)
    (mode : PresenceMode) (n : ℕ) (ht : card U * (n+1) ≤ T) :
    distinctCount mode (blocks T q b) (card U * (n+1)) =
      ∑ u, (if q n u then (1 : ℝ) else if b u then 0 else 1) := by
  unfold distinctCount
  rw [distinctCountInt_eq_sum_superset _ _ _ (Finset.subset_univ _)]
  push_cast
  refine Finset.sum_congr rfl fun u _ => ?_
  have h := block_prefix q hq b (n+1) 0 (Nat.zero_le _) (by simpa using ht) u
  simp at h
  rw [h]
  cases mode <;> cases hb : b u <;> cases he : q n u <;> norm_num [state, presenceInt, hb, he]

lemma block_chain (q : ℕ → U → Bool) (ht : card U ≤ T) (s : Finset U)
    (b c : U → Bool) (h : ∀ u ∉ s, b u = c u) :
    AdjChain EventAddRemoveAdj s.card (blocks T q b) (blocks T q c) := by
  induction s using Finset.induction_on generalizing b with
  | empty =>
    have : b = c := funext fun u => h u (by simp)
    subst c
    exact .refl _
  | @insert u s hu ih =>
    let a := Function.update b u (c u)
    rw [Finset.card_insert_of_notMem hu]
    refine .step (y := blocks T q a) ?_ (ih a ?_)
    · by_cases he : b u = c u
      · have : a = b := by simp [a, ← he]
        exact .inl (by rw [this])
      let t : Fin T := ⟨(equivFin U u).val, lt_of_lt_of_le (equivFin U u).isLt ht⟩
      right
      refine ⟨t, fun r hr => ?_, ?_⟩
      · unfold blocks
        dsimp only
        by_cases hn : r.val / card U = 0
        · have hl := (Nat.div_eq_zero_iff.mp hn).resolve_left card_pos.ne'
          have hv : (equivFin U).symm ⟨r.val % card U, Nat.mod_lt _ card_pos⟩ ≠ u := by
            rw [Ne, Equiv.symm_apply_eq, Fin.ext_iff]
            simp only [Nat.mod_eq_of_lt hl]
            exact fun e => hr (Fin.ext e)
          simp [a, hv]
        · simp [hn]
      · simp [blocks, t, Nat.div_eq_of_lt (equivFin U u).isLt,
          Nat.mod_eq_of_lt (equivFin U u).isLt, a]
        cases hb : b u <;> cases hc : c u <;> simp_all
    · intro v hv
      by_cases e : v = u
      · simp [a, e]
      · simp [a, e, h v (by simp [e, hv])]

abbrev Index (d : ℕ) := Fin d → Bool
abbrev Bits (d : ℕ) := Index d → Bool
abbrev Items (d k : ℕ) := Index d × Fin k

lemma size (d : ℕ) : card (Index d) = 2^d := by simp [Index]

def sign (x y : Bool) : ℝ := if x && y then -1 else 1

def W (r i : Index d) : ℝ := ∏ j, sign (r j) (i j)

lemma signs (r i : Index d) : W r i = 1 ∨ W r i = -1 := by
  apply sq_eq_one_iff.mp
  unfold W
  rw [← Finset.prod_pow]
  exact Finset.prod_eq_one fun j _ => by unfold sign; split <;> norm_num

lemma orthogonal (i j : Index d) :
    ∑ r, W r i * W r j = if i = j then (card (Index d) : ℝ) else 0 := by
  split
  · subst j
    simp [show ∀ r, W r i * W r i = 1 from fun r => by
      rcases signs r i with h | h <;> simp [h]]
  · rename_i h
    obtain ⟨l, hl⟩ := Function.ne_iff.mp h
    unfold W
    simp only [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (κ := fun _ : Fin d => Bool)
      (fun a z => sign z (i a) * sign z (j a))]
    apply Finset.prod_eq_zero (Finset.mem_univ l)
    cases hi : i l <;> cases hj : j l <;> simp_all [sign]

def transform (v : Index d → ℝ) (r : Index d) : ℝ := ∑ i, W r i * v i

lemma inverse (v : Index d → ℝ) (i : Index d) :
    transform (transform v) i = (card (Index d) : ℝ) * v i := by
  have hs : ∀ r, W i r = W r i := fun r => Finset.prod_congr rfl fun j _ => by
    simp [sign, Bool.and_comm]
  unfold transform
  simp only [hs, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, orthogonal, ite_mul, zero_mul]
  simp

lemma energy (v : Index d → ℝ) :
    ∑ i, (transform v i)^2 = (card (Index d) : ℝ) * ∑ i, (v i)^2 := by
  calc
    _ = ∑ r, ∑ i, W r i * transform v r * v i := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [sq]
      conv => lhs; lhs; unfold transform
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_mul, show (∑ r, W r i * transform v r) = transform (transform v) i from
        Finset.sum_congr rfl fun r _ => by simp [W, sign, Bool.and_comm]]
      rw [inverse]
      ring

def mask (n : ℕ) (u : Items d k) : Bool :=
  if h : 0 < n ∧ n ≤ card (Index d × Bool) then
    let p := (equivFin (Index d × Bool)).symm ⟨n-1, by omega⟩
    decide (W p.1 u.1 = if p.2 then 1 else -1)
  else false

lemma mask_zero (u : Items d k) : mask 0 u = false := by simp [mask]

def query (r : Index d) (z : Bool) : ℕ := (equivFin _ (r,z)).val + 1

lemma mask_query (r : Index d) (z : Bool) (u : Items d k) :
    mask (query r z) u = decide (W r u.1 = if z then 1 else -1) := by
  have h := (equivFin _ (r,z)).isLt
  simp [Index] at h
  simp [mask, query, h]

def bit (z : Bool) : ℝ := if z then 1 else 0

variable [NeZero k]

def code (T k : ℕ) [NeZero k] (b : Bits d) : TurnstileStream (Items d k) T :=
  blocks T mask (fun u => b u.1)

lemma row (mode : PresenceMode) (b : Bits d) (r : Index d)
    (ht : ∀ z, card (Items d k) * (query r z + 1) ≤ T) :
    distinctCount mode (code T k b) (card (Items d k) * (query r true + 1)) -
    distinctCount mode (code T k b) (card (Items d k) * (query r false + 1)) =
      (k : ℝ) * transform (fun i => bit (b i)) r := by
  unfold code
  rw [read_block _ mask_zero _ _ _ (ht true), read_block _ mask_zero _ _ _ (ht false),
    ← Finset.sum_sub_distrib, Fintype.sum_prod_type]
  unfold transform
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mask_query, decide_eq_true_eq, ↓reduceIte, Bool.false_eq_true]
  rcases signs r i with h | h <;> by_cases hb : b i = true <;> norm_num [h, bit, hb]

def Good {U : Type*} [DecidableEq U] (mode : PresenceMode) (α : ℝ) (x : TurnstileStream U T) : Set (Fin T → ℝ) :=
  {y | ∀ t, |y t - distinctCount mode x (t.val+1)| ≤ α}

lemma good_meas {U : Type*} [DecidableEq U] (mode : PresenceMode) (α : ℝ) (x : TurnstileStream U T) :
    MeasurableSet (Good mode α x) := by
  unfold Good
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun t => measurableSet_le (by fun_prop) measurable_const

def miss (x y : Bool) : ℝ := if x = y then 0 else 1

def guess (k : ℕ) (v : Index d → ℝ) (i : Index d) : Bool :=
  decide ((k : ℝ) * card (Index d) / 2 ≤ transform v i)

lemma recover (v : Index d → ℝ) (b : Bits d)
    (hv : ∀ r, |v r - k * transform (fun i => bit (b i)) r| ≤
      (k : ℝ) * Real.sqrt (card (Index d)) / 8) :
    ∑ i, miss (guess k v i) (b i) ≤ (card (Index d) : ℝ) / 16 := by
  let m : ℝ := card (Index d)
  have hm : 0 < m := by unfold m; positivity
  let e := fun r => v r - k * transform (fun i => bit (b i)) r
  have he : ∑ r, (e r)^2 ≤ m * ((k : ℝ) * Real.sqrt m / 8)^2 := by
    simpa only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, m] using
      (Finset.sum_le_sum (s := Finset.univ) fun r _ =>
        show (e r)^2 ≤ ((k : ℝ) * Real.sqrt m / 8)^2 from
          (sq_le_sq.mpr ((hv r).trans (le_abs_self _))))
  have he' (i) : transform e i = transform v i - k * (m * bit (b i)) := by
    rw [show m * bit (b i) = transform (transform (fun j => bit (b j))) i from
      (inverse (fun j => bit (b j)) i).symm]
    unfold transform e
    simp only [transform, mul_sub, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring
  have hpoint (i) : miss (guess k v i) (b i) * (k * m / 2)^2 ≤ (transform e i)^2 := by
    rw [he']
    unfold guess miss bit
    change (if decide (↑k * m / 2 ≤ transform v i) = b i then (0 : ℝ) else 1) * _ ≤ _
    cases b i <;> by_cases h : ↑k * m / 2 ≤ transform v i <;>
      simp [h] <;> try positivity
    all_goals
      apply sq_le_sq.mpr
      rw [abs_of_nonneg (by positivity : 0 ≤ ↑k * m / 2)]
      exact le_abs.mpr (by first | left; linarith | right; linarith)
  have hk : 0 < k := NeZero.pos k
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (↑k * m / 2)^2)
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum fun i _ => hpoint i).trans ?_
  rw [energy]
  refine (mul_le_mul_of_nonneg_left he hm.le).trans ?_
  change m * (m * _ ^ 2) ≤ m / 16 * _
  rw [div_pow, mul_pow, Real.sq_sqrt hm.le]
  exact le_of_eq (by ring)

def toggle (i : Index d) (b : Bits d) : Bits d := Function.update b i (!b i)

lemma twice (i : Index d) (b : Bits d) : toggle i (toggle i b) = b := by
  ext j
  by_cases h : j = i <;> simp [toggle, h]

lemma neighbors (ht : card (Items d k) ≤ T) (b : Bits d) (i : Index d) :
    AdjChain EventAddRemoveAdj k (code T k b) (code T k (toggle i b)) := by
  let s := ({i} : Finset (Index d)) ×ˢ (Finset.univ : Finset (Fin k))
  have hs : s.card = k := by simp [s]
  have h := block_chain (mask (d := d) (k := k)) ht s (fun u => b u.1)
    (fun u => toggle i b u.1) (by
      rintro ⟨j,l⟩ hj
      simp [s] at hj
      simp [toggle, Ne.symm hj])
  rw [hs] at h
  exact h

omit [NeZero k] [Fintype U] [DecidableEq U] [Nonempty U] in
lemma group_bound {M : TurnstileStream U T → Measure (Fin T → ℝ)}
    {ε δ : ℝ} (dp : ProbApproxDP M EventAddRemoveAdj ε δ)
    (hk : k * ε ≤ 1) (hd : δ ≤ ε / 100)
    {x y} (hc : AdjChain EventAddRemoveAdj k x y)
    {E : Set (Fin T → ℝ)} (hE : MeasurableSet E) :
    (M x).real E ≤ 3 * (M y).real E + 3 / 100 := by
  let := dp.1 x
  let := dp.1 y
  have he : Real.exp (k * ε) ≤ 3 :=
    (Real.exp_le_exp.mpr hk).trans (by linarith [Real.exp_one_lt_d9])
  have hd0 := dp.2.2.1
  have h := approxDP_toReal (dp.2.2.2.group_privacy hd0 k)
    (mul_nonneg (Finset.sum_nonneg fun _ _ => Real.exp_nonneg _) hd0) hc hE
  refine h.trans (add_le_add (mul_le_mul_of_nonneg_right he ENNReal.toReal_nonneg) ?_)
  have hs : ∑ j ∈ Finset.range k, Real.exp (j * ε) ≤ (k : ℝ) * 3 := by
    simpa using Finset.sum_le_card_nsmul (Finset.range k) (fun j => Real.exp (j * ε)) 3
      (fun j hj => (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (Finset.mem_range.mp hj).le) dp.2.1)).trans he)
  refine (mul_le_mul hs hd hd0 (by positivity)).trans ?_
  linarith

/-- Sum the privacy inequalities over directed edges of the Boolean cube.
Correct guesses are counted only on successful transcripts. -/
lemma cube (μ : Bits d → Measure (Fin T → ℝ)) (hp : ∀ b, IsProbabilityMeasure (μ b))
    (G : Bits d → Set (Fin T → ℝ)) (hG : ∀ b, MeasurableSet (G b))
    (a : (Fin T → ℝ) → Bits d) (ha : ∀ i z, MeasurableSet {y | a y i = z})
    (hm : 16 ≤ card (Index d))
    (hs : ∀ b, 2 / 3 ≤ (μ b).real (G b))
    (hr : ∀ b y, y ∈ G b → ∑ i, miss (a y i) (b i) ≤ (card (Index d) : ℝ) / 16)
    (hd : ∀ b i E, MeasurableSet E →
      (μ b).real E ≤ 3 * (μ (toggle i b)).real E + 3 / 100) : False := by
  classical
  have oneInt {S : Set (Fin T → ℝ)} (h : MeasurableSet S) {ν : Measure (Fin T → ℝ)} :
      (∫ x, S.indicator (fun _ => (1 : ℝ)) x ∂ν) = ν.real S :=
    integral_indicator_one h
  let m : ℝ := card (Index d)
  have hm' : 16 ≤ m := by unfold m; exact_mod_cast hm
  let E := fun b i => G b ∩ {y | a y i = b i}
  have me (b i) : MeasurableSet (E b i) := (hG b).inter (ha i _)
  let A := fun b i => (μ b).real (E b i)
  let B := fun b i => (μ b).real (E (toggle i b) i)
  have lower (b) : 5 * m / 8 ≤ ∑ i, A b i := by
    let := hp b
    have le (y) : (15*m/16) * (G b).indicator (fun _ => (1 : ℝ)) y ≤
        ∑ i, (E b i).indicator (fun _ => (1 : ℝ)) y := by
      by_cases hy : y ∈ G b
      · have he (i) : (E b i).indicator (fun _ => (1 : ℝ)) y = 1 - miss (a y i) (b i) := by
          by_cases h : a y i = b i <;> simp [E, Set.indicator, miss, hy, h]
        simp only [he, Set.indicator_of_mem hy, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
        unfold m
        linarith [hr b y hy]
      · simp [Set.indicator, E, hy]
    have hi (i) (_ : i ∈ Finset.univ) := (integrable_const (μ := μ b) (1 : ℝ)).indicator (me b i)
    have h := integral_mono (((integrable_const (μ := μ b) (1 : ℝ)).indicator
      (hG b)).const_mul (15*m/16)) (integrable_finsetSum _ hi) le
    rw [integral_const_mul, oneInt (hG b), integral_finsetSum _ hi] at h
    simp only [oneInt (me b _)] at h
    exact le_trans (by nlinarith [mul_le_mul_of_nonneg_left (hs b) (show 0 ≤ m by linarith)]) h
  have upper (b) : ∑ i, B b i ≤ m/16 + 1 := by
    let := hp b
    have le (y) : ∑ i, (E (toggle i b) i).indicator (fun _ => (1 : ℝ)) y ≤ m/16 + 1 := by
      by_cases h : ∃ j, y ∈ G (toggle j b)
      · obtain ⟨j,hj⟩ := h
        have hpt (i) : (E (toggle i b) i).indicator (fun _ => (1 : ℝ)) y ≤
            miss (a y i) (toggle j b i) + if i = j then 1 else 0 := by
          by_cases e : i = j
          · unfold Set.indicator miss
            split_ifs <;> norm_num
          · simp only [E, Set.indicator, Set.mem_inter_iff, Set.mem_ofPred_eq, toggle,
              Function.update_self, Function.update_of_ne e, miss, e, ↓reduceIte]
            cases a y i <;> cases b i <;> simp <;> split <;> norm_num
        refine (Finset.sum_le_sum fun i _ => hpt i).trans ?_
        rw [Finset.sum_add_distrib]
        simpa [m] using add_le_add_left (hr _ y hj) (1 : ℝ)
      · push Not at h
        simp [E, Set.indicator, h]
        linarith
    have hi (i) (_ : i ∈ Finset.univ) :=
      (integrable_const (μ := μ b) (1 : ℝ)).indicator (me (toggle i b) i)
    have h := integral_mono (integrable_finsetSum _ hi) (integrable_const (m/16+1)) le
    rw [integral_finsetSum _ hi] at h
    simpa only [oneInt (me _ _), integral_const, probReal_univ, one_smul] using h
  have edge (i) : ∑ b, A b i ≤ ∑ b, (3 * B b i + 3/100) := by
    let e : Bits d ≃ Bits d := ⟨toggle i, toggle i, twice i, twice i⟩
    rw [← Equiv.sum_comp e (fun b => 3 * B b i + 3/100)]
    apply Finset.sum_le_sum
    intro b _
    simpa only [B, e, Equiv.coe_fn_mk, twice] using hd b i _ (me b i)
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => edge i
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i b => 3 * B b i + 3/100)] at h
  refine (not_lt_of_ge h) (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun b _ => ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  change 3 * _ + m * _ < _
  linarith [lower b, upper b]

/-- The Hadamard obstruction applies even without a causality assumption. -/
theorem hadamard_lower {ε δ α : ℝ} (mode : PresenceMode)
    (hm : 16 ≤ card (Index d)) (ht : 5 * k * card (Index d)^2 ≤ T)
    (hk : k * ε ≤ 1) (hd : δ ≤ ε / 100)
    (M : TurnstileStream (Items d k) T → Measure (Fin T → ℝ))
    (dp : ProbApproxDP M EventAddRemoveAdj ε δ ∨ ProbApproxDP M EventReplaceAdj ε δ)
    (acc : ∀ x, IsStrictTurnstile x → 2 / 3 ≤ (M x).real (Good mode α x)) :
    (k : ℝ) * Real.sqrt (card (Index d)) / 16 < α := by
  have hp : ProbApproxDP M EventAddRemoveAdj ε δ := by
    rcases dp with h|h
    · exact h
    · exact ⟨h.1, h.2.1, h.2.2.1, fun x y e => h.2.2.2 x y
        (eventAddRemoveAdj_implies_eventReplaceAdj e)⟩
  have hlen : card (Items d k) * (card (Index d × Bool) + 1) ≤ T := by
    refine le_trans ?_ ht
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    nlinarith [Nat.mul_le_mul_right k (show card (Index d) ≤ card (Index d)^2 by nlinarith)]
  have hn : card (Items d k) ≤ T := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hlen
  have hq (r : Index d) (z : Bool) : card (Items d k) * (query r z + 1) ≤ T :=
    le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (equivFin _ (r,z)).isLt 1)) hlen
  let t := fun r z => (⟨card (Items d k) * (query r z + 1) - 1,
    by have h := hq r z; have : 0 < card (Items d k) * (query r z + 1) := by positivity
       omega⟩ : Fin T)
  have te (r z) : (t r z).val + 1 = card (Items d k) * (query r z + 1) :=
    Nat.sub_add_cancel (by exact Nat.mul_pos card_pos (Nat.succ_pos _))
  let v := fun (y : Fin T → ℝ) r => y (t r true) - y (t r false)
  by_contra! hα
  refine cube (fun b => M (code T k b)) (fun b => hp.1 _) (fun b => Good mode α (code T k b))
    (fun b => good_meas _ _ _) (fun y => guess k (v y)) ?_ hm
    (fun b => acc _ (blocks_strict mask mask_zero _)) ?_
    (fun b i _ h => group_bound hp hk hd (neighbors hn b i) h)
  · intro i z
    have h : Measurable (fun y => transform (v y) i) := by
      unfold transform v
      fun_prop
    cases z <;> simp only [guess, decide_eq_true_eq, decide_eq_false_iff_not, not_le]
    · exact measurableSet_lt h measurable_const
    · exact measurableSet_le measurable_const h
  · intro b y hy
    refine recover _ _ fun r => ?_
    have h₁ := abs_le.mp (hy (t r true))
    have h₂ := abs_le.mp (hy (t r false))
    rw [te] at h₁ h₂
    dsimp only [v]
    rw [← row mode b r (hq r)]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

variable {V : Type*} [DecidableEq V]

def renameStream (e : U ↪ V) (x : TurnstileStream U T) : TurnstileStream V T :=
  fun t => match x t with
    | .insert u => .insert (e u)
    | .delete u => .delete (e u)
    | .noop => .noop

omit [Fintype U] [Nonempty U] [DecidableEq U] [DecidableEq V] in
lemma rename_adj (e : U ↪ V) {x y : TurnstileStream U T} (h : EventAddRemoveAdj x y) :
    EventAddRemoveAdj (renameStream e x) (renameStream e y) := by
  rcases h with rfl | ⟨t, h, h'⟩
  · exact .inl rfl
  · refine .inr ⟨t, fun s hs => by simp [renameStream, h s hs], ?_⟩
    rcases h' with h'|h' <;> simp [renameStream, h']

omit [Fintype U] [Nonempty U] in
lemma rename_count (e : U ↪ V) (x : TurnstileStream U T) (t : ℕ) (u : U) :
    prefixCount (renameStream e x) t (e u) = prefixCount x t u := by
  unfold prefixCount
  refine Finset.sum_congr rfl fun s _ => ?_
  cases hx : x s <;> simp [renameStream, hx, deltaEvent]

omit [Nonempty U] [DecidableEq U] in
lemma rename_support (e : U ↪ V) (x : TurnstileStream U T) :
    activeUniverse (renameStream e x) ⊆ Finset.univ.map e := by
  intro v hv
  obtain ⟨s,hs⟩ := (mem_activeUniverse_iff _ _).mp hv
  cases hx : x s <;> simp [renameStream, hx, TurnstileEvent.item?] at hs
  all_goals exact Finset.mem_map.mpr ⟨_, Finset.mem_univ _, hs⟩

omit [Nonempty U] [Fintype U] [DecidableEq U] in
lemma restrict_dp (e : U ↪ V) {ε δ : ℝ} {M : TurnstileStream V T → Measure (Fin T → ℝ)}
    (dp : ProbApproxDP M EventAddRemoveAdj ε δ ∨ ProbApproxDP M EventReplaceAdj ε δ) :
    ProbApproxDP (M ∘ renameStream e) EventAddRemoveAdj ε δ := by
  rcases dp with h|h
  · exact ⟨fun _ => h.1 _, h.2.1, h.2.2.1, fun _ _ a => h.2.2.2 _ _ (rename_adj e a)⟩
  · exact ⟨fun _ => h.1 _, h.2.1, h.2.2.1, fun _ _ a => h.2.2.2 _ _
      (eventAddRemoveAdj_implies_eventReplaceAdj (rename_adj e a))⟩

omit [Nonempty U] in
lemma restrict_acc (e : U ↪ V) {α p : ℝ} {mode : PresenceMode}
    {M : TurnstileStream V T → Measure (Fin T → ℝ)}
    (acc : ∀ x, IsStrictTurnstile x → p ≤ (M x).real (Good mode α x))
    (x : TurnstileStream U T) (hx : IsStrictTurnstile x) :
    p ≤ ((M ∘ renameStream e) x).real (Good mode α x) := by
  have hs : IsStrictTurnstile (renameStream e x) := by
    intro t v
    by_cases h : v ∈ activeUniverse (renameStream e x)
    · obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp (rename_support e x h)
      rw [rename_count]
      exact hx t u
    · rw [prefixCount_eq_zero_of_not_mem_activeUniverse _ _ h]
  have hc (t) : distinctCount mode (renameStream e x) t = distinctCount mode x t := by
    unfold distinctCount
    rw [distinctCountInt_eq_sum_superset _ _ _ (rename_support e x),
      distinctCountInt_eq_sum_superset mode x t (Finset.subset_univ _), Finset.sum_map]
    simp only [rename_count]
  simpa only [Good, hc, Function.comp_apply] using acc _ hs

def copies (ε : ℝ) : ℕ := ⌊1 / ε⌋₊

def depth (T : ℕ) (ε : ℝ) : ℕ := Nat.log 4 (T / (5 * copies ε))

lemma copies_bounds {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) :
    1 ≤ copies ε ∧ copies ε * ε ≤ 1 ∧ 1 ≤ 2 * copies ε * ε := by
  have h : 1 ≤ copies ε := (Nat.one_le_floor_iff _).mpr ((le_div_iff₀ he).mpr (by linarith))
  have h' : (1 : ℝ) ≤ copies ε := by exact_mod_cast h
  refine ⟨h, (le_div_iff₀ he).mp (Nat.floor_le (by positivity)), (div_le_iff₀ he).mp ?_⟩
  exact (Nat.lt_floor_add_one (1 / ε)).le.trans (by change (copies ε : ℝ) + 1 ≤ _; linarith)

lemma dimensions {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) (ht : 1280 ≤ T * ε) :
    16 ≤ card (Index (depth T ε)) ∧
    5 * copies ε * card (Index (depth T ε))^2 ≤ T ∧
    T < 20 * copies ε * card (Index (depth T ε))^2 := by
  obtain ⟨hk,hk',_⟩ := copies_bounds he he'
  have h : 256 ≤ T / (5 * copies ε) := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    have hh : (256 : ℝ) * (5 * copies ε) ≤ T := by
      apply le_of_mul_le_mul_right _ he
      linarith
    exact_mod_cast hh
  rw [size]
  unfold depth
  have hl := Nat.pow_log_le_self 4 (show T / (5 * copies ε) ≠ 0 by omega)
  have hu := Nat.lt_pow_succ_log_self (b := 4) (by decide) (T / (5 * copies ε))
  rw [pow_succ] at hu
  rw [← pow_mul, Nat.mul_comm _ 2, pow_mul, show (2:ℕ)^2 = 4 by decide]
  refine ⟨?_, ?_, ?_⟩
  · exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ depth T ε from
      Nat.log_mono_right (b := 4) h)
  · rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le (by omega)).mp hl
  · have hh := (Nat.div_lt_iff_lt_mul (by omega : 0 < 5 * copies ε)).mp hu
    convert hh using 1
    ring

lemma fourth_root_bound {ε : ℝ} (he : 0 < ε) {m n : ℕ}
    (hn : 1 ≤ 2 * n * ε) (ht : T < 20 * n * m^2) :
    ((T : ℝ) ^ ((1 : ℝ)/4) / ε ^ ((3 : ℝ)/4)) / 64 ≤
      (n : ℝ) * Real.sqrt m / 16 := by
  have ht' : (T : ℝ) ≤ 20 * n * (m : ℝ)^2 := by exact_mod_cast ht.le
  have hc := pow_le_pow_left₀ (by norm_num) hn 3
  have hh := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 20 * (n : ℝ) * (m : ℝ)^2)
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity)
  have heq : ((T : ℝ) ^ ((1 : ℝ)/4) / ε ^ ((3 : ℝ)/4)) ^ 4 = (T : ℝ) / ε^3 := by
    rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
        ← Real.rpow_natCast, ← Real.rpow_mul he.le]
    norm_num
  rw [div_pow, heq, div_pow, mul_pow, show Real.sqrt (m : ℝ)^4 = (m : ℝ)^2 by
    rw [show 4 = 2 * 2 by decide, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]]
  field_simp
  linarith [show 0 ≤ (n : ℝ)^4 * (m : ℝ)^2 * ε^3 by positivity]

/-- Large horizons, with the exact dyadic obstruction and a uniform rate. -/
theorem event_quarter_lower {ε δ α : ℝ} (he : 0 < ε) (he' : ε ≤ 1) (hd : δ ≤ ε/100)
    (ht : 1280 ≤ T * ε) (mode : PresenceMode)
    (names : Items (depth T ε) (copies ε) ↪ V)
    (M : TurnstileStream V T → Measure (Fin T → ℝ))
    (dp : ProbApproxDP M EventAddRemoveAdj ε δ ∨ ProbApproxDP M EventReplaceAdj ε δ)
    (acc : ∀ x, IsStrictTurnstile x → 2 / 3 ≤ (M x).real (Good mode α x)) :
    (copies ε : ℝ) * Real.sqrt (card (Index (depth T ε))) / 16 < α ∧
    ((T : ℝ) ^ ((1 : ℝ)/4) / ε ^ ((3 : ℝ)/4)) / 64 < α := by
  obtain ⟨hk,hk',hk''⟩ := copies_bounds he he'
  let : NeZero (copies ε) := ⟨by omega⟩
  obtain ⟨hm,hl,hu⟩ := dimensions he he' ht
  have h := hadamard_lower mode hm hl hk' hd _ (.inl (restrict_dp names dp))
    (restrict_acc names acc)
  exact ⟨h, lt_of_le_of_lt (fourth_root_bound he hk'' hu) h⟩

/-- A single insertion block gives the linear obstruction for small horizons. -/
theorem event_linear_lower {ε δ α : ℝ} (he : 0 < ε) (he' : ε ≤ 1) (hd : δ ≤ ε/100)
    (ht : T * ε < 1280) (hT : 1 ≤ T) (mode : PresenceMode)
    (names : Fin (min (copies ε) T) ↪ V)
    (M : TurnstileStream V T → Measure (Fin T → ℝ))
    (dp : ProbApproxDP M EventAddRemoveAdj ε δ ∨ ProbApproxDP M EventReplaceAdj ε δ)
    (acc : ∀ x, IsStrictTurnstile x → 9 / 10 ≤ (M x).real (Good mode α x)) :
    (T : ℝ) / 5120 ≤ α := by
  obtain ⟨hk,hk',hk''⟩ := copies_bounds he he'
  let n := min (copies ε) T
  have hn : 0 < n := by unfold n; omega
  let : NeZero n := ⟨hn.ne'⟩
  have hnT : card (Fin n) ≤ T := by rw [Fintype.card_fin]; exact min_le_right _ _
  have hnε : n * ε ≤ 1 := (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (min_le_left (copies ε) T)) he.le).trans hk'
  have ht' : (T : ℝ) ≤ 2560 * n := by
    unfold n
    rw [Nat.cast_min]
    rcases le_total (copies ε : ℝ) T with h|h
    · rw [min_eq_left h]
      apply le_of_mul_le_mul_right _ he
      linarith
    · rw [min_eq_right h]
      linarith [Nat.cast_nonneg (α := ℝ) T]
  let q := fun (_ : ℕ) (_ : Fin n) => false
  let x := fun z => blocks T q (fun _ => z)
  let N := M ∘ renameStream names
  have hp := restrict_dp names dp
  have hs (z) : 9/10 ≤ (N (x z)).real (Good mode α (x z)) :=
    restrict_acc names acc _ (blocks_strict q (fun _ => rfl) _)
  have hc : AdjChain EventAddRemoveAdj n (x false) (x true) := by
    have h := block_chain q hnT Finset.univ (fun _ => false) (fun _ => true) (by simp)
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact h
  have h := group_bound hp hnε hd hc (good_meas mode α (x false))
  let : IsProbabilityMeasure (N (x true)) := hp.1 _
  by_contra! hα
  have hsub : Good mode α (x false) ⊆ (Good mode α (x true))ᶜ := by
    intro y hy hy'
    let t : Fin T := ⟨n-1, by simp only [Fintype.card_fin] at hnT; omega⟩
    have e : t.val+1 = n := Nat.sub_add_cancel hn
    have hq (z) : distinctCount mode (x z) n = if z then 0 else (n : ℝ) := by
      have hh := read_block q (fun _ => rfl) (fun _ => z) mode 0
        (by simpa using hnT : card (Fin n) * (0+1) ≤ T)
      cases z <;> simpa [q, x] using hh
    have a := abs_le.mp (hy t)
    have b := abs_le.mp (hy' t)
    rw [e, hq] at a b
    norm_num at a b
    linarith
  have hle := measureReal_mono (μ := N (x true)) hsub
  rw [measureReal_compl (good_meas _ _ _), probReal_univ] at hle
  change (N (x false)).real _ ≤ 3 * (N (x true)).real _ + _ at h
  linarith [hs true, hs false]

omit [DecidableEq V] in
lemma enough_names {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) (ht : 1280 ≤ T * ε)
    (names : Fin T ↪ V) :
    Nonempty (Items (depth T ε) (copies ε) ↪ V) := by
  obtain ⟨hm,hl,_⟩ := dimensions he he' ht
  have hn : card (Items (depth T ε) (copies ε)) ≤ T := by
    refine le_trans ?_ hl
    rw [Fintype.card_prod, Fintype.card_fin]
    have h : card (Index (depth T ε)) ≤ 5 * card (Index (depth T ε))^2 := by nlinarith
    nlinarith [Nat.mul_le_mul_right (copies ε) h]
  exact ⟨(Fintype.equivFin _).toEmbedding.trans ((Fin.castLEEmb hn).trans names)⟩

/-- Uniform lower bound over all positive horizons, including saturation. -/
theorem event_min_lower {ε δ α : ℝ} (he : 0 < ε) (he' : ε ≤ 1) (hd : δ ≤ ε/100)
    (hT : 1 ≤ T) (mode : PresenceMode) (names : Fin T ↪ V)
    (M : TurnstileStream V T → Measure (Fin T → ℝ))
    (dp : ProbApproxDP M EventAddRemoveAdj ε δ ∨ ProbApproxDP M EventReplaceAdj ε δ)
    (acc : ∀ x, IsStrictTurnstile x → 9 / 10 ≤ (M x).real (Good mode α x)) :
    min ((T : ℝ)/5120) (((T : ℝ)^((1 : ℝ)/4) / ε^((3 : ℝ)/4))/64) ≤ α := by
  rcases lt_or_ge (T * ε) 1280 with h|h
  · exact min_le_of_left_le (event_linear_lower he he' hd h hT mode
      ((Fin.castLEEmb (min_le_right _ _)).trans names) M dp acc)
  · obtain ⟨e⟩ := enough_names he he' h names
    exact min_le_of_right_le (event_quarter_lower he he' hd h mode e M dp
      (fun x hx => le_trans (by norm_num) (acc x hx))).2.le

lemma success {μ : Measure (Fin T → ℝ)} [IsProbabilityMeasure μ]
    {β α : ℝ} (hb : 0 ≤ β) {mode : PresenceMode} {x : TurnstileStream V T}
    (h : μ {y | ∃ t : Fin T, α < |y t - distinctCount mode x (t.val+1)|} ≤ ENNReal.ofReal β) :
    1 - β ≤ μ.real (Good mode α x) := by
  have he : (Good mode α x)ᶜ = {y | ∃ t : Fin T, α < |y t - distinctCount mode x (t.val+1)|} := by
    ext y
    simp [Good]
  rw [← he] at h
  have h' : μ.real (Good mode α x)ᶜ ≤ β :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans (ENNReal.toReal_ofReal hb).le
  rw [measureReal_compl (good_meas _ _ _), probReal_univ] at h'
  linarith

/-- Two-sided bounds at the same privacy parameters and simultaneous success level.
The lower bound uses only strict streams, and the upper bound covers all streams. -/
theorem turnstile_two_sided {ε δ : ℝ} (he : 0 < ε) (he' : ε ≤ 1) (hd0 : 0 < δ)
    (hd : δ ≤ ε/100) (hT : 1 ≤ T) (mode : PresenceMode) (names : Fin T ↪ V) :
    (∃ M : TurnstileStream V T → Measure (Fin T → ℝ),
      IsOnline M ∧ ProbApproxDP M EventReplaceAdj ε δ ∧ ProbApproxDP M EventAddRemoveAdj ε δ ∧
      ∀ x, 9 / 10 ≤ (M x).real (Good mode (arbErrorBound T ε δ (1/10)) x)) ∧
    arbErrorBound T ε δ (1/10) ≤ min (T : ℝ)
      (4000 * (treeDepth T : ℝ) * Real.sqrt (treeDepth T : ℝ) * (embedB T : ℝ) *
        (calL T (1/10) + 1) * Real.log (1/δ) * ((T : ℝ)^((1 : ℝ)/4) / ε^((3 : ℝ)/4))) ∧
    ∀ (M : TurnstileStream V T → Measure (Fin T → ℝ)) (α : ℝ), IsOnline M →
      (ProbApproxDP M EventAddRemoveAdj ε δ ∨ ProbApproxDP M EventReplaceAdj ε δ) →
      (∀ x, IsStrictTurnstile x → 9 / 10 ≤ (M x).real (Good mode α x)) →
      min ((T : ℝ)/5120) (((T : ℝ)^((1 : ℝ)/4) / ε^((3 : ℝ)/4))/64) ≤ α := by
  have hd' : δ ≤ 1/2 := by linarith
  obtain ⟨M,ho,hr,ha,hs⟩ := arbitraryUniverse_quarterPower_theorem (U := V)
    (β := 1/10) hT he he' hd0 hd' (by norm_num) (by norm_num) mode
  refine ⟨⟨M,ho,hr,ha,fun x => ?_⟩, le_min (min_le_left _ _)
    (arbErrorBound_quarterPower_rate hT he he' hd0 hd' (by norm_num) (by norm_num)),
    fun N _ _ => event_min_lower he he' hd hT mode names N⟩
  let := ha.1 x
  exact le_trans (by norm_num) (success (by norm_num) (hs x))

/-- At the sublinear upper-bound witness, even half a million units of
simultaneous error are insufficient for two-thirds success. -/
theorem event_lower_witness :
    let T : ℕ := 2^100
    let δ := (T : ℝ)^(-2 : ℤ)
    let r := arbErrorBound T 1 δ (1/4)
    r < (T : ℝ)/2 ∧
    (∃ M : TurnstileStream (Fin T) T → Measure (Fin T → ℝ),
      IsOnline M ∧ ProbApproxDP M EventReplaceAdj 1 δ ∧ ProbApproxDP M EventAddRemoveAdj 1 δ ∧
      ∀ x, 3/4 ≤ (M x).real (Good .threshold r x)) ∧
    ∀ (M : TurnstileStream (Fin T) T → Measure (Fin T → ℝ)) (α : ℝ),
      (ProbApproxDP M EventAddRemoveAdj 1 δ ∨ ProbApproxDP M EventReplaceAdj 1 δ) →
      (∀ x, IsStrictTurnstile x → 2/3 ≤ (M x).real (Good .threshold α x)) →
      524288 < α := by
  intro T δ r
  obtain ⟨hr,⟨M,ho,hp,ha,hs⟩,_⟩ := witness_hg05_sublinear_nontrivial
  refine ⟨hr,⟨M,ho,hp,ha,fun x => ?_⟩,?_⟩
  · let := ha.1 x
    exact le_trans (by norm_num) (success (by norm_num) (hs x))
  intro N α dp acc
  have ht : 1280 ≤ (T : ℝ) * 1 := by norm_num [T]
  obtain ⟨e⟩ := enough_names (by norm_num) le_rfl ht (Function.Embedding.refl (Fin T))
  have h := (event_quarter_lower (by norm_num) le_rfl (by norm_num [δ,T])
    ht .threshold e N dp acc).2
  refine lt_of_le_of_lt ?_ h
  have he : (T : ℝ)^((1 : ℝ)/4) = 524288 * 64 := by
    have eq : (T : ℝ) = (2 : ℝ)^100 := by norm_num [T]
    rw [eq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show (↑(100 : ℕ) : ℝ) * (1/4) = ↑(25 : ℕ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [he]
  norm_num

end Reconstruction
end

#print axioms DPTheory.HG05.Reconstruction.hadamard_lower
#print axioms DPTheory.HG05.Reconstruction.event_quarter_lower
#print axioms DPTheory.HG05.Reconstruction.event_linear_lower
#print axioms DPTheory.HG05.Reconstruction.event_min_lower
#print axioms DPTheory.HG05.Reconstruction.turnstile_two_sided
#print axioms DPTheory.HG05.Reconstruction.event_lower_witness

end DPTheory.HG05

/-! ## Section 8: Kernel Axiom Verification and Automated Audit Gate -/

#print axioms DPTheory.HG05.shiftOp_embedVec
#print axioms DPTheory.HG05.ip_readoutVec_embedVec
#print axioms DPTheory.HG05.hNorm_readoutVec_le_sqrt_two_mul
#print axioms DPTheory.HG05.projBall_step_nonexpansive
#print axioms DPTheory.HG05.projBall_progress_le
#print axioms DPTheory.HG05.oneAtom_step_mgf_le_one
#print axioms DPTheory.HG05.adaptivePMF_mgf_le_one
#print axioms DPTheory.HG05.adaptivePMF_epsDeltaClose
#print axioms DPTheory.HG05.abs_levelDiscrepancy_sub_le
#print axioms DPTheory.HG05.learner_potential_invariant
#print axioms DPTheory.HG05.learner_good_noise_accuracy
#print axioms DPTheory.HG05.fixedLearnerTranscript_probApproxDP
#print axioms DPTheory.HG05.fixedLearnerMech_isOnline
#print axioms DPTheory.HG05.light_add_heavy_eq_distinctCount
#print axioms DPTheory.HG05.exists_slot_perm_matching
#print axioms DPTheory.HG05.fixedUniverse_main_theorem
#print axioms DPTheory.HG05.fixedErrorBound_rate
#print axioms DPTheory.HG05.arbMech_isOnline
#print axioms DPTheory.HG05.arbTranscript_probApproxDP
#print axioms DPTheory.HG05.arbitraryUniverse_quarterPower_theorem
#print axioms DPTheory.HG05.arbErrorBound_quarterPower_rate
#print axioms DPTheory.HG05.strictTurnstile_quarterPower_corollary
#print axioms DPTheory.HG05.zero_measure_not_probApproxDP
#print axioms DPTheory.HG05.deterministic_distinctCount_not_probApproxDP
#print axioms DPTheory.HG05.clairvoyant_not_isOnline
#print axioms DPTheory.HG05.embedVec_nonvacuity_witness
#print axioms DPTheory.HG05.projBall_needed_witness
#print axioms DPTheory.HG05.nonvacuity_arbitraryUniverse_witness
#print axioms DPTheory.HG05.witness_hg05_sublinear_nontrivial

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
  logInfo m!"HG05_TurnstileQuarterPower automated axiom gate PASSED: {checked} declarations axiom-checked ({unsafeExempted} compiler-generated ctorIdx._impl unsafe {unsafeNoun} and {partialExempted} compiler-generated _unsafe_rec partial {partialNoun} verified and still axiom-checked); 0 custom axioms, 0 opaque declarations, 0 user partial definitions, 0 user unsafe/extern/implemented_by; all axioms ⊆ \{propext, Classical.choice, Quot.sound}."
