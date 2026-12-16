/-
Copyright (c) 2026 DPTheory Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DPTheory
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Nat.Log
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Algebra.Polynomial.Eval.Defs
meta import Lean.Util.CollectAxioms

/-!
# Paper 7: Unconditional Space–Accuracy–Privacy Tradeoffs for User-Level Streaming and Pan-Private Data Analysis
(`DPTheory.Papers.Paper07_StreamingPanDP`)

This module formalizes the core mathematical definitions and theorems of
*Unconditional Space–Accuracy–Privacy Tradeoffs for User-Level Streaming and Pan-Private Data
Analysis* (`sources/prob09_book.tex`, DP Open Problem #09) on top of the audited `DPTheory` stack
(`ProbPureDP`, `ProbApproxDP`, `ApproxDP.group_privacy`, `HammingAdj`, `AdjChain`, `boltzmannPMF`,
`discLapPMF`, `discLapMech`).

## Theorem-by-Theorem Coverage Table

| Paper Result | Lean Declaration(s) | Status & Exact Scope |
|---|---|---|
| Definitions 1.1–1.2, Lemma 1.3 | `EventSubstAdj`, `EventAddRemoveAdj`, `EventAdj`, `UserAddRemoveAdj`, `BoundedUserAdj`, `OnePerUser`, `MultiPassStreamingAlg`, `OnePassStreamingAlg`, `PanPrivate`, `PanPrivateFixed`, `two_sided_group_privacy_upper`, `two_sided_group_privacy_lower` | Formalized (`PMF`-based models; discrete σ-algebras required for raw state/output disclosure) |
| Theorem 1 (Binary Sum) | `thm1_param_bounds`, `streamToBlackboard`, `theorem1_disj_reduction_solves`, `theorem1_multipass_lower_bound` | Formalized for Binary Sum; parametric in the external Gronemeier–Jayram (2009) `DISJ_{M,L'}` blackboard lower bound `hGJ` at `(thm1_M T ε Δ, thm1_L' ε Δ)` (zero custom axioms) |
| Appendix A, Task 2 (Rank Margin Component) | `binaryMedian_rank_margins` | Component lemma only (deterministic rank-margin separation given lengths/zero-counts; full 4-copy protocol and `M > T/(8g)` parameters not formalized) |
| Theorem 2 (1-Pass Pure-DP Bucket-Capping) | `polyHashEval`, `card_filter_polyHashEval_eq`, `polyHash_bucket_overflow_card_le`, `discLapPMF_real_tail_le`, `bucketSum_user_sensitivity`, `bucketCappingMech_probPureDP`, `theorem2_bucketCapping_endToEnd` | Formalized end-to-end for Binary Sum (discrete Laplace variant with cap `C = ⌊ε Δ / ln(4/β)⌋₊`, replacing continuous-Laplace `ln(2/β)`): succinct `GF(2^r)` degree-`< k` polynomial hash, both cap regimes (`C > T` and `C ≤ T`), real-`Δ` rounding + probabilistic overflow union bound, exact seed + counter bit bound; singleton tasks (`1`-Item Heavy Hitters / `‖f‖_p`) follow via the all-true specialization (`binarySum_eq_length_of_all_true`, `lp_norm_one_item_eq`) |
| Proposition B.1(2) (Two-Array Binary Median) | `twoArrayMedianMech_probPureDP`, `twoArrayMedian_rank_error`, `theorem2_binaryMedian_endToEnd` | Formalized end-to-end as a 1-pass `MultiPassStreamingAlg` with exact `(ε, 0)`-DP, `(1 - β)` rank-error guarantee, and `2×` space bound |
| Theorem 3 (Boyer–Moore Star-Graph & DP Majority) | `BMState.update_one_lipschitz`, `BMState.run_sensitivity_subst`, `BMState.run_sensitivity_addRemove`, `BMState.run_sensitivity_eventAdj`, `BMState.run_majority_invariant`, `BMState.bmApproxMech_probApproxDP_eventAdj`, `BMState.bmApproxMech_utility`, `BMState.bmPureMech_probPureDP_eventAdj`, `BMState.bmPureMech_utility`, `BMState.bmApproxStreamingAlg_endToEnd`, `BMState.bmPureStreamingAlg_endToEnd` | Formalized end-to-end with finite-state `⌈log₂ d⌉ + ⌈log₂(T + 1)⌉`-bit streaming machines under full mixed `EventAdj`; Part (3a) uses discrete Laplace (`discLapPMF (ε / 2)`) with threshold `2 + ⌈2 ln(2/δ)/ε⌉₊` and doubled excess `2 + ⌈2 ln(2/δ)/ε⌉₊ + ⌈2 ln(1/β)/ε⌉₊` |
| Lemma 5.1 & Theorem 4 (Twin-Block `F_p` Pan-Privacy Lower Bound) | `lemma_paley_zygmund_matrix`, `twinBlock_Fp_identity`, `twinBlock_sym_diff`, `dp_avg_coord_accuracy_le`, `theorem4_master_pan_privacy_bound`, `theorem4_cor_F0`, `theorem4_cor_Fp_superlinear`, `theorem4_cor_lp_norm` | Formalized unconditionally (zero external hypotheses) for `F_p`, `F_0`, superlinear `F_p`, and sensitivity-1 `‖f‖_p` (`1 < p < 2`) |
| Theorem D.2 (`thm:app-2phase`, Pan-Private `0.8`-Majority) | `PairwiseCollisionHash`, `affineGF2Hash`, `affineGF2Hash_seed_bits`, `twoPhase_privacy_collision_bound`, `twoPhase_utility_collision_bound`, `twoPhase_path_independence`, `twoPhase_ideal_coupling_eq`, `twoPhaseAlg_panPrivate`, `twoPhaseAlg_utility`, `TwoPhaseFiniteState`, `twoPhaseAlg_reachable_in_finiteState`, `twoPhaseFiniteState_space_bits`, `twoPhase_minN`, `twoPhase_sufficient_n`, `theoremD2_endToEnd` | Formalized end-to-end: parametric privacy/utility for every `PairwiseCollisionHash`, plus unconditional `theoremD2_endToEnd` instantiating `affineGF2Hash` (`2 max(⌈log₂ d⌉, ℓ)`-bit seed), reachable finite-state bit bound, and a conservative log-squared `d`-independent sufficient stream length `twoPhase_minN` (`⌈10000 (ln(20/(ε min(δ, β))))² / ε⌉₊`; sharper paper `Θ` rate not certified) |

## Section-by-Section Summary

1. **Section 1 — Formal Streaming Models, Adjacency, Pan-Privacy, and Two-Sided Group Privacy**
   (Section 1.1, Definitions 1.1–1.2, Lemma 1.3):
   * Event-level streams (`EventStream`, `EventSubstAdj`, `EventAddRemoveAdj`, `EventAdj`) and
     user-level streams (`UserStream`, `BoundedUserStream`, `UserAddRemoveAdj`, `BoundedUserAdj`,
     `OnePerUser`), with explicit multi-user deletion chains `adjChain_removeUsers`.
   * Finite-state multi-pass randomized streaming algorithms `MultiPassStreamingAlg` (`Fintype S`,
     space `Nat.clog 2 (Fintype.card S)` bits, Markov pass concatenation `runPassFrom_append`).
   * One-pass randomized streaming algorithms `OnePassStreamingAlg`, joint intrusion distribution
     `intrusionJoint` of `(M_t(σ), Y(σ))`, and 1-intrusion pan-privacy `PanPrivate` /
     `PanPrivateFixed` via `DPTheory.ProbApproxDP` (with explicit discrete measurable-space
     requirement for raw memory/output disclosure), plus marginal state-DP and output-DP corollaries.
   * Lemma 1.3 (`two_sided_group_privacy_upper`, `two_sided_group_privacy_lower`) derived from
     `DPTheory.ApproxDP.group_privacy` and `DPTheory.group_privacy_delta_closed_form`.

2. **Section 2 — Theorem 1: Multi-Pass User-Level Streaming DP Lower Bound via `g`-User Duplication**
   (Section 2, Theorem 1, and Appendix A, Task 2 rank-margin lemma):
   * Multi-round Number-in-Hand blackboard protocols `BlackboardProtocol` for Unique Set
     Disjointness `DISJ_{M, L'}` (`IsDisjNO`, `IsDisjYES`, `SolvesDISJ`).
   * Step-1 parameter bounds (`thm1_param_bounds`), explicit `g`-user duplication stream
     `disjStream`, blackboard simulation `streamToBlackboard` proving `SolvesDISJ (1 / 4)` (error
     `≤ 1 / 4`) and communication `≤ L'(R S + ⌈log₂(T+1)⌉)`.
   * Main Theorem 1 (`theorem1_multipass_lower_bound`) for Binary Sum, parametric in the external
     Gronemeier–Jayram (2009) `DISJ_{M, L'}` lower bound `hGJ` at `(thm1_M T ε Δ, thm1_L' ε Δ)`.
   * Algebraic identities `binarySum_eq_length_of_all_true`, `lp_norm_one_item_eq`, and the
     deterministic Binary Median rank-margin separation component lemma `binaryMedian_rank_margins`.

3. **Section 3 — Theorem 2: One-Pass Pure `(ε, 0)`-DP Bucket-Capping & Binary Median Upper Bound**
   (Section 3, Theorem 2, and Appendix B, Proposition B.1(2)):
   * Succinct finite-field `k`-wise uniform polynomial hash family over `GF(2^r)` (`polyHashEval`,
     `card_filter_polyHashEval_eq`, `polyHash_seed_bits`), exact subset-product moment bucket-load
     overflow bound (`polyHash_bucket_overflow_card_le`), and real-threshold discrete Laplace tail
     rounding bound (`discLapPMF_real_tail_le`).
   * Capped-bucket sensitivity `≤ C` on all user-level streams (`bucketSum_user_sensitivity`), pure
     DP (`bucketCappingMech_probPureDP`), zero-overflow exactness
     (`bucketSum_eq_binarySum_of_no_overflow`), and full end-to-end Theorem 2
     (`theorem2_bucketCapping_endToEnd`) handling BOTH cap regimes (`thm2_C ε β Δ > T` and
     `thm2_C ε β Δ ≤ T`), real error threshold `Δ`, and total seed + counter bit space.
   * Two-Array Binary Median component lemmas (`twoArrayMedianMech_probPureDP`,
     `twoArrayMedian_rank_error`) and full end-to-end 1-pass streaming theorem
     (`theorem2_binaryMedian_endToEnd`).

4. **Section 4 — Theorem 3: The 1-Lipschitz Star-Graph Lemma for Boyer–Moore & DP Majority**
   (Section 4, Theorem 3):
   * Canonical star-tree state space `BMState d`, shortest-path metric `dStar`, 1-Lipschitzness
     (`BMState.update_one_lipschitz`), global sensitivity `≤ 2` under `EventSubstAdj` and mixed
     `EventAdj`, `≤ 1` under `EventAddRemoveAdj`, reachability bound `BMState.run_count_le_length`,
     and majority invariant (`BMState.run_majority_invariant`).
   * Approximate `(ε, δ)`-DP Boyer–Moore Majority (`BMState.bmApproxMech_probApproxDP_eventAdj`,
     `BMState.bmApproxMech_utility`, discrete Laplace variant with `d`-independent threshold
     `2 + ⌈2 ln(2/δ)/ε⌉₊`) and Pure `(ε, 0)`-DP Boyer–Moore Exponential Mechanism
     (`BMState.bmPureMech_probPureDP_eventAdj`, `BMState.bmPureMech_utility`).
   * Explicit finite-state `⌈log₂ d⌉ + ⌈log₂(T + 1)⌉`-bit 1-pass streaming machines
     (`BMState.bmApproxStreamingAlg_endToEnd`, `BMState.bmPureStreamingAlg_endToEnd`) certified
     under full mixed `EventAdj` on streams of length `≤ T`.

5. **Section 5 — Theorem 4: The Twin-Block Bilinear `F_p` Pan-Privacy Master Lower Bound**
   (Section 5, Lemma 5.1, Theorem 4):
   * Deterministic Paley–Zygmund Rademacher Matrix (`lemma_paley_zygmund_matrix`) proved from
     scratch, fixed-length twin-block prefix/suffix construction, exact bilinear `F_p` identity
     (`twinBlock_Fp_identity`), symmetrized differencing (`twinBlock_sym_diff`), local prefix-state
     group privacy inside `theorem4_master_pan_privacy_bound`, DP coordinate-prediction ceiling
     (`dp_avg_coord_accuracy_le`), robust median decoding, master lower bound
     `Δ > (|2^p - 2| / 32) b m^p √d'` (`theorem4_master_pan_privacy_bound`), and corollaries
     `theorem4_cor_F0`, `theorem4_cor_Fp_superlinear`, `theorem4_cor_lp_norm`.

6. **Section 6 — Appendix D.3: Verified Two-Phase Pan-Private `0.8`-Majority**
   (Theorem D.2 / `thm:app-2phase`):
   * Collision-bounded hash interface `PairwiseCollisionHash` (requiring only pairwise collision
     bound `≤ 2^{-ℓ}`) and explicit `2 max(⌈log₂ d⌉, ℓ)`-bit uniform affine finite-field
     instantiation `affineGF2Hash` (`affineGF2Hash_seed_bits`).
   * `min(δ, β)` collision bounds (`twoPhase_privacy_collision_bound` `≤ δ₀ / 2`,
     `twoPhase_utility_collision_bound` `< β / 4`), Phase-2 path independence
     (`twoPhase_path_independence`), real-to-ideal coupling on `E_good` with bad-event bound
     `≤ 3 δ₀ / 2`, parametric privacy/utility (`twoPhaseAlg_panPrivate`, `twoPhaseAlg_utility`),
     explicit finite reachable state encoding `TwoPhaseFiniteState`
     (`twoPhaseAlg_reachable_in_finiteState`, `twoPhaseFiniteState_space_bits`), conservative
     log-squared `d`-independent sufficient stream length `twoPhase_minN` (`twoPhase_sufficient_n`),
     and combined end-to-end instantiation `theoremD2_endToEnd`.
   * Compiled non-vacuity and negative-control witnesses in Section 6.7.

## Formalization Scope & Not Formalized

The following items from `sources/prob09_book.tex` are intentionally outside the formalized Lean
theorems:
* **External communication lower bound (Theorem 1):** The Gronemeier–Jayram (2009) `DISJ_{M,L'}`
  blackboard lower bound is taken as an explicit pointwise hypothesis `hGJ` in
  `theorem1_multipass_lower_bound` (not proved from scratch, and no universal constant `c₀` is
  quantified outside all parameter sizes).
* **Continuous-noise variants & nonatomic kernels:** All streaming models are `PMF`-based
  (countable support; general nonatomic Markov kernels are outside this formalization). Theorem 2
  and Theorem 3(3a) formalize the discrete-Laplace (`DPTheory.discLapPMF`) variants with exact
  integer rounding analysis rather than continuous real Laplace noise (hence Theorem 2 uses cap
  `C = ⌊ε Δ / ln(4/β)⌋₊` instead of `ln(2/β)`, and Theorem 3(3a) has doubled excess
  `2 + ⌈2 ln(2/δ)/ε⌉₊ + ⌈2 ln(1/β)/ε⌉₊` rather than the TeX continuous-noise expression
  `2 + 2 ln(1/(δβ))/ε`).
* **Optimality claims:** We prove the explicit `⌈log₂ d⌉ + ⌈log₂(T + 1)⌉`-bit upper bound for
  Theorem 3, not a matching space lower bound certifying optimality.
* **Appendix A full multi-task extensions:** The tightened four-copy Task 1 protocol (and
  constant-`ε` extension) and full domain-lifted Task 1 (`1`-Item Heavy Hitters / `‖f‖_p`)
  reductions, the full Task 2 four-copy Binary Median protocol with `M > T/(8g)` parameters, and
  the Task 3 unified reduction for Distinct Elements (`F_0`) and `F_p` (`0 < p < 1`) (along with
  the Remark comparing against non-private multi-pass Gap-Hamming-Distance bounds) are not
  formalized beyond the algebraic identities `binarySum_eq_length_of_all_true` /
  `lp_norm_one_item_eq` and the deterministic rank-margin lemma `binaryMedian_rank_margins`.
* **Appendix B prime-field variant and barrier:** Proposition B.1(1) (prime-field hashing over
  `F_P`) and Theorem B.1 (`thm:app-barrier`, the heavy-user reduction barrier) are not formalized.
* **Appendix C, Appendix D.1–D.2, Theorem D.2 `Θ` threshold, and asymptotic/frontier commentary:**
  Extended Appendix C parameter regimes and standard-DP comparisons, Appendix D.1–D.2
  background/discussion, the sharper displayed `Θ` stream-length rate in Theorem D.2
  (`theoremD2_endToEnd` certifies `d`-independence via the conservative log-squared sufficient
  length `twoPhase_minN`, while `twoPhaseAlg_utility` retains the two original numerical
  preconditions for shorter streams), and asymptotic Big-O / frontier interpretations remain
  prose/paper context rather than Lean theorems.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Finset BigOperators
open scoped ENNReal NNReal Real

namespace DPTheory.Papers.Paper07

/-! ### Section 1: Formal Streaming Models, Adjacency, Pan-Privacy, and Two-Sided Group Privacy -/

section StreamingModels

/-! #### 1.1 Event-Level and User-Level Streams and Adjacency -/

/-- An event-level stream of items in `X`. -/
abbrev EventStream (X : Type*) := List X

/-- Event-level substitution adjacency on variable-length lists: same length, differing in at most
one index. -/
def EventSubstAdj {X : Type*} (σ σ' : EventStream X) : Prop :=
  σ.length = σ'.length ∧ ∃ t : ℕ, ∀ i : ℕ, i ≠ t → σ[i]? = σ'[i]?

lemma eventSubstAdj_refl {X : Type*} (σ : EventStream X) : EventSubstAdj σ σ :=
  ⟨rfl, 0, fun _ _ => rfl⟩

lemma eventSubstAdj_symm {X : Type*} {σ σ' : EventStream X} (h : EventSubstAdj σ σ') :
    EventSubstAdj σ' σ := by
  rcases h with ⟨hlen, t, ht⟩
  exact ⟨hlen.symm, t, fun i hi => (ht i hi).symm⟩

/-- On fixed-length streams `Fin n → X`, `List.ofFn` maps `DPTheory.HammingAdj` to `EventSubstAdj`. -/
lemma eventSubstAdj_ofFn_of_hammingAdj {n : ℕ} {X : Type*} [DecidableEq X]
    {σ σ' : Fin n → X} (h : HammingAdj σ σ') :
    EventSubstAdj (List.ofFn σ) (List.ofFn σ') := by
  refine ⟨by simp, ?_⟩
  by_cases hEq : σ = σ'
  · subst hEq
    exact ⟨0, fun _ _ => rfl⟩
  · have hpos : 0 < HammingDist σ σ' :=
      Nat.pos_of_ne_zero (mt HammingDist_eq_zero.mp hEq)
    have hcard : (Finset.univ.filter (fun i : Fin n => σ i ≠ σ' i)).card = 1 :=
      le_antisymm h hpos
    obtain ⟨t, ht⟩ := Finset.card_eq_one.mp hcard
    refine ⟨t.1, fun i hi => ?_⟩
    by_cases hin : i < n
    · simp only [List.getElem?_ofFn, hin, ↓reduceDIte]
      have hne : (⟨i, hin⟩ : Fin n) ≠ t := fun h' => hi (congrArg Fin.val h')
      have hnotmem : (⟨i, hin⟩ : Fin n) ∉ Finset.univ.filter (fun j : Fin n => σ j ≠ σ' j) := by
        rw [ht, Finset.mem_singleton]
        exact hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnotmem
      rw [hnotmem]
    · simp [hin]

/-- Event-level add/remove adjacency on lists: equal, or one is obtained by inserting a single item
into the other. -/
def EventAddRemoveAdj {X : Type*} (σ σ' : EventStream X) : Prop :=
  σ = σ' ∨
    (∃ (l r : List X) (x : X), σ = l ++ [x] ++ r ∧ σ' = l ++ r) ∨
    (∃ (l r : List X) (x : X), σ' = l ++ [x] ++ r ∧ σ = l ++ r)

lemma eventAddRemoveAdj_refl {X : Type*} (σ : EventStream X) : EventAddRemoveAdj σ σ :=
  Or.inl rfl

lemma eventAddRemoveAdj_symm {X : Type*} {σ σ' : EventStream X} (h : EventAddRemoveAdj σ σ') :
    EventAddRemoveAdj σ' σ := by
  rcases h with rfl | h1 | h2
  · exact Or.inl rfl
  · exact Or.inr (Or.inr h1)
  · exact Or.inr (Or.inl h2)

/-- Full mixed event-level adjacency on variable-length streams (Definition 1.1): either
substitution-adjacent (`EventSubstAdj`) or add/remove-adjacent (`EventAddRemoveAdj`). -/
def EventAdj {X : Type*} (σ σ' : EventStream X) : Prop :=
  EventSubstAdj σ σ' ∨ EventAddRemoveAdj σ σ'

lemma eventAdj_refl {X : Type*} (σ : EventStream X) : EventAdj σ σ :=
  Or.inl (eventSubstAdj_refl σ)

lemma eventAdj_symm {X : Type*} {σ σ' : EventStream X} (h : EventAdj σ σ') :
    EventAdj σ' σ :=
  h.elim (fun h1 => Or.inl (eventSubstAdj_symm h1)) (fun h2 => Or.inr (eventAddRemoveAdj_symm h2))

/-- A user-level stream of `(user, item)` records. -/
abbrev UserStream (U X : Type*) := List (U × X)

/-- A user-level stream of length at most `T`. -/
abbrev BoundedUserStream (U X : Type*) (T : ℕ) := {σ : UserStream U X // σ.length ≤ T}

/-- Delete all records belonging to user `u` from a user-level stream `σ`. -/
def removeUser {U X : Type*} [DecidableEq U] (u : U) (σ : UserStream U X) : UserStream U X :=
  σ.filter (fun p => decide (p.1 ≠ u))

lemma removeUser_length_le {U X : Type*} [DecidableEq U] (u : U) (σ : UserStream U X) :
    (removeUser u σ).length ≤ σ.length :=
  List.length_filter_le _ _

/-- User-level add/remove adjacency (Definition 1.1): equal, or one is obtained from the other by
deleting all records of a single user `u*`. -/
def UserAddRemoveAdj {U X : Type*} [DecidableEq U] (σ σ' : UserStream U X) : Prop :=
  σ = σ' ∨ (∃ u : U, σ' = removeUser u σ) ∨ (∃ u : U, σ = removeUser u σ')

lemma userAddRemoveAdj_refl {U X : Type*} [DecidableEq U] (σ : UserStream U X) :
    UserAddRemoveAdj σ σ := Or.inl rfl

lemma userAddRemoveAdj_symm {U X : Type*} [DecidableEq U] {σ σ' : UserStream U X}
    (h : UserAddRemoveAdj σ σ') : UserAddRemoveAdj σ' σ := by
  rcases h with rfl | h1 | h2
  · exact Or.inl rfl
  · exact Or.inr (Or.inr h1)
  · exact Or.inr (Or.inl h2)

lemma userAddRemoveAdj_removeUser {U X : Type*} [DecidableEq U] (u : U) (σ : UserStream U X) :
    UserAddRemoveAdj σ (removeUser u σ) :=
  Or.inr (Or.inl ⟨u, rfl⟩)

/-- User-level adjacency restricted to streams of length at most `T`. -/
def BoundedUserAdj {U X : Type*} [DecidableEq U] (T : ℕ)
    (σ σ' : BoundedUserStream U X T) : Prop :=
  UserAddRemoveAdj σ.1 σ'.1

lemma boundedUserAdj_refl {U X : Type*} [DecidableEq U] (T : ℕ)
    (σ : BoundedUserStream U X T) : BoundedUserAdj T σ σ :=
  userAddRemoveAdj_refl σ.1

lemma boundedUserAdj_symm {U X : Type*} [DecidableEq U] {T : ℕ}
    {σ σ' : BoundedUserStream U X T} (h : BoundedUserAdj T σ σ') :
    BoundedUserAdj T σ' σ :=
  userAddRemoveAdj_symm h

/-- Sequentially delete a list of users from a user-level stream. -/
def removeUsers {U X : Type*} [DecidableEq U] (us : List U) (σ : UserStream U X) :
    UserStream U X :=
  us.foldl (fun acc u => removeUser u acc) σ

lemma removeUsers_length_le {U X : Type*} [DecidableEq U] (us : List U) (σ : UserStream U X) :
    (removeUsers us σ).length ≤ σ.length := by
  induction us generalizing σ with
  | nil => exact le_rfl
  | cons u us ih =>
    exact (ih (removeUser u σ)).trans (removeUser_length_le u σ)

lemma removeUsers_eq_filter {U X : Type*} [DecidableEq U] (us : List U) (σ : UserStream U X) :
    removeUsers us σ = σ.filter (fun p => decide (p.1 ∉ us)) := by
  induction us generalizing σ with
  | nil => simp [removeUsers]
  | cons u us ih =>
    simp only [removeUsers, List.foldl_cons]
    rw [show List.foldl (fun acc u => removeUser u acc) (removeUser u σ) us =
        removeUsers us (removeUser u σ) from rfl, ih, removeUser, List.filter_filter]
    congr 1
    funext p
    by_cases hp1 : p.1 = u <;> by_cases hp2 : p.1 ∈ us <;> simp [hp1, hp2]

/-- Deleting `us.length` users from a bounded stream `σ` forms a valid `AdjChain` of length
`us.length` inside `BoundedUserStream U X T`, with every intermediate stream having length `≤ T`. -/
theorem adjChain_removeUsers {U X : Type*} [DecidableEq U] {T : ℕ}
    (us : List U) (σ : BoundedUserStream U X T) :
    AdjChain (BoundedUserAdj T) us.length σ
      ⟨removeUsers us σ.1, (removeUsers_length_le us σ.1).trans σ.2⟩ := by
  induction us generalizing σ with
  | nil => exact AdjChain.refl σ
  | cons u us ih =>
    let σ₁ : BoundedUserStream U X T :=
      ⟨removeUser u σ.1, (removeUser_length_le u σ.1).trans σ.2⟩
    have hstep : BoundedUserAdj T σ σ₁ := userAddRemoveAdj_removeUser u σ.1
    have hrest := ih σ₁
    have heq :
        (⟨removeUsers (u :: us) σ.1, (removeUsers_length_le (u :: us) σ.1).trans σ.2⟩ :
          BoundedUserStream U X T) =
        ⟨removeUsers us σ₁.1, (removeUsers_length_le us σ₁.1).trans σ₁.2⟩ := by
      apply Subtype.ext
      rfl
    rw [heq]
    exact AdjChain.step hstep hrest

/-- A user-level stream is `1`-per-user if all user IDs appearing in it are pairwise distinct. -/
def OnePerUser {U X : Type*} (σ : UserStream U X) : Prop :=
  (σ.map Prod.fst).Nodup

lemma onePerUser_filter {U X : Type*} {σ : UserStream U X} (h : OnePerUser σ)
    (p : U × X → Bool) : OnePerUser (σ.filter p) := by
  unfold OnePerUser at *
  exact h.sublist ((List.filter_sublist).map Prod.fst)

lemma onePerUser_removeUser {U X : Type*} [DecidableEq U] {σ : UserStream U X}
    (h : OnePerUser σ) (u : U) : OnePerUser (removeUser u σ) :=
  onePerUser_filter h _

/-! #### 1.2 Genuine Multi-Pass Finite-State Randomized Streaming Algorithms -/

/-- A genuine `R`-pass, finite-state randomized streaming algorithm over input alphabet `α`,
finite state space `S` (`Fintype S`), and output space `Y` (Definition 1.1).

Its space usage in bits is `Nat.clog 2 (Fintype.card S)` (so `Fintype.card S ≤ 2 ^ S_bits`
for any bit bound `S_bits`). -/
structure MultiPassStreamingAlg (α S Y : Type*) [Fintype S] [Nonempty S] (R : ℕ) where
  init : PMF S
  step : Fin R → S → α → PMF S
  out : S → PMF Y

namespace MultiPassStreamingAlg

variable {α S Y : Type*} [Fintype S] [Nonempty S] {R : ℕ}

/-- Execute pass `r` starting from state `s` over a stream segment `σ`. -/
noncomputable def runPassFrom (A : MultiPassStreamingAlg α S Y R) (r : Fin R) :
    S → List α → PMF S
  | s, [] => PMF.pure s
  | s, a :: rest => (A.step r s a).bind (fun s' => A.runPassFrom r s' rest)

/-- Exact Markov concatenation law for a single pass over `σ₁ ++ σ₂`. -/
theorem runPassFrom_append (A : MultiPassStreamingAlg α S Y R) (r : Fin R) (s : S)
    (σ₁ σ₂ : List α) :
    A.runPassFrom r s (σ₁ ++ σ₂) =
      (A.runPassFrom r s σ₁).bind (fun s' => A.runPassFrom r s' σ₂) := by
  induction σ₁ generalizing s with
  | nil => simp [runPassFrom]
  | cons a rest ih =>
    simp only [List.cons_append, runPassFrom, PMF.bind_bind]
    congr 1
    funext s'
    exact ih s'

/-- Execute the first `k` passes (`k ≤ R`) of `A` over `σ`, starting from `A.init`. -/
noncomputable def runPasses (A : MultiPassStreamingAlg α S Y R) :
    (k : ℕ) → k ≤ R → List α → PMF S
  | 0, _, _ => A.init
  | k + 1, hk, σ =>
      (A.runPasses k (Nat.le_of_succ_le hk) σ).bind
        (fun s => A.runPassFrom ⟨k, hk⟩ s σ)

/-- Final output distribution `A(σ) : PMF Y` after all `R` passes over `σ`. -/
noncomputable def eval (A : MultiPassStreamingAlg α S Y R) (σ : List α) : PMF Y :=
  (A.runPasses R le_rfl σ).bind A.out

/-- Space complexity in bits of `A`: `⌈log₂ |S|⌉`. -/
def spaceBits (_A : MultiPassStreamingAlg α S Y R) : ℕ :=
  Nat.clog 2 (Fintype.card S)

end MultiPassStreamingAlg

/-! #### 1.3 Genuine 1-Pass Streaming Algorithms and 1-Intrusion Pan-Privacy -/

/-- A genuine `1`-pass randomized streaming algorithm with internal state space `S` (which may be
unbounded, as in Theorem 4) and output space `Y` (Definition 1.2). -/
structure OnePassStreamingAlg (α S Y : Type*) where
  init : PMF S
  step : S → α → PMF S
  out : S → PMF Y

namespace OnePassStreamingAlg

variable {α S Y : Type*}

/-- Execute the transition kernel starting from state `s` over a stream segment `σ`. -/
noncomputable def runFrom (A : OnePassStreamingAlg α S Y) : S → List α → PMF S
  | s, [] => PMF.pure s
  | s, a :: rest => (A.step s a).bind (fun s' => A.runFrom s' rest)

theorem runFrom_append (A : OnePassStreamingAlg α S Y) (s : S) (σ₁ σ₂ : List α) :
    A.runFrom s (σ₁ ++ σ₂) = (A.runFrom s σ₁).bind (fun s' => A.runFrom s' σ₂) := by
  induction σ₁ generalizing s with
  | nil => simp [runFrom]
  | cons a rest ih =>
    simp only [List.cons_append, runFrom, PMF.bind_bind]
    congr 1
    funext s'
    exact ih s'

/-- Internal memory state distribution `M_t(σ)` after processing prefix `σ`. -/
noncomputable def stateAfter (A : OnePassStreamingAlg α S Y) (σ : List α) : PMF S :=
  A.init.bind (fun s => A.runFrom s σ)

/-- Conditional output distribution `A_suffix(m, σ_2)` starting from frozen state `m`. -/
noncomputable def suffixOut (A : OnePassStreamingAlg α S Y) (m : S) (σ₂ : List α) : PMF Y :=
  (A.runFrom m σ₂).bind A.out

/-- Final output distribution `Y(σ)` after processing the entire stream `σ`. -/
noncomputable def eval (A : OnePassStreamingAlg α S Y) (σ : List α) : PMF Y :=
  (A.stateAfter σ).bind A.out

/-- Exact joint distribution of `(M_t(σ), Y(σ))` under a `1`-intrusion at step `t`
(Definition 1.2): run `A` on `σ.take t` to obtain `M_t`, then continue from that exact state `M_t`
on `σ.drop t` and apply `out` to obtain `Y`. -/
noncomputable def intrusionJoint (A : OnePassStreamingAlg α S Y) (σ : List α) (t : ℕ) :
    PMF (S × Y) :=
  (A.stateAfter (σ.take t)).bind (fun m => (A.suffixOut m (σ.drop t)).map (fun y => (m, y)))

/-- The first marginal of `intrusionJoint σ t` is exactly the internal state `M_t(σ)`. -/
theorem intrusionJoint_map_fst (A : OnePassStreamingAlg α S Y) (σ : List α) (t : ℕ) :
    (A.intrusionJoint σ t).map Prod.fst = A.stateAfter (σ.take t) := by
  unfold intrusionJoint
  rw [PMF.map_bind]
  have hcomp : ∀ m : S,
      ((A.suffixOut m (σ.drop t)).map (fun y => (m, y))).map Prod.fst = PMF.pure m := by
    intro m
    rw [PMF.map_comp]
    change (A.suffixOut m (σ.drop t)).map (fun _ => m) = PMF.pure m
    ext s
    rw [PMF.map_apply, PMF.pure_apply]
    by_cases hsm : s = m
    · subst hsm
      simp [(A.suffixOut s (σ.drop t)).tsum_coe]
    · simp [hsm]
  simp_rw [hcomp]
  exact PMF.bind_pure _

/-- The second marginal of `intrusionJoint σ t` is exactly the final output `Y(σ)`. -/
theorem intrusionJoint_map_snd (A : OnePassStreamingAlg α S Y) (σ : List α) (t : ℕ) :
    (A.intrusionJoint σ t).map Prod.snd = A.eval σ := by
  unfold intrusionJoint eval stateAfter suffixOut
  rw [PMF.map_bind]
  have hcomp : ∀ m : S,
      (((A.runFrom m (σ.drop t)).bind A.out).map (fun y => (m, y))).map Prod.snd =
        (A.runFrom m (σ.drop t)).bind A.out := by
    intro m
    rw [PMF.map_comp]
    exact PMF.map_id _
  simp_rw [hcomp]
  calc
    (A.init.bind fun s => A.runFrom s (σ.take t)).bind
        (fun m => (A.runFrom m (σ.drop t)).bind A.out)
      = A.init.bind (fun s => (A.runFrom s (σ.take t)).bind
          (fun m => (A.runFrom m (σ.drop t)).bind A.out)) := PMF.bind_bind _ _ _
    _ = A.init.bind (fun s => ((A.runFrom s (σ.take t)).bind
          (fun m => A.runFrom m (σ.drop t))).bind A.out) := by
          congr 1; funext s; exact (PMF.bind_bind _ _ _).symm
    _ = A.init.bind (fun s => (A.runFrom s σ).bind A.out) := by
          congr 1; funext s
          rw [← A.runFrom_append s (σ.take t) (σ.drop t), List.take_append_drop]
    _ = (A.init.bind fun s => A.runFrom s σ).bind A.out := (PMF.bind_bind _ _ _).symm

/-- On a concatenated stream `σ₁ ++ σ₂`, the distribution of `Y(σ₁ ++ σ₂)` factors through
`M_{|σ₁|}(σ₁)` followed by `suffixOut`. -/
theorem eval_append (A : OnePassStreamingAlg α S Y) (σ₁ σ₂ : List α) :
    A.eval (σ₁ ++ σ₂) = (A.stateAfter σ₁).bind (fun m => A.suffixOut m σ₂) := by
  unfold eval stateAfter suffixOut
  calc
    (A.init.bind fun s => A.runFrom s (σ₁ ++ σ₂)).bind A.out
      = A.init.bind (fun s => (A.runFrom s (σ₁ ++ σ₂)).bind A.out) := PMF.bind_bind _ _ _
    _ = A.init.bind (fun s => ((A.runFrom s σ₁).bind (fun m => A.runFrom m σ₂)).bind A.out) := by
          congr 1; funext s; rw [A.runFrom_append]
    _ = A.init.bind (fun s => (A.runFrom s σ₁).bind (fun m => (A.runFrom m σ₂).bind A.out)) := by
          congr 1; funext s; exact PMF.bind_bind _ _ _
    _ = (A.init.bind fun s => A.runFrom s σ₁).bind (fun m => (A.runFrom m σ₂).bind A.out) :=
          (PMF.bind_bind _ _ _).symm

end OnePassStreamingAlg

/-- General bridge between `PMF.map` and `Measure.map` for any measurable map `f` (without
requiring `DiscreteMeasurableSpace` on product spaces). -/
lemma pmf_map_toMeasure_general {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    (p : PMF β) {f : β → γ} (hf : Measurable f) :
    (p.map f).toMeasure = p.toMeasure.map f := by
  classical
  ext s hs
  rw [Measure.map_apply hf hs, PMF.toMeasure_apply _ hs, PMF.toMeasure_apply _ (hf hs)]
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

/-- **1-Intrusion `(ε, δ)`-Pan-Privacy** on bounded-length streams of length `≤ T` (Definition 1.2):
for EVERY intrusion step `t ≤ T`, the joint pair `(M_t(σ), Y(σ))` satisfies `DPTheory.ProbApproxDP`
over all adjacent streams of length `∈ [t, T]`.

**Measurable-space note:** This generic predicate is parameterized over `[MeasurableSpace S]` and
`[MeasurableSpace Y]`. For raw internal-memory and output disclosure (as in Theorem 4 and Theorem
D.2), callers MUST instantiate discrete σ-algebras (`⊤` / `[DiscreteMeasurableSpace S]`,
`[DiscreteMeasurableSpace Y]`, or standard Borel on `ℝ` for real outputs): with indiscrete `⊥`
σ-algebras, even a machine releasing its raw input bit trivially satisfies `PanPrivate` at `(0, 0)`
(see Section 6.7, `witness_negControl_pan_indiscrete_vs_discrete`, which tests the fixed-length
predicate `PanPrivateFixed`). -/
def PanPrivate {α S Y : Type*}
    [MeasurableSpace S] [MeasurableSpace Y]
    (A : OnePassStreamingAlg α S Y) (Adj : List α → List α → Prop) (T : ℕ) (ε δ : ℝ) : Prop :=
  ∀ t : ℕ, t ≤ T →
    ProbApproxDP
      (fun σ : {σ : List α // t ≤ σ.length ∧ σ.length ≤ T} =>
        (A.intrusionJoint σ.1 t).toMeasure)
      (fun σ σ' => Adj σ.1 σ'.1)
      ε δ

/-- **1-Intrusion `(ε, δ)`-Pan-Privacy** on fixed-length streams `Fin n → α` under substitution
adjacency `DPTheory.HammingAdj`.

**Measurable-space note:** As with `PanPrivate`, raw memory/output disclosure requires discrete
σ-algebras (e.g., `⊤` on `S` and `Y`, as enforced explicitly in `twoPhaseAlg_panPrivate`); indiscrete
`⊥` σ-algebras are vacuous (see Section 6.7, `witness_negControl_pan_indiscrete_vs_discrete`). -/
def PanPrivateFixed {α S Y : Type*} [DecidableEq α]
    [MeasurableSpace S] [MeasurableSpace Y]
    (A : OnePassStreamingAlg α S Y) (n : ℕ) (ε δ : ℝ) : Prop :=
  ∀ t : Fin (n + 1),
    ProbApproxDP
      (fun σ : Fin n → α => (A.intrusionJoint (List.ofFn σ) t.1).toMeasure)
      HammingAdj ε δ

/-- Corollary of 1-intrusion pan-privacy: the internal state `M_t(σ)` at any step `t ≤ n` is
itself `(ε, δ)`-`ProbApproxDP` under substitution adjacency on length-`n` streams. -/
theorem PanPrivateFixed.state_dp {α S Y : Type*} [DecidableEq α]
    [MeasurableSpace S] [MeasurableSpace Y]
    {A : OnePassStreamingAlg α S Y} {n : ℕ} {ε δ : ℝ}
    (hpan : PanPrivateFixed A n ε δ) (t : Fin (n + 1)) :
    ProbApproxDP
      (fun σ : Fin n → α => (A.stateAfter ((List.ofFn σ).take t.1)).toMeasure)
      HammingAdj ε δ := by
  have ht := hpan t
  refine ⟨fun _ => inferInstance, ht.2.1, ht.2.2.1, ?_⟩
  have hmap := ht.2.2.2.postprocess_map measurable_fst
  have hEq : (fun σ : Fin n → α => (A.intrusionJoint (List.ofFn σ) t.1).toMeasure.map Prod.fst) =
      (fun σ : Fin n → α => (A.stateAfter ((List.ofFn σ).take t.1)).toMeasure) := by
    funext σ
    rw [← pmf_map_toMeasure_general _ measurable_fst, OnePassStreamingAlg.intrusionJoint_map_fst]
  rwa [hEq] at hmap

/-- Corollary of 1-intrusion pan-privacy: the final output `Y(σ)` is `(ε, δ)`-`ProbApproxDP`. -/
theorem PanPrivateFixed.output_dp {α S Y : Type*} [DecidableEq α]
    [MeasurableSpace S] [MeasurableSpace Y]
    {A : OnePassStreamingAlg α S Y} {n : ℕ} {ε δ : ℝ}
    (hpan : PanPrivateFixed A n ε δ) :
    ProbApproxDP
      (fun σ : Fin n → α => (A.eval (List.ofFn σ)).toMeasure)
      HammingAdj ε δ := by
  have ht := hpan ⟨0, Nat.zero_lt_succ n⟩
  refine ⟨fun _ => inferInstance, ht.2.1, ht.2.2.1, ?_⟩
  have hmap := ht.2.2.2.postprocess_map measurable_snd
  have hEq : (fun σ : Fin n → α => (A.intrusionJoint (List.ofFn σ) 0).toMeasure.map Prod.snd) =
      (fun σ : Fin n → α => (A.eval (List.ofFn σ)).toMeasure) := by
    funext σ
    rw [← pmf_map_toMeasure_general _ measurable_snd, OnePassStreamingAlg.intrusionJoint_map_snd]
  rwa [hEq] at hmap

/-- Corollary of `PanPrivate` on bounded-length streams: for any fixed prefix length `t ≤ T`,
`M_t(σ)` on length-`t` prefixes is `(ε, δ)`-`ProbApproxDP` with respect to `Adj`. -/
theorem PanPrivate.prefix_state_dp {α S Y : Type*}
    [MeasurableSpace S] [MeasurableSpace Y]
    {A : OnePassStreamingAlg α S Y} {Adj : List α → List α → Prop} {T : ℕ} {ε δ : ℝ}
    (hpan : PanPrivate A Adj T ε δ) {t : ℕ} (ht : t ≤ T) :
    ProbApproxDP
      (fun σ : {σ : List α // σ.length = t} => (A.stateAfter σ.1).toMeasure)
      (fun σ σ' => Adj σ.1 σ'.1) ε δ := by
  have hbase := hpan t ht
  refine ⟨fun _ => inferInstance, hbase.2.1, hbase.2.2.1, ?_⟩
  intro σ σ' hAdj E hE
  let τ : {σ : List α // t ≤ σ.length ∧ σ.length ≤ T} := ⟨σ.1, σ.2.symm.le, σ.2.le.trans ht⟩
  let τ' : {σ : List α // t ≤ σ.length ∧ σ.length ≤ T} := ⟨σ'.1, σ'.2.symm.le, σ'.2.le.trans ht⟩
  have hmap := hbase.2.2.2.postprocess_map measurable_fst τ τ' hAdj E hE
  dsimp only at hmap
  rw [← pmf_map_toMeasure_general _ measurable_fst,
      ← pmf_map_toMeasure_general _ measurable_fst,
      OnePassStreamingAlg.intrusionJoint_map_fst,
      OnePassStreamingAlg.intrusionJoint_map_fst] at hmap
  have htake : σ.1.take t = σ.1 := List.take_of_length_le σ.2.le
  have htake' : σ'.1.take t = σ'.1 := List.take_of_length_le σ'.2.le
  simpa only [τ, τ', htake, htake'] using hmap

/-! #### 1.4 Lemma 1.3: Two-Sided Group Privacy -/

/-- Auxiliary geometric-sum upper bound: for `ε > 0`, `∑_{j < k} e^{j ε} ≤ k * e^{k ε}`. -/
lemma sum_exp_le_mul_exp {ε : ℝ} (hε : 0 ≤ ε) (k : ℕ) :
    ∑ j ∈ Finset.range k, Real.exp ((j : ℝ) * ε) ≤ (k : ℝ) * Real.exp ((k : ℝ) * ε) := by
  calc
    ∑ j ∈ Finset.range k, Real.exp ((j : ℝ) * ε)
      ≤ ∑ _j ∈ Finset.range k, Real.exp ((k : ℝ) * ε) := by
        refine Finset.sum_le_sum fun j hj => Real.exp_le_exp.mpr ?_
        have hjk : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj).le
        exact mul_le_mul_of_nonneg_right hjk hε
    _ = (k : ℝ) * Real.exp ((k : ℝ) * ε) := by
        simp [Finset.sum_const, nsmul_eq_mul]

/-- **Lemma 1.3 (Two-Sided Group Privacy, upper direction)**:
If `M` is `(ε, δ)`-`ProbApproxDP` with `ε > 0` and `σ₀, σ_k` are joined by a `k`-step `AdjChain`,
then for every measurable event `E`,
`Pr[M(σ₀) ∈ E] ≤ e^{kε} Pr[M(σ_k) ∈ E] + ((e^{kε} - 1) / (e^ε - 1)) δ ≤ e^{kε} (Pr[M(σ_k) ∈ E] + k δ)`. -/
theorem two_sided_group_privacy_upper {α β : Type*} [MeasurableSpace β]
    {M : α → Measure β} {Adj : α → α → Prop} {ε δ : ℝ}
    (hM : ProbApproxDP M Adj ε δ) (hε : 0 < ε)
    {k : ℕ} {σ₀ σ_k : α} (hchain : AdjChain Adj k σ₀ σ_k)
    {E : Set β} (hE : MeasurableSet E) :
    (M σ₀ E).toReal ≤
      Real.exp ((k : ℝ) * ε) * (M σ_k E).toReal +
        ((Real.exp ((k : ℝ) * ε) - 1) / (Real.exp ε - 1)) * δ ∧
    Real.exp ((k : ℝ) * ε) * (M σ_k E).toReal +
        ((Real.exp ((k : ℝ) * ε) - 1) / (Real.exp ε - 1)) * δ ≤
      Real.exp ((k : ℝ) * ε) * ((M σ_k E).toReal + (k : ℝ) * δ) := by
  have : IsProbabilityMeasure (M σ₀) := hM.1 σ₀
  have : IsProbabilityMeasure (M σ_k) := hM.1 σ_k
  have hδ : 0 ≤ δ := hM.2.2.1
  have hgrp := hM.2.2.2.group_privacy hδ k
  have hsum_nn : 0 ≤ (∑ j ∈ Finset.range k, Real.exp ((j : ℝ) * ε)) * δ :=
    mul_nonneg (Finset.sum_nonneg fun _ _ => Real.exp_nonneg _) hδ
  have hreal := approxDP_toReal hgrp hsum_nn hchain hE
  rw [group_privacy_delta_closed_form hε.ne' k] at hreal
  refine ⟨hreal, ?_⟩
  have hgeom := sum_exp_le_mul_exp hε.le k
  rw [group_privacy_delta_closed_form hε.ne' k] at hgeom
  have hmul : ((Real.exp ((k : ℝ) * ε) - 1) / (Real.exp ε - 1)) * δ ≤
      ((k : ℝ) * Real.exp ((k : ℝ) * ε)) * δ :=
    mul_le_mul_of_nonneg_right hgeom hδ
  linarith

/-- **Lemma 1.3 (Two-Sided Group Privacy, lower direction)**:
Under the same hypotheses,
`Pr[M(σ_k) ∈ E] ≥ e^{-kε} Pr[M(σ₀) ∈ E] - k δ`. -/
theorem two_sided_group_privacy_lower {α β : Type*} [MeasurableSpace β]
    {M : α → Measure β} {Adj : α → α → Prop} {ε δ : ℝ}
    (hM : ProbApproxDP M Adj ε δ) (hε : 0 < ε)
    {k : ℕ} {σ₀ σ_k : α} (hchain : AdjChain Adj k σ₀ σ_k)
    {E : Set β} (hE : MeasurableSet E) :
    Real.exp (-((k : ℝ) * ε)) * (M σ₀ E).toReal - (k : ℝ) * δ ≤ (M σ_k E).toReal := by
  have ⟨h1, h2⟩ := two_sided_group_privacy_upper hM hε hchain hE
  have hle : (M σ₀ E).toReal ≤ Real.exp ((k : ℝ) * ε) * ((M σ_k E).toReal + (k : ℝ) * δ) :=
    h1.trans h2
  have hpos : 0 < Real.exp (-((k : ℝ) * ε)) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_left hle hpos.le
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
  linarith

end StreamingModels

/-! ### Section 2: Theorem 1 — Multi-Pass User-Level Streaming DP Lower Bound via `g`-User Duplication -/

section Theorem1MultiPass

/-! #### 2.1 Streaming Tasks and Promise Utility -/

/-- Binary Sum on a user-level stream over `Bool`: count of records with `x_t = true`. -/
def binarySum {U : Type*} (σ : UserStream U Bool) : ℕ :=
  σ.countP (fun p => p.2)

/-- `1`-Item Heavy Hitters / `‖f‖_p` (`p ≥ 1`, `|X| = 1`): when every record carries `true`,
all three tasks equal the total record count `σ.length`. -/
lemma binarySum_eq_length_of_all_true {U : Type*} {σ : UserStream U Bool}
    (h : ∀ p ∈ σ, p.2 = true) : binarySum σ = σ.length := by
  unfold binarySum
  rw [List.countP_eq_length]
  exact h

/-- For `p ≥ 1` and a 1-item stream of length `n`, the `ℓ_p` norm `(n ^ p) ^ (1 / p)` equals `n`. -/
lemma lp_norm_one_item_eq (n : ℕ) {p : ℝ} (hp : 1 ≤ p) :
    ((n : ℝ) ^ p) ^ (1 / p) = (n : ℝ) := by
  have hp0 : p ≠ 0 := by linarith
  rw [← Real.rpow_mul (Nat.cast_nonneg n), mul_one_div_cancel hp0, Real.rpow_one]

/-- Purely additive utility of a randomized streaming algorithm `A` on `1`-per-user streams of
length at most `T` for a real-valued target function `f`. -/
def AdditiveUtilityOnOnePerUser {U X : Type*} {S : Type*} [Fintype S] [Nonempty S] {R : ℕ}
    (A : MultiPassStreamingAlg (U × X) S ℝ R) (f : UserStream U X → ℝ) (T : ℕ) (Δ β : ℝ) : Prop :=
  ∀ σ : UserStream U X, σ.length ≤ T → OnePerUser σ →
    ((A.eval σ).toMeasure {y : ℝ | Δ < |y - f σ|}).toReal ≤ β

/-- Additive rank-error validity for Binary Median on `Bool` (`false = 0`, `true = 1`), matching
Appendix A: `false` is valid iff `n₀ ≥ n/2 - Δ`, and `true` is valid iff `n₀ ≤ n/2 + Δ`. -/
def ValidBinaryMedian {U : Type*} (σ : UserStream U Bool) (Δ : ℝ) (y : Bool) : Prop :=
  let n₀ : ℝ := (σ.countP (fun p => !p.2) : ℝ)
  let n : ℝ := (σ.length : ℝ)
  match y with
  | false => n / 2 - Δ ≤ n₀
  | true  => n₀ ≤ n / 2 + Δ

/-! #### 2.2 Unique Set Disjointness `DISJ_{M, L'}` and Multi-Round Blackboard Protocols -/

/-- `NO`-instance of `L'`-player Unique Set Disjointness `DISJ_{M, L'}`: the `L'` subsets of
`Fin M` are pairwise disjoint. -/
def IsDisjNO (M L' : ℕ) (A : Fin L' → Finset (Fin M)) : Prop :=
  ∀ j₁ j₂ : Fin L', j₁ ≠ j₂ → Disjoint (A j₁) (A j₂)

/-- `YES`-instance of `L'`-player Unique Set Disjointness `DISJ_{M, L'}`: there is a unique
colliding element `u*` present in all `L'` sets, and removing `u*` makes the sets pairwise
disjoint. -/
def IsDisjYES (M L' : ℕ) (A : Fin L' → Finset (Fin M)) : Prop :=
  ∃ uStar : Fin M,
    (∀ j : Fin L', uStar ∈ A j) ∧
    (∀ j₁ j₂ : Fin L', j₁ ≠ j₂ → Disjoint ((A j₁).erase uStar) ((A j₂).erase uStar))

/-- Total input weight `W = ∑_j |A_j|`. -/
def disjWeight {M L' : ℕ} (A : Fin L' → Finset (Fin M)) : ℕ :=
  ∑ j : Fin L', (A j).card

lemma disjWeight_le_of_NO {M L' : ℕ} {A : Fin L' → Finset (Fin M)} (h : IsDisjNO M L' A) :
    disjWeight A ≤ M := by
  unfold disjWeight
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin L'))) A := by
    intro j₁ _ j₂ _ hne
    exact h j₁ j₂ hne
  rw [← Finset.card_biUnion hdisj]
  exact (Finset.card_le_univ _).trans (by simp)

lemma disjWeight_le_of_YES {M L' : ℕ} {A : Fin L' → Finset (Fin M)} (h : IsDisjYES M L' A) :
    disjWeight A ≤ M + L' := by
  rcases h with ⟨uStar, hmem, hdisj⟩
  unfold disjWeight
  have hsplit : ∀ j : Fin L', (A j).card = ((A j).erase uStar).card + 1 := by
    intro j
    exact (Finset.card_erase_add_one (hmem j)).symm
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one]
  have hpw : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin L'))) (fun j => (A j).erase uStar) := by
    intro j₁ _ j₂ _ hne
    exact hdisj j₁ j₂ hne
  have hle : ∑ j : Fin L', ((A j).erase uStar).card ≤ M := by
    rw [← Finset.card_biUnion hpw]
    exact (Finset.card_le_univ _).trans (by simp)
  omega

/-- A genuine `K`-round randomized Number-in-Hand blackboard protocol among `L'` players with
private inputs `A : Fin L' → Finset (Fin M)`.

At round `r : Fin K`, only `speaker r` reads its private input `A (speaker r)` and the public
blackboard transcript `Transcript r` so far, and posts a message in the finite alphabet `Msg r`.
After all `K` rounds, a public decision kernel maps the final transcript to `Bool`. -/
structure BlackboardProtocol (M L' : ℕ) where
  rounds : ℕ
  speaker : Fin rounds → Fin L'
  Msg : Fin rounds → Type
  [msgFintype : ∀ r, Fintype (Msg r)]
  [msgNonempty : ∀ r, Nonempty (Msg r)]
  send : (r : Fin rounds) → (∀ i : Fin r.1, Msg ⟨i.1, i.2.trans r.2⟩) →
    Finset (Fin M) → PMF (Msg r)
  decide : (∀ r : Fin rounds, Msg r) → PMF Bool

attribute [instance] BlackboardProtocol.msgFintype BlackboardProtocol.msgNonempty

namespace BlackboardProtocol

variable {M L' : ℕ}

/-- Prefix transcript after `k ≤ rounds` rounds. -/
def PrefixTranscript (P : BlackboardProtocol M L') (k : ℕ) (hk : k ≤ P.rounds) : Type :=
  ∀ i : Fin k, P.Msg ⟨i.1, lt_of_lt_of_le i.2 hk⟩

/-- Append one new message `m` to a length-`k` transcript. -/
def snocTranscript (P : BlackboardProtocol M L') {k : ℕ} (hk : k + 1 ≤ P.rounds)
    (tr : P.PrefixTranscript k (Nat.le_of_succ_le hk))
    (m : P.Msg ⟨k, hk⟩) : P.PrefixTranscript (k + 1) hk :=
  fun i =>
    if h : i.1 < k then
      tr ⟨i.1, h⟩
    else
      have hik_val : i.1 = k := by omega
      have hik : (⟨i.1, lt_of_lt_of_le i.2 hk⟩ : Fin P.rounds) = ⟨k, hk⟩ := Fin.ext hik_val
      cast (congrArg P.Msg hik.symm) m

/-- Execute the first `k ≤ P.rounds` rounds of blackboard protocol `P` on inputs `A`. -/
noncomputable def runPrefix (P : BlackboardProtocol M L') (A : Fin L' → Finset (Fin M)) :
    (k : ℕ) → (hk : k ≤ P.rounds) → PMF (P.PrefixTranscript k hk)
  | 0, _ => PMF.pure (fun i => Fin.elim0 i)
  | k + 1, hk =>
      (P.runPrefix A k (Nat.le_of_succ_le hk)).bind fun tr =>
        (P.send ⟨k, hk⟩ tr (A (P.speaker ⟨k, hk⟩))).map fun m =>
          P.snocTranscript hk tr m

/-- Final Boolean output distribution of blackboard protocol `P` on inputs `A`. -/
noncomputable def eval (P : BlackboardProtocol M L') (A : Fin L' → Finset (Fin M)) : PMF Bool :=
  (P.runPrefix A P.rounds le_rfl).bind fun tr =>
    P.decide (fun r => tr r)

/-- Total blackboard communication complexity in bits: `∑_r ⌈log₂ |Msg r|⌉`. -/
def commBits (P : BlackboardProtocol M L') : ℕ :=
  ∑ r : Fin P.rounds, Nat.clog 2 (Fintype.card (P.Msg r))

/-- Protocol `P` solves `DISJ_{M, L'}` with two-sided error at most `η`. -/
def SolvesDISJ (P : BlackboardProtocol M L') (η : ℝ) : Prop :=
  (∀ A, IsDisjNO M L' A → ((P.eval A).toMeasure {true}).toReal ≤ η) ∧
  (∀ A, IsDisjYES M L' A → ((P.eval A).toMeasure {false}).toReal ≤ η)

end BlackboardProtocol

/-! #### 2.3 Exact Numerical Parameter Bounds for Theorem 1 (Step 1 of `thm:book-multipass`) -/

/-- Exact rational lower bound `0.223 < ln(5/4)` and upper bound `ln(5/4) < 0.225`. -/
lemma log_five_fourths_bounds :
    (0.223 : ℝ) < Real.log (5 / 4) ∧ Real.log (5 / 4) < 0.225 := by
  constructor
  · rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have hexp := Real.exp_bound' (x := (0.223 : ℝ)) (n := 4) (by norm_num) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial, Nat.cast_one, pow_zero, pow_one, div_one] at hexp
    norm_num at hexp
    linarith
  · rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have hexp := Real.sum_le_exp_of_nonneg (x := (0.225 : ℝ)) (by norm_num) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial, Nat.cast_one, pow_zero, pow_one, div_one] at hexp
    norm_num at hexp
    linarith

/-- Parameters `(g, L', M)` of Theorem 1 (`thm:book-multipass`). -/
noncomputable def thm1_g (ε : ℝ) : ℕ := ⌊Real.log (5 / 4) / ε⌋₊
noncomputable def thm1_L' (ε Δ : ℝ) : ℕ := ⌈(2 * Δ + 1) / (thm1_g ε : ℝ)⌉₊
noncomputable def thm1_M (T : ℕ) (ε Δ : ℝ) : ℕ := ⌊(T : ℝ) / (thm1_g ε : ℝ)⌋₊ - thm1_L' ε Δ

/-- Complete verification of all Step-1 parameter inequalities of Theorem 1. -/
theorem thm1_param_bounds {T : ℕ} {ε Δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ Real.log (5 / 4))
    (hT : 100 ≤ T) (hΔlo : 1 / (2 * ε) ≤ Δ) (hΔhi : Δ ≤ (T : ℝ) / 20) :
    let g := thm1_g ε
    let L' := thm1_L' ε Δ
    let M := thm1_M T ε Δ
    1 ≤ g ∧
    (g : ℝ) ≤ Real.log (5 / 4) / ε ∧
    Real.log (5 / 4) / (2 * ε) ≤ (g : ℝ) ∧
    5 ≤ L' ∧
    2 * Δ + 1 ≤ (g : ℝ) * (L' : ℝ) ∧
    (g : ℝ) * (L' : ℝ) < 3 * Δ ∧
    g * (M + L') ≤ T ∧
    (T : ℝ) / (2 * (g : ℝ)) < (M : ℝ) ∧
    (g : ℝ) * (L' : ℝ) ^ 2 < (18 / Real.log (5 / 4)) * ε * Δ ^ 2 := by
  have ⟨hln_lo, hln_hi⟩ := log_five_fourths_bounds
  have hln_pos : 0 < Real.log (5 / 4) := by linarith
  set g := thm1_g ε with hg_def
  set L' := thm1_L' ε Δ with hL'_def
  set M := thm1_M T ε Δ with hM_def
  have hratio_ge1 : (1 : ℝ) ≤ Real.log (5 / 4) / ε := (one_le_div hε0).mpr hε1
  have hg_ge1 : 1 ≤ g := Nat.le_floor (by simpa using hratio_ge1)
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_ge1
  have hg_le : (g : ℝ) ≤ Real.log (5 / 4) / ε :=
    Nat.floor_le (div_nonneg hln_pos.le hε0.le)
  have hg_gt : Real.log (5 / 4) / ε - 1 < (g : ℝ) := by
    have := Nat.lt_floor_add_one (Real.log (5 / 4) / ε)
    change Real.log (5 / 4) / ε < (g : ℝ) + 1 at this
    linarith
  have hg_half : Real.log (5 / 4) / (2 * ε) ≤ (g : ℝ) := by
    have h1 : (g : ℝ) + 1 ≤ 2 * (g : ℝ) := by
      have : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_ge1
      linarith
    have h2 : Real.log (5 / 4) / ε ≤ 2 * (g : ℝ) := by linarith
    have h3 : Real.log (5 / 4) / (2 * ε) = (Real.log (5 / 4) / ε) / 2 := by ring
    linarith
  have hΔ_pos : 0 < Δ := lt_of_lt_of_le (by positivity) hΔlo
  have h1_le_2εΔ : 1 ≤ 2 * ε * Δ := by
    have := mul_le_mul_of_nonneg_left hΔlo (show (0 : ℝ) ≤ 2 * ε by positivity)
    have hmul : 2 * ε * (1 / (2 * ε)) = 1 := by field_simp
    linarith
  have hg_lt_045Δ : (g : ℝ) < 0.45 * Δ := by
    have h1 : Real.log (5 / 4) / ε ≤ 2 * Real.log (5 / 4) * Δ := by
      rw [div_le_iff₀ hε0]
      nlinarith
    nlinarith
  have h1_lt_045Δ : (1 : ℝ) < 0.45 * Δ := by nlinarith
  have hL'_ge_real : (2 * Δ + 1) / (g : ℝ) ≤ (L' : ℝ) := Nat.le_ceil _
  have hgL'_ge : 2 * Δ + 1 ≤ (g : ℝ) * (L' : ℝ) := by
    have h := (div_le_iff₀ hg_pos).mp hL'_ge_real
    linarith
  have hL'_gt4 : (4 : ℝ) < (L' : ℝ) := by
    have h1 : (4 : ℝ) * (g : ℝ) < 2 * Δ + 1 := by linarith
    have h2 : (4 : ℝ) < (2 * Δ + 1) / (g : ℝ) := (lt_div_iff₀ hg_pos).mpr h1
    linarith
  have hL'_ge5 : 5 ≤ L' := by
    have : (4 : ℕ) < L' := by exact_mod_cast hL'_gt4
    omega
  have hL'_lt : (L' : ℝ) < (2 * Δ + 1) / (g : ℝ) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hgL'_lt : (g : ℝ) * (L' : ℝ) < 3 * Δ := by
    have h1 : (g : ℝ) * (L' : ℝ) < (g : ℝ) * ((2 * Δ + 1) / (g : ℝ) + 1) :=
      mul_lt_mul_of_pos_left hL'_lt hg_pos
    have h2 : (g : ℝ) * ((2 * Δ + 1) / (g : ℝ) + 1) = 2 * Δ + 1 + (g : ℝ) := by
      field_simp [hg_pos.ne']
    linarith
  have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
  have hg_add_gL'_lt : (g : ℝ) + (g : ℝ) * (L' : ℝ) < 0.1725 * (T : ℝ) := by
    linarith
  have hL'_le_floor : L' ≤ ⌊(T : ℝ) / (g : ℝ)⌋₊ := by
    have hlt : (L' : ℝ) < (T : ℝ) / (g : ℝ) := by
      rw [lt_div_iff₀ hg_pos]
      linarith
    exact Nat.le_floor (le_of_lt hlt)
  have hM_add_L' : M + L' = ⌊(T : ℝ) / (g : ℝ)⌋₊ := Nat.sub_add_cancel hL'_le_floor
  have hg_mul_ML'_le : g * (M + L') ≤ T := by
    rw [hM_add_L']
    have h1 : (g : ℝ) * (⌊(T : ℝ) / (g : ℝ)⌋₊ : ℝ) ≤ (T : ℝ) := by
      have := Nat.floor_le (div_nonneg hT_pos.le hg_pos.le)
      exact (le_div_iff₀' hg_pos).mp this
    exact_mod_cast h1
  have hM_gt : (T : ℝ) / (2 * (g : ℝ)) < (M : ℝ) := by
    have hM_cast : (M : ℝ) = (⌊(T : ℝ) / (g : ℝ)⌋₊ : ℝ) - (L' : ℝ) := by
      change ((⌊(T : ℝ) / (g : ℝ)⌋₊ - L' : ℕ) : ℝ) = _
      exact Nat.cast_sub hL'_le_floor
    have hfl_gt : (T : ℝ) / (g : ℝ) - 1 < (⌊(T : ℝ) / (g : ℝ)⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one ((T : ℝ) / (g : ℝ))
      linarith
    have hgM_gt : (T : ℝ) / 2 < (g : ℝ) * (M : ℝ) := by
      have h1 : (g : ℝ) * ((T : ℝ) / (g : ℝ) - 1 - (L' : ℝ)) = (T : ℝ) - (g : ℝ) - (g : ℝ) * (L' : ℝ) := by
        field_simp [hg_pos.ne']
      have h2 : (g : ℝ) * ((T : ℝ) / (g : ℝ) - 1 - (L' : ℝ)) < (g : ℝ) * (M : ℝ) := by
        refine mul_lt_mul_of_pos_left ?_ hg_pos
        linarith
      linarith
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hgL'sq_lt : (g : ℝ) * (L' : ℝ) ^ 2 < (18 / Real.log (5 / 4)) * ε * Δ ^ 2 := by
    have hsq : ((g : ℝ) * (L' : ℝ)) ^ 2 < (3 * Δ) ^ 2 := by
      nlinarith
    have hEq : (g : ℝ) * (L' : ℝ) ^ 2 = ((g : ℝ) * (L' : ℝ)) ^ 2 / (g : ℝ) := by
      field_simp [hg_pos.ne']
    rw [hEq]
    have hinv : ((g : ℝ) * (L' : ℝ)) ^ 2 / (g : ℝ) < (3 * Δ) ^ 2 / (Real.log (5 / 4) / (2 * ε)) := by
      calc
        ((g : ℝ) * (L' : ℝ)) ^ 2 / (g : ℝ)
          < (3 * Δ) ^ 2 / (g : ℝ) := div_lt_div_of_pos_right hsq hg_pos
        _ ≤ (3 * Δ) ^ 2 / (Real.log (5 / 4) / (2 * ε)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hg_half
    have hsimp : (3 * Δ) ^ 2 / (Real.log (5 / 4) / (2 * ε)) = (18 / Real.log (5 / 4)) * ε * Δ ^ 2 := by
      field_simp [hln_pos.ne']
      ring
    linarith
  exact ⟨hg_ge1, hg_le, hg_half, hL'_ge5, hgL'_ge, hgL'_lt, hg_mul_ML'_le, hM_gt, hgL'sq_lt⟩

/-! #### 2.4 Explicit `g`-User Duplication Stream Construction -/

/-- Canonical injection of user-copy pairs `(u, r) ∈ Fin M × Fin g` into `Fin N` when `g * M ≤ N`. -/
def dupUserId {M g N : ℕ} (hN : g * M ≤ N) (u : Fin M) (r : Fin g) : Fin N :=
  ⟨u.1 * g + r.1, by
    have h1 : u.1 * g + r.1 < (u.1 + 1) * g := by
      rw [Nat.add_mul, one_mul]; exact Nat.add_lt_add_left r.2 _
    have h2 : (u.1 + 1) * g ≤ M * g := Nat.mul_le_mul_right g u.2
    rw [Nat.mul_comm] at hN
    omega⟩

lemma dupUserId_injective {M g N : ℕ} (hN : g * M ≤ N) :
    Function.Injective (fun p : Fin M × Fin g => dupUserId hN p.1 p.2) := by
  rintro ⟨u₁, r₁⟩ ⟨u₂, r₂⟩ h
  have hval : u₁.1 * g + r₁.1 = u₂.1 * g + r₂.1 := congrArg Fin.val h
  have hr : r₁.1 = r₂.1 := by
    have := congrArg (· % g) hval
    simp [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r₁.2, Nat.mod_eq_of_lt r₂.2] at this
    exact this
  have hu : u₁.1 = u₂.1 := by
    have hg0 : 0 < g := Nat.zero_lt_of_lt r₁.2
    have hmul : u₁.1 * g = u₂.1 * g := by omega
    exact Nat.eq_of_mul_eq_mul_right hg0 hmul
  exact Prod.ext (Fin.ext hu) (Fin.ext hr)

/-- Deterministic list of elements of a `Finset (Fin M)` (ordered by `Fin.val`). -/
def finsetToList {M : ℕ} (S : Finset (Fin M)) : List (Fin M) :=
  (List.finRange M).filter (fun u => decide (u ∈ S))

lemma mem_finsetToList {M : ℕ} (S : Finset (Fin M)) (u : Fin M) :
    u ∈ finsetToList S ↔ u ∈ S := by
  simp [finsetToList]

lemma nodup_finsetToList {M : ℕ} (S : Finset (Fin M)) : (finsetToList S).Nodup :=
  (List.nodup_finRange M).filter _

lemma length_finsetToList {M : ℕ} (S : Finset (Fin M)) :
    (finsetToList S).length = S.card := by
  have h1 : (finsetToList S).toFinset = S := by
    ext u
    simp [mem_finsetToList]
  calc
    (finsetToList S).length = (finsetToList S).toFinset.card :=
      (List.toFinset_card_of_nodup (nodup_finsetToList S)).symm
    _ = S.card := by rw [h1]

/-- Player `j`'s local `g`-user duplicated stream block `σ_j` from its subset `S ⊆ Fin M`. -/
def playerBlock {M g N : ℕ} (hN : g * M ≤ N) (S : Finset (Fin M)) : UserStream (Fin N) Bool :=
  (finsetToList S).flatMap fun u =>
    (List.finRange g).map fun r => (dupUserId hN u r, true)

lemma playerBlock_length {M g N : ℕ} (hN : g * M ≤ N) (S : Finset (Fin M)) :
    (playerBlock hN S).length = g * S.card := by
  unfold playerBlock
  rw [List.length_flatMap]
  have hmap : ∀ u ∈ finsetToList S,
      ((List.finRange g).map fun r => (dupUserId hN u r, true)).length = g := by
    intro _ _; simp
  rw [List.map_congr_left hmap, List.map_const', List.sum_replicate, smul_eq_mul,
      length_finsetToList, Nat.mul_comm]

lemma playerBlock_all_true {M g N : ℕ} (hN : g * M ≤ N) (S : Finset (Fin M))
    {p : Fin N × Bool} (hp : p ∈ playerBlock hN S) : p.2 = true := by
  unfold playerBlock at hp
  simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hp
  rcases hp with ⟨_, _, _, rfl⟩
  rfl

lemma mem_playerBlock_fst_iff {M g N : ℕ} (hN : g * M ≤ N) (S : Finset (Fin M)) (uid : Fin N) :
    uid ∈ (playerBlock hN S).map Prod.fst ↔ ∃ u ∈ S, ∃ r : Fin g, uid = dupUserId hN u r := by
  unfold playerBlock
  simp only [List.mem_map, List.mem_flatMap, List.mem_finRange, true_and, Prod.exists,
    mem_finsetToList]
  constructor
  · rintro ⟨_, _, ⟨u, hu, r, hEq⟩, rfl⟩
    have h1 := congrArg Prod.fst hEq
    exact ⟨u, hu, r, h1.symm⟩
  · rintro ⟨u, hu, r, rfl⟩
    exact ⟨dupUserId hN u r, true, ⟨u, hu, r, rfl⟩, rfl⟩

lemma playerBlock_onePerUser {M g N : ℕ} (hN : g * M ≤ N) (S : Finset (Fin M)) :
    OnePerUser (playerBlock hN S) := by
  unfold OnePerUser playerBlock
  rw [List.map_flatMap]
  rw [List.nodup_flatMap]
  refine ⟨?_, ?_⟩
  · intro u _
    rw [List.map_map]
    refine (List.nodup_finRange g).map ?_
    intro r₁ r₂ h
    exact (Prod.mk.inj (dupUserId_injective hN h)).2
  · refine (nodup_finsetToList S).imp ?_
    intro u₁ u₂ hne uid h₁ h₂
    simp only [List.mem_map, List.mem_finRange, true_and] at h₁ h₂
    rcases h₁ with ⟨_, ⟨r₁, rfl⟩, rfl⟩
    rcases h₂ with ⟨_, ⟨r₂, rfl⟩, hEq⟩
    exact hne (Prod.mk.inj (dupUserId_injective hN hEq.symm)).1

/-- Concatenated stream `σ(A) = σ_0 ++ σ_1 ++ ... ++ σ_{L'-1}` over `L'` players. -/
def disjStream {M L' g N : ℕ} (hN : g * M ≤ N) (A : Fin L' → Finset (Fin M)) :
    UserStream (Fin N) Bool :=
  (List.finRange L').flatMap fun j => playerBlock hN (A j)

lemma disjStream_length {M L' g N : ℕ} (hN : g * M ≤ N) (A : Fin L' → Finset (Fin M)) :
    (disjStream hN A).length = g * disjWeight A := by
  unfold disjStream disjWeight
  rw [List.length_flatMap]
  have hmap : List.map (fun j => (playerBlock hN (A j)).length) (List.finRange L') =
      List.map (fun j => g * (A j).card) (List.finRange L') := by
    congr 1; funext j; exact playerBlock_length hN (A j)
  rw [hmap]
  have hsum : (List.map (fun j : Fin L' => g * (A j).card) (List.finRange L')).sum =
      ∑ j : Fin L', g * (A j).card := by
    rw [← Fin.sum_univ_def]
  rw [hsum, ← Finset.mul_sum]

lemma disjStream_all_true {M L' g N : ℕ} (hN : g * M ≤ N) (A : Fin L' → Finset (Fin M))
    {p : Fin N × Bool} (hp : p ∈ disjStream hN A) : p.2 = true := by
  unfold disjStream at hp
  simp only [List.mem_flatMap, List.mem_finRange, true_and] at hp
  rcases hp with ⟨j, hj⟩
  exact playerBlock_all_true hN (A j) hj

lemma disjStream_binarySum {M L' g N : ℕ} (hN : g * M ≤ N) (A : Fin L' → Finset (Fin M)) :
    binarySum (disjStream hN A) = g * disjWeight A := by
  rw [binarySum_eq_length_of_all_true (fun _ hp => disjStream_all_true hN A hp),
      disjStream_length]

/-- On any NO-instance, `disjStream hN A` is `OnePerUser`. -/
theorem disjStream_onePerUser_of_NO {M L' g N : ℕ} (hN : g * M ≤ N)
    {A : Fin L' → Finset (Fin M)} (hNO : IsDisjNO M L' A) :
    OnePerUser (disjStream hN A) := by
  unfold OnePerUser disjStream
  rw [List.map_flatMap, List.nodup_flatMap]
  refine ⟨fun j _ => playerBlock_onePerUser hN (A j), ?_⟩
  refine (List.nodup_finRange L').imp ?_
  intro j₁ j₂ hne uid h₁ h₂
  rw [mem_playerBlock_fst_iff] at h₁ h₂
  rcases h₁ with ⟨u₁, hu₁, r₁, rfl⟩
  rcases h₂ with ⟨u₂, hu₂, r₂, hEq⟩
  have hu : u₁ = u₂ := (Prod.mk.inj (dupUserId_injective hN hEq)).1
  subst hu
  exact Finset.disjoint_left.mp (hNO j₁ j₂ hne) hu₁ hu₂

/-- List of the `g` user IDs corresponding to the colliding item `uStar`. -/
def collidingUsers {M g N : ℕ} (hN : g * M ≤ N) (uStar : Fin M) : List (Fin N) :=
  (List.finRange g).map fun r => dupUserId hN uStar r

lemma collidingUsers_length {M g N : ℕ} (hN : g * M ≤ N) (uStar : Fin M) :
    (collidingUsers hN uStar).length = g := by
  simp [collidingUsers]

/-- Deleting the `g` user copies of `uStar` from `playerBlock hN S` produces
`playerBlock hN (S.erase uStar)`. -/
lemma removeUsers_playerBlock {M g N : ℕ} (hN : g * M ≤ N) (uStar : Fin M) (S : Finset (Fin M)) :
    removeUsers (collidingUsers hN uStar) (playerBlock hN S) = playerBlock hN (S.erase uStar) := by
  rw [removeUsers_eq_filter]
  unfold playerBlock
  rw [List.filter_flatMap]
  have hstep : ∀ u : Fin M,
      ((List.finRange g).map fun r => (dupUserId hN u r, true)).filter
          (fun p => decide (p.1 ∉ collidingUsers hN uStar)) =
        if u = uStar then [] else (List.finRange g).map fun r => (dupUserId hN u r, true) := by
    intro u
    by_cases hu : u = uStar
    · subst hu
      simp only [↓reduceIte, List.filter_eq_nil_iff, List.mem_map, List.mem_finRange, true_and,
        forall_exists_index, forall_apply_eq_imp_iff, decide_eq_true_eq, not_not]
      intro r
      exact List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩
    · simp only [hu, ↓reduceIte, List.filter_eq_self, List.mem_map, List.mem_finRange, true_and,
        forall_exists_index, forall_apply_eq_imp_iff, decide_eq_true_eq]
      intro r hmem
      simp only [collidingUsers, List.mem_map, List.mem_finRange, true_and] at hmem
      rcases hmem with ⟨r', hEq⟩
      exact hu (Prod.mk.inj (dupUserId_injective hN hEq.symm)).1
  have hflat :
      (finsetToList S).flatMap (fun u =>
        ((List.finRange g).map fun r => (dupUserId hN u r, true)).filter
          (fun p => decide (p.1 ∉ collidingUsers hN uStar))) =
      ((finsetToList S).filter (fun u => decide (u ≠ uStar))).flatMap
        (fun u => (List.finRange g).map fun r => (dupUserId hN u r, true)) := by
    induction (finsetToList S) with
    | nil => rfl
    | cons u rest ih =>
      simp only [List.flatMap_cons, List.filter_cons, hstep u]
      by_cases hu : u = uStar
      · simp only [hu, ↓reduceIte, List.nil_append, ne_eq, not_true_eq_false, decide_false]
        exact ih
      · simp only [hu, ↓reduceIte, ne_eq, not_false_eq_true, decide_true, List.flatMap_cons]
        rw [ih]
  rw [hflat]
  congr 1
  unfold finsetToList
  rw [List.filter_filter]
  congr 1
  funext u
  by_cases h1 : u ∈ S <;> by_cases h2 : u = uStar <;> simp [h1, h2]

/-- On any YES-instance with unique colliding item `uStar`, deleting the `g` user copies of `uStar`
from `disjStream hN A` produces `disjStream hN (fun j => (A j).erase uStar)`, which is
`OnePerUser` and has `binarySum = g * disjWeight A - g * L'`. -/
theorem disjStream_yes_base {M L' g N : ℕ} (hN : g * M ≤ N)
    {A : Fin L' → Finset (Fin M)} {uStar : Fin M}
    (hmem : ∀ j : Fin L', uStar ∈ A j)
    (hdisj : ∀ j₁ j₂ : Fin L', j₁ ≠ j₂ → Disjoint ((A j₁).erase uStar) ((A j₂).erase uStar)) :
    let σBase := removeUsers (collidingUsers hN uStar) (disjStream hN A)
    σBase = disjStream hN (fun j => (A j).erase uStar) ∧
    OnePerUser σBase ∧
    binarySum σBase + g * L' = g * disjWeight A := by
  have hEq : removeUsers (collidingUsers hN uStar) (disjStream hN A) =
      disjStream hN (fun j => (A j).erase uStar) := by
    rw [removeUsers_eq_filter]
    unfold disjStream
    rw [List.filter_flatMap]
    congr 1
    funext j
    rw [← removeUsers_eq_filter, removeUsers_playerBlock]
  refine ⟨hEq, ?_, ?_⟩
  · rw [hEq]
    exact disjStream_onePerUser_of_NO hN hdisj
  · rw [hEq, disjStream_binarySum]
    unfold disjWeight
    have hsplit : ∀ j : Fin L', (A j).card = ((A j).erase uStar).card + 1 := fun j =>
      (Finset.card_erase_add_one (hmem j)).symm
    have hsum : ∑ j : Fin L', (A j).card = (∑ j : Fin L', ((A j).erase uStar).card) + L' := by
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one]
    rw [hsum, Nat.mul_add]

/-! #### 2.5 Exact Multi-Pass Streaming to Blackboard Protocol Simulation -/

/-- Exact blackboard simulation of an `R`-pass finite-state streaming algorithm `Alg` on
`disjStream hN A` (Steps 2–4 of Theorem 1).

Round indexing: `rounds = R * L'`, where round `r = pass * L' + j` has speaker `j : Fin L'`.
* On pass `0` (`r < L'`), player `j` posts `(state : S, runningSum : Fin (T + 1))`.
* On passes `1, ..., R - 1` (`r ≥ L'`), player `j` posts `(state : S, 0 : Fin 1)`, whose
  cardinality is identically `|S|` (`0` extra bits!).
* At the end, the public decision rule reads the final state `s_final` (from round `R * L' - 1`)
  and total weight `W` (from round `L' - 1`), samples `y ~ Alg.out s_final`, and outputs `true`
  (YES) iff `y ≤ g * W - Δ - 1`. -/
noncomputable def streamToBlackboard {M L' g N T R : ℕ} {S : Type}
    [Fintype S] [Nonempty S]
    (hN : g * M ≤ N) (hL' : 0 < L') (hR : 0 < R) (Δ : ℝ)
    (Alg : MultiPassStreamingAlg (Fin N × Bool) S ℝ R) : BlackboardProtocol M L' where
  rounds := R * L'
  speaker r := ⟨r.1 % L', Nat.mod_lt r.1 hL'⟩
  Msg r := S × Fin (if r.1 < L' then T + 1 else 1)
  msgFintype r := inferInstance
  msgNonempty r :=
    ⟨(Classical.arbitrary S, ⟨0, by split_ifs <;> omega⟩)⟩
  send r tr mySet := by
    classical
    let prevStatePMF : PMF S :=
      if h0 : r.1 = 0 then
        Alg.init
      else
        PMF.pure (tr ⟨r.1 - 1, Nat.sub_lt (Nat.pos_of_ne_zero h0) Nat.one_pos⟩).1
    have hpass_lt : r.1 / L' < R := by
      have hr' : r.1 < L' * R := lt_of_lt_of_eq r.2 (Nat.mul_comm R L')
      exact Nat.div_lt_of_lt_mul hr'
    let passIdx : Fin R := ⟨r.1 / L', hpass_lt⟩
    let nextStatePMF : PMF S :=
      prevStatePMF.bind fun s => Alg.runPassFrom passIdx s (playerBlock hN mySet)
    let sumCoord : Fin (if r.1 < L' then T + 1 else 1) :=
      if hr : r.1 < L' then
        let prevSum : ℕ :=
          if h0 : r.1 = 0 then 0
          else (tr ⟨r.1 - 1, Nat.sub_lt (Nat.pos_of_ne_zero h0) Nat.one_pos⟩).2.1
        ⟨min T (prevSum + mySet.card), by split_ifs; omega⟩
      else
        ⟨0, by split_ifs; omega⟩
    exact nextStatePMF.map fun s => (s, sumCoord)
  decide tr := by
    classical
    let lastRound : Fin (R * L') := ⟨R * L' - 1, Nat.sub_lt (Nat.mul_pos hR hL') Nat.one_pos⟩
    let pass0Last : Fin (R * L') := ⟨L' - 1, lt_of_lt_of_le (Nat.sub_lt hL' Nat.one_pos)
      (Nat.le_mul_of_pos_left L' hR)⟩
    let W : ℕ := (tr pass0Last).2.1
    let finalState : S := (tr lastRound).1
    exact (Alg.out finalState).map fun y => decide (y ≤ (g : ℝ) * (W : ℝ) - Δ - 1)

/-- Exact bit-complexity upper bound of `streamToBlackboard`:
`commBits ≤ L' * (R * Nat.clog 2 |S| + Nat.clog 2 (T + 1))`. -/
theorem streamToBlackboard_commBits {M L' g N T R : ℕ} {S : Type}
    [Fintype S] [Nonempty S]
    (hN : g * M ≤ N) (hL' : 0 < L') (hR : 0 < R) (Δ : ℝ)
    (Alg : MultiPassStreamingAlg (Fin N × Bool) S ℝ R) :
    (streamToBlackboard (T := T) hN hL' hR Δ Alg).commBits ≤
      L' * (R * Alg.spaceBits + Nat.clog 2 (T + 1)) := by
  unfold BlackboardProtocol.commBits streamToBlackboard MultiPassStreamingAlg.spaceBits
  dsimp only
  have hclog_mul : ∀ a b : ℕ, Nat.clog 2 (a * b) ≤ Nat.clog 2 a + Nat.clog 2 b := by
    intro a b
    refine (Nat.clog_le_iff_le_pow (by norm_num)).mpr ?_
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.le_pow_clog (by norm_num) a) (Nat.le_pow_clog (by norm_num) b)
  have hbound : ∀ r : Fin (R * L'),
      Nat.clog 2 (Fintype.card (S × Fin (if r.1 < L' then T + 1 else 1))) ≤
        Nat.clog 2 (Fintype.card S) + if r.1 < L' then Nat.clog 2 (T + 1) else 0 := by
    intro r
    rw [Fintype.card_prod, Fintype.card_fin]
    by_cases hr : r.1 < L'
    · simp only [hr, ↓reduceIte]
      exact hclog_mul _ _
    · simp [hr]
  calc
    ∑ r : Fin (R * L'), Nat.clog 2 (Fintype.card (S × Fin (if r.1 < L' then T + 1 else 1)))
      ≤ ∑ r : Fin (R * L'),
          (Nat.clog 2 (Fintype.card S) + if r.1 < L' then Nat.clog 2 (T + 1) else 0) :=
        Finset.sum_le_sum fun r _ => hbound r
    _ = (∑ _r : Fin (R * L'), Nat.clog 2 (Fintype.card S)) +
          ∑ r : Fin (R * L'), (if r.1 < L' then Nat.clog 2 (T + 1) else 0) :=
        Finset.sum_add_distrib
    _ = (R * L') * Nat.clog 2 (Fintype.card S) + L' * Nat.clog 2 (T + 1) := by
        congr 1
        · simp [Finset.sum_const]
        · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
          congr 1
          have hcard : (Finset.univ.filter (fun r : Fin (R * L') => r.1 < L')).card =
              (Finset.range L').card := by
            refine Finset.card_bij (fun (r : Fin (R * L')) _ => r.1) ?_ ?_ ?_
            · intro r hr
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
              exact Finset.mem_range.mpr hr
            · intro r₁ _ r₂ _ h; exact Fin.ext h
            · intro k hk
              have hk' : k < L' := Finset.mem_range.mp hk
              have hkRL : k < R * L' := lt_of_lt_of_le hk' (Nat.le_mul_of_pos_left L' hR)
              exact ⟨⟨k, hkRL⟩, by simp [hk'], rfl⟩
          simpa [Finset.card_range] using hcard
    _ = L' * (R * Nat.clog 2 (Fintype.card S) + Nat.clog 2 (T + 1)) := by ring

/-- Partial concatenation of player blocks `0, ..., j - 1`. -/
private def disjStreamPrefix {M L' g N : ℕ} (hN : g * M ≤ N)
    (A : Fin L' → Finset (Fin M)) (j : ℕ) : UserStream (Fin N) Bool :=
  ((List.finRange L').take j).flatMap fun i => playerBlock hN (A i)

private lemma disjStreamPrefix_zero {M L' g N : ℕ} (hN : g * M ≤ N)
    (A : Fin L' → Finset (Fin M)) : disjStreamPrefix hN A 0 = [] := by
  simp [disjStreamPrefix]

private lemma disjStreamPrefix_succ {M L' g N : ℕ} (hN : g * M ≤ N)
    (A : Fin L' → Finset (Fin M)) {j : ℕ} (hj : j < L') :
    disjStreamPrefix hN A (j + 1) =
      disjStreamPrefix hN A j ++ playerBlock hN (A ⟨j, hj⟩) := by
  unfold disjStreamPrefix
  have htake : (List.finRange L').take (j + 1) = (List.finRange L').take j ++ [⟨j, hj⟩] := by
    rw [List.take_succ_eq_append_getElem (by simp [hj])]
    simp
  rw [htake, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

private lemma disjStreamPrefix_full {M L' g N : ℕ} (hN : g * M ≤ N)
    (A : Fin L' → Finset (Fin M)) : disjStreamPrefix hN A L' = disjStream hN A := by
  unfold disjStreamPrefix disjStream
  rw [List.take_of_length_le (by simp)]

/-- Partial weight `∑_{i < j} |A i|`. -/
private def partialWeight {M L' : ℕ} (A : Fin L' → Finset (Fin M)) (j : ℕ) : ℕ :=
  ∑ i : Fin L', if i.1 < j then (A i).card else 0

private lemma partialWeight_zero {M L' : ℕ} (A : Fin L' → Finset (Fin M)) :
    partialWeight A 0 = 0 := by
  simp [partialWeight]

private lemma partialWeight_succ {M L' : ℕ} (A : Fin L' → Finset (Fin M)) {j : ℕ} (hj : j < L') :
    partialWeight A (j + 1) = partialWeight A j + (A ⟨j, hj⟩).card := by
  unfold partialWeight
  have hsplit : ∀ i : Fin L',
      (if i.1 < j + 1 then (A i).card else 0) =
        (if i.1 < j then (A i).card else 0) + (if i = ⟨j, hj⟩ then (A i).card else 0) := by
    intro i
    by_cases hi : i = ⟨j, hj⟩
    · subst hi; simp
    · have hne : i.1 ≠ j := fun h => hi (Fin.ext h)
      have hiff : i.1 < j + 1 ↔ i.1 < j := by omega
      simp [hi, hiff]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  simp

private lemma partialWeight_full {M L' : ℕ} (A : Fin L' → Finset (Fin M)) :
    partialWeight A L' = disjWeight A := by
  unfold partialWeight disjWeight
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [i.2]

private lemma partialWeight_le_disjWeight {M L' : ℕ} (A : Fin L' → Finset (Fin M)) (j : ℕ) :
    partialWeight A j ≤ disjWeight A := by
  unfold partialWeight disjWeight
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs <;> omega

/-- Exact simulation equivalence: the output distribution of `streamToBlackboard` on input `A`
with `disjWeight A ≤ T` coincides identically with thresholding `Alg.eval (disjStream hN A)` at
`g * disjWeight A - Δ - 1`. -/
theorem streamToBlackboard_eval_eq {M L' g N T R : ℕ} {S : Type}
    [Fintype S] [Nonempty S]
    (hN : g * M ≤ N) (hL' : 0 < L') (hR : 0 < R) (Δ : ℝ)
    (Alg : MultiPassStreamingAlg (Fin N × Bool) S ℝ R)
    (A : Fin L' → Finset (Fin M)) (hW : disjWeight A ≤ T) :
    (streamToBlackboard (T := T) hN hL' hR Δ Alg).eval A =
      (Alg.eval (disjStream hN A)).map (fun y => decide (y ≤ (g : ℝ) * (disjWeight A : ℝ) - Δ - 1)) := by
  classical
  let P := streamToBlackboard (T := T) hN hL' hR Δ Alg
  let targetState : (k : ℕ) → k ≤ R * L' → PMF S := fun k hk =>
    if hk0 : k = 0 then Alg.init
    else
      let p := (k - 1) / L'
      let j := (k - 1) % L'
      have hp : p < R := Nat.div_lt_of_lt_mul (by
        have : k - 1 < R * L' := by omega
        rwa [Nat.mul_comm] at this)
      (Alg.runPasses p (Nat.le_of_lt hp) (disjStream hN A)).bind fun s =>
        Alg.runPassFrom ⟨p, hp⟩ s (disjStreamPrefix hN A (j + 1))
  let extract : (k : ℕ) → (hk : k ≤ R * L') → (hkpos : 0 < k) →
      P.PrefixTranscript k hk → S × ℕ := fun k hk hkpos tr =>
    let lastIdx : Fin k := ⟨k - 1, Nat.sub_lt hkpos Nat.one_pos⟩
    let sumPos : ℕ := min (k - 1) (L' - 1)
    let sumIdx : Fin k := ⟨sumPos, by omega⟩
    ((tr lastIdx).1, (tr sumIdx).2.1)
  have hInv : ∀ (k : ℕ) (hk : k ≤ R * L') (hkpos : 0 < k),
      (P.runPrefix A k hk).map (extract k hk hkpos) =
        (targetState k hk).map (fun s => (s, partialWeight A (min k L'))) := by
    intro k
    induction k with
    | zero => intro _ h0; omega
    | succ k ih =>
      intro hk _
      have hk_le : k ≤ R * L' := Nat.le_of_succ_le hk
      by_cases hk0 : k = 0
      · subst hk0
        have hrun1 : P.runPrefix A 1 hk =
            (P.send ⟨0, hk⟩ (fun i => Fin.elim0 i) (A (P.speaker ⟨0, hk⟩))).map
              (fun m => P.snocTranscript hk (fun i => Fin.elim0 i) m) := by
          simp only [BlackboardProtocol.runPrefix]
          exact PMF.pure_bind _ _
        rw [hrun1, PMF.map_comp]
        have hmin_card : min T (A ⟨0, hL'⟩).card = partialWeight A (min 1 L') := by
          have hleT : (A ⟨0, hL'⟩).card ≤ T :=
            (Finset.single_le_sum (f := fun i => (A i).card) (fun _ _ => Nat.zero_le _)
              (Finset.mem_univ ⟨0, hL'⟩)).trans hW
          have hmin1 : min 1 L' = 1 := by omega
          rw [Nat.min_eq_right hleT, hmin1, partialWeight_succ A hL', partialWeight_zero, zero_add]
        have hts : targetState 1 hk =
            Alg.init.bind (fun s => Alg.runPassFrom ⟨0, hR⟩ s (playerBlock hN (A ⟨0, hL'⟩))) := by
          simp only [targetState, Nat.one_ne_zero, ↓reduceDIte, Nat.sub_self, Nat.zero_div,
            Nat.zero_mod, MultiPassStreamingAlg.runPasses]
          rw [disjStreamPrefix_succ hN A hL', disjStreamPrefix_zero, List.nil_append]
        rw [hts]
        have hsend0 :
            P.send ⟨0, hk⟩ (fun i => Fin.elim0 i) (A (P.speaker ⟨0, hk⟩)) =
              (Alg.init.bind fun s => Alg.runPassFrom ⟨0, hR⟩ s (playerBlock hN (A ⟨0, hL'⟩))).map
                fun s => (s, (⟨min T (0 + (A ⟨0, hL'⟩).card), by
                  simp only [hL', ↓reduceIte]; exact Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩ :
                  Fin (if (0 : ℕ) < L' then T + 1 else 1))) := by
          simp [P, streamToBlackboard, hL']
        rw [hsend0]
        erw [PMF.map_comp]
        congr 1
        funext s
        have hcast_eq : ∀ {a b : ℕ} (hab : a = b) (h : (S × Fin a) = (S × Fin b))
            (m : S × Fin a),
            (cast h m).1 = m.1 ∧ (cast h m).2.1 = m.2.1 := by
          intro a b hab h m; subst hab; exact ⟨rfl, rfl⟩
        have hsnoc : ∀ (m : S × Fin (if (0 : ℕ) < L' then T + 1 else 1)),
            extract 1 hk Nat.one_pos (P.snocTranscript hk (fun i => Fin.elim0 i) m) = (m.1, m.2.1) := by
          intro m
          unfold extract BlackboardProtocol.snocTranscript
          have hlt0 : ¬ (0 + 1 - 1) < 0 := by omega
          have hmin_lt : ¬ min (0 + 1 - 1) (L' - 1) < 0 := by omega
          simp only [hlt0, hmin_lt, ↓reduceDIte]
          refine Prod.ext ?_ ?_
          · exact (hcast_eq rfl _ m).1
          · exact (hcast_eq (by simp) _ m).2
        exact (hsnoc _).trans (by simp [zero_add, hmin_card])
      · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
        have hpass_lt : k / L' < R := by
          have hk' : k < L' * R := lt_of_lt_of_eq hk (Nat.mul_comm R L')
          exact Nat.div_lt_of_lt_mul hk'
        let stepMap : S × ℕ → PMF (S × ℕ) := fun st =>
          let nextS := Alg.runPassFrom ⟨k / L', hpass_lt⟩ st.1
            (playerBlock hN (A ⟨k % L', Nat.mod_lt k hL'⟩))
          let nextSum := if k < L' then min T (st.2 + (A ⟨k % L', Nat.mod_lt k hL'⟩).card) else st.2
          nextS.map fun s' => (s', nextSum)
        have hbind_eq :
            (P.runPrefix A (k + 1) hk).map (extract (k + 1) hk (Nat.succ_pos k)) =
              ((P.runPrefix A k hk_le).map (extract k hk_le hkpos)).bind stepMap := by
          simp only [BlackboardProtocol.runPrefix, PMF.map_bind, PMF.bind_map]
          congr 1
          funext tr
          rw [PMF.map_comp]
          have hsend :
              P.send ⟨k, hk⟩ tr (A (P.speaker ⟨k, hk⟩)) =
                (Alg.runPassFrom ⟨k / L', hpass_lt⟩ (extract k hk_le hkpos tr).1
                    (playerBlock hN (A ⟨k % L', Nat.mod_lt k hL'⟩))).map
                  fun s' => (s',
                    if hkl : k < L' then
                      (⟨min T ((tr ⟨k - 1, Nat.sub_lt hkpos Nat.one_pos⟩).2.1 +
                          (A ⟨k % L', Nat.mod_lt k hL'⟩).card), by
                        simp only [hkl, ↓reduceIte]
                        exact Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩ :
                        Fin (if k < L' then T + 1 else 1))
                    else
                      (⟨0, by simp only [hkl, ↓reduceIte]; exact Nat.one_pos⟩ :
                        Fin (if k < L' then T + 1 else 1))) := by
            simp only [P, streamToBlackboard, hk0, ↓reduceDIte, PMF.pure_bind, extract]
          rw [hsend]
          erw [PMF.map_comp]
          dsimp only [stepMap]
          congr 1
          funext s'
          have hcongr : ∀ {f : Fin k → ℕ} (v : ∀ i : Fin k, S × Fin (f i))
              {i j : Fin k} (hij : i = j), (v i).2.1 = (v j).2.1 := by
            intro f v i j hij; subst hij; rfl
          have hcast_eq : ∀ {a b : ℕ} (hab : a = b) (h : (S × Fin a) = (S × Fin b))
              (m : S × Fin a),
              (cast h m).1 = m.1 ∧ (cast h m).2.1 = m.2.1 := by
            intro a b hab h m; subst hab; exact ⟨rfl, rfl⟩
          have hlt_k : ¬ (k + 1 - 1) < k := by omega
          by_cases hkl : k < L'
          · have hmin_prev : min (k - 1) (L' - 1) = k - 1 := by omega
            have hlt_min : ¬ min (k + 1 - 1) (L' - 1) < k := by omega
            have hmin_eq_k : min (k + 1 - 1) (L' - 1) = k := by omega
            have hprev_eq :
                (tr ⟨k - 1, Nat.sub_lt hkpos Nat.one_pos⟩).2.1 =
                  (tr ⟨min (k - 1) (L' - 1), by omega⟩).2.1 :=
              hcongr (f := fun i => if i.1 < L' then T + 1 else 1) tr (Fin.ext hmin_prev.symm)
            have hsnoc : ∀ (m : S × Fin (if k < L' then T + 1 else 1)),
                extract (k + 1) hk (Nat.succ_pos k) (P.snocTranscript hk tr m) = (m.1, m.2.1) := by
              intro m
              unfold extract BlackboardProtocol.snocTranscript
              simp only [hlt_k, hlt_min, ↓reduceDIte]
              refine Prod.ext ?_ ?_
              · exact (hcast_eq (by simp) _ m).1
              · exact (hcast_eq (by simp [hkl]) _ m).2
            exact (hsnoc _).trans (by simp [hkl, extract, hprev_eq])
          · have hlt_min : min (k + 1 - 1) (L' - 1) < k := by omega
            have hmin_eq : min (k + 1 - 1) (L' - 1) = min (k - 1) (L' - 1) := by omega
            have hprev_eq :
                (tr ⟨min (k + 1 - 1) (L' - 1), hlt_min⟩).2.1 =
                  (tr ⟨min (k - 1) (L' - 1), by omega⟩).2.1 :=
              hcongr (f := fun i => if i.1 < L' then T + 1 else 1) tr (Fin.ext hmin_eq)
            have hsnoc : ∀ (m : S × Fin (if k < L' then T + 1 else 1)),
                extract (k + 1) hk (Nat.succ_pos k) (P.snocTranscript hk tr m) =
                  (m.1, (tr ⟨min (k + 1 - 1) (L' - 1), hlt_min⟩).2.1) := by
              intro m
              unfold extract BlackboardProtocol.snocTranscript
              simp only [hlt_k, hlt_min, ↓reduceDIte]
              refine Prod.ext ?_ rfl
              exact (hcast_eq (by simp) _ m).1
            refine (hsnoc _).trans ?_
            rw [hprev_eq]
            simp [hkl, extract]
        rw [hbind_eq, ih hk_le hkpos, PMF.bind_map]
        have hsum_step :
            (if k < L' then min T (partialWeight A (min k L') + (A ⟨k % L', Nat.mod_lt k hL'⟩).card)
             else partialWeight A (min k L')) = partialWeight A (min (k + 1) L') := by
          by_cases hkl : k < L'
          · have hmod : k % L' = k := Nat.mod_eq_of_lt hkl
            have hm1 : min k L' = k := by omega
            have hm2 : min (k + 1) L' = k + 1 := by omega
            simp only [hkl, ↓reduceIte, hm1, hm2]
            have hEqA : (⟨k % L', Nat.mod_lt k hL'⟩ : Fin L') = ⟨k, hkl⟩ := Fin.ext hmod
            rw [hEqA, ← partialWeight_succ A hkl]
            exact Nat.min_eq_right ((partialWeight_le_disjWeight A (k + 1)).trans hW)
          · have hm1 : min k L' = L' := by omega
            have hm2 : min (k + 1) L' = L' := by omega
            simp [hkl, hm1, hm2]
        have hstate_step :
            (targetState k hk_le).bind (fun s =>
              Alg.runPassFrom ⟨k / L', hpass_lt⟩ s
                (playerBlock hN (A ⟨k % L', Nat.mod_lt k hL'⟩))) =
            targetState (k + 1) hk := by
          simp only [targetState, hk0, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
          set p := (k - 1) / L'
          set j := (k - 1) % L'
          by_cases hwrap : j + 1 < L'
          · have hdiv : k / L' = p := by
              have hdecomp : k - 1 = L' * p + j := (Nat.div_add_mod (k - 1) L').symm
              have hk_eq : k = (j + 1) + L' * p := by omega
              rw [hk_eq, Nat.add_mul_div_left _ _ hL', Nat.div_eq_of_lt hwrap, zero_add]
            have hmod : k % L' = j + 1 := by
              have hdecomp : k - 1 = L' * p + j := (Nat.div_add_mod (k - 1) L').symm
              have hk_eq : k = (j + 1) + L' * p := by omega
              rw [hk_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hwrap]
            rw [PMF.bind_bind]
            generalize_proofs hp1 hp2 hmod_lt hp4
            have hrun_eq : Alg.runPasses (k / L') hp4 (disjStream hN A) =
                Alg.runPasses p hp1 (disjStream hN A) := by
              congr 1
            rw [hrun_eq]
            congr 1
            funext s
            have hfin_eq : (⟨k / L', hpass_lt⟩ : Fin R) = ⟨p, hp2⟩ := Fin.ext hdiv
            rw [hfin_eq, ← Alg.runPassFrom_append]
            congr 1
            have h1 : (⟨k % L', hmod_lt⟩ : Fin L') = ⟨j + 1, hwrap⟩ := Fin.ext hmod
            rw [h1, ← disjStreamPrefix_succ hN A hwrap, hmod]
          · have hj_eq : j + 1 = L' := by
              have := Nat.mod_lt (k - 1) hL'
              omega
            have hdiv : k / L' = p + 1 := by
              have hdecomp : k - 1 = L' * p + j := (Nat.div_add_mod (k - 1) L').symm
              have hk_eq : k = L' * (p + 1) := by
                rw [Nat.mul_add, mul_one]; omega
              rw [hk_eq, Nat.mul_div_cancel_left _ hL']
            have hmod : k % L' = 0 := by
              have hdecomp : k - 1 = L' * p + j := (Nat.div_add_mod (k - 1) L').symm
              have hk_eq : k = L' * (p + 1) := by
                rw [Nat.mul_add, mul_one]; omega
              rw [hk_eq, Nat.mul_mod_right]
            generalize_proofs hp1 hp2 hmod_lt hp4
            have hpref_full : disjStreamPrefix hN A (j + 1) = disjStream hN A := by
              rw [hj_eq, disjStreamPrefix_full]
            have hpref1 : disjStreamPrefix hN A (k % L' + 1) =
                playerBlock hN (A ⟨k % L', hmod_lt⟩) := by
              have h0 : (⟨k % L', hmod_lt⟩ : Fin L') = ⟨0, hL'⟩ := Fin.ext hmod
              rw [h0, hmod, zero_add, disjStreamPrefix_succ hN A hL', disjStreamPrefix_zero,
                  List.nil_append]
            rw [hpref_full, hpref1]
            have hrun_succ :
                Alg.runPasses (k / L') hp4 (disjStream hN A) =
                  (Alg.runPasses p hp1 (disjStream hN A)).bind
                    (fun s => Alg.runPassFrom ⟨p, hp2⟩ s (disjStream hN A)) := by
              have hstep : ∀ (q : ℕ) (hq : q ≤ R) (hqp : q = p + 1),
                  Alg.runPasses q hq (disjStream hN A) =
                    (Alg.runPasses p hp1 (disjStream hN A)).bind
                      (fun s => Alg.runPassFrom ⟨p, hp2⟩ s (disjStream hN A)) := by
                rintro q hq rfl
                rfl
              exact hstep (k / L') hp4 hdiv
            rw [hrun_succ]
        dsimp only [stepMap]
        simp only [Function.comp_def, hsum_step]
        rw [← PMF.map_bind, hstate_step]
  have hRL_pos : 0 < R * L' := Nat.mul_pos hR hL'
  have hfinal := hInv (R * L') le_rfl hRL_pos
  have hts_final : targetState (R * L') le_rfl = Alg.runPasses R le_rfl (disjStream hN A) := by
    simp only [targetState, hRL_pos.ne', ↓reduceDIte]
    have hdiv : (R * L' - 1) / L' = R - 1 := by
      have hdecomp : R * L' - 1 = (L' - 1) + L' * (R - 1) := by
        have h1 : R = (R - 1) + 1 := (Nat.sub_add_cancel hR).symm
        conv_lhs => rw [h1, Nat.add_mul, one_mul, Nat.mul_comm]
        omega
      rw [hdecomp, Nat.add_mul_div_left _ _ hL', Nat.div_eq_of_lt (Nat.sub_lt hL' Nat.one_pos),
          zero_add]
    have hmod : (R * L' - 1) % L' = L' - 1 := by
      have hdecomp : R * L' - 1 = (L' - 1) + L' * (R - 1) := by
        have h1 : R = (R - 1) + 1 := (Nat.sub_add_cancel hR).symm
        conv_lhs => rw [h1, Nat.add_mul, one_mul, Nat.mul_comm]
        omega
      rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.sub_lt hL' Nat.one_pos)]
    have hpref : disjStreamPrefix hN A ((R * L' - 1) % L' + 1) = disjStream hN A := by
      rw [hmod, Nat.sub_add_cancel hL', disjStreamPrefix_full]
    rw [hpref]
    generalize_proofs hp1 hp2
    have hR_eq : R = (R * L' - 1) / L' + 1 := by omega
    have hstep : ∀ (q : ℕ) (hq : q ≤ R) (hqq : q = (R * L' - 1) / L' + 1),
        (Alg.runPasses ((R * L' - 1) / L') hp1 (disjStream hN A)).bind
          (fun s => Alg.runPassFrom ⟨(R * L' - 1) / L', hp2⟩ s (disjStream hN A)) =
        Alg.runPasses q hq (disjStream hN A) := by
      rintro q hq rfl
      rfl
    exact hstep R le_rfl hR_eq
  have hmin_final : min (R * L') L' = L' := Nat.min_eq_right (Nat.le_mul_of_pos_left L' hR)
  rw [hts_final, hmin_final, partialWeight_full] at hfinal
  unfold BlackboardProtocol.eval MultiPassStreamingAlg.eval
  have hdec_eq : ∀ tr : P.PrefixTranscript (R * L') le_rfl,
      P.decide (fun r => tr r) =
        (Alg.out (extract (R * L') le_rfl hRL_pos tr).1).map
          (fun y => decide (y ≤ (g : ℝ) * ((extract (R * L') le_rfl hRL_pos tr).2 : ℝ) - Δ - 1)) := by
    intro tr
    have hmin_eq : min (R * L' - 1) (L' - 1) = L' - 1 := by
      have : L' ≤ R * L' := Nat.le_mul_of_pos_left L' hR
      omega
    have hcongr : ∀ {f : Fin (R * L') → ℕ} (v : ∀ k, S × Fin (f k))
        {i j : Fin (R * L')} (hij : i = j), (v i).2.1 = (v j).2.1 := by
      intro f v i j hij; subst hij; rfl
    have hW_eq :
        (tr ⟨L' - 1, lt_of_lt_of_le (Nat.sub_lt hL' Nat.one_pos) (Nat.le_mul_of_pos_left L' hR)⟩).2.1 =
          (tr ⟨min (R * L' - 1) (L' - 1), by omega⟩).2.1 :=
      hcongr (f := fun r => if r.1 < L' then T + 1 else 1) tr (Fin.ext hmin_eq.symm)
    change (Alg.out (tr ⟨R * L' - 1, _⟩).1).map
        (fun y => decide (y ≤ (g : ℝ) * ((tr ⟨L' - 1, _⟩).2.1 : ℝ) - Δ - 1)) =
      (Alg.out (tr ⟨R * L' - 1, _⟩).1).map
        (fun y => decide (y ≤ (g : ℝ) * ((tr ⟨min (R * L' - 1) (L' - 1), _⟩).2.1 : ℝ) - Δ - 1))
    rw [hW_eq]
  have hbind_extract :
      (P.runPrefix A (R * L') le_rfl).bind (fun tr => P.decide (fun r => tr r)) =
      ((P.runPrefix A (R * L') le_rfl).map (extract (R * L') le_rfl hRL_pos)).bind
          (fun q => (Alg.out q.1).map (fun y => decide (y ≤ (g : ℝ) * (q.2 : ℝ) - Δ - 1))) := by
    rw [PMF.bind_map]
    congr 1
    funext tr
    exact hdec_eq tr
  change (P.runPrefix A (R * L') le_rfl).bind (fun tr => P.decide (fun r => tr r)) = _
  rw [hbind_extract, hfinal, PMF.bind_map, PMF.map_bind]
  rfl

/-! #### 2.6 Theorem 1: Correctness of `streamToBlackboard` and Multi-Pass Space Lower Bound -/

/-- Helper: for any `p : PMF α` and predicate `P : α → Bool`,
`((p.map P).toMeasure {true}).toReal = (p.toMeasure {x | P x = true}).toReal`. -/
lemma pmf_map_bool_true_toReal {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (p : PMF α) (P : α → Bool) :
    ((p.map P).toMeasure {true}).toReal = (p.toMeasure {x | P x = true}).toReal := by
  rw [pmf_map_toMeasure, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
  rfl

lemma pmf_map_bool_false_toReal {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (p : PMF α) (P : α → Bool) :
    ((p.map P).toMeasure {false}).toReal = (p.toMeasure {x | P x = false}).toReal := by
  rw [pmf_map_toMeasure, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
  rfl

/-- **Steps 2–3 of Theorem 1**: Under the hypotheses of Theorem 1, `streamToBlackboard` solves
`DISJ_{M, L'}` with two-sided error strictly below `1 / 4` (with ZERO repetition amplification!). -/
theorem theorem1_disj_reduction_solves {T N R : ℕ} {S : Type} [Fintype S] [Nonempty S]
    {ε δ β Δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ Real.log (5 / 4))
    (_hδ0 : 0 ≤ δ) (hδ1 : δ ≤ ε / 20)
    (_hβ0 : 0 ≤ β) (hβ1 : β ≤ 0.04)
    (hT : 100 ≤ T) (hN : T ≤ N) (hR : 0 < R)
    (hΔlo : 1 / (2 * ε) ≤ Δ) (hΔhi : Δ ≤ (T : ℝ) / 20)
    (Alg : MultiPassStreamingAlg (Fin N × Bool) S ℝ R)
    (hDP : ProbApproxDP (fun σ : BoundedUserStream (Fin N) Bool T => (Alg.eval σ.1).toMeasure)
      (BoundedUserAdj T) ε δ)
    (hUtil : AdditiveUtilityOnOnePerUser Alg (fun σ => (binarySum σ : ℝ)) T Δ β) :
    let g := thm1_g ε
    let L' := thm1_L' ε Δ
    let M := thm1_M T ε Δ
    have hML' : g * (M + L') ≤ T := (thm1_param_bounds hε0 hε1 hT hΔlo hΔhi).2.2.2.2.2.2.1
    have hGM : g * M ≤ N := (Nat.mul_le_mul_left g (Nat.le_add_right M L')).trans (hML'.trans hN)
    have hL'pos : 0 < L' := by
      have := (thm1_param_bounds hε0 hε1 hT hΔlo hΔhi).2.2.2.1; omega
    (streamToBlackboard (T := T) hGM hL'pos hR Δ Alg).SolvesDISJ (1 / 4) := by
  have hP := thm1_param_bounds hε0 hε1 hT hΔlo hΔhi
  set g := thm1_g ε
  set L' := thm1_L' ε Δ
  set M := thm1_M T ε Δ
  have hg_ge1 : 1 ≤ g := hP.1
  have hg_le : (g : ℝ) ≤ Real.log (5 / 4) / ε := hP.2.1
  have hL'_ge5 : 5 ≤ L' := hP.2.2.2.1
  have hgL'_ge : 2 * Δ + 1 ≤ (g : ℝ) * (L' : ℝ) := hP.2.2.2.2.1
  have hML' : g * (M + L') ≤ T := hP.2.2.2.2.2.2.1
  have hGM : g * M ≤ N := (Nat.mul_le_mul_left g (Nat.le_add_right M L')).trans (hML'.trans hN)
  have hL'pos : 0 < L' := by omega
  constructor
  · -- NO-instance: σ is 1-per-user with true sum g * W, so Pr[Y ≤ gW - Δ - 1] ≤ β ≤ 0.04 < 1/4
    intro A hNO
    have hW_le : disjWeight A ≤ M := disjWeight_le_of_NO hNO
    have hW_le_T : disjWeight A ≤ T := by
      have h1 : disjWeight A ≤ g * disjWeight A := Nat.le_mul_of_pos_left _ (by omega)
      have h2 : g * disjWeight A ≤ g * (M + L') :=
        Nat.mul_le_mul_left g (hW_le.trans (Nat.le_add_right M L'))
      exact h1.trans (h2.trans hML')
    rw [streamToBlackboard_eval_eq hGM hL'pos hR Δ Alg A hW_le_T]
    -- Convert to event on ℝ
    have hmeas :
        (((Alg.eval (disjStream hGM A)).map
            (fun y => decide (y ≤ (g : ℝ) * (disjWeight A : ℝ) - Δ - 1))).toMeasure {true}).toReal =
        ((Alg.eval (disjStream hGM A)).toMeasure
            (Set.Iic ((g : ℝ) * (disjWeight A : ℝ) - Δ - 1))).toReal := by
      rw [PMF.toMeasure_apply _ MeasurableSet.of_discrete,
          PMF.toMeasure_apply _ measurableSet_Iic]
      congr 1
      rw [tsum_eq_single true (by intro b hb; simp [hb])]
      simp only [Set.mem_singleton_iff, Set.indicator_of_mem, PMF.map_apply]
      refine tsum_congr fun y => ?_
      by_cases hy : y ≤ (g : ℝ) * (disjWeight A : ℝ) - Δ - 1
      · simp [hy]
      · simp [hy]
    rw [hmeas]
    have hlen : (disjStream hGM A).length ≤ T := by
      rw [disjStream_length]
      exact (Nat.mul_le_mul_left g (hW_le.trans (Nat.le_add_right M L'))).trans hML'
    have h1pu : OnePerUser (disjStream hGM A) := disjStream_onePerUser_of_NO hGM hNO
    have hsub_ev :
        Set.Iic ((g : ℝ) * (disjWeight A : ℝ) - Δ - 1) ⊆
          {y : ℝ | Δ < |y - (binarySum (disjStream hGM A) : ℝ)|} := by
      intro y hy
      have hΔpos : 0 < Δ := lt_of_lt_of_le (by positivity) hΔlo
      rw [disjStream_binarySum, Nat.cast_mul]
      simp only [Set.mem_Iic, Set.mem_ofPred_eq] at hy ⊢
      rw [abs_of_nonpos (by linarith)]
      linarith
    have hmono :
        ((Alg.eval (disjStream hGM A)).toMeasure
            (Set.Iic ((g : ℝ) * (disjWeight A : ℝ) - Δ - 1))).toReal ≤
        ((Alg.eval (disjStream hGM A)).toMeasure
            {y : ℝ | Δ < |y - (binarySum (disjStream hGM A) : ℝ)|}).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub_ev)
    have hu := hUtil (disjStream hGM A) hlen h1pu
    linarith
  · -- YES-instance: delete the g user copies of uStar, apply 2-sided group privacy!
    intro A hYES
    have hW_le : disjWeight A ≤ M + L' := disjWeight_le_of_YES hYES
    have hW_le_T : disjWeight A ≤ T :=
      (Nat.le_mul_of_pos_left _ (by omega)).trans ((Nat.mul_le_mul_left g hW_le).trans hML')
    rw [streamToBlackboard_eval_eq hGM hL'pos hR Δ Alg A hW_le_T]
    rcases hYES with ⟨uStar, hmem, hdisj⟩
    let σ : BoundedUserStream (Fin N) Bool T :=
      ⟨disjStream hGM A, by rw [disjStream_length]; exact (Nat.mul_le_mul_left g hW_le).trans hML'⟩
    let us := collidingUsers hGM uStar
    let σBase : BoundedUserStream (Fin N) Bool T :=
      ⟨removeUsers us σ.1, (removeUsers_length_le us σ.1).trans σ.2⟩
    have hbase := disjStream_yes_base hGM hmem hdisj
    have hchain_raw : AdjChain (BoundedUserAdj T) us.length σ σBase :=
      adjChain_removeUsers us σ
    have hchain : AdjChain (BoundedUserAdj T) g σBase σ := by
      rw [collidingUsers_length] at hchain_raw
      exact hchain_raw.symm (fun _ _ h => boundedUserAdj_symm h)
    -- Event E = {y : ℝ | y ≤ gW - Δ - 1}
    let E : Set ℝ := Set.Iic ((g : ℝ) * (disjWeight A : ℝ) - Δ - 1)
    have hE_meas : MeasurableSet E := measurableSet_Iic
    -- On σBase (1-per-user), binarySum σBase = gW - gL' ≤ gW - 2Δ - 1, so |y - sum| ≤ Δ ⇒ y ∈ E
    have hE_compl_sub : Eᶜ ⊆ {y : ℝ | Δ < |y - (binarySum σBase.1 : ℝ)|} := by
      intro y hy
      simp only [E, Set.mem_compl_iff, Set.mem_Iic, not_le, Set.mem_ofPred_eq] at hy ⊢
      have hsum_cast : (binarySum σBase.1 : ℝ) + (g : ℝ) * (L' : ℝ) = (g : ℝ) * (disjWeight A : ℝ) := by
        exact_mod_cast hbase.2.2
      have hdiff : Δ < y - (binarySum σBase.1 : ℝ) := by linarith
      exact lt_of_lt_of_le hdiff (le_abs_self _)
    have hbase_util := hUtil σBase.1 σBase.2 hbase.2.1
    have hbase_Ec : ((Alg.eval σBase.1).toMeasure Eᶜ).toReal ≤ β :=
      (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hE_compl_sub)).trans hbase_util
    have hbase_E : 1 - β ≤ ((Alg.eval σBase.1).toMeasure E).toReal := by
      have : IsProbabilityMeasure (Alg.eval σBase.1).toMeasure := inferInstance
      have hprob : ((Alg.eval σBase.1).toMeasure E).toReal +
          ((Alg.eval σBase.1).toMeasure Eᶜ).toReal = 1 := by
        have hunion := measure_add_measure_compl (μ := (Alg.eval σBase.1).toMeasure) hE_meas
        rw [measure_univ] at hunion
        have htr := congrArg ENNReal.toReal hunion
        rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at htr
        exact htr
      linarith
    -- Apply Lemma 1.3 (two-sided group privacy) from σBase to σ along the g-step chain
    have hgrp := two_sided_group_privacy_lower hDP hε0 hchain hE_meas
    -- Bound exp(-gε) ≥ 4/5 and gδ < 0.01125
    have hgε_le : (g : ℝ) * ε ≤ Real.log (5 / 4) := (le_div_iff₀ hε0).mp hg_le
    have hexp_ge : (4 / 5 : ℝ) ≤ Real.exp (-((g : ℝ) * ε)) := by
      calc
        (4 / 5 : ℝ) = Real.exp (-Real.log (5 / 4)) := by
          rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
        _ ≤ Real.exp (-((g : ℝ) * ε)) := Real.exp_le_exp.mpr (by linarith)
    have ⟨_, hln_hi⟩ := log_five_fourths_bounds
    have hgδ_le : (g : ℝ) * δ ≤ 0.01125 := by
      calc
        (g : ℝ) * δ ≤ (g : ℝ) * (ε / 20) := mul_le_mul_of_nonneg_left hδ1 (Nat.cast_nonneg g)
        _ = ((g : ℝ) * ε) / 20 := by ring
        _ ≤ Real.log (5 / 4) / 20 := div_le_div_of_nonneg_right hgε_le (by norm_num)
        _ ≤ 0.225 / 20 := by linarith
        _ = 0.01125 := by norm_num
    have hσ_E_ge : (3 / 4 : ℝ) < ((Alg.eval σ.1).toMeasure E).toReal := by
      have h1 : (4 / 5 : ℝ) * (1 - β) ≤ Real.exp (-((g : ℝ) * ε)) * ((Alg.eval σBase.1).toMeasure E).toReal :=
        mul_le_mul hexp_ge hbase_E (by linarith) (Real.exp_nonneg _)
      linarith
    -- Finally connect `{false}` to `Eᶜ`
    have hfalse_eq :
        (((Alg.eval σ.1).map
            (fun y => decide (y ≤ (g : ℝ) * (disjWeight A : ℝ) - Δ - 1))).toMeasure {false}).toReal =
        ((Alg.eval σ.1).toMeasure Eᶜ).toReal := by
      rw [PMF.toMeasure_apply _ MeasurableSet.of_discrete,
          PMF.toMeasure_apply _ hE_meas.compl]
      congr 1
      rw [tsum_eq_single false (by intro b hb; simp [hb])]
      simp only [Set.mem_singleton_iff, Set.indicator_of_mem, PMF.map_apply]
      refine tsum_congr fun y => ?_
      by_cases hy : y ≤ (g : ℝ) * (disjWeight A : ℝ) - Δ - 1
      · simp [E, hy]
      · have hy_gt : (g : ℝ) * (disjWeight A : ℝ) - Δ - 1 < y := lt_of_not_ge hy
        simp [E, hy, hy_gt]
    change (((Alg.eval σ.1).map _).toMeasure {false}).toReal ≤ 1 / 4
    rw [hfalse_eq]
    have : IsProbabilityMeasure (Alg.eval σ.1).toMeasure := inferInstance
    have hprob : ((Alg.eval σ.1).toMeasure E).toReal +
        ((Alg.eval σ.1).toMeasure Eᶜ).toReal = 1 := by
      have hunion := measure_add_measure_compl (μ := (Alg.eval σ.1).toMeasure) hE_meas
      rw [measure_univ] at hunion
      have htr := congrArg ENNReal.toReal hunion
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at htr
      exact htr
    linarith

/-- **Theorem 1 (Multi-Pass User-Level Streaming DP Lower Bound, `thm:book-multipass`)**:
For any `R`-pass, finite-state randomized streaming algorithm `Alg` over `Fin N × Bool` satisfying
`(ε, δ)`-user-level DP on all streams of length `≤ T` and achieving additive error `≤ Δ` with
probability `≥ 1 - β` on all `1`-per-user streams (with `ε ∈ (0, ln(5/4)]`, `δ ≤ ε/20`,
`β ≤ 0.04`, `T ≥ 100`, `N ≥ T`, `Δ ∈ [1/(2ε), T/20]`), given any Gronemeier–Jayram blackboard
communication lower bound `c₀ M / L'` for `DISJ_{M, L'}` at two-sided error `1/4`, unconditionally:
`R * Alg.spaceBits + ⌈log₂(T + 1)⌉ > (c₀ * ln(5/4) / 36) * (T / (ε * Δ²))`. -/
theorem theorem1_multipass_lower_bound {T N R : ℕ} {S : Type} [Fintype S] [Nonempty S]
    {ε δ β Δ c₀ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ Real.log (5 / 4))
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ ε / 20)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 0.04)
    (hT : 100 ≤ T) (hN : T ≤ N) (hR : 0 < R)
    (hΔlo : 1 / (2 * ε) ≤ Δ) (hΔhi : Δ ≤ (T : ℝ) / 20)
    (hc₀ : 0 < c₀)
    (Alg : MultiPassStreamingAlg (Fin N × Bool) S ℝ R)
    (hDP : ProbApproxDP (fun σ : BoundedUserStream (Fin N) Bool T => (Alg.eval σ.1).toMeasure)
      (BoundedUserAdj T) ε δ)
    (hUtil : AdditiveUtilityOnOnePerUser Alg (fun σ => (binarySum σ : ℝ)) T Δ β)
    (hGJ : ∀ P : BlackboardProtocol (thm1_M T ε Δ) (thm1_L' ε Δ),
      P.SolvesDISJ (1 / 4) →
      c₀ * (thm1_M T ε Δ : ℝ) / (thm1_L' ε Δ : ℝ) ≤ (P.commBits : ℝ)) :
    (c₀ * Real.log (5 / 4) / 36) * ((T : ℝ) / (ε * Δ ^ 2)) <
      (R : ℝ) * (Alg.spaceBits : ℝ) + (Nat.clog 2 (T + 1) : ℝ) := by
  have hP := thm1_param_bounds hε0 hε1 hT hΔlo hΔhi
  set g := thm1_g ε
  set L' := thm1_L' ε Δ
  set M := thm1_M T ε Δ
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hP.1
  have hL'_pos : (0 : ℝ) < (L' : ℝ) := by
    have : 5 ≤ L' := hP.2.2.2.1; positivity
  have hL'_pos_nat : 0 < L' := by have := hP.2.2.2.1; omega
  have hML' : g * (M + L') ≤ T := hP.2.2.2.2.2.2.1
  have hGM : g * M ≤ N := (Nat.mul_le_mul_left g (Nat.le_add_right M L')).trans (hML'.trans hN)
  have hM_gt : (T : ℝ) / (2 * (g : ℝ)) < (M : ℝ) := hP.2.2.2.2.2.2.2.1
  have hgL'sq : (g : ℝ) * (L' : ℝ) ^ 2 < (18 / Real.log (5 / 4)) * ε * Δ ^ 2 :=
    hP.2.2.2.2.2.2.2.2
  have hΔ_pos : 0 < Δ := lt_of_lt_of_le (by positivity) hΔlo
  have hln_pos : 0 < Real.log (5 / 4) := by linarith [log_five_fourths_bounds.1]
  let P := streamToBlackboard (T := T) hGM hL'_pos_nat hR Δ Alg
  have hsolves : P.SolvesDISJ (1 / 4) :=
    theorem1_disj_reduction_solves hε0 hε1 hδ0 hδ1 hβ0 hβ1 hT hN hR hΔlo hΔhi Alg hDP hUtil
  have hcc : c₀ * (M : ℝ) / (L' : ℝ) ≤ (P.commBits : ℝ) := hGJ P hsolves
  have hcomm_nat := streamToBlackboard_commBits (T := T) hGM hL'_pos_nat hR Δ Alg
  have hcomm : (P.commBits : ℝ) ≤ (L' : ℝ) * ((R : ℝ) * (Alg.spaceBits : ℝ) + (Nat.clog 2 (T + 1) : ℝ)) := by
    exact_mod_cast hcomm_nat
  have hchain : c₀ * (M : ℝ) / (L' : ℝ) ≤
      (L' : ℝ) * ((R : ℝ) * (Alg.spaceBits : ℝ) + (Nat.clog 2 (T + 1) : ℝ)) :=
    hcc.trans hcomm
  have hdiv : c₀ * (M : ℝ) / (L' : ℝ) ^ 2 ≤
      (R : ℝ) * (Alg.spaceBits : ℝ) + (Nat.clog 2 (T + 1) : ℝ) := by
    rw [div_le_iff₀ (sq_pos_of_pos hL'_pos)]
    have h1 := (div_le_iff₀ hL'_pos).mp hchain
    nlinarith
  have hstrict :
      (c₀ * Real.log (5 / 4) / 36) * ((T : ℝ) / (ε * Δ ^ 2)) < c₀ * (M : ℝ) / (L' : ℝ) ^ 2 := by
    have h1 : c₀ * ((T : ℝ) / (2 * (g : ℝ))) / (L' : ℝ) ^ 2 < c₀ * (M : ℝ) / (L' : ℝ) ^ 2 := by
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hM_gt hc₀) (sq_pos_of_pos hL'_pos)
    have h2 : c₀ * ((T : ℝ) / (2 * (g : ℝ))) / (L' : ℝ) ^ 2 =
        c₀ * (T : ℝ) / (2 * ((g : ℝ) * (L' : ℝ) ^ 2)) := by
      field_simp [hg_pos.ne', hL'_pos.ne']
    have h3 : c₀ * (T : ℝ) / (2 * ((18 / Real.log (5 / 4)) * ε * Δ ^ 2)) <
        c₀ * (T : ℝ) / (2 * ((g : ℝ) * (L' : ℝ) ^ 2)) := by
      have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
      exact div_lt_div_of_pos_left (by positivity) (by positivity)
        (mul_lt_mul_of_pos_left hgL'sq (by norm_num))
    have h4 : c₀ * (T : ℝ) / (2 * ((18 / Real.log (5 / 4)) * ε * Δ ^ 2)) =
        (c₀ * Real.log (5 / 4) / 36) * ((T : ℝ) / (ε * Δ ^ 2)) := by
      field_simp [hln_pos.ne', hε0.ne', hΔ_pos.ne']
      ring
    linarith
  exact hstrict.trans_le hdiv

/-! #### 2.7 Appendix A (Task 2): Binary Median Rank-Margin Reduction Inequalities -/

/-- Exact rank-margin separation for Binary Median (Appendix A, Theorem A.1 Task 2):
with `k₁ = ⌊2 Δ⌋₊ + 1` dummy ones and `n₀ = g * W` dummy zeros:
* on `σ_NO` (`gW + k₁` ones, `gW` zeros), every valid `Δ`-rank-error median MUST output `true` (`1`);
* on `σ_base` (`gW - gL' + k₁` ones, `gW` zeros, with `gL' ≥ 4Δ + 2`), every valid `Δ`-rank-error
  median MUST output `false` (`0`). -/
theorem binaryMedian_rank_margins {U : Type*} {σNO σBase : UserStream U Bool}
    {g W L' k₁ : ℕ} {Δ : ℝ}
    (hk₁ : 2 * Δ < (k₁ : ℝ)) (hk₁_le : (k₁ : ℝ) ≤ 2 * Δ + 1)
    (hgL' : 4 * Δ + 2 ≤ (g : ℝ) * (L' : ℝ))
    (hNO_zeros : σNO.countP (fun p => !p.2) = g * W)
    (hNO_len : σNO.length = 2 * (g * W) + k₁)
    (hBase_zeros : σBase.countP (fun p => !p.2) = g * W)
    (hBase_len : σBase.length + g * L' = 2 * (g * W) + k₁) :
    (∀ y : Bool, ValidBinaryMedian σNO Δ y → y = true) ∧
    (∀ y : Bool, ValidBinaryMedian σBase Δ y → y = false) := by
  constructor
  · intro y hy
    cases y
    · exfalso
      simp only [ValidBinaryMedian, hNO_zeros, hNO_len] at hy
      push_cast at hy
      linarith
    · rfl
  · intro y hy
    cases y
    · rfl
    · exfalso
      simp only [ValidBinaryMedian, hBase_zeros] at hy
      have hlen_real : (σBase.length : ℝ) + (g : ℝ) * (L' : ℝ) =
          2 * ((g : ℝ) * (W : ℝ)) + (k₁ : ℝ) := by
        exact_mod_cast hBase_len
      push_cast at hy
      linarith

end Theorem1MultiPass

/-! ### Section 3: Theorem 2 — One-Pass Pure `(ε, 0)`-DP Bucket-Capping & Binary Median -/

section Theorem2BucketCapping

/-- Single-step 1-pass state update of the Bucket-Capping algorithm: on `(u, true)`, increment
bucket `h u` up to cap `C`; on `(u, false)`, leave all counters unchanged. -/
def bucketUpdate {N B C : ℕ} (h : Fin N → Fin B) (st : Fin B → Fin (C + 1))
    (rec : Fin N × Bool) : Fin B → Fin (C + 1) :=
  if rec.2 then
    Function.update st (h rec.1)
      ⟨min C ((st (h rec.1)).1 + 1), Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩
  else
    st

/-- Execute the 1-pass Bucket-Capping counter array over a user-level stream `σ`. -/
def bucketRun {N B C : ℕ} (h : Fin N → Fin B) (σ : UserStream (Fin N) Bool) :
    Fin B → Fin (C + 1) :=
  σ.foldl (bucketUpdate h) (fun _ => ⟨0, Nat.zero_lt_succ C⟩)

lemma bucketRun_from_eq {N B C : ℕ} (h : Fin N → Fin B) (σ : UserStream (Fin N) Bool)
    (st₀ : Fin B → Fin (C + 1)) (b : Fin B) :
    (σ.foldl (bucketUpdate h) st₀ b).1 =
      min C ((st₀ b).1 + σ.countP (fun p => p.2 && decide (h p.1 = b))) := by
  induction σ generalizing st₀ with
  | nil =>
    simp only [List.foldl_nil, List.countP_nil, add_zero]
    exact (Nat.min_eq_right (Nat.le_of_lt_succ (st₀ b).2)).symm
  | cons rec rest ih =>
    rw [List.foldl_cons, ih, List.countP_cons]
    by_cases hrec : rec.2 = true
    · by_cases hb : h rec.1 = b
      · simp only [bucketUpdate, hrec, ↓reduceIte, hb, Function.update_self, Bool.true_and,
          decide_true]
        omega
      · simp [bucketUpdate, hrec, Function.update_of_ne (Ne.symm hb), hb]
    · have hrecf : rec.2 = false := Bool.eq_false_iff.mpr hrec
      simp [bucketUpdate, hrecf]

/-- Exact characterization of the 1-pass capped bucket counters: bucket `b` holds
`min C (count of 1-records hashing to b)`. -/
theorem bucketRun_eq_capped_count {N B C : ℕ} (h : Fin N → Fin B) (σ : UserStream (Fin N) Bool)
    (b : Fin B) :
    (bucketRun (C := C) h σ b).1 = min C (σ.countP (fun p => p.2 && decide (h p.1 = b))) := by
  simpa [bucketRun] using bucketRun_from_eq h σ (fun _ => ⟨0, Nat.zero_lt_succ C⟩) b

/-- Total capped bucket sum `∑_{b ∈ Fin B} c_b`. -/
def bucketSum {N B C : ℕ} (h : Fin N → Fin B) (σ : UserStream (Fin N) Bool) : ℕ :=
  ∑ b : Fin B, (bucketRun (C := C) h σ b).1

/-- Exact state-space bit bound for Bucket-Capping: storing `B` counters in `{0, ..., C}` uses
at most `B * ⌈log₂(C + 1)⌉` bits. -/
theorem bucketCapping_state_space_bits (B C : ℕ) :
    Nat.clog 2 (Fintype.card (Fin B → Fin (C + 1))) ≤ B * Nat.clog 2 (C + 1) := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  refine (Nat.clog_le_iff_le_pow (by norm_num)).mpr ?_
  rw [pow_mul']
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by norm_num) (C + 1)) B

/-- Deleting a single user `u*` does not change any bucket `b ≠ h u*`. -/
lemma bucketRun_removeUser_ne {N B C : ℕ} (h : Fin N → Fin B) (σ : UserStream (Fin N) Bool)
    (uStar : Fin N) {b : Fin B} (hb : b ≠ h uStar) :
    (bucketRun (C := C) h (removeUser uStar σ) b).1 = (bucketRun (C := C) h σ b).1 := by
  rw [bucketRun_eq_capped_count, bucketRun_eq_capped_count]
  congr 1
  unfold removeUser
  induction σ with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.filter_cons, List.countP_cons]
    by_cases hpu : p.1 = uStar
    · subst hpu
      have hne : h p.1 ≠ b := Ne.symm hb
      have hdec : decide (p.1 ≠ p.1) = false := by simp
      rw [hdec]
      simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false hne, Bool.and_false, add_zero]
      exact ih
    · have hdec : decide (p.1 ≠ uStar) = true := by simp [hpu]
      rw [hdec]
      simp only [↓reduceIte, List.countP_cons]
      rw [ih]

/-- **Core Privacy Sensitivity Lemma for Bucket-Capping**: for EVERY fixed hash `h : Fin N → Fin B`
and EVERY user-level adjacent pair `σ ~_U σ'` (on ALL streams, even non-`1`-per-user!), the total
capped sum has worst-case sensitivity at most `C`. -/
theorem bucketSum_user_sensitivity {N B C : ℕ} (h : Fin N → Fin B)
    {σ σ' : UserStream (Fin N) Bool} (hadj : UserAddRemoveAdj σ σ') :
    |(bucketSum (C := C) h σ : ℤ) - (bucketSum (C := C) h σ' : ℤ)| ≤ (C : ℤ) := by
  have hremove : ∀ (u : Fin N) (τ : UserStream (Fin N) Bool),
      |(bucketSum (C := C) h τ : ℤ) - (bucketSum (C := C) h (removeUser u τ) : ℤ)| ≤ (C : ℤ) := by
    intro u τ
    unfold bucketSum
    push_cast
    rw [← Finset.sum_sub_distrib]
    have hsingle :
        ∑ b : Fin B,
            (((bucketRun (C := C) h τ b).1 : ℤ) -
              ((bucketRun (C := C) h (removeUser u τ) b).1 : ℤ)) =
          ((bucketRun (C := C) h τ (h u)).1 : ℤ) -
            ((bucketRun (C := C) h (removeUser u τ) (h u)).1 : ℤ) := by
      refine Finset.sum_eq_single (h u) ?_ ?_
      · intro b _ hb
        rw [bucketRun_removeUser_ne h τ u hb, sub_self]
      · intro hmem; exact absurd (Finset.mem_univ (h u)) hmem
    rw [hsingle]
    have h1 : (bucketRun (C := C) h τ (h u)).1 ≤ C :=
      Nat.le_of_lt_succ (bucketRun (C := C) h τ (h u)).2
    have h2 : (bucketRun (C := C) h (removeUser u τ) (h u)).1 ≤ C :=
      Nat.le_of_lt_succ (bucketRun (C := C) h (removeUser u τ) (h u)).2
    rw [abs_le]; constructor <;> omega
  rcases hadj with rfl | ⟨u, rfl⟩ | ⟨u, rfl⟩
  · simp
  · exact hremove u σ
  · rw [abs_sub_comm]
    exact hremove u σ'

/-- Partition identity: summing per-bucket `1`-counts over all buckets recovers `binarySum`. -/
lemma sum_bucket_countP_eq_binarySum {N B : ℕ} (h : Fin N → Fin B) (σ : UserStream (Fin N) Bool) :
    ∑ b : Fin B, σ.countP (fun p => p.2 && decide (h p.1 = b)) = binarySum σ := by
  unfold binarySum
  induction σ with
  | nil => simp
  | cons p rest ih =>
    simp only [List.countP_cons, Finset.sum_add_distrib, ih]
    congr 1
    cases hp : p.2
    · simp
    · simp only [Bool.true_and, decide_eq_true_eq, ↓reduceIte]
      rw [Finset.sum_eq_single (h p.1)]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Zero-overflow exactness: whenever no bucket overflows (`count_b ≤ C` for all `b`),
`bucketSum h σ` equals the exact `binarySum σ` with ZERO bias! -/
theorem bucketSum_eq_binarySum_of_no_overflow {N B C : ℕ} (h : Fin N → Fin B)
    (σ : UserStream (Fin N) Bool)
    (hno : ∀ b : Fin B, σ.countP (fun p => p.2 && decide (h p.1 = b)) ≤ C) :
    bucketSum (C := C) h σ = binarySum σ := by
  unfold bucketSum
  have hterm : ∀ b : Fin B,
      (bucketRun (C := C) h σ b).1 = σ.countP (fun p => p.2 && decide (h p.1 = b)) := fun b => by
    rw [bucketRun_eq_capped_count, Nat.min_eq_right (hno b)]
  simp_rw [hterm]
  exact sum_bucket_countP_eq_binarySum h σ

/-- Helper: mixing a family of `ε`-PureDP discrete `PMF` mechanisms over an input-independent seed
distribution `seedPMF` preserves exact `ε`-PureDP. -/
theorem pureDP_pmf_mixture {α β Seed : Type*} [MeasurableSpace β] [DiscreteMeasurableSpace β]
    {Adj : α → α → Prop} {ε : ℝ}
    (seedPMF : PMF Seed) (M : Seed → α → PMF β)
    (hM : ∀ s, PureDP (fun x => (M s x).toMeasure) Adj ε) :
    PureDP (fun x => (seedPMF.bind (fun s => M s x)).toMeasure) Adj ε := by
  rw [pureDP_pmf_iff]
  intro x y hxy b
  rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun s => ?_
  have hs := (pureDP_pmf_iff.mp (hM s)) x y hxy b
  calc
    seedPMF s * M s x b
      ≤ seedPMF s * (ENNReal.ofReal (Real.exp ε) * M s y b) := by gcongr
    _ = ENNReal.ofReal (Real.exp ε) * (seedPMF s * M s y b) := by ring

/-- **Explicit 1-Pass Pure `(ε, 0)`-DP Bucket-Capping Mechanism** (Theorem 2, discrete Laplace
variant): sample hash `h ~ hashDist`, maintain the 1-pass capped array `Fin B → Fin (C + 1)`,
and output `∑_b c_b + Z` with `Z ~ discLapPMF (ε / C)`. -/
noncomputable def bucketCappingMech {N B : ℕ} (hashDist : PMF (Fin N → Fin B))
    (C : ℕ) (hC : 0 < C) (ε : ℝ) (hε : 0 < ε) (σ : UserStream (Fin N) Bool) : PMF ℤ :=
  hashDist.bind fun h => discLapMech (fun τ => (bucketSum (C := C) h τ : ℤ)) C hC ε hε σ

/-- **Theorem 2 (Privacy)**: `bucketCappingMech` satisfies exact pure `(ε, 0)`-user-level DP
(`ProbPureDP`) on ALL user-level streams (for ANY hash distribution `hashDist`). -/
theorem bucketCappingMech_probPureDP {N B : ℕ} (hashDist : PMF (Fin N → Fin B))
    (C : ℕ) (hC : 0 < C) (ε : ℝ) (hε : 0 < ε) :
    ProbPureDP (fun σ => (bucketCappingMech hashDist C hC ε hε σ).toMeasure)
      UserAddRemoveAdj ε := by
  refine ⟨fun _ => inferInstance, hε.le, ?_⟩
  refine pureDP_pmf_mixture hashDist
    (fun h σ => discLapMech (fun τ => (bucketSum (C := C) h τ : ℤ)) C hC ε hε σ) ?_
  intro h
  exact discLapMech_pureDP hC hε (fun _ _ hadj => bucketSum_user_sensitivity h hadj)

/-- **Theorem 2 (Conditional Noise Tail Bound on No-Overflow Event)**: for any fixed hash `h` with
no bucket overflow on `σ`, the discrete Laplace error exceeds `t : ℕ` with probability at most
`exp(-ε * t / C)`. -/
theorem bucketCappingMech_fixedHash_tail {N B : ℕ} (h : Fin N → Fin B)
    (C : ℕ) (hC : 0 < C) (ε : ℝ) (hε : 0 < ε) (σ : UserStream (Fin N) Bool)
    (hno : ∀ b : Fin B, σ.countP (fun p => p.2 && decide (h p.1 = b)) ≤ C) (t : ℕ) :
    (discLapMech (fun τ => (bucketSum (C := C) h τ : ℤ)) C hC ε hε σ).toMeasure
      {y : ℤ | (t : ℤ) < |y - (binarySum σ : ℤ)|} ≤
      ENNReal.ofReal (Real.exp (-(ε / (C : ℝ)) * (t : ℝ))) := by
  have hsum : bucketSum (C := C) h σ = binarySum σ :=
    bucketSum_eq_binarySum_of_no_overflow h σ hno
  unfold discLapMech
  dsimp only
  rw [hsum, pmf_map_toMeasure, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
  have hpre :
      ((fun z : ℤ => (binarySum σ : ℤ) + z) ⁻¹' {y : ℤ | (t : ℤ) < |y - (binarySum σ : ℤ)|}) =
        {z : ℤ | (t : ℤ) < |z|} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, add_sub_cancel_left]
  rw [hpre]
  exact discLapPMF_tail_le (div_pos hε (Nat.cast_pos.mpr hC)) t

/-- **Proposition B.1(2): Two-Array Binary Median Pure-DP Mechanism**: run two independent
`(ε/2, 0)`-DP Bucket-Capping instances in parallel (one on negated bits estimating `n₀`, one on
original bits estimating `n₁`), and output `false` (`0`) iff `n̂₀ ≥ n̂₁`. -/
noncomputable def twoArrayMedianMech {N B : ℕ} (hashDist : PMF (Fin N → Fin B))
    (C : ℕ) (hC : 0 < C) (ε : ℝ) (hε : 0 < ε) (σ : UserStream (Fin N) Bool) : PMF Bool :=
  let M₀ := bucketCappingMech hashDist C hC (ε / 2) (half_pos hε) (σ.map fun p => (p.1, !p.2))
  let M₁ := bucketCappingMech hashDist C hC (ε / 2) (half_pos hε) σ
  (M₀.bind fun n₀ => M₁.map fun n₁ => (n₀, n₁)).map fun q => decide (q.1 < q.2)

/-- User-level adjacency is preserved under negating record payloads `(u, x) ↦ (u, !x)`. -/
lemma userAddRemoveAdj_map_not {N : ℕ} {σ σ' : UserStream (Fin N) Bool}
    (h : UserAddRemoveAdj σ σ') :
    UserAddRemoveAdj (σ.map fun p => (p.1, !p.2)) (σ'.map fun p => (p.1, !p.2)) := by
  have hrem : ∀ (u : Fin N) (τ : UserStream (Fin N) Bool),
      (removeUser u τ).map (fun p => (p.1, !p.2)) = removeUser u (τ.map fun p => (p.1, !p.2)) := by
    intro u τ
    unfold removeUser
    rw [List.filter_map]
    rfl
  rcases h with rfl | ⟨u, rfl⟩ | ⟨u, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨u, hrem u σ⟩)
  · exact Or.inr (Or.inr ⟨u, hrem u σ'⟩)

/-- **Proposition B.1(2) (Privacy)**: `twoArrayMedianMech` satisfies exact pure `(ε, 0)`-user-level
DP on ALL streams (including streams where a single user emits both `0`s and `1`s). -/
theorem twoArrayMedianMech_probPureDP {N B : ℕ} (hashDist : PMF (Fin N → Fin B))
    (C : ℕ) (hC : 0 < C) (ε : ℝ) (hε : 0 < ε) :
    ProbPureDP (fun σ => (twoArrayMedianMech hashDist C hC ε hε σ).toMeasure)
      UserAddRemoveAdj ε := by
  refine ⟨fun _ => inferInstance, hε.le, ?_⟩
  let P₀ : UserStream (Fin N) Bool → PMF ℤ :=
    fun σ => bucketCappingMech hashDist C hC (ε / 2) (half_pos hε) (σ.map fun p => (p.1, !p.2))
  let P₁ : UserStream (Fin N) Bool → PMF ℤ :=
    fun σ => bucketCappingMech hashDist C hC (ε / 2) (half_pos hε) σ
  have hP₀ : PureDP (fun σ => (P₀ σ).toMeasure) UserAddRemoveAdj (ε / 2) := by
    intro σ σ' hadj E hE
    exact (bucketCappingMech_probPureDP hashDist C hC (ε / 2) (half_pos hε)).2.2
      _ _ (userAddRemoveAdj_map_not hadj) E hE
  have hP₁ : PureDP (fun σ => (P₁ σ).toMeasure) UserAddRemoveAdj (ε / 2) :=
    (bucketCappingMech_probPureDP hashDist C hC (ε / 2) (half_pos hε)).2.2
  have hjoint :
      PureDP (fun σ => ((P₀ σ).bind fun n₀ => (P₁ σ).map fun n₁ => (n₀, n₁)).toMeasure)
        UserAddRemoveAdj (ε / 2 + ε / 2) := by
    have hprod := PureDP.prod_comp hP₀ hP₁
    have hEq : ∀ σ, ((P₀ σ).bind fun n₀ => (P₁ σ).map fun n₁ => (n₀, n₁)).toMeasure =
        (P₀ σ).toMeasure.prod (P₁ σ).toMeasure := by
      intro σ
      ext E hE
      rw [Measure.prod_apply hE, PMF.toMeasure_apply _ hE, lintegral_pmf_toMeasure]
      have hbind :
          ∑' q : ℤ × ℤ, E.indicator (⇑((P₀ σ).bind fun n₀ => (P₁ σ).map fun n₁ => (n₀, n₁))) q =
          ∑' n₀ : ℤ, ∑' n₁ : ℤ, E.indicator (fun q => P₀ σ q.1 * P₁ σ q.2) (n₀, n₁) := by
        rw [tsum_prod']
        refine tsum_congr fun n₀ => tsum_congr fun n₁ => ?_
        by_cases hmem : (n₀, n₁) ∈ E
        · simp only [Set.indicator_of_mem hmem, PMF.bind_apply, PMF.map_apply]
          rw [tsum_eq_single n₀]
          · rw [tsum_eq_single n₁]
            · simp
            · intro b hb; simp [hb.symm]
          · intro a ha
            rw [tsum_eq_zero_iff.mpr (fun b => by
              have hne : (n₀, n₁) ≠ (a, b) := fun h => ha (Prod.mk.inj h).1.symm
              simp [hne]), mul_zero]
        · simp [Set.indicator_of_notMem hmem]
      rw [hbind]
      refine tsum_congr fun n₀ => ?_
      rw [PMF.toMeasure_apply _ (measurable_prodMk_left hE), mul_comm, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun n₁ => ?_
      by_cases hmem : (n₀, n₁) ∈ E
      · rw [Set.indicator_of_mem hmem,
            Set.indicator_of_mem (show n₁ ∈ Prod.mk n₀ ⁻¹' E from hmem)]
      · rw [Set.indicator_of_notMem hmem,
            Set.indicator_of_notMem (show n₁ ∉ Prod.mk n₀ ⁻¹' E from hmem), mul_zero]
    simpa only [hEq] using hprod
  have hpost :
      PureDP (fun σ => (((P₀ σ).bind fun n₀ => (P₁ σ).map fun n₁ => (n₀, n₁)).map
        fun q => decide (q.1 < q.2)).toMeasure) UserAddRemoveAdj (ε / 2 + ε / 2) := by
    intro σ σ' hadj E hE
    dsimp only
    rw [pmf_map_toMeasure_general _ Measurable.of_discrete,
        pmf_map_toMeasure_general _ Measurable.of_discrete]
    exact hjoint.postprocess_map Measurable.of_discrete σ σ' hadj E hE
  simpa only [twoArrayMedianMech, add_halves] using hpost

/-- **Proposition B.1(2) (Utility)**: whenever `|n̂₀ - n₀| ≤ Δ` and `|n̂₁ - n₁| ≤ Δ`,
outputting `false` (`0`) iff `n̂₀ ≥ n̂₁` achieves additive rank error at most `Δ`. -/
theorem twoArrayMedian_rank_error {N : ℕ} (σ : UserStream (Fin N) Bool)
    {nHat₀ nHat₁ : ℤ} {Δ : ℝ}
    (h₀ : |(nHat₀ : ℝ) - (σ.countP (fun p => !p.2) : ℝ)| ≤ Δ)
    (h₁ : |(nHat₁ : ℝ) - (binarySum σ : ℝ)| ≤ Δ) :
    ValidBinaryMedian σ Δ (decide (nHat₀ < nHat₁)) := by
  have hpart : σ.countP (fun p => !p.2) + binarySum σ = σ.length := by
    clear h₀ h₁
    unfold binarySum
    induction σ with
    | nil => rfl
    | cons p rest ih =>
      simp only [List.countP_cons, List.length_cons]
      cases hp : p.2
      · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, add_zero]
        omega
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, add_zero]
        omega
  have hpartR : (σ.countP (fun p => !p.2) : ℝ) + (binarySum σ : ℝ) = (σ.length : ℝ) := by
    exact_mod_cast hpart
  have h0_lo := (abs_le.mp h₀).1
  have h0_hi := (abs_le.mp h₀).2
  have h1_lo := (abs_le.mp h₁).1
  have h1_hi := (abs_le.mp h₁).2
  by_cases hlt : nHat₀ < nHat₁
  · simp only [hlt, decide_true, ValidBinaryMedian]
    have hltR : (nHat₀ : ℝ) < (nHat₁ : ℝ) := by exact_mod_cast hlt
    linarith
  · simp only [hlt, decide_false, ValidBinaryMedian]
    have hgeR : (nHat₁ : ℝ) ≤ (nHat₀ : ℝ) := by exact_mod_cast (not_lt.mp hlt)
    linarith

/-! #### 3.1 Finite-Field Polynomial `k`-Wise Uniform Hash Family over `GF(2^r)` -/

/-- The finite field `GF(2^r)` used for succinct `k`-wise and `2`-wise uniform hashing. -/
abbrev GF2 (r : ℕ) := GaloisField 2 r

/-- `Fintype` instance on `GF2 r` via `GaloisField`'s finiteness. -/
noncomputable instance instFintypeGF2 (r : ℕ) : Fintype (GF2 r) :=
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  Fintype.ofFinite (GaloisField 2 r)

/-- Exact cardinality `|GF(2^r)| = 2^r` for every `r ≥ 1`. -/
lemma gf2_card {r : ℕ} (hr : 1 ≤ r) : Fintype.card (GF2 r) = 2 ^ r := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card 2 r (by omega)

/-- Evaluate a degree-`< k` polynomial with coefficients `a : Fin k → GF2 r` at `x : GF2 r`. -/
noncomputable def polyEval {r k : ℕ} (a : Fin k → GF2 r) (x : GF2 r) : GF2 r :=
  ∑ j : Fin k, a j * x ^ j.1

lemma polyEval_add {r k : ℕ} (a b : Fin k → GF2 r) (x : GF2 r) :
    polyEval (a + b) x = polyEval a x + polyEval b x := by
  unfold polyEval
  simp [add_mul, Finset.sum_add_distrib]

/-- Lagrange interpolation surjectivity: for any `m ≤ k` distinct nodes in `GF(2^r)` and any
target vector `y : Fin m → GF(2^r)`, there exists a degree-`< k` polynomial matching `y`. -/
lemma polyEval_surjective {r k m : ℕ} (hm : m ≤ k) {xs : Fin m → GF2 r}
    (hinj : Function.Injective xs) (y : Fin m → GF2 r) :
    ∃ a : Fin k → GF2 r, ∀ i : Fin m, polyEval a (xs i) = y i := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_cases hm0 : m = 0
  · subst hm0
    exact ⟨0, fun i => Fin.elim0 i⟩
  · let P : Polynomial (GF2 r) := Lagrange.interpolate Finset.univ xs y
    have hdeg : P.natDegree < k := by
      have hlt : P.degree < (Finset.univ : Finset (Fin m)).card :=
        Lagrange.degree_interpolate_lt y (fun i _ j _ h => hinj h)
      simp only [Finset.card_univ, Fintype.card_fin] at hlt
      by_cases hP0 : P = 0
      · rw [hP0, Polynomial.natDegree_zero]; omega
      · rw [Polynomial.degree_eq_natDegree hP0] at hlt
        exact lt_of_lt_of_le (WithBot.coe_lt_coe.mp hlt) hm
    refine ⟨fun j => P.coeff j.1, fun i => ?_⟩
    have heval : polyEval (fun j : Fin k => P.coeff j.1) (xs i) = P.eval (xs i) := by
      unfold polyEval
      rw [Polynomial.eval_eq_sum_range' (n := k) hdeg]
      exact Fin.sum_univ_eq_sum_range (fun j => P.coeff j * xs i ^ j) k
    rw [heval]
    exact Lagrange.eval_interpolate_at_node y (fun a _ b _ h => hinj h) (Finset.mem_univ i)

/-- Every `m`-tuple fiber (`m ≤ k`) of polynomial evaluation over `GF(2^r)` has the exact uniform
size `|Seed| / (2^r)^m`. -/
lemma card_filter_polyEval_eq {r k m : ℕ} (hr : 1 ≤ r) (hm : m ≤ k) {xs : Fin m → GF2 r}
    (hinj : Function.Injective xs) (y : Fin m → GF2 r)
    [DecidableEq (GF2 r)] :
    (Finset.univ.filter (fun a : Fin k → GF2 r => ∀ i : Fin m, polyEval a (xs i) = y i)).card *
      (2 ^ r) ^ m = Fintype.card (Fin k → GF2 r) := by
  have hfib : ∀ y₁ y₂ : Fin m → GF2 r,
      (Finset.univ.filter (fun a : Fin k → GF2 r => ∀ i : Fin m, polyEval a (xs i) = y₁ i)).card =
      (Finset.univ.filter (fun a : Fin k → GF2 r => ∀ i : Fin m, polyEval a (xs i) = y₂ i)).card := by
    intro y₁ y₂
    obtain ⟨a₀, ha₀⟩ := polyEval_surjective hm hinj (y₂ - y₁)
    refine Finset.card_bij (fun a _ => a + a₀) ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      intro i
      rw [polyEval_add, ha i, ha₀ i]
      simp
    · intro a₁ _ a₂ _ h
      exact add_right_cancel h
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      refine ⟨b - a₀, ?_, sub_add_cancel b a₀⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro i
      have h1 := polyEval_add (b - a₀) a₀ (xs i)
      rw [sub_add_cancel, hb i, ha₀ i] at h1
      have h2 : polyEval (b - a₀) (xs i) + (y₂ i - y₁ i) = y₂ i := h1.symm
      exact (eq_sub_of_add_eq h2).trans (by ring)
  have hsum : ∑ w : Fin m → GF2 r,
      (Finset.univ.filter (fun a : Fin k → GF2 r => ∀ i : Fin m, polyEval a (xs i) = w i)).card =
      Fintype.card (Fin k → GF2 r) := by
    rw [← Finset.card_biUnion]
    · have huniv : Finset.univ.biUnion (fun w : Fin m → GF2 r =>
          Finset.univ.filter (fun a : Fin k → GF2 r => ∀ i : Fin m, polyEval a (xs i) = w i)) =
          Finset.univ := by
        ext a
        simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
        exact ⟨fun i => polyEval a (xs i), fun _ => rfl⟩
      rw [huniv, Finset.card_univ]
    · intro w₁ _ w₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha1 ha2
      apply hne
      funext i
      rw [← ha1 i, ha2 i]
  have hconst : ∑ w : Fin m → GF2 r,
      (Finset.univ.filter (fun a : Fin k → GF2 r => ∀ i : Fin m, polyEval a (xs i) = w i)).card =
      Fintype.card (Fin m → GF2 r) *
        (Finset.univ.filter (fun a : Fin k → GF2 r => ∀ i : Fin m, polyEval a (xs i) = y i)).card := by
    calc
      ∑ w : Fin m → GF2 r,
          (Finset.univ.filter (fun a : Fin k → GF2 r => ∀ i : Fin m, polyEval a (xs i) = w i)).card
        = ∑ _w : Fin m → GF2 r,
            (Finset.univ.filter (fun a : Fin k → GF2 r => ∀ i : Fin m, polyEval a (xs i) = y i)).card :=
          Finset.sum_congr rfl fun w _ => hfib w y
      _ = Fintype.card (Fin m → GF2 r) * _ := by simp [Finset.sum_const]
  rw [hconst, Fintype.card_fun, Fintype.card_fin, gf2_card hr, mul_comm] at hsum
  exact hsum

/-- Canonical injection `Fin N ↪ GF(2^r)` whenever `N ≤ 2^r`. -/
noncomputable def gf2Embed {N r : ℕ} (hr : 1 ≤ r) (hN : N ≤ 2 ^ r) (u : Fin N) : GF2 r :=
  (Fintype.equivFinOfCardEq (gf2_card hr)).symm ⟨u.1, lt_of_lt_of_le u.2 hN⟩

/-- Uniform `PMF` over any nonempty `Fintype`. -/
noncomputable def uniformFintypePMF (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  ⟨fun _ => (Fintype.card α : ℝ≥0∞)⁻¹, by
    have hsum : ∑ _a : α, (Fintype.card α : ℝ≥0∞)⁻¹ = 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _)
    simpa only [hsum] using hasSum_fintype (fun _ : α => (Fintype.card α : ℝ≥0∞)⁻¹)⟩

@[simp]
lemma uniformFintypePMF_apply (α : Type*) [Fintype α] [Nonempty α] (a : α) :
    uniformFintypePMF α a = (Fintype.card α : ℝ≥0∞)⁻¹ := rfl

lemma gf2Embed_injective {N r : ℕ} (hr : 1 ≤ r) (hN : N ≤ 2 ^ r) :
    Function.Injective (gf2Embed hr hN) := by
  intro u v h
  have h1 : (⟨u.1, lt_of_lt_of_le u.2 hN⟩ : Fin (2 ^ r)) = ⟨v.1, lt_of_lt_of_le v.2 hN⟩ :=
    (Fintype.equivFinOfCardEq (gf2_card hr)).symm.injective h
  exact Fin.ext (show u.1 = v.1 from congrArg (Fin.val (n := 2 ^ r)) h1)

/-- Uniform projection `GF(2^r) → Fin B` (taking remainder modulo `B`) whenever `1 ≤ B` and
`B ∣ 2^r`. -/
noncomputable def gf2Proj {r B : ℕ} (hr : 1 ≤ r) (hB : 1 ≤ B) (x : GF2 r) : Fin B :=
  ⟨(Fintype.equivFinOfCardEq (gf2_card hr) x).1 % B, Nat.mod_lt _ (by omega)⟩

lemma card_filter_gf2Proj_eq {r B : ℕ} (hr : 1 ≤ r) (hB : 1 ≤ B) (hdvd : B ∣ 2 ^ r) (b : Fin B) :
    (Finset.univ.filter (fun x : GF2 r => gf2Proj hr hB x = b)).card = 2 ^ r / B := by
  set e := Fintype.equivFinOfCardEq (gf2_card hr)
  set q := 2 ^ r / B
  have hBq : B * q = 2 ^ r := Nat.mul_div_cancel' hdvd
  have hcard : (Finset.univ.filter (fun x : GF2 r => gf2Proj hr hB x = b)).card =
      (Finset.univ : Finset (Fin q)).card := by
    refine Finset.card_bij (fun x _ => ⟨(e x).1 / B, ?_⟩) ?_ ?_ ?_
    · have hxlt : (e x).1 < q * B := by rw [mul_comm, hBq]; exact (e x).2
      exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    · intro _ _; exact Finset.mem_univ _
    · intro x₁ hx₁ x₂ hx₂ heq
      have hx1' : gf2Proj hr hB x₁ = b := (Finset.mem_filter.mp hx₁).2
      have hx2' : gf2Proj hr hB x₂ = b := (Finset.mem_filter.mp hx₂).2
      have hdiv : (e x₁).1 / B = (e x₂).1 / B := congrArg Fin.val heq
      have hmod : (e x₁).1 % B = (e x₂).1 % B :=
        (congrArg Fin.val hx1').trans (congrArg Fin.val hx2').symm
      have hval : (e x₁).1 = (e x₂).1 := by
        rw [← Nat.div_add_mod (e x₁).1 B, ← Nat.div_add_mod (e x₂).1 B, hdiv, hmod]
      exact e.injective (Fin.ext hval)
    · intro j _
      have hlt : B * j.1 + b.1 < 2 ^ r := by
        rw [← hBq]
        have hj : j.1 + 1 ≤ q := j.2
        have hb : b.1 < B := b.2
        nlinarith
      refine ⟨e.symm ⟨B * j.1 + b.1, hlt⟩, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        apply Fin.ext
        change (e (e.symm ⟨B * j.1 + b.1, hlt⟩)).1 % B = b.1
        rw [Equiv.apply_symm_apply]
        simp [Nat.mod_eq_of_lt b.2]
      · apply Fin.ext
        change (e (e.symm ⟨B * j.1 + b.1, hlt⟩)).1 / B = j.1
        rw [Equiv.apply_symm_apply]
        rw [Nat.mul_add_div (by omega : 0 < B), Nat.div_eq_of_lt b.2, add_zero]
  simpa [q] using hcard

/-- Succinct `k`-wise uniform polynomial hash `Fin k → GF(2^r)` mapping `Fin N → Fin B`. -/
noncomputable def polyHashEval {N B r k : ℕ} (hr : 1 ≤ r) (hN : N ≤ 2 ^ r) (hB : 1 ≤ B)
    (a : Fin k → GF2 r) (u : Fin N) : Fin B :=
  gf2Proj hr hB (polyEval a (gf2Embed hr hN u))

/-- Exact seed bit length of `Fin k → GF(2^r)`: `⌈log₂ |Seed|⌉ = k * r`. -/
lemma polyHash_seed_bits (r k : ℕ) (hr : 1 ≤ r) :
    Nat.clog 2 (Fintype.card (Fin k → GF2 r)) = k * r := by
  rw [Fintype.card_fun, Fintype.card_fin, gf2_card hr, ← pow_mul, mul_comm]
  exact Nat.clog_pow 2 (k * r) (by norm_num)

/-- Exact `k`-wise uniformity of `polyHashEval`: for every `m ≤ k`, every injective
`u : Fin m → Fin N`, and every target `y : Fin m → Fin B`,
`|{a | ∀ i, h_a(u_i) = y_i}| * B^m = |Seed|`. -/
theorem card_filter_polyHashEval_eq {N B r k m : ℕ} (hr : 1 ≤ r) (hN : N ≤ 2 ^ r)
    (hB : 1 ≤ B) (hdvd : B ∣ 2 ^ r) (hm : m ≤ k)
    {u : Fin m → Fin N} (hinj : Function.Injective u) (y : Fin m → Fin B) :
    (Finset.univ.filter (fun a : Fin k → GF2 r => ∀ i : Fin m, polyHashEval hr hN hB a (u i) = y i)).card *
      B ^ m = Fintype.card (Fin k → GF2 r) := by
  classical
  set q := 2 ^ r / B
  have hBq : B * q = 2 ^ r := Nat.mul_div_cancel' hdvd
  have hq_pos : 0 < q := by
    have h2pos : 0 < 2 ^ r := by positivity
    by_contra h0
    have hq0 : q = 0 := Nat.eq_zero_of_not_pos h0
    rw [hq0, mul_zero] at hBq
    exact h2pos.ne' hBq.symm
  set W : Finset (Fin m → GF2 r) :=
    Finset.univ.filter (fun w : Fin m → GF2 r => ∀ i : Fin m, gf2Proj hr hB (w i) = y i)
  have hW_card : W.card = q ^ m := by
    have hpi : W = Fintype.piFinset (fun i : Fin m =>
        Finset.univ.filter (fun x : GF2 r => gf2Proj hr hB x = y i)) := by
      ext w
      simp [W, Fintype.mem_piFinset]
    rw [hpi, Fintype.card_piFinset]
    have hconst : ∀ i : Fin m,
        (Finset.univ.filter (fun x : GF2 r => gf2Proj hr hB x = y i)).card = q := fun i =>
      card_filter_gf2Proj_eq hr hB hdvd (y i)
    simp only [hconst, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hdecomp :
      Finset.univ.filter (fun a : Fin k → GF2 r => ∀ i : Fin m, polyHashEval hr hN hB a (u i) = y i) =
      W.biUnion (fun w => Finset.univ.filter (fun a : Fin k → GF2 r =>
        ∀ i : Fin m, polyEval a (gf2Embed hr hN (u i)) = w i)) := by
    ext a
    rw [Finset.mem_filter, Finset.mem_biUnion]
    simp only [Finset.mem_univ, true_and, Finset.mem_filter, W, polyHashEval]
    constructor
    · intro h
      exact ⟨fun i => polyEval a (gf2Embed hr hN (u i)), h, fun _ => rfl⟩
    · rintro ⟨w, hw, ha⟩ i
      rw [ha i, hw i]
  have hdisj : Set.PairwiseDisjoint (↑W : Set (Fin m → GF2 r))
      (fun w => Finset.univ.filter (fun a : Fin k → GF2 r =>
        ∀ i : Fin m, polyEval a (gf2Embed hr hN (u i)) = w i)) := by
    intro w₁ _ w₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha1 ha2
    apply hne
    funext i
    rw [← ha1 i, ha2 i]
  have hinj' : Function.Injective (fun i : Fin m => gf2Embed hr hN (u i)) :=
    (gf2Embed_injective hr hN).comp hinj
  have hmul_q :
      (Finset.univ.filter (fun a : Fin k → GF2 r => ∀ i : Fin m, polyHashEval hr hN hB a (u i) = y i)).card *
        (2 ^ r) ^ m = W.card * Fintype.card (Fin k → GF2 r) := by
    rw [hdecomp, Finset.card_biUnion hdisj, Finset.sum_mul]
    calc
      ∑ w ∈ W, (Finset.univ.filter (fun a : Fin k → GF2 r =>
          ∀ i : Fin m, polyEval a (gf2Embed hr hN (u i)) = w i)).card * (2 ^ r) ^ m
        = ∑ _w ∈ W, Fintype.card (Fin k → GF2 r) :=
          Finset.sum_congr rfl fun w _ => card_filter_polyEval_eq hr hm hinj' w
      _ = W.card * Fintype.card (Fin k → GF2 r) := by simp [Finset.sum_const]
  rw [hW_card, ← hBq, mul_pow] at hmul_q
  have hqm_pos : 0 < q ^ m := pow_pos hq_pos m
  have hstep :
      (Finset.univ.filter (fun a : Fin k → GF2 r => ∀ i : Fin m, polyHashEval hr hN hB a (u i) = y i)).card *
        B ^ m * q ^ m = Fintype.card (Fin k → GF2 r) * q ^ m := by
    linarith
  exact Nat.eq_of_mul_eq_mul_right hqm_pos hstep

/-! #### 3.2 Exact `k`-Wise Subset-Moment Bucket-Load Bound & Real-Threshold Discrete Laplace Tail -/

lemma descFactorial_ge_sub_pow (n k : ℕ) : (n - k) ^ k ≤ n.descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, pow_succ, mul_comm]
    have h1 : (n - (k + 1)) ^ k ≤ (n - k) ^ k := Nat.pow_le_pow_left (by omega) k
    have h2 : n - (k + 1) ≤ n - k := by omega
    exact Nat.mul_le_mul h2 (h1.trans ih)

/-- **Finitary `k`-Wise Bucket-Overflow Bound** via subset-product moments `E[C(X_b, k)]`:
for any set `S : Finset (Fin N)` of active `1`-users and any bucket `b : Fin B`,
`|{a | C < #{u ∈ S | h_a(u) = b}}| * B^k * (C + 1 - k)^k ≤ |S|^k * |Seed|`. -/
theorem polyHash_bucket_overflow_card_le {N B r k C : ℕ}
    (hr : 1 ≤ r) (hN : N ≤ 2 ^ r) (hB : 1 ≤ B) (hdvd : B ∣ 2 ^ r)
    (S : Finset (Fin N)) (b : Fin B) :
    (Finset.univ.filter (fun a : Fin k → GF2 r =>
        C < (S.filter (fun u => polyHashEval hr hN hB a u = b)).card)).card *
      B ^ k * (C + 1 - k) ^ k ≤
      S.card ^ k * Fintype.card (Fin k → GF2 r) := by
  classical
  -- Identity: `C(X(a), k) = #{T ∈ S.powersetCard k | ∀ u ∈ T, h_a(u) = b}`.
  have hchoose_eq : ∀ a : Fin k → GF2 r,
      Nat.choose (S.filter (fun u => polyHashEval hr hN hB a u = b)).card k =
        ((S.powersetCard k).filter (fun T => ∀ u ∈ T, polyHashEval hr hN hB a u = b)).card := by
    intro a
    rw [← Finset.card_powersetCard]
    congr 1
    ext T
    simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_iff]
    constructor
    · rintro ⟨hsub, hcard⟩
      exact ⟨⟨fun u hu => (hsub hu).1, hcard⟩, fun u hu => (hsub hu).2⟩
    · rintro ⟨⟨hsub, hcard⟩, hall⟩
      exact ⟨fun u hu => ⟨hsub hu, hall u hu⟩, hcard⟩
  -- Swap sums over `a` and `T ∈ S.powersetCard k`.
  have hsum_swap :
      ∑ a : Fin k → GF2 r,
          Nat.choose (S.filter (fun u => polyHashEval hr hN hB a u = b)).card k =
        ∑ T ∈ S.powersetCard k,
          (Finset.univ.filter (fun a : Fin k → GF2 r => ∀ u ∈ T, polyHashEval hr hN hB a u = b)).card := by
    simp_rw [hchoose_eq, Finset.card_filter]
    rw [Finset.sum_comm]
  -- Each `k`-subset `T` has exact fiber count `|Seed| / B^k`.
  have hsubset_card : ∀ T ∈ S.powersetCard k,
      (Finset.univ.filter (fun a : Fin k → GF2 r => ∀ u ∈ T, polyHashEval hr hN hB a u = b)).card * B ^ k =
        Fintype.card (Fin k → GF2 r) := by
    intro T hT
    have hTcard : T.card = k := (Finset.mem_powersetCard.mp hT).2
    let eT : Fin k ≃ T := (Fintype.equivFinOfCardEq (by simpa using hTcard)).symm
    let u : Fin k → Fin N := fun i => (eT i).1
    have hinj : Function.Injective u := fun i j h =>
      eT.injective (Subtype.ext h)
    have hfilt :
        Finset.univ.filter (fun a : Fin k → GF2 r => ∀ x ∈ T, polyHashEval hr hN hB a x = b) =
        Finset.univ.filter (fun a : Fin k → GF2 r => ∀ i : Fin k, polyHashEval hr hN hB a (u i) = b) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h i; exact h (eT i).1 (eT i).2
      · intro h x hx
        have h1 := h (eT.symm ⟨x, hx⟩)
        simpa [u] using h1
    rw [hfilt]
    exact card_filter_polyHashEval_eq hr hN hB hdvd le_rfl hinj (fun _ => b)
  -- Exact sum-times-`B^k` identity.
  have hmoment :
      (∑ a : Fin k → GF2 r,
          Nat.choose (S.filter (fun u => polyHashEval hr hN hB a u = b)).card k) * B ^ k =
        Nat.choose S.card k * Fintype.card (Fin k → GF2 r) := by
    rw [hsum_swap, Finset.sum_mul]
    calc
      ∑ T ∈ S.powersetCard k,
          (Finset.univ.filter (fun a : Fin k → GF2 r => ∀ u ∈ T, polyHashEval hr hN hB a u = b)).card * B ^ k
        = ∑ _T ∈ S.powersetCard k, Fintype.card (Fin k → GF2 r) :=
          Finset.sum_congr rfl fun T hT => hsubset_card T hT
      _ = (S.powersetCard k).card * Fintype.card (Fin k → GF2 r) := by simp [Finset.sum_const]
      _ = Nat.choose S.card k * Fintype.card (Fin k → GF2 r) := by rw [Finset.card_powersetCard]
  -- Markov on `{a | C < X(a)}`.
  have hmarkov :
      (Finset.univ.filter (fun a : Fin k → GF2 r =>
          C < (S.filter (fun u => polyHashEval hr hN hB a u = b)).card)).card *
        Nat.choose (C + 1) k ≤
      ∑ a : Fin k → GF2 r,
        Nat.choose (S.filter (fun u => polyHashEval hr hN hB a u = b)).card k := by
    calc
      (Finset.univ.filter (fun a : Fin k → GF2 r =>
          C < (S.filter (fun u => polyHashEval hr hN hB a u = b)).card)).card * Nat.choose (C + 1) k
        = ∑ _a ∈ Finset.univ.filter (fun a : Fin k → GF2 r =>
            C < (S.filter (fun u => polyHashEval hr hN hB a u = b)).card), Nat.choose (C + 1) k := by
          simp [Finset.sum_const]
      _ ≤ ∑ a ∈ Finset.univ.filter (fun a : Fin k → GF2 r =>
            C < (S.filter (fun u => polyHashEval hr hN hB a u = b)).card),
            Nat.choose (S.filter (fun u => polyHashEval hr hN hB a u = b)).card k := by
          refine Finset.sum_le_sum fun a ha => ?_
          have hlt := (Finset.mem_filter.mp ha).2
          exact Nat.choose_le_choose k (by omega)
      _ ≤ ∑ a : Fin k → GF2 r,
            Nat.choose (S.filter (fun u => polyHashEval hr hN hB a u = b)).card k :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  -- Multiply by `k! * B^k` and bound via falling factorials.
  have hstep1 :
      (Finset.univ.filter (fun a : Fin k → GF2 r =>
          C < (S.filter (fun u => polyHashEval hr hN hB a u = b)).card)).card *
        B ^ k * (C + 1).descFactorial k ≤
      S.card.descFactorial k * Fintype.card (Fin k → GF2 r) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
    have hmul := Nat.mul_le_mul_left k.factorial (Nat.mul_le_mul_right (B ^ k) hmarkov)
    rw [hmoment] at hmul
    calc
      (Finset.univ.filter (fun a : Fin k → GF2 r =>
          C < (S.filter (fun u => polyHashEval hr hN hB a u = b)).card)).card *
        B ^ k * (k.factorial * Nat.choose (C + 1) k)
        = k.factorial * ((Finset.univ.filter (fun a : Fin k → GF2 r =>
            C < (S.filter (fun u => polyHashEval hr hN hB a u = b)).card)).card *
            Nat.choose (C + 1) k * B ^ k) := by ring
      _ ≤ k.factorial * (Nat.choose S.card k * Fintype.card (Fin k → GF2 r)) := hmul
      _ = k.factorial * Nat.choose S.card k * Fintype.card (Fin k → GF2 r) := by ring
  calc
    (Finset.univ.filter (fun a : Fin k → GF2 r =>
        C < (S.filter (fun u => polyHashEval hr hN hB a u = b)).card)).card *
      B ^ k * (C + 1 - k) ^ k
      ≤ (Finset.univ.filter (fun a : Fin k → GF2 r =>
          C < (S.filter (fun u => polyHashEval hr hN hB a u = b)).card)).card *
        B ^ k * (C + 1).descFactorial k :=
        Nat.mul_le_mul_left _ (descFactorial_ge_sub_pow (C + 1) k)
    _ ≤ S.card.descFactorial k * Fintype.card (Fin k → GF2 r) := hstep1
    _ ≤ S.card ^ k * Fintype.card (Fin k → GF2 r) :=
        Nat.mul_le_mul_right _ (Nat.descFactorial_le_pow S.card k)

/-- **Real-Threshold Discrete Laplace Tail Bound (with exact integer rounding)**:
for any `α > 0` and any real threshold `Δ ≥ 0`,
`Pr_{Z ~ discLapPMF α}[|Z| > Δ] ≤ 2 * exp(-α * Δ)`. -/
theorem discLapPMF_real_tail_le {α Δ : ℝ} (hα : 0 < α) (hΔ : 0 ≤ Δ) :
    (discLapPMF α hα).toMeasure {z : ℤ | Δ < |(z : ℝ)|} ≤
      ENNReal.ofReal (2 * Real.exp (-α * Δ)) := by
  have hset : ({z : ℤ | Δ < |(z : ℝ)|}) = {z : ℤ | ((⌊Δ⌋₊ : ℕ) : ℤ) < |z|} := by
    ext z
    simp only [Set.mem_ofPred_eq]
    have habs : |(z : ℝ)| = (z.natAbs : ℝ) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    have habsZ : |z| = (z.natAbs : ℤ) := (Int.natCast_natAbs z).symm
    rw [habs, habsZ, Nat.cast_lt, ← Nat.floor_lt hΔ]
  rw [hset, discLapPMF_tail_eq hα ⌊Δ⌋₊]
  refine ENNReal.ofReal_le_ofReal ?_
  have hpow : Real.exp (-α) ^ (⌊Δ⌋₊ + 1) = Real.exp (-α * ((⌊Δ⌋₊ + 1 : ℕ) : ℝ)) := by
    rw [← Real.exp_natCast_mul]; congr 1; ring
  rw [hpow]
  have hden : (1 : ℝ) ≤ 1 + Real.exp (-α) := by linarith [Real.exp_pos (-α)]
  have hdiv : 2 * Real.exp (-α * ((⌊Δ⌋₊ + 1 : ℕ) : ℝ)) / (1 + Real.exp (-α)) ≤
      2 * Real.exp (-α * ((⌊Δ⌋₊ + 1 : ℕ) : ℝ)) :=
    div_le_self (by positivity) hden
  have hfloor : Δ ≤ ((⌊Δ⌋₊ + 1 : ℕ) : ℝ) := by
    push_cast; exact (Nat.lt_floor_add_one Δ).le
  have hexp : Real.exp (-α * ((⌊Δ⌋₊ + 1 : ℕ) : ℝ)) ≤ Real.exp (-α * Δ) :=
    Real.exp_le_exp.mpr (by nlinarith)
  linarith

/-- On a `OnePerUser` stream, the number of `1`-records hashing to bucket `b` equals the cardinality
of `b`'s preimage in the distinct `1`-user set `U₁`. -/
lemma countP_bucket_eq_card_filter_of_onePerUser {N B : ℕ} (h : Fin N → Fin B)
    {σ : UserStream (Fin N) Bool} (h1 : OnePerUser σ) (b : Fin B) :
    σ.countP (fun p => p.2 && decide (h p.1 = b)) =
      (((σ.filter Prod.snd).map Prod.fst).toFinset.filter (fun u => h u = b)).card := by
  have hnodup : ((σ.filter Prod.snd).map Prod.fst).Nodup :=
    h1.sublist ((List.filter_sublist).map Prod.fst)
  have hfilt :
      ((σ.filter Prod.snd).map Prod.fst).toFinset.filter (fun u => h u = b) =
        (((σ.filter Prod.snd).map Prod.fst).filter (fun u => decide (h u = b))).toFinset := by
    ext u
    simp
  rw [hfilt, List.toFinset_card_of_nodup (hnodup.filter _)]
  clear h1 hnodup hfilt
  induction σ with
  | nil => simp
  | cons p rest ih =>
    simp only [List.countP_cons, List.filter_cons]
    cases hp : p.2
    · simp [ih]
    · simp only [Bool.true_and, ↓reduceIte, List.map_cons, List.filter_cons]
      by_cases hb : h p.1 = b
      · simp [hb, ih]
      · simp [hb, ih]

/-! #### 3.3 Theorem 2 (End-to-End): 1-Pass Pure `(ε, 0)`-DP Bucket-Capping with Succinct Hash,
Both Cap Regimes, Real-Threshold Rounding, and Total Space Bound -/

/-- Per-bucket cap `C = ⌊ε Δ / ln(4 / β)⌋₊` for the discrete-Laplace Bucket-Capping algorithm. -/
noncomputable def thm2_C (ε β Δ : ℝ) : ℕ :=
  ⌊ε * Δ / Real.log (4 / β)⌋₊

/-- Bucket count `B = 2 ^ ⌈log₂ ⌈3 T / C⌉₊⌉` (power of two in `[3T/C, 6T/C)`). -/
noncomputable def thm2_B (T : ℕ) (ε β Δ : ℝ) : ℕ :=
  2 ^ Nat.clog 2 ⌈(3 * (T : ℝ)) / (thm2_C ε β Δ : ℝ)⌉₊

/-- Even independence parameter `k = 2 ⌈ln(16 T / β)⌉₊`. -/
noncomputable def thm2_k (T : ℕ) (β : ℝ) : ℕ :=
  2 * ⌈Real.log (16 * (T : ℝ) / β)⌉₊

/-- Field dimension `r = max 1 (max ⌈log₂ N⌉ ⌈log₂ B⌉)` for `GF(2^r)`. -/
noncomputable def thm2_r (N T : ℕ) (ε β Δ : ℝ) : ℕ :=
  max 1 (max (Nat.clog 2 N) (Nat.clog 2 (thm2_B T ε β Δ)))

/-- Complete parameter inequalities for Theorem 2 Case 2 (`thm2_C ε β Δ ≤ T`). -/
lemma thm2_case2_param_bounds {N T : ℕ} {ε β Δ : ℝ}
    (hT : 1 ≤ T) (hε : 0 < ε) (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (hΔ : 32 * Real.log (2 / β) * Real.log (16 * (T : ℝ) / β) / ε ≤ Δ)
    (hcase : thm2_C ε β Δ ≤ T) :
    let C := thm2_C ε β Δ
    let B := thm2_B T ε β Δ
    let k := thm2_k T β
    let r := thm2_r N T ε β Δ
    64 ≤ C ∧
    (C : ℝ) ≤ ε * Δ / Real.log (4 / β) ∧
    ε * Δ / (2 * Real.log (4 / β)) ≤ (C : ℝ) ∧
    1 ≤ B ∧ B < T ∧ B ∣ 2 ^ r ∧
    (3 * (T : ℝ)) / (C : ℝ) ≤ (B : ℝ) ∧
    (B : ℝ) < (6 * (T : ℝ)) / (C : ℝ) ∧
    1 ≤ k ∧ k ≤ C ∧
    (7 / 8 : ℝ) * (C : ℝ) < ((C + 1 - k : ℕ) : ℝ) ∧
    1 ≤ r ∧ N ≤ 2 ^ r ∧ r ≤ max 1 (max (Nat.clog 2 N) (Nat.clog 2 T)) := by
  intro C B k r
  have hTR : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have h2β : (4 : ℝ) < 2 / β := by rw [lt_div_iff₀ hβ0]; linarith
  have h4β : (8 : ℝ) < 4 / β := by rw [lt_div_iff₀ hβ0]; linarith
  have h16Tβ : (32 : ℝ) < 16 * (T : ℝ) / β := by
    rw [lt_div_iff₀ hβ0]; nlinarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2β_gt : 2 * Real.log 2 < Real.log (2 / β) := by
    have h1 : Real.log ((2 : ℝ) ^ 2) < Real.log (2 / β) :=
      Real.log_lt_log (by positivity) (by norm_num; exact h2β)
    simpa [Real.log_pow] using h1
  have hlog4β_pos : 0 < Real.log (4 / β) := Real.log_pos (by linarith)
  have hlog4β_lt : Real.log (4 / β) < (3 / 2 : ℝ) * Real.log (2 / β) := by
    have h4eq : (4 : ℝ) / β = 2 * (2 / β) := by ring
    rw [h4eq, Real.log_mul (by norm_num) (by positivity)]
    linarith
  set L : ℝ := Real.log (16 * (T : ℝ) / β)
  have hL_gt3 : (3 : ℝ) < L := by
    have he1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have he3 : Real.exp 3 < 32 := by
      have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
      rw [h3]
      have hpos : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
      nlinarith [sq_nonneg (Real.exp 1)]
    rw [← Real.log_exp 3]
    exact Real.log_lt_log (Real.exp_pos 3) (he3.trans h16Tβ)
  have hratio_gt : (64 / 3 : ℝ) * L < ε * Δ / Real.log (4 / β) := by
    have hεΔ : 32 * Real.log (2 / β) * L ≤ ε * Δ := by
      have := mul_le_mul_of_nonneg_left hΔ hε.le
      rwa [mul_div_cancel₀ _ hε.ne'] at this
    rw [lt_div_iff₀ hlog4β_pos]
    have h1 : (64 / 3 : ℝ) * L * Real.log (4 / β) < (64 / 3 : ℝ) * L * ((3 / 2 : ℝ) * Real.log (2 / β)) :=
      mul_lt_mul_of_pos_left hlog4β_lt (by positivity)
    have h2 : (64 / 3 : ℝ) * L * ((3 / 2 : ℝ) * Real.log (2 / β)) = 32 * Real.log (2 / β) * L := by ring
    linarith
  have hC_ge64 : 64 ≤ C := by
    have h64 : (64 : ℝ) ≤ ε * Δ / Real.log (4 / β) := by linarith
    exact Nat.le_floor h64
  have hC_le : (C : ℝ) ≤ ε * Δ / Real.log (4 / β) :=
    Nat.floor_le (by linarith)
  have hC_lt_succ : ε * Δ / Real.log (4 / β) < (C : ℝ) + 1 := Nat.lt_floor_add_one _
  have hC_ge_half : ε * Δ / (2 * Real.log (4 / β)) ≤ (C : ℝ) := by
    have hC64R : (64 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC_ge64
    have hdiv2 : ε * Δ / (2 * Real.log (4 / β)) = (ε * Δ / Real.log (4 / β)) / 2 := by ring
    rw [hdiv2]; linarith
  have hC_posR : (0 : ℝ) < (C : ℝ) := by
    have h64 : (64 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC_ge64
    linarith
  -- Bounds on `k = 2 ⌈L⌉₊`:
  have hk_ge1 : 1 ≤ k := by
    have hceil1 : 1 ≤ ⌈L⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
    change 1 ≤ 2 * ⌈L⌉₊
    omega
  have hk_lt : (k : ℝ) < (1 / 8 : ℝ) * ((C : ℝ) + 1) := by
    have hceil_lt : (⌈L⌉₊ : ℝ) < L + 1 := Nat.ceil_lt_add_one (by linarith)
    have hkR : (k : ℝ) = 2 * (⌈L⌉₊ : ℝ) := by dsimp only [k, thm2_k]; push_cast; ring
    linarith
  have hk_le_C : k ≤ C := by
    have hCR : (64 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC_ge64
    have : (k : ℝ) < (C : ℝ) := by linarith
    exact_mod_cast this.le
  have hCsub : (7 / 8 : ℝ) * (C : ℝ) < ((C + 1 - k : ℕ) : ℝ) := by
    have hcast : ((C + 1 - k : ℕ) : ℝ) = (C : ℝ) + 1 - (k : ℝ) := by
      rw [Nat.cast_sub (by omega : k ≤ C + 1)]; push_cast; ring
    rw [hcast]; linarith
  -- Bounds on `B = 2 ^ Nat.clog 2 ⌈3 T / C⌉₊`:
  set M : ℕ := ⌈(3 * (T : ℝ)) / (C : ℝ)⌉₊
  have hM_ge3 : 3 ≤ M := by
    have h3 : (3 : ℝ) ≤ (3 * (T : ℝ)) / (C : ℝ) := by
      rw [le_div_iff₀ hC_posR]
      have hCT : (C : ℝ) ≤ (T : ℝ) := by exact_mod_cast hcase
      linarith
    exact le_trans (by norm_num : (3 : ℕ) ≤ ⌈(3 : ℝ)⌉₊) (Nat.ceil_mono h3)
  have hB_ge1 : 1 ≤ B := Nat.one_le_two_pow
  have hB_ge : (3 * (T : ℝ)) / (C : ℝ) ≤ (B : ℝ) := by
    have h1 : (M : ℝ) ≤ (B : ℝ) := by exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) M
    exact (Nat.le_ceil _).trans h1
  have hB_lt : (B : ℝ) < (6 * (T : ℝ)) / (C : ℝ) := by
    have hclog_pos : 1 ≤ Nat.clog 2 M := by
      by_contra h0
      have heq : Nat.clog 2 M = 0 := by omega
      have hle := Nat.le_pow_clog (by norm_num : 1 < 2) M
      rw [heq, pow_zero] at hle; omega
    have hlt_pow : 2 ^ (Nat.clog 2 M - 1) < M :=
      (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mp (by omega)
    have hpow_le_pred : (2 ^ (Nat.clog 2 M - 1) : ℝ) < (3 * (T : ℝ)) / (C : ℝ) := by
      have hnat : 2 ^ (Nat.clog 2 M - 1) + 1 ≤ M := hlt_pow
      have hnatR : (2 ^ (Nat.clog 2 M - 1) : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hnat
      have hMlt : (M : ℝ) < (3 * (T : ℝ)) / (C : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
      linarith
    have hBeq : B = 2 * 2 ^ (Nat.clog 2 M - 1) := by
      dsimp only [B, thm2_B]
      conv_lhs => rw [show Nat.clog 2 M = (Nat.clog 2 M - 1) + 1 by omega, pow_succ, mul_comm]
    have hBR : (B : ℝ) = 2 * (2 ^ (Nat.clog 2 M - 1) : ℝ) := by exact_mod_cast hBeq
    have h6 : 2 * ((3 * (T : ℝ)) / (C : ℝ)) = (6 * (T : ℝ)) / (C : ℝ) := by ring
    linarith
  have hB_lt_T : B < T := by
    have hCR : (64 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC_ge64
    have hdiv : (6 * (T : ℝ)) / (C : ℝ) ≤ (T : ℝ) := by
      rw [div_le_iff₀ hC_posR]; nlinarith
    have hBR : (B : ℝ) < (T : ℝ) := hB_lt.trans_le hdiv
    exact_mod_cast hBR
  -- Bounds on `r`:
  have hr_ge1 : 1 ≤ r := le_max_left _ _
  have hN_le : N ≤ 2 ^ r := by
    have h1 : Nat.clog 2 N ≤ r := le_trans (le_max_left _ _) (le_max_right _ _)
    exact (Nat.le_pow_clog (by norm_num : 1 < 2) N).trans (Nat.pow_le_pow_right (by norm_num) h1)
  have hB_dvd : B ∣ 2 ^ r := by
    have h1 : Nat.clog 2 B ≤ r := le_trans (le_max_right _ _) (le_max_right _ _)
    have hBeq : B = 2 ^ Nat.clog 2 B := by
      dsimp only [B, thm2_B]
      rw [Nat.clog_pow 2 _ (by norm_num)]
    rw [hBeq]
    exact Nat.pow_dvd_pow 2 h1
  have hr_le : r ≤ max 1 (max (Nat.clog 2 N) (Nat.clog 2 T)) := by
    dsimp only [r, thm2_r]
    exact max_le_max_left 1 (max_le_max_left (Nat.clog 2 N) (Nat.clog_mono_right 2 hB_lt_T.le))
  exact ⟨hC_ge64, hC_le, hC_ge_half, hB_ge1, hB_lt_T, hB_dvd, hB_ge, hB_lt, hk_ge1, hk_le_C,
    hCsub, hr_ge1, hN_le, hr_le⟩

/-- Explicit 1-pass finite-state streaming algorithm for Theorem 2 Case 1 (large cap `C > T`):
maintains a single counter in `Fin (T + 1)` and outputs `c + discLapPMF (ε / T)`. -/
noncomputable def bucketCappingCase1Alg (N T : ℕ) (hT : 1 ≤ T) (ε : ℝ) (hε : 0 < ε) :
    MultiPassStreamingAlg (Fin N × Bool) (Fin (T + 1)) ℤ 1 where
  init := PMF.pure ⟨0, Nat.zero_lt_succ T⟩
  step := fun _ c rec =>
    PMF.pure (if rec.2 then ⟨min T (c.1 + 1), Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩ else c)
  out := fun c =>
    (discLapPMF (ε / (T : ℝ)) (div_pos hε (by exact_mod_cast hT))).map (fun z => (c.1 : ℤ) + z)

/-- Explicit 1-pass finite-state streaming algorithm for Theorem 2 Case 2 (`C ≤ T`):
samples a degree-`< k` polynomial seed over `GF(2^r)` in `init`, maintains the `B` capped counters
`Fin B → Fin (C + 1)` in 1 pass, and outputs `∑_b c_b + discLapPMF (ε / C)`. -/
noncomputable def bucketCappingCase2Alg {N B C r k : ℕ}
    (hr : 1 ≤ r) (hN : N ≤ 2 ^ r) (hB : 1 ≤ B) (hC : 0 < C) (ε : ℝ) (hε : 0 < ε) :
    MultiPassStreamingAlg (Fin N × Bool) ((Fin k → GF2 r) × (Fin B → Fin (C + 1))) ℤ 1 where
  init :=
    (uniformFintypePMF (Fin k → GF2 r)).map fun a =>
      (a, fun _ => ⟨0, Nat.zero_lt_succ C⟩)
  step := fun _ st rec =>
    PMF.pure (st.1, bucketUpdate (polyHashEval hr hN hB st.1) st.2 rec)
  out := fun st =>
    (discLapPMF (ε / (C : ℝ)) (div_pos hε (Nat.cast_pos.mpr hC))).map
      (fun z => (∑ b : Fin B, (st.2 b).1 : ℤ) + z)

lemma bucketCappingCase1Alg_eval_eq (N T : ℕ) (hT : 1 ≤ T) (ε : ℝ) (hε : 0 < ε)
    (σ : UserStream (Fin N) Bool) :
    (bucketCappingCase1Alg N T hT ε hε).eval σ =
      bucketCappingMech (PMF.pure (fun _ : Fin N => (0 : Fin 1))) T hT ε hε σ := by
  let A := bucketCappingCase1Alg N T hT ε hε
  have hrun : ∀ (c₀ : Fin (T + 1)) (l : UserStream (Fin N) Bool),
      A.runPassFrom ⟨0, Nat.zero_lt_one⟩ c₀ l =
        PMF.pure ⟨min T (c₀.1 + binarySum l), Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩ := by
    intro c₀ l
    induction l generalizing c₀ with
    | nil =>
      simp only [MultiPassStreamingAlg.runPassFrom, binarySum, List.countP_nil, add_zero]
      congr 1; apply Fin.ext
      exact (Nat.min_eq_right (Nat.le_of_lt_succ c₀.2)).symm
    | cons rec rest ih =>
      have hstep : A.step ⟨0, Nat.zero_lt_one⟩ c₀ rec =
          PMF.pure (if rec.2 then ⟨min T (c₀.1 + 1), Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩ else c₀) := rfl
      rw [MultiPassStreamingAlg.runPassFrom, hstep, PMF.pure_bind, ih]
      congr 1; apply Fin.ext
      simp only [binarySum, List.countP_cons]
      cases hrec : rec.2
      · simp
      · simp; omega
  change (A.init.bind fun s => A.runPassFrom ⟨0, Nat.zero_lt_one⟩ s σ).bind A.out = _
  have hinit : A.init = PMF.pure ⟨0, Nat.zero_lt_succ T⟩ := rfl
  rw [hinit, PMF.pure_bind, hrun, PMF.pure_bind]
  unfold bucketCappingMech discLapMech
  simp only [PMF.pure_bind, zero_add]
  have hout : A.out ⟨min T (binarySum σ), Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩ =
      (discLapPMF (ε / (T : ℝ)) (div_pos hε (by exact_mod_cast hT))).map
        (fun z => ((min T (binarySum σ) : ℕ) : ℤ) + z) := rfl
  rw [hout]
  congr 1; funext z
  have hsum : bucketSum (C := T) (fun _ : Fin N => (0 : Fin 1)) σ = min T (binarySum σ) := by
    unfold bucketSum
    rw [Fintype.sum_unique, bucketRun_eq_capped_count]
    congr 1; unfold binarySum
    refine List.countP_congr fun p _ => ?_
    simp [Fin.eq_zero]
  rw [hsum]

lemma bucketCappingCase2Alg_eval_eq {N B C r k : ℕ}
    (hr : 1 ≤ r) (hN : N ≤ 2 ^ r) (hB : 1 ≤ B) (hC : 0 < C) (ε : ℝ) (hε : 0 < ε)
    (σ : UserStream (Fin N) Bool) :
    (bucketCappingCase2Alg (N := N) (B := B) (C := C) (r := r) (k := k) hr hN hB hC ε hε).eval σ =
      bucketCappingMech
        ((uniformFintypePMF (Fin k → GF2 r)).map (polyHashEval hr hN hB)) C hC ε hε σ := by
  let A := bucketCappingCase2Alg (N := N) (B := B) (C := C) (r := r) (k := k) hr hN hB hC ε hε
  have hrun : ∀ (a : Fin k → GF2 r) (st₀ : Fin B → Fin (C + 1)) (l : UserStream (Fin N) Bool),
      A.runPassFrom ⟨0, Nat.zero_lt_one⟩ (a, st₀) l =
        PMF.pure (a, l.foldl (bucketUpdate (polyHashEval hr hN hB a)) st₀) := by
    intro a st₀ l
    induction l generalizing st₀ with
    | nil => simp [MultiPassStreamingAlg.runPassFrom]
    | cons rec rest ih =>
      have hstep : A.step ⟨0, Nat.zero_lt_one⟩ (a, st₀) rec =
          PMF.pure (a, bucketUpdate (polyHashEval hr hN hB a) st₀ rec) := rfl
      rw [MultiPassStreamingAlg.runPassFrom, hstep, PMF.pure_bind, List.foldl_cons]
      exact ih _
  change (A.init.bind fun s => A.runPassFrom ⟨0, Nat.zero_lt_one⟩ s σ).bind A.out = _
  have hinit : A.init = (uniformFintypePMF (Fin k → GF2 r)).map fun a =>
      (a, fun _ => ⟨0, Nat.zero_lt_succ C⟩) := rfl
  rw [hinit, PMF.bind_bind, PMF.bind_map]
  unfold bucketCappingMech discLapMech
  rw [PMF.bind_map]
  congr 1; funext a
  dsimp only [Function.comp_apply]
  rw [hrun a _ σ, PMF.pure_bind]
  dsimp only [A, bucketCappingCase2Alg, bucketSum, bucketRun]
  congr 1; funext z; push_cast; rfl

/-- **Theorem 2 (Complete End-to-End 1-Pass Pure `(ε, 0)`-DP Bucket-Capping Algorithm, discrete
Laplace variant)**:
for every `T ≥ 1`, `N ≥ 1`, `ε > 0`, `β ∈ (0, 1/2)`, and real error target
`Δ ≥ 32 ln(2/β) ln(16 T / β) / ε`, there exists a genuine 1-pass finite-state streaming algorithm
`Alg : MultiPassStreamingAlg (Fin N × Bool) S ℤ 1` such that:
1. **Exact Pure `(ε, 0)`-User-Level DP** on ALL user-level streams (`UserAddRemoveAdj`);
2. **End-to-End `(1 - β)` Accuracy at Real `Δ`** on ALL `1`-per-user streams of length `≤ T`:
   `Pr[|Alg(σ) - binarySum(σ)| > Δ] ≤ β` (incorporating both the hash-load overflow event over the
   succinct polynomial seed and the discrete Laplace rounding bound);
3. **Total Space Bound (Seed + Counters)** in bits:
   * if `thm2_C ε β Δ > T` (large-cap regime): `Alg.spaceBits ≤ ⌈log₂(T + 1)⌉`;
   * if `thm2_C ε β Δ ≤ T` (bucket-capping regime): `Alg.spaceBits ≤ B * ⌈log₂(C + 1)⌉ + k * r`
     with `B < 6T/C`, `B < T`, `C ≤ ε Δ / ln(4/β)`, `k = 2 ⌈ln(16 T / β)⌉₊`, and
     `r ≤ max 1 (max ⌈log₂ N⌉ ⌈log₂ T⌉)`. -/
theorem theorem2_bucketCapping_endToEnd {N T : ℕ} {ε β Δ : ℝ}
    (hT : 1 ≤ T) (hε : 0 < ε) (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (hΔ : 32 * Real.log (2 / β) * Real.log (16 * (T : ℝ) / β) / ε ≤ Δ) :
    ∃ (S : Type) (_ : Fintype S) (_ : Nonempty S) (Alg : MultiPassStreamingAlg (Fin N × Bool) S ℤ 1),
      ProbPureDP (fun σ : UserStream (Fin N) Bool => (Alg.eval σ).toMeasure) UserAddRemoveAdj ε ∧
      (∀ σ : UserStream (Fin N) Bool, σ.length ≤ T → OnePerUser σ →
        ((Alg.eval σ).toMeasure {y : ℤ | Δ < |(y : ℝ) - (binarySum σ : ℝ)|}).toReal ≤ β) ∧
      (if thm2_C ε β Δ > T then
        Alg.spaceBits ≤ Nat.clog 2 (T + 1)
       else
        Alg.spaceBits ≤
          thm2_B T ε β Δ * Nat.clog 2 (thm2_C ε β Δ + 1) +
            thm2_k T β * thm2_r N T ε β Δ) := by
  have hlog4β_pos : 0 < Real.log (4 / β) := Real.log_pos (by rw [one_lt_div hβ0]; linarith)
  have hΔ_pos : 0 < Δ := by
    have hlog2β_pos : 0 < Real.log (2 / β) := Real.log_pos (by rw [one_lt_div hβ0]; linarith)
    have hlog16_pos : 0 < Real.log (16 * (T : ℝ) / β) := by
      have hTR : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
      exact Real.log_pos (by rw [one_lt_div hβ0]; nlinarith)
    exact lt_of_lt_of_le (by positivity) hΔ
  by_cases hcase : thm2_C ε β Δ > T
  · -- **Case 1: Large cap (`C > T`)** — single counter capped at `T`!
    refine ⟨Fin (T + 1), inferInstance, ⟨⟨0, Nat.zero_lt_succ T⟩⟩,
      bucketCappingCase1Alg N T hT ε hε, ?_, ?_, ?_⟩
    · -- Privacy
      have hfun : (fun σ : UserStream (Fin N) Bool =>
          ((bucketCappingCase1Alg N T hT ε hε).eval σ).toMeasure) =
          (fun σ => (bucketCappingMech (PMF.pure (fun _ : Fin N => (0 : Fin 1))) T hT ε hε σ).toMeasure) := by
        funext σ; rw [bucketCappingCase1Alg_eval_eq]
      rw [hfun]
      exact bucketCappingMech_probPureDP _ T hT ε hε
    · -- Utility (zero overflow since `binarySum σ ≤ σ.length ≤ T`)
      intro σ hlen _
      rw [bucketCappingCase1Alg_eval_eq]
      unfold bucketCappingMech discLapMech
      simp only [PMF.pure_bind]
      have hsum_eq : bucketSum (C := T) (fun _ : Fin N => (0 : Fin 1)) σ = binarySum σ := by
        refine bucketSum_eq_binarySum_of_no_overflow _ σ fun b => ?_
        have h1 : σ.countP (fun p => p.2 && decide ((0 : Fin 1) = b)) ≤ σ.length :=
          List.countP_le_length
        exact h1.trans hlen
      rw [hsum_eq, pmf_map_toMeasure, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
      have hpre :
          ((fun z : ℤ => (binarySum σ : ℤ) + z) ⁻¹' {y : ℤ | Δ < |(y : ℝ) - (binarySum σ : ℝ)|}) =
            {z : ℤ | Δ < |(z : ℝ)|} := by
        ext z
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Int.cast_add, Int.cast_natCast, add_sub_cancel_left]
      rw [hpre]
      have htail := discLapPMF_real_tail_le (div_pos hε (Nat.cast_pos.mpr (by omega : 0 < T))) hΔ_pos.le
      have hTlt : (T : ℝ) < ε * Δ / Real.log (4 / β) := by
        have h1 : T + 1 ≤ thm2_C ε β Δ := hcase
        have h2 : (T : ℝ) + 1 ≤ (thm2_C ε β Δ : ℝ) := by exact_mod_cast h1
        have h3 : (thm2_C ε β Δ : ℝ) ≤ ε * Δ / Real.log (4 / β) := Nat.floor_le (by positivity)
        linarith
      have hexp_le : 2 * Real.exp (-(ε / (T : ℝ)) * Δ) ≤ β := by
        have hmul : Real.log (4 / β) ≤ (ε / (T : ℝ)) * Δ := by
          have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
          have h1 := (lt_div_iff₀ hlog4β_pos).mp hTlt
          rw [div_mul_eq_mul_div, le_div_iff₀ hTpos]
          linarith
        calc
          2 * Real.exp (-(ε / (T : ℝ)) * Δ)
            ≤ 2 * Real.exp (-Real.log (4 / β)) := by
              gcongr; linarith
          _ = 2 * (4 / β)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
          _ = β / 2 := by field_simp; ring
          _ ≤ β := by linarith
      have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top (htail.trans (ENNReal.ofReal_le_ofReal hexp_le))
      rwa [ENNReal.toReal_ofReal hβ0.le] at htr
    · -- Space bound
      simp only [hcase, ↓reduceIte, MultiPassStreamingAlg.spaceBits, Fintype.card_fin, le_refl]
  · -- **Case 2: Bucket-Capping (`C ≤ T`)** — succinct `GF(2^r)` degree-`< k` polynomial hash!
    have hcase_le : thm2_C ε β Δ ≤ T := not_lt.mp hcase
    have hP := thm2_case2_param_bounds (N := N) hT hε hβ0 hβ1 hΔ hcase_le
    set C := thm2_C ε β Δ
    set B := thm2_B T ε β Δ
    set k := thm2_k T β
    set r := thm2_r N T ε β Δ
    have hC_ge64 : 64 ≤ C := hP.1
    have hC_pos : 0 < C := by omega
    have hC_le : (C : ℝ) ≤ ε * Δ / Real.log (4 / β) := hP.2.1
    have hB_ge1 : 1 ≤ B := hP.2.2.2.1
    have hB_lt_T : B < T := hP.2.2.2.2.1
    have hB_dvd : B ∣ 2 ^ r := hP.2.2.2.2.2.1
    have hB_ge : (3 * (T : ℝ)) / (C : ℝ) ≤ (B : ℝ) := hP.2.2.2.2.2.2.1
    have hk_le_C : k ≤ C := hP.2.2.2.2.2.2.2.2.2.1
    have hCsub : (7 / 8 : ℝ) * (C : ℝ) < ((C + 1 - k : ℕ) : ℝ) := hP.2.2.2.2.2.2.2.2.2.2.1
    have hr_ge1 : 1 ≤ r := hP.2.2.2.2.2.2.2.2.2.2.2.1
    have hN_le : N ≤ 2 ^ r := hP.2.2.2.2.2.2.2.2.2.2.2.2.1
    have : Nonempty (Fin k → GF2 r) := ⟨fun _ => 0⟩
    have : Nonempty (Fin B → Fin (C + 1)) := ⟨fun _ => ⟨0, Nat.zero_lt_succ C⟩⟩
    refine ⟨(Fin k → GF2 r) × (Fin B → Fin (C + 1)), inferInstance, inferInstance,
      bucketCappingCase2Alg (N := N) (B := B) (C := C) (r := r) (k := k) hr_ge1 hN_le hB_ge1 hC_pos ε hε,
      ?_, ?_, ?_⟩
    · -- Privacy: exact `(ε, 0)`-user-level DP on ALL streams!
      have hfun : (fun σ : UserStream (Fin N) Bool =>
          ((bucketCappingCase2Alg (N := N) (B := B) (C := C) (r := r) (k := k) hr_ge1 hN_le hB_ge1 hC_pos ε hε).eval σ).toMeasure) =
          (fun σ => (bucketCappingMech ((uniformFintypePMF (Fin k → GF2 r)).map
            (polyHashEval hr_ge1 hN_le hB_ge1)) C hC_pos ε hε σ).toMeasure) := by
        funext σ; rw [bucketCappingCase2Alg_eval_eq]
      rw [hfun]
      exact bucketCappingMech_probPureDP _ C hC_pos ε hε
    · -- Utility: union bound over hash bucket-overflow (`≤ β/2`) + discrete Laplace noise (`≤ β/2`)!
      intro σ hlen h1
      rw [bucketCappingCase2Alg_eval_eq]
      unfold bucketCappingMech
      rw [PMF.bind_map]
      set Seed := Fin k → GF2 r
      set μS := uniformFintypePMF Seed
      set U₁ : Finset (Fin N) := ((σ.filter Prod.snd).map Prod.fst).toFinset
      have hU1_card : U₁.card ≤ T :=
        (List.toFinset_card_le _).trans (by rw [List.length_map]; exact (List.length_filter_le _ _).trans hlen)
      -- Define the no-overflow event `Good a`.
      let Good (a : Seed) : Prop :=
        ∀ b : Fin B, σ.countP (fun p => p.2 && decide (polyHashEval hr_ge1 hN_le hB_ge1 a p.1 = b)) ≤ C
      classical
      -- Step 1: On `Good a`, conditional noise tail is `≤ β / 2`.
      have hgood_tail : ∀ a : Seed, Good a →
          (discLapMech (fun τ => (bucketSum (C := C) (polyHashEval hr_ge1 hN_le hB_ge1 a) τ : ℤ))
              C hC_pos ε hε σ).toMeasure {y : ℤ | Δ < |(y : ℝ) - (binarySum σ : ℝ)|} ≤
            ENNReal.ofReal (β / 2) := by
        intro a ha
        have hsum : bucketSum (C := C) (polyHashEval hr_ge1 hN_le hB_ge1 a) σ = binarySum σ :=
          bucketSum_eq_binarySum_of_no_overflow _ σ ha
        unfold discLapMech
        dsimp only
        rw [hsum, pmf_map_toMeasure, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
        have hpre :
            ((fun z : ℤ => (binarySum σ : ℤ) + z) ⁻¹' {y : ℤ | Δ < |(y : ℝ) - (binarySum σ : ℝ)|}) =
              {z : ℤ | Δ < |(z : ℝ)|} := by
          ext z
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, Int.cast_add, Int.cast_natCast, add_sub_cancel_left]
        rw [hpre]
        refine (discLapPMF_real_tail_le (div_pos hε (Nat.cast_pos.mpr hC_pos)) hΔ_pos.le).trans ?_
        refine ENNReal.ofReal_le_ofReal ?_
        have hC_posR : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC_pos
        have hmul : Real.log (4 / β) ≤ (ε / (C : ℝ)) * Δ := by
          have h1 := (le_div_iff₀ hlog4β_pos).mp hC_le
          rw [div_mul_eq_mul_div, le_div_iff₀ hC_posR]
          linarith
        calc
          2 * Real.exp (-(ε / (C : ℝ)) * Δ)
            ≤ 2 * Real.exp (-Real.log (4 / β)) := by gcongr; linarith
          _ = 2 * (4 / β)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
          _ = β / 2 := by field_simp; ring
      -- Step 2: Hash overflow probability `Pr[¬ Good a] ≤ β / 2`.
      have hbad_hash :
          ∑ a : Seed, (if Good a then (0 : ℝ≥0∞) else μS a) ≤ ENNReal.ofReal (β / 2) := by
        have hper_b : ∀ b : Fin B,
            ((Finset.univ.filter (fun a : Seed =>
                C < (U₁.filter (fun u => polyHashEval hr_ge1 hN_le hB_ge1 a u = b)).card)).card : ℝ) ≤
              (β / (16 * (T : ℝ))) * (Fintype.card Seed : ℝ) := by
          intro b
          have hcard := polyHash_bucket_overflow_card_le (k := k) (C := C) hr_ge1 hN_le hB_ge1 hB_dvd U₁ b
          have hcardR :
              ((Finset.univ.filter (fun a : Seed =>
                  C < (U₁.filter (fun u => polyHashEval hr_ge1 hN_le hB_ge1 a u = b)).card)).card : ℝ) *
                ((B : ℝ) * ((C + 1 - k : ℕ) : ℝ)) ^ k ≤
              (U₁.card : ℝ) ^ k * (Fintype.card Seed : ℝ) := by
            have hcast :
                (((Finset.univ.filter (fun a : Seed =>
                    C < (U₁.filter (fun u => polyHashEval hr_ge1 hN_le hB_ge1 a u = b)).card)).card *
                    B ^ k * (C + 1 - k) ^ k : ℕ) : ℝ) ≤
                ((U₁.card ^ k * Fintype.card Seed : ℕ) : ℝ) := by exact_mod_cast hcard
            push_cast at hcast
            rw [mul_pow]; linarith
          have hC_posR : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC_pos
          have hB_posR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB_ge1
          have hden_pos : (0 : ℝ) < (B : ℝ) * ((C + 1 - k : ℕ) : ℝ) :=
            mul_pos hB_posR (lt_trans (by positivity) hCsub)
          have hratio : (U₁.card : ℝ) / ((B : ℝ) * ((C + 1 - k : ℕ) : ℝ)) ≤ 8 / 21 := by
            rw [div_le_iff₀ hden_pos]
            have hU1R : (U₁.card : ℝ) ≤ (T : ℝ) := by exact_mod_cast hU1_card
            have hBC : 3 * (T : ℝ) ≤ (B : ℝ) * (C : ℝ) := (div_le_iff₀ hC_posR).mp hB_ge
            have hmul : (B : ℝ) * ((7 / 8 : ℝ) * (C : ℝ)) ≤ (B : ℝ) * ((C + 1 - k : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_left hCsub.le hB_posR.le
            nlinarith
          set L : ℝ := Real.log (16 * (T : ℝ) / β)
          have hpow_le : (8 / 21 : ℝ) ^ k ≤ β / (16 * (T : ℝ)) := by
            have hkeq : k = 2 * ⌈L⌉₊ := rfl
            rw [hkeq, pow_mul]
            have h64 : ((8 / 21 : ℝ) ^ 2) ≤ Real.exp (-1) := by
              have he1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
              rw [Real.exp_neg, le_inv_comm₀ (by positivity) (Real.exp_pos 1)]
              norm_num; linarith
            calc
              ((8 / 21 : ℝ) ^ 2) ^ ⌈L⌉₊
                ≤ (Real.exp (-1)) ^ ⌈L⌉₊ := pow_le_pow_left₀ (by positivity) h64 _
              _ = Real.exp (-(⌈L⌉₊ : ℝ)) := by rw [← Real.exp_natCast_mul]; congr 1; ring
              _ ≤ Real.exp (-L) := Real.exp_le_exp.mpr (neg_le_neg (Nat.le_ceil L))
              _ = (16 * (T : ℝ) / β)⁻¹ := by
                  rw [Real.exp_neg, Real.exp_log]
                  have hTpos : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
                  positivity
              _ = β / (16 * (T : ℝ)) := inv_div _ _
          have hstep :
              ((Finset.univ.filter (fun a : Seed =>
                  C < (U₁.filter (fun u => polyHashEval hr_ge1 hN_le hB_ge1 a u = b)).card)).card : ℝ) ≤
                ((U₁.card : ℝ) / ((B : ℝ) * ((C + 1 - k : ℕ) : ℝ))) ^ k * (Fintype.card Seed : ℝ) := by
            rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hden_pos k)]
            exact hcardR
          have hfinal :
              ((U₁.card : ℝ) / ((B : ℝ) * ((C + 1 - k : ℕ) : ℝ))) ^ k ≤ β / (16 * (T : ℝ)) :=
            (pow_le_pow_left₀ (by positivity) hratio k).trans hpow_le
          exact hstep.trans (mul_le_mul_of_nonneg_right hfinal (Nat.cast_nonneg _))
        -- Union bound over all `b : Fin B`:
        have hbad_sub :
            Finset.univ.filter (fun a : Seed => ¬ Good a) ⊆
              Finset.univ.biUnion (fun b : Fin B =>
                Finset.univ.filter (fun a : Seed =>
                  C < (U₁.filter (fun u => polyHashEval hr_ge1 hN_le hB_ge1 a u = b)).card)) := by
          intro a ha
          have hnot : ¬ Good a := (Finset.mem_filter.mp ha).2
          dsimp only [Good] at hnot; push Not at hnot
          rcases hnot with ⟨b, hb⟩
          rw [countP_bucket_eq_card_filter_of_onePerUser _ h1 b] at hb
          exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hb⟩⟩
        have hcard_union :
            ((Finset.univ.filter (fun a : Seed => ¬ Good a)).card : ℝ) ≤
              (β / 2) * (Fintype.card Seed : ℝ) := by
          have h1u : (Finset.univ.filter (fun a : Seed => ¬ Good a)).card ≤
              ∑ b : Fin B, (Finset.univ.filter (fun a : Seed =>
                C < (U₁.filter (fun u => polyHashEval hr_ge1 hN_le hB_ge1 a u = b)).card)).card :=
            (Finset.card_le_card hbad_sub).trans Finset.card_biUnion_le
          have h1R : ((Finset.univ.filter (fun a : Seed => ¬ Good a)).card : ℝ) ≤
              ∑ b : Fin B, ((Finset.univ.filter (fun a : Seed =>
                C < (U₁.filter (fun u => polyHashEval hr_ge1 hN_le hB_ge1 a u = b)).card)).card : ℝ) := by
            exact_mod_cast h1u
          have h2R :
              ∑ b : Fin B, ((Finset.univ.filter (fun a : Seed =>
                  C < (U₁.filter (fun u => polyHashEval hr_ge1 hN_le hB_ge1 a u = b)).card)).card : ℝ) ≤
                (B : ℝ) * ((β / (16 * (T : ℝ))) * (Fintype.card Seed : ℝ)) := by
            calc
              _ ≤ ∑ _b : Fin B, (β / (16 * (T : ℝ))) * (Fintype.card Seed : ℝ) :=
                Finset.sum_le_sum fun b _ => hper_b b
              _ = (B : ℝ) * ((β / (16 * (T : ℝ))) * (Fintype.card Seed : ℝ)) := by
                simp [Finset.sum_const]
          have hBT : (B : ℝ) * (β / (16 * (T : ℝ))) ≤ β / 2 := by
            have hTR : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
            have hBR : (B : ℝ) ≤ (T : ℝ) := by exact_mod_cast hB_lt_T.le
            have h1 : (B : ℝ) * (β / (16 * (T : ℝ))) ≤ (T : ℝ) * (β / (16 * (T : ℝ))) :=
              mul_le_mul_of_nonneg_right hBR (by positivity)
            have h2 : (T : ℝ) * (β / (16 * (T : ℝ))) = β / 16 := by field_simp [hTR.ne']
            linarith
          calc
            ((Finset.univ.filter (fun a : Seed => ¬ Good a)).card : ℝ)
              ≤ (B : ℝ) * ((β / (16 * (T : ℝ))) * (Fintype.card Seed : ℝ)) := h1R.trans h2R
            _ = ((B : ℝ) * (β / (16 * (T : ℝ)))) * (Fintype.card Seed : ℝ) := by ring
            _ ≤ (β / 2) * (Fintype.card Seed : ℝ) :=
              mul_le_mul_of_nonneg_right hBT (Nat.cast_nonneg _)
        -- Rewrite the `ENNReal` sum over `μS = uniformOfFintype Seed`.
        have hSeed_pos : 0 < Fintype.card Seed := Fintype.card_pos
        have hsum_eq :
            ∑ a : Seed, (if Good a then (0 : ℝ≥0∞) else μS a) =
              ENNReal.ofReal (((Finset.univ.filter (fun a : Seed => ¬ Good a)).card : ℝ) /
                (Fintype.card Seed : ℝ)) := by
          have hite : ∀ a : Seed,
              (if Good a then (0 : ℝ≥0∞) else μS a) =
                if ¬ Good a then (Fintype.card Seed : ℝ≥0∞)⁻¹ else 0 := fun a => by
            by_cases h : Good a <;> simp [h, μS, uniformFintypePMF_apply]
          simp_rw [hite, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hSeed_pos), ENNReal.ofReal_natCast,
            ENNReal.ofReal_natCast, div_eq_mul_inv]
        rw [hsum_eq]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [div_le_iff₀ (by exact_mod_cast hSeed_pos : (0 : ℝ) < (Fintype.card Seed : ℝ))]
        exact hcard_union
      -- Step 3: Integrate over `a ~ μS`!
      let _ : MeasurableSpace Seed := ⊤
      have _ : DiscreteMeasurableSpace Seed := ⟨fun _ => trivial⟩
      rw [pmf_bind_toMeasure,
          Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,
          lintegral_pmf_toMeasure, tsum_fintype]
      have hsum_one : ∑ a : Seed, μS a = 1 := by
        simp only [μS, uniformFintypePMF_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
          (ENNReal.natCast_ne_top _)
      have htot :
          ∑ a : Seed,
              (discLapMech (fun τ => (bucketSum (C := C) (polyHashEval hr_ge1 hN_le hB_ge1 a) τ : ℤ))
                  C hC_pos ε hε σ).toMeasure {y : ℤ | Δ < |(y : ℝ) - (binarySum σ : ℝ)|} * μS a ≤
            ENNReal.ofReal β := by
        calc
          ∑ a : Seed,
              (discLapMech (fun τ => (bucketSum (C := C) (polyHashEval hr_ge1 hN_le hB_ge1 a) τ : ℤ))
                  C hC_pos ε hε σ).toMeasure {y : ℤ | Δ < |(y : ℝ) - (binarySum σ : ℝ)|} * μS a
            ≤ ∑ a : Seed, (ENNReal.ofReal (β / 2) * μS a + if Good a then 0 else μS a) := by
              refine Finset.sum_le_sum fun a _ => ?_
              by_cases ha : Good a
              · simp only [ha, ↓reduceIte, add_zero]
                exact mul_le_mul_of_nonneg_right (hgood_tail a ha) bot_le
              · simp only [ha, ↓reduceIte]
                exact le_trans (mul_le_of_le_one_left' prob_le_one) le_add_self
          _ = ENNReal.ofReal (β / 2) * (∑ a : Seed, μS a) +
                ∑ a : Seed, (if Good a then 0 else μS a) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          _ = ENNReal.ofReal (β / 2) + ∑ a : Seed, (if Good a then 0 else μS a) := by
              rw [hsum_one, mul_one]
          _ ≤ ENNReal.ofReal (β / 2) + ENNReal.ofReal (β / 2) := add_le_add le_rfl hbad_hash
          _ = ENNReal.ofReal β := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
      have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top htot
      rwa [ENNReal.toReal_ofReal hβ0.le] at htr
    · -- Total space bound: counters + polynomial hash seed!
      simp only [hcase, ↓reduceIte, MultiPassStreamingAlg.spaceBits]
      rw [Fintype.card_prod]
      have hprod_clog :
          Nat.clog 2 (Fintype.card (Fin k → GF2 r) * Fintype.card (Fin B → Fin (C + 1))) ≤
            Nat.clog 2 (Fintype.card (Fin k → GF2 r)) +
              Nat.clog 2 (Fintype.card (Fin B → Fin (C + 1))) := by
        refine (Nat.clog_le_iff_le_pow (by norm_num)).mpr ?_
        rw [pow_add]
        exact Nat.mul_le_mul (Nat.le_pow_clog (by norm_num) _) (Nat.le_pow_clog (by norm_num) _)
      have hseed := polyHash_seed_bits r k hr_ge1
      have hcnt := bucketCapping_state_space_bits B C
      omega

/-! #### 3.4 Proposition B.1(2) (End-to-End): Two-Array Pure `(ε, 0)`-DP Binary Median -/

/-- Compose two 1-pass streaming algorithms `A₀, A₁` in parallel into a single 1-pass Binary
Median streaming algorithm (`A₀` runs on negated bits, `A₁` on original bits, returning
`decide (n̂₀ < n̂₁)`). -/
noncomputable def parallelMedianAlg {N : ℕ} {S₀ S₁ : Type}
    [Fintype S₀] [Nonempty S₀] [Fintype S₁] [Nonempty S₁]
    (A₀ : MultiPassStreamingAlg (Fin N × Bool) S₀ ℤ 1)
    (A₁ : MultiPassStreamingAlg (Fin N × Bool) S₁ ℤ 1) :
    MultiPassStreamingAlg (Fin N × Bool) (S₀ × S₁) Bool 1 where
  init := A₀.init.bind fun s₀ => A₁.init.map fun s₁ => (s₀, s₁)
  step := fun r st rec =>
    (A₀.step r st.1 (rec.1, !rec.2)).bind fun s₀' =>
      (A₁.step r st.2 rec).map fun s₁' => (s₀', s₁')
  out := fun st =>
    ((A₀.out st.1).bind fun n₀ => (A₁.out st.2).map fun n₁ => (n₀, n₁)).map
      fun q => decide (q.1 < q.2)

lemma parallelMedianAlg_eval_eq {N : ℕ} {S₀ S₁ : Type}
    [Fintype S₀] [Nonempty S₀] [Fintype S₁] [Nonempty S₁]
    (A₀ : MultiPassStreamingAlg (Fin N × Bool) S₀ ℤ 1)
    (A₁ : MultiPassStreamingAlg (Fin N × Bool) S₁ ℤ 1)
    (σ : UserStream (Fin N) Bool) :
    (parallelMedianAlg A₀ A₁).eval σ =
      ((A₀.eval (σ.map fun p => (p.1, !p.2))).bind fun n₀ =>
        (A₁.eval σ).map fun n₁ => (n₀, n₁)).map fun q => decide (q.1 < q.2) := by
  let P := parallelMedianAlg A₀ A₁
  have hrun : ∀ (s₀ : S₀) (s₁ : S₁) (l : UserStream (Fin N) Bool),
      P.runPassFrom ⟨0, Nat.zero_lt_one⟩ (s₀, s₁) l =
        (A₀.runPassFrom ⟨0, Nat.zero_lt_one⟩ s₀ (l.map fun p => (p.1, !p.2))).bind fun t₀ =>
          (A₁.runPassFrom ⟨0, Nat.zero_lt_one⟩ s₁ l).map fun t₁ => (t₀, t₁) := by
    intro s₀ s₁ l
    induction l generalizing s₀ s₁ with
    | nil =>
      simp [MultiPassStreamingAlg.runPassFrom, PMF.map, PMF.pure_bind]
    | cons rec rest ih =>
      have hstep : P.step ⟨0, Nat.zero_lt_one⟩ (s₀, s₁) rec =
          (A₀.step ⟨0, Nat.zero_lt_one⟩ s₀ (rec.1, !rec.2)).bind fun s₀' =>
            (A₁.step ⟨0, Nat.zero_lt_one⟩ s₁ rec).map fun s₁' => (s₀', s₁') := rfl
      rw [MultiPassStreamingAlg.runPassFrom, hstep, List.map_cons,
          MultiPassStreamingAlg.runPassFrom, MultiPassStreamingAlg.runPassFrom,
          PMF.bind_bind, PMF.bind_bind]
      congr 1; funext s₀'
      rw [PMF.bind_map]
      have hinner :
          ((A₁.step ⟨0, Nat.zero_lt_one⟩ s₁ rec).bind
            (fun s₁' => P.runPassFrom ⟨0, Nat.zero_lt_one⟩ (s₀', s₁') rest)) =
          (A₀.runPassFrom ⟨0, Nat.zero_lt_one⟩ s₀' (rest.map fun p => (p.1, !p.2))).bind fun t₀ =>
            ((A₁.step ⟨0, Nat.zero_lt_one⟩ s₁ rec).bind fun s₁' =>
              A₁.runPassFrom ⟨0, Nat.zero_lt_one⟩ s₁' rest).map fun t₁ => (t₀, t₁) := by
        simp_rw [ih s₀']
        rw [PMF.bind_comm]
        congr 1; funext t₀
        rw [PMF.map_bind]
      exact hinner
  change (P.init.bind fun st => P.runPassFrom ⟨0, Nat.zero_lt_one⟩ st σ).bind P.out =
    (((A₀.init.bind fun s₀ => A₀.runPassFrom ⟨0, Nat.zero_lt_one⟩ s₀ (σ.map fun p => (p.1, !p.2))).bind A₀.out).bind
      fun n₀ =>
        ((A₁.init.bind fun s₁ => A₁.runPassFrom ⟨0, Nat.zero_lt_one⟩ s₁ σ).bind A₁.out).map
          fun n₁ => (n₀, n₁)).map fun q => decide (q.1 < q.2)
  have hinit : P.init = A₀.init.bind fun s₀ => A₁.init.map fun s₁ => (s₀, s₁) := rfl
  have hout : ∀ st : S₀ × S₁, P.out st =
      ((A₀.out st.1).bind fun n₀ => (A₁.out st.2).map fun n₁ => (n₀, n₁)).map
        fun q => decide (q.1 < q.2) := fun _ => rfl
  rw [hinit]
  calc
    ((A₀.init.bind fun s₀ => A₁.init.map fun s₁ => (s₀, s₁)).bind
        fun st => P.runPassFrom ⟨0, Nat.zero_lt_one⟩ st σ).bind P.out
      = A₀.init.bind fun s₀ => A₁.init.bind fun s₁ =>
          (P.runPassFrom ⟨0, Nat.zero_lt_one⟩ (s₀, s₁) σ).bind P.out := by
            rw [PMF.bind_bind, PMF.bind_bind]
            congr 1; funext s₀
            rw [PMF.bind_map]
            rfl
    _ = A₀.init.bind fun s₀ => A₁.init.bind fun s₁ =>
          (A₀.runPassFrom ⟨0, Nat.zero_lt_one⟩ s₀ (σ.map fun p => (p.1, !p.2))).bind fun t₀ =>
            (A₁.runPassFrom ⟨0, Nat.zero_lt_one⟩ s₁ σ).bind fun t₁ =>
              ((A₀.out t₀).bind fun n₀ => (A₁.out t₁).map fun n₁ => (n₀, n₁)).map
                fun q => decide (q.1 < q.2) := by
            congr 1; funext s₀; congr 1; funext s₁
            rw [hrun s₀ s₁ σ, PMF.bind_bind]
            congr 1; funext t₀
            rw [PMF.bind_map]
            rfl
    _ = A₀.init.bind fun s₀ =>
          (A₀.runPassFrom ⟨0, Nat.zero_lt_one⟩ s₀ (σ.map fun p => (p.1, !p.2))).bind fun t₀ =>
            (A₀.out t₀).bind fun n₀ =>
              A₁.init.bind fun s₁ =>
                (A₁.runPassFrom ⟨0, Nat.zero_lt_one⟩ s₁ σ).bind fun t₁ =>
                  (A₁.out t₁).map fun n₁ => decide (n₀ < n₁) := by
            congr 1; funext s₀
            rw [PMF.bind_comm]
            congr 1; funext t₀
            have hswap :
                (A₁.init.bind fun s₁ => (A₁.runPassFrom ⟨0, Nat.zero_lt_one⟩ s₁ σ).bind fun t₁ =>
                  ((A₀.out t₀).bind fun n₀ => (A₁.out t₁).map fun n₁ => (n₀, n₁)).map
                    fun q => decide (q.1 < q.2)) =
                (A₀.out t₀).bind fun n₀ => A₁.init.bind fun s₁ =>
                  (A₁.runPassFrom ⟨0, Nat.zero_lt_one⟩ s₁ σ).bind fun t₁ =>
                    (A₁.out t₁).map fun n₁ => decide (n₀ < n₁) := by
              have h1 : ∀ s₁,
                  ((A₁.runPassFrom ⟨0, Nat.zero_lt_one⟩ s₁ σ).bind fun t₁ =>
                    ((A₀.out t₀).bind fun n₀ => (A₁.out t₁).map fun n₁ => (n₀, n₁)).map
                      fun q => decide (q.1 < q.2)) =
                  (A₀.out t₀).bind fun n₀ =>
                    (A₁.runPassFrom ⟨0, Nat.zero_lt_one⟩ s₁ σ).bind fun t₁ =>
                      (A₁.out t₁).map fun n₁ => decide (n₀ < n₁) := fun s₁ => by
                have h2 : ∀ t₁,
                    (((A₀.out t₀).bind fun n₀ => (A₁.out t₁).map fun n₁ => (n₀, n₁)).map
                      fun q => decide (q.1 < q.2)) =
                    (A₀.out t₀).bind fun n₀ => (A₁.out t₁).map fun n₁ => decide (n₀ < n₁) := fun t₁ => by
                  rw [PMF.map_bind]
                  congr 1; funext n₀
                  rw [PMF.map_comp]; rfl
                simp_rw [h2]
                exact PMF.bind_comm _ _ _
              simp_rw [h1]
              exact PMF.bind_comm _ _ _
            exact hswap
    _ = (((A₀.init.bind fun s₀ => A₀.runPassFrom ⟨0, Nat.zero_lt_one⟩ s₀ (σ.map fun p => (p.1, !p.2))).bind A₀.out).bind
          fun n₀ =>
            ((A₁.init.bind fun s₁ => A₁.runPassFrom ⟨0, Nat.zero_lt_one⟩ s₁ σ).bind A₁.out).map
              fun n₁ => (n₀, n₁)).map fun q => decide (q.1 < q.2) := by
            rw [PMF.map_bind, PMF.bind_bind, PMF.bind_bind]
            congr 1; funext s₀
            rw [PMF.bind_bind]
            congr 1; funext t₀
            congr 1; funext n₀
            rw [PMF.map_comp, PMF.map_bind]
            congr 1; funext s₁
            rw [PMF.map_bind]
            rfl

/-- **Proposition B.1(2) (End-to-End 1-Pass Pure `(ε, 0)`-DP Two-Array Binary Median)**:
under `Δ ≥ 64 ln(4/β) ln(32 T / β) / ε`, there exists a genuine 1-pass finite-state streaming
algorithm `Alg : MultiPassStreamingAlg (Fin N × Bool) S Bool 1` satisfying:
1. Exact pure `(ε, 0)`-user-level DP (`ProbPureDP`) on ALL user-level streams;
2. Additive rank-error `≤ Δ` with failure probability `≤ β` on ALL `OnePerUser` streams of length `≤ T`;
3. Total space bound at most `2×` the Theorem 2 space bound at parameters `(ε/2, β/2)`. -/
theorem theorem2_binaryMedian_endToEnd {N T : ℕ} {ε β Δ : ℝ}
    (hT : 1 ≤ T) (hε : 0 < ε) (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (hΔ : 64 * Real.log (4 / β) * Real.log (32 * (T : ℝ) / β) / ε ≤ Δ) :
    ∃ (S : Type) (_ : Fintype S) (_ : Nonempty S) (Alg : MultiPassStreamingAlg (Fin N × Bool) S Bool 1),
      ProbPureDP (fun σ : UserStream (Fin N) Bool => (Alg.eval σ).toMeasure) UserAddRemoveAdj ε ∧
      (∀ σ : UserStream (Fin N) Bool, σ.length ≤ T → OnePerUser σ →
        ((Alg.eval σ).toMeasure {y : Bool | ¬ ValidBinaryMedian σ Δ y}).toReal ≤ β) ∧
      (if thm2_C (ε / 2) (β / 2) Δ > T then
        Alg.spaceBits ≤ 2 * Nat.clog 2 (T + 1)
       else
        Alg.spaceBits ≤
          2 * (thm2_B T (ε / 2) (β / 2) Δ * Nat.clog 2 (thm2_C (ε / 2) (β / 2) Δ + 1) +
            thm2_k T (β / 2) * thm2_r N T (ε / 2) (β / 2) Δ)) := by
  have hΔ' : 32 * Real.log (2 / (β / 2)) * Real.log (16 * (T : ℝ) / (β / 2)) / (ε / 2) ≤ Δ := by
    have h1 : (2 : ℝ) / (β / 2) = 4 / β := by ring
    have h2 : 16 * (T : ℝ) / (β / 2) = 32 * (T : ℝ) / β := by ring
    have h3 : 32 * Real.log (4 / β) * Real.log (32 * (T : ℝ) / β) / (ε / 2) =
        64 * Real.log (4 / β) * Real.log (32 * (T : ℝ) / β) / ε := by ring
    rw [h1, h2, h3]; exact hΔ
  obtain ⟨S₀, hF₀, hN₀, A₀, hDP₀, hUtil₀, hSp₀⟩ :=
    theorem2_bucketCapping_endToEnd (N := N) hT (half_pos hε) (half_pos hβ0) (by linarith) hΔ'
  refine ⟨S₀ × S₀, inferInstance, inferInstance, parallelMedianAlg A₀ A₀, ?_, ?_, ?_⟩
  · -- Privacy via parallel `(ε/2) + (ε/2) = ε` composition + post-processing!
    refine ⟨fun _ => inferInstance, hε.le, ?_⟩
    let P₀ : UserStream (Fin N) Bool → PMF ℤ := fun σ => A₀.eval (σ.map fun p => (p.1, !p.2))
    let P₁ : UserStream (Fin N) Bool → PMF ℤ := fun σ => A₀.eval σ
    have hP₀ : PureDP (fun σ => (P₀ σ).toMeasure) UserAddRemoveAdj (ε / 2) := by
      intro σ σ' hadj E hE
      exact hDP₀.2.2 _ _ (userAddRemoveAdj_map_not hadj) E hE
    have hP₁ : PureDP (fun σ => (P₁ σ).toMeasure) UserAddRemoveAdj (ε / 2) := hDP₀.2.2
    have hjoint :
        PureDP (fun σ => ((P₀ σ).bind fun n₀ => (P₁ σ).map fun n₁ => (n₀, n₁)).toMeasure)
          UserAddRemoveAdj (ε / 2 + ε / 2) := by
      have hprod := PureDP.prod_comp hP₀ hP₁
      have hEq : ∀ σ, ((P₀ σ).bind fun n₀ => (P₁ σ).map fun n₁ => (n₀, n₁)).toMeasure =
          (P₀ σ).toMeasure.prod (P₁ σ).toMeasure := by
        intro σ
        ext E hE
        rw [Measure.prod_apply hE, PMF.toMeasure_apply _ hE, lintegral_pmf_toMeasure]
        have hbind :
            ∑' q : ℤ × ℤ, E.indicator (⇑((P₀ σ).bind fun n₀ => (P₁ σ).map fun n₁ => (n₀, n₁))) q =
            ∑' n₀ : ℤ, ∑' n₁ : ℤ, E.indicator (fun q => P₀ σ q.1 * P₁ σ q.2) (n₀, n₁) := by
          rw [tsum_prod']
          refine tsum_congr fun n₀ => tsum_congr fun n₁ => ?_
          by_cases hmem : (n₀, n₁) ∈ E
          · simp only [Set.indicator_of_mem hmem, PMF.bind_apply, PMF.map_apply]
            rw [tsum_eq_single n₀]
            · rw [tsum_eq_single n₁]
              · simp
              · intro b hb; simp [hb.symm]
            · intro a ha
              rw [tsum_eq_zero_iff.mpr (fun b => by
                have hne : (n₀, n₁) ≠ (a, b) := fun h => ha (Prod.mk.inj h).1.symm
                simp [hne]), mul_zero]
          · simp [Set.indicator_of_notMem hmem]
        rw [hbind]
        refine tsum_congr fun n₀ => ?_
        rw [PMF.toMeasure_apply _ (measurable_prodMk_left hE), mul_comm, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun n₁ => ?_
        by_cases hmem : (n₀, n₁) ∈ E
        · rw [Set.indicator_of_mem hmem,
              Set.indicator_of_mem (show n₁ ∈ Prod.mk n₀ ⁻¹' E from hmem)]
        · rw [Set.indicator_of_notMem hmem,
              Set.indicator_of_notMem (show n₁ ∉ Prod.mk n₀ ⁻¹' E from hmem), mul_zero]
      simpa only [hEq] using hprod
    intro σ σ' hadj E hE
    dsimp only
    rw [parallelMedianAlg_eval_eq, parallelMedianAlg_eval_eq,
        pmf_map_toMeasure_general _ Measurable.of_discrete,
        pmf_map_toMeasure_general _ Measurable.of_discrete]
    have hstep := hjoint.postprocess_map (f := fun q : ℤ × ℤ => decide (q.1 < q.2))
      Measurable.of_discrete σ σ' hadj E hE
    simpa only [add_halves] using hstep
  · -- End-to-end `(1 - β)` rank-error utility!
    intro σ hlen h1
    rw [parallelMedianAlg_eval_eq]
    have hlen_neg : (σ.map fun p => (p.1, !p.2)).length ≤ T := by simp [hlen]
    have h1_neg : OnePerUser (σ.map fun p => (p.1, !p.2)) := by
      unfold OnePerUser at *
      have hcomp : (Prod.fst ∘ fun p : Fin N × Bool => (p.1, !p.2)) = Prod.fst := rfl
      rw [List.map_map, hcomp]
      exact h1
    have hbin_neg : binarySum (σ.map fun p => (p.1, !p.2)) = σ.countP (fun p => !p.2) := by
      unfold binarySum; rw [List.countP_map]; rfl
    have hu0 := hUtil₀ (σ.map fun p => (p.1, !p.2)) hlen_neg h1_neg
    rw [hbin_neg] at hu0
    have hu1 := hUtil₀ σ hlen h1
    have hu0_enn : (A₀.eval (σ.map fun p => (p.1, !p.2))).toMeasure
        {y : ℤ | Δ < |(y : ℝ) - (σ.countP (fun p => !p.2) : ℝ)|} ≤ ENNReal.ofReal (β / 2) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal hu0
    have hu1_enn : (A₀.eval σ).toMeasure
        {y : ℤ | Δ < |(y : ℝ) - (binarySum σ : ℝ)|} ≤ ENNReal.ofReal (β / 2) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal hu1
    rw [pmf_map_toMeasure_general _ Measurable.of_discrete,
        Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
        pmf_bind_toMeasure,
        Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,
        lintegral_pmf_toMeasure]
    have htot :
        ∑' n₀ : ℤ,
            ((A₀.eval σ).map fun n₁ => (n₀, n₁)).toMeasure
                ((fun q : ℤ × ℤ => decide (q.1 < q.2)) ⁻¹' {y | ¬ ValidBinaryMedian σ Δ y}) *
              (A₀.eval (σ.map fun p => (p.1, !p.2))) n₀ ≤ ENNReal.ofReal β := by
      calc
        _ ≤ ∑' n₀ : ℤ,
              (ENNReal.ofReal (β / 2) * (A₀.eval (σ.map fun p => (p.1, !p.2))) n₀ +
                if |(n₀ : ℝ) - (σ.countP (fun p => !p.2) : ℝ)| ≤ Δ then 0
                else (A₀.eval (σ.map fun p => (p.1, !p.2))) n₀) := by
          refine tsum_le_tsum fun n₀ => ?_
          by_cases h0 : |(n₀ : ℝ) - (σ.countP (fun p => !p.2) : ℝ)| ≤ Δ
          · simp only [h0, ↓reduceIte, add_zero]
            refine mul_le_mul_of_nonneg_right ?_ bot_le
            rw [pmf_map_toMeasure_general _ Measurable.of_discrete,
                Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
            have hsub :
                ((fun n₁ : ℤ => (n₀, n₁)) ⁻¹'
                  ((fun q : ℤ × ℤ => decide (q.1 < q.2)) ⁻¹' {y | ¬ ValidBinaryMedian σ Δ y})) ⊆
                {n₁ : ℤ | Δ < |(n₁ : ℝ) - (binarySum σ : ℝ)|} := by
              intro n₁ hn₁
              simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hn₁ ⊢
              by_contra hle
              exact hn₁ (twoArrayMedian_rank_error σ h0 (not_lt.mp hle))
            exact (measure_mono hsub).trans hu1_enn
          · simp only [h0, ↓reduceIte]
            exact le_trans (mul_le_of_le_one_left' prob_le_one) le_add_self
        _ = ENNReal.ofReal (β / 2) +
              ∑' n₀ : ℤ,
                (if |(n₀ : ℝ) - (σ.countP (fun p => !p.2) : ℝ)| ≤ Δ then 0
                else (A₀.eval (σ.map fun p => (p.1, !p.2))) n₀) := by
          rw [tsum_add, ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
        _ ≤ ENNReal.ofReal (β / 2) + ENNReal.ofReal (β / 2) := by
          refine add_le_add le_rfl ?_
          have hrew :
              (∑' n₀ : ℤ, if |(n₀ : ℝ) - (σ.countP (fun p => !p.2) : ℝ)| ≤ Δ then (0 : ℝ≥0∞)
                else (A₀.eval (σ.map fun p => (p.1, !p.2))) n₀) =
              (A₀.eval (σ.map fun p => (p.1, !p.2))).toMeasure
                {y : ℤ | Δ < |(y : ℝ) - (σ.countP (fun p => !p.2) : ℝ)|} := by
            rw [PMF.toMeasure_apply _ MeasurableSet.of_discrete]
            refine tsum_congr fun n₀ => ?_
            by_cases h0 : |(n₀ : ℝ) - (σ.countP (fun p => !p.2) : ℝ)| ≤ Δ
            · have hnot : ¬ (Δ < |(n₀ : ℝ) - (σ.countP (fun p => !p.2) : ℝ)|) := not_lt.mpr h0
              simp [h0, Set.indicator, hnot]
            · have hlt : Δ < |(n₀ : ℝ) - (σ.countP (fun p => !p.2) : ℝ)| := lt_of_not_ge h0
              simp [h0, Set.indicator, hlt]
          rw [hrew]; exact hu0_enn
        _ = ENNReal.ofReal β := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top htot
    rwa [ENNReal.toReal_ofReal hβ0.le] at htr
  · -- Total space bound: `clog 2 (|S₀| * |S₀|) ≤ 2 * A₀.spaceBits`!
    have hsp2 : (parallelMedianAlg A₀ A₀).spaceBits ≤ 2 * A₀.spaceBits := by
      unfold MultiPassStreamingAlg.spaceBits
      rw [Fintype.card_prod]
      refine (Nat.clog_le_iff_le_pow (by norm_num)).mpr ?_
      rw [two_mul, pow_add]
      exact Nat.mul_le_mul (Nat.le_pow_clog (by norm_num) _) (Nat.le_pow_clog (by norm_num) _)
    split_ifs at hSp₀ ⊢ <;> omega

end Theorem2BucketCapping

/-! ### Section 4: Theorem 3 — The 1-Lipschitz Star-Graph Lemma for Boyer–Moore & DP Majority -/

section Theorem3BoyerMoore

/-- Canonical Boyer–Moore star-tree state space `S_d = {0} ∪ ([d] × ℤ_{>0})`, where `ray c k`
represents `(c, k + 1)` (eliminating duplicate `(c, 0) ≡ 0` encodings). -/
inductive BMState (d : ℕ)
  | hub
  | ray (c : Fin d) (k : ℕ)
  deriving DecidableEq

namespace BMState

variable {d : ℕ}

/-- Counter value of a Boyer–Moore state (`0` at `hub`, `k + 1` at `ray c k`). -/
def count : BMState d → ℕ
  | .hub => 0
  | .ray _ k => k + 1

/-- Current candidate item (`none` at `hub`, `some c` at `ray c k`). -/
def cand : BMState d → Option (Fin d)
  | .hub => none
  | .ray c _ => some c

/-- Shortest-path metric `d_star` on the Boyer–Moore star tree (Section 4):
* `d_star((c, v₁), (c, v₂)) = |v₁ - v₂|`,
* `d_star((c₁, v₁), (c₂, v₂)) = v₁ + v₂` for `c₁ ≠ c₂`,
* `d_star(0, (c, v)) = v`. -/
def dStar : BMState d → BMState d → ℕ
  | .hub, .hub => 0
  | .hub, .ray _ k => k + 1
  | .ray _ k, .hub => k + 1
  | .ray c₁ k₁, .ray c₂ k₂ =>
      if c₁ = c₂ then Int.natAbs ((k₁ : ℤ) - (k₂ : ℤ)) else (k₁ + 1) + (k₂ + 1)

@[simp]
lemma dStar_self (s : BMState d) : dStar s s = 0 := by
  cases s with
  | hub => rfl
  | ray c k => simp [dStar]

lemma dStar_comm (s₁ s₂ : BMState d) : dStar s₁ s₂ = dStar s₂ s₁ := by
  cases s₁ with
  | hub => cases s₂ <;> rfl
  | ray c₁ k₁ =>
    cases s₂ with
    | hub => rfl
    | ray c₂ k₂ =>
      by_cases h : c₁ = c₂
      · subst h; simp only [dStar, ↓reduceIte]; omega
      · have h' : c₂ ≠ c₁ := Ne.symm h
        simp only [dStar, h, h', ↓reduceIte]; omega

lemma dStar_eq_zero {s₁ s₂ : BMState d} : dStar s₁ s₂ = 0 ↔ s₁ = s₂ := by
  constructor
  · intro h
    cases s₁ with
    | hub => cases s₂ with
      | hub => rfl
      | ray c k => simp [dStar] at h
    | ray c₁ k₁ => cases s₂ with
      | hub => simp [dStar] at h
      | ray c₂ k₂ =>
        by_cases hc : c₁ = c₂
        · subst hc
          simp only [dStar, ↓reduceIte] at h
          have hk : k₁ = k₂ := by omega
          subst hk; rfl
        · simp only [dStar, hc, ↓reduceIte] at h; omega
  · rintro rfl; exact dStar_self s₁

theorem dStar_triangle (s₁ s₂ s₃ : BMState d) : dStar s₁ s₃ ≤ dStar s₁ s₂ + dStar s₂ s₃ := by
  cases s₁ with
  | hub =>
    cases s₂ with
    | hub => simp [dStar]
    | ray c₂ k₂ =>
      cases s₃ with
      | hub => simp [dStar]
      | ray c₃ k₃ =>
        by_cases h : c₂ = c₃ <;> simp [dStar, h] <;> omega
  | ray c₁ k₁ =>
    cases s₂ with
    | hub =>
      cases s₃ with
      | hub => simp [dStar]
      | ray c₃ k₃ =>
        by_cases h : c₁ = c₃
        · simp [dStar, h]; omega
        · simp [dStar, h]
    | ray c₂ k₂ =>
      cases s₃ with
      | hub =>
        by_cases h : c₁ = c₂ <;> simp [dStar, h] <;> omega
      | ray c₃ k₃ =>
        by_cases h12 : c₁ = c₂ <;> by_cases h23 : c₂ = c₃ <;> by_cases h13 : c₁ = c₃
        · subst h12; subst h23; simp [dStar]; omega
        · exfalso; exact h13 (h12.trans h23)
        · subst h12; simp [dStar, h23]; omega
        · subst h12; simp [dStar, h23]; omega
        · subst h23; simp [dStar, h12]; omega
        · subst h23; simp [dStar, h12]; omega
        · subst h13; simp [dStar, h12, Ne.symm h12]; omega
        · simp [dStar, h12, h23, h13]; omega

/-- Single-item Boyer–Moore transition `update(s, x)`: step distance `1` outward along ray `x`
(from `hub` or ray `x`), and step distance `1` inward toward `hub` from any ray `c ≠ x`. -/
def update (s : BMState d) (x : Fin d) : BMState d :=
  match s with
  | .hub => .ray x 0
  | .ray c k =>
      if c = x then .ray c (k + 1)
      else match k with
        | 0 => .hub
        | k' + 1 => .ray c k'

/-- Every single-item Boyer–Moore step moves distance exactly `1` in `d_star`. -/
theorem dStar_update_self (s : BMState d) (x : Fin d) : dStar (update s x) s = 1 := by
  cases s with
  | hub => simp [update, dStar]
  | ray c k =>
    by_cases h : c = x
    · subst h; simp [update, dStar]
    · cases k with
      | zero => simp [update, h, dStar]
      | succ k' => simp [update, h, dStar]

/-- **Theorem 3, Part (1) (1-Lipschitz Star-Graph Lemma)**: for ALL `s₁, s₂ ∈ BMState d` and ALL
items `x ∈ Fin d`, `d_star(update(s₁, x), update(s₂, x)) ≤ d_star(s₁, s₂)`. -/
theorem update_one_lipschitz (s₁ s₂ : BMState d) (x : Fin d) :
    dStar (update s₁ x) (update s₂ x) ≤ dStar s₁ s₂ := by
  cases s₁ with
  | hub =>
    cases s₂ with
    | hub => simp [update, dStar]
    | ray c₂ k₂ =>
      by_cases h2 : c₂ = x
      · subst h2; simp [update, dStar]; omega
      · cases k₂ with
        | zero => simp [update, h2, dStar]
        | succ k₂' => simp [update, h2, Ne.symm h2, dStar]; omega
  | ray c₁ k₁ =>
    cases s₂ with
    | hub =>
      by_cases h1 : c₁ = x
      · subst h1; simp [update, dStar]; omega
      · cases k₁ with
        | zero => simp [update, h1, dStar]
        | succ k₁' => simp [update, h1, dStar]
    | ray c₂ k₂ =>
      by_cases h1 : c₁ = x <;> by_cases h2 : c₂ = x
      · subst h1; subst h2; simp [update, dStar]
      · subst h1
        cases k₂ with
        | zero => simp [update, h2, Ne.symm h2, dStar]
        | succ k₂' => simp [update, h2, Ne.symm h2, dStar]; omega
      · subst h2
        cases k₁ with
        | zero => simp [update, h1, dStar]
        | succ k₁' => simp [update, h1, dStar]; omega
      · cases k₁ with
        | zero =>
          cases k₂ with
          | zero => simp [update, h1, h2, dStar]
          | succ k₂' =>
            by_cases h12 : c₁ = c₂
            · subst h12; simp [update, h1, dStar]; omega
            · simp [update, h1, h2, h12, dStar]; omega
        | succ k₁' =>
          cases k₂ with
          | zero =>
            by_cases h12 : c₁ = c₂
            · subst h12; simp [update, h1, dStar]; omega
            · simp [update, h1, h2, h12, dStar]
          | succ k₂' =>
            by_cases h12 : c₁ = c₂
            · subst h12; simp [update, h1, dStar]
            · simp [update, h1, h2, h12, dStar]; omega

/-- Run Boyer–Moore from starting state `s` over stream `σ`. -/
def runFrom (s : BMState d) (σ : EventStream (Fin d)) : BMState d :=
  σ.foldl update s

/-- Run Boyer–Moore from `hub` over stream `σ`. -/
def run (σ : EventStream (Fin d)) : BMState d :=
  runFrom .hub σ

lemma runFrom_append (s : BMState d) (σ₁ σ₂ : EventStream (Fin d)) :
    runFrom s (σ₁ ++ σ₂) = runFrom (runFrom s σ₁) σ₂ :=
  List.foldl_append

/-- Iterated 1-Lipschitzness over any common suffix `r`. -/
theorem runFrom_one_lipschitz (s₁ s₂ : BMState d) (r : EventStream (Fin d)) :
    dStar (runFrom s₁ r) (runFrom s₂ r) ≤ dStar s₁ s₂ := by
  induction r generalizing s₁ s₂ with
  | nil => exact le_rfl
  | cons x rest ih =>
    exact (ih (update s₁ x) (update s₂ x)).trans (update_one_lipschitz s₁ s₂ x)

/-- **Theorem 3, Part (2a) (Global Sensitivity under Substitution)**:
for EVERY event-level substitution-adjacent pair `σ ~_subst σ'`, `d_star(BM(σ), BM(σ')) ≤ 2`. -/
theorem run_sensitivity_subst {σ σ' : EventStream (Fin d)} (h : EventSubstAdj σ σ') :
    dStar (run σ) (run σ') ≤ 2 := by
  rcases h with ⟨hlen, t, ht⟩
  by_cases hlt : t < σ.length
  · have hlt' : t < σ'.length := by omega
    have htake : σ.take t = σ'.take t := by
      refine List.ext_getElem (by simp; omega) fun i hi₁ hi₂ => ?_
      have hi_lt : i < t := by simp at hi₁; omega
      have hget := ht i (by omega)
      have h1 : σ[i]? = some (σ.take t)[i] := by simp [List.getElem?_eq_getElem (by omega : i < σ.length)]
      have h2 : σ'[i]? = some (σ'.take t)[i] := by simp [List.getElem?_eq_getElem (by omega : i < σ'.length)]
      exact Option.some.inj (h1.symm.trans (hget.trans h2))
    have hdrop : σ.drop (t + 1) = σ'.drop (t + 1) := by
      refine List.ext_getElem (by simp; omega) fun i hi₁ hi₂ => ?_
      have hget := ht (t + 1 + i) (by omega)
      have h1 : σ[t + 1 + i]? = some (σ.drop (t + 1))[i] := by
        simp [List.getElem?_eq_getElem (by simp at hi₁; omega : t + 1 + i < σ.length)]
      have h2 : σ'[t + 1 + i]? = some (σ'.drop (t + 1))[i] := by
        simp [List.getElem?_eq_getElem (by simp at hi₂; omega : t + 1 + i < σ'.length)]
      exact Option.some.inj (h1.symm.trans (hget.trans h2))
    have hdecomp : σ = σ.take t ++ [σ[t]] ++ σ.drop (t + 1) := by
      have h1 := (List.take_append_drop t σ).symm
      have h2 : σ.drop t = σ[t] :: σ.drop (t + 1) := List.drop_eq_getElem_cons hlt
      rw [h2] at h1
      simpa only [List.append_assoc, List.singleton_append] using h1
    have hdecomp' : σ' = σ'.take t ++ [σ'[t]] ++ σ'.drop (t + 1) := by
      have h1 := (List.take_append_drop t σ').symm
      have h2 : σ'.drop t = σ'[t] :: σ'.drop (t + 1) := List.drop_eq_getElem_cons hlt'
      rw [h2] at h1
      simpa only [List.append_assoc, List.singleton_append] using h1
    rw [hdecomp, hdecomp', htake, hdrop]
    unfold run
    rw [runFrom_append, runFrom_append, runFrom_append, runFrom_append]
    let s := runFrom .hub (σ'.take t)
    have hstep1 : runFrom s [σ[t]] = update s σ[t] := rfl
    have hstep2 : runFrom s [σ'[t]] = update s σ'[t] := rfl
    rw [hstep1, hstep2]
    calc
      dStar (runFrom (update s σ[t]) (σ'.drop (t + 1)))
            (runFrom (update s σ'[t]) (σ'.drop (t + 1)))
        ≤ dStar (update s σ[t]) (update s σ'[t]) := runFrom_one_lipschitz _ _ _
      _ ≤ dStar (update s σ[t]) s + dStar s (update s σ'[t]) := dStar_triangle _ _ _
      _ = dStar (update s σ[t]) s + dStar (update s σ'[t]) s := by rw [dStar_comm s]
      _ = 1 + 1 := by rw [dStar_update_self, dStar_update_self]
      _ = 2 := rfl
  · -- `t ≥ σ.length`, so `σ = σ'`
    have hEq : σ = σ' := by
      refine List.ext_getElem hlen fun i hi₁ hi₂ => ?_
      have hget := ht i (by omega)
      rw [List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂] at hget
      exact Option.some.inj hget
    rw [hEq, dStar_self]; omega

/-- **Theorem 3, Part (2b) (Global Sensitivity under Add/Remove)**:
for EVERY event-level add/remove-adjacent pair `σ ~_AR σ'`, `d_star(BM(σ), BM(σ')) ≤ 1`. -/
theorem run_sensitivity_addRemove {σ σ' : EventStream (Fin d)} (h : EventAddRemoveAdj σ σ') :
    dStar (run σ) (run σ') ≤ 1 := by
  have hins : ∀ (l r : List (Fin d)) (x : Fin d),
      dStar (run (l ++ [x] ++ r)) (run (l ++ r)) ≤ 1 := by
    intro l r x
    unfold run
    rw [runFrom_append, runFrom_append, runFrom_append]
    let s := runFrom .hub l
    change dStar (runFrom (update s x) r) (runFrom s r) ≤ 1
    exact (runFrom_one_lipschitz _ _ _).trans_eq (dStar_update_self s x)
  rcases h with rfl | ⟨l, r, x, rfl, rfl⟩ | ⟨l, r, x, rfl, rfl⟩
  · simp
  · exact hins l r x
  · rw [dStar_comm]; exact hins l r x

/-- **Theorem 3, Part (2c) (Global Sensitivity under Full Mixed Event-Level Adjacency)**:
for EVERY event-level adjacent pair `σ ~_E σ'` (either substitution or add/remove, on variable-length
streams), `d_star(BM(σ), BM(σ')) ≤ 2`. -/
theorem run_sensitivity_eventAdj {σ σ' : EventStream (Fin d)} (h : EventAdj σ σ') :
    dStar (run σ) (run σ') ≤ 2 :=
  h.elim run_sensitivity_subst (fun hAR => (run_sensitivity_addRemove hAR).trans (by norm_num))

/-- Reachability invariant: every single-item update increases `count` by at most `1`. -/
lemma update_count_le (s : BMState d) (x : Fin d) : (update s x).count ≤ s.count + 1 := by
  cases s with
  | hub => simp [update, count]
  | ray c k =>
    by_cases h : c = x
    · subst h; simp [update, count]
    · cases k with
      | zero => simp [update, h, count]
      | succ k' => simp [update, h, count]

/-- Reachability invariant: running Boyer–Moore from state `s` over stream `σ` keeps
`count ≤ s.count + σ.length`. -/
lemma runFrom_count_le (s : BMState d) (σ : EventStream (Fin d)) :
    (runFrom s σ).count ≤ s.count + σ.length := by
  induction σ generalizing s with
  | nil => simp [runFrom]
  | cons x rest ih =>
    have h1 := ih (update s x)
    have h2 := update_count_le s x
    simp only [List.length_cons]
    exact h1.trans (by omega)

/-- Reachability invariant: for every stream `σ`, `(BMState.run σ).count ≤ σ.length`. -/
theorem run_count_le_length (σ : EventStream (Fin d)) : (run σ).count ≤ σ.length := by
  simpa [run, count] using runFrom_count_le (.hub : BMState d) σ

/-- Signed potential `φ_{i*}(s) = +count(s)` if `cand(s) = some i*`, else `-count(s)`. -/
def potential (iStar : Fin d) (s : BMState d) : ℤ :=
  if s.cand = some iStar then (s.count : ℤ) else -(s.count : ℤ)

lemma potential_update_ge (iStar : Fin d) (s : BMState d) (x : Fin d) :
    potential iStar s + (if x = iStar then 1 else -1) ≤ potential iStar (update s x) := by
  cases s with
  | hub =>
    by_cases hx : x = iStar
    · subst hx; simp [potential, update, cand, count]
    · simp [potential, update, cand, count, hx]
  | ray c k =>
    by_cases hc : c = iStar <;> by_cases hx : x = iStar
    · subst hc; subst hx; simp [potential, update, cand, count]
    · subst hc
      have hne : c ≠ x := Ne.symm hx
      cases k with
      | zero => simp [potential, update, hne, hx, cand, count]
      | succ k' => simp [potential, update, hne, hx, cand, count]
    · subst hx
      cases k with
      | zero => simp [potential, update, hc, cand, count]
      | succ k' => simp [potential, update, hc, cand, count]
    · by_cases hcx : c = x
      · subst hcx; simp [potential, update, hc, cand, count]
      · cases k with
        | zero => simp [potential, update, hc, hcx, hx, cand, count]
        | succ k' => simp [potential, update, hc, hcx, hx, cand, count]; omega

lemma potential_runFrom_ge (iStar : Fin d) (s : BMState d) (σ : EventStream (Fin d)) :
    potential iStar s + 2 * (σ.count iStar : ℤ) - (σ.length : ℤ) ≤
      potential iStar (runFrom s σ) := by
  induction σ generalizing s with
  | nil => simp [runFrom]
  | cons x rest ih =>
    have hrun : runFrom s (x :: rest) = runFrom (update s x) rest := rfl
    rw [hrun, List.count_cons, List.length_cons]
    have hstep := potential_update_ge iStar s x
    have hrest := ih (update s x)
    by_cases hx : x = iStar
    · subst hx
      simp only [beq_self_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_one] at hstep hrest ⊢
      linarith
    · have hbeq : (x == iStar) = false := beq_false_of_ne hx
      simp only [hbeq, hx, ↓reduceIte, Bool.false_eq_true, Nat.cast_add, Nat.cast_one, add_zero] at hstep hrest ⊢
      linarith

/-- **Boyer–Moore Majority Counter Invariant**: whenever `2 * count(σ, i*) > |σ|`, Boyer–Moore
terminates on ray `i*` with counter value `v ≥ 2 * count(σ, i*) - |σ|`. -/
theorem run_majority_invariant (iStar : Fin d) (σ : EventStream (Fin d))
    (hmaj : σ.length < 2 * σ.count iStar) :
    (run σ).cand = some iStar ∧ 2 * σ.count iStar - σ.length ≤ (run σ).count := by
  have hpot := potential_runFrom_ge iStar .hub σ
  have hhub : potential iStar (.hub : BMState d) = 0 := by simp [potential, cand, count]
  rw [hhub, zero_add] at hpot
  change 2 * (σ.count iStar : ℤ) - (σ.length : ℤ) ≤ potential iStar (run σ) at hpot
  have hpos : (0 : ℤ) < 2 * (σ.count iStar : ℤ) - (σ.length : ℤ) := by omega
  have hcand : (run σ).cand = some iStar := by
    by_contra hne
    simp only [potential, hne, ↓reduceIte] at hpot
    omega
  refine ⟨hcand, ?_⟩
  simp only [potential, hcand, ↓reduceIte] at hpot
  omega

/-- Exact state-space bit bound for Boyer–Moore on streams of length at most `T`:
at most `1 + d * T` reachable states (or `d * (T + 1)` with `(c, v)` encoding), fitting in
`⌈log₂ d⌉ + ⌈log₂(T + 1)⌉` bits. -/
theorem bm_space_bits (d T : ℕ) :
    Nat.clog 2 (Fintype.card (Fin d × Fin (T + 1))) ≤ Nat.clog 2 d + Nat.clog 2 (T + 1) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  refine (Nat.clog_le_iff_le_pow (by norm_num)).mpr ?_
  rw [pow_add]
  exact Nat.mul_le_mul (Nat.le_pow_clog (by norm_num) d) (Nat.le_pow_clog (by norm_num) (T + 1))

/-! #### 4.1 Helper: One-Sided Tail of `DPTheory.discLapPMF` -/

/-- Exact one-sided upper tail of the Discrete Laplace distribution `discLapPMF α`:
for every `m ≥ 1` and `α > 0`, `Pr_{Z ~ discLapPMF α}[Z ≥ m] ≤ exp (-α * m)`. -/
theorem discLapPMF_oneSided_tail_le {α : ℝ} (hα : 0 < α) {m : ℕ} (hm : 1 ≤ m) :
    (discLapPMF α hα).toMeasure {z : ℤ | (m : ℤ) ≤ z} ≤
      ENNReal.ofReal (Real.exp (-α * (m : ℝ))) := by
  have hsymm :
      (discLapPMF α hα).toMeasure {z : ℤ | (m : ℤ) ≤ z} =
        (discLapPMF α hα).toMeasure {z : ℤ | z ≤ -(m : ℤ)} := by
    rw [PMF.toMeasure_apply _ MeasurableSet.of_discrete,
        PMF.toMeasure_apply _ MeasurableSet.of_discrete]
    rw [← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun z => ?_
    change ({k : ℤ | (m : ℤ) ≤ k}).indicator (⇑(discLapPMF α hα)) (-z) =
      ({k : ℤ | k ≤ -(m : ℤ)}).indicator (⇑(discLapPMF α hα)) z
    have hiff : (m : ℤ) ≤ -z ↔ z ≤ -(m : ℤ) := by omega
    by_cases hz : z ≤ -(m : ℤ)
    · rw [Set.indicator_of_mem (show (-z) ∈ {k : ℤ | (m : ℤ) ≤ k} from hiff.mpr hz),
          Set.indicator_of_mem (show z ∈ {k : ℤ | k ≤ -(m : ℤ)} from hz),
          discLapPMF_neg]
    · rw [Set.indicator_of_notMem (show (-z) ∉ {k : ℤ | (m : ℤ) ≤ k} from fun h => hz (hiff.mp h)),
          Set.indicator_of_notMem (show z ∉ {k : ℤ | k ≤ -(m : ℤ)} from hz)]
  have hdisj : Disjoint ({z : ℤ | (m : ℤ) ≤ z}) ({z : ℤ | z ≤ -(m : ℤ)}) := by
    rw [Set.disjoint_left]
    intro z h1 h2
    simp only [Set.mem_ofPred_eq] at h1 h2
    omega
  have hunion :
      ({z : ℤ | (m : ℤ) ≤ z} ∪ {z : ℤ | z ≤ -(m : ℤ)}) =
        {z : ℤ | ((m - 1 : ℕ) : ℤ) < |z|} := by
    ext z
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    have hm' : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
    rw [hm']
    constructor
    · rintro (h | h)
      · rw [abs_of_nonneg (by omega)]; omega
      · rw [abs_of_neg (by omega)]; omega
    · intro h; rcases le_or_gt 0 z with hz | hz
      · left; rw [abs_of_nonneg hz] at h; omega
      · right; rw [abs_of_neg hz] at h; omega
  have hdouble :
      2 * (discLapPMF α hα).toMeasure {z : ℤ | (m : ℤ) ≤ z} =
        (discLapPMF α hα).toMeasure {z : ℤ | ((m - 1 : ℕ) : ℤ) < |z|} := by
    rw [← hunion, measure_union hdisj MeasurableSet.of_discrete, ← hsymm, two_mul]
  have htail := discLapPMF_tail_eq hα (m - 1)
  have hm1 : (m - 1) + 1 = m := Nat.sub_add_cancel hm
  rw [hm1] at htail
  rw [htail] at hdouble
  have h1 : (discLapPMF α hα).toMeasure {z : ℤ | (m : ℤ) ≤ z} =
      ENNReal.ofReal (Real.exp (-α) ^ m / (1 + Real.exp (-α))) := by
    have h2pos : (2 : ℝ≥0∞) ≠ 0 := by norm_num
    have h2top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
    have hrhs :
        ENNReal.ofReal (2 * Real.exp (-α) ^ m / (1 + Real.exp (-α))) =
          2 * ENNReal.ofReal (Real.exp (-α) ^ m / (1 + Real.exp (-α))) := by
      rw [mul_div_assoc, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    rw [hrhs] at hdouble
    exact (ENNReal.mul_right_inj h2pos h2top).mp hdouble
  rw [h1]
  refine ENNReal.ofReal_le_ofReal ?_
  have hr0 : 0 < Real.exp (-α) := Real.exp_pos (-α)
  have h1pr : 1 ≤ 1 + Real.exp (-α) := by linarith
  have hpow : Real.exp (-α) ^ m = Real.exp (-α * (m : ℝ)) := by
    rw [← Real.exp_natCast_mul]; congr 1; ring
  rw [hpow]
  exact div_le_self (Real.exp_nonneg _) h1pr

/-- Symmetric lower one-sided tail: `Pr_{Z ~ discLapPMF α}[Z ≤ -m] ≤ exp(-α * m)` for `m ≥ 1`. -/
theorem discLapPMF_oneSided_neg_tail_le {α : ℝ} (hα : 0 < α) {m : ℕ} (hm : 1 ≤ m) :
    (discLapPMF α hα).toMeasure {z : ℤ | z ≤ -(m : ℤ)} ≤
      ENNReal.ofReal (Real.exp (-α * (m : ℝ))) := by
  have hsymm :
      (discLapPMF α hα).toMeasure {z : ℤ | z ≤ -(m : ℤ)} =
        (discLapPMF α hα).toMeasure {z : ℤ | (m : ℤ) ≤ z} := by
    rw [PMF.toMeasure_apply _ MeasurableSet.of_discrete,
        PMF.toMeasure_apply _ MeasurableSet.of_discrete]
    rw [← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun z => ?_
    change ({k : ℤ | k ≤ -(m : ℤ)}).indicator (⇑(discLapPMF α hα)) (-z) =
      ({k : ℤ | (m : ℤ) ≤ k}).indicator (⇑(discLapPMF α hα)) z
    have hiff : -z ≤ -(m : ℤ) ↔ (m : ℤ) ≤ z := by omega
    by_cases hz : (m : ℤ) ≤ z
    · rw [Set.indicator_of_mem (show (-z) ∈ {k : ℤ | k ≤ -(m : ℤ)} from hiff.mpr hz),
          Set.indicator_of_mem (show z ∈ {k : ℤ | (m : ℤ) ≤ k} from hz),
          discLapPMF_neg]
    · rw [Set.indicator_of_notMem (show (-z) ∉ {k : ℤ | k ≤ -(m : ℤ)} from fun h => hz (hiff.mp h)),
          Set.indicator_of_notMem (show z ∉ {k : ℤ | (m : ℤ) ≤ k} from hz)]
  rw [hsymm]
  exact discLapPMF_oneSided_tail_le hα hm

/-! #### 4.2 Theorem 3, Part (3a): Approximate `(ε, δ)`-DP Boyer–Moore Majority -/

/-- Threshold `τ = 2 + ⌈(2 / ε) ln(2 / δ)⌉₊` for the discrete-Laplace Approximate-DP Boyer–Moore
Majority mechanism. -/
noncomputable def bmApproxThresh (ε δ : ℝ) : ℕ :=
  2 + ⌈2 * Real.log (2 / δ) / ε⌉₊

/-- **Approximate `(ε, δ)`-DP Boyer–Moore Majority Mechanism** (Theorem 3, Part 3a):
given `BM(σ) = (c, v)`, add `Z ~ discLapPMF (ε / 2)` to `v`; output `some c` if `c ≠ none` and
`v + Z ≥ τ`, else `none`. -/
noncomputable def bmApproxMech (ε δ : ℝ) (hε : 0 < ε) (σ : EventStream (Fin d)) :
    PMF (Option (Fin d)) :=
  let s := run σ
  let τ : ℤ := (bmApproxThresh ε δ : ℤ)
  (discLapPMF (ε / 2) (half_pos hε)).map fun z =>
    if (s.count : ℤ) + z ≥ τ then s.cand else none

/-- **Theorem 3, Part (3a) (Privacy under Full Mixed Event-Level Adjacency, discrete Laplace
variant)**: `bmApproxMech` (using `discLapPMF (ε / 2)` and threshold `2 + ⌈2 ln(2/δ) / ε⌉₊`)
satisfies `(ε, δ)`-`ProbApproxDP` under full mixed variable-length event-level adjacency `EventAdj`
(both substitution AND add/remove) for ALL `ε > 0`, `δ ∈ (0, 1)`. -/
theorem bmApproxMech_probApproxDP_eventAdj [MeasurableSpace (Option (Fin d))]
    [DiscreteMeasurableSpace (Option (Fin d))]
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ProbApproxDP (fun σ : EventStream (Fin d) => (bmApproxMech ε δ hε σ).toMeasure)
      EventAdj ε δ := by
  refine ⟨fun _ => inferInstance, hε.le, hδ0.le, ?_⟩
  intro σ σ' hadj E hE
  have hdist : dStar (run σ) (run σ') ≤ 2 := run_sensitivity_eventAdj hadj
  set s := run σ
  set s' := run σ'
  set τ : ℕ := bmApproxThresh ε δ
  have hlog_pos : 0 < Real.log (2 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  have hceil_ge1 : 1 ≤ ⌈2 * Real.log (2 / δ) / ε⌉₊ :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  -- Key helper: whenever `u.count ≤ 2`, `Pr[output(u) ≠ none] ≤ δ / 2`.
  have hsmall : ∀ (u : BMState d), u.count ≤ 2 →
      ((discLapPMF (ε / 2) (half_pos hε)).map
          (fun z => if (u.count : ℤ) + z ≥ (τ : ℤ) then u.cand else none)).toMeasure
          {o | o ≠ none} ≤ ENNReal.ofReal (δ / 2) := by
    intro u hu
    rw [pmf_map_toMeasure, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
    have hsub :
        ((fun z : ℤ => if (u.count : ℤ) + z ≥ (τ : ℤ) then u.cand else none) ⁻¹' {o | o ≠ none}) ⊆
          {z : ℤ | ((⌈2 * Real.log (2 / δ) / ε⌉₊ : ℕ) : ℤ) ≤ z} := by
      intro z hz
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, ne_eq] at hz ⊢
      by_contra hlt
      have hnot : ¬ ((u.count : ℤ) + z ≥ (τ : ℤ)) := by
        simp only [τ, bmApproxThresh]; omega
      simp [hnot] at hz
    refine (measure_mono hsub).trans ?_
    refine (discLapPMF_oneSided_tail_le (half_pos hε) hceil_ge1).trans ?_
    refine ENNReal.ofReal_le_ofReal ?_
    have hceil : 2 * Real.log (2 / δ) / ε ≤ (⌈2 * Real.log (2 / δ) / ε⌉₊ : ℝ) := Nat.le_ceil _
    have hexp_le : -(ε / 2) * (⌈2 * Real.log (2 / δ) / ε⌉₊ : ℝ) ≤ -Real.log (2 / δ) := by
      have h1 := mul_le_mul_of_nonneg_left hceil (show 0 ≤ ε / 2 by positivity)
      have h2 : ε / 2 * (2 * Real.log (2 / δ) / ε) = Real.log (2 / δ) := by
        field_simp [hε.ne']
      linarith
    calc
      Real.exp (-(ε / 2) * (⌈2 * Real.log (2 / δ) / ε⌉₊ : ℝ))
        ≤ Real.exp (-Real.log (2 / δ)) := Real.exp_le_exp.mpr hexp_le
      _ = δ / 2 := by rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp
  by_cases hcand : s.cand = s'.cand
  · -- Case 1: Same candidate (`|s.count - s'.count| ≤ 2`): exact `(ε, 0)`-DP by post-processing
    -- of `discLapMech`!
    have hdiff : |(s.count : ℤ) - (s'.count : ℤ)| ≤ 2 := by
      cases hs : s <;> cases hs' : s'
      · simp [count]
      · simp [hs, hs', cand] at hcand
      · simp [hs, hs', cand] at hcand
      · simp only [hs, hs', cand, Option.some.injEq] at hcand
        subst hcand
        simp only [hs, hs', dStar, ↓reduceIte] at hdist
        simp only [count]
        rw [abs_le]; constructor <;> omega
    -- Rewrite both `bmApproxMech` outputs as post-processing of `(v + Z)` using the SAME candidate!
    let post : ℤ → Option (Fin d) := fun w => if w ≥ (τ : ℤ) then s.cand else none
    have hm₁ : (bmApproxMech ε δ hε σ).toMeasure =
        ((discLapPMF (ε / 2) (half_pos hε)).map (fun z => (s.count : ℤ) + z)).toMeasure.map post := by
      rw [← pmf_map_toMeasure, PMF.map_comp]
      rfl
    have hm₂ : (bmApproxMech ε δ hε σ').toMeasure =
        ((discLapPMF (ε / 2) (half_pos hε)).map (fun z => (s'.count : ℤ) + z)).toMeasure.map post := by
      rw [← pmf_map_toMeasure, PMF.map_comp]
      congr 1
      unfold bmApproxMech
      dsimp only
      congr 1; funext z; simp [post, hcand, s', τ]
    dsimp only
    rw [hm₁, hm₂, Measure.map_apply Measurable.of_discrete hE,
        Measure.map_apply Measurable.of_discrete hE]
    have hdp_dlap := discLapMech_pureDP (α := Bool) (Adj := fun _ _ => True)
      (q := fun b => if b then (s.count : ℤ) else (s'.count : ℤ))
      (Δ := 2) (by norm_num) hε (by
        intro b₁ b₂ _
        cases b₁ <;> cases b₂ <;> simp [hdiff, abs_sub_comm])
    have hstep := hdp_dlap true false trivial (post ⁻¹' E) MeasurableSet.of_discrete
    dsimp only at hstep
    have hq₁ : discLapMech (fun b : Bool => if b then (s.count : ℤ) else (s'.count : ℤ)) 2
        (by norm_num) ε hε true =
        (discLapPMF (ε / 2) (half_pos hε)).map (fun z => (s.count : ℤ) + z) := by
      unfold discLapMech; simp
    have hq₂ : discLapMech (fun b : Bool => if b then (s.count : ℤ) else (s'.count : ℤ)) 2
        (by norm_num) ε hε false =
        (discLapPMF (ε / 2) (half_pos hε)).map (fun z => (s'.count : ℤ) + z) := by
      unfold discLapMech; simp
    rw [hq₁, hq₂] at hstep
    exact hstep.trans le_self_add
  · -- Case 2: Different candidates (`s.count + s'.count = dStar s s' ≤ 2`), so both `≤ 2`!
    have hsum_le2 : s.count + s'.count ≤ 2 := by
      cases hs : s <;> cases hs' : s'
      · simp [hs, hs', cand] at hcand
      · simp only [hs, hs', dStar] at hdist; simp [count]; omega
      · simp only [hs, hs', dStar] at hdist; simp [count]; omega
      · simp only [hs, hs', cand, Option.some.injEq] at hcand
        simp only [hs, hs', dStar, hcand, ↓reduceIte] at hdist
        simp [count]; omega
    have hs_le : s.count ≤ 2 := by omega
    have hs'_le : s'.count ≤ 2 := by omega
    have h1 := hsmall s hs_le
    have h2 := hsmall s' hs'_le
    by_cases hnone : (none : Option (Fin d)) ∈ E
    · -- `none ∈ E`: `Pr[A(σ) ∈ E] ≤ 1 ≤ (1 - δ/2) + δ ≤ e^ε Pr[A(σ') ∈ E] + δ`
      have hprob_ge : ENNReal.ofReal (1 - δ / 2) ≤ (bmApproxMech ε δ hε σ').toMeasure E := by
        have hsub : ({none} : Set (Option (Fin d))) ⊆ E := Set.singleton_subset_iff.mpr hnone
        refine le_trans ?_ (measure_mono hsub)
        have hcomp : ({none} : Set (Option (Fin d)))ᶜ = {o | o ≠ none} := rfl
        have htot : (bmApproxMech ε δ hε σ').toMeasure {none} +
            (bmApproxMech ε δ hε σ').toMeasure {o | o ≠ none} = 1 := by
          rw [← hcomp, measure_add_measure_compl MeasurableSet.of_discrete, measure_univ]
        have h2' : (bmApproxMech ε δ hε σ').toMeasure {o | o ≠ none} ≤ ENNReal.ofReal (δ / 2) := h2
        have hne_top : (bmApproxMech ε δ hε σ').toMeasure {none} ≠ ⊤ := measure_ne_top _ _
        have htr : ((bmApproxMech ε δ hε σ').toMeasure {none}).toReal +
            ((bmApproxMech ε δ hε σ').toMeasure {o | o ≠ none}).toReal = 1 := by
          have := congrArg ENNReal.toReal htot
          rw [ENNReal.toReal_add hne_top (measure_ne_top _ _), ENNReal.toReal_one] at this
          exact this
        have htr2 : ((bmApproxMech ε δ hε σ').toMeasure {o | o ≠ none}).toReal ≤ δ / 2 := by
          have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h2'
          rwa [ENNReal.toReal_ofReal (by positivity)] at this
        have hreal : 1 - δ / 2 ≤ ((bmApproxMech ε δ hε σ').toMeasure {none}).toReal := by linarith
        rw [← ENNReal.ofReal_toReal hne_top]
        exact ENNReal.ofReal_le_ofReal hreal
      have hle1 : (bmApproxMech ε δ hε σ).toMeasure E ≤ 1 :=
        (measure_mono (subset_univ E)).trans_eq measure_univ
      have hexp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp ε) := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hε.le)
      calc
        (bmApproxMech ε δ hε σ).toMeasure E ≤ 1 := hle1
        _ ≤ ENNReal.ofReal (1 - δ / 2) + ENNReal.ofReal δ := by
            rw [← ENNReal.ofReal_add (by linarith) hδ0.le, ← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (by linarith)
        _ ≤ 1 * (bmApproxMech ε δ hε σ').toMeasure E + ENNReal.ofReal δ := by
            rw [one_mul]; gcongr
        _ ≤ ENNReal.ofReal (Real.exp ε) * (bmApproxMech ε δ hε σ').toMeasure E + ENNReal.ofReal δ := by
            gcongr
    · -- `none ∉ E`: `E ⊆ {o | o ≠ none}`, so `Pr[A(σ) ∈ E] ≤ δ/2 ≤ δ ≤ e^ε Pr[A(σ') ∈ E] + δ`
      have hsub : E ⊆ {o : Option (Fin d) | o ≠ none} := fun o ho hEq => hnone (hEq ▸ ho)
      calc
        (bmApproxMech ε δ hε σ).toMeasure E
          ≤ (bmApproxMech ε δ hε σ).toMeasure {o | o ≠ none} := measure_mono hsub
        _ ≤ ENNReal.ofReal (δ / 2) := h1
        _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal (by linarith)
        _ ≤ ENNReal.ofReal (Real.exp ε) * (bmApproxMech ε δ hε σ').toMeasure E + ENNReal.ofReal δ :=
            le_add_self

/-- **Theorem 3, Part (3a) (Privacy under Substitution)**: specialization of
`bmApproxMech_probApproxDP_eventAdj` to `EventSubstAdj`. -/
theorem bmApproxMech_probApproxDP [MeasurableSpace (Option (Fin d))]
    [DiscreteMeasurableSpace (Option (Fin d))]
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ProbApproxDP (fun σ : EventStream (Fin d) => (bmApproxMech ε δ hε σ).toMeasure)
      EventSubstAdj ε δ := by
  have h := bmApproxMech_probApproxDP_eventAdj (d := d) hε hδ0 hδ1
  exact ⟨h.1, h.2.1, h.2.2.1, fun σ σ' hadj E hE => h.2.2.2 σ σ' (Or.inl hadj) E hE⟩

/-- **Theorem 3, Part (3a) (Utility, independent of `d`)**:
whenever `f_{i*} ≥ |σ| / 2 + 1 + ⌈(2/ε) ln(2/δ)⌉ / 2 + (1/ε) ln(1/β)` (equivalently
`2 f_{i*} - |σ| ≥ bmApproxThresh ε δ + ⌈(2/ε) ln(1/β)⌉`), `bmApproxMech` outputs `some i*` with
probability at least `1 - β`. -/
theorem bmApproxMech_utility [MeasurableSpace (Option (Fin d))]
    [DiscreteMeasurableSpace (Option (Fin d))]
    {ε δ β : ℝ} (hε : 0 < ε) (hβ0 : 0 < β) (hβ1 : β < 1)
    (iStar : Fin d) (σ : EventStream (Fin d))
    (hmaj : σ.length + bmApproxThresh ε δ + ⌈2 * Real.log (1 / β) / ε⌉₊ ≤ 2 * σ.count iStar) :
    ((bmApproxMech ε δ hε σ).toMeasure {o | o ≠ some iStar}).toReal ≤ β := by
  have hlogβ : 0 < Real.log (1 / β) := Real.log_pos (one_lt_one_div hβ0 hβ1)
  have hceil_pos : 1 ≤ ⌈2 * Real.log (1 / β) / ε⌉₊ :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have hstrict : σ.length < 2 * σ.count iStar := by omega
  obtain ⟨hcand, hcnt⟩ := run_majority_invariant iStar σ hstrict
  have hgap : bmApproxThresh ε δ + ⌈2 * Real.log (1 / β) / ε⌉₊ ≤ (run σ).count := by omega
  unfold bmApproxMech
  rw [pmf_map_toMeasure, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
  have hsub :
      ((fun z : ℤ => if ((run σ).count : ℤ) + z ≥ (bmApproxThresh ε δ : ℤ) then (run σ).cand else none)
          ⁻¹' {o | o ≠ some iStar}) ⊆
        {z : ℤ | z ≤ -((⌈2 * Real.log (1 / β) / ε⌉₊ : ℕ) : ℤ)} := by
    intro z hz
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, ne_eq, hcand] at hz ⊢
    by_contra hgt
    have hge : ((run σ).count : ℤ) + z ≥ (bmApproxThresh ε δ : ℤ) := by omega
    simp [hge] at hz
  have hle :
      (discLapPMF (ε / 2) (half_pos hε)).toMeasure
          ((fun z : ℤ => if ((run σ).count : ℤ) + z ≥ (bmApproxThresh ε δ : ℤ) then (run σ).cand else none)
            ⁻¹' {o | o ≠ some iStar}) ≤ ENNReal.ofReal β := by
    refine (measure_mono hsub).trans ?_
    refine (discLapPMF_oneSided_neg_tail_le (half_pos hε) hceil_pos).trans ?_
    refine ENNReal.ofReal_le_ofReal ?_
    have hceil : 2 * Real.log (1 / β) / ε ≤ (⌈2 * Real.log (1 / β) / ε⌉₊ : ℝ) := Nat.le_ceil _
    have hexp_le : -(ε / 2) * (⌈2 * Real.log (1 / β) / ε⌉₊ : ℝ) ≤ -Real.log (1 / β) := by
      have h1 := mul_le_mul_of_nonneg_left hceil (show 0 ≤ ε / 2 by positivity)
      have h2 : ε / 2 * (2 * Real.log (1 / β) / ε) = Real.log (1 / β) := by
        field_simp [hε.ne']
      linarith
    calc
      Real.exp (-(ε / 2) * (⌈2 * Real.log (1 / β) / ε⌉₊ : ℝ))
        ≤ Real.exp (-Real.log (1 / β)) := Real.exp_le_exp.mpr hexp_le
      _ = β := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rwa [ENNReal.toReal_ofReal hβ0.le] at htr

/-! #### 4.3 Theorem 3, Part (3b): Pure `(ε, 0)`-DP Boyer–Moore Exponential Mechanism -/

/-- Score function `q(σ, i) = v · 1[i = c]` for Pure-DP Boyer–Moore Majority. -/
def bmScore (σ : EventStream (Fin d)) (i : Fin d) : ℝ :=
  if (run σ).cand = some i then ((run σ).count : ℝ) else 0

/-- **Pure `(ε, 0)`-DP Boyer–Moore Exponential Mechanism** (Theorem 3, Part 3b):
`Pr[output = i] = exp((ε/2) q(σ, i)) / ∑_j exp((ε/2) q(σ, j))`. -/
noncomputable def bmPureMech [NeZero d] (ε : ℝ) (σ : EventStream (Fin d)) : PMF (Fin d) :=
  boltzmannPMF (ε / 2) bmScore σ

/-- **Theorem 3, Part (3b) (Sharp Pure `ε`-DP under Full Mixed Event-Level Adjacency)**:
exploiting the star-tree geometry (`v(σ) + v(σ') ≤ 2` when candidates differ, monotone shift
`|v(σ) - v(σ')| ≤ 2` when candidates match), `bmPureMech ε` satisfies exact `ε`-`ProbPureDP` under
full mixed variable-length event-level adjacency `EventAdj` (both substitution and add/remove)! -/
theorem bmPureMech_probPureDP_eventAdj [NeZero d] {ε : ℝ} (hε : 0 ≤ ε) :
    ProbPureDP (fun σ : EventStream (Fin d) => (bmPureMech ε σ).toMeasure) EventAdj ε := by
  refine ⟨fun _ => inferInstance, hε, ?_⟩
  rw [pureDP_pmf_iff]
  intro σ σ' hadj i
  unfold bmPureMech
  rw [boltzmannPMF_apply, boltzmannPMF_apply, ← ENNReal.ofReal_mul (Real.exp_nonneg ε)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hZ1 : 0 < expPartition (ε / 2) bmScore σ := expPartition_pos _ _ _
  have hZ2 : 0 < expPartition (ε / 2) bmScore σ' := expPartition_pos _ _ _
  rw [mul_div_assoc', div_le_div_iff₀ hZ1 hZ2]
  have hdist : dStar (run σ) (run σ') ≤ 2 := run_sensitivity_eventAdj hadj
  set s := run σ
  set s' := run σ'
  by_cases hcand : s.cand = s'.cand
  · -- Same candidate: scores shift monotonically in the same direction by at most 2!
    have hdiff : |(s.count : ℤ) - (s'.count : ℤ)| ≤ 2 := by
      cases hs : s <;> cases hs' : s'
      · simp [count]
      · simp [hs, hs', cand] at hcand
      · simp [hs, hs', cand] at hcand
      · simp only [hs, hs', cand, Option.some.injEq] at hcand
        subst hcand
        simp only [hs, hs', dStar, ↓reduceIte] at hdist
        simp only [count]
        rw [abs_le]; constructor <;> omega
    rcases le_total s'.count s.count with hge | hle
    · -- `s.count ≥ s'.count`: numerator grows ≤ e^ε, denominator `Z(σ') ≤ Z(σ)`
      have hnum : Real.exp (ε / 2 * bmScore σ i) ≤ Real.exp ε * Real.exp (ε / 2 * bmScore σ' i) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        unfold bmScore
        change ε / 2 * (if s.cand = some i then (s.count : ℝ) else 0) ≤
          ε + ε / 2 * (if s'.cand = some i then (s'.count : ℝ) else 0)
        rw [hcand]
        split_ifs
        · have hle2 : (s.count : ℝ) - (s'.count : ℝ) ≤ 2 := by
            have : (s.count : ℤ) - (s'.count : ℤ) ≤ 2 := (abs_le.mp hdiff).2
            exact_mod_cast this
          nlinarith
        · linarith
      have hden : expPartition (ε / 2) bmScore σ' ≤ expPartition (ε / 2) bmScore σ := by
        refine Finset.sum_le_sum fun j _ => Real.exp_le_exp.mpr ?_
        unfold bmScore
        change ε / 2 * (if s'.cand = some j then (s'.count : ℝ) else 0) ≤
          ε / 2 * (if s.cand = some j then (s.count : ℝ) else 0)
        rw [hcand]
        split_ifs
        · exact mul_le_mul_of_nonneg_left (by exact_mod_cast hge) (by positivity)
        · exact le_rfl
      exact mul_le_mul hnum hden hZ2.le (by positivity)
    · -- `s.count ≤ s'.count`: numerator ≤ 1×, denominator `Z(σ') ≤ e^ε Z(σ)`
      have hnum : Real.exp (ε / 2 * bmScore σ i) ≤ Real.exp (ε / 2 * bmScore σ' i) := by
        refine Real.exp_le_exp.mpr ?_
        unfold bmScore
        change ε / 2 * (if s.cand = some i then (s.count : ℝ) else 0) ≤
          ε / 2 * (if s'.cand = some i then (s'.count : ℝ) else 0)
        rw [hcand]
        split_ifs
        · exact mul_le_mul_of_nonneg_left (by exact_mod_cast hle) (by positivity)
        · exact le_rfl
      have hden : expPartition (ε / 2) bmScore σ' ≤ Real.exp ε * expPartition (ε / 2) bmScore σ := by
        unfold expPartition
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        unfold bmScore
        change ε / 2 * (if s'.cand = some j then (s'.count : ℝ) else 0) ≤
          ε + ε / 2 * (if s.cand = some j then (s.count : ℝ) else 0)
        rw [hcand]
        split_ifs
        · have hle2 : (s'.count : ℝ) - (s.count : ℝ) ≤ 2 := by
            have : -(2 : ℤ) ≤ (s.count : ℤ) - (s'.count : ℤ) := (abs_le.mp hdiff).1
            have : (s'.count : ℤ) - (s.count : ℤ) ≤ 2 := by omega
            exact_mod_cast this
          nlinarith
        · linarith
      calc
        Real.exp (ε / 2 * bmScore σ i) * expPartition (ε / 2) bmScore σ'
          ≤ Real.exp (ε / 2 * bmScore σ' i) * (Real.exp ε * expPartition (ε / 2) bmScore σ) :=
            mul_le_mul hnum hden hZ2.le (Real.exp_nonneg _)
        _ = Real.exp ε * Real.exp (ε / 2 * bmScore σ' i) * expPartition (ε / 2) bmScore σ := by ring
  · -- Different candidates: `s.count + s'.count ≤ 2`, so numerator grows ≤ e^{(ε/2) s.count} and
    -- denominator shrinks by ≤ e^{(ε/2) s'.count}, total factor ≤ e^{(ε/2)(s.count + s'.count)} ≤ e^ε!
    have hsum_le2 : s.count + s'.count ≤ 2 := by
      cases hs : s <;> cases hs' : s'
      · simp [hs, hs', cand] at hcand
      · simp only [hs, hs', dStar] at hdist; simp [count]; omega
      · simp only [hs, hs', dStar] at hdist; simp [count]; omega
      · simp only [hs, hs', cand, Option.some.injEq] at hcand
        simp only [hs, hs', dStar, hcand, ↓reduceIte] at hdist
        simp [count]; omega
    have hnum : Real.exp (ε / 2 * bmScore σ i) ≤
        Real.exp (ε / 2 * (s.count : ℝ)) * Real.exp (ε / 2 * bmScore σ' i) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h1 : bmScore σ i ≤ (s.count : ℝ) := by
        unfold bmScore; change (if s.cand = some i then (s.count : ℝ) else 0) ≤ _
        split_ifs
        · exact le_rfl
        · exact Nat.cast_nonneg _
      have h2 : 0 ≤ bmScore σ' i := by
        unfold bmScore; split_ifs <;> positivity
      nlinarith
    have hden : expPartition (ε / 2) bmScore σ' ≤
        Real.exp (ε / 2 * (s'.count : ℝ)) * expPartition (ε / 2) bmScore σ := by
      unfold expPartition
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h1 : bmScore σ' j ≤ (s'.count : ℝ) := by
        unfold bmScore; change (if s'.cand = some j then (s'.count : ℝ) else 0) ≤ _
        split_ifs
        · exact le_rfl
        · exact Nat.cast_nonneg _
      have h2 : 0 ≤ bmScore σ j := by
        unfold bmScore; split_ifs <;> positivity
      nlinarith
    have hprod_exp :
        Real.exp (ε / 2 * (s.count : ℝ)) * Real.exp (ε / 2 * (s'.count : ℝ)) ≤ Real.exp ε := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hsumR : (s.count : ℝ) + (s'.count : ℝ) ≤ 2 := by exact_mod_cast hsum_le2
      nlinarith
    calc
      Real.exp (ε / 2 * bmScore σ i) * expPartition (ε / 2) bmScore σ'
        ≤ (Real.exp (ε / 2 * (s.count : ℝ)) * Real.exp (ε / 2 * bmScore σ' i)) *
            (Real.exp (ε / 2 * (s'.count : ℝ)) * expPartition (ε / 2) bmScore σ) :=
          mul_le_mul hnum hden hZ2.le (by positivity)
      _ = (Real.exp (ε / 2 * (s.count : ℝ)) * Real.exp (ε / 2 * (s'.count : ℝ))) *
            (Real.exp (ε / 2 * bmScore σ' i) * expPartition (ε / 2) bmScore σ) := by ring
      _ ≤ Real.exp ε * (Real.exp (ε / 2 * bmScore σ' i) * expPartition (ε / 2) bmScore σ) := by
          exact mul_le_mul_of_nonneg_right hprod_exp (by positivity)
      _ = Real.exp ε * Real.exp (ε / 2 * bmScore σ' i) * expPartition (ε / 2) bmScore σ := by ring

/-- **Theorem 3, Part (3b) (Utility)**: whenever `f_{i*} ≥ |σ| / 2 + (1 / ε) ln(d / β)`,
`bmPureMech ε` outputs `i*` with probability at least `1 - β`. -/
theorem bmPureMech_utility [NeZero d] {ε β : ℝ} (hε : 0 < ε) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (iStar : Fin d) (σ : EventStream (Fin d))
    (hmaj : (σ.length : ℝ) / 2 + (1 / ε) * Real.log ((d : ℝ) / β) ≤ (σ.count iStar : ℝ)) :
    ((bmPureMech ε σ).toMeasure {i | i ≠ iStar}).toReal ≤ β := by
  have hd_pos : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hlog_nn : 0 ≤ Real.log ((d : ℝ) / β) := Real.log_nonneg ((one_le_div hβ0).mpr (by linarith))
  -- Handle `d = 1` separately (always succeeds with error 0!)
  by_cases hd1 : d = 1
  · have hemp : ({i : Fin d | i ≠ iStar} : Set (Fin d)) = ∅ := by
      ext i; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      exact Fin.ext (by omega)
    rw [hemp, measure_empty, ENNReal.toReal_zero]
    exact hβ0.le
  · have hd2 : (2 : ℝ) ≤ (d : ℝ) := by
      have : 2 ≤ d := by have := NeZero.ne d; omega
      exact_mod_cast this
    have hlog_pos : 0 < Real.log ((d : ℝ) / β) :=
      Real.log_pos ((one_lt_div hβ0).mpr (by linarith))
    have hstrict : σ.length < 2 * σ.count iStar := by
      have h1 : (σ.length : ℝ) < 2 * (σ.count iStar : ℝ) := by
        have hpos : 0 < (1 / ε) * Real.log ((d : ℝ) / β) := by positivity
        linarith
      exact_mod_cast h1
    obtain ⟨hcand, hcnt⟩ := run_majority_invariant iStar σ hstrict
    have hv_ge : (2 / ε) * Real.log ((d : ℝ) / β) ≤ ((run σ).count : ℝ) := by
      have hcntR : 2 * (σ.count iStar : ℝ) - (σ.length : ℝ) ≤ ((run σ).count : ℝ) := by
        have h1 : 2 * σ.count iStar ≤ (run σ).count + σ.length := by omega
        have h2 : (2 * σ.count iStar : ℝ) ≤ ((run σ).count : ℝ) + (σ.length : ℝ) := by
          exact_mod_cast h1
        linarith
      have h2log : 2 * ((1 / ε) * Real.log ((d : ℝ) / β)) = (2 / ε) * Real.log ((d : ℝ) / β) := by
        ring
      linarith
    -- Compute exact failure probability = (d - 1) / (exp(ε v / 2) + d - 1) ≤ β
    have hZ_pos : 0 < expPartition (ε / 2) bmScore σ := expPartition_pos _ _ _
    have hZ_ge : Real.exp (ε / 2 * ((run σ).count : ℝ)) ≤ expPartition (ε / 2) bmScore σ := by
      unfold expPartition
      have hmem := Finset.single_le_sum (f := fun j => Real.exp (ε / 2 * bmScore σ j))
        (fun _ _ => Real.exp_nonneg _) (Finset.mem_univ iStar)
      simpa [bmScore, hcand] using hmem
    have hle_enn :
        (bmPureMech ε σ).toMeasure {i | i ≠ iStar} ≤ ENNReal.ofReal β := by
      rw [PMF.toMeasure_apply_fintype]
      have hterm : ∀ i : Fin d,
          ({i : Fin d | i ≠ iStar}).indicator (⇑(bmPureMech ε σ)) i ≤
            if i ≠ iStar then ENNReal.ofReal (1 / Real.exp (ε / 2 * ((run σ).count : ℝ))) else 0 := by
        intro i
        by_cases hi : i = iStar
        · simp [hi]
        · rw [Set.indicator_of_mem (show i ∈ {j | j ≠ iStar} from hi)]
          simp only [ne_eq, hi, not_false_eq_true, ↓reduceIte]
          unfold bmPureMech
          rw [boltzmannPMF_apply]
          refine ENNReal.ofReal_le_ofReal ?_
          have hsc : bmScore σ i = 0 := by
            unfold bmScore
            rw [hcand]
            simp [Ne.symm hi]
          rw [hsc, mul_zero, Real.exp_zero]
          exact one_div_le_one_div_of_le (Real.exp_pos _) hZ_ge
      calc
        ∑ i : Fin d, ({i : Fin d | i ≠ iStar}).indicator (⇑(bmPureMech ε σ)) i
          ≤ ∑ i : Fin d,
              if i ≠ iStar then ENNReal.ofReal (1 / Real.exp (ε / 2 * ((run σ).count : ℝ))) else 0 :=
            Finset.sum_le_sum fun i _ => hterm i
        _ = ((Finset.univ.filter (fun i : Fin d => i ≠ iStar)).card : ℝ≥0∞) *
              ENNReal.ofReal (1 / Real.exp (ε / 2 * ((run σ).count : ℝ))) := by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        _ ≤ (d : ℝ≥0∞) * ENNReal.ofReal (1 / Real.exp (ε / 2 * ((run σ).count : ℝ))) := by
            gcongr
            exact_mod_cast (Finset.card_filter_le _ _).trans
              (by rw [Finset.card_univ, Fintype.card_fin])
        _ = ENNReal.ofReal ((d : ℝ) / Real.exp (ε / 2 * ((run σ).count : ℝ))) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg d), mul_one_div]
        _ ≤ ENNReal.ofReal β := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [div_le_iff₀ (Real.exp_pos _)]
            have hexp_ge : (d : ℝ) / β ≤ Real.exp (ε / 2 * ((run σ).count : ℝ)) := by
              rw [← Real.exp_log (div_pos (by positivity) hβ0)]
              refine Real.exp_le_exp.mpr ?_
              have h1 := mul_le_mul_of_nonneg_left hv_ge (show 0 ≤ ε / 2 by positivity)
              have h2 : ε / 2 * ((2 / ε) * Real.log ((d : ℝ) / β)) = Real.log ((d : ℝ) / β) := by
                field_simp [hε.ne']
              linarith
            have hmul := mul_le_mul_of_nonneg_left hexp_ge hβ0.le
            have hcancel : β * ((d : ℝ) / β) = (d : ℝ) := by field_simp [hβ0.ne']
            linarith
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
    rwa [ENNReal.toReal_ofReal hβ0.le] at htr

/-- **Theorem 3, Part (3b) (Sharp Pure `ε`-DP under Substitution)**: specialization of
`bmPureMech_probPureDP_eventAdj` to `EventSubstAdj`. -/
theorem bmPureMech_probPureDP [NeZero d] {ε : ℝ} (hε : 0 ≤ ε) :
    ProbPureDP (fun σ : EventStream (Fin d) => (bmPureMech ε σ).toMeasure) EventSubstAdj ε := by
  have h := bmPureMech_probPureDP_eventAdj (d := d) hε
  exact ⟨h.1, h.2.1, fun σ σ' hadj E hE => h.2.2 σ σ' (Or.inl hadj) E hE⟩

/-! #### 4.4 Explicit Finite-State `⌈log₂ d⌉ + ⌈log₂(T + 1)⌉`-Bit Boyer–Moore Streaming Machines -/

/-- Decode a finite Boyer–Moore register `(c, v) ∈ Fin d × Fin (T + 1)` into `BMState d`. -/
def decodeFinite {T : ℕ} (st : Fin d × Fin (T + 1)) : BMState d :=
  match st.2.1 with
  | 0 => .hub
  | k + 1 => .ray st.1 k

/-- Encode any reachable Boyer–Moore state (`s.count ≤ T`) into `Fin d × Fin (T + 1)`. -/
def encodeFinite [NeZero d] {T : ℕ} (s : BMState d) (hs : s.count ≤ T) : Fin d × Fin (T + 1) :=
  match s, hs with
  | .hub, _ => (⟨0, NeZero.pos d⟩, ⟨0, Nat.zero_lt_succ T⟩)
  | .ray c k, hs => (c, ⟨k + 1, Nat.lt_succ_of_le hs⟩)

lemma decodeFinite_encodeFinite [NeZero d] {T : ℕ} (s : BMState d) (hs : s.count ≤ T) :
    decodeFinite (encodeFinite s hs) = s := by
  cases s <;> rfl

/-- Finite-state 1-pass Boyer–Moore transition on `Fin d × Fin (T + 1)` (exact on all counts `< T`,
saturated at `T` if ever fed more than `T` items). -/
def finiteUpdate (T : ℕ) (st : Fin d × Fin (T + 1)) (x : Fin d) : Fin d × Fin (T + 1) :=
  match hv : st.2.1 with
  | 0 =>
      if h0 : 1 ≤ T then (x, ⟨1, Nat.lt_succ_of_le h0⟩) else (x, ⟨0, Nat.zero_lt_succ T⟩)
  | k + 1 =>
      if st.1 = x then
        (st.1, ⟨min T (k + 2), Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩)
      else
        (st.1, ⟨k, by have := st.2.2; omega⟩)

lemma decodeFinite_finiteUpdate {T : ℕ} (st : Fin d × Fin (T + 1)) (x : Fin d)
    (hlt : st.2.1 < T) :
    decodeFinite (finiteUpdate T st x) = update (decodeFinite st) x := by
  rcases st with ⟨c, ⟨v, hv⟩⟩
  dsimp only at hlt
  cases v with
  | zero =>
    have h1 : 1 ≤ T := by omega
    simp [finiteUpdate, decodeFinite, h1, update]
  | succ k =>
    by_cases hc : c = x
    · have hmin : min T (k + 2) = k + 2 := Nat.min_eq_right (by omega)
      simp [finiteUpdate, decodeFinite, hc, hmin, update]
    · cases k with
      | zero => simp [finiteUpdate, decodeFinite, hc, update]
      | succ k' => simp [finiteUpdate, decodeFinite, hc, update]

lemma finiteUpdate_val_le {T : ℕ} (st : Fin d × Fin (T + 1)) (x : Fin d) :
    (finiteUpdate T st x).2.1 ≤ st.2.1 + 1 := by
  rcases st with ⟨c, ⟨v, hv⟩⟩
  cases v with
  | zero =>
    unfold finiteUpdate
    dsimp only
    split_ifs <;> simp
  | succ k =>
    unfold finiteUpdate
    dsimp only
    split_ifs <;> dsimp only <;> omega

lemma finiteRun_decode_eq [NeZero d] {T : ℕ} (st : Fin d × Fin (T + 1)) (σ : EventStream (Fin d))
    (hlen : st.2.1 + σ.length ≤ T) :
    decodeFinite (σ.foldl (finiteUpdate T) st) = runFrom (decodeFinite st) σ := by
  induction σ generalizing st with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.foldl_cons, List.length_cons] at hlen ⊢
    have hlt : st.2.1 < T := by omega
    have hstep := decodeFinite_finiteUpdate st x hlt
    have hval := finiteUpdate_val_le st x
    have hrest := ih (finiteUpdate T st x) (by omega)
    rw [hrest, hstep]
    rfl

/-- Explicit finite-state 1-pass Approximate `(ε, δ)`-DP Boyer–Moore Majority streaming algorithm
over `Fin d × Fin (T + 1)` (discrete Laplace variant). -/
noncomputable def bmApproxStreamingAlg [NeZero d] (T : ℕ) (ε δ : ℝ) (hε : 0 < ε) :
    MultiPassStreamingAlg (Fin d) (Fin d × Fin (T + 1)) (Option (Fin d)) 1 where
  init := PMF.pure (⟨0, NeZero.pos d⟩, ⟨0, Nat.zero_lt_succ T⟩)
  step := fun _ st x => PMF.pure (finiteUpdate T st x)
  out := fun st =>
    let s := decodeFinite st
    let τ : ℤ := (bmApproxThresh ε δ : ℤ)
    (discLapPMF (ε / 2) (half_pos hε)).map fun z =>
      if (s.count : ℤ) + z ≥ τ then s.cand else none

/-- Explicit finite-state 1-pass Pure `(ε, 0)`-DP Boyer–Moore Exponential Mechanism streaming
algorithm over `Fin d × Fin (T + 1)`. -/
noncomputable def bmPureStreamingAlg [NeZero d] (T : ℕ) (ε : ℝ) :
    MultiPassStreamingAlg (Fin d) (Fin d × Fin (T + 1)) (Fin d) 1 where
  init := PMF.pure (⟨0, NeZero.pos d⟩, ⟨0, Nat.zero_lt_succ T⟩)
  step := fun _ st x => PMF.pure (finiteUpdate T st x)
  out := fun st =>
    boltzmannPMF (ε / 2)
      (fun (s : BMState d) (i : Fin d) => if s.cand = some i then (s.count : ℝ) else 0)
      (decodeFinite st)

/-- Exact bit-space bound for `bmApproxStreamingAlg`: `spaceBits ≤ ⌈log₂ d⌉ + ⌈log₂(T + 1)⌉`. -/
theorem bmApproxStreamingAlg_spaceBits [NeZero d] (T : ℕ) (ε δ : ℝ) (hε : 0 < ε) :
    (bmApproxStreamingAlg (d := d) T ε δ hε).spaceBits ≤ Nat.clog 2 d + Nat.clog 2 (T + 1) :=
  bm_space_bits d T

/-- Exact bit-space bound for `bmPureStreamingAlg`: `spaceBits ≤ ⌈log₂ d⌉ + ⌈log₂(T + 1)⌉`. -/
theorem bmPureStreamingAlg_spaceBits [NeZero d] (T : ℕ) (ε : ℝ) :
    (bmPureStreamingAlg (d := d) T ε).spaceBits ≤ Nat.clog 2 d + Nat.clog 2 (T + 1) :=
  bm_space_bits d T

lemma bmApproxStreamingAlg_eval_eq [NeZero d] (T : ℕ) (ε δ : ℝ) (hε : 0 < ε)
    {σ : EventStream (Fin d)} (hlen : σ.length ≤ T) :
    (bmApproxStreamingAlg (d := d) T ε δ hε).eval σ = bmApproxMech ε δ hε σ := by
  let A := bmApproxStreamingAlg (d := d) T ε δ hε
  have hrun : ∀ (st : Fin d × Fin (T + 1)) (l : EventStream (Fin d)),
      A.runPassFrom ⟨0, Nat.zero_lt_one⟩ st l = PMF.pure (l.foldl (finiteUpdate T) st) := by
    intro st l
    induction l generalizing st with
    | nil => rfl
    | cons x rest ih =>
      have hstep : A.step ⟨0, Nat.zero_lt_one⟩ st x = PMF.pure (finiteUpdate T st x) := rfl
      rw [MultiPassStreamingAlg.runPassFrom, hstep, PMF.pure_bind, List.foldl_cons]
      exact ih _
  change (A.init.bind fun st => A.runPassFrom ⟨0, Nat.zero_lt_one⟩ st σ).bind A.out = _
  have hinit : A.init = PMF.pure (⟨0, NeZero.pos d⟩, ⟨0, Nat.zero_lt_succ T⟩) := rfl
  rw [hinit, PMF.pure_bind, hrun, PMF.pure_bind]
  have hdec : decodeFinite (σ.foldl (finiteUpdate T) (⟨0, NeZero.pos d⟩, ⟨0, Nat.zero_lt_succ T⟩)) =
      run σ := by
    simpa [decodeFinite, run] using
      finiteRun_decode_eq (⟨0, NeZero.pos d⟩, ⟨0, Nat.zero_lt_succ T⟩) σ (by simpa using hlen)
  change (discLapPMF (ε / 2) (half_pos hε)).map
      (fun z => if ((decodeFinite (σ.foldl (finiteUpdate T) (⟨0, NeZero.pos d⟩, ⟨0, Nat.zero_lt_succ T⟩))).count : ℤ) + z ≥
          (bmApproxThresh ε δ : ℤ) then
        (decodeFinite (σ.foldl (finiteUpdate T) (⟨0, NeZero.pos d⟩, ⟨0, Nat.zero_lt_succ T⟩))).cand else none) = _
  rw [hdec]; rfl

lemma bmPureStreamingAlg_eval_eq [NeZero d] (T : ℕ) (ε : ℝ)
    {σ : EventStream (Fin d)} (hlen : σ.length ≤ T) :
    (bmPureStreamingAlg (d := d) T ε).eval σ = bmPureMech ε σ := by
  let A := bmPureStreamingAlg (d := d) T ε
  have hrun : ∀ (st : Fin d × Fin (T + 1)) (l : EventStream (Fin d)),
      A.runPassFrom ⟨0, Nat.zero_lt_one⟩ st l = PMF.pure (l.foldl (finiteUpdate T) st) := by
    intro st l
    induction l generalizing st with
    | nil => rfl
    | cons x rest ih =>
      have hstep : A.step ⟨0, Nat.zero_lt_one⟩ st x = PMF.pure (finiteUpdate T st x) := rfl
      rw [MultiPassStreamingAlg.runPassFrom, hstep, PMF.pure_bind, List.foldl_cons]
      exact ih _
  change (A.init.bind fun st => A.runPassFrom ⟨0, Nat.zero_lt_one⟩ st σ).bind A.out = _
  have hinit : A.init = PMF.pure (⟨0, NeZero.pos d⟩, ⟨0, Nat.zero_lt_succ T⟩) := rfl
  rw [hinit, PMF.pure_bind, hrun, PMF.pure_bind]
  have hdec : decodeFinite (σ.foldl (finiteUpdate T) (⟨0, NeZero.pos d⟩, ⟨0, Nat.zero_lt_succ T⟩)) =
      run σ := by
    simpa [decodeFinite, run] using
      finiteRun_decode_eq (⟨0, NeZero.pos d⟩, ⟨0, Nat.zero_lt_succ T⟩) σ (by simpa using hlen)
  change boltzmannPMF (ε / 2)
      (fun (s : BMState d) (i : Fin d) => if s.cand = some i then (s.count : ℝ) else 0)
      (decodeFinite (σ.foldl (finiteUpdate T) (⟨0, NeZero.pos d⟩, ⟨0, Nat.zero_lt_succ T⟩))) =
    boltzmannPMF (ε / 2) bmScore σ
  rw [hdec]
  ext i
  simp [boltzmannPMF_apply, expPartition, bmScore]

/-- **Theorem 3, Part (3a) (End-to-End Finite-State Streaming Machine)**: on all streams of length
`≤ T`, `bmApproxStreamingAlg` uses at most `⌈log₂ d⌉ + ⌈log₂(T + 1)⌉` bits, satisfies `(ε, δ)`-DP
under full mixed event-level adjacency `EventAdj`, and outputs `some i*` with failure probability
`≤ β` whenever `2 f_{i*} - |σ| ≥ 2 + ⌈2 ln(2/δ) / ε⌉₊ + ⌈2 ln(1/β) / ε⌉₊` (discrete-Laplace
variant, independent of `d`). -/
theorem bmApproxStreamingAlg_endToEnd [NeZero d] [MeasurableSpace (Option (Fin d))]
    [DiscreteMeasurableSpace (Option (Fin d))]
    (T : ℕ) {ε δ β : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hβ0 : 0 < β) (hβ1 : β < 1) :
    (bmApproxStreamingAlg (d := d) T ε δ hε).spaceBits ≤ Nat.clog 2 d + Nat.clog 2 (T + 1) ∧
    ProbApproxDP
      (fun σ : {σ : EventStream (Fin d) // σ.length ≤ T} =>
        ((bmApproxStreamingAlg (d := d) T ε δ hε).eval σ.1).toMeasure)
      (fun σ σ' => EventAdj σ.1 σ'.1) ε δ ∧
    (∀ (iStar : Fin d) (σ : EventStream (Fin d)), σ.length ≤ T →
      σ.length + bmApproxThresh ε δ + ⌈2 * Real.log (1 / β) / ε⌉₊ ≤ 2 * σ.count iStar →
      (((bmApproxStreamingAlg (d := d) T ε δ hε).eval σ).toMeasure {o | o ≠ some iStar}).toReal ≤ β) := by
  refine ⟨bmApproxStreamingAlg_spaceBits T ε δ hε, ?_, ?_⟩
  · have hdp := bmApproxMech_probApproxDP_eventAdj (d := d) hε hδ0 hδ1
    refine ⟨fun _ => inferInstance, hε.le, hδ0.le, ?_⟩
    intro σ σ' hadj E hE
    dsimp only
    rw [bmApproxStreamingAlg_eval_eq T ε δ hε σ.2, bmApproxStreamingAlg_eval_eq T ε δ hε σ'.2]
    exact hdp.2.2.2 σ.1 σ'.1 hadj E hE
  · intro iStar σ hlen hmaj
    rw [bmApproxStreamingAlg_eval_eq T ε δ hε hlen]
    exact bmApproxMech_utility hε hβ0 hβ1 iStar σ hmaj

/-- **Theorem 3, Part (3b) (End-to-End Finite-State Streaming Machine)**: on all streams of length
`≤ T`, `bmPureStreamingAlg` uses at most `⌈log₂ d⌉ + ⌈log₂(T + 1)⌉` bits, satisfies exact pure
`ε`-DP under full mixed event-level adjacency `EventAdj`, and outputs `i*` with failure probability
`≤ β` whenever `f_{i*} ≥ |σ| / 2 + (1 / ε) ln(d / β)`. -/
theorem bmPureStreamingAlg_endToEnd [NeZero d]
    (T : ℕ) {ε β : ℝ} (hε : 0 < ε) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    (bmPureStreamingAlg (d := d) T ε).spaceBits ≤ Nat.clog 2 d + Nat.clog 2 (T + 1) ∧
    ProbPureDP
      (fun σ : {σ : EventStream (Fin d) // σ.length ≤ T} =>
        ((bmPureStreamingAlg (d := d) T ε).eval σ.1).toMeasure)
      (fun σ σ' => EventAdj σ.1 σ'.1) ε ∧
    (∀ (iStar : Fin d) (σ : EventStream (Fin d)), σ.length ≤ T →
      (σ.length : ℝ) / 2 + (1 / ε) * Real.log ((d : ℝ) / β) ≤ (σ.count iStar : ℝ) →
      (((bmPureStreamingAlg (d := d) T ε).eval σ).toMeasure {i | i ≠ iStar}).toReal ≤ β) := by
  refine ⟨bmPureStreamingAlg_spaceBits T ε, ?_, ?_⟩
  · have hdp := bmPureMech_probPureDP_eventAdj (d := d) hε.le
    refine ⟨fun _ => inferInstance, hε.le, ?_⟩
    intro σ σ' hadj E hE
    dsimp only
    rw [bmPureStreamingAlg_eval_eq T ε σ.2, bmPureStreamingAlg_eval_eq T ε σ'.2]
    exact hdp.2.2 σ.1 σ'.1 hadj E hE
  · intro iStar σ hlen hmaj
    rw [bmPureStreamingAlg_eval_eq T ε hlen]
    exact bmPureMech_utility hε hβ0 hβ1 iStar σ hmaj

end BMState

end Theorem3BoyerMoore

/-! ### Section 5: Theorem 4 — The Twin-Block Bilinear `F_p` Pan-Privacy Master Lower Bound -/

section Theorem4TwinBlockPanPrivacy

/-! #### 5.1 Lemma 5.1: Deterministic Paley–Zygmund Rademacher Matrix (Proved from Scratch) -/

/-- Sign encoding `true ↦ +1`, `false ↦ -1` in `ℝ`. -/
def signR (b : Bool) : ℝ := if b then 1 else -1

/-- Indicator encoding `true ↦ 1`, `false ↦ 0` in `ℝ`. -/
def bool01 (b : Bool) : ℝ := if b then 1 else 0

@[simp] lemma signR_true : signR true = 1 := rfl
@[simp] lemma signR_false : signR false = -1 := rfl
@[simp] lemma signR_not (b : Bool) : signR (!b) = -signR b := by cases b <;> norm_num [signR]
@[simp] lemma signR_sq (b : Bool) : signR b ^ 2 = 1 := by cases b <;> norm_num [signR]
@[simp] lemma signR_mul_self (b : Bool) : signR b * signR b = 1 := by cases b <;> norm_num [signR]
lemma signR_eq_two_mul_bool01_sub_one (b : Bool) : signR b = 2 * bool01 b - 1 := by
  cases b <;> norm_num [signR, bool01]

/-- Rademacher inner product `⟨y, u⟩ = ∑_i signR(y i) * u i`. -/
def radDot {d' : ℕ} (y : Fin d' → Bool) (u : Fin d' → ℝ) : ℝ :=
  ∑ i : Fin d', signR (y i) * u i

/-- Flipping coordinate `i` of a Boolean vector is an involution. -/
private def flipAt {d' : ℕ} (i : Fin d') (y : Fin d' → Bool) : Fin d' → Bool :=
  Function.update y i (!(y i))

private lemma flipAt_involutive {d' : ℕ} (i : Fin d') :
    Function.Involutive (flipAt i : (Fin d' → Bool) → (Fin d' → Bool)) := by
  intro y
  funext j
  by_cases h : j = i
  · subst h; simp [flipAt]
  · simp [flipAt, Function.update_of_ne h]

/-- If an involution `f` negates `g`, then `∑ x, g x = 0`. -/
private lemma sum_eq_zero_of_involutive_neg {α : Type*} [Fintype α]
    (f : α → α) (hf : Function.Involutive f) (g : α → ℝ) (hneg : ∀ x, g (f x) = -g x) :
    ∑ x : α, g x = 0 := by
  have h1 : ∑ x : α, g (f x) = ∑ x : α, g x :=
    Fintype.sum_equiv hf.toPerm _ _ (fun _ => rfl)
  have h2 : ∑ x : α, g (f x) = -(∑ x : α, g x) := by
    simp_rw [hneg, Finset.sum_neg_distrib]
  linarith

/-- Sum of `signR(y i) * signR(y j)` over all `y ∈ {±1}^{d'}` vanishes for `i ≠ j` and equals
`2^{d'}` for `i = j`. -/
lemma sum_signR_mul {d' : ℕ} (i j : Fin d') :
    ∑ y : Fin d' → Bool, signR (y i) * signR (y j) =
      if i = j then (2 ^ d' : ℝ) else 0 := by
  by_cases h : i = j
  · subst h
    simp only [↓reduceIte, signR_mul_self, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  · simp only [h, ↓reduceIte]
    refine sum_eq_zero_of_involutive_neg (flipAt i) (flipAt_involutive i) _ fun y => ?_
    simp only [flipAt, Function.update_self, Function.update_of_ne (Ne.symm h), signR_not, neg_mul]

/-- Exact 2nd moment of `⟨y, u⟩`: `∑_y ⟨y, u⟩^2 = 2^{d'} ‖u‖₂^2`. -/
theorem rademacher_second_moment {d' : ℕ} (u : Fin d' → ℝ) :
    ∑ y : Fin d' → Bool, (radDot y u) ^ 2 = (2 ^ d' : ℝ) * ∑ i : Fin d', (u i) ^ 2 := by
  have hexp : ∀ y : Fin d' → Bool,
      (radDot y u) ^ 2 = ∑ i : Fin d', ∑ j : Fin d', (signR (y i) * signR (y j)) * (u i * u j) := by
    intro y
    unfold radDot
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hswap :
      ∑ i : Fin d', ∑ y : Fin d' → Bool, ∑ j : Fin d', (signR (y i) * signR (y j)) * (u i * u j) =
      ∑ i : Fin d', ∑ j : Fin d', (∑ y : Fin d' → Bool, signR (y i) * signR (y j)) * (u i * u j) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
  rw [hswap]
  simp_rw [sum_signR_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp [sq]
  · intro j _ hj; simp [Ne.symm hj]
  · intro hm; exact absurd (Finset.mem_univ i) hm

/-- Sum of 4-fold sign products `signR(y i) * signR(y j) * signR(y k) * signR(y l)` over all
`y ∈ {±1}^{d'}` vanishes unless `(i, j, k, l)` pairs up, and equals `2^{d'}` when paired. -/
lemma sum_signR_four_eq_zero_of_unpaired {d' : ℕ} {i j k l : Fin d'}
    (h1 : ¬ (i = j ∧ k = l)) (h2 : ¬ (i = k ∧ j = l)) (h3 : ¬ (i = l ∧ j = k)) :
    ∑ y : Fin d' → Bool, signR (y i) * signR (y j) * signR (y k) * signR (y l) = 0 := by
  -- Find a coordinate appearing an odd number of times (1 or 3) among `{i, j, k, l}`.
  have hodd : ∃ m : Fin d',
      ((if m = i then 1 else 0) + (if m = j then 1 else 0) +
       (if m = k then 1 else 0) + (if m = l then 1 else 0)) % 2 = 1 := by
    by_cases hij : i = j
    · subst hij
      have hkl : k ≠ l := fun h => h1 ⟨rfl, h⟩
      by_cases hik : i = k
      · subst hik; exact ⟨i, by simp [hkl]⟩
      · exact ⟨k, by simp [Ne.symm hik, hkl]⟩
    · by_cases hik : i = k
      · subst hik
        have hjl : j ≠ l := fun h => h2 ⟨rfl, h⟩
        exact ⟨j, by simp [Ne.symm hij, hjl]⟩
      · by_cases hil : i = l
        · subst hil
          have hjk : j ≠ k := fun h => h3 ⟨rfl, h⟩
          exact ⟨j, by simp [Ne.symm hij, hjk]⟩
        · exact ⟨i, by simp [hij, hik, hil]⟩
  rcases hodd with ⟨m, hm⟩
  refine sum_eq_zero_of_involutive_neg (flipAt m) (flipAt_involutive m) _ fun y => ?_
  have hflip : ∀ a : Fin d', signR (flipAt m y a) = (if m = a then -1 else 1) * signR (y a) := by
    intro a
    by_cases hma : m = a
    · subst hma; simp [flipAt]
    · simp [flipAt, Function.update_of_ne (Ne.symm hma), hma]
  rw [hflip i, hflip j, hflip k, hflip l]
  have hprod :
      (if m = i then (-1 : ℝ) else 1) * (if m = j then -1 else 1) *
      (if m = k then -1 else 1) * (if m = l then -1 else 1) = -1 := by
    split_ifs at hm ⊢ <;> norm_num at hm ⊢
  calc
    (if m = i then -1 else 1) * signR (y i) *
        ((if m = j then -1 else 1) * signR (y j)) *
        ((if m = k then -1 else 1) * signR (y k)) *
        ((if m = l then -1 else 1) * signR (y l))
      = ((if m = i then -1 else 1) * (if m = j then -1 else 1) *
         (if m = k then -1 else 1) * (if m = l then -1 else 1)) *
        (signR (y i) * signR (y j) * signR (y k) * signR (y l)) := by ring
    _ = -(signR (y i) * signR (y j) * signR (y k) * signR (y l)) := by rw [hprod]; ring

/-- Exact 4th moment upper bound of `⟨y, u⟩`:
`∑_y ⟨y, u⟩^4 ≤ 3 * 2^{d'} * (‖u‖₂^2)^2`. -/
theorem rademacher_fourth_moment_le {d' : ℕ} (u : Fin d' → ℝ) :
    ∑ y : Fin d' → Bool, (radDot y u) ^ 4 ≤ 3 * (2 ^ d' : ℝ) * (∑ i : Fin d', (u i) ^ 2) ^ 2 := by
  have hexp : ∀ y : Fin d' → Bool,
      (radDot y u) ^ 4 =
        ∑ i : Fin d', ∑ j : Fin d', ∑ k : Fin d', ∑ l : Fin d',
          (signR (y i) * signR (y j) * signR (y k) * signR (y l)) * (u i * u j * u k * u l) := by
    intro y
    have h4 : (radDot y u) ^ 4 =
        (radDot y u) * ((radDot y u) * ((radDot y u) * (radDot y u))) := by ring
    rw [h4]
    unfold radDot
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  simp_rw [hexp]
  -- Swap `∑ y` inside the 4-fold sum
  have hswap :
      ∑ y : Fin d' → Bool, ∑ i : Fin d', ∑ j : Fin d', ∑ k : Fin d', ∑ l : Fin d',
          (signR (y i) * signR (y j) * signR (y k) * signR (y l)) * (u i * u j * u k * u l) =
      ∑ i : Fin d', ∑ j : Fin d', ∑ k : Fin d', ∑ l : Fin d',
          (∑ y : Fin d' → Bool, signR (y i) * signR (y j) * signR (y k) * signR (y l)) *
            (u i * u j * u k * u l) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => (Finset.sum_mul _ _ _).symm
  rw [hswap]
  -- Pointwise domination by the 3 pairings!
  have hpt : ∀ i j k l : Fin d',
      (∑ y : Fin d' → Bool, signR (y i) * signR (y j) * signR (y k) * signR (y l)) *
          (u i * u j * u k * u l) ≤
      (2 ^ d' : ℝ) *
        ((if i = j ∧ k = l then (u i) ^ 2 * (u k) ^ 2 else 0) +
         (if i = k ∧ j = l then (u i) ^ 2 * (u j) ^ 2 else 0) +
         (if i = l ∧ j = k then (u i) ^ 2 * (u j) ^ 2 else 0)) := by
    intro i j k l
    by_cases h1 : i = j ∧ k = l
    · rcases h1 with ⟨rfl, rfl⟩
      have hsum : ∑ y : Fin d' → Bool, signR (y i) * signR (y i) * signR (y k) * signR (y k) =
          (2 ^ d' : ℝ) := by
        have hterm : ∀ y : Fin d' → Bool, signR (y i) * signR (y i) * signR (y k) * signR (y k) = 1 :=
          fun y => by rw [signR_mul_self, one_mul, signR_mul_self]
        simp_rw [hterm]
        simp [Finset.sum_const, Fintype.card_bool, Fintype.card_fin]
      rw [hsum]
      have hu : u i * u i * u k * u k = (u i) ^ 2 * (u k) ^ 2 := by ring
      rw [hu]
      simp only [and_self, ↓reduceIte]
      have hnn1 : 0 ≤ if i = k then (u i) ^ 2 * (u i) ^ 2 else 0 := by split_ifs <;> positivity
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) d']
    · by_cases h2 : i = k ∧ j = l
      · rcases h2 with ⟨rfl, rfl⟩
        have hsum : ∑ y : Fin d' → Bool, signR (y i) * signR (y j) * signR (y i) * signR (y j) =
            (2 ^ d' : ℝ) := by
          have hterm : ∀ y : Fin d' → Bool, signR (y i) * signR (y j) * signR (y i) * signR (y j) = 1 :=
            fun y => by
              calc
                signR (y i) * signR (y j) * signR (y i) * signR (y j)
                  = (signR (y i) * signR (y i)) * (signR (y j) * signR (y j)) := by ring
                _ = 1 := by rw [signR_mul_self, signR_mul_self, mul_one]
          simp_rw [hterm]
          simp [Finset.sum_const, Fintype.card_bool, Fintype.card_fin]
        rw [hsum]
        have hu : u i * u j * u i * u j = (u i) ^ 2 * (u j) ^ 2 := by ring
        rw [hu]
        simp only [h1, and_self, ↓reduceIte, zero_add]
        have hnn : 0 ≤ if i = j ∧ j = i then (u i) ^ 2 * (u j) ^ 2 else 0 := by split_ifs <;> positivity
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) d']
      · by_cases h3 : i = l ∧ j = k
        · rcases h3 with ⟨rfl, rfl⟩
          have hsum : ∑ y : Fin d' → Bool, signR (y i) * signR (y j) * signR (y j) * signR (y i) =
              (2 ^ d' : ℝ) := by
            have hterm : ∀ y : Fin d' → Bool, signR (y i) * signR (y j) * signR (y j) * signR (y i) = 1 :=
              fun y => by
                calc
                  signR (y i) * signR (y j) * signR (y j) * signR (y i)
                    = (signR (y i) * signR (y i)) * (signR (y j) * signR (y j)) := by ring
                  _ = 1 := by rw [signR_mul_self, signR_mul_self, mul_one]
            simp_rw [hterm]
            simp [Finset.sum_const, Fintype.card_bool, Fintype.card_fin]
          rw [hsum]
          have hu : u i * u j * u j * u i = (u i) ^ 2 * (u j) ^ 2 := by ring
          rw [hu]
          simp only [h1, and_self, ↓reduceIte, zero_add]
          exact le_rfl
        · rw [sum_signR_four_eq_zero_of_unpaired h1 h2 h3, zero_mul]
          simp only [h1, h2, h3, ↓reduceIte, add_zero, mul_zero, le_rfl]
  calc
    ∑ i : Fin d', ∑ j : Fin d', ∑ k : Fin d', ∑ l : Fin d',
        (∑ y : Fin d' → Bool, signR (y i) * signR (y j) * signR (y k) * signR (y l)) *
          (u i * u j * u k * u l)
      ≤ ∑ i : Fin d', ∑ j : Fin d', ∑ k : Fin d', ∑ l : Fin d',
          (2 ^ d' : ℝ) *
            ((if i = j ∧ k = l then (u i) ^ 2 * (u k) ^ 2 else 0) +
             (if i = k ∧ j = l then (u i) ^ 2 * (u j) ^ 2 else 0) +
             (if i = l ∧ j = k then (u i) ^ 2 * (u j) ^ 2 else 0)) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => hpt i j k l
    _ = 3 * (2 ^ d' : ℝ) * (∑ i : Fin d', (u i) ^ 2) ^ 2 := by
        simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
        have hS1 :
            ∑ i : Fin d', ∑ j : Fin d', ∑ k : Fin d', ∑ l : Fin d',
                (if i = j ∧ k = l then (u i) ^ 2 * (u k) ^ 2 else 0) =
              (∑ i : Fin d', (u i) ^ 2) ^ 2 := by
          have hinner : ∀ i j k : Fin d',
              ∑ l : Fin d', (if i = j ∧ k = l then (u i) ^ 2 * (u k) ^ 2 else 0) =
                if i = j then (u i) ^ 2 * (u k) ^ 2 else 0 := by
            intro i j k
            rw [Finset.sum_eq_single k]
            · simp
            · intro l _ hl; simp [Ne.symm hl]
            · intro hm; exact absurd (Finset.mem_univ k) hm
          simp_rw [hinner]
          have hinner2 : ∀ i : Fin d',
              ∑ j : Fin d', ∑ k : Fin d', (if i = j then (u i) ^ 2 * (u k) ^ 2 else 0) =
                (u i) ^ 2 * ∑ k : Fin d', (u k) ^ 2 := by
            intro i
            rw [Finset.sum_eq_single i]
            · simp [← Finset.mul_sum]
            · intro j _ hj; simp [Ne.symm hj]
            · intro hm; exact absurd (Finset.mem_univ i) hm
          simp_rw [hinner2, ← Finset.sum_mul, sq]
        have hS2 :
            ∑ i : Fin d', ∑ j : Fin d', ∑ k : Fin d', ∑ l : Fin d',
                (if i = k ∧ j = l then (u i) ^ 2 * (u j) ^ 2 else 0) =
              (∑ i : Fin d', (u i) ^ 2) ^ 2 := by
          have hinner : ∀ i j k : Fin d',
              ∑ l : Fin d', (if i = k ∧ j = l then (u i) ^ 2 * (u j) ^ 2 else 0) =
                if i = k then (u i) ^ 2 * (u j) ^ 2 else 0 := by
            intro i j k
            rw [Finset.sum_eq_single j]
            · simp
            · intro l _ hl; simp [Ne.symm hl]
            · intro hm; exact absurd (Finset.mem_univ j) hm
          simp_rw [hinner]
          have hinner2 : ∀ i j : Fin d',
              ∑ k : Fin d', (if i = k then (u i) ^ 2 * (u j) ^ 2 else 0) = (u i) ^ 2 * (u j) ^ 2 := by
            intro i j
            rw [Finset.sum_eq_single i]
            · simp
            · intro k _ hk; simp [Ne.symm hk]
            · intro hm; exact absurd (Finset.mem_univ i) hm
          simp_rw [hinner2, ← Finset.mul_sum, ← Finset.sum_mul, sq]
        have hS3 :
            ∑ i : Fin d', ∑ j : Fin d', ∑ k : Fin d', ∑ l : Fin d',
                (if i = l ∧ j = k then (u i) ^ 2 * (u j) ^ 2 else 0) =
              (∑ i : Fin d', (u i) ^ 2) ^ 2 := by
          have hinner : ∀ i j k : Fin d',
              ∑ l : Fin d', (if i = l ∧ j = k then (u i) ^ 2 * (u j) ^ 2 else 0) =
                if j = k then (u i) ^ 2 * (u j) ^ 2 else 0 := by
            intro i j k
            rw [Finset.sum_eq_single i]
            · simp
            · intro l _ hl; simp [Ne.symm hl]
            · intro hm; exact absurd (Finset.mem_univ i) hm
          simp_rw [hinner]
          have hinner2 : ∀ i j : Fin d',
              ∑ k : Fin d', (if j = k then (u i) ^ 2 * (u j) ^ 2 else 0) = (u i) ^ 2 * (u j) ^ 2 := by
            intro i j
            rw [Finset.sum_eq_single j]
            · simp
            · intro k _ hk; simp [Ne.symm hk]
            · intro hm; exact absurd (Finset.mem_univ j) hm
          simp_rw [hinner2, ← Finset.mul_sum, ← Finset.sum_mul, sq]
        rw [hS1, hS2, hS3]; ring

/-- Single-row Paley–Zygmund lower bound for any nonzero vector `u`:
at least `(3 / 16) * 2^{d'}` rows `y ∈ {±1}^{d'}` satisfy `⟨y, u⟩^2 ≥ (1/4) ‖u‖₂^2`. -/
theorem rademacher_paley_zygmund_card {d' : ℕ} (u : Fin d' → ℝ)
    (hu : 0 < ∑ i : Fin d', (u i) ^ 2) :
    (3 / 16 : ℝ) * (2 ^ d' : ℝ) ≤
      ((Finset.univ.filter fun y : Fin d' → Bool =>
          (1 / 4 : ℝ) * (∑ i : Fin d', (u i) ^ 2) ≤ (radDot y u) ^ 2).card : ℝ) := by
  classical
  set N2 : ℝ := ∑ i : Fin d', (u i) ^ 2
  set S : Finset (Fin d' → Bool) :=
    Finset.univ.filter fun y => (1 / 4 : ℝ) * N2 ≤ (radDot y u) ^ 2
  have hE1 : ∑ y : Fin d' → Bool, (radDot y u) ^ 2 = (2 ^ d' : ℝ) * N2 :=
    rademacher_second_moment u
  have hE2 : ∑ y : Fin d' → Bool, ((radDot y u) ^ 2) ^ 2 ≤ 3 * (2 ^ d' : ℝ) * N2 ^ 2 := by
    have h4 : ∀ y : Fin d' → Bool, ((radDot y u) ^ 2) ^ 2 = (radDot y u) ^ 4 := fun y => by ring
    simp_rw [h4]
    exact rademacher_fourth_moment_le u
  -- Split `∑_y Z(y) = ∑_{y ∈ S} Z(y) + ∑_{y ∉ S} Z(y)`
  have hcompl :
      ∑ y ∈ Sᶜ, (radDot y u) ^ 2 ≤ (1 / 4 : ℝ) * (2 ^ d' : ℝ) * N2 := by
    calc
      ∑ y ∈ Sᶜ, (radDot y u) ^ 2
        ≤ ∑ _y ∈ Sᶜ, ((1 / 4 : ℝ) * N2) := by
          refine Finset.sum_le_sum fun y hy => ?_
          have hnot : y ∉ S := Finset.mem_compl.mp hy
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
          exact hnot.le
      _ = (Sᶜ.card : ℝ) * ((1 / 4 : ℝ) * N2) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 ^ d' : ℝ) * ((1 / 4 : ℝ) * N2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hcard : Sᶜ.card ≤ 2 ^ d' := by
            have := Finset.card_le_univ Sᶜ
            simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using this
          exact_mod_cast hcard
      _ = (1 / 4 : ℝ) * (2 ^ d' : ℝ) * N2 := by ring
  have hS_sum : (3 / 4 : ℝ) * (2 ^ d' : ℝ) * N2 ≤ ∑ y ∈ S, (radDot y u) ^ 2 := by
    have hsplit : ∑ y ∈ S, (radDot y u) ^ 2 + ∑ y ∈ Sᶜ, (radDot y u) ^ 2 =
        ∑ y : Fin d' → Bool, (radDot y u) ^ 2 := Finset.sum_add_sum_compl S _
    linarith
  -- Cauchy–Schwarz on `S`: `(∑_{y ∈ S} Z(y))^2 ≤ |S| * ∑_{y ∈ S} Z(y)^2 ≤ |S| * E2`
  have hCS : (∑ y ∈ S, (radDot y u) ^ 2) ^ 2 ≤
      (S.card : ℝ) * ∑ y ∈ S, ((radDot y u) ^ 2) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun y => (radDot y u) ^ 2)
    simpa [Finset.sum_const, nsmul_eq_mul] using h
  have hS_sq : ∑ y ∈ S, ((radDot y u) ^ 2) ^ 2 ≤ ∑ y : Fin d' → Bool, ((radDot y u) ^ 2) ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  have hcomb : ((3 / 4 : ℝ) * (2 ^ d' : ℝ) * N2) ^ 2 ≤ (S.card : ℝ) * (3 * (2 ^ d' : ℝ) * N2 ^ 2) := by
    calc
      ((3 / 4 : ℝ) * (2 ^ d' : ℝ) * N2) ^ 2
        ≤ (∑ y ∈ S, (radDot y u) ^ 2) ^ 2 := by
          have hnn : 0 ≤ (3 / 4 : ℝ) * (2 ^ d' : ℝ) * N2 := by positivity
          nlinarith
      _ ≤ (S.card : ℝ) * ∑ y ∈ S, ((radDot y u) ^ 2) ^ 2 := hCS
      _ ≤ (S.card : ℝ) * (3 * (2 ^ d' : ℝ) * N2 ^ 2) := by
          exact mul_le_mul_of_nonneg_left (hS_sq.trans hE2) (Nat.cast_nonneg _)
  have hpos : 0 < 3 * (2 ^ d' : ℝ) * N2 ^ 2 := by positivity
  nlinarith

/-- Helper: product of `m` independent copies of a finite weight function factors cleanly. -/
private lemma sum_pi_prod_eq_pow {α : Type*} [Fintype α] (m : ℕ) (w : α → ℝ) :
    ∑ f : Fin m → α, ∏ k : Fin m, w (f k) = (∑ x : α, w x) ^ m := by
  rw [← Fintype.prod_sum (fun (_ : Fin m) (x : α) => w x)]
  simp [Finset.prod_const]

/-- **Lemma 5.1 (Deterministic Paley–Zygmund Rademacher Matrix, 100% Unconditional)**:
for EVERY `d' ≥ 1` and `m_q = 400 * d'`, there exists a deterministic matrix
`Y : Fin (400 * d') → (Fin d' → Bool)` such that for EVERY pair `w, z : Fin d' → Bool`, at least
`40 * d'` (`= 0.10 * m_q`) rows `k` satisfy
`(|⟨y^{(k)}, sign(w) - sign(z)⟩|)^2 ≥ (1 / 4) * ‖sign(w) - sign(z)‖₂^2`
(equivalently `|⟨y^{(k)}, sign(w) - sign(z)⟩| ≥ (1 / 2) * ‖sign(w) - sign(z)‖₂`). -/
theorem lemma_paley_zygmund_matrix (d' : ℕ) (hd' : 1 ≤ d') :
    ∃ Y : Fin (400 * d') → (Fin d' → Bool),
      ∀ w z : Fin d' → Bool,
        40 * d' ≤
          (Finset.univ.filter fun k : Fin (400 * d') =>
            (1 / 4 : ℝ) * (∑ i : Fin d', (signR (w i) - signR (z i)) ^ 2) ≤
              (radDot (Y k) (fun i => signR (w i) - signR (z i))) ^ 2).card := by
  classical
  -- Encode all possible difference vectors `u ∈ {-2, 0, +2}^{d'}` via `c : Fin d' → Fin 3`.
  let diffVec : (Fin d' → Fin 3) → (Fin d' → ℝ) := fun c i =>
    match (c i).1 with
    | 0 => -2
    | 1 => 0
    | _ => 2
  let mq : ℕ := 400 * d'
  let isBadMat (c : Fin d' → Fin 3) (Y : Fin mq → (Fin d' → Bool)) : Prop :=
    (Finset.univ.filter fun k : Fin mq =>
      (1 / 4 : ℝ) * (∑ i : Fin d', (diffVec c i) ^ 2) ≤ (radDot (Y k) (diffVec c)) ^ 2).card < 40 * d'
  -- For any nonzero `c` (meaning `∃ i, (c i).1 ≠ 1`), bound the number of bad matrices by `< |Mat| / 3^{d'}`!
  have hbad_bound : ∀ c : Fin d' → Fin 3, (∃ i : Fin d', (c i).1 ≠ 1) →
      ((Finset.univ.filter fun Y : Fin mq → (Fin d' → Bool) => isBadMat c Y).card : ℝ) <
        ((2 ^ d' : ℝ) ^ mq) / (3 ^ d' : ℝ) := by
    intro c ⟨i₀, hi₀⟩
    have hnorm_pos : 0 < ∑ i : Fin d', (diffVec c i) ^ 2 := by
      have hterm : 0 < (diffVec c i₀) ^ 2 := by
        dsimp only [diffVec]
        have hlt := (c i₀).2
        match hval : (c i₀).1 with
        | 0 => norm_num
        | 1 => exact absurd hval hi₀
        | 2 => norm_num
        | _ + 3 => omega
      exact lt_of_lt_of_le hterm
        (Finset.single_le_sum (fun i _ => sq_nonneg (diffVec c i)) (Finset.mem_univ i₀))
    -- Single-row weight: `5/8` if row is good, `1` if row is bad.
    let goodRow (y : Fin d' → Bool) : Prop :=
      (1 / 4 : ℝ) * (∑ i : Fin d', (diffVec c i) ^ 2) ≤ (radDot y (diffVec c)) ^ 2
    let w (y : Fin d' → Bool) : ℝ := if goodRow y then (5 / 8 : ℝ) else 1
    have hw_nn : ∀ y, 0 ≤ w y := fun y => by dsimp only [w]; split_ifs <;> norm_num
    -- Single-row sum bound: `∑_y w y ≤ (119 / 128) * 2^{d'}`
    have hrow_sum : ∑ y : Fin d' → Bool, w y ≤ (119 / 128 : ℝ) * (2 ^ d' : ℝ) := by
      set G : Finset (Fin d' → Bool) := Finset.univ.filter goodRow
      have hG : (3 / 16 : ℝ) * (2 ^ d' : ℝ) ≤ (G.card : ℝ) :=
        rademacher_paley_zygmund_card (diffVec c) hnorm_pos
      have hsum_eq : ∑ y : Fin d' → Bool, w y = (2 ^ d' : ℝ) - (3 / 8 : ℝ) * (G.card : ℝ) := by
        have hrewrite : ∀ y : Fin d' → Bool,
            w y = 1 - if goodRow y then (3 / 8 : ℝ) else 0 := fun y => by
          dsimp only [w]; split_ifs <;> norm_num
        simp_rw [hrewrite, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one,
          Nat.cast_pow, Nat.cast_ofNat]
        congr 1
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
      linarith
    -- On every bad matrix `Y`, `∏_k w (Y k) ≥ (5 / 8) ^ (40 * d')`!
    have hbad_prod : ∀ Y : Fin mq → (Fin d' → Bool), isBadMat c Y →
        ((5 / 8 : ℝ) ^ (40 * d')) ≤ ∏ k : Fin mq, w (Y k) := by
      intro Y hY
      set K : Finset (Fin mq) := Finset.univ.filter fun k => goodRow (Y k)
      have hK_lt : K.card < 40 * d' := hY
      have hprod_eq : ∏ k : Fin mq, w (Y k) = (5 / 8 : ℝ) ^ K.card := by
        rw [← Finset.prod_mul_prod_compl K]
        have h1 : ∏ k ∈ K, w (Y k) = (5 / 8 : ℝ) ^ K.card := by
          have : ∀ k ∈ K, w (Y k) = (5 / 8 : ℝ) := by
            intro k hk; simp only [K, Finset.mem_filter, Finset.mem_univ, true_and] at hk
            simp [w, hk]
          rw [Finset.prod_congr rfl this, Finset.prod_const]
        have h2 : ∏ k ∈ Kᶜ, w (Y k) = 1 := by
          refine Finset.prod_eq_one fun k hk => ?_
          have hnot : ¬ goodRow (Y k) := by
            have := Finset.mem_compl.mp hk
            simpa [K] using this
          simp [w, hnot]
        rw [h1, h2, mul_one]
      rw [hprod_eq]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_of_lt hK_lt)
    -- Markov inequality on the finite sum over all matrices `Y`:
    set Bad := Finset.univ.filter fun Y : Fin mq → (Fin d' → Bool) => isBadMat c Y
    have hmarkov : (Bad.card : ℝ) * ((5 / 8 : ℝ) ^ (40 * d')) ≤
        ((119 / 128 : ℝ) * (2 ^ d' : ℝ)) ^ mq := by
      calc
        (Bad.card : ℝ) * ((5 / 8 : ℝ) ^ (40 * d'))
          = ∑ _Y ∈ Bad, ((5 / 8 : ℝ) ^ (40 * d')) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ Y ∈ Bad, ∏ k : Fin mq, w (Y k) :=
            Finset.sum_le_sum fun Y hY => hbad_prod Y (Finset.mem_filter.mp hY).2
        _ ≤ ∑ Y : Fin mq → (Fin d' → Bool), ∏ k : Fin mq, w (Y k) :=
            Finset.sum_le_univ_sum_of_nonneg fun Y => Finset.prod_nonneg fun k _ => hw_nn _
        _ = (∑ y : Fin d' → Bool, w y) ^ mq := sum_pi_prod_eq_pow mq w
        _ ≤ ((119 / 128 : ℝ) * (2 ^ d' : ℝ)) ^ mq :=
            pow_le_pow_left₀ (Finset.sum_nonneg fun y _ => hw_nn y) hrow_sum mq
    -- Numerical ratio: `((119/128)^10 / (5/8))^40 < 1/3`!
    have hnum : (((119 / 128 : ℝ) ^ 10) / (5 / 8)) ^ 40 < (1 / 3 : ℝ) := by norm_num
    have hnum_pow : ((((119 / 128 : ℝ) ^ 10) / (5 / 8)) ^ 40) ^ d' < (1 / 3 : ℝ) ^ d' :=
      pow_lt_pow_left₀ hnum (by positivity) (by omega)
    have hpow_alg :
        ((119 / 128 : ℝ) ^ mq) / ((5 / 8 : ℝ) ^ (40 * d')) =
          ((((119 / 128 : ℝ) ^ 10) / (5 / 8)) ^ 40) ^ d' := by
      have hmq : mq = 10 * (40 * d') := by omega
      rw [hmq, pow_mul, ← div_pow, pow_mul]
    rw [lt_div_iff₀ (by positivity)]
    have h58_pos : (0 : ℝ) < (5 / 8 : ℝ) ^ (40 * d') := by positivity
    have hbad_div : (Bad.card : ℝ) ≤
        ((((119 / 128 : ℝ) ^ 10) / (5 / 8)) ^ 40) ^ d' * ((2 ^ d' : ℝ) ^ mq) := by
      rw [← hpow_alg, div_mul_eq_mul_div, le_div_iff₀ h58_pos, ← mul_pow]
      exact hmarkov
    have hstrict :
        ((((119 / 128 : ℝ) ^ 10) / (5 / 8)) ^ 40) ^ d' * ((2 ^ d' : ℝ) ^ mq) <
          (1 / 3 : ℝ) ^ d' * ((2 ^ d' : ℝ) ^ mq) :=
      mul_lt_mul_of_pos_right hnum_pow (by positivity)
    have h3 : (3 ^ d' : ℝ) * ((1 / 3 : ℝ) ^ d' * ((2 ^ d' : ℝ) ^ mq)) = (2 ^ d' : ℝ) ^ mq := by
      rw [← mul_assoc, ← mul_pow]; norm_num
    have hlt_final : (Bad.card : ℝ) * (3 ^ d' : ℝ) < (2 ^ d' : ℝ) ^ mq := by
      calc
        (Bad.card : ℝ) * (3 ^ d' : ℝ)
          < ((1 / 3 : ℝ) ^ d' * ((2 ^ d' : ℝ) ^ mq)) * (3 ^ d' : ℝ) :=
            mul_lt_mul_of_pos_right (lt_of_le_of_lt hbad_div hstrict) (by positivity)
        _ = (3 ^ d' : ℝ) * ((1 / 3 : ℝ) ^ d' * ((2 ^ d' : ℝ) ^ mq)) := by ring
        _ = (2 ^ d' : ℝ) ^ mq := h3
    linarith
  -- Union bound over ALL nonzero `c : Fin d' → Fin 3` (at most `3^{d'}` of them, and in fact `3^{d'} - 1`!)
  set NonzeroC : Finset (Fin d' → Fin 3) :=
    Finset.univ.filter fun c => ∃ i : Fin d', (c i).1 ≠ 1
  set TotalBad : Finset (Fin mq → (Fin d' → Bool)) :=
    NonzeroC.biUnion fun c => Finset.univ.filter fun Y => isBadMat c Y
  have hNonzero_pos : NonzeroC.Nonempty := by
    refine ⟨fun _ => ⟨0, by omega⟩, ?_⟩
    simp only [NonzeroC, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨⟨0, hd'⟩, by norm_num⟩
  have hTotalBad_lt : (TotalBad.card : ℝ) < (2 ^ d' : ℝ) ^ mq := by
    have hcard_le : TotalBad.card ≤ ∑ c ∈ NonzeroC, (Finset.univ.filter fun Y => isBadMat c Y).card :=
      Finset.card_biUnion_le
    have hcard_leR : (TotalBad.card : ℝ) ≤
        ∑ c ∈ NonzeroC, ((Finset.univ.filter fun Y => isBadMat c Y).card : ℝ) := by
      exact_mod_cast hcard_le
    have hsum_lt :
        ∑ c ∈ NonzeroC, ((Finset.univ.filter fun Y => isBadMat c Y).card : ℝ) <
          ∑ _c ∈ NonzeroC, (((2 ^ d' : ℝ) ^ mq) / (3 ^ d' : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty hNonzero_pos fun c hc =>
        hbad_bound c (Finset.mem_filter.mp hc).2
    have hNonzero_card : (NonzeroC.card : ℝ) ≤ (3 ^ d' : ℝ) := by
      have hle : NonzeroC.card ≤ 3 ^ d' := by
        have := Finset.card_le_univ NonzeroC
        simpa [Fintype.card_fun, Fintype.card_fin] using this
      exact_mod_cast hle
    have hrhs_le :
        ∑ _c ∈ NonzeroC, (((2 ^ d' : ℝ) ^ mq) / (3 ^ d' : ℝ)) ≤ (2 ^ d' : ℝ) ^ mq := by
      rw [Finset.sum_const, nsmul_eq_mul]
      calc
        (NonzeroC.card : ℝ) * (((2 ^ d' : ℝ) ^ mq) / (3 ^ d' : ℝ))
          ≤ (3 ^ d' : ℝ) * (((2 ^ d' : ℝ) ^ mq) / (3 ^ d' : ℝ)) :=
            mul_le_mul_of_nonneg_right hNonzero_card (by positivity)
        _ = (2 ^ d' : ℝ) ^ mq := by field_simp
    exact lt_of_le_of_lt hcard_leR (lt_of_lt_of_le hsum_lt hrhs_le)
  -- Since `TotalBad.card < |Fin mq → (Fin d' → Bool)|`, there exists a matrix `Y ∉ TotalBad`!
  have hcard_all : Fintype.card (Fin mq → (Fin d' → Bool)) = (2 ^ d') ^ mq := by
    simp [Fintype.card_bool, Fintype.card_fin]
  have hlt_nat : TotalBad.card < (Finset.univ : Finset (Fin mq → (Fin d' → Bool))).card := by
    rw [Finset.card_univ, hcard_all]
    exact_mod_cast hTotalBad_lt
  obtain ⟨Y, _, hY_not_bad⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_nat
  refine ⟨Y, fun w z => ?_⟩
  by_cases hwz : w = z
  · subst hwz
    have hzero : ∀ k : Fin mq,
        (1 / 4 : ℝ) * (∑ i : Fin d', (signR (w i) - signR (w i)) ^ 2) ≤
          (radDot (Y k) (fun i => signR (w i) - signR (w i))) ^ 2 := fun k => by
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero, mul_zero]
      exact sq_nonneg _
    have hall : (Finset.univ.filter fun k : Fin mq =>
        (1 / 4 : ℝ) * (∑ i : Fin d', (signR (w i) - signR (w i)) ^ 2) ≤
          (radDot (Y k) (fun i => signR (w i) - signR (w i))) ^ 2) = Finset.univ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact hzero k
    rw [hall, Finset.card_univ, Fintype.card_fin]
    omega
  · -- Construct `c : Fin d' → Fin 3` realizing `signR (w i) - signR (z i)`
    let c : Fin d' → Fin 3 := fun i =>
      if w i = z i then ⟨1, by omega⟩
      else if w i = true then ⟨2, by omega⟩
      else ⟨0, by omega⟩
    have hc_eq : diffVec c = fun i => signR (w i) - signR (z i) := by
      funext i
      dsimp only [diffVec, c]
      cases hw : w i <;> cases hz : z i <;> norm_num [signR]
    have hc_nz : c ∈ NonzeroC := by
      simp only [NonzeroC, Finset.mem_filter, Finset.mem_univ, true_and]
      have hne : ∃ i : Fin d', w i ≠ z i := by
        by_contra hall
        push Not at hall
        exact hwz (funext hall)
      rcases hne with ⟨i, hi⟩
      refine ⟨i, ?_⟩
      dsimp only [c]
      cases hw : w i <;> cases hz : z i <;> simp [hw, hz] at hi ⊢
    have hnot : ¬ isBadMat c Y := by
      intro hbad
      exact hY_not_bad (Finset.mem_biUnion.mpr ⟨c, hc_nz, by simp [hbad]⟩)
    dsimp only [isBadMat] at hnot
    rw [hc_eq] at hnot
    exact Nat.le_of_not_lt hnot

/-! #### 5.2 Twin-Block Stream Construction and Exact Bilinear `F_p` Identity -/

/-- Frequency moment `F_p(σ) = ∑_{u : Fin d} (freq σ u)^p` with the convention `0^p = 0`
(in particular `F_0(σ)` is the exact number of distinct items with positive frequency!). -/
noncomputable def freqMoment {d : ℕ} (p : ℝ) (σ : EventStream (Fin d)) : ℝ :=
  ∑ u : Fin d, if σ.count u = 0 then 0 else ((σ.count u : ℝ) ^ p)

/-- Active block item `B_j[r] = 2 * j * b + r` in `Fin d`. -/
def activeItem {d b d' : ℕ} (hfit : 2 * b * d' ≤ d) (j : Fin d') (r : Fin b) : Fin d :=
  ⟨2 * j.1 * b + r.1, by
    have h1 : 2 * j.1 * b + r.1 < (2 * j.1 + 1) * b := by nlinarith [r.2]
    have h2 : (2 * j.1 + 1) * b ≤ 2 * b * d' := by
      have hj : j.1 + 1 ≤ d' := j.2
      nlinarith
    omega⟩

/-- Twin block item `B'_j[r] = (2 * j + 1) * b + r` in `Fin d`. -/
def twinItem {d b d' : ℕ} (hfit : 2 * b * d' ≤ d) (j : Fin d') (r : Fin b) : Fin d :=
  ⟨(2 * j.1 + 1) * b + r.1, by
    have h1 : (2 * j.1 + 1) * b + r.1 < (2 * j.1 + 2) * b := by nlinarith [r.2]
    have h2 : (2 * j.1 + 2) * b ≤ 2 * b * d' := by
      have hj : j.1 + 1 ≤ d' := j.2
      nlinarith
    omega⟩

lemma activeItem_ne_twinItem {d b d' : ℕ} (hfit : 2 * b * d' ≤ d)
    (j₁ j₂ : Fin d') (r₁ r₂ : Fin b) :
    activeItem hfit j₁ r₁ ≠ twinItem hfit j₂ r₂ := by
  intro h
  have hv : 2 * j₁.1 * b + r₁.1 = (2 * j₂.1 + 1) * b + r₂.1 := congrArg Fin.val h
  have hb0 : 0 < b := Nat.zero_lt_of_lt r₁.2
  have hdiv : (r₁.1 + b * (2 * j₁.1)) / b = (r₂.1 + b * (2 * j₂.1 + 1)) / b := by
    have : r₁.1 + b * (2 * j₁.1) = r₂.1 + b * (2 * j₂.1 + 1) := by linarith
    exact congrArg (· / b) this
  rw [Nat.add_mul_div_left _ _ hb0, Nat.div_eq_of_lt r₁.2, zero_add,
      Nat.add_mul_div_left _ _ hb0, Nat.div_eq_of_lt r₂.2, zero_add] at hdiv
  omega

lemma activeItem_injective {d b d' : ℕ} (hfit : 2 * b * d' ≤ d) :
    Function.Injective (fun p : Fin d' × Fin b => activeItem hfit p.1 p.2) := by
  rintro ⟨j₁, r₁⟩ ⟨j₂, r₂⟩ h
  have hv : 2 * j₁.1 * b + r₁.1 = 2 * j₂.1 * b + r₂.1 := congrArg Fin.val h
  have hb0 : 0 < b := Nat.zero_lt_of_lt r₁.2
  have hdiv : (r₁.1 + b * (2 * j₁.1)) / b = (r₂.1 + b * (2 * j₂.1)) / b := by
    have : r₁.1 + b * (2 * j₁.1) = r₂.1 + b * (2 * j₂.1) := by linarith
    exact congrArg (· / b) this
  rw [Nat.add_mul_div_left _ _ hb0, Nat.div_eq_of_lt r₁.2, zero_add,
      Nat.add_mul_div_left _ _ hb0, Nat.div_eq_of_lt r₂.2, zero_add] at hdiv
  have hj : j₁.1 = j₂.1 := by omega
  have hr : r₁.1 = r₂.1 := by nlinarith
  exact Prod.ext (Fin.ext hj) (Fin.ext hr)

lemma twinItem_injective {d b d' : ℕ} (hfit : 2 * b * d' ≤ d) :
    Function.Injective (fun p : Fin d' × Fin b => twinItem hfit p.1 p.2) := by
  rintro ⟨j₁, r₁⟩ ⟨j₂, r₂⟩ h
  have hv : (2 * j₁.1 + 1) * b + r₁.1 = (2 * j₂.1 + 1) * b + r₂.1 := congrArg Fin.val h
  have hb0 : 0 < b := Nat.zero_lt_of_lt r₁.2
  have hdiv : (r₁.1 + b * (2 * j₁.1 + 1)) / b = (r₂.1 + b * (2 * j₂.1 + 1)) / b := by
    have : r₁.1 + b * (2 * j₁.1 + 1) = r₂.1 + b * (2 * j₂.1 + 1) := by linarith
    exact congrArg (· / b) this
  rw [Nat.add_mul_div_left _ _ hb0, Nat.div_eq_of_lt r₁.2, zero_add,
      Nat.add_mul_div_left _ _ hb0, Nat.div_eq_of_lt r₂.2, zero_add] at hdiv
  have hj : j₁.1 = j₂.1 := by omega
  have hr : r₁.1 = r₂.1 := by nlinarith
  exact Prod.ext (Fin.ext hj) (Fin.ext hr)

/-- Fixed-length twin-block prefix `σ₁(x̃) : Fin (d' * (b * m)) → Fin d` (deterministic length
`t₀ = d' * (b * m)`): for each block `j ∈ Fin d'`, emit `m` copies of `activeItem j r` if
`x̃ j = true`, else `m` copies of `twinItem j r`. -/
def twinPrefixVec {d b m d' : ℕ} (hfit : 2 * b * d' ≤ d) (hb : 0 < b) (hm : 0 < m)
    (xTilde : Fin d' → Bool) (pos : Fin (d' * (b * m))) : Fin d :=
  let bm := b * m
  have hbm : 0 < bm := Nat.mul_pos hb hm
  let j : Fin d' := ⟨pos.1 / bm, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq pos.2 (Nat.mul_comm d' bm))⟩
  let rem := pos.1 % bm
  let r : Fin b := ⟨rem / m, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (Nat.mod_lt pos.1 hbm) (Nat.mul_comm b m))⟩
  if xTilde j then activeItem hfit j r else twinItem hfit j r

/-- Twin-block prefix as a `List (Fin d)` of exact length `d' * (b * m)`. -/
def twinPrefix {d b m d' : ℕ} (hfit : 2 * b * d' ≤ d) (hb : 0 < b) (hm : 0 < m)
    (xTilde : Fin d' → Bool) : EventStream (Fin d) :=
  List.ofFn (twinPrefixVec hfit hb hm xTilde)

lemma twinPrefix_length {d b m d' : ℕ} (hfit : 2 * b * d' ≤ d) (hb : 0 < b) (hm : 0 < m)
    (xTilde : Fin d' → Bool) :
    (twinPrefix hfit hb hm xTilde).length = d' * (b * m) := by
  simp [twinPrefix]

/-- Flipping a single coordinate `x̃_j` changes at most `b * m` entries of `twinPrefixVec x̃`
(Hamming distance `≤ b * m`). -/
theorem twinPrefixVec_hammingDist_le {d b m d' : ℕ} (hfit : 2 * b * d' ≤ d) (hb : 0 < b) (hm : 0 < m)
    {x₁ x₂ : Fin d' → Bool} (hadj : HammingAdj x₁ x₂) :
    HammingDist (twinPrefixVec hfit hb hm x₁) (twinPrefixVec hfit hb hm x₂) ≤ b * m := by
  have hbm : 0 < b * m := Nat.mul_pos hb hm
  by_cases hEq : x₁ = x₂
  · subst hEq
    simp only [HammingDist, hammingDist, ne_eq, not_true_eq_false, Finset.filter_false,
      Finset.card_empty, Nat.zero_le]
  · have hpos : 0 < HammingDist x₁ x₂ := Nat.pos_of_ne_zero (mt HammingDist_eq_zero.mp hEq)
    have hcard1 : (Finset.univ.filter (fun j : Fin d' => x₁ j ≠ x₂ j)).card = 1 :=
      le_antisymm hadj hpos
    obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hcard1
    -- Direct injective map from differing positions into `Fin (b * m)` via `pos ↦ pos.1 % (b * m)`!
    unfold HammingDist hammingDist
    have hcard_le :
        (Finset.univ.filter fun pos : Fin (d' * (b * m)) =>
            twinPrefixVec hfit hb hm x₁ pos ≠ twinPrefixVec hfit hb hm x₂ pos).card ≤
          (Finset.univ : Finset (Fin (b * m))).card := by
      refine Finset.card_le_card_of_injOn (fun pos => ⟨pos.1 % (b * m), Nat.mod_lt pos.1 hbm⟩)
        (fun _ _ => Finset.mem_univ _) ?_
      intro p₁ hp₁ p₂ hp₂ hmod
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      have hdiv_eq : ∀ p : Fin (d' * (b * m)),
          twinPrefixVec hfit hb hm x₁ p ≠ twinPrefixVec hfit hb hm x₂ p →
          p.1 / (b * m) = j₀.1 := by
        intro p hp
        have hjlt : p.1 / (b * m) < d' :=
          Nat.div_lt_of_lt_mul (lt_of_lt_of_eq p.2 (Nat.mul_comm d' (b * m)))
        have hne_x : x₁ ⟨p.1 / (b * m), hjlt⟩ ≠ x₂ ⟨p.1 / (b * m), hjlt⟩ := by
          intro hsame
          apply hp
          unfold twinPrefixVec
          dsimp only
          rw [hsame]
        have hmem : (⟨p.1 / (b * m), hjlt⟩ : Fin d') ∈
            Finset.univ.filter (fun j : Fin d' => x₁ j ≠ x₂ j) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hne_x
        rw [hj₀, Finset.mem_singleton] at hmem
        exact congrArg Fin.val hmem
      have hd1 := hdiv_eq p₁ hp₁
      have hd2 := hdiv_eq p₂ hp₂
      have hm12 : p₁.1 % (b * m) = p₂.1 % (b * m) := congrArg Fin.val hmod
      have heq1 := Nat.div_add_mod p₁.1 (b * m)
      have heq2 := Nat.div_add_mod p₂.1 (b * m)
      rw [hd1] at heq1
      rw [hd2] at heq2
      exact Fin.ext (by omega)
    simpa [Finset.card_univ, Fintype.card_fin] using hcard_le

/-- Twin-block suffix `σ₂(ỹ)` of length `≤ d' * (b * m)`: for each `j` with `ỹ j = true`, emit `m`
copies of each `activeItem j r` (`r ∈ Fin b`). -/
def twinSuffix {d b m d' : ℕ} (hfit : 2 * b * d' ≤ d) (yTilde : Fin d' → Bool) :
    EventStream (Fin d) :=
  (List.finRange d').flatMap fun j =>
    if yTilde j then
      (List.finRange b).flatMap fun r => List.replicate m (activeItem hfit j r)
    else []

lemma twinSuffix_length_le {d b m d' : ℕ} (hfit : 2 * b * d' ≤ d) (yTilde : Fin d' → Bool) :
    (twinSuffix (m := m) hfit yTilde).length ≤ d' * (b * m) := by
  unfold twinSuffix
  rw [List.length_flatMap]
  have hle : ∀ j ∈ List.finRange d',
      (if yTilde j then (List.finRange b).flatMap (fun r => List.replicate m (activeItem hfit j r))
       else []).length ≤ b * m := by
    intro j _
    split_ifs
    · rw [List.length_flatMap]
      have hmap : List.map (fun r : Fin b => (List.replicate m (activeItem hfit j r)).length)
          (List.finRange b) = List.replicate b m := by
        simp [List.map_const']
      rw [hmap, List.sum_replicate, smul_eq_mul]
    · simp
  calc
    (List.map (fun j => (if yTilde j then (List.finRange b).flatMap
          (fun r => List.replicate m (activeItem hfit j r)) else []).length)
        (List.finRange d')).sum
      ≤ (List.map (fun _ : Fin d' => b * m) (List.finRange d')).sum := by
        have hpw : ∀ (l : List (Fin d')) (f g : Fin d' → ℕ),
            (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum := by
          intro l f g hfg
          induction l with
          | nil => simp
          | cons a rest ih =>
            simp only [List.map_cons, List.sum_cons]
            exact Nat.add_le_add (hfg a (List.mem_cons_self ..))
              (ih fun x hx => hfg x (List.mem_cons_of_mem _ hx))
        exact hpw _ _ _ hle
    _ = d' * (b * m) := by simp [List.map_const', List.sum_replicate]

/-- Helper: exact `List.count` on `List.ofFn f` equals the cardinality of the matching `Finset.filter`. -/
private lemma list_count_ofFn_eq_card {α : Type*} [DecidableEq α] {n : ℕ} (f : Fin n → α) (a : α) :
    (List.ofFn f).count a = (Finset.univ.filter fun i : Fin n => f i = a).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.count_cons, Fin.card_filter_univ_succ, ih (fun i => f i.succ)]
    by_cases h : f 0 = a
    · simp [h, Nat.add_comm]
    · simp [h]

/-- Exact item count in `twinPrefix`: `activeItem j r` has count `m` if `x̃ j = true` else `0`;
`twinItem j r` has count `0` if `x̃ j = true` else `m`; every other item has count `0`. -/
lemma twinPrefix_count_active {d b m d' : ℕ} (hfit : 2 * b * d' ≤ d) (hb : 0 < b) (hm : 0 < m)
    (xTilde : Fin d' → Bool) (j : Fin d') (r : Fin b) :
    (twinPrefix hfit hb hm xTilde).count (activeItem hfit j r) = if xTilde j then m else 0 := by
  have hbm : 0 < b * m := Nat.mul_pos hb hm
  unfold twinPrefix
  rw [list_count_ofFn_eq_card]
  let emb : Fin m ↪ Fin (d' * (b * m)) :=
    ⟨fun t =>
      ⟨j.1 * (b * m) + (r.1 * m + t.1), by
        have h1 : r.1 * m + t.1 < b * m := by
          have : r.1 * m + t.1 < (r.1 + 1) * m := by rw [Nat.add_mul, one_mul]; omega
          exact lt_of_lt_of_le this (Nat.mul_le_mul_right m r.2)
        have h2 : j.1 * (b * m) + (r.1 * m + t.1) < (j.1 + 1) * (b * m) := by
          rw [Nat.add_mul, one_mul]; omega
        exact lt_of_lt_of_le h2 (Nat.mul_le_mul_right (b * m) j.2)⟩,
      fun t₁ t₂ h => Fin.ext (by have hv := congrArg Fin.val h; dsimp only at hv; omega)⟩
  have hfilt :
      Finset.univ.filter (fun pos : Fin (d' * (b * m)) =>
          twinPrefixVec hfit hb hm xTilde pos = activeItem hfit j r) =
      if xTilde j then (Finset.univ : Finset (Fin m)).map emb else ∅ := by
    ext pos
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hxj : xTilde j = true
    · simp only [hxj, ↓reduceIte, Finset.mem_map, Finset.mem_univ, true_and]
      constructor
      · intro hEq
        unfold twinPrefixVec at hEq
        dsimp only at hEq
        split_ifs at hEq with hxpos
        · have hinj := activeItem_injective hfit
            (show (fun p : Fin d' × Fin b => activeItem hfit p.1 p.2)
                (⟨pos.1 / (b * m), _⟩, ⟨(pos.1 % (b * m)) / m, _⟩) =
              (fun p : Fin d' × Fin b => activeItem hfit p.1 p.2) (j, r) from hEq)
          have hj_eq : pos.1 / (b * m) = j.1 := congrArg (fun p => p.1.1) hinj
          have hr_eq : (pos.1 % (b * m)) / m = r.1 := congrArg (fun p => p.2.1) hinj
          refine ⟨⟨(pos.1 % (b * m)) % m, Nat.mod_lt _ hm⟩, Fin.ext ?_⟩
          change j.1 * (b * m) + (r.1 * m + (pos.1 % (b * m)) % m) = pos.1
          have h1 := Nat.div_add_mod pos.1 (b * m)
          have h2 := Nat.div_add_mod (pos.1 % (b * m)) m
          nlinarith
        · exact absurd hEq.symm (activeItem_ne_twinItem hfit _ _ _ _)
      · rintro ⟨t, rfl⟩
        unfold twinPrefixVec
        change (if xTilde ⟨(j.1 * (b * m) + (r.1 * m + t.1)) / (b * m), _⟩ then
            activeItem hfit ⟨(j.1 * (b * m) + (r.1 * m + t.1)) / (b * m), _⟩
              ⟨((j.1 * (b * m) + (r.1 * m + t.1)) % (b * m)) / m, _⟩
          else
            twinItem hfit ⟨(j.1 * (b * m) + (r.1 * m + t.1)) / (b * m), _⟩
              ⟨((j.1 * (b * m) + (r.1 * m + t.1)) % (b * m)) / m, _⟩) = activeItem hfit j r
        have hrem_lt : r.1 * m + t.1 < b * m := by
          have : r.1 * m + t.1 < (r.1 + 1) * m := by rw [Nat.add_mul, one_mul]; omega
          exact lt_of_lt_of_le this (Nat.mul_le_mul_right m r.2)
        have hdiv : (j.1 * (b * m) + (r.1 * m + t.1)) / (b * m) = j.1 := by
          rw [Nat.add_comm, Nat.mul_comm j.1 (b * m), Nat.add_mul_div_left _ _ hbm,
              Nat.div_eq_of_lt hrem_lt, zero_add]
        have hmod : (j.1 * (b * m) + (r.1 * m + t.1)) % (b * m) = r.1 * m + t.1 := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrem_lt]
        have hrdiv : (r.1 * m + t.1) / m = r.1 := by
          rw [Nat.add_comm, Nat.mul_comm r.1 m, Nat.add_mul_div_left _ _ hm,
              Nat.div_eq_of_lt t.2, zero_add]
        have h1 : (⟨(j.1 * (b * m) + (r.1 * m + t.1)) / (b * m), by rw [hdiv]; exact j.2⟩ : Fin d') = j :=
          Fin.ext hdiv
        have h2 : (⟨((j.1 * (b * m) + (r.1 * m + t.1)) % (b * m)) / m, by rw [hmod, hrdiv]; exact r.2⟩ : Fin b) = r :=
          Fin.ext (by dsimp only; rw [hmod, hrdiv])
        simp only [h1, hxj, ↓reduceIte, h2]
    · have hxj' : xTilde j = false := Bool.eq_false_iff.mpr hxj
      simp only [hxj', Bool.false_eq_true, ↓reduceIte, Finset.notMem_empty, iff_false]
      intro hEq
      unfold twinPrefixVec at hEq
      dsimp only at hEq
      split_ifs at hEq with hxpos
      · have hinj := activeItem_injective hfit
          (show (fun p : Fin d' × Fin b => activeItem hfit p.1 p.2)
              (⟨pos.1 / (b * m), _⟩, ⟨(pos.1 % (b * m)) / m, _⟩) =
            (fun p : Fin d' × Fin b => activeItem hfit p.1 p.2) (j, r) from hEq)
        have hj_eq : (⟨pos.1 / (b * m), _⟩ : Fin d') = j := (Prod.mk.inj hinj).1
        rw [hj_eq] at hxpos
        exact hxj hxpos
      · exact activeItem_ne_twinItem hfit _ _ _ _ hEq.symm
  rw [hfilt]
  split_ifs <;> simp

lemma twinPrefix_count_twin {d b m d' : ℕ} (hfit : 2 * b * d' ≤ d) (hb : 0 < b) (hm : 0 < m)
    (xTilde : Fin d' → Bool) (j : Fin d') (r : Fin b) :
    (twinPrefix hfit hb hm xTilde).count (twinItem hfit j r) = if xTilde j then 0 else m := by
  have hbm : 0 < b * m := Nat.mul_pos hb hm
  unfold twinPrefix
  rw [list_count_ofFn_eq_card]
  let emb : Fin m ↪ Fin (d' * (b * m)) :=
    ⟨fun t =>
      ⟨j.1 * (b * m) + (r.1 * m + t.1), by
        have h1 : r.1 * m + t.1 < b * m := by
          have : r.1 * m + t.1 < (r.1 + 1) * m := by rw [Nat.add_mul, one_mul]; omega
          exact lt_of_lt_of_le this (Nat.mul_le_mul_right m r.2)
        have h2 : j.1 * (b * m) + (r.1 * m + t.1) < (j.1 + 1) * (b * m) := by
          rw [Nat.add_mul, one_mul]; omega
        exact lt_of_lt_of_le h2 (Nat.mul_le_mul_right (b * m) j.2)⟩,
      fun t₁ t₂ h => Fin.ext (by have hv := congrArg Fin.val h; dsimp only at hv; omega)⟩
  have hfilt :
      Finset.univ.filter (fun pos : Fin (d' * (b * m)) =>
          twinPrefixVec hfit hb hm xTilde pos = twinItem hfit j r) =
      if xTilde j then ∅ else (Finset.univ : Finset (Fin m)).map emb := by
    ext pos
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hxj : xTilde j = true
    · simp only [hxj, ↓reduceIte, Finset.notMem_empty, iff_false]
      intro hEq
      unfold twinPrefixVec at hEq
      dsimp only at hEq
      split_ifs at hEq with hxpos
      · exact activeItem_ne_twinItem hfit _ _ _ _ hEq
      · have hinj := twinItem_injective hfit
          (show (fun p : Fin d' × Fin b => twinItem hfit p.1 p.2)
              (⟨pos.1 / (b * m), _⟩, ⟨(pos.1 % (b * m)) / m, _⟩) =
            (fun p : Fin d' × Fin b => twinItem hfit p.1 p.2) (j, r) from hEq)
        have hj_eq : (⟨pos.1 / (b * m), _⟩ : Fin d') = j := (Prod.mk.inj hinj).1
        rw [hj_eq] at hxpos
        exact hxpos hxj
    · have hxj' : xTilde j = false := Bool.eq_false_iff.mpr hxj
      simp only [hxj', Bool.false_eq_true, ↓reduceIte, Finset.mem_map, Finset.mem_univ, true_and]
      constructor
      · intro hEq
        unfold twinPrefixVec at hEq
        dsimp only at hEq
        split_ifs at hEq with hxpos
        · exact absurd hEq (activeItem_ne_twinItem hfit _ _ _ _)
        · have hinj := twinItem_injective hfit
            (show (fun p : Fin d' × Fin b => twinItem hfit p.1 p.2)
                (⟨pos.1 / (b * m), _⟩, ⟨(pos.1 % (b * m)) / m, _⟩) =
              (fun p : Fin d' × Fin b => twinItem hfit p.1 p.2) (j, r) from hEq)
          have hj_eq : pos.1 / (b * m) = j.1 := congrArg (fun p => p.1.1) hinj
          have hr_eq : (pos.1 % (b * m)) / m = r.1 := congrArg (fun p => p.2.1) hinj
          refine ⟨⟨(pos.1 % (b * m)) % m, Nat.mod_lt _ hm⟩, Fin.ext ?_⟩
          change j.1 * (b * m) + (r.1 * m + (pos.1 % (b * m)) % m) = pos.1
          have h1 := Nat.div_add_mod pos.1 (b * m)
          have h2 := Nat.div_add_mod (pos.1 % (b * m)) m
          nlinarith
      · rintro ⟨t, rfl⟩
        unfold twinPrefixVec
        change (if xTilde ⟨(j.1 * (b * m) + (r.1 * m + t.1)) / (b * m), _⟩ then
            activeItem hfit ⟨(j.1 * (b * m) + (r.1 * m + t.1)) / (b * m), _⟩
              ⟨((j.1 * (b * m) + (r.1 * m + t.1)) % (b * m)) / m, _⟩
          else
            twinItem hfit ⟨(j.1 * (b * m) + (r.1 * m + t.1)) / (b * m), _⟩
              ⟨((j.1 * (b * m) + (r.1 * m + t.1)) % (b * m)) / m, _⟩) = twinItem hfit j r
        have hrem_lt : r.1 * m + t.1 < b * m := by
          have : r.1 * m + t.1 < (r.1 + 1) * m := by rw [Nat.add_mul, one_mul]; omega
          exact lt_of_lt_of_le this (Nat.mul_le_mul_right m r.2)
        have hdiv : (j.1 * (b * m) + (r.1 * m + t.1)) / (b * m) = j.1 := by
          rw [Nat.add_comm, Nat.mul_comm j.1 (b * m), Nat.add_mul_div_left _ _ hbm,
              Nat.div_eq_of_lt hrem_lt, zero_add]
        have hmod : (j.1 * (b * m) + (r.1 * m + t.1)) % (b * m) = r.1 * m + t.1 := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrem_lt]
        have hrdiv : (r.1 * m + t.1) / m = r.1 := by
          rw [Nat.add_comm, Nat.mul_comm r.1 m, Nat.add_mul_div_left _ _ hm,
              Nat.div_eq_of_lt t.2, zero_add]
        have h1 : (⟨(j.1 * (b * m) + (r.1 * m + t.1)) / (b * m), by rw [hdiv]; exact j.2⟩ : Fin d') = j :=
          Fin.ext hdiv
        have h2 : (⟨((j.1 * (b * m) + (r.1 * m + t.1)) % (b * m)) / m, by rw [hmod, hrdiv]; exact r.2⟩ : Fin b) = r :=
          Fin.ext (by dsimp only; rw [hmod, hrdiv])
        simp only [h1, hxj', Bool.false_eq_true, ↓reduceIte, h2]
  rw [hfilt]
  split_ifs <;> simp

lemma twinSuffix_count_active {d b m d' : ℕ} (hfit : 2 * b * d' ≤ d)
    (yTilde : Fin d' → Bool) (j : Fin d') (r : Fin b) :
    (twinSuffix (m := m) hfit yTilde).count (activeItem hfit j r) = if yTilde j then m else 0 := by
  unfold twinSuffix
  rw [List.count_flatMap]
  dsimp only [Function.comp_def]
  have hmap : ∀ j' : Fin d',
      (if yTilde j' then (List.finRange b).flatMap (fun r' => List.replicate m (activeItem hfit j' r'))
       else []).count (activeItem hfit j r) =
      if j' = j then (if yTilde j then m else 0) else 0 := by
    intro j'
    by_cases hjj : j' = j
    · subst hjj
      simp only [↓reduceIte]
      split_ifs with hy
      · rw [List.count_flatMap]
        dsimp only [Function.comp_def]
        have hinner : ∀ r' : Fin b,
            (List.replicate m (activeItem hfit j' r')).count (activeItem hfit j' r) =
              if r' = r then m else 0 := by
          intro r'
          rw [List.count_replicate]
          by_cases hrr : r' = r
          · subst hrr; simp
          · have hne : activeItem hfit j' r' ≠ activeItem hfit j' r := fun h =>
              hrr (Prod.mk.inj (activeItem_injective hfit
                (show (fun p : Fin d' × Fin b => activeItem hfit p.1 p.2) (j', r') =
                  (fun p : Fin d' × Fin b => activeItem hfit p.1 p.2) (j', r) from h))).2
            simp [hne, hrr]
        have hsum :
            (List.map (fun r' => (List.replicate m (activeItem hfit j' r')).count (activeItem hfit j' r))
              (List.finRange b)).sum = ∑ r' : Fin b, if r' = r then m else 0 := by
          rw [← Fin.sum_univ_def]
          congr 1; funext r'; exact hinner r'
        rw [hsum, Finset.sum_ite_eq' Finset.univ r (fun _ => m)]
        simp
      · simp
    · simp only [hjj, ↓reduceIte]
      split_ifs with hy
      · rw [List.count_flatMap]
        dsimp only [Function.comp_def]
        have h0 : ∀ r' ∈ List.finRange b,
            (List.replicate m (activeItem hfit j' r')).count (activeItem hfit j r) = 0 := by
          intro r' _
          rw [List.count_replicate]
          have hne : activeItem hfit j' r' ≠ activeItem hfit j r := fun h =>
            hjj (Prod.mk.inj (activeItem_injective hfit
              (show (fun p : Fin d' × Fin b => activeItem hfit p.1 p.2) (j', r') =
                (fun p : Fin d' × Fin b => activeItem hfit p.1 p.2) (j, r) from h))).1
          simp [hne]
        have hmap0 :
            List.map (fun r' => (List.replicate m (activeItem hfit j' r')).count (activeItem hfit j r))
              (List.finRange b) = List.replicate b 0 := by
          rw [List.map_congr_left h0, List.map_const']
          simp
        rw [hmap0, List.sum_replicate, smul_zero]
      · simp
  have hsum :
      (List.map (fun j' =>
          (if yTilde j' then (List.finRange b).flatMap (fun r' => List.replicate m (activeItem hfit j' r'))
           else []).count (activeItem hfit j r)) (List.finRange d')).sum =
      ∑ j' : Fin d', if j' = j then (if yTilde j then m else 0) else 0 := by
    rw [← Fin.sum_univ_def]
    congr 1; funext j'; exact hmap j'
  rw [hsum, Finset.sum_ite_eq' Finset.univ j _]
  simp

lemma twinSuffix_count_twin {d b m d' : ℕ} (hfit : 2 * b * d' ≤ d)
    (yTilde : Fin d' → Bool) (j : Fin d') (r : Fin b) :
    (twinSuffix (m := m) hfit yTilde).count (twinItem hfit j r) = 0 := by
  rw [List.count_eq_zero]
  unfold twinSuffix
  simp only [List.mem_flatMap, List.mem_finRange, true_and, not_exists]
  intro j' hmem
  split_ifs at hmem
  · simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_replicate] at hmem
    rcases hmem with ⟨r', _, hEq⟩
    exact activeItem_ne_twinItem hfit j' j r' r hEq.symm
  · exact List.not_mem_nil hmem

lemma twinBlock_count_outside {d b m d' : ℕ} (hfit : 2 * b * d' ≤ d) (hb : 0 < b) (hm : 0 < m)
    (xTilde yTilde : Fin d' → Bool) {u : Fin d} (hu : 2 * b * d' ≤ u.1) :
    (twinPrefix hfit hb hm xTilde ++ twinSuffix (m := m) hfit yTilde).count u = 0 := by
  rw [List.count_eq_zero, List.mem_append, not_or]
  constructor
  · intro hmem
    unfold twinPrefix at hmem
    rw [List.mem_ofFn] at hmem
    rcases hmem with ⟨pos, rfl⟩
    unfold twinPrefixVec at hu
    dsimp only at hu
    split_ifs at hu
    · simp only [activeItem] at hu
      have hj : pos.1 / (b * m) < d' :=
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq pos.2 (Nat.mul_comm d' (b * m)))
      have hr : (pos.1 % (b * m)) / m < b :=
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (Nat.mod_lt pos.1 (Nat.mul_pos hb hm)) (Nat.mul_comm b m))
      nlinarith
    · simp only [twinItem] at hu
      have hj : pos.1 / (b * m) < d' :=
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq pos.2 (Nat.mul_comm d' (b * m)))
      have hr : (pos.1 % (b * m)) / m < b :=
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (Nat.mod_lt pos.1 (Nat.mul_pos hb hm)) (Nat.mul_comm b m))
      nlinarith
  · intro hmem
    unfold twinSuffix at hmem
    simp only [List.mem_flatMap, List.mem_finRange, true_and] at hmem
    rcases hmem with ⟨j, hj⟩
    split_ifs at hj
    · simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_replicate] at hj
      rcases hj with ⟨r, _, rfl⟩
      simp only [activeItem] at hu
      have hj' : j.1 + 1 ≤ d' := j.2
      nlinarith [r.2]
    · exact List.not_mem_nil hj

/-- **Exact Bilinear `F_p` Identity (Equation (2) of `prob09_book.tex`)**:
for EVERY `p ≥ 0`, EVERY `b, m ≥ 1`, `d' ≥ 1` with `2 * b * d' ≤ d`, and EVERY `x̃, ỹ : Fin d' → Bool`:
`F_p(σ₁(x̃) ++ σ₂(ỹ)) = b m^p d' + b m^p ∑_j ỹ_j + (2^p - 2) b m^p ∑_j x̃_j ỹ_j`. -/
theorem twinBlock_Fp_identity {d b m d' : ℕ} (hfit : 2 * b * d' ≤ d) (hb : 0 < b) (hm : 0 < m)
    (p : ℝ) (xTilde yTilde : Fin d' → Bool) :
    freqMoment p (twinPrefix hfit hb hm xTilde ++ twinSuffix (m := m) hfit yTilde) =
      (b : ℝ) * (m : ℝ) ^ p * (d' : ℝ) +
      (b : ℝ) * (m : ℝ) ^ p * (∑ j : Fin d', bool01 (yTilde j)) +
      ((2 : ℝ) ^ p - 2) * (b : ℝ) * (m : ℝ) ^ p * (∑ j : Fin d', bool01 (xTilde j) * bool01 (yTilde j)) := by
  set σ := twinPrefix hfit hb hm xTilde ++ twinSuffix (m := m) hfit yTilde
  -- Partition `Fin d` into active items `activeItem j r`, twin items `twinItem j r`, and rest `≥ 2*b*d'`.
  let activeSet : Finset (Fin d) :=
    (Finset.univ : Finset (Fin d' × Fin b)).map
      ⟨fun q => activeItem hfit q.1 q.2, activeItem_injective hfit⟩
  let twinSet : Finset (Fin d) :=
    (Finset.univ : Finset (Fin d' × Fin b)).map
      ⟨fun q => twinItem hfit q.1 q.2, twinItem_injective hfit⟩
  have hdisj : Disjoint activeSet twinSet := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    simp only [activeSet, twinSet, Finset.mem_map, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, Prod.exists] at hu1 hu2
    rcases hu1 with ⟨j₁, r₁, rfl⟩
    rcases hu2 with ⟨j₂, r₂, hEq⟩
    exact activeItem_ne_twinItem hfit j₁ j₂ r₁ r₂ hEq.symm
  have hrest_zero : ∀ u ∈ (activeSet ∪ twinSet)ᶜ,
      (if σ.count u = 0 then (0 : ℝ) else ((σ.count u : ℝ) ^ p)) = 0 := by
    intro u hu
    have hge : 2 * b * d' ≤ u.1 := by
      by_contra hlt
      push Not at hlt
      have hnot : u ∉ activeSet ∪ twinSet := Finset.mem_compl.mp hu
      let q := u.1 / b
      let r : Fin b := ⟨u.1 % b, Nat.mod_lt u.1 hb⟩
      have hq_lt : q < 2 * d' := Nat.div_lt_of_lt_mul (by nlinarith)
      let j : Fin d' := ⟨q / 2, by omega⟩
      have hdiv : b * q + u.1 % b = u.1 := Nat.div_add_mod u.1 b
      have hqdiv := Nat.div_add_mod q 2
      by_cases hpar : q % 2 = 0
      · apply hnot
        refine Finset.mem_union_left _ ?_
        simp only [activeSet, Finset.mem_map, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk, Prod.exists]
        refine ⟨j, r, Fin.ext ?_⟩
        have h2q : 2 * (q / 2) = q := by omega
        dsimp only [activeItem, j, r]
        rw [h2q, mul_comm q b]
        exact hdiv
      · apply hnot
        refine Finset.mem_union_right _ ?_
        simp only [twinSet, Finset.mem_map, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk, Prod.exists]
        refine ⟨j, r, Fin.ext ?_⟩
        have h2q : 2 * (q / 2) + 1 = q := by omega
        dsimp only [twinItem, j, r]
        rw [h2q, mul_comm q b]
        exact hdiv
    have hc0 : σ.count u = 0 := twinBlock_count_outside hfit hb hm xTilde yTilde hge
    simp [hc0]
  unfold freqMoment
  rw [← Finset.sum_add_sum_compl (activeSet ∪ twinSet),
      Finset.sum_eq_zero hrest_zero, add_zero, Finset.sum_union hdisj]
  rw [Finset.sum_map, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, Fintype.sum_prod_type]
  rw [← Finset.sum_add_distrib]
  -- Evaluate each block pair `(j, r)`!
  have hpair : ∀ j : Fin d', ∀ r : Fin b,
      (if σ.count (activeItem hfit j r) = 0 then (0 : ℝ) else ((σ.count (activeItem hfit j r) : ℝ) ^ p)) +
      (if σ.count (twinItem hfit j r) = 0 then (0 : ℝ) else ((σ.count (twinItem hfit j r) : ℝ) ^ p)) =
      (m : ℝ) ^ p + (m : ℝ) ^ p * bool01 (yTilde j) +
        ((2 : ℝ) ^ p - 2) * (m : ℝ) ^ p * (bool01 (xTilde j) * bool01 (yTilde j)) := by
    intro j r
    have hca : σ.count (activeItem hfit j r) = (if xTilde j then m else 0) + (if yTilde j then m else 0) := by
      simp only [σ, List.count_append, twinPrefix_count_active, twinSuffix_count_active]
    have hct : σ.count (twinItem hfit j r) = if xTilde j then 0 else m := by
      simp only [σ, List.count_append, twinPrefix_count_twin, twinSuffix_count_twin, add_zero]
    rw [hca, hct]
    have hm0 : m ≠ 0 := hm.ne'
    have h2m0 : m + m ≠ 0 := by omega
    have h2m_rpow : (((m + m : ℕ) : ℝ) ^ p) = (2 : ℝ) ^ p * (m : ℝ) ^ p := by
      have hcast : ((m + m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
      rw [hcast, Real.mul_rpow (by norm_num) (Nat.cast_nonneg m)]
    cases hx : xTilde j <;> cases hy : yTilde j
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, hm0, bool01]
      ring
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, hm0, bool01]
      ring
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, hm0, bool01]
      ring
    · simp only [↓reduceIte, h2m0, bool01, h2m_rpow]
      ring
  have hblock : ∀ j : Fin d',
      (∑ r : Fin b, if σ.count (activeItem hfit j r) = 0 then (0 : ℝ) else ((σ.count (activeItem hfit j r) : ℝ) ^ p)) +
      (∑ r : Fin b, if σ.count (twinItem hfit j r) = 0 then (0 : ℝ) else ((σ.count (twinItem hfit j r) : ℝ) ^ p)) =
      (b : ℝ) * (m : ℝ) ^ p + (b : ℝ) * (m : ℝ) ^ p * bool01 (yTilde j) +
        ((2 : ℝ) ^ p - 2) * (b : ℝ) * (m : ℝ) ^ p * (bool01 (xTilde j) * bool01 (yTilde j)) := by
    intro j
    rw [← Finset.sum_add_distrib]
    simp_rw [hpair j]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  simp_rw [hblock]
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **Symmetrized Differencing Identity**: for any `y : Fin d' → Bool`, with complementary suffixes
`y⁺ = y` and `y⁻ = !y`:
`F_p(x̃, y) - F_p(x̃, !y) = 2^{p-1} b m^p ⟨1, sign(y)⟩ + ((2^p - 2) / 2) b m^p ⟨sign(x̃), sign(y)⟩`. -/
theorem twinBlock_sym_diff {d b m d' : ℕ} (hfit : 2 * b * d' ≤ d) (hb : 0 < b) (hm : 0 < m)
    (p : ℝ) (xTilde y : Fin d' → Bool) :
    freqMoment p (twinPrefix hfit hb hm xTilde ++ twinSuffix (m := m) hfit y) -
      freqMoment p (twinPrefix hfit hb hm xTilde ++ twinSuffix (m := m) hfit (fun j => !(y j))) =
    (2 : ℝ) ^ (p - 1) * (b : ℝ) * (m : ℝ) ^ p * (∑ j : Fin d', signR (y j)) +
      (((2 : ℝ) ^ p - 2) / 2) * (b : ℝ) * (m : ℝ) ^ p * radDot y (fun j => signR (xTilde j)) := by
  rw [twinBlock_Fp_identity, twinBlock_Fp_identity]
  have h2pm1 : (2 : ℝ) ^ (p - 1) = (2 : ℝ) ^ p / 2 := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
  rw [h2pm1]
  have hsub1 : ∑ j : Fin d', bool01 (y j) - ∑ j : Fin d', bool01 (!(y j)) =
      ∑ j : Fin d', signR (y j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by cases y j <;> norm_num [bool01, signR]
  have hsub2 :
      ∑ j : Fin d', bool01 (xTilde j) * bool01 (y j) -
        ∑ j : Fin d', bool01 (xTilde j) * bool01 (!(y j)) =
      (1 / 2 : ℝ) * (∑ j : Fin d', signR (y j)) +
        (1 / 2 : ℝ) * radDot y (fun j => signR (xTilde j)) := by
    unfold radDot
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by
      cases hx : xTilde j <;> cases hy : y j <;> simp [hx, bool01, signR] <;> norm_num
  linear_combination
    (b : ℝ) * (m : ℝ) ^ p * hsub1 + ((2 : ℝ) ^ p - 2) * (b : ℝ) * (m : ℝ) ^ p * hsub2

/-! #### 5.3 DP Coordinate-Prediction Ceiling and `K`-Copy Median Amplification -/

/-- **Single-Coordinate DP Prediction Ceiling** (Step 2 of Theorem 4):
if `Q : (Fin d' → Bool) → PMF (Fin d' → Bool)` satisfies `(ε', δ')`-`ProbApproxDP` under
`HammingAdj` (`ε', δ' ≥ 0`), then under uniform `z ∈ {±1}^{d'}`, the average coordinate accuracy
satisfies `(1 / d') ∑_j E_z[Pr_{z̄ ~ Q z}[z̄ j = z j]] ≤ (e^{ε'} + δ') / (1 + e^{ε'})`. -/
theorem dp_avg_coord_accuracy_le {d' : ℕ} (hd' : 1 ≤ d')
    (Q : (Fin d' → Bool) → PMF (Fin d' → Bool)) {ε' δ' : ℝ}
    (hDP : ProbApproxDP (fun z => (Q z).toMeasure) HammingAdj ε' δ') :
    (1 / (d' : ℝ)) * ∑ j : Fin d',
        (1 / (2 ^ d' : ℝ)) * ∑ z : Fin d' → Bool,
          ((Q z).toMeasure {zBar | zBar j = z j}).toReal ≤
      (Real.exp ε' + δ') / (1 + Real.exp ε') := by
  have hε' : 0 ≤ ε' := hDP.2.1
  have hδ' : 0 ≤ δ' := hDP.2.2.1
  have hdenom : 0 < 1 + Real.exp ε' := by positivity
  -- Prove for each coordinate `j` and each `z`, averaging `z` with `flipAt j z` gives `≤ (e^{ε'} + δ') / (1 + e^{ε'})`!
  have hpair : ∀ (j : Fin d') (z : Fin d' → Bool),
      ((Q z).toMeasure {zBar | zBar j = z j}).toReal +
      ((Q (flipAt j z)).toMeasure {zBar | zBar j = flipAt j z j}).toReal ≤
        2 * ((Real.exp ε' + δ') / (1 + Real.exp ε')) := by
    intro j z
    let z' := flipAt j z
    have hadj1 : HammingAdj z z' := by
      simpa [z', flipAt] using hammingAdj_update z j (!(z j))
    have hadj2 : HammingAdj z' z := hammingAdj_symm hadj1
    let E : Set (Fin d' → Bool) := {zBar | zBar j = z j}
    have hEc : Eᶜ = {zBar : Fin d' → Bool | zBar j = z' j} := by
      ext zBar
      simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, z', flipAt, Function.update_self]
      cases zBar j <;> cases z j <;> simp
    have hprob : ∀ w : Fin d' → Bool,
        ((Q w).toMeasure E).toReal + ((Q w).toMeasure Eᶜ).toReal = 1 := by
      intro w
      have hunion := measure_add_measure_compl (μ := (Q w).toMeasure) (s := E) MeasurableSet.of_discrete
      rw [measure_univ] at hunion
      have htr := congrArg ENNReal.toReal hunion
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at htr
      exact htr
    have hp1 := approxDP_toReal hDP.2.2.2 hδ' hadj1 (s := E) MeasurableSet.of_discrete
    have hp2 := approxDP_toReal hDP.2.2.2 hδ' hadj2 (s := Eᶜ) MeasurableSet.of_discrete
    have h1 := hprob z
    have h2 := hprob z'
    set a := ((Q z).toMeasure E).toReal
    set b := ((Q z').toMeasure Eᶜ).toReal
    have hgoal_eq :
        ((Q z).toMeasure {zBar | zBar j = z j}).toReal +
        ((Q (flipAt j z)).toMeasure {zBar | zBar j = flipAt j z j}).toReal = a + b := by
      rw [← hEc]
    rw [hgoal_eq]
    -- `a ≤ e^{ε'}(1 - b) + δ'` and `b ≤ e^{ε'}(1 - a) + δ'`
    -- Adding gives `(1 + e^{ε'})(a + b) ≤ 2 e^{ε'} + 2 δ'`!
    have hsum : (1 + Real.exp ε') * (a + b) ≤ 2 * (Real.exp ε' + δ') := by
      have hE' : ((Q z').toMeasure E).toReal = 1 - b := by linarith
      have hEc' : ((Q z).toMeasure Eᶜ).toReal = 1 - a := by linarith
      rw [hE'] at hp1
      rw [hEc'] at hp2
      nlinarith
    rw [mul_div_assoc', le_div_iff₀ hdenom]
    linarith
  have hcoord : ∀ j : Fin d',
      (1 / (2 ^ d' : ℝ)) * ∑ z : Fin d' → Bool,
          ((Q z).toMeasure {zBar | zBar j = z j}).toReal ≤
        (Real.exp ε' + δ') / (1 + Real.exp ε') := by
    intro j
    have hflip_sum :
        ∑ z : Fin d' → Bool, ((Q (flipAt j z)).toMeasure {zBar | zBar j = flipAt j z j}).toReal =
          ∑ z : Fin d' → Bool, ((Q z).toMeasure {zBar | zBar j = z j}).toReal :=
      Fintype.sum_equiv (flipAt_involutive j).toPerm _ _ (fun _ => rfl)
    have hdouble :
        2 * ∑ z : Fin d' → Bool, ((Q z).toMeasure {zBar | zBar j = z j}).toReal ≤
          (2 ^ d' : ℝ) * (2 * ((Real.exp ε' + δ') / (1 + Real.exp ε'))) := by
      calc
        2 * ∑ z : Fin d' → Bool, ((Q z).toMeasure {zBar | zBar j = z j}).toReal
          = ∑ z : Fin d' → Bool,
              (((Q z).toMeasure {zBar | zBar j = z j}).toReal +
               ((Q (flipAt j z)).toMeasure {zBar | zBar j = flipAt j z j}).toReal) := by
            rw [Finset.sum_add_distrib, hflip_sum, two_mul]
        _ ≤ ∑ _z : Fin d' → Bool, (2 * ((Real.exp ε' + δ') / (1 + Real.exp ε'))) :=
            Finset.sum_le_sum fun z _ => hpair j z
        _ = (2 ^ d' : ℝ) * (2 * ((Real.exp ε' + δ') / (1 + Real.exp ε'))) := by
            simp [Finset.sum_const, Fintype.card_bool, Fintype.card_fin]
    have h2pos : (0 : ℝ) < 2 ^ d' := by positivity
    rw [one_div_mul_eq_div, div_le_iff₀ h2pos]
    linarith
  have hd'_pos : (0 : ℝ) < (d' : ℝ) := by exact_mod_cast hd'
  rw [one_div_mul_eq_div, div_le_iff₀ hd'_pos]
  calc
    ∑ j : Fin d', (1 / (2 ^ d' : ℝ)) * ∑ z : Fin d' → Bool,
        ((Q z).toMeasure {zBar | zBar j = z j}).toReal
      ≤ ∑ _j : Fin d', ((Real.exp ε' + δ') / (1 + Real.exp ε')) :=
        Finset.sum_le_sum fun j _ => hcoord j
    _ = (Real.exp ε' + δ') / (1 + Real.exp ε') * (d' : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- `K`-fold independent product `PMF` of a single distribution `q : PMF α`. -/
noncomputable def iidPMF {α : Type*} : (K : ℕ) → PMF α → PMF (Fin K → α)
  | 0, _ => PMF.pure Fin.elim0
  | K + 1, q => q.bind fun x => (iidPMF K q).map (Fin.cons x)

/-- Exact exponential-moment identity for `iidPMF K q`:
`∑' v, (iidPMF K q v) * ENNReal.ofReal (2 ^ #{i | bad (v i)}) = ENNReal.ofReal ((1 + p) ^ K)`
where `p = (q.toMeasure {x | bad x}).toReal`. -/
lemma iidPMF_two_pow_moment {α : Type*} (q : PMF α) (bad : α → Prop) [DecidablePred bad]
    (K : ℕ) :
    (∑' v : Fin K → α,
        iidPMF K q v * ENNReal.ofReal ((2 : ℝ) ^ (Finset.univ.filter fun i : Fin K => bad (v i)).card)) =
      ENNReal.ofReal ((1 + (∑' x : α, if bad x then q x else 0).toReal) ^ K) := by
  classical
  set pENN : ℝ≥0∞ := ∑' x : α, if bad x then q x else 0
  have hp_le1 : pENN ≤ 1 := by
    calc
      pENN ≤ ∑' x : α, q x := tsum_le_tsum (fun x => by split_ifs <;> simp)
      _ = 1 := q.tsum_coe
  have hp_ne_top : pENN ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hp_le1
  have h1p : ENNReal.ofReal (1 + pENN.toReal) = 1 + pENN := by
    rw [ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg, ENNReal.ofReal_one,
        ENNReal.ofReal_toReal hp_ne_top]
  have hbase_step :
      ∑' x : α, q x * ENNReal.ofReal (if bad x then (2 : ℝ) else 1) = 1 + pENN := by
    have hsplit : ∀ x : α,
        q x * ENNReal.ofReal (if bad x then (2 : ℝ) else 1) =
          q x + if bad x then q x else 0 := fun x => by
      by_cases hx : bad x
      · simp only [hx, ↓reduceIte, ENNReal.ofReal_ofNat, mul_two]
      · simp [hx]
    simp_rw [hsplit]
    rw [tsum_add, q.tsum_coe]
  rw [ENNReal.ofReal_pow (by positivity), h1p]
  induction K with
  | zero =>
    simp only [iidPMF, pow_zero]
    rw [tsum_eq_single Fin.elim0 (by intro v hv; exfalso; exact hv (funext fun i => i.elim0))]
    simp
  | succ K ih =>
    simp only [iidPMF, pow_succ']
    -- Expand `PMF.bind` and `PMF.map`
    have hbind :
        ∑' v : Fin (K + 1) → α,
          (q.bind fun x => (iidPMF K q).map (Fin.cons x)) v *
            ENNReal.ofReal ((2 : ℝ) ^ (Finset.univ.filter fun i : Fin (K + 1) => bad (v i)).card) =
        ∑' x : α, q x *
          ∑' w : Fin K → α, iidPMF K q w *
            ENNReal.ofReal ((2 : ℝ) ^ (Finset.univ.filter fun i : Fin (K + 1) =>
              bad ((Fin.cons x w : Fin (K + 1) → α) i)).card) := by
      simp_rw [PMF.bind_apply, PMF.map_apply, ← ENNReal.tsum_mul_right]
      rw [tsum_comm]
      refine tsum_congr fun x => ?_
      calc
        _ = ∑' v : Fin (K + 1) → α, q x * ∑' w : Fin K → α,
              (if v = Fin.cons x w then iidPMF K q w else 0) *
                ENNReal.ofReal ((2 : ℝ) ^ (Finset.univ.filter fun i : Fin (K + 1) => bad (v i)).card) := by
            refine tsum_congr fun v => ?_
            rw [mul_assoc, ← ENNReal.tsum_mul_right]
            congr 1; refine tsum_congr fun w => by split_ifs <;> rfl
        _ = q x * ∑' v : Fin (K + 1) → α, ∑' w : Fin K → α,
              (if v = Fin.cons x w then iidPMF K q w else 0) *
                ENNReal.ofReal ((2 : ℝ) ^ (Finset.univ.filter fun i : Fin (K + 1) => bad (v i)).card) :=
            ENNReal.tsum_mul_left
        _ = _ := by
            congr 1
            rw [tsum_comm]
            refine tsum_congr fun w => ?_
            rw [tsum_eq_single (Fin.cons x w : Fin (K + 1) → α)]
            · simp
            · intro v hv; simp [hv]
    rw [hbind]
    have hcard_cons : ∀ (x : α) (w : Fin K → α),
        (Finset.univ.filter fun i : Fin (K + 1) => bad ((Fin.cons x w : Fin (K + 1) → α) i)).card =
          (if bad x then 1 else 0) + (Finset.univ.filter fun i : Fin K => bad (w i)).card := by
      intro x w
      rw [Fin.card_filter_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      split_ifs <;> omega
    have hinner : ∀ x : α,
        ∑' w : Fin K → α, iidPMF K q w *
            ENNReal.ofReal ((2 : ℝ) ^ (Finset.univ.filter fun i : Fin (K + 1) =>
              bad ((Fin.cons x w : Fin (K + 1) → α) i)).card) =
          ENNReal.ofReal (if bad x then (2 : ℝ) else 1) * (1 + pENN) ^ K := by
      intro x
      have hfactor : ∀ w : Fin K → α,
          iidPMF K q w *
            ENNReal.ofReal ((2 : ℝ) ^ (Finset.univ.filter fun i : Fin (K + 1) =>
              bad ((Fin.cons x w : Fin (K + 1) → α) i)).card) =
          ENNReal.ofReal (if bad x then (2 : ℝ) else 1) *
            (iidPMF K q w * ENNReal.ofReal ((2 : ℝ) ^ (Finset.univ.filter fun i : Fin K => bad (w i)).card)) := by
        intro w
        rw [hcard_cons, pow_add]
        have h2 : (2 : ℝ) ^ (if bad x then 1 else 0) = if bad x then 2 else 1 := by
          split_ifs <;> norm_num
        rw [h2, ENNReal.ofReal_mul (by split_ifs <;> norm_num)]
        ring
      simp_rw [hfactor, ENNReal.tsum_mul_left, ih]
    simp_rw [hinner, ← mul_assoc]
    rw [ENNReal.tsum_mul_right, hbase_step]

/-- Discrete sample median of a `(2*h + 1)`-tuple of reals via sorting `List.ofFn v`. -/
noncomputable def vecMedian {h : ℕ} (v : Fin (2 * h + 1) → ℝ) : ℝ :=
  ((List.ofFn v).mergeSort (· ≤ ·)).getD h 0

/-- **Key Median Robustness Property**: if at most `h` of the `2*h + 1` samples deviate from `c`
by strictly more than `Δ` (`0 ≤ Δ`), then `|vecMedian v - c| ≤ Δ`! -/
theorem abs_vecMedian_sub_le {h : ℕ} (v : Fin (2 * h + 1) → ℝ) (c Δ : ℝ) (hΔ : 0 ≤ Δ)
    (hbad : (Finset.univ.filter fun i : Fin (2 * h + 1) => Δ < |v i - c|).card ≤ h) :
    |vecMedian v - c| ≤ Δ := by
  classical
  set l := (List.ofFn v).mergeSort (· ≤ ·)
  have hperm : l.Perm (List.ofFn v) := List.mergeSort_perm _ _
  have hlen : l.length = 2 * h + 1 := by rw [hperm.length_eq, List.length_ofFn]
  have hsorted : l.Pairwise (· ≤ ·) := by
    have hpw := List.pairwise_mergeSort (le := fun a b : ℝ => decide (a ≤ b))
      (fun a b c hab hbc => by simp at hab hbc ⊢; linarith)
      (fun a b => by simp; exact le_total a b)
      (List.ofFn v)
    exact hpw.imp (by intro a b hab; simpa using hab)
  have hget : vecMedian v = l[h]'(by omega) := by
    change l.getD h 0 = l[h]'(by omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : h < l.length)]
    rfl
  rw [hget, abs_le]
  -- Count elements `< c - Δ` and elements `> c + Δ` in `l` (both `≤ h`!)
  have hcount_bad : l.countP (fun x => decide (Δ < |x - c|)) ≤ h := by
    rw [hperm.countP_eq]
    have hofFn : (List.ofFn v).countP (fun x => decide (Δ < |x - c|)) =
        (Finset.univ.filter fun i : Fin (2 * h + 1) => Δ < |v i - c|).card := by
      rw [List.countP_eq_length_filter]
      have h1 : ∀ (n : ℕ) (f : Fin n → ℝ) (P : ℝ → Bool),
          ((List.ofFn f).filter P).length = (Finset.univ.filter fun i : Fin n => P (f i) = true).card := by
        intro n f P
        induction n with
        | zero => simp
        | succ n ih =>
          rw [List.ofFn_succ, List.filter_cons, Fin.card_filter_univ_succ]
          by_cases hp : P (f 0) = true
          · simp [hp, ih (fun i => f i.succ), Nat.add_comm]
          · simp [hp, ih (fun i => f i.succ)]
      simpa using h1 (2 * h + 1) v (fun x => decide (Δ < |x - c|))
    rw [hofFn]
    exact hbad
  constructor
  · -- Lower bound: `c - Δ ≤ l[h]` (otherwise all `h + 1` elements `l[0..h]` are `< c - Δ`!)
    by_contra hlt
    push Not at hlt
    have hall_bad : ∀ idx : Fin (h + 1), Δ < |l[idx.1]'(by omega) - c| := by
      intro idx
      have hle : l[idx.1]'(by omega) ≤ l[h]'(by omega) := by
        by_cases hEq : idx.1 = h
        · simp [hEq]
        · exact List.pairwise_iff_getElem.mp hsorted idx.1 h (by omega) (by omega) (by omega)
      have hlt' : l[idx.1]'(by omega) < c - Δ := lt_of_le_of_lt hle (by linarith)
      rw [abs_of_neg (by linarith)]
      linarith
    have hge_h1 : h + 1 ≤ l.countP (fun x => decide (Δ < |x - c|)) := by
      have htake : (l.take (h + 1)).countP (fun x => decide (Δ < |x - c|)) ≤
          l.countP (fun x => decide (Δ < |x - c|)) :=
        (List.take_sublist (h + 1) l).countP_le
      have htake_eq : (l.take (h + 1)).countP (fun x => decide (Δ < |x - c|)) = h + 1 := by
        rw [List.countP_eq_length.mpr]
        · rw [List.length_take, hlen]; omega
        · intro x hx
          rw [List.mem_iff_getElem] at hx
          rcases hx with ⟨i, hi, rfl⟩
          rw [List.length_take, hlen] at hi
          have hi' : i < h + 1 := by omega
          rw [List.getElem_take]
          exact decide_eq_true (hall_bad ⟨i, hi'⟩)
      omega
    omega
  · -- Upper bound: `l[h] ≤ c + Δ` (otherwise all `h + 1` elements `l[h..2h]` are `> c + Δ`!)
    by_contra hgt
    push Not at hgt
    have hall_bad : ∀ idx : Fin (h + 1), Δ < |l[h + idx.1]'(by omega) - c| := by
      intro idx
      have hge : l[h]'(by omega) ≤ l[h + idx.1]'(by omega) := by
        by_cases hEq : idx.1 = 0
        · simp [hEq]
        · exact List.pairwise_iff_getElem.mp hsorted h (h + idx.1) (by omega) (by omega) (by omega)
      have hgt' : c + Δ < l[h + idx.1]'(by omega) := lt_of_lt_of_le (by linarith) hge
      rw [abs_of_pos (by linarith)]
      linarith
    have hge_h1 : h + 1 ≤ l.countP (fun x => decide (Δ < |x - c|)) := by
      have hdrop : (l.drop h).countP (fun x => decide (Δ < |x - c|)) ≤
          l.countP (fun x => decide (Δ < |x - c|)) :=
        (List.drop_sublist h l).countP_le
      have hdrop_eq : (l.drop h).countP (fun x => decide (Δ < |x - c|)) = h + 1 := by
        rw [List.countP_eq_length.mpr]
        · rw [List.length_drop, hlen]; omega
        · intro x hx
          rw [List.mem_iff_getElem] at hx
          rcases hx with ⟨i, hi, rfl⟩
          rw [List.length_drop, hlen] at hi
          have hi' : i < h + 1 := by omega
          rw [List.getElem_drop]
          exact decide_eq_true (hall_bad ⟨i, hi'⟩)
      omega
    omega

/-- **Median Amplification Tail Bound**: if `q : PMF ℝ` satisfies `Pr[|Y - c| > Δ] ≤ 1 / 3` (`0 ≤ Δ`),
then the median of `2 * h + 1` i.i.d. draws from `q` errs by `> Δ` with probability at most
`(2 / 3) * (8 / 9) ^ h`. -/
theorem median_amp_tail_le (q : PMF ℝ) (c Δ : ℝ) (hΔ : 0 ≤ Δ) (h : ℕ)
    (hp : (∑' x : ℝ, if Δ < |x - c| then q x else 0).toReal ≤ 1 / 3) :
    (((iidPMF (2 * h + 1) q).map vecMedian).toMeasure {y : ℝ | Δ < |y - c|}).toReal ≤
      (2 / 3 : ℝ) * (8 / 9 : ℝ) ^ h := by
  classical
  let bad : ℝ → Prop := fun x => Δ < |x - c|
  set K := 2 * h + 1
  -- If `|vecMedian v - c| > Δ`, then strictly more than `h` entries of `v` are bad, so `2^{#bad} ≥ 2^{h+1}`!
  have hsub_enn :
      ((iidPMF K q).map vecMedian).toMeasure {y : ℝ | Δ < |y - c|} ≤
        (∑' v : Fin K → ℝ,
          iidPMF K q v * ENNReal.ofReal ((2 : ℝ) ^ (Finset.univ.filter fun i : Fin K => bad (v i)).card)) /
        ENNReal.ofReal ((2 : ℝ) ^ (h + 1)) := by
    have h2pos : (0 : ℝ≥0∞) < ENNReal.ofReal ((2 : ℝ) ^ (h + 1)) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    rw [ENNReal.le_div_iff_mul_le (Or.inl h2pos.ne') (Or.inl ENNReal.ofReal_ne_top)]
    -- Rewrite LHS via `PMF.toMeasure_apply` + `PMF.map_apply`
    have hmeas_bad : MeasurableSet ({y : ℝ | Δ < |y - c|} : Set ℝ) :=
      measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_id.sub measurable_const))
    rw [PMF.toMeasure_apply _ hmeas_bad, ← ENNReal.tsum_mul_right]
    have hrew :
        ∑' y : ℝ, ({y : ℝ | Δ < |y - c|}).indicator (⇑((iidPMF K q).map vecMedian)) y *
            ENNReal.ofReal ((2 : ℝ) ^ (h + 1)) =
        ∑' v : Fin K → ℝ,
          if bad (vecMedian v) then iidPMF K q v * ENNReal.ofReal ((2 : ℝ) ^ (h + 1)) else 0 := by
      have hterm : ∀ y : ℝ,
          ({y : ℝ | Δ < |y - c|}).indicator (⇑((iidPMF K q).map vecMedian)) y *
              ENNReal.ofReal ((2 : ℝ) ^ (h + 1)) =
          ∑' v : Fin K → ℝ,
            if y = vecMedian v ∧ bad (vecMedian v) then
              iidPMF K q v * ENNReal.ofReal ((2 : ℝ) ^ (h + 1))
            else 0 := by
        intro y
        by_cases hy : bad y
        · rw [Set.indicator_of_mem (show y ∈ {y : ℝ | Δ < |y - c|} from hy), PMF.map_apply,
              ← ENNReal.tsum_mul_right]
          refine tsum_congr fun v => ?_
          by_cases hv : y = vecMedian v
          · subst hv; simp [hy]
          · simp [hv]
        · rw [Set.indicator_of_notMem (show y ∉ {y : ℝ | Δ < |y - c|} from hy), zero_mul]
          symm
          refine tsum_eq_zero_iff.mpr fun v => ?_
          by_cases hv : y = vecMedian v
          · subst hv; simp [hy]
          · simp [hv]
      simp_rw [hterm]
      rw [tsum_comm]
      refine tsum_congr fun v => ?_
      rw [tsum_eq_single (vecMedian v)]
      · simp
      · intro y hy; simp [hy]
    rw [hrew]
    refine tsum_le_tsum fun v => ?_
    by_cases hv : bad (vecMedian v)
    · simp only [hv, ↓reduceIte]
      have hge : h + 1 ≤ (Finset.univ.filter fun i : Fin K => bad (v i)).card := by
        by_contra hle
        have hbad_le : (Finset.univ.filter fun i : Fin (2 * h + 1) => Δ < |v i - c|).card ≤ h := by
          have : (Finset.univ.filter fun i : Fin K => bad (v i)).card ≤ h := by omega
          simpa [bad, K] using this
        exact not_le.mpr hv (abs_vecMedian_sub_le v c Δ hΔ hbad_le)
      gcongr
      norm_num
    · simp [hv]
  rw [iidPMF_two_pow_moment q bad K] at hsub_enn
  have hp_le : (1 + (∑' x : ℝ, if bad x then q x else 0).toReal) ^ K ≤ (4 / 3 : ℝ) ^ K := by
    exact pow_le_pow_left₀ (by positivity) (by linarith) K
  have hle_final :
      ((iidPMF K q).map vecMedian).toMeasure {y : ℝ | Δ < |y - c|} ≤
        ENNReal.ofReal ((2 / 3 : ℝ) * (8 / 9 : ℝ) ^ h) := by
    refine hsub_enn.trans ?_
    rw [← ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (h + 1))]
    refine ENNReal.ofReal_le_ofReal ?_
    have halg : ((4 / 3 : ℝ) ^ (2 * h + 1)) / ((2 : ℝ) ^ (h + 1)) = (2 / 3 : ℝ) * (8 / 9 : ℝ) ^ h := by
      rw [pow_succ, pow_mul, pow_succ]
      have h43 : ((4 / 3 : ℝ) ^ 2) ^ h / (2 : ℝ) ^ h = (8 / 9 : ℝ) ^ h := by
        rw [← div_pow]; norm_num
      calc
        ((4 / 3 : ℝ) ^ 2) ^ h * (4 / 3 : ℝ) / ((2 : ℝ) ^ h * 2)
          = (4 / 3 / 2) * (((4 / 3 : ℝ) ^ 2) ^ h / (2 : ℝ) ^ h) := by ring
        _ = (2 / 3 : ℝ) * (8 / 9 : ℝ) ^ h := by rw [h43]; norm_num
    calc
      (1 + (∑' x : ℝ, if bad x then q x else 0).toReal) ^ K / (2 : ℝ) ^ (h + 1)
        ≤ (4 / 3 : ℝ) ^ K / (2 : ℝ) ^ (h + 1) := div_le_div_of_nonneg_right hp_le (by positivity)
      _ = (2 / 3 : ℝ) * (8 / 9 : ℝ) ^ h := halg
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_final
  rwa [ENNReal.toReal_ofReal (by positivity)] at htr

/-- Finite independent product of `n` `PMF`s `f : Fin n → PMF α`. -/
noncomputable def piPMF {α : Type*} : {n : ℕ} → (Fin n → PMF α) → PMF (Fin n → α)
  | 0, _ => PMF.pure Fin.elim0
  | _ + 1, f => (f 0).bind fun x => (piPMF (fun i => f i.succ)).map (Fin.cons x)

/-- Marginal projection of `piPMF f` onto coordinate `k` is exactly `f k`. -/
lemma piPMF_map_eval {α : Type*} : ∀ {n : ℕ} (f : Fin n → PMF α) (k : Fin n),
    (piPMF f).map (fun v => v k) = f k
  | 0, _, k => Fin.elim0 k
  | _ + 1, f, k => by
    refine Fin.cases ?_ ?_ k
    · simp only [piPMF, PMF.map_bind, PMF.map_comp]
      have hconst : ∀ x : α,
          (piPMF fun i => f i.succ).map ((fun v : Fin _ → α => v 0) ∘ Fin.cons x) = PMF.pure x := by
        intro x
        ext y
        rw [PMF.map_apply, PMF.pure_apply]
        simp only [Function.comp_apply, Fin.cons_zero]
        by_cases h : y = x
        · subst h; simp [(piPMF _).tsum_coe]
        · simp [h]
      simp_rw [hconst, PMF.bind_pure]
    · intro k'
      simp only [piPMF, PMF.map_bind, PMF.map_comp]
      have hsucc : ∀ x : α,
          (piPMF fun i => f i.succ).map ((fun v : Fin _ → α => v k'.succ) ∘ Fin.cons x) = f k'.succ := by
        intro x
        have hcomp : ((fun v : Fin _ → α => v k'.succ) ∘ Fin.cons x) = fun w => w k' := by
          funext w; simp
        rw [hcomp]
        exact piPMF_map_eval (fun i => f i.succ) k'
      simp_rw [hsucc]
      ext y
      rw [PMF.bind_apply, ENNReal.tsum_mul_right, (f 0).tsum_coe, one_mul]

/-- Union bound over coordinates of `piPMF f` (in `ℝ≥0∞` and `ℝ`):
`Pr_{v ~ piPMF f}[∃ k, bad k (v k)] ≤ ∑ k, Pr_{x ~ f k}[bad k x]`. -/
lemma piPMF_exists_bad_le {α : Type*} [MeasurableSpace α] {n : ℕ} (f : Fin n → PMF α)
    (bad : Fin n → Set α) (hbad : ∀ k, MeasurableSet (bad k)) :
    ((piPMF f).toMeasure {v | ∃ k : Fin n, v k ∈ bad k}).toReal ≤
      ∑ k : Fin n, ((f k).toMeasure (bad k)).toReal := by
  have hmeas_union : MeasurableSet ({v : Fin n → α | ∃ k : Fin n, v k ∈ bad k}) := by
    have hEq : ({v : Fin n → α | ∃ k : Fin n, v k ∈ bad k}) =
        ⋃ k : Fin n, (fun v : Fin n → α => v k) ⁻¹' bad k := by
      ext v; simp
    rw [hEq]
    exact MeasurableSet.iUnion fun k => (measurable_pi_apply k) (hbad k)
  have hEq : ({v : Fin n → α | ∃ k : Fin n, v k ∈ bad k}) =
      ⋃ k : Fin n, (fun v : Fin n → α => v k) ⁻¹' bad k := by
    ext v; simp
  have hle_enn :
      (piPMF f).toMeasure {v | ∃ k : Fin n, v k ∈ bad k} ≤
        ∑ k : Fin n, (f k).toMeasure (bad k) := by
    rw [hEq]
    calc
      (piPMF f).toMeasure (⋃ k : Fin n, (fun v : Fin n → α => v k) ⁻¹' bad k)
        ≤ ∑ k : Fin n, (piPMF f).toMeasure ((fun v : Fin n → α => v k) ⁻¹' bad k) :=
          measure_iUnion_fintype_le _ _
      _ = ∑ k : Fin n, (f k).toMeasure (bad k) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Measure.map_apply (measurable_pi_apply k) (hbad k),
              ← pmf_map_toMeasure_general _ (measurable_pi_apply k),
              piPMF_map_eval]
  have hsum_ne_top : (∑ k : Fin n, (f k).toMeasure (bad k)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun k _ => measure_ne_top _ _
  have htr := ENNReal.toReal_mono hsum_ne_top hle_enn
  rwa [ENNReal.toReal_sum (fun k _ => measure_ne_top _ _)] at htr

/-! #### 5.4 Theorem 4: Master Twin-Block Bilinear Pan-Privacy Lower Bound (100% Unconditional) -/

/-- Exact rational upper bound `ln 2 < 0.694` and `√2 < 1.415`. -/
lemma log_two_and_sqrt_two_bounds :
    Real.log 2 < 0.694 ∧ Real.sqrt 2 < 1.415 ∧ (Real.sqrt 2 + 0.025) / (1 + Real.sqrt 2) < 0.597 := by
  have hlog : Real.log 2 < 0.694 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have hexp := Real.sum_le_exp_of_nonneg (x := (0.694 : ℝ)) (by norm_num) 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial, Nat.cast_one, pow_zero, pow_one, div_one] at hexp
    norm_num at hexp
    linarith
  have hsqrt : Real.sqrt 2 < 1.415 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hfrac : (Real.sqrt 2 + 0.025) / (1 + Real.sqrt 2) < 0.597 := by
    have hs_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    rw [div_lt_iff₀ (by linarith)]
    linarith
  exact ⟨hlog, hsqrt, hfrac⟩

/-- Deterministic Paley–Zygmund decoding lemma:
if `Y` satisfies the Lemma 5.1 property, `z` agrees with `a` within `2 η` on at least `384 d'` rows,
and `zBar` also agrees with `a` within `2 η` on at least `384 d'` rows (with `0 ≤ η ≤ √d' / 16`),
then `HammingDist zBar z ≤ d' / 16`! -/
private lemma pan_decode_hamming_le {d' : ℕ} (hd' : 1 ≤ d')
    (Y : Fin (400 * d') → (Fin d' → Bool))
    (hY : ∀ w z : Fin d' → Bool,
      40 * d' ≤
        (Finset.univ.filter fun k : Fin (400 * d') =>
          (1 / 4 : ℝ) * (∑ i : Fin d', (signR (w i) - signR (z i)) ^ 2) ≤
            (radDot (Y k) (fun i => signR (w i) - signR (z i))) ^ 2).card)
    (a : Fin (400 * d') → ℝ) (η : ℝ) (hη0 : 0 ≤ η) (hη_le : η ≤ Real.sqrt (d' : ℝ) / 16)
    (z zBar : Fin d' → Bool)
    (hzBar : 384 * d' ≤ (Finset.univ.filter fun k : Fin (400 * d') =>
      |a k - radDot (Y k) (fun j => signR (zBar j))| ≤ 2 * η).card)
    (hz : 384 * d' ≤ (Finset.univ.filter fun k : Fin (400 * d') =>
      |a k - radDot (Y k) (fun j => signR (z j))| ≤ 2 * η).card) :
    (HammingDist zBar z : ℝ) ≤ (d' : ℝ) / 16 := by
  classical
  set A1 := Finset.univ.filter fun k : Fin (400 * d') =>
    |a k - radDot (Y k) (fun j => signR (zBar j))| ≤ 2 * η
  set A2 := Finset.univ.filter fun k : Fin (400 * d') =>
    |a k - radDot (Y k) (fun j => signR (z j))| ≤ 2 * η
  set A3 := Finset.univ.filter fun k : Fin (400 * d') =>
    (1 / 4 : ℝ) * (∑ j : Fin d', (signR (zBar j) - signR (z j)) ^ 2) ≤
      (radDot (Y k) (fun j => signR (zBar j) - signR (z j))) ^ 2
  have hA3 : 40 * d' ≤ A3.card := hY zBar z
  have hA12 : 368 * d' ≤ (A1 ∩ A2).card := by
    have hunion := Finset.card_union_add_card_inter A1 A2
    have hle : (A1 ∪ A2).card ≤ 400 * d' := (Finset.card_le_univ _).trans (by simp)
    omega
  have hA123_nonempty : ((A1 ∩ A2) ∩ A3).Nonempty := by
    refine Finset.card_pos.mp ?_
    have hunion := Finset.card_union_add_card_inter (A1 ∩ A2) A3
    have hle : ((A1 ∩ A2) ∪ A3).card ≤ 400 * d' := (Finset.card_le_univ _).trans (by simp)
    omega
  obtain ⟨kStar, hkStar⟩ := hA123_nonempty
  simp only [Finset.mem_inter, A1, A2, A3, Finset.mem_filter, Finset.mem_univ, true_and] at hkStar
  rcases hkStar with ⟨⟨h1k, h2k⟩, h3k⟩
  have hdot_sub :
      radDot (Y kStar) (fun j => signR (zBar j) - signR (z j)) =
        radDot (Y kStar) (fun j => signR (zBar j)) - radDot (Y kStar) (fun j => signR (z j)) := by
    unfold radDot
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hdot_le : |radDot (Y kStar) (fun j => signR (zBar j) - signR (z j))| ≤ 4 * η := by
    rw [hdot_sub]
    have htri := abs_sub_le (radDot (Y kStar) (fun j => signR (zBar j))) (a kStar)
      (radDot (Y kStar) (fun j => signR (z j)))
    rw [abs_sub_comm (radDot (Y kStar) (fun j => signR (zBar j))) (a kStar)] at htri
    linarith
  have hnorm_eq :
      ∑ j : Fin d', (signR (zBar j) - signR (z j)) ^ 2 = 4 * (HammingDist zBar z : ℝ) := by
    unfold HammingDist hammingDist
    have hterm : ∀ j : Fin d',
        (signR (zBar j) - signR (z j)) ^ 2 = if zBar j ≠ z j then (4 : ℝ) else 0 := by
      intro j; cases zBar j <;> cases z j <;> norm_num [signR]
    simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul, mul_comm]
  rw [hnorm_eq] at h3k
  have hsq : (radDot (Y kStar) (fun j => signR (zBar j) - signR (z j))) ^ 2 ≤ (4 * η) ^ 2 := by
    have h1 : |radDot (Y kStar) (fun j => signR (zBar j) - signR (z j))| ^ 2 ≤ (4 * η) ^ 2 :=
      sq_le_sq' (by linarith [abs_nonneg (radDot (Y kStar) (fun j => signR (zBar j) - signR (z j)))]) hdot_le
    simpa [sq_abs] using h1
  have hhd_le_16η2 : (HammingDist zBar z : ℝ) ≤ 16 * η ^ 2 := by
    have hmul : (HammingDist zBar z : ℝ) = (1 / 4 : ℝ) * (4 * (HammingDist zBar z : ℝ)) := by ring
    have h4sq : (4 * η) ^ 2 = 16 * η ^ 2 := by ring
    linarith
  have h16η2_le : 16 * η ^ 2 ≤ (d' : ℝ) / 16 := by
    have hsqη : η ^ 2 ≤ (Real.sqrt (d' : ℝ) / 16) ^ 2 := sq_le_sq' (by linarith) hη_le
    have hsq_sqrt : (Real.sqrt (d' : ℝ) / 16) ^ 2 = (d' : ℝ) / 256 := by
      rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg d')]; norm_num
    linarith
  exact hhd_le_16η2.trans h16η2_le

/-- Double-Markov state filtering: if `E_{s ~ μ}[pFail s idx] ≤ β ≤ 1/1000` for all `2 * (400 * d')`
queries, then `Pr_{s ~ μ}[#{k | pFail s (2k) ≤ 1/3 ∧ pFail s (2k+1) ≤ 1/3} ≥ 384 * d'] ≥ 85/100`. -/
private lemma pan_double_markov_good_state {S : Type*} {d' : ℕ} (hd' : 1 ≤ d')
    (μ : PMF S) (pFail : S → Fin (2 * (400 * d')) → ℝ) {β : ℝ} (_hβ0 : 0 ≤ β) (hβ1 : β ≤ 1 / 1000)
    (hE : ∀ idx : Fin (2 * (400 * d')), ∑' s : S, μ s * ENNReal.ofReal (pFail s idx) ≤ ENNReal.ofReal β) :
    ENNReal.ofReal (85 / 100) ≤
      ∑' s : S,
        if 384 * d' ≤ (Finset.univ.filter fun k : Fin (400 * d') =>
            pFail s ⟨2 * k.1, by omega⟩ ≤ 1 / 3 ∧ pFail s ⟨2 * k.1 + 1, by omega⟩ ≤ 1 / 3).card
        then μ s else 0 := by
  classical
  let mq : ℕ := 400 * d'
  let goodRowS : S → Fin mq → Prop := fun s k =>
    pFail s ⟨2 * k.1, by omega⟩ ≤ 1 / 3 ∧ pFail s ⟨2 * k.1 + 1, by omega⟩ ≤ 1 / 3
  have hbad_row_prob : ∀ k : Fin mq,
      ∑' s : S, (if ¬ goodRowS s k then μ s else 0) ≤ ENNReal.ofReal (6 * β) := by
    intro k
    have hpt : ∀ s : S,
        (if ¬ goodRowS s k then μ s else 0) ≤
          ENNReal.ofReal 3 * (μ s * ENNReal.ofReal (pFail s ⟨2 * k.1, by omega⟩)) +
          ENNReal.ofReal 3 * (μ s * ENNReal.ofReal (pFail s ⟨2 * k.1 + 1, by omega⟩)) := by
      intro s
      by_cases hg : goodRowS s k
      · simp [hg]
      · simp only [hg, not_false_eq_true, ↓reduceIte]
        have hor : (1 / 3 : ℝ) < pFail s ⟨2 * k.1, by omega⟩ ∨
                   (1 / 3 : ℝ) < pFail s ⟨2 * k.1 + 1, by omega⟩ := by
          by_contra hboth; push Not at hboth; exact hg hboth
        rcases hor with h1 | h2
        · refine le_trans ?_ le_self_add
          have h3p : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 3 * ENNReal.ofReal (pFail s ⟨2 * k.1, by omega⟩) := by
            rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (by linarith)
          calc
            μ s = 1 * μ s := (one_mul _).symm
            _ ≤ (ENNReal.ofReal 3 * ENNReal.ofReal (pFail s ⟨2 * k.1, by omega⟩)) * μ s := by gcongr
            _ = ENNReal.ofReal 3 * (μ s * ENNReal.ofReal (pFail s ⟨2 * k.1, by omega⟩)) := by ring
        · refine le_trans ?_ le_add_self
          have h3p : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 3 * ENNReal.ofReal (pFail s ⟨2 * k.1 + 1, by omega⟩) := by
            rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (by linarith)
          calc
            μ s = 1 * μ s := (one_mul _).symm
            _ ≤ (ENNReal.ofReal 3 * ENNReal.ofReal (pFail s ⟨2 * k.1 + 1, by omega⟩)) * μ s := by gcongr
            _ = ENNReal.ofReal 3 * (μ s * ENNReal.ofReal (pFail s ⟨2 * k.1 + 1, by omega⟩)) := by ring
    calc
      ∑' s : S, (if ¬ goodRowS s k then μ s else 0)
        ≤ ∑' s : S, (ENNReal.ofReal 3 * (μ s * ENNReal.ofReal (pFail s ⟨2 * k.1, by omega⟩)) +
            ENNReal.ofReal 3 * (μ s * ENNReal.ofReal (pFail s ⟨2 * k.1 + 1, by omega⟩))) :=
          tsum_le_tsum hpt
      _ = ENNReal.ofReal 3 * (∑' s : S, μ s * ENNReal.ofReal (pFail s ⟨2 * k.1, by omega⟩)) +
          ENNReal.ofReal 3 * (∑' s : S, μ s * ENNReal.ofReal (pFail s ⟨2 * k.1 + 1, by omega⟩)) := by
          rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
      _ ≤ ENNReal.ofReal 3 * ENNReal.ofReal β + ENNReal.ofReal 3 * ENNReal.ofReal β := by
          gcongr
          · exact hE _
          · exact hE _
      _ = ENNReal.ofReal (6 * β) := by
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  let goodState : S → Prop := fun s =>
    384 * d' ≤ (Finset.univ.filter fun k : Fin mq => goodRowS s k).card
  have hbad_state_prob :
      ∑' s : S, (if ¬ goodState s then μ s else 0) ≤ ENNReal.ofReal (15 / 100) := by
    have hpt : ∀ s : S,
        ENNReal.ofReal (16 * (d' : ℝ)) * (if ¬ goodState s then μ s else 0) ≤
          ∑ k : Fin mq, (if ¬ goodRowS s k then μ s else 0) := by
      intro s
      by_cases hg : goodState s
      · simp [hg]
      · simp only [hg, not_false_eq_true, ↓reduceIte]
        have hbad_ge : 16 * d' ≤ (Finset.univ.filter fun k : Fin mq => ¬ goodRowS s k).card := by
          have hcompl : (Finset.univ.filter fun k : Fin mq => ¬ goodRowS s k) =
              (Finset.univ.filter fun k : Fin mq => goodRowS s k)ᶜ := by ext k; simp
          have htot :
              (Finset.univ.filter fun k : Fin mq => goodRowS s k).card +
              (Finset.univ.filter fun k : Fin mq => ¬ goodRowS s k).card = mq := by
            rw [hcompl, Finset.card_add_card_compl, Fintype.card_fin]
          have hlt : (Finset.univ.filter fun k : Fin mq => goodRowS s k).card < 384 * d' :=
            Nat.lt_of_not_ge hg
          omega
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        have hcast : ENNReal.ofReal (16 * (d' : ℝ)) ≤
            ((Finset.univ.filter fun k : Fin mq => ¬ goodRowS s k).card : ℝ≥0∞) := by
          have h1 : (16 * (d' : ℝ)) = ((16 * d' : ℕ) : ℝ) := by push_cast; ring
          rw [h1, ENNReal.ofReal_natCast]
          exact_mod_cast hbad_ge
        gcongr
    have hsum_le :
        ENNReal.ofReal (16 * (d' : ℝ)) * (∑' s : S, if ¬ goodState s then μ s else 0) ≤
          ENNReal.ofReal ((mq : ℝ) * (6 * β)) := by
      rw [← ENNReal.tsum_mul_left]
      have hswap :
          (∑' s : S, ∑ k : Fin mq, if ¬ goodRowS s k then μ s else 0) =
            ∑ k : Fin mq, ∑' s : S, (if ¬ goodRowS s k then μ s else 0) := by
        have hL : (∑' s : S, ∑ k : Fin mq, if ¬ goodRowS s k then μ s else 0) =
            ∑' s : S, ∑' k : Fin mq, if ¬ goodRowS s k then μ s else 0 :=
          tsum_congr fun s => (tsum_fintype _).symm
        rw [hL, tsum_comm, tsum_fintype]
      calc
        ∑' s : S, ENNReal.ofReal (16 * (d' : ℝ)) * (if ¬ goodState s then μ s else 0)
          ≤ ∑' s : S, ∑ k : Fin mq, (if ¬ goodRowS s k then μ s else 0) :=
            tsum_le_tsum hpt
        _ = ∑ k : Fin mq, ∑' s : S, (if ¬ goodRowS s k then μ s else 0) := hswap
        _ ≤ ∑ _k : Fin mq, ENNReal.ofReal (6 * β) := Finset.sum_le_sum fun k _ => hbad_row_prob k
        _ = (mq : ℝ≥0∞) * ENNReal.ofReal (6 * β) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = ENNReal.ofReal ((mq : ℝ) * (6 * β)) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg mq)]
    have h16pos : (0 : ℝ) < 16 * (d' : ℝ) := by positivity
    have h16enn_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (16 * (d' : ℝ)) := ENNReal.ofReal_pos.mpr h16pos
    have hdiv : (∑' s : S, if ¬ goodState s then μ s else 0) ≤
        ENNReal.ofReal ((mq : ℝ) * (6 * β)) / ENNReal.ofReal (16 * (d' : ℝ)) := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl h16enn_pos.ne') (Or.inl ENNReal.ofReal_ne_top)]
      rw [mul_comm]
      exact hsum_le
    refine hdiv.trans ?_
    rw [← ENNReal.ofReal_div_of_pos h16pos]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ h16pos]
    have hmqR : (mq : ℝ) = 400 * (d' : ℝ) := by exact_mod_cast (rfl : mq = 400 * d')
    rw [hmqR]
    nlinarith
  have htot :
      (∑' s : S, if goodState s then μ s else 0) +
      (∑' s : S, if ¬ goodState s then μ s else 0) = 1 := by
    rw [← tsum_add]
    have : ∀ s : S, (if goodState s then μ s else 0) + (if ¬ goodState s then μ s else 0) = μ s :=
      fun s => by by_cases hg : goodState s <;> simp [hg]
    simp_rw [this, μ.tsum_coe]
  have hne1 : (∑' s : S, if goodState s then μ s else 0) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans_eq htot)
  have hne2 : (∑' s : S, if ¬ goodState s then μ s else 0) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (le_add_self.trans_eq htot)
  have htr :
      (∑' s : S, if goodState s then μ s else 0).toReal +
      (∑' s : S, if ¬ goodState s then μ s else 0).toReal = 1 := by
    have := congrArg ENNReal.toReal htot
    rwa [ENNReal.toReal_add hne1 hne2, ENNReal.toReal_one] at this
  have htr2 : (∑' s : S, if ¬ goodState s then μ s else 0).toReal ≤ 15 / 100 := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbad_state_prob
    rwa [ENNReal.toReal_ofReal (by norm_num)] at this
  rw [← ENNReal.ofReal_toReal hne1]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Convert Hamming accuracy `≥ 0.8415` at radius `d' / 16` into average coordinate accuracy `> 0.788`. -/
private lemma pan_coord_acc_of_hamming_acc {d' : ℕ} (hd' : 1 ≤ d')
    (Q : (Fin d' → Bool) → PMF (Fin d' → Bool))
    (hHamming : ∀ z : Fin d' → Bool,
      (0.8415 : ℝ) ≤ ((Q z).toMeasure {zBar | (HammingDist zBar z : ℝ) ≤ (d' : ℝ) / 16}).toReal) :
    (0.788 : ℝ) <
      (1 / (d' : ℝ)) * ∑ j : Fin d',
        (1 / (2 ^ d' : ℝ)) * ∑ z : Fin d' → Bool,
          ((Q z).toMeasure {zBar | zBar j = z j}).toReal := by
  classical
  have hacc_lb : ∀ z : Fin d' → Bool,
      (0.788 : ℝ) <
        (1 / (d' : ℝ)) * ∑ j : Fin d', ((Q z).toMeasure {zBar | zBar j = z j}).toReal := by
    intro z
    have hsum_eq :
        ∑ j : Fin d', ((Q z).toMeasure {zBar | zBar j = z j}).toReal =
          ∑ zBar : Fin d' → Bool, ((Q z) zBar).toReal * ((d' - HammingDist zBar z : ℕ) : ℝ) := by
      have hcoord_eq : ∀ j : Fin d',
          ((Q z).toMeasure {zBar | zBar j = z j}).toReal =
            ∑ zBar : Fin d' → Bool, ((Q z) zBar).toReal * (if zBar j = z j then (1 : ℝ) else 0) := by
        intro j
        rw [PMF.toMeasure_apply_fintype, ENNReal.toReal_sum (fun zBar _ => by
          by_cases h : zBar j = z j
          · simp [Set.indicator_of_mem (show zBar ∈ {w | w j = z j} from h), PMF.apply_ne_top]
          · simp [Set.indicator_of_notMem (show zBar ∉ {w | w j = z j} from h)])]
        refine Finset.sum_congr rfl fun zBar _ => ?_
        by_cases h : zBar j = z j <;> simp [h]
      simp_rw [hcoord_eq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun zBar _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      have htot :
          (Finset.univ.filter fun j : Fin d' => zBar j = z j).card + HammingDist zBar z = d' := by
        unfold HammingDist hammingDist
        have hcompl : (Finset.univ.filter fun j : Fin d' => zBar j ≠ z j) =
            (Finset.univ.filter fun j : Fin d' => zBar j = z j)ᶜ := by ext j; simp
        rw [hcompl, Finset.card_add_card_compl, Fintype.card_fin]
      have hcard : (Finset.univ.filter fun j : Fin d' => zBar j = z j).card = d' - HammingDist zBar z := by
        omega
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
    rw [hsum_eq]
    set GoodZ : Finset (Fin d' → Bool) :=
      Finset.univ.filter fun zBar => (HammingDist zBar z : ℝ) ≤ (d' : ℝ) / 16
    have hgood_mass :
        (0.8415 : ℝ) ≤ ∑ zBar ∈ GoodZ, ((Q z) zBar).toReal := by
      have hEq :
          ((Q z).toMeasure {zBar | (HammingDist zBar z : ℝ) ≤ (d' : ℝ) / 16}).toReal =
            ∑ zBar ∈ GoodZ, ((Q z) zBar).toReal := by
        rw [PMF.toMeasure_apply_fintype, ENNReal.toReal_sum (fun zBar _ => by
          by_cases h : (HammingDist zBar z : ℝ) ≤ (d' : ℝ) / 16
          · simp [Set.indicator_of_mem (show zBar ∈ {w | (HammingDist w z : ℝ) ≤ (d' : ℝ) / 16} from h),
              PMF.apply_ne_top]
          · simp [Set.indicator_of_notMem (show zBar ∉ {w | (HammingDist w z : ℝ) ≤ (d' : ℝ) / 16} from h)])]
        have hite : ∀ zBar : Fin d' → Bool,
            (({w : Fin d' → Bool | (HammingDist w z : ℝ) ≤ (d' : ℝ) / 16}).indicator (⇑(Q z)) zBar).toReal =
              if (HammingDist zBar z : ℝ) ≤ (d' : ℝ) / 16 then ((Q z) zBar).toReal else 0 := by
          intro zBar
          by_cases h : (HammingDist zBar z : ℝ) ≤ (d' : ℝ) / 16 <;> simp [h]
        simp_rw [hite, ← Finset.sum_filter]
        rfl
      rw [← hEq]
      exact hHamming z
    have hge_good :
        (15 / 16 : ℝ) * (d' : ℝ) * (∑ zBar ∈ GoodZ, ((Q z) zBar).toReal) ≤
          ∑ zBar : Fin d' → Bool, ((Q z) zBar).toReal * ((d' - HammingDist zBar z : ℕ) : ℝ) := by
      calc
        (15 / 16 : ℝ) * (d' : ℝ) * (∑ zBar ∈ GoodZ, ((Q z) zBar).toReal)
          = ∑ zBar ∈ GoodZ, ((Q z) zBar).toReal * ((15 / 16 : ℝ) * (d' : ℝ)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ ∑ zBar ∈ GoodZ, ((Q z) zBar).toReal * ((d' - HammingDist zBar z : ℕ) : ℝ) := by
            refine Finset.sum_le_sum fun zBar hzBar => ?_
            refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            have hhd : (HammingDist zBar z : ℝ) ≤ (d' : ℝ) / 16 := (Finset.mem_filter.mp hzBar).2
            have hhd_le : HammingDist zBar z ≤ d' := by
              have : (HammingDist zBar z : ℝ) ≤ (d' : ℝ) := by linarith
              exact_mod_cast this
            rw [Nat.cast_sub hhd_le]
            linarith
        _ ≤ ∑ zBar : Fin d' → Bool, ((Q z) zBar).toReal * ((d' - HammingDist zBar z : ℕ) : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
    have hd'_pos : (0 : ℝ) < (d' : ℝ) := by exact_mod_cast hd'
    have h1 : (0.8415 : ℝ) * (15 / 16 : ℝ) ≤
        (1 / (d' : ℝ)) * ∑ zBar : Fin d' → Bool, ((Q z) zBar).toReal * ((d' - HammingDist zBar z : ℕ) : ℝ) := by
      rw [one_div_mul_eq_div, le_div_iff₀ hd'_pos]
      have h2 := mul_le_mul_of_nonneg_left hgood_mass (show (0 : ℝ) ≤ (15 / 16 : ℝ) * (d' : ℝ) by positivity)
      linarith
    linarith
  have hswap :
      (1 / (d' : ℝ)) * ∑ j : Fin d',
          (1 / (2 ^ d' : ℝ)) * ∑ z : Fin d' → Bool,
            ((Q z).toMeasure {zBar | zBar j = z j}).toReal =
      (1 / (2 ^ d' : ℝ)) * ∑ z : Fin d' → Bool,
          (1 / (d' : ℝ)) * ∑ j : Fin d',
            ((Q z).toMeasure {zBar | zBar j = z j}).toReal := by
    simp_rw [← Finset.mul_sum]
    rw [Finset.sum_comm]
    ring
  rw [hswap]
  have h2pos : (0 : ℝ) < 2 ^ d' := by positivity
  rw [one_div_mul_eq_div, lt_div_iff₀ h2pos]
  calc
    (0.788 : ℝ) * (2 ^ d' : ℝ)
      = ∑ _z : Fin d' → Bool, (0.788 : ℝ) := by
        simp [Finset.sum_const, Fintype.card_bool, Fintype.card_fin, mul_comm]
    _ < ∑ z : Fin d' → Bool, (1 / (d' : ℝ)) * ∑ j : Fin d',
          ((Q z).toMeasure {zBar | zBar j = z j}).toReal :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun z _ => hacc_lb z

/-- **Theorem 4 (Master Twin-Block Bilinear Pan-Privacy Lower Bound, `thm:book-pan`, 100% Unconditional)**:
Let `d ≥ 8`, `ε ∈ (0, ln 2 / 2]`, `δ ≤ ε / 20`, `p ≥ 0`, `p ≠ 1`, `b ≥ 1`, `m ≥ 1` with `b ≤ d / 4`
and `b * m ≤ ⌊ln 2 / (2 * ε)⌋₊`, `d' = d / (2 * b)` (`≥ 2`), and `T ≥ 2 * b * m * d'`.
Let `A` be ANY 1-pass `(ε, δ)`-pan-private streaming algorithm (even with UNBOUNDED state space `S`)
estimating `F_p` to additive error `Δ ≥ 0` with failure probability `β ≤ 10^{-3}` on all streams
of length `≤ T` over `Fin d`. Then unconditionally:
`Δ > (|2^p - 2| / 32) * b * m^p * √d'`. -/
theorem theorem4_master_pan_privacy_bound {d T b m : ℕ} {S : Type*}
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {ε δ β Δ p : ℝ}
    (_hd : 8 ≤ d) (hε0 : 0 < ε) (hε1 : ε ≤ Real.log 2 / 2)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ ε / 20)
    (_hβ0 : 0 ≤ β) (hβ1 : β ≤ 1 / 1000)
    (hΔ0 : 0 ≤ Δ)
    (_hp0 : 0 ≤ p) (hp1 : p ≠ 1)
    (hb : 1 ≤ b) (hm : 1 ≤ m)
    (hb_le : b ≤ d / 4)
    (hbm_le : b * m ≤ ⌊Real.log 2 / (2 * ε)⌋₊)
    (hT : 2 * b * m * (d / (2 * b)) ≤ T)
    (A : OnePassStreamingAlg (Fin d) S ℝ)
    (hPan : PanPrivate A EventSubstAdj T ε δ)
    (hUtil : ∀ σ : EventStream (Fin d), σ.length ≤ T → (∀ u : Fin d, σ.count u ≤ 2 * m) →
      ((A.eval σ).toMeasure {y : ℝ | Δ < |y - freqMoment p σ|}).toReal ≤ β) :
    (|(2 : ℝ) ^ p - 2| / 32) * (b : ℝ) * (m : ℝ) ^ p * Real.sqrt ((d / (2 * b) : ℕ) : ℝ) < Δ := by
  classical
  set d' : ℕ := d / (2 * b)
  have hd'_ge2 : 2 ≤ d' := by
    have h1 : 2 * (2 * b) ≤ d := by omega
    exact (Nat.le_div_iff_mul_le (by omega : 0 < 2 * b)).mpr (by omega)
  have hd'_ge1 : 1 ≤ d' := by omega
  have hfit : 2 * b * d' ≤ d := Nat.mul_div_le d (2 * b)
  have hb_pos : 0 < b := hb
  have hm_pos : 0 < m := hm
  have h2p_ne : (2 : ℝ) ^ p - 2 ≠ 0 := by
    intro h0
    have hEq : (2 : ℝ) ^ p = (2 : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith
    exact hp1 (Real.rpow_right_inj (by norm_num) (by norm_num) |>.mp hEq)
  have h2p_abs_pos : 0 < |(2 : ℝ) ^ p - 2| := abs_pos.mpr h2p_ne
  have hbmp_pos : 0 < (b : ℝ) * (m : ℝ) ^ p := by
    have : 0 < (m : ℝ) := by exact_mod_cast hm_pos
    exact mul_pos (by exact_mod_cast hb_pos) (Real.rpow_pos_of_pos this p)
  -- Prefix length `t₀ = d' * (b * m) ≤ T`.
  let t₀ : ℕ := d' * (b * m)
  have ht₀_le : t₀ ≤ T := by
    have : t₀ ≤ 2 * b * m * d' := by
      have hmul : 2 * b * m * d' = 2 * (d' * (b * m)) := by ring
      dsimp only [t₀]; omega
    exact this.trans hT
  -- Step 1: Fixed-step state `M(z) = A.stateAfter (twinPrefix z)` is `(ε', δ')`-`ProbApproxDP`
  -- under `HammingAdj` on `Fin d' → Bool`, with `ε' = b * m * ε ≤ ln 2 / 2` and `δ' < 0.025`!
  let M : (Fin d' → Bool) → PMF S := fun z => A.stateAfter (twinPrefix hfit hb_pos hm_pos z)
  have hM_dp : ProbApproxDP (fun z => (M z).toMeasure) HammingAdj
      ((b * m : ℕ) * ε) ((∑ j ∈ Finset.range (b * m), Real.exp ((j : ℝ) * ε)) * δ) := by
    have hpref_dp := hPan.prefix_state_dp ht₀_le
    have hsum_nn : 0 ≤ (∑ j ∈ Finset.range (b * m), Real.exp ((j : ℝ) * ε)) * δ :=
      mul_nonneg (Finset.sum_nonneg fun _ _ => Real.exp_nonneg _) hδ0
    refine ⟨fun _ => inferInstance, by positivity, hsum_nn, ?_⟩
    intro z₁ z₂ hadj E hE
    have hhd : HammingDist (twinPrefixVec hfit hb_pos hm_pos z₁)
        (twinPrefixVec hfit hb_pos hm_pos z₂) ≤ b * m :=
      twinPrefixVec_hammingDist_le hfit hb_pos hm_pos hadj
    have hchain_vec : AdjChain HammingAdj (b * m)
        (twinPrefixVec hfit hb_pos hm_pos z₁) (twinPrefixVec hfit hb_pos hm_pos z₂) :=
      adjChain_hammingAdj_of_hammingDist_le hhd
    -- Lift `AdjChain HammingAdj` on `Fin t₀ → Fin d` to `AdjChain` on `{σ // σ.length = t₀}`!
    have hlift : ∀ {k : ℕ} {v₁ v₂ : Fin t₀ → Fin d},
        AdjChain HammingAdj k v₁ v₂ →
        AdjChain (fun σ σ' : {σ : EventStream (Fin d) // σ.length = t₀} => EventSubstAdj σ.1 σ'.1)
          k ⟨List.ofFn v₁, by simp⟩ ⟨List.ofFn v₂, by simp⟩ := by
      intro k v₁ v₂ hc
      induction hc with
      | refl v => exact AdjChain.refl _
      | step hab _ ih => exact AdjChain.step (eventSubstAdj_ofFn_of_hammingAdj hab) ih
    have hchain_list := hlift hchain_vec
    have hgrp := hpref_dp.2.2.2.group_privacy hδ0 (b * m)
    exact hgrp ⟨twinPrefix hfit hb_pos hm_pos z₁, twinPrefix_length hfit hb_pos hm_pos z₁⟩
      ⟨twinPrefix hfit hb_pos hm_pos z₂, twinPrefix_length hfit hb_pos hm_pos z₂⟩ hchain_list E hE
  -- Bound `ε' ≤ ln 2 / 2` and `δ' < 0.025`
  set ε' : ℝ := ((b * m : ℕ) : ℝ) * ε
  set δ' : ℝ := (∑ j ∈ Finset.range (b * m), Real.exp ((j : ℝ) * ε)) * δ
  have hε'_le : ε' ≤ Real.log 2 / 2 := by
    have hbmR : ((b * m : ℕ) : ℝ) ≤ Real.log 2 / (2 * ε) :=
      (Nat.cast_le.mpr hbm_le).trans (Nat.floor_le (by
        have : 0 < Real.log 2 := Real.log_pos (by norm_num)
        positivity))
    have h1 := mul_le_mul_of_nonneg_right hbmR hε0.le
    have h2 : Real.log 2 / (2 * ε) * ε = Real.log 2 / 2 := by field_simp [hε0.ne']
    linarith
  have hexpε'_le : Real.exp ε' ≤ Real.sqrt 2 := by
    calc
      Real.exp ε' ≤ Real.exp (Real.log 2 / 2) := Real.exp_le_exp.mpr hε'_le
      _ = Real.sqrt 2 := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring
  have hδ'_lt : δ' < 0.025 := by
    have hgeom : ∑ j ∈ Finset.range (b * m), Real.exp ((j : ℝ) * ε) ≤
        ((b * m : ℕ) : ℝ) * Real.exp ε' := sum_exp_le_mul_exp hε0.le (b * m)
    have h1 : δ' ≤ Real.exp ε' * (((b * m : ℕ) : ℝ) * δ) := by
      calc
        δ' = (∑ j ∈ Finset.range (b * m), Real.exp ((j : ℝ) * ε)) * δ := rfl
        _ ≤ (((b * m : ℕ) : ℝ) * Real.exp ε') * δ := mul_le_mul_of_nonneg_right hgeom hδ0
        _ = Real.exp ε' * (((b * m : ℕ) : ℝ) * δ) := by ring
    have h2 : ((b * m : ℕ) : ℝ) * δ ≤ Real.log 2 / 40 := by
      have hbm_δ : ((b * m : ℕ) : ℝ) * δ ≤ ((b * m : ℕ) : ℝ) * (ε / 20) :=
        mul_le_mul_of_nonneg_left hδ1 (Nat.cast_nonneg _)
      linarith
    have ⟨hlog2, hsqrt2, _⟩ := log_two_and_sqrt_two_bounds
    have h3 : Real.exp ε' * (((b * m : ℕ) : ℝ) * δ) ≤ Real.sqrt 2 * (Real.log 2 / 40) :=
      mul_le_mul hexpε'_le h2 (by positivity) (Real.sqrt_nonneg 2)
    have h4 : Real.sqrt 2 * (Real.log 2 / 40) < 1.415 * (0.694 / 40) := by
      have : 0 < Real.log 2 / 40 := div_pos (Real.log_pos (by norm_num)) (by norm_num)
      nlinarith [Real.sqrt_nonneg 2]
    norm_num at h4
    linarith
  -- Step 2: Obtain deterministic Paley–Zygmund matrix `Y` (`m_q = 400 * d'`) from Lemma 5.1!
  set mq : ℕ := 400 * d'
  obtain ⟨Y, hY⟩ := lemma_paley_zygmund_matrix d' hd'_ge1
  have hmq_pos : 0 < mq := by omega
  -- Choose amplification count `hAmp` so `(2 / 3) * (8 / 9)^hAmp ≤ 1 / (200 * mq)`!
  have hExists_h : ∃ hAmp : ℕ, (2 / 3 : ℝ) * (8 / 9 : ℝ) ^ hAmp ≤ 1 / (200 * (mq : ℝ)) := by
    have htend : Filter.Tendsto (fun n : ℕ => (8 / 9 : ℝ) ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hpos : (0 : ℝ) < 1 / (200 * (mq : ℝ)) := by positivity
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) (1 / (200 * (mq : ℝ))) hpos
    refine ⟨N, ?_⟩
    have hN0 := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN0
    linarith
  obtain ⟨hAmp, hhAmp⟩ := hExists_h
  set K : ℕ := 2 * hAmp + 1
  -- Define `η = 2 Δ / (|2^p - 2| * b * m^p)`. Assume toward contradiction `Δ ≤ (|2^p - 2|/32) b m^p √d'`,
  -- i.e. `η ≤ √d' / 16`!
  by_contra hnot_lt
  push Not at hnot_lt
  set η : ℝ := 2 * Δ / (|(2 : ℝ) ^ p - 2| * ((b : ℝ) * (m : ℝ) ^ p))
  have hη_nn : 0 ≤ η := by positivity
  have hη_le : η ≤ Real.sqrt (d' : ℝ) / 16 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  -- Construct the adversary's pure post-processing randomized decoder `D : S → PMF (Fin d' → Bool)`!
  -- For a fixed state `s : S`, run `2 * mq` independent `K`-copy median queries (`y⁺_k` and `y⁻_k`),
  -- compute `a_k`, and deterministically choose any `zBar` matching `≥ (96/100) * mq = 384 * d'` rows within `2 * η`!
  let queryDist : S → Fin (2 * mq) → PMF ℝ := fun s idx =>
    let k : Fin mq := ⟨idx.1 / 2, Nat.div_lt_of_lt_mul idx.2⟩
    let suf := if idx.1 % 2 = 0 then twinSuffix (m := m) hfit (Y k)
               else twinSuffix (m := m) hfit (fun j => !(Y k j))
    (iidPMF K (A.suffixOut s suf)).map vecMedian
  let aVal : (Fin (2 * mq) → ℝ) → Fin mq → ℝ := fun vals k =>
    let fPlus := vals ⟨2 * k.1, by omega⟩
    let fMinus := vals ⟨2 * k.1 + 1, by omega⟩
    2 * (fPlus - fMinus - (2 : ℝ) ^ (p - 1) * (b : ℝ) * (m : ℝ) ^ p * (∑ j : Fin d', signR (Y k j))) /
      (((2 : ℝ) ^ p - 2) * (b : ℝ) * (m : ℝ) ^ p)
  let decodeFromVals : (Fin (2 * mq) → ℝ) → (Fin d' → Bool) := fun vals =>
    if hex : ∃ zBar : Fin d' → Bool,
        384 * d' ≤ (Finset.univ.filter fun k : Fin mq =>
          |aVal vals k - radDot (Y k) (fun j => signR (zBar j))| ≤ 2 * η).card then
      Classical.choose hex
    else
      fun _ => false
  let D : S → PMF (Fin d' → Bool) := fun s =>
    (piPMF (queryDist s)).map decodeFromVals
  let Q : (Fin d' → Bool) → PMF (Fin d' → Bool) := fun z => (M z).bind D
  -- Step 2a: `Q` is `(ε', δ')`-`ProbApproxDP` by pure post-processing (`ApproxDP.postprocess_pmf_bind`)!
  have hQ_dp : ProbApproxDP (fun z => (Q z).toMeasure) HammingAdj ε' δ' := by
    refine ⟨fun _ => inferInstance, hM_dp.2.1, hM_dp.2.2.1, ?_⟩
    exact hM_dp.2.2.2.postprocess_pmf_bind D
  -- Upper bound on average coordinate accuracy from DP: `< 0.597`!
  have hdp_ub :
      (1 / (d' : ℝ)) * ∑ j : Fin d',
          (1 / (2 ^ d' : ℝ)) * ∑ z : Fin d' → Bool,
            ((Q z).toMeasure {zBar | zBar j = z j}).toReal < 0.597 := by
    have h1 := dp_avg_coord_accuracy_le hd'_ge1 Q hQ_dp
    have h2 : (Real.exp ε' + δ') / (1 + Real.exp ε') < (Real.sqrt 2 + 0.025) / (1 + Real.sqrt 2) := by
      have hpos1 : 0 < 1 + Real.exp ε' := by positivity
      have hpos2 : 0 < 1 + Real.sqrt 2 := by positivity
      rw [div_lt_div_iff₀ hpos1 hpos2]
      have hexp_ge1 : 1 ≤ Real.exp ε' := Real.one_le_exp hM_dp.2.1
      have h1_lt : Real.exp ε' + δ' < Real.exp ε' + 0.025 := by linarith
      have h2_le : (Real.exp ε' + 0.025) * (1 + Real.sqrt 2) ≤ (Real.sqrt 2 + 0.025) * (1 + Real.exp ε') := by
        nlinarith [hexpε'_le]
      nlinarith
    exact lt_of_le_of_lt h1 (lt_trans h2 log_two_and_sqrt_two_bounds.2.2)
  -- Step 2b: Lower bound on Hamming accuracy for EVERY fixed `z`:
  -- `Pr_{zBar ~ Q z}[HammingDist zBar z ≤ d' / 16] ≥ 0.85 * 0.99 = 0.8415`!
  have hHamming_acc : ∀ z : Fin d' → Bool,
      (0.8415 : ℝ) ≤ ((Q z).toMeasure {zBar | (HammingDist zBar z : ℝ) ≤ (d' : ℝ) / 16}).toReal := by
    intro z
    let sufOf : Fin (2 * mq) → EventStream (Fin d) := fun idx =>
      let k : Fin mq := ⟨idx.1 / 2, Nat.div_lt_of_lt_mul idx.2⟩
      if idx.1 % 2 = 0 then twinSuffix (m := m) hfit (Y k)
      else twinSuffix (m := m) hfit (fun j => !(Y k j))
    let trueF : Fin (2 * mq) → ℝ := fun idx =>
      freqMoment p (twinPrefix hfit hb_pos hm_pos z ++ sufOf idx)
    let pFail : S → Fin (2 * mq) → ℝ := fun s idx =>
      (∑' y : ℝ, if Δ < |y - trueF idx| then A.suffixOut s (sufOf idx) y else 0).toReal
    -- Expected failure over `s ~ M z` is at most `β ≤ 1/1000` for every `idx`!
    have hE_pFail : ∀ idx : Fin (2 * mq),
        ∑' s : S, (M z s) * ENNReal.ofReal (pFail s idx) ≤ ENNReal.ofReal β := by
      intro idx
      have hlen : (twinPrefix hfit hb_pos hm_pos z ++ sufOf idx).length ≤ T := by
        rw [List.length_append, twinPrefix_length]
        have hsuf_le : (sufOf idx).length ≤ d' * (b * m) := by
          dsimp only [sufOf]
          split_ifs <;> exact twinSuffix_length_le hfit _
        have : d' * (b * m) + d' * (b * m) = 2 * b * m * d' := by ring
        omega
      have hmaxfreq : ∀ u : Fin d, (twinPrefix hfit hb_pos hm_pos z ++ sufOf idx).count u ≤ 2 * m := by
        intro u
        by_cases hu : 2 * b * d' ≤ u.1
        · dsimp only [sufOf]
          split_ifs
          · rw [twinBlock_count_outside hfit hb_pos hm_pos z _ hu]; omega
          · rw [twinBlock_count_outside hfit hb_pos hm_pos z _ hu]; omega
        · push Not at hu
          let q := u.1 / b
          let r : Fin b := ⟨u.1 % b, Nat.mod_lt u.1 hb_pos⟩
          have hq_lt : q < 2 * d' := Nat.div_lt_of_lt_mul (by nlinarith)
          let j : Fin d' := ⟨q / 2, by omega⟩
          have hdiv : b * q + u.1 % b = u.1 := Nat.div_add_mod u.1 b
          have hqdiv := Nat.div_add_mod q 2
          by_cases hpar : q % 2 = 0
          · have h2q : 2 * (q / 2) = q := by omega
            have hu_eq : u = activeItem hfit j r := by
              apply Fin.ext
              dsimp only [activeItem, j, r]
              rw [h2q, mul_comm q b]
              exact hdiv.symm
            rw [hu_eq, List.count_append, twinPrefix_count_active]
            rcases Nat.mod_two_eq_zero_or_one idx.1 with hmod | hmod <;>
              simp only [sufOf, hmod, ↓reduceIte, one_ne_zero, twinSuffix_count_active] <;>
              split_ifs <;> omega
          · have h2q : 2 * (q / 2) + 1 = q := by omega
            have hu_eq : u = twinItem hfit j r := by
              apply Fin.ext
              dsimp only [twinItem, j, r]
              rw [h2q, mul_comm q b]
              exact hdiv.symm
            rw [hu_eq, List.count_append, twinPrefix_count_twin]
            rcases Nat.mod_two_eq_zero_or_one idx.1 with hmod | hmod <;>
              simp only [sufOf, hmod, ↓reduceIte, one_ne_zero, twinSuffix_count_twin] <;>
              split_ifs <;> omega
      have hu := hUtil (twinPrefix hfit hb_pos hm_pos z ++ sufOf idx) hlen hmaxfreq
      have heval_eq :
          (A.eval (twinPrefix hfit hb_pos hm_pos z ++ sufOf idx)).toMeasure {y : ℝ | Δ < |y - trueF idx|} =
            ∑' s : S, M z s * ENNReal.ofReal (pFail s idx) := by
        have hmeas_ev : MeasurableSet ({y : ℝ | Δ < |y - trueF idx|} : Set ℝ) :=
          measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_id.sub measurable_const))
        rw [A.eval_append]
        change ((M z).bind fun s => A.suffixOut s (sufOf idx)).toMeasure {y : ℝ | Δ < |y - trueF idx|} = _
        rw [PMF.toMeasure_apply _ hmeas_ev]
        have hterm : ∀ y : ℝ,
            ({y : ℝ | Δ < |y - trueF idx|}).indicator
              (⇑((M z).bind fun s => A.suffixOut s (sufOf idx))) y =
            ∑' s : S, M z s * (if Δ < |y - trueF idx| then A.suffixOut s (sufOf idx) y else 0) := by
          intro y
          by_cases hy : Δ < |y - trueF idx|
          · rw [Set.indicator_of_mem (show y ∈ {y : ℝ | Δ < |y - trueF idx|} from hy), PMF.bind_apply]
            refine tsum_congr fun s => by simp only [hy, ↓reduceIte]
          · rw [Set.indicator_of_notMem (show y ∉ {y : ℝ | Δ < |y - trueF idx|} from hy)]
            symm
            refine tsum_eq_zero_iff.mpr fun s => by simp only [hy, ↓reduceIte, mul_zero]
        simp_rw [hterm]
        rw [tsum_comm]
        refine tsum_congr fun s => ?_
        rw [ENNReal.tsum_mul_left]
        congr 1
        have hle1 : (∑' y : ℝ, if Δ < |y - trueF idx| then A.suffixOut s (sufOf idx) y else 0) ≤ 1 := by
          calc
            _ ≤ ∑' y : ℝ, A.suffixOut s (sufOf idx) y :=
                tsum_le_tsum fun y => by split_ifs <;> simp
            _ = 1 := (A.suffixOut s (sufOf idx)).tsum_coe
        exact (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hle1)).symm
      rw [← heval_eq]
      have hne_top : (A.eval (twinPrefix hfit hb_pos hm_pos z ++ sufOf idx)).toMeasure
          {y : ℝ | Δ < |y - trueF idx|} ≠ ⊤ := measure_ne_top _ _
      rw [← ENNReal.ofReal_toReal hne_top]
      exact ENNReal.ofReal_le_ofReal hu
    let goodRowS : S → Fin mq → Prop := fun s k =>
      pFail s ⟨2 * k.1, by omega⟩ ≤ 1 / 3 ∧ pFail s ⟨2 * k.1 + 1, by omega⟩ ≤ 1 / 3
    let goodState : S → Prop := fun s =>
      384 * d' ≤ (Finset.univ.filter fun k : Fin mq => goodRowS s k).card
    have hgood_state_prob :
        ENNReal.ofReal (85 / 100) ≤ ∑' s : S, (if goodState s then M z s else 0) :=
      pan_double_markov_good_state hd'_ge1 (M z) pFail _hβ0 hβ1 hE_pFail
    -- Step 2c: For EVERY good state `s`, the decoder `D s` outputs `zBar` with `HammingDist zBar z ≤ d' / 16`
    -- with probability at least `0.99`!
    have hgood_decode : ∀ s : S, goodState s →
        ENNReal.ofReal (99 / 100) ≤
          (D s).toMeasure {zBar | (HammingDist zBar z : ℝ) ≤ (d' : ℝ) / 16} := by
      intro s hs
      let qBad : Fin (2 * mq) → Set ℝ := fun idx =>
        let k : Fin mq := ⟨idx.1 / 2, Nat.div_lt_of_lt_mul idx.2⟩
        if goodRowS s k then {y : ℝ | Δ < |y - trueF idx|} else ∅
      have hqBad_meas : ∀ idx, MeasurableSet (qBad idx) := by
        intro idx
        dsimp only [qBad]
        split_ifs
        · exact measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_id.sub measurable_const))
        · exact MeasurableSet.empty
      have hfail_le :
          ((piPMF (queryDist s)).toMeasure {vals | ∃ idx : Fin (2 * mq), vals idx ∈ qBad idx}).toReal ≤
            1 / 100 := by
        have hu := piPMF_exists_bad_le (queryDist s) qBad hqBad_meas
        have hterm : ∀ idx : Fin (2 * mq),
            ((queryDist s idx).toMeasure (qBad idx)).toReal ≤ 1 / (200 * (mq : ℝ)) := by
          intro idx
          dsimp only [qBad]
          split_ifs with hgk
          · have hp_le : (∑' x : ℝ, if Δ < |x - trueF idx| then A.suffixOut s (sufOf idx) x else 0).toReal ≤ 1 / 3 := by
              have hmod : idx.1 % 2 = 0 ∨ idx.1 % 2 = 1 := Nat.mod_two_eq_zero_or_one idx.1
              rcases hmod with h0 | h1
              · have hval : idx.1 = 2 * (idx.1 / 2) := by omega
                have hidx_eq : idx = ⟨2 * (idx.1 / 2), by omega⟩ := Fin.ext hval
                have h1' := hgk.1
                dsimp only [pFail] at h1'
                rwa [hidx_eq]
              · have hval : idx.1 = 2 * (idx.1 / 2) + 1 := by omega
                have hidx_eq : idx = ⟨2 * (idx.1 / 2) + 1, by omega⟩ := Fin.ext hval
                have h2' := hgk.2
                dsimp only [pFail] at h2'
                rwa [hidx_eq]
            exact (median_amp_tail_le (A.suffixOut s (sufOf idx)) (trueF idx) Δ hΔ0 hAmp hp_le).trans hhAmp
          · simp only [measure_empty, ENNReal.toReal_zero]
            positivity
        calc
          ((piPMF (queryDist s)).toMeasure {vals | ∃ idx : Fin (2 * mq), vals idx ∈ qBad idx}).toReal
            ≤ ∑ idx : Fin (2 * mq), ((queryDist s idx).toMeasure (qBad idx)).toReal := hu
          _ ≤ ∑ _idx : Fin (2 * mq), (1 / (200 * (mq : ℝ))) := Finset.sum_le_sum fun idx _ => hterm idx
          _ = (2 * (mq : ℝ)) * (1 / (200 * (mq : ℝ))) := by
              simp [Finset.sum_const, Fintype.card_fin]
          _ = 1 / 100 := by field_simp [hmq_pos.ne']; ring
      have hdet : ∀ vals : Fin (2 * mq) → ℝ,
          (¬ ∃ idx : Fin (2 * mq), vals idx ∈ qBad idx) →
          (HammingDist (decodeFromVals vals) z : ℝ) ≤ (d' : ℝ) / 16 := by
        intro vals hgood_vals
        have hz_good : ∀ k : Fin mq, goodRowS s k →
            |aVal vals k - radDot (Y k) (fun j => signR (z j))| ≤ 2 * η := by
          intro k hgk
          have h1 : |vals ⟨2 * k.1, by omega⟩ - trueF ⟨2 * k.1, by omega⟩| ≤ Δ := by
            by_contra hlt
            push Not at hlt
            apply hgood_vals
            refine ⟨⟨2 * k.1, by omega⟩, ?_⟩
            have hkeq : (⟨(2 * k.1) / 2, Nat.div_lt_of_lt_mul (by omega : 2 * k.1 < 2 * mq)⟩ : Fin mq) = k :=
              Fin.ext (by dsimp only; omega)
            dsimp only [qBad]
            rw [hkeq]
            simp [hgk, hlt]
          have h2 : |vals ⟨2 * k.1 + 1, by omega⟩ - trueF ⟨2 * k.1 + 1, by omega⟩| ≤ Δ := by
            by_contra hlt
            push Not at hlt
            apply hgood_vals
            refine ⟨⟨2 * k.1 + 1, by omega⟩, ?_⟩
            have hkeq : (⟨(2 * k.1 + 1) / 2, Nat.div_lt_of_lt_mul (by omega : 2 * k.1 + 1 < 2 * mq)⟩ : Fin mq) = k :=
              Fin.ext (by dsimp only; omega)
            dsimp only [qBad]
            rw [hkeq]
            simp [hgk, hlt]
          have hsym : trueF ⟨2 * k.1, by omega⟩ - trueF ⟨2 * k.1 + 1, by omega⟩ =
              (2 : ℝ) ^ (p - 1) * (b : ℝ) * (m : ℝ) ^ p * (∑ j : Fin d', signR (Y k j)) +
                (((2 : ℝ) ^ p - 2) / 2) * (b : ℝ) * (m : ℝ) ^ p *
                  radDot (Y k) (fun j => signR (z j)) := by
            have hEq1 : sufOf ⟨2 * k.1, by omega⟩ = twinSuffix (m := m) hfit (Y k) := by
              dsimp only [sufOf]
              simp
            have hEq2 : sufOf ⟨2 * k.1 + 1, by omega⟩ =
                twinSuffix (m := m) hfit (fun j => !(Y k j)) := by
              dsimp only [sufOf]
              have hval2 : (2 * k.1 + 1) / 2 = k.1 := by omega
              have hdiv : (⟨(2 * k.1 + 1) / 2, by omega⟩ : Fin mq) = k := Fin.ext hval2
              have hmod : (2 * k.1 + 1) % 2 = 1 := by omega
              simp [hdiv, hmod]
            dsimp only [trueF]
            rw [hEq1, hEq2]
            exact twinBlock_sym_diff hfit hb_pos hm_pos p z (Y k)
          have hdiff_eq :
              aVal vals k - radDot (Y k) (fun j => signR (z j)) =
                2 * ((vals ⟨2 * k.1, by omega⟩ - trueF ⟨2 * k.1, by omega⟩) -
                     (vals ⟨2 * k.1 + 1, by omega⟩ - trueF ⟨2 * k.1 + 1, by omega⟩)) /
                  (((2 : ℝ) ^ p - 2) * (b : ℝ) * (m : ℝ) ^ p) := by
            dsimp only [aVal]
            have hden : ((2 : ℝ) ^ p - 2) * (b : ℝ) * (m : ℝ) ^ p ≠ 0 := by
              have : ((2 : ℝ) ^ p - 2) * (b : ℝ) * (m : ℝ) ^ p =
                ((2 : ℝ) ^ p - 2) * ((b : ℝ) * (m : ℝ) ^ p) := by ring
              rw [this]; exact mul_ne_zero h2p_ne hbmp_pos.ne'
            have hnum :
                2 * (vals ⟨2 * k.1, by omega⟩ - vals ⟨2 * k.1 + 1, by omega⟩ -
                      (2 : ℝ) ^ (p - 1) * (b : ℝ) * (m : ℝ) ^ p * (∑ j : Fin d', signR (Y k j))) -
                  ((2 : ℝ) ^ p - 2) * (b : ℝ) * (m : ℝ) ^ p * radDot (Y k) (fun j => signR (z j)) =
                2 * ((vals ⟨2 * k.1, by omega⟩ - trueF ⟨2 * k.1, by omega⟩) -
                     (vals ⟨2 * k.1 + 1, by omega⟩ - trueF ⟨2 * k.1 + 1, by omega⟩)) := by
              linear_combination 2 * hsym
            rw [div_sub' hden, hnum]
          rw [hdiff_eq, abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
              abs_of_pos (by exact_mod_cast hb_pos : (0 : ℝ) < (b : ℝ)),
              abs_of_pos (Real.rpow_pos_of_pos (by exact_mod_cast hm_pos) p)]
          have htri :
              |(vals ⟨2 * k.1, by omega⟩ - trueF ⟨2 * k.1, by omega⟩) -
               (vals ⟨2 * k.1 + 1, by omega⟩ - trueF ⟨2 * k.1 + 1, by omega⟩)| ≤ 2 * Δ := by
            have := abs_sub (vals ⟨2 * k.1, by omega⟩ - trueF ⟨2 * k.1, by omega⟩)
              (vals ⟨2 * k.1 + 1, by omega⟩ - trueF ⟨2 * k.1 + 1, by omega⟩)
            linarith
          have h2η : 2 * η = 2 * (2 * Δ) / (|(2 : ℝ) ^ p - 2| * (b : ℝ) * (m : ℝ) ^ p) := by
            dsimp only [η]; ring
          rw [h2η]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htri (by norm_num))
            (by positivity)
        have hex : ∃ zBar : Fin d' → Bool,
            384 * d' ≤ (Finset.univ.filter fun k : Fin mq =>
              |aVal vals k - radDot (Y k) (fun j => signR (zBar j))| ≤ 2 * η).card := by
          refine ⟨z, hs.trans (Finset.card_le_card fun k hk => ?_)⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          exact hz_good k hk
        set zBar := decodeFromVals vals
        have hzBar_ge : 384 * d' ≤ (Finset.univ.filter fun k : Fin mq =>
            |aVal vals k - radDot (Y k) (fun j => signR (zBar j))| ≤ 2 * η).card := by
          have hzB_eq : zBar = Classical.choose hex := by
            dsimp only [zBar, decodeFromVals]
            simp only [hex, ↓reduceDIte]
          rw [hzB_eq]
          exact Classical.choose_spec hex
        have hz_ge : 384 * d' ≤ (Finset.univ.filter fun k : Fin mq =>
            |aVal vals k - radDot (Y k) (fun j => signR (z j))| ≤ 2 * η).card :=
          hs.trans (Finset.card_le_card fun k hk => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
            exact hz_good k hk)
        exact pan_decode_hamming_le hd'_ge1 Y hY (aVal vals) η hη_nn hη_le z zBar hzBar_ge hz_ge
      have hmeas_bad_all : MeasurableSet ({vals : Fin (2 * mq) → ℝ | ∃ idx : Fin (2 * mq), vals idx ∈ qBad idx}) := by
        have hEq : ({vals : Fin (2 * mq) → ℝ | ∃ idx : Fin (2 * mq), vals idx ∈ qBad idx}) =
            ⋃ idx : Fin (2 * mq), (fun vals : Fin (2 * mq) → ℝ => vals idx) ⁻¹' qBad idx := by
          ext vals; simp
        rw [hEq]
        exact MeasurableSet.iUnion fun idx => (measurable_pi_apply idx) (hqBad_meas idx)
      have hcompl_ge :
          ENNReal.ofReal (99 / 100) ≤
            (piPMF (queryDist s)).toMeasure
              ({vals : Fin (2 * mq) → ℝ | ∃ idx : Fin (2 * mq), vals idx ∈ qBad idx})ᶜ := by
        have htot := measure_add_measure_compl
          (μ := (piPMF (queryDist s)).toMeasure) hmeas_bad_all
        rw [measure_univ] at htot
        have hne1 : (piPMF (queryDist s)).toMeasure
            {vals : Fin (2 * mq) → ℝ | ∃ idx : Fin (2 * mq), vals idx ∈ qBad idx} ≠ ⊤ :=
          measure_ne_top _ _
        have hne2 : (piPMF (queryDist s)).toMeasure
            ({vals : Fin (2 * mq) → ℝ | ∃ idx : Fin (2 * mq), vals idx ∈ qBad idx})ᶜ ≠ ⊤ :=
          measure_ne_top _ _
        have htr := congrArg ENNReal.toReal htot
        rw [ENNReal.toReal_add hne1 hne2, ENNReal.toReal_one] at htr
        rw [← ENNReal.ofReal_toReal hne2]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      refine hcompl_ge.trans ?_
      rw [PMF.toMeasure_apply _ hmeas_bad_all.compl, PMF.toMeasure_apply _ MeasurableSet.of_discrete]
      have hterm_eq : ∀ zBar : Fin d' → Bool,
          ({zBar | (HammingDist zBar z : ℝ) ≤ (d' : ℝ) / 16}).indicator (⇑(D s)) zBar =
            ∑' vals : Fin (2 * mq) → ℝ,
              if zBar = decodeFromVals vals ∧ (HammingDist (decodeFromVals vals) z : ℝ) ≤ (d' : ℝ) / 16 then
                piPMF (queryDist s) vals
              else 0 := by
        intro zBar
        by_cases hzB : (HammingDist zBar z : ℝ) ≤ (d' : ℝ) / 16
        · rw [Set.indicator_of_mem (show zBar ∈ {w | (HammingDist w z : ℝ) ≤ (d' : ℝ) / 16} from hzB)]
          dsimp only [D]
          rw [PMF.map_apply]
          refine tsum_congr fun vals => ?_
          by_cases hv : zBar = decodeFromVals vals
          · subst hv; simp [hzB]
          · simp [hv]
        · rw [Set.indicator_of_notMem (show zBar ∉ {w | (HammingDist w z : ℝ) ≤ (d' : ℝ) / 16} from hzB)]
          symm
          refine tsum_eq_zero_iff.mpr fun vals => ?_
          by_cases hv : zBar = decodeFromVals vals
          · subst hv; simp [hzB]
          · simp [hv]
      simp_rw [hterm_eq]
      rw [tsum_comm]
      refine tsum_le_tsum fun vals => ?_
      rw [tsum_eq_single (decodeFromVals vals) (by intro zBar hzB; simp [hzB])]
      by_cases hval : vals ∈ ({vals : Fin (2 * mq) → ℝ | ∃ idx : Fin (2 * mq), vals idx ∈ qBad idx})ᶜ
      · rw [Set.indicator_of_mem hval]
        simp [hdet vals hval]
      · rw [Set.indicator_of_notMem hval]
        exact bot_le
    -- Combine `hgood_state_prob` (≥ 0.85) and `hgood_decode` (≥ 0.99) via `Q z = (M z).bind D`!
    have hQ_enn :
        ENNReal.ofReal (0.8415 : ℝ) ≤
          (Q z).toMeasure {zBar | (HammingDist zBar z : ℝ) ≤ (d' : ℝ) / 16} := by
      have hbind_eq :
          (Q z).toMeasure {zBar | (HammingDist zBar z : ℝ) ≤ (d' : ℝ) / 16} =
            ∑' s : S, M z s * (D s).toMeasure {zBar | (HammingDist zBar z : ℝ) ≤ (d' : ℝ) / 16} := by
        dsimp only [Q]
        rw [pmf_bind_toMeasure, Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,
            lintegral_pmf_toMeasure]
        refine tsum_congr fun s => mul_comm _ _
      rw [hbind_eq]
      calc
        ENNReal.ofReal (0.8415 : ℝ)
          = ENNReal.ofReal (85 / 100) * ENNReal.ofReal (99 / 100) := by
            rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
        _ ≤ (∑' s : S, if goodState s then M z s else 0) * ENNReal.ofReal (99 / 100) := by
            gcongr
        _ = ∑' s : S, (if goodState s then M z s else 0) * ENNReal.ofReal (99 / 100) :=
            (ENNReal.tsum_mul_right).symm
        _ ≤ ∑' s : S, M z s * (D s).toMeasure {zBar | (HammingDist zBar z : ℝ) ≤ (d' : ℝ) / 16} := by
            refine tsum_le_tsum fun s => ?_
            by_cases hs : goodState s
            · simp only [hs, ↓reduceIte]
              have hdec := hgood_decode s hs
              gcongr
            · simp [hs]
    have htr := ENNReal.toReal_mono (measure_ne_top _ _) hQ_enn
    rwa [ENNReal.toReal_ofReal (by norm_num)] at htr
  -- Step 2d: Convert Hamming accuracy `≥ 0.8415` into average coordinate accuracy `> 0.788`!
  have havg_lb := pan_coord_acc_of_hamming_acc hd'_ge1 Q hHamming_acc
  linarith

/-! #### 5.5 Immediate Corollaries of Theorem 4 (`F_0`, Superlinear `F_p`, and `‖f‖_p` for `1 < p < 2`) -/

/-- **Theorem 4, Corollary (1) — Distinct Elements (`F_0`, `p = 0`)**:
taking `b = min K₀ (d / 4)` and `m = 1` gives `Δ > (1 / 32) * b * √(d / (2 * b))`
(i.e. `Ω(min{d, √(d/ε)})`, separating 1-intrusion pan-privacy from standard DP `O(1/ε)`). -/
theorem theorem4_cor_F0 {d T : ℕ} {S : Type*}
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {ε δ β Δ : ℝ}
    (hd : 8 ≤ d) (hε0 : 0 < ε) (hε1 : ε ≤ Real.log 2 / 2)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ ε / 20)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1 / 1000) (hΔ0 : 0 ≤ Δ)
    (hT : d ≤ T)
    (A : OnePassStreamingAlg (Fin d) S ℝ)
    (hPan : PanPrivate A EventSubstAdj T ε δ)
    (hUtil : ∀ σ : EventStream (Fin d), σ.length ≤ T →
      ((A.eval σ).toMeasure {y : ℝ | Δ < |y - freqMoment 0 σ|}).toReal ≤ β) :
    let b := min ⌊Real.log 2 / (2 * ε)⌋₊ (d / 4)
    (1 / 32 : ℝ) * (b : ℝ) * Real.sqrt ((d / (2 * b) : ℕ) : ℝ) < Δ := by
  set K₀ := ⌊Real.log 2 / (2 * ε)⌋₊
  set b := min K₀ (d / 4)
  have hK₀_ge1 : 1 ≤ K₀ := Nat.le_floor (by
    have : (1 : ℝ) ≤ Real.log 2 / (2 * ε) := (one_le_div (by positivity)).mpr (by linarith)
    simpa using this)
  have hb_ge1 : 1 ≤ b := le_min hK₀_ge1 (by omega)
  have hb_le : b ≤ d / 4 := min_le_right _ _
  have hbm_le : b * 1 ≤ K₀ := by rw [mul_one]; exact min_le_left _ _
  have hT_le : 2 * b * 1 * (d / (2 * b)) ≤ T := by
    have h1 : 2 * b * (d / (2 * b)) ≤ d := Nat.mul_div_le d (2 * b)
    have h2 : 2 * b * 1 * (d / (2 * b)) = 2 * b * (d / (2 * b)) := by ring
    omega
  have h := theorem4_master_pan_privacy_bound (p := 0) (b := b) (m := 1)
    hd hε0 hε1 hδ0 hδ1 hβ0 hβ1 hΔ0 le_rfl (by norm_num) hb_ge1 le_rfl hb_le hbm_le hT_le A hPan
    (fun σ hlen _ => hUtil σ hlen)
  have h0 : |(2 : ℝ) ^ (0 : ℝ) - 2| = 1 := by norm_num
  rw [h0, Real.rpow_zero, mul_one] at h
  exact h

/-- **Theorem 4, Corollary (2) — Superlinear Frequency Moments (`F_p`, `p > 1`)**:
taking `b = 1` and `m = K₀ = ⌊ln 2 / (2ε)⌋₊` gives
`Δ > ((2^p - 2) / 32) * K₀^p * √(d / 2)` (`Ω_p(√d / ε^p)`). -/
theorem theorem4_cor_Fp_superlinear {d T : ℕ} {S : Type*}
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {ε δ β Δ p : ℝ}
    (hd : 8 ≤ d) (hε0 : 0 < ε) (hε1 : ε ≤ Real.log 2 / 2)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ ε / 20)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1 / 1000) (hΔ0 : 0 ≤ Δ) (hp : 1 < p)
    (hT : d * ⌊Real.log 2 / (2 * ε)⌋₊ ≤ T)
    (A : OnePassStreamingAlg (Fin d) S ℝ)
    (hPan : PanPrivate A EventSubstAdj T ε δ)
    (hUtil : ∀ σ : EventStream (Fin d), σ.length ≤ T →
      ((A.eval σ).toMeasure {y : ℝ | Δ < |y - freqMoment p σ|}).toReal ≤ β) :
    (((2 : ℝ) ^ p - 2) / 32) * (⌊Real.log 2 / (2 * ε)⌋₊ : ℝ) ^ p * Real.sqrt ((d / 2 : ℕ) : ℝ) < Δ := by
  set K₀ := ⌊Real.log 2 / (2 * ε)⌋₊
  have hK₀_ge1 : 1 ≤ K₀ := Nat.le_floor (by
    have : (1 : ℝ) ≤ Real.log 2 / (2 * ε) := (one_le_div (by positivity)).mpr (by linarith)
    simpa using this)
  have hT_le : 2 * 1 * K₀ * (d / (2 * 1)) ≤ T := by
    have h1 : 2 * (d / 2) ≤ d := Nat.mul_div_le d 2
    have h2 : 2 * 1 * K₀ * (d / (2 * 1)) = (2 * (d / 2)) * K₀ := by ring
    rw [h2]
    exact (Nat.mul_le_mul_right K₀ h1).trans hT
  have h := theorem4_master_pan_privacy_bound (p := p) (b := 1) (m := K₀)
    hd hε0 hε1 hδ0 hδ1 hβ0 hβ1 hΔ0 (by linarith) (ne_of_gt hp) le_rfl hK₀_ge1
    (by omega) (by simp [K₀]) hT_le A hPan (fun σ hlen _ => hUtil σ hlen)
  have h2p_gt : (2 : ℝ) < (2 : ℝ) ^ p := by
    calc
      (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ < (2 : ℝ) ^ p := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hp
  have habs : |(2 : ℝ) ^ p - 2| = (2 : ℝ) ^ p - 2 := abs_of_pos (by linarith)
  simpa [habs] using h

/-- Sensitivity-1 `ℓ_p` norm `‖f‖_p = (F_p(σ))^{1/p}`. -/
noncomputable def lpNorm {d : ℕ} (p : ℝ) (σ : EventStream (Fin d)) : ℝ :=
  (freqMoment p σ) ^ (1 / p)

/-- Mean Value Theorem Lipschitz bound for `t ↦ t^p` on `[0, M]` (`1 ≤ p`, `0 ≤ a, b ≤ M`):
`|a^p - b^p| ≤ p * M^{p - 1} * |a - b|`. -/
lemma abs_rpow_sub_le_mvt {p M a b : ℝ} (hp : 1 ≤ p) (_hM : 0 ≤ M)
    (ha0 : 0 ≤ a) (haM : a ≤ M) (hb0 : 0 ≤ b) (hbM : b ≤ M) :
    |a ^ p - b ^ p| ≤ p * M ^ (p - 1) * |a - b| := by
  have hstep : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ M →
      y ^ p - x ^ p ≤ p * M ^ (p - 1) * (y - x) := by
    intro x y hx0 hxy hyM
    by_cases hEq : x = y
    · subst hEq; simp
    · have hlt : x < y := lt_of_le_of_ne hxy hEq
      have hcont : ContinuousOn (fun t : ℝ => t ^ p) (Set.Icc x y) :=
        (Real.continuous_rpow_const (by linarith)).continuousOn
      have hderiv : ∀ t ∈ Set.Ioo x y, HasDerivAt (fun t : ℝ => t ^ p) (p * t ^ (p - 1)) t := by
        intro t ht
        have ht0 : t ≠ 0 := (lt_of_le_of_lt hx0 ht.1).ne'
        exact Real.hasDerivAt_rpow_const (Or.inl ht0)
      obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ p)
        (fun t => p * t ^ (p - 1)) hlt hcont hderiv
      have hc0 : 0 ≤ c := hx0.trans hc.1.le
      have hcM : c ≤ M := hc.2.le.trans hyM
      have hmono : c ^ (p - 1) ≤ M ^ (p - 1) :=
        Real.rpow_le_rpow hc0 hcM (by linarith)
      have hslope : y ^ p - x ^ p = p * c ^ (p - 1) * (y - x) := by
        have hne : y - x ≠ 0 := (sub_pos.mpr hlt).ne'
        field_simp [hne] at hc_eq
        linarith
      rw [hslope]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmono (by linarith)) (by linarith)
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.rpow_le_rpow ha0 hab (by linarith))), neg_sub,
        abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
    exact hstep a b ha0 hab hbM
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hb0 hba (by linarith))),
        abs_of_nonneg (sub_nonneg.mpr hba)]
    exact hstep b a hb0 hba haM

/-- **Theorem 4, Corollary (3) — Sensitivity-1 `ℓ_p` Norms (`‖f‖_p`, `1 < p < 2`)**:
clamping to `[0, M_p]` (`M_p = 2 K₀ d^{1/p}`) and applying the Mean Value Theorem to `t ↦ t^p`
yields a polynomial pan-privacy separation:
`Δ_{ℓ_p} > ((2^p - 2) / (32 * p)) * K₀^p * √(d / 2) / ((2 * K₀)^{p - 1} * d^{1 - 1/p})`
`= Ω(((2^p - 2) / p) * d^{1/p - 1/2} / ε)`! -/
theorem theorem4_cor_lp_norm {d T : ℕ} {S : Type*}
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {ε δ β Δ p : ℝ}
    (hd : 8 ≤ d) (hε0 : 0 < ε) (hε1 : ε ≤ Real.log 2 / 2)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ ε / 20)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1 / 1000) (hΔ0 : 0 ≤ Δ)
    (hp1 : 1 < p) (_hp2 : p < 2)
    (hT : d * ⌊Real.log 2 / (2 * ε)⌋₊ ≤ T)
    (A : OnePassStreamingAlg (Fin d) S ℝ)
    (hPan : PanPrivate A EventSubstAdj T ε δ)
    (hUtil : ∀ σ : EventStream (Fin d), σ.length ≤ T →
      ((A.eval σ).toMeasure {y : ℝ | Δ < |y - lpNorm p σ|}).toReal ≤ β) :
    let K₀ : ℕ := ⌊Real.log 2 / (2 * ε)⌋₊
    let Mp : ℝ := 2 * (K₀ : ℝ) * (d : ℝ) ^ (1 / p)
    (((2 : ℝ) ^ p - 2) / 32) * (K₀ : ℝ) ^ p * Real.sqrt ((d / 2 : ℕ) : ℝ) <
      p * Mp ^ (p - 1) * Δ := by
  set K₀ : ℕ := ⌊Real.log 2 / (2 * ε)⌋₊
  set Mp : ℝ := 2 * (K₀ : ℝ) * (d : ℝ) ^ (1 / p)
  have hK₀_ge1 : 1 ≤ K₀ := Nat.le_floor (by
    have : (1 : ℝ) ≤ Real.log 2 / (2 * ε) := (one_le_div (by positivity)).mpr (by linarith)
    simpa using this)
  have hMp_nn : 0 ≤ Mp := by positivity
  -- Post-process `A.out` by clamping to `[0, Mp]` and raising to the `p`-th power!
  let clampPow : ℝ → ℝ := fun y => (max 0 (min Mp y)) ^ p
  let A' : OnePassStreamingAlg (Fin d) S ℝ :=
    { init := A.init, step := A.step, out := fun s => (A.out s).map clampPow }
  -- `A'` is STILL `1`-intrusion `(ε, δ)`-pan-private by deterministic post-processing of `(M_t, Y)`!
  have hPan' : PanPrivate A' EventSubstAdj T ε δ := by
    intro t ht
    have hbase := hPan t ht
    refine ⟨fun _ => inferInstance, hbase.2.1, hbase.2.2.1, ?_⟩
    have hmeas_cp : Measurable clampPow :=
      (measurable_const.max (measurable_const.min measurable_id)).pow_const p
    let F : S × ℝ → S × ℝ := fun q => (q.1, clampPow q.2)
    have hF : Measurable F := measurable_fst.prodMk (hmeas_cp.comp measurable_snd)
    have hpost := hbase.2.2.2.postprocess_map hF
    have hEq : ∀ σ : {σ : EventStream (Fin d) // t ≤ σ.length ∧ σ.length ≤ T},
        (A'.intrusionJoint σ.1 t).toMeasure =
          (A.intrusionJoint σ.1 t).toMeasure.map F := by
      intro σ
      rw [← pmf_map_toMeasure_general _ hF]
      congr 1
      unfold OnePassStreamingAlg.intrusionJoint OnePassStreamingAlg.stateAfter
        OnePassStreamingAlg.suffixOut
      have hrun : ∀ (s : S) (l : EventStream (Fin d)), A'.runFrom s l = A.runFrom s l := by
        intro s l
        induction l generalizing s with
        | nil => rfl
        | cons x rest ih =>
          simp only [OnePassStreamingAlg.runFrom, A']
          congr 1; funext s'; exact ih s'
      simp_rw [hrun]
      rw [PMF.map_bind]
      congr 1; funext s
      dsimp only [A', F]
      rw [PMF.map_comp, PMF.map_bind, PMF.map_bind]
      congr 1; funext a
      rw [PMF.map_comp]
      rfl
    simpa only [hEq] using hpost
  -- On any stream with `∀ u, σ.count u ≤ 2 * K₀`, `freqMoment p σ ≤ Mp^p` and `lpNorm p σ ∈ [0, Mp]`.
  have hUtil' : ∀ σ : EventStream (Fin d), σ.length ≤ T → (∀ u : Fin d, σ.count u ≤ 2 * K₀) →
      ((A'.eval σ).toMeasure {y : ℝ | p * Mp ^ (p - 1) * Δ < |y - freqMoment p σ|}).toReal ≤ β := by
    intro σ hlen hfreq
    have hF_nn : 0 ≤ freqMoment p σ := by
      unfold freqMoment
      refine Finset.sum_nonneg fun u _ => ?_
      split_ifs
      · exact le_rfl
      · exact Real.rpow_nonneg (Nat.cast_nonneg _) p
    have hF_le : freqMoment p σ ≤ Mp ^ p := by
      have hMp_pow : Mp ^ p = (d : ℝ) * (2 * (K₀ : ℝ)) ^ p := by
        dsimp only [Mp]
        rw [Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_mul (Nat.cast_nonneg d), one_div_mul_cancel (by linarith : p ≠ 0),
            Real.rpow_one, mul_comm]
      rw [hMp_pow]
      unfold freqMoment
      calc
        ∑ u : Fin d, (if σ.count u = 0 then (0 : ℝ) else ((σ.count u : ℝ) ^ p))
          ≤ ∑ _u : Fin d, ((2 * (K₀ : ℝ)) ^ p) := by
            refine Finset.sum_le_sum fun u _ => ?_
            split_ifs
            · exact Real.rpow_nonneg (by positivity) p
            · refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ (by linarith)
              exact_mod_cast hfreq u
        _ = (d : ℝ) * (2 * (K₀ : ℝ)) ^ p := by
            simp [Finset.sum_const, Fintype.card_fin]
    have hN_nn : 0 ≤ lpNorm p σ := Real.rpow_nonneg hF_nn _
    have hN_le : lpNorm p σ ≤ Mp := by
      unfold lpNorm
      calc
        (freqMoment p σ) ^ (1 / p) ≤ (Mp ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow hF_nn hF_le (by positivity)
        _ = Mp := by
          rw [← Real.rpow_mul hMp_nn, mul_one_div_cancel (by linarith : p ≠ 0), Real.rpow_one]
    have hN_pow : (lpNorm p σ) ^ p = freqMoment p σ := by
      unfold lpNorm
      rw [← Real.rpow_mul hF_nn, one_div_mul_cancel (by linarith : p ≠ 0), Real.rpow_one]
    -- Clamping to `[0, Mp]` is 1-Lipschitz around `lpNorm p σ ∈ [0, Mp]`, and MVT scales by `p * Mp^{p-1}`!
    have hsub :
        clampPow ⁻¹' {y : ℝ | p * Mp ^ (p - 1) * Δ < |y - freqMoment p σ|} ⊆
          {y : ℝ | Δ < |y - lpNorm p σ|} := by
      intro y hy
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, clampPow] at hy ⊢
      set yTilde := max 0 (min Mp y)
      have hyT_0 : 0 ≤ yTilde := le_max_left 0 _
      have hyT_M : yTilde ≤ Mp := max_le hMp_nn (min_le_left Mp y)
      have hclamp_le : |yTilde - lpNorm p σ| ≤ |y - lpNorm p σ| := by
        rw [abs_le]
        have h1 := le_abs_self (y - lpNorm p σ)
        have h2 := neg_le_abs (y - lpNorm p σ)
        constructor
        · -- `-(|y - N|) ≤ max 0 (min Mp y) - N`
          rcases le_total y Mp with hle | hge
          · have : min Mp y = y := min_eq_right hle
            have : y ≤ yTilde := by rw [← this]; exact le_max_right 0 _
            linarith
          · have : min Mp y = Mp := min_eq_left hge
            have : Mp ≤ yTilde := by rw [← this]; exact le_max_right 0 _
            linarith [abs_nonneg (y - lpNorm p σ)]
        · -- `max 0 (min Mp y) - N ≤ |y - N|`
          refine sub_le_iff_le_add.mpr (max_le (by linarith [abs_nonneg (y - lpNorm p σ)]) ?_)
          exact (min_le_right Mp y).trans (by linarith)
      have hmvt := abs_rpow_sub_le_mvt hp1.le hMp_nn hyT_0 hyT_M hN_nn hN_le
      rw [hN_pow] at hmvt
      have hle_tot : |yTilde ^ p - freqMoment p σ| ≤ p * Mp ^ (p - 1) * |y - lpNorm p σ| :=
        hmvt.trans (mul_le_mul_of_nonneg_left hclamp_le (by positivity))
      by_contra hnot
      push Not at hnot
      have h1 : p * Mp ^ (p - 1) * |y - lpNorm p σ| ≤ p * Mp ^ (p - 1) * Δ :=
        mul_le_mul_of_nonneg_left hnot (by positivity)
      linarith
    have hEval_eq : A'.eval σ = (A.eval σ).map clampPow := by
      unfold OnePassStreamingAlg.eval OnePassStreamingAlg.stateAfter
      have hrun : ∀ (s : S) (l : EventStream (Fin d)), A'.runFrom s l = A.runFrom s l := by
        intro s l
        induction l generalizing s with
        | nil => rfl
        | cons x rest ih =>
          simp only [OnePassStreamingAlg.runFrom, A']
          congr 1; funext s'; exact ih s'
      simp_rw [hrun]
      dsimp only [A']
      rw [PMF.map_bind]
    have hmeas_cp : Measurable clampPow :=
      (measurable_const.max (measurable_const.min measurable_id)).pow_const p
    have hmeas_ev : MeasurableSet ({y : ℝ | p * Mp ^ (p - 1) * Δ < |y - freqMoment p σ|} : Set ℝ) :=
      measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_id.sub measurable_const))
    rw [hEval_eq, pmf_map_toMeasure_general _ hmeas_cp, Measure.map_apply hmeas_cp hmeas_ev]
    exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans (hUtil σ hlen)
  have hT_le : 2 * 1 * K₀ * (d / (2 * 1)) ≤ T := by
    have h1 : 2 * (d / 2) ≤ d := Nat.mul_div_le d 2
    have h2 : 2 * 1 * K₀ * (d / (2 * 1)) = (2 * (d / 2)) * K₀ := by ring
    rw [h2]
    exact (Nat.mul_le_mul_right K₀ h1).trans hT
  have hres := theorem4_master_pan_privacy_bound (p := p) (b := 1) (m := K₀)
    hd hε0 hε1 hδ0 hδ1 hβ0 hβ1 (by positivity : 0 ≤ p * Mp ^ (p - 1) * Δ)
    (by linarith) (ne_of_gt hp1) le_rfl hK₀_ge1 (by omega) (by simp [K₀]) hT_le A' hPan' hUtil'
  have h2p_gt : (2 : ℝ) < (2 : ℝ) ^ p := by
    calc
      (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ < (2 : ℝ) ^ p := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hp1
  have habs : |(2 : ℝ) ^ p - 2| = (2 : ℝ) ^ p - 2 := abs_of_pos (by linarith)
  simpa [habs, K₀, Mp] using hres

end Theorem4TwinBlockPanPrivacy

/-! ### Section 6: Verified Two-Phase Pan-Private `0.8`-Majority with `min(δ, β)` Hash-Collision Accounting
(Appendix D.3, Theorem `thm:app-2phase`) -/

section TwoPhasePanPrivateMajority

/-! #### 6.1 Integer Clamping, Parameters, and Exact Parameter Inequalities -/

/-- Symmetric integer clamping `clip(z, [-K, K]) = max (-K) (min K z)`. -/
def clipInt (K : ℕ) (z : ℤ) : ℤ := max (-(K : ℤ)) (min (K : ℤ) z)

lemma clipInt_eq_of_abs_le {K : ℕ} {z : ℤ} (h : |z| ≤ (K : ℤ)) : clipInt K z = z := by
  have h1 : -(K : ℤ) ≤ z := (abs_le.mp h).1
  have h2 : z ≤ (K : ℤ) := (abs_le.mp h).2
  unfold clipInt
  rw [min_eq_right h2, max_eq_right h1]

lemma clipInt_abs_le (K : ℕ) (z : ℤ) : |clipInt K z| ≤ |z| := by
  unfold clipInt
  have hK : (0 : ℤ) ≤ (K : ℤ) := Int.natCast_nonneg K
  rcases le_total z (K : ℤ) with h1 | h1
  · rw [min_eq_right h1]
    rcases le_total (-(K : ℤ)) z with h2 | h2
    · rw [max_eq_right h2]
    · rw [max_eq_left h2, abs_neg, abs_of_nonneg hK, abs_of_nonpos (by omega)]
      omega
  · rw [min_eq_left h1, max_eq_right (by omega), abs_of_nonneg hK, abs_of_nonneg (by omega)]
    exact h1

lemma clipInt_mem (K : ℕ) (z : ℤ) : -(K : ℤ) ≤ clipInt K z ∧ clipInt K z ≤ (K : ℤ) := by
  unfold clipInt
  exact ⟨le_max_left _ _, max_le (by omega) (min_le_left _ _)⟩

/-- Base failure unit `δ₀ = δ / 10`. -/
noncomputable def twoPhase_δ0 (δ : ℝ) : ℝ := δ / 10

/-- Phase-1 length `n₁ = ⌊n / 2⌋`. -/
def twoPhase_n1 (n : ℕ) : ℕ := n / 2

/-- Phase-2 length `n₂ = n - n₁`. -/
def twoPhase_n2 (n : ℕ) : ℕ := n - n / 2

/-- Hash signature bit-length `ℓ = ⌈log₂(10 (n + 1)² / min(δ, β))⌉` (using `min(δ, β)`!). -/
noncomputable def twoPhase_ell (n : ℕ) (δ β : ℝ) : ℕ :=
  Nat.clog 2 ⌈10 * ((n + 1 : ℝ) ^ 2) / min δ β⌉₊

/-- Phase-2 threshold `τ = ⌈ln(2 / δ₀) / ε⌉`. -/
noncomputable def twoPhase_tau (ε δ : ℝ) : ℕ :=
  ⌈Real.log (2 / twoPhase_δ0 δ) / ε⌉₊

/-- Phase-1 clamping radius `K₁ = ⌈(ℓ / ε) ln(8 ℓ / δ₀)⌉`. -/
noncomputable def twoPhase_K1 (n : ℕ) (ε δ β : ℝ) : ℕ :=
  ⌈((twoPhase_ell n δ β : ℝ) / ε) * Real.log (8 * (twoPhase_ell n δ β : ℝ) / twoPhase_δ0 δ)⌉₊

/-- Phase-2 clamping radius `K₂ = ⌈(1 / ε) ln(8 / δ₀)⌉`. -/
noncomputable def twoPhase_K2 (ε δ : ℝ) : ℕ :=
  ⌈(1 / ε) * Real.log (8 / twoPhase_δ0 δ)⌉₊

/-- Exact hash-length bounds from the `min(δ, β)` formula:
`1 ≤ ℓ` and `2^{-ℓ} ≤ min(δ, β) / (10 (n + 1)²)`. -/
lemma twoPhase_ell_bounds {n : ℕ} {δ β : ℝ} (hn : 20 ≤ n)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hβ0 : 0 < β) (_hβ1 : β < 1 / 2) :
    1 ≤ twoPhase_ell n δ β ∧
      ((2 : ℝ) ^ (twoPhase_ell n δ β))⁻¹ ≤ min δ β / (10 * ((n + 1 : ℝ) ^ 2)) := by
  have hmin_pos : 0 < min δ β := lt_min hδ0 hβ0
  have hmin_lt : min δ β < 1 / 2 := (min_le_left δ β).trans_lt hδ1
  set M : ℕ := ⌈10 * ((n + 1 : ℝ) ^ 2) / min δ β⌉₊
  have hM_ge2 : 2 ≤ M := by
    have hgt : (2 : ℝ) ≤ 10 * ((n + 1 : ℝ) ^ 2) / min δ β := by
      rw [le_div_iff₀ hmin_pos]
      have hnR : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    have hceil : (2 : ℝ) ≤ (M : ℝ) := hgt.trans (Nat.le_ceil _)
    exact_mod_cast hceil
  have hell_ge1 : 1 ≤ twoPhase_ell n δ β := by
    unfold twoPhase_ell
    change 1 ≤ Nat.clog 2 M
    by_contra h0
    have hEq0 : Nat.clog 2 M = 0 := by omega
    have hle := Nat.le_pow_clog (by norm_num : 1 < 2) M
    rw [hEq0, pow_zero] at hle
    omega
  have hpow_ge : (10 * ((n + 1 : ℝ) ^ 2) / min δ β) ≤ (2 : ℝ) ^ (twoPhase_ell n δ β) := by
    have h1 : (M : ℝ) ≤ (2 : ℝ) ^ (twoPhase_ell n δ β) := by
      exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) M
    exact (Nat.le_ceil _).trans h1
  have hinv : ((2 : ℝ) ^ (twoPhase_ell n δ β))⁻¹ ≤ min δ β / (10 * ((n + 1 : ℝ) ^ 2)) := by
    have hnum_pos : (0 : ℝ) < 10 * ((n + 1 : ℝ) ^ 2) := by positivity
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hnum_pos, one_mul]
    have := mul_le_mul_of_nonneg_right hpow_ge hmin_pos.le
    rw [div_mul_cancel₀ _ hmin_pos.ne'] at this
    linarith
  exact ⟨hell_ge1, hinv⟩

/-- Exact bounds on `τ`, `K₁`, `K₂` used in the privacy and utility tail inequalities. -/
lemma twoPhase_tau_bounds {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    1 ≤ twoPhase_tau ε δ ∧ Real.exp (-(ε * (twoPhase_tau ε δ : ℝ))) ≤ twoPhase_δ0 δ / 2 := by
  have hδ0_pos : 0 < twoPhase_δ0 δ := by unfold twoPhase_δ0; linarith
  have hratio : Real.exp 1 < 2 / twoPhase_δ0 δ := by
    have he := Real.exp_one_lt_d9
    have h2 : (40 : ℝ) < 2 / twoPhase_δ0 δ := by
      unfold twoPhase_δ0
      rw [lt_div_iff₀ (by linarith)]
      linarith
    linarith
  have hlog_gt1 : 1 < Real.log (2 / twoPhase_δ0 δ) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hratio
  have htau_ge1 : 1 ≤ twoPhase_tau ε δ := by
    unfold twoPhase_tau
    have h1 : (1 : ℝ) ≤ Real.log (2 / twoPhase_δ0 δ) / ε := by
      rw [le_div_iff₀ hε0]; linarith
    exact le_trans (by norm_num : (1 : ℕ) ≤ ⌈(1 : ℝ)⌉₊) (Nat.ceil_mono h1)
  have hexp_le : Real.exp (-(ε * (twoPhase_tau ε δ : ℝ))) ≤ twoPhase_δ0 δ / 2 := by
    have hceil : Real.log (2 / twoPhase_δ0 δ) / ε ≤ (twoPhase_tau ε δ : ℝ) := Nat.le_ceil _
    have hmul : Real.log (2 / twoPhase_δ0 δ) ≤ ε * (twoPhase_tau ε δ : ℝ) := by
      have := mul_le_mul_of_nonneg_left hceil hε0.le
      rwa [mul_div_cancel₀ _ hε0.ne'] at this
    calc
      Real.exp (-(ε * (twoPhase_tau ε δ : ℝ)))
        ≤ Real.exp (-(Real.log (2 / twoPhase_δ0 δ))) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (Real.log (2 / twoPhase_δ0 δ)))⁻¹ := Real.exp_neg _
      _ = (2 / twoPhase_δ0 δ)⁻¹ := by rw [Real.exp_log (by positivity)]
      _ = twoPhase_δ0 δ / 2 := inv_div _ _
  exact ⟨htau_ge1, hexp_le⟩

lemma twoPhase_K1_bounds {n : ℕ} {ε δ β : ℝ} (hn : 20 ≤ n)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hβ0 : 0 < β) (hβ1 : β < 1 / 2) :
    1 ≤ twoPhase_K1 n ε δ β ∧
      2 * Real.exp (-((ε / (twoPhase_ell n δ β : ℝ)) * (twoPhase_K1 n ε δ β : ℝ))) ≤
        twoPhase_δ0 δ / (4 * (twoPhase_ell n δ β : ℝ)) := by
  have hell := (twoPhase_ell_bounds hn hδ0 hδ1 hβ0 hβ1).1
  have hell_pos : (0 : ℝ) < (twoPhase_ell n δ β : ℝ) := by exact_mod_cast hell
  have hδ0_pos : 0 < twoPhase_δ0 δ := by unfold twoPhase_δ0; linarith
  have hratio : Real.exp 1 < 8 * (twoPhase_ell n δ β : ℝ) / twoPhase_δ0 δ := by
    have he := Real.exp_one_lt_d9
    have hell1 : (1 : ℝ) ≤ (twoPhase_ell n δ β : ℝ) := by exact_mod_cast hell
    have h2 : (160 : ℝ) < 8 * (twoPhase_ell n δ β : ℝ) / twoPhase_δ0 δ := by
      unfold twoPhase_δ0
      rw [lt_div_iff₀ (by linarith)]
      nlinarith
    linarith
  have hlog_gt1 : 1 < Real.log (8 * (twoPhase_ell n δ β : ℝ) / twoPhase_δ0 δ) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hratio
  have hK1_ge1 : 1 ≤ twoPhase_K1 n ε δ β := by
    unfold twoPhase_K1
    have hell1 : (1 : ℝ) ≤ (twoPhase_ell n δ β : ℝ) := by exact_mod_cast hell
    have h1 : (1 : ℝ) ≤ ((twoPhase_ell n δ β : ℝ) / ε) *
        Real.log (8 * (twoPhase_ell n δ β : ℝ) / twoPhase_δ0 δ) := by
      have hdiv : 1 ≤ (twoPhase_ell n δ β : ℝ) / ε := by rw [le_div_iff₀ hε0]; linarith
      nlinarith
    exact le_trans (by norm_num : (1 : ℕ) ≤ ⌈(1 : ℝ)⌉₊) (Nat.ceil_mono h1)
  have hexp_le :
      2 * Real.exp (-((ε / (twoPhase_ell n δ β : ℝ)) * (twoPhase_K1 n ε δ β : ℝ))) ≤
        twoPhase_δ0 δ / (4 * (twoPhase_ell n δ β : ℝ)) := by
    have hceil : ((twoPhase_ell n δ β : ℝ) / ε) *
        Real.log (8 * (twoPhase_ell n δ β : ℝ) / twoPhase_δ0 δ) ≤ (twoPhase_K1 n ε δ β : ℝ) :=
      Nat.le_ceil _
    have hmul : Real.log (8 * (twoPhase_ell n δ β : ℝ) / twoPhase_δ0 δ) ≤
        (ε / (twoPhase_ell n δ β : ℝ)) * (twoPhase_K1 n ε δ β : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hceil (show 0 ≤ ε / (twoPhase_ell n δ β : ℝ) by positivity)
      have hcancel : (ε / (twoPhase_ell n δ β : ℝ)) * (((twoPhase_ell n δ β : ℝ) / ε) *
          Real.log (8 * (twoPhase_ell n δ β : ℝ) / twoPhase_δ0 δ)) =
          Real.log (8 * (twoPhase_ell n δ β : ℝ) / twoPhase_δ0 δ) := by
        field_simp [hε0.ne', hell_pos.ne']
      linarith
    have h1 : Real.exp (-((ε / (twoPhase_ell n δ β : ℝ)) * (twoPhase_K1 n ε δ β : ℝ))) ≤
        twoPhase_δ0 δ / (8 * (twoPhase_ell n δ β : ℝ)) := by
      calc
        Real.exp (-((ε / (twoPhase_ell n δ β : ℝ)) * (twoPhase_K1 n ε δ β : ℝ)))
          ≤ Real.exp (-(Real.log (8 * (twoPhase_ell n δ β : ℝ) / twoPhase_δ0 δ))) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp (Real.log (8 * (twoPhase_ell n δ β : ℝ) / twoPhase_δ0 δ)))⁻¹ := Real.exp_neg _
        _ = (8 * (twoPhase_ell n δ β : ℝ) / twoPhase_δ0 δ)⁻¹ := by rw [Real.exp_log (by positivity)]
        _ = twoPhase_δ0 δ / (8 * (twoPhase_ell n δ β : ℝ)) := inv_div _ _
    have h2 : 2 * (twoPhase_δ0 δ / (8 * (twoPhase_ell n δ β : ℝ))) =
        twoPhase_δ0 δ / (4 * (twoPhase_ell n δ β : ℝ)) := by ring
    linarith
  exact ⟨hK1_ge1, hexp_le⟩

lemma twoPhase_K2_bounds {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    1 ≤ twoPhase_K2 ε δ ∧ 2 * Real.exp (-(ε * (twoPhase_K2 ε δ : ℝ))) ≤ twoPhase_δ0 δ / 4 := by
  have hδ0_pos : 0 < twoPhase_δ0 δ := by unfold twoPhase_δ0; linarith
  have hratio : Real.exp 1 < 8 / twoPhase_δ0 δ := by
    have he := Real.exp_one_lt_d9
    have h2 : (160 : ℝ) < 8 / twoPhase_δ0 δ := by
      unfold twoPhase_δ0; rw [lt_div_iff₀ (by linarith)]; linarith
    linarith
  have hlog_gt1 : 1 < Real.log (8 / twoPhase_δ0 δ) := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hratio
  have hK2_ge1 : 1 ≤ twoPhase_K2 ε δ := by
    unfold twoPhase_K2
    have h1 : (1 : ℝ) ≤ (1 / ε) * Real.log (8 / twoPhase_δ0 δ) := by
      rw [one_div_mul_eq_div, le_div_iff₀ hε0]; linarith
    exact le_trans (by norm_num : (1 : ℕ) ≤ ⌈(1 : ℝ)⌉₊) (Nat.ceil_mono h1)
  have hexp_le : 2 * Real.exp (-(ε * (twoPhase_K2 ε δ : ℝ))) ≤ twoPhase_δ0 δ / 4 := by
    have hceil : (1 / ε) * Real.log (8 / twoPhase_δ0 δ) ≤ (twoPhase_K2 ε δ : ℝ) := Nat.le_ceil _
    have hmul : Real.log (8 / twoPhase_δ0 δ) ≤ ε * (twoPhase_K2 ε δ : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hceil hε0.le
      have hc : ε * ((1 / ε) * Real.log (8 / twoPhase_δ0 δ)) = Real.log (8 / twoPhase_δ0 δ) := by
        field_simp [hε0.ne']
      linarith
    have h1 : Real.exp (-(ε * (twoPhase_K2 ε δ : ℝ))) ≤ twoPhase_δ0 δ / 8 := by
      calc
        Real.exp (-(ε * (twoPhase_K2 ε δ : ℝ)))
          ≤ Real.exp (-(Real.log (8 / twoPhase_δ0 δ))) := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp (Real.log (8 / twoPhase_δ0 δ)))⁻¹ := Real.exp_neg _
        _ = (8 / twoPhase_δ0 δ)⁻¹ := by rw [Real.exp_log (by positivity)]
        _ = twoPhase_δ0 δ / 8 := inv_div _ _
    linarith
  exact ⟨hK2_ge1, hexp_le⟩

/-! #### 6.2 Pairwise-Collision Hash Interface & `min(δ, β)` Collision Accounting -/

/-- A finite hash family `h : Fin d → (Fin ℓ → Bool)` satisfying ONLY the pairwise collision upper
bound `Pr[h u = h v] ≤ 2^{-ℓ}` for every `u ≠ v`.

**Interface note:** This structure captures only the collision consequence of pairwise independence
that is used in the privacy and utility proofs; it does NOT assert full pairwise uniformity or
uniformity of `seedPMF`, and does not itself bound `Fintype.card Seed`. For an explicit uniform
affine finite-field instantiation with exact seed size `2 * max ⌈log₂ d⌉ ℓ` bits, see
`affineGF2Hash` below. -/
structure PairwiseCollisionHash (d ℓ : ℕ) where
  Seed : Type
  [fintypeSeed : Fintype Seed]
  [decEqSeed : DecidableEq Seed]
  eval : Seed → Fin d → (Fin ℓ → Bool)
  seedPMF : PMF Seed
  collision_le : ∀ u v : Fin d, u ≠ v →
    (@PMF.toMeasure Seed ⊤ seedPMF {h | eval h u = eval h v}).toReal ≤ ((2 : ℝ) ^ ℓ)⁻¹

attribute [instance] PairwiseCollisionHash.fintypeSeed PairwiseCollisionHash.decEqSeed

/-- Adjacent length-`n` streams have union support of cardinality at most `n + 1`. -/
lemma union_toFinset_card_le_of_eventSubstAdj {d n : ℕ} {σ σ' : EventStream (Fin d)}
    (hadj : EventSubstAdj σ σ') (hlen : σ.length = n) :
    (σ.toFinset ∪ σ'.toFinset).card ≤ n + 1 := by
  classical
  have hlen' : σ'.length = n := hadj.1.symm.trans hlen
  rcases hadj.2 with ⟨i₀, hi₀⟩
  by_cases hi₀_lt : i₀ < n
  · let x₀ : Fin d := σ'[i₀]'(by omega)
    have hsub : σ.toFinset ∪ σ'.toFinset ⊆ insert x₀ σ.toFinset := by
      intro u hu
      rcases Finset.mem_union.mp hu with h1 | h2
      · exact Finset.mem_insert_of_mem h1
      · rw [List.mem_toFinset, List.mem_iff_getElem] at h2
        rcases h2 with ⟨k, hk, rfl⟩
        by_cases hk0 : k = i₀
        · subst hk0; exact Finset.mem_insert_self x₀ _
        · have hopt := hi₀ k hk0
          rw [List.getElem?_eq_getElem (by omega : k < σ.length),
              List.getElem?_eq_getElem hk] at hopt
          have hval : σ[k]'(by omega) = σ'[k]'hk := Option.some.inj hopt
          refine Finset.mem_insert_of_mem ?_
          rw [List.mem_toFinset, ← hval]
          exact List.getElem_mem (by omega)
    calc
      (σ.toFinset ∪ σ'.toFinset).card ≤ (insert x₀ σ.toFinset).card := Finset.card_le_card hsub
      _ ≤ σ.toFinset.card + 1 := Finset.card_insert_le x₀ σ.toFinset
      _ ≤ n + 1 := Nat.add_le_add_right ((List.toFinset_card_le σ).trans (by omega)) 1
  · have hEq : σ = σ' := by
      refine List.ext_getElem hadj.1 fun k hk1 hk2 => ?_
      have hopt := hi₀ k (by omega)
      rw [List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2] at hopt
      exact Option.some.inj hopt
    subst hEq
    rw [Finset.union_self]
    exact (List.toFinset_card_le σ).trans (by omega)

/-- **Appendix D.3 Privacy Hash-Collision Bound**:
with `ℓ = ⌈log₂(10 (n + 1)² / min(δ, β))⌉`, for ANY adjacent length-`n` streams `σ ~ σ'`,
the probability that `h` fails to be injective on `supp(σ ∪ σ')` is at most
`((n + 1)² / 2) * 2^{-ℓ} ≤ min(δ, β) / 20 ≤ δ₀ / 2`. -/
theorem twoPhase_privacy_collision_bound {d n : ℕ} {δ β : ℝ}
    (hn : 20 ≤ n) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (H : PairwiseCollisionHash d (twoPhase_ell n δ β))
    {σ σ' : EventStream (Fin d)} (hadj : EventSubstAdj σ σ') (hlen : σ.length = n) :
    let _ : MeasurableSpace H.Seed := ⊤
    ((H.seedPMF).toMeasure {h | ¬ Set.InjOn (H.eval h) (↑(σ.toFinset ∪ σ'.toFinset) : Set (Fin d))}).toReal ≤
      twoPhase_δ0 δ / 2 := by
  classical
  let _ : MeasurableSpace H.Seed := ⊤
  have _ : DiscreteMeasurableSpace H.Seed := ⟨fun _ => trivial⟩
  set U : Finset (Fin d) := σ.toFinset ∪ σ'.toFinset
  set Pairs : Finset (Fin d × Fin d) := (U ×ˢ U).filter fun p => p.1.1 < p.2.1
  have hsub :
      ({h : H.Seed | ¬ Set.InjOn (H.eval h) (↑U : Set (Fin d))}) ⊆
        ⋃ p ∈ Pairs, {h : H.Seed | H.eval h p.1 = H.eval h p.2} := by
    intro h hh
    simp only [Set.mem_ofPred_eq, Set.InjOn] at hh
    push Not at hh
    rcases hh with ⟨u, hu, v, hv, heq, hne⟩
    have hu' : u ∈ U := by simpa using hu
    have hv' : v ∈ U := by simpa using hv
    have hval_ne : u.1 ≠ v.1 := fun hval => hne (Fin.ext hval)
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · refine Set.mem_biUnion (show (u, v) ∈ Pairs by simp [Pairs, hu', hv']; exact hlt) heq
    · refine Set.mem_biUnion (show (v, u) ∈ Pairs by simp [Pairs, hu', hv']; exact hgt) heq.symm
  have hPairs_card : (Pairs.card : ℝ) ≤ ((n + 1 : ℝ) ^ 2) / 2 := by
    have hdisj : Disjoint Pairs ((U ×ˢ U).filter fun p => p.2.1 < p.1.1) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Pairs, Finset.mem_filter] at hp1 hp2
      omega
    have hsym : ((U ×ˢ U).filter fun p => p.2.1 < p.1.1).card = Pairs.card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp; simp only [Pairs, Finset.mem_filter, Finset.mem_product] at hp ⊢; tauto
      · intro p₁ _ p₂ _ h; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
      · intro p hp; refine ⟨(p.2, p.1), ?_, rfl⟩
        simp only [Pairs, Finset.mem_filter, Finset.mem_product] at hp ⊢; tauto
    have hunion_sub : Pairs ∪ ((U ×ˢ U).filter fun p => p.2.1 < p.1.1) ⊆ U ×ˢ U :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have h2card : 2 * Pairs.card ≤ U.card * U.card := by
      calc
        2 * Pairs.card = Pairs.card + ((U ×ˢ U).filter fun p => p.2.1 < p.1.1).card := by omega
        _ = (Pairs ∪ ((U ×ˢ U).filter fun p => p.2.1 < p.1.1)).card :=
            (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ (U ×ˢ U).card := Finset.card_le_card hunion_sub
        _ = U.card * U.card := Finset.card_product U U
    have hU_le : U.card ≤ n + 1 := union_toFinset_card_le_of_eventSubstAdj hadj hlen
    have h2le : 2 * Pairs.card ≤ (n + 1) * (n + 1) :=
      h2card.trans (Nat.mul_le_mul hU_le hU_le)
    have h2leR : (2 : ℝ) * (Pairs.card : ℝ) ≤ ((n + 1 : ℝ) ^ 2) := by
      have : ((2 * Pairs.card : ℕ) : ℝ) ≤ (((n + 1) * (n + 1) : ℕ) : ℝ) := by exact_mod_cast h2le
      push_cast at this
      linarith
    linarith
  have hmeas_union :
      (H.seedPMF).toMeasure {h | ¬ Set.InjOn (H.eval h) (↑U : Set (Fin d))} ≤
        ∑ p ∈ Pairs, (H.seedPMF).toMeasure {h | H.eval h p.1 = H.eval h p.2} :=
    (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
  have htr :
      ((H.seedPMF).toMeasure {h | ¬ Set.InjOn (H.eval h) (↑U : Set (Fin d))}).toReal ≤
        ∑ p ∈ Pairs, ((H.seedPMF).toMeasure {h | H.eval h p.1 = H.eval h p.2}).toReal := by
    have hne : (∑ p ∈ Pairs, (H.seedPMF).toMeasure {h | H.eval h p.1 = H.eval h p.2}) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _
    have h := ENNReal.toReal_mono hne hmeas_union
    rwa [ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)] at h
  have hsum_le :
      ∑ p ∈ Pairs, ((H.seedPMF).toMeasure {h | H.eval h p.1 = H.eval h p.2}).toReal ≤
        (Pairs.card : ℝ) * ((2 : ℝ) ^ (twoPhase_ell n δ β))⁻¹ := by
    calc
      ∑ p ∈ Pairs, ((H.seedPMF).toMeasure {h | H.eval h p.1 = H.eval h p.2}).toReal
        ≤ ∑ _p ∈ Pairs, ((2 : ℝ) ^ (twoPhase_ell n δ β))⁻¹ := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hlt : p.1.1 < p.2.1 := (Finset.mem_filter.mp hp).2
          exact H.collision_le p.1 p.2 (fun h => by omega)
      _ = (Pairs.card : ℝ) * ((2 : ℝ) ^ (twoPhase_ell n δ β))⁻¹ := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hell_inv := (twoPhase_ell_bounds hn hδ0 hδ1 hβ0 hβ1).2
  calc
    ((H.seedPMF).toMeasure {h | ¬ Set.InjOn (H.eval h) (↑U : Set (Fin d))}).toReal
      ≤ (Pairs.card : ℝ) * ((2 : ℝ) ^ (twoPhase_ell n δ β))⁻¹ := htr.trans hsum_le
    _ ≤ (((n + 1 : ℝ) ^ 2) / 2) * (min δ β / (10 * ((n + 1 : ℝ) ^ 2))) :=
        mul_le_mul hPairs_card hell_inv (by positivity) (by positivity)
    _ = min δ β / 20 := by
        have hpos : (n + 1 : ℝ) ^ 2 ≠ 0 := by positivity
        field_simp [hpos]; norm_num
    _ ≤ δ / 20 := div_le_div_of_nonneg_right (min_le_left δ β) (by norm_num)
    _ = twoPhase_δ0 δ / 2 := by unfold twoPhase_δ0; ring

/-- **Appendix D.3 Utility Hash-Collision Bound**:
with the SAME `ℓ = ⌈log₂(10 (n + 1)² / min(δ, β))⌉`, whenever `σ.count i* ≥ 0.8 n`,
at most `0.2 n` distinct items in `σ` differ from `i*`, so the probability that any non-majority
item collides with `i*` is strictly less than `β / 4`! -/
theorem twoPhase_utility_collision_bound {d n : ℕ} {δ β : ℝ}
    (hn : 20 ≤ n) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (H : PairwiseCollisionHash d (twoPhase_ell n δ β))
    {σ : EventStream (Fin d)} (hlen : σ.length = n)
    {iStar : Fin d} (hmaj : (4 / 5 : ℝ) * (n : ℝ) ≤ (σ.count iStar : ℝ)) :
    let _ : MeasurableSpace H.Seed := ⊤
    ((H.seedPMF).toMeasure {h | ∃ u ∈ σ.toFinset.erase iStar, H.eval h u = H.eval h iStar}).toReal <
      β / 4 := by
  classical
  let _ : MeasurableSpace H.Seed := ⊤
  have _ : DiscreteMeasurableSpace H.Seed := ⟨fun _ => trivial⟩
  set Others : Finset (Fin d) := σ.toFinset.erase iStar
  -- Bound `Others.card ≤ n - σ.count iStar ≤ 0.2 * n`!
  have hOthers_card : (Others.card : ℝ) ≤ (1 / 5 : ℝ) * (n : ℝ) := by
    have hsum_count : ∑ u : Fin d, σ.count u = σ.length := by
      have h1 : ∀ (l : List (Fin d)), ∑ u : Fin d, l.count u = l.length := by
        intro l
        induction l with
        | nil => simp
        | cons x rest ih =>
          simp only [List.count_cons, List.length_cons]
          rw [Finset.sum_add_distrib, ih]
          have hbeq : ∑ u : Fin d, (if x == u then 1 else 0) = 1 := by
            have : ∀ u : Fin d, (if x == u then 1 else 0) = if u = x then 1 else 0 := fun u => by
              by_cases h : u = x
              · subst h; simp
              · have hne : (x == u) = false := beq_false_of_ne (Ne.symm h)
                simp [h, hne]
            simp_rw [this, Finset.sum_ite_eq' Finset.univ x]
            simp
          rw [hbeq]
      exact h1 σ
    have hsub_sum : Others.card + σ.count iStar ≤ n := by
      have h1 : Others.card ≤ ∑ u ∈ Others, σ.count u := by
        calc
          Others.card = ∑ _u ∈ Others, 1 := by simp
          _ ≤ ∑ u ∈ Others, σ.count u := by
              refine Finset.sum_le_sum fun u hu => ?_
              have hmem : u ∈ σ := List.mem_toFinset.mp (Finset.mem_of_mem_erase hu)
              exact List.count_pos_iff.mpr hmem
      have hnot : iStar ∉ Others := Finset.notMem_erase iStar _
      have h2 : ∑ u ∈ insert iStar Others, σ.count u ≤ ∑ u : Fin d, σ.count u :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      rw [Finset.sum_insert hnot, hsum_count, hlen] at h2
      omega
    have hcast : (Others.card : ℝ) + (σ.count iStar : ℝ) ≤ (n : ℝ) := by exact_mod_cast hsub_sum
    linarith
  have hsub :
      ({h : H.Seed | ∃ u ∈ Others, H.eval h u = H.eval h iStar}) ⊆
        ⋃ u ∈ Others, {h : H.Seed | H.eval h u = H.eval h iStar} := by
    intro h ⟨u, hu, heq⟩; exact Set.mem_biUnion hu heq
  have hmeas_le := (measure_mono (μ := (H.seedPMF).toMeasure) hsub).trans (measure_biUnion_finset_le _ _)
  have hne : (∑ u ∈ Others, (H.seedPMF).toMeasure {h | H.eval h u = H.eval h iStar}) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _
  have htr :
      ((H.seedPMF).toMeasure {h | ∃ u ∈ Others, H.eval h u = H.eval h iStar}).toReal ≤
        ∑ u ∈ Others, ((H.seedPMF).toMeasure {h | H.eval h u = H.eval h iStar}).toReal := by
    have h := ENNReal.toReal_mono hne hmeas_le
    rwa [ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)] at h
  have hsum_le :
      ∑ u ∈ Others, ((H.seedPMF).toMeasure {h | H.eval h u = H.eval h iStar}).toReal ≤
        (Others.card : ℝ) * ((2 : ℝ) ^ (twoPhase_ell n δ β))⁻¹ := by
    calc
      ∑ u ∈ Others, ((H.seedPMF).toMeasure {h | H.eval h u = H.eval h iStar}).toReal
        ≤ ∑ _u ∈ Others, ((2 : ℝ) ^ (twoPhase_ell n δ β))⁻¹ := by
          refine Finset.sum_le_sum fun u hu => H.collision_le u iStar (Finset.ne_of_mem_erase hu)
      _ = (Others.card : ℝ) * ((2 : ℝ) ^ (twoPhase_ell n δ β))⁻¹ := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hell_inv := (twoPhase_ell_bounds hn hδ0 hδ1 hβ0 hβ1).2
  have hnR : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  calc
    ((H.seedPMF).toMeasure {h | ∃ u ∈ Others, H.eval h u = H.eval h iStar}).toReal
      ≤ (Others.card : ℝ) * ((2 : ℝ) ^ (twoPhase_ell n δ β))⁻¹ := htr.trans hsum_le
    _ ≤ ((1 / 5 : ℝ) * (n : ℝ)) * (min δ β / (10 * ((n + 1 : ℝ) ^ 2))) :=
        mul_le_mul hOthers_card hell_inv (by positivity) (by positivity)
    _ ≤ ((1 / 5 : ℝ) * (n : ℝ)) * (β / (10 * ((n + 1 : ℝ) ^ 2))) := by
        gcongr; exact min_le_right δ β
    _ < β / 4 := by
        have hden_pos : (0 : ℝ) < 50 * ((n + 1 : ℝ) ^ 2) := by positivity
        have hrew : ((1 / 5 : ℝ) * (n : ℝ)) * (β / (10 * ((n + 1 : ℝ) ^ 2))) =
            ((n : ℝ) * β) / (50 * ((n + 1 : ℝ) ^ 2)) := by field_simp; ring
        rw [hrew, div_lt_div_iff₀ hden_pos (by norm_num)]
        have h4 : 4 * (n : ℝ) < 50 * ((n + 1 : ℝ) ^ 2) := by nlinarith
        nlinarith

/-! #### 6.3 Exact Phase-2 Path-Independence, Real-to-Ideal Coupling, and Tail Bounds -/

/-- Single deterministic Phase-2 update step on `(C, R) : ℤ × Option (Fin d)`. -/
def twoPhase_step2 {d ℓ : ℕ} (evalH : Fin d → (Fin ℓ → Bool)) (b : Fin ℓ → Bool) (τ : ℕ)
    (st : ℤ × Option (Fin d)) (x : Fin d) : ℤ × Option (Fin d) :=
  if evalH x = b then
    let C' := st.1 + 1
    (C', if (τ : ℤ) ≤ C' ∧ st.2 = none then some x else st.2)
  else st

/-- Deterministic Phase-2 fold over a stream segment `l`. -/
def twoPhase_run2 {d ℓ : ℕ} (evalH : Fin d → (Fin ℓ → Bool)) (b : Fin ℓ → Bool) (τ : ℕ)
    (st : ℤ × Option (Fin d)) (l : EventStream (Fin d)) : ℤ × Option (Fin d) :=
  l.foldl (twoPhase_step2 evalH b τ) st

lemma twoPhase_run2_append {d ℓ : ℕ} (evalH : Fin d → (Fin ℓ → Bool)) (b : Fin ℓ → Bool) (τ : ℕ)
    (st : ℤ × Option (Fin d)) (l₁ l₂ : EventStream (Fin d)) :
    twoPhase_run2 evalH b τ st (l₁ ++ l₂) =
      twoPhase_run2 evalH b τ (twoPhase_run2 evalH b τ st l₁) l₂ := by
  simp [twoPhase_run2, List.foldl_append]

/-- If NO item in `l` matches signature `b`, Phase 2 leaves `(C, R)` completely unchanged. -/
lemma twoPhase_run2_no_match {d ℓ : ℕ} (evalH : Fin d → (Fin ℓ → Bool)) (b : Fin ℓ → Bool) (τ : ℕ)
    (st : ℤ × Option (Fin d)) (l : EventStream (Fin d))
    (hnone : ∀ x ∈ l, evalH x ≠ b) :
    twoPhase_run2 evalH b τ st l = st := by
  induction l generalizing st with
  | nil => rfl
  | cons x rest ih =>
    simp only [twoPhase_run2, List.foldl_cons, twoPhase_step2]
    have hx : evalH x ≠ b := hnone x (List.mem_cons_self ..)
    simp only [hx, ↓reduceIte]
    exact ih st fun y hy => hnone y (List.mem_cons_of_mem _ hy)

/-- **Exact Phase-2 Path-Independence Identity (Appendix D.3)**:
when at most one item `u*` in `l` matches signature `b` (i.e. `∀ x ∈ l, evalH x = b → x = u*` and
`evalH u* = b`), starting from `(C₀, none)`:
1. `C_final = C₀ + l.count u*`,
2. `R_final = some u* ↔ (1 ≤ l.count u* ∧ (τ : ℤ) ≤ C₀ + l.count u*)`,
3. `R_final = none ∨ R_final = some u*`! -/
theorem twoPhase_path_independence {d ℓ : ℕ} (evalH : Fin d → (Fin ℓ → Bool)) (b : Fin ℓ → Bool)
    (τ : ℕ) (C₀ : ℤ) (uStar : Fin d) (hu : evalH uStar = b)
    (l : EventStream (Fin d)) (huniq : ∀ x ∈ l, evalH x = b → x = uStar) :
    let res := twoPhase_run2 evalH b τ (C₀, none) l
    res.1 = C₀ + (l.count uStar : ℤ) ∧
    (res.2 = some uStar ↔ (1 ≤ l.count uStar ∧ (τ : ℤ) ≤ C₀ + (l.count uStar : ℤ))) ∧
    (res.2 = none ∨ res.2 = some uStar) := by
  induction l using List.reverseRecOn with
  | nil =>
    simp [twoPhase_run2]
  | append_singleton l x ih =>
    have huniq_l : ∀ y ∈ l, evalH y = b → y = uStar := fun y hy => huniq y (List.mem_append_left _ hy)
    have hih := ih huniq_l
    dsimp only at hih ⊢
    rw [twoPhase_run2_append]
    set st := twoPhase_run2 evalH b τ (C₀, none) l
    simp only [twoPhase_run2, List.foldl_cons, List.foldl_nil, twoPhase_step2]
    rcases hih with ⟨hC, hR_iff, hR_or⟩
    by_cases hxb : evalH x = b
    · have hxu : x = uStar := huniq x (List.mem_append_right _ (List.mem_singleton_self x)) hxb
      subst hxu
      have hcnt : (l ++ [x]).count x = l.count x + 1 := by simp
      simp only [hxb, ↓reduceIte, hcnt, Nat.cast_add, Nat.cast_one]
      refine ⟨by omega, ?_, ?_⟩
      · rcases hR_or with hnone | hsome
        · rw [hnone]
          by_cases hge : (τ : ℤ) ≤ st.1 + 1
          · simp only [hge, and_self, ↓reduceIte, true_iff]
            omega
          · simp only [hge, false_and, ↓reduceIte, reduceCtorEq, false_iff]
            omega
        · rw [hsome]
          have hprev := hR_iff.mp hsome
          simp only [reduceCtorEq, and_false, ↓reduceIte, true_iff]
          omega
      · rcases hR_or with hnone | hsome
        · rw [hnone]; split_ifs <;> simp
        · rw [hsome]; simp
    · have hne : x ≠ uStar := fun h => hxb (by rw [h]; exact hu)
      have hcnt : (l ++ [x]).count uStar = l.count uStar := by
        rw [List.count_append, List.count_singleton]
        have : (x == uStar) = false := beq_false_of_ne hne
        simp [this]
      simp only [hxb, ↓reduceIte, hcnt]
      exact ⟨hC, hR_iff, hR_or⟩

/-- **Exact Real-to-Ideal Coupling Identity on `E_good`**:
whenever `|Z₂| ≤ K₂`, `|Z_out| ≤ K₂`, `Z₂ < τ`, and `Z_out < τ`, and `u*` is the unique item
matching `b` on `l = l₁ ++ l₂`, the real Phase-2 state `(C^{(t)}, R^{(t)})` and real output `Y`
COINCIDE IDENTICALLY with the unclamped idealized functions of `(Z₂ + m_t, Z₂ + m_n + Z_out)`! -/
theorem twoPhase_ideal_coupling_eq {d ℓ : ℕ} (evalH : Fin d → (Fin ℓ → Bool)) (b : Fin ℓ → Bool)
    (τ K₂ : ℕ) (uStar : Fin d) (hu : evalH uStar = b)
    (l₁ l₂ : EventStream (Fin d))
    (huniq : ∀ x ∈ l₁ ++ l₂, evalH x = b → x = uStar)
    {Z₂ Zout : ℤ}
    (hZ2_K : |Z₂| ≤ (K₂ : ℤ)) (hZout_K : |Zout| ≤ (K₂ : ℤ))
    (hZ2_lt : Z₂ < (τ : ℤ)) (hZout_lt : Zout < (τ : ℤ)) :
    let st_t := twoPhase_run2 evalH b τ (clipInt K₂ Z₂, none) l₁
    let st_n := twoPhase_run2 evalH b τ (clipInt K₂ Z₂, none) (l₁ ++ l₂)
    let Y_real : Option (Fin d) :=
      if st_n.2 ≠ none ∧ (2 * τ : ℤ) ≤ st_n.1 + clipInt K₂ Zout then st_n.2 else none
    st_t.1 = Z₂ + (l₁.count uStar : ℤ) ∧
    st_t.2 = (if (τ : ℤ) ≤ Z₂ + (l₁.count uStar : ℤ) then some uStar else none) ∧
    Y_real = (if (2 * τ : ℤ) ≤ Z₂ + ((l₁ ++ l₂).count uStar : ℤ) + Zout then some uStar else none) := by
  dsimp only
  rw [clipInt_eq_of_abs_le hZ2_K, clipInt_eq_of_abs_le hZout_K]
  have h1 := twoPhase_path_independence evalH b τ Z₂ uStar hu l₁
    (fun x hx => huniq x (List.mem_append_left _ hx))
  have h2 := twoPhase_path_independence evalH b τ Z₂ uStar hu (l₁ ++ l₂) huniq
  dsimp only at h1 h2
  rcases h1 with ⟨hC1, hR1_iff, hR1_or⟩
  rcases h2 with ⟨hCn, hRn_iff, hRn_or⟩
  refine ⟨hC1, ?_, ?_⟩
  · -- Match for `R^{(t)}`:
    by_cases hm : 1 ≤ l₁.count uStar
    · by_cases hge : (τ : ℤ) ≤ Z₂ + (l₁.count uStar : ℤ)
      · simp only [hge, ↓reduceIte]
        exact hR1_iff.mpr ⟨hm, hge⟩
      · simp only [hge, ↓reduceIte]
        rcases hR1_or with hnone | hsome
        · exact hnone
        · exact absurd (hR1_iff.mp hsome).2 hge
    · have hm0 : l₁.count uStar = 0 := by omega
      have hlt : ¬ (τ : ℤ) ≤ Z₂ + (l₁.count uStar : ℤ) := by omega
      simp only [hlt, ↓reduceIte]
      rcases hR1_or with hnone | hsome
      · exact hnone
      · exact absurd (hR1_iff.mp hsome).1 hm
  · -- Match for `Y`:
    rw [hCn]
    by_cases h2τ : (2 * τ : ℤ) ≤ Z₂ + ((l₁ ++ l₂).count uStar : ℤ) + Zout
    · simp only [h2τ, ↓reduceIte]
      -- Since `Zout < τ`, we MUST have `Z₂ + m_n ≥ τ`, and since `Z₂ < τ`, we MUST have `m_n ≥ 1`!
      have hgeτ : (τ : ℤ) ≤ Z₂ + ((l₁ ++ l₂).count uStar : ℤ) := by omega
      have hm1 : 1 ≤ (l₁ ++ l₂).count uStar := by omega
      have hRn : (twoPhase_run2 evalH b τ (Z₂, none) (l₁ ++ l₂)).2 = some uStar :=
        hRn_iff.mpr ⟨hm1, hgeτ⟩
      rw [hRn]
      simp
    · simp only [h2τ, and_false, ↓reduceIte]

/-- Exact probability of `iidPMF K q` at any vector `v` equals `∏ j, q (v j)`. -/
lemma iidPMF_apply {α : Type*} (q : PMF α) :
    ∀ {K : ℕ} (v : Fin K → α), iidPMF K q v = ∏ j : Fin K, q (v j)
  | 0, v => by
    simp only [iidPMF, PMF.pure_apply, Finset.univ_eq_empty, Finset.prod_empty]
    have hv : v = Fin.elim0 := funext fun i => i.elim0
    simp [hv]
  | K + 1, v => by
    classical
    simp only [iidPMF, PMF.bind_apply, PMF.map_apply, Fin.prod_univ_succ]
    rw [tsum_eq_single (v 0)]
    · congr 1
      rw [tsum_eq_single (fun j : Fin K => v j.succ)]
      · have hcons : v = Fin.cons (v 0) (fun j : Fin K => v j.succ) := by
          funext i; refine Fin.cases ?_ ?_ i <;> simp
        simp only [← hcons, ↓reduceIte]
        exact iidPMF_apply q (fun j => v j.succ)
      · intro w hw
        have hne : v ≠ Fin.cons (v 0) w := by
          intro h; apply hw; funext j
          have := congrFun h j.succ; simpa using this.symm
        simp [hne]
    · intro x hx
      refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun w => ?_)
      have hne : v ≠ Fin.cons x w := by
        intro h; apply hx; have := congrFun h 0; simpa using this.symm
      simp [hne]

/-- Exact `(ε, 0)`-DP ratio for shifting an `ℓ`-dimensional i.i.d. `DLap(e^{-ε/ℓ})` vector by `a` vs `a'`
with `ℓ₁` distance `∑ j, |(a j - a' j)| ≤ ℓ`. -/
lemma discLap_vec_shift_ratio {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {ε : ℝ} (hε : 0 < ε)
    (a a' : Fin ℓ → ℤ) (hL1 : (∑ j : Fin ℓ, |a j - a' j|) ≤ (ℓ : ℤ))
    (y : Fin ℓ → ℤ) :
    have hεℓ : 0 < ε / (ℓ : ℝ) := div_pos hε (by exact_mod_cast hℓ)
    ((iidPMF ℓ (discLapPMF (ε / (ℓ : ℝ)) hεℓ)).map (fun z j => a j + z j)) y ≤
      ENNReal.ofReal (Real.exp ε) *
        ((iidPMF ℓ (discLapPMF (ε / (ℓ : ℝ)) hεℓ)).map (fun z j => a' j + z j)) y := by
  intro hεℓ
  set r : ℝ := ε / (ℓ : ℝ)
  have hmap_eq : ∀ (c : Fin ℓ → ℤ),
      ((iidPMF ℓ (discLapPMF r hεℓ)).map (fun z j => c j + z j)) y =
        ∏ j : Fin ℓ, discLapPMF r hεℓ (y j - c j) := by
    intro c
    rw [PMF.map_apply, tsum_eq_single (fun j => y j - c j)]
    · have heq : y = fun j => c j + (y j - c j) := by funext j; ring
      simp only [← heq, ↓reduceIte, iidPMF_apply]
    · intro z hz
      have hne : y ≠ fun j => c j + z j := by
        intro h; apply hz; funext j
        have := congrFun h j; omega
      simp [hne]
  rw [hmap_eq a, hmap_eq a']
  have hcoord : ∀ j : Fin ℓ,
      discLapPMF r hεℓ (y j - a j) ≤
        ENNReal.ofReal (Real.exp (r * (|a j - a' j| : ℝ))) *
          discLapPMF r hεℓ (y j - a' j) := by
    intro j
    rw [discLapPMF_apply, discLapPMF_apply, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold discLapWeight
    push_cast
    have hcoeff_nn : 0 ≤ (1 - Real.exp (-r)) / (1 + Real.exp (-r)) := by
      have hlt : Real.exp (-r) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      exact div_nonneg (by linarith) (by positivity)
    have htri : (|y j - a' j| : ℝ) ≤ (|y j - a j| : ℝ) + (|a j - a' j| : ℝ) := by
      have h1 : |y j - a' j| ≤ |y j - a j| + |a j - a' j| := by
        have : y j - a' j = (y j - a j) + (a j - a' j) := by ring
        rw [this]; exact abs_add_le _ _
      exact_mod_cast h1
    have hfactor :
        Real.exp (r * (|a j - a' j| : ℝ)) *
            ((1 - Real.exp (-r)) / (1 + Real.exp (-r)) * Real.exp (-r * (|y j - a' j| : ℝ))) =
          (1 - Real.exp (-r)) / (1 + Real.exp (-r)) *
            Real.exp (r * ((|a j - a' j| : ℝ) - (|y j - a' j| : ℝ))) := by
      rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    rw [hfactor]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hcoeff_nn
    nlinarith
  calc
    ∏ j : Fin ℓ, discLapPMF r hεℓ (y j - a j)
      ≤ ∏ j : Fin ℓ, (ENNReal.ofReal (Real.exp (r * (|a j - a' j| : ℝ))) *
          discLapPMF r hεℓ (y j - a' j)) :=
        Finset.prod_le_prod (fun j _ => hcoord j)
    _ = (∏ j : Fin ℓ, ENNReal.ofReal (Real.exp (r * (|a j - a' j| : ℝ)))) *
          ∏ j : Fin ℓ, discLapPMF r hεℓ (y j - a' j) := Finset.prod_mul_distrib
    _ ≤ ENNReal.ofReal (Real.exp ε) * ∏ j : Fin ℓ, discLapPMF r hεℓ (y j - a' j) := by
        gcongr
        rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ => Real.exp_nonneg _), ← Real.exp_sum]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        rw [← Finset.mul_sum]
        have hL1R : (∑ j : Fin ℓ, (|a j - a' j| : ℝ)) ≤ (ℓ : ℝ) := by exact_mod_cast hL1
        have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
        calc
          r * ∑ j : Fin ℓ, (|a j - a' j| : ℝ)
            ≤ r * (ℓ : ℝ) := mul_le_mul_of_nonneg_left hL1R hεℓ.le
          _ = ε := div_mul_cancel₀ ε hℓ_pos.ne'

/-- **General Coupling-to-ApproxDP Transfer Lemma**:
if real distributions `μ.bind f₁` and `μ.bind f₂` agree with ideal distributions `μ.bind g₁` and
`μ.bind g₂` on every `r ∈ G`, where `Pr_{r ~ μ}[r ∉ G] ≤ γ` and `μ.bind g₁` vs `μ.bind g₂` is
pointwise `(ε, 0)`-DP (`∀ ω, (μ.bind g₁) ω ≤ e^ε (μ.bind g₂) ω`), then for EVERY event `E`:
`(μ.bind f₁).toMeasure E ≤ e^ε (μ.bind f₂).toMeasure E + (1 + e^ε) * γ`! -/
lemma approxDP_of_coupling {R Ω : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (μ : PMF R) (f₁ f₂ g₁ g₂ : R → PMF Ω) (G : Set R) [DecidablePred (· ∈ G)]
    {ε γ : ℝ} (_hε : 0 ≤ ε) (hγ : 0 ≤ γ)
    (hbad : ∑' r : R, (if r ∈ G then 0 else μ r) ≤ ENNReal.ofReal γ)
    (hagree : ∀ r ∈ G, f₁ r = g₁ r ∧ f₂ r = g₂ r)
    (hideal : ∀ ω : Ω, (μ.bind g₁) ω ≤ ENNReal.ofReal (Real.exp ε) * (μ.bind g₂) ω)
    (E : Set Ω) :
    (μ.bind f₁).toMeasure E ≤
      ENNReal.ofReal (Real.exp ε) * (μ.bind f₂).toMeasure E +
        ENNReal.ofReal ((1 + Real.exp ε) * γ) := by
  let _ : MeasurableSpace R := ⊤
  have _ : DiscreteMeasurableSpace R := ⟨fun _ => trivial⟩
  have hdiff : ∀ (f g : R → PMF Ω), (∀ r ∈ G, f r = g r) →
      (μ.bind f).toMeasure E ≤ (μ.bind g).toMeasure E + ENNReal.ofReal γ := by
    intro f g hfg
    rw [pmf_bind_toMeasure, pmf_bind_toMeasure,
        Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,
        Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,
        lintegral_pmf_toMeasure, lintegral_pmf_toMeasure]
    calc
      ∑' r : R, (f r).toMeasure E * μ r
        ≤ ∑' r : R, ((g r).toMeasure E * μ r + if r ∈ G then 0 else μ r) := by
          refine tsum_le_tsum fun r => ?_
          by_cases hr : r ∈ G
          · simp [hr, hfg r hr]
          · simp only [hr, ↓reduceIte]
            have hle1 : (f r).toMeasure E ≤ 1 := by
              calc
                (f r).toMeasure E ≤ (f r).toMeasure Set.univ := measure_mono (Set.subset_univ E)
                _ = 1 := measure_univ
            have h1 : (f r).toMeasure E * μ r ≤ μ r := by
              calc
                (f r).toMeasure E * μ r ≤ 1 * μ r := by gcongr
                _ = μ r := one_mul _
            exact h1.trans le_add_self
      _ = (∑' r : R, (g r).toMeasure E * μ r) + ∑' r : R, (if r ∈ G then 0 else μ r) := tsum_add
      _ ≤ (∑' r : R, (g r).toMeasure E * μ r) + ENNReal.ofReal γ := by gcongr
  have h1 := hdiff f₁ g₁ (fun r hr => (hagree r hr).1)
  have h2 := hdiff g₂ f₂ (fun r hr => (hagree r hr).2.symm)
  have hideal_meas : (μ.bind g₁).toMeasure E ≤ ENNReal.ofReal (Real.exp ε) * (μ.bind g₂).toMeasure E := by
    rw [PMF.toMeasure_apply _ MeasurableSet.of_discrete,
        PMF.toMeasure_apply _ MeasurableSet.of_discrete, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun ω => ?_
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]; exact hideal ω
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, mul_zero]
  calc
    (μ.bind f₁).toMeasure E
      ≤ (μ.bind g₁).toMeasure E + ENNReal.ofReal γ := h1
    _ ≤ ENNReal.ofReal (Real.exp ε) * (μ.bind g₂).toMeasure E + ENNReal.ofReal γ := by gcongr
    _ ≤ ENNReal.ofReal (Real.exp ε) * ((μ.bind f₂).toMeasure E + ENNReal.ofReal γ) + ENNReal.ofReal γ := by
        gcongr
    _ = ENNReal.ofReal (Real.exp ε) * (μ.bind f₂).toMeasure E +
          (ENNReal.ofReal γ + ENNReal.ofReal (Real.exp ε) * ENNReal.ofReal γ) := by ring
    _ = ENNReal.ofReal (Real.exp ε) * (μ.bind f₂).toMeasure E +
          ENNReal.ofReal ((1 + Real.exp ε) * γ) := by
        congr 1
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg ε), ← ENNReal.ofReal_add hγ (by positivity)]
        congr 1; ring

/-- **Phase-1 Clamping Tail Bound (`Pr[E₁] ≤ δ₀ / 2`)**:
for i.i.d. `Z₁, Z₁' ~ DLap(e^{-ε/ℓ})^ℓ`, the probability that any coordinate exceeds `K₁` in
magnitude is at most `δ₀ / 2`. -/
lemma twoPhase_E1_tail_bound {n : ℕ} {ε δ β : ℝ} (hn : 20 ≤ n)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hβ0 : 0 < β) (hβ1 : β < 1 / 2) :
    let ℓ := twoPhase_ell n δ β
    let K₁ := twoPhase_K1 n ε δ β
    have hℓ : 1 ≤ ℓ := (twoPhase_ell_bounds hn hδ0 hδ1 hβ0 hβ1).1
    have hεℓ : 0 < ε / (ℓ : ℝ) := div_pos hε0 (by exact_mod_cast hℓ)
    let μZ := iidPMF ℓ (discLapPMF (ε / (ℓ : ℝ)) hεℓ)
    ∑' p : (Fin ℓ → ℤ) × (Fin ℓ → ℤ),
      (if (∀ j : Fin ℓ, |p.1 j| ≤ (K₁ : ℤ) ∧ |p.2 j| ≤ (K₁ : ℤ)) then (0 : ℝ≥0∞)
       else μZ p.1 * μZ p.2) ≤ ENNReal.ofReal (twoPhase_δ0 δ / 2) := by
  classical
  intro ℓ K₁ hℓ hεℓ μZ
  have hsingle : ∀ j : Fin ℓ,
      ∑' z : Fin ℓ → ℤ, (if (K₁ : ℤ) < |z j| then μZ z else 0) ≤
        ENNReal.ofReal (twoPhase_δ0 δ / (4 * (ℓ : ℝ))) := by
    intro j
    have hmarg : (∑' z : Fin ℓ → ℤ, if (K₁ : ℤ) < |z j| then μZ z else 0) =
        (discLapPMF (ε / (ℓ : ℝ)) hεℓ).toMeasure {k : ℤ | (K₁ : ℤ) < |k|} := by
      have heq_pi : μZ = piPMF (fun _ : Fin ℓ => discLapPMF (ε / (ℓ : ℝ)) hεℓ) := by
        have h : ∀ (m : ℕ) (r : PMF ℤ), iidPMF m r = piPMF (fun _ : Fin m => r) := by
          intro m r
          induction m with
          | zero => rfl
          | succ m ih => simp only [iidPMF, piPMF, ih]
        exact h ℓ _
      have hproj := piPMF_map_eval (fun _ : Fin ℓ => discLapPMF (ε / (ℓ : ℝ)) hεℓ) j
      rw [← heq_pi] at hproj
      rw [← hproj, pmf_map_toMeasure_general _ Measurable.of_discrete,
          Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
          PMF.toMeasure_apply _ MeasurableSet.of_discrete]
      refine tsum_congr fun z => ?_
      by_cases h : (K₁ : ℤ) < |z j|
      · simp [h]
      · simp [h]
    rw [hmarg]
    have hK1_b := twoPhase_K1_bounds hn hε0 hε1 hδ0 hδ1 hβ0 hβ1
    refine (discLapPMF_tail_le hεℓ K₁).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : Real.exp (-(ε / (ℓ : ℝ)) * (K₁ : ℝ)) = Real.exp (-((ε / (ℓ : ℝ)) * (K₁ : ℝ))) := by
      congr 1; ring
    rw [h1]
    have hpos : 0 < Real.exp (-((ε / (ℓ : ℝ)) * (K₁ : ℝ))) := Real.exp_pos _
    linarith [hK1_b.2]
  have hvec : ∑' z : Fin ℓ → ℤ, (if (∀ j : Fin ℓ, |z j| ≤ (K₁ : ℤ)) then (0 : ℝ≥0∞) else μZ z) ≤
      ENNReal.ofReal (twoPhase_δ0 δ / 4) := by
    have hpt : ∀ z : Fin ℓ → ℤ,
        (if (∀ j : Fin ℓ, |z j| ≤ (K₁ : ℤ)) then (0 : ℝ≥0∞) else μZ z) ≤
          ∑ j : Fin ℓ, if (K₁ : ℤ) < |z j| then μZ z else 0 := by
      intro z
      by_cases hall : ∀ j : Fin ℓ, |z j| ≤ (K₁ : ℤ)
      · simp [hall]
      · simp only [hall, ↓reduceIte]
        push Not at hall
        rcases hall with ⟨j₀, hj₀⟩
        have hsingle_le : (if (K₁ : ℤ) < |z j₀| then μZ z else 0) ≤
            ∑ j : Fin ℓ, if (K₁ : ℤ) < |z j| then μZ z else 0 :=
          Finset.single_le_sum (f := fun j => if (K₁ : ℤ) < |z j| then μZ z else 0)
            (fun _ _ => bot_le) (Finset.mem_univ j₀)
        simpa [hj₀] using hsingle_le
    have hswap :
        (∑' z : Fin ℓ → ℤ, ∑ j : Fin ℓ, if (K₁ : ℤ) < |z j| then μZ z else 0) =
          ∑ j : Fin ℓ, ∑' z : Fin ℓ → ℤ, (if (K₁ : ℤ) < |z j| then μZ z else 0) := by
      have hL : (∑' z : Fin ℓ → ℤ, ∑ j : Fin ℓ, if (K₁ : ℤ) < |z j| then μZ z else 0) =
          ∑' z : Fin ℓ → ℤ, ∑' j : Fin ℓ, if (K₁ : ℤ) < |z j| then μZ z else 0 :=
        tsum_congr fun z => (tsum_fintype _).symm
      rw [hL, tsum_comm, tsum_fintype]
    calc
      ∑' z : Fin ℓ → ℤ, (if (∀ j : Fin ℓ, |z j| ≤ (K₁ : ℤ)) then (0 : ℝ≥0∞) else μZ z)
        ≤ ∑' z : Fin ℓ → ℤ, ∑ j : Fin ℓ, if (K₁ : ℤ) < |z j| then μZ z else 0 := tsum_le_tsum hpt
      _ = ∑ j : Fin ℓ, ∑' z : Fin ℓ → ℤ, (if (K₁ : ℤ) < |z j| then μZ z else 0) := hswap
      _ ≤ ∑ _j : Fin ℓ, ENNReal.ofReal (twoPhase_δ0 δ / (4 * (ℓ : ℝ))) :=
          Finset.sum_le_sum fun j _ => hsingle j
      _ = (ℓ : ℝ≥0∞) * ENNReal.ofReal (twoPhase_δ0 δ / (4 * (ℓ : ℝ))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ENNReal.ofReal (twoPhase_δ0 δ / 4) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg ℓ)]
          congr 1
          have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
          field_simp [hℓ_pos.ne']
  have hpair_pt : ∀ p : (Fin ℓ → ℤ) × (Fin ℓ → ℤ),
      (if (∀ j : Fin ℓ, |p.1 j| ≤ (K₁ : ℤ) ∧ |p.2 j| ≤ (K₁ : ℤ)) then (0 : ℝ≥0∞)
       else μZ p.1 * μZ p.2) ≤
      (if (∀ j : Fin ℓ, |p.1 j| ≤ (K₁ : ℤ)) then (0 : ℝ≥0∞) else μZ p.1) * μZ p.2 +
      μZ p.1 * (if (∀ j : Fin ℓ, |p.2 j| ≤ (K₁ : ℤ)) then (0 : ℝ≥0∞) else μZ p.2) := by
    rintro ⟨z₁, z₂⟩
    by_cases h1 : ∀ j : Fin ℓ, |z₁ j| ≤ (K₁ : ℤ)
    · by_cases h2 : ∀ j : Fin ℓ, |z₂ j| ≤ (K₁ : ℤ)
      · have hboth : ∀ j : Fin ℓ, |z₁ j| ≤ (K₁ : ℤ) ∧ |z₂ j| ≤ (K₁ : ℤ) := fun j => ⟨h1 j, h2 j⟩
        simp [hboth]
      · simp [h1, h2]
    · have hnot : ¬ ∀ j : Fin ℓ, |z₁ j| ≤ (K₁ : ℤ) ∧ |z₂ j| ≤ (K₁ : ℤ) := fun h => h1 fun j => (h j).1
      simp only [hnot, h1, ↓reduceIte]
      exact le_self_add
  calc
    ∑' p : (Fin ℓ → ℤ) × (Fin ℓ → ℤ),
        (if (∀ j : Fin ℓ, |p.1 j| ≤ (K₁ : ℤ) ∧ |p.2 j| ≤ (K₁ : ℤ)) then (0 : ℝ≥0∞)
         else μZ p.1 * μZ p.2)
      ≤ ∑' p : (Fin ℓ → ℤ) × (Fin ℓ → ℤ),
          ((if (∀ j : Fin ℓ, |p.1 j| ≤ (K₁ : ℤ)) then (0 : ℝ≥0∞) else μZ p.1) * μZ p.2 +
           μZ p.1 * (if (∀ j : Fin ℓ, |p.2 j| ≤ (K₁ : ℤ)) then (0 : ℝ≥0∞) else μZ p.2)) :=
        tsum_le_tsum hpair_pt
    _ = (∑' p : (Fin ℓ → ℤ) × (Fin ℓ → ℤ),
          (if (∀ j : Fin ℓ, |p.1 j| ≤ (K₁ : ℤ)) then (0 : ℝ≥0∞) else μZ p.1) * μZ p.2) +
        (∑' p : (Fin ℓ → ℤ) × (Fin ℓ → ℤ),
          μZ p.1 * (if (∀ j : Fin ℓ, |p.2 j| ≤ (K₁ : ℤ)) then (0 : ℝ≥0∞) else μZ p.2)) := tsum_add
    _ = (∑' z₁ : Fin ℓ → ℤ, if (∀ j : Fin ℓ, |z₁ j| ≤ (K₁ : ℤ)) then (0 : ℝ≥0∞) else μZ z₁) +
        (∑' z₂ : Fin ℓ → ℤ, if (∀ j : Fin ℓ, |z₂ j| ≤ (K₁ : ℤ)) then (0 : ℝ≥0∞) else μZ z₂) := by
        rw [tsum_prod', tsum_prod']
        congr 1
        · simp_rw [ENNReal.tsum_mul_left, μZ.tsum_coe, mul_one]
        · rw [tsum_comm]
          simp_rw [ENNReal.tsum_mul_right, μZ.tsum_coe, one_mul]
    _ ≤ ENNReal.ofReal (twoPhase_δ0 δ / 4) + ENNReal.ofReal (twoPhase_δ0 δ / 4) :=
        add_le_add hvec hvec
    _ = ENNReal.ofReal (twoPhase_δ0 δ / 2) := by
        have hδ0_pos : 0 < twoPhase_δ0 δ := by unfold twoPhase_δ0; linarith
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-- **Phase-2 Good-Event Tail Bound (`Pr[¬ E_good] ≤ 3 δ₀ / 2`)**:
for independent `Z₂, Z_out ~ DLap(e^{-ε})`, the event
`E_good = {|Z₂| ≤ K₂, |Z_out| ≤ K₂, Z₂ < τ, Z_out < τ}` fails with probability at most
`δ₀/4 + δ₀/4 + δ₀/2 + δ₀/2 = 3 δ₀ / 2`. -/
lemma twoPhase_Egood_tail_bound {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    let K₂ := twoPhase_K2 ε δ
    let τ := twoPhase_tau ε δ
    let μ := discLapPMF ε hε0
    ∑' p : ℤ × ℤ,
      (if |p.1| ≤ (K₂ : ℤ) ∧ |p.2| ≤ (K₂ : ℤ) ∧ p.1 < (τ : ℤ) ∧ p.2 < (τ : ℤ)
       then (0 : ℝ≥0∞) else μ p.1 * μ p.2) ≤
      ENNReal.ofReal (3 * twoPhase_δ0 δ / 2) := by
  intro K₂ τ μ
  have hK2 := twoPhase_K2_bounds hε0 hε1 hδ0 hδ1
  have hτ := twoPhase_tau_bounds hε0 hε1 hδ0 hδ1
  have hδ0_pos : 0 < twoPhase_δ0 δ := by unfold twoPhase_δ0; linarith
  have h1_abs : ∑' z : ℤ, (if (K₂ : ℤ) < |z| then μ z else 0) ≤ ENNReal.ofReal (twoPhase_δ0 δ / 4) := by
    have hrew : (∑' z : ℤ, if (K₂ : ℤ) < |z| then μ z else 0) =
        μ.toMeasure {k : ℤ | (K₂ : ℤ) < |k|} := by
      rw [PMF.toMeasure_apply _ MeasurableSet.of_discrete]
      refine tsum_congr fun z => ?_
      by_cases h : (K₂ : ℤ) < |z| <;> simp [Set.indicator, h]
    rw [hrew]
    refine (discLapPMF_tail_le hε0 K₂).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : Real.exp (-ε * (K₂ : ℝ)) = Real.exp (-(ε * (K₂ : ℝ))) := by congr 1; ring
    rw [h1]
    have hpos : 0 < Real.exp (-(ε * (K₂ : ℝ))) := Real.exp_pos _
    linarith [hK2.2]
  have h1_top : ∑' z : ℤ, (if (τ : ℤ) ≤ z then μ z else 0) ≤ ENNReal.ofReal (twoPhase_δ0 δ / 2) := by
    have hrew : (∑' z : ℤ, if (τ : ℤ) ≤ z then μ z else 0) =
        μ.toMeasure {k : ℤ | (τ : ℤ) ≤ k} := by
      rw [PMF.toMeasure_apply _ MeasurableSet.of_discrete]
      refine tsum_congr fun z => ?_
      by_cases h : (τ : ℤ) ≤ z <;> simp [Set.indicator, h]
    rw [hrew]
    refine (BMState.discLapPMF_oneSided_tail_le hε0 hτ.1).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : Real.exp (-ε * (τ : ℝ)) = Real.exp (-(ε * (τ : ℝ))) := by congr 1; ring
    rw [h1]
    exact hτ.2
  have h1_comb : ∑' z : ℤ, (if |z| ≤ (K₂ : ℤ) ∧ z < (τ : ℤ) then (0 : ℝ≥0∞) else μ z) ≤
      ENNReal.ofReal (3 * twoPhase_δ0 δ / 4) := by
    have hpt : ∀ z : ℤ,
        (if |z| ≤ (K₂ : ℤ) ∧ z < (τ : ℤ) then (0 : ℝ≥0∞) else μ z) ≤
          (if (K₂ : ℤ) < |z| then μ z else 0) + (if (τ : ℤ) ≤ z then μ z else 0) := by
      intro z
      by_cases h1 : |z| ≤ (K₂ : ℤ)
      · by_cases h2 : z < (τ : ℤ)
        · simp [h1, h2]
        · have hge : (τ : ℤ) ≤ z := by omega
          simp [h1, h2, hge]
      · have hgt : (K₂ : ℤ) < |z| := by omega
        simp only [h1, false_and, ↓reduceIte, hgt]
        exact le_self_add
    calc
      ∑' z : ℤ, (if |z| ≤ (K₂ : ℤ) ∧ z < (τ : ℤ) then (0 : ℝ≥0∞) else μ z)
        ≤ ∑' z : ℤ, ((if (K₂ : ℤ) < |z| then μ z else 0) + (if (τ : ℤ) ≤ z then μ z else 0)) :=
          tsum_le_tsum hpt
      _ = (∑' z : ℤ, if (K₂ : ℤ) < |z| then μ z else 0) +
          (∑' z : ℤ, if (τ : ℤ) ≤ z then μ z else 0) := tsum_add
      _ ≤ ENNReal.ofReal (twoPhase_δ0 δ / 4) + ENNReal.ofReal (twoPhase_δ0 δ / 2) :=
          add_le_add h1_abs h1_top
      _ = ENNReal.ofReal (3 * twoPhase_δ0 δ / 4) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  have hpair_pt : ∀ p : ℤ × ℤ,
      (if |p.1| ≤ (K₂ : ℤ) ∧ |p.2| ≤ (K₂ : ℤ) ∧ p.1 < (τ : ℤ) ∧ p.2 < (τ : ℤ)
       then (0 : ℝ≥0∞) else μ p.1 * μ p.2) ≤
      (if |p.1| ≤ (K₂ : ℤ) ∧ p.1 < (τ : ℤ) then (0 : ℝ≥0∞) else μ p.1) * μ p.2 +
      μ p.1 * (if |p.2| ≤ (K₂ : ℤ) ∧ p.2 < (τ : ℤ) then (0 : ℝ≥0∞) else μ p.2) := by
    rintro ⟨z₁, z₂⟩
    by_cases h1 : |z₁| ≤ (K₂ : ℤ) ∧ z₁ < (τ : ℤ)
    · by_cases h2 : |z₂| ≤ (K₂ : ℤ) ∧ z₂ < (τ : ℤ)
      · simp [h1.1, h1.2, h2.1, h2.2]
      · simp [h1, h2]
    · have hnot : ¬ (|z₁| ≤ (K₂ : ℤ) ∧ |z₂| ≤ (K₂ : ℤ) ∧ z₁ < (τ : ℤ) ∧ z₂ < (τ : ℤ)) :=
        fun h => h1 ⟨h.1, h.2.2.1⟩
      simp only [hnot, h1, ↓reduceIte]
      exact le_self_add
  calc
    ∑' p : ℤ × ℤ,
        (if |p.1| ≤ (K₂ : ℤ) ∧ |p.2| ≤ (K₂ : ℤ) ∧ p.1 < (τ : ℤ) ∧ p.2 < (τ : ℤ)
         then (0 : ℝ≥0∞) else μ p.1 * μ p.2)
      ≤ ∑' p : ℤ × ℤ,
          ((if |p.1| ≤ (K₂ : ℤ) ∧ p.1 < (τ : ℤ) then (0 : ℝ≥0∞) else μ p.1) * μ p.2 +
           μ p.1 * (if |p.2| ≤ (K₂ : ℤ) ∧ p.2 < (τ : ℤ) then (0 : ℝ≥0∞) else μ p.2)) :=
        tsum_le_tsum hpair_pt
    _ = (∑' p : ℤ × ℤ, (if |p.1| ≤ (K₂ : ℤ) ∧ p.1 < (τ : ℤ) then (0 : ℝ≥0∞) else μ p.1) * μ p.2) +
        (∑' p : ℤ × ℤ, μ p.1 * (if |p.2| ≤ (K₂ : ℤ) ∧ p.2 < (τ : ℤ) then (0 : ℝ≥0∞) else μ p.2)) :=
        tsum_add
    _ = (∑' z₁ : ℤ, if |z₁| ≤ (K₂ : ℤ) ∧ z₁ < (τ : ℤ) then (0 : ℝ≥0∞) else μ z₁) +
        (∑' z₂ : ℤ, if |z₂| ≤ (K₂ : ℤ) ∧ z₂ < (τ : ℤ) then (0 : ℝ≥0∞) else μ z₂) := by
        rw [tsum_prod', tsum_prod']
        congr 1
        · simp_rw [ENNReal.tsum_mul_left, μ.tsum_coe, mul_one]
        · rw [tsum_comm]; simp_rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]
    _ ≤ ENNReal.ofReal (3 * twoPhase_δ0 δ / 4) + ENNReal.ofReal (3 * twoPhase_δ0 δ / 4) :=
        add_le_add h1_comb h1_comb
    _ = ENNReal.ofReal (3 * twoPhase_δ0 δ / 2) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

/-! #### 6.4 Explicit Two-Phase 1-Pass Streaming Algorithm, Pan-Privacy, Utility, and Space -/

/-- Clamping preserves any non-positive lower bound `-M` (`0 ≤ M`) regardless of `K : ℕ`. -/
lemma clipInt_ge_neg_of_ge_neg {K : ℕ} {z : ℤ} {M : ℝ} (hM : 0 ≤ M) (hz : -M ≤ (z : ℝ)) :
    -M ≤ (clipInt K z : ℝ) := by
  unfold clipInt
  have h1 : -M ≤ ((min (K : ℤ) z : ℤ) : ℝ) := by
    rcases le_total (K : ℤ) z with hle | hle
    · rw [min_eq_left hle]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) K]
    · rw [min_eq_right hle]; exact hz
  have h2 : ((min (K : ℤ) z : ℤ) : ℝ) ≤ ((max (-(K : ℤ)) (min (K : ℤ) z) : ℤ) : ℝ) := by
    exact_mod_cast le_max_right (-(K : ℤ)) (min (K : ℤ) z)
  exact h1.trans h2

/-- Phase-1 deterministic bit-sum `∑_{x ∈ l} h(x)_j ∈ ℤ` for each coordinate `j : Fin ℓ`. -/
def twoPhase_bitSum {d ℓ : ℕ} (evalH : Fin d → (Fin ℓ → Bool)) (l : EventStream (Fin d)) :
    Fin ℓ → ℤ :=
  fun j => (l.map fun x => if evalH x j then (1 : ℤ) else 0).sum

lemma twoPhase_bitSum_nil {d ℓ : ℕ} (evalH : Fin d → (Fin ℓ → Bool)) (j : Fin ℓ) :
    twoPhase_bitSum evalH [] j = 0 := rfl

lemma twoPhase_bitSum_cons {d ℓ : ℕ} (evalH : Fin d → (Fin ℓ → Bool)) (x : Fin d)
    (l : EventStream (Fin d)) (j : Fin ℓ) :
    twoPhase_bitSum evalH (x :: l) j =
      (if evalH x j then (1 : ℤ) else 0) + twoPhase_bitSum evalH l j := by
  simp [twoPhase_bitSum]

lemma twoPhase_bitSum_append {d ℓ : ℕ} (evalH : Fin d → (Fin ℓ → Bool))
    (l₁ l₂ : EventStream (Fin d)) (j : Fin ℓ) :
    twoPhase_bitSum evalH (l₁ ++ l₂) j =
      twoPhase_bitSum evalH l₁ j + twoPhase_bitSum evalH l₂ j := by
  simp [twoPhase_bitSum, List.map_append, List.sum_append]

/-- Under `EventSubstAdj σ₁ σ₂`, `twoPhase_bitSum` changes by at most `1` in EVERY coordinate
(hence at most `ℓ` in `ℓ₁` norm), AND `count u` changes by at most `1` for every item `u`. -/
lemma eventSubstAdj_exists_split {X : Type*} [DecidableEq X] {σ₁ σ₂ : EventStream X}
    (hadj : EventSubstAdj σ₁ σ₂) :
    σ₁ = σ₂ ∨ ∃ (pre suf : EventStream X) (x₁ x₂ : X),
      σ₁ = pre ++ x₁ :: suf ∧ σ₂ = pre ++ x₂ :: suf ∧ x₁ ≠ x₂ := by
  rcases hadj.2 with ⟨i₀, hi₀⟩
  by_cases hi₀_lt : i₀ < σ₁.length
  · have hi₀_lt2 : i₀ < σ₂.length := by rw [← hadj.1]; exact hi₀_lt
    by_cases hsame : σ₁[i₀]'hi₀_lt = σ₂[i₀]'hi₀_lt2
    · left
      refine List.ext_getElem hadj.1 fun k hk1 hk2 => ?_
      by_cases hk : k = i₀
      · subst hk; exact hsame
      · have hopt := hi₀ k hk
        rw [List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2] at hopt
        exact Option.some.inj hopt
    · right
      have hagree : ∀ (k : ℕ) (hk1 : k < σ₁.length) (hk2 : k < σ₂.length), k ≠ i₀ →
          σ₁[k]'hk1 = σ₂[k]'hk2 := by
        intro k hk1 hk2 hne_k
        have hopt := hi₀ k hne_k
        rw [List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2] at hopt
        exact Option.some.inj hopt
      refine ⟨σ₁.take i₀, σ₁.drop (i₀ + 1), σ₁[i₀]'hi₀_lt, σ₂[i₀]'hi₀_lt2, ?_, ?_, hsame⟩
      · rw [← List.drop_eq_getElem_cons hi₀_lt, List.take_append_drop]
      · have htake_eq : σ₂.take i₀ = σ₁.take i₀ := by
          refine List.ext_getElem (by simp [hadj.1]) fun k hk1 hk2 => ?_
          simp only [List.getElem_take]
          have hk_lt : k < i₀ := by simp at hk1; omega
          exact (hagree k (by omega) (by omega) (by omega)).symm
        have hdrop_eq : σ₂.drop (i₀ + 1) = σ₁.drop (i₀ + 1) := by
          refine List.ext_getElem (by simp [hadj.1]) fun k hk1 hk2 => ?_
          simp only [List.getElem_drop]
          have hk1' : i₀ + 1 + k < σ₁.length := by simp at hk2; omega
          have hk2' : i₀ + 1 + k < σ₂.length := by simp at hk1; omega
          exact (hagree (i₀ + 1 + k) hk1' hk2' (by omega)).symm
        rw [← htake_eq, ← hdrop_eq, ← List.drop_eq_getElem_cons hi₀_lt2, List.take_append_drop]
  · left
    refine List.ext_getElem hadj.1 fun k hk1 hk2 => ?_
    have hopt := hi₀ k (by omega)
    rw [List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2] at hopt
    exact Option.some.inj hopt

lemma twoPhase_bitSum_subst_l1 {d ℓ : ℕ} (evalH : Fin d → (Fin ℓ → Bool))
    {l₁ l₂ : EventStream (Fin d)} (hadj : EventSubstAdj l₁ l₂) :
    (∑ j : Fin ℓ, |twoPhase_bitSum evalH l₁ j - twoPhase_bitSum evalH l₂ j|) ≤ (ℓ : ℤ) := by
  rcases eventSubstAdj_exists_split hadj with rfl | ⟨pre, suf, x₁, x₂, rfl, rfl, _⟩
  · simp
  · calc
      ∑ j : Fin ℓ, |twoPhase_bitSum evalH (pre ++ x₁ :: suf) j -
          twoPhase_bitSum evalH (pre ++ x₂ :: suf) j|
        ≤ ∑ _j : Fin ℓ, (1 : ℤ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          simp only [twoPhase_bitSum_append, twoPhase_bitSum_cons]
          have hsub :
              (twoPhase_bitSum evalH pre j + ((if evalH x₁ j then (1 : ℤ) else 0) + twoPhase_bitSum evalH suf j)) -
              (twoPhase_bitSum evalH pre j + ((if evalH x₂ j then (1 : ℤ) else 0) + twoPhase_bitSum evalH suf j)) =
              (if evalH x₁ j then (1 : ℤ) else 0) - (if evalH x₂ j then (1 : ℤ) else 0) := by ring
          rw [hsub]
          split_ifs <;> norm_num
      _ = (ℓ : ℤ) := by simp

/-- Internal state of the two-phase pan-private majority algorithm.
Notice that in `phase2`, the Phase-1 vector `A` is COMPLETELY ERASED and replaced by `(b, C, R)`. -/
inductive TwoPhaseState (Seed : Type) (d ℓ : ℕ) where
  | phase1 (h : Seed) (step : ℕ) (A : Fin ℓ → ℤ)
  | phase2 (h : Seed) (step : ℕ) (b : Fin ℓ → Bool) (C : ℤ) (R : Option (Fin d))
  deriving DecidableEq

/-- Explicit 1-pass streaming algorithm for Appendix D.3 (`thm:app-2phase`). -/
noncomputable def twoPhaseAlg {d n : ℕ} {ε δ β : ℝ}
    (hn : 20 ≤ n) (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (H : PairwiseCollisionHash d (twoPhase_ell n δ β)) :
    OnePassStreamingAlg (Fin d) (TwoPhaseState H.Seed d (twoPhase_ell n δ β)) (Option (Fin d)) :=
  let ℓ := twoPhase_ell n δ β
  let n₁ := twoPhase_n1 n
  let τ := twoPhase_tau ε δ
  let K₁ := twoPhase_K1 n ε δ β
  let K₂ := twoPhase_K2 ε δ
  have hℓ : 1 ≤ ℓ := (twoPhase_ell_bounds hn hδ0 hδ1 hβ0 hβ1).1
  have hεℓ : 0 < ε / (ℓ : ℝ) := div_pos hε0 (by exact_mod_cast hℓ)
  let μ₁ := iidPMF ℓ (discLapPMF (ε / (ℓ : ℝ)) hεℓ)
  let μ₂ := discLapPMF ε hε0
  { init :=
      H.seedPMF.bind fun h =>
        μ₁.map fun Z₁ => TwoPhaseState.phase1 h 0 (fun j => clipInt K₁ (Z₁ j))
    step := fun st x =>
      match st with
      | TwoPhaseState.phase1 h s A =>
        let A' : Fin ℓ → ℤ := fun j => A j + (if H.eval h x j then 1 else 0)
        if s + 1 < n₁ then
          PMF.pure (TwoPhaseState.phase1 h (s + 1) A')
        else
          μ₁.bind fun Z₁' =>
            let b : Fin ℓ → Bool := fun j => decide ((n₁ : ℤ) ≤ 2 * (A' j + clipInt K₁ (Z₁' j)))
            μ₂.map fun Z₂ => TwoPhaseState.phase2 h (s + 1) b (clipInt K₂ Z₂) none
      | TwoPhaseState.phase2 h s b C R =>
        let res := twoPhase_step2 (H.eval h) b τ (C, R) x
        PMF.pure (TwoPhaseState.phase2 h (s + 1) b res.1 res.2)
    out := fun st =>
      match st with
      | TwoPhaseState.phase1 _ _ _ => PMF.pure none
      | TwoPhaseState.phase2 _ _ _ C R =>
        μ₂.map fun Zout =>
          if R ≠ none ∧ (2 * τ : ℤ) ≤ C + clipInt K₂ Zout then R else none }

/-- Deterministic Phase-1 execution while `s + l.length < n₁`. -/
private lemma twoPhaseAlg_runFrom_phase1_lt {d n : ℕ} {ε δ β : ℝ}
    (hn : 20 ≤ n) (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (H : PairwiseCollisionHash d (twoPhase_ell n δ β))
    (h : H.Seed) (s : ℕ) (A : Fin (twoPhase_ell n δ β) → ℤ) (l : EventStream (Fin d))
    (hlt : s + l.length < twoPhase_n1 n) :
    (twoPhaseAlg hn hε0 hδ0 hδ1 hβ0 hβ1 H).runFrom (TwoPhaseState.phase1 h s A) l =
      PMF.pure (TwoPhaseState.phase1 h (s + l.length)
        (fun j => A j + twoPhase_bitSum (H.eval h) l j)) := by
  induction l generalizing s A with
  | nil =>
    simp [OnePassStreamingAlg.runFrom, twoPhase_bitSum]
  | cons x rest ih =>
    simp only [OnePassStreamingAlg.runFrom, List.length_cons] at hlt ⊢
    have hs1 : s + 1 < twoPhase_n1 n := by omega
    have hstep : (twoPhaseAlg hn hε0 hδ0 hδ1 hβ0 hβ1 H).step (TwoPhaseState.phase1 h s A) x =
        PMF.pure (TwoPhaseState.phase1 h (s + 1) (fun j => A j + if H.eval h x j then 1 else 0)) := by
      simp [twoPhaseAlg, hs1]
    rw [hstep, PMF.pure_bind, ih (s + 1) _ (by omega)]
    congr 1
    have hadd : s + 1 + rest.length = s + (rest.length + 1) := by omega
    rw [hadd]
    congr 1; funext j
    simp only [twoPhase_bitSum_cons]; ring

/-- Deterministic Phase-2 execution on any stream segment `l`. -/
private lemma twoPhaseAlg_runFrom_phase2 {d n : ℕ} {ε δ β : ℝ}
    (hn : 20 ≤ n) (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (H : PairwiseCollisionHash d (twoPhase_ell n δ β))
    (h : H.Seed) (s : ℕ) (b : Fin (twoPhase_ell n δ β) → Bool) (C : ℤ) (R : Option (Fin d))
    (l : EventStream (Fin d)) :
    (twoPhaseAlg hn hε0 hδ0 hδ1 hβ0 hβ1 H).runFrom (TwoPhaseState.phase2 h s b C R) l =
      let res := twoPhase_run2 (H.eval h) b (twoPhase_tau ε δ) (C, R) l
      PMF.pure (TwoPhaseState.phase2 h (s + l.length) b res.1 res.2) := by
  induction l generalizing s C R with
  | nil =>
    simp [OnePassStreamingAlg.runFrom, twoPhase_run2]
  | cons x rest ih =>
    simp only [OnePassStreamingAlg.runFrom, twoPhase_run2, List.foldl_cons, List.length_cons]
    have hstep : (twoPhaseAlg hn hε0 hδ0 hδ1 hβ0 hβ1 H).step (TwoPhaseState.phase2 h s b C R) x =
        let res := twoPhase_step2 (H.eval h) b (twoPhase_tau ε δ) (C, R) x
        PMF.pure (TwoPhaseState.phase2 h (s + 1) b res.1 res.2) := rfl
    rw [hstep, PMF.pure_bind]
    have hih := ih (s + 1) (twoPhase_step2 (H.eval h) b (twoPhase_tau ε δ) (C, R) x).1
      (twoPhase_step2 (H.eval h) b (twoPhase_tau ε δ) (C, R) x).2
    simpa [twoPhase_run2, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hih

/-- Phase-1 transition at step `s + l.length = n₁` (with `1 ≤ l.length`): erases `A`, samples `(Z₁', Z₂)`,
and produces `phase2 h n₁ b (clipInt K₂ Z₂) none`. -/
private lemma twoPhaseAlg_runFrom_phase1_eq {d n : ℕ} {ε δ β : ℝ}
    (hn : 20 ≤ n) (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (H : PairwiseCollisionHash d (twoPhase_ell n δ β))
    (h : H.Seed) (s : ℕ) (A : Fin (twoPhase_ell n δ β) → ℤ) (l : EventStream (Fin d))
    (hl_pos : 1 ≤ l.length) (heq : s + l.length = twoPhase_n1 n) :
    let ℓ := twoPhase_ell n δ β
    let n₁ := twoPhase_n1 n
    let K₁ := twoPhase_K1 n ε δ β
    let K₂ := twoPhase_K2 ε δ
    have hℓ : 1 ≤ ℓ := (twoPhase_ell_bounds hn hδ0 hδ1 hβ0 hβ1).1
    have hεℓ : 0 < ε / (ℓ : ℝ) := div_pos hε0 (by exact_mod_cast hℓ)
    (twoPhaseAlg hn hε0 hδ0 hδ1 hβ0 hβ1 H).runFrom (TwoPhaseState.phase1 h s A) l =
      (iidPMF ℓ (discLapPMF (ε / (ℓ : ℝ)) hεℓ)).bind fun Z₁' =>
        let b : Fin ℓ → Bool := fun j =>
          decide ((n₁ : ℤ) ≤ 2 * (A j + twoPhase_bitSum (H.eval h) l j + clipInt K₁ (Z₁' j)))
        (discLapPMF ε hε0).map fun Z₂ =>
          TwoPhaseState.phase2 h n₁ b (clipInt K₂ Z₂) none := by
  intro ℓ n₁ K₁ K₂ hℓ hεℓ
  cases l using List.reverseRecOn with
  | nil => simp at hl_pos
  | append_singleton l₀ x =>
    rw [OnePassStreamingAlg.runFrom_append]
    have hl₀ : s + l₀.length < n₁ := by simp at heq; omega
    rw [twoPhaseAlg_runFrom_phase1_lt hn hε0 hδ0 hδ1 hβ0 hβ1 H h s A l₀ hl₀, PMF.pure_bind]
    simp only [OnePassStreamingAlg.runFrom, PMF.bind_pure]
    have hstep_eq : s + l₀.length + 1 = n₁ := by simp at heq; omega
    simp only [twoPhaseAlg, hstep_eq, n₁, lt_irrefl, ↓reduceIte]
    congr 1; funext Z₁'
    congr 1; funext Z₂
    congr 1; funext j
    have hbit : A j + twoPhase_bitSum (H.eval h) l₀ j + (if H.eval h x j then (1 : ℤ) else 0) =
        A j + twoPhase_bitSum (H.eval h) (l₀ ++ [x]) j := by
      rw [twoPhase_bitSum_append, twoPhase_bitSum_cons, twoPhase_bitSum_nil]; ring
    simp only [hbit]; rfl

/-- **Exact Closed-Form Law of `twoPhaseAlg.intrusionJoint σ t`** over the 5 independent random
draws `(h, Z₁, Z₁', Z₂, Zout)` for EVERY length-`n` stream `σ` and EVERY intrusion step `t ≤ n`! -/
private theorem twoPhaseAlg_intrusionJoint_eq {d n : ℕ} {ε δ β : ℝ}
    (hn : 20 ≤ n) (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (H : PairwiseCollisionHash d (twoPhase_ell n δ β))
    (σ : EventStream (Fin d)) (hlen : σ.length = n) (t : ℕ) (ht : t ≤ n) :
    let ℓ := twoPhase_ell n δ β
    let n₁ := twoPhase_n1 n
    let τ := twoPhase_tau ε δ
    let K₁ := twoPhase_K1 n ε δ β
    let K₂ := twoPhase_K2 ε δ
    have hℓ : 1 ≤ ℓ := (twoPhase_ell_bounds hn hδ0 hδ1 hβ0 hβ1).1
    have hεℓ : 0 < ε / (ℓ : ℝ) := div_pos hε0 (by exact_mod_cast hℓ)
    let μ₁ := iidPMF ℓ (discLapPMF (ε / (ℓ : ℝ)) hεℓ)
    let μ₂ := discLapPMF ε hε0
    (twoPhaseAlg hn hε0 hδ0 hδ1 hβ0 hβ1 H).intrusionJoint σ t =
      H.seedPMF.bind fun h =>
        μ₁.bind fun Z₁ =>
          μ₁.bind fun Z₁' =>
            μ₂.bind fun Z₂ =>
              μ₂.map fun Zout =>
                let b : Fin ℓ → Bool := fun j =>
                  decide ((n₁ : ℤ) ≤ 2 * (clipInt K₁ (Z₁ j) + twoPhase_bitSum (H.eval h) (σ.take n₁) j +
                    clipInt K₁ (Z₁' j)))
                let st_n := twoPhase_run2 (H.eval h) b τ (clipInt K₂ Z₂, none) (σ.drop n₁)
                let Y : Option (Fin d) :=
                  if st_n.2 ≠ none ∧ (2 * τ : ℤ) ≤ st_n.1 + clipInt K₂ Zout then st_n.2 else none
                let M_t : TwoPhaseState H.Seed d ℓ :=
                  if t < n₁ then
                    TwoPhaseState.phase1 h t (fun j => clipInt K₁ (Z₁ j) + twoPhase_bitSum (H.eval h) (σ.take t) j)
                  else
                    let st_t := twoPhase_run2 (H.eval h) b τ (clipInt K₂ Z₂, none) ((σ.drop n₁).take (t - n₁))
                    TwoPhaseState.phase2 h t b st_t.1 st_t.2
                (M_t, Y) := by
  intro ℓ n₁ τ K₁ K₂ hℓ hεℓ μ₁ μ₂
  have hn₁_pos : 1 ≤ n₁ := by unfold n₁ twoPhase_n1; omega
  have hn₁_le : n₁ ≤ n := by unfold n₁ twoPhase_n1; omega
  unfold OnePassStreamingAlg.intrusionJoint OnePassStreamingAlg.stateAfter OnePassStreamingAlg.suffixOut
  change (((H.seedPMF.bind fun h => μ₁.map fun Z₁ => TwoPhaseState.phase1 h 0 (fun j => clipInt K₁ (Z₁ j))).bind
      fun s₀ => (twoPhaseAlg hn hε0 hδ0 hδ1 hβ0 hβ1 H).runFrom s₀ (σ.take t)).bind
      fun s => (((twoPhaseAlg hn hε0 hδ0 hδ1 hβ0 hβ1 H).runFrom s (σ.drop t)).bind
        (twoPhaseAlg hn hε0 hδ0 hδ1 hβ0 hβ1 H).out).map (fun y => (s, y))) = _
  rw [PMF.bind_bind, PMF.bind_bind]
  congr 1; funext h
  rw [PMF.bind_map]
  congr 1; funext Z₁
  dsimp only [Function.comp_apply]
  by_cases ht1 : t < n₁
  · -- Case `t < n₁`: `stateAfter (σ.take t)` stays in `phase1` deterministically, then `σ.drop t`
    -- splits as `(σ.drop t).take (n₁ - t) ++ σ.drop n₁`!
    have hlt_len : 0 + (σ.take t).length < n₁ := by simp [hlen]; omega
    rw [twoPhaseAlg_runFrom_phase1_lt hn hε0 hδ0 hδ1 hβ0 hβ1 H h 0 _ (σ.take t) hlt_len, PMF.pure_bind]
    have htake_len : (σ.take t).length = t := by simp [hlen]; omega
    have hsplit : σ.drop t = (σ.drop t).take (n₁ - t) ++ σ.drop n₁ := by
      have h1 := (List.take_append_drop (n₁ - t) (σ.drop t)).symm
      rw [List.drop_drop, Nat.add_sub_of_le (le_of_lt ht1)] at h1
      exact h1
    rw [hsplit, OnePassStreamingAlg.runFrom_append]
    have hmid_pos : 1 ≤ ((σ.drop t).take (n₁ - t)).length := by simp [hlen]; omega
    have hmid_eq : (0 + (σ.take t).length) + ((σ.drop t).take (n₁ - t)).length = n₁ := by
      simp [hlen]; omega
    rw [twoPhaseAlg_runFrom_phase1_eq hn hε0 hδ0 hδ1 hβ0 hβ1 H h _ _ _ hmid_pos hmid_eq]
    rw [PMF.bind_bind, PMF.bind_bind, PMF.map_bind]
    congr 1; funext Z₁'
    rw [PMF.bind_map, PMF.map_bind]
    congr 1; funext Z₂
    dsimp only [Function.comp_apply]
    rw [twoPhaseAlg_runFrom_phase2, PMF.pure_bind]
    change (μ₂.map _).map _ = _
    rw [PMF.map_comp]
    congr 1; funext Zout
    have htake_comb : σ.take t ++ (σ.drop t).take (n₁ - t) = σ.take n₁ := by
      have h1 : σ.take t ++ (σ.drop t).take (n₁ - t) ++ σ.drop n₁ = σ.take n₁ ++ σ.drop n₁ := by
        rw [List.append_assoc, ← hsplit, List.take_append_drop, List.take_append_drop]
      exact List.append_cancel_right h1
    have hbit_eq :
        (fun j : Fin ℓ => decide ((n₁ : ℤ) ≤ 2 * (clipInt K₁ (Z₁ j) + twoPhase_bitSum (H.eval h) (σ.take t) j +
          twoPhase_bitSum (H.eval h) ((σ.drop t).take (n₁ - t)) j + clipInt K₁ (Z₁' j)))) =
        (fun j : Fin ℓ => decide ((n₁ : ℤ) ≤ 2 * (clipInt K₁ (Z₁ j) + twoPhase_bitSum (H.eval h) (σ.take n₁) j +
          clipInt K₁ (Z₁' j)))) := by
      funext j
      have hb := twoPhase_bitSum_append (H.eval h) (σ.take t) ((σ.drop t).take (n₁ - t)) j
      rw [htake_comb] at hb
      have hadd : clipInt K₁ (Z₁ j) + twoPhase_bitSum (H.eval h) (σ.take t) j +
          twoPhase_bitSum (H.eval h) ((σ.drop t).take (n₁ - t)) j =
          clipInt K₁ (Z₁ j) + twoPhase_bitSum (H.eval h) (σ.take n₁) j := by linarith
      rw [hadd]
    dsimp only [ℓ, n₁, τ, K₁, K₂] at ht1 hbit_eq ⊢
    simp only [ht1, ↓reduceIte, zero_add, htake_len, hbit_eq, Function.comp_apply]
  · -- Case `n₁ ≤ t ≤ n`: `σ.take t = σ.take n₁ ++ (σ.drop n₁).take (t - n₁)`!
    have hsplit1 : σ.take t = σ.take n₁ ++ (σ.drop n₁).take (t - n₁) := by
      have h1 : σ.take t = (σ.take t).take n₁ ++ (σ.take t).drop n₁ := (List.take_append_drop n₁ _).symm
      rw [List.take_take, min_eq_left (by omega)] at h1
      rw [List.drop_take] at h1
      exact h1
    rw [hsplit1, OnePassStreamingAlg.runFrom_append]
    have hlen1 : 0 + (σ.take n₁).length = n₁ := by simp [hlen]; omega
    have hpos1 : 1 ≤ (σ.take n₁).length := by simp [hlen]; omega
    rw [twoPhaseAlg_runFrom_phase1_eq hn hε0 hδ0 hδ1 hβ0 hβ1 H h 0 _ (σ.take n₁) hpos1 hlen1]
    rw [PMF.bind_bind, PMF.bind_bind]
    congr 1; funext Z₁'
    rw [PMF.bind_map]
    congr 1; funext Z₂
    dsimp only [Function.comp_apply]
    rw [twoPhaseAlg_runFrom_phase2, PMF.pure_bind]
    rw [twoPhaseAlg_runFrom_phase2, PMF.pure_bind]
    change (μ₂.map _).map _ = _
    rw [PMF.map_comp]
    congr 1; funext Zout
    have hstep_t : n₁ + ((σ.drop n₁).take (t - n₁)).length = t := by simp [hlen]; omega
    have hcomb2 : (σ.drop n₁).take (t - n₁) ++ σ.drop t = σ.drop n₁ := by
      have h1 := List.take_append_drop (t - n₁) (σ.drop n₁)
      rw [List.drop_drop, Nat.add_sub_of_le (by omega)] at h1
      exact h1
    dsimp only [ℓ, n₁, τ, K₁, K₂] at ht1 hstep_t ⊢
    simp only [ht1, ↓reduceIte, hstep_t, Function.comp_apply]
    have hrun2_eq :
        twoPhase_run2 (H.eval h)
          (fun j => decide ((twoPhase_n1 n : ℤ) ≤ 2 * (clipInt (twoPhase_K1 n ε δ β) (Z₁ j) + twoPhase_bitSum (H.eval h) (σ.take (twoPhase_n1 n)) j +
            clipInt (twoPhase_K1 n ε δ β) (Z₁' j)))) (twoPhase_tau ε δ)
          (twoPhase_run2 (H.eval h)
            (fun j => decide ((twoPhase_n1 n : ℤ) ≤ 2 * (clipInt (twoPhase_K1 n ε δ β) (Z₁ j) + twoPhase_bitSum (H.eval h) (σ.take (twoPhase_n1 n)) j +
              clipInt (twoPhase_K1 n ε δ β) (Z₁' j)))) (twoPhase_tau ε δ) (clipInt (twoPhase_K2 ε δ) Z₂, none) ((σ.drop (twoPhase_n1 n)).take (t - twoPhase_n1 n)))
          (σ.drop t) =
        twoPhase_run2 (H.eval h)
          (fun j => decide ((twoPhase_n1 n : ℤ) ≤ 2 * (clipInt (twoPhase_K1 n ε δ β) (Z₁ j) + twoPhase_bitSum (H.eval h) (σ.take (twoPhase_n1 n)) j +
            clipInt (twoPhase_K1 n ε δ β) (Z₁' j)))) (twoPhase_tau ε δ) (clipInt (twoPhase_K2 ε δ) Z₂, none) (σ.drop (twoPhase_n1 n)) := by
      rw [← twoPhase_run2_append, hcomb2]
    rw [hrun2_eq]

/-- Helper: 1D Discrete Laplace shift ratio for `|a - a'| ≤ 1`:
`Pr[a + Z = y] ≤ e^ε * Pr[a' + Z = y]` for `Z ~ DLap(e^{-ε})`. -/
private lemma discLap_scalar_shift_ratio {ε : ℝ} (hε : 0 < ε) (a a' : ℤ) (hdiff : |a - a'| ≤ 1)
    (y : ℤ) :
    ((discLapPMF ε hε).map (fun z => a + z)) y ≤
      ENNReal.ofReal (Real.exp ε) * ((discLapPMF ε hε).map (fun z => a' + z)) y := by
  rw [PMF.map_apply, PMF.map_apply, tsum_eq_single (y - a), tsum_eq_single (y - a')]
  · have ha : y = a + (y - a) := by ring
    have ha' : y = a' + (y - a') := by ring
    simp only [← ha, ← ha', ↓reduceIte, discLapPMF_apply]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold discLapWeight
    push_cast
    have hc : 0 ≤ (1 - Real.exp (-ε)) / (1 + Real.exp (-ε)) := by
      apply div_nonneg
      · linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hε)]
      · linarith [Real.exp_pos (-ε)]
    have htri : |y - a'| - |y - a| ≤ 1 := by
      have h1 : |y - a'| ≤ |y - a| + |a - a'| := by
        have : y - a' = (y - a) + (a - a') := by ring
        rw [this]; exact abs_add_le _ _
      omega
    have htriR : (|y - a'| : ℝ) - (|y - a| : ℝ) ≤ 1 := by exact_mod_cast htri
    calc
      (1 - Real.exp (-ε)) / (1 + Real.exp (-ε)) * Real.exp (-ε * (|y - a| : ℝ))
        ≤ (1 - Real.exp (-ε)) / (1 + Real.exp (-ε)) *
            (Real.exp ε * Real.exp (-ε * (|y - a'| : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ hc
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by nlinarith)
      _ = Real.exp ε * ((1 - Real.exp (-ε)) / (1 + Real.exp (-ε)) *
            Real.exp (-ε * (|y - a'| : ℝ))) := by ring
  · intro z hz; have : y ≠ a' + z := by omega
    simp [this]
  · intro z hz; have : y ≠ a + z := by omega
    simp [this]

/-- Helper: pointwise PureDP for a deterministic post-processing of a shifted PMF. -/
private lemma pureDP_pointwise_map {α β : Type*} (p₁ p₂ : PMF α) (f : α → β) {ε : ℝ}
    (hp : ∀ a : α, p₁ a ≤ ENNReal.ofReal (Real.exp ε) * p₂ a) (b : β) :
    (p₁.map f) b ≤ ENNReal.ofReal (Real.exp ε) * (p₂.map f) b := by
  rw [PMF.map_apply, PMF.map_apply, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun a => ?_
  by_cases h : b = f a <;> simp [h, hp a]

/-- Helper: pointwise PureDP for independent product `p₁.bind (fun a => (q₁ a).map ...)` when
first component is identical and second component is `(ε, 0)`-DP! -/
private lemma pureDP_pointwise_bind_right {α β : Type*} (p : PMF α) (q₁ q₂ : α → PMF β) {ε : ℝ}
    (hq : ∀ a b, q₁ a b ≤ ENNReal.ofReal (Real.exp ε) * q₂ a b) (b : β) :
    (p.bind q₁) b ≤ ENNReal.ofReal (Real.exp ε) * (p.bind q₂) b := by
  rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun a => ?_
  calc
    p a * q₁ a b ≤ p a * (ENNReal.ofReal (Real.exp ε) * q₂ a b) := by gcongr; exact hq a b
    _ = ENNReal.ofReal (Real.exp ε) * (p a * q₂ a b) := by ring

/-- Helper: pointwise PureDP for `p₁.bind q` vs `p₂.bind q` when first component is `(ε, 0)`-DP! -/
private lemma pureDP_pointwise_bind_left {α β : Type*} (p₁ p₂ : PMF α) (q : α → PMF β) {ε : ℝ}
    (hp : ∀ a, p₁ a ≤ ENNReal.ofReal (Real.exp ε) * p₂ a) (b : β) :
    (p₁.bind q) b ≤ ENNReal.ofReal (Real.exp ε) * (p₂.bind q) b := by
  rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun a => ?_
  calc
    p₁ a * q a b ≤ (ENNReal.ofReal (Real.exp ε) * p₂ a) * q a b := by gcongr; exact hp a
    _ = ENNReal.ofReal (Real.exp ε) * (p₂ a * q a b) := by ring

/-- **Theorem D.2(a) / `thm:app-2phase` (1-Intrusion `(ε, δ)`-Pan-Privacy for any admissible
`PairwiseCollisionHash`)**: the explicit two-phase hash-signature streaming algorithm `twoPhaseAlg`
satisfies genuine 1-intrusion `(ε, δ)`-pan-privacy (`PanPrivateFixed`, joint privacy of
`(M_t(σ), Y(σ))`, with discrete `⊤` σ-algebras) on ALL length-`n` streams under event-level
substitution adjacency `EventSubstAdj`, covering BOTH Case 1 (`s* < n₁`) and Case 2 (`s* ≥ n₁`).
See `theoremD2_endToEnd` for the unconditional small-seed instantiation with `affineGF2Hash`. -/
theorem twoPhaseAlg_panPrivate {d n : ℕ} {ε δ β : ℝ}
    (hn : 20 ≤ n) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (H : PairwiseCollisionHash d (twoPhase_ell n δ β)) :
    let _ : MeasurableSpace (TwoPhaseState H.Seed d (twoPhase_ell n δ β)) := ⊤
    let _ : MeasurableSpace (Option (Fin d)) := ⊤
    PanPrivateFixed (twoPhaseAlg hn hε0 hδ0 hδ1 hβ0 hβ1 H) n ε δ := by
  classical
  intro _ _
  have _ : DiscreteMeasurableSpace (TwoPhaseState H.Seed d (twoPhase_ell n δ β)) := ⟨fun _ => trivial⟩
  have _ : DiscreteMeasurableSpace (Option (Fin d)) := ⟨fun _ => trivial⟩
  have _ : DiscreteMeasurableSpace (TwoPhaseState H.Seed d (twoPhase_ell n δ β) × Option (Fin d)) := by
    refine ⟨fun s => ?_⟩
    have hs : s = ⋃ b : Option (Fin d), {a | (a, b) ∈ s} ×ˢ ({b} : Set (Option (Fin d))) := by
      ext ⟨a, b⟩; simp
    rw [hs]
    exact MeasurableSet.iUnion fun b =>
      MeasurableSet.prod MeasurableSet.of_discrete MeasurableSet.of_discrete
  let _ : MeasurableSpace H.Seed := ⊤
  have _ : DiscreteMeasurableSpace H.Seed := ⟨fun _ => trivial⟩
  let ℓ := twoPhase_ell n δ β
  let n₁ := twoPhase_n1 n
  let τ := twoPhase_tau ε δ
  let K₁ := twoPhase_K1 n ε δ β
  let K₂ := twoPhase_K2 ε δ
  have hℓ : 1 ≤ ℓ := (twoPhase_ell_bounds hn hδ0 hδ1 hβ0 hβ1).1
  have hεℓ : 0 < ε / (ℓ : ℝ) := div_pos hε0 (by exact_mod_cast hℓ)
  let μ₁ := iidPMF ℓ (discLapPMF (ε / (ℓ : ℝ)) hεℓ)
  let μ₂ := discLapPMF ε hε0
  have hexp_le_e : Real.exp ε ≤ Real.exp 1 := Real.exp_le_exp.mpr hε1
  have he_lt : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  intro tFin
  set t : ℕ := tFin.1
  have ht : t ≤ n := Nat.lt_succ_iff.mp tFin.2
  refine ⟨fun _ => inferInstance, hε0.le, hδ0.le, ?_⟩
  rintro v v' hham E _hE
  set σ : EventStream (Fin d) := List.ofFn v
  set σ' : EventStream (Fin d) := List.ofFn v'
  have hσ : σ.length = n := List.length_ofFn
  have hσ' : σ'.length = n := List.length_ofFn
  have hadj : EventSubstAdj σ σ' := by
    refine ⟨by rw [hσ, hσ'], ?_⟩
    by_cases h0 : (Finset.univ.filter fun i : Fin n => v i ≠ v' i).Nonempty
    · rcases h0 with ⟨j₀, hj₀⟩
      refine ⟨j₀.1, fun i hi => ?_⟩
      by_cases hlt : i < n
      · simp only [σ, σ', List.getElem?_ofFn, hlt, ↓reduceDIte]
        congr 1
        by_contra hne
        have hcard : 2 ≤ (Finset.univ.filter fun k : Fin n => v k ≠ v' k).card := by
          have hsub : ({j₀, ⟨i, hlt⟩} : Finset (Fin n)) ⊆ Finset.univ.filter fun k : Fin n => v k ≠ v' k := by
            intro k hk
            simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            rcases hk with rfl | rfl
            · exact hj₀
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
          have hne_fin : j₀ ≠ ⟨i, hlt⟩ := fun h => hi (congrArg Fin.val h).symm
          calc
            2 = ({j₀, ⟨i, hlt⟩} : Finset (Fin n)).card := by rw [Finset.card_pair hne_fin]
            _ ≤ (Finset.univ.filter fun k : Fin n => v k ≠ v' k).card := Finset.card_le_card hsub
        have hhd : (Finset.univ.filter fun k : Fin n => v k ≠ v' k).card ≤ 1 := hham
        omega
      · simp only [σ, σ', List.getElem?_ofFn, hlt, ↓reduceDIte]
    · refine ⟨0, fun i _ => ?_⟩
      by_cases hlt : i < n
      · simp only [σ, σ', List.getElem?_ofFn, hlt, ↓reduceDIte]
        congr 1
        by_contra hne
        exact h0 ⟨⟨i, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
      · simp only [σ, σ', List.getElem?_ofFn, hlt, ↓reduceDIte]
  -- Express both joint distributions via `twoPhaseAlg_intrusionJoint_eq`!
  dsimp only
  change ((twoPhaseAlg hn hε0 hδ0 hδ1 hβ0 hβ1 H).intrusionJoint σ t).toMeasure E ≤
    ENNReal.ofReal (Real.exp ε) *
      ((twoPhaseAlg hn hε0 hδ0 hδ1 hβ0 hβ1 H).intrusionJoint σ' t).toMeasure E + ENNReal.ofReal δ
  rw [twoPhaseAlg_intrusionJoint_eq hn hε0 hδ0 hδ1 hβ0 hβ1 H σ hσ t ht,
      twoPhaseAlg_intrusionJoint_eq hn hε0 hδ0 hδ1 hβ0 hβ1 H σ' hσ' t ht]
  -- Split on whether `σ = σ'` or `σ = pre ++ x₁ :: suf`, `σ' = pre ++ x₂ :: suf` at `s* = pre.length`!
  rcases eventSubstAdj_exists_split hadj with hEq | ⟨pre, suf, x₁, x₂, hσ_eq, hσ'_eq, _hne⟩
  · rw [hEq]
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp ε) := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hε0.le)
    calc
      _ = 1 * _ := (one_mul _).symm
      _ ≤ ENNReal.ofReal (Real.exp ε) * _ := by gcongr
      _ ≤ ENNReal.ofReal (Real.exp ε) * _ + ENNReal.ofReal δ := le_self_add
  · set sStar := pre.length
    have hsStar_lt : sStar < n := by
      have : σ.length = pre.length + 1 + suf.length := by rw [hσ_eq]; simp; omega
      omega
    -- Helper: lift any per-`h` bound `P₁ h E ≤ e^ε P₂ h E + γ` to `H.seedPMF.bind P₁`!
    by_cases hcase : sStar < n₁
    · -- **CASE 1: difference in Phase 1 (`s* < n₁`), so `σ.drop n₁ = σ'.drop n₁`!**
      have hdrop_n1 : σ.drop n₁ = σ'.drop n₁ := by
        rw [hσ_eq, hσ'_eq, List.drop_append, List.drop_append,
            List.drop_eq_nil_of_le (show pre.length ≤ n₁ by omega),
            List.nil_append, List.nil_append]
        have hsub : n₁ - pre.length = (n₁ - pre.length - 1) + 1 := by omega
        rw [hsub, List.drop_succ_cons, List.drop_succ_cons]
      -- For EVERY fixed `h : H.Seed`, apply `approxDP_of_coupling` over `μ11 := (Z₁, Z₁')` on `¬ E₁`!
      let μ11 : PMF ((Fin ℓ → ℤ) × (Fin ℓ → ℤ)) := μ₁.bind fun Z₁ => μ₁.map fun Z₁' => (Z₁, Z₁')
      have hμ11_apply : ∀ p : (Fin ℓ → ℤ) × (Fin ℓ → ℤ), μ11 p = μ₁ p.1 * μ₁ p.2 := by
        rintro ⟨z₁, z₂⟩
        dsimp only [μ11]
        rw [PMF.bind_apply, tsum_eq_single z₁]
        · rw [PMF.map_apply, tsum_eq_single z₂]
          · simp
          · intro w hw; simp [hw.symm]
        · intro w hw
          have h0 : (μ₁.map fun Z₁' => (w, Z₁')) (z₁, z₂) = 0 := by
            rw [PMF.map_apply]
            refine tsum_eq_zero_iff.mpr fun z => ?_
            have : (z₁, z₂) ≠ (w, z) := fun h => hw (Prod.mk.inj h).1.symm
            simp [this]
          rw [h0, mul_zero]
      have hper_h : ∀ h : H.Seed,
          (μ₁.bind fun Z₁ => μ₁.bind fun Z₁' => μ₂.bind fun Z₂ => μ₂.map fun Zout =>
              let b : Fin ℓ → Bool := fun j => decide ((n₁ : ℤ) ≤ 2 * (clipInt K₁ (Z₁ j) +
                twoPhase_bitSum (H.eval h) (σ.take n₁) j + clipInt K₁ (Z₁' j)))
              let st_n := twoPhase_run2 (H.eval h) b τ (clipInt K₂ Z₂, none) (σ.drop n₁)
              let Y : Option (Fin d) := if st_n.2 ≠ none ∧ (2 * τ : ℤ) ≤ st_n.1 + clipInt K₂ Zout then st_n.2 else none
              let M_t : TwoPhaseState H.Seed d ℓ :=
                if t < n₁ then TwoPhaseState.phase1 h t (fun j => clipInt K₁ (Z₁ j) + twoPhase_bitSum (H.eval h) (σ.take t) j)
                else let st_t := twoPhase_run2 (H.eval h) b τ (clipInt K₂ Z₂, none) ((σ.drop n₁).take (t - n₁))
                     TwoPhaseState.phase2 h t b st_t.1 st_t.2
              (M_t, Y)).toMeasure E ≤
          ENNReal.ofReal (Real.exp ε) *
            (μ₁.bind fun Z₁ => μ₁.bind fun Z₁' => μ₂.bind fun Z₂ => μ₂.map fun Zout =>
              let b : Fin ℓ → Bool := fun j => decide ((n₁ : ℤ) ≤ 2 * (clipInt K₁ (Z₁ j) +
                twoPhase_bitSum (H.eval h) (σ'.take n₁) j + clipInt K₁ (Z₁' j)))
              let st_n := twoPhase_run2 (H.eval h) b τ (clipInt K₂ Z₂, none) (σ'.drop n₁)
              let Y : Option (Fin d) := if st_n.2 ≠ none ∧ (2 * τ : ℤ) ≤ st_n.1 + clipInt K₂ Zout then st_n.2 else none
              let M_t : TwoPhaseState H.Seed d ℓ :=
                if t < n₁ then TwoPhaseState.phase1 h t (fun j => clipInt K₁ (Z₁ j) + twoPhase_bitSum (H.eval h) (σ'.take t) j)
                else let st_t := twoPhase_run2 (H.eval h) b τ (clipInt K₂ Z₂, none) ((σ'.drop n₁).take (t - n₁))
                     TwoPhaseState.phase2 h t b st_t.1 st_t.2
              (M_t, Y)).toMeasure E +
            ENNReal.ofReal ((1 + Real.exp ε) * (twoPhase_δ0 δ / 2)) := by
        intro h
        -- Define real and unclamped kernels on `p = (Z₁, Z₁')`!
        let fReal (s : EventStream (Fin d)) (p : (Fin ℓ → ℤ) × (Fin ℓ → ℤ)) :
            PMF (TwoPhaseState H.Seed d ℓ × Option (Fin d)) :=
          μ₂.bind fun Z₂ => μ₂.map fun Zout =>
            let b : Fin ℓ → Bool := fun j => decide ((n₁ : ℤ) ≤ 2 * (clipInt K₁ (p.1 j) +
              twoPhase_bitSum (H.eval h) (s.take n₁) j + clipInt K₁ (p.2 j)))
            let st_n := twoPhase_run2 (H.eval h) b τ (clipInt K₂ Z₂, none) (s.drop n₁)
            let Y : Option (Fin d) := if st_n.2 ≠ none ∧ (2 * τ : ℤ) ≤ st_n.1 + clipInt K₂ Zout then st_n.2 else none
            let M_t : TwoPhaseState H.Seed d ℓ :=
              if t < n₁ then TwoPhaseState.phase1 h t (fun j => clipInt K₁ (p.1 j) + twoPhase_bitSum (H.eval h) (s.take t) j)
              else let st_t := twoPhase_run2 (H.eval h) b τ (clipInt K₂ Z₂, none) ((s.drop n₁).take (t - n₁))
                   TwoPhaseState.phase2 h t b st_t.1 st_t.2
            (M_t, Y)
        let fIdeal (s : EventStream (Fin d)) (p : (Fin ℓ → ℤ) × (Fin ℓ → ℤ)) :
            PMF (TwoPhaseState H.Seed d ℓ × Option (Fin d)) :=
          μ₂.bind fun Z₂ => μ₂.map fun Zout =>
            let b : Fin ℓ → Bool := fun j => decide ((n₁ : ℤ) ≤ 2 * (p.1 j +
              twoPhase_bitSum (H.eval h) (s.take n₁) j + p.2 j))
            let st_n := twoPhase_run2 (H.eval h) b τ (clipInt K₂ Z₂, none) (σ.drop n₁)
            let Y : Option (Fin d) := if st_n.2 ≠ none ∧ (2 * τ : ℤ) ≤ st_n.1 + clipInt K₂ Zout then st_n.2 else none
            let M_t : TwoPhaseState H.Seed d ℓ :=
              if t < n₁ then TwoPhaseState.phase1 h t (fun j => p.1 j + twoPhase_bitSum (H.eval h) (s.take t) j)
              else let st_t := twoPhase_run2 (H.eval h) b τ (clipInt K₂ Z₂, none) ((σ.drop n₁).take (t - n₁))
                   TwoPhaseState.phase2 h t b st_t.1 st_t.2
            (M_t, Y)
        have hbind_eq : ∀ s : EventStream (Fin d),
            (μ₁.bind fun Z₁ => μ₁.bind fun Z₁' => fReal s (Z₁, Z₁')) = μ11.bind (fReal s) := by
          intro s; dsimp only [μ11]; rw [PMF.bind_bind]; congr 1; funext Z₁; rw [PMF.bind_map]; rfl
        change (μ₁.bind fun Z₁ => μ₁.bind fun Z₁' => fReal σ (Z₁, Z₁')).toMeasure E ≤
          ENNReal.ofReal (Real.exp ε) *
            (μ₁.bind fun Z₁ => μ₁.bind fun Z₁' => fReal σ' (Z₁, Z₁')).toMeasure E + _
        rw [hbind_eq σ, hbind_eq σ']
        let G₁ : Set ((Fin ℓ → ℤ) × (Fin ℓ → ℤ)) :=
          {p | ∀ j : Fin ℓ, |p.1 j| ≤ (K₁ : ℤ) ∧ |p.2 j| ≤ (K₁ : ℤ)}
        have hbad₁ : ∑' p : (Fin ℓ → ℤ) × (Fin ℓ → ℤ), (if p ∈ G₁ then 0 else μ11 p) ≤
            ENNReal.ofReal (twoPhase_δ0 δ / 2) := by
          simp_rw [hμ11_apply]
          exact twoPhase_E1_tail_bound hn hε0 hε1 hδ0 hδ1 hβ0 hβ1
        have hagree₁ : ∀ p ∈ G₁, fReal σ p = fIdeal σ p ∧ fReal σ' p = fIdeal σ' p := by
          intro p hp
          have hc1 : ∀ j, clipInt K₁ (p.1 j) = p.1 j := fun j => clipInt_eq_of_abs_le (hp j).1
          have hc2 : ∀ j, clipInt K₁ (p.2 j) = p.2 j := fun j => clipInt_eq_of_abs_le (hp j).2
          constructor
          · dsimp only [fReal, fIdeal]; simp_rw [hc1, hc2]
          · dsimp only [fReal, fIdeal]; simp_rw [hc1, hc2, hdrop_n1]
        -- Now prove exact `(ε, 0)`-DP for `μ11.bind (fIdeal σ)` vs `μ11.bind (fIdeal σ')` across all 3 subcases!
        have hideal₁ : ∀ ω, (μ11.bind (fIdeal σ)) ω ≤
            ENNReal.ofReal (Real.exp ε) * (μ11.bind (fIdeal σ')) ω := by
          intro ω
          have htake_adj : EventSubstAdj (σ.take n₁) (σ'.take n₁) := by
            refine ⟨by simp [hσ, hσ'], sStar, fun i hi => ?_⟩
            by_cases hlt : i < n₁
            · rw [List.getElem?_take_of_lt hlt, List.getElem?_take_of_lt hlt]
              rw [hσ_eq, hσ'_eq]
              by_cases hlt' : i < pre.length
              · rw [List.getElem?_append_left hlt', List.getElem?_append_left hlt']
              · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
                have hsub : i - pre.length = (i - pre.length - 1) + 1 := by omega
                rw [hsub]; rfl
            · rw [List.getElem?_eq_none (by rw [List.length_take, hσ]; omega),
                  List.getElem?_eq_none (by rw [List.length_take, hσ']; omega)]
          have hL1_n1 : (∑ j : Fin ℓ, |twoPhase_bitSum (H.eval h) (σ.take n₁) j -
              twoPhase_bitSum (H.eval h) (σ'.take n₁) j|) ≤ (ℓ : ℤ) :=
            twoPhase_bitSum_subst_l1 (H.eval h) htake_adj
          have hbind_unfold : ∀ s : EventStream (Fin d),
              μ11.bind (fIdeal s) = μ₁.bind fun Z₁ => μ₁.bind fun Z₁' => fIdeal s (Z₁, Z₁') := by
            intro s; dsimp only [μ11]; rw [PMF.bind_bind]; congr 1; funext Z₁; rw [PMF.bind_map]; rfl
          rw [hbind_unfold σ, hbind_unfold σ']
          by_cases hts : t ≤ sStar
          · -- Subcase 1a: `t ≤ s* < n₁`: `σ.take t = σ'.take t`, so `M_t` depends only on `Z₁`;
            -- conditioned on `Z₁`, fresh `Z₁'` protects `twoPhase_bitSum (s.take n₁) + Z₁'`!
            have htake_t : σ.take t = σ'.take t := by
              rw [hσ_eq, hσ'_eq, List.take_append_of_le_length hts, List.take_append_of_le_length hts]
            refine pureDP_pointwise_bind_right μ₁ _ _ (fun Z₁ bω => ?_) ω
            -- Express inner `μ₁.bind (fun Z₁' => fIdeal s (Z₁, Z₁'))` as `(μ₁.map (· + a)).bind post`!
            let post (v : Fin ℓ → ℤ) : PMF (TwoPhaseState H.Seed d ℓ × Option (Fin d)) :=
              μ₂.bind fun Z₂ => μ₂.map fun Zout =>
                let b : Fin ℓ → Bool := fun j => decide ((n₁ : ℤ) ≤ 2 * (Z₁ j + v j))
                let st_n := twoPhase_run2 (H.eval h) b τ (clipInt K₂ Z₂, none) (σ.drop n₁)
                let Y : Option (Fin d) := if st_n.2 ≠ none ∧ (2 * τ : ℤ) ≤ st_n.1 + clipInt K₂ Zout then st_n.2 else none
                let M_t : TwoPhaseState H.Seed d ℓ :=
                  if t < n₁ then TwoPhaseState.phase1 h t (fun j => Z₁ j + twoPhase_bitSum (H.eval h) (σ.take t) j)
                  else let st_t := twoPhase_run2 (H.eval h) b τ (clipInt K₂ Z₂, none) ((σ.drop n₁).take (t - n₁))
                       TwoPhaseState.phase2 h t b st_t.1 st_t.2
                (M_t, Y)
            have hf1 : (μ₁.bind fun Z₁' => fIdeal σ (Z₁, Z₁')) =
                (μ₁.map fun Z₁' j => twoPhase_bitSum (H.eval h) (σ.take n₁) j + Z₁' j).bind post := by
              rw [PMF.bind_map]; congr 1; funext Z₁'; dsimp only [Function.comp_apply, fIdeal, post]
              congr 1; funext Z₂; congr 1; funext Zout
              have hadd : ∀ j, Z₁ j + twoPhase_bitSum (H.eval h) (σ.take n₁) j + Z₁' j =
                  Z₁ j + (twoPhase_bitSum (H.eval h) (σ.take n₁) j + Z₁' j) := fun j => by ring
              simp_rw [hadd]
            have hf2 : (μ₁.bind fun Z₁' => fIdeal σ' (Z₁, Z₁')) =
                (μ₁.map fun Z₁' j => twoPhase_bitSum (H.eval h) (σ'.take n₁) j + Z₁' j).bind post := by
              rw [PMF.bind_map]; congr 1; funext Z₁'; dsimp only [Function.comp_apply, fIdeal, post]
              rw [htake_t]
              congr 1; funext Z₂; congr 1; funext Zout
              have hadd : ∀ j, Z₁ j + twoPhase_bitSum (H.eval h) (σ'.take n₁) j + Z₁' j =
                  Z₁ j + (twoPhase_bitSum (H.eval h) (σ'.take n₁) j + Z₁' j) := fun j => by ring
              simp_rw [hadd]
            rw [hf1, hf2]
            exact pureDP_pointwise_bind_left _ _ post
              (discLap_vec_shift_ratio hℓ hε0 _ _ hL1_n1) bω
          · by_cases ht_lt : t < n₁
            · -- Subcase 1b: `s* < t < n₁`: `σ.drop t = σ'.drop t`, so `bitSum (s.take n₁) - bitSum (s.take t)`
              -- is IDENTICAL on `σ, σ'`, and `Z₁` protects `Z₁ + bitSum (s.take t)`!
              have hrem_eq : (σ.drop t).take (n₁ - t) = (σ'.drop t).take (n₁ - t) := by
                have hdt : σ.drop t = σ'.drop t := by
                  rw [hσ_eq, hσ'_eq, List.drop_append, List.drop_append,
                      List.drop_eq_nil_of_le (show pre.length ≤ t by omega),
                      List.nil_append, List.nil_append]
                  have hsub : t - pre.length = (t - pre.length - 1) + 1 := by omega
                  rw [hsub, List.drop_succ_cons, List.drop_succ_cons]
                rw [hdt]
              have htake_t_adj : EventSubstAdj (σ.take t) (σ'.take t) := by
                refine ⟨by simp [hσ, hσ'], sStar, fun i hi => ?_⟩
                by_cases hlt : i < t
                · rw [List.getElem?_take_of_lt hlt, List.getElem?_take_of_lt hlt]
                  rw [hσ_eq, hσ'_eq]
                  by_cases hlt' : i < pre.length
                  · rw [List.getElem?_append_left hlt', List.getElem?_append_left hlt']
                  · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
                    have hsub : i - pre.length = (i - pre.length - 1) + 1 := by omega
                    rw [hsub]; rfl
                · rw [List.getElem?_eq_none (by rw [List.length_take, hσ]; omega),
                      List.getElem?_eq_none (by rw [List.length_take, hσ']; omega)]
              have hL1_t : (∑ j : Fin ℓ, |twoPhase_bitSum (H.eval h) (σ.take t) j -
                  twoPhase_bitSum (H.eval h) (σ'.take t) j|) ≤ (ℓ : ℤ) :=
                twoPhase_bitSum_subst_l1 (H.eval h) htake_t_adj
              let remSum : Fin ℓ → ℤ := twoPhase_bitSum (H.eval h) ((σ.drop t).take (n₁ - t))
              have hsplit_sum : ∀ s : EventStream (Fin d), s.length = n →
                  (s.drop t).take (n₁ - t) = (σ.drop t).take (n₁ - t) →
                  ∀ j, twoPhase_bitSum (H.eval h) (s.take n₁) j =
                    twoPhase_bitSum (H.eval h) (s.take t) j + remSum j := by
                intro s _ hrm j
                have hcomb : s.take t ++ (s.drop t).take (n₁ - t) = s.take n₁ := by
                  have h1 : s.take t ++ (s.drop t).take (n₁ - t) ++ s.drop n₁ = s.take n₁ ++ s.drop n₁ := by
                    have hsp : s.drop t = (s.drop t).take (n₁ - t) ++ s.drop n₁ := by
                      have := (List.take_append_drop (n₁ - t) (s.drop t)).symm
                      rwa [List.drop_drop, Nat.add_sub_of_le (le_of_lt ht_lt)] at this
                    rw [List.append_assoc, ← hsp, List.take_append_drop, List.take_append_drop]
                  exact List.append_cancel_right h1
                rw [← hcomb, twoPhase_bitSum_append, hrm]
              let post (v : Fin ℓ → ℤ) : PMF (TwoPhaseState H.Seed d ℓ × Option (Fin d)) :=
                μ₁.bind fun Z₁' => μ₂.bind fun Z₂ => μ₂.map fun Zout =>
                  let b : Fin ℓ → Bool := fun j => decide ((n₁ : ℤ) ≤ 2 * (v j + remSum j + Z₁' j))
                  let st_n := twoPhase_run2 (H.eval h) b τ (clipInt K₂ Z₂, none) (σ.drop n₁)
                  let Y : Option (Fin d) := if st_n.2 ≠ none ∧ (2 * τ : ℤ) ≤ st_n.1 + clipInt K₂ Zout then st_n.2 else none
                  (TwoPhaseState.phase1 h t v, Y)
              have hf1 : (μ₁.bind fun Z₁ => μ₁.bind fun Z₁' => fIdeal σ (Z₁, Z₁')) =
                  (μ₁.map fun Z₁ j => twoPhase_bitSum (H.eval h) (σ.take t) j + Z₁ j).bind post := by
                rw [PMF.bind_map]; congr 1; funext Z₁; dsimp only [Function.comp_apply, fIdeal, post]
                congr 1; funext Z₁'; congr 1; funext Z₂; congr 1; funext Zout
                have hadd : ∀ j, Z₁ j + twoPhase_bitSum (H.eval h) (σ.take t) j =
                    twoPhase_bitSum (H.eval h) (σ.take t) j + Z₁ j := fun j => by ring
                have hadd2 : ∀ j, Z₁ j + twoPhase_bitSum (H.eval h) (σ.take n₁) j + Z₁' j =
                    twoPhase_bitSum (H.eval h) (σ.take t) j + Z₁ j + remSum j + Z₁' j := fun j => by
                  rw [hsplit_sum σ hσ rfl j]; ring
                simp only [ht_lt, ↓reduceIte]; simp_rw [hadd, hadd2]; rfl
              have hf2 : (μ₁.bind fun Z₁ => μ₁.bind fun Z₁' => fIdeal σ' (Z₁, Z₁')) =
                  (μ₁.map fun Z₁ j => twoPhase_bitSum (H.eval h) (σ'.take t) j + Z₁ j).bind post := by
                rw [PMF.bind_map]; congr 1; funext Z₁; dsimp only [Function.comp_apply, fIdeal, post]
                congr 1; funext Z₁'; congr 1; funext Z₂; congr 1; funext Zout
                have hadd : ∀ j, Z₁ j + twoPhase_bitSum (H.eval h) (σ'.take t) j =
                    twoPhase_bitSum (H.eval h) (σ'.take t) j + Z₁ j := fun j => by ring
                have hadd2 : ∀ j, Z₁ j + twoPhase_bitSum (H.eval h) (σ'.take n₁) j + Z₁' j =
                    twoPhase_bitSum (H.eval h) (σ'.take t) j + Z₁ j + remSum j + Z₁' j := fun j => by
                  rw [hsplit_sum σ' hσ' hrem_eq.symm j]; ring
                simp only [ht_lt, ↓reduceIte]; simp_rw [hadd, hadd2]; rfl
              rw [hf1, hf2]
              exact pureDP_pointwise_bind_left _ _ post
                (discLap_vec_shift_ratio hℓ hε0 _ _ hL1_t) ω
            · -- Subcase 1c: `n₁ ≤ t`: BOTH `M_t` and `Y` post-process `Z₁ + bitSum (s.take n₁)`!
              let post (v : Fin ℓ → ℤ) : PMF (TwoPhaseState H.Seed d ℓ × Option (Fin d)) :=
                μ₁.bind fun Z₁' => μ₂.bind fun Z₂ => μ₂.map fun Zout =>
                  let b : Fin ℓ → Bool := fun j => decide ((n₁ : ℤ) ≤ 2 * (v j + Z₁' j))
                  let st_n := twoPhase_run2 (H.eval h) b τ (clipInt K₂ Z₂, none) (σ.drop n₁)
                  let Y : Option (Fin d) := if st_n.2 ≠ none ∧ (2 * τ : ℤ) ≤ st_n.1 + clipInt K₂ Zout then st_n.2 else none
                  let st_t := twoPhase_run2 (H.eval h) b τ (clipInt K₂ Z₂, none) ((σ.drop n₁).take (t - n₁))
                  (TwoPhaseState.phase2 h t b st_t.1 st_t.2, Y)
              have hf1 : (μ₁.bind fun Z₁ => μ₁.bind fun Z₁' => fIdeal σ (Z₁, Z₁')) =
                  (μ₁.map fun Z₁ j => twoPhase_bitSum (H.eval h) (σ.take n₁) j + Z₁ j).bind post := by
                rw [PMF.bind_map]; congr 1; funext Z₁; dsimp only [Function.comp_apply, fIdeal, post]
                congr 1; funext Z₁'; congr 1; funext Z₂; congr 1; funext Zout
                have hadd : ∀ j, Z₁ j + twoPhase_bitSum (H.eval h) (σ.take n₁) j + Z₁' j =
                    twoPhase_bitSum (H.eval h) (σ.take n₁) j + Z₁ j + Z₁' j := fun j => by ring
                simp only [ht_lt, ↓reduceIte]; simp_rw [hadd]
              have hf2 : (μ₁.bind fun Z₁ => μ₁.bind fun Z₁' => fIdeal σ' (Z₁, Z₁')) =
                  (μ₁.map fun Z₁ j => twoPhase_bitSum (H.eval h) (σ'.take n₁) j + Z₁ j).bind post := by
                rw [PMF.bind_map]; congr 1; funext Z₁; dsimp only [Function.comp_apply, fIdeal, post]
                congr 1; funext Z₁'; congr 1; funext Z₂; congr 1; funext Zout
                have hadd : ∀ j, Z₁ j + twoPhase_bitSum (H.eval h) (σ'.take n₁) j + Z₁' j =
                    twoPhase_bitSum (H.eval h) (σ'.take n₁) j + Z₁ j + Z₁' j := fun j => by ring
                simp only [ht_lt, ↓reduceIte]; simp_rw [hadd]
              rw [hf1, hf2]
              exact pureDP_pointwise_bind_left _ _ post
                (discLap_vec_shift_ratio hℓ hε0 _ _ hL1_n1) ω
        exact approxDP_of_coupling μ11 (fReal σ) (fReal σ') (fIdeal σ) (fIdeal σ') G₁ hε0.le
          (by unfold twoPhase_δ0; positivity) hbad₁ hagree₁ hideal₁ E
      -- Integrate `hper_h` over `h ~ H.seedPMF`!
      rw [pmf_bind_toMeasure, pmf_bind_toMeasure,
          Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,
          Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,
          lintegral_pmf_toMeasure, lintegral_pmf_toMeasure]
      let Pσ (h : H.Seed) : ℝ≥0∞ :=
        (μ₁.bind fun Z₁ => μ₁.bind fun Z₁' => μ₂.bind fun Z₂ => μ₂.map fun Zout =>
          let b : Fin ℓ → Bool := fun j => decide ((n₁ : ℤ) ≤ 2 * (clipInt K₁ (Z₁ j) +
            twoPhase_bitSum (H.eval h) (σ.take n₁) j + clipInt K₁ (Z₁' j)))
          let st_n := twoPhase_run2 (H.eval h) b τ (clipInt K₂ Z₂, none) (σ.drop n₁)
          let Y : Option (Fin d) := if st_n.2 ≠ none ∧ (2 * τ : ℤ) ≤ st_n.1 + clipInt K₂ Zout then st_n.2 else none
          let M_t : TwoPhaseState H.Seed d ℓ :=
            if t < n₁ then TwoPhaseState.phase1 h t (fun j => clipInt K₁ (Z₁ j) + twoPhase_bitSum (H.eval h) (σ.take t) j)
            else let st_t := twoPhase_run2 (H.eval h) b τ (clipInt K₂ Z₂, none) ((σ.drop n₁).take (t - n₁))
                 TwoPhaseState.phase2 h t b st_t.1 st_t.2
          (M_t, Y)).toMeasure E
      let Pσ' (h : H.Seed) : ℝ≥0∞ :=
        (μ₁.bind fun Z₁ => μ₁.bind fun Z₁' => μ₂.bind fun Z₂ => μ₂.map fun Zout =>
          let b : Fin ℓ → Bool := fun j => decide ((n₁ : ℤ) ≤ 2 * (clipInt K₁ (Z₁ j) +
            twoPhase_bitSum (H.eval h) (σ'.take n₁) j + clipInt K₁ (Z₁' j)))
          let st_n := twoPhase_run2 (H.eval h) b τ (clipInt K₂ Z₂, none) (σ'.drop n₁)
          let Y : Option (Fin d) := if st_n.2 ≠ none ∧ (2 * τ : ℤ) ≤ st_n.1 + clipInt K₂ Zout then st_n.2 else none
          let M_t : TwoPhaseState H.Seed d ℓ :=
            if t < n₁ then TwoPhaseState.phase1 h t (fun j => clipInt K₁ (Z₁ j) + twoPhase_bitSum (H.eval h) (σ'.take t) j)
            else let st_t := twoPhase_run2 (H.eval h) b τ (clipInt K₂ Z₂, none) ((σ'.drop n₁).take (t - n₁))
                 TwoPhaseState.phase2 h t b st_t.1 st_t.2
          (M_t, Y)).toMeasure E
      change ∑' h : H.Seed, Pσ h * H.seedPMF h ≤
        ENNReal.ofReal (Real.exp ε) * (∑' h : H.Seed, Pσ' h * H.seedPMF h) + ENNReal.ofReal δ
      calc
        ∑' h : H.Seed, Pσ h * H.seedPMF h
          ≤ ∑' h : H.Seed, ((ENNReal.ofReal (Real.exp ε) * Pσ' h +
              ENNReal.ofReal ((1 + Real.exp ε) * (twoPhase_δ0 δ / 2))) * H.seedPMF h) := by
            refine tsum_le_tsum fun h => ?_
            have := hper_h h
            gcongr
        _ = ENNReal.ofReal (Real.exp ε) * (∑' h : H.Seed, Pσ' h * H.seedPMF h) +
              ENNReal.ofReal ((1 + Real.exp ε) * (twoPhase_δ0 δ / 2)) := by
            simp_rw [add_mul, mul_assoc]
            rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, H.seedPMF.tsum_coe, mul_one]
        _ ≤ ENNReal.ofReal (Real.exp ε) * (∑' h : H.Seed, Pσ' h * H.seedPMF h) + ENNReal.ofReal δ := by
            refine add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)
            unfold twoPhase_δ0
            nlinarith
    · -- **CASE 2: difference in Phase 2 (`n₁ ≤ s* < n`), so `σ.take n₁ = σ'.take n₁`!**
      have htake_n1 : σ.take n₁ = σ'.take n₁ := by
        rw [hσ_eq, hσ'_eq, List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
      have htake_lt : t < n₁ → σ.take t = σ'.take t := fun hlt => by
        rw [hσ_eq, hσ'_eq, List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
      -- On `h ∈ G_inj` (`Set.InjOn (H.eval h) ↑(σ.toFinset ∪ σ'.toFinset)`), couple `(Z₂, Zout)` on `E_good`!
      let G_inj : Set H.Seed := {h | Set.InjOn (H.eval h) (↑(σ.toFinset ∪ σ'.toFinset) : Set (Fin d))}
      let μ22 : PMF (ℤ × ℤ) := μ₂.bind fun Z₂ => μ₂.map fun Zout => (Z₂, Zout)
      have hμ22_apply : ∀ p : ℤ × ℤ, μ22 p = μ₂ p.1 * μ₂ p.2 := by
        rintro ⟨z₁, z₂⟩
        dsimp only [μ22]
        rw [PMF.bind_apply, tsum_eq_single z₁]
        · rw [PMF.map_apply, tsum_eq_single z₂]
          · simp
          · intro w hw; simp [hw.symm]
        · intro w hw
          have h0 : (μ₂.map fun Zout => (w, Zout)) (z₁, z₂) = 0 := by
            rw [PMF.map_apply]
            refine tsum_eq_zero_iff.mpr fun z => ?_
            have : (z₁, z₂) ≠ (w, z) := fun h => hw (Prod.mk.inj h).1.symm
            simp [this]
          rw [h0, mul_zero]
      have hper_good_h : ∀ h : H.Seed, h ∈ G_inj → ∀ (Z₁ Z₁' : Fin ℓ → ℤ),
          let b : Fin ℓ → Bool := fun j => decide ((n₁ : ℤ) ≤ 2 * (clipInt K₁ (Z₁ j) +
            twoPhase_bitSum (H.eval h) (σ.take n₁) j + clipInt K₁ (Z₁' j)))
          (μ₂.bind fun Z₂ => μ₂.map fun Zout =>
              let st_n := twoPhase_run2 (H.eval h) b τ (clipInt K₂ Z₂, none) (σ.drop n₁)
              let Y : Option (Fin d) := if st_n.2 ≠ none ∧ (2 * τ : ℤ) ≤ st_n.1 + clipInt K₂ Zout then st_n.2 else none
              let M_t : TwoPhaseState H.Seed d ℓ :=
                if t < n₁ then TwoPhaseState.phase1 h t (fun j => clipInt K₁ (Z₁ j) + twoPhase_bitSum (H.eval h) (σ.take t) j)
                else let st_t := twoPhase_run2 (H.eval h) b τ (clipInt K₂ Z₂, none) ((σ.drop n₁).take (t - n₁))
                     TwoPhaseState.phase2 h t b st_t.1 st_t.2
              (M_t, Y)).toMeasure E ≤
          ENNReal.ofReal (Real.exp ε) *
            (μ₂.bind fun Z₂ => μ₂.map fun Zout =>
              let st_n := twoPhase_run2 (H.eval h) b τ (clipInt K₂ Z₂, none) (σ'.drop n₁)
              let Y : Option (Fin d) := if st_n.2 ≠ none ∧ (2 * τ : ℤ) ≤ st_n.1 + clipInt K₂ Zout then st_n.2 else none
              let M_t : TwoPhaseState H.Seed d ℓ :=
                if t < n₁ then TwoPhaseState.phase1 h t (fun j => clipInt K₁ (Z₁ j) + twoPhase_bitSum (H.eval h) (σ'.take t) j)
                else let st_t := twoPhase_run2 (H.eval h) b τ (clipInt K₂ Z₂, none) ((σ'.drop n₁).take (t - n₁))
                     TwoPhaseState.phase2 h t b st_t.1 st_t.2
              (M_t, Y)).toMeasure E +
            ENNReal.ofReal ((1 + Real.exp ε) * (3 * twoPhase_δ0 δ / 2)) := by
        intro h hh Z₁ Z₁' b
        by_cases hex : ∃ uStar ∈ σ.toFinset ∪ σ'.toFinset, H.eval h uStar = b
        · rcases hex with ⟨uStar, huStar_mem, huStar_b⟩
          -- Uniqueness of `uStar` on `σ` and `σ'` from `hh : Set.InjOn (H.eval h) (σ.toFinset ∪ σ'.toFinset)`!
          have huniq_σ : ∀ x ∈ σ.drop n₁, H.eval h x = b → x = uStar := fun x hx hxb =>
            hh (Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_of_mem_drop hx)))
              huStar_mem (hxb.trans huStar_b.symm)
          have huniq_σ' : ∀ x ∈ σ'.drop n₁, H.eval h x = b → x = uStar := fun x hx hxb =>
            hh (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_of_mem_drop hx)))
              huStar_mem (hxb.trans huStar_b.symm)
          let m_t (s : EventStream (Fin d)) : ℤ := (((s.drop n₁).take (t - n₁)).count uStar : ℤ)
          let m_n (s : EventStream (Fin d)) : ℤ := ((s.drop n₁).count uStar : ℤ)
          let fReal (s : EventStream (Fin d)) (p : ℤ × ℤ) :
              PMF (TwoPhaseState H.Seed d ℓ × Option (Fin d)) :=
            PMF.pure (
              let st_n := twoPhase_run2 (H.eval h) b τ (clipInt K₂ p.1, none) (s.drop n₁)
              let Y : Option (Fin d) := if st_n.2 ≠ none ∧ (2 * τ : ℤ) ≤ st_n.1 + clipInt K₂ p.2 then st_n.2 else none
              let M_t : TwoPhaseState H.Seed d ℓ :=
                if t < n₁ then TwoPhaseState.phase1 h t (fun j => clipInt K₁ (Z₁ j) + twoPhase_bitSum (H.eval h) (s.take t) j)
                else let st_t := twoPhase_run2 (H.eval h) b τ (clipInt K₂ p.1, none) ((s.drop n₁).take (t - n₁))
                     TwoPhaseState.phase2 h t b st_t.1 st_t.2
              (M_t, Y))
          let fIdeal (s : EventStream (Fin d)) (p : ℤ × ℤ) :
              PMF (TwoPhaseState H.Seed d ℓ × Option (Fin d)) :=
            PMF.pure (
              let Y : Option (Fin d) := if (2 * τ : ℤ) ≤ p.1 + m_n s + p.2 then some uStar else none
              let M_t : TwoPhaseState H.Seed d ℓ :=
                if t < n₁ then TwoPhaseState.phase1 h t (fun j => clipInt K₁ (Z₁ j) + twoPhase_bitSum (H.eval h) (σ.take t) j)
                else TwoPhaseState.phase2 h t b (p.1 + m_t s)
                  (if (τ : ℤ) ≤ p.1 + m_t s then some uStar else none)
              (M_t, Y))
          have hbind_eq : ∀ s : EventStream (Fin d),
              (μ₂.bind fun Z₂ => μ₂.map fun Zout =>
                let st_n := twoPhase_run2 (H.eval h) b τ (clipInt K₂ Z₂, none) (s.drop n₁)
                let Y : Option (Fin d) := if st_n.2 ≠ none ∧ (2 * τ : ℤ) ≤ st_n.1 + clipInt K₂ Zout then st_n.2 else none
                let M_t : TwoPhaseState H.Seed d ℓ :=
                  if t < n₁ then TwoPhaseState.phase1 h t (fun j => clipInt K₁ (Z₁ j) + twoPhase_bitSum (H.eval h) (s.take t) j)
                  else let st_t := twoPhase_run2 (H.eval h) b τ (clipInt K₂ Z₂, none) ((s.drop n₁).take (t - n₁))
                       TwoPhaseState.phase2 h t b st_t.1 st_t.2
                (M_t, Y)) = μ22.bind (fReal s) := by
            intro s; dsimp only [μ22, fReal]
            rw [PMF.bind_bind]; congr 1; funext Z₂; rw [PMF.bind_map]; rfl
          rw [hbind_eq σ, hbind_eq σ']
          let Egood : Set (ℤ × ℤ) :=
            {p | |p.1| ≤ (K₂ : ℤ) ∧ |p.2| ≤ (K₂ : ℤ) ∧ p.1 < (τ : ℤ) ∧ p.2 < (τ : ℤ)}
          have hbad2 : ∑' p : ℤ × ℤ, (if p ∈ Egood then 0 else μ22 p) ≤
              ENNReal.ofReal (3 * twoPhase_δ0 δ / 2) := by
            simp_rw [hμ22_apply]
            exact twoPhase_Egood_tail_bound hε0 hε1 hδ0 hδ1
          have hagree2 : ∀ p ∈ Egood, fReal σ p = fIdeal σ p ∧ fReal σ' p = fIdeal σ' p := by
            intro p hp
            have hcouple : ∀ (s : EventStream (Fin d))
                (huniq : ∀ x ∈ s.drop n₁, H.eval h x = b → x = uStar)
                (htk : t < n₁ → s.take t = σ.take t),
                fReal s p = fIdeal s p := by
              intro s huniq htk
              have hsplit_s : (s.drop n₁).take (t - n₁) ++ (s.drop n₁).drop (t - n₁) = s.drop n₁ :=
                List.take_append_drop (t - n₁) (s.drop n₁)
              have hc := twoPhase_ideal_coupling_eq (H.eval h) b τ K₂ uStar huStar_b
                ((s.drop n₁).take (t - n₁)) ((s.drop n₁).drop (t - n₁))
                (by rw [hsplit_s]; exact huniq) hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
              dsimp only at hc
              rw [hsplit_s] at hc
              dsimp only [fReal, fIdeal, m_t, m_n]
              congr 1
              apply Prod.ext
              · by_cases hlt : t < n₁
                · simp [hlt, htk hlt]
                · simp [hlt, hc.1, hc.2.1]
              · exact hc.2.2
            exact ⟨hcouple σ huniq_σ (fun _ => rfl),
                   hcouple σ' huniq_σ' (fun hlt => (htake_lt hlt).symm)⟩
          -- Prove exact `(ε, 0)`-DP for `μ22.bind (fIdeal σ)` vs `μ22.bind (fIdeal σ')`!
          have hideal2 : ∀ ω, (μ22.bind (fIdeal σ)) ω ≤
              ENNReal.ofReal (Real.exp ε) * (μ22.bind (fIdeal σ')) ω := by
            intro ω
            have hbind_unfold : ∀ s : EventStream (Fin d),
                μ22.bind (fIdeal s) = μ₂.bind fun Z₂ => μ₂.bind fun Zout => fIdeal s (Z₂, Zout) := by
              intro s; dsimp only [μ22]; rw [PMF.bind_bind]; congr 1; funext Z₂; rw [PMF.bind_map]; rfl
            rw [hbind_unfold σ, hbind_unfold σ']
            -- Compute `|m_n σ - m_n σ'| ≤ 1` and compare `t` vs `sStar`!
            have hdrop_split : ∀ (x : Fin d),
                (pre ++ x :: suf).drop n₁ = pre.drop n₁ ++ x :: suf := by
              intro x; rw [List.drop_append_of_le_length (by omega)]
            have hmn_diff : |m_n σ - m_n σ'| ≤ 1 := by
              dsimp only [m_n]
              rw [hσ_eq, hσ'_eq, hdrop_split x₁, hdrop_split x₂]
              simp only [List.count_append, List.count_cons, Nat.cast_add]
              have hsub : ∀ a b c d : ℤ, (a + (b + c)) - (a + (b + d)) = c - d := fun _ _ _ _ => by ring
              rw [hsub]
              split_ifs <;> norm_num
            by_cases hts : t ≤ sStar
            · -- Subcase 2a: `t ≤ s*` (including `t < n₁`): `m_t σ = m_t σ'`, so `M_t` depends ONLY on `Z₂`!
              -- Conditioned on `Z₂`, fresh `Zout` protects `Z₂ + m_n s + Zout`!
              have hmt_eq : m_t σ = m_t σ' := by
                dsimp only [m_t]
                rw [hσ_eq, hσ'_eq, hdrop_split x₁, hdrop_split x₂]
                have hle : t - n₁ ≤ (pre.drop n₁).length := by simp; omega
                rw [List.take_append_of_le_length hle, List.take_append_of_le_length hle]
              refine pureDP_pointwise_bind_right μ₂ _ _ (fun Z₂ bω => ?_) ω
              let post (v : ℤ) : PMF (TwoPhaseState H.Seed d ℓ × Option (Fin d)) :=
                PMF.pure (
                  let M_t : TwoPhaseState H.Seed d ℓ :=
                    if t < n₁ then TwoPhaseState.phase1 h t (fun j => clipInt K₁ (Z₁ j) + twoPhase_bitSum (H.eval h) (σ.take t) j)
                    else TwoPhaseState.phase2 h t b (Z₂ + m_t σ)
                      (if (τ : ℤ) ≤ Z₂ + m_t σ then some uStar else none)
                  (M_t, if (2 * τ : ℤ) ≤ Z₂ + v then some uStar else none))
              have hf1 : (μ₂.bind fun Zout => fIdeal σ (Z₂, Zout)) =
                  (μ₂.map fun Zout => m_n σ + Zout).bind post := by
                rw [PMF.bind_map]; congr 1; funext Zout; dsimp only [Function.comp_apply, fIdeal, post]
                have hadd : Z₂ + m_n σ + Zout = Z₂ + (m_n σ + Zout) := by ring
                rw [hadd]
              have hf2 : (μ₂.bind fun Zout => fIdeal σ' (Z₂, Zout)) =
                  (μ₂.map fun Zout => m_n σ' + Zout).bind post := by
                rw [PMF.bind_map]; congr 1; funext Zout; dsimp only [Function.comp_apply, fIdeal, post]
                rw [hmt_eq]
                have hadd : Z₂ + m_n σ' + Zout = Z₂ + (m_n σ' + Zout) := by ring
                rw [hadd]
              rw [hf1, hf2]
              exact pureDP_pointwise_bind_left _ _ post
                (discLap_scalar_shift_ratio hε0 (m_n σ) (m_n σ') hmn_diff) bω
            · -- Subcase 2b: `s* < t` (so `n₁ ≤ s* < t`): `m_n - m_t` is IDENTICAL on `σ, σ'`,
              -- and `|m_t σ - m_t σ'| ≤ 1`, so `Z₂` protects `Z₂ + m_t s` and `Y` post-processes it!
              have hdt_eq : (σ.drop n₁).drop (t - n₁) = (σ'.drop n₁).drop (t - n₁) := by
                rw [List.drop_drop, List.drop_drop, Nat.add_sub_of_le (by omega),
                    hσ_eq, hσ'_eq, List.drop_append, List.drop_append,
                    List.drop_eq_nil_of_le (show pre.length ≤ t by omega),
                    List.nil_append, List.nil_append]
                have hsub : t - pre.length = (t - pre.length - 1) + 1 := by omega
                rw [hsub, List.drop_succ_cons, List.drop_succ_cons]
              let remCnt : ℤ := (((σ.drop n₁).drop (t - n₁)).count uStar : ℤ)
              have hmn_split : ∀ s : EventStream (Fin d),
                  (s.drop n₁).drop (t - n₁) = (σ.drop n₁).drop (t - n₁) →
                  m_n s = m_t s + remCnt := by
                intro s hds
                dsimp only [m_n, m_t, remCnt]
                conv_lhs => rw [← List.take_append_drop (t - n₁) (s.drop n₁)]
                rw [List.count_append, Nat.cast_add, hds]
              have hmt_diff : |m_t σ - m_t σ'| ≤ 1 := by
                have h1 := hmn_split σ rfl
                have h2 := hmn_split σ' hdt_eq.symm
                have hsub : m_t σ - m_t σ' = m_n σ - m_n σ' := by linarith
                rw [hsub]; exact hmn_diff
              have hnot_lt : ¬ t < n₁ := by omega
              let post (v : ℤ) : PMF (TwoPhaseState H.Seed d ℓ × Option (Fin d)) :=
                μ₂.map fun Zout =>
                  (TwoPhaseState.phase2 h t b v (if (τ : ℤ) ≤ v then some uStar else none),
                   if (2 * τ : ℤ) ≤ v + remCnt + Zout then some uStar else none)
              have hf1 : (μ₂.bind fun Z₂ => μ₂.bind fun Zout => fIdeal σ (Z₂, Zout)) =
                  (μ₂.map fun Z₂ => m_t σ + Z₂).bind post := by
                rw [PMF.bind_map]; congr 1; funext Z₂; dsimp only [Function.comp_apply, fIdeal, post, PMF.map]
                congr 1; funext Zout; simp only [Function.comp_apply, hnot_lt, ↓reduceIte]
                have h1 : Z₂ + m_t σ = m_t σ + Z₂ := by ring
                have h2 : Z₂ + m_n σ + Zout = m_t σ + Z₂ + remCnt + Zout := by
                  rw [hmn_split σ rfl]; ring
                rw [h1, h2]
              have hf2 : (μ₂.bind fun Z₂ => μ₂.bind fun Zout => fIdeal σ' (Z₂, Zout)) =
                  (μ₂.map fun Z₂ => m_t σ' + Z₂).bind post := by
                rw [PMF.bind_map]; congr 1; funext Z₂; dsimp only [Function.comp_apply, fIdeal, post, PMF.map]
                congr 1; funext Zout; simp only [Function.comp_apply, hnot_lt, ↓reduceIte]
                have h1 : Z₂ + m_t σ' = m_t σ' + Z₂ := by ring
                have h2 : Z₂ + m_n σ' + Zout = m_t σ' + Z₂ + remCnt + Zout := by
                  rw [hmn_split σ' hdt_eq.symm]; ring
                rw [h1, h2]
              rw [hf1, hf2]
              exact pureDP_pointwise_bind_left _ _ post
                (discLap_scalar_shift_ratio hε0 (m_t σ) (m_t σ') hmt_diff) ω
          exact approxDP_of_coupling μ22 (fReal σ) (fReal σ') (fIdeal σ) (fIdeal σ') Egood hε0.le
            (by unfold twoPhase_δ0; positivity) hbad2 hagree2 hideal2 E
        · -- No item in `σ ∪ σ'` matches `b`: Phase 2 is IDENTICAL (`(C₀, none)`) on `σ` and `σ'`!
          push Not at hex
          have hno1 : ∀ x ∈ σ.drop n₁, H.eval h x ≠ b := fun x hx =>
            hex x (Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_of_mem_drop hx)))
          have hno2 : ∀ x ∈ σ'.drop n₁, H.eval h x ≠ b := fun x hx =>
            hex x (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_of_mem_drop hx)))
          have hno1_t : ∀ x ∈ (σ.drop n₁).take (t - n₁), H.eval h x ≠ b := fun x hx =>
            hno1 x (List.mem_of_mem_take hx)
          have hno2_t : ∀ x ∈ (σ'.drop n₁).take (t - n₁), H.eval h x ≠ b := fun x hx =>
            hno2 x (List.mem_of_mem_take hx)
          have hsame :
              (μ₂.bind fun Z₂ => μ₂.map fun Zout =>
                let st_n := twoPhase_run2 (H.eval h) b τ (clipInt K₂ Z₂, none) (σ.drop n₁)
                let Y : Option (Fin d) := if st_n.2 ≠ none ∧ (2 * τ : ℤ) ≤ st_n.1 + clipInt K₂ Zout then st_n.2 else none
                let M_t : TwoPhaseState H.Seed d ℓ :=
                  if t < n₁ then TwoPhaseState.phase1 h t (fun j => clipInt K₁ (Z₁ j) + twoPhase_bitSum (H.eval h) (σ.take t) j)
                  else let st_t := twoPhase_run2 (H.eval h) b τ (clipInt K₂ Z₂, none) ((σ.drop n₁).take (t - n₁))
                       TwoPhaseState.phase2 h t b st_t.1 st_t.2
                (M_t, Y)) =
              (μ₂.bind fun Z₂ => μ₂.map fun Zout =>
                let st_n := twoPhase_run2 (H.eval h) b τ (clipInt K₂ Z₂, none) (σ'.drop n₁)
                let Y : Option (Fin d) := if st_n.2 ≠ none ∧ (2 * τ : ℤ) ≤ st_n.1 + clipInt K₂ Zout then st_n.2 else none
                let M_t : TwoPhaseState H.Seed d ℓ :=
                  if t < n₁ then TwoPhaseState.phase1 h t (fun j => clipInt K₁ (Z₁ j) + twoPhase_bitSum (H.eval h) (σ'.take t) j)
                  else let st_t := twoPhase_run2 (H.eval h) b τ (clipInt K₂ Z₂, none) ((σ'.drop n₁).take (t - n₁))
                       TwoPhaseState.phase2 h t b st_t.1 st_t.2
                (M_t, Y)) := by
            congr 1; funext Z₂; congr 1; funext Zout
            rw [twoPhase_run2_no_match _ _ _ _ _ hno1, twoPhase_run2_no_match _ _ _ _ _ hno2,
                twoPhase_run2_no_match _ _ _ _ _ hno1_t, twoPhase_run2_no_match _ _ _ _ _ hno2_t]
            by_cases hlt : t < n₁
            · simp [hlt, htake_lt hlt]
            · simp [hlt]
          rw [hsame]
          have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp ε) := by
            rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hε0.le)
          calc
            _ = 1 * _ := (one_mul _).symm
            _ ≤ ENNReal.ofReal (Real.exp ε) * _ := by gcongr
            _ ≤ ENNReal.ofReal (Real.exp ε) * _ + ENNReal.ofReal ((1 + Real.exp ε) * (3 * twoPhase_δ0 δ / 2)) :=
                le_self_add
      -- Integrate `hper_good_h` over `(Z₁, Z₁')`, then over `h ~ H.seedPMF` splitting `h ∈ G_inj` vs `h ∉ G_inj`!
      have hbad_h : ∑' h : H.Seed, (if h ∈ G_inj then (0 : ℝ≥0∞) else H.seedPMF h) ≤
          ENNReal.ofReal (twoPhase_δ0 δ / 2) := by
        have hcol := twoPhase_privacy_collision_bound hn hδ0 hδ1 hβ0 hβ1 H hadj hσ
        have hrew : (∑' h : H.Seed, if h ∈ G_inj then (0 : ℝ≥0∞) else H.seedPMF h) =
            (H.seedPMF).toMeasure {h | ¬ Set.InjOn (H.eval h) (↑(σ.toFinset ∪ σ'.toFinset) : Set (Fin d))} := by
          rw [PMF.toMeasure_apply _ MeasurableSet.of_discrete]
          refine tsum_congr fun h => ?_
          by_cases hh : h ∈ G_inj <;> simp [G_inj, Set.indicator]
        rw [hrew, ← ENNReal.ofReal_toReal (measure_ne_top _ _)]
        exact ENNReal.ofReal_le_ofReal hcol
      -- Lift per-`(h, Z₁, Z₁')` bound to per-`h` bound for `h ∈ G_inj`!
      have hgood_h_int : ∀ h ∈ G_inj,
          (μ₁.bind fun Z₁ => μ₁.bind fun Z₁' => μ₂.bind fun Z₂ => μ₂.map fun Zout =>
              let b : Fin ℓ → Bool := fun j => decide ((n₁ : ℤ) ≤ 2 * (clipInt K₁ (Z₁ j) +
                twoPhase_bitSum (H.eval h) (σ.take n₁) j + clipInt K₁ (Z₁' j)))
              let st_n := twoPhase_run2 (H.eval h) b τ (clipInt K₂ Z₂, none) (σ.drop n₁)
              let Y : Option (Fin d) := if st_n.2 ≠ none ∧ (2 * τ : ℤ) ≤ st_n.1 + clipInt K₂ Zout then st_n.2 else none
              let M_t : TwoPhaseState H.Seed d ℓ :=
                if t < n₁ then TwoPhaseState.phase1 h t (fun j => clipInt K₁ (Z₁ j) + twoPhase_bitSum (H.eval h) (σ.take t) j)
                else let st_t := twoPhase_run2 (H.eval h) b τ (clipInt K₂ Z₂, none) ((σ.drop n₁).take (t - n₁))
                     TwoPhaseState.phase2 h t b st_t.1 st_t.2
              (M_t, Y)).toMeasure E ≤
          ENNReal.ofReal (Real.exp ε) *
            (μ₁.bind fun Z₁ => μ₁.bind fun Z₁' => μ₂.bind fun Z₂ => μ₂.map fun Zout =>
              let b : Fin ℓ → Bool := fun j => decide ((n₁ : ℤ) ≤ 2 * (clipInt K₁ (Z₁ j) +
                twoPhase_bitSum (H.eval h) (σ'.take n₁) j + clipInt K₁ (Z₁' j)))
              let st_n := twoPhase_run2 (H.eval h) b τ (clipInt K₂ Z₂, none) (σ'.drop n₁)
              let Y : Option (Fin d) := if st_n.2 ≠ none ∧ (2 * τ : ℤ) ≤ st_n.1 + clipInt K₂ Zout then st_n.2 else none
              let M_t : TwoPhaseState H.Seed d ℓ :=
                if t < n₁ then TwoPhaseState.phase1 h t (fun j => clipInt K₁ (Z₁ j) + twoPhase_bitSum (H.eval h) (σ'.take t) j)
                else let st_t := twoPhase_run2 (H.eval h) b τ (clipInt K₂ Z₂, none) ((σ'.drop n₁).take (t - n₁))
                     TwoPhaseState.phase2 h t b st_t.1 st_t.2
              (M_t, Y)).toMeasure E +
            ENNReal.ofReal ((1 + Real.exp ε) * (3 * twoPhase_δ0 δ / 2)) := by
        intro h hh
        rw [htake_n1]
        let Kσ (Z₁ Z₁' : Fin ℓ → ℤ) : PMF (TwoPhaseState H.Seed d ℓ × Option (Fin d)) :=
          μ₂.bind fun Z₂ => μ₂.map fun Zout =>
            let b : Fin ℓ → Bool := fun j => decide ((n₁ : ℤ) ≤ 2 * (clipInt K₁ (Z₁ j) +
              twoPhase_bitSum (H.eval h) (σ'.take n₁) j + clipInt K₁ (Z₁' j)))
            let st_n := twoPhase_run2 (H.eval h) b τ (clipInt K₂ Z₂, none) (σ.drop n₁)
            let Y : Option (Fin d) := if st_n.2 ≠ none ∧ (2 * τ : ℤ) ≤ st_n.1 + clipInt K₂ Zout then st_n.2 else none
            let M_t : TwoPhaseState H.Seed d ℓ :=
              if t < n₁ then TwoPhaseState.phase1 h t (fun j => clipInt K₁ (Z₁ j) + twoPhase_bitSum (H.eval h) (σ.take t) j)
              else let st_t := twoPhase_run2 (H.eval h) b τ (clipInt K₂ Z₂, none) ((σ.drop n₁).take (t - n₁))
                   TwoPhaseState.phase2 h t b st_t.1 st_t.2
            (M_t, Y)
        let Kσ' (Z₁ Z₁' : Fin ℓ → ℤ) : PMF (TwoPhaseState H.Seed d ℓ × Option (Fin d)) :=
          μ₂.bind fun Z₂ => μ₂.map fun Zout =>
            let b : Fin ℓ → Bool := fun j => decide ((n₁ : ℤ) ≤ 2 * (clipInt K₁ (Z₁ j) +
              twoPhase_bitSum (H.eval h) (σ'.take n₁) j + clipInt K₁ (Z₁' j)))
            let st_n := twoPhase_run2 (H.eval h) b τ (clipInt K₂ Z₂, none) (σ'.drop n₁)
            let Y : Option (Fin d) := if st_n.2 ≠ none ∧ (2 * τ : ℤ) ≤ st_n.1 + clipInt K₂ Zout then st_n.2 else none
            let M_t : TwoPhaseState H.Seed d ℓ :=
              if t < n₁ then TwoPhaseState.phase1 h t (fun j => clipInt K₁ (Z₁ j) + twoPhase_bitSum (H.eval h) (σ'.take t) j)
              else let st_t := twoPhase_run2 (H.eval h) b τ (clipInt K₂ Z₂, none) ((σ'.drop n₁).take (t - n₁))
                   TwoPhaseState.phase2 h t b st_t.1 st_t.2
            (M_t, Y)
        change (μ₁.bind fun Z₁ => μ₁.bind fun Z₁' => Kσ Z₁ Z₁').toMeasure E ≤
          ENNReal.ofReal (Real.exp ε) *
            (μ₁.bind fun Z₁ => μ₁.bind fun Z₁' => Kσ' Z₁ Z₁').toMeasure E +
          ENNReal.ofReal ((1 + Real.exp ε) * (3 * twoPhase_δ0 δ / 2))
        simp_rw [pmf_bind_toMeasure,
          Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,
          lintegral_pmf_toMeasure]
        calc
          ∑' Z₁, (∑' Z₁', (Kσ Z₁ Z₁').toMeasure E * μ₁ Z₁') * μ₁ Z₁
            ≤ ∑' Z₁, (∑' Z₁', ((ENNReal.ofReal (Real.exp ε) * (Kσ' Z₁ Z₁').toMeasure E +
                ENNReal.ofReal ((1 + Real.exp ε) * (3 * twoPhase_δ0 δ / 2))) * μ₁ Z₁')) * μ₁ Z₁ := by
              refine tsum_le_tsum fun Z₁ => ?_
              gcongr with Z₁'
              have hinner := hper_good_h h hh Z₁ Z₁'
              rw [htake_n1] at hinner
              exact hinner
          _ = ENNReal.ofReal (Real.exp ε) * (∑' Z₁, (∑' Z₁', (Kσ' Z₁ Z₁').toMeasure E * μ₁ Z₁') * μ₁ Z₁) +
                ENNReal.ofReal ((1 + Real.exp ε) * (3 * twoPhase_δ0 δ / 2)) := by
              have h1 : ∀ Z₁ : Fin ℓ → ℤ,
                  (∑' Z₁' : Fin ℓ → ℤ, (ENNReal.ofReal (Real.exp ε) * (Kσ' Z₁ Z₁').toMeasure E +
                    ENNReal.ofReal ((1 + Real.exp ε) * (3 * twoPhase_δ0 δ / 2))) * μ₁ Z₁') =
                  ENNReal.ofReal (Real.exp ε) * (∑' Z₁' : Fin ℓ → ℤ, (Kσ' Z₁ Z₁').toMeasure E * μ₁ Z₁') +
                    ENNReal.ofReal ((1 + Real.exp ε) * (3 * twoPhase_δ0 δ / 2)) := fun Z₁ => by
                simp_rw [add_mul, mul_assoc]
                rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, μ₁.tsum_coe, mul_one]
              simp_rw [h1, add_mul, mul_assoc]
              rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, μ₁.tsum_coe, mul_one]
      -- Now integrate over `h ~ H.seedPMF`:
      rw [pmf_bind_toMeasure, pmf_bind_toMeasure,
          Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,
          Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,
          lintegral_pmf_toMeasure, lintegral_pmf_toMeasure]
      let Pσ (h : H.Seed) : ℝ≥0∞ :=
        (μ₁.bind fun Z₁ => μ₁.bind fun Z₁' => μ₂.bind fun Z₂ => μ₂.map fun Zout =>
          let b : Fin ℓ → Bool := fun j => decide ((n₁ : ℤ) ≤ 2 * (clipInt K₁ (Z₁ j) +
            twoPhase_bitSum (H.eval h) (σ.take n₁) j + clipInt K₁ (Z₁' j)))
          let st_n := twoPhase_run2 (H.eval h) b τ (clipInt K₂ Z₂, none) (σ.drop n₁)
          let Y : Option (Fin d) := if st_n.2 ≠ none ∧ (2 * τ : ℤ) ≤ st_n.1 + clipInt K₂ Zout then st_n.2 else none
          let M_t : TwoPhaseState H.Seed d ℓ :=
            if t < n₁ then TwoPhaseState.phase1 h t (fun j => clipInt K₁ (Z₁ j) + twoPhase_bitSum (H.eval h) (σ.take t) j)
            else let st_t := twoPhase_run2 (H.eval h) b τ (clipInt K₂ Z₂, none) ((σ.drop n₁).take (t - n₁))
                 TwoPhaseState.phase2 h t b st_t.1 st_t.2
          (M_t, Y)).toMeasure E
      let Pσ' (h : H.Seed) : ℝ≥0∞ :=
        (μ₁.bind fun Z₁ => μ₁.bind fun Z₁' => μ₂.bind fun Z₂ => μ₂.map fun Zout =>
          let b : Fin ℓ → Bool := fun j => decide ((n₁ : ℤ) ≤ 2 * (clipInt K₁ (Z₁ j) +
            twoPhase_bitSum (H.eval h) (σ'.take n₁) j + clipInt K₁ (Z₁' j)))
          let st_n := twoPhase_run2 (H.eval h) b τ (clipInt K₂ Z₂, none) (σ'.drop n₁)
          let Y : Option (Fin d) := if st_n.2 ≠ none ∧ (2 * τ : ℤ) ≤ st_n.1 + clipInt K₂ Zout then st_n.2 else none
          let M_t : TwoPhaseState H.Seed d ℓ :=
            if t < n₁ then TwoPhaseState.phase1 h t (fun j => clipInt K₁ (Z₁ j) + twoPhase_bitSum (H.eval h) (σ'.take t) j)
            else let st_t := twoPhase_run2 (H.eval h) b τ (clipInt K₂ Z₂, none) ((σ'.drop n₁).take (t - n₁))
                 TwoPhaseState.phase2 h t b st_t.1 st_t.2
          (M_t, Y)).toMeasure E
      change ∑' h : H.Seed, Pσ h * H.seedPMF h ≤
        ENNReal.ofReal (Real.exp ε) * (∑' h : H.Seed, Pσ' h * H.seedPMF h) + ENNReal.ofReal δ
      calc
        ∑' h : H.Seed, Pσ h * H.seedPMF h
          ≤ ∑' h : H.Seed, ((ENNReal.ofReal (Real.exp ε) * Pσ' h +
              ENNReal.ofReal ((1 + Real.exp ε) * (3 * twoPhase_δ0 δ / 2))) * H.seedPMF h +
              if h ∈ G_inj then (0 : ℝ≥0∞) else H.seedPMF h) := by
            refine tsum_le_tsum fun h => ?_
            by_cases hh : h ∈ G_inj
            · simp only [hh, ↓reduceIte, add_zero]
              have := hgood_h_int h hh
              gcongr
            · simp only [hh, ↓reduceIte]
              have hle1 : Pσ h ≤ 1 := by
                calc
                  Pσ h ≤ _ := measure_mono (Set.subset_univ E)
                  _ = 1 := measure_univ
              have h1 : Pσ h * H.seedPMF h ≤ H.seedPMF h := by
                calc
                  Pσ h * H.seedPMF h ≤ 1 * H.seedPMF h := by gcongr
                  _ = H.seedPMF h := one_mul _
              exact h1.trans le_add_self
        _ = ENNReal.ofReal (Real.exp ε) * (∑' h : H.Seed, Pσ' h * H.seedPMF h) +
              ENNReal.ofReal ((1 + Real.exp ε) * (3 * twoPhase_δ0 δ / 2)) +
              (∑' h : H.Seed, if h ∈ G_inj then (0 : ℝ≥0∞) else H.seedPMF h) := by
            rw [tsum_add]
            congr 1
            simp_rw [add_mul, mul_assoc]
            rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, H.seedPMF.tsum_coe, mul_one]
        _ ≤ ENNReal.ofReal (Real.exp ε) * (∑' h : H.Seed, Pσ' h * H.seedPMF h) +
              (ENNReal.ofReal ((1 + Real.exp ε) * (3 * twoPhase_δ0 δ / 2)) +
               ENNReal.ofReal (twoPhase_δ0 δ / 2)) := by
            rw [add_assoc]; gcongr
        _ ≤ ENNReal.ofReal (Real.exp ε) * (∑' h : H.Seed, Pσ' h * H.seedPMF h) + ENNReal.ofReal δ := by
            refine add_le_add le_rfl ?_
            have hδ0_pos : 0 < twoPhase_δ0 δ := by unfold twoPhase_δ0; linarith
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            unfold twoPhase_δ0
            nlinarith

/-- **Theorem D.2(b) / `thm:app-2phase` (`0.8`-Majority Utility for any admissible
`PairwiseCollisionHash`)**: whenever `f_{i*} ≥ 0.8 n` and
`n ≥ max{20, (60 ℓ / ε) ln(8 ℓ / β), (10 / 3) (2 τ + (2 / ε) ln(8 / β))}`, the two-phase
pan-private streaming algorithm outputs `some i*` with failure probability strictly below `β`
(via the `β/4 + β/2 + β/4 = β` union bound over `G_util`, Phase-1 noise, and Phase-2 noise).
See `theoremD2_endToEnd` for the unconditional instantiation with `affineGF2Hash` and `twoPhase_minN`. -/
theorem twoPhaseAlg_utility {d n : ℕ} {ε δ β : ℝ}
    (hn : 20 ≤ n) (hε0 : 0 < ε) (_hε1 : ε ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (H : PairwiseCollisionHash d (twoPhase_ell n δ β))
    (hn_p1 : ((60 * (twoPhase_ell n δ β : ℝ)) / ε) *
      Real.log (8 * (twoPhase_ell n δ β : ℝ) / β) ≤ (n : ℝ))
    (hn_p2 : (10 / 3 : ℝ) * (2 * (twoPhase_tau ε δ : ℝ) + (2 / ε) * Real.log (8 / β)) ≤ (n : ℝ))
    {σ : EventStream (Fin d)} (hlen : σ.length = n)
    {iStar : Fin d} (hmaj : (4 / 5 : ℝ) * (n : ℝ) ≤ (σ.count iStar : ℝ)) :
    let _ : MeasurableSpace (Option (Fin d)) := ⊤
    (((twoPhaseAlg hn hε0 hδ0 hδ1 hβ0 hβ1 H).eval σ).toMeasure {y | y ≠ some iStar}).toReal < β := by
  classical
  intro _
  let _ : MeasurableSpace (TwoPhaseState H.Seed d (twoPhase_ell n δ β)) := ⊤
  have _ : DiscreteMeasurableSpace (TwoPhaseState H.Seed d (twoPhase_ell n δ β)) := ⟨fun _ => trivial⟩
  have _ : DiscreteMeasurableSpace (Option (Fin d)) := ⟨fun _ => trivial⟩
  let _ : MeasurableSpace H.Seed := ⊤
  have _ : DiscreteMeasurableSpace H.Seed := ⟨fun _ => trivial⟩
  let ℓ := twoPhase_ell n δ β
  let n₁ := twoPhase_n1 n
  let n₂ := twoPhase_n2 n
  let τ := twoPhase_tau ε δ
  let K₁ := twoPhase_K1 n ε δ β
  let K₂ := twoPhase_K2 ε δ
  have hℓ : 1 ≤ ℓ := (twoPhase_ell_bounds hn hδ0 hδ1 hβ0 hβ1).1
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
  have hεℓ : 0 < ε / (ℓ : ℝ) := div_pos hε0 hℓ_pos
  let μ₁ := iidPMF ℓ (discLapPMF (ε / (ℓ : ℝ)) hεℓ)
  let μ₂ := discLapPMF ε hε0
  -- Express `eval σ` as the `Prod.snd` marginal of `intrusionJoint σ 0`!
  have heval_eq :
      (twoPhaseAlg hn hε0 hδ0 hδ1 hβ0 hβ1 H).eval σ =
        H.seedPMF.bind fun h =>
          μ₁.bind fun Z₁ =>
            μ₁.bind fun Z₁' =>
              μ₂.bind fun Z₂ =>
                μ₂.map fun Zout =>
                  let b : Fin ℓ → Bool := fun j =>
                    decide ((n₁ : ℤ) ≤ 2 * (clipInt K₁ (Z₁ j) + twoPhase_bitSum (H.eval h) (σ.take n₁) j +
                      clipInt K₁ (Z₁' j)))
                  let st_n := twoPhase_run2 (H.eval h) b τ (clipInt K₂ Z₂, none) (σ.drop n₁)
                  if st_n.2 ≠ none ∧ (2 * τ : ℤ) ≤ st_n.1 + clipInt K₂ Zout then st_n.2 else none := by
    have hmar := (twoPhaseAlg hn hε0 hδ0 hδ1 hβ0 hβ1 H).intrusionJoint_map_snd σ 0
    rw [← hmar, twoPhaseAlg_intrusionJoint_eq hn hε0 hδ0 hδ1 hβ0 hβ1 H σ hlen 0 (Nat.zero_le n)]
    simp_rw [PMF.map_bind, PMF.map_comp]
    rfl
  -- Define the three good events!
  let G_util (h : H.Seed) : Prop := ∀ u ∈ σ.toFinset.erase iStar, H.eval h u ≠ H.eval h iStar
  let G_p1 (Z : Fin ℓ → ℤ) : Prop := ∀ j : Fin ℓ, (|Z j| : ℝ) < (n : ℝ) / 60
  let M₂ : ℝ := (1 / ε) * Real.log (8 / β)
  have hM₂_nn : 0 ≤ M₂ := by
    have : 1 ≤ 8 / β := by rw [one_le_div hβ0]; linarith
    exact mul_nonneg (by positivity) (Real.log_nonneg this)
  let G_p2 (z : ℤ) : Prop := -M₂ ≤ (z : ℝ)
  -- Deterministic implication: when all 5 draws satisfy `G_util`, `G_p1 Z₁`, `G_p1 Z₁'`, `G_p2 Z₂`, `G_p2 Zout`,
  -- the output is EXACTLY `some iStar`!
  have hdet : ∀ (h : H.Seed) (Z₁ Z₁' : Fin ℓ → ℤ) (Z₂ Zout : ℤ),
      G_util h → G_p1 Z₁ → G_p1 Z₁' → G_p2 Z₂ → G_p2 Zout →
      (let b : Fin ℓ → Bool := fun j =>
          decide ((n₁ : ℤ) ≤ 2 * (clipInt K₁ (Z₁ j) + twoPhase_bitSum (H.eval h) (σ.take n₁) j +
            clipInt K₁ (Z₁' j)))
       let st_n := twoPhase_run2 (H.eval h) b τ (clipInt K₂ Z₂, none) (σ.drop n₁)
       if st_n.2 ≠ none ∧ (2 * τ : ℤ) ≤ st_n.1 + clipInt K₂ Zout then st_n.2 else none) = some iStar := by
    intro h Z₁ Z₁' Z₂ Zout hGu hZ1 hZ1' hZ2 hZout
    dsimp only
    -- Count of non-`iStar` items in `σ` is at most `0.2 n`!
    have hnon_tot : ((σ.length - σ.count iStar : ℕ) : ℝ) ≤ (1 / 5 : ℝ) * (n : ℝ) := by
      have hle : σ.count iStar ≤ σ.length := List.count_le_length
      rw [Nat.cast_sub hle, hlen]; linarith
    have htake_non : ((σ.take n₁).length - (σ.take n₁).count iStar : ℝ) ≤ (1 / 5 : ℝ) * (n : ℝ) := by
      have h1 : (σ.take n₁).length - (σ.take n₁).count iStar ≤ σ.length - σ.count iStar := by
        have hsp := List.take_append_drop n₁ σ
        have hlen_sp : (σ.take n₁).length + (σ.drop n₁).length = σ.length := by
          rw [← List.length_append, hsp]
        have hcnt_sp : (σ.take n₁).count iStar + (σ.drop n₁).count iStar = σ.count iStar := by
          rw [← List.count_append, hsp]
        have hle1 : (σ.take n₁).count iStar ≤ (σ.take n₁).length := List.count_le_length
        have hle2 : (σ.drop n₁).count iStar ≤ (σ.drop n₁).length := List.count_le_length
        omega
      have h1R : (((σ.take n₁).length - (σ.take n₁).count iStar : ℕ) : ℝ) ≤
          ((σ.length - σ.count iStar : ℕ) : ℝ) := by exact_mod_cast h1
      rw [Nat.cast_sub List.count_le_length] at h1R
      exact h1R.trans hnon_tot
    -- Step A: `b = H.eval h iStar`!
    have hb_eq :
        (fun j : Fin ℓ =>
          decide ((n₁ : ℤ) ≤ 2 * (clipInt K₁ (Z₁ j) + twoPhase_bitSum (H.eval h) (σ.take n₁) j +
            clipInt K₁ (Z₁' j)))) = H.eval h iStar := by
      funext j
      -- Bound `twoPhase_bitSum (H.eval h) (σ.take n₁) j` vs `H.eval h iStar j`!
      have hbit_lo : H.eval h iStar j = true →
          ((σ.take n₁).count iStar : ℝ) ≤ (twoPhase_bitSum (H.eval h) (σ.take n₁) j : ℝ) := by
        intro htrue
        have hnat : ((σ.take n₁).count iStar : ℤ) ≤ twoPhase_bitSum (H.eval h) (σ.take n₁) j := by
          have hgen : ∀ l : EventStream (Fin d), (l.count iStar : ℤ) ≤ twoPhase_bitSum (H.eval h) l j := by
            intro l; induction l with
            | nil => simp [twoPhase_bitSum]
            | cons x rest ih =>
              simp only [List.count_cons, twoPhase_bitSum_cons, Nat.cast_add]
              by_cases hx : x = iStar
              · subst hx; simp [htrue]; omega
              · have hne : (x == iStar) = false := beq_false_of_ne hx
                simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, add_zero]
                split_ifs <;> omega
          exact hgen _
        exact_mod_cast hnat
      have hbit_hi : H.eval h iStar j = false →
          (twoPhase_bitSum (H.eval h) (σ.take n₁) j : ℝ) ≤
            ((σ.take n₁).length - (σ.take n₁).count iStar : ℝ) := by
        intro hfalse
        have hnat : twoPhase_bitSum (H.eval h) (σ.take n₁) j ≤
            ((σ.take n₁).length : ℤ) - ((σ.take n₁).count iStar : ℤ) := by
          have hgen : ∀ l : EventStream (Fin d),
              twoPhase_bitSum (H.eval h) l j ≤ (l.length : ℤ) - (l.count iStar : ℤ) := by
            intro l; induction l with
            | nil => simp [twoPhase_bitSum]
            | cons x rest ih =>
              simp only [List.length_cons, List.count_cons, twoPhase_bitSum_cons, Nat.cast_add, Nat.cast_one]
              by_cases hx : x = iStar
              · subst hx; simp [hfalse]; omega
              · have hne : (x == iStar) = false := beq_false_of_ne hx
                simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, add_zero]
                split_ifs <;> omega
          exact hgen _
        exact_mod_cast hnat
      have hlen1 : (σ.take n₁).length = n₁ := by simp [hlen]; unfold n₁ twoPhase_n1; omega
      have hn1_ge : ((n : ℝ) - 1) / 2 ≤ (n₁ : ℝ) := by
        have : n - 1 ≤ 2 * n₁ := by unfold n₁ twoPhase_n1; omega
        have : ((n : ℝ) - 1) ≤ 2 * (n₁ : ℝ) := by
          have hcast : ((n - 1 : ℕ) : ℝ) ≤ ((2 * n₁ : ℕ) : ℝ) := by exact_mod_cast this
          rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at hcast
          exact hcast
        linarith
      have hnR : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hclip1 : |(clipInt K₁ (Z₁ j) : ℝ)| < (n : ℝ) / 60 := by
        have h1 : (|clipInt K₁ (Z₁ j)| : ℝ) ≤ (|Z₁ j| : ℝ) := by exact_mod_cast clipInt_abs_le K₁ (Z₁ j)
        have h2 : |(clipInt K₁ (Z₁ j) : ℝ)| = (|clipInt K₁ (Z₁ j)| : ℝ) := by exact_mod_cast rfl
        rw [h2]; exact h1.trans_lt (hZ1 j)
      have hclip2 : |(clipInt K₁ (Z₁' j) : ℝ)| < (n : ℝ) / 60 := by
        have h1 : (|clipInt K₁ (Z₁' j)| : ℝ) ≤ (|Z₁' j| : ℝ) := by exact_mod_cast clipInt_abs_le K₁ (Z₁' j)
        have h2 : |(clipInt K₁ (Z₁' j) : ℝ)| = (|clipInt K₁ (Z₁' j)| : ℝ) := by exact_mod_cast rfl
        rw [h2]; exact h1.trans_lt (hZ1' j)
      have hcl1 := abs_lt.mp hclip1
      have hcl2 := abs_lt.mp hclip2
      cases hval : H.eval h iStar j
      · -- `H.eval h iStar j = false`: `2 * (clip Z₁ + bitSum + clip Z₁') < n₁`!
        have hhi := hbit_hi hval
        have hlt_R : 2 * ((clipInt K₁ (Z₁ j) : ℝ) + (twoPhase_bitSum (H.eval h) (σ.take n₁) j : ℝ) +
            (clipInt K₁ (Z₁' j) : ℝ)) < (n₁ : ℝ) := by linarith
        have hlt_Z : 2 * (clipInt K₁ (Z₁ j) + twoPhase_bitSum (H.eval h) (σ.take n₁) j +
            clipInt K₁ (Z₁' j)) < (n₁ : ℤ) := by exact_mod_cast hlt_R
        exact decide_eq_false (not_le.mpr hlt_Z)
      · -- `H.eval h iStar j = true`: `n₁ ≤ 2 * (clip Z₁ + bitSum + clip Z₁')`!
        have hlo := hbit_lo hval
        rw [hlen1] at htake_non
        have hge_R : (n₁ : ℝ) ≤ 2 * ((clipInt K₁ (Z₁ j) : ℝ) + (twoPhase_bitSum (H.eval h) (σ.take n₁) j : ℝ) +
            (clipInt K₁ (Z₁' j) : ℝ)) := by linarith
        have hge_Z : (n₁ : ℤ) ≤ 2 * (clipInt K₁ (Z₁ j) + twoPhase_bitSum (H.eval h) (σ.take n₁) j +
            clipInt K₁ (Z₁' j)) := by exact_mod_cast hge_R
        exact decide_eq_true hge_Z
    rw [hb_eq]
    -- Step B: By `G_util`, `iStar` is the UNIQUE item in `σ.drop n₁` matching `H.eval h iStar`!
    have huniq : ∀ x ∈ σ.drop n₁, H.eval h x = H.eval h iStar → x = iStar := by
      intro x hx hxeq
      by_contra hne
      exact hGu x (Finset.mem_erase.mpr ⟨hne, List.mem_toFinset.mpr (List.mem_of_mem_drop hx)⟩) hxeq
    have hpath := twoPhase_path_independence (H.eval h) (H.eval h iStar) τ (clipInt K₂ Z₂) iStar rfl
      (σ.drop n₁) huniq
    dsimp only at hpath
    -- Lower bound `m_n = (σ.drop n₁).count iStar ≥ 0.3 n`!
    have hmn_ge : (3 / 10 : ℝ) * (n : ℝ) ≤ ((σ.drop n₁).count iStar : ℝ) := by
      have hsp := List.take_append_drop n₁ σ
      have hcnt : (σ.take n₁).count iStar + (σ.drop n₁).count iStar = σ.count iStar := by
        rw [← List.count_append, hsp]
      have hle_t : (σ.take n₁).count iStar ≤ n₁ := by
        have h1 : (σ.take n₁).count iStar ≤ (σ.take n₁).length := List.count_le_length
        have h2 : (σ.take n₁).length ≤ n₁ := List.length_take_le n₁ σ
        omega
      have hn1_leR : (n₁ : ℝ) ≤ (n : ℝ) / 2 := by
        have : 2 * n₁ ≤ n := by unfold n₁ twoPhase_n1; omega
        have : (2 : ℝ) * (n₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
        linarith
      have hcntR : ((σ.take n₁).count iStar : ℝ) + ((σ.drop n₁).count iStar : ℝ) = (σ.count iStar : ℝ) := by
        exact_mod_cast hcnt
      have hle_tR : ((σ.take n₁).count iStar : ℝ) ≤ (n₁ : ℝ) := by exact_mod_cast hle_t
      linarith
    have hmn_ge1 : 1 ≤ (σ.drop n₁).count iStar := by
      have hnR : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have : (1 : ℝ) ≤ ((σ.drop n₁).count iStar : ℝ) := by linarith
      exact_mod_cast this
    have hcZ2 : -M₂ ≤ (clipInt K₂ Z₂ : ℝ) := clipInt_ge_neg_of_ge_neg hM₂_nn hZ2
    have hcZout : -M₂ ≤ (clipInt K₂ Zout : ℝ) := clipInt_ge_neg_of_ge_neg hM₂_nn hZout
    have h3n : 2 * (τ : ℝ) + 2 * M₂ ≤ (3 / 10 : ℝ) * (n : ℝ) := by
      have hM₂_eq : 2 * M₂ = (2 / ε) * Real.log (8 / β) := by dsimp only [M₂]; ring
      rw [hM₂_eq]; linarith
    have hC_ge_τ : (τ : ℤ) ≤ clipInt K₂ Z₂ + ((σ.drop n₁).count iStar : ℤ) := by
      have hτ_pos : (0 : ℝ) ≤ (τ : ℝ) := Nat.cast_nonneg τ
      have hR : (τ : ℝ) ≤ (clipInt K₂ Z₂ : ℝ) + ((σ.drop n₁).count iStar : ℝ) := by linarith
      exact_mod_cast hR
    have hC_ge_2τ : (2 * τ : ℤ) ≤ clipInt K₂ Z₂ + ((σ.drop n₁).count iStar : ℤ) + clipInt K₂ Zout := by
      have hR : (2 * (τ : ℝ)) ≤ (clipInt K₂ Z₂ : ℝ) + ((σ.drop n₁).count iStar : ℝ) +
          (clipInt K₂ Zout : ℝ) := by linarith
      exact_mod_cast hR
    have hR_eq : (twoPhase_run2 (H.eval h) (H.eval h iStar) τ (clipInt K₂ Z₂, none) (σ.drop n₁)).2 = some iStar :=
      hpath.2.1.mpr ⟨hmn_ge1, hC_ge_τ⟩
    rw [hpath.1, hR_eq]
    simp [hC_ge_2τ]
  -- Now bound the 3 bad-event probabilities!
  -- Event 1: `Pr[¬ G_util h] < β / 4` (by `twoPhase_utility_collision_bound`)!
  have hbad_util : (∑' h : H.Seed, if G_util h then (0 : ℝ≥0∞) else H.seedPMF h).toReal < β / 4 := by
    have hcol := twoPhase_utility_collision_bound hn hδ0 hδ1 hβ0 hβ1 H hlen hmaj
    have hrew : (∑' h : H.Seed, if G_util h then (0 : ℝ≥0∞) else H.seedPMF h) =
        (H.seedPMF).toMeasure {h | ∃ u ∈ σ.toFinset.erase iStar, H.eval h u = H.eval h iStar} := by
      rw [PMF.toMeasure_apply _ MeasurableSet.of_discrete]
      refine tsum_congr fun h => ?_
      have hnot : (¬ G_util h) ↔ ∃ u ∈ σ.toFinset.erase iStar, H.eval h u = H.eval h iStar := by
        dsimp only [G_util]; push Not; rfl
      by_cases hh : G_util h
      · have hnot' : h ∉ {h | ∃ u ∈ σ.toFinset.erase iStar, H.eval h u = H.eval h iStar} := by
          simp only [Set.mem_ofPred_eq, ← hnot, not_not]; exact hh
        simp only [hh, ↓reduceIte, Set.indicator_of_notMem hnot']
      · have hmem : h ∈ {h | ∃ u ∈ σ.toFinset.erase iStar, H.eval h u = H.eval h iStar} := hnot.mp hh
        simp only [hh, ↓reduceIte, Set.indicator_of_mem hmem]
    rw [hrew]; exact hcol
  -- Event 2: `Pr[¬ G_p1 Z₁] ≤ β / 4` (so `Z₁` and `Z₁'` together contribute `≤ β / 2`)!
  have hbad_p1 : ∑' Z : Fin ℓ → ℤ, (if G_p1 Z then (0 : ℝ≥0∞) else μ₁ Z) ≤ ENNReal.ofReal (β / 4) := by
    set t1 : ℕ := ⌈(n : ℝ) / 60⌉₊
    have ht1_ge : (n : ℝ) / 60 ≤ (t1 : ℝ) := Nat.le_ceil _
    have ht1_pos : 1 ≤ t1 := Nat.ceil_pos.mpr (by
      have : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith)
    have hcoord : ∀ j : Fin ℓ,
        ∑' Z : Fin ℓ → ℤ, (if (n : ℝ) / 60 ≤ (|Z j| : ℝ) then μ₁ Z else 0) ≤
          ENNReal.ofReal (β / (4 * (ℓ : ℝ))) := by
      intro j
      have hmarg : (∑' Z : Fin ℓ → ℤ, if (n : ℝ) / 60 ≤ (|Z j| : ℝ) then μ₁ Z else 0) =
          (discLapPMF (ε / (ℓ : ℝ)) hεℓ).toMeasure {k : ℤ | (n : ℝ) / 60 ≤ (|k| : ℝ)} := by
        have heq_pi : μ₁ = piPMF (fun _ : Fin ℓ => discLapPMF (ε / (ℓ : ℝ)) hεℓ) := by
          have h : ∀ (m : ℕ) (r : PMF ℤ), iidPMF m r = piPMF (fun _ : Fin m => r) := by
            intro m r; induction m with
            | zero => rfl
            | succ m ih => simp only [iidPMF, piPMF, ih]
          exact h ℓ _
        have hproj := piPMF_map_eval (fun _ : Fin ℓ => discLapPMF (ε / (ℓ : ℝ)) hεℓ) j
        rw [← heq_pi] at hproj
        rw [← hproj, pmf_map_toMeasure_general _ Measurable.of_discrete,
            Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
            PMF.toMeasure_apply _ MeasurableSet.of_discrete]
        refine tsum_congr fun Z => ?_
        by_cases h : (n : ℝ) / 60 ≤ (|Z j| : ℝ) <;> simp [Set.indicator, h]
      rw [hmarg]
      have hsub : ({k : ℤ | (n : ℝ) / 60 ≤ (|k| : ℝ)}) ⊆ {k : ℤ | ((t1 - 1 : ℕ) : ℤ) < |k|} := by
        intro k hk
        simp only [Set.mem_ofPred_eq] at hk ⊢
        have hnat : t1 ≤ k.natAbs := Nat.ceil_le.mpr (by
          have : (k.natAbs : ℝ) = (|k| : ℝ) := by
            rw [← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs]
          linarith)
        have hlt_nat : t1 - 1 < k.natAbs := by omega
        have : ((t1 - 1 : ℕ) : ℤ) < (k.natAbs : ℤ) := by exact_mod_cast hlt_nat
        rwa [Int.natCast_natAbs] at this
      refine (measure_mono hsub).trans ((le_of_eq (discLapPMF_tail_eq hεℓ (t1 - 1))).trans (ENNReal.ofReal_le_ofReal ?_))
      have hsucc : (t1 - 1) + 1 = t1 := Nat.sub_add_cancel ht1_pos
      rw [hsucc]
      have hpow : Real.exp (-(ε / (ℓ : ℝ))) ^ t1 = Real.exp (-((ε / (ℓ : ℝ)) * (t1 : ℝ))) := by
        rw [← Real.exp_natCast_mul]; congr 1; ring
      rw [hpow]
      have hdiv_le : 2 * Real.exp (-((ε / (ℓ : ℝ)) * (t1 : ℝ))) / (1 + Real.exp (-(ε / (ℓ : ℝ)))) ≤
          2 * Real.exp (-((ε / (ℓ : ℝ)) * (t1 : ℝ))) := by
        exact div_le_self (by positivity) (by linarith [Real.exp_pos (-(ε / (ℓ : ℝ)))])
      have hmul : Real.log (8 * (ℓ : ℝ) / β) ≤ (ε / (ℓ : ℝ)) * (t1 : ℝ) := by
        have h1 : (ε / (60 * (ℓ : ℝ))) * (n : ℝ) ≤ (ε / (ℓ : ℝ)) * (t1 : ℝ) := by
          have : (ε / (60 * (ℓ : ℝ))) * (n : ℝ) = (ε / (ℓ : ℝ)) * ((n : ℝ) / 60) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_left ht1_ge (by positivity)
        have h2 : Real.log (8 * (ℓ : ℝ) / β) ≤ (ε / (60 * (ℓ : ℝ))) * (n : ℝ) := by
          have h := mul_le_mul_of_nonneg_left hn_p1 (show 0 ≤ ε / (60 * (ℓ : ℝ)) by positivity)
          have hc : (ε / (60 * (ℓ : ℝ))) * (((60 * (ℓ : ℝ)) / ε) * Real.log (8 * (ℓ : ℝ) / β)) =
              Real.log (8 * (ℓ : ℝ) / β) := by
            field_simp [hε0.ne', hℓ_pos.ne']
          linarith
        exact h2.trans h1
      have h3 : Real.exp (-((ε / (ℓ : ℝ)) * (t1 : ℝ))) ≤ β / (8 * (ℓ : ℝ)) := by
        calc
          Real.exp (-((ε / (ℓ : ℝ)) * (t1 : ℝ)))
            ≤ Real.exp (-(Real.log (8 * (ℓ : ℝ) / β))) := Real.exp_le_exp.mpr (by linarith)
          _ = (Real.exp (Real.log (8 * (ℓ : ℝ) / β)))⁻¹ := Real.exp_neg _
          _ = (8 * (ℓ : ℝ) / β)⁻¹ := by rw [Real.exp_log (by positivity)]
          _ = β / (8 * (ℓ : ℝ)) := inv_div _ _
      have h4 : 2 * (β / (8 * (ℓ : ℝ))) = β / (4 * (ℓ : ℝ)) := by ring
      linarith
    have hpt : ∀ Z : Fin ℓ → ℤ,
        (if G_p1 Z then (0 : ℝ≥0∞) else μ₁ Z) ≤
          ∑ j : Fin ℓ, if (n : ℝ) / 60 ≤ (|Z j| : ℝ) then μ₁ Z else 0 := by
      intro Z
      by_cases hG : G_p1 Z
      · simp [hG]
      · simp only [hG, ↓reduceIte]
        dsimp only [G_p1] at hG; push Not at hG
        rcases hG with ⟨j₀, hj₀⟩
        have hle := Finset.single_le_sum (f := fun j => if (n : ℝ) / 60 ≤ (|Z j| : ℝ) then μ₁ Z else 0)
          (fun _ _ => bot_le) (Finset.mem_univ j₀)
        simpa [hj₀] using hle
    have hswap :
        (∑' Z : Fin ℓ → ℤ, ∑ j : Fin ℓ, if (n : ℝ) / 60 ≤ (|Z j| : ℝ) then μ₁ Z else 0) =
          ∑ j : Fin ℓ, ∑' Z : Fin ℓ → ℤ, (if (n : ℝ) / 60 ≤ (|Z j| : ℝ) then μ₁ Z else 0) := by
      have hL : (∑' Z : Fin ℓ → ℤ, ∑ j : Fin ℓ, if (n : ℝ) / 60 ≤ (|Z j| : ℝ) then μ₁ Z else 0) =
          ∑' Z : Fin ℓ → ℤ, ∑' j : Fin ℓ, if (n : ℝ) / 60 ≤ (|Z j| : ℝ) then μ₁ Z else 0 :=
        tsum_congr fun Z => (tsum_fintype _).symm
      rw [hL, tsum_comm, tsum_fintype]
    calc
      ∑' Z : Fin ℓ → ℤ, (if G_p1 Z then (0 : ℝ≥0∞) else μ₁ Z)
        ≤ ∑' Z : Fin ℓ → ℤ, ∑ j : Fin ℓ, if (n : ℝ) / 60 ≤ (|Z j| : ℝ) then μ₁ Z else 0 :=
          tsum_le_tsum hpt
      _ = ∑ j : Fin ℓ, ∑' Z : Fin ℓ → ℤ, (if (n : ℝ) / 60 ≤ (|Z j| : ℝ) then μ₁ Z else 0) := hswap
      _ ≤ ∑ _j : Fin ℓ, ENNReal.ofReal (β / (4 * (ℓ : ℝ))) := Finset.sum_le_sum fun j _ => hcoord j
      _ = (ℓ : ℝ≥0∞) * ENNReal.ofReal (β / (4 * (ℓ : ℝ))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ENNReal.ofReal (β / 4) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg ℓ)]
          congr 1; field_simp [hℓ_pos.ne']
  -- Event 3: `Pr[¬ G_p2 Z₂] ≤ β / 8` (so `Z₂` and `Zout` together contribute `≤ β / 4`)!
  have hbad_p2 : ∑' z : ℤ, (if G_p2 z then (0 : ℝ≥0∞) else μ₂ z) ≤ ENNReal.ofReal (β / 8) := by
    set t2 : ℕ := ⌈M₂⌉₊
    have hrew : (∑' z : ℤ, if G_p2 z then (0 : ℝ≥0∞) else μ₂ z) = μ₂.toMeasure {k : ℤ | (k : ℝ) < -M₂} := by
      rw [PMF.toMeasure_apply _ MeasurableSet.of_discrete]
      refine tsum_congr fun z => ?_
      by_cases h : G_p2 z
      · have hnot : ¬ ((z : ℝ) < -M₂) := not_lt.mpr h
        simp [h, Set.indicator, hnot]
      · have hlt : (z : ℝ) < -M₂ := lt_of_not_ge h
        simp [h, Set.indicator, hlt]
    rw [hrew]
    have hsub : ({k : ℤ | (k : ℝ) < -M₂}) ⊆ {k : ℤ | k ≤ -(t2 : ℤ)} := by
      intro k hk
      simp only [Set.mem_ofPred_eq] at hk ⊢
      have hceil : M₂ < (-k : ℝ) := by linarith
      have hk_pos : 0 ≤ -k := by
        have : (0 : ℝ) < ((-k : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast this.le
      have hnat : t2 ≤ (-k).toNat := Nat.ceil_le.mpr (by
        have : ((-k).toNat : ℝ) = ((-k : ℤ) : ℝ) := by
          have : ((-k).toNat : ℤ) = -k := Int.toNat_of_nonneg hk_pos
          exact_mod_cast this
        push_cast at this; linarith)
      have : (t2 : ℤ) ≤ -k := by
        have h1 : (t2 : ℤ) ≤ ((-k).toNat : ℤ) := by exact_mod_cast hnat
        rwa [Int.toNat_of_nonneg hk_pos] at h1
      omega
    have ht2_pos : 1 ≤ t2 := Nat.ceil_pos.mpr (by
      have hlog : 0 < Real.log (8 / β) := Real.log_pos (by rw [one_lt_div hβ0]; linarith)
      dsimp only [M₂]; positivity)
    refine (measure_mono hsub).trans ((BMState.discLapPMF_oneSided_neg_tail_le hε0 ht2_pos).trans (ENNReal.ofReal_le_ofReal ?_))
    have hmul : Real.log (8 / β) ≤ ε * (t2 : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left (Nat.le_ceil M₂) hε0.le
      have h2 : ε * M₂ = Real.log (8 / β) := by dsimp only [M₂]; field_simp [hε0.ne']
      linarith
    calc
      Real.exp (-ε * (t2 : ℝ)) ≤ Real.exp (-(Real.log (8 / β))) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (Real.log (8 / β)))⁻¹ := Real.exp_neg _
      _ = (8 / β)⁻¹ := by rw [Real.exp_log (by positivity)]
      _ = β / 8 := inv_div _ _
  -- Combine all 5 independent layers via iterated union bound!
  rw [heval_eq]
  have hstep5 : ∀ (h : H.Seed) (Z₁ Z₁' : Fin ℓ → ℤ) (Z₂ : ℤ),
      G_util h → G_p1 Z₁ → G_p1 Z₁' → G_p2 Z₂ →
      (μ₂.map fun Zout =>
        let b : Fin ℓ → Bool := fun j =>
          decide ((n₁ : ℤ) ≤ 2 * (clipInt K₁ (Z₁ j) + twoPhase_bitSum (H.eval h) (σ.take n₁) j +
            clipInt K₁ (Z₁' j)))
        let st_n := twoPhase_run2 (H.eval h) b τ (clipInt K₂ Z₂, none) (σ.drop n₁)
        if st_n.2 ≠ none ∧ (2 * τ : ℤ) ≤ st_n.1 + clipInt K₂ Zout then st_n.2 else none).toMeasure
        {y | y ≠ some iStar} ≤ ENNReal.ofReal (β / 8) := by
    intro h Z₁ Z₁' Z₂ hGu hZ1 hZ1' hZ2
    rw [pmf_map_toMeasure_general _ Measurable.of_discrete,
        Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
        PMF.toMeasure_apply _ MeasurableSet.of_discrete]
    refine (tsum_le_tsum fun Zout => ?_).trans hbad_p2
    by_cases hZo : G_p2 Zout
    · have heq := hdet h Z₁ Z₁' Z₂ Zout hGu hZ1 hZ1' hZ2 hZo
      simp only [hZo, ↓reduceIte, Set.indicator, Set.mem_preimage, Set.mem_ofPred_eq, heq,
        ne_eq, not_true_eq_false, le_refl]
    · simp only [hZo, ↓reduceIte]; exact Set.indicator_le_self' (fun _ _ => bot_le) Zout
  have hstep4 : ∀ (h : H.Seed) (Z₁ Z₁' : Fin ℓ → ℤ),
      G_util h → G_p1 Z₁ → G_p1 Z₁' →
      (μ₂.bind fun Z₂ => μ₂.map fun Zout =>
        let b : Fin ℓ → Bool := fun j =>
          decide ((n₁ : ℤ) ≤ 2 * (clipInt K₁ (Z₁ j) + twoPhase_bitSum (H.eval h) (σ.take n₁) j +
            clipInt K₁ (Z₁' j)))
        let st_n := twoPhase_run2 (H.eval h) b τ (clipInt K₂ Z₂, none) (σ.drop n₁)
        if st_n.2 ≠ none ∧ (2 * τ : ℤ) ≤ st_n.1 + clipInt K₂ Zout then st_n.2 else none).toMeasure
        {y | y ≠ some iStar} ≤ ENNReal.ofReal (β / 4) := by
    intro h Z₁ Z₁' hGu hZ1 hZ1'
    rw [pmf_bind_toMeasure, Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,
        lintegral_pmf_toMeasure]
    calc
      ∑' Z₂, _ * μ₂ Z₂
        ≤ ∑' Z₂, (ENNReal.ofReal (β / 8) * μ₂ Z₂ + if G_p2 Z₂ then 0 else μ₂ Z₂) := by
          refine tsum_le_tsum fun Z₂ => ?_
          by_cases hZ2 : G_p2 Z₂
          · simp only [hZ2, ↓reduceIte, add_zero]
            have := hstep5 h Z₁ Z₁' Z₂ hGu hZ1 hZ1' hZ2; gcongr
          · simp only [hZ2, ↓reduceIte]
            exact le_trans (mul_le_of_le_one_left' prob_le_one) le_add_self
      _ = ENNReal.ofReal (β / 8) + ∑' Z₂, (if G_p2 Z₂ then 0 else μ₂ Z₂) := by
          rw [tsum_add, ENNReal.tsum_mul_left, μ₂.tsum_coe, mul_one]
      _ ≤ ENNReal.ofReal (β / 8) + ENNReal.ofReal (β / 8) := by gcongr
      _ = ENNReal.ofReal (β / 4) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  have hstep3 : ∀ (h : H.Seed) (Z₁ : Fin ℓ → ℤ),
      G_util h → G_p1 Z₁ →
      (μ₁.bind fun Z₁' => μ₂.bind fun Z₂ => μ₂.map fun Zout =>
        let b : Fin ℓ → Bool := fun j =>
          decide ((n₁ : ℤ) ≤ 2 * (clipInt K₁ (Z₁ j) + twoPhase_bitSum (H.eval h) (σ.take n₁) j +
            clipInt K₁ (Z₁' j)))
        let st_n := twoPhase_run2 (H.eval h) b τ (clipInt K₂ Z₂, none) (σ.drop n₁)
        if st_n.2 ≠ none ∧ (2 * τ : ℤ) ≤ st_n.1 + clipInt K₂ Zout then st_n.2 else none).toMeasure
        {y | y ≠ some iStar} ≤ ENNReal.ofReal (β / 2) := by
    intro h Z₁ hGu hZ1
    rw [pmf_bind_toMeasure, Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,
        lintegral_pmf_toMeasure]
    calc
      ∑' Z₁', _ * μ₁ Z₁'
        ≤ ∑' Z₁', (ENNReal.ofReal (β / 4) * μ₁ Z₁' + if G_p1 Z₁' then 0 else μ₁ Z₁') := by
          refine tsum_le_tsum fun Z₁' => ?_
          by_cases hZ1' : G_p1 Z₁'
          · simp only [hZ1', ↓reduceIte, add_zero]
            have := hstep4 h Z₁ Z₁' hGu hZ1 hZ1'; gcongr
          · simp only [hZ1', ↓reduceIte]
            exact le_trans (mul_le_of_le_one_left' prob_le_one) le_add_self
      _ = ENNReal.ofReal (β / 4) + ∑' Z₁', (if G_p1 Z₁' then 0 else μ₁ Z₁') := by
          rw [tsum_add, ENNReal.tsum_mul_left, μ₁.tsum_coe, mul_one]
      _ ≤ ENNReal.ofReal (β / 4) + ENNReal.ofReal (β / 4) := by gcongr
      _ = ENNReal.ofReal (β / 2) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  have hstep2 : ∀ h : H.Seed, G_util h →
      (μ₁.bind fun Z₁ => μ₁.bind fun Z₁' => μ₂.bind fun Z₂ => μ₂.map fun Zout =>
        let b : Fin ℓ → Bool := fun j =>
          decide ((n₁ : ℤ) ≤ 2 * (clipInt K₁ (Z₁ j) + twoPhase_bitSum (H.eval h) (σ.take n₁) j +
            clipInt K₁ (Z₁' j)))
        let st_n := twoPhase_run2 (H.eval h) b τ (clipInt K₂ Z₂, none) (σ.drop n₁)
        if st_n.2 ≠ none ∧ (2 * τ : ℤ) ≤ st_n.1 + clipInt K₂ Zout then st_n.2 else none).toMeasure
        {y | y ≠ some iStar} ≤ ENNReal.ofReal (3 * β / 4) := by
    intro h hGu
    rw [pmf_bind_toMeasure, Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,
        lintegral_pmf_toMeasure]
    calc
      ∑' Z₁, _ * μ₁ Z₁
        ≤ ∑' Z₁, (ENNReal.ofReal (β / 2) * μ₁ Z₁ + if G_p1 Z₁ then 0 else μ₁ Z₁) := by
          refine tsum_le_tsum fun Z₁ => ?_
          by_cases hZ1 : G_p1 Z₁
          · simp only [hZ1, ↓reduceIte, add_zero]
            have := hstep3 h Z₁ hGu hZ1; gcongr
          · simp only [hZ1, ↓reduceIte]
            exact le_trans (mul_le_of_le_one_left' prob_le_one) le_add_self
      _ = ENNReal.ofReal (β / 2) + ∑' Z₁, (if G_p1 Z₁ then 0 else μ₁ Z₁) := by
          rw [tsum_add, ENNReal.tsum_mul_left, μ₁.tsum_coe, mul_one]
      _ ≤ ENNReal.ofReal (β / 2) + ENNReal.ofReal (β / 4) := by gcongr
      _ = ENNReal.ofReal (3 * β / 4) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  have hstep1 :
      (H.seedPMF.bind fun h => μ₁.bind fun Z₁ => μ₁.bind fun Z₁' => μ₂.bind fun Z₂ => μ₂.map fun Zout =>
        let b : Fin ℓ → Bool := fun j =>
          decide ((n₁ : ℤ) ≤ 2 * (clipInt K₁ (Z₁ j) + twoPhase_bitSum (H.eval h) (σ.take n₁) j +
            clipInt K₁ (Z₁' j)))
        let st_n := twoPhase_run2 (H.eval h) b τ (clipInt K₂ Z₂, none) (σ.drop n₁)
        if st_n.2 ≠ none ∧ (2 * τ : ℤ) ≤ st_n.1 + clipInt K₂ Zout then st_n.2 else none).toMeasure
        {y | y ≠ some iStar} ≤
      ENNReal.ofReal (3 * β / 4) + ∑' h : H.Seed, (if G_util h then (0 : ℝ≥0∞) else H.seedPMF h) := by
    rw [pmf_bind_toMeasure, Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,
        lintegral_pmf_toMeasure]
    calc
      ∑' h, _ * H.seedPMF h
        ≤ ∑' h, (ENNReal.ofReal (3 * β / 4) * H.seedPMF h + if G_util h then 0 else H.seedPMF h) := by
          refine tsum_le_tsum fun h => ?_
          by_cases hGu : G_util h
          · simp only [hGu, ↓reduceIte, add_zero]
            have := hstep2 h hGu; gcongr
          · simp only [hGu, ↓reduceIte]
            exact le_trans (mul_le_of_le_one_left' prob_le_one) le_add_self
      _ = ENNReal.ofReal (3 * β / 4) + ∑' h, (if G_util h then 0 else H.seedPMF h) := by
          rw [tsum_add, ENNReal.tsum_mul_left, H.seedPMF.tsum_coe, mul_one]
  have hne_util : (∑' h : H.Seed, if G_util h then (0 : ℝ≥0∞) else H.seedPMF h) ≠ ⊤ := by
    have hle1 : (∑' h : H.Seed, if G_util h then (0 : ℝ≥0∞) else H.seedPMF h) ≤ 1 := by
      calc
        _ ≤ ∑' h : H.Seed, H.seedPMF h := tsum_le_tsum fun h => by split_ifs <;> simp
        _ = 1 := H.seedPMF.tsum_coe
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle1
  have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hne_util⟩) hstep1
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hne_util, ENNReal.toReal_ofReal (by positivity)] at htr
  linarith

/-! #### 6.6 Explicit Small-Seed Affine `GF(2^r)` Hash, Reachable Finite-State Space Bound,
and `d`-Independent Sufficient Stream Length (Completing Theorem D.2) -/

/-- **Explicit `2r`-bit Affine Hash Family over `GF(2^r)`** (`r = max ⌈log₂ d⌉ ℓ`):
samples a uniform affine map `x ↦ a₀ + a₁ x` over `GF(2^r)` (seed `Fin 2 → GF2 r`, exact seed
length `2 * max ⌈log₂ d⌉ ℓ` bits) and projects uniformly onto `Fin ℓ → Bool`. -/
noncomputable def affineGF2Hash (d ℓ : ℕ) (hℓ : 1 ≤ ℓ) : PairwiseCollisionHash d ℓ := by
  let r := max (Nat.clog 2 d) ℓ
  have hr : 1 ≤ r := le_trans hℓ (le_max_right _ _)
  have hd : d ≤ 2 ^ r :=
    (Nat.le_pow_clog (by norm_num : 1 < 2) d).trans (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))
  have hB : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
  have hdvd : 2 ^ ℓ ∣ 2 ^ r := Nat.pow_dvd_pow 2 (le_max_right _ _)
  have hcardBits : Fintype.card (Fin ℓ → Bool) = 2 ^ ℓ := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  let eBits : Fin (2 ^ ℓ) ≃ (Fin ℓ → Bool) := (Fintype.equivFinOfCardEq hcardBits).symm
  have : Nonempty (Fin 2 → GF2 r) := ⟨fun _ => 0⟩
  exact
    { Seed := Fin 2 → GF2 r
      fintypeSeed := inferInstance
      decEqSeed := Classical.decEq _
      eval := fun a u => eBits (polyHashEval hr hd hB a u)
      seedPMF := uniformFintypePMF (Fin 2 → GF2 r)
      collision_le := by
        classical
        intro u v huv
        let _ : MeasurableSpace (Fin 2 → GF2 r) := ⊤
        have _ : DiscreteMeasurableSpace (Fin 2 → GF2 r) := ⟨fun _ => trivial⟩
        let uv : Fin 2 → Fin d := ![u, v]
        have hinj : Function.Injective uv := by
          intro i j hij
          fin_cases i <;> fin_cases j
          · rfl
          · exact absurd hij huv
          · exact absurd hij.symm huv
          · rfl
        have hdecomp :
            Finset.univ.filter (fun a : Fin 2 → GF2 r =>
                eBits (polyHashEval hr hd hB a u) = eBits (polyHashEval hr hd hB a v)) =
              Finset.univ.biUnion (fun y : Fin (2 ^ ℓ) =>
                Finset.univ.filter (fun a : Fin 2 → GF2 r =>
                  ∀ i : Fin 2, polyHashEval hr hd hB a (uv i) = y)) := by
          ext a
          rw [Finset.mem_filter, Finset.mem_biUnion]
          simp only [Finset.mem_univ, true_and, Finset.mem_filter]
          constructor
          · intro h
            have heq : polyHashEval hr hd hB a u = polyHashEval hr hd hB a v := eBits.injective h
            refine ⟨polyHashEval hr hd hB a u, fun i => ?_⟩
            fin_cases i
            · rfl
            · exact heq.symm
          · rintro ⟨y, hy⟩
            have h0 : polyHashEval hr hd hB a u = y := hy 0
            have h1 : polyHashEval hr hd hB a v = y := hy 1
            rw [h0, h1]
        have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (2 ^ ℓ))) : Set (Fin (2 ^ ℓ)))
            (fun y => Finset.univ.filter (fun a : Fin 2 → GF2 r =>
              ∀ i : Fin 2, polyHashEval hr hd hB a (uv i) = y)) := by
          intro y₁ _ y₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro a ha1 ha2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha1 ha2
          exact hne ((ha1 0).symm.trans (ha2 0))
        have hcard_mul :
            (Finset.univ.filter (fun a : Fin 2 → GF2 r =>
                eBits (polyHashEval hr hd hB a u) = eBits (polyHashEval hr hd hB a v))).card *
              (2 ^ ℓ) ^ 2 = 2 ^ ℓ * Fintype.card (Fin 2 → GF2 r) := by
          rw [hdecomp, Finset.card_biUnion hdisj, Finset.sum_mul]
          calc
            ∑ y : Fin (2 ^ ℓ),
                (Finset.univ.filter (fun a : Fin 2 → GF2 r =>
                  ∀ i : Fin 2, polyHashEval hr hd hB a (uv i) = y)).card * (2 ^ ℓ) ^ 2
              = ∑ _y : Fin (2 ^ ℓ), Fintype.card (Fin 2 → GF2 r) :=
                Finset.sum_congr rfl fun y _ =>
                  card_filter_polyHashEval_eq hr hd hB hdvd le_rfl hinj (fun _ => y)
            _ = 2 ^ ℓ * Fintype.card (Fin 2 → GF2 r) := by simp [Finset.sum_const]
        have hcard_eq :
            (Finset.univ.filter (fun a : Fin 2 → GF2 r =>
                eBits (polyHashEval hr hd hB a u) = eBits (polyHashEval hr hd hB a v))).card *
              2 ^ ℓ = Fintype.card (Fin 2 → GF2 r) := by
          have h2pos : 0 < 2 ^ ℓ := by positivity
          have hstep :
              (Finset.univ.filter (fun a : Fin 2 → GF2 r =>
                  eBits (polyHashEval hr hd hB a u) = eBits (polyHashEval hr hd hB a v))).card *
                2 ^ ℓ * 2 ^ ℓ = Fintype.card (Fin 2 → GF2 r) * 2 ^ ℓ := by
            linarith [show (2 ^ ℓ) ^ 2 = 2 ^ ℓ * 2 ^ ℓ by ring]
          exact Nat.eq_of_mul_eq_mul_right h2pos hstep
        -- Convert to `PMF.toMeasure`.
        have hmeas :
            (@PMF.toMeasure (Fin 2 → GF2 r) ⊤ (uniformFintypePMF (Fin 2 → GF2 r))
                {a | eBits (polyHashEval hr hd hB a u) = eBits (polyHashEval hr hd hB a v)}).toReal =
              ((Finset.univ.filter (fun a : Fin 2 → GF2 r =>
                  eBits (polyHashEval hr hd hB a u) = eBits (polyHashEval hr hd hB a v))).card : ℝ) /
                (Fintype.card (Fin 2 → GF2 r) : ℝ) := by
          rw [PMF.toMeasure_apply_fintype]
          have hsum :
              ∑ a : Fin 2 → GF2 r,
                  ({a | eBits (polyHashEval hr hd hB a u) = eBits (polyHashEval hr hd hB a v)}).indicator
                    (⇑(uniformFintypePMF (Fin 2 → GF2 r))) a =
                ((Finset.univ.filter (fun a : Fin 2 → GF2 r =>
                    eBits (polyHashEval hr hd hB a u) = eBits (polyHashEval hr hd hB a v))).card : ℝ≥0∞) *
                  (Fintype.card (Fin 2 → GF2 r) : ℝ≥0∞)⁻¹ := by
            have hite : ∀ a : Fin 2 → GF2 r,
                ({a | eBits (polyHashEval hr hd hB a u) = eBits (polyHashEval hr hd hB a v)}).indicator
                    (⇑(uniformFintypePMF (Fin 2 → GF2 r))) a =
                  if eBits (polyHashEval hr hd hB a u) = eBits (polyHashEval hr hd hB a v) then
                    (Fintype.card (Fin 2 → GF2 r) : ℝ≥0∞)⁻¹ else 0 := fun a => by
              by_cases h : eBits (polyHashEval hr hd hB a u) = eBits (polyHashEval hr hd hB a v)
              · rw [Set.indicator_of_mem h, uniformFintypePMF_apply]
                simp only [h, ↓reduceIte]
              · rw [Set.indicator_of_notMem h]
                simp only [h, ↓reduceIte]
            simp_rw [hite, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          rw [hsum, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
            ENNReal.toReal_natCast, div_eq_mul_inv]
        rw [hmeas]
        have hSeed_pos : (0 : ℝ) < (Fintype.card (Fin 2 → GF2 r) : ℝ) :=
          Nat.cast_pos.mpr Fintype.card_pos
        have hcardR :
            ((Finset.univ.filter (fun a : Fin 2 → GF2 r =>
                eBits (polyHashEval hr hd hB a u) = eBits (polyHashEval hr hd hB a v))).card : ℝ) *
              (2 : ℝ) ^ ℓ = (Fintype.card (Fin 2 → GF2 r) : ℝ) := by
          exact_mod_cast hcard_eq
        have heq_inv :
            ((Finset.univ.filter (fun a : Fin 2 → GF2 r =>
                eBits (polyHashEval hr hd hB a u) = eBits (polyHashEval hr hd hB a v))).card : ℝ) /
              (Fintype.card (Fin 2 → GF2 r) : ℝ) = ((2 : ℝ) ^ ℓ)⁻¹ := by
          rw [div_eq_iff hSeed_pos.ne']
          symm
          rw [inv_mul_eq_iff_eq_mul₀ (by positivity : (2 : ℝ) ^ ℓ ≠ 0)]
          linarith
        exact le_of_eq heq_inv }

/-- Exact seed bit length of `affineGF2Hash d ℓ`: `2 * max ⌈log₂ d⌉ ℓ` bits. -/
theorem affineGF2Hash_seed_bits (d ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    Nat.clog 2 (Fintype.card (affineGF2Hash d ℓ hℓ).Seed) = 2 * max (Nat.clog 2 d) ℓ := by
  have hr : 1 ≤ max (Nat.clog 2 d) ℓ := le_trans hℓ (le_max_right _ _)
  exact polyHash_seed_bits (max (Nat.clog 2 d) ℓ) 2 hr

/-- **Explicit Finite Reachable State Encoding for `twoPhaseAlg`** on length-`n` streams:
* `phase1`: hash seed `h`, clock `s ∈ Fin (n₁ + 1)`, and `ℓ` counters shifted by `+K₁` into
  `Fin (2 K₁ + n₁ + 1)` (representing `[-K₁, K₁ + n₁]`).
* `phase2`: hash seed `h`, Phase-2 offset clock `s - n₁ ∈ Fin (n₂ + 1)`, signature
  `b : Fin ℓ → Bool`, counter shifted by `+K₂` into `Fin (2 K₂ + n₂ + 1)` (representing
  `[-K₂, K₂ + n₂]`), and candidate `R : Option (Fin d)`. -/
abbrev TwoPhaseFiniteState (Seed : Type) (d n ℓ K₁ K₂ : ℕ) : Type :=
  (Seed × Fin (twoPhase_n1 n + 1) × (Fin ℓ → Fin (2 * K₁ + twoPhase_n1 n + 1))) ⊕
  (Seed × Fin (twoPhase_n2 n + 1) × (Fin ℓ → Bool) × Fin (2 * K₂ + twoPhase_n2 n + 1) ×
    Option (Fin d))

/-- Decode a finite reachable state into `TwoPhaseState`. -/
def TwoPhaseFiniteState.toState {Seed : Type} {d n ℓ K₁ K₂ : ℕ} :
    TwoPhaseFiniteState Seed d n ℓ K₁ K₂ → TwoPhaseState Seed d ℓ
  | Sum.inl (h, s, A) => TwoPhaseState.phase1 h s.1 (fun j => ((A j).1 : ℤ) - (K₁ : ℤ))
  | Sum.inr (h, sOff, b, C, R) =>
      TwoPhaseState.phase2 h (twoPhase_n1 n + sOff.1) b ((C.1 : ℤ) - (K₂ : ℤ)) R

lemma TwoPhaseFiniteState.toState_injective {Seed : Type} {d n ℓ K₁ K₂ : ℕ} :
    Function.Injective (@TwoPhaseFiniteState.toState Seed d n ℓ K₁ K₂) := by
  rintro (⟨h₁, s₁, A₁⟩ | ⟨h₁, s₁, b₁, C₁, R₁⟩) (⟨h₂, s₂, A₂⟩ | ⟨h₂, s₂, b₂, C₂, R₂⟩) heq
  · simp only [TwoPhaseFiniteState.toState, TwoPhaseState.phase1.injEq] at heq
    rcases heq with ⟨rfl, hs, hA⟩
    have hAeq : A₁ = A₂ := by
      funext j
      have hj : ((A₁ j).1 : ℤ) - (K₁ : ℤ) = ((A₂ j).1 : ℤ) - (K₁ : ℤ) := congrFun hA j
      exact Fin.ext (by omega)
    exact congrArg Sum.inl (Prod.ext rfl (Prod.ext (Fin.ext hs) hAeq))
  · simp [TwoPhaseFiniteState.toState] at heq
  · simp [TwoPhaseFiniteState.toState] at heq
  · simp only [TwoPhaseFiniteState.toState, TwoPhaseState.phase2.injEq] at heq
    rcases heq with ⟨rfl, hs, rfl, hC, rfl⟩
    have hs' : s₁.1 = s₂.1 := by omega
    have hC' : C₁.1 = C₂.1 := by omega
    congr 1
    exact Prod.ext rfl (Prod.ext (Fin.ext hs') (Prod.ext rfl (Prod.ext (Fin.ext hC') rfl)))

/-- Exact Phase-1 `twoPhase_bitSum` range bound: `0 ≤ bitSum l j ≤ l.length`. -/
private lemma twoPhase_bitSum_bounds {d ℓ : ℕ} (evalH : Fin d → (Fin ℓ → Bool))
    (l : EventStream (Fin d)) (j : Fin ℓ) :
    0 ≤ twoPhase_bitSum evalH l j ∧ twoPhase_bitSum evalH l j ≤ (l.length : ℤ) := by
  induction l with
  | nil => simp [twoPhase_bitSum]
  | cons x rest ih =>
    simp only [twoPhase_bitSum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    split_ifs <;> omega

/-- Exact Phase-2 `twoPhase_run2` counter range bound: `C₀ ≤ (run2 ... (C₀, R₀) l).1 ≤ C₀ + l.length`. -/
private lemma twoPhase_run2_counter_bounds {d ℓ : ℕ} (evalH : Fin d → (Fin ℓ → Bool))
    (b : Fin ℓ → Bool) (τ : ℕ) (st₀ : ℤ × Option (Fin d)) (l : EventStream (Fin d)) :
    st₀.1 ≤ (twoPhase_run2 evalH b τ st₀ l).1 ∧
      (twoPhase_run2 evalH b τ st₀ l).1 ≤ st₀.1 + (l.length : ℤ) := by
  induction l generalizing st₀ with
  | nil => simp [twoPhase_run2]
  | cons x rest ih =>
    have hstep : st₀.1 ≤ (twoPhase_step2 evalH b τ st₀ x).1 ∧
        (twoPhase_step2 evalH b τ st₀ x).1 ≤ st₀.1 + 1 := by
      unfold twoPhase_step2
      split_ifs
      · dsimp only; omega
      · omega
    have hih := ih (twoPhase_step2 evalH b τ st₀ x)
    have hcons : twoPhase_run2 evalH b τ st₀ (x :: rest) =
        twoPhase_run2 evalH b τ (twoPhase_step2 evalH b τ st₀ x) rest := rfl
    rw [hcons, List.length_cons, Nat.cast_add, Nat.cast_one]
    constructor <;> omega

/-- **Theorem D.2 Reachability Support Bound**: on EVERY length-`n` stream `σ` and at EVERY step
`t ≤ n`, EVERY state in the support of `(twoPhaseAlg ... H).stateAfter (σ.take t)` belongs to the
finite reachable state space `TwoPhaseFiniteState H.Seed d n ℓ K₁ K₂`! -/
theorem twoPhaseAlg_reachable_in_finiteState {d n : ℕ} {ε δ β : ℝ}
    (hn : 20 ≤ n) (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (H : PairwiseCollisionHash d (twoPhase_ell n δ β))
    {σ : EventStream (Fin d)} (hlen : σ.length = n) {t : ℕ} (ht : t ≤ n)
    {st : TwoPhaseState H.Seed d (twoPhase_ell n δ β)}
    (hsupp : (twoPhaseAlg hn hε0 hδ0 hδ1 hβ0 hβ1 H).stateAfter (σ.take t) st ≠ 0) :
    ∃ fs : TwoPhaseFiniteState H.Seed d n (twoPhase_ell n δ β)
        (twoPhase_K1 n ε δ β) (twoPhase_K2 ε δ),
      fs.toState = st := by
  let ℓ := twoPhase_ell n δ β
  let n₁ := twoPhase_n1 n
  let n₂ := twoPhase_n2 n
  let τ := twoPhase_tau ε δ
  let K₁ := twoPhase_K1 n ε δ β
  let K₂ := twoPhase_K2 ε δ
  have hℓ : 1 ≤ ℓ := (twoPhase_ell_bounds hn hδ0 hδ1 hβ0 hβ1).1
  have hεℓ : 0 < ε / (ℓ : ℝ) := div_pos hε0 (by exact_mod_cast hℓ)
  let μ₁ := iidPMF ℓ (discLapPMF (ε / (ℓ : ℝ)) hεℓ)
  let μ₂ := discLapPMF ε hε0
  have hst_eq : (twoPhaseAlg hn hε0 hδ0 hδ1 hβ0 hβ1 H).stateAfter (σ.take t) =
      ((twoPhaseAlg hn hε0 hδ0 hδ1 hβ0 hβ1 H).intrusionJoint σ t).map Prod.fst :=
    ((twoPhaseAlg hn hε0 hδ0 hδ1 hβ0 hβ1 H).intrusionJoint_map_fst σ t).symm
  rw [hst_eq, twoPhaseAlg_intrusionJoint_eq hn hε0 hδ0 hδ1 hβ0 hβ1 H σ hlen t ht] at hsupp
  simp only [PMF.map_bind, PMF.map_comp] at hsupp
  -- Extract witness `(h, Z₁, Z₁', Z₂, Zout)` from `hsupp ≠ 0` using `PMF.mem_support_iff`.
  have hmem : st ∈ ((H.seedPMF.bind fun h => μ₁.bind fun Z₁ => μ₁.bind fun Z₁' => μ₂.bind fun Z₂ =>
      μ₂.map (Prod.fst ∘ fun Zout =>
        let b : Fin ℓ → Bool := fun j =>
          decide ((n₁ : ℤ) ≤ 2 * (clipInt K₁ (Z₁ j) + twoPhase_bitSum (H.eval h) (σ.take n₁) j +
            clipInt K₁ (Z₁' j)))
        let st_n := twoPhase_run2 (H.eval h) b τ (clipInt K₂ Z₂, none) (σ.drop n₁)
        let Y : Option (Fin d) :=
          if st_n.2 ≠ none ∧ (2 * τ : ℤ) ≤ st_n.1 + clipInt K₂ Zout then st_n.2 else none
        let M_t : TwoPhaseState H.Seed d ℓ :=
          if t < n₁ then
            TwoPhaseState.phase1 h t (fun j => clipInt K₁ (Z₁ j) + twoPhase_bitSum (H.eval h) (σ.take t) j)
          else
            let st_t := twoPhase_run2 (H.eval h) b τ (clipInt K₂ Z₂, none) ((σ.drop n₁).take (t - n₁))
            TwoPhaseState.phase2 h t b st_t.1 st_t.2
        (M_t, Y))).support) :=
    (PMF.mem_support_iff _ st).mpr hsupp
  simp only [PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image,
    Function.comp_apply] at hmem
  rcases hmem with ⟨h, _, Z₁, _, Z₁', _, Z₂, _, Zout, _, heq⟩
  subst heq
  by_cases ht1 : t < n₁
  · simp only [ht1, ↓reduceIte]
    have hlen_t : (σ.take t).length ≤ n₁ := by
      have := List.length_take_le t σ; omega
    refine ⟨Sum.inl (h, ⟨t, by omega⟩, fun j =>
        ⟨(clipInt K₁ (Z₁ j) + twoPhase_bitSum (H.eval h) (σ.take t) j + (K₁ : ℤ)).toNat, ?_⟩), ?_⟩
    · have hcl := clipInt_mem K₁ (Z₁ j)
      have hbs := twoPhase_bitSum_bounds (H.eval h) (σ.take t) j
      have hnonneg : 0 ≤ clipInt K₁ (Z₁ j) + twoPhase_bitSum (H.eval h) (σ.take t) j + (K₁ : ℤ) := by
        omega
      have hhi : clipInt K₁ (Z₁ j) + twoPhase_bitSum (H.eval h) (σ.take t) j + (K₁ : ℤ) ≤
          (2 * K₁ + n₁ : ℤ) := by omega
      have : ((clipInt K₁ (Z₁ j) + twoPhase_bitSum (H.eval h) (σ.take t) j + (K₁ : ℤ)).toNat : ℤ) =
          clipInt K₁ (Z₁ j) + twoPhase_bitSum (H.eval h) (σ.take t) j + (K₁ : ℤ) :=
        Int.toNat_of_nonneg hnonneg
      omega
    · simp only [TwoPhaseFiniteState.toState, TwoPhaseState.phase1.injEq, true_and]
      funext j
      have hcl := clipInt_mem K₁ (Z₁ j)
      have hbs := twoPhase_bitSum_bounds (H.eval h) (σ.take t) j
      have hnonneg : 0 ≤ clipInt K₁ (Z₁ j) + twoPhase_bitSum (H.eval h) (σ.take t) j + (K₁ : ℤ) := by
        omega
      have htn : ((clipInt K₁ (Z₁ j) + twoPhase_bitSum (H.eval h) (σ.take t) j + (K₁ : ℤ)).toNat : ℤ) =
          clipInt K₁ (Z₁ j) + twoPhase_bitSum (H.eval h) (σ.take t) j + (K₁ : ℤ) :=
        Int.toNat_of_nonneg hnonneg
      rw [htn]; ring
  · simp only [ht1, ↓reduceIte]
    set b : Fin ℓ → Bool := fun j =>
      decide ((n₁ : ℤ) ≤ 2 * (clipInt K₁ (Z₁ j) + twoPhase_bitSum (H.eval h) (σ.take n₁) j +
        clipInt K₁ (Z₁' j)))
    set st_t := twoPhase_run2 (H.eval h) b τ (clipInt K₂ Z₂, none) ((σ.drop n₁).take (t - n₁))
    have hlen_off : ((σ.drop n₁).take (t - n₁)).length ≤ n₂ := by
      have h1 := List.length_take_le (t - n₁) (σ.drop n₁)
      have h2 : n₁ + n₂ = n := by unfold n₁ n₂ twoPhase_n1 twoPhase_n2; omega
      omega
    have hcl := clipInt_mem K₂ Z₂
    have hcb := twoPhase_run2_counter_bounds (H.eval h) b τ (clipInt K₂ Z₂, none)
      ((σ.drop n₁).take (t - n₁))
    have hnonneg : 0 ≤ st_t.1 + (K₂ : ℤ) := by dsimp only [st_t]; omega
    have htn : ((st_t.1 + (K₂ : ℤ)).toNat : ℤ) = st_t.1 + (K₂ : ℤ) := Int.toNat_of_nonneg hnonneg
    have ht_off : t - n₁ < n₂ + 1 := by unfold n₁ n₂ twoPhase_n1 twoPhase_n2; omega
    refine ⟨Sum.inr (h, ⟨t - n₁, ht_off⟩, b, ⟨(st_t.1 + (K₂ : ℤ)).toNat, ?_⟩, st_t.2), ?_⟩
    · dsimp only [st_t] at hcb hnonneg htn ⊢
      omega
    · simp only [TwoPhaseFiniteState.toState, TwoPhaseState.phase2.injEq, true_and, and_true]
      refine ⟨by omega, ?_⟩
      rw [htn]; ring

/-- **Theorem D.2 Exact Reachable Space Bound (in bits)** charging seed, clock, Phase-1 vector,
Phase-2 signature, counter, and candidate:
`⌈log₂ |TwoPhaseFiniteState|⌉ ≤ 1 + ⌈log₂ |Seed|⌉ + max (Phase-1 bits) (Phase-2 bits)`. -/
theorem twoPhaseFiniteState_space_bits (Seed : Type) [Fintype Seed] (d n ℓ K₁ K₂ : ℕ) :
    Nat.clog 2 (Fintype.card (TwoPhaseFiniteState Seed d n ℓ K₁ K₂)) ≤
      1 + Nat.clog 2 (Fintype.card Seed) +
        max
          (Nat.clog 2 (twoPhase_n1 n + 1) + ℓ * Nat.clog 2 (2 * K₁ + twoPhase_n1 n + 1))
          (Nat.clog 2 (twoPhase_n2 n + 1) + ℓ + Nat.clog 2 (2 * K₂ + twoPhase_n2 n + 1) +
            Nat.clog 2 (d + 1)) := by
  refine (Nat.clog_le_iff_le_pow (by norm_num)).mpr ?_
  set P1 := Nat.clog 2 (twoPhase_n1 n + 1) + ℓ * Nat.clog 2 (2 * K₁ + twoPhase_n1 n + 1)
  set P2 := Nat.clog 2 (twoPhase_n2 n + 1) + ℓ + Nat.clog 2 (2 * K₂ + twoPhase_n2 n + 1) +
      Nat.clog 2 (d + 1)
  have hS : Fintype.card Seed ≤ 2 ^ Nat.clog 2 (Fintype.card Seed) :=
    Nat.le_pow_clog (by norm_num) _
  have h1 :
      Fintype.card (Fin (twoPhase_n1 n + 1) × (Fin ℓ → Fin (2 * K₁ + twoPhase_n1 n + 1))) ≤
        2 ^ P1 := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      pow_add, pow_mul']
    exact Nat.mul_le_mul (Nat.le_pow_clog (by norm_num) _)
      (Nat.pow_le_pow_left (Nat.le_pow_clog (by norm_num) _) ℓ)
  have h2 :
      Fintype.card (Fin (twoPhase_n2 n + 1) × (Fin ℓ → Bool) × Fin (2 * K₂ + twoPhase_n2 n + 1) ×
        Option (Fin d)) ≤ 2 ^ P2 := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_option]
    rw [show P2 = Nat.clog 2 (twoPhase_n2 n + 1) + (ℓ + (Nat.clog 2 (2 * K₂ + twoPhase_n2 n + 1) +
      Nat.clog 2 (d + 1))) by omega]
    rw [pow_add, pow_add, pow_add]
    exact Nat.mul_le_mul (Nat.le_pow_clog (by norm_num) _)
      (Nat.mul_le_mul le_rfl (Nat.mul_le_mul (Nat.le_pow_clog (by norm_num) _)
        (Nat.le_pow_clog (by norm_num) _)))
  have hle1 : 2 ^ P1 ≤ 2 ^ max P1 P2 := Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
  have hle2 : 2 ^ P2 ≤ 2 ^ max P1 P2 := Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
  rw [Fintype.card_sum]
  rw [Fintype.card_prod (α := Seed), Fintype.card_prod (α := Seed)]
  have hsum :
      Fintype.card Seed *
          Fintype.card (Fin (twoPhase_n1 n + 1) × (Fin ℓ → Fin (2 * K₁ + twoPhase_n1 n + 1))) +
        Fintype.card Seed *
          Fintype.card (Fin (twoPhase_n2 n + 1) × (Fin ℓ → Bool) ×
            Fin (2 * K₂ + twoPhase_n2 n + 1) × Option (Fin d)) ≤
      2 * (2 ^ Nat.clog 2 (Fintype.card Seed) * 2 ^ max P1 P2) := by
    have ha := Nat.mul_le_mul hS (h1.trans hle1)
    have hb := Nat.mul_le_mul hS (h2.trans hle2)
    omega
  calc
    _ ≤ 2 * (2 ^ Nat.clog 2 (Fintype.card Seed) * 2 ^ max P1 P2) := hsum
    _ = 2 ^ (1 + Nat.clog 2 (Fintype.card Seed) + max P1 P2) := by
      rw [pow_add, pow_add, pow_one, mul_assoc]

/-- Explicit conservative `d`-independent sufficient stream length
`n₀(ε, δ, β) = ⌈10000 (ln(20/(ε min(δ,β))))² / ε⌉₊` for Theorem D.2
(an explicit `O((1/ε) log²(1/(ε min(δ, β))))` sufficient threshold establishing `d`-independence;
weaker than the paper's displayed `Θ` rate, which is not certified here). -/
noncomputable def twoPhase_minN (ε δ β : ℝ) : ℕ :=
  ⌈(10000 : ℝ) * (Real.log (20 / (ε * min δ β))) ^ 2 / ε⌉₊

/-- **Explicit `d`-Independent Stream-Length Sufficiency Lemma (Theorem D.2)**:
for every `ε ∈ (0, 1]`, `δ ∈ (0, 1/2)`, `β ∈ (0, 1/2)`, and every `n ≥ twoPhase_minN ε δ β`,
all three utility preconditions of `twoPhaseAlg_utility` hold automatically! -/
theorem twoPhase_sufficient_n {ε δ β : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    {n : ℕ} (hn_min : twoPhase_minN ε δ β ≤ n) :
    20 ≤ n ∧
    ((60 * (twoPhase_ell n δ β : ℝ)) / ε) *
      Real.log (8 * (twoPhase_ell n δ β : ℝ) / β) ≤ (n : ℝ) ∧
    (10 / 3 : ℝ) * (2 * (twoPhase_tau ε δ : ℝ) + (2 / ε) * Real.log (8 / β)) ≤ (n : ℝ) := by
  set m : ℝ := min δ β
  have hm0 : 0 < m := lt_min hδ0 hβ0
  have hm_lt : m < 1 / 2 := (min_le_left δ β).trans_lt hδ1
  set A : ℝ := 20 / (ε * m)
  have hA_gt40 : (40 : ℝ) < A := by
    dsimp only [A]
    rw [lt_div_iff₀ (mul_pos hε0 hm0)]
    nlinarith
  set L : ℝ := Real.log A
  have hL_gt3 : (3 : ℝ) < L := by
    have he1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have he3 : Real.exp 3 < 40 := by
      have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
      rw [h3]
      have hpos : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
      nlinarith [sq_nonneg (Real.exp 1)]
    rw [← Real.log_exp 3]
    exact Real.log_lt_log (Real.exp_pos 3) (he3.trans hA_gt40)
  set n₀R : ℝ := (10000 : ℝ) * L ^ 2 / ε
  have hn₀_pos : 0 < n₀R := by positivity
  have hn_ge_n₀R : n₀R ≤ (n : ℝ) :=
    (Nat.le_ceil n₀R).trans (by exact_mod_cast hn_min)
  have hn_ge20 : 20 ≤ n := by
    have h90k : (20 : ℝ) ≤ n₀R := by
      dsimp only [n₀R]
      rw [le_div_iff₀ hε0]
      nlinarith
    exact_mod_cast (h90k.trans hn_ge_n₀R)
  have hL_lt_A : L < A := lt_of_le_of_lt (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
  have hn₀_lt_A6 : n₀R < A ^ 6 := by
    have h10k : (10000 : ℝ) < A ^ 3 := by nlinarith [sq_nonneg A]
    have hL2 : L ^ 2 < A ^ 2 := by nlinarith
    have hinvε : 1 / ε < A := by
      dsimp only [A]
      rw [div_lt_div_iff₀ hε0 (mul_pos hε0 hm0)]
      nlinarith
    have heq : n₀R = (10000 : ℝ) * L ^ 2 * (1 / ε) := by dsimp only [n₀R]; ring
    rw [heq]
    have h1 : (10000 : ℝ) * L ^ 2 < A ^ 3 * A ^ 2 :=
      mul_lt_mul'' h10k hL2 (by positivity) (by positivity)
    have h2 : (10000 : ℝ) * L ^ 2 * (1 / ε) < (A ^ 3 * A ^ 2) * A :=
      mul_lt_mul'' h1 hinvε (by positivity) (by positivity)
    linarith [show (A ^ 3 * A ^ 2) * A = A ^ 6 by ring]
  set u : ℝ := (n : ℝ) / n₀R
  have hu_ge1 : 1 ≤ u := (one_le_div hn₀_pos).mpr hn_ge_n₀R
  set s : ℝ := Real.sqrt u
  have hs_ge1 : 1 ≤ s := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hu_ge1
  have hs_sq : s ^ 2 = u := Real.sq_sqrt (by linarith)
  have hlog_s : Real.log s ≤ s := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hlog_u : Real.log u ≤ 2 * s := by
    rw [← hs_sq, Real.log_pow]; push_cast; linarith
  have hlog_n : Real.log (n : ℝ) < 2 * s + 6 * L := by
    have hneq : (n : ℝ) = u * n₀R := (div_mul_cancel₀ _ hn₀_pos.ne').symm
    rw [hneq, Real.log_mul (by linarith) hn₀_pos.ne']
    have hln₀ : Real.log n₀R < 6 * L := by
      have h1 : Real.log n₀R < Real.log (A ^ 6) := Real.log_lt_log hn₀_pos hn₀_lt_A6
      simpa [Real.log_pow] using h1
    linarith
  -- Bound `ℓ = twoPhase_ell n δ β` by `30 * L * s`.
  set ℓ : ℕ := twoPhase_ell n δ β
  have hℓ_ge1 : 1 ≤ ℓ := (twoPhase_ell_bounds hn_ge20 hδ0 hδ1 hβ0 hβ1).1
  have hℓ_le : (ℓ : ℝ) ≤ 30 * L * s := by
    set M : ℕ := ⌈10 * ((n + 1 : ℝ) ^ 2) / m⌉₊
    have hM_lt : (M : ℝ) ≤ 20 * (n : ℝ) ^ 2 / m := by
      have h1 : (M : ℝ) < 10 * ((n + 1 : ℝ) ^ 2) / m + 1 := Nat.ceil_lt_add_one (by positivity)
      have hnR : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge20
      have h2 : 10 * ((n + 1 : ℝ) ^ 2) + m ≤ 20 * (n : ℝ) ^ 2 := by nlinarith
      have h3 : 10 * ((n + 1 : ℝ) ^ 2) / m + 1 ≤ 20 * (n : ℝ) ^ 2 / m := by
        rw [div_add_one hm0.ne']
        exact div_le_div_of_nonneg_right h2 hm0.le
      linarith
    have hpow_lt : 2 ^ (ℓ - 1) < M := by
      have h1 : ℓ = Nat.clog 2 M := rfl
      exact (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mp (by omega)
    have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have he1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hsq : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_natCast_mul]; norm_num
      nlinarith [Real.exp_pos (1 / 2)]
    have hℓ_logM : ((ℓ - 1 : ℕ) : ℝ) < 2 * Real.log (M : ℝ) := by
      have hpowR : ((2 : ℝ) ^ (ℓ - 1)) < (M : ℝ) := by exact_mod_cast hpow_lt
      have hlog_pow : ((ℓ - 1 : ℕ) : ℝ) * Real.log 2 < Real.log (M : ℝ) := by
        have h := Real.log_lt_log (by positivity) hpowR
        simpa [Real.log_pow] using h
      have hnonneg : (0 : ℝ) ≤ ((ℓ - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hlogM_le : Real.log (M : ℝ) ≤ L + 2 * Real.log (n : ℝ) := by
      have hM_pos : (0 : ℝ) < (M : ℝ) := by
        have : 1 ≤ M := by
          have : 0 < 2 ^ (ℓ - 1) := by positivity
          omega
        exact_mod_cast this
      have h1 : Real.log (M : ℝ) ≤ Real.log (20 * (n : ℝ) ^ 2 / m) :=
        Real.log_le_log hM_pos hM_lt
      have h20m : 20 * (n : ℝ) ^ 2 / m = (20 / m) * (n : ℝ) ^ 2 := by ring
      rw [h20m, Real.log_mul (by positivity) (by positivity), Real.log_pow] at h1
      have h20le : Real.log (20 / m) ≤ L := by
        refine Real.log_le_log (by positivity) ?_
        dsimp only [A]
        rw [div_le_div_iff₀ hm0 (mul_pos hε0 hm0)]
        nlinarith
      push_cast at h1
      linarith
    have hcast : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by
      rw [Nat.cast_sub hℓ_ge1, Nat.cast_one]
    rw [hcast] at hℓ_logM
    nlinarith
  -- Bound `Real.log (8 * ℓ / β)` by `4 * L * s`.
  have hlog_arg : Real.log (8 * (ℓ : ℝ) / β) ≤ 4 * L * s := by
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ_ge1
    have harg_le : 8 * (ℓ : ℝ) / β ≤ 12 * A ^ 2 * s := by
      have hm_le_β : m ≤ β := min_le_right δ β
      have h1 : 8 * (ℓ : ℝ) / β ≤ 8 * (30 * L * s) / m := by
        calc
          8 * (ℓ : ℝ) / β ≤ 8 * (30 * L * s) / β :=
            div_le_div_of_nonneg_right (by linarith) hβ0.le
          _ ≤ 8 * (30 * L * s) / m :=
            div_le_div_of_nonneg_left (by positivity) hm0 hm_le_β
      have h20m_le : 20 / m ≤ A := by
        dsimp only [A]; rw [div_le_div_iff₀ hm0 (mul_pos hε0 hm0)]; nlinarith
      have h2 : 8 * (30 * L * s) / m = 12 * (20 / m) * L * s := by ring
      rw [h2] at h1
      have h3 : 12 * (20 / m) * L * s ≤ 12 * A * A * s := by
        have ha : (20 / m) * L ≤ A * A := mul_le_mul h20m_le hL_lt_A.le (by linarith) (by linarith)
        nlinarith
      linarith [show 12 * A * A * s = 12 * A ^ 2 * s by ring]
    have h1 : Real.log (8 * (ℓ : ℝ) / β) ≤ Real.log (12 * A ^ 2 * s) :=
      Real.log_le_log (by positivity) harg_le
    rw [Real.log_mul (by positivity) (by linarith),
        Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
    have hlog12 : Real.log 12 < 3 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have hsum := Real.sum_le_exp_of_nonneg (x := (3 : ℝ)) (by norm_num) 4
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial, Nat.cast_one, pow_zero, pow_one, div_one] at hsum
      norm_num at hsum
      linarith
    push_cast at h1
    nlinarith
  -- Condition 2: `((60 * ℓ) / ε) * Real.log (8 * ℓ / β) ≤ n`.
  have hp1 : ((60 * (ℓ : ℝ)) / ε) * Real.log (8 * (ℓ : ℝ) / β) ≤ (n : ℝ) := by
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ_ge1
    have hlog_nn : 0 ≤ Real.log (8 * (ℓ : ℝ) / β) := by
      refine Real.log_nonneg ((one_le_div hβ0).mpr ?_)
      have hℓ1R : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ_ge1
      linarith
    have hprod : ((60 * (ℓ : ℝ)) / ε) * Real.log (8 * (ℓ : ℝ) / β) ≤
        ((60 * (30 * L * s)) / ε) * (4 * L * s) :=
      mul_le_mul (div_le_div_of_nonneg_right (by linarith) hε0.le) hlog_arg hlog_nn (by positivity)
    have h7200 : ((60 * (30 * L * s)) / ε) * (4 * L * s) = 7200 * (L ^ 2 * u / ε) := by
      rw [← hs_sq]; ring
    have hn_eq : (n : ℝ) = 10000 * (L ^ 2 * u / ε) := by
      have : (n : ℝ) = n₀R * u := (mul_div_cancel₀ _ hn₀_pos.ne').symm
      rw [this]; dsimp only [n₀R]; ring
    rw [h7200] at hprod
    rw [hn_eq]
    have hpos : 0 ≤ L ^ 2 * u / ε := by positivity
    linarith
  -- Condition 3: `(10 / 3) * (2 * τ + (2 / ε) * Real.log (8 / β)) ≤ n`.
  have hp2 : (10 / 3 : ℝ) * (2 * (twoPhase_tau ε δ : ℝ) + (2 / ε) * Real.log (8 / β)) ≤ (n : ℝ) := by
    clear hp1 hlog_arg hℓ_le hℓ_ge1 hlog_n hlog_u hlog_s hs_sq hs_ge1 hu_ge1 hn₀_lt_A6 hL_lt_A hn_ge20
    have hlog20δ : Real.log (2 / twoPhase_δ0 δ) ≤ L := by
      refine Real.log_le_log (by unfold twoPhase_δ0; positivity) ?_
      unfold twoPhase_δ0
      have h1 : 2 / (δ / 10) = 20 / δ := by ring
      rw [h1]
      change 20 / δ ≤ 20 / (ε * m)
      rw [div_le_div_iff₀ hδ0 (mul_pos hε0 hm0)]
      have hm_le_δ : m ≤ δ := min_le_left δ β
      nlinarith only [hε0, hε1, hm0, hm_le_δ]
    have hlog8β : Real.log (8 / β) ≤ L := by
      refine Real.log_le_log (by positivity) ?_
      change 8 / β ≤ 20 / (ε * m)
      rw [div_le_div_iff₀ hβ0 (mul_pos hε0 hm0)]
      have hm_le_β : m ≤ β := min_le_right δ β
      nlinarith only [hε0, hε1, hm0, hm_le_β]
    have hτ_le : (twoPhase_tau ε δ : ℝ) ≤ L / ε + 1 := by
      unfold twoPhase_tau
      have h1 : (⌈Real.log (2 / twoPhase_δ0 δ) / ε⌉₊ : ℝ) < Real.log (2 / twoPhase_δ0 δ) / ε + 1 :=
        Nat.ceil_lt_add_one (by
          have : 1 ≤ 2 / twoPhase_δ0 δ := by unfold twoPhase_δ0; rw [one_le_div (by positivity)]; linarith only [hδ0, hδ1]
          exact div_nonneg (Real.log_nonneg this) hε0.le)
      have h2 : Real.log (2 / twoPhase_δ0 δ) / ε ≤ L / ε := div_le_div_of_nonneg_right hlog20δ hε0.le
      linarith only [h1, h2]
    have h1 : (10 / 3 : ℝ) * (2 * (twoPhase_tau ε δ : ℝ) + (2 / ε) * Real.log (8 / β)) ≤
        (10 / 3 : ℝ) * (2 * (L / ε + 1) + 2 * (L / ε)) := by
      have h2 : (2 / ε) * Real.log (8 / β) ≤ 2 * (L / ε) := by
        have := mul_le_mul_of_nonneg_left hlog8β (show (0 : ℝ) ≤ 2 / ε by positivity)
        have heq : (2 / ε) * L = 2 * (L / ε) := by ring
        linarith only [this, heq]
      linarith only [hτ_le, h2]
    have h2 : (10 / 3 : ℝ) * (2 * (L / ε + 1) + 2 * (L / ε)) ≤ n₀R := by
      have h1le : (1 : ℝ) ≤ L / ε := by rw [le_div_iff₀ hε0]; linarith only [hε1, hL_gt3]
      have hLle : L / ε ≤ L ^ 2 / ε := by
        rw [div_le_div_iff_of_pos_right hε0]; nlinarith only [hL_gt3]
      have hn₀eq : n₀R = 10000 * (L ^ 2 / ε) := by dsimp only [n₀R]; ring
      rw [hn₀eq]
      linarith only [h1le, hLle]
    exact h1.trans (h2.trans hn_ge_n₀R)
  exact ⟨hn_ge20, hp1, hp2⟩

/-- **Theorem D.2 (Complete End-to-End Sublinear-Space 1-Intrusion Pan-Private `0.8`-Majority)**:
instantiating `twoPhaseAlg` with the explicit `2r`-bit uniform affine `GF(2^r)` hash family
`affineGF2Hash`, for EVERY `d : ℕ`, `ε ∈ (0, 1]`, `δ ∈ (0, 1/2)`, `β ∈ (0, 1/2)`, and EVERY stream
length `n ≥ twoPhase_minN ε δ β` (a conservative log-squared sufficient threshold, completely
independent of `d`; the sharper displayed `Θ` rate in the paper is not certified here):
1. **1-Intrusion `(ε, δ)`-Pan-Privacy** on ALL length-`n` streams (`PanPrivateFixed`, discrete `⊤`
   σ-algebras on state and output);
2. **`0.8`-Majority Utility** with failure probability strictly `< β` whenever `f_{i*} ≥ 0.8 n`;
3. **Reachable Finite-State Space Bound**: every reachable state at every step `t ≤ n` lies inside
   `TwoPhaseFiniteState`, whose bit length is at most
   `1 + 2 * max ⌈log₂ d⌉ ℓ + max (Phase-1 bits) (Phase-2 bits)` (charging seed, clock, signature,
   counters, and candidate!). -/
theorem theoremD2_endToEnd {d n : ℕ} {ε δ β : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (hn_min : twoPhase_minN ε δ β ≤ n) :
    let ℓ := twoPhase_ell n δ β
    have hn20 : 20 ≤ n := (twoPhase_sufficient_n hε0 hε1 hδ0 hδ1 hβ0 hβ1 hn_min).1
    have hℓ1 : 1 ≤ ℓ := (twoPhase_ell_bounds hn20 hδ0 hδ1 hβ0 hβ1).1
    let H := affineGF2Hash d ℓ hℓ1
    let A := twoPhaseAlg hn20 hε0 hδ0 hδ1 hβ0 hβ1 H
    let _ : MeasurableSpace (TwoPhaseState H.Seed d ℓ) := ⊤
    let _ : MeasurableSpace (Option (Fin d)) := ⊤
    PanPrivateFixed A n ε δ ∧
    (∀ (σ : EventStream (Fin d)) (iStar : Fin d), σ.length = n →
      (4 / 5 : ℝ) * (n : ℝ) ≤ (σ.count iStar : ℝ) →
      ((A.eval σ).toMeasure {y | y ≠ some iStar}).toReal < β) ∧
    (∀ (σ : EventStream (Fin d)) (t : ℕ) (st : TwoPhaseState H.Seed d ℓ),
      σ.length = n → t ≤ n → A.stateAfter (σ.take t) st ≠ 0 →
      ∃ fs : TwoPhaseFiniteState H.Seed d n ℓ (twoPhase_K1 n ε δ β) (twoPhase_K2 ε δ),
        fs.toState = st) ∧
    Nat.clog 2 (Fintype.card (TwoPhaseFiniteState H.Seed d n ℓ
        (twoPhase_K1 n ε δ β) (twoPhase_K2 ε δ))) ≤
      1 + 2 * max (Nat.clog 2 d) ℓ +
        max
          (Nat.clog 2 (twoPhase_n1 n + 1) +
            ℓ * Nat.clog 2 (2 * twoPhase_K1 n ε δ β + twoPhase_n1 n + 1))
          (Nat.clog 2 (twoPhase_n2 n + 1) + ℓ +
            Nat.clog 2 (2 * twoPhase_K2 ε δ + twoPhase_n2 n + 1) + Nat.clog 2 (d + 1)) := by
  intro ℓ hn20 hℓ1 H A _ _
  obtain ⟨_, hn_p1, hn_p2⟩ := twoPhase_sufficient_n hε0 hε1 hδ0 hδ1 hβ0 hβ1 hn_min
  refine ⟨twoPhaseAlg_panPrivate hn20 hε0 hε1 hδ0 hδ1 hβ0 hβ1 H,
    fun σ iStar hlen hmaj =>
      twoPhaseAlg_utility hn20 hε0 hε1 hδ0 hδ1 hβ0 hβ1 H hn_p1 hn_p2 hlen hmaj,
    fun σ t st hlen ht hsupp =>
      twoPhaseAlg_reachable_in_finiteState hn20 hε0 hδ0 hδ1 hβ0 hβ1 H hlen ht hsupp, ?_⟩
  have hsp := twoPhaseFiniteState_space_bits H.Seed d n ℓ (twoPhase_K1 n ε δ β) (twoPhase_K2 ε δ)
  rw [affineGF2Hash_seed_bits d ℓ hℓ1] at hsp
  exact hsp

end TwoPhasePanPrivateMajority

/-! ### Section 6.7: Compiled Non-Vacuity & Negative-Control Witnesses -/

section CompiledWitnesses

/-- **Negative Control 1**: the zero measure trivially satisfies raw `ApproxDP` at `(0, 0)`, but is
rejected by BOTH probability-guarded predicates `ProbApproxDP` and `ProbPureDP`. -/
theorem witness_negControl_zeroMeasure :
    ApproxDP (fun _ : Unit => (0 : Measure Bool)) (fun _ _ => True) 0 0 ∧
    ¬ ProbApproxDP (fun _ : Unit => (0 : Measure Bool)) (fun _ _ => True) 0 0 ∧
    ¬ ProbPureDP (fun _ : Unit => (0 : Measure Bool)) (fun _ _ => True) 0 := by
  refine ⟨fun _ _ _ _ _ => by simp, ?_, ?_⟩
  · intro h
    have hh := (h.1 ()).measure_univ
    simp at hh
  · intro h
    have hh := (h.1 ()).measure_univ
    simp at hh

/-- **Negative Control 2**: event substitution and add/remove are genuinely distinct relations
(explaining why `EventAdj = EventSubstAdj ∨ EventAddRemoveAdj` is strictly stronger than either
alone in Theorem 3). -/
theorem witness_negControl_eventAdj_separation :
    EventSubstAdj [true] [false] ∧ ¬ EventAddRemoveAdj [true] [false] ∧
    EventAdj [true] [false] := by
  have hsub : EventSubstAdj [true] [false] := by
    refine ⟨rfl, 0, ?_⟩
    rintro (_ | i) hi
    · exact absurd rfl hi
    · simp
  have hnotAR : ¬ EventAddRemoveAdj [true] [false] := by
    rintro (he | ⟨l, r, x, h, g⟩ | ⟨l, r, x, h, g⟩)
    · cases he
    all_goals
      have hh := congrArg List.length h
      have gg := congrArg List.length g
      simp only [List.length_append, List.length_cons, List.length_nil] at hh gg
      omega
  exact ⟨hsub, hnotAR, Or.inl hsub⟩

/-- **Negative Control 3**: on a `OnePerUser` stream of 2 distinct users, a constant hash with
cap `C = 1` overflows (`bucketSum = 1 ≠ 2 = binarySum`), proving why the probabilistic no-overflow
guarantee over the succinct polynomial hash family in `theorem2_bucketCapping_endToEnd` is
essential. -/
theorem witness_negControl_bucket_overflow :
    let σ : UserStream (Fin 2) Bool := [(0, true), (1, true)]
    OnePerUser σ ∧ binarySum σ = 2 ∧
      bucketSum (C := 1) (fun _ : Fin 2 => (0 : Fin 4)) σ = 1 := by
  refine ⟨?_, rfl, ?_⟩
  · unfold OnePerUser; decide
  · unfold bucketSum; decide

/-- **Negative Control 4**: a machine releasing its raw input bit satisfies `PanPrivateFixed` at
`(0, 0)` if given indiscrete `⊥` σ-algebras, but FAILS `PanPrivateFixed` at `(0, 0)` under discrete
`⊤` σ-algebras (validating the measurable-space caveat on `PanPrivate` / `PanPrivateFixed`). -/
theorem witness_negControl_pan_indiscrete_vs_discrete :
    let leak : OnePassStreamingAlg Bool Bool Bool :=
      { init := PMF.pure false, step := fun _ x => PMF.pure x, out := PMF.pure }
    (let _ : MeasurableSpace Bool := ⊥
     PanPrivateFixed leak 1 0 0) ∧
    (let _ : MeasurableSpace Bool := ⊤
     ¬ PanPrivateFixed leak 1 0 0) := by
  intro leak
  constructor
  · intro inst t
    refine ⟨fun _ => inferInstance, le_rfl, le_rfl, ?_⟩
    intro x y _ s hs
    change MeasurableSet[MeasurableSpace.prod (⊥ : MeasurableSpace Bool) (⊥ : MeasurableSpace Bool)] s at hs
    have hb : MeasurableSpace.prod (⊥ : MeasurableSpace Bool) (⊥ : MeasurableSpace Bool) = ⊥ := by
      unfold MeasurableSpace.prod
      rw [MeasurableSpace.comap_bot, MeasurableSpace.comap_bot, sup_idem]
    rw [hb] at hs
    rcases MeasurableSpace.measurableSet_bot_iff.mp hs with rfl | rfl <;> simp
  · intro inst hpan
    have h1 := (hpan ⟨1, by omega⟩).2.2.2
    have hham : HammingAdj (fun _ : Fin 1 => true) (fun _ : Fin 1 => false) := by
      unfold HammingAdj HammingDist
      decide
    have hE : @MeasurableSet (Bool × Bool) (MeasurableSpace.prod ⊤ ⊤) {(true, true)} := by
      have hprod : ({(true, true)} : Set (Bool × Bool)) = {true} ×ˢ {true} := by
        ext ⟨a, b⟩; simp
      rw [hprod]
      exact MeasurableSet.prod trivial trivial
    have hstep := h1 (fun _ => true) (fun _ => false) hham {(true, true)} hE
    dsimp only at hstep
    have hL : (leak.intrusionJoint (List.ofFn (fun _ : Fin 1 => true)) 1) = PMF.pure (true, true) := by
      simp [OnePassStreamingAlg.intrusionJoint, OnePassStreamingAlg.stateAfter,
        OnePassStreamingAlg.suffixOut, OnePassStreamingAlg.runFrom, leak, PMF.map, PMF.pure_bind]
    have hR : (leak.intrusionJoint (List.ofFn (fun _ : Fin 1 => false)) 1) = PMF.pure (false, false) := by
      simp [OnePassStreamingAlg.intrusionJoint, OnePassStreamingAlg.stateAfter,
        OnePassStreamingAlg.suffixOut, OnePassStreamingAlg.runFrom, leak, PMF.map, PMF.pure_bind]
    rw [hL, hR] at hstep
    simp only [PMF.toMeasure_pure, Measure.dirac_apply' _ hE, Set.indicator, Set.mem_singleton_iff,
      ↓reduceIte, Prod.mk.injEq, Bool.false_eq_true, and_self, Real.exp_zero, ENNReal.ofReal_one,
      ENNReal.ofReal_zero, mul_zero, add_zero] at hstep
    exact absurd hstep (by norm_num)

/-- **Non-Vacuity Witness 1 (Theorem 1)**: the parameter regime `T = N = 100, ε = 0.2, Δ = 3`
satisfies all hypotheses of `thm1_param_bounds`, and both `IsDisjNO` and `IsDisjYES` are inhabited
at `(thm1_M 100 0.2 3, thm1_L' 0.2 3)`. -/
theorem witness_nonvac_thm1_params :
    let g := thm1_g 0.2
    let L' := thm1_L' 0.2 3
    let M := thm1_M 100 0.2 3
    (1 ≤ g ∧ 5 ≤ L' ∧ 1 ≤ M ∧ g * (M + L') ≤ 100) ∧
    (∃ A : Fin L' → Finset (Fin M), IsDisjNO M L' A) ∧
    (∃ A : Fin L' → Finset (Fin M), IsDisjYES M L' A) := by
  have hln := log_five_fourths_bounds.1
  have hP := thm1_param_bounds (T := 100) (ε := 0.2) (Δ := 3)
    (by norm_num) (by linarith) (by omega) (by norm_num) (by norm_num)
  have hMpos : 1 ≤ thm1_M 100 0.2 3 := by
    have hMgt : (100 : ℝ) / (2 * (thm1_g 0.2 : ℝ)) < (thm1_M 100 0.2 3 : ℝ) :=
      hP.2.2.2.2.2.2.2.1
    have hgpos : (0 : ℝ) < (thm1_g 0.2 : ℝ) := by exact_mod_cast hP.1
    have hposR : (0 : ℝ) < (thm1_M 100 0.2 3 : ℝ) := lt_trans (by positivity) hMgt
    have : 0 < thm1_M 100 0.2 3 := by exact_mod_cast hposR
    omega
  let u0 : Fin (thm1_M 100 0.2 3) := ⟨0, by omega⟩
  refine ⟨⟨hP.1, hP.2.2.2.1, hMpos, hP.2.2.2.2.2.2.1⟩,
    ⟨fun _ => ∅, fun _ _ _ => Finset.disjoint_empty_left _⟩,
    ⟨fun _ => {u0}, ⟨u0, fun _ => Finset.mem_singleton_self u0, fun _ _ _ => by simp⟩⟩⟩

/-- **Non-Vacuity Witness 2 (Theorem 2)**: `theorem2_bucketCapping_endToEnd` is non-vacuously
instantiated at concrete parameters (`T = 100, N = 100, ε = 1, β = 1/4, Δ = 2000`). -/
theorem witness_nonvac_thm2 :
    ∃ (S : Type) (_ : Fintype S) (_ : Nonempty S) (Alg : MultiPassStreamingAlg (Fin 100 × Bool) S ℤ 1),
      ProbPureDP (fun σ : UserStream (Fin 100) Bool => (Alg.eval σ).toMeasure) UserAddRemoveAdj 1 ∧
      (∀ σ : UserStream (Fin 100) Bool, σ.length ≤ 100 → OnePerUser σ →
        ((Alg.eval σ).toMeasure {y : ℤ | (2000 : ℝ) < |(y : ℝ) - (binarySum σ : ℝ)|}).toReal ≤ 1 / 4) := by
  have hΔ : 32 * Real.log (2 / (1 / 4 : ℝ)) * Real.log (16 * (100 : ℝ) / (1 / 4 : ℝ)) / 1 ≤ 2000 := by
    have hlog8 : Real.log (2 / (1 / 4 : ℝ)) < 3 := by
      have : (2 : ℝ) / (1 / 4 : ℝ) = 8 := by norm_num
      rw [this, Real.log_lt_iff_lt_exp (by norm_num)]
      have hs := Real.sum_le_exp_of_nonneg (x := (3 : ℝ)) (by norm_num) 4
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial, Nat.cast_one, pow_zero, pow_one, div_one] at hs
      norm_num at hs; linarith
    have hlog6400 : Real.log (16 * (100 : ℝ) / (1 / 4 : ℝ)) < 10 := by
      have : 16 * (100 : ℝ) / (1 / 4 : ℝ) = 6400 := by norm_num
      rw [this, Real.log_lt_iff_lt_exp (by norm_num)]
      have he1 : (2.5 : ℝ) < Real.exp 1 := by
        have hs := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) (by norm_num) 4
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.factorial, Nat.cast_one, pow_zero, pow_one, div_one] at hs
        norm_num at hs; linarith
      have h10 : Real.exp 10 = (Real.exp 1) ^ 10 := by rw [← Real.exp_natCast_mul]; norm_num
      rw [h10]
      have hpow : (2.5 : ℝ) ^ 10 < (Real.exp 1) ^ 10 :=
        pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
      norm_num at hpow; linarith
    have hlog8_pos : 0 < Real.log (2 / (1 / 4 : ℝ)) := Real.log_pos (by norm_num)
    have hlog6400_pos : 0 < Real.log (16 * (100 : ℝ) / (1 / 4 : ℝ)) := Real.log_pos (by norm_num)
    nlinarith
  obtain ⟨S, hF, hN, Alg, hDP, hUtil, _⟩ :=
    theorem2_bucketCapping_endToEnd (N := 100) (T := 100) (ε := 1) (β := 1 / 4) (Δ := 2000)
      (by omega) (by norm_num) (by norm_num) (by norm_num) hΔ
  exact ⟨S, hF, hN, Alg, hDP, hUtil⟩

/-- **Non-Vacuity Witness 3 (Theorem 3)**: `BMState.bmPureStreamingAlg_endToEnd` instantiated at
concrete `d = 8, T = 100, ε = 1, β = 1/4`, achieving `spaceBits ≤ 10` bits under full mixed
`EventAdj`. -/
theorem witness_nonvac_thm3 :
    (BMState.bmPureStreamingAlg (d := 8) 100 1).spaceBits ≤ 10 ∧
    ProbPureDP
      (fun σ : {σ : EventStream (Fin 8) // σ.length ≤ 100} =>
        ((BMState.bmPureStreamingAlg (d := 8) 100 1).eval σ.1).toMeasure)
      (fun σ σ' => EventAdj σ.1 σ'.1) 1 := by
  have h := BMState.bmPureStreamingAlg_endToEnd (d := 8) 100 (ε := 1) (β := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num)
  have hsp : Nat.clog 2 8 + Nat.clog 2 101 ≤ 10 := by decide
  exact ⟨h.1.trans hsp, h.2.1⟩

/-- **Non-Vacuity Witness 4 (Theorem D.2)**: `theoremD2_endToEnd` instantiated with `affineGF2Hash`
at `d = 4, ε = 1, δ = 1/4, β = 1/8` and `n = twoPhase_minN 1 (1/4) (1/8)`, demonstrating
simultaneous pan-privacy, `< 1/8` utility failure on a concrete all-`0` stream, reachable
containment in `TwoPhaseFiniteState`, and the explicit finite-state bit bound! -/
theorem witness_nonvac_thmD2 :
    let n := twoPhase_minN 1 (1 / 4) (1 / 8)
    let ℓ := twoPhase_ell n (1 / 4) (1 / 8)
    have hn20 : 20 ≤ n :=
      (twoPhase_sufficient_n (ε := 1) (δ := 1 / 4) (β := 1 / 8)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl).1
    have hℓ1 : 1 ≤ ℓ :=
      (twoPhase_ell_bounds hn20 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
    let H := affineGF2Hash 4 ℓ hℓ1
    let A := twoPhaseAlg (d := 4) (n := n) (ε := 1) (δ := 1 / 4) (β := 1 / 8)
      hn20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) H
    let _ : MeasurableSpace (TwoPhaseState H.Seed 4 ℓ) := ⊤
    let _ : MeasurableSpace (Option (Fin 4)) := ⊤
    PanPrivateFixed A n 1 (1 / 4) ∧
    ((A.eval (List.replicate n (0 : Fin 4))).toMeasure {y | y ≠ some (0 : Fin 4)}).toReal < 1 / 8 ∧
    (∀ (σ : EventStream (Fin 4)) (t : ℕ) (st : TwoPhaseState H.Seed 4 ℓ),
      σ.length = n → t ≤ n → A.stateAfter (σ.take t) st ≠ 0 →
      ∃ fs : TwoPhaseFiniteState H.Seed 4 n ℓ
        (twoPhase_K1 n 1 (1 / 4) (1 / 8)) (twoPhase_K2 1 (1 / 4)),
        fs.toState = st) ∧
    Nat.clog 2 (Fintype.card (TwoPhaseFiniteState H.Seed 4 n ℓ
        (twoPhase_K1 n 1 (1 / 4) (1 / 8)) (twoPhase_K2 1 (1 / 4)))) ≤
      1 + 2 * max (Nat.clog 2 4) ℓ +
        max
          (Nat.clog 2 (twoPhase_n1 n + 1) +
            ℓ * Nat.clog 2 (2 * twoPhase_K1 n 1 (1 / 4) (1 / 8) + twoPhase_n1 n + 1))
          (Nat.clog 2 (twoPhase_n2 n + 1) + ℓ +
            Nat.clog 2 (2 * twoPhase_K2 1 (1 / 4) + twoPhase_n2 n + 1) + Nat.clog 2 (4 + 1)) := by
  intro n ℓ hn20 hℓ1 H A _ _
  have h := theoremD2_endToEnd (d := 4) (n := n) (ε := 1) (δ := 1 / 4) (β := 1 / 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
  refine ⟨h.1, ?_, h.2.2.1, h.2.2.2⟩
  refine h.2.1 (List.replicate n (0 : Fin 4)) (0 : Fin 4) List.length_replicate ?_
  rw [List.count_replicate_self]
  have hnR : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

end CompiledWitnesses

end DPTheory.Papers.Paper07

/-! ### Section 7: Axiom Audit & Automated Allowlist Verification Gate -/

#print axioms DPTheory.Papers.Paper07.two_sided_group_privacy_upper
#print axioms DPTheory.Papers.Paper07.two_sided_group_privacy_lower
#print axioms DPTheory.Papers.Paper07.theorem1_disj_reduction_solves
#print axioms DPTheory.Papers.Paper07.theorem1_multipass_lower_bound
#print axioms DPTheory.Papers.Paper07.binaryMedian_rank_margins
#print axioms DPTheory.Papers.Paper07.card_filter_polyHashEval_eq
#print axioms DPTheory.Papers.Paper07.polyHash_bucket_overflow_card_le
#print axioms DPTheory.Papers.Paper07.discLapPMF_real_tail_le
#print axioms DPTheory.Papers.Paper07.bucketSum_user_sensitivity
#print axioms DPTheory.Papers.Paper07.bucketCappingMech_probPureDP
#print axioms DPTheory.Papers.Paper07.bucketCappingMech_fixedHash_tail
#print axioms DPTheory.Papers.Paper07.theorem2_bucketCapping_endToEnd
#print axioms DPTheory.Papers.Paper07.twoArrayMedianMech_probPureDP
#print axioms DPTheory.Papers.Paper07.twoArrayMedian_rank_error
#print axioms DPTheory.Papers.Paper07.theorem2_binaryMedian_endToEnd
#print axioms DPTheory.Papers.Paper07.BMState.update_one_lipschitz
#print axioms DPTheory.Papers.Paper07.BMState.run_sensitivity_subst
#print axioms DPTheory.Papers.Paper07.BMState.run_sensitivity_addRemove
#print axioms DPTheory.Papers.Paper07.BMState.run_sensitivity_eventAdj
#print axioms DPTheory.Papers.Paper07.BMState.run_count_le_length
#print axioms DPTheory.Papers.Paper07.BMState.run_majority_invariant
#print axioms DPTheory.Papers.Paper07.BMState.bmApproxMech_probApproxDP_eventAdj
#print axioms DPTheory.Papers.Paper07.BMState.bmApproxMech_probApproxDP
#print axioms DPTheory.Papers.Paper07.BMState.bmApproxMech_utility
#print axioms DPTheory.Papers.Paper07.BMState.bmPureMech_probPureDP_eventAdj
#print axioms DPTheory.Papers.Paper07.BMState.bmPureMech_probPureDP
#print axioms DPTheory.Papers.Paper07.BMState.bmPureMech_utility
#print axioms DPTheory.Papers.Paper07.BMState.bmApproxStreamingAlg_endToEnd
#print axioms DPTheory.Papers.Paper07.BMState.bmPureStreamingAlg_endToEnd
#print axioms DPTheory.Papers.Paper07.lemma_paley_zygmund_matrix
#print axioms DPTheory.Papers.Paper07.twinBlock_Fp_identity
#print axioms DPTheory.Papers.Paper07.twinBlock_sym_diff
#print axioms DPTheory.Papers.Paper07.dp_avg_coord_accuracy_le
#print axioms DPTheory.Papers.Paper07.theorem4_master_pan_privacy_bound
#print axioms DPTheory.Papers.Paper07.theorem4_cor_F0
#print axioms DPTheory.Papers.Paper07.theorem4_cor_Fp_superlinear
#print axioms DPTheory.Papers.Paper07.theorem4_cor_lp_norm
#print axioms DPTheory.Papers.Paper07.twoPhase_privacy_collision_bound
#print axioms DPTheory.Papers.Paper07.twoPhase_utility_collision_bound
#print axioms DPTheory.Papers.Paper07.twoPhase_path_independence
#print axioms DPTheory.Papers.Paper07.twoPhase_ideal_coupling_eq
#print axioms DPTheory.Papers.Paper07.twoPhaseAlg_panPrivate
#print axioms DPTheory.Papers.Paper07.twoPhaseAlg_utility
#print axioms DPTheory.Papers.Paper07.affineGF2Hash_seed_bits
#print axioms DPTheory.Papers.Paper07.twoPhaseAlg_reachable_in_finiteState
#print axioms DPTheory.Papers.Paper07.twoPhaseFiniteState_space_bits
#print axioms DPTheory.Papers.Paper07.twoPhase_sufficient_n
#print axioms DPTheory.Papers.Paper07.theoremD2_endToEnd
#print axioms DPTheory.Papers.Paper07.witness_negControl_zeroMeasure
#print axioms DPTheory.Papers.Paper07.witness_negControl_eventAdj_separation
#print axioms DPTheory.Papers.Paper07.witness_negControl_bucket_overflow
#print axioms DPTheory.Papers.Paper07.witness_negControl_pan_indiscrete_vs_discrete
#print axioms DPTheory.Papers.Paper07.witness_nonvac_thm1_params
#print axioms DPTheory.Papers.Paper07.witness_nonvac_thm2
#print axioms DPTheory.Papers.Paper07.witness_nonvac_thm3
#print axioms DPTheory.Papers.Paper07.witness_nonvac_thmD2

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  for (c, ci) in env.constants.map₂.toList do
    if ci.isUnsafe && !(c.toString.endsWith ".ctorIdx._impl") then
      throwError "Paper07 audit gate failed: unsafe declaration {c}"
    if ci.isPartial && !(c.toString.endsWith "._unsafe_rec") then
      throwError "Paper07 audit gate failed: partial declaration {c}"
    if let some impl := Lean.Compiler.getImplementedBy? env c then
      unless impl == c.str "_impl" && c.toString.endsWith ".ctorIdx" do
        throwError "Paper07 audit gate failed: @[implemented_by] declaration {c} -> {impl}"
    if Lean.isExtern env c then
      throwError "Paper07 audit gate failed: @[extern] declaration {c}"
    match ci with
    | .axiomInfo _ =>
      throwError "Paper07 audit gate failed: custom axiom {c} declared in module"
    | .opaqueInfo _ =>
      throwError "Paper07 audit gate failed: opaque declaration {c} declared in module"
    | _ => pure ()
    let axioms ← liftCoreM <| Lean.collectAxioms c
    for ax in axioms do
      if !allowed.contains ax then
        throwError "Paper07 audit gate failed: {c} depends on disallowed axiom {ax}"
    checked := checked + 1
  if checked == 0 then
    throwError "Paper07 audit gate failed: no declarations checked"
  logInfo m!"Paper07_StreamingPanDP automated axiom gate PASSED: {checked} declarations checked; all axioms ⊆ \{propext, Classical.choice, Quot.sound}; zero user-written unsafe/partial/opaque/implemented_by/extern (exempting only compiler-generated ._unsafe_rec and *.ctorIdx._impl)."
