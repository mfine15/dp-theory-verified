/-
Copyright (c) 2026 DPTheory Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DPTheory
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.ZMod.Basic
meta import Lean.Util.CollectAxioms

/-!
# Paper 13 (Open Problem #15): Multi-Message Shuffle Differential Privacy vs. Central Privacy

Formalization of `sources/prob15_book.tex` ("Multi-Message Shuffle Differential Privacy vs.
Central Privacy: Biased Vector Mean Estimation via Public-Coin Domination") on top of the
verified `DPTheory` stack (`DPTheory.Defs`, `DPTheory.Composition`, `DPTheory.Mechanisms`,
`DPTheory.Information`).

## Formalization Scope & Not Formalized

Every definition, lemma, proposition, theorem, and corollary in `sources/prob15_book.tex` is
accounted for honestly below. Note that wiring this module into `lakefile.toml` / `DPTheory.lean`
is intentionally deferred per workspace isolation rules.

### 1. Section 2 (`def:shuffle`): Public-Coin Single-Round `k`-Message Shuffle Model
- **Formalized**:
  - `BoundedMultiset M k`, `padToSym`, `unpadFromSym`, `boundedMultisetEquivSym`.
  - `ShuffleProtocol` (arbitrary asymmetric user randomizers `R_1, ..., R_n`, arbitrary public
    coin `W`, unbounded finite message alphabet `M`, no dropout robustness).
  - `shuffleHist`, `paddedShuffleHist`, `ShuffleProtocol.shuffleViewPMF`,
    `ShuffleProtocol.paddedShuffleViewPMF`.
  - `ShuffleProtocol.IsShuffleDP` defined directly via `DPTheory.ProbApproxDP` under
    `DPTheory.HammingAdj` (probability-guarded so zero-measure vacuity is impossible), plus
    `ShuffleProtocol.IsShuffleDP.padded` via `DPTheory.ApproxDP.postprocess_map`.
- **Modeling note / Scope boundaries (Not formalized)**:
  - `sources/prob15_book.tex` Definition 1 allows arbitrary standard Borel spaces `W, M`; here
    `W` and `M` are arbitrary `[Fintype]` types of unbounded cardinality (covering all
    finite-alphabet / finite-precision protocols with no cap on `|M|` or message bit-length,
    while countably infinite discrete alphabets and uncountable standard Borel spaces for `W`
    and `M` are not formalized, avoiding Borel selection machinery on quotient multiset spaces
    `Sym (Option M) k`).
  - The base finite-seed theorems (`thm_1_biased_vector_mean_mse`, `thm_A1_sharpened_*`,
    `cor_1_*`, `cor_2_*`, `cor_3_*`, `thm_2_*`, `cor_4_*`, `thm_3_*`) additionally take a
    finite analyzer randomness seed `[Fintype ΩA]` with `coinA : PMF ΩA`.
  - To eliminate the `[Fintype ΩA]` restriction over finite views `(W, H)`, Section 5b below
    proves full **arbitrary measurable analyzer lifts**:
    - For vector mean estimation: arbitrary probability-measure kernels
      `A : W → BoundedMultiset M (n * k) → Measure (Fin d → ℝ)` (and pushforwards from any
      measurable space `(ΩA, μA)` via `estMSEAtENN_pushforward`), using extended nonnegative
      loss (`ℝ≥0∞`) to handle infinite second moments and unreachable views cleanly via the
      conditional barycenter reduction (`estMSEAtENN_barycenter_le`).
    - For finite-output Attribute Selection and Parity Learning: arbitrary Markov kernels
      `A : W → BoundedMultiset M (n * k) → PMF β` (and pushforwards from any measurable space
      `(ΩA, μA)`), realized via a finite-view random table (`exists_finite_seed_realizing_kernel`).

### 2. Section 3 (`lem:domination`, `lem:clipping`, `lem:level1`, `lem:chi2`, `thm:vecmean`)
- **Formalized from first principles**:
  - `choose_nk_k_lt_half_exp`, `pow_le_choose_nk_k`, `log_gamma_add_one_lt_L`,
    `log_gamma_add_one_lt_two_L`.
  - `lemma1_public_coin_domination` (Lemma 1): explicit construction of `Q_{k | w}` via uniform
    `k`-sub-multiset sampling from `X^{(0)}`, exact `choose (n*k) k` domination, and `E_W[ρ] ≤ δ`.
  - `lemma2_q_redistribution_clipping` (Lemma 2): exact `Q`-redistribution clipping achieving
    pointwise pure `(Γ + 1, 0)`-domination at every coin `w`, per-user TV bound `≤ δ`, and joint
    i.i.d. TV bound `≤ n δ`.
  - `lemma3_biased_level1` (Lemma 3), `lemma4_chi2_contraction` (Lemma 4),
    `thm_1_biased_vector_mean_mse` (Theorem 1, with audited `δ ≤ 1 / (8 n)`), plus its
    arbitrary-analyzer lift `thm_1_biased_vector_mean_mse_arbitrary_analyzer`.

### 3. Section 4 (`cor:opt-msg`, `cor:d-eq-n`, `cor:polylog-bit`) & Appendix A (`thm:vecmean-sharp`)
- **Formalized from first principles**:
  - `thm_A1_sharpened_pop_mse` (Theorem A.1(1) with `L = ε + k ln(en)`),
    `thm_A1_sharpened_pop_mse_logGamma` (sharper `L = ln(Γ + 1)` variant from TeX 359–360),
    `thm_A1_sharpened_emp_mse` (Theorem A.1(2) with `L = ε + k ln(en)`),
    `thm_A1_sharpened_emp_mse_logGamma` (`L = ln(Γ + 1)` variant), plus their arbitrary-analyzer
    lifts (`thm_A1_sharpened_pop_mse_arbitrary_analyzer`,
    `thm_A1_sharpened_emp_mse_arbitrary_analyzer`). Note that the `> 5×` sharpening
    (`512/100 = 5.12×`) improves the linear `d / (n * L)` branch; in the saturated regime,
    Theorem 1's `1 / 32` exceeds Theorem A.1's `1 / 40`.
  - All four branches of Corollary 1 (`cor:opt-msg`):
    `cor_1_optimal_message_bound_pop`, `cor_1_optimal_message_bound_pop_no_delta`,
    `cor_1_optimal_message_bound_emp`, `cor_1_optimal_message_bound_emp_no_delta`, plus their
    arbitrary-analyzer lifts (`cor_1_*_arbitrary_analyzer`).
  - Finite shuffle MSE inequalities corresponding to Corollaries 2 and 3:
    `cor_2_d_eq_n_separation` (finite `d = n` population & empirical MSE bounds) and
    `cor_3_polylog_bit_separation` (finite empirical MSE `≥ 1 / n` at integer `k` and
    `d = ⌈400 L⌉₊`, controlling root mean squared `ℓ₂` error `√(empMSE) ≥ 1 / √n`).
- **Not formalized / Scope boundaries**:
  - The central-DP Gaussian mechanism upper bound formula in Section 4 / Appendix E Table 1
    (1D Gaussian zCDP is already in `DPTheory.Mechanisms.gaussianMech_zcdp`).
  - In Corollaries 2 and 3, only the finite shuffle MSE lower-bound inequalities are exported;
    the non-private 1-message reconstruction comparison, explicit message bit-length accounting,
    fixed-real-exponent `(log n)^c` rounding argument, and asymptotic ratio comparisons are not
    formalized.

### 4. Appendices B–D (`prop:sel-chi2`, `thm:selection`, `cor:selection`, `thm:parity`, `thm:barriers`)
- **Formalized from first principles**:
  - `hoeffding_bernoulli_upper`, `hoeffding_bernoulli_lower`, `prop_1_unbiased_level1`,
    `prop_1_selection_chi2`, `thm_2_attribute_selection_dist`, `thm_2_attribute_selection_emp`,
    `rem_2_selection_boundary_ties` (Remark 2 strict-to-nonstrict boundary limit),
    `cor_4_selection_separation` (distributional `α = 1/4` finite lower bound),
    `cor_4_selection_emp_at_D_eq_n_sq` (empirical `D = n²`, `α = 1/4` finite lower bound), plus
    arbitrary Markov-kernel lifts `thm_2_attribute_selection_dist_kernel`,
    `thm_2_attribute_selection_emp_kernel`.
  - `parseval_boolean_cube`, `parity_chi2_contraction`, `thm_3_parity_learning`, plus its
    arbitrary Markov-kernel lift `thm_3_parity_learning_kernel`.
  - `thm_4_part1_domination_barrier`, `thm_4_part2_ikos_failure_on_n_div_3`,
    `binomial_half_approxDP`, `probApproxDP_of_tvFin_close`, `rem_asymmetric_2msg_extreme`,
    `parseval_zmod`, `card_functions_with_fiber_sizes`, `ikos_freq_profile_sum_le`,
    `stirling_factorial_upper_bound`, `ikos_analytic_tv_bound`, `thm_4_part2_ikos_privacy_on_n`.
- **Not formalized / Scope boundaries**:
  - Central-DP upper-bound comparisons (Exponential Mechanism for Attribute Selection,
    `n_central = O(d/ε)` / `O(d log(1/δ)/ε)` for Parity Learning; `expMechPMF_pureDP` /
    `expMechPMF_utility_tail` already live in `DPTheory.Mechanisms`).
  - Asymptotic specializations in Appendix C/D (such as `n = exp(Ω(d^{1/(c+1)}))` for
    `k = O(log^c n)`, `O(log^5 n)` bit-count accounting, and `n^{-ω(1)}` asymptotic decay
    specializations of `thm_4_part2_ikos_privacy_on_n` and `thm_4_part2_ikos_failure_on_n_div_3`).
  - Appendix E (`tab:scaling`) numerical floating-point evaluation table.

### 5. Section 7: Non-Vacuity Witnesses & Negative Controls
- Anti-vacuity & privacy witnesses: `zero_measure_not_probApproxDP`,
  `witness_const_shuffleProtocol_isShuffleDP`, `witness_rr_1msg_shuffleProtocol_isShuffleDP`.
- Concrete main-theorem hypothesis witnesses: `witness_thm1_hypotheses_satisfiable` (Theorem 1),
  `witness_cor1_pop_no_delta_hypotheses_satisfiable` (Corollary 1 uniform accuracy via 1-msg RR),
  `witness_thm2_selection_dist_hypotheses_satisfiable` (Theorem 2 distributional selection),
  `witness_thm3_parity_hypotheses_satisfiable` (Theorem 3 parity recovery),
  `witness_ikos_failure_n3_k100` (Theorem 4(2) failure), and `witness_ikos_simultaneous_gap`
  (simultaneous full-cohort privacy `< 1/4` and `n/3` failure at `1/4` for `n = 300, k = 40000`).
- Negative controls: `negcontrol_noiseless_identity_not_shuffleDP`,
  `negcontrol_delta_one_allows_noiseless_exact_mean`, and
  `negcontrol_delta_one_violates_emp_mse_bound` (explicit exact empirical-mean decoder achieving
  `empMSE = 0` under `(0, 1)`-shuffle DP in the positive simplified `n ≥ 160, d ≥ 400 L` regime).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal BigOperators

namespace DPTheory
namespace Paper13

/-! ### Auxiliary Finite-Product PMF and Multiset Padding Utilities -/

section Helpers

/-- Finite product PMF on `Fin n → α` for independent component PMFs `f i`. -/
noncomputable def pmfPi {n : ℕ} {α : Type*} [Fintype α] (f : Fin n → PMF α) :
    PMF (Fin n → α) :=
  ⟨fun g => ∏ i : Fin n, f i (g i), by
    have hsum : (∑ g : Fin n → α, ∏ i : Fin n, f i (g i)) = 1 := by
      calc
        ∑ g : Fin n → α, ∏ i : Fin n, f i (g i)
          = ∏ i : Fin n, ∑ a : α, f i a := (Fintype.prod_sum (fun i a => f i a)).symm
        _ = ∏ _i : Fin n, (1 : ℝ≥0∞) := by
            refine Finset.prod_congr rfl fun i _ => ?_
            simpa [tsum_fintype] using (f i).tsum_coe
        _ = 1 := by simp
    rw [← hsum]
    exact hasSum_fintype _⟩

@[simp]
lemma pmfPi_apply {n : ℕ} {α : Type*} [Fintype α] (f : Fin n → PMF α) (g : Fin n → α) :
    pmfPi f g = ∏ i : Fin n, f i (g i) := rfl

/-- Real-valued probability mass of a PMF `p` at `a`. -/
noncomputable def pmfReal {α : Type*} (p : PMF α) (a : α) : ℝ :=
  (p a).toReal

lemma pmfReal_nonneg {α : Type*} (p : PMF α) (a : α) : 0 ≤ pmfReal p a :=
  ENNReal.toReal_nonneg

lemma pmfReal_le_one {α : Type*} (p : PMF α) (a : α) : pmfReal p a ≤ 1 := by
  unfold pmfReal
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using p.coe_le_one a)

lemma pmfReal_sum_one {α : Type*} [Fintype α] (p : PMF α) :
    ∑ a : α, pmfReal p a = 1 := by
  unfold pmfReal
  rw [← ENNReal.toReal_sum (fun a _ => p.apply_ne_top a)]
  have h1 : (∑ a : α, p a) = 1 := by simpa [tsum_fintype] using p.tsum_coe
  rw [h1, ENNReal.toReal_one]

lemma pmf_toMeasure_apply_finset {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (p : PMF α) (s : Set α) [DecidablePred (· ∈ s)] :
    (p.toMeasure s).toReal = ∑ a : α, if a ∈ s then pmfReal p a else 0 := by
  rw [p.toMeasure_apply_fintype s]
  rw [ENNReal.toReal_sum (fun a _ => by
    by_cases ha : a ∈ s
    · simp [Set.indicator_of_mem ha, p.apply_ne_top a]
    · simp [Set.indicator_of_notMem ha])]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a ∈ s
  · simp [ha, pmfReal]
  · simp [ha]

lemma pmfPi_real_apply {n : ℕ} {α : Type*} [Fintype α] (f : Fin n → PMF α) (g : Fin n → α) :
    pmfReal (pmfPi f) g = ∏ i : Fin n, pmfReal (f i) (g i) := by
  rw [pmfReal, pmfPi_apply, ENNReal.toReal_prod]
  rfl

/-- Construct a `PMF α` from a nonnegative real weight function on a finite type summing to `1`. -/
noncomputable def pmfOfReal {α : Type*} [Fintype α] (p : α → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hsum : ∑ a : α, p a = 1) : PMF α :=
  ⟨fun a => ENNReal.ofReal (p a), by
    have hs : (∑ a : α, ENNReal.ofReal (p a)) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => hp a), hsum, ENNReal.ofReal_one]
    rw [← hs]
    exact hasSum_fintype _⟩

@[simp]
lemma pmfReal_pmfOfReal {α : Type*} [Fintype α] (p : α → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hsum : ∑ a : α, p a = 1) (a : α) :
    pmfReal (pmfOfReal p hp hsum) a = p a := by
  change (ENNReal.ofReal (p a)).toReal = p a
  exact ENNReal.toReal_ofReal (hp a)

/-- Uniform PMF on a nonempty finite type. -/
noncomputable def uniformFintypePMF (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  pmfOfReal (fun _ => 1 / (Fintype.card α : ℝ))
    (fun _ => by positivity)
    (by
      have hpos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      simp [Finset.sum_const, nsmul_eq_mul, hpos.ne'])

@[simp]
lemma pmfReal_uniformFintypePMF (α : Type*) [Fintype α] [Nonempty α] (a : α) :
    pmfReal (uniformFintypePMF α) a = 1 / (Fintype.card α : ℝ) :=
  pmfReal_pmfOfReal _ _ _ a

/-- Marginalization of a product distribution on `Fin n → α` onto coordinate `i`. -/
lemma sum_prod_eval {n : ℕ} {α : Type*} [Fintype α] (p : Fin n → α → ℝ)
    (hsum : ∀ j, ∑ a : α, p j a = 1) (i : Fin n) (h : α → ℝ) :
    ∑ g : Fin n → α, (∏ j : Fin n, p j (g j)) * h (g i) = ∑ a : α, p i a * h a := by
  let q : Fin n → α → ℝ := fun j a => if j = i then p j a * h a else p j a
  have hprod : ∀ g : Fin n → α,
      (∏ j : Fin n, p j (g j)) * h (g i) = ∏ j : Fin n, q j (g j) := by
    intro g
    rw [← Finset.mul_prod_erase Finset.univ (fun j => p j (g j)) (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ (fun j => q j (g j)) (Finset.mem_univ i)]
    have hrest : ∏ j ∈ Finset.univ.erase i, q j (g j) =
        ∏ j ∈ Finset.univ.erase i, p j (g j) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      simp [q, Finset.ne_of_mem_erase hj]
    rw [hrest]
    simp only [q, ↓reduceIte]
    ring
  simp_rw [hprod]
  rw [← Fintype.prod_sum q, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hones : ∏ j ∈ Finset.univ.erase i, ∑ a : α, q j a = 1 := by
    refine Finset.prod_eq_one fun j hj => ?_
    simp [q, Finset.ne_of_mem_erase hj, hsum j]
  rw [hones, mul_one]
  simp [q]

/-- Joint PMF of `(w, y)` where `w ~ pW` and `y ~ K w`. -/
noncomputable def jointPMF {α β : Type*} (pW : PMF α) (K : α → PMF β) : PMF (α × β) :=
  pW.bind fun w => (K w).map fun y => (w, y)

lemma jointPMF_apply {α β : Type*} [Fintype α] [Fintype β]
    (pW : PMF α) (K : α → PMF β) (w : α) (y : β) :
    jointPMF pW K (w, y) = pW w * K w y := by
  classical
  simp only [jointPMF, PMF.bind_apply, PMF.map_apply]
  rw [tsum_eq_single w]
  · congr 1
    rw [tsum_eq_single y]
    · simp
    · intro y' hy'
      have hne : (w, y) ≠ (w, y') := fun h => hy' (Prod.mk.inj h).2.symm
      simp [hne]
  · intro w' hw'
    rw [tsum_fintype]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun b _ => ?_)
    have hne : (w, y) ≠ (w', b) := fun h => hw' (Prod.mk.inj h).1.symm
    simp [hne]

lemma pmfReal_jointPMF {α β : Type*} [Fintype α] [Fintype β]
    (pW : PMF α) (K : α → PMF β) (w : α) (y : β) :
    pmfReal (jointPMF pW K) (w, y) = pmfReal pW w * pmfReal (K w) y := by
  simp [pmfReal, jointPMF_apply, ENNReal.toReal_mul]

/-- Equivalence splitting `Fin (m + 1) → α` into `(Fin m → α) × α` via `Fin.snoc`. -/
def piFinSnocEquiv (m : ℕ) (α : Type*) : ((Fin m → α) × α) ≃ (Fin (m + 1) → α) where
  toFun p := Fin.snoc p.1 p.2
  invFun g := (Fin.init g, g (Fin.last m))
  left_inv p := by
    ext i
    · simp [Fin.init, Fin.snoc]
    · simp [Fin.snoc]
  right_inv g := by
    ext j
    refine Fin.lastCases ?_ ?_ j
    · simp [Fin.snoc]
    · intro i
      simp [Fin.init, Fin.snoc]

/-- Subadditivity of `tvFin` over finite products:
`tvFin (∏ p_i) (∏ q_i) ≤ ∑ i, tvFin (p_i) (q_i)`. -/
theorem tvFin_prod_le_sum {n : ℕ} {α : Type*} [Fintype α]
    (p q : Fin n → α → ℝ)
    (hp : ∀ i a, 0 ≤ p i a) (hp_sum : ∀ i, ∑ a, p i a = 1)
    (hq : ∀ i a, 0 ≤ q i a) (hq_sum : ∀ i, ∑ a, q i a = 1) :
    tvFin (fun g : Fin n → α => ∏ i, p i (g i)) (fun g : Fin n → α => ∏ i, q i (g i)) ≤
      ∑ i : Fin n, tvFin (p i) (q i) := by
  induction n with
  | zero =>
    unfold tvFin
    simp
  | succ m ih =>
    let p' : Fin m → α → ℝ := fun i => p i.castSucc
    let q' : Fin m → α → ℝ := fun i => q i.castSucc
    let pLast : α → ℝ := p (Fin.last m)
    let qLast : α → ℝ := q (Fin.last m)
    have hsplit : ∀ (f : (Fin (m + 1) → α) → ℝ),
        ∑ g : Fin (m + 1) → α, f g =
          ∑ g' : Fin m → α, ∑ a : α, f (Fin.snoc g' a) := by
      intro f
      rw [← Equiv.sum_comp (piFinSnocEquiv m α), Fintype.sum_prod_type]
      rfl
    have hprod_snoc : ∀ (r : Fin (m + 1) → α → ℝ) (g' : Fin m → α) (a : α),
        (∏ i : Fin (m + 1), r i (Fin.snoc (α := fun _ => α) g' a i)) =
          (∏ i : Fin m, r i.castSucc (g' i)) * r (Fin.last m) a := by
      intro r g' a
      rw [Fin.prod_univ_castSucc]
      simp [Fin.snoc]
    have hstep :
        tvFin (fun g : Fin (m + 1) → α => ∏ i, p i (g i))
              (fun g : Fin (m + 1) → α => ∏ i, q i (g i)) ≤
          tvFin (fun g' : Fin m → α => ∏ i, p' i (g' i))
                (fun g' : Fin m → α => ∏ i, q' i (g' i)) +
          tvFin pLast qLast := by
      unfold tvFin
      rw [hsplit]
      have htri : ∀ (g' : Fin m → α) (a : α),
          |(∏ i : Fin (m + 1), p i (Fin.snoc (α := fun _ => α) g' a i)) -
            (∏ i : Fin (m + 1), q i (Fin.snoc (α := fun _ => α) g' a i))| ≤
            |(∏ i : Fin m, p' i (g' i)) - (∏ i : Fin m, q' i (g' i))| * pLast a +
            (∏ i : Fin m, q' i (g' i)) * |pLast a - qLast a| := by
        intro g' a
        rw [hprod_snoc p, hprod_snoc q]
        set A := ∏ i : Fin m, p' i (g' i)
        set B := ∏ i : Fin m, q' i (g' i)
        have hB : 0 ≤ B := Finset.prod_nonneg fun i _ => hq i.castSucc (g' i)
        have hpL : 0 ≤ pLast a := hp (Fin.last m) a
        calc
          |A * pLast a - B * qLast a|
            = |(A - B) * pLast a + B * (pLast a - qLast a)| := by ring_nf
          _ ≤ |(A - B) * pLast a| + |B * (pLast a - qLast a)| := abs_add_le _ _
          _ = |A - B| * pLast a + B * |pLast a - qLast a| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hpL, abs_of_nonneg hB]
      have hsum_le :
          ∑ g' : Fin m → α, ∑ a : α,
            |(∏ i : Fin (m + 1), p i (Fin.snoc (α := fun _ => α) g' a i)) -
              (∏ i : Fin (m + 1), q i (Fin.snoc (α := fun _ => α) g' a i))| ≤
          ∑ g' : Fin m → α, ∑ a : α,
            (|(∏ i : Fin m, p' i (g' i)) - (∏ i : Fin m, q' i (g' i))| * pLast a +
              (∏ i : Fin m, q' i (g' i)) * |pLast a - qLast a|) :=
        Finset.sum_le_sum fun g' _ => Finset.sum_le_sum fun a _ => htri g' a
      have hsum_eq :
          ∑ g' : Fin m → α, ∑ a : α,
            (|(∏ i : Fin m, p' i (g' i)) - (∏ i : Fin m, q' i (g' i))| * pLast a +
              (∏ i : Fin m, q' i (g' i)) * |pLast a - qLast a|) =
          (∑ g' : Fin m → α, |(∏ i : Fin m, p' i (g' i)) - (∏ i : Fin m, q' i (g' i))|) +
          (∑ a : α, |pLast a - qLast a|) := by
        have hpL_sum : ∑ a : α, pLast a = 1 := hp_sum (Fin.last m)
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hpL_sum, mul_one]
        rw [← Finset.sum_mul]
        have hqprod : ∑ g' : Fin m → α, ∏ i : Fin m, q' i (g' i) = 1 := by
          rw [← Fintype.prod_sum q']
          exact Finset.prod_eq_one fun i _ => hq_sum i.castSucc
        rw [hqprod, one_mul]
      linarith
    calc
      tvFin (fun g : Fin (m + 1) → α => ∏ i, p i (g i))
            (fun g : Fin (m + 1) → α => ∏ i, q i (g i))
        ≤ tvFin (fun g' : Fin m → α => ∏ i, p' i (g' i))
                (fun g' : Fin m → α => ∏ i, q' i (g' i)) + tvFin pLast qLast := hstep
      _ ≤ (∑ i : Fin m, tvFin (p' i) (q' i)) + tvFin pLast qLast := by
          gcongr
          exact ih p' q' (fun i => hp i.castSucc) (fun i => hp_sum i.castSucc)
            (fun i => hq i.castSucc) (fun i => hq_sum i.castSucc)
      _ = ∑ i : Fin (m + 1), tvFin (p i) (q i) :=
          (Fin.sum_univ_castSucc (fun i => tvFin (p i) (q i))).symm

/-- Convexity of `tvFin` under finite convex mixtures:
`tvFin (∑ x, π x * p x) (∑ x, π x * q x) ≤ ∑ x, π x * tvFin (p x) (q x)`. -/
theorem tvFin_mix_le {ι α : Type*} [Fintype ι] [Fintype α]
    (π : ι → ℝ) (hπ : ∀ x, 0 ≤ π x) (p q : ι → α → ℝ) :
    tvFin (fun a => ∑ x, π x * p x a) (fun a => ∑ x, π x * q x a) ≤
      ∑ x, π x * tvFin (p x) (q x) := by
  unfold tvFin
  have h1 : ∀ a : α,
      |∑ x, π x * p x a - ∑ x, π x * q x a| ≤ ∑ x, π x * |p x a - q x a| := by
    intro a
    rw [← Finset.sum_sub_distrib]
    calc
      |∑ x, (π x * p x a - π x * q x a)|
        ≤ ∑ x, |π x * p x a - π x * q x a| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ x, π x * |p x a - q x a| := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← mul_sub, abs_mul, abs_of_nonneg (hπ x)]
  calc
    1 / 2 * ∑ a : α, |∑ x, π x * p x a - ∑ x, π x * q x a|
      ≤ 1 / 2 * ∑ a : α, ∑ x : ι, π x * |p x a - q x a| := by
        gcongr with a
        exact h1 a
    _ = 1 / 2 * ∑ x : ι, ∑ a : α, π x * |p x a - q x a| := by
        rw [Finset.sum_comm]
    _ = ∑ x : ι, π x * (1 / 2 * ∑ a : α, |p x a - q x a|) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.mul_sum]; ring

/-- Joint TV distance for conditional distributions sharing the same first marginal `pW`:
`tvFin (pW w * p w y) (pW w * q w y) = ∑ w, pW w * tvFin (p w) (q w)`. -/
lemma tvFin_joint_same_marginal {α β : Type*} [Fintype α] [Fintype β]
    (pW : α → ℝ) (hpW : ∀ w, 0 ≤ pW w) (p q : α → β → ℝ) :
    tvFin (fun wy : α × β => pW wy.1 * p wy.1 wy.2)
          (fun wy : α × β => pW wy.1 * q wy.1 wy.2) =
      ∑ w : α, pW w * tvFin (p w) (q w) := by
  unfold tvFin
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have h1 : ∑ y : β, |pW w * p w y - pW w * q w y| =
      pW w * ∑ y : β, |p w y - q w y| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← mul_sub, abs_mul, abs_of_nonneg (hpW w)]
  rw [h1]; ring

/-- Finite TV distance equals the sum of positive parts `(p a - q a)_+`. -/
lemma tvFin_eq_sum_max_zero {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp_sum : ∑ a, p a = 1) (hq_sum : ∑ a, q a = 1) :
    tvFin p q = ∑ a : α, max (p a - q a) 0 := by
  unfold tvFin
  have hdiff : ∑ a : α, (p a - q a) = 0 := by
    rw [Finset.sum_sub_distrib, hp_sum, hq_sum, sub_self]
  have hpt : ∀ a : α, |p a - q a| = 2 * max (p a - q a) 0 - (p a - q a) := by
    intro a
    by_cases h : 0 ≤ p a - q a
    · rw [abs_of_nonneg h, max_eq_left h]; ring
    · push Not at h
      rw [abs_of_neg h, max_eq_right h.le]; ring
  simp_rw [hpt]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hdiff, sub_zero]
  ring

/-- Data processing for `tvFin` under deterministic maps `f : α → β`. -/
theorem tvFin_map_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (p q : α → ℝ) (f : α → β) :
    tvFin (fun b => ∑ a, if f a = b then p a else 0)
          (fun b => ∑ a, if f a = b then q a else 0) ≤ tvFin p q := by
  unfold tvFin
  gcongr
  calc
    ∑ b : β, |(∑ a : α, if f a = b then p a else 0) -
              (∑ a : α, if f a = b then q a else 0)|
      = ∑ b : β, |∑ a : α, if f a = b then (p a - q a) else 0| := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs <;> ring
    _ ≤ ∑ b : β, ∑ a : α, |if f a = b then (p a - q a) else 0| :=
        Finset.sum_le_sum fun b _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a : α, ∑ b : β, if f a = b then |p a - q a| else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        split_ifs <;> simp
    _ = ∑ a : α, |p a - q a| := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_ite_eq Finset.univ (f a) (fun _ => |p a - q a|)]
        simp

/-- Event-difference bound for `tvFin`: for any `S : Finset α`,
`|∑ a ∈ S, p a - ∑ a ∈ S, q a| ≤ tvFin p q`. -/
lemma abs_sum_sub_le_tvFin {α : Type*} [Fintype α] [DecidableEq α] {p q : α → ℝ}
    (hp_sum : ∑ a, p a = 1) (hq_sum : ∑ a, q a = 1) (S : Finset α) :
    |(∑ a ∈ S, p a) - (∑ a ∈ S, q a)| ≤ tvFin p q := by
  have hcompl : (∑ a ∈ S, p a) - (∑ a ∈ S, q a) =
      -((∑ a ∈ Sᶜ, p a) - (∑ a ∈ Sᶜ, q a)) := by
    have hpS : ∑ a ∈ S, p a + ∑ a ∈ Sᶜ, p a = 1 := by
      rw [Finset.sum_add_sum_compl, hp_sum]
    have hqS : ∑ a ∈ S, q a + ∑ a ∈ Sᶜ, q a = 1 := by
      rw [Finset.sum_add_sum_compl, hq_sum]
    linarith
  have h1 : |(∑ a ∈ S, p a) - (∑ a ∈ S, q a)| ≤ ∑ a ∈ S, |p a - q a| := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  have h2 : |(∑ a ∈ S, p a) - (∑ a ∈ S, q a)| ≤ ∑ a ∈ Sᶜ, |p a - q a| := by
    rw [hcompl, abs_neg, ← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  have htot : ∑ a ∈ S, |p a - q a| + ∑ a ∈ Sᶜ, |p a - q a| = ∑ a : α, |p a - q a| :=
    Finset.sum_add_sum_compl _ _
  unfold tvFin
  linarith

/-- Triangle inequality for `tvFin`. -/
lemma tvFin_triangle {α : Type*} [Fintype α] (p q r : α → ℝ) :
    tvFin p r ≤ tvFin p q + tvFin q r := by
  unfold tvFin
  have h : ∑ a : α, |p a - r a| ≤ ∑ a : α, |p a - q a| + ∑ a : α, |q a - r a| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun a _ => abs_sub_le (p a) (q a) (r a)
  linarith

lemma tvFin_comm {α : Type*} [Fintype α] (p q : α → ℝ) :
    tvFin p q = tvFin q p := by
  unfold tvFin
  congr 1
  exact Finset.sum_congr rfl fun a _ => abs_sub_comm _ _

lemma multiset_card_filterMap_le {α β : Type*} (f : α → Option β) (m : Multiset α) :
    (m.filterMap f).card ≤ m.card := by
  induction m using Multiset.induction with
  | empty => simp
  | cons a t ih =>
    cases h : f a with
    | none =>
      have h1 : (a ::ₘ t).filterMap f = t.filterMap f := by simp [h]
      rw [h1, Multiset.card_cons]
      omega
    | some b =>
      have h1 : (a ::ₘ t).filterMap f = b ::ₘ t.filterMap f := by simp [h]
      rw [h1, Multiset.card_cons, Multiset.card_cons]
      omega

end Helpers

/-! ### Section 1: Public-Coin Single-Round `k`-Message Shuffle Model (`def:shuffle`) -/

section ShuffleModel

/-- A multiset of at most `k` messages from alphabet `M`. -/
abbrev BoundedMultiset (M : Type*) (k : ℕ) := { s : Multiset M // s.card ≤ k }

/-- Pad a multiset of size `≤ k` over `M` with `k - |s|` copies of `none : Option M`
to obtain a size-`k` multiset in `Sym (Option M) k`. -/
def padToSym {M : Type*} {k : ℕ} (s : BoundedMultiset M k) : Sym (Option M) k :=
  ⟨s.val.map some + Multiset.replicate (k - s.val.card) none, by
    simp [Multiset.card_add, Multiset.card_map, Multiset.card_replicate,
      Nat.add_sub_of_le s.property]⟩

/-- Remove all `none` padding symbols from a size-`k` multiset in `Sym (Option M) k`
to recover the unpadded multiset of size `≤ k` over `M`. -/
def unpadFromSym {M : Type*} {k : ℕ} (y : Sym (Option M) k) : BoundedMultiset M k :=
  ⟨y.val.filterMap id, by
    calc (y.val.filterMap id).card ≤ y.val.card := multiset_card_filterMap_le id y.val
      _ = k := y.property⟩

lemma unpadFromSym_padToSym {M : Type*} {k : ℕ} (s : BoundedMultiset M k) :
    unpadFromSym (padToSym s) = s := by
  apply Subtype.ext
  change (s.val.map some + Multiset.replicate (k - s.val.card) none).filterMap id = s.val
  rw [Multiset.filterMap_add, Multiset.filterMap_map]
  have h1 : s.val.filterMap (id ∘ some) = s.val := by
    induction s.val using Multiset.induction with
    | empty => simp
    | cons a t ih => simp
  have h2 : (Multiset.replicate (k - s.val.card) (none : Option M)).filterMap id = 0 := by
    induction (k - s.val.card) with
    | zero => simp
    | succ m ih =>
      rw [Multiset.replicate_succ]
      have hc := Multiset.filterMap_cons_none (f := (id : Option M → Option M)) none
        (Multiset.replicate m none) rfl
      rw [hc, ih]
  rw [h1, h2, add_zero]

lemma padToSym_unpadFromSym {M : Type*} {k : ℕ} (y : Sym (Option M) k) :
    padToSym (unpadFromSym y) = y := by
  apply Subtype.ext
  change (y.val.filterMap id).map some +
      Multiset.replicate (k - (y.val.filterMap id).card) none = y.val
  have hsplit : ∀ m : Multiset (Option M),
      (m.filterMap id).map some + Multiset.replicate (m.card - (m.filterMap id).card) none = m := by
    intro m
    induction m using Multiset.induction with
    | empty => simp
    | cons a t ih =>
      cases a with
      | none =>
        have hc := Multiset.filterMap_cons_none (f := (id : Option M → Option M)) none t rfl
        rw [hc, Multiset.card_cons]
        have hle : (t.filterMap id).card ≤ t.card := multiset_card_filterMap_le id t
        rw [Nat.succ_sub hle, Multiset.replicate_succ, Multiset.add_cons, ih]
      | some x =>
        have hc := Multiset.filterMap_cons_some (id : Option M → Option M) (some x) t rfl
        rw [hc, Multiset.map_cons, Multiset.card_cons, Multiset.card_cons,
            Nat.succ_sub_succ_eq_sub, Multiset.cons_add, ih]
  simpa [y.property] using hsplit y.val

/-- Canonical equivalence between multisets of size `≤ k` over `M` and size-`k` padded multisets
`Sym (Option M) k`. -/
def boundedMultisetEquivSym (M : Type*) (k : ℕ) :
    BoundedMultiset M k ≃ Sym (Option M) k where
  toFun := padToSym
  invFun := unpadFromSym
  left_inv := unpadFromSym_padToSym
  right_inv := padToSym_unpadFromSym

/-- `BoundedMultiset M k` is finite whenever `M` is finite (with no bound on `|M|`). -/
noncomputable instance instFintypeBoundedMultiset (M : Type*) [Fintype M] [DecidableEq M]
    (k : ℕ) : Fintype (BoundedMultiset M k) :=
  Fintype.ofEquiv (Sym (Option M) k) (boundedMultisetEquivSym M k).symm

/-- Combined unpadded shuffled multiset (histogram) `H(X; W) = ⨄_{i=1}^n Y_i`. -/
def shuffleHist {M : Type*} {n k : ℕ} (Y : Fin n → BoundedMultiset M k) :
    BoundedMultiset M (n * k) :=
  ⟨∑ i : Fin n, (Y i).val, by
    calc (∑ i : Fin n, (Y i).val).card
        = ∑ i : Fin n, (Y i).val.card := Multiset.card_sum _ _
      _ ≤ ∑ _i : Fin n, k := Finset.sum_le_sum fun i _ => (Y i).property
      _ = n * k := by simp⟩

/-- Combined padded shuffled multiset `H̃(X; W) = ⨄_{i=1}^n Ỹ_i` of exact size `n * k`. -/
def paddedShuffleHist {M : Type*} {n k : ℕ} (Y : Fin n → Sym (Option M) k) :
    Sym (Option M) (n * k) :=
  ⟨∑ i : Fin n, (Y i).val, by
    rw [Multiset.card_sum]
    simp [Sym.card_coe]⟩

/-- Padding every user's multiset to size `k` before shuffling is identical to padding the
combined shuffled multiset to size `n * k` after shuffling (deterministic post-processing). -/
lemma paddedShuffleHist_eq_padToSym_shuffleHist {M : Type*} {n k : ℕ}
    (Y : Fin n → BoundedMultiset M k) :
    paddedShuffleHist (fun i => padToSym (Y i)) = padToSym (shuffleHist Y) := by
  apply Subtype.ext
  change (∑ i : Fin n, ((Y i).val.map some + Multiset.replicate (k - (Y i).val.card) none)) =
    (∑ i : Fin n, (Y i).val).map some +
      Multiset.replicate (n * k - (∑ i : Fin n, (Y i).val).card) none
  rw [Finset.sum_add_distrib]
  have hmap : (∑ i : Fin n, (Y i).val).map some = ∑ i : Fin n, (Y i).val.map some := by
    induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, Multiset.map_add, ih]
  have hrep : (∑ i : Fin n, Multiset.replicate (k - (Y i).val.card) (none : Option M)) =
      Multiset.replicate (∑ i : Fin n, (k - (Y i).val.card)) none := by
    induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, ih, ← Multiset.replicate_add]
  have hcard : ∑ i : Fin n, (k - (Y i).val.card) = n * k - (∑ i : Fin n, (Y i).val).card := by
    rw [Multiset.card_sum]
    have hadd : ∑ i : Fin n, (k - (Y i).val.card) + ∑ i : Fin n, (Y i).val.card = n * k := by
      rw [← Finset.sum_add_distrib]
      calc ∑ i : Fin n, (k - (Y i).val.card + (Y i).val.card)
          = ∑ _i : Fin n, k := Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (Y i).property
        _ = n * k := by simp
    omega
  rw [hmap, hrep, hcard]

/-- **Definition 1 (`def:shuffle`)**: Public-coin single-round `k`-message shuffle protocol.
No user symmetry (`R_1 = ... = R_n`), no dropout robustness, and no bound on `|W|` or `|M|`. -/
structure ShuffleProtocol (X W M : Type*) [Fintype W] [Fintype M] [DecidableEq M] (n k : ℕ) where
  publicCoin : PMF W
  randomizer : Fin n → W → X → PMF (BoundedMultiset M k)

namespace ShuffleProtocol

variable {X W M : Type*} [Fintype W] [Fintype M] [DecidableEq M] {n k : ℕ}

/-- User `i`'s padded `k`-message randomizer `R̃_i(x; w) ∈ Δ(Sym (Option M) k)`. -/
noncomputable def paddedRandomizer (P : ShuffleProtocol X W M n k)
    (i : Fin n) (w : W) (x : X) : PMF (Sym (Option M) k) :=
  (P.randomizer i w x).map padToSym

/-- Joint distribution of `(W, (Y_1, ..., Y_n))` on dataset `D`. -/
noncomputable def rawJointPMF (P : ShuffleProtocol X W M n k) (D : Fin n → X) :
    PMF (W × (Fin n → BoundedMultiset M k)) :=
  jointPMF P.publicCoin (fun w => pmfPi (fun i => P.randomizer i w (D i)))

/-- Joint distribution of `(W, (Ỹ_1, ..., Ỹ_n))` on dataset `D`. -/
noncomputable def paddedJointPMF (P : ShuffleProtocol X W M n k) (D : Fin n → X) :
    PMF (W × (Fin n → Sym (Option M) k)) :=
  jointPMF P.publicCoin (fun w => pmfPi (fun i => P.paddedRandomizer i w (D i)))

/-- Shuffler view `(W, H(D; W))` on dataset `D`. -/
noncomputable def shuffleViewPMF (P : ShuffleProtocol X W M n k) (D : Fin n → X) :
    PMF (W × BoundedMultiset M (n * k)) :=
  (P.rawJointPMF D).map (fun wy => (wy.1, shuffleHist wy.2))

/-- Padded shuffler view `(W, H̃(D; W))` on dataset `D`. -/
noncomputable def paddedShuffleViewPMF (P : ShuffleProtocol X W M n k) (D : Fin n → X) :
    PMF (W × Sym (Option M) (n * k)) :=
  (P.paddedJointPMF D).map (fun wy => (wy.1, paddedShuffleHist wy.2))

/-- The padded shuffler view `(W, H̃(D; W))` is an exact deterministic post-processing of
the unpadded shuffler view `(W, H(D; W))`. -/
lemma paddedShuffleViewPMF_eq_map (P : ShuffleProtocol X W M n k) (D : Fin n → X) :
    P.paddedShuffleViewPMF D =
      (P.shuffleViewPMF D).map (fun wh => (wh.1, padToSym wh.2)) := by
  classical
  have hpadJoint : P.paddedJointPMF D =
      (P.rawJointPMF D).map (fun wy => (wy.1, fun i => padToSym (wy.2 i))) := by
    ext ⟨w, y⟩
    simp only [paddedJointPMF, rawJointPMF, jointPMF_apply, PMF.map_apply]
    let y₀ : Fin n → BoundedMultiset M k := fun i => unpadFromSym (y i)
    have huniq : ∀ p : W × (Fin n → BoundedMultiset M k),
        ((w, y) = (p.1, fun i => padToSym (p.2 i))) ↔ p = (w, y₀) := by
      intro ⟨w', z⟩
      constructor
      · intro h
        obtain ⟨hw, hy⟩ := Prod.mk.inj h
        subst hw
        refine Prod.ext rfl ?_
        ext i
        have hi : y i = padToSym (z i) := congrFun hy i
        simp [y₀, hi, unpadFromSym_padToSym]
      · intro h
        obtain ⟨hw, hz⟩ := Prod.mk.inj h
        subst hw; subst hz
        refine Prod.ext rfl ?_
        ext i
        simp [y₀, padToSym_unpadFromSym]
    simp_rw [huniq]
    rw [tsum_eq_single (w, y₀)]
    · simp only [↓reduceIte, jointPMF_apply, pmfPi_apply]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [paddedRandomizer, PMF.map_apply]
      rw [tsum_eq_single (y₀ i)]
      · simp [y₀, padToSym_unpadFromSym]
      · intro b hb
        have hne : y i ≠ padToSym b := by
          intro heq
          apply hb
          simpa [y₀, heq] using (unpadFromSym_padToSym b).symm
        simp [hne]
    · intro p hp
      simp [hp]
  rw [paddedShuffleViewPMF, shuffleViewPMF, hpadJoint, PMF.map_comp, PMF.map_comp]
  congr 1
  ext ⟨w, Y⟩
  · rfl
  · exact congrArg (fun s => Multiset.count _ s.val)
      (paddedShuffleHist_eq_padToSym_shuffleHist Y)

/-- Probability-guarded `(ε, δ)`-shuffle DP under replacement adjacency (`DPTheory.HammingAdj`),
built directly on `DPTheory.ProbApproxDP`. -/
def IsShuffleDP [DecidableEq X] (P : ShuffleProtocol X W M n k) (ε δ : ℝ) : Prop :=
  letI : MeasurableSpace (W × BoundedMultiset M (n * k)) := ⊤
  DPTheory.ProbApproxDP (fun D => (P.shuffleViewPMF D).toMeasure) DPTheory.HammingAdj ε δ

/-- By deterministic post-processing (`DPTheory.ApproxDP.postprocess_map`), the padded
shuffler view `(W, H̃(D; W))` inherits `DPTheory.ProbApproxDP` from `IsShuffleDP`. -/
theorem IsShuffleDP.padded [DecidableEq X] {P : ShuffleProtocol X W M n k} {ε δ : ℝ}
    (hDP : P.IsShuffleDP ε δ) :
    letI : MeasurableSpace (W × Sym (Option M) (n * k)) := ⊤
    DPTheory.ProbApproxDP (fun D => (P.paddedShuffleViewPMF D).toMeasure)
      DPTheory.HammingAdj ε δ := by
  let _ : MeasurableSpace (W × BoundedMultiset M (n * k)) := ⊤
  let _ : MeasurableSpace (W × Sym (Option M) (n * k)) := ⊤
  have _ : DiscreteMeasurableSpace (W × BoundedMultiset M (n * k)) := ⟨fun _ => trivial⟩
  have _ : DiscreteMeasurableSpace (W × Sym (Option M) (n * k)) := ⟨fun _ => trivial⟩
  refine ⟨fun D => inferInstance, hDP.2.1, hDP.2.2.1, ?_⟩
  have hmap := DPTheory.ApproxDP.postprocess_map hDP.2.2.2
    (f := fun wh : W × BoundedMultiset M (n * k) => (wh.1, padToSym wh.2))
    (measurable_of_countable _)
  have heq : ∀ D, (P.paddedShuffleViewPMF D).toMeasure =
      (P.shuffleViewPMF D).toMeasure.map (fun wh => (wh.1, padToSym wh.2)) := by
    intro D
    rw [P.paddedShuffleViewPMF_eq_map D,
        DPTheory.pmf_map_toMeasure (P.shuffleViewPMF D) (fun wh => (wh.1, padToSym wh.2))]
  intro D₁ D₂ hadj s hs
  change (P.paddedShuffleViewPMF D₁).toMeasure s ≤
    ENNReal.ofReal (Real.exp ε) * (P.paddedShuffleViewPMF D₂).toMeasure s + ENNReal.ofReal δ
  rw [heq D₁, heq D₂]
  exact hmap D₁ D₂ hadj s hs

end ShuffleProtocol

end ShuffleModel

/-! ### Section 2: Combinatorial Bounds, Lemma 1 (`lem:domination`), and Lemma 2 (`lem:clipping`) -/

section DominationAndClipping

/-- Elementary upper bound `(nk choose k) < (1/2) * (e * n)^k` for all `n ≥ 1, k ≥ 1`
(Refinement 1 in Appendix A, Eq. `eq:taylor-tight`, strengthening Lemma 1's `(e * n)^k`). -/
theorem choose_nk_k_lt_half_exp {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (Nat.choose (n * k) k : ℝ) < (1 / 2) * (Real.exp 1 * (n : ℝ)) ^ k := by
  have hfact_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  -- Step 1: choose (n*k) k * k! ≤ (n*k)^k
  have hdesc : (Nat.choose (n * k) k : ℝ) * (k.factorial : ℝ) ≤ ((n : ℝ) * (k : ℝ)) ^ k := by
    have hnat : Nat.choose (n * k) k * k.factorial ≤ (n * k) ^ k := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow (n * k) k
    exact_mod_cast hnat
  -- Step 2: 2 * k^k / k! < exp k via Taylor partial sum at indices k-1, k, k+1
  have htaylor : 2 * ((k : ℝ) ^ k / (k.factorial : ℝ)) < Real.exp (k : ℝ) := by
    have hsum_le : ∑ j ∈ Finset.range (k + 2), (k : ℝ) ^ j / (j.factorial : ℝ) ≤
        Real.exp (k : ℝ) :=
      Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) (k + 2)
    have hsub : ({k - 1, k, k + 1} : Finset ℕ) ⊆ Finset.range (k + 2) := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      simp only [Finset.mem_range]
      omega
    have h3 : ∑ j ∈ ({k - 1, k, k + 1} : Finset ℕ), (k : ℝ) ^ j / (j.factorial : ℝ) ≤
        ∑ j ∈ Finset.range (k + 2), (k : ℝ) ^ j / (j.factorial : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => by positivity)
    have hne1 : k - 1 ≠ k := by omega
    have hne2 : k - 1 ≠ k + 1 := by omega
    have hpair : ∑ j ∈ ({k - 1, k, k + 1} : Finset ℕ), (k : ℝ) ^ j / (j.factorial : ℝ) =
        (k : ℝ) ^ (k - 1) / ((k - 1).factorial : ℝ) +
        (k : ℝ) ^ k / (k.factorial : ℝ) +
        (k : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
      rw [Finset.sum_insert (by simp [hne1, hne2]),
          Finset.sum_insert (by simp),
          Finset.sum_singleton]
      ring
    have heq_prev : (k : ℝ) ^ (k - 1) / ((k - 1).factorial : ℝ) =
        (k : ℝ) ^ k / (k.factorial : ℝ) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      have hsub1 : Nat.succ m - 1 = m := Nat.succ_sub_one m
      rw [hsub1]
      simp only [Nat.factorial_succ, Nat.cast_mul, pow_succ]
      have hm1 : ((Nat.succ m : ℕ) : ℝ) ≠ 0 := by positivity
      have hmf : (m.factorial : ℝ) ≠ 0 := by positivity
      field_simp [hm1, hmf]
    have hnext_pos : 0 < (k : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
    linarith
  -- Step 3: combine
  have h1 : (Nat.choose (n * k) k : ℝ) ≤ (n : ℝ) ^ k * ((k : ℝ) ^ k / (k.factorial : ℝ)) := by
    rw [mul_pow] at hdesc
    calc (Nat.choose (n * k) k : ℝ)
        = (Nat.choose (n * k) k : ℝ) * (k.factorial : ℝ) / (k.factorial : ℝ) := by
            field_simp [hfact_pos.ne']
      _ ≤ ((n : ℝ) ^ k * (k : ℝ) ^ k) / (k.factorial : ℝ) := by
            exact div_le_div_of_nonneg_right hdesc hfact_pos.le
      _ = (n : ℝ) ^ k * ((k : ℝ) ^ k / (k.factorial : ℝ)) := by ring
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ k := by
    have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have h2 : (n : ℝ) ^ k * ((k : ℝ) ^ k / (k.factorial : ℝ)) <
      (1 / 2) * ((n : ℝ) ^ k * Real.exp (k : ℝ)) := by
    have : (k : ℝ) ^ k / (k.factorial : ℝ) < (1 / 2) * Real.exp (k : ℝ) := by linarith
    nlinarith
  have hexp : (Real.exp 1 * (n : ℝ)) ^ k = (n : ℝ) ^ k * Real.exp (k : ℝ) := by
    rw [mul_pow, ← Real.exp_natCast_mul, mul_one, mul_comm]
  linarith

/-- Lower bound `n^k ≤ choose (n * k) k` (used in Lemma 1 and Theorem 4 Part 1). -/
theorem pow_le_choose_nk_k (n k : ℕ) : n ^ k ≤ Nat.choose (n * k) k := by
  rcases eq_or_ne n 0 with rfl | hn
  · cases k with
    | zero => simp
    | succ m => simp
  · have hfact_pos : 0 < k.factorial := Nat.factorial_pos k
    suffices h : n ^ k * k.factorial ≤ Nat.descFactorial (n * k) k by
      rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm k.factorial] at h
      exact Nat.le_of_mul_le_mul_right h hfact_pos
    have hgen : ∀ j ≤ k, n ^ j * Nat.descFactorial k j ≤ Nat.descFactorial (n * k) j := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ]
        have ihm := ih (by omega)
        have hfactor : n * (k - m) ≤ n * k - m := by
          rw [Nat.mul_sub_left_distrib]
          have hnm : m ≤ n * m := Nat.le_mul_of_pos_left m (Nat.pos_of_ne_zero hn)
          omega
        calc n ^ m * n * ((k - m) * Nat.descFactorial k m)
            = (n * (k - m)) * (n ^ m * Nat.descFactorial k m) := by ring
          _ ≤ (n * k - m) * Nat.descFactorial (n * k) m := Nat.mul_le_mul hfactor ihm
    simpa [Nat.descFactorial_self] using hgen k le_rfl

/-- Tight Taylor logarithmic bound (Appendix A, Eq. `eq:taylor-tight`):
for `n ≥ 2`, `k ≥ 1`, `ε ≥ 0`, `log (exp ε * choose (n*k) k + 1) < ε + k * log (e * n)`. -/
theorem log_gamma_add_one_lt_L {n k : ℕ} {ε : ℝ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hε : 0 ≤ ε) :
    Real.log (Real.exp ε * (Nat.choose (n * k) k : ℝ) + 1) <
      ε + (k : ℝ) * Real.log (Real.exp 1 * (n : ℝ)) := by
  set Γ := Real.exp ε * (Nat.choose (n * k) k : ℝ)
  have hch_ge : (2 : ℝ) ≤ (Nat.choose (n * k) k : ℝ) := by
    have h1 : n ^ k ≤ Nat.choose (n * k) k := pow_le_choose_nk_k n k
    have h2 : 2 ≤ n ^ k := by
      calc 2 ≤ n := hn
        _ = n ^ 1 := (pow_one n).symm
        _ ≤ n ^ k := Nat.pow_le_pow_right (by omega) hk
    exact_mod_cast (h2.trans h1)
  have hΓ_ge : 2 ≤ Γ := by
    have he1 : 1 ≤ Real.exp ε := Real.one_le_exp hε
    nlinarith
  have hΓ_lt : Γ < (1 / 2) * (Real.exp ε * (Real.exp 1 * (n : ℝ)) ^ k) := by
    have hlt := choose_nk_k_lt_half_exp (n := n) (k := k) (by omega) hk
    have hexp_pos : 0 < Real.exp ε := Real.exp_pos ε
    nlinarith
  have hΓ1_lt : Γ + 1 < Real.exp ε * (Real.exp 1 * (n : ℝ)) ^ k := by
    have h32 : Γ + 1 ≤ (3 / 2) * Γ := by linarith
    have hpos : 0 < Real.exp ε * (Real.exp 1 * (n : ℝ)) ^ k := by positivity
    nlinarith
  have hΓ1_pos : 0 < Γ + 1 := by linarith
  have hen_pos : 0 < Real.exp 1 * (n : ℝ) := by positivity
  calc Real.log (Γ + 1)
      < Real.log (Real.exp ε * (Real.exp 1 * (n : ℝ)) ^ k) :=
        Real.log_lt_log hΓ1_pos hΓ1_lt
    _ = Real.log (Real.exp ε) + Real.log ((Real.exp 1 * (n : ℝ)) ^ k) :=
        Real.log_mul (Real.exp_pos ε).ne' (pow_pos hen_pos k).ne'
    _ = ε + (k : ℝ) * Real.log (Real.exp 1 * (n : ℝ)) := by
        rw [Real.log_exp, Real.log_pow]

/-- Lemma 1's clean bound `log (Γ + 1) < 2 * (ε + k * log (e * n))`. -/
theorem log_gamma_add_one_lt_two_L {n k : ℕ} {ε : ℝ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hε : 0 ≤ ε) :
    Real.log (Real.exp ε * (Nat.choose (n * k) k : ℝ) + 1) <
      2 * (ε + (k : ℝ) * Real.log (Real.exp 1 * (n : ℝ))) := by
  have h1 := log_gamma_add_one_lt_L hn hk hε
  have hL_pos : 0 < ε + (k : ℝ) * Real.log (Real.exp 1 * (n : ℝ)) := by
    have hen : 1 < Real.exp 1 * (n : ℝ) := by
      have he : 1 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    have hlog : 0 < Real.log (Real.exp 1 * (n : ℝ)) := Real.log_pos hen
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    nlinarith
  linarith

/-- Helper: every size-`k` sub-multiset `U` of a size-`m` multiset represented by a tuple
`v : Fin m → α` is realized as the image of some `k`-element subset `I ⊆ Fin m`. -/
lemma exists_powersetCard_submultiset {α : Type*} [DecidableEq α] {m k : ℕ}
    (v : Fin m → α) (U : Sym α k)
    (hle : U.val ≤ Multiset.ofList (List.ofFn v)) :
    ∃ I ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
      I.val.map v = U.val := by
  suffices hgen : ∀ (S : Finset (Fin m)) (u : Multiset α),
      u ≤ S.val.map v → ∃ I ⊆ S, I.val.map v = u by
    have hmap : Multiset.ofList (List.ofFn v) = (Finset.univ : Finset (Fin m)).val.map v := by
      have hl : List.ofFn v = (List.finRange m).map v := by
        apply List.ext_get
        · simp
        · intro i h1 h2
          simp
      change (List.ofFn v : Multiset α) = (List.finRange m : Multiset (Fin m)).map v
      rw [Multiset.map_coe, hl]
    rw [hmap] at hle
    obtain ⟨I, _, hIeq⟩ := hgen Finset.univ U.val hle
    refine ⟨I, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, ?_⟩, hIeq⟩
    have hcard : I.card = (I.val.map v).card := by simp
    rw [hcard, hIeq, U.property]
  intro S u
  induction u using Multiset.induction generalizing S with
  | empty =>
    intro _
    exact ⟨∅, Finset.empty_subset S, by simp⟩
  | cons a t ih =>
    intro hle'
    have ha_mem : a ∈ S.val.map v :=
      Multiset.mem_of_le hle' (Multiset.mem_cons_self a t)
    obtain ⟨idx, hidx_mem, hidx_eq⟩ := Multiset.mem_map.mp ha_mem
    have hidxS : idx ∈ S := hidx_mem
    have hS_eq : S.val = idx ::ₘ (S.erase idx).val := by
      have hins : insert idx (S.erase idx) = S := Finset.insert_erase hidxS
      have hnot : idx ∉ S.erase idx := Finset.notMem_erase idx S
      calc S.val = (insert idx (S.erase idx)).val := by rw [hins]
        _ = idx ::ₘ (S.erase idx).val := Finset.insert_val_of_notMem hnot
    have ht_le : t ≤ (S.erase idx).val.map v := by
      rw [hS_eq, Multiset.map_cons, hidx_eq] at hle'
      exact (Multiset.cons_le_cons_iff a).mp hle'
    obtain ⟨I', hI'sub, hI'eq⟩ := ih (S.erase idx) ht_le
    have hidx_not : idx ∉ I' := fun h => (Finset.notMem_erase idx S) (hI'sub h)
    refine ⟨insert idx I', ?_, ?_⟩
    · exact Finset.insert_subset hidxS (hI'sub.trans (Finset.erase_subset idx S))
    · rw [Finset.insert_val_of_notMem hidx_not, Multiset.map_cons, hidx_eq, hI'eq]

/-- Representative tuple `Fin m → α` for a size-`m` multiset `H`. -/
noncomputable def repTuple {α : Type*} {m : ℕ} (H : Sym α m) : Fin m → α :=
  let l := H.val.toList
  have hl : l.length = m := by simp [l]
  fun idx => l.get (idx.cast hl.symm)

lemma ofList_ofFn_repTuple {α : Type*} {m : ℕ} (H : Sym α m) :
    Multiset.ofList (List.ofFn (repTuple H)) = H.val := by
  have hlist : List.ofFn (repTuple H) = H.val.toList := by
    apply List.ext_get
    · simp
    · intro i h1 h2
      simp only [List.getElem_ofFn, repTuple, List.get_eq_getElem, Fin.val_cast]
  rw [hlist, Multiset.coe_toList]

lemma nonempty_finset_card_eq {n k : ℕ} (hn : 1 ≤ n) :
    Nonempty { I : Finset (Fin (n * k)) // I.card = k } := by
  have hle : k ≤ Fintype.card (Fin (n * k)) := by
    rw [Fintype.card_fin]
    exact Nat.le_mul_of_pos_left k (by omega)
  obtain ⟨I, hI⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin (n * k)))) hle
  exact ⟨⟨I, hI.2⟩⟩

/-- Uniform random `k`-sub-multiset law `subMultisetPMF H ∈ Δ(Sym α k)` drawn from a
size-`(n * k)` multiset `H ∈ Sym α (n * k)` (requires `1 ≤ n`). -/
noncomputable def subMultisetPMF {α : Type*} [DecidableEq α] {n k : ℕ} (hn : 1 ≤ n)
    (H : Sym α (n * k)) : PMF (Sym α k) :=
  letI := nonempty_finset_card_eq (n := n) (k := k) hn
  (uniformFintypePMF { I : Finset (Fin (n * k)) // I.card = k }).map fun I =>
    ⟨I.val.val.map (repTuple H), by rw [Multiset.card_map]; exact I.property⟩

lemma card_finset_card_eq (m k : ℕ) :
    Fintype.card { I : Finset (Fin m) // I.card = k } = Nat.choose m k := by
  classical
  have h1 : Fintype.card { I : Finset (Fin m) // I.card = k } =
      ((Finset.univ : Finset (Fin m)).powersetCard k).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun I => ⟨I.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, I.property⟩⟩
        invFun := fun I => ⟨I.val, (Finset.mem_powersetCard.mp I.property).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Key combinatorial domination inequality for a single size-`(n * k)` multiset `H`:
if `H` contains some size-`k` sub-multiset `U ∈ T`, then `1 ≤ choose (n*k) k * Pr[subMultisetPMF H ∈ T]`. -/
lemma indicator_exists_sub_le_choose_mul_subMultisetPMF {α : Type*} [Fintype α] [DecidableEq α]
    {n k : ℕ} (hn : 1 ≤ n) (H : Sym α (n * k)) (T : Finset (Sym α k)) :
    (if ∃ U : Sym α k, U ∈ T ∧ U.val ≤ H.val then (1 : ℝ) else 0) ≤
      (Nat.choose (n * k) k : ℝ) * ∑ U ∈ T, pmfReal (subMultisetPMF hn H) U := by
  classical
  split_ifs with h
  · obtain ⟨U₀, hU₀T, hU₀le⟩ := h
    have hle' : U₀.val ≤ Multiset.ofList (List.ofFn (repTuple H)) := by
      rwa [ofList_ofFn_repTuple]
    obtain ⟨I₀, hI₀mem, hI₀eq⟩ := exists_powersetCard_submultiset (repTuple H) U₀ hle'
    have hI₀card : I₀.card = k := (Finset.mem_powersetCard.mp hI₀mem).2
    let idx₀ : { I : Finset (Fin (n * k)) // I.card = k } := ⟨I₀, hI₀card⟩
    let _ := nonempty_finset_card_eq (n := n) (k := k) hn
    have hpos_ch : 0 < Nat.choose (n * k) k :=
      Nat.choose_pos (Nat.le_mul_of_pos_left k (by omega))
    have hmass_ge : (1 : ℝ) / (Nat.choose (n * k) k : ℝ) ≤ pmfReal (subMultisetPMF hn H) U₀ := by
      let fMap : { I : Finset (Fin (n * k)) // I.card = k } → Sym α k := fun I =>
        ⟨I.val.val.map (repTuple H), by rw [Multiset.card_map]; exact I.property⟩
      have hEq : U₀ = fMap idx₀ := Subtype.ext hI₀eq.symm
      have hterm :
          (uniformFintypePMF { I : Finset (Fin (n * k)) // I.card = k }) idx₀ ≤
          (subMultisetPMF hn H) U₀ := by
        change (uniformFintypePMF { I : Finset (Fin (n * k)) // I.card = k }) idx₀ ≤
          ((uniformFintypePMF { I : Finset (Fin (n * k)) // I.card = k }).map fMap) U₀
        rw [PMF.map_apply]
        refine le_trans ?_ (le_tsum _ idx₀)
        simp [hEq]
      have htoReal := ENNReal.toReal_mono ((subMultisetPMF hn H).apply_ne_top U₀) hterm
      have hunif : pmfReal (uniformFintypePMF { I : Finset (Fin (n * k)) // I.card = k }) idx₀ =
          1 / (Nat.choose (n * k) k : ℝ) := by
        rw [pmfReal_uniformFintypePMF, card_finset_card_eq]
      exact hunif.symm.le.trans htoReal
    have hsum_ge : pmfReal (subMultisetPMF hn H) U₀ ≤
        ∑ U ∈ T, pmfReal (subMultisetPMF hn H) U :=
      Finset.single_le_sum (f := fun U => pmfReal (subMultisetPMF hn H) U)
        (fun U _ => pmfReal_nonneg _ _) hU₀T
    have hch_pos : (0 : ℝ) < (Nat.choose (n * k) k : ℝ) := Nat.cast_pos.mpr hpos_ch
    calc (1 : ℝ)
        = (Nat.choose (n * k) k : ℝ) * (1 / (Nat.choose (n * k) k : ℝ)) := by
            field_simp [hch_pos.ne']
      _ ≤ (Nat.choose (n * k) k : ℝ) * pmfReal (subMultisetPMF hn H) U₀ :=
            mul_le_mul_of_nonneg_left hmass_ge hch_pos.le
      _ ≤ (Nat.choose (n * k) k : ℝ) * ∑ U ∈ T, pmfReal (subMultisetPMF hn H) U :=
            mul_le_mul_of_nonneg_left hsum_ge hch_pos.le
  · refine mul_nonneg (Nat.cast_nonneg _) ?_
    exact Finset.sum_nonneg fun U _ => pmfReal_nonneg _ _

/-- **Lemma 1 (`lem:domination`, Public-Coin Multi-Message Domination)**:
For any public-coin single-round `k`-message `(ε, δ)`-shuffle DP protocol `P` with `n ≥ 2`,
`k ≥ 1`, and any reference dataset `X₀ : Fin n → X`, there exists a family of reference
distributions `Q : W → PMF (Sym (Option M) k)` (independent of `i` and `x`) such that with
`Γ := exp ε * choose (n * k) k`:
1. For every `i : Fin n`, `x : X`, and event `T : W → Finset (Sym (Option M) k)`:
   `E_W[Pr[R̃_i(x; W) ∈ T_W | W]] ≤ Γ * E_W[Q_W(T_W)] + δ`.
2. For every `i : Fin n`, `x : X`, the clipped excess
   `ρ_{w,x}^{(i)} := ∑ y, max (p_{w,x}^{(i)}(y) - Γ * q_w(y)) 0` lies in `[0, 1]` and satisfies
   `E_W[ρ_{W,x}^{(i)}] ≤ δ`.
3. `log (Γ + 1) < ε + k * log (e * n)` (hence also `< 2 * (ε + k * log (e * n))`). -/
theorem lemma1_public_coin_domination
    {X W M : Type*} [DecidableEq X] [Fintype W] [Fintype M] [DecidableEq M]
    {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
    (P : ShuffleProtocol X W M n k) {ε δ : ℝ}
    (hDP : P.IsShuffleDP ε δ) (X₀ : Fin n → X) :
    ∃ Q : W → PMF (Sym (Option M) k),
      let Γ := Real.exp ε * (Nat.choose (n * k) k : ℝ)
      (∀ (i : Fin n) (x : X) (T : W → Finset (Sym (Option M) k)),
        ∑ w : W, pmfReal P.publicCoin w * (∑ y ∈ T w, pmfReal (P.paddedRandomizer i w x) y) ≤
        Γ * (∑ w : W, pmfReal P.publicCoin w * (∑ y ∈ T w, pmfReal (Q w) y)) + δ) ∧
      (∀ (i : Fin n) (x : X),
        (∀ w : W,
          0 ≤ (∑ y : Sym (Option M) k, max (pmfReal (P.paddedRandomizer i w x) y - Γ * pmfReal (Q w) y) 0) ∧
          (∑ y : Sym (Option M) k, max (pmfReal (P.paddedRandomizer i w x) y - Γ * pmfReal (Q w) y) 0) ≤ 1) ∧
        ∑ w : W, pmfReal P.publicCoin w *
          (∑ y : Sym (Option M) k, max (pmfReal (P.paddedRandomizer i w x) y - Γ * pmfReal (Q w) y) 0) ≤ δ) ∧
      Real.log (Γ + 1) < ε + (k : ℝ) * Real.log (Real.exp 1 * (n : ℝ)) := by
  classical
  have hn1 : 1 ≤ n := by omega
  let condHist : W → PMF (Sym (Option M) (n * k)) := fun w =>
    (pmfPi (fun j => P.paddedRandomizer j w (X₀ j))).map paddedShuffleHist
  let Q : W → PMF (Sym (Option M) k) := fun w =>
    (condHist w).bind (subMultisetPMF hn1)
  have hdom : ∀ (i : Fin n) (x : X) (T : W → Finset (Sym (Option M) k)),
      ∑ w : W, pmfReal P.publicCoin w * (∑ y ∈ T w, pmfReal (P.paddedRandomizer i w x) y) ≤
      (Real.exp ε * (Nat.choose (n * k) k : ℝ)) *
        (∑ w : W, pmfReal P.publicCoin w * (∑ y ∈ T w, pmfReal (Q w) y)) + δ := by
    intro i x T
    set Γ := Real.exp ε * (Nat.choose (n * k) k : ℝ)
    let E_T : Set (W × Sym (Option M) (n * k)) :=
      { wh | ∃ U : Sym (Option M) k, U ∈ T wh.1 ∧ U.val ≤ wh.2.val }
    let X_i : Fin n → X := Function.update X₀ i x
    have hview_eval : ∀ (D : Fin n → X),
        letI : MeasurableSpace (W × Sym (Option M) (n * k)) := ⊤
        ((P.paddedShuffleViewPMF D).toMeasure E_T).toReal =
          ∑ w : W, pmfReal P.publicCoin w *
            ∑ Y : Fin n → Sym (Option M) k,
              (∏ j : Fin n, pmfReal (P.paddedRandomizer j w (D j)) (Y j)) *
              (if (w, paddedShuffleHist Y) ∈ E_T then (1 : ℝ) else 0) := by
      intro D
      let _ : MeasurableSpace (W × Sym (Option M) (n * k)) := ⊤
      have _ : DiscreteMeasurableSpace (W × Sym (Option M) (n * k)) := ⟨fun _ => trivial⟩
      rw [pmf_toMeasure_apply_finset]
      have hmap_sum : ∀ (p : PMF (W × (Fin n → Sym (Option M) k))),
          ∑ wh : W × Sym (Option M) (n * k),
            (if wh ∈ E_T then pmfReal (p.map fun wy => (wy.1, paddedShuffleHist wy.2)) wh else 0) =
          ∑ wy : W × (Fin n → Sym (Option M) k),
            pmfReal p wy * (if (wy.1, paddedShuffleHist wy.2) ∈ E_T then (1 : ℝ) else 0) := by
        intro p
        have hpmf_map : ∀ wh, pmfReal (p.map fun wy => (wy.1, paddedShuffleHist wy.2)) wh =
            ∑ wy : W × (Fin n → Sym (Option M) k),
              if wh = (wy.1, paddedShuffleHist wy.2) then pmfReal p wy else 0 := by
          intro wh
          unfold pmfReal
          rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun wy _ => by
            split_ifs <;> simp [p.apply_ne_top wy])]
          refine Finset.sum_congr rfl fun wy _ => by split_ifs <;> simp
        simp_rw [hpmf_map]
        calc ∑ wh : W × Sym (Option M) (n * k),
              (if wh ∈ E_T then
                ∑ wy : W × (Fin n → Sym (Option M) k),
                  if wh = (wy.1, paddedShuffleHist wy.2) then pmfReal p wy else 0
               else 0)
            = ∑ wh : W × Sym (Option M) (n * k),
              ∑ wy : W × (Fin n → Sym (Option M) k),
                if wh ∈ E_T ∧ wh = (wy.1, paddedShuffleHist wy.2) then pmfReal p wy else 0 := by
              refine Finset.sum_congr rfl fun wh _ => ?_
              split_ifs with hwh
              · refine Finset.sum_congr rfl fun wy _ => by simp [hwh]
              · simp [hwh]
          _ = ∑ wy : W × (Fin n → Sym (Option M) k),
              ∑ wh : W × Sym (Option M) (n * k),
                if wh ∈ E_T ∧ wh = (wy.1, paddedShuffleHist wy.2) then pmfReal p wy else 0 :=
              Finset.sum_comm
          _ = ∑ wy : W × (Fin n → Sym (Option M) k),
                pmfReal p wy * (if (wy.1, paddedShuffleHist wy.2) ∈ E_T then (1 : ℝ) else 0) := by
              refine Finset.sum_congr rfl fun wy _ => ?_
              rw [Finset.sum_eq_single (wy.1, paddedShuffleHist wy.2)]
              · by_cases hmem : (wy.1, paddedShuffleHist wy.2) ∈ E_T <;> simp [hmem]
              · intro wh _ hne
                simp [hne]
              · intro habs; exact absurd (Finset.mem_univ _) habs
      rw [ShuffleProtocol.paddedShuffleViewPMF, hmap_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun Y _ => ?_
      rw [ShuffleProtocol.paddedJointPMF, pmfReal_jointPMF, pmfPi_real_apply, mul_assoc]
    -- Step (i): containment of user i's padded output Y_i inside paddedShuffleHist Y
    have hstep1 :
        ∑ w : W, pmfReal P.publicCoin w * (∑ y ∈ T w, pmfReal (P.paddedRandomizer i w x) y) ≤
        letI : MeasurableSpace (W × Sym (Option M) (n * k)) := ⊤
        ((P.paddedShuffleViewPMF X_i).toMeasure E_T).toReal := by
      rw [hview_eval X_i]
      refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (pmfReal_nonneg _ _)
      have hmarg :
          (∑ y ∈ T w, pmfReal (P.paddedRandomizer i w x) y) =
          ∑ Y : Fin n → Sym (Option M) k,
            (∏ j : Fin n, pmfReal (P.paddedRandomizer j w (X_i j)) (Y j)) *
            (if Y i ∈ T w then (1 : ℝ) else 0) := by
        rw [sum_prod_eval (fun j y => pmfReal (P.paddedRandomizer j w (X_i j)) y)
          (fun j => pmfReal_sum_one _) i (fun y => if y ∈ T w then (1 : ℝ) else 0)]
        have hXi : X_i i = x := Function.update_self i x X₀
        have hfilt : Finset.univ.filter (fun y => y ∈ T w) = T w := by
          ext y; simp
        symm
        calc ∑ y : Sym (Option M) k,
              pmfReal (P.paddedRandomizer i w (X_i i)) y * (if y ∈ T w then (1 : ℝ) else 0)
            = ∑ y : Sym (Option M) k,
              if y ∈ T w then pmfReal (P.paddedRandomizer i w x) y else 0 := by
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [hXi]; split_ifs <;> ring
          _ = ∑ y ∈ T w, pmfReal (P.paddedRandomizer i w x) y := by
              rw [← Finset.sum_filter, hfilt]
      rw [hmarg]
      refine Finset.sum_le_sum fun Y _ => mul_le_mul_of_nonneg_left ?_
        (Finset.prod_nonneg fun j _ => pmfReal_nonneg _ _)
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; apply h2
        refine ⟨Y i, h1, ?_⟩
        change (Y i).val ≤ ∑ j : Fin n, (Y j).val
        rw [← Finset.add_sum_erase Finset.univ (fun j => (Y j).val) (Finset.mem_univ i)]
        exact Multiset.le_add_right _ _
      · norm_num
      · exact le_rfl
    -- Step (ii): (ε, δ)-DP on adjacent datasets (X_i, X₀)
    have hstep2 :
        letI : MeasurableSpace (W × Sym (Option M) (n * k)) := ⊤
        ((P.paddedShuffleViewPMF X_i).toMeasure E_T).toReal ≤
        Real.exp ε * ((P.paddedShuffleViewPMF X₀).toMeasure E_T).toReal + δ := by
      let _ : MeasurableSpace (W × Sym (Option M) (n * k)) := ⊤
      have hpadDP := hDP.padded
      have hadj : DPTheory.HammingAdj X_i X₀ :=
        DPTheory.hammingAdj_symm (DPTheory.hammingAdj_update X₀ i x)
      exact DPTheory.approxDP_toReal hpadDP.2.2.2 hpadDP.2.2.1 hadj trivial
    -- Step (iii): union bound over choose (n*k) k sub-multisets
    have hstep3 :
        letI : MeasurableSpace (W × Sym (Option M) (n * k)) := ⊤
        ((P.paddedShuffleViewPMF X₀).toMeasure E_T).toReal ≤
        (Nat.choose (n * k) k : ℝ) *
          ∑ w : W, pmfReal P.publicCoin w * (∑ y ∈ T w, pmfReal (Q w) y) := by
      let _ : MeasurableSpace (W × Sym (Option M) (n * k)) := ⊤
      have _ : DiscreteMeasurableSpace (W × Sym (Option M) (n * k)) := ⟨fun _ => trivial⟩
      rw [pmf_toMeasure_apply_finset]
      have hfactor : ∀ (w : W) (H : Sym (Option M) (n * k)),
          pmfReal (P.paddedShuffleViewPMF X₀) (w, H) =
            pmfReal P.publicCoin w * pmfReal (condHist w) H := by
        intro w H
        have heq : P.paddedShuffleViewPMF X₀ = jointPMF P.publicCoin condHist := by
          ext ⟨w', H'⟩
          simp only [ShuffleProtocol.paddedShuffleViewPMF, ShuffleProtocol.paddedJointPMF,
            jointPMF, PMF.map_bind, PMF.map_comp, condHist]
          rfl
        rw [heq, pmfReal_jointPMF]
      have hQ_T : ∀ w : W,
          (∑ y ∈ T w, pmfReal (Q w) y) =
          ∑ H : Sym (Option M) (n * k), pmfReal (condHist w) H *
            (∑ y ∈ T w, pmfReal (subMultisetPMF hn1 H) y) := by
        intro w
        have hQ_pt : ∀ y : Sym (Option M) k,
            pmfReal (Q w) y =
              ∑ H : Sym (Option M) (n * k),
                pmfReal (condHist w) H * pmfReal (subMultisetPMF hn1 H) y := by
          intro y
          unfold pmfReal Q
          rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun H _ =>
            ENNReal.mul_ne_top ((condHist w).apply_ne_top H)
              ((subMultisetPMF hn1 H).apply_ne_top y))]
          refine Finset.sum_congr rfl fun H _ => ENNReal.toReal_mul
        simp_rw [hQ_pt]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun H _ => (Finset.mul_sum _ _ _).symm
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_le_sum fun w _ => ?_
      rw [hQ_T w, ← mul_assoc, mul_comm (Nat.choose (n * k) k : ℝ) (pmfReal P.publicCoin w),
          mul_assoc, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun H _ => ?_
      have hpt := indicator_exists_sub_le_choose_mul_subMultisetPMF hn1 H (T w)
      have hLHS : (if (w, H) ∈ E_T then pmfReal (P.paddedShuffleViewPMF X₀) (w, H) else 0) =
          pmfReal P.publicCoin w * (pmfReal (condHist w) H *
            if ∃ U : Sym (Option M) k, U ∈ T w ∧ U.val ≤ H.val then (1 : ℝ) else 0) := by
        rw [hfactor w H]
        by_cases h1 : (w, H) ∈ E_T
        · have h2 : ∃ U : Sym (Option M) k, U ∈ T w ∧ U.val ≤ H.val := h1
          simp only [h1, h2, ↓reduceIte, mul_one]
        · have h2 : ¬∃ U : Sym (Option M) k, U ∈ T w ∧ U.val ≤ H.val := h1
          simp only [h1, h2, ↓reduceIte, mul_zero]
      rw [hLHS]
      have hmul : pmfReal P.publicCoin w *
          (pmfReal (condHist w) H *
            (if ∃ U : Sym (Option M) k, U ∈ T w ∧ U.val ≤ H.val then (1 : ℝ) else 0)) ≤
          pmfReal P.publicCoin w *
          (pmfReal (condHist w) H *
            ((Nat.choose (n * k) k : ℝ) * ∑ y ∈ T w, pmfReal (subMultisetPMF hn1 H) y)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hpt (pmfReal_nonneg _ _)) (pmfReal_nonneg _ _)
      linarith
    have hexp_pos : 0 ≤ Real.exp ε := Real.exp_nonneg ε
    have hmul3 := mul_le_mul_of_nonneg_left hstep3 hexp_pos
    calc ∑ w : W, pmfReal P.publicCoin w * (∑ y ∈ T w, pmfReal (P.paddedRandomizer i w x) y)
        ≤ Real.exp ε *
            ((Nat.choose (n * k) k : ℝ) *
              ∑ w : W, pmfReal P.publicCoin w * (∑ y ∈ T w, pmfReal (Q w) y)) + δ := by
          linarith
      _ = Γ * (∑ w : W, pmfReal P.publicCoin w * (∑ y ∈ T w, pmfReal (Q w) y)) + δ := by
          simp only [Γ]; ring
  refine ⟨Q, hdom, ?_, log_gamma_add_one_lt_L hn hk hDP.2.1⟩
  -- Part 2: Clipped excess ρ_{w,x}^{(i)} ∈ [0, 1] and E_W[ρ] ≤ δ
  intro i x
  set Γ := Real.exp ε * (Nat.choose (n * k) k : ℝ)
  have hΓ_nonneg : 0 ≤ Γ := mul_nonneg (Real.exp_nonneg ε) (Nat.cast_nonneg _)
  constructor
  · intro w
    constructor
    · exact Finset.sum_nonneg fun y _ => le_max_right _ _
    · calc ∑ y : Sym (Option M) k, max (pmfReal (P.paddedRandomizer i w x) y - Γ * pmfReal (Q w) y) 0
          ≤ ∑ y : Sym (Option M) k, pmfReal (P.paddedRandomizer i w x) y := by
            refine Finset.sum_le_sum fun y _ => max_le ?_ (pmfReal_nonneg _ _)
            have : 0 ≤ Γ * pmfReal (Q w) y := mul_nonneg hΓ_nonneg (pmfReal_nonneg _ _)
            linarith
        _ = 1 := pmfReal_sum_one _
  · let Tstar : W → Finset (Sym (Option M) k) :=
      fun w => Finset.univ.filter fun y => Γ * pmfReal (Q w) y < pmfReal (P.paddedRandomizer i w x) y
    have hNP := hdom i x Tstar
    have hrew : ∀ w : W,
        (∑ y : Sym (Option M) k, max (pmfReal (P.paddedRandomizer i w x) y - Γ * pmfReal (Q w) y) 0) =
        (∑ y ∈ Tstar w, pmfReal (P.paddedRandomizer i w x) y) -
        Γ * (∑ y ∈ Tstar w, pmfReal (Q w) y) := by
      intro w
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib,
          ← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun y => Γ * pmfReal (Q w) y < pmfReal (P.paddedRandomizer i w x) y)]
      have hzero : ∑ y ∈ Finset.univ.filter
            (fun y => ¬(Γ * pmfReal (Q w) y < pmfReal (P.paddedRandomizer i w x) y)),
            max (pmfReal (P.paddedRandomizer i w x) y - Γ * pmfReal (Q w) y) 0 = 0 := by
        refine Finset.sum_eq_zero fun y hy => ?_
        have hle : pmfReal (P.paddedRandomizer i w x) y ≤ Γ * pmfReal (Q w) y :=
          not_lt.mp (Finset.mem_filter.mp hy).2
        exact max_eq_right (by linarith)
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hgt : Γ * pmfReal (Q w) y < pmfReal (P.paddedRandomizer i w x) y :=
        (Finset.mem_filter.mp hy).2
      exact max_eq_left (by linarith)
    simp_rw [hrew, mul_sub, Finset.sum_sub_distrib]
    have hpull :
        ∑ w : W, pmfReal P.publicCoin w * (Γ * ∑ y ∈ Tstar w, pmfReal (Q w) y) =
        Γ * ∑ w : W, pmfReal P.publicCoin w * (∑ y ∈ Tstar w, pmfReal (Q w) y) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => by ring
    rw [hpull]
    linarith

/-- Clipped sub-density `p̃(y) = min (p y) (Γ * q y)`. -/
noncomputable def clippedSubDensity {Y : Type*} (p q : Y → ℝ) (Γ : ℝ) (y : Y) : ℝ :=
  min (p y) (Γ * q y)

/-- Clipped excess `ρ = ∑ y, max (p y - Γ * q y) 0`. -/
noncomputable def clippedExcess {Y : Type*} [Fintype Y] (p q : Y → ℝ) (Γ : ℝ) : ℝ :=
  ∑ y : Y, max (p y - Γ * q y) 0

/-- Exact `Q`-redistributed density `μ(y) = min (p y) (Γ * q y) + ρ * q y`
(Eq. `eq:q-redistribution`). -/
noncomputable def redistributedDensity {Y : Type*} [Fintype Y] (p q : Y → ℝ) (Γ : ℝ) (y : Y) : ℝ :=
  clippedSubDensity p q Γ y + clippedExcess p q Γ * q y

lemma clippedExcess_eq_one_sub_sum_min {Y : Type*} [Fintype Y] {p q : Y → ℝ} {Γ : ℝ}
    (hp_sum : ∑ y : Y, p y = 1) :
    clippedExcess p q Γ = 1 - ∑ y : Y, clippedSubDensity p q Γ y := by
  unfold clippedExcess clippedSubDensity
  have hpt : ∀ y : Y, max (p y - Γ * q y) 0 + min (p y) (Γ * q y) = p y := by
    intro y
    by_cases h : p y ≤ Γ * q y
    · rw [min_eq_left h, max_eq_right (by linarith)]; ring
    · push Not at h
      rw [min_eq_right h.le, max_eq_left (by linarith)]; ring
  have hsum : ∑ y : Y, max (p y - Γ * q y) 0 + ∑ y : Y, min (p y) (Γ * q y) = 1 := by
    rw [← Finset.sum_add_distrib]
    simp_rw [hpt]
    exact hp_sum
  linarith

/-- **Lemma 2 (`lem:clipping`, Exact `Q`-Redistribution Clipping)**:
Turns average-case `(Γ, δ)`-domination across public coins `W` into:
1. Pointwise pure `(Γ + 1, 0)`-domination at EVERY coin `w`: `μ_{w,x}^{(i)}(y) ≤ (Γ + 1) * q_w(y)`.
2. Pointwise TV error `tvFin (p_{w,x}^{(i)}) (μ_{w,x}^{(i)}) ≤ ρ_{w,x}^{(i)}`, hence
   `E_W[tvFin (p_{W,x}^{(i)}) (μ_{W,x}^{(i)})] ≤ δ`.
3. For any distribution `π` on `X`, the joint TV distance between `Law_π(W, Ỹ_{1:n})` and
   `Law_π(W, Ŷ_{1:n})` is at most `n * δ`. -/
theorem lemma2_q_redistribution_clipping
    {X W Y : Type*} [Fintype X] [Fintype W] [Fintype Y] {n : ℕ}
    (pW : W → ℝ) (hpW : ∀ w, 0 ≤ pW w)
    (p : Fin n → W → X → Y → ℝ)
    (hp_nn : ∀ i w x y, 0 ≤ p i w x y)
    (hp_sum : ∀ i w x, ∑ y : Y, p i w x y = 1)
    (q : W → Y → ℝ)
    (hq_nn : ∀ w y, 0 ≤ q w y)
    (hq_sum : ∀ w, ∑ y : Y, q w y = 1)
    {Γ δ : ℝ} (hΓ : 0 ≤ Γ)
    (hexcess : ∀ i x, ∑ w : W, pW w * clippedExcess (p i w x) (q w) Γ ≤ δ) :
    let μ : Fin n → W → X → Y → ℝ := fun i w x => redistributedDensity (p i w x) (q w) Γ
    -- (1) μ is a probability density satisfying pointwise pure (Γ + 1, 0)-domination
    (∀ i w x, (∀ y, 0 ≤ μ i w x y) ∧ (∑ y : Y, μ i w x y = 1) ∧
      ∀ y, μ i w x y ≤ (Γ + 1) * q w y) ∧
    -- (2) TV error ≤ ρ pointwise, and E_W[TV] ≤ δ
    (∀ i w x, tvFin (p i w x) (μ i w x) ≤ clippedExcess (p i w x) (q w) Γ) ∧
    (∀ i x, ∑ w : W, pW w * tvFin (p i w x) (μ i w x) ≤ δ) ∧
    -- (3) Joint TV error under i.i.d. X ~ π^n is ≤ n * δ
    (∀ (π : X → ℝ), (∀ x, 0 ≤ π x) → (∑ x : X, π x = 1) →
      tvFin
        (fun wy : W × (Fin n → Y) =>
          pW wy.1 * ∏ i : Fin n, ∑ x : X, π x * p i wy.1 x (wy.2 i))
        (fun wy : W × (Fin n → Y) =>
          pW wy.1 * ∏ i : Fin n, ∑ x : X, π x * μ i wy.1 x (wy.2 i)) ≤ (n : ℝ) * δ) := by
  intro μ
  have hρ_bounds : ∀ i w x,
      0 ≤ clippedExcess (p i w x) (q w) Γ ∧ clippedExcess (p i w x) (q w) Γ ≤ 1 := by
    intro i w x
    constructor
    · exact Finset.sum_nonneg fun y _ => le_max_right _ _
    · calc clippedExcess (p i w x) (q w) Γ
          ≤ ∑ y : Y, p i w x y := by
            refine Finset.sum_le_sum fun y _ => max_le ?_ (hp_nn i w x y)
            have : 0 ≤ Γ * q w y := mul_nonneg hΓ (hq_nn w y)
            linarith
        _ = 1 := hp_sum i w x
  have h1 : ∀ i w x, (∀ y, 0 ≤ μ i w x y) ∧ (∑ y : Y, μ i w x y = 1) ∧
      ∀ y, μ i w x y ≤ (Γ + 1) * q w y := by
    intro i w x
    obtain ⟨hρ0, hρ1⟩ := hρ_bounds i w x
    refine ⟨?_, ?_, ?_⟩
    · intro y
      unfold μ redistributedDensity clippedSubDensity
      have hmin : 0 ≤ min (p i w x y) (Γ * q w y) :=
        le_min (hp_nn i w x y) (mul_nonneg hΓ (hq_nn w y))
      have hadd : 0 ≤ clippedExcess (p i w x) (q w) Γ * q w y :=
        mul_nonneg hρ0 (hq_nn w y)
      linarith
    · unfold μ redistributedDensity
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hq_sum w, mul_one,
          clippedExcess_eq_one_sub_sum_min (hp_sum i w x)]
      ring
    · intro y
      unfold μ redistributedDensity clippedSubDensity
      have hmin_le : min (p i w x y) (Γ * q w y) ≤ Γ * q w y := min_le_right _ _
      have hmul_le : clippedExcess (p i w x) (q w) Γ * q w y ≤ 1 * q w y :=
        mul_le_mul_of_nonneg_right hρ1 (hq_nn w y)
      linarith
  have h2a : ∀ i w x, tvFin (p i w x) (μ i w x) ≤ clippedExcess (p i w x) (q w) Γ := by
    intro i w x
    rw [tvFin_eq_sum_max_zero (hp_sum i w x) (h1 i w x).2.1]
    unfold clippedExcess
    refine Finset.sum_le_sum fun y _ => ?_
    have hρq : 0 ≤ clippedExcess (p i w x) (q w) Γ * q w y :=
      mul_nonneg (hρ_bounds i w x).1 (hq_nn w y)
    have hsub : p i w x y - μ i w x y ≤ max (p i w x y - Γ * q w y) 0 := by
      unfold μ redistributedDensity clippedSubDensity
      by_cases h : p i w x y ≤ Γ * q w y
      · rw [min_eq_left h, max_eq_right (by linarith)]; linarith
      · push Not at h
        rw [min_eq_right h.le, max_eq_left (by linarith)]; linarith
    exact max_le hsub (le_max_right _ _)
  have h2b : ∀ i x, ∑ w : W, pW w * tvFin (p i w x) (μ i w x) ≤ δ := by
    intro i x
    calc ∑ w : W, pW w * tvFin (p i w x) (μ i w x)
        ≤ ∑ w : W, pW w * clippedExcess (p i w x) (q w) Γ :=
          Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h2a i w x) (hpW w)
      _ ≤ δ := hexcess i x
  refine ⟨h1, h2a, h2b, ?_⟩
  -- Part 3: Joint TV under i.i.d. X ~ π^n
  intro π hπ hπ_sum
  have hjoint := tvFin_joint_same_marginal pW hpW
    (p := fun w (Yvec : Fin n → Y) => ∏ i : Fin n, ∑ x : X, π x * p i w x (Yvec i))
    (q := fun w (Yvec : Fin n → Y) => ∏ i : Fin n, ∑ x : X, π x * μ i w x (Yvec i))
  rw [hjoint]
  have hprod_le : ∀ w : W,
      tvFin
        (fun Yvec : Fin n → Y => ∏ i : Fin n, ∑ x : X, π x * p i w x (Yvec i))
        (fun Yvec : Fin n → Y => ∏ i : Fin n, ∑ x : X, π x * μ i w x (Yvec i)) ≤
      ∑ i : Fin n, ∑ x : X, π x * tvFin (p i w x) (μ i w x) := by
    intro w
    have hmix_p_nn : ∀ i y, 0 ≤ ∑ x : X, π x * p i w x y :=
      fun i y => Finset.sum_nonneg fun x _ => mul_nonneg (hπ x) (hp_nn i w x y)
    have hmix_p_sum : ∀ i, ∑ y : Y, ∑ x : X, π x * p i w x y = 1 := by
      intro i
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hp_sum i w, mul_one]
      exact hπ_sum
    have hmix_μ_nn : ∀ i y, 0 ≤ ∑ x : X, π x * μ i w x y :=
      fun i y => Finset.sum_nonneg fun x _ => mul_nonneg (hπ x) ((h1 i w x).1 y)
    have hmix_μ_sum : ∀ i, ∑ y : Y, ∑ x : X, π x * μ i w x y = 1 := by
      intro i
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, (h1 i w _).2.1, mul_one]
      exact hπ_sum
    calc tvFin
          (fun Yvec : Fin n → Y => ∏ i : Fin n, ∑ x : X, π x * p i w x (Yvec i))
          (fun Yvec : Fin n → Y => ∏ i : Fin n, ∑ x : X, π x * μ i w x (Yvec i))
        ≤ ∑ i : Fin n, tvFin
            (fun y => ∑ x : X, π x * p i w x y)
            (fun y => ∑ x : X, π x * μ i w x y) :=
          tvFin_prod_le_sum
            (fun i y => ∑ x : X, π x * p i w x y)
            (fun i y => ∑ x : X, π x * μ i w x y)
            hmix_p_nn hmix_p_sum hmix_μ_nn hmix_μ_sum
      _ ≤ ∑ i : Fin n, ∑ x : X, π x * tvFin (p i w x) (μ i w x) :=
          Finset.sum_le_sum fun i _ => tvFin_mix_le π hπ (fun x => p i w x) (fun x => μ i w x)
  let g : Fin n → W → X → ℝ := fun i w x => tvFin (p i w x) (μ i w x)
  have hswap :
      (∑ w : W, pW w * ∑ i : Fin n, ∑ x : X, π x * g i w x) =
      ∑ i : Fin n, ∑ x : X, π x * ∑ w : W, pW w * g i w x := by
    calc ∑ w : W, pW w * ∑ i : Fin n, ∑ x : X, π x * g i w x
        = ∑ w : W, ∑ i : Fin n, pW w * ∑ x : X, π x * g i w x := by
          refine Finset.sum_congr rfl fun w _ => Finset.mul_sum _ _ _
      _ = ∑ i : Fin n, ∑ w : W, pW w * ∑ x : X, π x * g i w x := Finset.sum_comm
      _ = ∑ i : Fin n, ∑ w : W, ∑ x : X, pW w * (π x * g i w x) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun w _ =>
            Finset.mul_sum _ _ _
      _ = ∑ i : Fin n, ∑ x : X, ∑ w : W, pW w * (π x * g i w x) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i : Fin n, ∑ x : X, π x * ∑ w : W, pW w * g i w x := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun w _ => by ring
  calc ∑ w : W, pW w *
        tvFin
          (fun Yvec : Fin n → Y => ∏ i : Fin n, ∑ x : X, π x * p i w x (Yvec i))
          (fun Yvec : Fin n → Y => ∏ i : Fin n, ∑ x : X, π x * μ i w x (Yvec i))
      ≤ ∑ w : W, pW w * ∑ i : Fin n, ∑ x : X, π x * g i w x :=
        Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hprod_le w) (hpW w)
    _ = ∑ i : Fin n, ∑ x : X, π x * ∑ w : W, pW w * g i w x := hswap
    _ ≤ ∑ _i : Fin n, ∑ x : X, π x * δ :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (h2b i x) (hπ x)
    _ = (n : ℝ) * δ := by
        simp_rw [← Finset.sum_mul, hπ_sum]
        simp

end DominationAndClipping

/-! ### Section 3: KL Tensorization, KL-Superadditivity, Lemmas 3–4, and Theorem 1 (`thm:vecmean`) -/

section Level1AndVecMean

/-- Coordinate marginal of a distribution `ν` on `Fin d → α` at index `j`. -/
def coordMarg {d : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (ν : (Fin d → α) → ℝ) (j : Fin d) (b : α) : ℝ :=
  ∑ z : Fin d → α, if z j = b then ν z else 0

/-- Joint KL divergence for conditional distributions sharing the same first marginal `pW`. -/
lemma klDivFin_joint_same_marginal {α β : Type*} [Fintype α] [Fintype β]
    (pW : α → ℝ) (hpW : ∀ w, 0 ≤ pW w) (p q : α → β → ℝ) :
    klDivFin (fun wy : α × β => pW wy.1 * p wy.1 wy.2)
             (fun wy : α × β => pW wy.1 * q wy.1 wy.2) =
      ∑ w : α, pW w * klDivFin (p w) (q w) := by
  unfold klDivFin
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rcases eq_or_lt_of_le (hpW w) with hw0 | hwpos
  · dsimp only; rw [← hw0, zero_mul, zero_mul, zero_mul]
  · rw [mul_div_mul_left _ _ hwpos.ne', mul_assoc]

/-- Finite product KL tensorization:
`klDivFin (∏ p_i) (∏ q_i) = ∑ i, klDivFin (p_i) (q_i)`. -/
theorem klDivFin_prod_eq_sum {n : ℕ} {α : Type*} [Fintype α]
    (p q : Fin n → α → ℝ)
    (hp : ∀ i a, 0 ≤ p i a) (hp_sum : ∀ i, ∑ a, p i a = 1)
    (hq : ∀ i a, 0 ≤ q i a)
    (hac : ∀ i a, q i a = 0 → p i a = 0) :
    klDivFin (fun g : Fin n → α => ∏ i, p i (g i)) (fun g : Fin n → α => ∏ i, q i (g i)) =
      ∑ i : Fin n, klDivFin (p i) (q i) := by
  induction n with
  | zero =>
    unfold klDivFin
    simp
  | succ m ih =>
    let p' : Fin m → α → ℝ := fun i => p i.castSucc
    let q' : Fin m → α → ℝ := fun i => q i.castSucc
    let pLast : α → ℝ := p (Fin.last m)
    let qLast : α → ℝ := q (Fin.last m)
    have hsplit : ∀ (f : (Fin (m + 1) → α) → ℝ),
        ∑ g : Fin (m + 1) → α, f g =
          ∑ g' : Fin m → α, ∑ a : α, f (Fin.snoc (α := fun _ => α) g' a) := by
      intro f
      rw [← Equiv.sum_comp (piFinSnocEquiv m α), Fintype.sum_prod_type]
      rfl
    have hprod_snoc : ∀ (r : Fin (m + 1) → α → ℝ) (g' : Fin m → α) (a : α),
        (∏ i : Fin (m + 1), r i (Fin.snoc (α := fun _ => α) g' a i)) =
          (∏ i : Fin m, r i.castSucc (g' i)) * r (Fin.last m) a := by
      intro r g' a
      rw [Fin.prod_univ_castSucc]
      simp [Fin.snoc]
    have hterm : ∀ (g' : Fin m → α) (a : α),
        let P' := ∏ i : Fin m, p' i (g' i)
        let Q' := ∏ i : Fin m, q' i (g' i)
        (P' * pLast a) * Real.log ((P' * pLast a) / (Q' * qLast a)) =
          P' * Real.log (P' / Q') * pLast a + P' * (pLast a * Real.log (pLast a / qLast a)) := by
      intro g' a P' Q'
      have hP'nn : 0 ≤ P' := Finset.prod_nonneg fun i _ => hp i.castSucc (g' i)
      have hQ'nn : 0 ≤ Q' := Finset.prod_nonneg fun i _ => hq i.castSucc (g' i)
      have hpLnn : 0 ≤ pLast a := hp (Fin.last m) a
      have hqLnn : 0 ≤ qLast a := hq (Fin.last m) a
      rcases eq_or_lt_of_le hP'nn with hP0 | hPpos
      · rw [← hP0]; simp
      · rcases eq_or_lt_of_le hpLnn with hpL0 | hpLpos
        · rw [← hpL0]; simp
        · have hQpos : 0 < Q' := by
            rcases eq_or_lt_of_le hQ'nn with hQ0 | hQpos
            · exfalso
              obtain ⟨i, _, hi0⟩ := Finset.prod_eq_zero_iff.mp hQ0.symm
              have hpi0 : p' i (g' i) = 0 := hac i.castSucc (g' i) hi0
              have : P' = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hpi0
              linarith
            · exact hQpos
          have hqLpos : 0 < qLast a := by
            rcases eq_or_lt_of_le hqLnn with hq0 | hqpos
            · exfalso
              have : pLast a = 0 := hac (Fin.last m) a hq0.symm
              linarith
            · exact hqpos
          have hdiv : (P' * pLast a) / (Q' * qLast a) = (P' / Q') * (pLast a / qLast a) := by
            field_simp [hQpos.ne', hqLpos.ne']
          rw [hdiv, Real.log_mul (div_pos hPpos hQpos).ne' (div_pos hpLpos hqLpos).ne']
          ring
    have hstep :
        klDivFin (fun g : Fin (m + 1) → α => ∏ i, p i (g i))
                 (fun g : Fin (m + 1) → α => ∏ i, q i (g i)) =
          klDivFin (fun g' : Fin m → α => ∏ i, p' i (g' i))
                   (fun g' : Fin m → α => ∏ i, q' i (g' i)) +
          klDivFin pLast qLast := by
      unfold klDivFin
      rw [hsplit]
      have hrew : ∀ (g' : Fin m → α) (a : α),
          (∏ i : Fin (m + 1), p i (Fin.snoc (α := fun _ => α) g' a i)) *
            Real.log ((∏ i : Fin (m + 1), p i (Fin.snoc (α := fun _ => α) g' a i)) /
                      (∏ i : Fin (m + 1), q i (Fin.snoc (α := fun _ => α) g' a i))) =
          (∏ i : Fin m, p' i (g' i)) *
            Real.log ((∏ i : Fin m, p' i (g' i)) / (∏ i : Fin m, q' i (g' i))) * pLast a +
          (∏ i : Fin m, p' i (g' i)) * (pLast a * Real.log (pLast a / qLast a)) := by
        intro g' a
        rw [hprod_snoc p, hprod_snoc q]
        exact hterm g' a
      simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hpL_sum : ∑ a : α, pLast a = 1 := hp_sum (Fin.last m)
      have hp'_sum : ∑ g' : Fin m → α, ∏ i : Fin m, p' i (g' i) = 1 := by
        rw [← Fintype.prod_sum p']
        exact Finset.prod_eq_one fun i _ => hp_sum i.castSucc
      simp_rw [hpL_sum, mul_one, ← Finset.sum_mul, hp'_sum, one_mul]
    rw [hstep, ih p' q' (fun i => hp i.castSucc) (fun i => hp_sum i.castSucc)
          (fun i => hq i.castSucc) (fun i => hac i.castSucc)]
    exact (Fin.sum_univ_castSucc (fun i => klDivFin (p i) (q i))).symm

/-- Two-factor KL superadditivity (equivalently nonnegativity of mutual information
`I(A; B) = KL(ν ‖ ν_A ⊗ ν_B) ≥ 0` via `DPTheory.klDivFin_nonneg`). -/
theorem klDivFin_superadd_pair {A B : Type*} [Fintype A] [Fintype B]
    (ν : A × B → ℝ) (hν : ∀ ab, 0 ≤ ν ab) (hν_sum : ∑ ab, ν ab = 1)
    (πA : A → ℝ) (hπA : ∀ a, 0 < πA a)
    (πB : B → ℝ) (hπB : ∀ b, 0 < πB b) :
    let νA : A → ℝ := fun a => ∑ b : B, ν (a, b)
    let νB : B → ℝ := fun b => ∑ a : A, ν (a, b)
    klDivFin νA πA + klDivFin νB πB ≤ klDivFin ν (fun ab => πA ab.1 * πB ab.2) := by
  intro νA νB
  have hνA_nn : ∀ a, 0 ≤ νA a := fun a => Finset.sum_nonneg fun b _ => hν (a, b)
  have hνB_nn : ∀ b, 0 ≤ νB b := fun b => Finset.sum_nonneg fun a _ => hν (a, b)
  have hνA_sum : ∑ a : A, νA a = 1 := by
    rw [← Fintype.sum_prod_type]; exact hν_sum
  have hνB_sum : ∑ b : B, νB b = 1 := by
    unfold νB
    rw [Finset.sum_comm, ← Fintype.sum_prod_type]
    exact hν_sum
  have hprod_nn : ∀ ab : A × B, 0 ≤ νA ab.1 * νB ab.2 :=
    fun ab => mul_nonneg (hνA_nn ab.1) (hνB_nn ab.2)
  have hprod_sum : ∑ ab : A × B, νA ab.1 * νB ab.2 = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hνB_sum, mul_one]
    exact hνA_sum
  have hac : ∀ ab : A × B, νA ab.1 * νB ab.2 = 0 → ν ab = 0 := by
    intro ⟨a, b⟩ h0
    rcases mul_eq_zero.mp h0 with ha0 | hb0
    · exact (Finset.sum_eq_zero_iff_of_nonneg (fun b' _ => hν (a, b'))).mp ha0 b (Finset.mem_univ b)
    · exact (Finset.sum_eq_zero_iff_of_nonneg (fun a' _ => hν (a', b))).mp hb0 a (Finset.mem_univ a)
  have hMI_nn : 0 ≤ klDivFin ν (fun ab => νA ab.1 * νB ab.2) :=
    DPTheory.klDivFin_nonneg hν hν_sum hprod_nn hprod_sum hac
  have hdecomp : klDivFin ν (fun ab => πA ab.1 * πB ab.2) =
      klDivFin ν (fun ab => νA ab.1 * νB ab.2) + klDivFin νA πA + klDivFin νB πB := by
    have hpt : ∀ ab : A × B,
        ν ab * Real.log (ν ab / (πA ab.1 * πB ab.2)) =
          ν ab * Real.log (ν ab / (νA ab.1 * νB ab.2)) +
          ν ab * Real.log (νA ab.1 / πA ab.1) +
          ν ab * Real.log (νB ab.2 / πB ab.2) := by
      intro ⟨a, b⟩
      rcases eq_or_lt_of_le (hν (a, b)) with h0 | hpos
      · rw [← h0]; simp
      · have hνA_pos : 0 < νA a := by
          calc 0 < ν (a, b) := hpos
            _ ≤ ∑ b' : B, ν (a, b') :=
              Finset.single_le_sum (f := fun b' => ν (a, b'))
                (fun b' _ => hν (a, b')) (Finset.mem_univ b)
        have hνB_pos : 0 < νB b := by
          calc 0 < ν (a, b) := hpos
            _ ≤ ∑ a' : A, ν (a', b) :=
              Finset.single_le_sum (f := fun a' => ν (a', b))
                (fun a' _ => hν (a', b)) (Finset.mem_univ a)
        have hid : ν (a, b) / (πA a * πB b) =
            (ν (a, b) / (νA a * νB b)) * ((νA a / πA a) * (νB b / πB b)) := by
          field_simp [hνA_pos.ne', hνB_pos.ne', (hπA a).ne', (hπB b).ne']
        rw [hid,
            Real.log_mul (div_pos hpos (mul_pos hνA_pos hνB_pos)).ne'
              (mul_pos (div_pos hνA_pos (hπA a)) (div_pos hνB_pos (hπB b))).ne',
            Real.log_mul (div_pos hνA_pos (hπA a)).ne' (div_pos hνB_pos (hπB b)).ne']
        ring
    unfold klDivFin
    simp_rw [hpt, Finset.sum_add_distrib]
    congr 1
    · congr 1
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only
      rw [← Finset.sum_mul]
    · rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp only
      rw [← Finset.sum_mul]
  linarith

/-- **KL-Superadditivity on Product Measures**:
for any distribution `ν` on `Fin d → α` and strictly positive product measure `π(z) = ∏ j, π_j(z j)`,
`∑ j : Fin d, klDivFin (coordMarg ν j) (π j) ≤ klDivFin ν (fun z => ∏ j, π j (z j))`. -/
theorem klDivFin_superadd_prod {d : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (ν : (Fin d → α) → ℝ) (hν : ∀ z, 0 ≤ ν z) (hν_sum : ∑ z, ν z = 1)
    (π : Fin d → α → ℝ) (hπ : ∀ j b, 0 < π j b) :
    ∑ j : Fin d, klDivFin (coordMarg ν j) (π j) ≤
      klDivFin ν (fun z => ∏ j : Fin d, π j (z j)) := by
  induction d with
  | zero =>
    unfold klDivFin
    have huniq : ν default = 1 := by
      simpa using hν_sum
    simp [huniq]
  | succ m ih =>
    let ν2 : (Fin m → α) × α → ℝ := fun p => ν (Fin.snoc (α := fun _ => α) p.1 p.2)
    have hν2_nn : ∀ p, 0 ≤ ν2 p := fun p => hν _
    have hν2_sum : ∑ p : (Fin m → α) × α, ν2 p = 1 := by
      have hcomp := Equiv.sum_comp (piFinSnocEquiv m α) ν
      simpa [ν2, piFinSnocEquiv] using hcomp.trans hν_sum
    let πInit : (Fin m → α) → ℝ := fun z' => ∏ j : Fin m, π j.castSucc (z' j)
    have hπInit_pos : ∀ z', 0 < πInit z' := fun z' => Finset.prod_pos fun j _ => hπ j.castSucc (z' j)
    let νInit : (Fin m → α) → ℝ := fun z' => ∑ a : α, ν2 (z', a)
    let νLast : α → ℝ := fun a => ∑ z' : Fin m → α, ν2 (z', a)
    have hpair := klDivFin_superadd_pair ν2 hν2_nn hν2_sum πInit hπInit_pos
      (π (Fin.last m)) (hπ (Fin.last m))
    have hkl_eq : klDivFin ν2 (fun p => πInit p.1 * π (Fin.last m) p.2) =
        klDivFin ν (fun z => ∏ j : Fin (m + 1), π j (z j)) := by
      unfold klDivFin
      rw [← Equiv.sum_comp (piFinSnocEquiv m α)]
      refine Finset.sum_congr rfl fun ⟨z', a⟩ _ => ?_
      change ν2 (z', a) * Real.log (ν2 (z', a) / (πInit z' * π (Fin.last m) a)) =
        ν2 (z', a) * Real.log (ν2 (z', a) / (∏ j : Fin (m + 1), π j (Fin.snoc (α := fun _ => α) z' a j)))
      congr 3
      rw [Fin.prod_univ_castSucc]
      simp [πInit, Fin.snoc]
    have hνInit_nn : ∀ z', 0 ≤ νInit z' := fun z' => Finset.sum_nonneg fun a _ => hν2_nn (z', a)
    have hνInit_sum : ∑ z' : Fin m → α, νInit z' = 1 := by
      rw [← Fintype.sum_prod_type]; exact hν2_sum
    have hih := ih νInit hνInit_nn hνInit_sum (fun j => π j.castSucc) (fun j => hπ j.castSucc)
    have hmarg_cast : ∀ (j : Fin m) (b : α),
        coordMarg νInit j b = coordMarg ν j.castSucc b := by
      intro j b
      unfold coordMarg νInit
      rw [← Equiv.sum_comp (piFinSnocEquiv m α), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun z' _ => ?_
      have hsnoc : ∀ a : α, (Fin.snoc (α := fun _ => α) z' a) j.castSucc = z' j :=
        fun a => by simp [Fin.snoc]
      change (if z' j = b then ∑ a : α, ν2 (z', a) else 0) =
        ∑ a : α, if (Fin.snoc (α := fun _ => α) z' a) j.castSucc = b then ν2 (z', a) else 0
      simp_rw [hsnoc]
      split_ifs <;> simp
    have hmarg_last : ∀ b : α, νLast b = coordMarg ν (Fin.last m) b := by
      intro b
      unfold coordMarg νLast
      rw [← Equiv.sum_comp (piFinSnocEquiv m α), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun z' _ => ?_
      change ν2 (z', b) =
        ∑ a : α, if (Fin.snoc (α := fun _ => α) z' a) (Fin.last m) = b then ν2 (z', a) else 0
      simp only [Fin.snoc_last]
      rw [Finset.sum_eq_single b]
      · simp
      · intro a _ hab; simp [hab]
      · intro h; exact absurd (Finset.mem_univ b) h
    have hsum_eq : ∑ j : Fin (m + 1), klDivFin (coordMarg ν j) (π j) =
        (∑ j : Fin m, klDivFin (coordMarg νInit j) (π j.castSucc)) +
        klDivFin νLast (π (Fin.last m)) := by
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        congr 1; ext b; exact (hmarg_cast j b).symm
      · congr 1; ext b; exact (hmarg_last b).symm
    linarith

/-- Flip coordinate `j` of a Boolean vector `θ : Fin d → Bool`. -/
def flipCoord {d : ℕ} (θ : Fin d → Bool) (j : Fin d) : Fin d → Bool :=
  Function.update θ j (!θ j)

lemma flipCoord_involutive {d : ℕ} (j : Fin d) :
    Function.Involutive (fun θ : Fin d → Bool => flipCoord θ j) := by
  intro θ
  ext i
  by_cases hij : i = j
  · subst hij; simp [flipCoord]
  · simp [flipCoord, hij]

/-- Single-coordinate biased Bernoulli distribution `π_{θ_j}(z) = 1/2 + γ * θ_j * z`. -/
noncomputable def biasedBit (γ : ℝ) (θj z : Bool) : ℝ :=
  1 / 2 + γ * DPTheory.signBool θj * DPTheory.signBool z

lemma biasedBit_pos {γ : ℝ} (hγ : |γ| < 1 / 2) (θj z : Bool) :
    0 < biasedBit γ θj z := by
  unfold biasedBit DPTheory.signBool
  rw [abs_lt] at hγ
  cases θj <;> cases z <;> simp <;> linarith

lemma biasedBit_nonneg {γ : ℝ} (hγ : |γ| ≤ 1 / 2) (θj z : Bool) :
    0 ≤ biasedBit γ θj z := by
  unfold biasedBit DPTheory.signBool
  rw [abs_le] at hγ
  cases θj <;> cases z <;> simp <;> linarith

lemma biasedBit_sum_one (γ : ℝ) (θj : Bool) :
    ∑ z : Bool, biasedBit γ θj z = 1 := by
  rw [Fintype.sum_bool]
  unfold biasedBit DPTheory.signBool
  cases θj <;> simp <;> ring

/-- Biased product distribution `π_θ(z) = ∏_{j=1}^d (1/2 + γ θ_j z_j)` on `Fin d → Bool`. -/
noncomputable def biasedProd {d : ℕ} (γ : ℝ) (θ z : Fin d → Bool) : ℝ :=
  ∏ j : Fin d, biasedBit γ (θ j) (z j)

lemma biasedProd_pos {d : ℕ} {γ : ℝ} (hγ : |γ| < 1 / 2) (θ z : Fin d → Bool) :
    0 < biasedProd γ θ z :=
  Finset.prod_pos fun j _ => biasedBit_pos hγ (θ j) (z j)

lemma biasedProd_nonneg {d : ℕ} {γ : ℝ} (hγ : |γ| ≤ 1 / 2) (θ z : Fin d → Bool) :
    0 ≤ biasedProd γ θ z :=
  Finset.prod_nonneg fun j _ => biasedBit_nonneg hγ (θ j) (z j)

lemma biasedProd_sum_one {d : ℕ} (γ : ℝ) (θ : Fin d → Bool) :
    ∑ z : Fin d → Bool, biasedProd γ θ z = 1 := by
  unfold biasedProd
  rw [← Fintype.prod_sum (fun j b => biasedBit γ (θ j) b)]
  exact Finset.prod_eq_one fun j _ => biasedBit_sum_one γ (θ j)

/-- On `Bool`, total variation distance between two distributions summing to 1 is `|p true - q true|`. -/
lemma tvFin_bool_eq_abs {p q : Bool → ℝ} (hp : ∑ b : Bool, p b = 1) (hq : ∑ b : Bool, q b = 1) :
    tvFin p q = |p true - q true| := by
  unfold tvFin
  rw [Fintype.sum_bool] at hp hq ⊢
  have hfalse : p false - q false = -(p true - q true) := by linarith
  rw [hfalse, abs_neg]
  ring

/-- **Lemma 3 (`lem:level1`, Biased Level-1 Inequality via KL-Superadditivity)**:
For `θ : Fin d → Bool`, `γ ∈ (0, 1/2)`, and `f : (Fin d → Bool) → [0, 1]` with positive mean
`μ := ∑ z, π_θ(z) * f(z) > 0`,
`∑ j, (E_{π_{θ⊕j}}[f] - E_{π_θ}[f])^2 ≤ (32 γ^2 / (1 - 4 γ^2)^2) * μ^2 * log (1 / μ)`. -/
theorem lemma3_biased_level1 {d : ℕ} {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2)
    (θ : Fin d → Bool) (f : (Fin d → Bool) → ℝ)
    (hf0 : ∀ z, 0 ≤ f z) (hf1 : ∀ z, f z ≤ 1)
    (hμ : 0 < ∑ z : Fin d → Bool, biasedProd γ θ z * f z) :
    let μ := ∑ z : Fin d → Bool, biasedProd γ θ z * f z
    ∑ j : Fin d, (∑ z : Fin d → Bool, biasedProd γ (flipCoord θ j) z * f z - μ) ^ 2 ≤
      (32 * γ ^ 2 / (1 - 4 * γ ^ 2) ^ 2) * μ ^ 2 * Real.log (1 / μ) := by
  intro μ
  have hμ_ne : μ ≠ 0 := hμ.ne'
  have hγabs : |γ| < 1 / 2 := abs_lt.mpr ⟨by linarith, hγ1⟩
  have hdenom_pos : 0 < 1 - 4 * γ ^ 2 := by nlinarith
  -- Tilted law ν(z) = (f z / μ) * π_θ(z)
  let ν : (Fin d → Bool) → ℝ := fun z => (f z / μ) * biasedProd γ θ z
  have hν_nn : ∀ z, 0 ≤ ν z := fun z =>
    mul_nonneg (div_nonneg (hf0 z) hμ.le) (biasedProd_pos hγabs θ z).le
  have hν_sum : ∑ z : Fin d → Bool, ν z = 1 := by
    have hrew : ∀ z, ν z = (1 / μ) * (biasedProd γ θ z * f z) := fun z => by
      simp only [ν]; ring
    simp_rw [hrew, ← Finset.mul_sum]
    change (1 / μ) * μ = 1
    field_simp [hμ_ne]
  -- KL(ν ‖ π_θ) ≤ log (1 / μ)
  have hkl_le : klDivFin ν (biasedProd γ θ) ≤ Real.log (1 / μ) := by
    unfold klDivFin
    have hpt : ∀ z, ν z * Real.log (ν z / biasedProd γ θ z) ≤ ν z * Real.log (1 / μ) := by
      intro z
      have hπpos := biasedProd_pos hγabs θ z
      rcases eq_or_lt_of_le (hf0 z) with hf0z | hfposz
      · have hν0 : ν z = 0 := by simp [ν, ← hf0z]
        rw [hν0]; simp
      · have hratio : ν z / biasedProd γ θ z = f z / μ := by
          simp only [ν]; field_simp [hπpos.ne']
        rw [hratio]
        refine mul_le_mul_of_nonneg_left ?_ (hν_nn z)
        exact Real.log_le_log (div_pos hfposz hμ) (div_le_div_of_nonneg_right (hf1 z) hμ.le)
    calc ∑ z : Fin d → Bool, ν z * Real.log (ν z / biasedProd γ θ z)
        ≤ ∑ z : Fin d → Bool, ν z * Real.log (1 / μ) := Finset.sum_le_sum fun z _ => hpt z
      _ = (∑ z : Fin d → Bool, ν z) * Real.log (1 / μ) := (Finset.sum_mul _ _ _).symm
      _ = Real.log (1 / μ) := by rw [hν_sum, one_mul]
  -- KL superadditivity
  have hsuper := klDivFin_superadd_prod ν hν_nn hν_sum
    (fun j b => biasedBit γ (θ j) b) (fun j b => biasedBit_pos hγabs (θ j) b)
  -- Per-coordinate sensitivity bound
  have hcoord : ∀ j : Fin d,
      (∑ z : Fin d → Bool, biasedProd γ (flipCoord θ j) z * f z - μ) ^ 2 ≤
        (32 * γ ^ 2 / (1 - 4 * γ ^ 2) ^ 2) * μ ^ 2 *
          klDivFin (coordMarg ν j) (biasedBit γ (θ j)) := by
    intro j
    let a : Bool → ℝ := fun b =>
      (biasedBit γ (!θ j) b - biasedBit γ (θ j) b) / biasedBit γ (θ j) b
    have hratio_flip : ∀ z : Fin d → Bool,
        biasedProd γ (flipCoord θ j) z - biasedProd γ θ z = biasedProd γ θ z * a (z j) := by
      intro z
      unfold biasedProd
      rw [← Finset.mul_prod_erase Finset.univ (fun i => biasedBit γ (flipCoord θ j i) (z i)) (Finset.mem_univ j),
          ← Finset.mul_prod_erase Finset.univ (fun i => biasedBit γ (θ i) (z i)) (Finset.mem_univ j)]
      have hrest : ∏ i ∈ Finset.univ.erase j, biasedBit γ (flipCoord θ j i) (z i) =
          ∏ i ∈ Finset.univ.erase j, biasedBit γ (θ i) (z i) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        simp [flipCoord, Finset.ne_of_mem_erase hi]
      rw [hrest]
      have hself : flipCoord θ j j = !θ j := by simp [flipCoord]
      rw [hself]
      have hpos := biasedBit_pos hγabs (θ j) (z j)
      simp only [a]
      field_simp [hpos.ne']
    have hdiff_eq :
        ∑ z : Fin d → Bool, biasedProd γ (flipCoord θ j) z * f z - μ =
          μ * (coordMarg ν j true - biasedBit γ (θ j) true) * (a true - a false) := by
      have hstep1 :
          ∑ z : Fin d → Bool, biasedProd γ (flipCoord θ j) z * f z - μ =
            μ * ∑ b : Bool, coordMarg ν j b * a b := by
        change ∑ z : Fin d → Bool, biasedProd γ (flipCoord θ j) z * f z -
            ∑ z : Fin d → Bool, biasedProd γ θ z * f z = _
        rw [← Finset.sum_sub_distrib]
        have h1 : ∀ z, biasedProd γ (flipCoord θ j) z * f z - biasedProd γ θ z * f z =
            μ * (ν z * a (z j)) := by
          intro z
          calc biasedProd γ (flipCoord θ j) z * f z - biasedProd γ θ z * f z
              = (biasedProd γ (flipCoord θ j) z - biasedProd γ θ z) * f z := by ring
            _ = (biasedProd γ θ z * a (z j)) * f z := by rw [hratio_flip z]
            _ = μ * (ν z * a (z j)) := by simp only [ν]; field_simp [hμ_ne]
        simp_rw [h1, ← Finset.mul_sum]
        congr 1
        rw [Fintype.sum_bool]
        unfold coordMarg
        simp_rw [Finset.sum_mul]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun z _ => ?_
        cases hzj : z j <;> simp
      have ha_mean : ∑ b : Bool, biasedBit γ (θ j) b * a b = 0 := by
        rw [Fintype.sum_bool]
        have hpt : ∀ b : Bool, biasedBit γ (θ j) b * a b =
            biasedBit γ (!θ j) b - biasedBit γ (θ j) b := by
          intro b
          have hpos := biasedBit_pos hγabs (θ j) b
          simp only [a]; field_simp [hpos.ne']
        rw [hpt true, hpt false]
        have h1 := biasedBit_sum_one γ (!θ j)
        have h2 := biasedBit_sum_one γ (θ j)
        rw [Fintype.sum_bool] at h1 h2
        linarith
      have hνj_sum : ∑ b : Bool, coordMarg ν j b = 1 := by
        rw [Fintype.sum_bool]
        unfold coordMarg
        rw [← Finset.sum_add_distrib]
        calc ∑ z : Fin d → Bool, ((if z j = true then ν z else 0) + (if z j = false then ν z else 0))
            = ∑ z : Fin d → Bool, ν z := by
              refine Finset.sum_congr rfl fun z _ => by cases z j <;> simp
          _ = 1 := hν_sum
      have hπj_sum := biasedBit_sum_one γ (θ j)
      rw [hstep1]
      rw [Fintype.sum_bool] at ha_mean hνj_sum hπj_sum ⊢
      have hsub : coordMarg ν j false = biasedBit γ (θ j) false -
          (coordMarg ν j true - biasedBit γ (θ j) true) := by linarith
      have hcalc : coordMarg ν j true * a true + coordMarg ν j false * a false =
          (coordMarg ν j true - biasedBit γ (θ j) true) * (a true - a false) +
          (biasedBit γ (θ j) true * a true + biasedBit γ (θ j) false * a false) := by
        rw [hsub]; ring
      rw [hcalc, ha_mean, add_zero]
      ring
    -- Compute (a true - a false)^2 = 64 γ^2 / (1 - 4 γ^2)^2
    have ha_sq : (a true - a false) ^ 2 = 64 * γ ^ 2 / (1 - 4 * γ ^ 2) ^ 2 := by
      have hp1 : 1 / 2 + γ ≠ 0 := by linarith
      have hm1 : 1 / 2 - γ ≠ 0 := by linarith
      have hp2 : 1 + 2 * γ ≠ 0 := by linarith
      have hm2 : 1 - 2 * γ ≠ 0 := by linarith
      have hd1 : 1 - 4 * γ ^ 2 ≠ 0 := hdenom_pos.ne'
      have hdiff_a : a true - a false =
          if θ j then -(8 * γ / (1 - 4 * γ ^ 2)) else 8 * γ / (1 - 4 * γ ^ 2) := by
        simp only [a, biasedBit, DPTheory.signBool]
        cases hθ : θ j
        · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
          have hA : (1 / 2 : ℝ) + γ * -1 * 1 = 1 / 2 - γ := by ring
          have hB : (1 / 2 : ℝ) + γ * -1 * -1 = 1 / 2 + γ := by ring
          have hC : (1 / 2 : ℝ) + γ * 1 * 1 = 1 / 2 + γ := by ring
          have hD : (1 / 2 : ℝ) + γ * 1 * -1 = 1 / 2 - γ := by ring
          rw [hA, hB, hC, hD]
          apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hp1 hm1) hd1)
          have h1 : ((1 / 2 + γ - (1 / 2 - γ)) / (1 / 2 - γ) -
              (1 / 2 - γ - (1 / 2 + γ)) / (1 / 2 + γ)) * ((1 / 2 + γ) * (1 / 2 - γ) * (1 - 4 * γ ^ 2)) =
              ((1 / 2 + γ - (1 / 2 - γ)) * (1 / 2 + γ) - (1 / 2 - γ - (1 / 2 + γ)) * (1 / 2 - γ)) *
                (1 - 4 * γ ^ 2) := by
            have hL1 : (1 / 2 + γ - (1 / 2 - γ)) / (1 / 2 - γ) * ((1 / 2 + γ) * (1 / 2 - γ)) =
                (1 / 2 + γ - (1 / 2 - γ)) * (1 / 2 + γ) := by
              field_simp [hm1, hm2]
            have hL2 : (1 / 2 - γ - (1 / 2 + γ)) / (1 / 2 + γ) * ((1 / 2 + γ) * (1 / 2 - γ)) =
                (1 / 2 - γ - (1 / 2 + γ)) * (1 / 2 - γ) := by
              field_simp [hp1, hp2]
            linear_combination (1 - 4 * γ ^ 2) * (hL1 - hL2)
          have h2 : (8 * γ / (1 - 4 * γ ^ 2)) * ((1 / 2 + γ) * (1 / 2 - γ) * (1 - 4 * γ ^ 2)) =
              8 * γ * ((1 / 2 + γ) * (1 / 2 - γ)) := by
            rw [mul_comm ((1 / 2 + γ) * (1 / 2 - γ)), ← mul_assoc, div_mul_cancel₀ _ hd1]
          rw [h1, h2]; ring
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hA : (1 / 2 : ℝ) + γ * 1 * 1 = 1 / 2 + γ := by ring
          have hB : (1 / 2 : ℝ) + γ * 1 * -1 = 1 / 2 - γ := by ring
          have hC : (1 / 2 : ℝ) + γ * -1 * 1 = 1 / 2 - γ := by ring
          have hD : (1 / 2 : ℝ) + γ * -1 * -1 = 1 / 2 + γ := by ring
          rw [hA, hB, hC, hD]
          apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hp1 hm1) hd1)
          have h1 : ((1 / 2 - γ - (1 / 2 + γ)) / (1 / 2 + γ) -
              (1 / 2 + γ - (1 / 2 - γ)) / (1 / 2 - γ)) * ((1 / 2 + γ) * (1 / 2 - γ) * (1 - 4 * γ ^ 2)) =
              ((1 / 2 - γ - (1 / 2 + γ)) * (1 / 2 - γ) - (1 / 2 + γ - (1 / 2 - γ)) * (1 / 2 + γ)) *
                (1 - 4 * γ ^ 2) := by
            have hL1 : (1 / 2 - γ - (1 / 2 + γ)) / (1 / 2 + γ) * ((1 / 2 + γ) * (1 / 2 - γ)) =
                (1 / 2 - γ - (1 / 2 + γ)) * (1 / 2 - γ) := by
              field_simp [hp1, hp2]
            have hL2 : (1 / 2 + γ - (1 / 2 - γ)) / (1 / 2 - γ) * ((1 / 2 + γ) * (1 / 2 - γ)) =
                (1 / 2 + γ - (1 / 2 - γ)) * (1 / 2 + γ) := by
              field_simp [hm1, hm2]
            linear_combination (1 - 4 * γ ^ 2) * (hL1 - hL2)
          have h2 : -(8 * γ / (1 - 4 * γ ^ 2)) * ((1 / 2 + γ) * (1 / 2 - γ) * (1 - 4 * γ ^ 2)) =
              -(8 * γ * ((1 / 2 + γ) * (1 / 2 - γ))) := by
            rw [neg_mul, mul_comm ((1 / 2 + γ) * (1 / 2 - γ)), ← mul_assoc, div_mul_cancel₀ _ hd1]
          rw [h1, h2]; ring
      rw [hdiff_a]
      cases θ j <;> simp only [Bool.false_eq_true, ↓reduceIte, neg_sq, div_pow, mul_pow] <;> ring
    -- Apply Pinsker's inequality on Bool from DPTheory.Information
    have hνj_nn : ∀ b : Bool, 0 ≤ coordMarg ν j b := fun b =>
      Finset.sum_nonneg fun z _ => by split_ifs <;> [exact hν_nn z; exact le_rfl]
    have hνj_sum : ∑ b : Bool, coordMarg ν j b = 1 := by
      rw [Fintype.sum_bool]
      unfold coordMarg
      rw [← Finset.sum_add_distrib]
      calc ∑ z : Fin d → Bool, ((if z j = true then ν z else 0) + (if z j = false then ν z else 0))
          = ∑ z : Fin d → Bool, ν z :=
            Finset.sum_congr rfl fun z _ => by cases z j <;> simp
        _ = 1 := hν_sum
    have hpinsk := DPTheory.tvFin_sq_le_half_klDivFin
      hνj_nn hνj_sum
      (fun b => (biasedBit_pos hγabs (θ j) b).le) (biasedBit_sum_one γ (θ j))
      (fun b hb0 => absurd hb0 (biasedBit_pos hγabs (θ j) b).ne')
    rw [tvFin_bool_eq_abs hνj_sum (biasedBit_sum_one γ (θ j)), sq_abs] at hpinsk
    have hpinsk' : (coordMarg ν j true - biasedBit γ (θ j) true) ^ 2 ≤
        (1 / 2) * klDivFin (coordMarg ν j) (biasedBit γ (θ j)) := by linarith
    rw [hdiff_eq]
    have hsq : (μ * (coordMarg ν j true - biasedBit γ (θ j) true) * (a true - a false)) ^ 2 =
        (a true - a false) ^ 2 * μ ^ 2 * (coordMarg ν j true - biasedBit γ (θ j) true) ^ 2 := by
      ring
    rw [hsq, ha_sq]
    have hcoeff_nn : 0 ≤ (64 * γ ^ 2 / (1 - 4 * γ ^ 2) ^ 2) * μ ^ 2 := by positivity
    calc (64 * γ ^ 2 / (1 - 4 * γ ^ 2) ^ 2) * μ ^ 2 * (coordMarg ν j true - biasedBit γ (θ j) true) ^ 2
        ≤ (64 * γ ^ 2 / (1 - 4 * γ ^ 2) ^ 2) * μ ^ 2 *
            ((1 / 2) * klDivFin (coordMarg ν j) (biasedBit γ (θ j))) :=
          mul_le_mul_of_nonneg_left hpinsk' hcoeff_nn
      _ = (32 * γ ^ 2 / (1 - 4 * γ ^ 2) ^ 2) * μ ^ 2 *
            klDivFin (coordMarg ν j) (biasedBit γ (θ j)) := by ring
  -- Sum over j ∈ Fin d
  calc ∑ j : Fin d, (∑ z : Fin d → Bool, biasedProd γ (flipCoord θ j) z * f z - μ) ^ 2
      ≤ ∑ j : Fin d, (32 * γ ^ 2 / (1 - 4 * γ ^ 2) ^ 2) * μ ^ 2 *
          klDivFin (coordMarg ν j) (biasedBit γ (θ j)) :=
        Finset.sum_le_sum fun j _ => hcoord j
    _ = (32 * γ ^ 2 / (1 - 4 * γ ^ 2) ^ 2) * μ ^ 2 *
          ∑ j : Fin d, klDivFin (coordMarg ν j) (biasedBit γ (θ j)) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (32 * γ ^ 2 / (1 - 4 * γ ^ 2) ^ 2) * μ ^ 2 * klDivFin ν (biasedProd γ θ) :=
        mul_le_mul_of_nonneg_left hsuper (by positivity)
    _ ≤ (32 * γ ^ 2 / (1 - 4 * γ ^ 2) ^ 2) * μ ^ 2 * Real.log (1 / μ) :=
        mul_le_mul_of_nonneg_left hkl_le (by positivity)

/-- **Lemma 4 (`lem:chi2`, Coordinate-Flip `χ²` Contraction)**:
For any `(Γ + 1, 0)`-dominated family of densities `{μ_z}` relative to `q` (`Γ ≥ 1`),
`γ ∈ (0, 1/2)`, and mixtures `M_θ(y) := ∑ z, π_θ(z) * μ_z(y)`:
`∑ j : Fin d, chiSqFin (M (flipCoord θ j)) (M θ) ≤ (32 γ^2 / (1 - 4 γ^2)^2) * log (Γ + 1)`. -/
theorem lemma4_chi2_contraction {d : ℕ} {Y : Type*} [Fintype Y]
    {Γ γ : ℝ} (hΓ : 1 ≤ Γ) (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2)
    (q : Y → ℝ) (hq_nn : ∀ y, 0 ≤ q y) (hq_sum : ∑ y : Y, q y = 1)
    (μ : (Fin d → Bool) → Y → ℝ)
    (hμ_nn : ∀ z y, 0 ≤ μ z y) (hμ_sum : ∀ z, ∑ y : Y, μ z y = 1)
    (hdom : ∀ z y, μ z y ≤ (Γ + 1) * q y)
    (θ : Fin d → Bool) :
    let M : (Fin d → Bool) → Y → ℝ := fun θ' y => ∑ z : Fin d → Bool, biasedProd γ θ' z * μ z y
    ∑ j : Fin d, chiSqFin (M (flipCoord θ j)) (M θ) ≤
      (32 * γ ^ 2 / (1 - 4 * γ ^ 2) ^ 2) * Real.log (Γ + 1) := by
  intro M
  have hγabs : |γ| < 1 / 2 := abs_lt.mpr ⟨by linarith, hγ1⟩
  have hΓ1_pos : 0 < Γ + 1 := by linarith
  have hM_nn : ∀ θ' y, 0 ≤ M θ' y := fun θ' y =>
    Finset.sum_nonneg fun z _ => mul_nonneg (biasedProd_pos hγabs θ' z).le (hμ_nn z y)
  have hM_sum : ∀ θ', ∑ y : Y, M θ' y = 1 := by
    intro θ'
    unfold M
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hμ_sum, mul_one]
    exact biasedProd_sum_one γ θ'
  have hM_ac : ∀ y, q y = 0 → M θ y = 0 := by
    intro y hq0
    unfold M
    refine Finset.sum_eq_zero fun z _ => ?_
    have hμ0 : μ z y = 0 := le_antisymm (by simpa [hq0] using hdom z y) (hμ_nn z y)
    simp [hμ0]
  -- Pointwise bound at each y ∈ Y
  have hpt : ∀ y : Y,
      ∑ j : Fin d, (M (flipCoord θ j) y - M θ y) ^ 2 / M θ y ≤
        (32 * γ ^ 2 / (1 - 4 * γ ^ 2) ^ 2) *
          (M θ y * Real.log (Γ + 1) - M θ y * Real.log (M θ y / q y)) := by
    intro y
    rcases eq_or_lt_of_le (hM_nn θ y) with hM0 | hMpos
    · rw [← hM0]; simp
    · have hqpos : 0 < q y := by
        rcases eq_or_lt_of_le (hq_nn y) with hq0 | hqpos
        · exfalso; exact hMpos.ne' (hM_ac y hq0.symm)
        · exact hqpos
      let fy : (Fin d → Bool) → ℝ := fun z => μ z y / ((Γ + 1) * q y)
      have hfy0 : ∀ z, 0 ≤ fy z := fun z => div_nonneg (hμ_nn z y) (mul_pos hΓ1_pos hqpos).le
      have hfy1 : ∀ z, fy z ≤ 1 := fun z => (div_le_one (mul_pos hΓ1_pos hqpos)).mpr (hdom z y)
      have hmean : ∀ θ', ∑ z : Fin d → Bool, biasedProd γ θ' z * fy z = M θ' y / ((Γ + 1) * q y) := by
        intro θ'
        simp only [fy, M]
        simp_rw [← mul_div_assoc]
        rw [← Finset.sum_div]
      have hmean_pos : 0 < ∑ z : Fin d → Bool, biasedProd γ θ z * fy z := by
        rw [hmean θ]
        exact div_pos hMpos (mul_pos hΓ1_pos hqpos)
      have hL3 := lemma3_biased_level1 hγ0 hγ1 θ fy hfy0 hfy1 hmean_pos
      have hC_pos : 0 < (Γ + 1) * q y := mul_pos hΓ1_pos hqpos
      have hscale :
          ∑ j : Fin d, (M (flipCoord θ j) y - M θ y) ^ 2 / M θ y =
            (((Γ + 1) * q y) ^ 2 / M θ y) *
              ∑ j : Fin d, (∑ z : Fin d → Bool, biasedProd γ (flipCoord θ j) z * fy z -
                ∑ z : Fin d → Bool, biasedProd γ θ z * fy z) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hmean (flipCoord θ j), hmean θ]
        field_simp [hC_pos.ne', hMpos.ne']
      rw [hscale]
      have hmul := mul_le_mul_of_nonneg_left hL3 (div_nonneg (sq_nonneg ((Γ + 1) * q y)) hMpos.le)
      have hsimp_rhs :
          (((Γ + 1) * q y) ^ 2 / M θ y) *
            ((32 * γ ^ 2 / (1 - 4 * γ ^ 2) ^ 2) *
              (∑ z : Fin d → Bool, biasedProd γ θ z * fy z) ^ 2 *
              Real.log (1 / ∑ z : Fin d → Bool, biasedProd γ θ z * fy z)) =
          (32 * γ ^ 2 / (1 - 4 * γ ^ 2) ^ 2) *
            (M θ y * Real.log (Γ + 1) - M θ y * Real.log (M θ y / q y)) := by
        rw [hmean θ]
        have hlog_eq : Real.log (1 / (M θ y / ((Γ + 1) * q y))) =
            Real.log (Γ + 1) - Real.log (M θ y / q y) := by
          have hid : 1 / (M θ y / ((Γ + 1) * q y)) = (Γ + 1) / (M θ y / q y) := by
            field_simp [hMpos.ne', hC_pos.ne', hqpos.ne']
          rw [hid, Real.log_div hΓ1_pos.ne' (div_pos hMpos hqpos).ne']
        rw [hlog_eq]
        field_simp [hC_pos.ne', hMpos.ne']
      linarith
  -- Sum over y ∈ Y and use klDivFin (M θ) q ≥ 0
  have hkl_nn : 0 ≤ klDivFin (M θ) q :=
    DPTheory.klDivFin_nonneg (hM_nn θ) (hM_sum θ) hq_nn hq_sum hM_ac
  calc ∑ j : Fin d, chiSqFin (M (flipCoord θ j)) (M θ)
      = ∑ y : Y, ∑ j : Fin d, (M (flipCoord θ j) y - M θ y) ^ 2 / M θ y := by
        unfold chiSqFin; exact Finset.sum_comm
    _ ≤ ∑ y : Y, (32 * γ ^ 2 / (1 - 4 * γ ^ 2) ^ 2) *
          (M θ y * Real.log (Γ + 1) - M θ y * Real.log (M θ y / q y)) :=
        Finset.sum_le_sum fun y _ => hpt y
    _ = (32 * γ ^ 2 / (1 - 4 * γ ^ 2) ^ 2) *
          ((∑ y : Y, M θ y) * Real.log (Γ + 1) - klDivFin (M θ) q) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul]; rfl
    _ = (32 * γ ^ 2 / (1 - 4 * γ ^ 2) ^ 2) * (Real.log (Γ + 1) - klDivFin (M θ) q) := by
        rw [hM_sum θ, one_mul]
    _ ≤ (32 * γ ^ 2 / (1 - 4 * γ ^ 2) ^ 2) * Real.log (Γ + 1) := by
        refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-! #### Vector Mean Estimation Setup & Assouad Lower Bound -/

/-- Embedding of `z ∈ {-1, +1}^d` into the unit Euclidean ball `B_2^d`: `x_j = z_j / √d`. -/
noncomputable def embedHypercube (d : ℕ) (z : Fin d → Bool) (j : Fin d) : ℝ :=
  DPTheory.signBool (z j) / Real.sqrt (d : ℝ)

lemma embedHypercube_norm_sq {d : ℕ} (hd : 1 ≤ d) (z : Fin d → Bool) :
    ∑ j : Fin d, (embedHypercube d z j) ^ 2 = 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpt : ∀ j : Fin d, (embedHypercube d z j) ^ 2 = 1 / (d : ℝ) := by
    intro j
    unfold embedHypercube DPTheory.signBool
    rw [div_pow, Real.sq_sqrt hd_pos.le]
    cases z j <;> norm_num
  simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hd_pos.ne']

/-- Population mean `μ(θ)_j = 2 γ θ_j / √d` of `embedHypercube d Z` under `Z ~ π_θ`. -/
noncomputable def popMean (d : ℕ) (γ : ℝ) (θ : Fin d → Bool) (j : Fin d) : ℝ :=
  2 * γ * DPTheory.signBool (θ j) / Real.sqrt (d : ℝ)

lemma popMean_eq_expectation {d : ℕ} (γ : ℝ) (θ : Fin d → Bool) (j : Fin d) :
    ∑ z : Fin d → Bool, biasedProd γ θ z * embedHypercube d z j = popMean d γ θ j := by
  unfold biasedProd embedHypercube
  rw [sum_prod_eval (fun i b => biasedBit γ (θ i) b) (fun i => biasedBit_sum_one γ (θ i))
    j (fun b => DPTheory.signBool b / Real.sqrt (d : ℝ))]
  rw [Fintype.sum_bool]
  unfold biasedBit popMean DPTheory.signBool
  cases θ j <;> simp <;> ring

/-- Squared Euclidean distance `‖u - v‖₂²` on `ℝ^d`. -/
def sqL2Dist (d : ℕ) (u v : Fin d → ℝ) : ℝ :=
  ∑ j : Fin d, (u j - v j) ^ 2

/-- Empirical mean `x̄ = (1/n) ∑_{i=1}^n x_i` of a dataset `D : Fin n → (Fin d → Bool)`. -/
noncomputable def empMean (d n : ℕ) (D : Fin n → (Fin d → Bool)) (j : Fin d) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, embedHypercube d (D i) j

/-- Expected squared `ℓ₂` error of randomized analyzer `(coinA, est)` against target `v` on
dataset `D`. -/
noncomputable def estMSEAt {W M ΩA : Type*} [Fintype W] [Fintype M] [DecidableEq M] [Fintype ΩA]
    {n k d : ℕ} (P : ShuffleProtocol (Fin d → Bool) W M n k)
    (coinA : PMF ΩA) (est : W → BoundedMultiset M (n * k) → ΩA → (Fin d → ℝ))
    (D : Fin n → (Fin d → Bool)) (v : Fin d → ℝ) : ℝ :=
  ∑ wh : W × BoundedMultiset M (n * k), pmfReal (P.shuffleViewPMF D) wh *
    ∑ ω : ΩA, pmfReal coinA ω * sqL2Dist d (est wh.1 wh.2 ω) v

/-- Population MSE `E_{D ~ π_θ^n, Π, A}[‖μ̂ - μ(θ)‖₂²]`. -/
noncomputable def popMSE {W M ΩA : Type*} [Fintype W] [Fintype M] [DecidableEq M] [Fintype ΩA]
    {n k d : ℕ} (P : ShuffleProtocol (Fin d → Bool) W M n k)
    (coinA : PMF ΩA) (est : W → BoundedMultiset M (n * k) → ΩA → (Fin d → ℝ))
    (γ : ℝ) (θ : Fin d → Bool) : ℝ :=
  ∑ D : Fin n → (Fin d → Bool), (∏ i : Fin n, biasedProd γ θ (D i)) *
    estMSEAt P coinA est D (popMean d γ θ)

/-- Empirical MSE `E_{Π, A}[‖μ̂(D) - x̄‖₂²]` on a deterministic dataset `D`. -/
noncomputable def empMSE {W M ΩA : Type*} [Fintype W] [Fintype M] [DecidableEq M] [Fintype ΩA]
    {n k d : ℕ} (P : ShuffleProtocol (Fin d → Bool) W M n k)
    (coinA : PMF ΩA) (est : W → BoundedMultiset M (n * k) → ΩA → (Fin d → ℝ))
    (D : Fin n → (Fin d → Bool)) : ℝ :=
  estMSEAt P coinA est D (empMean d n D)

/-- Marginalized padded-transcript law `Law_θ(W, Ỹ_{1:n})` under i.i.d. `D ~ π_θ^n`. -/
noncomputable def paddedTranscriptLaw {W M : Type*} [Fintype W] [Fintype M] [DecidableEq M]
    {n k d : ℕ} (P : ShuffleProtocol (Fin d → Bool) W M n k)
    (γ : ℝ) (θ : Fin d → Bool) (wy : W × (Fin n → Sym (Option M) k)) : ℝ :=
  pmfReal P.publicCoin wy.1 *
    ∏ i : Fin n, ∑ z : Fin d → Bool, biasedProd γ θ z * pmfReal (P.paddedRandomizer i wy.1 z) (wy.2 i)

lemma paddedTranscriptLaw_nonneg {W M : Type*} [Fintype W] [Fintype M] [DecidableEq M]
    {n k d : ℕ} (P : ShuffleProtocol (Fin d → Bool) W M n k)
    {γ : ℝ} (hγ : |γ| ≤ 1 / 2) (θ : Fin d → Bool) (wy : W × (Fin n → Sym (Option M) k)) :
    0 ≤ paddedTranscriptLaw P γ θ wy := by
  unfold paddedTranscriptLaw
  refine mul_nonneg (pmfReal_nonneg _ _) (Finset.prod_nonneg fun i _ => ?_)
  exact Finset.sum_nonneg fun z _ => mul_nonneg (biasedProd_nonneg hγ θ z) (pmfReal_nonneg _ _)

lemma paddedTranscriptLaw_sum_one {W M : Type*} [Fintype W] [Fintype M] [DecidableEq M]
    {n k d : ℕ} (P : ShuffleProtocol (Fin d → Bool) W M n k)
    (γ : ℝ) (θ : Fin d → Bool) :
    ∑ wy : W × (Fin n → Sym (Option M) k), paddedTranscriptLaw P γ θ wy = 1 := by
  unfold paddedTranscriptLaw
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  have hinner : ∀ w : W,
      ∑ Y : Fin n → Sym (Option M) k,
        ∏ i : Fin n, ∑ z : Fin d → Bool,
          biasedProd γ θ z * pmfReal (P.paddedRandomizer i w z) (Y i) = 1 := by
    intro w
    rw [← Fintype.prod_sum (fun i y => ∑ z : Fin d → Bool,
      biasedProd γ θ z * pmfReal (P.paddedRandomizer i w z) y)]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, pmfReal_sum_one, mul_one]
    exact biasedProd_sum_one γ θ
  simp_rw [hinner, mul_one]
  exact pmfReal_sum_one _

/-- **Assouad's Reduction for Shuffle Vector Mean Estimation**:
for any protocol `P` and randomized analyzer `(coinA, est)`, the uniform-prior average
population MSE satisfies
`E_θ[popMSE] ≥ (2 γ^2 / d) * ∑ j, E_θ[1 - tvFin (Law_θ) (Law_{θ⊕j})]`. -/
theorem assouad_popMSE_avg_ge
    {W M ΩA : Type*} [Fintype W] [Fintype M] [DecidableEq M] [Fintype ΩA]
    {n k d : ℕ} (hd : 1 ≤ d)
    (P : ShuffleProtocol (Fin d → Bool) W M n k)
    (coinA : PMF ΩA) (est : W → BoundedMultiset M (n * k) → ΩA → (Fin d → ℝ))
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) :
    (1 / (2 : ℝ) ^ d) * ∑ θ : Fin d → Bool, popMSE P coinA est γ θ ≥
      (2 * γ ^ 2 / (d : ℝ)) *
        ∑ j : Fin d, (1 / (2 : ℝ) ^ d) *
          ∑ θ : Fin d → Bool,
            (1 - tvFin (paddedTranscriptLaw P γ θ) (paddedTranscriptLaw P γ (flipCoord θ j))) := by
  classical
  have hγabs : |γ| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, hγ1.le⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  -- Rewrite popMSE in terms of paddedTranscriptLaw via deterministic post-processing
  let viewOfPadded : W × (Fin n → Sym (Option M) k) → W × BoundedMultiset M (n * k) :=
    fun wy => (wy.1, unpadFromSym (paddedShuffleHist wy.2))
  have hpop_eq : ∀ θ : Fin d → Bool,
      popMSE P coinA est γ θ =
        ∑ wy : W × (Fin n → Sym (Option M) k), paddedTranscriptLaw P γ θ wy *
          ∑ ω : ΩA, pmfReal coinA ω *
            sqL2Dist d (est (viewOfPadded wy).1 (viewOfPadded wy).2 ω) (popMean d γ θ) := by
    intro θ
    -- First show for every dataset D, pushing rawJointPMF through shuffleHist = pushing paddedJointPMF through viewOfPadded
    have hD_eq : ∀ D : Fin n → (Fin d → Bool),
        estMSEAt P coinA est D (popMean d γ θ) =
          ∑ wy : W × (Fin n → Sym (Option M) k), pmfReal (P.paddedJointPMF D) wy *
            ∑ ω : ΩA, pmfReal coinA ω *
              sqL2Dist d (est (viewOfPadded wy).1 (viewOfPadded wy).2 ω) (popMean d γ θ) := by
      intro D
      have hview_eq : P.shuffleViewPMF D = (P.paddedJointPMF D).map viewOfPadded := by
        have h1 := P.paddedShuffleViewPMF_eq_map D
        have h2 : (P.paddedShuffleViewPMF D).map (fun wh => (wh.1, unpadFromSym wh.2)) =
            P.shuffleViewPMF D := by
          rw [h1, PMF.map_comp]
          have hid : (fun wh : W × Sym (Option M) (n * k) => (wh.1, unpadFromSym wh.2)) ∘
              (fun wh : W × BoundedMultiset M (n * k) => (wh.1, padToSym wh.2)) = id := by
            ext ⟨w, h⟩
            · rfl
            · exact congrArg (fun s => Multiset.count _ s.val) (unpadFromSym_padToSym h)
          rw [hid, PMF.map_id]
        rw [← h2, ShuffleProtocol.paddedShuffleViewPMF, PMF.map_comp]
        rfl
      unfold estMSEAt
      rw [hview_eq]
      let g : W × BoundedMultiset M (n * k) → ℝ := fun wh =>
        ∑ ω : ΩA, pmfReal coinA ω * sqL2Dist d (est wh.1 wh.2 ω) (popMean d γ θ)
      change ∑ wh, pmfReal ((P.paddedJointPMF D).map viewOfPadded) wh * g wh =
        ∑ wy, pmfReal (P.paddedJointPMF D) wy * g (viewOfPadded wy)
      have hmap : ∀ wh, pmfReal ((P.paddedJointPMF D).map viewOfPadded) wh =
          ∑ wy, if wh = viewOfPadded wy then pmfReal (P.paddedJointPMF D) wy else 0 := by
        intro wh
        unfold pmfReal
        rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun wy _ => by
          split_ifs <;> simp [(P.paddedJointPMF D).apply_ne_top wy])]
        refine Finset.sum_congr rfl fun wy _ => by split_ifs <;> simp
      simp_rw [hmap, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun wy _ => ?_
      rw [Finset.sum_eq_single (viewOfPadded wy)]
      · simp
      · intro wh _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    unfold popMSE
    simp_rw [hD_eq]
    let fObj : W × (Fin n → Sym (Option M) k) → ℝ := fun wy =>
      ∑ ω : ΩA, pmfReal coinA ω *
        sqL2Dist d (est (viewOfPadded wy).1 (viewOfPadded wy).2 ω) (popMean d γ θ)
    have hswap :
        ∑ D : Fin n → (Fin d → Bool),
          (∏ i : Fin n, biasedProd γ θ (D i)) *
            ∑ wy : W × (Fin n → Sym (Option M) k), pmfReal (P.paddedJointPMF D) wy * fObj wy =
        ∑ wy : W × (Fin n → Sym (Option M) k),
          (∑ D : Fin n → (Fin d → Bool),
            (∏ i : Fin n, biasedProd γ θ (D i)) * pmfReal (P.paddedJointPMF D) wy) * fObj wy := by
      calc ∑ D : Fin n → (Fin d → Bool),
            (∏ i : Fin n, biasedProd γ θ (D i)) *
              ∑ wy : W × (Fin n → Sym (Option M) k), pmfReal (P.paddedJointPMF D) wy * fObj wy
          = ∑ D : Fin n → (Fin d → Bool), ∑ wy : W × (Fin n → Sym (Option M) k),
              ((∏ i : Fin n, biasedProd γ θ (D i)) * pmfReal (P.paddedJointPMF D) wy) * fObj wy := by
            refine Finset.sum_congr rfl fun D _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun wy _ => by ring
        _ = ∑ wy : W × (Fin n → Sym (Option M) k), ∑ D : Fin n → (Fin d → Bool),
              ((∏ i : Fin n, biasedProd γ θ (D i)) * pmfReal (P.paddedJointPMF D) wy) * fObj wy :=
            Finset.sum_comm
        _ = ∑ wy : W × (Fin n → Sym (Option M) k),
              (∑ D : Fin n → (Fin d → Bool),
                (∏ i : Fin n, biasedProd γ θ (D i)) * pmfReal (P.paddedJointPMF D) wy) * fObj wy := by
            refine Finset.sum_congr rfl fun wy _ => (Finset.sum_mul _ _ _).symm
    change ∑ D : Fin n → (Fin d → Bool),
          (∏ i : Fin n, biasedProd γ θ (D i)) *
            ∑ wy : W × (Fin n → Sym (Option M) k), pmfReal (P.paddedJointPMF D) wy * fObj wy =
        ∑ wy : W × (Fin n → Sym (Option M) k), paddedTranscriptLaw P γ θ wy * fObj wy
    rw [hswap]
    refine Finset.sum_congr rfl fun wy _ => ?_
    congr 1
    -- Identify ∑ D, (∏ i, π_θ(D i)) * pmfReal (paddedJointPMF D) wy = paddedTranscriptLaw P γ θ wy
    unfold paddedTranscriptLaw
    have hrew : ∀ D : Fin n → (Fin d → Bool),
        (∏ i : Fin n, biasedProd γ θ (D i)) * pmfReal (P.paddedJointPMF D) wy =
          pmfReal P.publicCoin wy.1 *
            ∏ i : Fin n, biasedProd γ θ (D i) * pmfReal (P.paddedRandomizer i wy.1 (D i)) (wy.2 i) := by
      intro D
      rw [ShuffleProtocol.paddedJointPMF, pmfReal_jointPMF, pmfPi_real_apply,
          Finset.prod_mul_distrib]
      ring
    simp_rw [hrew, ← Finset.mul_sum]
    congr 1
    exact (Fintype.prod_sum (fun i z =>
      biasedProd γ θ z * pmfReal (P.paddedRandomizer i wy.1 z) (wy.2 i))).symm
  -- Sign-mismatch lower bound on each coordinate j:
  -- if θ j = true and est_j < 0, or θ j = false and 0 ≤ est_j, then (est_j - popMean_j)^2 ≥ 4 γ^2 / d
  let errEvent : (Fin d → Bool) → Fin d → ΩA → Finset (W × (Fin n → Sym (Option M) k)) :=
    fun θ j ω => Finset.univ.filter fun wy =>
      if θ j then est (viewOfPadded wy).1 (viewOfPadded wy).2 ω j < 0
      else 0 ≤ est (viewOfPadded wy).1 (viewOfPadded wy).2 ω j
  have hsq_ge : ∀ (θ : Fin d → Bool) (wy : W × (Fin n → Sym (Option M) k)) (ω : ΩA),
      sqL2Dist d (est (viewOfPadded wy).1 (viewOfPadded wy).2 ω) (popMean d γ θ) ≥
        (4 * γ ^ 2 / (d : ℝ)) *
          ∑ j : Fin d, if wy ∈ errEvent θ j ω then (1 : ℝ) else 0 := by
    intro θ wy ω
    unfold sqL2Dist
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    set u := est (viewOfPadded wy).1 (viewOfPadded wy).2 ω j
    by_cases hmem : wy ∈ errEvent θ j ω
    · simp only [hmem, ↓reduceIte, mul_one]
      have hcond := (Finset.mem_filter.mp hmem).2
      have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
      have hm_pos : 0 < 2 * γ / Real.sqrt (d : ℝ) := div_pos (by linarith) hsqrt_pos
      have hsq_eq : (2 * γ / Real.sqrt (d : ℝ)) ^ 2 = 4 * γ ^ 2 / (d : ℝ) := by
        rw [div_pow, Real.sq_sqrt hd_pos.le]; ring
      rw [← hsq_eq]
      cases hθj : θ j
      · simp only [hθj, Bool.false_eq_true, ↓reduceIte] at hcond
        have hpop : popMean d γ θ j = -(2 * γ / Real.sqrt (d : ℝ)) := by
          unfold popMean DPTheory.signBool; rw [hθj]; simp; ring
        rw [hpop, sub_neg_eq_add]
        nlinarith
      · simp only [hθj, ↓reduceIte] at hcond
        have hpop : popMean d γ θ j = 2 * γ / Real.sqrt (d : ℝ) := by
          unfold popMean DPTheory.signBool; rw [hθj]; simp
        rw [hpop]
        nlinarith
    · simp only [hmem, ↓reduceIte, mul_zero]
      exact sq_nonneg _
  -- Lower bound popMSE for each θ
  have hpop_lb : ∀ θ : Fin d → Bool,
      popMSE P coinA est γ θ ≥
        (4 * γ ^ 2 / (d : ℝ)) *
          ∑ j : Fin d, ∑ ω : ΩA, pmfReal coinA ω *
            ∑ wy ∈ errEvent θ j ω, paddedTranscriptLaw P γ θ wy := by
    intro θ
    rw [hpop_eq θ]
    calc ∑ wy : W × (Fin n → Sym (Option M) k), paddedTranscriptLaw P γ θ wy *
          ∑ ω : ΩA, pmfReal coinA ω *
            sqL2Dist d (est (viewOfPadded wy).1 (viewOfPadded wy).2 ω) (popMean d γ θ)
        ≥ ∑ wy : W × (Fin n → Sym (Option M) k), paddedTranscriptLaw P γ θ wy *
            ∑ ω : ΩA, pmfReal coinA ω *
              ((4 * γ ^ 2 / (d : ℝ)) * ∑ j : Fin d, if wy ∈ errEvent θ j ω then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun wy _ =>
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ =>
              mul_le_mul_of_nonneg_left (hsq_ge θ wy ω) (pmfReal_nonneg _ _))
              (paddedTranscriptLaw_nonneg P hγabs θ wy)
      _ = (4 * γ ^ 2 / (d : ℝ)) *
            ∑ j : Fin d, ∑ ω : ΩA, pmfReal coinA ω *
              ∑ wy ∈ errEvent θ j ω, paddedTranscriptLaw P γ θ wy := by
          have h1 : ∀ wy, paddedTranscriptLaw P γ θ wy *
              ∑ ω : ΩA, pmfReal coinA ω *
                ((4 * γ ^ 2 / (d : ℝ)) * ∑ j : Fin d, if wy ∈ errEvent θ j ω then (1 : ℝ) else 0) =
              (4 * γ ^ 2 / (d : ℝ)) * ∑ j : Fin d, ∑ ω : ΩA,
                pmfReal coinA ω * (if wy ∈ errEvent θ j ω then paddedTranscriptLaw P γ θ wy else 0) := by
            intro wy
            calc paddedTranscriptLaw P γ θ wy *
                  ∑ ω : ΩA, pmfReal coinA ω *
                    ((4 * γ ^ 2 / (d : ℝ)) * ∑ j : Fin d, if wy ∈ errEvent θ j ω then (1 : ℝ) else 0)
                = ∑ ω : ΩA, ∑ j : Fin d,
                    (4 * γ ^ 2 / (d : ℝ)) * (pmfReal coinA ω *
                      (if wy ∈ errEvent θ j ω then paddedTranscriptLaw P γ θ wy else 0)) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun ω _ => ?_
                  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
                  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
              _ = ∑ j : Fin d, ∑ ω : ΩA,
                    (4 * γ ^ 2 / (d : ℝ)) * (pmfReal coinA ω *
                      (if wy ∈ errEvent θ j ω then paddedTranscriptLaw P γ θ wy else 0)) := Finset.sum_comm
              _ = (4 * γ ^ 2 / (d : ℝ)) * ∑ j : Fin d, ∑ ω : ΩA,
                    pmfReal coinA ω * (if wy ∈ errEvent θ j ω then paddedTranscriptLaw P γ θ wy else 0) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
          simp_rw [h1, ← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [← Finset.mul_sum, ← Finset.sum_filter]
          congr 1
          have hfilt : Finset.univ.filter (fun wy => wy ∈ errEvent θ j ω) = errEvent θ j ω := by
            ext wy; simp
          rw [hfilt]
  -- Pair θ and flipCoord θ j for each coordinate j
  have hpair_tv : ∀ (j : Fin d) (θ : Fin d → Bool),
      (∑ ω : ΩA, pmfReal coinA ω * ∑ wy ∈ errEvent θ j ω, paddedTranscriptLaw P γ θ wy) +
      (∑ ω : ΩA, pmfReal coinA ω * ∑ wy ∈ errEvent (flipCoord θ j) j ω,
        paddedTranscriptLaw P γ (flipCoord θ j) wy) ≥
      1 - tvFin (paddedTranscriptLaw P γ θ) (paddedTranscriptLaw P γ (flipCoord θ j)) := by
    intro j θ
    rw [← Finset.sum_add_distrib]
    have hω_lb : ∀ ω : ΩA,
        (∑ wy ∈ errEvent θ j ω, paddedTranscriptLaw P γ θ wy) +
        (∑ wy ∈ errEvent (flipCoord θ j) j ω, paddedTranscriptLaw P γ (flipCoord θ j) wy) ≥
        1 - tvFin (paddedTranscriptLaw P γ θ) (paddedTranscriptLaw P γ (flipCoord θ j)) := by
      intro ω
      have hcompl : errEvent (flipCoord θ j) j ω = (errEvent θ j ω)ᶜ := by
        ext wy
        simp only [errEvent, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
          flipCoord, Function.update_self]
        cases θ j
        · simp [not_le]
        · simp [not_lt]
      rw [hcompl]
      have hsum1 : ∑ wy ∈ (errEvent θ j ω)ᶜ, paddedTranscriptLaw P γ (flipCoord θ j) wy =
          1 - ∑ wy ∈ errEvent θ j ω, paddedTranscriptLaw P γ (flipCoord θ j) wy := by
        have htot := Finset.sum_add_sum_compl (errEvent θ j ω) (paddedTranscriptLaw P γ (flipCoord θ j))
        rw [paddedTranscriptLaw_sum_one] at htot
        linarith
      rw [hsum1]
      have htv := abs_sum_sub_le_tvFin
        (paddedTranscriptLaw_sum_one P γ θ)
        (paddedTranscriptLaw_sum_one P γ (flipCoord θ j))
        (errEvent θ j ω)
      linarith [(abs_le.mp htv).1]
    calc ∑ ω : ΩA, (pmfReal coinA ω * ∑ wy ∈ errEvent θ j ω, paddedTranscriptLaw P γ θ wy +
            pmfReal coinA ω * ∑ wy ∈ errEvent (flipCoord θ j) j ω,
              paddedTranscriptLaw P γ (flipCoord θ j) wy)
        = ∑ ω : ΩA, pmfReal coinA ω *
            ((∑ wy ∈ errEvent θ j ω, paddedTranscriptLaw P γ θ wy) +
             (∑ wy ∈ errEvent (flipCoord θ j) j ω, paddedTranscriptLaw P γ (flipCoord θ j) wy)) := by
          refine Finset.sum_congr rfl fun ω _ => by ring
      _ ≥ ∑ ω : ΩA, pmfReal coinA ω *
            (1 - tvFin (paddedTranscriptLaw P γ θ) (paddedTranscriptLaw P γ (flipCoord θ j))) :=
          Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hω_lb ω) (pmfReal_nonneg _ _)
      _ = 1 - tvFin (paddedTranscriptLaw P γ θ) (paddedTranscriptLaw P γ (flipCoord θ j)) := by
          rw [← Finset.sum_mul, pmfReal_sum_one, one_mul]
  -- Average over θ ∈ Fin d → Bool using involution θ ↦ flipCoord θ j
  have hsum_j : ∀ j : Fin d,
      2 * ∑ θ : Fin d → Bool, ∑ ω : ΩA, pmfReal coinA ω *
            ∑ wy ∈ errEvent θ j ω, paddedTranscriptLaw P γ θ wy ≥
      ∑ θ : Fin d → Bool,
        (1 - tvFin (paddedTranscriptLaw P γ θ) (paddedTranscriptLaw P γ (flipCoord θ j))) := by
    intro j
    have hbij : ∑ θ : Fin d → Bool, ∑ ω : ΩA, pmfReal coinA ω *
          ∑ wy ∈ errEvent (flipCoord θ j) j ω, paddedTranscriptLaw P γ (flipCoord θ j) wy =
        ∑ θ : Fin d → Bool, ∑ ω : ΩA, pmfReal coinA ω *
          ∑ wy ∈ errEvent θ j ω, paddedTranscriptLaw P γ θ wy := by
      exact Equiv.sum_comp (Equiv.ofBijective _ (flipCoord_involutive j).bijective)
        (fun θ => ∑ ω : ΩA, pmfReal coinA ω * ∑ wy ∈ errEvent θ j ω, paddedTranscriptLaw P γ θ wy)
    calc 2 * ∑ θ : Fin d → Bool, ∑ ω : ΩA, pmfReal coinA ω *
            ∑ wy ∈ errEvent θ j ω, paddedTranscriptLaw P γ θ wy
        = (∑ θ : Fin d → Bool, ∑ ω : ΩA, pmfReal coinA ω *
              ∑ wy ∈ errEvent θ j ω, paddedTranscriptLaw P γ θ wy) +
          (∑ θ : Fin d → Bool, ∑ ω : ΩA, pmfReal coinA ω *
              ∑ wy ∈ errEvent (flipCoord θ j) j ω, paddedTranscriptLaw P γ (flipCoord θ j) wy) := by
          rw [hbij]; ring
      _ = ∑ θ : Fin d → Bool,
            ((∑ ω : ΩA, pmfReal coinA ω * ∑ wy ∈ errEvent θ j ω, paddedTranscriptLaw P γ θ wy) +
             (∑ ω : ΩA, pmfReal coinA ω * ∑ wy ∈ errEvent (flipCoord θ j) j ω,
                paddedTranscriptLaw P γ (flipCoord θ j) wy)) := (Finset.sum_add_distrib).symm
      _ ≥ ∑ θ : Fin d → Bool,
            (1 - tvFin (paddedTranscriptLaw P γ θ) (paddedTranscriptLaw P γ (flipCoord θ j))) :=
          Finset.sum_le_sum fun θ _ => hpair_tv j θ
  -- Combine all coordinates
  calc (1 / (2 : ℝ) ^ d) * ∑ θ : Fin d → Bool, popMSE P coinA est γ θ
      ≥ (1 / (2 : ℝ) ^ d) * ∑ θ : Fin d → Bool,
          (4 * γ ^ 2 / (d : ℝ)) *
            ∑ j : Fin d, ∑ ω : ΩA, pmfReal coinA ω *
              ∑ wy ∈ errEvent θ j ω, paddedTranscriptLaw P γ θ wy := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun θ _ => hpop_lb θ) (by positivity)
    _ = (2 * γ ^ 2 / (d : ℝ)) *
          ∑ j : Fin d, (1 / (2 : ℝ) ^ d) *
            (2 * ∑ θ : Fin d → Bool, ∑ ω : ΩA, pmfReal coinA ω *
              ∑ wy ∈ errEvent θ j ω, paddedTranscriptLaw P γ θ wy) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp_rw [← Finset.mul_sum]
        ring
    _ ≥ (2 * γ ^ 2 / (d : ℝ)) *
          ∑ j : Fin d, (1 / (2 : ℝ) ^ d) *
            ∑ θ : Fin d → Bool,
              (1 - tvFin (paddedTranscriptLaw P γ θ) (paddedTranscriptLaw P γ (flipCoord θ j))) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hsum_j j) (by positivity)) (by positivity)

/-- Cauchy–Schwarz / Jensen for square root over finite averages:
`(1 / m) * ∑ i, √(a i) ≤ √((1 / m) * ∑ i, a i)` for `a i ≥ 0`, `m = |ι| > 0`. -/
lemma avg_sqrt_le_sqrt_avg {ι : Type*} [Fintype ι] [Nonempty ι]
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, Real.sqrt (a i) ≤
      Real.sqrt ((1 / (Fintype.card ι : ℝ)) * ∑ i : ι, a i) := by
  have hm_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun _ => (1 : ℝ)) (fun i => Real.sqrt (a i))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
  have hsq : ∑ i : ι, Real.sqrt (a i) ^ 2 = ∑ i : ι, a i :=
    Finset.sum_congr rfl fun i _ => Real.sq_sqrt (ha i)
  rw [hsq] at hcs
  have hsq_le : ((1 / (Fintype.card ι : ℝ)) * ∑ i : ι, Real.sqrt (a i)) ^ 2 ≤
      (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, a i := by
    have h1 : (∑ i : ι, Real.sqrt (a i)) ^ 2 / (Fintype.card ι : ℝ) ^ 2 ≤
        ((Fintype.card ι : ℝ) * ∑ i : ι, a i) / (Fintype.card ι : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hcs (sq_nonneg _)
    have h2 : ((Fintype.card ι : ℝ) * ∑ i : ι, a i) / (Fintype.card ι : ℝ) ^ 2 =
        (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, a i := by
      field_simp [hm_pos.ne']
    have h3 : ((1 / (Fintype.card ι : ℝ)) * ∑ i : ι, Real.sqrt (a i)) ^ 2 =
        (∑ i : ι, Real.sqrt (a i)) ^ 2 / (Fintype.card ι : ℝ) ^ 2 := by ring
    linarith
  have h_nn : 0 ≤ (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, Real.sqrt (a i) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _)
  exact Real.le_sqrt_of_sq_le hsq_le

/-- Finite averaging pigeonhole: if `(1 / |ι|) * ∑ i, f i ≥ c` on a nonempty `Fintype ι`,
then `∃ i, f i ≥ c`. -/
lemma exists_ge_of_avg_ge {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : ι → ℝ} {c : ℝ}
    (havg : c ≤ (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, f i) :
    ∃ i : ι, c ≤ f i := by
  by_contra h
  push Not at h
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hlt : ∑ i : ι, f i < ∑ _i : ι, c :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => h i
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlt
  have havg_lt : (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, f i < c := by
    have := mul_lt_mul_of_pos_left hlt (one_div_pos.mpr hcard_pos)
    have hsimp : (1 / (Fintype.card ι : ℝ)) * ((Fintype.card ι : ℝ) * c) = c := by
      field_simp [hcard_pos.ne']
    linarith
  linarith

/-- **Theorem 1 (`thm:vecmean`, Unconditional Lower Bound for Biased Vector Mean Estimation)**:
For `n ≥ 2`, `d ≥ 1`, `k ≥ 1`, `ε ≥ 0`, `0 ≤ δ ≤ 1 / (8 n)`, and `L := ε + k * log (e * n)`,
for any public-coin single-round `k`-message `(ε, δ)`-shuffle DP protocol `P` over finite
public-coin and message spaces `W, M` (possibly biased, asymmetric, non-robust, unbounded finite
alphabet `M`) and any finite-seed randomized analyzer `(coinA, est)` with `[Fintype ΩA]`
(see `thm_1_biased_vector_mean_mse_arbitrary_analyzer` for the lift removing `[Fintype ΩA]` to
arbitrary probability-measure kernels into `ℝ^d`):
there exists a product distribution `π_θ` on `{-1/√d, +1/√d}^d ⊂ B₂^d` (with bias `γ ∈ (0, 1/2)`
and mean `μ(θ)`) such that
`popMSE P coinA est γ θ ≥ min (1 / 32) (d / (512 * n * L))`. -/
theorem thm_1_biased_vector_mean_mse
    {W M ΩA : Type*} [Fintype W] [Fintype M] [DecidableEq M] [Fintype ΩA]
    {n k d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) (hk : 1 ≤ k)
    (P : ShuffleProtocol (Fin d → Bool) W M n k)
    (coinA : PMF ΩA) (est : W → BoundedMultiset M (n * k) → ΩA → (Fin d → ℝ))
    {ε δ : ℝ} (hDP : P.IsShuffleDP ε δ) (hδ : δ ≤ 1 / (8 * (n : ℝ))) :
    let L := ε + (k : ℝ) * Real.log (Real.exp 1 * (n : ℝ))
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 / 2 ∧ ∃ θ : Fin d → Bool,
      min (1 / 32) ((d : ℝ) / (512 * (n : ℝ) * L)) ≤ popMSE P coinA est γ θ := by
  intro L
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hε : 0 ≤ ε := hDP.2.1
  have hL_pos : 0 < L := by
    have he : 1 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog : 0 < Real.log (Real.exp 1 * (n : ℝ)) := Real.log_pos (by nlinarith)
    nlinarith
  -- Choose γ = min (1 / 4) ((1 / 16) * √(d / (n * L)))
  let γ : ℝ := min (1 / 4) ((1 / 16) * Real.sqrt ((d : ℝ) / ((n : ℝ) * L)))
  have hγ0 : 0 < γ := by
    refine lt_min (by norm_num) ?_
    have : 0 < Real.sqrt ((d : ℝ) / ((n : ℝ) * L)) := Real.sqrt_pos.mpr (by positivity)
    positivity
  have hγ_le_quarter : γ ≤ 1 / 4 := min_le_left _ _
  have hγ1 : γ < 1 / 2 := by linarith
  have hγabs : |γ| < 1 / 2 := abs_lt.mpr ⟨by linarith, hγ1⟩
  -- Step 1: Lemma 1 (Public-coin domination) with reference dataset X₀ = const false
  let X₀ : Fin n → (Fin d → Bool) := fun _ _ => false
  obtain ⟨Q, _, hExcess, hLogLt⟩ := lemma1_public_coin_domination hn hk P hDP X₀
  set Γ := Real.exp ε * (Nat.choose (n * k) k : ℝ)
  have hΓ_ge1 : 1 ≤ Γ := by
    have hch : (2 : ℝ) ≤ (Nat.choose (n * k) k : ℝ) := by
      have h1 : n ^ k ≤ Nat.choose (n * k) k := pow_le_choose_nk_k n k
      have h2 : 2 ≤ n ^ k := by
        calc 2 ≤ n := hn
          _ = n ^ 1 := (pow_one n).symm
          _ ≤ n ^ k := Nat.pow_le_pow_right (by omega) hk
      exact_mod_cast (h2.trans h1)
    have he1 : 1 ≤ Real.exp ε := Real.one_le_exp hε
    nlinarith
  -- Step 2: Lemma 2 (Exact Q-redistribution clipping)
  let pFun : Fin n → W → (Fin d → Bool) → Sym (Option M) k → ℝ :=
    fun i w z y => pmfReal (P.paddedRandomizer i w z) y
  let qFun : W → Sym (Option M) k → ℝ := fun w y => pmfReal (Q w) y
  have hClip := lemma2_q_redistribution_clipping
    (pmfReal P.publicCoin) (fun w => pmfReal_nonneg _ _)
    pFun (fun i w z y => pmfReal_nonneg _ _) (fun i w z => pmfReal_sum_one _)
    qFun (fun w y => pmfReal_nonneg _ _) (fun w => pmfReal_sum_one _)
    (by linarith : 0 ≤ Γ) (fun i z => (hExcess i z).2)
  let μFun : Fin n → W → (Fin d → Bool) → Sym (Option M) k → ℝ :=
    fun i w z => redistributedDensity (pFun i w z) (qFun w) Γ
  -- Clipped marginals M_{θ, w}^{(i)} and joint clipped law LawHat_θ(W, Ŷ_{1:n})
  let Mclip : Fin n → W → (Fin d → Bool) → Sym (Option M) k → ℝ :=
    fun i w θ y => ∑ z : Fin d → Bool, biasedProd γ θ z * μFun i w z y
  let LawHat : (Fin d → Bool) → W × (Fin n → Sym (Option M) k) → ℝ :=
    fun θ wy => pmfReal P.publicCoin wy.1 * ∏ i : Fin n, Mclip i wy.1 θ (wy.2 i)
  -- For every θ, bound (1/d) ∑_j tvFin (Law_θ) (Law_{θ⊕j})
  have htv_avg : ∀ θ : Fin d → Bool,
      (1 / (d : ℝ)) * ∑ j : Fin d,
        tvFin (paddedTranscriptLaw P γ θ) (paddedTranscriptLaw P γ (flipCoord θ j)) ≤
      2 * (n : ℝ) * δ + (4 * Real.sqrt 2 * γ / (1 - 4 * γ ^ 2)) * Real.sqrt ((n : ℝ) * L / (d : ℝ)) := by
    intro θ
    -- Support equivalence and basic properties of Mclip
    have hMclip_nn : ∀ i w θ' y, 0 ≤ Mclip i w θ' y := fun i w θ' y =>
      Finset.sum_nonneg fun z _ => mul_nonneg (biasedProd_pos hγabs θ' z).le ((hClip.1 i w z).1 y)
    have hMclip_sum : ∀ i w θ', ∑ y : Sym (Option M) k, Mclip i w θ' y = 1 := by
      intro i w θ'
      unfold Mclip
      rw [Finset.sum_comm]
      have h1 : ∀ z : Fin d → Bool, ∑ y : Sym (Option M) k, biasedProd γ θ' z * μFun i w z y =
          biasedProd γ θ' z := by
        intro z
        rw [← Finset.mul_sum, (hClip.1 i w z).2.1, mul_one]
      simp_rw [h1]
      exact biasedProd_sum_one γ θ'
    have hMclip_ac : ∀ i w θ₁ θ₂ y, Mclip i w θ₂ y = 0 → Mclip i w θ₁ y = 0 := by
      intro i w θ₁ θ₂ y h0
      unfold Mclip at h0 ⊢
      refine Finset.sum_eq_zero fun z _ => ?_
      have hterm0 : biasedProd γ θ₂ z * μFun i w z y = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun z' _ =>
          mul_nonneg (biasedProd_pos hγabs θ₂ z').le ((hClip.1 i w z').1 y))).mp h0 z (Finset.mem_univ z)
      have hμ0 : μFun i w z y = 0 :=
        (mul_eq_zero.mp hterm0).resolve_left (biasedProd_pos hγabs θ₂ z).ne'
      simp [hμ0]
    -- KL bound via tensorization, KL ≤ χ², and Lemma 4
    have hkl_sum_le :
        ∑ j : Fin d, klDivFin (LawHat (flipCoord θ j)) (LawHat θ) ≤
          (64 * (n : ℝ) * γ ^ 2 * L) / (1 - 4 * γ ^ 2) ^ 2 := by
      have hkl_j : ∀ j : Fin d,
          klDivFin (LawHat (flipCoord θ j)) (LawHat θ) =
            ∑ w : W, pmfReal P.publicCoin w *
              ∑ i : Fin n, klDivFin (Mclip i w (flipCoord θ j)) (Mclip i w θ) := by
        intro j
        have hj := klDivFin_joint_same_marginal
          (pmfReal P.publicCoin) (fun w => pmfReal_nonneg _ _)
          (p := fun w (Y : Fin n → Sym (Option M) k) => ∏ i : Fin n, Mclip i w (flipCoord θ j) (Y i))
          (q := fun w (Y : Fin n → Sym (Option M) k) => ∏ i : Fin n, Mclip i w θ (Y i))
        change klDivFin
            (fun wy : W × (Fin n → Sym (Option M) k) =>
              pmfReal P.publicCoin wy.1 * ∏ i : Fin n, Mclip i wy.1 (flipCoord θ j) (wy.2 i))
            (fun wy : W × (Fin n → Sym (Option M) k) =>
              pmfReal P.publicCoin wy.1 * ∏ i : Fin n, Mclip i wy.1 θ (wy.2 i)) = _
        rw [hj]
        refine Finset.sum_congr rfl fun w _ => ?_
        congr 1
        exact klDivFin_prod_eq_sum
          (fun i => Mclip i w (flipCoord θ j)) (fun i => Mclip i w θ)
          (fun i => hMclip_nn i w (flipCoord θ j)) (fun i => hMclip_sum i w (flipCoord θ j))
          (fun i => hMclip_nn i w θ) (fun i y => hMclip_ac i w (flipCoord θ j) θ y)
      simp_rw [hkl_j]
      have hswap_kl :
          (∑ j : Fin d, ∑ w : W, pmfReal P.publicCoin w *
            ∑ i : Fin n, klDivFin (Mclip i w (flipCoord θ j)) (Mclip i w θ)) =
          ∑ w : W, pmfReal P.publicCoin w *
            ∑ i : Fin n, ∑ j : Fin d, klDivFin (Mclip i w (flipCoord θ j)) (Mclip i w θ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [← Finset.mul_sum, Finset.sum_comm]
      rw [hswap_kl]
      have hinner : ∀ w i,
          ∑ j : Fin d, klDivFin (Mclip i w (flipCoord θ j)) (Mclip i w θ) ≤
            (32 * γ ^ 2 / (1 - 4 * γ ^ 2) ^ 2) * Real.log (Γ + 1) := by
        intro w i
        calc ∑ j : Fin d, klDivFin (Mclip i w (flipCoord θ j)) (Mclip i w θ)
            ≤ ∑ j : Fin d, chiSqFin (Mclip i w (flipCoord θ j)) (Mclip i w θ) :=
              Finset.sum_le_sum fun j _ =>
                DPTheory.klDivFin_le_chiSqFin
                  (hMclip_nn i w (flipCoord θ j)) (hMclip_sum i w (flipCoord θ j))
                  (hMclip_nn i w θ) (hMclip_sum i w θ)
                  (fun y => hMclip_ac i w (flipCoord θ j) θ y)
          _ ≤ (32 * γ ^ 2 / (1 - 4 * γ ^ 2) ^ 2) * Real.log (Γ + 1) :=
              lemma4_chi2_contraction hΓ_ge1 hγ0 hγ1 (qFun w)
                (fun y => pmfReal_nonneg _ _) (pmfReal_sum_one _)
                (fun z => μFun i w z) (fun z => (hClip.1 i w z).1)
                (fun z => (hClip.1 i w z).2.1) (fun z => (hClip.1 i w z).2.2) θ
      have hlog2L : Real.log (Γ + 1) ≤ 2 * L := (log_gamma_add_one_lt_two_L hn hk hε).le
      calc ∑ w : W, pmfReal P.publicCoin w *
            ∑ i : Fin n, ∑ j : Fin d, klDivFin (Mclip i w (flipCoord θ j)) (Mclip i w θ)
          ≤ ∑ w : W, pmfReal P.publicCoin w *
              ∑ _i : Fin n, (32 * γ ^ 2 / (1 - 4 * γ ^ 2) ^ 2) * Real.log (Γ + 1) :=
            Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun i _ => hinner w i) (pmfReal_nonneg _ _)
        _ = (n : ℝ) * ((32 * γ ^ 2 / (1 - 4 * γ ^ 2) ^ 2) * Real.log (Γ + 1)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            rw [← Finset.sum_mul, pmfReal_sum_one, one_mul]
        _ ≤ (n : ℝ) * ((32 * γ ^ 2 / (1 - 4 * γ ^ 2) ^ 2) * (2 * L)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog2L (by positivity)) hn_pos.le
        _ = (64 * (n : ℝ) * γ ^ 2 * L) / (1 - 4 * γ ^ 2) ^ 2 := by ring
    -- Triangle inequality + Lemma 2(3) + Pinsker + Jensen
    have hLawHat_nn : ∀ θ' wy, 0 ≤ LawHat θ' wy := fun θ' wy =>
      mul_nonneg (pmfReal_nonneg _ _) (Finset.prod_nonneg fun i _ => hMclip_nn i wy.1 θ' (wy.2 i))
    have hLawHat_sum : ∀ θ', ∑ wy : W × (Fin n → Sym (Option M) k), LawHat θ' wy = 1 := by
      intro θ'
      unfold LawHat
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum]
      have h1 : ∀ w, ∑ Y : Fin n → Sym (Option M) k, ∏ i : Fin n, Mclip i w θ' (Y i) = 1 := by
        intro w
        rw [← Fintype.prod_sum (fun i y => Mclip i w θ' y)]
        exact Finset.prod_eq_one fun i _ => hMclip_sum i w θ'
      simp_rw [h1, mul_one]
      exact pmfReal_sum_one _
    have hLawHat_ac : ∀ θ₁ θ₂ wy, LawHat θ₂ wy = 0 → LawHat θ₁ wy = 0 := by
      intro θ₁ θ₂ wy h0
      unfold LawHat at h0 ⊢
      rcases mul_eq_zero.mp h0 with hw0 | hp0
      · simp [hw0]
      · obtain ⟨i, _, hi0⟩ := Finset.prod_eq_zero_iff.mp hp0
        have hi1 : Mclip i wy.1 θ₁ (wy.2 i) = 0 := hMclip_ac i wy.1 θ₁ θ₂ (wy.2 i) hi0
        rw [Finset.prod_eq_zero (Finset.mem_univ i) hi1, mul_zero]
    have htv_j : ∀ j : Fin d,
        tvFin (paddedTranscriptLaw P γ θ) (paddedTranscriptLaw P γ (flipCoord θ j)) ≤
          2 * (n : ℝ) * δ + Real.sqrt ((1 / 2) * klDivFin (LawHat (flipCoord θ j)) (LawHat θ)) := by
      intro j
      have hc1 : tvFin (paddedTranscriptLaw P γ θ) (LawHat θ) ≤ (n : ℝ) * δ :=
        hClip.2.2.2 (biasedProd γ θ) (fun z => (biasedProd_pos hγabs θ z).le) (biasedProd_sum_one γ θ)
      have hc2 : tvFin (paddedTranscriptLaw P γ (flipCoord θ j)) (LawHat (flipCoord θ j)) ≤ (n : ℝ) * δ :=
        hClip.2.2.2 (biasedProd γ (flipCoord θ j))
          (fun z => (biasedProd_pos hγabs (flipCoord θ j) z).le) (biasedProd_sum_one γ (flipCoord θ j))
      have hpinsk := DPTheory.tvFin_sq_le_half_klDivFin
        (hLawHat_nn (flipCoord θ j)) (hLawHat_sum (flipCoord θ j))
        (hLawHat_nn θ) (hLawHat_sum θ) (hLawHat_ac (flipCoord θ j) θ)
      have htv_hat : tvFin (LawHat θ) (LawHat (flipCoord θ j)) ≤
          Real.sqrt ((1 / 2) * klDivFin (LawHat (flipCoord θ j)) (LawHat θ)) := by
        rw [tvFin_comm]
        exact Real.le_sqrt_of_sq_le (by linarith)
      have htri1 := tvFin_triangle (paddedTranscriptLaw P γ θ) (LawHat θ)
        (paddedTranscriptLaw P γ (flipCoord θ j))
      have htri2 := tvFin_triangle (LawHat θ) (LawHat (flipCoord θ j))
        (paddedTranscriptLaw P γ (flipCoord θ j))
      rw [tvFin_comm (LawHat (flipCoord θ j)) (paddedTranscriptLaw P γ (flipCoord θ j))] at htri2
      linarith
    have hkl_nn : ∀ j : Fin d, 0 ≤ (1 / 2) * klDivFin (LawHat (flipCoord θ j)) (LawHat θ) := by
      intro j
      exact mul_nonneg (by norm_num) (DPTheory.klDivFin_nonneg
        (hLawHat_nn (flipCoord θ j)) (hLawHat_sum (flipCoord θ j))
        (hLawHat_nn θ) (hLawHat_sum θ) (hLawHat_ac (flipCoord θ j) θ))
    have _ : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    have hjensen := avg_sqrt_le_sqrt_avg
      (fun j : Fin d => (1 / 2) * klDivFin (LawHat (flipCoord θ j)) (LawHat θ)) hkl_nn
    simp only [Fintype.card_fin] at hjensen
    have hsqrt_le :
        Real.sqrt ((1 / (d : ℝ)) * ∑ j : Fin d, (1 / 2) * klDivFin (LawHat (flipCoord θ j)) (LawHat θ)) ≤
          (4 * Real.sqrt 2 * γ / (1 - 4 * γ ^ 2)) * Real.sqrt ((n : ℝ) * L / (d : ℝ)) := by
      have hdenom_pos : 0 < 1 - 4 * γ ^ 2 := by nlinarith
      have hrad_le :
          (1 / (d : ℝ)) * ∑ j : Fin d, (1 / 2) * klDivFin (LawHat (flipCoord θ j)) (LawHat θ) ≤
            ((4 * Real.sqrt 2 * γ / (1 - 4 * γ ^ 2)) * Real.sqrt ((n : ℝ) * L / (d : ℝ))) ^ 2 := by
        have hsq_rhs :
            ((4 * Real.sqrt 2 * γ / (1 - 4 * γ ^ 2)) * Real.sqrt ((n : ℝ) * L / (d : ℝ))) ^ 2 =
              (1 / (d : ℝ)) * ((1 / 2) * ((64 * (n : ℝ) * γ ^ 2 * L) / (1 - 4 * γ ^ 2) ^ 2)) := by
          rw [mul_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
              Real.sq_sqrt (by positivity)]
          ring
        rw [hsq_rhs, ← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hkl_sum_le (by norm_num)) (by positivity)
      exact (Real.sqrt_le_sqrt hrad_le).trans_eq (Real.sqrt_sq (by positivity))
    calc (1 / (d : ℝ)) * ∑ j : Fin d,
          tvFin (paddedTranscriptLaw P γ θ) (paddedTranscriptLaw P γ (flipCoord θ j))
        ≤ (1 / (d : ℝ)) * ∑ j : Fin d,
            (2 * (n : ℝ) * δ + Real.sqrt ((1 / 2) * klDivFin (LawHat (flipCoord θ j)) (LawHat θ))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => htv_j j) (by positivity)
      _ = 2 * (n : ℝ) * δ +
            (1 / (d : ℝ)) * ∑ j : Fin d,
              Real.sqrt ((1 / 2) * klDivFin (LawHat (flipCoord θ j)) (LawHat θ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_add]
          have hd_cancel : (1 / (d : ℝ)) * ((d : ℝ) * (2 * (n : ℝ) * δ)) = 2 * (n : ℝ) * δ := by
            field_simp [hd_pos.ne']
          rw [hd_cancel]
      _ ≤ 2 * (n : ℝ) * δ + (4 * Real.sqrt 2 * γ / (1 - 4 * γ ^ 2)) * Real.sqrt ((n : ℝ) * L / (d : ℝ)) := by
          linarith
  -- Plug into Assouad's lower bound
  have hassouad := assouad_popMSE_avg_ge hd P coinA est hγ0 hγ1
  have h2nδ : 2 * (n : ℝ) * δ ≤ 1 / 4 := by
    have := mul_le_mul_of_nonneg_left hδ (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ))
    have hsimp : 2 * (n : ℝ) * (1 / (8 * (n : ℝ))) = 1 / 4 := by field_simp [hn_pos.ne']; ring
    linarith
  have hterm2 : (4 * Real.sqrt 2 * γ / (1 - 4 * γ ^ 2)) * Real.sqrt ((n : ℝ) * L / (d : ℝ)) ≤ 1 / 2 := by
    have hdenom : 3 / 4 ≤ 1 - 4 * γ ^ 2 := by nlinarith
    have hγ_le_rt : γ ≤ (1 / 16) * Real.sqrt ((d : ℝ) / ((n : ℝ) * L)) := min_le_right _ _
    have hprod_rt : Real.sqrt ((d : ℝ) / ((n : ℝ) * L)) * Real.sqrt ((n : ℝ) * L / (d : ℝ)) = 1 := by
      rw [← Real.sqrt_mul (by positivity)]
      have h1 : ((d : ℝ) / ((n : ℝ) * L)) * (((n : ℝ) * L) / (d : ℝ)) = 1 := by
        field_simp [hd_pos.ne', hn_pos.ne', hL_pos.ne']
      rw [h1, Real.sqrt_one]
    have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := by
      have : (2 : ℝ) ≤ (3 / 2) ^ 2 := by norm_num
      exact (Real.sqrt_le_sqrt this).trans_eq (Real.sqrt_sq (by norm_num))
    have hnum_le : 4 * Real.sqrt 2 * γ * Real.sqrt ((n : ℝ) * L / (d : ℝ)) ≤ 3 / 8 := by
      have hstep_a : 4 * Real.sqrt 2 * γ * Real.sqrt ((n : ℝ) * L / (d : ℝ)) ≤
          4 * Real.sqrt 2 * ((1 / 16) * Real.sqrt ((d : ℝ) / ((n : ℝ) * L))) *
            Real.sqrt ((n : ℝ) * L / (d : ℝ)) := by
        have h1 : 4 * Real.sqrt 2 * γ ≤
            4 * Real.sqrt 2 * ((1 / 16) * Real.sqrt ((d : ℝ) / ((n : ℝ) * L))) :=
          mul_le_mul_of_nonneg_left hγ_le_rt (by positivity)
        exact mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
      calc 4 * Real.sqrt 2 * γ * Real.sqrt ((n : ℝ) * L / (d : ℝ))
          ≤ 4 * Real.sqrt 2 * ((1 / 16) * Real.sqrt ((d : ℝ) / ((n : ℝ) * L))) *
              Real.sqrt ((n : ℝ) * L / (d : ℝ)) := hstep_a
        _ = (1 / 4) * Real.sqrt 2 *
              (Real.sqrt ((d : ℝ) / ((n : ℝ) * L)) * Real.sqrt ((n : ℝ) * L / (d : ℝ))) := by ring
        _ = (1 / 4) * Real.sqrt 2 := by rw [hprod_rt, mul_one]
        _ ≤ 3 / 8 := by linarith
    calc (4 * Real.sqrt 2 * γ / (1 - 4 * γ ^ 2)) * Real.sqrt ((n : ℝ) * L / (d : ℝ))
        = (4 * Real.sqrt 2 * γ * Real.sqrt ((n : ℝ) * L / (d : ℝ))) / (1 - 4 * γ ^ 2) := by ring
      _ ≤ (3 / 8) / (3 / 4) := by
          exact div_le_div₀ (by norm_num) hnum_le (by norm_num) hdenom
      _ = 1 / 2 := by norm_num
  have havg_ge : (1 / 2) * γ ^ 2 ≤ (1 / (2 : ℝ) ^ d) * ∑ θ : Fin d → Bool, popMSE P coinA est γ θ := by
    have hinner_ge :
        ∑ j : Fin d, (1 / (2 : ℝ) ^ d) *
          ∑ θ : Fin d → Bool,
            (1 - tvFin (paddedTranscriptLaw P γ θ) (paddedTranscriptLaw P γ (flipCoord θ j))) ≥
        (d : ℝ) * (1 / 4) := by
      have hswap_θ :
          ∑ j : Fin d, (1 / (2 : ℝ) ^ d) *
            ∑ θ : Fin d → Bool,
              (1 - tvFin (paddedTranscriptLaw P γ θ) (paddedTranscriptLaw P γ (flipCoord θ j))) =
          (1 / (2 : ℝ) ^ d) * ∑ θ : Fin d → Bool,
            ((d : ℝ) - ∑ j : Fin d,
              tvFin (paddedTranscriptLaw P γ θ) (paddedTranscriptLaw P γ (flipCoord θ j))) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun θ _ => ?_
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one]
      rw [hswap_θ]
      have hθ_ge : ∀ θ : Fin d → Bool,
          (d : ℝ) * (1 / 4) ≤
            (d : ℝ) - ∑ j : Fin d,
              tvFin (paddedTranscriptLaw P γ θ) (paddedTranscriptLaw P γ (flipCoord θ j)) := by
        intro θ
        have h1 := mul_le_mul_of_nonneg_left (htv_avg θ) hd_pos.le
        have hcancel : (d : ℝ) * ((1 / (d : ℝ)) * ∑ j : Fin d,
            tvFin (paddedTranscriptLaw P γ θ) (paddedTranscriptLaw P γ (flipCoord θ j))) =
            ∑ j : Fin d, tvFin (paddedTranscriptLaw P γ θ) (paddedTranscriptLaw P γ (flipCoord θ j)) := by
          field_simp [hd_pos.ne']
        rw [hcancel] at h1
        nlinarith
      calc (1 / (2 : ℝ) ^ d) * ∑ θ : Fin d → Bool,
            ((d : ℝ) - ∑ j : Fin d,
              tvFin (paddedTranscriptLaw P γ θ) (paddedTranscriptLaw P γ (flipCoord θ j)))
          ≥ (1 / (2 : ℝ) ^ d) * ∑ _θ : Fin d → Bool, ((d : ℝ) * (1 / 4)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun θ _ => hθ_ge θ) (by positivity)
        _ = (d : ℝ) * (1 / 4) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
                Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
            have h2d : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
            field_simp [h2d.ne']
    have hmul := mul_le_mul_of_nonneg_left hinner_ge (by positivity : 0 ≤ 2 * γ ^ 2 / (d : ℝ))
    have hsimp : (2 * γ ^ 2 / (d : ℝ)) * ((d : ℝ) * (1 / 4)) = (1 / 2) * γ ^ 2 := by
      field_simp [hd_pos.ne']; ring
    linarith
  -- Evaluate (1/2) * γ^2 = min (1/32) (d / (512 * n * L))
  have hhalf_sq : (1 / 2) * γ ^ 2 = min (1 / 32) ((d : ℝ) / (512 * (n : ℝ) * L)) := by
    have hsq_min : γ ^ 2 = min ((1 / 4 : ℝ) ^ 2) (((1 / 16) * Real.sqrt ((d : ℝ) / ((n : ℝ) * L))) ^ 2) := by
      dsimp only [γ]
      have hrt_nn : 0 ≤ (1 / 16) * Real.sqrt ((d : ℝ) / ((n : ℝ) * L)) := by positivity
      rcases le_total (1 / 4 : ℝ) ((1 / 16) * Real.sqrt ((d : ℝ) / ((n : ℝ) * L))) with hle | hle
      · rw [min_eq_left hle, min_eq_left (sq_le_sq' (by linarith) hle)]
      · rw [min_eq_right hle, min_eq_right (sq_le_sq' (by linarith) hle)]
    rw [hsq_min, mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    congr 1
    · norm_num
    · rw [mul_pow, Real.sq_sqrt (by positivity)]
      calc (1 / 2 : ℝ) * ((1 / 16) ^ 2 * ((d : ℝ) / ((n : ℝ) * L)))
          = (1 / 512 : ℝ) * ((d : ℝ) / ((n : ℝ) * L)) := by ring
        _ = (d : ℝ) / (512 * (n : ℝ) * L) := by
            rw [one_div_mul_eq_div, div_div]; congr 1; ring
  have hcard_eq : (Fintype.card (Fin d → Bool) : ℝ) = (2 : ℝ) ^ d := by
    simp
  have havg' : min (1 / 32) ((d : ℝ) / (512 * (n : ℝ) * L)) ≤
      (1 / (Fintype.card (Fin d → Bool) : ℝ)) * ∑ θ : Fin d → Bool, popMSE P coinA est γ θ := by
    rw [hcard_eq, ← hhalf_sq]
    exact havg_ge
  obtain ⟨θ, hθ⟩ := exists_ge_of_avg_ge havg'
  exact ⟨γ, hγ0, hγ1, θ, hθ⟩

end Level1AndVecMean

/-! ### Section 4: Appendix A (Linear-Branch >5× Constant Sharpening & Empirical MSE) and Corollaries 1–3 -/

section SharpenedAndCorollaries

/-- Exact algebraic Hellinger-to-symmetric-`χ²` inequality (Appendix A, Refinement 2):
for nonnegative `p, q` with identical support,
`H²(p, q) ≤ (1 / 16) * (χ²(p ‖ q) + χ²(q ‖ p))`. -/
theorem hellingerSqFin_le_symm_chiSqFin {Y : Type*} [Fintype Y]
    {p q : Y → ℝ} (hp : ∀ y, 0 ≤ p y) (hq : ∀ y, 0 ≤ q y)
    (hsupp : ∀ y, p y = 0 ↔ q y = 0) :
    hellingerSqFin p q ≤ (1 / 16) * (chiSqFin p q + chiSqFin q p) := by
  unfold hellingerSqFin chiSqFin
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rcases eq_or_lt_of_le (hp y) with hp0 | hp_pos
  · have hq0 : q y = 0 := (hsupp y).mp hp0.symm
    rw [← hp0, hq0]; simp
  · have hq_pos : 0 < q y := by
      rcases eq_or_lt_of_le (hq y) with hq0 | hq_pos
      · exfalso; exact hp_pos.ne' ((hsupp y).mpr hq0.symm)
      · exact hq_pos
    set u := Real.sqrt (p y)
    set v := Real.sqrt (q y)
    have hu : 0 < u := Real.sqrt_pos.mpr hp_pos
    have hv : 0 < v := Real.sqrt_pos.mpr hq_pos
    have hu2 : u ^ 2 = p y := Real.sq_sqrt hp_pos.le
    have hv2 : v ^ 2 = q y := Real.sq_sqrt hq_pos.le
    have huv : 0 < u + v := by linarith
    have halg : 8 * u ^ 2 * v ^ 2 ≤ (u ^ 2 + v ^ 2) * (u + v) ^ 2 := by
      have hdiff : (u ^ 2 + v ^ 2) * (u + v) ^ 2 - 8 * u ^ 2 * v ^ 2 =
          (u - v) ^ 2 * (u ^ 2 + 4 * u * v + v ^ 2) := by ring
      have hnn : 0 ≤ (u - v) ^ 2 * (u ^ 2 + 4 * u * v + v ^ 2) := by positivity
      linarith
    have hpt : (1 / 2) * (u - v) ^ 2 ≤
        (1 / 16) * ((u ^ 2 - v ^ 2) ^ 2 / v ^ 2 + (v ^ 2 - u ^ 2) ^ 2 / u ^ 2) := by
      have hdenom : 0 < 16 * u ^ 2 * v ^ 2 := by positivity
      rw [← sub_nonneg]
      have hid : (1 / 16) * ((u ^ 2 - v ^ 2) ^ 2 / v ^ 2 + (v ^ 2 - u ^ 2) ^ 2 / u ^ 2) -
          (1 / 2) * (u - v) ^ 2 =
          ((u - v) ^ 2 * ((u ^ 2 + v ^ 2) * (u + v) ^ 2 - 8 * u ^ 2 * v ^ 2)) / (16 * u ^ 2 * v ^ 2) := by
        field_simp [hu.ne', hv.ne']
        ring
      rw [hid]
      exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) hdenom.le
    simpa [hu2, hv2] using hpt

lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfs : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf0 i (Finset.mem_insert_of_mem hi)
    have hga : 0 ≤ g a := (hf0 a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s))
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi))) hfs hga

/-- Elementary product inequality: `1 - ∏ i, (1 - a i) ≤ ∑ i, a i` for `a i ∈ [0, 1]`. -/
lemma one_sub_prod_one_sub_le_sum {n : ℕ} (a : Fin n → ℝ)
    (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1) :
    1 - ∏ i : Fin n, (1 - a i) ≤ ∑ i : Fin n, a i := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
    have hih := ih (fun i => a i.castSucc) (fun i => ha0 i.castSucc) (fun i => ha1 i.castSucc)
    have hprod_le1 : ∏ i : Fin m, (1 - a i.castSucc) ≤ 1 := by
      calc ∏ i : Fin m, (1 - a i.castSucc)
          ≤ ∏ _i : Fin m, (1 : ℝ) :=
            prod_le_prod_nonneg (Finset.univ : Finset (Fin m))
              (fun i : Fin m => 1 - a i.castSucc) (fun _ => 1)
              (fun i _ => by linarith [ha1 i.castSucc])
              (fun i _ => by linarith [ha0 i.castSucc])
        _ = 1 := by simp
    have haL0 : 0 ≤ a (Fin.last m) := ha0 (Fin.last m)
    have haL1 : a (Fin.last m) ≤ 1 := ha1 (Fin.last m)
    nlinarith

/-- Affinity identity for squared Hellinger distance: `1 - H²(p, q) = ∑ y, √(p y) * √(q y)`. -/
lemma one_sub_hellingerSqFin {Y : Type*} [Fintype Y]
    {p q : Y → ℝ} (hp : ∀ y, 0 ≤ p y) (hp_sum : ∑ y, p y = 1)
    (hq : ∀ y, 0 ≤ q y) (hq_sum : ∑ y, q y = 1) :
    1 - hellingerSqFin p q = ∑ y : Y, Real.sqrt (p y) * Real.sqrt (q y) := by
  unfold hellingerSqFin
  have hsq : ∀ y : Y, (Real.sqrt (p y) - Real.sqrt (q y)) ^ 2 =
      p y + q y - 2 * (Real.sqrt (p y) * Real.sqrt (q y)) := by
    intro y
    have h1 := Real.sq_sqrt (hp y)
    have h2 := Real.sq_sqrt (hq y)
    nlinarith
  simp_rw [hsq, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hp_sum, hq_sum]
  ring

lemma hellingerSqFin_le_one {Y : Type*} [Fintype Y]
    {p q : Y → ℝ} (hp : ∀ y, 0 ≤ p y) (hp_sum : ∑ y, p y = 1)
    (hq : ∀ y, 0 ≤ q y) (hq_sum : ∑ y, q y = 1) :
    hellingerSqFin p q ≤ 1 := by
  have h := one_sub_hellingerSqFin hp hp_sum hq hq_sum
  have hnn : 0 ≤ ∑ y : Y, Real.sqrt (p y) * Real.sqrt (q y) :=
    Finset.sum_nonneg fun y _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  linarith

/-- Product subadditivity of squared Hellinger distance:
`H²(∏ p_i, ∏ q_i) ≤ ∑ i, H²(p_i, q_i)`. -/
theorem hellingerSqFin_prod_le_sum {n : ℕ} {Y : Type*} [Fintype Y]
    (p q : Fin n → Y → ℝ)
    (hp : ∀ i y, 0 ≤ p i y) (hp_sum : ∀ i, ∑ y, p i y = 1)
    (hq : ∀ i y, 0 ≤ q i y) (hq_sum : ∀ i, ∑ y, q i y = 1) :
    hellingerSqFin (fun g : Fin n → Y => ∏ i, p i (g i))
                   (fun g : Fin n → Y => ∏ i, q i (g i)) ≤
      ∑ i : Fin n, hellingerSqFin (p i) (q i) := by
  have hP_nn : ∀ g : Fin n → Y, 0 ≤ ∏ i, p i (g i) :=
    fun g => Finset.prod_nonneg fun i _ => hp i (g i)
  have hQ_nn : ∀ g : Fin n → Y, 0 ≤ ∏ i, q i (g i) :=
    fun g => Finset.prod_nonneg fun i _ => hq i (g i)
  have hP_sum : ∑ g : Fin n → Y, ∏ i, p i (g i) = 1 := by
    rw [← Fintype.prod_sum p]; exact Finset.prod_eq_one fun i _ => hp_sum i
  have hQ_sum : ∑ g : Fin n → Y, ∏ i, q i (g i) = 1 := by
    rw [← Fintype.prod_sum q]; exact Finset.prod_eq_one fun i _ => hq_sum i
  have haff : 1 - hellingerSqFin (fun g : Fin n → Y => ∏ i, p i (g i))
                                 (fun g : Fin n → Y => ∏ i, q i (g i)) =
      ∏ i : Fin n, (1 - hellingerSqFin (p i) (q i)) := by
    rw [one_sub_hellingerSqFin hP_nn hP_sum hQ_nn hQ_sum]
    have hsqrt_prod : ∀ (r : Fin n → Y → ℝ) (_hr : ∀ i y, 0 ≤ r i y) (g : Fin n → Y),
        Real.sqrt (∏ i : Fin n, r i (g i)) = ∏ i : Fin n, Real.sqrt (r i (g i)) := by
      intro r hr g
      refine (Real.sqrt_eq_iff_mul_self_eq (Finset.prod_nonneg fun i _ => hr i (g i))
        (Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _)).mpr ?_
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => (Real.mul_self_sqrt (hr i (g i))).symm
    have hrew : ∀ g : Fin n → Y,
        Real.sqrt (∏ i : Fin n, p i (g i)) * Real.sqrt (∏ i : Fin n, q i (g i)) =
          ∏ i : Fin n, (Real.sqrt (p i (g i)) * Real.sqrt (q i (g i))) := by
      intro g
      rw [hsqrt_prod p hp g, hsqrt_prod q hq g, Finset.prod_mul_distrib]
    simp_rw [hrew]
    rw [← Fintype.prod_sum (fun i y => Real.sqrt (p i y) * Real.sqrt (q i y))]
    exact Finset.prod_congr rfl fun i _ =>
      (one_sub_hellingerSqFin (hp i) (hp_sum i) (hq i) (hq_sum i)).symm
  have hle := one_sub_prod_one_sub_le_sum (fun i => hellingerSqFin (p i) (q i))
    (fun i => DPTheory.hellingerSqFin_nonneg _ _)
    (fun i => hellingerSqFin_le_one (hp i) (hp_sum i) (hq i) (hq_sum i))
  linarith

/-- Squared Hellinger distance for conditional distributions sharing the same first marginal `pW`. -/
lemma hellingerSqFin_joint_same_marginal {α β : Type*} [Fintype α] [Fintype β]
    (pW : α → ℝ) (hpW : ∀ w, 0 ≤ pW w) (p q : α → β → ℝ) :
    hellingerSqFin (fun wy : α × β => pW wy.1 * p wy.1 wy.2)
                   (fun wy : α × β => pW wy.1 * q wy.1 wy.2) =
      ∑ w : α, pW w * hellingerSqFin (p w) (q w) := by
  unfold hellingerSqFin
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have h1 : ∀ y : β, (Real.sqrt (pW w * p w y) - Real.sqrt (pW w * q w y)) ^ 2 =
      pW w * (Real.sqrt (p w y) - Real.sqrt (q w y)) ^ 2 := by
    intro y
    rw [Real.sqrt_mul (hpW w), Real.sqrt_mul (hpW w), ← mul_sub, mul_pow, Real.sq_sqrt (hpW w)]
  simp_rw [h1, ← Finset.mul_sum]
  ring

/-- Shared parameterized proof for Theorem A.1 Part 1 (`thm:vecmean-sharp`, Eq. `eq:pop-mse-sharp`)
holding for any `L ≥ log (Γ + 1)` (covering both `L = log (Γ + 1)` and `L = ε + k * log (e * n)`). -/
private theorem thm_A1_sharpened_pop_mse_of_log_le
    {W M ΩA : Type*} [Fintype W] [Fintype M] [DecidableEq M] [Fintype ΩA]
    {n k d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) (hk : 1 ≤ k)
    (P : ShuffleProtocol (Fin d → Bool) W M n k)
    (coinA : PMF ΩA) (est : W → BoundedMultiset M (n * k) → ΩA → (Fin d → ℝ))
    {ε δ L : ℝ} (hDP : P.IsShuffleDP ε δ) (hδ : δ ≤ 1 / (8 * (n : ℝ)))
    (hL_ge : Real.log (Real.exp ε * (Nat.choose (n * k) k : ℝ) + 1) ≤ L) :
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 / 2 ∧ ∃ θ : Fin d → Bool,
      min (1 / 40) ((d : ℝ) / (100 * (n : ℝ) * L)) ≤ popMSE P coinA est γ θ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hε : 0 ≤ ε := hDP.2.1
  set Γ := Real.exp ε * (Nat.choose (n * k) k : ℝ)
  have hΓ_ge2 : 2 ≤ Γ := by
    have hch : (2 : ℝ) ≤ (Nat.choose (n * k) k : ℝ) := by
      have h1 : n ^ k ≤ Nat.choose (n * k) k := pow_le_choose_nk_k n k
      have h2 : 2 ≤ n ^ k := by
        calc 2 ≤ n := hn
          _ = n ^ 1 := (pow_one n).symm
          _ ≤ n ^ k := Nat.pow_le_pow_right (by omega) hk
      exact_mod_cast (h2.trans h1)
    have he1 : 1 ≤ Real.exp ε := Real.one_le_exp hε
    nlinarith
  have hΓ_ge1 : 1 ≤ Γ := by linarith
  have hL_pos : 0 < L := lt_of_lt_of_le (Real.log_pos (by linarith)) hL_ge
  -- Choose γ = min (1 / (2 √5)) ((1 / (5 √2)) * √(d / (n * L)))
  let γ : ℝ := min (1 / (2 * Real.sqrt 5)) ((1 / (5 * Real.sqrt 2)) * Real.sqrt ((d : ℝ) / ((n : ℝ) * L)))
  have hs5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hγ0 : 0 < γ := by
    refine lt_min (by positivity) ?_
    have : 0 < Real.sqrt ((d : ℝ) / ((n : ℝ) * L)) := Real.sqrt_pos.mpr (by positivity)
    positivity
  have hγ_le_s5 : γ ≤ 1 / (2 * Real.sqrt 5) := min_le_left _ _
  have hγ_sq_le : γ ^ 2 ≤ 1 / 20 := by
    have h1 := sq_le_sq' (by linarith) hγ_le_s5
    have h2 : (1 / (2 * Real.sqrt 5)) ^ 2 = 1 / 20 := by
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]; norm_num
    linarith
  have hγ1 : γ < 1 / 2 := by nlinarith
  have hγabs : |γ| < 1 / 2 := abs_lt.mpr ⟨by linarith, hγ1⟩
  -- Lemma 1 & Lemma 2
  let X₀ : Fin n → (Fin d → Bool) := fun _ _ => false
  obtain ⟨Q, _, hExcess, _⟩ := lemma1_public_coin_domination hn hk P hDP X₀
  let pFun : Fin n → W → (Fin d → Bool) → Sym (Option M) k → ℝ :=
    fun i w z y => pmfReal (P.paddedRandomizer i w z) y
  let qFun : W → Sym (Option M) k → ℝ := fun w y => pmfReal (Q w) y
  have hClip := lemma2_q_redistribution_clipping
    (pmfReal P.publicCoin) (fun w => pmfReal_nonneg _ _)
    pFun (fun i w z y => pmfReal_nonneg _ _) (fun i w z => pmfReal_sum_one _)
    qFun (fun w y => pmfReal_nonneg _ _) (fun w => pmfReal_sum_one _)
    (by linarith : 0 ≤ Γ) (fun i z => (hExcess i z).2)
  let μFun : Fin n → W → (Fin d → Bool) → Sym (Option M) k → ℝ :=
    fun i w z => redistributedDensity (pFun i w z) (qFun w) Γ
  let Mclip : Fin n → W → (Fin d → Bool) → Sym (Option M) k → ℝ :=
    fun i w θ y => ∑ z : Fin d → Bool, biasedProd γ θ z * μFun i w z y
  let LawHat : (Fin d → Bool) → W × (Fin n → Sym (Option M) k) → ℝ :=
    fun θ wy => pmfReal P.publicCoin wy.1 * ∏ i : Fin n, Mclip i wy.1 θ (wy.2 i)
  have hMclip_nn : ∀ i w θ' y, 0 ≤ Mclip i w θ' y := fun i w θ' y =>
    Finset.sum_nonneg fun z _ => mul_nonneg (biasedProd_pos hγabs θ' z).le ((hClip.1 i w z).1 y)
  have hMclip_sum : ∀ i w θ', ∑ y : Sym (Option M) k, Mclip i w θ' y = 1 := by
    intro i w θ'
    unfold Mclip
    rw [Finset.sum_comm]
    have h1 : ∀ z : Fin d → Bool, ∑ y : Sym (Option M) k, biasedProd γ θ' z * μFun i w z y =
        biasedProd γ θ' z := by
      intro z; rw [← Finset.mul_sum, (hClip.1 i w z).2.1, mul_one]
    simp_rw [h1]
    exact biasedProd_sum_one γ θ'
  have hMclip_ac : ∀ i w θ₁ θ₂ y, Mclip i w θ₂ y = 0 → Mclip i w θ₁ y = 0 := by
    intro i w θ₁ θ₂ y h0
    unfold Mclip at h0 ⊢
    refine Finset.sum_eq_zero fun z _ => ?_
    have hterm0 : biasedProd γ θ₂ z * μFun i w z y = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun z' _ =>
        mul_nonneg (biasedProd_pos hγabs θ₂ z').le ((hClip.1 i w z').1 y))).mp h0 z (Finset.mem_univ z)
    have hμ0 : μFun i w z y = 0 :=
      (mul_eq_zero.mp hterm0).resolve_left (biasedProd_pos hγabs θ₂ z).ne'
    simp [hμ0]
  have hLawHat_nn : ∀ θ' wy, 0 ≤ LawHat θ' wy := fun θ' wy =>
    mul_nonneg (pmfReal_nonneg _ _) (Finset.prod_nonneg fun i _ => hMclip_nn i wy.1 θ' (wy.2 i))
  have hLawHat_sum : ∀ θ', ∑ wy : W × (Fin n → Sym (Option M) k), LawHat θ' wy = 1 := by
    intro θ'
    unfold LawHat
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    have h1 : ∀ w, ∑ Y : Fin n → Sym (Option M) k, ∏ i : Fin n, Mclip i w θ' (Y i) = 1 := by
      intro w
      rw [← Fintype.prod_sum (fun i y => Mclip i w θ' y)]
      exact Finset.prod_eq_one fun i _ => hMclip_sum i w θ'
    simp_rw [h1, mul_one]
    exact pmfReal_sum_one _
  -- Step 1: Bound ∑_j E_θ[H²(LawHat_θ, LawHat_{θ⊕j})] ≤ 4 n γ² L / (1 - 4 γ²)²
  have hH_sum :
      ∑ j : Fin d, (1 / (2 : ℝ) ^ d) *
        ∑ θ : Fin d → Bool, hellingerSqFin (LawHat θ) (LawHat (flipCoord θ j)) ≤
      (4 * (n : ℝ) * γ ^ 2 * L) / (1 - 4 * γ ^ 2) ^ 2 := by
    have hH_pt : ∀ (j : Fin d) (θ : Fin d → Bool),
        hellingerSqFin (LawHat θ) (LawHat (flipCoord θ j)) ≤
          ∑ w : W, pmfReal P.publicCoin w *
            ∑ i : Fin n, (1 / 16) *
              (chiSqFin (Mclip i w (flipCoord θ j)) (Mclip i w θ) +
               chiSqFin (Mclip i w θ) (Mclip i w (flipCoord θ j))) := by
      intro j θ
      have hjoint := hellingerSqFin_joint_same_marginal
        (pmfReal P.publicCoin) (fun w => pmfReal_nonneg _ _)
        (p := fun w (Y : Fin n → Sym (Option M) k) => ∏ i : Fin n, Mclip i w θ (Y i))
        (q := fun w (Y : Fin n → Sym (Option M) k) => ∏ i : Fin n, Mclip i w (flipCoord θ j) (Y i))
      change hellingerSqFin
          (fun wy : W × (Fin n → Sym (Option M) k) =>
            pmfReal P.publicCoin wy.1 * ∏ i : Fin n, Mclip i wy.1 θ (wy.2 i))
          (fun wy : W × (Fin n → Sym (Option M) k) =>
            pmfReal P.publicCoin wy.1 * ∏ i : Fin n, Mclip i wy.1 (flipCoord θ j) (wy.2 i)) ≤ _
      rw [hjoint]
      refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (pmfReal_nonneg _ _)
      calc hellingerSqFin (fun Y : Fin n → Sym (Option M) k => ∏ i, Mclip i w θ (Y i))
                          (fun Y : Fin n → Sym (Option M) k => ∏ i, Mclip i w (flipCoord θ j) (Y i))
          ≤ ∑ i : Fin n, hellingerSqFin (Mclip i w θ) (Mclip i w (flipCoord θ j)) :=
            hellingerSqFin_prod_le_sum
              (fun i => Mclip i w θ) (fun i => Mclip i w (flipCoord θ j))
              (fun i => hMclip_nn i w θ) (fun i => hMclip_sum i w θ)
              (fun i => hMclip_nn i w (flipCoord θ j)) (fun i => hMclip_sum i w (flipCoord θ j))
        _ ≤ ∑ i : Fin n, (1 / 16) *
              (chiSqFin (Mclip i w (flipCoord θ j)) (Mclip i w θ) +
               chiSqFin (Mclip i w θ) (Mclip i w (flipCoord θ j))) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hsym := hellingerSqFin_le_symm_chiSqFin
              (hMclip_nn i w θ) (hMclip_nn i w (flipCoord θ j))
              (fun y => ⟨hMclip_ac i w (flipCoord θ j) θ y, hMclip_ac i w θ (flipCoord θ j) y⟩)
            linarith
    -- Average over θ: flipCoord · j symmetry makes the two χ² terms equal
    have hθ_symm : ∀ (j : Fin d) (w : W) (i : Fin n),
        ∑ θ : Fin d → Bool, chiSqFin (Mclip i w θ) (Mclip i w (flipCoord θ j)) =
        ∑ θ : Fin d → Bool, chiSqFin (Mclip i w (flipCoord θ j)) (Mclip i w θ) := by
      intro j w i
      have hbij := Equiv.sum_comp (Equiv.ofBijective _ (flipCoord_involutive j).bijective)
        (fun θ => chiSqFin (Mclip i w (flipCoord θ j)) (Mclip i w θ))
      simpa [flipCoord_involutive j _] using hbij
    have havg_j : ∀ j : Fin d,
        (1 / (2 : ℝ) ^ d) * ∑ θ : Fin d → Bool, hellingerSqFin (LawHat θ) (LawHat (flipCoord θ j)) ≤
          (1 / 8) * (1 / (2 : ℝ) ^ d) * ∑ θ : Fin d → Bool,
            ∑ w : W, pmfReal P.publicCoin w *
              ∑ i : Fin n, chiSqFin (Mclip i w (flipCoord θ j)) (Mclip i w θ) := by
      intro j
      have h1 : ∑ θ : Fin d → Bool, hellingerSqFin (LawHat θ) (LawHat (flipCoord θ j)) ≤
          ∑ θ : Fin d → Bool, ∑ w : W, pmfReal P.publicCoin w *
            ∑ i : Fin n, (1 / 16) *
              (chiSqFin (Mclip i w (flipCoord θ j)) (Mclip i w θ) +
               chiSqFin (Mclip i w θ) (Mclip i w (flipCoord θ j))) :=
        Finset.sum_le_sum fun θ _ => hH_pt j θ
      have h2 :
          (∑ θ : Fin d → Bool, ∑ w : W, pmfReal P.publicCoin w *
            ∑ i : Fin n, (1 / 16) *
              (chiSqFin (Mclip i w (flipCoord θ j)) (Mclip i w θ) +
               chiSqFin (Mclip i w θ) (Mclip i w (flipCoord θ j)))) =
          (1 / 8) * ∑ θ : Fin d → Bool, ∑ w : W, pmfReal P.publicCoin w *
            ∑ i : Fin n, chiSqFin (Mclip i w (flipCoord θ j)) (Mclip i w θ) := by
        rw [Finset.sum_comm]
        have hLHS :
            ∑ w : W, ∑ θ : Fin d → Bool, pmfReal P.publicCoin w *
              ∑ i : Fin n, (1 / 16) *
                (chiSqFin (Mclip i w (flipCoord θ j)) (Mclip i w θ) +
                 chiSqFin (Mclip i w θ) (Mclip i w (flipCoord θ j))) =
            ∑ w : W, pmfReal P.publicCoin w *
              ∑ i : Fin n, (1 / 8) * ∑ θ : Fin d → Bool,
                chiSqFin (Mclip i w (flipCoord θ j)) (Mclip i w θ) := by
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.mul_sum, Finset.sum_add_distrib, hθ_symm j w i]
          ring
        rw [hLHS]
        calc ∑ w : W, pmfReal P.publicCoin w *
              ∑ i : Fin n, (1 / 8) * ∑ θ : Fin d → Bool,
                chiSqFin (Mclip i w (flipCoord θ j)) (Mclip i w θ)
            = (1 / 8) * ∑ w : W, ∑ θ : Fin d → Bool, pmfReal P.publicCoin w *
                ∑ i : Fin n, chiSqFin (Mclip i w (flipCoord θ j)) (Mclip i w θ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun w _ => ?_
              rw [← Finset.mul_sum, Finset.sum_comm]
              simp_rw [← Finset.mul_sum]
              ring
          _ = (1 / 8) * ∑ θ : Fin d → Bool, ∑ w : W, pmfReal P.publicCoin w *
                ∑ i : Fin n, chiSqFin (Mclip i w (flipCoord θ j)) (Mclip i w θ) := by
              rw [Finset.sum_comm]
      have hmul := mul_le_mul_of_nonneg_left (h1.trans_eq h2) (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ d)
      linarith
    calc ∑ j : Fin d, (1 / (2 : ℝ) ^ d) *
          ∑ θ : Fin d → Bool, hellingerSqFin (LawHat θ) (LawHat (flipCoord θ j))
        ≤ ∑ j : Fin d, (1 / 8) * (1 / (2 : ℝ) ^ d) *
            ∑ θ : Fin d → Bool, ∑ w : W, pmfReal P.publicCoin w *
              ∑ i : Fin n, chiSqFin (Mclip i w (flipCoord θ j)) (Mclip i w θ) :=
          Finset.sum_le_sum fun j _ => havg_j j
      _ = (1 / 8) * (1 / (2 : ℝ) ^ d) *
            ∑ θ : Fin d → Bool, ∑ w : W, pmfReal P.publicCoin w *
              ∑ i : Fin n, ∑ j : Fin d, chiSqFin (Mclip i w (flipCoord θ j)) (Mclip i w θ) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun θ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ (1 / 8) * (1 / (2 : ℝ) ^ d) *
            ∑ _θ : Fin d → Bool, ∑ w : W, pmfReal P.publicCoin w *
              ∑ _i : Fin n, (32 * γ ^ 2 / (1 - 4 * γ ^ 2) ^ 2) * Real.log (Γ + 1) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun θ _ =>
            Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun i _ => lemma4_chi2_contraction hΓ_ge1 hγ0 hγ1 (qFun w)
                (fun y => pmfReal_nonneg _ _) (pmfReal_sum_one _)
                (fun z => μFun i w z) (fun z => (hClip.1 i w z).1)
                (fun z => (hClip.1 i w z).2.1) (fun z => (hClip.1 i w z).2.2) θ)
              (pmfReal_nonneg _ _)) (by positivity)
      _ = (1 / 8) * ((n : ℝ) * ((32 * γ ^ 2 / (1 - 4 * γ ^ 2) ^ 2) * Real.log (Γ + 1))) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          simp_rw [← Finset.sum_mul, pmfReal_sum_one, one_mul]
          have h2d : (Fintype.card (Fin d → Bool) : ℝ) = (2 : ℝ) ^ d := by simp
          rw [h2d]
          have h2dp : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
          field_simp [h2dp.ne']
      _ ≤ (1 / 8) * ((n : ℝ) * ((32 * γ ^ 2 / (1 - 4 * γ ^ 2) ^ 2) * L)) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hL_ge (by positivity)) hn_pos.le) (by norm_num)
      _ = (4 * (n : ℝ) * γ ^ 2 * L) / (1 - 4 * γ ^ 2) ^ 2 := by ring
  -- Step 2: TV ≤ 2 n δ + √(2 H²), Jensen over (j, θ)
  have htv_joint_avg :
      (1 / (d : ℝ)) * ∑ j : Fin d, (1 / (2 : ℝ) ^ d) *
        ∑ θ : Fin d → Bool,
          tvFin (paddedTranscriptLaw P γ θ) (paddedTranscriptLaw P γ (flipCoord θ j)) ≤
      2 * (n : ℝ) * δ + (2 * Real.sqrt 2 * γ / (1 - 4 * γ ^ 2)) * Real.sqrt ((n : ℝ) * L / (d : ℝ)) := by
    have htv_pt : ∀ (j : Fin d) (θ : Fin d → Bool),
        tvFin (paddedTranscriptLaw P γ θ) (paddedTranscriptLaw P γ (flipCoord θ j)) ≤
          2 * (n : ℝ) * δ + Real.sqrt (2 * hellingerSqFin (LawHat θ) (LawHat (flipCoord θ j))) := by
      intro j θ
      have hc1 : tvFin (paddedTranscriptLaw P γ θ) (LawHat θ) ≤ (n : ℝ) * δ :=
        hClip.2.2.2 (biasedProd γ θ) (fun z => (biasedProd_pos hγabs θ z).le) (biasedProd_sum_one γ θ)
      have hc2 : tvFin (paddedTranscriptLaw P γ (flipCoord θ j)) (LawHat (flipCoord θ j)) ≤ (n : ℝ) * δ :=
        hClip.2.2.2 (biasedProd γ (flipCoord θ j))
          (fun z => (biasedProd_pos hγabs (flipCoord θ j) z).le) (biasedProd_sum_one γ (flipCoord θ j))
      have hhell := DPTheory.tvFin_sq_le_two_mul_hellingerSqFin
        (hLawHat_nn θ) (hLawHat_sum θ) (hLawHat_nn (flipCoord θ j)) (hLawHat_sum (flipCoord θ j))
      have htv_hat : tvFin (LawHat θ) (LawHat (flipCoord θ j)) ≤
          Real.sqrt (2 * hellingerSqFin (LawHat θ) (LawHat (flipCoord θ j))) :=
        Real.le_sqrt_of_sq_le hhell
      have htri1 := tvFin_triangle (paddedTranscriptLaw P γ θ) (LawHat θ)
        (paddedTranscriptLaw P γ (flipCoord θ j))
      have htri2 := tvFin_triangle (LawHat θ) (LawHat (flipCoord θ j))
        (paddedTranscriptLaw P γ (flipCoord θ j))
      rw [tvFin_comm (LawHat (flipCoord θ j)) (paddedTranscriptLaw P γ (flipCoord θ j))] at htri2
      linarith
    have _ : Nonempty (Fin d × (Fin d → Bool)) := ⟨(⟨0, by omega⟩, fun _ => false)⟩
    have hjensen := avg_sqrt_le_sqrt_avg
      (fun jθ : Fin d × (Fin d → Bool) =>
        2 * hellingerSqFin (LawHat jθ.2) (LawHat (flipCoord jθ.2 jθ.1)))
      (fun jθ => mul_nonneg (by norm_num) (DPTheory.hellingerSqFin_nonneg _ _))
    have hcard_prod : (Fintype.card (Fin d × (Fin d → Bool)) : ℝ) = (d : ℝ) * (2 : ℝ) ^ d := by
      simp [Fintype.card_prod]
    rw [hcard_prod, Fintype.sum_prod_type, Fintype.sum_prod_type] at hjensen
    have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    have havg_eq : ∀ f : Fin d → (Fin d → Bool) → ℝ,
        (1 / ((d : ℝ) * (2 : ℝ) ^ d)) * ∑ j : Fin d, ∑ θ : Fin d → Bool, f j θ =
        (1 / (d : ℝ)) * ∑ j : Fin d, (1 / (2 : ℝ) ^ d) * ∑ θ : Fin d → Bool, f j θ := by
      intro f
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [havg_eq, havg_eq] at hjensen
    have hsqrt_le :
        Real.sqrt ((1 / (d : ℝ)) * ∑ j : Fin d, (1 / (2 : ℝ) ^ d) *
          ∑ θ : Fin d → Bool, 2 * hellingerSqFin (LawHat θ) (LawHat (flipCoord θ j))) ≤
        (2 * Real.sqrt 2 * γ / (1 - 4 * γ ^ 2)) * Real.sqrt ((n : ℝ) * L / (d : ℝ)) := by
      have hdenom_pos : 0 < 1 - 4 * γ ^ 2 := by nlinarith
      have hrad_le :
          (1 / (d : ℝ)) * ∑ j : Fin d, (1 / (2 : ℝ) ^ d) *
            ∑ θ : Fin d → Bool, 2 * hellingerSqFin (LawHat θ) (LawHat (flipCoord θ j)) ≤
          ((2 * Real.sqrt 2 * γ / (1 - 4 * γ ^ 2)) * Real.sqrt ((n : ℝ) * L / (d : ℝ))) ^ 2 := by
        have hsq_rhs :
            ((2 * Real.sqrt 2 * γ / (1 - 4 * γ ^ 2)) * Real.sqrt ((n : ℝ) * L / (d : ℝ))) ^ 2 =
              (2 / (d : ℝ)) * ((4 * (n : ℝ) * γ ^ 2 * L) / (1 - 4 * γ ^ 2) ^ 2) := by
          rw [mul_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
              Real.sq_sqrt (by positivity)]
          ring
        have hpull2 :
            (1 / (d : ℝ)) * ∑ j : Fin d, (1 / (2 : ℝ) ^ d) *
              ∑ θ : Fin d → Bool, 2 * hellingerSqFin (LawHat θ) (LawHat (flipCoord θ j)) =
            (2 / (d : ℝ)) * ∑ j : Fin d, (1 / (2 : ℝ) ^ d) *
              ∑ θ : Fin d → Bool, hellingerSqFin (LawHat θ) (LawHat (flipCoord θ j)) := by
          simp_rw [← Finset.mul_sum]
          ring
        rw [hsq_rhs, hpull2]
        exact mul_le_mul_of_nonneg_left hH_sum (by positivity)
      exact (Real.sqrt_le_sqrt hrad_le).trans_eq (Real.sqrt_sq (by positivity))
    calc (1 / (d : ℝ)) * ∑ j : Fin d, (1 / (2 : ℝ) ^ d) *
          ∑ θ : Fin d → Bool,
            tvFin (paddedTranscriptLaw P γ θ) (paddedTranscriptLaw P γ (flipCoord θ j))
        ≤ (1 / (d : ℝ)) * ∑ j : Fin d, (1 / (2 : ℝ) ^ d) *
            ∑ θ : Fin d → Bool,
              (2 * (n : ℝ) * δ + Real.sqrt (2 * hellingerSqFin (LawHat θ) (LawHat (flipCoord θ j)))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun θ _ => htv_pt j θ) (by positivity))
            (by positivity)
      _ = 2 * (n : ℝ) * δ +
            (1 / (d : ℝ)) * ∑ j : Fin d, (1 / (2 : ℝ) ^ d) *
              ∑ θ : Fin d → Bool, Real.sqrt (2 * hellingerSqFin (LawHat θ) (LawHat (flipCoord θ j))) := by
          have hconst : ∀ j : Fin d,
              (1 / (2 : ℝ) ^ d) * ∑ θ : Fin d → Bool,
                (2 * (n : ℝ) * δ + Real.sqrt (2 * hellingerSqFin (LawHat θ) (LawHat (flipCoord θ j)))) =
              2 * (n : ℝ) * δ + (1 / (2 : ℝ) ^ d) *
                ∑ θ : Fin d → Bool, Real.sqrt (2 * hellingerSqFin (LawHat θ) (LawHat (flipCoord θ j))) := by
            intro j
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
                Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_add]
            have hcancel : (1 / (2 : ℝ) ^ d) * ((2 : ℝ) ^ d * (2 * (n : ℝ) * δ)) = 2 * (n : ℝ) * δ := by
              field_simp [h2d_pos.ne']
            rw [hcancel]
          simp_rw [hconst, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_add]
          have hd_cancel : (1 / (d : ℝ)) * ((d : ℝ) * (2 * (n : ℝ) * δ)) = 2 * (n : ℝ) * δ := by
            field_simp [hd_pos.ne']
          rw [hd_cancel]
      _ ≤ 2 * (n : ℝ) * δ +
            (2 * Real.sqrt 2 * γ / (1 - 4 * γ ^ 2)) * Real.sqrt ((n : ℝ) * L / (d : ℝ)) := by
          linarith
  -- Step 3: Plug into Assouad's lower bound
  have hassouad := assouad_popMSE_avg_ge hd P coinA est hγ0 hγ1
  have h2nδ : 2 * (n : ℝ) * δ ≤ 1 / 4 := by
    have := mul_le_mul_of_nonneg_left hδ (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ))
    have hsimp : 2 * (n : ℝ) * (1 / (8 * (n : ℝ))) = 1 / 4 := by field_simp [hn_pos.ne']; ring
    linarith
  have hterm2 : (2 * Real.sqrt 2 * γ / (1 - 4 * γ ^ 2)) * Real.sqrt ((n : ℝ) * L / (d : ℝ)) ≤ 1 / 2 := by
    have hdenom : 4 / 5 ≤ 1 - 4 * γ ^ 2 := by linarith
    have hγ_le_rt : γ ≤ (1 / (5 * Real.sqrt 2)) * Real.sqrt ((d : ℝ) / ((n : ℝ) * L)) := min_le_right _ _
    have hprod_rt : Real.sqrt ((d : ℝ) / ((n : ℝ) * L)) * Real.sqrt ((n : ℝ) * L / (d : ℝ)) = 1 := by
      rw [← Real.sqrt_mul (by positivity)]
      have h1 : ((d : ℝ) / ((n : ℝ) * L)) * (((n : ℝ) * L) / (d : ℝ)) = 1 := by
        field_simp [hd_pos.ne', hn_pos.ne', hL_pos.ne']
      rw [h1, Real.sqrt_one]
    have hnum_le : 2 * Real.sqrt 2 * γ * Real.sqrt ((n : ℝ) * L / (d : ℝ)) ≤ 2 / 5 := by
      have hstep : 2 * Real.sqrt 2 * γ * Real.sqrt ((n : ℝ) * L / (d : ℝ)) ≤
          2 * Real.sqrt 2 * ((1 / (5 * Real.sqrt 2)) * Real.sqrt ((d : ℝ) / ((n : ℝ) * L))) *
            Real.sqrt ((n : ℝ) * L / (d : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγ_le_rt (by positivity))
          (Real.sqrt_nonneg _)
      have hsimp :
          2 * Real.sqrt 2 * ((1 / (5 * Real.sqrt 2)) * Real.sqrt ((d : ℝ) / ((n : ℝ) * L))) *
            Real.sqrt ((n : ℝ) * L / (d : ℝ)) = 2 / 5 := by
        calc 2 * Real.sqrt 2 * ((1 / (5 * Real.sqrt 2)) * Real.sqrt ((d : ℝ) / ((n : ℝ) * L))) *
              Real.sqrt ((n : ℝ) * L / (d : ℝ))
            = (2 * Real.sqrt 2 / (5 * Real.sqrt 2)) *
              (Real.sqrt ((d : ℝ) / ((n : ℝ) * L)) * Real.sqrt ((n : ℝ) * L / (d : ℝ))) := by ring
          _ = 2 / 5 := by rw [hprod_rt, mul_one]; field_simp [hs2_pos.ne']
      linarith
    calc (2 * Real.sqrt 2 * γ / (1 - 4 * γ ^ 2)) * Real.sqrt ((n : ℝ) * L / (d : ℝ))
        = (2 * Real.sqrt 2 * γ * Real.sqrt ((n : ℝ) * L / (d : ℝ))) / (1 - 4 * γ ^ 2) := by ring
      _ ≤ (2 / 5) / (4 / 5) := div_le_div₀ (by norm_num) hnum_le (by norm_num) hdenom
      _ = 1 / 2 := by norm_num
  have havg_ge : (1 / 2) * γ ^ 2 ≤ (1 / (2 : ℝ) ^ d) * ∑ θ : Fin d → Bool, popMSE P coinA est γ θ := by
    have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    have hsplit :
        (1 / (d : ℝ)) * ∑ j : Fin d, (1 / (2 : ℝ) ^ d) *
          ∑ θ : Fin d → Bool,
            (1 - tvFin (paddedTranscriptLaw P γ θ) (paddedTranscriptLaw P γ (flipCoord θ j))) =
        1 - (1 / (d : ℝ)) * ∑ j : Fin d, (1 / (2 : ℝ) ^ d) *
          ∑ θ : Fin d → Bool,
            tvFin (paddedTranscriptLaw P γ θ) (paddedTranscriptLaw P γ (flipCoord θ j)) := by
      have hinner : ∀ j : Fin d,
          (1 / (2 : ℝ) ^ d) * ∑ θ : Fin d → Bool,
            (1 - tvFin (paddedTranscriptLaw P γ θ) (paddedTranscriptLaw P γ (flipCoord θ j))) =
          1 - (1 / (2 : ℝ) ^ d) * ∑ θ : Fin d → Bool,
            tvFin (paddedTranscriptLaw P γ θ) (paddedTranscriptLaw P γ (flipCoord θ j)) := by
        intro j
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
            Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat,
            mul_sub]
        field_simp [h2d_pos.ne']
      simp_rw [hinner, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, mul_sub]
      field_simp [hd_pos.ne']
    have hge_q : 1 / 4 ≤ (1 / (d : ℝ)) * ∑ j : Fin d, (1 / (2 : ℝ) ^ d) *
        ∑ θ : Fin d → Bool,
          (1 - tvFin (paddedTranscriptLaw P γ θ) (paddedTranscriptLaw P γ (flipCoord θ j))) := by
      linarith
    have hrew :
        (2 * γ ^ 2 / (d : ℝ)) * ∑ j : Fin d, (1 / (2 : ℝ) ^ d) *
          ∑ θ : Fin d → Bool,
            (1 - tvFin (paddedTranscriptLaw P γ θ) (paddedTranscriptLaw P γ (flipCoord θ j))) =
        2 * γ ^ 2 * ((1 / (d : ℝ)) * ∑ j : Fin d, (1 / (2 : ℝ) ^ d) *
          ∑ θ : Fin d → Bool,
            (1 - tvFin (paddedTranscriptLaw P γ θ) (paddedTranscriptLaw P γ (flipCoord θ j)))) := by
      ring
    nlinarith [sq_nonneg γ]
  -- Evaluate (1/2) * γ^2 = min (1/40) (d / (100 * n * L))
  have hhalf_sq : (1 / 2) * γ ^ 2 = min (1 / 40) ((d : ℝ) / (100 * (n : ℝ) * L)) := by
    have hsq_min : γ ^ 2 = min ((1 / (2 * Real.sqrt 5)) ^ 2)
        (((1 / (5 * Real.sqrt 2)) * Real.sqrt ((d : ℝ) / ((n : ℝ) * L))) ^ 2) := by
      dsimp only [γ]
      have ha_nn : 0 ≤ 1 / (2 * Real.sqrt 5) := by positivity
      have hb_nn : 0 ≤ (1 / (5 * Real.sqrt 2)) * Real.sqrt ((d : ℝ) / ((n : ℝ) * L)) := by positivity
      rcases le_total (1 / (2 * Real.sqrt 5))
          ((1 / (5 * Real.sqrt 2)) * Real.sqrt ((d : ℝ) / ((n : ℝ) * L))) with hle | hle
      · rw [min_eq_left hle, min_eq_left (sq_le_sq' (by linarith) hle)]
      · rw [min_eq_right hle, min_eq_right (sq_le_sq' (by linarith) hle)]
    rw [hsq_min, mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    congr 1
    · rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]; norm_num
    · rw [mul_pow, div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
          Real.sq_sqrt (by positivity)]
      calc (1 / 2 : ℝ) * (1 / (5 ^ 2 * 2) * ((d : ℝ) / ((n : ℝ) * L)))
          = (1 / 100 : ℝ) * ((d : ℝ) / ((n : ℝ) * L)) := by ring
        _ = (d : ℝ) / (100 * (n : ℝ) * L) := by
            rw [one_div_mul_eq_div, div_div]; congr 1; ring
  have hcard_eq : (Fintype.card (Fin d → Bool) : ℝ) = (2 : ℝ) ^ d := by simp
  have havg' : min (1 / 40) ((d : ℝ) / (100 * (n : ℝ) * L)) ≤
      (1 / (Fintype.card (Fin d → Bool) : ℝ)) * ∑ θ : Fin d → Bool, popMSE P coinA est γ θ := by
    rw [hcard_eq, ← hhalf_sq]
    exact havg_ge
  obtain ⟨θ, hθ⟩ := exists_ge_of_avg_ge havg'
  exact ⟨γ, hγ0, hγ1, θ, hθ⟩

/-- **Theorem A.1 Part 1 (`thm:vecmean-sharp`, sharper `L = log (Γ + 1)` variant, TeX 359–360)**:
Population MSE lower bound using the exact domination logarithm `L := log (exp ε * choose (n * k) k + 1)`
(strictly sharper than `ε + k * log (e * n)` in the linear branch). -/
theorem thm_A1_sharpened_pop_mse_logGamma
    {W M ΩA : Type*} [Fintype W] [Fintype M] [DecidableEq M] [Fintype ΩA]
    {n k d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) (hk : 1 ≤ k)
    (P : ShuffleProtocol (Fin d → Bool) W M n k)
    (coinA : PMF ΩA) (est : W → BoundedMultiset M (n * k) → ΩA → (Fin d → ℝ))
    {ε δ : ℝ} (hDP : P.IsShuffleDP ε δ) (hδ : δ ≤ 1 / (8 * (n : ℝ))) :
    let L := Real.log (Real.exp ε * (Nat.choose (n * k) k : ℝ) + 1)
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 / 2 ∧ ∃ θ : Fin d → Bool,
      min (1 / 40) ((d : ℝ) / (100 * (n : ℝ) * L)) ≤ popMSE P coinA est γ θ :=
  thm_A1_sharpened_pop_mse_of_log_le hn hd hk P coinA est hDP hδ le_rfl

/-- **Theorem A.1 Part 1 (`thm:vecmean-sharp`, Eq. `eq:pop-mse-sharp`)**:
Population MSE lower bound with `> 5×` sharpened linear `d / (n * L)` coefficient (`512/100 = 5.12×`)
via exact Taylor bound (`log (Γ + 1) < L`) and symmetric Hellinger-to-`χ²` contraction
(note: in the saturated regime, `thm_1_biased_vector_mean_mse`'s cap `1 / 32` is strictly larger
than `1 / 40`, so taking the maximum of both theorems yields the strictly best constant everywhere;
see also `thm_A1_sharpened_pop_mse_logGamma` for the sharper `L = log (Γ + 1)` variant and
`thm_A1_sharpened_pop_mse_arbitrary_analyzer` for arbitrary probability-measure analyzers without
`[Fintype ΩA]`):
`∃ γ ∈ (0, 1/2), ∃ θ, popMSE P coinA est γ θ ≥ min (1 / 40) (d / (100 * n * L))`. -/
theorem thm_A1_sharpened_pop_mse
    {W M ΩA : Type*} [Fintype W] [Fintype M] [DecidableEq M] [Fintype ΩA]
    {n k d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) (hk : 1 ≤ k)
    (P : ShuffleProtocol (Fin d → Bool) W M n k)
    (coinA : PMF ΩA) (est : W → BoundedMultiset M (n * k) → ΩA → (Fin d → ℝ))
    {ε δ : ℝ} (hDP : P.IsShuffleDP ε δ) (hδ : δ ≤ 1 / (8 * (n : ℝ))) :
    let L := ε + (k : ℝ) * Real.log (Real.exp 1 * (n : ℝ))
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 / 2 ∧ ∃ θ : Fin d → Bool,
      min (1 / 40) ((d : ℝ) / (100 * (n : ℝ) * L)) ≤ popMSE P coinA est γ θ :=
  thm_A1_sharpened_pop_mse_of_log_le hn hd hk P coinA est hDP hδ
    (log_gamma_add_one_lt_L hn hk hDP.2.1).le

/-- Exact sampling variance of the empirical mean `x̄ = (1/n) ∑ x_i` under `D ~ π_θ^n`:
`E[‖x̄ - μ(θ)‖₂²] = (1 - 4 γ²) / n ≤ 1 / n`. -/
theorem empMean_variance_eq {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) {γ : ℝ} (θ : Fin d → Bool) :
    ∑ D : Fin n → (Fin d → Bool), (∏ i : Fin n, biasedProd γ θ (D i)) *
      sqL2Dist d (empMean d n D) (popMean d γ θ) = (1 - 4 * γ ^ 2) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  let Δ : (Fin d → Bool) → Fin d → ℝ := fun z j => embedHypercube d z j - popMean d γ θ j
  have hΔ_mean : ∀ j : Fin d, ∑ z : Fin d → Bool, biasedProd γ θ z * Δ z j = 0 := by
    intro j
    simp only [Δ, mul_sub, Finset.sum_sub_distrib, popMean_eq_expectation, ← Finset.sum_mul,
      biasedProd_sum_one, one_mul, sub_self]
  have hΔ_var : ∀ j : Fin d, ∑ z : Fin d → Bool, biasedProd γ θ z * (Δ z j) ^ 2 =
      (1 - 4 * γ ^ 2) / (d : ℝ) := by
    intro j
    have hpt : ∀ z : Fin d → Bool, (Δ z j) ^ 2 =
        1 / (d : ℝ) - 2 * popMean d γ θ j * embedHypercube d z j + (popMean d γ θ j) ^ 2 := by
      intro z
      have hsq : (embedHypercube d z j) ^ 2 = 1 / (d : ℝ) := by
        unfold embedHypercube DPTheory.signBool
        rw [div_pow, Real.sq_sqrt hd_pos.le]
        cases z j <;> norm_num
      simp only [Δ]
      nlinarith
    have hpop_sq : (popMean d γ θ j) ^ 2 = 4 * γ ^ 2 / (d : ℝ) := by
      unfold popMean DPTheory.signBool
      rw [div_pow, Real.sq_sqrt hd_pos.le]
      cases θ j <;> simp <;> ring
    have hrew : ∀ z : Fin d → Bool, biasedProd γ θ z * (Δ z j) ^ 2 =
        biasedProd γ θ z * (1 / (d : ℝ) + (popMean d γ θ j) ^ 2) -
        2 * popMean d γ θ j * (biasedProd γ θ z * embedHypercube d z j) := by
      intro z; rw [hpt z]; ring
    simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      biasedProd_sum_one, one_mul, popMean_eq_expectation]
    have hsimp : 1 / (d : ℝ) + popMean d γ θ j ^ 2 - 2 * popMean d γ θ j * popMean d γ θ j =
        1 / (d : ℝ) - popMean d γ θ j ^ 2 := by ring
    rw [hsimp, hpop_sq]
    ring
  -- Pairwise expectation over D ~ π_θ^n
  have hcross : ∀ (j : Fin d) (i₁ i₂ : Fin n),
      ∑ D : Fin n → (Fin d → Bool), (∏ i : Fin n, biasedProd γ θ (D i)) * (Δ (D i₁) j * Δ (D i₂) j) =
        if i₁ = i₂ then (1 - 4 * γ ^ 2) / (d : ℝ) else 0 := by
    intro j i₁ i₂
    by_cases heq : i₁ = i₂
    · subst heq
      simp only [↓reduceIte]
      have h1 := sum_prod_eval (fun _ : Fin n => biasedProd γ θ)
        (fun _ => biasedProd_sum_one γ θ) i₁ (fun z => Δ z j * Δ z j)
      rw [h1]
      simpa [sq] using hΔ_var j
    · simp only [heq, ↓reduceIte]
      let q : Fin n → (Fin d → Bool) → ℝ := fun i z =>
        if i = i₁ then biasedProd γ θ z * Δ z j
        else if i = i₂ then biasedProd γ θ z * Δ z j
        else biasedProd γ θ z
      have hprod : ∀ D : Fin n → (Fin d → Bool),
          (∏ i : Fin n, biasedProd γ θ (D i)) * (Δ (D i₁) j * Δ (D i₂) j) =
            ∏ i : Fin n, q i (D i) := by
        intro D
        have hi₂_mem : i₂ ∈ Finset.univ.erase i₁ := Finset.mem_erase.mpr ⟨Ne.symm heq, Finset.mem_univ _⟩
        rw [← Finset.mul_prod_erase Finset.univ (fun i => biasedProd γ θ (D i)) (Finset.mem_univ i₁),
            ← Finset.mul_prod_erase (Finset.univ.erase i₁) (fun i => biasedProd γ θ (D i)) hi₂_mem,
            ← Finset.mul_prod_erase Finset.univ (fun i => q i (D i)) (Finset.mem_univ i₁),
            ← Finset.mul_prod_erase (Finset.univ.erase i₁) (fun i => q i (D i)) hi₂_mem]
        have hrest : ∏ i ∈ (Finset.univ.erase i₁).erase i₂, q i (D i) =
            ∏ i ∈ (Finset.univ.erase i₁).erase i₂, biasedProd γ θ (D i) := by
          refine Finset.prod_congr rfl fun i hi => ?_
          have hne2 : i ≠ i₂ := (Finset.mem_erase.mp hi).1
          have hne1 : i ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          simp [q, hne1, hne2]
        rw [hrest]
        simp only [q, ↓reduceIte, Ne.symm heq]
        ring
      simp_rw [hprod]
      rw [← Fintype.prod_sum q]
      exact Finset.prod_eq_zero (Finset.mem_univ i₁) (by simp [q, hΔ_mean j])
  -- Expand sqL2Dist and sum over coordinates
  have hcoord : ∀ j : Fin d,
      ∑ D : Fin n → (Fin d → Bool), (∏ i : Fin n, biasedProd γ θ (D i)) *
        (empMean d n D j - popMean d γ θ j) ^ 2 = (1 - 4 * γ ^ 2) / ((n : ℝ) * (d : ℝ)) := by
    intro j
    have hdiff : ∀ D : Fin n → (Fin d → Bool),
        (empMean d n D j - popMean d γ θ j) ^ 2 =
          (1 / (n : ℝ) ^ 2) * ∑ i₁ : Fin n, ∑ i₂ : Fin n, Δ (D i₁) j * Δ (D i₂) j := by
      intro D
      have h1 : empMean d n D j - popMean d γ θ j = (1 / (n : ℝ)) * ∑ i : Fin n, Δ (D i) j := by
        unfold empMean Δ
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_sub]
        have hcancel : (1 / (n : ℝ)) * ((n : ℝ) * popMean d γ θ j) = popMean d γ θ j := by
          field_simp [hn_pos.ne']
        rw [hcancel]
      rw [h1, mul_pow, one_div_pow, sq (∑ i : Fin n, Δ (D i) j), Finset.sum_mul_sum]
    simp_rw [hdiff]
    calc ∑ D : Fin n → (Fin d → Bool), (∏ i : Fin n, biasedProd γ θ (D i)) *
          ((1 / (n : ℝ) ^ 2) * ∑ i₁ : Fin n, ∑ i₂ : Fin n, Δ (D i₁) j * Δ (D i₂) j)
        = (1 / (n : ℝ) ^ 2) * ∑ i₁ : Fin n, ∑ i₂ : Fin n,
            ∑ D : Fin n → (Fin d → Bool), (∏ i : Fin n, biasedProd γ θ (D i)) *
              (Δ (D i₁) j * Δ (D i₂) j) := by
          have hpull : ∀ D : Fin n → (Fin d → Bool),
              (∏ i : Fin n, biasedProd γ θ (D i)) *
                ((1 / (n : ℝ) ^ 2) * ∑ i₁ : Fin n, ∑ i₂ : Fin n, Δ (D i₁) j * Δ (D i₂) j) =
              (1 / (n : ℝ) ^ 2) * ∑ i₁ : Fin n, ∑ i₂ : Fin n,
                (∏ i : Fin n, biasedProd γ θ (D i)) * (Δ (D i₁) j * Δ (D i₂) j) := by
            intro D
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i₁ _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i₂ _ => by ring
          simp_rw [hpull]
          rw [← Finset.mul_sum]
          congr 1
          calc ∑ D : Fin n → (Fin d → Bool), ∑ i₁ : Fin n, ∑ i₂ : Fin n,
                (∏ i : Fin n, biasedProd γ θ (D i)) * (Δ (D i₁) j * Δ (D i₂) j)
              = ∑ i₁ : Fin n, ∑ D : Fin n → (Fin d → Bool), ∑ i₂ : Fin n,
                  (∏ i : Fin n, biasedProd γ θ (D i)) * (Δ (D i₁) j * Δ (D i₂) j) := Finset.sum_comm
            _ = ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ D : Fin n → (Fin d → Bool),
                  (∏ i : Fin n, biasedProd γ θ (D i)) * (Δ (D i₁) j * Δ (D i₂) j) :=
                Finset.sum_congr rfl fun i₁ _ => Finset.sum_comm
      _ = (1 / (n : ℝ) ^ 2) * ∑ i₁ : Fin n, ∑ i₂ : Fin n,
            if i₁ = i₂ then (1 - 4 * γ ^ 2) / (d : ℝ) else 0 := by
          congr 1
          refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ => hcross j i₁ i₂
      _ = (1 / (n : ℝ) ^ 2) * ((n : ℝ) * ((1 - 4 * γ ^ 2) / (d : ℝ))) := by
          congr 1
          have hdiag : ∀ i₁ : Fin n,
              (∑ i₂ : Fin n, if i₁ = i₂ then (1 - 4 * γ ^ 2) / (d : ℝ) else 0) =
                (1 - 4 * γ ^ 2) / (d : ℝ) := fun i₁ => by simp
          simp_rw [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (1 - 4 * γ ^ 2) / ((n : ℝ) * (d : ℝ)) := by field_simp [hn_pos.ne']
  unfold sqL2Dist
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hd_pos.ne', hn_pos.ne']

/-- Finite weighted `L²`-Minkowski reverse triangle inequality on `ℝ^d`:
`√(∑ w t * ‖A t - c‖²) ≤ √(∑ w t * ‖A t - B t‖²) + √(∑ w t * ‖B t - c‖²)`. -/
theorem l2_minkowski_weighted {ι : Type*} [Fintype ι] {d : ℕ}
    (w : ι → ℝ) (hw : ∀ t, 0 ≤ w t)
    (A B : ι → Fin d → ℝ) (c : Fin d → ℝ) :
    Real.sqrt (∑ t : ι, w t * sqL2Dist d (A t) c) ≤
      Real.sqrt (∑ t : ι, w t * sqL2Dist d (A t) (B t)) +
      Real.sqrt (∑ t : ι, w t * sqL2Dist d (B t) c) := by
  set U := ∑ t : ι, w t * sqL2Dist d (A t) (B t)
  set V := ∑ t : ι, w t * sqL2Dist d (B t) c
  set Wval := ∑ t : ι, w t * sqL2Dist d (A t) c
  have hU_nn : 0 ≤ U := Finset.sum_nonneg fun t _ =>
    mul_nonneg (hw t) (Finset.sum_nonneg fun j _ => sq_nonneg _)
  have hV_nn : 0 ≤ V := Finset.sum_nonneg fun t _ =>
    mul_nonneg (hw t) (Finset.sum_nonneg fun j _ => sq_nonneg _)
  have hW_nn : 0 ≤ Wval := Finset.sum_nonneg fun t _ =>
    mul_nonneg (hw t) (Finset.sum_nonneg fun j _ => sq_nonneg _)
  have hdecomp : Wval = U + V +
      2 * ∑ tj : ι × Fin d,
        (Real.sqrt (w tj.1) * (A tj.1 tj.2 - B tj.1 tj.2)) *
        (Real.sqrt (w tj.1) * (B tj.1 tj.2 - c tj.2)) := by
    rw [Fintype.sum_prod_type]
    have hpt : ∀ t : ι, w t * sqL2Dist d (A t) c =
        w t * sqL2Dist d (A t) (B t) + w t * sqL2Dist d (B t) c +
        2 * ∑ j : Fin d, (Real.sqrt (w t) * (A t j - B t j)) * (Real.sqrt (w t) * (B t j - c j)) := by
      intro t
      unfold sqL2Dist
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsq : Real.sqrt (w t) * Real.sqrt (w t) = w t := Real.mul_self_sqrt (hw t)
      have h1 : (Real.sqrt (w t) * (A t j - B t j)) * (Real.sqrt (w t) * (B t j - c j)) =
          w t * ((A t j - B t j) * (B t j - c j)) := by
        calc (Real.sqrt (w t) * (A t j - B t j)) * (Real.sqrt (w t) * (B t j - c j))
            = (Real.sqrt (w t) * Real.sqrt (w t)) * ((A t j - B t j) * (B t j - c j)) := by ring
          _ = w t * ((A t j - B t j) * (B t j - c j)) := by rw [hsq]
      rw [h1]; ring
    calc Wval = ∑ t : ι, (w t * sqL2Dist d (A t) (B t) + w t * sqL2Dist d (B t) c +
            2 * ∑ j : Fin d, (Real.sqrt (w t) * (A t j - B t j)) * (Real.sqrt (w t) * (B t j - c j))) :=
          Finset.sum_congr rfl fun t _ => hpt t
      _ = U + V + 2 * ∑ t : ι, ∑ j : Fin d,
            (Real.sqrt (w t) * (A t j - B t j)) * (Real.sqrt (w t) * (B t j - c j)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × Fin d))
    (fun tj => Real.sqrt (w tj.1) * (A tj.1 tj.2 - B tj.1 tj.2))
    (fun tj => Real.sqrt (w tj.1) * (B tj.1 tj.2 - c tj.2))
  have hcs_U : ∑ tj : ι × Fin d, (Real.sqrt (w tj.1) * (A tj.1 tj.2 - B tj.1 tj.2)) ^ 2 = U := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ => ?_
    unfold sqL2Dist
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, Real.sq_sqrt (hw t)]
  have hcs_V : ∑ tj : ι × Fin d, (Real.sqrt (w tj.1) * (B tj.1 tj.2 - c tj.2)) ^ 2 = V := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ => ?_
    unfold sqL2Dist
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, Real.sq_sqrt (hw t)]
  rw [hcs_U, hcs_V] at hcs
  have hcross_le : ∑ tj : ι × Fin d,
      (Real.sqrt (w tj.1) * (A tj.1 tj.2 - B tj.1 tj.2)) *
      (Real.sqrt (w tj.1) * (B tj.1 tj.2 - c tj.2)) ≤ Real.sqrt U * Real.sqrt V := by
    rw [← Real.sqrt_mul hU_nn]
    exact (le_abs_self _).trans (Real.abs_le_sqrt hcs)
  have hsq_le : Wval ≤ (Real.sqrt U + Real.sqrt V) ^ 2 := by
    have h1 : (Real.sqrt U + Real.sqrt V) ^ 2 = U + V + 2 * (Real.sqrt U * Real.sqrt V) := by
      have hu := Real.sq_sqrt hU_nn
      have hv := Real.sq_sqrt hV_nn
      nlinarith
    linarith
  exact (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (by positivity))

/-- Shared parameterized proof for Theorem A.1 Part 2 (`thm:vecmean-sharp`, Eqs. `eq:emp-minkowski`
& `eq:emp-mse`) holding for any `L ≥ log (Γ + 1)`. -/
private theorem thm_A1_sharpened_emp_mse_of_log_le
    {W M ΩA : Type*} [Fintype W] [Fintype M] [DecidableEq M] [Fintype ΩA]
    {n k d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) (hk : 1 ≤ k)
    (P : ShuffleProtocol (Fin d → Bool) W M n k)
    (coinA : PMF ΩA) (est : W → BoundedMultiset M (n * k) → ΩA → (Fin d → ℝ))
    {ε δ L : ℝ} (hDP : P.IsShuffleDP ε δ) (hδ : δ ≤ 1 / (8 * (n : ℝ)))
    (hL_ge : Real.log (Real.exp ε * (Nat.choose (n * k) k : ℝ) + 1) ≤ L) :
    let Pval := min (1 / 40) ((d : ℝ) / (100 * (n : ℝ) * L))
    (∃ D : Fin n → (Fin d → Bool),
      Real.sqrt Pval - 1 / Real.sqrt (n : ℝ) ≤ Real.sqrt (empMSE P coinA est D)) ∧
    (160 ≤ n → 400 * L ≤ (d : ℝ) →
      ∃ D : Fin n → (Fin d → Bool),
        min (1 / 160) ((d : ℝ) / (400 * (n : ℝ) * L)) ≤ empMSE P coinA est D) := by
  intro Pval
  obtain ⟨γ, hγ0, hγ1, θ, hpop⟩ := thm_A1_sharpened_pop_mse_of_log_le hn hd hk P coinA est hDP hδ hL_ge
  have hγabs : |γ| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, hγ1.le⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Apply L²-Minkowski over the joint space ι := (Fin n → (Fin d → Bool)) × (W × BoundedMultiset M (n*k)) × ΩA
  let ι := (Fin n → (Fin d → Bool)) × (W × BoundedMultiset M (n * k)) × ΩA
  let wt : ι → ℝ := fun t =>
    (∏ i : Fin n, biasedProd γ θ (t.1 i)) * pmfReal (P.shuffleViewPMF t.1) t.2.1 * pmfReal coinA t.2.2
  have hwt_nn : ∀ t : ι, 0 ≤ wt t := fun t =>
    mul_nonneg (mul_nonneg (Finset.prod_nonneg fun i _ => biasedProd_nonneg hγabs θ (t.1 i))
      (pmfReal_nonneg _ _)) (pmfReal_nonneg _ _)
  let Avec : ι → Fin d → ℝ := fun t => est t.2.1.1 t.2.1.2 t.2.2
  let Bvec : ι → Fin d → ℝ := fun t => empMean d n t.1
  have hmink := l2_minkowski_weighted wt hwt_nn Avec Bvec (popMean d γ θ)
  have hU_eq : ∑ t : ι, wt t * sqL2Dist d (Avec t) (Bvec t) =
      ∑ D : Fin n → (Fin d → Bool), (∏ i : Fin n, biasedProd γ θ (D i)) * empMSE P coinA est D := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun D _ => ?_
    unfold empMSE estMSEAt
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun wh _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ω _ => by simp only [wt, Avec, Bvec]; ring
  have hW_eq : ∑ t : ι, wt t * sqL2Dist d (Avec t) (popMean d γ θ) =
      popMSE P coinA est γ θ := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun D _ => ?_
    unfold estMSEAt
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun wh _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ω _ => by simp only [wt, Avec]; ring
  have hV_eq : ∑ t : ι, wt t * sqL2Dist d (Bvec t) (popMean d γ θ) =
      (1 - 4 * γ ^ 2) / (n : ℝ) := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ D : Fin n → (Fin d → Bool),
        (∑ p : (W × BoundedMultiset M (n * k)) × ΩA, wt (D, p) * sqL2Dist d (Bvec (D, p)) (popMean d γ θ)) =
          (∏ i : Fin n, biasedProd γ θ (D i)) * sqL2Dist d (empMean d n D) (popMean d γ θ) := by
      intro D
      rw [Fintype.sum_prod_type]
      have h1 : ∀ wh : W × BoundedMultiset M (n * k),
          ∑ ω : ΩA, wt (D, wh, ω) * sqL2Dist d (Bvec (D, wh, ω)) (popMean d γ θ) =
            ((∏ i : Fin n, biasedProd γ θ (D i)) * sqL2Dist d (empMean d n D) (popMean d γ θ)) *
              pmfReal (P.shuffleViewPMF D) wh := by
        intro wh
        have h2 : ∀ ω : ΩA, wt (D, wh, ω) * sqL2Dist d (Bvec (D, wh, ω)) (popMean d γ θ) =
            (((∏ i : Fin n, biasedProd γ θ (D i)) * sqL2Dist d (empMean d n D) (popMean d γ θ)) *
              pmfReal (P.shuffleViewPMF D) wh) * pmfReal coinA ω := fun ω => by
          simp only [wt, Bvec]; ring
        simp_rw [h2, ← Finset.mul_sum, pmfReal_sum_one, mul_one]
      simp_rw [h1, ← Finset.mul_sum, pmfReal_sum_one, mul_one]
    simp_rw [hinner]
    exact empMean_variance_eq (by omega) hd θ
  rw [hU_eq, hW_eq, hV_eq] at hmink
  have hV_le : Real.sqrt ((1 - 4 * γ ^ 2) / (n : ℝ)) ≤ 1 / Real.sqrt (n : ℝ) := by
    have h1 : (1 - 4 * γ ^ 2) / (n : ℝ) ≤ 1 / (n : ℝ) :=
      div_le_div_of_nonneg_right (by nlinarith) hn_pos.le
    calc Real.sqrt ((1 - 4 * γ ^ 2) / (n : ℝ))
        ≤ Real.sqrt (1 / (n : ℝ)) := Real.sqrt_le_sqrt h1
      _ = 1 / Real.sqrt (n : ℝ) := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  have havg_sqrt : Real.sqrt Pval - 1 / Real.sqrt (n : ℝ) ≤
      Real.sqrt (∑ D : Fin n → (Fin d → Bool),
        (∏ i : Fin n, biasedProd γ θ (D i)) * empMSE P coinA est D) := by
    have h1 : Real.sqrt Pval ≤ Real.sqrt (popMSE P coinA est γ θ) := Real.sqrt_le_sqrt hpop
    linarith
  -- Weighted averaging pigeonhole over D ~ π_θ^n: some D attains empMSE ≥ E[empMSE]
  have hex_D : ∃ D : Fin n → (Fin d → Bool),
      ∑ D' : Fin n → (Fin d → Bool),
        (∏ i : Fin n, biasedProd γ θ (D' i)) * empMSE P coinA est D' ≤ empMSE P coinA est D := by
    by_contra h
    push Not at h
    have hsum1 : ∑ D : Fin n → (Fin d → Bool), ∏ i : Fin n, biasedProd γ θ (D i) = 1 := by
      rw [← Fintype.prod_sum (fun _ : Fin n => biasedProd γ θ)]
      exact Finset.prod_eq_one fun _ _ => biasedProd_sum_one γ θ
    have hlt : ∑ D : Fin n → (Fin d → Bool),
          (∏ i : Fin n, biasedProd γ θ (D i)) * empMSE P coinA est D <
        ∑ D : Fin n → (Fin d → Bool),
          (∏ i : Fin n, biasedProd γ θ (D i)) *
            (∑ D' : Fin n → (Fin d → Bool),
              (∏ i : Fin n, biasedProd γ θ (D' i)) * empMSE P coinA est D') := by
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun D _ => ?_
      have hposD : 0 < ∏ i : Fin n, biasedProd γ θ (D i) :=
        Finset.prod_pos fun i _ => biasedProd_pos (abs_lt.mpr ⟨by linarith, hγ1⟩) θ (D i)
      exact mul_lt_mul_of_pos_left (h D) hposD
    rw [← Finset.sum_mul, hsum1, one_mul] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨D₀, hD₀⟩ := hex_D
  have hpart1 : Real.sqrt Pval - 1 / Real.sqrt (n : ℝ) ≤ Real.sqrt (empMSE P coinA est D₀) :=
    havg_sqrt.trans (Real.sqrt_le_sqrt hD₀)
  refine ⟨⟨D₀, hpart1⟩, ?_⟩
  intro hn160 hd400
  have hL_pos : 0 < L := by
    have hch : (2 : ℝ) ≤ (Nat.choose (n * k) k : ℝ) := by
      have h1 : n ^ k ≤ Nat.choose (n * k) k := pow_le_choose_nk_k n k
      have h2 : 2 ≤ n ^ k := by
        calc 2 ≤ n := hn
          _ = n ^ 1 := (pow_one n).symm
          _ ≤ n ^ k := Nat.pow_le_pow_right (by omega) hk
      exact_mod_cast (h2.trans h1)
    have he1 : 1 ≤ Real.exp ε := Real.one_le_exp hDP.2.1
    exact lt_of_lt_of_le (Real.log_pos (by nlinarith)) hL_ge
  have hP_ge_4n : 4 / (n : ℝ) ≤ Pval := by
    refine le_min ?_ ?_
    · have hn160' : (160 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn160
      rw [div_le_iff₀ hn_pos]; linarith
    · rw [div_le_div_iff₀ hn_pos (by positivity)]
      nlinarith
  have hrt_4n : 2 / Real.sqrt (n : ℝ) ≤ Real.sqrt Pval := by
    have h1 : Real.sqrt (4 / (n : ℝ)) ≤ Real.sqrt Pval := Real.sqrt_le_sqrt hP_ge_4n
    have h2 : Real.sqrt (4 / (n : ℝ)) = 2 / Real.sqrt (n : ℝ) := by
      rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 4)]
      have : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [this]
    linarith
  have hhalf_rt : (1 / 2) * Real.sqrt Pval ≤ Real.sqrt (empMSE P coinA est D₀) := by
    have h2eq : 2 / Real.sqrt (n : ℝ) = 2 * (1 / Real.sqrt (n : ℝ)) := by ring
    linarith
  have hP_nn : 0 ≤ Pval := le_min (by norm_num) (by positivity)
  have hemp_nn : 0 ≤ empMSE P coinA est D₀ := by
    unfold empMSE estMSEAt
    exact Finset.sum_nonneg fun wh _ => mul_nonneg (pmfReal_nonneg _ _)
      (Finset.sum_nonneg fun ω _ => mul_nonneg (pmfReal_nonneg _ _)
        (Finset.sum_nonneg fun j _ => sq_nonneg _))
  have hsq : ((1 / 2) * Real.sqrt Pval) ^ 2 ≤ (Real.sqrt (empMSE P coinA est D₀)) ^ 2 :=
    sq_le_sq' (by linarith [Real.sqrt_nonneg Pval, Real.sqrt_nonneg (empMSE P coinA est D₀)]) hhalf_rt
  rw [mul_pow, Real.sq_sqrt hP_nn, Real.sq_sqrt hemp_nn] at hsq
  have hquarter : (1 / 4) * Pval = min (1 / 160) ((d : ℝ) / (400 * (n : ℝ) * L)) := by
    dsimp only [Pval]
    rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    congr 1
    · norm_num
    · rw [one_div_mul_eq_div, div_div]; congr 1; ring
  refine ⟨D₀, ?_⟩
  linarith [hquarter, show (1 / 2 : ℝ) ^ 2 * Pval = (1 / 4) * Pval by ring]

/-- **Theorem A.1 Part 2 (`thm:vecmean-sharp`, sharper `L = log (Γ + 1)` variant, TeX 359–360)**:
Empirical MSE lower bound using `L := log (exp ε * choose (n * k) k + 1)`. -/
theorem thm_A1_sharpened_emp_mse_logGamma
    {W M ΩA : Type*} [Fintype W] [Fintype M] [DecidableEq M] [Fintype ΩA]
    {n k d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) (hk : 1 ≤ k)
    (P : ShuffleProtocol (Fin d → Bool) W M n k)
    (coinA : PMF ΩA) (est : W → BoundedMultiset M (n * k) → ΩA → (Fin d → ℝ))
    {ε δ : ℝ} (hDP : P.IsShuffleDP ε δ) (hδ : δ ≤ 1 / (8 * (n : ℝ))) :
    let L := Real.log (Real.exp ε * (Nat.choose (n * k) k : ℝ) + 1)
    let Pval := min (1 / 40) ((d : ℝ) / (100 * (n : ℝ) * L))
    (∃ D : Fin n → (Fin d → Bool),
      Real.sqrt Pval - 1 / Real.sqrt (n : ℝ) ≤ Real.sqrt (empMSE P coinA est D)) ∧
    (160 ≤ n → 400 * L ≤ (d : ℝ) →
      ∃ D : Fin n → (Fin d → Bool),
        min (1 / 160) ((d : ℝ) / (400 * (n : ℝ) * L)) ≤ empMSE P coinA est D) :=
  thm_A1_sharpened_emp_mse_of_log_le hn hd hk P coinA est hDP hδ le_rfl

/-- **Theorem A.1 Part 2 (`thm:vecmean-sharp`, Eqs. `eq:emp-minkowski` & `eq:emp-mse`)**:
Empirical MSE lower bound via `L²`-Minkowski reduction from population MSE for a finite-seed
randomized analyzer (`[Fintype ΩA]`; see `thm_A1_sharpened_emp_mse_logGamma` for the `log (Γ + 1)`
variant and `thm_A1_sharpened_emp_mse_arbitrary_analyzer` for arbitrary probability-measure
analyzers without `[Fintype ΩA]`):
1. There exists a deterministic dataset `D : Fin n → (Fin d → Bool)` such that
   `√(empMSE P coinA est D) ≥ √(min (1/40) (d / (100 * n * L))) - 1 / √n`.
2. Whenever `n ≥ 160` and `(d : ℝ) ≥ 400 * L`:
   `∃ D, empMSE P coinA est D ≥ min (1/160) (d / (400 * n * L))`. -/
theorem thm_A1_sharpened_emp_mse
    {W M ΩA : Type*} [Fintype W] [Fintype M] [DecidableEq M] [Fintype ΩA]
    {n k d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) (hk : 1 ≤ k)
    (P : ShuffleProtocol (Fin d → Bool) W M n k)
    (coinA : PMF ΩA) (est : W → BoundedMultiset M (n * k) → ΩA → (Fin d → ℝ))
    {ε δ : ℝ} (hDP : P.IsShuffleDP ε δ) (hδ : δ ≤ 1 / (8 * (n : ℝ))) :
    let L := ε + (k : ℝ) * Real.log (Real.exp 1 * (n : ℝ))
    let Pval := min (1 / 40) ((d : ℝ) / (100 * (n : ℝ) * L))
    (∃ D : Fin n → (Fin d → Bool),
      Real.sqrt Pval - 1 / Real.sqrt (n : ℝ) ≤ Real.sqrt (empMSE P coinA est D)) ∧
    (160 ≤ n → 400 * L ≤ (d : ℝ) →
      ∃ D : Fin n → (Fin d → Bool),
        min (1 / 160) ((d : ℝ) / (400 * (n : ℝ) * L)) ≤ empMSE P coinA est D) :=
  thm_A1_sharpened_emp_mse_of_log_le hn hd hk P coinA est hDP hδ
    (log_gamma_add_one_lt_L hn hk hDP.2.1).le

/-! #### Section 4 Corollaries (`cor:opt-msg`, `cor:d-eq-n`, `cor:polylog-bit`) -/

/-- **Corollary 1(1) — Population MSE (`cor:opt-msg`)**:
Matching the central `(ε, δ)`-DP Gaussian population MSE `≤ C * (1/n + d * ln(1/δ) / (n^2 * ε^2))`
for `ε ∈ (0, 1]`, `δ ∈ (0, 1/(8n)]`, `C ≥ 1`, `n ≥ 200 C`, `d ≤ n^2 ε^2 / (200 C ln(1/δ))`
requires `k ≥ (1 / (2048 * C)) * min (n * ε^2 / ln(1/δ)) d / ln(e * n)` messages per user. -/
theorem cor_1_optimal_message_bound_pop
    {W M ΩA : Type*} [Fintype W] [Fintype M] [DecidableEq M] [Fintype ΩA]
    {n k d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) (hk : 1 ≤ k)
    (P : ShuffleProtocol (Fin d → Bool) W M n k)
    (coinA : PMF ΩA) (est : W → BoundedMultiset M (n * k) → ΩA → (Fin d → ℝ))
    {ε δ C : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / (8 * (n : ℝ))) (hC : 1 ≤ C)
    (hDP : P.IsShuffleDP ε δ)
    (hn_large : 200 * C ≤ (n : ℝ))
    (hd_cap : (d : ℝ) ≤ (1 / (200 * C)) * ((n : ℝ) ^ 2 * ε ^ 2 / Real.log (1 / δ)))
    (hacc : ∀ (γ : ℝ), 0 < γ → γ < 1 / 2 → ∀ θ : Fin d → Bool,
      popMSE P coinA est γ θ ≤ C * (1 / (n : ℝ) + (d : ℝ) * Real.log (1 / δ) / ((n : ℝ) ^ 2 * ε ^ 2))) :
    (1 / (2048 * C)) * (min ((n : ℝ) * ε ^ 2 / Real.log (1 / δ)) (d : ℝ) / Real.log (Real.exp 1 * (n : ℝ))) ≤ (k : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogδ_pos : 0 < Real.log (1 / δ) := by
    refine Real.log_pos ?_
    rw [one_lt_div hδ0]
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have : 1 / (8 * (n : ℝ)) < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith
  have hlog_en_ge1 : 1 < Real.log (Real.exp 1 * (n : ℝ)) := by
    rw [Real.log_mul (Real.exp_pos 1).ne' hn_pos.ne', Real.log_exp]
    have hn2 : (1 : ℝ) < (n : ℝ) := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    linarith [Real.log_pos hn2]
  obtain ⟨γ, hγ0, hγ1, θ, hlb⟩ := thm_1_biased_vector_mean_mse hn hd hk P coinA est hDP hδ
  set L := ε + (k : ℝ) * Real.log (Real.exp 1 * (n : ℝ))
  have hL_pos : 0 < L := by nlinarith
  have hub := hacc γ hγ0 hγ1 θ
  -- Show upper bound ≤ 1/100 < 1/32
  have hterm1 : C * (1 / (n : ℝ)) ≤ 1 / 200 := by
    rw [mul_one_div, div_le_div_iff₀ hn_pos (by norm_num)]
    linarith
  have hterm2 : C * ((d : ℝ) * Real.log (1 / δ) / ((n : ℝ) ^ 2 * ε ^ 2)) ≤ 1 / 200 := by
    have hmul := mul_le_mul_of_nonneg_right hd_cap (by positivity : 0 ≤ C * Real.log (1 / δ) / ((n : ℝ) ^ 2 * ε ^ 2))
    have hsimp : (1 / (200 * C)) * ((n : ℝ) ^ 2 * ε ^ 2 / Real.log (1 / δ)) *
        (C * Real.log (1 / δ) / ((n : ℝ) ^ 2 * ε ^ 2)) = 1 / 200 := by
      field_simp [hlogδ_pos.ne', hn_pos.ne', hε0.ne', (by linarith : C ≠ 0)]
    have hLHS : (d : ℝ) * (C * Real.log (1 / δ) / ((n : ℝ) ^ 2 * ε ^ 2)) =
        C * ((d : ℝ) * Real.log (1 / δ) / ((n : ℝ) ^ 2 * ε ^ 2)) := by ring
    linarith
  have hub_lt : C * (1 / (n : ℝ) + (d : ℝ) * Real.log (1 / δ) / ((n : ℝ) ^ 2 * ε ^ 2)) < 1 / 32 := by
    linarith
  have hmin_eq : (d : ℝ) / (512 * (n : ℝ) * L) ≤
      C * (1 / (n : ℝ) + (d : ℝ) * Real.log (1 / δ) / ((n : ℝ) ^ 2 * ε ^ 2)) := by
    rcases le_total (1 / 32 : ℝ) ((d : ℝ) / (512 * (n : ℝ) * L)) with hle | hle
    · rw [min_eq_left hle] at hlb; linarith
    · rw [min_eq_right hle] at hlb; linarith
  -- Bound L ≥ (1 / (1024 * C)) * min (n * ε^2 / log(1/δ)) d
  have hmax : C * (1 / (n : ℝ) + (d : ℝ) * Real.log (1 / δ) / ((n : ℝ) ^ 2 * ε ^ 2)) ≤
      2 * C * max (1 / (n : ℝ)) ((d : ℝ) * Real.log (1 / δ) / ((n : ℝ) ^ 2 * ε ^ 2)) := by
    have h1 := le_max_left (1 / (n : ℝ)) ((d : ℝ) * Real.log (1 / δ) / ((n : ℝ) ^ 2 * ε ^ 2))
    have h2 := le_max_right (1 / (n : ℝ)) ((d : ℝ) * Real.log (1 / δ) / ((n : ℝ) ^ 2 * ε ^ 2))
    nlinarith
  have hL_ge : (1 / (1024 * C)) * min ((n : ℝ) * ε ^ 2 / Real.log (1 / δ)) (d : ℝ) ≤ L := by
    rcases le_total (1 / (n : ℝ)) ((d : ℝ) * Real.log (1 / δ) / ((n : ℝ) ^ 2 * ε ^ 2)) with hle | hle
    · rw [max_eq_right hle] at hmax
      have h1 : (d : ℝ) / (512 * (n : ℝ) * L) ≤
          2 * C * ((d : ℝ) * Real.log (1 / δ) / ((n : ℝ) ^ 2 * ε ^ 2)) := hmin_eq.trans hmax
      have h2 : (n : ℝ) * ε ^ 2 / (1024 * C * Real.log (1 / δ)) ≤ L := by
        rw [div_le_iff₀ (by positivity)] at h1 ⊢
        have h3 : (d : ℝ) * ((n : ℝ) ^ 2 * ε ^ 2) ≤
            (2 * C * ((d : ℝ) * Real.log (1 / δ))) * (512 * (n : ℝ) * L) := by
          have := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (n : ℝ) ^ 2 * ε ^ 2)
          have hrhs : 2 * C * ((d : ℝ) * Real.log (1 / δ) / ((n : ℝ) ^ 2 * ε ^ 2)) *
              (512 * (n : ℝ) * L) * ((n : ℝ) ^ 2 * ε ^ 2) =
              2 * C * ((d : ℝ) * Real.log (1 / δ)) * (512 * (n : ℝ) * L) := by
            field_simp [hn_pos.ne', hε0.ne']
          linarith
        nlinarith [mul_pos hd_pos hn_pos]
      have hmin_le : min ((n : ℝ) * ε ^ 2 / Real.log (1 / δ)) (d : ℝ) ≤ (n : ℝ) * ε ^ 2 / Real.log (1 / δ) :=
        min_le_left _ _
      calc (1 / (1024 * C)) * min ((n : ℝ) * ε ^ 2 / Real.log (1 / δ)) (d : ℝ)
          ≤ (1 / (1024 * C)) * ((n : ℝ) * ε ^ 2 / Real.log (1 / δ)) :=
            mul_le_mul_of_nonneg_left hmin_le (by positivity)
        _ = (n : ℝ) * ε ^ 2 / (1024 * C * Real.log (1 / δ)) := by ring
        _ ≤ L := h2
    · rw [max_eq_left hle] at hmax
      have h1 : (d : ℝ) / (512 * (n : ℝ) * L) ≤ 2 * C * (1 / (n : ℝ)) := hmin_eq.trans hmax
      have h2 : (d : ℝ) / (1024 * C) ≤ L := by
        rw [div_le_iff₀ (by positivity)] at h1 ⊢
        have h3 : (d : ℝ) * (n : ℝ) ≤ (2 * C) * (512 * (n : ℝ) * L) := by
          have := mul_le_mul_of_nonneg_right h1 hn_pos.le
          have hrhs : 2 * C * (1 / (n : ℝ)) * (512 * (n : ℝ) * L) * (n : ℝ) =
              2 * C * (512 * (n : ℝ) * L) := by field_simp [hn_pos.ne']
          linarith
        nlinarith
      have hmin_le : min ((n : ℝ) * ε ^ 2 / Real.log (1 / δ)) (d : ℝ) ≤ (d : ℝ) := min_le_right _ _
      calc (1 / (1024 * C)) * min ((n : ℝ) * ε ^ 2 / Real.log (1 / δ)) (d : ℝ)
          ≤ (1 / (1024 * C)) * (d : ℝ) := mul_le_mul_of_nonneg_left hmin_le (by positivity)
        _ = (d : ℝ) / (1024 * C) := by ring
        _ ≤ L := h2
  -- Finally L ≤ 2 * k * log (e * n) since ε ≤ 1 < k * log (e * n)
  have hL_le : L ≤ 2 * (k : ℝ) * Real.log (Real.exp 1 * (n : ℝ)) := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have : ε ≤ (k : ℝ) * Real.log (Real.exp 1 * (n : ℝ)) := by nlinarith
    linarith
  have h2k : (1 / (1024 * C)) * min ((n : ℝ) * ε ^ 2 / Real.log (1 / δ)) (d : ℝ) ≤
      2 * (k : ℝ) * Real.log (Real.exp 1 * (n : ℝ)) := hL_ge.trans hL_le
  have hdiv := div_le_div_of_nonneg_right h2k (by positivity : 0 ≤ 2 * Real.log (Real.exp 1 * (n : ℝ)))
  have hrhs : 2 * (k : ℝ) * Real.log (Real.exp 1 * (n : ℝ)) / (2 * Real.log (Real.exp 1 * (n : ℝ))) = (k : ℝ) := by
    field_simp [(by linarith : Real.log (Real.exp 1 * (n : ℝ)) ≠ 0)]
  have hlhs : (1 / (1024 * C)) * min ((n : ℝ) * ε ^ 2 / Real.log (1 / δ)) (d : ℝ) /
      (2 * Real.log (Real.exp 1 * (n : ℝ))) =
      (1 / (2048 * C)) * (min ((n : ℝ) * ε ^ 2 / Real.log (1 / δ)) (d : ℝ) /
        Real.log (Real.exp 1 * (n : ℝ))) := by ring
  linarith

/-- **Corollary 1(2) — `ln(1/δ)`-free Asi et al. (ICML 2024) target (`cor:opt-msg`)**:
Matching population MSE `≤ C * (1/n + d / (n^2 * ε^2))` for `d ≤ n^2 ε^2 / (200 C)`
requires `k ≥ (1 / (2048 * C)) * min (n * ε^2) d / ln(e * n)` messages per user. -/
theorem cor_1_optimal_message_bound_pop_no_delta
    {W M ΩA : Type*} [Fintype W] [Fintype M] [DecidableEq M] [Fintype ΩA]
    {n k d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) (hk : 1 ≤ k)
    (P : ShuffleProtocol (Fin d → Bool) W M n k)
    (coinA : PMF ΩA) (est : W → BoundedMultiset M (n * k) → ΩA → (Fin d → ℝ))
    {ε δ C : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hδ : δ ≤ 1 / (8 * (n : ℝ))) (hC : 1 ≤ C)
    (hDP : P.IsShuffleDP ε δ)
    (hn_large : 200 * C ≤ (n : ℝ))
    (hd_cap : (d : ℝ) ≤ (1 / (200 * C)) * ((n : ℝ) ^ 2 * ε ^ 2))
    (hacc : ∀ (γ : ℝ), 0 < γ → γ < 1 / 2 → ∀ θ : Fin d → Bool,
      popMSE P coinA est γ θ ≤ C * (1 / (n : ℝ) + (d : ℝ) / ((n : ℝ) ^ 2 * ε ^ 2))) :
    (1 / (2048 * C)) * (min ((n : ℝ) * ε ^ 2) (d : ℝ) / Real.log (Real.exp 1 * (n : ℝ))) ≤ (k : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_en_ge1 : 1 < Real.log (Real.exp 1 * (n : ℝ)) := by
    rw [Real.log_mul (Real.exp_pos 1).ne' hn_pos.ne', Real.log_exp]
    have hn2 : (1 : ℝ) < (n : ℝ) := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    linarith [Real.log_pos hn2]
  obtain ⟨γ, hγ0, hγ1, θ, hlb⟩ := thm_1_biased_vector_mean_mse hn hd hk P coinA est hDP hδ
  set L := ε + (k : ℝ) * Real.log (Real.exp 1 * (n : ℝ))
  have hL_pos : 0 < L := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    nlinarith
  have hub := hacc γ hγ0 hγ1 θ
  have hterm1 : C * (1 / (n : ℝ)) ≤ 1 / 200 := by
    rw [mul_one_div, div_le_div_iff₀ hn_pos (by norm_num)]; linarith
  have hterm2 : C * ((d : ℝ) / ((n : ℝ) ^ 2 * ε ^ 2)) ≤ 1 / 200 := by
    have hmul := mul_le_mul_of_nonneg_right hd_cap (by positivity : 0 ≤ C / ((n : ℝ) ^ 2 * ε ^ 2))
    have hsimp : (1 / (200 * C)) * ((n : ℝ) ^ 2 * ε ^ 2) * (C / ((n : ℝ) ^ 2 * ε ^ 2)) = 1 / 200 := by
      field_simp [hn_pos.ne', hε0.ne', (by linarith : C ≠ 0)]
    have hLHS : (d : ℝ) * (C / ((n : ℝ) ^ 2 * ε ^ 2)) = C * ((d : ℝ) / ((n : ℝ) ^ 2 * ε ^ 2)) := by ring
    linarith
  have hub_lt : C * (1 / (n : ℝ) + (d : ℝ) / ((n : ℝ) ^ 2 * ε ^ 2)) < 1 / 32 := by linarith
  have hmin_eq : (d : ℝ) / (512 * (n : ℝ) * L) ≤ C * (1 / (n : ℝ) + (d : ℝ) / ((n : ℝ) ^ 2 * ε ^ 2)) := by
    rcases le_total (1 / 32 : ℝ) ((d : ℝ) / (512 * (n : ℝ) * L)) with hle | hle
    · rw [min_eq_left hle] at hlb; linarith
    · rw [min_eq_right hle] at hlb; linarith
  have hmax : C * (1 / (n : ℝ) + (d : ℝ) / ((n : ℝ) ^ 2 * ε ^ 2)) ≤
      2 * C * max (1 / (n : ℝ)) ((d : ℝ) / ((n : ℝ) ^ 2 * ε ^ 2)) := by
    have h1 := le_max_left (1 / (n : ℝ)) ((d : ℝ) / ((n : ℝ) ^ 2 * ε ^ 2))
    have h2 := le_max_right (1 / (n : ℝ)) ((d : ℝ) / ((n : ℝ) ^ 2 * ε ^ 2))
    nlinarith
  have hL_ge : (1 / (1024 * C)) * min ((n : ℝ) * ε ^ 2) (d : ℝ) ≤ L := by
    rcases le_total (1 / (n : ℝ)) ((d : ℝ) / ((n : ℝ) ^ 2 * ε ^ 2)) with hle | hle
    · rw [max_eq_right hle] at hmax
      have h1 : (d : ℝ) / (512 * (n : ℝ) * L) ≤ 2 * C * ((d : ℝ) / ((n : ℝ) ^ 2 * ε ^ 2)) :=
        hmin_eq.trans hmax
      have h2 : (n : ℝ) * ε ^ 2 / (1024 * C) ≤ L := by
        rw [div_le_iff₀ (by positivity)] at h1 ⊢
        have h3 : (d : ℝ) * ((n : ℝ) ^ 2 * ε ^ 2) ≤ (2 * C * (d : ℝ)) * (512 * (n : ℝ) * L) := by
          have := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (n : ℝ) ^ 2 * ε ^ 2)
          have hrhs : 2 * C * ((d : ℝ) / ((n : ℝ) ^ 2 * ε ^ 2)) *
              (512 * (n : ℝ) * L) * ((n : ℝ) ^ 2 * ε ^ 2) =
              2 * C * (d : ℝ) * (512 * (n : ℝ) * L) := by field_simp [hn_pos.ne', hε0.ne']
          linarith
        nlinarith [mul_pos hd_pos hn_pos]
      have hmin_le : min ((n : ℝ) * ε ^ 2) (d : ℝ) ≤ (n : ℝ) * ε ^ 2 := min_le_left _ _
      calc (1 / (1024 * C)) * min ((n : ℝ) * ε ^ 2) (d : ℝ)
          ≤ (1 / (1024 * C)) * ((n : ℝ) * ε ^ 2) := mul_le_mul_of_nonneg_left hmin_le (by positivity)
        _ = (n : ℝ) * ε ^ 2 / (1024 * C) := by ring
        _ ≤ L := h2
    · rw [max_eq_left hle] at hmax
      have h1 : (d : ℝ) / (512 * (n : ℝ) * L) ≤ 2 * C * (1 / (n : ℝ)) := hmin_eq.trans hmax
      have h2 : (d : ℝ) / (1024 * C) ≤ L := by
        rw [div_le_iff₀ (by positivity)] at h1 ⊢
        have h3 : (d : ℝ) * (n : ℝ) ≤ (2 * C) * (512 * (n : ℝ) * L) := by
          have := mul_le_mul_of_nonneg_right h1 hn_pos.le
          have hrhs : 2 * C * (1 / (n : ℝ)) * (512 * (n : ℝ) * L) * (n : ℝ) =
              2 * C * (512 * (n : ℝ) * L) := by field_simp [hn_pos.ne']
          linarith
        nlinarith
      have hmin_le : min ((n : ℝ) * ε ^ 2) (d : ℝ) ≤ (d : ℝ) := min_le_right _ _
      calc (1 / (1024 * C)) * min ((n : ℝ) * ε ^ 2) (d : ℝ)
          ≤ (1 / (1024 * C)) * (d : ℝ) := mul_le_mul_of_nonneg_left hmin_le (by positivity)
        _ = (d : ℝ) / (1024 * C) := by ring
        _ ≤ L := h2
  have hL_le : L ≤ 2 * (k : ℝ) * Real.log (Real.exp 1 * (n : ℝ)) := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have : ε ≤ (k : ℝ) * Real.log (Real.exp 1 * (n : ℝ)) := by nlinarith
    linarith
  have h2k := hL_ge.trans hL_le
  have hdiv := div_le_div_of_nonneg_right h2k (by positivity : 0 ≤ 2 * Real.log (Real.exp 1 * (n : ℝ)))
  have hrhs : 2 * (k : ℝ) * Real.log (Real.exp 1 * (n : ℝ)) / (2 * Real.log (Real.exp 1 * (n : ℝ))) = (k : ℝ) := by
    field_simp [(by linarith : Real.log (Real.exp 1 * (n : ℝ)) ≠ 0)]
  have hlhs : (1 / (1024 * C)) * min ((n : ℝ) * ε ^ 2) (d : ℝ) / (2 * Real.log (Real.exp 1 * (n : ℝ))) =
      (1 / (2048 * C)) * (min ((n : ℝ) * ε ^ 2) (d : ℝ) / Real.log (Real.exp 1 * (n : ℝ))) := by ring
  linarith

/-- **Corollary 1 — Empirical MSE case (Appendix A proof of `cor:opt-msg`)**:
Matching empirical MSE `≤ C * d * ln(1/δ) / (n^2 * ε^2)` for `n ≥ 200 C`,
`d ≤ n^2 ε^2 / (200 C ln(1/δ))` requires
`k ≥ (1 / (800 * C)) * min (n * ε^2 / ln(1/δ)) d / ln(e * n)` messages per user. -/
theorem cor_1_optimal_message_bound_emp
    {W M ΩA : Type*} [Fintype W] [Fintype M] [DecidableEq M] [Fintype ΩA]
    {n k d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) (hk : 1 ≤ k)
    (P : ShuffleProtocol (Fin d → Bool) W M n k)
    (coinA : PMF ΩA) (est : W → BoundedMultiset M (n * k) → ΩA → (Fin d → ℝ))
    {ε δ C : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / (8 * (n : ℝ))) (hC : 1 ≤ C)
    (hDP : P.IsShuffleDP ε δ)
    (hn_large : 200 * C ≤ (n : ℝ))
    (hd_cap : (d : ℝ) ≤ (1 / (200 * C)) * ((n : ℝ) ^ 2 * ε ^ 2 / Real.log (1 / δ)))
    (hacc : ∀ D : Fin n → (Fin d → Bool),
      empMSE P coinA est D ≤ C * ((d : ℝ) * Real.log (1 / δ) / ((n : ℝ) ^ 2 * ε ^ 2))) :
    (1 / (800 * C)) * (min ((n : ℝ) * ε ^ 2 / Real.log (1 / δ)) (d : ℝ) / Real.log (Real.exp 1 * (n : ℝ))) ≤ (k : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogδ_pos : 0 < Real.log (1 / δ) := by
    refine Real.log_pos ?_
    rw [one_lt_div hδ0]
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have : 1 / (8 * (n : ℝ)) < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith
  have hlog_en_ge1 : 1 < Real.log (Real.exp 1 * (n : ℝ)) := by
    rw [Real.log_mul (Real.exp_pos 1).ne' hn_pos.ne', Real.log_exp]
    have hn2 : (1 : ℝ) < (n : ℝ) := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    linarith [Real.log_pos hn2]
  set L := ε + (k : ℝ) * Real.log (Real.exp 1 * (n : ℝ))
  have hL_pos : 0 < L := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    nlinarith
  have hL_ge : (1 / (400 * C)) * min ((n : ℝ) * ε ^ 2 / Real.log (1 / δ)) (d : ℝ) ≤ L := by
    by_cases hlt : (d : ℝ) < 400 * L
    · have hmin_le : min ((n : ℝ) * ε ^ 2 / Real.log (1 / δ)) (d : ℝ) ≤ (d : ℝ) := min_le_right _ _
      have hC1 : 1 / (400 * C) ≤ 1 / 400 := by
        exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
      calc (1 / (400 * C)) * min ((n : ℝ) * ε ^ 2 / Real.log (1 / δ)) (d : ℝ)
          ≤ (1 / (400 * C)) * (d : ℝ) := mul_le_mul_of_nonneg_left hmin_le (by positivity)
        _ ≤ (1 / 400) * (d : ℝ) := mul_le_mul_of_nonneg_right hC1 hd_pos.le
        _ ≤ L := by linarith
    · push Not at hlt
      have hn160 : 160 ≤ n := by
        have : (160 : ℝ) ≤ (n : ℝ) := by linarith
        exact_mod_cast this
      obtain ⟨D, hlb⟩ := (thm_A1_sharpened_emp_mse hn hd hk P coinA est hDP hδ).2 hn160 hlt
      have hub := hacc D
      have hub_le : C * ((d : ℝ) * Real.log (1 / δ) / ((n : ℝ) ^ 2 * ε ^ 2)) ≤ 1 / 200 := by
        have hmul := mul_le_mul_of_nonneg_right hd_cap
          (by positivity : 0 ≤ C * Real.log (1 / δ) / ((n : ℝ) ^ 2 * ε ^ 2))
        have hsimp : (1 / (200 * C)) * ((n : ℝ) ^ 2 * ε ^ 2 / Real.log (1 / δ)) *
            (C * Real.log (1 / δ) / ((n : ℝ) ^ 2 * ε ^ 2)) = 1 / 200 := by
          field_simp [hlogδ_pos.ne', hn_pos.ne', hε0.ne', (by linarith : C ≠ 0)]
        have hLHS : (d : ℝ) * (C * Real.log (1 / δ) / ((n : ℝ) ^ 2 * ε ^ 2)) =
            C * ((d : ℝ) * Real.log (1 / δ) / ((n : ℝ) ^ 2 * ε ^ 2)) := by ring
        linarith
      have hmin_eq : (d : ℝ) / (400 * (n : ℝ) * L) ≤
          C * ((d : ℝ) * Real.log (1 / δ) / ((n : ℝ) ^ 2 * ε ^ 2)) := by
        rcases le_total (1 / 160 : ℝ) ((d : ℝ) / (400 * (n : ℝ) * L)) with hle | hle
        · rw [min_eq_left hle] at hlb; linarith
        · rw [min_eq_right hle] at hlb; linarith
      have h2 : (n : ℝ) * ε ^ 2 / (400 * C * Real.log (1 / δ)) ≤ L := by
        rw [div_le_iff₀ (by positivity)] at hmin_eq ⊢
        have h3 : (d : ℝ) * ((n : ℝ) ^ 2 * ε ^ 2) ≤
            (C * ((d : ℝ) * Real.log (1 / δ))) * (400 * (n : ℝ) * L) := by
          have := mul_le_mul_of_nonneg_right hmin_eq (by positivity : 0 ≤ (n : ℝ) ^ 2 * ε ^ 2)
          have hrhs : C * ((d : ℝ) * Real.log (1 / δ) / ((n : ℝ) ^ 2 * ε ^ 2)) *
              (400 * (n : ℝ) * L) * ((n : ℝ) ^ 2 * ε ^ 2) =
              C * ((d : ℝ) * Real.log (1 / δ)) * (400 * (n : ℝ) * L) := by
            field_simp [hn_pos.ne', hε0.ne']
          linarith
        nlinarith [mul_pos hd_pos hn_pos]
      have hmin_le : min ((n : ℝ) * ε ^ 2 / Real.log (1 / δ)) (d : ℝ) ≤ (n : ℝ) * ε ^ 2 / Real.log (1 / δ) :=
        min_le_left _ _
      calc (1 / (400 * C)) * min ((n : ℝ) * ε ^ 2 / Real.log (1 / δ)) (d : ℝ)
          ≤ (1 / (400 * C)) * ((n : ℝ) * ε ^ 2 / Real.log (1 / δ)) :=
            mul_le_mul_of_nonneg_left hmin_le (by positivity)
        _ = (n : ℝ) * ε ^ 2 / (400 * C * Real.log (1 / δ)) := by ring
        _ ≤ L := h2
  have hL_le : L ≤ 2 * (k : ℝ) * Real.log (Real.exp 1 * (n : ℝ)) := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have : ε ≤ (k : ℝ) * Real.log (Real.exp 1 * (n : ℝ)) := by nlinarith
    linarith
  have h2k := hL_ge.trans hL_le
  have hdiv := div_le_div_of_nonneg_right h2k (by positivity : 0 ≤ 2 * Real.log (Real.exp 1 * (n : ℝ)))
  have hrhs : 2 * (k : ℝ) * Real.log (Real.exp 1 * (n : ℝ)) / (2 * Real.log (Real.exp 1 * (n : ℝ))) = (k : ℝ) := by
    field_simp [(by linarith : Real.log (Real.exp 1 * (n : ℝ)) ≠ 0)]
  have hlhs : (1 / (400 * C)) * min ((n : ℝ) * ε ^ 2 / Real.log (1 / δ)) (d : ℝ) /
      (2 * Real.log (Real.exp 1 * (n : ℝ))) =
      (1 / (800 * C)) * (min ((n : ℝ) * ε ^ 2 / Real.log (1 / δ)) (d : ℝ) /
        Real.log (Real.exp 1 * (n : ℝ))) := by ring
  linarith

/-- **Corollary 1(2) — Empirical MSE, `ln(1/δ)`-free Asi et al. (ICML 2024) target
(Appendix A proof of `cor:opt-msg`)**:
Matching empirical MSE `≤ C * d / (n^2 * ε^2)` for `ε ∈ (0, 1]`, `δ ≤ 1 / (8 n)`, `C ≥ 1`,
`n ≥ 200 C`, `d ≤ n^2 ε^2 / (200 C)` requires
`k ≥ (1 / (800 * C)) * min (n * ε^2) d / ln(e * n)` messages per user (note: also covers `δ = 0`). -/
theorem cor_1_optimal_message_bound_emp_no_delta
    {W M ΩA : Type*} [Fintype W] [Fintype M] [DecidableEq M] [Fintype ΩA]
    {n k d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) (hk : 1 ≤ k)
    (P : ShuffleProtocol (Fin d → Bool) W M n k)
    (coinA : PMF ΩA) (est : W → BoundedMultiset M (n * k) → ΩA → (Fin d → ℝ))
    {ε δ C : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hδ : δ ≤ 1 / (8 * (n : ℝ))) (hC : 1 ≤ C)
    (hDP : P.IsShuffleDP ε δ)
    (hn_large : 200 * C ≤ (n : ℝ))
    (hd_cap : (d : ℝ) ≤ (1 / (200 * C)) * ((n : ℝ) ^ 2 * ε ^ 2))
    (hacc : ∀ D : Fin n → (Fin d → Bool),
      empMSE P coinA est D ≤ C * ((d : ℝ) / ((n : ℝ) ^ 2 * ε ^ 2))) :
    (1 / (800 * C)) * (min ((n : ℝ) * ε ^ 2) (d : ℝ) / Real.log (Real.exp 1 * (n : ℝ))) ≤ (k : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_en_ge1 : 1 < Real.log (Real.exp 1 * (n : ℝ)) := by
    rw [Real.log_mul (Real.exp_pos 1).ne' hn_pos.ne', Real.log_exp]
    have hn2 : (1 : ℝ) < (n : ℝ) := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    linarith [Real.log_pos hn2]
  set L := ε + (k : ℝ) * Real.log (Real.exp 1 * (n : ℝ))
  have hL_pos : 0 < L := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    nlinarith
  have hL_ge : (1 / (400 * C)) * min ((n : ℝ) * ε ^ 2) (d : ℝ) ≤ L := by
    by_cases hlt : (d : ℝ) < 400 * L
    · have hmin_le : min ((n : ℝ) * ε ^ 2) (d : ℝ) ≤ (d : ℝ) := min_le_right _ _
      have hC1 : 1 / (400 * C) ≤ 1 / 400 :=
        div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
      calc (1 / (400 * C)) * min ((n : ℝ) * ε ^ 2) (d : ℝ)
          ≤ (1 / (400 * C)) * (d : ℝ) := mul_le_mul_of_nonneg_left hmin_le (by positivity)
        _ ≤ (1 / 400) * (d : ℝ) := mul_le_mul_of_nonneg_right hC1 hd_pos.le
        _ ≤ L := by linarith
    · push Not at hlt
      have hn160 : 160 ≤ n := by
        have : (160 : ℝ) ≤ (n : ℝ) := by linarith
        exact_mod_cast this
      obtain ⟨D, hlb⟩ := (thm_A1_sharpened_emp_mse hn hd hk P coinA est hDP hδ).2 hn160 hlt
      have hub := hacc D
      have hub_le : C * ((d : ℝ) / ((n : ℝ) ^ 2 * ε ^ 2)) ≤ 1 / 200 := by
        have hmul := mul_le_mul_of_nonneg_right hd_cap
          (by positivity : 0 ≤ C / ((n : ℝ) ^ 2 * ε ^ 2))
        have hsimp : (1 / (200 * C)) * ((n : ℝ) ^ 2 * ε ^ 2) *
            (C / ((n : ℝ) ^ 2 * ε ^ 2)) = 1 / 200 := by
          field_simp [hn_pos.ne', hε0.ne', (by linarith : C ≠ 0)]
        have hLHS : (d : ℝ) * (C / ((n : ℝ) ^ 2 * ε ^ 2)) =
            C * ((d : ℝ) / ((n : ℝ) ^ 2 * ε ^ 2)) := by ring
        linarith
      have hmin_eq : (d : ℝ) / (400 * (n : ℝ) * L) ≤
          C * ((d : ℝ) / ((n : ℝ) ^ 2 * ε ^ 2)) := by
        rcases le_total (1 / 160 : ℝ) ((d : ℝ) / (400 * (n : ℝ) * L)) with hle | hle
        · rw [min_eq_left hle] at hlb; linarith
        · rw [min_eq_right hle] at hlb; linarith
      have h2 : (n : ℝ) * ε ^ 2 / (400 * C) ≤ L := by
        rw [div_le_iff₀ (by positivity)] at hmin_eq ⊢
        have h3 : (d : ℝ) * ((n : ℝ) ^ 2 * ε ^ 2) ≤
            (C * (d : ℝ)) * (400 * (n : ℝ) * L) := by
          have := mul_le_mul_of_nonneg_right hmin_eq (by positivity : 0 ≤ (n : ℝ) ^ 2 * ε ^ 2)
          have hrhs : C * ((d : ℝ) / ((n : ℝ) ^ 2 * ε ^ 2)) *
              (400 * (n : ℝ) * L) * ((n : ℝ) ^ 2 * ε ^ 2) =
              C * (d : ℝ) * (400 * (n : ℝ) * L) := by
            field_simp [hn_pos.ne', hε0.ne']
          linarith
        nlinarith [mul_pos hd_pos hn_pos]
      have hmin_le : min ((n : ℝ) * ε ^ 2) (d : ℝ) ≤ (n : ℝ) * ε ^ 2 := min_le_left _ _
      calc (1 / (400 * C)) * min ((n : ℝ) * ε ^ 2) (d : ℝ)
          ≤ (1 / (400 * C)) * ((n : ℝ) * ε ^ 2) := mul_le_mul_of_nonneg_left hmin_le (by positivity)
        _ = (n : ℝ) * ε ^ 2 / (400 * C) := by ring
        _ ≤ L := h2
  have hL_le : L ≤ 2 * (k : ℝ) * Real.log (Real.exp 1 * (n : ℝ)) := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have : ε ≤ (k : ℝ) * Real.log (Real.exp 1 * (n : ℝ)) := by nlinarith
    linarith
  have h2k := hL_ge.trans hL_le
  have hdiv := div_le_div_of_nonneg_right h2k (by positivity : 0 ≤ 2 * Real.log (Real.exp 1 * (n : ℝ)))
  have hrhs : 2 * (k : ℝ) * Real.log (Real.exp 1 * (n : ℝ)) / (2 * Real.log (Real.exp 1 * (n : ℝ))) = (k : ℝ) := by
    field_simp [(by linarith : Real.log (Real.exp 1 * (n : ℝ)) ≠ 0)]
  have hlhs : (1 / (400 * C)) * min ((n : ℝ) * ε ^ 2) (d : ℝ) / (2 * Real.log (Real.exp 1 * (n : ℝ))) =
      (1 / (800 * C)) * (min ((n : ℝ) * ε ^ 2) (d : ℝ) / Real.log (Real.exp 1 * (n : ℝ))) := by ring
  linarith

/-- **Corollary 2 (`cor:d-eq-n`, Finite Shuffle MSE Lower Bounds at `d = n`)**:
Finite shuffle-side inequalities at `d = n` for any single-round `k`-message `(ε, δ)`-shuffle DP
protocol (`δ ≤ 1 / (8 n)`) and finite-seed randomized analyzer (`[Fintype ΩA]`):
- Population MSE `≥ min (1 / 40) (1 / (100 * L))`;
- Empirical MSE `≥ min (1 / 160) (1 / (400 * L))` whenever `n ≥ 160` and `n ≥ 400 * L`.
(Central-DP upper bounds, non-private reconstruction comparisons, and asymptotic ratios are
outside this finite inequality statement.) -/
theorem cor_2_d_eq_n_separation
    {W M ΩA : Type*} [Fintype W] [Fintype M] [DecidableEq M] [Fintype ΩA]
    {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
    (P : ShuffleProtocol (Fin n → Bool) W M n k)
    (coinA : PMF ΩA) (est : W → BoundedMultiset M (n * k) → ΩA → (Fin n → ℝ))
    {ε δ : ℝ} (hDP : P.IsShuffleDP ε δ) (hδ : δ ≤ 1 / (8 * (n : ℝ))) :
    let L := ε + (k : ℝ) * Real.log (Real.exp 1 * (n : ℝ))
    (∃ γ : ℝ, 0 < γ ∧ γ < 1 / 2 ∧ ∃ θ : Fin n → Bool,
      min (1 / 40) (1 / (100 * L)) ≤ popMSE P coinA est γ θ) ∧
    (160 ≤ n → 400 * L ≤ (n : ℝ) →
      ∃ D : Fin n → (Fin n → Bool),
        min (1 / 160) (1 / (400 * L)) ≤ empMSE P coinA est D) := by
  intro L
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : (n : ℝ) / (100 * (n : ℝ) * L) = 1 / (100 * L) := by field_simp [hn_pos.ne']
  have h2 : (n : ℝ) / (400 * (n : ℝ) * L) = 1 / (400 * L) := by field_simp [hn_pos.ne']
  constructor
  · obtain ⟨γ, hγ0, hγ1, θ, hlb⟩ := thm_A1_sharpened_pop_mse hn (by omega) hk P coinA est hDP hδ
    exact ⟨γ, hγ0, hγ1, θ, by rwa [h1] at hlb⟩
  · intro hn160 hn400
    obtain ⟨D, hlb⟩ := (thm_A1_sharpened_emp_mse hn (by omega) hk P coinA est hDP hδ).2 hn160 hn400
    exact ⟨D, by rwa [h2] at hlb⟩

/-- **Corollary 3 (`cor:polylog-bit`, Finite Shuffle Empirical MSE Lower Bound at `d = ⌈400 L⌉₊`)**:
For integer `k ≥ 1` and `d := ⌈400 * L⌉₊` (`L = ε + k * ln(e * n)`), for `n ≥ 160` every
single-round `k`-message `(ε, δ)`-shuffle DP protocol (`δ ≤ 1 / (8 n)`) and finite-seed randomized
analyzer (`[Fintype ΩA]`) suffers empirical MSE `≥ 1 / n`, which directly controls root mean
squared (RMS) empirical `ℓ₂` error `√(empMSE) ≥ 1 / √n` (note: an MSE lower bound does not by
itself lower-bound expected `ℓ₂` norm `E[‖μ̂ - x̄‖₂]` or a fixed quantile without further
arguments; non-private reconstruction, explicit bit-length accounting, real-exponent `(log n)^c`
rounding, and central-DP comparisons are outside this finite inequality statement). -/
theorem cor_3_polylog_bit_separation
    {W M ΩA : Type*} [Fintype W] [Fintype M] [DecidableEq M] [Fintype ΩA]
    {n k d : ℕ} (hn : 160 ≤ n) (hk : 1 ≤ k)
    {ε δ : ℝ} (hδ : δ ≤ 1 / (8 * (n : ℝ)))
    (hd : d = Nat.ceil (400 * (ε + (k : ℝ) * Real.log (Real.exp 1 * (n : ℝ)))))
    (P : ShuffleProtocol (Fin d → Bool) W M n k)
    (coinA : PMF ΩA) (est : W → BoundedMultiset M (n * k) → ΩA → (Fin d → ℝ))
    (hDP : P.IsShuffleDP ε δ) :
    ∃ D : Fin n → (Fin d → Bool),
      1 / (n : ℝ) ≤ empMSE P coinA est D := by
  let L := ε + (k : ℝ) * Real.log (Real.exp 1 * (n : ℝ))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_pos : 0 < L := by
    have he : 1 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
    have hlog : 0 < Real.log (Real.exp 1 * (n : ℝ)) := Real.log_pos (by nlinarith)
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    nlinarith [hDP.2.1]
  have hd_ge : 400 * L ≤ (d : ℝ) := by rw [hd]; exact Nat.le_ceil (400 * L)
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have : (d : ℝ) = 0 := by exact_mod_cast h0
    linarith)
  obtain ⟨D, hlb⟩ := (thm_A1_sharpened_emp_mse (by omega) hd1 hk P coinA est hDP hδ).2 hn hd_ge
  refine ⟨D, ?_⟩
  have hmin_ge : 1 / (n : ℝ) ≤ min (1 / 160) ((d : ℝ) / (400 * (n : ℝ) * L)) := by
    refine le_min ?_ ?_
    · have hn160' : (160 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [div_le_div_iff₀ hn_pos (by norm_num)]; linarith
    · rw [div_le_div_iff₀ hn_pos (by positivity)]
      nlinarith
  exact hmin_ge.trans hlb

end SharpenedAndCorollaries

/-! ### Section 5: Hoeffding's Inequality, Appendix B (Attribute Selection), and Appendix C (Parity Learning via Parseval) -/

section HoeffdingSelectionAndParity

/-! #### Bernoulli Hoeffding Inequality (Used in Theorem 2 and Theorem 4(2)) -/

/-- Bernoulli distribution weight `p` on `true` and `1 - p` on `false`. -/
def bernBit (p : ℝ) (b : Bool) : ℝ :=
  if b then p else 1 - p

lemma bernBit_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) : 0 ≤ bernBit p b := by
  unfold bernBit; cases b <;> simp <;> linarith

lemma bernBit_sum_one (p : ℝ) : ∑ b : Bool, bernBit p b = 1 := by
  rw [Fintype.sum_bool]; unfold bernBit; simp

/-- **Hoeffding's Lemma for `Bernoulli(p)`**:
for every `p ∈ [0, 1]` and `t : ℝ`,
`p * exp (t * (1 - p)) + (1 - p) * exp (-t * p) ≤ exp (t^2 / 8)`. -/
theorem hoeffding_mgf_bernoulli {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ) :
    p * Real.exp (t * (1 - p)) + (1 - p) * Real.exp (-t * p) ≤ Real.exp (t ^ 2 / 8) := by
  have hden_pos : ∀ s : ℝ, 0 < p * Real.exp s + (1 - p) := by
    intro s
    rcases eq_or_lt_of_le hp0 with rfl | hp_pos
    · norm_num
    · have : 0 < p * Real.exp s := mul_pos hp_pos (Real.exp_pos s)
      linarith
  let g : ℝ → ℝ := fun s => s ^ 2 / 8 + p * s - Real.log (p * Real.exp s + (1 - p))
  let g' : ℝ → ℝ := fun s => s / 4 + p - (p * Real.exp s) / (p * Real.exp s + (1 - p))
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (g' s) s := by
    intro s
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / 8) (s / 4) s := by
      have := ((hasDerivAt_pow 2 s).div_const 8)
      convert this using 1; ring
    have h2 : HasDerivAt (fun x : ℝ => p * x) p s := by
      simpa using (hasDerivAt_id s).const_mul p
    have h3 : HasDerivAt (fun x : ℝ => p * Real.exp x + (1 - p)) (p * Real.exp s) s := by
      simpa using ((Real.hasDerivAt_exp s).const_mul p).add_const (1 - p)
    have h4 : HasDerivAt (fun x : ℝ => Real.log (p * Real.exp x + (1 - p)))
        ((p * Real.exp s) / (p * Real.exp s + (1 - p))) s :=
      h3.log (hden_pos s).ne'
    exact (h1.add h2).sub h4
  have hg'_deriv : ∀ s : ℝ, HasDerivAt g'
      (1 / 4 - ((p * Real.exp s) * (1 - p)) / (p * Real.exp s + (1 - p)) ^ 2) s := by
    intro s
    have h1 : HasDerivAt (fun x : ℝ => x / 4 + p) (1 / 4) s := by
      simpa using ((hasDerivAt_id s).div_const 4).add_const p
    have hnum : HasDerivAt (fun x : ℝ => p * Real.exp x) (p * Real.exp s) s :=
      (Real.hasDerivAt_exp s).const_mul p
    have hden : HasDerivAt (fun x : ℝ => p * Real.exp x + (1 - p)) (p * Real.exp s) s := by
      simpa using hnum.add_const (1 - p)
    have hq := hnum.div hden (hden_pos s).ne'
    have hsub := h1.sub hq
    convert hsub using 1
    field_simp [(hden_pos s).ne']
    ring
  have hg'_mono : Monotone g' := by
    refine monotone_of_deriv_nonneg (fun s => (hg'_deriv s).differentiableAt) fun s => ?_
    rw [(hg'_deriv s).deriv]
    have hD_pos : 0 < p * Real.exp s + (1 - p) := hden_pos s
    have hsq : 0 ≤ (p * Real.exp s - (1 - p)) ^ 2 := sq_nonneg _
    have hid : 1 / 4 - (p * Real.exp s * (1 - p)) / (p * Real.exp s + (1 - p)) ^ 2 =
        (p * Real.exp s - (1 - p)) ^ 2 / (4 * (p * Real.exp s + (1 - p)) ^ 2) := by
      field_simp [hD_pos.ne']; ring
    rw [hid]
    exact div_nonneg hsq (by positivity)
  have hg0 : g 0 = 0 := by simp [g]
  have hg'0 : g' 0 = 0 := by simp [g']
  have hg_nonneg : 0 ≤ g t := by
    rcases le_total 0 t with ht | ht
    · have hmono : MonotoneOn g (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun x _ => (hg_deriv x).continuousAt.continuousWithinAt)
          (fun x _ => (hg_deriv x).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            rw [(hg_deriv x).deriv]
            have hx0 : (0 : ℝ) ≤ x := le_of_lt (by simpa using hx)
            linarith [hg'_mono hx0])
      rw [← hg0]
      exact hmono (by simp : (0 : ℝ) ∈ Set.Ici 0) ht ht
    · have hanti : AntitoneOn g (Set.Iic 0) :=
        antitoneOn_of_deriv_nonpos (convex_Iic 0)
          (fun x _ => (hg_deriv x).continuousAt.continuousWithinAt)
          (fun x _ => (hg_deriv x).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            rw [(hg_deriv x).deriv]
            have hx0 : x ≤ 0 := le_of_lt (by simpa using hx)
            linarith [hg'_mono hx0])
      rw [← hg0]
      exact hanti ht (by simp : (0 : ℝ) ∈ Set.Iic 0) ht
  have hlog_le : Real.log (p * Real.exp t + (1 - p)) ≤ t ^ 2 / 8 + p * t := by
    simp only [g] at hg_nonneg; linarith
  have hexp_le : p * Real.exp t + (1 - p) ≤ Real.exp (t ^ 2 / 8) * Real.exp (p * t) := by
    calc p * Real.exp t + (1 - p)
        = Real.exp (Real.log (p * Real.exp t + (1 - p))) := (Real.exp_log (hden_pos t)).symm
      _ ≤ Real.exp (t ^ 2 / 8 + p * t) := Real.exp_le_exp.mpr hlog_le
      _ = Real.exp (t ^ 2 / 8) * Real.exp (p * t) := Real.exp_add _ _
  have hmul := mul_le_mul_of_nonneg_left hexp_le (Real.exp_nonneg (-t * p))
  have hL : Real.exp (-t * p) * (p * Real.exp t + (1 - p)) =
      p * Real.exp (t * (1 - p)) + (1 - p) * Real.exp (-t * p) := by
    rw [mul_add, ← mul_assoc, mul_comm (Real.exp (-t * p)) p, mul_assoc, ← Real.exp_add]
    congr 1
    · congr 2; ring
    · ring
  have hR : Real.exp (-t * p) * (Real.exp (t ^ 2 / 8) * Real.exp (p * t)) = Real.exp (t ^ 2 / 8) := by
    rw [mul_comm (Real.exp (t ^ 2 / 8)), ← mul_assoc, ← Real.exp_add]
    have h0 : -t * p + p * t = 0 := by ring
    rw [h0, Real.exp_zero, one_mul]
  linarith

/-- **Hoeffding Upper Tail for i.i.d. `Bernoulli(p)`**:
`Pr[∑_{i=1}^n X_i ≥ n * (p + u)] ≤ exp (-2 * n * u^2)` for `p ∈ [0, 1]`, `u ≥ 0`. -/
theorem hoeffding_bernoulli_upper {n : ℕ} {p u : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hu : 0 ≤ u) :
    ∑ x : Fin n → Bool,
      (if (n : ℝ) * (p + u) ≤ ∑ i : Fin n, (if x i then (1 : ℝ) else 0)
       then ∏ i : Fin n, bernBit p (x i) else 0) ≤
    Real.exp (-2 * (n : ℝ) * u ^ 2) := by
  let t : ℝ := 4 * u
  have ht : 0 ≤ t := by positivity
  have hmgf_prod :
      ∑ x : Fin n → Bool,
        (∏ i : Fin n, bernBit p (x i)) *
          Real.exp (t * ((∑ i : Fin n, if x i then (1 : ℝ) else 0) - (n : ℝ) * p)) ≤
      Real.exp (2 * (n : ℝ) * u ^ 2) := by
    have hrew : ∀ x : Fin n → Bool,
        (∏ i : Fin n, bernBit p (x i)) *
          Real.exp (t * ((∑ i : Fin n, if x i then (1 : ℝ) else 0) - (n : ℝ) * p)) =
        ∏ i : Fin n, (bernBit p (x i) * Real.exp (t * ((if x i then (1 : ℝ) else 0) - p))) := by
      intro x
      have hexp_sum :
          Real.exp (t * ((∑ i : Fin n, if x i then (1 : ℝ) else 0) - (n : ℝ) * p)) =
          ∏ i : Fin n, Real.exp (t * ((if x i then (1 : ℝ) else 0) - p)) := by
        rw [← Real.exp_sum]
        congr 1
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
      rw [hexp_sum, ← Finset.prod_mul_distrib]
    simp_rw [hrew]
    rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Bool) =>
      bernBit p b * Real.exp (t * ((if b then (1 : ℝ) else 0) - p)))]
    have hone : ∑ b : Bool, bernBit p b * Real.exp (t * ((if b then (1 : ℝ) else 0) - p)) ≤
        Real.exp (t ^ 2 / 8) := by
      rw [Fintype.sum_bool]
      have h1 := hoeffding_mgf_bernoulli hp0 hp1 t
      simpa [bernBit, sub_eq_add_neg, mul_neg] using h1
    calc ∏ _i : Fin n, ∑ b : Bool, bernBit p b * Real.exp (t * ((if b then (1 : ℝ) else 0) - p))
        ≤ ∏ _i : Fin n, Real.exp (t ^ 2 / 8) :=
          prod_le_prod_nonneg Finset.univ
            (fun _ => ∑ b : Bool, bernBit p b * Real.exp (t * ((if b then (1 : ℝ) else 0) - p)))
            (fun _ => Real.exp (t ^ 2 / 8))
            (fun _ _ => Finset.sum_nonneg fun b _ => mul_nonneg (bernBit_nonneg hp0 hp1 b) (Real.exp_nonneg _))
            (fun _ _ => hone)
      _ = (Real.exp (t ^ 2 / 8)) ^ n := by simp
      _ = Real.exp ((n : ℝ) * (t ^ 2 / 8)) := (Real.exp_natCast_mul n (t ^ 2 / 8)).symm
      _ = Real.exp (2 * (n : ℝ) * u ^ 2) := by congr 1; simp only [t]; ring
  have hmarkov :
      Real.exp (4 * (n : ℝ) * u ^ 2) *
        ∑ x : Fin n → Bool,
          (if (n : ℝ) * (p + u) ≤ ∑ i : Fin n, (if x i then (1 : ℝ) else 0)
           then ∏ i : Fin n, bernBit p (x i) else 0) ≤
      ∑ x : Fin n → Bool,
        (∏ i : Fin n, bernBit p (x i)) *
          Real.exp (t * ((∑ i : Fin n, if x i then (1 : ℝ) else 0) - (n : ℝ) * p)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have hprod_nn : 0 ≤ ∏ i : Fin n, bernBit p (x i) :=
      Finset.prod_nonneg fun i _ => bernBit_nonneg hp0 hp1 (x i)
    split_ifs with h
    · have hexp_ge : Real.exp (4 * (n : ℝ) * u ^ 2) ≤
          Real.exp (t * ((∑ i : Fin n, if x i then (1 : ℝ) else 0) - (n : ℝ) * p)) := by
        refine Real.exp_le_exp.mpr ?_
        have h1 : (n : ℝ) * u ≤ (∑ i : Fin n, if x i then (1 : ℝ) else 0) - (n : ℝ) * p := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 ht
        have h3 : t * ((n : ℝ) * u) = 4 * (n : ℝ) * u ^ 2 := by simp only [t]; ring
        linarith
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hexp_ge hprod_nn
    · rw [mul_zero]
      exact mul_nonneg hprod_nn (Real.exp_nonneg _)
  have hle := hmarkov.trans hmgf_prod
  have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_nonneg (-(4 * (n : ℝ) * u ^ 2)))
  have hL : Real.exp (-(4 * (n : ℝ) * u ^ 2)) *
      (Real.exp (4 * (n : ℝ) * u ^ 2) * ∑ x : Fin n → Bool,
        (if (n : ℝ) * (p + u) ≤ ∑ i : Fin n, (if x i then (1 : ℝ) else 0)
         then ∏ i : Fin n, bernBit p (x i) else 0)) =
      ∑ x : Fin n → Bool,
        (if (n : ℝ) * (p + u) ≤ ∑ i : Fin n, (if x i then (1 : ℝ) else 0)
         then ∏ i : Fin n, bernBit p (x i) else 0) := by
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hR : Real.exp (-(4 * (n : ℝ) * u ^ 2)) * Real.exp (2 * (n : ℝ) * u ^ 2) =
      Real.exp (-2 * (n : ℝ) * u ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  linarith

/-- **Hoeffding Lower Tail for i.i.d. `Bernoulli(p)`**:
`Pr[∑_{i=1}^n X_i ≤ n * (p - u)] ≤ exp (-2 * n * u^2)` for `p ∈ [0, 1]`, `u ≥ 0`. -/
theorem hoeffding_bernoulli_lower {n : ℕ} {p u : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hu : 0 ≤ u) :
    ∑ x : Fin n → Bool,
      (if ∑ i : Fin n, (if x i then (1 : ℝ) else 0) ≤ (n : ℝ) * (p - u)
       then ∏ i : Fin n, bernBit p (x i) else 0) ≤
    Real.exp (-2 * (n : ℝ) * u ^ 2) := by
  have hup := hoeffding_bernoulli_upper (n := n) (p := 1 - p) (u := u) (by linarith) (by linarith) hu
  let flipAll : (Fin n → Bool) ≃ (Fin n → Bool) :=
    Equiv.ofBijective (fun x i => !x i)
      (Function.Involutive.bijective fun x => by ext i; simp)
  have heq :
      (∑ x : Fin n → Bool,
        if ∑ i : Fin n, (if x i then (1 : ℝ) else 0) ≤ (n : ℝ) * (p - u)
        then ∏ i : Fin n, bernBit p (x i) else 0) =
      ∑ y : Fin n → Bool,
        if (n : ℝ) * (1 - p + u) ≤ ∑ i : Fin n, (if y i then (1 : ℝ) else 0)
        then ∏ i : Fin n, bernBit (1 - p) (y i) else 0 := by
    rw [← Equiv.sum_comp flipAll (fun y : Fin n → Bool =>
      if (n : ℝ) * (1 - p + u) ≤ ∑ i : Fin n, (if y i then (1 : ℝ) else 0)
      then ∏ i : Fin n, bernBit (1 - p) (y i) else 0)]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hcount : (∑ i : Fin n, if (!x i) then (1 : ℝ) else 0) =
        (n : ℝ) - ∑ i : Fin n, if x i then (1 : ℝ) else 0 := by
      have hpt : ∀ i : Fin n, (if (!x i) then (1 : ℝ) else 0) = 1 - (if x i then (1 : ℝ) else 0) :=
        fun i => by cases x i <;> norm_num
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
    have hprod : ∏ i : Fin n, bernBit (1 - p) (!x i) = ∏ i : Fin n, bernBit p (x i) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      unfold bernBit; cases x i <;> simp
    change (if ∑ i : Fin n, (if x i then (1 : ℝ) else 0) ≤ (n : ℝ) * (p - u)
            then ∏ i : Fin n, bernBit p (x i) else 0) =
           (if (n : ℝ) * (1 - p + u) ≤ ∑ i : Fin n, (if (!x i) then (1 : ℝ) else 0)
            then ∏ i : Fin n, bernBit (1 - p) (!x i) else 0)
    rw [hcount, hprod]
    have hiff : (∑ i : Fin n, if x i then (1 : ℝ) else 0) ≤ (n : ℝ) * (p - u) ↔
        (n : ℝ) * (1 - p + u) ≤ (n : ℝ) - ∑ i : Fin n, if x i then (1 : ℝ) else 0 := by
      constructor <;> intro h <;> linarith
    by_cases hc : (∑ i : Fin n, if x i then (1 : ℝ) else 0) ≤ (n : ℝ) * (p - u)
    · have hc' := hiff.mp hc; simp only [hc, hc', ↓reduceIte]
    · have hc' : ¬((n : ℝ) * (1 - p + u) ≤ (n : ℝ) - ∑ i : Fin n, if x i then (1 : ℝ) else 0) :=
        fun h => hc (hiff.mpr h)
      simp only [hc, hc', ↓reduceIte]
  linarith

/-! #### Appendix B: Attribute Selection (`prop:sel-chi2`, `thm:selection`, `cor:selection`) -/

/-- Uniform distribution `2^{-D}` on `Fin D → Bool`. -/
noncomputable def unifCube (D : ℕ) (_z : Fin D → Bool) : ℝ :=
  1 / (2 : ℝ) ^ D

lemma unifCube_pos (D : ℕ) (z : Fin D → Bool) : 0 < unifCube D z := by
  unfold unifCube; positivity

lemma unifCube_eq_prod (D : ℕ) (z : Fin D → Bool) :
    unifCube D z = ∏ _j : Fin D, (1 / 2 : ℝ) := by
  unfold unifCube
  simp

lemma unifCube_sum_one (D : ℕ) : ∑ z : Fin D → Bool, unifCube D z = 1 := by
  unfold unifCube
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ D := by positivity
  field_simp [hpos.ne']

/-- Level-1 Fourier coefficient `f̂({j}) = E_{Z ~ Unif}[Z_j * f(Z)]`. -/
noncomputable def fourierLevel1 (D : ℕ) (f : (Fin D → Bool) → ℝ) (j : Fin D) : ℝ :=
  ∑ z : Fin D → Bool, unifCube D z * DPTheory.signBool (z j) * f z

/-- Selection distribution `P_j`: coordinate `j` has `Pr[Z_j = +1] = 1/2 + α`, all other
coordinates are uniform `1/2`. -/
noncomputable def selBit (α : ℝ) {D : ℕ} (j r : Fin D) (b : Bool) : ℝ :=
  if r = j then 1 / 2 + α * DPTheory.signBool b else 1 / 2

noncomputable def selProd (D : ℕ) (α : ℝ) (j : Fin D) (z : Fin D → Bool) : ℝ :=
  ∏ r : Fin D, selBit α j r (z r)

lemma selBit_nonneg {D : ℕ} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) (j r : Fin D) (b : Bool) :
    0 ≤ selBit α j r b := by
  unfold selBit DPTheory.signBool
  by_cases h : r = j
  · simp only [h, ↓reduceIte]; cases b <;> simp <;> linarith
  · simp only [h, ↓reduceIte]; norm_num

lemma selBit_sum_one {D : ℕ} (α : ℝ) (j r : Fin D) :
    ∑ b : Bool, selBit α j r b = 1 := by
  rw [Fintype.sum_bool]
  unfold selBit DPTheory.signBool
  by_cases h : r = j <;> simp [h] <;> ring

lemma selProd_nonneg {D : ℕ} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2)
    (j : Fin D) (z : Fin D → Bool) : 0 ≤ selProd D α j z :=
  Finset.prod_nonneg fun r _ => selBit_nonneg hα0 hα1 j r (z r)

lemma selProd_sum_one (D : ℕ) (α : ℝ) (j : Fin D) :
    ∑ z : Fin D → Bool, selProd D α j z = 1 := by
  unfold selProd
  rw [← Fintype.prod_sum (fun r b => selBit α j r b)]
  exact Finset.prod_eq_one fun r _ => selBit_sum_one α j r

lemma selProd_sub_unifCube (D : ℕ) (α : ℝ) (j : Fin D) (z : Fin D → Bool) :
    selProd D α j z - unifCube D z = 2 * α * DPTheory.signBool (z j) * unifCube D z := by
  unfold selProd
  rw [unifCube_eq_prod D z,
      ← Finset.mul_prod_erase Finset.univ (fun r => selBit α j r (z r)) (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ (fun _ => (1 / 2 : ℝ)) (Finset.mem_univ j)]
  have hrest : ∏ r ∈ Finset.univ.erase j, selBit α j r (z r) =
      ∏ _r ∈ Finset.univ.erase j, (1 / 2 : ℝ) := by
    refine Finset.prod_congr rfl fun r hr => ?_
    simp [selBit, Finset.ne_of_mem_erase hr]
  rw [hrest]
  simp only [selBit, ↓reduceIte]
  ring

/-- **Proposition 1 (`prop:sel-chi2`, Unbiased Level-1 Inequality & Selection `χ²` Contraction)**:
1. For any `f : (Fin D → Bool) → [0, 1]` with `μ = E_{P_0}[f] > 0`,
   `∑ j : Fin D, (fourierLevel1 D f j)^2 ≤ 2 * μ^2 * log (1 / μ)`.
2. For any `(Γ + 1, 0)`-dominated family `{μ_z}` relative to `q` (`Γ ≥ 1`) and `α ∈ (0, 1/2]`,
   `∑ j : Fin D, chiSqFin (M_j) (M_0) ≤ 8 * α^2 * log (Γ + 1)`. -/
theorem prop_1_unbiased_level1 {D : ℕ} (f : (Fin D → Bool) → ℝ)
    (hf0 : ∀ z, 0 ≤ f z) (hf1 : ∀ z, f z ≤ 1)
    (hμ : 0 < ∑ z : Fin D → Bool, unifCube D z * f z) :
    let μ := ∑ z : Fin D → Bool, unifCube D z * f z
    ∑ j : Fin D, (fourierLevel1 D f j) ^ 2 ≤ 2 * μ ^ 2 * Real.log (1 / μ) := by
  intro μ
  have hμ_ne : μ ≠ 0 := hμ.ne'
  let ν : (Fin D → Bool) → ℝ := fun z => (f z / μ) * unifCube D z
  have hν_nn : ∀ z, 0 ≤ ν z := fun z => mul_nonneg (div_nonneg (hf0 z) hμ.le) (unifCube_pos D z).le
  have hν_sum : ∑ z : Fin D → Bool, ν z = 1 := by
    have hrew : ∀ z, ν z = (1 / μ) * (unifCube D z * f z) := fun z => by simp only [ν]; ring
    simp_rw [hrew, ← Finset.mul_sum]
    change (1 / μ) * μ = 1
    field_simp [hμ_ne]
  have hkl_le : klDivFin ν (unifCube D) ≤ Real.log (1 / μ) := by
    unfold klDivFin
    have hpt : ∀ z, ν z * Real.log (ν z / unifCube D z) ≤ ν z * Real.log (1 / μ) := by
      intro z
      have hupos := unifCube_pos D z
      rcases eq_or_lt_of_le (hf0 z) with hf0z | hfposz
      · have hν0 : ν z = 0 := by simp [ν, ← hf0z]
        rw [hν0]; simp
      · have hratio : ν z / unifCube D z = f z / μ := by
          simp only [ν]; field_simp [hupos.ne']
        rw [hratio]
        exact mul_le_mul_of_nonneg_left
          (Real.log_le_log (div_pos hfposz hμ) (div_le_div_of_nonneg_right (hf1 z) hμ.le))
          (hν_nn z)
    calc ∑ z : Fin D → Bool, ν z * Real.log (ν z / unifCube D z)
        ≤ ∑ z : Fin D → Bool, ν z * Real.log (1 / μ) := Finset.sum_le_sum fun z _ => hpt z
      _ = (∑ z : Fin D → Bool, ν z) * Real.log (1 / μ) := (Finset.sum_mul _ _ _).symm
      _ = Real.log (1 / μ) := by rw [hν_sum, one_mul]
  have hsuper := klDivFin_superadd_prod ν hν_nn hν_sum
    (fun (_ : Fin D) (_ : Bool) => (1 / 2 : ℝ)) (fun _ _ => by norm_num)
  have hkl_eq : klDivFin ν (fun z => ∏ _j : Fin D, (1 / 2 : ℝ)) = klDivFin ν (unifCube D) := by
    unfold klDivFin
    refine Finset.sum_congr rfl fun z _ => by rw [unifCube_eq_prod D z]
  rw [hkl_eq] at hsuper
  have hcoord : ∀ j : Fin D,
      (fourierLevel1 D f j) ^ 2 ≤ 2 * μ ^ 2 * klDivFin (coordMarg ν j) (fun _ => 1 / 2) := by
    intro j
    have hνj_nn : ∀ b : Bool, 0 ≤ coordMarg ν j b := fun b =>
      Finset.sum_nonneg fun z _ => by split_ifs <;> [exact hν_nn z; exact le_rfl]
    have hνj_sum : ∑ b : Bool, coordMarg ν j b = 1 := by
      rw [Fintype.sum_bool]; unfold coordMarg; rw [← Finset.sum_add_distrib]
      calc ∑ z : Fin D → Bool, ((if z j = true then ν z else 0) + (if z j = false then ν z else 0))
          = ∑ z : Fin D → Bool, ν z := Finset.sum_congr rfl fun z _ => by cases z j <;> simp
        _ = 1 := hν_sum
    have hfourier_eq : fourierLevel1 D f j = 2 * μ * (coordMarg ν j true - 1 / 2) := by
      have h1 : fourierLevel1 D f j = μ * (coordMarg ν j true - coordMarg ν j false) := by
        unfold fourierLevel1 coordMarg
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        have hμν : μ * ν z = unifCube D z * f z := by simp only [ν]; field_simp [hμ_ne]
        unfold DPTheory.signBool
        cases hzj : z j
        · simp only [Bool.false_eq_true, ↓reduceIte, zero_sub, mul_neg]; linarith
        · simp only [Bool.true_eq_false, ↓reduceIte, sub_zero, mul_one]; linarith
      have h2 : coordMarg ν j true + coordMarg ν j false = 1 := by
        simpa [Fintype.sum_bool] using hνj_sum
      nlinarith
    have hpinsk := DPTheory.tvFin_sq_le_half_klDivFin
      (p := coordMarg ν j) (q := fun _ : Bool => (1 / 2 : ℝ))
      hνj_nn hνj_sum (fun _ => by norm_num) (by rw [Fintype.sum_bool]; norm_num)
      (fun _ h => by norm_num at h)
    rw [tvFin_bool_eq_abs hνj_sum (by rw [Fintype.sum_bool]; norm_num), sq_abs] at hpinsk
    rw [hfourier_eq]
    have hsq : (2 * μ * (coordMarg ν j true - 1 / 2)) ^ 2 =
        4 * μ ^ 2 * (coordMarg ν j true - 1 / 2) ^ 2 := by ring
    rw [hsq]
    nlinarith [sq_nonneg μ, hpinsk]
  calc ∑ j : Fin D, (fourierLevel1 D f j) ^ 2
      ≤ ∑ j : Fin D, 2 * μ ^ 2 * klDivFin (coordMarg ν j) (fun _ => 1 / 2) :=
        Finset.sum_le_sum fun j _ => hcoord j
    _ = 2 * μ ^ 2 * ∑ j : Fin D, klDivFin (coordMarg ν j) (fun _ => 1 / 2) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * μ ^ 2 * klDivFin ν (unifCube D) := mul_le_mul_of_nonneg_left hsuper (by positivity)
    _ ≤ 2 * μ ^ 2 * Real.log (1 / μ) := mul_le_mul_of_nonneg_left hkl_le (by positivity)

theorem prop_1_selection_chi2 {D : ℕ} {Y : Type*} [Fintype Y]
    {Γ α : ℝ} (hΓ : 1 ≤ Γ) (_hα0 : 0 ≤ α) (_hα1 : α ≤ 1 / 2)
    (q : Y → ℝ) (hq_nn : ∀ y, 0 ≤ q y) (hq_sum : ∑ y : Y, q y = 1)
    (μ : (Fin D → Bool) → Y → ℝ)
    (hμ_nn : ∀ z y, 0 ≤ μ z y) (hμ_sum : ∀ z, ∑ y : Y, μ z y = 1)
    (hdom : ∀ z y, μ z y ≤ (Γ + 1) * q y) :
    let M0 : Y → ℝ := fun y => ∑ z : Fin D → Bool, unifCube D z * μ z y
    let Mj : Fin D → Y → ℝ := fun j y => ∑ z : Fin D → Bool, selProd D α j z * μ z y
    ∑ j : Fin D, chiSqFin (Mj j) M0 ≤ 8 * α ^ 2 * Real.log (Γ + 1) := by
  intro M0 Mj
  have hΓ1_pos : 0 < Γ + 1 := by linarith
  have hM0_nn : ∀ y, 0 ≤ M0 y := fun y =>
    Finset.sum_nonneg fun z _ => mul_nonneg (unifCube_pos D z).le (hμ_nn z y)
  have hM0_sum : ∑ y : Y, M0 y = 1 := by
    unfold M0
    rw [Finset.sum_comm]
    have h1 : ∀ z, ∑ y : Y, unifCube D z * μ z y = unifCube D z := fun z => by
      rw [← Finset.mul_sum, hμ_sum z, mul_one]
    simp_rw [h1]
    exact unifCube_sum_one D
  have hM0_ac : ∀ y, q y = 0 → M0 y = 0 := by
    intro y hq0
    unfold M0
    refine Finset.sum_eq_zero fun z _ => ?_
    have hμ0 : μ z y = 0 := le_antisymm (by simpa [hq0] using hdom z y) (hμ_nn z y)
    simp [hμ0]
  have hpt : ∀ y : Y,
      ∑ j : Fin D, (Mj j y - M0 y) ^ 2 / M0 y ≤
        8 * α ^ 2 * (M0 y * Real.log (Γ + 1) - M0 y * Real.log (M0 y / q y)) := by
    intro y
    rcases eq_or_lt_of_le (hM0_nn y) with hM00 | hM0pos
    · rw [← hM00]; simp
    · have hqpos : 0 < q y := by
        rcases eq_or_lt_of_le (hq_nn y) with hq0 | hqpos
        · exfalso; exact hM0pos.ne' (hM0_ac y hq0.symm)
        · exact hqpos
      have hC_pos : 0 < (Γ + 1) * q y := mul_pos hΓ1_pos hqpos
      let fy : (Fin D → Bool) → ℝ := fun z => μ z y / ((Γ + 1) * q y)
      have hfy0 : ∀ z, 0 ≤ fy z := fun z => div_nonneg (hμ_nn z y) hC_pos.le
      have hfy1 : ∀ z, fy z ≤ 1 := fun z => (div_le_one hC_pos).mpr (hdom z y)
      have hmean : ∑ z : Fin D → Bool, unifCube D z * fy z = M0 y / ((Γ + 1) * q y) := by
        simp only [fy, M0]; simp_rw [← mul_div_assoc]; rw [← Finset.sum_div]
      have hmean_pos : 0 < ∑ z : Fin D → Bool, unifCube D z * fy z := by
        rw [hmean]; exact div_pos hM0pos hC_pos
      have hdiff_j : ∀ j : Fin D,
          Mj j y - M0 y = 2 * α * ((Γ + 1) * q y) * fourierLevel1 D fy j := by
        intro j
        unfold Mj M0 fourierLevel1
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        have hs := selProd_sub_unifCube D α j z
        have hμ_eq : μ z y = ((Γ + 1) * q y) * fy z := by
          simp only [fy]; field_simp [hC_pos.ne']
        calc selProd D α j z * μ z y - unifCube D z * μ z y
            = (selProd D α j z - unifCube D z) * μ z y := by ring
          _ = (2 * α * DPTheory.signBool (z j) * unifCube D z) * (((Γ + 1) * q y) * fy z) := by
              rw [hs, hμ_eq]
          _ = 2 * α * ((Γ + 1) * q y) * (unifCube D z * DPTheory.signBool (z j) * fy z) := by ring
      have hL1 := prop_1_unbiased_level1 fy hfy0 hfy1 hmean_pos
      have hscale : ∑ j : Fin D, (Mj j y - M0 y) ^ 2 / M0 y =
          (4 * α ^ 2 * ((Γ + 1) * q y) ^ 2 / M0 y) * ∑ j : Fin D, (fourierLevel1 D fy j) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [hdiff_j j]; ring
      rw [hscale]
      have hmul := mul_le_mul_of_nonneg_left hL1 (by positivity : 0 ≤ 4 * α ^ 2 * ((Γ + 1) * q y) ^ 2 / M0 y)
      have hsimp :
          (4 * α ^ 2 * ((Γ + 1) * q y) ^ 2 / M0 y) *
            (2 * (∑ z : Fin D → Bool, unifCube D z * fy z) ^ 2 *
              Real.log (1 / ∑ z : Fin D → Bool, unifCube D z * fy z)) =
          8 * α ^ 2 * (M0 y * Real.log (Γ + 1) - M0 y * Real.log (M0 y / q y)) := by
        rw [hmean]
        have hlog_eq : Real.log (1 / (M0 y / ((Γ + 1) * q y))) =
            Real.log (Γ + 1) - Real.log (M0 y / q y) := by
          have hid : 1 / (M0 y / ((Γ + 1) * q y)) = (Γ + 1) / (M0 y / q y) := by
            field_simp [hM0pos.ne', hC_pos.ne', hqpos.ne']
          rw [hid, Real.log_div hΓ1_pos.ne' (div_pos hM0pos hqpos).ne']
        rw [hlog_eq]
        field_simp [hC_pos.ne', hM0pos.ne']
        ring
      linarith
  have hkl_nn : 0 ≤ klDivFin M0 q :=
    DPTheory.klDivFin_nonneg hM0_nn hM0_sum hq_nn hq_sum hM0_ac
  calc ∑ j : Fin D, chiSqFin (Mj j) M0
      = ∑ y : Y, ∑ j : Fin D, (Mj j y - M0 y) ^ 2 / M0 y := by unfold chiSqFin; exact Finset.sum_comm
    _ ≤ ∑ y : Y, 8 * α ^ 2 * (M0 y * Real.log (Γ + 1) - M0 y * Real.log (M0 y / q y)) :=
        Finset.sum_le_sum fun y _ => hpt y
    _ = 8 * α ^ 2 * ((∑ y : Y, M0 y) * Real.log (Γ + 1) - klDivFin M0 q) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul]; rfl
    _ = 8 * α ^ 2 * (Real.log (Γ + 1) - klDivFin M0 q) := by rw [hM0_sum, one_mul]
    _ ≤ 8 * α ^ 2 * Real.log (Γ + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Core identification probability upper bound for Attribute Selection (`eq:sel-dp`):
for any `k`-message `(ε, δ)`-shuffle DP protocol `P` and randomized selector `(coinA, sel)`,
`(1 / D) * ∑ j*, Pr_{D ~ P_{j*}^n}[sel = j*] ≤ 1/D + 2*n*δ + 2*α*√(n*L/D)`. -/
theorem selection_ident_prob_le
    {W M ΩA : Type*} [Fintype W] [Fintype M] [DecidableEq M] [Fintype ΩA]
    {n k D : ℕ} (hn : 2 ≤ n) (hD : 1 ≤ D) (hk : 1 ≤ k)
    (P : ShuffleProtocol (Fin D → Bool) W M n k)
    (coinA : PMF ΩA) (sel : W → BoundedMultiset M (n * k) → ΩA → Fin D)
    {ε δ α : ℝ} (hDP : P.IsShuffleDP ε δ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) :
    let L := ε + (k : ℝ) * Real.log (Real.exp 1 * (n : ℝ))
    ((1 / (D : ℝ)) * ∑ jStar : Fin D,
      ∑ Dset : Fin n → (Fin D → Bool), (∏ i : Fin n, selProd D α jStar (Dset i)) *
        ∑ wh : W × BoundedMultiset M (n * k), pmfReal (P.shuffleViewPMF Dset) wh *
          ∑ ω : ΩA, if sel wh.1 wh.2 ω = jStar then pmfReal coinA ω else 0) ≤
      1 / (D : ℝ) + 2 * (n : ℝ) * δ + 2 * α * Real.sqrt ((n : ℝ) * L / (D : ℝ)) := by
  classical
  intro L
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hε : 0 ≤ ε := hDP.2.1
  -- Lemma 1 & Lemma 2
  let X₀ : Fin n → (Fin D → Bool) := fun _ _ => false
  obtain ⟨Q, _, hExcess, hLogLt⟩ := lemma1_public_coin_domination hn hk P hDP X₀
  set Γ := Real.exp ε * (Nat.choose (n * k) k : ℝ)
  have hΓ_ge1 : 1 ≤ Γ := by
    have hch : (2 : ℝ) ≤ (Nat.choose (n * k) k : ℝ) := by
      have h1 : n ^ k ≤ Nat.choose (n * k) k := pow_le_choose_nk_k n k
      have h2 : 2 ≤ n ^ k := by
        calc 2 ≤ n := hn
          _ = n ^ 1 := (pow_one n).symm
          _ ≤ n ^ k := Nat.pow_le_pow_right (by omega) hk
      exact_mod_cast (h2.trans h1)
    nlinarith [Real.one_le_exp hε]
  let pFun : Fin n → W → (Fin D → Bool) → Sym (Option M) k → ℝ :=
    fun i w z y => pmfReal (P.paddedRandomizer i w z) y
  let qFun : W → Sym (Option M) k → ℝ := fun w y => pmfReal (Q w) y
  have hClip := lemma2_q_redistribution_clipping
    (pmfReal P.publicCoin) (fun w => pmfReal_nonneg _ _)
    pFun (fun i w z y => pmfReal_nonneg _ _) (fun i w z => pmfReal_sum_one _)
    qFun (fun w y => pmfReal_nonneg _ _) (fun w => pmfReal_sum_one _)
    (by linarith : 0 ≤ Γ) (fun i z => (hExcess i z).2)
  let μFun : Fin n → W → (Fin D → Bool) → Sym (Option M) k → ℝ :=
    fun i w z => redistributedDensity (pFun i w z) (qFun w) Γ
  -- Marginal transcript laws Law0 (under unifCube), Lawj (under selProd), and clipped versions
  let Law0 : W × (Fin n → Sym (Option M) k) → ℝ := fun wy =>
    pmfReal P.publicCoin wy.1 * ∏ i : Fin n, ∑ z : Fin D → Bool, unifCube D z * pFun i wy.1 z (wy.2 i)
  let Lawj : Fin D → W × (Fin n → Sym (Option M) k) → ℝ := fun j wy =>
    pmfReal P.publicCoin wy.1 * ∏ i : Fin n, ∑ z : Fin D → Bool, selProd D α j z * pFun i wy.1 z (wy.2 i)
  let M0c : Fin n → W → Sym (Option M) k → ℝ := fun i w y =>
    ∑ z : Fin D → Bool, unifCube D z * μFun i w z y
  let Mjc : Fin n → W → Fin D → Sym (Option M) k → ℝ := fun i w j y =>
    ∑ z : Fin D → Bool, selProd D α j z * μFun i w z y
  let LawHat0 : W × (Fin n → Sym (Option M) k) → ℝ := fun wy =>
    pmfReal P.publicCoin wy.1 * ∏ i : Fin n, M0c i wy.1 (wy.2 i)
  let LawHatj : Fin D → W × (Fin n → Sym (Option M) k) → ℝ := fun j wy =>
    pmfReal P.publicCoin wy.1 * ∏ i : Fin n, Mjc i wy.1 j (wy.2 i)
  -- Basic sum/nonneg/ac properties
  have hM0c_nn : ∀ i w y, 0 ≤ M0c i w y := fun i w y =>
    Finset.sum_nonneg fun z _ => mul_nonneg (unifCube_pos D z).le ((hClip.1 i w z).1 y)
  have hM0c_sum : ∀ i w, ∑ y : Sym (Option M) k, M0c i w y = 1 := by
    intro i w; unfold M0c; rw [Finset.sum_comm]
    have h1 : ∀ z, ∑ y : Sym (Option M) k, unifCube D z * μFun i w z y = unifCube D z :=
      fun z => by rw [← Finset.mul_sum, (hClip.1 i w z).2.1, mul_one]
    simp_rw [h1]; exact unifCube_sum_one D
  have hMjc_nn : ∀ i w j y, 0 ≤ Mjc i w j y := fun i w j y =>
    Finset.sum_nonneg fun z _ => mul_nonneg (selProd_nonneg hα0 hα1 j z) ((hClip.1 i w z).1 y)
  have hMjc_sum : ∀ i w j, ∑ y : Sym (Option M) k, Mjc i w j y = 1 := by
    intro i w j; unfold Mjc; rw [Finset.sum_comm]
    have h1 : ∀ z, ∑ y : Sym (Option M) k, selProd D α j z * μFun i w z y = selProd D α j z :=
      fun z => by rw [← Finset.mul_sum, (hClip.1 i w z).2.1, mul_one]
    simp_rw [h1]; exact selProd_sum_one D α j
  have hMjc_ac : ∀ i w j y, M0c i w y = 0 → Mjc i w j y = 0 := by
    intro i w j y h0
    unfold M0c at h0; unfold Mjc
    refine Finset.sum_eq_zero fun z _ => ?_
    have hterm0 : unifCube D z * μFun i w z y = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun z' _ =>
        mul_nonneg (unifCube_pos D z').le ((hClip.1 i w z').1 y))).mp h0 z (Finset.mem_univ z)
    have hμ0 : μFun i w z y = 0 := (mul_eq_zero.mp hterm0).resolve_left (unifCube_pos D z).ne'
    simp [hμ0]
  have hLaw0_sum : ∑ wy : W × (Fin n → Sym (Option M) k), Law0 wy = 1 := by
    unfold Law0; rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum]
    have h1 : ∀ w, ∑ Y : Fin n → Sym (Option M) k,
        ∏ i : Fin n, ∑ z : Fin D → Bool, unifCube D z * pFun i w z (Y i) = 1 := by
      intro w
      rw [← Fintype.prod_sum (fun i y => ∑ z : Fin D → Bool, unifCube D z * pFun i w z y)]
      refine Finset.prod_eq_one fun i _ => ?_
      rw [Finset.sum_comm]
      have h2 : ∀ z, ∑ y : Sym (Option M) k, unifCube D z * pFun i w z y = unifCube D z :=
        fun z => by rw [← Finset.mul_sum, pmfReal_sum_one, mul_one]
      simp_rw [h2]; exact unifCube_sum_one D
    simp_rw [h1, mul_one]; exact pmfReal_sum_one _
  have hLawj_sum : ∀ j, ∑ wy : W × (Fin n → Sym (Option M) k), Lawj j wy = 1 := by
    intro j; unfold Lawj; rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum]
    have h1 : ∀ w, ∑ Y : Fin n → Sym (Option M) k,
        ∏ i : Fin n, ∑ z : Fin D → Bool, selProd D α j z * pFun i w z (Y i) = 1 := by
      intro w
      rw [← Fintype.prod_sum (fun i y => ∑ z : Fin D → Bool, selProd D α j z * pFun i w z y)]
      refine Finset.prod_eq_one fun i _ => ?_
      rw [Finset.sum_comm]
      have h2 : ∀ z, ∑ y : Sym (Option M) k, selProd D α j z * pFun i w z y = selProd D α j z :=
        fun z => by rw [← Finset.mul_sum, pmfReal_sum_one, mul_one]
      simp_rw [h2]; exact selProd_sum_one D α j
    simp_rw [h1, mul_one]; exact pmfReal_sum_one _
  have hLawHat0_nn : ∀ wy, 0 ≤ LawHat0 wy := fun wy =>
    mul_nonneg (pmfReal_nonneg _ _) (Finset.prod_nonneg fun i _ => hM0c_nn i wy.1 (wy.2 i))
  have hLawHat0_sum : ∑ wy : W × (Fin n → Sym (Option M) k), LawHat0 wy = 1 := by
    unfold LawHat0; rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum]
    have h1 : ∀ w, ∑ Y : Fin n → Sym (Option M) k, ∏ i : Fin n, M0c i w (Y i) = 1 := by
      intro w; rw [← Fintype.prod_sum (fun i y => M0c i w y)]
      exact Finset.prod_eq_one fun i _ => hM0c_sum i w
    simp_rw [h1, mul_one]; exact pmfReal_sum_one _
  have hLawHatj_nn : ∀ j wy, 0 ≤ LawHatj j wy := fun j wy =>
    mul_nonneg (pmfReal_nonneg _ _) (Finset.prod_nonneg fun i _ => hMjc_nn i wy.1 j (wy.2 i))
  have hLawHatj_sum : ∀ j, ∑ wy : W × (Fin n → Sym (Option M) k), LawHatj j wy = 1 := by
    intro j; unfold LawHatj; rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum]
    have h1 : ∀ w, ∑ Y : Fin n → Sym (Option M) k, ∏ i : Fin n, Mjc i w j (Y i) = 1 := by
      intro w; rw [← Fintype.prod_sum (fun i y => Mjc i w j y)]
      exact Finset.prod_eq_one fun i _ => hMjc_sum i w j
    simp_rw [h1, mul_one]; exact pmfReal_sum_one _
  have hLawHat_ac : ∀ j wy, LawHat0 wy = 0 → LawHatj j wy = 0 := by
    intro j wy h0
    unfold LawHat0 at h0; unfold LawHatj
    rcases mul_eq_zero.mp h0 with hw0 | hp0
    · simp [hw0]
    · obtain ⟨i, _, hi0⟩ := Finset.prod_eq_zero_iff.mp hp0
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (hMjc_ac i wy.1 j (wy.2 i) hi0), mul_zero]
  -- Step 1: KL sum ≤ 8 n α² L via Proposition 1 + log (Γ+1) < L
  have hkl_sum : ∑ j : Fin D, klDivFin (LawHatj j) LawHat0 ≤ 8 * (n : ℝ) * α ^ 2 * L := by
    have hkl_j : ∀ j : Fin D,
        klDivFin (LawHatj j) LawHat0 =
          ∑ w : W, pmfReal P.publicCoin w * ∑ i : Fin n, klDivFin (Mjc i w j) (M0c i w) := by
      intro j
      have hj := klDivFin_joint_same_marginal
        (pmfReal P.publicCoin) (fun w => pmfReal_nonneg _ _)
        (p := fun w (Y : Fin n → Sym (Option M) k) => ∏ i : Fin n, Mjc i w j (Y i))
        (q := fun w (Y : Fin n → Sym (Option M) k) => ∏ i : Fin n, M0c i w (Y i))
      change klDivFin
          (fun wy : W × (Fin n → Sym (Option M) k) => pmfReal P.publicCoin wy.1 * ∏ i, Mjc i wy.1 j (wy.2 i))
          (fun wy : W × (Fin n → Sym (Option M) k) => pmfReal P.publicCoin wy.1 * ∏ i, M0c i wy.1 (wy.2 i)) = _
      rw [hj]
      refine Finset.sum_congr rfl fun w _ => ?_
      congr 1
      exact klDivFin_prod_eq_sum
        (fun i => Mjc i w j) (fun i => M0c i w)
        (fun i => hMjc_nn i w j) (fun i => hMjc_sum i w j)
        (fun i => hM0c_nn i w) (fun i y => hMjc_ac i w j y)
    simp_rw [hkl_j]
    have hswap :
        (∑ j : Fin D, ∑ w : W, pmfReal P.publicCoin w * ∑ i : Fin n, klDivFin (Mjc i w j) (M0c i w)) =
        ∑ w : W, pmfReal P.publicCoin w * ∑ i : Fin n, ∑ j : Fin D, klDivFin (Mjc i w j) (M0c i w) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← Finset.mul_sum, Finset.sum_comm]
    rw [hswap]
    have hinner : ∀ w i, ∑ j : Fin D, klDivFin (Mjc i w j) (M0c i w) ≤ 8 * α ^ 2 * Real.log (Γ + 1) := by
      intro w i
      calc ∑ j : Fin D, klDivFin (Mjc i w j) (M0c i w)
          ≤ ∑ j : Fin D, chiSqFin (Mjc i w j) (M0c i w) :=
            Finset.sum_le_sum fun j _ =>
              DPTheory.klDivFin_le_chiSqFin (hMjc_nn i w j) (hMjc_sum i w j)
                (hM0c_nn i w) (hM0c_sum i w) (fun y => hMjc_ac i w j y)
        _ ≤ 8 * α ^ 2 * Real.log (Γ + 1) :=
            prop_1_selection_chi2 hΓ_ge1 hα0 hα1 (qFun w)
              (fun y => pmfReal_nonneg _ _) (pmfReal_sum_one _)
              (fun z => μFun i w z) (fun z => (hClip.1 i w z).1)
              (fun z => (hClip.1 i w z).2.1) (fun z => (hClip.1 i w z).2.2)
    calc ∑ w : W, pmfReal P.publicCoin w * ∑ i : Fin n, ∑ j : Fin D, klDivFin (Mjc i w j) (M0c i w)
        ≤ ∑ w : W, pmfReal P.publicCoin w * ∑ _i : Fin n, (8 * α ^ 2 * Real.log (Γ + 1)) :=
          Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ => hinner w i) (pmfReal_nonneg _ _)
      _ = (n : ℝ) * (8 * α ^ 2 * Real.log (Γ + 1)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← Finset.sum_mul, pmfReal_sum_one, one_mul]
      _ ≤ (n : ℝ) * (8 * α ^ 2 * L) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLogLt.le (by positivity)) hn_pos.le
      _ = 8 * (n : ℝ) * α ^ 2 * L := by ring
  -- Step 2: Average TV bound ≤ 2 n δ + 2 α √(n L / D)
  have htv_avg :
      (1 / (D : ℝ)) * ∑ j : Fin D, tvFin (Lawj j) Law0 ≤
        2 * (n : ℝ) * δ + 2 * α * Real.sqrt ((n : ℝ) * L / (D : ℝ)) := by
    have htv_j : ∀ j : Fin D,
        tvFin (Lawj j) Law0 ≤ 2 * (n : ℝ) * δ + Real.sqrt ((1 / 2) * klDivFin (LawHatj j) LawHat0) := by
      intro j
      have hc1 : tvFin (Lawj j) (LawHatj j) ≤ (n : ℝ) * δ :=
        hClip.2.2.2 (selProd D α j) (selProd_nonneg hα0 hα1 j) (selProd_sum_one D α j)
      have hc0 : tvFin Law0 LawHat0 ≤ (n : ℝ) * δ :=
        hClip.2.2.2 (unifCube D) (fun z => (unifCube_pos D z).le) (unifCube_sum_one D)
      have hpinsk := DPTheory.tvFin_sq_le_half_klDivFin
        (hLawHatj_nn j) (hLawHatj_sum j) hLawHat0_nn hLawHat0_sum (hLawHat_ac j)
      have htv_hat : tvFin (LawHatj j) LawHat0 ≤ Real.sqrt ((1 / 2) * klDivFin (LawHatj j) LawHat0) :=
        Real.le_sqrt_of_sq_le (by linarith)
      have htri1 := tvFin_triangle (Lawj j) (LawHatj j) Law0
      have htri2 := tvFin_triangle (LawHatj j) LawHat0 Law0
      rw [tvFin_comm LawHat0 Law0] at htri2
      linarith
    have _ : Nonempty (Fin D) := ⟨⟨0, by omega⟩⟩
    have hjensen := avg_sqrt_le_sqrt_avg
      (fun j : Fin D => (1 / 2) * klDivFin (LawHatj j) LawHat0)
      (fun j => mul_nonneg (by norm_num)
        (DPTheory.klDivFin_nonneg (hLawHatj_nn j) (hLawHatj_sum j) hLawHat0_nn hLawHat0_sum (hLawHat_ac j)))
    simp only [Fintype.card_fin] at hjensen
    have hsqrt_le :
        Real.sqrt ((1 / (D : ℝ)) * ∑ j : Fin D, (1 / 2) * klDivFin (LawHatj j) LawHat0) ≤
          2 * α * Real.sqrt ((n : ℝ) * L / (D : ℝ)) := by
      have hL_nn : 0 ≤ L := by
        have he : 1 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hlog : 0 < Real.log (Real.exp 1 * (n : ℝ)) := Real.log_pos (by nlinarith)
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        nlinarith
      have hrad : (1 / (D : ℝ)) * ∑ j : Fin D, (1 / 2) * klDivFin (LawHatj j) LawHat0 ≤
          (2 * α * Real.sqrt ((n : ℝ) * L / (D : ℝ))) ^ 2 := by
        rw [← Finset.mul_sum, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
        have hrhs : 2 ^ 2 * α ^ 2 * ((n : ℝ) * L / (D : ℝ)) =
            (1 / (D : ℝ)) * ((1 / 2) * (8 * (n : ℝ) * α ^ 2 * L)) := by ring
        rw [hrhs]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hkl_sum (by norm_num)) (by positivity)
      exact (Real.sqrt_le_sqrt hrad).trans_eq (Real.sqrt_sq (by positivity))
    calc (1 / (D : ℝ)) * ∑ j : Fin D, tvFin (Lawj j) Law0
        ≤ (1 / (D : ℝ)) * ∑ j : Fin D,
            (2 * (n : ℝ) * δ + Real.sqrt ((1 / 2) * klDivFin (LawHatj j) LawHat0)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => htv_j j) (by positivity)
      _ = 2 * (n : ℝ) * δ + (1 / (D : ℝ)) * ∑ j : Fin D,
            Real.sqrt ((1 / 2) * klDivFin (LawHatj j) LawHat0) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_add]
          have hcancel : (1 / (D : ℝ)) * ((D : ℝ) * (2 * (n : ℝ) * δ)) = 2 * (n : ℝ) * δ := by
            field_simp [hD_pos.ne']
          rw [hcancel]
      _ ≤ 2 * (n : ℝ) * δ + 2 * α * Real.sqrt ((n : ℝ) * L / (D : ℝ)) := by linarith
  -- Step 3: TV data processing + Pr_{P_0}[sel = j*] = 1/D
  let viewOfPadded : W × (Fin n → Sym (Option M) k) → W × BoundedMultiset M (n * k) :=
    fun wy => (wy.1, unpadFromSym (paddedShuffleHist wy.2))
  have hprob_eq : ∀ jStar : Fin D,
      (∑ Dset : Fin n → (Fin D → Bool), (∏ i : Fin n, selProd D α jStar (Dset i)) *
        ∑ wh : W × BoundedMultiset M (n * k), pmfReal (P.shuffleViewPMF Dset) wh *
          ∑ ω : ΩA, if sel wh.1 wh.2 ω = jStar then pmfReal coinA ω else 0) =
      ∑ ω : ΩA, pmfReal coinA ω *
        ∑ wy ∈ Finset.univ.filter (fun wy => sel (viewOfPadded wy).1 (viewOfPadded wy).2 ω = jStar),
          Lawj jStar wy := by
    intro jStar
    have hD_eq : ∀ Dset : Fin n → (Fin D → Bool),
        (∑ wh : W × BoundedMultiset M (n * k), pmfReal (P.shuffleViewPMF Dset) wh *
          ∑ ω : ΩA, if sel wh.1 wh.2 ω = jStar then pmfReal coinA ω else 0) =
        ∑ wy : W × (Fin n → Sym (Option M) k), pmfReal (P.paddedJointPMF Dset) wy *
          ∑ ω : ΩA, if sel (viewOfPadded wy).1 (viewOfPadded wy).2 ω = jStar then pmfReal coinA ω else 0 := by
      intro Dset
      have hview_eq : P.shuffleViewPMF Dset = (P.paddedJointPMF Dset).map viewOfPadded := by
        have h1 := P.paddedShuffleViewPMF_eq_map Dset
        have h2 : (P.paddedShuffleViewPMF Dset).map (fun wh => (wh.1, unpadFromSym wh.2)) =
            P.shuffleViewPMF Dset := by
          rw [h1, PMF.map_comp]
          have hid : (fun wh : W × Sym (Option M) (n * k) => (wh.1, unpadFromSym wh.2)) ∘
              (fun wh : W × BoundedMultiset M (n * k) => (wh.1, padToSym wh.2)) = id := by
            ext ⟨w, h⟩
            · rfl
            · exact congrArg (fun s => Multiset.count _ s.val) (unpadFromSym_padToSym h)
          rw [hid, PMF.map_id]
        rw [← h2, ShuffleProtocol.paddedShuffleViewPMF, PMF.map_comp]; rfl
      rw [hview_eq]
      let g : W × BoundedMultiset M (n * k) → ℝ := fun wh =>
        ∑ ω : ΩA, if sel wh.1 wh.2 ω = jStar then pmfReal coinA ω else 0
      change ∑ wh, pmfReal ((P.paddedJointPMF Dset).map viewOfPadded) wh * g wh =
        ∑ wy, pmfReal (P.paddedJointPMF Dset) wy * g (viewOfPadded wy)
      have hmap : ∀ wh, pmfReal ((P.paddedJointPMF Dset).map viewOfPadded) wh =
          ∑ wy, if wh = viewOfPadded wy then pmfReal (P.paddedJointPMF Dset) wy else 0 := by
        intro wh; unfold pmfReal
        rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun wy _ => by
          split_ifs <;> simp [(P.paddedJointPMF Dset).apply_ne_top wy])]
        exact Finset.sum_congr rfl fun wy _ => by split_ifs <;> simp
      simp_rw [hmap, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun wy _ => ?_
      rw [Finset.sum_eq_single (viewOfPadded wy)]
      · simp
      · intro wh _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hD_eq]
    let fObj : W × (Fin n → Sym (Option M) k) → ℝ := fun wy =>
      ∑ ω : ΩA, if sel (viewOfPadded wy).1 (viewOfPadded wy).2 ω = jStar then pmfReal coinA ω else 0
    have hlaw_id : ∀ wy,
        (∑ Dset : Fin n → (Fin D → Bool),
          (∏ i : Fin n, selProd D α jStar (Dset i)) * pmfReal (P.paddedJointPMF Dset) wy) =
        Lawj jStar wy := by
      intro wy
      unfold Lawj pFun
      have hrew : ∀ Dset : Fin n → (Fin D → Bool),
          (∏ i : Fin n, selProd D α jStar (Dset i)) * pmfReal (P.paddedJointPMF Dset) wy =
            pmfReal P.publicCoin wy.1 *
              ∏ i : Fin n, selProd D α jStar (Dset i) * pmfReal (P.paddedRandomizer i wy.1 (Dset i)) (wy.2 i) := by
        intro Dset
        rw [ShuffleProtocol.paddedJointPMF, pmfReal_jointPMF, pmfPi_real_apply, Finset.prod_mul_distrib]
        ring
      simp_rw [hrew, ← Finset.mul_sum]
      congr 1
      exact (Fintype.prod_sum (fun i z =>
        selProd D α jStar z * pmfReal (P.paddedRandomizer i wy.1 z) (wy.2 i))).symm
    calc ∑ Dset : Fin n → (Fin D → Bool), (∏ i : Fin n, selProd D α jStar (Dset i)) *
          ∑ wy : W × (Fin n → Sym (Option M) k), pmfReal (P.paddedJointPMF Dset) wy * fObj wy
        = ∑ wy : W × (Fin n → Sym (Option M) k), Lawj jStar wy * fObj wy := by
          have h1 : ∀ Dset : Fin n → (Fin D → Bool),
              (∏ i : Fin n, selProd D α jStar (Dset i)) *
                ∑ wy : W × (Fin n → Sym (Option M) k), pmfReal (P.paddedJointPMF Dset) wy * fObj wy =
              ∑ wy : W × (Fin n → Sym (Option M) k),
                ((∏ i : Fin n, selProd D α jStar (Dset i)) * pmfReal (P.paddedJointPMF Dset) wy) * fObj wy := by
            intro Dset; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun wy _ => by ring
          simp_rw [h1]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun wy _ => ?_
          rw [← Finset.sum_mul, hlaw_id wy]
      _ = ∑ ω : ΩA, pmfReal coinA ω *
            ∑ wy ∈ Finset.univ.filter (fun wy => sel (viewOfPadded wy).1 (viewOfPadded wy).2 ω = jStar),
              Lawj jStar wy := by
          have h2 : ∀ wy, Lawj jStar wy * fObj wy =
              ∑ ω : ΩA, pmfReal coinA ω *
                (if sel (viewOfPadded wy).1 (viewOfPadded wy).2 ω = jStar then Lawj jStar wy else 0) := by
            intro wy; unfold fObj; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
          simp_rw [h2]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [← Finset.mul_sum, ← Finset.sum_filter]
  have hdp_j : ∀ jStar : Fin D,
      (∑ ω : ΩA, pmfReal coinA ω *
        ∑ wy ∈ Finset.univ.filter (fun wy => sel (viewOfPadded wy).1 (viewOfPadded wy).2 ω = jStar),
          Lawj jStar wy) ≤
      (∑ ω : ΩA, pmfReal coinA ω *
        ∑ wy ∈ Finset.univ.filter (fun wy => sel (viewOfPadded wy).1 (viewOfPadded wy).2 ω = jStar),
          Law0 wy) + tvFin (Lawj jStar) Law0 := by
    intro jStar
    have hω : ∀ ω : ΩA,
        (∑ wy ∈ Finset.univ.filter (fun wy => sel (viewOfPadded wy).1 (viewOfPadded wy).2 ω = jStar),
          Lawj jStar wy) ≤
        (∑ wy ∈ Finset.univ.filter (fun wy => sel (viewOfPadded wy).1 (viewOfPadded wy).2 ω = jStar),
          Law0 wy) + tvFin (Lawj jStar) Law0 := by
      intro ω
      have htv := abs_sum_sub_le_tvFin (hLawj_sum jStar) hLaw0_sum
        (Finset.univ.filter (fun wy => sel (viewOfPadded wy).1 (viewOfPadded wy).2 ω = jStar))
      linarith [(abs_le.mp htv).2]
    calc ∑ ω : ΩA, pmfReal coinA ω *
          ∑ wy ∈ Finset.univ.filter (fun wy => sel (viewOfPadded wy).1 (viewOfPadded wy).2 ω = jStar),
            Lawj jStar wy
        ≤ ∑ ω : ΩA, pmfReal coinA ω *
            ((∑ wy ∈ Finset.univ.filter (fun wy => sel (viewOfPadded wy).1 (viewOfPadded wy).2 ω = jStar),
              Law0 wy) + tvFin (Lawj jStar) Law0) :=
          Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hω ω) (pmfReal_nonneg _ _)
      _ = (∑ ω : ΩA, pmfReal coinA ω *
            ∑ wy ∈ Finset.univ.filter (fun wy => sel (viewOfPadded wy).1 (viewOfPadded wy).2 ω = jStar),
              Law0 wy) + tvFin (Lawj jStar) Law0 := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, pmfReal_sum_one, one_mul]
  have hnull_sum :
      ∑ jStar : Fin D, ∑ ω : ΩA, pmfReal coinA ω *
        ∑ wy ∈ Finset.univ.filter (fun wy => sel (viewOfPadded wy).1 (viewOfPadded wy).2 ω = jStar),
          Law0 wy = 1 := by
    rw [Finset.sum_comm]
    have hinner : ∀ ω : ΩA,
        (∑ jStar : Fin D, pmfReal coinA ω *
          ∑ wy ∈ Finset.univ.filter (fun wy => sel (viewOfPadded wy).1 (viewOfPadded wy).2 ω = jStar),
            Law0 wy) = pmfReal coinA ω := by
      intro ω
      rw [← Finset.mul_sum]
      have hpart : ∑ jStar : Fin D,
          ∑ wy ∈ Finset.univ.filter (fun wy => sel (viewOfPadded wy).1 (viewOfPadded wy).2 ω = jStar),
            Law0 wy = ∑ wy : W × (Fin n → Sym (Option M) k), Law0 wy := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun wy _ => by simp
      rw [hpart, hLaw0_sum, mul_one]
    simp_rw [hinner]
    exact pmfReal_sum_one _
  simp_rw [hprob_eq]
  calc (1 / (D : ℝ)) * ∑ jStar : Fin D, ∑ ω : ΩA, pmfReal coinA ω *
        ∑ wy ∈ Finset.univ.filter (fun wy => sel (viewOfPadded wy).1 (viewOfPadded wy).2 ω = jStar),
          Lawj jStar wy
      ≤ (1 / (D : ℝ)) * ∑ jStar : Fin D,
          ((∑ ω : ΩA, pmfReal coinA ω *
            ∑ wy ∈ Finset.univ.filter (fun wy => sel (viewOfPadded wy).1 (viewOfPadded wy).2 ω = jStar),
              Law0 wy) + tvFin (Lawj jStar) Law0) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun jStar _ => hdp_j jStar) (by positivity)
    _ = 1 / (D : ℝ) + (1 / (D : ℝ)) * ∑ jStar : Fin D, tvFin (Lawj jStar) Law0 := by
        rw [Finset.sum_add_distrib, mul_add, hnull_sum, mul_one]
    _ ≤ 1 / (D : ℝ) + 2 * (n : ℝ) * δ + 2 * α * Real.sqrt ((n : ℝ) * L / (D : ℝ)) := by
        linarith

/-- **Theorem 2 — Distributional Attribute Selection (`thm:selection`, Part 1)**:
Let `n ≥ 2`, `D ≥ 16`, `k ≥ 1`, `ε ≥ 0`, `0 ≤ δ ≤ 1 / (16 n)`, and `α ∈ (0, 1/2]`.
Any single-round `k`-message `(ε, δ)`-shuffle DP protocol with finite-seed randomized analyzer
(`([Fintype ΩA])`; see `thm_2_attribute_selection_dist_kernel` for arbitrary Markov kernels
without `[Fintype ΩA]`) identifying the unique coordinate of mean `1/2 + α` (i.e., distributional
additive error `< α`) with probability `≥ 2/3` satisfies
`n * α^2 * (ε + k * log (e * n)) ≥ (25 / 1024) * D > D / 41`. -/
theorem thm_2_attribute_selection_dist
    {W M ΩA : Type*} [Fintype W] [Fintype M] [DecidableEq M] [Fintype ΩA]
    {n k D : ℕ} (hn : 2 ≤ n) (hD : 16 ≤ D) (hk : 1 ≤ k)
    (P : ShuffleProtocol (Fin D → Bool) W M n k)
    (coinA : PMF ΩA) (sel : W → BoundedMultiset M (n * k) → ΩA → Fin D)
    {ε δ α : ℝ} (hDP : P.IsShuffleDP ε δ) (hδ : δ ≤ 1 / (16 * (n : ℝ)))
    (hα0 : 0 < α) (hα1 : α ≤ 1 / 2)
    (hsucc : ∀ jStar : Fin D,
      (2 / 3 : ℝ) ≤ ∑ Dset : Fin n → (Fin D → Bool), (∏ i : Fin n, selProd D α jStar (Dset i)) *
        ∑ wh : W × BoundedMultiset M (n * k), pmfReal (P.shuffleViewPMF Dset) wh *
          ∑ ω : ΩA, if sel wh.1 wh.2 ω = jStar then pmfReal coinA ω else 0) :
    let L := ε + (k : ℝ) * Real.log (Real.exp 1 * (n : ℝ))
    (25 / 1024 : ℝ) * (D : ℝ) ≤ (n : ℝ) * α ^ 2 * L ∧
      (D : ℝ) / 41 < (n : ℝ) * α ^ 2 * L := by
  intro L
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_nn : 0 ≤ L := by
    have he : 1 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog : 0 < Real.log (Real.exp 1 * (n : ℝ)) := Real.log_pos (by nlinarith)
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    nlinarith [hDP.2.1]
  have hub := selection_ident_prob_le hn (by omega) hk P coinA sel hDP hα0.le hα1
  have hlb : (2 / 3 : ℝ) ≤ (1 / (D : ℝ)) * ∑ jStar : Fin D,
      ∑ Dset : Fin n → (Fin D → Bool), (∏ i : Fin n, selProd D α jStar (Dset i)) *
        ∑ wh : W × BoundedMultiset M (n * k), pmfReal (P.shuffleViewPMF Dset) wh *
          ∑ ω : ΩA, if sel wh.1 wh.2 ω = jStar then pmfReal coinA ω else 0 := by
    calc (2 / 3 : ℝ)
        = (1 / (D : ℝ)) * ∑ _jStar : Fin D, (2 / 3 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hD_pos.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hsucc j) (by positivity)
  have hD16 : 1 / (D : ℝ) ≤ 1 / 16 := by
    have h16 : (16 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    exact one_div_le_one_div_of_le (by norm_num) h16
  have h2nδ : 2 * (n : ℝ) * δ ≤ 1 / 8 := by
    have := mul_le_mul_of_nonneg_left hδ (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ))
    have hsimp : 2 * (n : ℝ) * (1 / (16 * (n : ℝ))) = 1 / 8 := by field_simp [hn_pos.ne']; ring
    linarith
  have hge516 : (5 / 16 : ℝ) ≤ 2 * α * Real.sqrt ((n : ℝ) * L / (D : ℝ)) := by linarith
  have hsq : (5 / 16 : ℝ) ^ 2 ≤ (2 * α * Real.sqrt ((n : ℝ) * L / (D : ℝ))) ^ 2 := by
    nlinarith [hge516, mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * α)
      (Real.sqrt_nonneg ((n : ℝ) * L / (D : ℝ)))]
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hsq
  have hmain : (25 / 1024 : ℝ) * (D : ℝ) ≤ (n : ℝ) * α ^ 2 * L := by
    have hmul := mul_le_mul_of_nonneg_right hsq hD_pos.le
    have hrhs : 2 ^ 2 * α ^ 2 * ((n : ℝ) * L / (D : ℝ)) * (D : ℝ) =
        4 * ((n : ℝ) * α ^ 2 * L) := by field_simp [hD_pos.ne']; ring
    linarith
  exact ⟨hmain, by nlinarith⟩

/-- Empirical coordinate mean `x̄_j = (1/n) ∑_{i=1}^n 1[D_i(j) = true]` for `{0, 1}^D`. -/
noncomputable def empAttrMean {n D : ℕ} (Dset : Fin n → (Fin D → Bool)) (j : Fin D) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, if Dset i j then (1 : ℝ) else 0

/-- **Theorem 2 — Empirical Attribute Selection (`thm:selection`, Part 2)**:
Under `n ≥ 2`, `D ≥ 16`, `k ≥ 1`, `ε ≥ 0`, `0 ≤ δ ≤ 1 / (16 n)`, `α ∈ (0, 1/2]`, and
`α ≥ √(8 * log (6 * D) / n)`: any single-round `k`-message `(ε, δ)`-shuffle DP protocol
with finite-seed randomized analyzer (`[Fintype ΩA]`; see `thm_2_attribute_selection_emp_kernel`
for arbitrary Markov kernels without `[Fintype ΩA]`) achieving empirical additive error `≤ α / 2`
with probability `≥ 2/3` on every dataset satisfies
`n * α^2 * (ε + k * log (e * n)) ≥ (25 / 1024) * D > D / 41`. -/
theorem thm_2_attribute_selection_emp
    {W M ΩA : Type*} [Fintype W] [Fintype M] [DecidableEq M] [Fintype ΩA]
    {n k D : ℕ} (hn : 2 ≤ n) (hD : 16 ≤ D) (hk : 1 ≤ k)
    (P : ShuffleProtocol (Fin D → Bool) W M n k)
    (coinA : PMF ΩA) (sel : W → BoundedMultiset M (n * k) → ΩA → Fin D)
    {ε δ α : ℝ} (hDP : P.IsShuffleDP ε δ) (hδ : δ ≤ 1 / (16 * (n : ℝ)))
    (hα0 : 0 < α) (hα1 : α ≤ 1 / 2)
    (hα_hoeff : Real.sqrt (8 * Real.log (6 * (D : ℝ)) / (n : ℝ)) ≤ α)
    (hemp_succ : ∀ Dset : Fin n → (Fin D → Bool),
      (2 / 3 : ℝ) ≤ ∑ wh : W × BoundedMultiset M (n * k), pmfReal (P.shuffleViewPMF Dset) wh *
        ∑ ω : ΩA, if (∀ j : Fin D, empAttrMean Dset j - empAttrMean Dset (sel wh.1 wh.2 ω) ≤ α / 2)
          then pmfReal coinA ω else 0) :
    let L := ε + (k : ℝ) * Real.log (Real.exp 1 * (n : ℝ))
    (25 / 1024 : ℝ) * (D : ℝ) ≤ (n : ℝ) * α ^ 2 * L ∧
      (D : ℝ) / 41 < (n : ℝ) * α ^ 2 * L := by
  classical
  intro L
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_nn : 0 ≤ L := by
    have he : 1 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog : 0 < Real.log (Real.exp 1 * (n : ℝ)) := Real.log_pos (by nlinarith)
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    nlinarith [hDP.2.1]
  have hexp_le_6D : Real.exp (-(n : ℝ) * α ^ 2 / 8) ≤ 1 / (6 * (D : ℝ)) := by
    have h6D_gt1 : 1 < 6 * (D : ℝ) := by
      have : (16 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
      linarith
    have hlog_pos : 0 ≤ 8 * Real.log (6 * (D : ℝ)) / (n : ℝ) :=
      div_nonneg (mul_nonneg (by norm_num) (Real.log_pos h6D_gt1).le) hn_pos.le
    have hsq := sq_le_sq' (by linarith [Real.sqrt_nonneg (8 * Real.log (6 * (D : ℝ)) / (n : ℝ))]) hα_hoeff
    rw [Real.sq_sqrt hlog_pos] at hsq
    have hmul : 8 * Real.log (6 * (D : ℝ)) ≤ (n : ℝ) * α ^ 2 := by
      have := mul_le_mul_of_nonneg_left hsq hn_pos.le
      have hcancel : (n : ℝ) * (8 * Real.log (6 * (D : ℝ)) / (n : ℝ)) = 8 * Real.log (6 * (D : ℝ)) := by
        field_simp [hn_pos.ne']
      linarith
    have hneg : -(n : ℝ) * α ^ 2 / 8 ≤ -Real.log (6 * (D : ℝ)) := by linarith
    calc Real.exp (-(n : ℝ) * α ^ 2 / 8)
        ≤ Real.exp (-Real.log (6 * (D : ℝ))) := Real.exp_le_exp.mpr hneg
      _ = (Real.exp (Real.log (6 * (D : ℝ))))⁻¹ := Real.exp_neg _
      _ = 1 / (6 * (D : ℝ)) := by rw [Real.exp_log (by linarith), one_div]
  -- Show for every jStar, Pr_{D ~ P_{jStar}^n}[sel = jStar] ≥ 1/2 via Hoeffding union bound
  have hident_half : ∀ jStar : Fin D,
      (1 / 2 : ℝ) ≤ ∑ Dset : Fin n → (Fin D → Bool), (∏ i : Fin n, selProd D α jStar (Dset i)) *
        ∑ wh : W × BoundedMultiset M (n * k), pmfReal (P.shuffleViewPMF Dset) wh *
          ∑ ω : ΩA, if sel wh.1 wh.2 ω = jStar then pmfReal coinA ω else 0 := by
    intro jStar
    -- Marginalization lemma for coordinate j under i.i.d. selProd D α jStar
    have hcoord_marg : ∀ (j : Fin D) (pred : (Fin n → Bool) → Prop) [DecidablePred pred],
        (∑ Dset : Fin n → (Fin D → Bool),
          if pred (fun i => Dset i j) then ∏ i : Fin n, selProd D α jStar (Dset i) else 0) =
        ∑ x : Fin n → Bool,
          if pred x then ∏ i : Fin n, bernBit (if j = jStar then 1 / 2 + α else 1 / 2) (x i) else 0 := by
      intro j pred _
      -- Split each Dset into (fun i => Dset i j) and the remaining coordinates
      let pbit : Bool → ℝ := bernBit (if j = jStar then 1 / 2 + α else 1 / 2)
      have hbit_eq : ∀ b : Bool, selBit α jStar j b = pbit b := by
        intro b; unfold selBit pbit bernBit DPTheory.signBool
        by_cases hj : j = jStar <;> cases b <;> simp [hj] <;> ring
      -- For each fixed x : Fin n → Bool, sum over Dset with (fun i => Dset i j) = x
      have hfiber : ∀ x : Fin n → Bool,
          (∑ Dset : Fin n → (Fin D → Bool),
            if (fun i => Dset i j) = x then ∏ i : Fin n, selProd D α jStar (Dset i) else 0) =
          ∏ i : Fin n, pbit (x i) := by
        intro x
        have hrew : ∀ Dset : Fin n → (Fin D → Bool),
            (if (fun i => Dset i j) = x then ∏ i : Fin n, selProd D α jStar (Dset i) else 0) =
            ∏ i : Fin n, (if Dset i j = x i then selProd D α jStar (Dset i) else 0) := by
          intro Dset
          by_cases h : (fun i => Dset i j) = x
          · simp only [h, ↓reduceIte]
            refine Finset.prod_congr rfl fun i _ => ?_
            have hi : Dset i j = x i := congrFun h i
            simp [hi]
          · simp only [h, ↓reduceIte]
            have hex : ∃ i, Dset i j ≠ x i := by
              by_contra hall; push Not at hall; exact h (funext hall)
            obtain ⟨i₀, hi₀⟩ := hex
            exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])).symm
        simp_rw [hrew]
        rw [← Fintype.prod_sum (fun (i : Fin n) (z : Fin D → Bool) =>
          if z j = x i then selProd D α jStar z else 0)]
        refine Finset.prod_congr rfl fun i _ => ?_
        have h1 : ∀ z : Fin D → Bool,
            (if z j = x i then selProd D α jStar z else 0) =
            ∏ r : Fin D, (if r = j then (if z r = x i then selBit α jStar r (z r) else 0)
                          else selBit α jStar r (z r)) := by
          intro z
          unfold selProd
          rw [← Finset.mul_prod_erase Finset.univ (fun r => selBit α jStar r (z r)) (Finset.mem_univ j),
              ← Finset.mul_prod_erase Finset.univ
                (fun r => if r = j then (if z r = x i then selBit α jStar r (z r) else 0)
                          else selBit α jStar r (z r)) (Finset.mem_univ j)]
          have hrest : ∏ r ∈ Finset.univ.erase j,
                (if r = j then (if z r = x i then selBit α jStar r (z r) else 0)
                 else selBit α jStar r (z r)) =
              ∏ r ∈ Finset.univ.erase j, selBit α jStar r (z r) :=
            Finset.prod_congr rfl fun r hr => by simp [Finset.ne_of_mem_erase hr]
          rw [hrest]; simp only [↓reduceIte]; split_ifs <;> ring
        simp_rw [h1]
        rw [← Fintype.prod_sum (fun r b =>
          if r = j then (if b = x i then selBit α jStar r b else 0) else selBit α jStar r b),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        have hones : ∏ r ∈ Finset.univ.erase j, ∑ b : Bool,
            (if r = j then (if b = x i then selBit α jStar r b else 0) else selBit α jStar r b) = 1 :=
          Finset.prod_eq_one fun r hr => by
            have hne : r ≠ j := Finset.ne_of_mem_erase hr
            simp only [hne, ↓reduceIte]
            exact selBit_sum_one α jStar r
        rw [hones, mul_one]
        simp only [↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ, hbit_eq]
      calc (∑ Dset : Fin n → (Fin D → Bool),
              if pred (fun i => Dset i j) then ∏ i : Fin n, selProd D α jStar (Dset i) else 0)
          = ∑ Dset : Fin n → (Fin D → Bool), ∑ x : Fin n → Bool,
              if pred x ∧ (fun i => Dset i j) = x then ∏ i : Fin n, selProd D α jStar (Dset i) else 0 := by
            refine Finset.sum_congr rfl fun Dset _ => ?_
            rw [Finset.sum_eq_single (fun i => Dset i j)]
            · by_cases h : pred (fun i => Dset i j) <;> simp [h]
            · intro x _ hne; simp [Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ _) h
        _ = ∑ x : Fin n → Bool, ∑ Dset : Fin n → (Fin D → Bool),
              if pred x ∧ (fun i => Dset i j) = x then ∏ i : Fin n, selProd D α jStar (Dset i) else 0 :=
            Finset.sum_comm
        _ = ∑ x : Fin n → Bool, if pred x then ∏ i : Fin n, pbit (x i) else 0 := by
            refine Finset.sum_congr rfl fun x _ => ?_
            by_cases hpx : pred x
            · simp only [hpx, true_and, ↓reduceIte]; exact hfiber x
            · simp [hpx]
    -- Bad event: either empAttrMean jStar ≤ 1/2 + 3α/4, or ∃ j ≠ jStar, empAttrMean j ≥ 1/2 + α/4
    let badStar : (Fin n → (Fin D → Bool)) → Prop := fun Dset =>
      empAttrMean Dset jStar ≤ 1 / 2 + 3 * α / 4
    let badOther : Fin D → (Fin n → (Fin D → Bool)) → Prop := fun j Dset =>
      1 / 2 + α / 4 ≤ empAttrMean Dset j
    let badAny : (Fin n → (Fin D → Bool)) → Prop := fun Dset =>
      badStar Dset ∨ ∃ j : Fin D, j ≠ jStar ∧ badOther j Dset
    have hbadStar_le :
        (∑ Dset : Fin n → (Fin D → Bool), if badStar Dset then ∏ i : Fin n, selProd D α jStar (Dset i) else 0) ≤
        1 / (6 * (D : ℝ)) := by
      have hpred_eq : ∀ Dset : Fin n → (Fin D → Bool),
          badStar Dset ↔ (∑ i : Fin n, if Dset i jStar then (1 : ℝ) else 0) ≤
            (n : ℝ) * (1 / 2 + α - α / 4) := by
        intro Dset; unfold badStar empAttrMean
        rw [one_div_mul_eq_div, div_le_iff₀ hn_pos]
        constructor <;> intro h <;> linarith
      have h1 : (∑ Dset : Fin n → (Fin D → Bool),
            if badStar Dset then ∏ i : Fin n, selProd D α jStar (Dset i) else 0) =
          ∑ x : Fin n → Bool,
            if (∑ i : Fin n, if x i then (1 : ℝ) else 0) ≤ (n : ℝ) * (1 / 2 + α - α / 4)
            then ∏ i : Fin n, bernBit (1 / 2 + α) (x i) else 0 := by
        have := hcoord_marg jStar (fun x =>
          (∑ i : Fin n, if x i then (1 : ℝ) else 0) ≤ (n : ℝ) * (1 / 2 + α - α / 4))
        simp only [↓reduceIte] at this
        rw [← this]
        refine Finset.sum_congr rfl fun Dset _ => ?_
        by_cases h : badStar Dset
        · have h' := (hpred_eq Dset).mp h; simp only [h, h', ↓reduceIte]
        · have h' : ¬((∑ i : Fin n, if Dset i jStar then (1 : ℝ) else 0) ≤
              (n : ℝ) * (1 / 2 + α - α / 4)) := fun hh => h ((hpred_eq Dset).mpr hh)
          simp only [h, h', ↓reduceIte]
      rw [h1]
      have hhoeff := hoeffding_bernoulli_lower (n := n) (p := 1 / 2 + α) (u := α / 4)
        (by linarith) (by linarith) (by linarith)
      have hexp_eq : -2 * (n : ℝ) * (α / 4) ^ 2 = -(n : ℝ) * α ^ 2 / 8 := by ring
      rw [hexp_eq] at hhoeff
      exact hhoeff.trans hexp_le_6D
    have hbadOther_le : ∀ j : Fin D, j ≠ jStar →
        (∑ Dset : Fin n → (Fin D → Bool), if badOther j Dset then ∏ i : Fin n, selProd D α jStar (Dset i) else 0) ≤
        1 / (6 * (D : ℝ)) := by
      intro j hjne
      have hpred_eq : ∀ Dset : Fin n → (Fin D → Bool),
          badOther j Dset ↔ (n : ℝ) * (1 / 2 + α / 4) ≤
            ∑ i : Fin n, if Dset i j then (1 : ℝ) else 0 := by
        intro Dset; unfold badOther empAttrMean
        rw [one_div_mul_eq_div, le_div_iff₀ hn_pos]
        constructor <;> intro h <;> linarith
      have h1 : (∑ Dset : Fin n → (Fin D → Bool),
            if badOther j Dset then ∏ i : Fin n, selProd D α jStar (Dset i) else 0) =
          ∑ x : Fin n → Bool,
            if (n : ℝ) * (1 / 2 + α / 4) ≤ ∑ i : Fin n, if x i then (1 : ℝ) else 0
            then ∏ i : Fin n, bernBit (1 / 2) (x i) else 0 := by
        have := hcoord_marg j (fun x =>
          (n : ℝ) * (1 / 2 + α / 4) ≤ ∑ i : Fin n, if x i then (1 : ℝ) else 0)
        simp only [hjne, ↓reduceIte] at this
        rw [← this]
        refine Finset.sum_congr rfl fun Dset _ => ?_
        by_cases h : badOther j Dset
        · have h' := (hpred_eq Dset).mp h; simp only [h, h', ↓reduceIte]
        · have h' : ¬((n : ℝ) * (1 / 2 + α / 4) ≤ ∑ i : Fin n, if Dset i j then (1 : ℝ) else 0) :=
            fun hh => h ((hpred_eq Dset).mpr hh)
          simp only [h, h', ↓reduceIte]
      rw [h1]
      have hhoeff := hoeffding_bernoulli_upper (n := n) (p := 1 / 2) (u := α / 4)
        (by norm_num) (by norm_num) (by linarith)
      have hexp_eq : -2 * (n : ℝ) * (α / 4) ^ 2 = -(n : ℝ) * α ^ 2 / 8 := by ring
      rw [hexp_eq] at hhoeff
      exact hhoeff.trans hexp_le_6D
    -- Union bound over all D coordinates: Pr[badAny] ≤ 1/6
    have hbadAny_le :
        (∑ Dset : Fin n → (Fin D → Bool), if badAny Dset then ∏ i : Fin n, selProd D α jStar (Dset i) else 0) ≤
        1 / 6 := by
      have hpt_le : ∀ Dset : Fin n → (Fin D → Bool),
          (if badAny Dset then ∏ i : Fin n, selProd D α jStar (Dset i) else 0) ≤
          (if badStar Dset then ∏ i : Fin n, selProd D α jStar (Dset i) else 0) +
          ∑ j ∈ Finset.univ.erase jStar,
            if badOther j Dset then ∏ i : Fin n, selProd D α jStar (Dset i) else 0 := by
        intro Dset
        have hnn : 0 ≤ ∏ i : Fin n, selProd D α jStar (Dset i) :=
          Finset.prod_nonneg fun i _ => selProd_nonneg hα0.le hα1 jStar (Dset i)
        by_cases hba : badAny Dset
        · simp only [hba, ↓reduceIte]
          rcases hba with hbs | ⟨j₀, hj₀ne, hbo⟩
          · simp only [hbs, ↓reduceIte]
            have hsum_nn : 0 ≤ ∑ j ∈ Finset.univ.erase jStar,
                if badOther j Dset then ∏ i : Fin n, selProd D α jStar (Dset i) else 0 :=
              Finset.sum_nonneg fun j _ => by split_ifs <;> [exact hnn; exact le_rfl]
            linarith
          · have h1_nn : 0 ≤ if badStar Dset then ∏ i : Fin n, selProd D α jStar (Dset i) else 0 := by
              split_ifs <;> [exact hnn; exact le_rfl]
            have hmem : j₀ ∈ Finset.univ.erase jStar := Finset.mem_erase.mpr ⟨hj₀ne, Finset.mem_univ _⟩
            have hsingle : (∏ i : Fin n, selProd D α jStar (Dset i)) ≤
                ∑ j ∈ Finset.univ.erase jStar,
                  if badOther j Dset then ∏ i : Fin n, selProd D α jStar (Dset i) else 0 := by
              calc ∏ i : Fin n, selProd D α jStar (Dset i)
                  = (if badOther j₀ Dset then ∏ i : Fin n, selProd D α jStar (Dset i) else 0) := by
                    simp [hbo]
                _ ≤ ∑ j ∈ Finset.univ.erase jStar,
                      if badOther j Dset then ∏ i : Fin n, selProd D α jStar (Dset i) else 0 :=
                    Finset.single_le_sum (f := fun j =>
                      if badOther j Dset then ∏ i : Fin n, selProd D α jStar (Dset i) else 0)
                      (fun j _ => by split_ifs <;> [exact hnn; exact le_rfl]) hmem
            linarith
        · simp only [hba, ↓reduceIte]
          have h1 : 0 ≤ if badStar Dset then ∏ i : Fin n, selProd D α jStar (Dset i) else 0 := by
            split_ifs <;> [exact hnn; exact le_rfl]
          have h2 : 0 ≤ ∑ j ∈ Finset.univ.erase jStar,
              if badOther j Dset then ∏ i : Fin n, selProd D α jStar (Dset i) else 0 :=
            Finset.sum_nonneg fun j _ => by split_ifs <;> [exact hnn; exact le_rfl]
          linarith
      calc (∑ Dset : Fin n → (Fin D → Bool),
            if badAny Dset then ∏ i : Fin n, selProd D α jStar (Dset i) else 0)
          ≤ ∑ Dset : Fin n → (Fin D → Bool),
              ((if badStar Dset then ∏ i : Fin n, selProd D α jStar (Dset i) else 0) +
                ∑ j ∈ Finset.univ.erase jStar,
                  if badOther j Dset then ∏ i : Fin n, selProd D α jStar (Dset i) else 0) :=
            Finset.sum_le_sum fun Dset _ => hpt_le Dset
        _ = (∑ Dset : Fin n → (Fin D → Bool),
              if badStar Dset then ∏ i : Fin n, selProd D α jStar (Dset i) else 0) +
            ∑ j ∈ Finset.univ.erase jStar, ∑ Dset : Fin n → (Fin D → Bool),
              if badOther j Dset then ∏ i : Fin n, selProd D α jStar (Dset i) else 0 := by
            rw [Finset.sum_add_distrib, Finset.sum_comm]
        _ ≤ 1 / (6 * (D : ℝ)) + ∑ _j ∈ Finset.univ.erase jStar, (1 / (6 * (D : ℝ))) := by
            gcongr with j hj
            exact hbadOther_le j (Finset.ne_of_mem_erase hj)
        _ = 1 / (6 * (D : ℝ)) + ((D : ℝ) - 1) * (1 / (6 * (D : ℝ))) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ jStar),
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hD1 : ((D - 1 : ℕ) : ℝ) = (D : ℝ) - 1 := by
              rw [Nat.cast_sub (show 1 ≤ D by omega), Nat.cast_one]
            rw [hD1]
        _ = (D : ℝ) * (1 / (6 * (D : ℝ))) := by ring
        _ = 1 / 6 := by field_simp [hD_pos.ne']
    -- On ¬ badAny Dset, empAttrMean Dset jStar - empAttrMean Dset j > α / 2 for all j ≠ jStar,
    -- forcing sel = jStar whenever empirical error ≤ α / 2!
    have hgood_force : ∀ (Dset : Fin n → (Fin D → Bool)), ¬badAny Dset →
        (2 / 3 : ℝ) ≤ ∑ wh : W × BoundedMultiset M (n * k), pmfReal (P.shuffleViewPMF Dset) wh *
          ∑ ω : ΩA, if sel wh.1 wh.2 ω = jStar then pmfReal coinA ω else 0 := by
      intro Dset hgood
      refine (hemp_succ Dset).trans (Finset.sum_le_sum fun wh _ =>
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ => ?_) (pmfReal_nonneg _ _))
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso
        have hns : ¬badStar Dset := fun h => hgood (Or.inl h)
        have hno : ¬badOther (sel wh.1 wh.2 ω) Dset := fun h => hgood (Or.inr ⟨_, h2, h⟩)
        unfold badStar at hns; unfold badOther at hno
        have hgap := h1 jStar
        linarith
      · exact pmfReal_nonneg _ _
      · exact le_rfl
    have htot1 : ∑ Dset : Fin n → (Fin D → Bool), ∏ i : Fin n, selProd D α jStar (Dset i) = 1 := by
      rw [← Fintype.prod_sum (fun _ : Fin n => selProd D α jStar)]
      exact Finset.prod_eq_one fun _ _ => selProd_sum_one D α jStar
    have hstep :
        (2 / 3 : ℝ) * (1 - ∑ Dset : Fin n → (Fin D → Bool),
          if badAny Dset then ∏ i : Fin n, selProd D α jStar (Dset i) else 0) ≤
        ∑ Dset : Fin n → (Fin D → Bool), (∏ i : Fin n, selProd D α jStar (Dset i)) *
          ∑ wh : W × BoundedMultiset M (n * k), pmfReal (P.shuffleViewPMF Dset) wh *
            ∑ ω : ΩA, if sel wh.1 wh.2 ω = jStar then pmfReal coinA ω else 0 := by
      have hcomp : 1 - (∑ Dset : Fin n → (Fin D → Bool),
            if badAny Dset then ∏ i : Fin n, selProd D α jStar (Dset i) else 0) =
          ∑ Dset : Fin n → (Fin D → Bool),
            if ¬badAny Dset then ∏ i : Fin n, selProd D α jStar (Dset i) else 0 := by
        have hadd : (∑ Dset : Fin n → (Fin D → Bool),
              if badAny Dset then ∏ i : Fin n, selProd D α jStar (Dset i) else 0) +
            (∑ Dset : Fin n → (Fin D → Bool),
              if ¬badAny Dset then ∏ i : Fin n, selProd D α jStar (Dset i) else 0) = 1 := by
          rw [← Finset.sum_add_distrib]
          calc ∑ Dset : Fin n → (Fin D → Bool),
                ((if badAny Dset then ∏ i : Fin n, selProd D α jStar (Dset i) else 0) +
                 (if ¬badAny Dset then ∏ i : Fin n, selProd D α jStar (Dset i) else 0))
              = ∑ Dset : Fin n → (Fin D → Bool), ∏ i : Fin n, selProd D α jStar (Dset i) :=
                Finset.sum_congr rfl fun Dset _ => by by_cases h : badAny Dset <;> simp [h]
            _ = 1 := htot1
        linarith
      rw [hcomp, Finset.mul_sum]
      refine Finset.sum_le_sum fun Dset _ => ?_
      have hnn : 0 ≤ ∏ i : Fin n, selProd D α jStar (Dset i) :=
        Finset.prod_nonneg fun i _ => selProd_nonneg hα0.le hα1 jStar (Dset i)
      by_cases hgood : ¬badAny Dset
      · simp only [hgood]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (hgood_force Dset hgood) hnn
      · simp only [hgood, ↓reduceIte, mul_zero]
        exact mul_nonneg hnn (Finset.sum_nonneg fun wh _ => mul_nonneg (pmfReal_nonneg _ _)
          (Finset.sum_nonneg fun ω _ => by split_ifs <;> [exact pmfReal_nonneg _ _; exact le_rfl]))
    linarith
  -- Finish identically to distributional case (LHS ≥ 1/2 instead of 2/3)
  have hub := selection_ident_prob_le hn (by omega) hk P coinA sel hDP hα0.le hα1
  have hlb : (1 / 2 : ℝ) ≤ (1 / (D : ℝ)) * ∑ jStar : Fin D,
      ∑ Dset : Fin n → (Fin D → Bool), (∏ i : Fin n, selProd D α jStar (Dset i)) *
        ∑ wh : W × BoundedMultiset M (n * k), pmfReal (P.shuffleViewPMF Dset) wh *
          ∑ ω : ΩA, if sel wh.1 wh.2 ω = jStar then pmfReal coinA ω else 0 := by
    calc (1 / 2 : ℝ)
        = (1 / (D : ℝ)) * ∑ _jStar : Fin D, (1 / 2 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hD_pos.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hident_half j) (by positivity)
  have hD16 : 1 / (D : ℝ) ≤ 1 / 16 := by
    have h16 : (16 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    exact one_div_le_one_div_of_le (by norm_num) h16
  have h2nδ : 2 * (n : ℝ) * δ ≤ 1 / 8 := by
    have := mul_le_mul_of_nonneg_left hδ (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ))
    have hsimp : 2 * (n : ℝ) * (1 / (16 * (n : ℝ))) = 1 / 8 := by field_simp [hn_pos.ne']; ring
    linarith
  have hge516 : (5 / 16 : ℝ) ≤ 2 * α * Real.sqrt ((n : ℝ) * L / (D : ℝ)) := by linarith
  have hsq : (5 / 16 : ℝ) ^ 2 ≤ (2 * α * Real.sqrt ((n : ℝ) * L / (D : ℝ))) ^ 2 := by
    nlinarith [hge516, mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * α)
      (Real.sqrt_nonneg ((n : ℝ) * L / (D : ℝ)))]
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hsq
  have hmain : (25 / 1024 : ℝ) * (D : ℝ) ≤ (n : ℝ) * α ^ 2 * L := by
    have hmul := mul_le_mul_of_nonneg_right hsq hD_pos.le
    have hrhs : 2 ^ 2 * α ^ 2 * ((n : ℝ) * L / (D : ℝ)) * (D : ℝ) =
        4 * ((n : ℝ) * α ^ 2 * L) := by field_simp [hD_pos.ne']; ring
    linarith
  exact ⟨hmain, by nlinarith⟩

/-- **Corollary 4 (`cor:selection`, Finite Distributional Lower Bound for Selection at `α = 1/4`)**:
At `α = 1/4`, any single-round `k`-message `(ε, δ)`-shuffle DP protocol (`δ ≤ 1 / (16 n)`,
`D ≥ 16`) with a finite-seed randomized analyzer (`[Fintype ΩA]`) solving distributional
Attribute Selection with error `< 1/4` requires `n * (ε + k * log (e * n)) ≥ (25 / 64) * D`.
(See `cor_4_selection_emp_at_D_eq_n_sq` below for the empirical `D = n²` specialization;
central Exponential Mechanism upper-bound comparisons are outside these finite shuffle bounds.) -/
theorem cor_4_selection_separation
    {W M ΩA : Type*} [Fintype W] [Fintype M] [DecidableEq M] [Fintype ΩA]
    {n k D : ℕ} (hn : 2 ≤ n) (hD : 16 ≤ D) (hk : 1 ≤ k)
    (P : ShuffleProtocol (Fin D → Bool) W M n k)
    (coinA : PMF ΩA) (sel : W → BoundedMultiset M (n * k) → ΩA → Fin D)
    {ε δ : ℝ} (hDP : P.IsShuffleDP ε δ) (hδ : δ ≤ 1 / (16 * (n : ℝ)))
    (hsucc : ∀ jStar : Fin D,
      (2 / 3 : ℝ) ≤ ∑ Dset : Fin n → (Fin D → Bool), (∏ i : Fin n, selProd D (1 / 4) jStar (Dset i)) *
        ∑ wh : W × BoundedMultiset M (n * k), pmfReal (P.shuffleViewPMF Dset) wh *
          ∑ ω : ΩA, if sel wh.1 wh.2 ω = jStar then pmfReal coinA ω else 0) :
    (25 / 64 : ℝ) * (D : ℝ) ≤ (n : ℝ) * (ε + (k : ℝ) * Real.log (Real.exp 1 * (n : ℝ))) := by
  have h := (thm_2_attribute_selection_dist hn hD hk P coinA sel hDP hδ (by norm_num) (by norm_num) hsucc).1
  linarith

/-- **Remark 2 (Boundary Ties, TeX 468–470)**:
For `α ∈ (0, 1/2)`, if a single-round `k`-message `(ε, δ)`-shuffle DP protocol satisfies the
distributional Attribute Selection identification premise at every slightly larger tilt
`α + η` (`η > 0`, `α + η ≤ 1/2`)—which follows whenever non-strict distributional error `≤ α`
holds on those product tilts—then letting `η → 0+` yields the exact same bound
`(25 / 1024) * D ≤ n * α^2 * L` (and `D / 41 < n * α^2 * L`). -/
theorem rem_2_selection_boundary_ties
    {W M ΩA : Type*} [Fintype W] [Fintype M] [DecidableEq M] [Fintype ΩA]
    {n k D : ℕ} (hn : 2 ≤ n) (hD : 16 ≤ D) (hk : 1 ≤ k)
    (P : ShuffleProtocol (Fin D → Bool) W M n k)
    (coinA : PMF ΩA) (sel : W → BoundedMultiset M (n * k) → ΩA → Fin D)
    {ε δ α : ℝ} (hDP : P.IsShuffleDP ε δ) (hδ : δ ≤ 1 / (16 * (n : ℝ)))
    (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (hsucc : ∀ η : ℝ, 0 < η → α + η ≤ 1 / 2 → ∀ jStar : Fin D,
      (2 / 3 : ℝ) ≤ ∑ Dset : Fin n → (Fin D → Bool), (∏ i : Fin n, selProd D (α + η) jStar (Dset i)) *
        ∑ wh : W × BoundedMultiset M (n * k), pmfReal (P.shuffleViewPMF Dset) wh *
          ∑ ω : ΩA, if sel wh.1 wh.2 ω = jStar then pmfReal coinA ω else 0) :
    let L := ε + (k : ℝ) * Real.log (Real.exp 1 * (n : ℝ))
    (25 / 1024 : ℝ) * (D : ℝ) ≤ (n : ℝ) * α ^ 2 * L ∧
      (D : ℝ) / 41 < (n : ℝ) * α ^ 2 * L := by
  intro L
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_pos : 0 < L := by
    have he : 1 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog : 0 < Real.log (Real.exp 1 * (n : ℝ)) := Real.log_pos (by nlinarith)
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    nlinarith [hDP.2.1]
  have hmain : (25 / 1024 : ℝ) * (D : ℝ) ≤ (n : ℝ) * α ^ 2 * L := by
    by_contra hlt
    push Not at hlt
    set gap := (25 / 1024 : ℝ) * (D : ℝ) - (n : ℝ) * α ^ 2 * L
    have hgap : 0 < gap := by dsimp only [gap]; linarith
    let η : ℝ := min ((1 / 2 - α) / 2) (gap / (4 * (n : ℝ) * L))
    have hη_pos : 0 < η := lt_min (by linarith) (div_pos hgap (by positivity))
    have hη_le1 : α + η ≤ 1 / 2 := by
      have : η ≤ (1 / 2 - α) / 2 := min_le_left _ _
      linarith
    have hη_le2 : η ≤ gap / (4 * (n : ℝ) * L) := min_le_right _ _
    have hbound : (25 / 1024 : ℝ) * (D : ℝ) ≤ (n : ℝ) * (α + η) ^ 2 * L :=
      (thm_2_attribute_selection_dist hn hD hk P coinA sel hDP hδ
        (by linarith) hη_le1 (hsucc η hη_pos hη_le1)).1
    have hdiff : (n : ℝ) * (α + η) ^ 2 * L - (n : ℝ) * α ^ 2 * L ≤ gap / 2 := by
      have hfactor : (2 * α + η) ≤ 2 := by linarith
      have h1 : (n : ℝ) * (α + η) ^ 2 * L - (n : ℝ) * α ^ 2 * L =
          (n : ℝ) * L * (η * (2 * α + η)) := by ring
      rw [h1]
      have h2 : (n : ℝ) * L * (η * (2 * α + η)) ≤ (n : ℝ) * L * (η * 2) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfactor hη_pos.le) (by positivity)
      have h3 : (n : ℝ) * L * (η * 2) ≤ (n : ℝ) * L * ((gap / (4 * (n : ℝ) * L)) * 2) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hη_le2 (by norm_num)) (by positivity)
      have h4 : (n : ℝ) * L * ((gap / (4 * (n : ℝ) * L)) * 2) = gap / 2 := by
        field_simp [hn_pos.ne', hL_pos.ne']
        ring
      linarith
    dsimp only [gap] at hdiff
    linarith
  exact ⟨hmain, by nlinarith⟩

/-- **Corollary 4 (Empirical `D = n²` Specialization, TeX 501)**:
At `D = n²` (`n ≥ 4`, so `D ≥ 16`) and `α = 1/4`, whenever `√(8 * log (6 * n²) / n) ≤ 1/4`,
any single-round `k`-message `(ε, δ)`-shuffle DP protocol (`δ ≤ 1 / (16 n)`) with finite-seed
randomized analyzer achieving empirical additive error `≤ 1/8` with probability `≥ 2/3` on every
dataset satisfies `(25 / 64) * n ≤ ε + k * log (e * n)` (forcing `k = Ω(n / log n)` at constant `ε`). -/
theorem cor_4_selection_emp_at_D_eq_n_sq
    {W M ΩA : Type*} [Fintype W] [Fintype M] [DecidableEq M] [Fintype ΩA]
    {n k : ℕ} (hn : 4 ≤ n) (hk : 1 ≤ k)
    (P : ShuffleProtocol (Fin (n * n) → Bool) W M n k)
    (coinA : PMF ΩA) (sel : W → BoundedMultiset M (n * k) → ΩA → Fin (n * n))
    {ε δ : ℝ} (hDP : P.IsShuffleDP ε δ) (hδ : δ ≤ 1 / (16 * (n : ℝ)))
    (hhoeff : Real.sqrt (8 * Real.log (6 * ((n * n : ℕ) : ℝ)) / (n : ℝ)) ≤ 1 / 4)
    (hemp_succ : ∀ Dset : Fin n → (Fin (n * n) → Bool),
      (2 / 3 : ℝ) ≤ ∑ wh : W × BoundedMultiset M (n * k), pmfReal (P.shuffleViewPMF Dset) wh *
        ∑ ω : ΩA, if (∀ j : Fin (n * n), empAttrMean Dset j - empAttrMean Dset (sel wh.1 wh.2 ω) ≤ (1 / 4) / 2)
          then pmfReal coinA ω else 0) :
    (25 / 64 : ℝ) * (n : ℝ) ≤ ε + (k : ℝ) * Real.log (Real.exp 1 * (n : ℝ)) := by
  have hD : 16 ≤ n * n := by nlinarith
  have h := (thm_2_attribute_selection_emp (by omega) hD hk P coinA sel hDP hδ
    (by norm_num) (by norm_num) hhoeff hemp_succ).1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcast : ((n * n : ℕ) : ℝ) = (n : ℝ) * (n : ℝ) := by push_cast; ring
  rw [hcast] at h
  nlinarith

/-! #### Appendix C: Realizable Parity Learning via Parseval (`thm:parity`) -/

/-- Parity inner product `⟨a, s⟩ mod 2` on `Fin d → Bool`. -/
def parityBit {d : ℕ} (a s : Fin d → Bool) : Bool :=
  (Finset.univ.filter (fun j : Fin d => a j && s j)).card % 2 = 1

/-- Walsh–Fourier character `χ_s(a) = (-1)^{⟨a, s⟩}` on `Fin d → Bool`. -/
def walshChar {d : ℕ} (s a : Fin d → Bool) : ℝ :=
  ∏ j : Fin d, if s j && a j then (-1 : ℝ) else 1

lemma walshChar_eq_if_parityBit {d : ℕ} (s a : Fin d → Bool) :
    walshChar s a = if parityBit a s then (-1 : ℝ) else 1 := by
  unfold walshChar parityBit
  have hprod : ∏ j : Fin d, (if s j && a j then (-1 : ℝ) else 1) =
      (-1 : ℝ) ^ (Finset.univ.filter (fun j : Fin d => a j && s j)).card := by
    have hfilt : (Finset.univ.filter (fun j : Fin d => a j && s j)) =
        (Finset.univ.filter (fun j : Fin d => s j && a j)) := by
      ext j; simp [Bool.and_comm]
    rw [hfilt, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  rw [hprod]
  rcases Nat.mod_two_eq_zero_or_one (Finset.univ.filter (fun j : Fin d => a j && s j)).card with h0 | h1
  · have hne : (Finset.univ.filter (fun j : Fin d => a j && s j)).card % 2 ≠ 1 := by omega
    simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact Even.neg_one_pow (Nat.even_iff.mpr h0)
  · simp only [h1, decide_true, ↓reduceIte]
    exact Odd.neg_one_pow (Nat.odd_iff.mpr h1)

/-- Walsh character orthogonality: `∑ s, χ_s(a) * χ_s(b) = if a = b then 2^d else 0`. -/
theorem walshChar_orthog {d : ℕ} (a b : Fin d → Bool) :
    ∑ s : Fin d → Bool, walshChar s a * walshChar s b =
      if a = b then (2 : ℝ) ^ d else 0 := by
  unfold walshChar
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (j : Fin d) (sj : Bool) =>
    (if sj && a j then (-1 : ℝ) else 1) * (if sj && b j then (-1 : ℝ) else 1))]
  have hcoord : ∀ j : Fin d,
      (∑ sj : Bool, (if sj && a j then (-1 : ℝ) else 1) * (if sj && b j then (-1 : ℝ) else 1)) =
        if a j = b j then (2 : ℝ) else 0 := by
    intro j
    rw [Fintype.sum_bool]
    cases a j <;> cases b j <;> norm_num
  simp_rw [hcoord]
  by_cases hab : a = b
  · subst hab; simp
  · simp only [hab, ↓reduceIte]
    have hex : ∃ j, a j ≠ b j := by
      by_contra hall; push Not at hall; exact hab (funext hall)
    obtain ⟨j₀, hj₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])

/-- **Parseval's Identity on `{0, 1}^d`**:
`∑ s, (2^{-d} ∑ a, χ_s(a) f(a))^2 = 2^{-d} ∑ a, f(a)^2`. -/
theorem parseval_boolean_cube {d : ℕ} (f : (Fin d → Bool) → ℝ) :
    ∑ s : Fin d → Bool, ((1 / (2 : ℝ) ^ d) * ∑ a : Fin d → Bool, walshChar s a * f a) ^ 2 =
      (1 / (2 : ℝ) ^ d) * ∑ a : Fin d → Bool, (f a) ^ 2 := by
  have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have hexpand : ∀ s : Fin d → Bool,
      ((1 / (2 : ℝ) ^ d) * ∑ a : Fin d → Bool, walshChar s a * f a) ^ 2 =
        (1 / (2 : ℝ) ^ d) ^ 2 * ∑ a : Fin d → Bool, ∑ b : Fin d → Bool,
          (walshChar s a * walshChar s b) * (f a * f b) := by
    intro s
    rw [mul_pow, sq (∑ a, walshChar s a * f a), Finset.sum_mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  simp_rw [hexpand, ← Finset.mul_sum]
  have hswap :
      (∑ s : Fin d → Bool, ∑ a : Fin d → Bool, ∑ b : Fin d → Bool,
        (walshChar s a * walshChar s b) * (f a * f b)) =
      ∑ a : Fin d → Bool, ∑ b : Fin d → Bool,
        (∑ s : Fin d → Bool, walshChar s a * walshChar s b) * (f a * f b) := by
    calc ∑ s : Fin d → Bool, ∑ a : Fin d → Bool, ∑ b : Fin d → Bool,
          (walshChar s a * walshChar s b) * (f a * f b)
        = ∑ a : Fin d → Bool, ∑ s : Fin d → Bool, ∑ b : Fin d → Bool,
            (walshChar s a * walshChar s b) * (f a * f b) := Finset.sum_comm
      _ = ∑ a : Fin d → Bool, ∑ b : Fin d → Bool, ∑ s : Fin d → Bool,
            (walshChar s a * walshChar s b) * (f a * f b) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ a : Fin d → Bool, ∑ b : Fin d → Bool,
            (∑ s : Fin d → Bool, walshChar s a * walshChar s b) * (f a * f b) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => (Finset.sum_mul _ _ _).symm
  rw [hswap]
  simp_rw [walshChar_orthog]
  have hdiag : ∀ a : Fin d → Bool,
      (∑ b : Fin d → Bool, (if a = b then (2 : ℝ) ^ d else 0) * (f a * f b)) =
        (2 : ℝ) ^ d * (f a) ^ 2 := by
    intro a
    rw [Finset.sum_eq_single a]
    · simp [sq]
    · intro b _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ a) h
  simp_rw [hdiag, ← Finset.mul_sum]
  field_simp [h2d_pos.ne']

/-- **Parity `χ²` Contraction via Parseval** (Appendix C, proof of Theorem 3):
for any `(Γ + 1, 0)`-dominated family `μ : ((Fin d → Bool) × Bool) → Y → ℝ`,
`∑ s : Fin d → Bool, chiSqFin (M_s) (M_null) ≤ (Γ + 1) / 2`. -/
theorem parity_chi2_contraction {d : ℕ} {Y : Type*} [Fintype Y]
    {Γ : ℝ} (hΓ : 0 ≤ Γ)
    (q : Y → ℝ) (hq_nn : ∀ y, 0 ≤ q y) (hq_sum : ∑ y : Y, q y = 1)
    (μ : ((Fin d → Bool) × Bool) → Y → ℝ)
    (hμ_nn : ∀ x y, 0 ≤ μ x y)
    (hdom : ∀ x y, μ x y ≤ (Γ + 1) * q y) :
    let M_s : (Fin d → Bool) → Y → ℝ := fun s y =>
      (1 / (2 : ℝ) ^ d) * ∑ a : Fin d → Bool, μ (a, parityBit a s) y
    let M_null : Y → ℝ := fun y =>
      (1 / (2 : ℝ) ^ d) * ∑ a : Fin d → Bool, (μ (a, false) y + μ (a, true) y) / 2
    ∑ s : Fin d → Bool, chiSqFin (M_s s) M_null ≤ (Γ + 1) / 2 := by
  intro M_s M_null
  have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have hpt : ∀ y : Y,
      ∑ s : Fin d → Bool, (M_s s y - M_null y) ^ 2 / M_null y ≤ ((Γ + 1) / 2) * q y := by
    intro y
    let fy : (Fin d → Bool) → ℝ := fun a => (μ (a, false) y - μ (a, true) y) / 2
    have hdiff : ∀ s : Fin d → Bool,
        M_s s y - M_null y = (1 / (2 : ℝ) ^ d) * ∑ a : Fin d → Bool, walshChar s a * fy a := by
      intro s
      unfold M_s M_null
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [walshChar_eq_if_parityBit s a]
      simp only [fy]
      cases parityBit a s <;> simp <;> ring
    have hparseval : ∑ s : Fin d → Bool, (M_s s y - M_null y) ^ 2 =
        (1 / (2 : ℝ) ^ d) * ∑ a : Fin d → Bool, (fy a) ^ 2 := by
      simp_rw [hdiff]; exact parseval_boolean_cube fy
    have hfy_sq : ∀ a : Fin d → Bool,
        (fy a) ^ 2 ≤ ((Γ + 1) * q y / 2) * ((μ (a, false) y + μ (a, true) y) / 2) := by
      intro a
      have h0 := hμ_nn (a, false) y
      have h1 := hμ_nn (a, true) y
      have hd0 := hdom (a, false) y
      have hd1 := hdom (a, true) y
      have habs1 : |μ (a, false) y - μ (a, true) y| ≤ (Γ + 1) * q y := abs_le.mpr ⟨by linarith, by linarith⟩
      have habs2 : |μ (a, false) y - μ (a, true) y| ≤ μ (a, false) y + μ (a, true) y :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have hsq_le : (μ (a, false) y - μ (a, true) y) ^ 2 ≤
          ((Γ + 1) * q y) * (μ (a, false) y + μ (a, true) y) := by
        rw [← sq_abs]
        calc |μ (a, false) y - μ (a, true) y| ^ 2
            = |μ (a, false) y - μ (a, true) y| * |μ (a, false) y - μ (a, true) y| := sq _
          _ ≤ ((Γ + 1) * q y) * (μ (a, false) y + μ (a, true) y) :=
              mul_le_mul habs1 habs2 (abs_nonneg _) (mul_nonneg (by linarith) (hq_nn y))
      simp only [fy]; linarith
    have hsum_sq : ∑ s : Fin d → Bool, (M_s s y - M_null y) ^ 2 ≤
        ((Γ + 1) * q y / 2) * M_null y := by
      rw [hparseval]
      calc (1 / (2 : ℝ) ^ d) * ∑ a : Fin d → Bool, (fy a) ^ 2
          ≤ (1 / (2 : ℝ) ^ d) * ∑ a : Fin d → Bool,
              ((Γ + 1) * q y / 2) * ((μ (a, false) y + μ (a, true) y) / 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hfy_sq a) (by positivity)
        _ = ((Γ + 1) * q y / 2) * M_null y := by
            rw [← Finset.mul_sum]; unfold M_null; ring
    have hMnull_nn : 0 ≤ M_null y :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ =>
        div_nonneg (add_nonneg (hμ_nn (a, false) y) (hμ_nn (a, true) y)) (by norm_num))
    rcases eq_or_lt_of_le hMnull_nn with hM0 | hMpos
    · rw [← hM0]; simp; exact mul_nonneg (by linarith) (hq_nn y)
    · rw [← Finset.sum_div, div_le_iff₀ hMpos]
      linarith
  calc ∑ s : Fin d → Bool, chiSqFin (M_s s) M_null
      = ∑ y : Y, ∑ s : Fin d → Bool, (M_s s y - M_null y) ^ 2 / M_null y := by
        unfold chiSqFin; exact Finset.sum_comm
    _ ≤ ∑ y : Y, ((Γ + 1) / 2) * q y := Finset.sum_le_sum fun y _ => hpt y
    _ = ((Γ + 1) / 2) * ∑ y : Y, q y := (Finset.mul_sum _ _ _).symm
    _ = (Γ + 1) / 2 := by rw [hq_sum, mul_one]

/-- Parity sample distribution `P_s` on `(Fin d → Bool) × Bool`:
`a ~ Unif({0,1}^d)` and `b = parityBit a s`. -/
noncomputable def paritySampleDist (d : ℕ) (s : Fin d → Bool) (x : (Fin d → Bool) × Bool) : ℝ :=
  if x.2 = parityBit x.1 s then 1 / (2 : ℝ) ^ d else 0

/-- Null sample distribution on `(Fin d → Bool) × Bool`: uniform on both `a` and `b`. -/
noncomputable def parityNullDist (d : ℕ) (_x : (Fin d → Bool) × Bool) : ℝ :=
  1 / (2 : ℝ) ^ (d + 1)

lemma paritySampleDist_nonneg (d : ℕ) (s : Fin d → Bool) (x : (Fin d → Bool) × Bool) :
    0 ≤ paritySampleDist d s x := by
  unfold paritySampleDist; split_ifs <;> positivity

lemma paritySampleDist_sum_one (d : ℕ) (s : Fin d → Bool) :
    ∑ x : (Fin d → Bool) × Bool, paritySampleDist d s x = 1 := by
  rw [Fintype.sum_prod_type]
  have h1 : ∀ a : Fin d → Bool, ∑ b : Bool, paritySampleDist d s (a, b) = 1 / (2 : ℝ) ^ d := by
    intro a; unfold paritySampleDist; rw [Fintype.sum_bool]
    cases parityBit a s <;> simp
  simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  field_simp [hpos.ne']

lemma parityNullDist_pos (d : ℕ) (x : (Fin d → Bool) × Bool) :
    0 < parityNullDist d x := by
  unfold parityNullDist; positivity

lemma parityNullDist_sum_one (d : ℕ) :
    ∑ x : (Fin d → Bool) × Bool, parityNullDist d x = 1 := by
  unfold parityNullDist
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  field_simp [hpos.ne']

/-- **Theorem 3 (`thm:parity`, Realizable Parity Learning; Self-Contained Re-Proof of CGKM21 Theorem 1.10)**:
For any public-coin single-round `k`-message `(ε, δ)`-shuffle DP protocol `P` on `{0,1}^d × {0,1}`
with `n ≥ 2`, `k ≥ 1`, `ε ≥ 0`, `0 ≤ δ ≤ 1 / (8 n)`, and `d ≥ 4`, and any finite-seed randomized
analyzer (`[Fintype ΩA]`; see `thm_3_parity_learning_kernel` for arbitrary Markov kernels without
`[Fintype ΩA]`) recovering a uniformly random parity secret `s ∈ {0,1}^d` with probability `≥ 2/3`:
1. `n * (Γ + 1) > 2^(d - 1)` where `Γ = exp ε * choose (n * k) k`;
2. `n > 2^((d - 1)/(k + 1)) / exp((k + ε)/(k + 1))`. -/
theorem thm_3_parity_learning
    {W M ΩA : Type*} [Fintype W] [Fintype M] [DecidableEq M] [Fintype ΩA]
    {n k d : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hd : 4 ≤ d)
    (P : ShuffleProtocol ((Fin d → Bool) × Bool) W M n k)
    (coinA : PMF ΩA) (learner : W → BoundedMultiset M (n * k) → ΩA → (Fin d → Bool))
    {ε δ : ℝ} (hDP : P.IsShuffleDP ε δ) (hδ : δ ≤ 1 / (8 * (n : ℝ)))
    (hsucc : (2 / 3 : ℝ) ≤ (1 / (2 : ℝ) ^ d) * ∑ s : Fin d → Bool,
      ∑ Dset : Fin n → ((Fin d → Bool) × Bool), (∏ i : Fin n, paritySampleDist d s (Dset i)) *
        ∑ wh : W × BoundedMultiset M (n * k), pmfReal (P.shuffleViewPMF Dset) wh *
          ∑ ω : ΩA, if learner wh.1 wh.2 ω = s then pmfReal coinA ω else 0) :
    let Γ := Real.exp ε * (Nat.choose (n * k) k : ℝ)
    (2 : ℝ) ^ (d - 1) < (n : ℝ) * (Γ + 1) ∧
    (2 : ℝ) ^ (((d : ℝ) - 1) / ((k : ℝ) + 1)) / Real.exp (((k : ℝ) + ε) / ((k : ℝ) + 1)) < (n : ℝ) := by
  classical
  intro Γ
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have hε : 0 ≤ ε := hDP.2.1
  -- Lemma 1 & Lemma 2
  let X₀ : Fin n → ((Fin d → Bool) × Bool) := fun _ => (fun _ => false, false)
  obtain ⟨Q, _, hExcess, hLogLt⟩ := lemma1_public_coin_domination hn hk P hDP X₀
  have hΓ_nn : 0 ≤ Γ := mul_nonneg (Real.exp_nonneg ε) (Nat.cast_nonneg _)
  let pFun : Fin n → W → ((Fin d → Bool) × Bool) → Sym (Option M) k → ℝ :=
    fun i w x y => pmfReal (P.paddedRandomizer i w x) y
  let qFun : W → Sym (Option M) k → ℝ := fun w y => pmfReal (Q w) y
  have hClip := lemma2_q_redistribution_clipping
    (pmfReal P.publicCoin) (fun w => pmfReal_nonneg _ _)
    pFun (fun i w x y => pmfReal_nonneg _ _) (fun i w x => pmfReal_sum_one _)
    qFun (fun w y => pmfReal_nonneg _ _) (fun w => pmfReal_sum_one _)
    hΓ_nn (fun i x => (hExcess i x).2)
  let μFun : Fin n → W → ((Fin d → Bool) × Bool) → Sym (Option M) k → ℝ :=
    fun i w x => redistributedDensity (pFun i w x) (qFun w) Γ
  -- Laws under P_s and P_null
  let LawNull : W × (Fin n → Sym (Option M) k) → ℝ := fun wy =>
    pmfReal P.publicCoin wy.1 * ∏ i : Fin n, ∑ x, parityNullDist d x * pFun i wy.1 x (wy.2 i)
  let LawS : (Fin d → Bool) → W × (Fin n → Sym (Option M) k) → ℝ := fun s wy =>
    pmfReal P.publicCoin wy.1 * ∏ i : Fin n, ∑ x, paritySampleDist d s x * pFun i wy.1 x (wy.2 i)
  let Mnull : Fin n → W → Sym (Option M) k → ℝ := fun i w y =>
    ∑ x, parityNullDist d x * μFun i w x y
  let Ms : Fin n → W → (Fin d → Bool) → Sym (Option M) k → ℝ := fun i w s y =>
    ∑ x, paritySampleDist d s x * μFun i w x y
  let LawHatNull : W × (Fin n → Sym (Option M) k) → ℝ := fun wy =>
    pmfReal P.publicCoin wy.1 * ∏ i : Fin n, Mnull i wy.1 (wy.2 i)
  let LawHatS : (Fin d → Bool) → W × (Fin n → Sym (Option M) k) → ℝ := fun s wy =>
    pmfReal P.publicCoin wy.1 * ∏ i : Fin n, Ms i wy.1 s (wy.2 i)
  -- Identify Mnull and Ms with parity_chi2_contraction's definitions
  have hMnull_eq : ∀ i w y, Mnull i w y =
      (1 / (2 : ℝ) ^ d) * ∑ a : Fin d → Bool, (μFun i w (a, false) y + μFun i w (a, true) y) / 2 := by
    intro i w y; unfold Mnull parityNullDist
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_bool, pow_succ]; ring
  have hMs_eq : ∀ i w s y, Ms i w s y =
      (1 / (2 : ℝ) ^ d) * ∑ a : Fin d → Bool, μFun i w (a, parityBit a s) y := by
    intro i w s y; unfold Ms paritySampleDist
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_bool]
    cases parityBit a s <;> simp
  -- Nonneg, sum_one, and absolute continuity
  have hMnull_nn : ∀ i w y, 0 ≤ Mnull i w y := fun i w y =>
    Finset.sum_nonneg fun x _ => mul_nonneg (parityNullDist_pos d x).le ((hClip.1 i w x).1 y)
  have hMnull_sum : ∀ i w, ∑ y : Sym (Option M) k, Mnull i w y = 1 := by
    intro i w; unfold Mnull; rw [Finset.sum_comm]
    have h1 : ∀ x, ∑ y : Sym (Option M) k, parityNullDist d x * μFun i w x y = parityNullDist d x :=
      fun x => by rw [← Finset.mul_sum, (hClip.1 i w x).2.1, mul_one]
    simp_rw [h1]; exact parityNullDist_sum_one d
  have hMs_nn : ∀ i w s y, 0 ≤ Ms i w s y := fun i w s y =>
    Finset.sum_nonneg fun x _ => mul_nonneg (paritySampleDist_nonneg d s x) ((hClip.1 i w x).1 y)
  have hMs_sum : ∀ i w s, ∑ y : Sym (Option M) k, Ms i w s y = 1 := by
    intro i w s; unfold Ms; rw [Finset.sum_comm]
    have h1 : ∀ x, ∑ y : Sym (Option M) k, paritySampleDist d s x * μFun i w x y = paritySampleDist d s x :=
      fun x => by rw [← Finset.mul_sum, (hClip.1 i w x).2.1, mul_one]
    simp_rw [h1]; exact paritySampleDist_sum_one d s
  have hMs_ac : ∀ i w s y, Mnull i w y = 0 → Ms i w s y = 0 := by
    intro i w s y h0
    unfold Mnull at h0; unfold Ms
    refine Finset.sum_eq_zero fun x _ => ?_
    have hterm0 : parityNullDist d x * μFun i w x y = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun x' _ =>
        mul_nonneg (parityNullDist_pos d x').le ((hClip.1 i w x').1 y))).mp h0 x (Finset.mem_univ x)
    have hμ0 : μFun i w x y = 0 := (mul_eq_zero.mp hterm0).resolve_left (parityNullDist_pos d x).ne'
    simp [hμ0]
  have hLawNull_sum : ∑ wy : W × (Fin n → Sym (Option M) k), LawNull wy = 1 := by
    unfold LawNull; rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum]
    have h1 : ∀ w, ∑ Y : Fin n → Sym (Option M) k,
        ∏ i : Fin n, ∑ x, parityNullDist d x * pFun i w x (Y i) = 1 := by
      intro w
      rw [← Fintype.prod_sum (fun i y => ∑ x, parityNullDist d x * pFun i w x y)]
      refine Finset.prod_eq_one fun i _ => ?_
      rw [Finset.sum_comm]
      have h2 : ∀ x, ∑ y : Sym (Option M) k, parityNullDist d x * pFun i w x y = parityNullDist d x :=
        fun x => by rw [← Finset.mul_sum, pmfReal_sum_one, mul_one]
      simp_rw [h2]; exact parityNullDist_sum_one d
    simp_rw [h1, mul_one]; exact pmfReal_sum_one _
  have hLawS_sum : ∀ s, ∑ wy : W × (Fin n → Sym (Option M) k), LawS s wy = 1 := by
    intro s; unfold LawS; rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum]
    have h1 : ∀ w, ∑ Y : Fin n → Sym (Option M) k,
        ∏ i : Fin n, ∑ x, paritySampleDist d s x * pFun i w x (Y i) = 1 := by
      intro w
      rw [← Fintype.prod_sum (fun i y => ∑ x, paritySampleDist d s x * pFun i w x y)]
      refine Finset.prod_eq_one fun i _ => ?_
      rw [Finset.sum_comm]
      have h2 : ∀ x, ∑ y : Sym (Option M) k, paritySampleDist d s x * pFun i w x y = paritySampleDist d s x :=
        fun x => by rw [← Finset.mul_sum, pmfReal_sum_one, mul_one]
      simp_rw [h2]; exact paritySampleDist_sum_one d s
    simp_rw [h1, mul_one]; exact pmfReal_sum_one _
  have hLawHatNull_nn : ∀ wy, 0 ≤ LawHatNull wy := fun wy =>
    mul_nonneg (pmfReal_nonneg _ _) (Finset.prod_nonneg fun i _ => hMnull_nn i wy.1 (wy.2 i))
  have hLawHatNull_sum : ∑ wy : W × (Fin n → Sym (Option M) k), LawHatNull wy = 1 := by
    unfold LawHatNull; rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum]
    have h1 : ∀ w, ∑ Y : Fin n → Sym (Option M) k, ∏ i : Fin n, Mnull i w (Y i) = 1 := by
      intro w; rw [← Fintype.prod_sum (fun i y => Mnull i w y)]
      exact Finset.prod_eq_one fun i _ => hMnull_sum i w
    simp_rw [h1, mul_one]; exact pmfReal_sum_one _
  have hLawHatS_nn : ∀ s wy, 0 ≤ LawHatS s wy := fun s wy =>
    mul_nonneg (pmfReal_nonneg _ _) (Finset.prod_nonneg fun i _ => hMs_nn i wy.1 s (wy.2 i))
  have hLawHatS_sum : ∀ s, ∑ wy : W × (Fin n → Sym (Option M) k), LawHatS s wy = 1 := by
    intro s; unfold LawHatS; rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum]
    have h1 : ∀ w, ∑ Y : Fin n → Sym (Option M) k, ∏ i : Fin n, Ms i w s (Y i) = 1 := by
      intro w; rw [← Fintype.prod_sum (fun i y => Ms i w s y)]
      exact Finset.prod_eq_one fun i _ => hMs_sum i w s
    simp_rw [h1, mul_one]; exact pmfReal_sum_one _
  have hLawHat_ac : ∀ s wy, LawHatNull wy = 0 → LawHatS s wy = 0 := by
    intro s wy h0
    unfold LawHatNull at h0; unfold LawHatS
    rcases mul_eq_zero.mp h0 with hw0 | hp0
    · simp [hw0]
    · obtain ⟨i, _, hi0⟩ := Finset.prod_eq_zero_iff.mp hp0
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (hMs_ac i wy.1 s (wy.2 i) hi0), mul_zero]
  -- Step 1: ∑_s KL(LawHatS s ‖ LawHatNull) ≤ n * (Γ + 1) / 2
  have hkl_sum : ∑ s : Fin d → Bool, klDivFin (LawHatS s) LawHatNull ≤ (n : ℝ) * ((Γ + 1) / 2) := by
    have hkl_s : ∀ s : Fin d → Bool,
        klDivFin (LawHatS s) LawHatNull =
          ∑ w : W, pmfReal P.publicCoin w * ∑ i : Fin n, klDivFin (Ms i w s) (Mnull i w) := by
      intro s
      have hs := klDivFin_joint_same_marginal
        (pmfReal P.publicCoin) (fun w => pmfReal_nonneg _ _)
        (p := fun w (Y : Fin n → Sym (Option M) k) => ∏ i : Fin n, Ms i w s (Y i))
        (q := fun w (Y : Fin n → Sym (Option M) k) => ∏ i : Fin n, Mnull i w (Y i))
      change klDivFin
          (fun wy : W × (Fin n → Sym (Option M) k) => pmfReal P.publicCoin wy.1 * ∏ i, Ms i wy.1 s (wy.2 i))
          (fun wy : W × (Fin n → Sym (Option M) k) => pmfReal P.publicCoin wy.1 * ∏ i, Mnull i wy.1 (wy.2 i)) = _
      rw [hs]
      refine Finset.sum_congr rfl fun w _ => ?_
      congr 1
      exact klDivFin_prod_eq_sum
        (fun i => Ms i w s) (fun i => Mnull i w)
        (fun i => hMs_nn i w s) (fun i => hMs_sum i w s)
        (fun i => hMnull_nn i w) (fun i y => hMs_ac i w s y)
    simp_rw [hkl_s]
    have hswap :
        (∑ s : Fin d → Bool, ∑ w : W, pmfReal P.publicCoin w * ∑ i : Fin n, klDivFin (Ms i w s) (Mnull i w)) =
        ∑ w : W, pmfReal P.publicCoin w * ∑ i : Fin n, ∑ s : Fin d → Bool, klDivFin (Ms i w s) (Mnull i w) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← Finset.mul_sum, Finset.sum_comm]
    rw [hswap]
    have hinner : ∀ w i, ∑ s : Fin d → Bool, klDivFin (Ms i w s) (Mnull i w) ≤ (Γ + 1) / 2 := by
      intro w i
      have hchi := parity_chi2_contraction hΓ_nn (qFun w)
        (fun y => pmfReal_nonneg _ _) (pmfReal_sum_one _)
        (fun x => μFun i w x) (fun x => (hClip.1 i w x).1) (fun x => (hClip.1 i w x).2.2)
      have heq_chi : (∑ s : Fin d → Bool, chiSqFin (Ms i w s) (Mnull i w)) =
          ∑ s : Fin d → Bool,
            chiSqFin (fun y => (1 / (2 : ℝ) ^ d) * ∑ a : Fin d → Bool, μFun i w (a, parityBit a s) y)
                     (fun y => (1 / (2 : ℝ) ^ d) * ∑ a : Fin d → Bool,
                        (μFun i w (a, false) y + μFun i w (a, true) y) / 2) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        congr 1 <;> [ext y; ext y]
        · exact hMs_eq i w s y
        · exact hMnull_eq i w y
      calc ∑ s : Fin d → Bool, klDivFin (Ms i w s) (Mnull i w)
          ≤ ∑ s : Fin d → Bool, chiSqFin (Ms i w s) (Mnull i w) :=
            Finset.sum_le_sum fun s _ =>
              DPTheory.klDivFin_le_chiSqFin (hMs_nn i w s) (hMs_sum i w s)
                (hMnull_nn i w) (hMnull_sum i w) (fun y => hMs_ac i w s y)
        _ ≤ (Γ + 1) / 2 := heq_chi ▸ hchi
    calc ∑ w : W, pmfReal P.publicCoin w * ∑ i : Fin n, ∑ s : Fin d → Bool, klDivFin (Ms i w s) (Mnull i w)
        ≤ ∑ w : W, pmfReal P.publicCoin w * ∑ _i : Fin n, ((Γ + 1) / 2) :=
          Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ => hinner w i) (pmfReal_nonneg _ _)
      _ = (n : ℝ) * ((Γ + 1) / 2) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← Finset.sum_mul, pmfReal_sum_one, one_mul]
  -- Step 2: Average TV bound ≤ 2 n δ + √(n (Γ + 1) / (4 * 2^d))
  have htv_avg :
      (1 / (2 : ℝ) ^ d) * ∑ s : Fin d → Bool, tvFin (LawS s) LawNull ≤
        2 * (n : ℝ) * δ + Real.sqrt ((n : ℝ) * (Γ + 1) / (4 * (2 : ℝ) ^ d)) := by
    have htv_s : ∀ s : Fin d → Bool,
        tvFin (LawS s) LawNull ≤ 2 * (n : ℝ) * δ + Real.sqrt ((1 / 2) * klDivFin (LawHatS s) LawHatNull) := by
      intro s
      have hc1 : tvFin (LawS s) (LawHatS s) ≤ (n : ℝ) * δ :=
        hClip.2.2.2 (paritySampleDist d s) (paritySampleDist_nonneg d s) (paritySampleDist_sum_one d s)
      have hc0 : tvFin LawNull LawHatNull ≤ (n : ℝ) * δ :=
        hClip.2.2.2 (parityNullDist d) (fun x => (parityNullDist_pos d x).le) (parityNullDist_sum_one d)
      have hpinsk := DPTheory.tvFin_sq_le_half_klDivFin
        (hLawHatS_nn s) (hLawHatS_sum s) hLawHatNull_nn hLawHatNull_sum (hLawHat_ac s)
      have htv_hat : tvFin (LawHatS s) LawHatNull ≤ Real.sqrt ((1 / 2) * klDivFin (LawHatS s) LawHatNull) :=
        Real.le_sqrt_of_sq_le (by linarith)
      have htri1 := tvFin_triangle (LawS s) (LawHatS s) LawNull
      have htri2 := tvFin_triangle (LawHatS s) LawHatNull LawNull
      rw [tvFin_comm LawHatNull LawNull] at htri2
      linarith
    have hjensen := avg_sqrt_le_sqrt_avg
      (fun s : Fin d → Bool => (1 / 2) * klDivFin (LawHatS s) LawHatNull)
      (fun s => mul_nonneg (by norm_num)
        (DPTheory.klDivFin_nonneg (hLawHatS_nn s) (hLawHatS_sum s) hLawHatNull_nn hLawHatNull_sum (hLawHat_ac s)))
    have hcard : (Fintype.card (Fin d → Bool) : ℝ) = (2 : ℝ) ^ d := by simp
    rw [hcard] at hjensen
    have hrad : (1 / (2 : ℝ) ^ d) * ∑ s : Fin d → Bool, (1 / 2) * klDivFin (LawHatS s) LawHatNull ≤
        (n : ℝ) * (Γ + 1) / (4 * (2 : ℝ) ^ d) := by
      rw [← Finset.mul_sum]
      have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hkl_sum (by norm_num : (0 : ℝ) ≤ 1 / 2))
        (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ d)
      have h2 : (1 / (2 : ℝ) ^ d) * ((1 / 2) * ((n : ℝ) * ((Γ + 1) / 2))) =
          (n : ℝ) * (Γ + 1) / (4 * (2 : ℝ) ^ d) := by ring
      linarith
    have hsqrt_le := hjensen.trans (Real.sqrt_le_sqrt hrad)
    calc (1 / (2 : ℝ) ^ d) * ∑ s : Fin d → Bool, tvFin (LawS s) LawNull
        ≤ (1 / (2 : ℝ) ^ d) * ∑ s : Fin d → Bool,
            (2 * (n : ℝ) * δ + Real.sqrt ((1 / 2) * klDivFin (LawHatS s) LawHatNull)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => htv_s s) (by positivity)
      _ = 2 * (n : ℝ) * δ + (1 / (2 : ℝ) ^ d) * ∑ s : Fin d → Bool,
            Real.sqrt ((1 / 2) * klDivFin (LawHatS s) LawHatNull) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
              Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_add]
          have hcancel : (1 / (2 : ℝ) ^ d) * ((2 : ℝ) ^ d * (2 * (n : ℝ) * δ)) = 2 * (n : ℝ) * δ := by
            field_simp [h2d_pos.ne']
          rw [hcancel]
      _ ≤ 2 * (n : ℝ) * δ + Real.sqrt ((n : ℝ) * (Γ + 1) / (4 * (2 : ℝ) ^ d)) := by linarith
  -- Step 3: TV data processing: Pr[learner = s] ≤ 2^{-d} + 2 n δ + √(n (Γ + 1) / (4 * 2^d))
  let viewOfPadded : W × (Fin n → Sym (Option M) k) → W × BoundedMultiset M (n * k) :=
    fun wy => (wy.1, unpadFromSym (paddedShuffleHist wy.2))
  have hprob_eq : ∀ s : Fin d → Bool,
      (∑ Dset : Fin n → ((Fin d → Bool) × Bool), (∏ i : Fin n, paritySampleDist d s (Dset i)) *
        ∑ wh : W × BoundedMultiset M (n * k), pmfReal (P.shuffleViewPMF Dset) wh *
          ∑ ω : ΩA, if learner wh.1 wh.2 ω = s then pmfReal coinA ω else 0) =
      ∑ ω : ΩA, pmfReal coinA ω *
        ∑ wy ∈ Finset.univ.filter (fun wy => learner (viewOfPadded wy).1 (viewOfPadded wy).2 ω = s),
          LawS s wy := by
    intro s
    have hD_eq : ∀ Dset : Fin n → ((Fin d → Bool) × Bool),
        (∑ wh : W × BoundedMultiset M (n * k), pmfReal (P.shuffleViewPMF Dset) wh *
          ∑ ω : ΩA, if learner wh.1 wh.2 ω = s then pmfReal coinA ω else 0) =
        ∑ wy : W × (Fin n → Sym (Option M) k), pmfReal (P.paddedJointPMF Dset) wy *
          ∑ ω : ΩA, if learner (viewOfPadded wy).1 (viewOfPadded wy).2 ω = s then pmfReal coinA ω else 0 := by
      intro Dset
      have hview_eq : P.shuffleViewPMF Dset = (P.paddedJointPMF Dset).map viewOfPadded := by
        have h1 := P.paddedShuffleViewPMF_eq_map Dset
        have h2 : (P.paddedShuffleViewPMF Dset).map (fun wh => (wh.1, unpadFromSym wh.2)) =
            P.shuffleViewPMF Dset := by
          rw [h1, PMF.map_comp]
          have hid : (fun wh : W × Sym (Option M) (n * k) => (wh.1, unpadFromSym wh.2)) ∘
              (fun wh : W × BoundedMultiset M (n * k) => (wh.1, padToSym wh.2)) = id := by
            ext ⟨w, h⟩
            · rfl
            · exact congrArg (fun s => Multiset.count _ s.val) (unpadFromSym_padToSym h)
          rw [hid, PMF.map_id]
        rw [← h2, ShuffleProtocol.paddedShuffleViewPMF, PMF.map_comp]; rfl
      rw [hview_eq]
      let g : W × BoundedMultiset M (n * k) → ℝ := fun wh =>
        ∑ ω : ΩA, if learner wh.1 wh.2 ω = s then pmfReal coinA ω else 0
      change ∑ wh, pmfReal ((P.paddedJointPMF Dset).map viewOfPadded) wh * g wh =
        ∑ wy, pmfReal (P.paddedJointPMF Dset) wy * g (viewOfPadded wy)
      have hmap : ∀ wh, pmfReal ((P.paddedJointPMF Dset).map viewOfPadded) wh =
          ∑ wy, if wh = viewOfPadded wy then pmfReal (P.paddedJointPMF Dset) wy else 0 := by
        intro wh; unfold pmfReal
        rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun wy _ => by
          split_ifs <;> simp [(P.paddedJointPMF Dset).apply_ne_top wy])]
        exact Finset.sum_congr rfl fun wy _ => by split_ifs <;> simp
      simp_rw [hmap, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun wy _ => ?_
      rw [Finset.sum_eq_single (viewOfPadded wy)]
      · simp
      · intro wh _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hD_eq]
    let fObj : W × (Fin n → Sym (Option M) k) → ℝ := fun wy =>
      ∑ ω : ΩA, if learner (viewOfPadded wy).1 (viewOfPadded wy).2 ω = s then pmfReal coinA ω else 0
    have hlaw_id : ∀ wy,
        (∑ Dset : Fin n → ((Fin d → Bool) × Bool),
          (∏ i : Fin n, paritySampleDist d s (Dset i)) * pmfReal (P.paddedJointPMF Dset) wy) =
        LawS s wy := by
      intro wy; unfold LawS pFun
      have hrew : ∀ Dset : Fin n → ((Fin d → Bool) × Bool),
          (∏ i : Fin n, paritySampleDist d s (Dset i)) * pmfReal (P.paddedJointPMF Dset) wy =
            pmfReal P.publicCoin wy.1 *
              ∏ i : Fin n, paritySampleDist d s (Dset i) * pmfReal (P.paddedRandomizer i wy.1 (Dset i)) (wy.2 i) := by
        intro Dset
        rw [ShuffleProtocol.paddedJointPMF, pmfReal_jointPMF, pmfPi_real_apply, Finset.prod_mul_distrib]
        ring
      simp_rw [hrew, ← Finset.mul_sum]; congr 1
      exact (Fintype.prod_sum (fun i x =>
        paritySampleDist d s x * pmfReal (P.paddedRandomizer i wy.1 x) (wy.2 i))).symm
    calc ∑ Dset : Fin n → ((Fin d → Bool) × Bool), (∏ i : Fin n, paritySampleDist d s (Dset i)) *
          ∑ wy : W × (Fin n → Sym (Option M) k), pmfReal (P.paddedJointPMF Dset) wy * fObj wy
        = ∑ wy : W × (Fin n → Sym (Option M) k), LawS s wy * fObj wy := by
          have h1 : ∀ Dset : Fin n → ((Fin d → Bool) × Bool),
              (∏ i : Fin n, paritySampleDist d s (Dset i)) *
                ∑ wy : W × (Fin n → Sym (Option M) k), pmfReal (P.paddedJointPMF Dset) wy * fObj wy =
              ∑ wy : W × (Fin n → Sym (Option M) k),
                ((∏ i : Fin n, paritySampleDist d s (Dset i)) * pmfReal (P.paddedJointPMF Dset) wy) * fObj wy := by
            intro Dset; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun wy _ => by ring
          simp_rw [h1]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun wy _ => ?_
          rw [← Finset.sum_mul, hlaw_id wy]
      _ = ∑ ω : ΩA, pmfReal coinA ω *
            ∑ wy ∈ Finset.univ.filter (fun wy => learner (viewOfPadded wy).1 (viewOfPadded wy).2 ω = s),
              LawS s wy := by
          have h2 : ∀ wy, LawS s wy * fObj wy =
              ∑ ω : ΩA, pmfReal coinA ω *
                (if learner (viewOfPadded wy).1 (viewOfPadded wy).2 ω = s then LawS s wy else 0) := by
            intro wy; unfold fObj; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
          simp_rw [h2]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [← Finset.mul_sum, ← Finset.sum_filter]
  have hdp_s : ∀ s : Fin d → Bool,
      (∑ ω : ΩA, pmfReal coinA ω *
        ∑ wy ∈ Finset.univ.filter (fun wy => learner (viewOfPadded wy).1 (viewOfPadded wy).2 ω = s),
          LawS s wy) ≤
      (∑ ω : ΩA, pmfReal coinA ω *
        ∑ wy ∈ Finset.univ.filter (fun wy => learner (viewOfPadded wy).1 (viewOfPadded wy).2 ω = s),
          LawNull wy) + tvFin (LawS s) LawNull := by
    intro s
    have hω : ∀ ω : ΩA,
        (∑ wy ∈ Finset.univ.filter (fun wy => learner (viewOfPadded wy).1 (viewOfPadded wy).2 ω = s),
          LawS s wy) ≤
        (∑ wy ∈ Finset.univ.filter (fun wy => learner (viewOfPadded wy).1 (viewOfPadded wy).2 ω = s),
          LawNull wy) + tvFin (LawS s) LawNull := by
      intro ω
      have htv := abs_sum_sub_le_tvFin (hLawS_sum s) hLawNull_sum
        (Finset.univ.filter (fun wy => learner (viewOfPadded wy).1 (viewOfPadded wy).2 ω = s))
      linarith [(abs_le.mp htv).2]
    calc ∑ ω : ΩA, pmfReal coinA ω *
          ∑ wy ∈ Finset.univ.filter (fun wy => learner (viewOfPadded wy).1 (viewOfPadded wy).2 ω = s),
            LawS s wy
        ≤ ∑ ω : ΩA, pmfReal coinA ω *
            ((∑ wy ∈ Finset.univ.filter (fun wy => learner (viewOfPadded wy).1 (viewOfPadded wy).2 ω = s),
              LawNull wy) + tvFin (LawS s) LawNull) :=
          Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hω ω) (pmfReal_nonneg _ _)
      _ = _ := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, pmfReal_sum_one, one_mul]
  have hnull_sum :
      ∑ s : Fin d → Bool, ∑ ω : ΩA, pmfReal coinA ω *
        ∑ wy ∈ Finset.univ.filter (fun wy => learner (viewOfPadded wy).1 (viewOfPadded wy).2 ω = s),
          LawNull wy = 1 := by
    rw [Finset.sum_comm]
    have hinner : ∀ ω : ΩA,
        (∑ s : Fin d → Bool, pmfReal coinA ω *
          ∑ wy ∈ Finset.univ.filter (fun wy => learner (viewOfPadded wy).1 (viewOfPadded wy).2 ω = s),
            LawNull wy) = pmfReal coinA ω := by
      intro ω; rw [← Finset.mul_sum]
      have hpart : ∑ s : Fin d → Bool,
          ∑ wy ∈ Finset.univ.filter (fun wy => learner (viewOfPadded wy).1 (viewOfPadded wy).2 ω = s),
            LawNull wy = ∑ wy : W × (Fin n → Sym (Option M) k), LawNull wy := by
        simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun wy _ => by simp
      rw [hpart, hLawNull_sum, mul_one]
    simp_rw [hinner]; exact pmfReal_sum_one _
  have hsucc_ub : (2 / 3 : ℝ) ≤ 1 / (2 : ℝ) ^ d + 2 * (n : ℝ) * δ +
      Real.sqrt ((n : ℝ) * (Γ + 1) / (4 * (2 : ℝ) ^ d)) := by
    simp_rw [hprob_eq] at hsucc
    have hstep :
        (1 / (2 : ℝ) ^ d) * ∑ s : Fin d → Bool, ∑ ω : ΩA, pmfReal coinA ω *
          ∑ wy ∈ Finset.univ.filter (fun wy => learner (viewOfPadded wy).1 (viewOfPadded wy).2 ω = s),
            LawS s wy ≤
        1 / (2 : ℝ) ^ d + (1 / (2 : ℝ) ^ d) * ∑ s : Fin d → Bool, tvFin (LawS s) LawNull := by
      calc _ ≤ (1 / (2 : ℝ) ^ d) * ∑ s : Fin d → Bool,
              ((∑ ω : ΩA, pmfReal coinA ω *
                ∑ wy ∈ Finset.univ.filter (fun wy => learner (viewOfPadded wy).1 (viewOfPadded wy).2 ω = s),
                  LawNull wy) + tvFin (LawS s) LawNull) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => hdp_s s) (by positivity)
        _ = 1 / (2 : ℝ) ^ d + (1 / (2 : ℝ) ^ d) * ∑ s : Fin d → Bool, tvFin (LawS s) LawNull := by
            rw [Finset.sum_add_distrib, mul_add, hnull_sum, mul_one]
    linarith
  have h2d16 : 1 / (2 : ℝ) ^ d ≤ 1 / 16 := by
    have hpow : (16 : ℝ) ≤ (2 : ℝ) ^ d := by
      calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
        _ ≤ (2 : ℝ) ^ d := by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hd
    exact one_div_le_one_div_of_le (by norm_num) hpow
  have h2nδ : 2 * (n : ℝ) * δ ≤ 1 / 4 := by
    have := mul_le_mul_of_nonneg_left hδ (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ))
    have hsimp : 2 * (n : ℝ) * (1 / (8 * (n : ℝ))) = 1 / 4 := by field_simp [hn_pos.ne']; ring
    linarith
  have hge1748 : (17 / 48 : ℝ) ≤ Real.sqrt ((n : ℝ) * (Γ + 1) / (4 * (2 : ℝ) ^ d)) := by linarith
  have hsq : (17 / 48 : ℝ) ^ 2 ≤ (n : ℝ) * (Γ + 1) / (4 * (2 : ℝ) ^ d) := by
    have h1 := sq_le_sq' (by linarith [Real.sqrt_nonneg ((n : ℝ) * (Γ + 1) / (4 * (2 : ℝ) ^ d))]) hge1748
    rwa [Real.sq_sqrt (by positivity)] at h1
  have hpart1 : (2 : ℝ) ^ (d - 1) < (n : ℝ) * (Γ + 1) := by
    have hmul := mul_le_mul_of_nonneg_right hsq (by positivity : 0 ≤ 4 * (2 : ℝ) ^ d)
    have hrhs : (n : ℝ) * (Γ + 1) / (4 * (2 : ℝ) ^ d) * (4 * (2 : ℝ) ^ d) = (n : ℝ) * (Γ + 1) := by
      field_simp [h2d_pos.ne']
    have hpow_eq : (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) := by
      have : d = (d - 1) + 1 := by omega
      conv_lhs => rw [this]
      rw [pow_succ, mul_comm]
    have hpos_d1 : (0 : ℝ) < (2 : ℝ) ^ (d - 1) := by positivity
    nlinarith
  refine ⟨hpart1, ?_⟩
  -- Part 2: n > 2^((d-1)/(k+1)) / exp((k+ε)/(k+1)) using Γ + 1 < exp ε * (e * n)^k
  have hΓ1_lt : Γ + 1 < Real.exp ε * (Real.exp 1 * (n : ℝ)) ^ k := by
    have h1 := Real.exp_lt_exp.mpr hLogLt
    rw [Real.exp_log (by linarith), Real.exp_add, Real.exp_natCast_mul,
        Real.exp_log (by positivity : 0 < Real.exp 1 * (n : ℝ))] at h1
    exact h1
  have hpow_nk1 : (2 : ℝ) ^ (d - 1) < (n : ℝ) ^ (k + 1) * Real.exp ((k : ℝ) + ε) := by
    have h1 : (n : ℝ) * (Γ + 1) < (n : ℝ) * (Real.exp ε * (Real.exp 1 * (n : ℝ)) ^ k) :=
      mul_lt_mul_of_pos_left hΓ1_lt hn_pos
    have h2 : (n : ℝ) * (Real.exp ε * (Real.exp 1 * (n : ℝ)) ^ k) =
        (n : ℝ) ^ (k + 1) * Real.exp ((k : ℝ) + ε) := by
      rw [mul_pow, ← Real.exp_natCast_mul, mul_one, pow_succ, Real.exp_add]
      ring
    linarith
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hlog_ineq : Real.log ((2 : ℝ) ^ (((d : ℝ) - 1) / ((k : ℝ) + 1)) /
      Real.exp (((k : ℝ) + ε) / ((k : ℝ) + 1))) < Real.log (n : ℝ) := by
    have hlog_pow := Real.log_lt_log (by positivity) hpow_nk1
    rw [Real.log_pow, Real.log_mul (pow_pos hn_pos (k + 1)).ne' (Real.exp_pos _).ne',
        Real.log_pow, Real.log_exp] at hlog_pow
    have hd_sub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one]
    rw [hd_sub, Nat.cast_add, Nat.cast_one] at hlog_pow
    rw [Real.log_div (Real.rpow_pos_of_pos (by norm_num) _).ne' (Real.exp_pos _).ne',
        Real.log_rpow (by norm_num : (0 : ℝ) < 2), Real.log_exp]
    have hdiv := div_lt_div_of_pos_right (show ((d : ℝ) - 1) * Real.log 2 - ((k : ℝ) + ε) <
        ((k : ℝ) + 1) * Real.log (n : ℝ) by linarith) hk1_pos
    have hL : (((d : ℝ) - 1) * Real.log 2 - ((k : ℝ) + ε)) / ((k : ℝ) + 1) =
        ((d : ℝ) - 1) / ((k : ℝ) + 1) * Real.log 2 - ((k : ℝ) + ε) / ((k : ℝ) + 1) := by ring
    have hR : ((k : ℝ) + 1) * Real.log (n : ℝ) / ((k : ℝ) + 1) = Real.log (n : ℝ) := by
      field_simp [hk1_pos.ne']
    linarith
  have hexp_lt := Real.exp_lt_exp.mpr hlog_ineq
  rwa [Real.exp_log (div_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.exp_pos _)),
       Real.exp_log hn_pos] at hexp_lt

end HoeffdingSelectionAndParity

/-!
## Section 5b: Arbitrary Measurable Randomized Analyzer Lifts (Eliminating `[Fintype ΩA]`)

Over finite public-coin and message spaces `W, M`, the shuffled view space
`W × BoundedMultiset M (n * k)` is finite. We remove the `[Fintype ΩA]` restriction from all
vector-mean, selection, and parity lower bounds:

1. **Vector Mean Estimation (arbitrary probability-measure kernels into `ℝ^d`)**:
   Using extended nonnegative squared error (`ℝ≥0∞`), unreachable views contribute `0 * ⊤ = 0`
   and views with infinite second moment contribute `⊤`. For every view `(w, h)`, the conditional
   barycenter `u ↦ (j ↦ ∫ z, z j ∂(A w h))` is a deterministic estimator whose squared error
   never exceeds the extended nonnegative squared error of `A w h` (`sqL2Dist_barycenter_le_lintegral`).
   This lifts `thm_1_biased_vector_mean_mse`, `thm_A1_sharpened_pop_mse`,
   `thm_A1_sharpened_emp_mse`, and all four branches of Corollary 1 to arbitrary probability-measure
   kernels `A : W → BoundedMultiset M (n * k) → Measure (Fin d → ℝ)` (and, via
   `estMSEAtENN_pushforward`, to any measurable randomized post-processing on any probability space
   `(ΩA, μA)`—including continuous noise or infinite-support discrete noise).

2. **Finite-Output Attribute Selection & Parity Learning (arbitrary Markov kernels)**:
   Any Markov kernel `K : W → BoundedMultiset M (n * k) → PMF β` into a finite output type `β`
   (including the pushforward `pushforwardPMF` of any measurable analyzer on an arbitrary
   probability space `(ΩA, μA)`) is realized by a finite-view random table `pmfPiFintype`
   indexed by `W × BoundedMultiset M (n * k)`. This lifts `thm_2_attribute_selection_dist`,
   `thm_2_attribute_selection_emp`, and `thm_3_parity_learning` to arbitrary Markov kernels
   without `[Fintype ΩA]`.
-/

section ArbitraryAnalyzerLifts

/-- Conditional barycenter (coordinatewise expectation) of an arbitrary probability-measure
analyzer kernel `A : W → BoundedMultiset M (n * k) → Measure (Fin d → ℝ)`. -/
noncomputable def barycenterEst {W M : Type*} {n k d : ℕ}
    (A : W → BoundedMultiset M (n * k) → Measure (Fin d → ℝ))
    (w : W) (h : BoundedMultiset M (n * k)) (j : Fin d) : ℝ :=
  ∫ u, u j ∂(A w h)

/-- Extended nonnegative (`ℝ≥0∞`) expected squared `ℓ₂` error of an arbitrary probability-measure
analyzer kernel `A` against target `v` on dataset `D`. Handles unreachable views (`0 * ⊤ = 0`)
and infinite second moments (`⊤`) without integrability assumptions. -/
noncomputable def estMSEAtENN {W M : Type*} [Fintype W] [Fintype M] [DecidableEq M]
    {n k d : ℕ} (P : ShuffleProtocol (Fin d → Bool) W M n k)
    (A : W → BoundedMultiset M (n * k) → Measure (Fin d → ℝ))
    (D : Fin n → (Fin d → Bool)) (v : Fin d → ℝ) : ℝ≥0∞ :=
  ∑ wh : W × BoundedMultiset M (n * k),
    P.shuffleViewPMF D wh * ∫⁻ u, ENNReal.ofReal (sqL2Dist d u v) ∂(A wh.1 wh.2)

/-- Extended nonnegative (`ℝ≥0∞`) population MSE `E_{D ~ π_θ^n, Π, A}[‖μ̂ - μ(θ)‖₂²]` for an
arbitrary probability-measure analyzer kernel `A`. -/
noncomputable def popMSEENN {W M : Type*} [Fintype W] [Fintype M] [DecidableEq M]
    {n k d : ℕ} (P : ShuffleProtocol (Fin d → Bool) W M n k)
    (A : W → BoundedMultiset M (n * k) → Measure (Fin d → ℝ))
    (γ : ℝ) (θ : Fin d → Bool) : ℝ≥0∞ :=
  ∑ D : Fin n → (Fin d → Bool),
    ENNReal.ofReal (∏ i : Fin n, biasedProd γ θ (D i)) * estMSEAtENN P A D (popMean d γ θ)

/-- Extended nonnegative (`ℝ≥0∞`) empirical MSE `E_{Π, A}[‖μ̂(D) - x̄‖₂²]` for an arbitrary
probability-measure analyzer kernel `A` on deterministic dataset `D`. -/
noncomputable def empMSEENN {W M : Type*} [Fintype W] [Fintype M] [DecidableEq M]
    {n k d : ℕ} (P : ShuffleProtocol (Fin d → Bool) W M n k)
    (A : W → BoundedMultiset M (n * k) → Measure (Fin d → ℝ))
    (D : Fin n → (Fin d → Bool)) : ℝ≥0∞ :=
  estMSEAtENN P A D (empMean d n D)

/-- **Pushforward representation for arbitrary measurable randomized post-processing**:
for any measurable space `(ΩA, μA)` (possibly uncountable, e.g. continuous noise) with
`IsProbabilityMeasure μA` and any measurable `est w h : ΩA → (Fin d → ℝ)`, the pushforward
kernel `A w h := μA.map (est w h)` is a probability-measure kernel whose `estMSEAtENN` equals
the direct Lebesgue integral over `ΩA`. -/
theorem estMSEAtENN_pushforward {W M ΩA : Type*} [Fintype W] [Fintype M] [DecidableEq M]
    [MeasurableSpace ΩA] {n k d : ℕ}
    (P : ShuffleProtocol (Fin d → Bool) W M n k)
    (μA : Measure ΩA) [IsProbabilityMeasure μA]
    (est : W → BoundedMultiset M (n * k) → ΩA → (Fin d → ℝ))
    (hmeas : ∀ w h, Measurable (est w h))
    (D : Fin n → (Fin d → Bool)) (v : Fin d → ℝ) :
    (∀ w h, IsProbabilityMeasure (μA.map (est w h))) ∧
    estMSEAtENN P (fun w h => μA.map (est w h)) D v =
      ∑ wh : W × BoundedMultiset M (n * k),
        P.shuffleViewPMF D wh * ∫⁻ ω, ENNReal.ofReal (sqL2Dist d (est wh.1 wh.2 ω) v) ∂μA := by
  have hmeas_L2 : Measurable (fun u : Fin d → ℝ => ENNReal.ofReal (sqL2Dist d u v)) := by
    refine Measurable.ennreal_ofReal ?_
    exact Finset.measurable_sum Finset.univ fun j _ =>
      ((measurable_pi_apply j).sub measurable_const).pow_const 2
  refine ⟨fun w h => ⟨by rw [Measure.map_apply (hmeas w h) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩, ?_⟩
  unfold estMSEAtENN
  refine Finset.sum_congr rfl fun wh _ => ?_
  rw [lintegral_map hmeas_L2 (hmeas wh.1 wh.2)]

/-- **Conditional Barycenter Inequality in `ℝ≥0∞`**:
for any probability measure `μ` on `ℝ^d` (with no moment assumptions) and any target `v : Fin d → ℝ`,
replacing `μ` by its coordinatewise barycenter `j ↦ ∫ u, u j ∂μ` cannot increase the extended
nonnegative squared `ℓ₂` error. Infinite second moments evaluate to `⊤` on the RHS and hold
trivially via `le_top`. -/
theorem sqL2Dist_barycenter_le_lintegral {d : ℕ}
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] (v : Fin d → ℝ) :
    ENNReal.ofReal (sqL2Dist d (fun j => ∫ u, u j ∂μ) v) ≤
      ∫⁻ u, ENNReal.ofReal (sqL2Dist d u v) ∂μ := by
  by_cases htop : (∫⁻ u, ENNReal.ofReal (sqL2Dist d u v) ∂μ) = ⊤
  · rw [htop]; exact le_top
  · have hlt_top : (∫⁻ u, ENNReal.ofReal (sqL2Dist d u v) ∂μ) < ⊤ := lt_top_iff_ne_top.mpr htop
    have hmeas_coord : ∀ j : Fin d, Measurable (fun u : Fin d → ℝ => u j) :=
      fun j => measurable_pi_apply j
    have hmeas_sq : ∀ j : Fin d, Measurable (fun u : Fin d → ℝ => (u j - v j) ^ 2) :=
      fun j => ((hmeas_coord j).sub measurable_const).pow_const 2
    have hmeas_L2 : Measurable (fun u : Fin d → ℝ => sqL2Dist d u v) :=
      Finset.measurable_sum Finset.univ fun j _ => hmeas_sq j
    have hnn_L2 : ∀ u : Fin d → ℝ, 0 ≤ sqL2Dist d u v :=
      fun u => Finset.sum_nonneg fun j _ => sq_nonneg _
    have hint_L2 : Integrable (fun u : Fin d → ℝ => sqL2Dist d u v) μ := by
      refine ⟨(hmeas_L2).aestronglyMeasurable, ?_⟩
      unfold HasFiniteIntegral
      have heq : (∫⁻ u, ‖sqL2Dist d u v‖ₑ ∂μ) = ∫⁻ u, ENNReal.ofReal (sqL2Dist d u v) ∂μ := by
        refine lintegral_congr fun u => ?_
        rw [Real.eNorm_eq_ofReal (hnn_L2 u)]
      rw [heq]
      exact hlt_top
    have hint_sq : ∀ j : Fin d, Integrable (fun u : Fin d → ℝ => (u j - v j) ^ 2) μ := by
      intro j
      refine hint_L2.mono' (hmeas_sq j).aestronglyMeasurable (ae_of_all _ fun u => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact Finset.single_le_sum (fun i _ => sq_nonneg (u i - v i)) (Finset.mem_univ j)
    have hint_sub : ∀ j : Fin d, Integrable (fun u : Fin d → ℝ => u j - v j) μ := by
      intro j
      have hdom : Integrable (fun u : Fin d → ℝ => (1 : ℝ) + (u j - v j) ^ 2) μ :=
        (integrable_const (1 : ℝ)).add (hint_sq j)
      refine hdom.mono' ((hmeas_coord j).sub measurable_const).aestronglyMeasurable (ae_of_all _ fun u => ?_)
      rw [Real.norm_eq_abs]
      nlinarith [sq_abs (u j - v j), sq_nonneg (|u j - v j| - 1)]
    have hint_u : ∀ j : Fin d, Integrable (fun u : Fin d → ℝ => u j) μ := by
      intro j
      exact ((hint_sub j).add (integrable_const (v j))).congr (ae_of_all _ fun u => by simp)
    have hcoord_le : ∀ j : Fin d,
        ((∫ u, u j ∂μ) - v j) ^ 2 ≤ ∫ u, (u j - v j) ^ 2 ∂μ := by
      intro j
      set m := ∫ u, u j ∂μ
      have hsub_int : Integrable (fun u : Fin d → ℝ => u j - m) μ :=
        (hint_u j).sub (integrable_const m)
      have hmul_int : Integrable (fun u : Fin d → ℝ => 2 * (m - v j) * (u j - m)) μ :=
        hsub_int.const_mul (2 * (m - v j))
      have hlin_int : Integrable (fun u : Fin d → ℝ => 2 * (m - v j) * (u j - m) + (m - v j) ^ 2) μ :=
        hmul_int.add (integrable_const _)
      have hmono := integral_mono hlin_int (hint_sq j) (fun u => by nlinarith [sq_nonneg (u j - m)])
      have hzero : ∫ u, (u j - m) ∂μ = 0 := by
        rw [integral_sub (hint_u j) (integrable_const m), integral_const, probReal_univ, one_smul]
        exact sub_self m
      have hlin_eq : ∫ u, (2 * (m - v j) * (u j - m) + (m - v j) ^ 2) ∂μ = (m - v j) ^ 2 := by
        rw [integral_add hmul_int (integrable_const ((m - v j) ^ 2)),
            integral_const_mul, hzero, mul_zero, zero_add, integral_const, probReal_univ, one_smul]
      linarith
    have hsum_int : ∀ s : Finset (Fin d),
        ∑ j ∈ s, ∫ u, (u j - v j) ^ 2 ∂μ = ∫ u, ∑ j ∈ s, (u j - v j) ^ 2 ∂μ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, ih]
        have hs_int : Integrable (fun u : Fin d → ℝ => ∑ j ∈ s, (u j - v j) ^ 2) μ := by
          clear ih ha
          induction s using Finset.induction_on with
          | empty => simp
          | insert b t hb iht =>
            have hfun : (fun u : Fin d → ℝ => ∑ j ∈ insert b t, (u j - v j) ^ 2) =
                fun u => (u b - v b) ^ 2 + ∑ j ∈ t, (u j - v j) ^ 2 := by
              ext u; exact Finset.sum_insert hb
            rw [hfun]
            exact (hint_sq b).add iht
        have hfun : (fun u : Fin d → ℝ => ∑ j ∈ insert a s, (u j - v j) ^ 2) =
            fun u => (u a - v a) ^ 2 + ∑ j ∈ s, (u j - v j) ^ 2 := by
          ext u; exact Finset.sum_insert ha
        rw [hfun, integral_add (hint_sq a) hs_int]
    have hsum_le : sqL2Dist d (fun j => ∫ u, u j ∂μ) v ≤ ∫ u, sqL2Dist d u v ∂μ := by
      calc sqL2Dist d (fun j => ∫ u, u j ∂μ) v
          = ∑ j : Fin d, ((∫ u, u j ∂μ) - v j) ^ 2 := rfl
        _ ≤ ∑ j : Fin d, ∫ u, (u j - v j) ^ 2 ∂μ := Finset.sum_le_sum fun j _ => hcoord_le j
        _ = ∫ u, sqL2Dist d u v ∂μ := hsum_int Finset.univ
    calc ENNReal.ofReal (sqL2Dist d (fun j => ∫ u, u j ∂μ) v)
        ≤ ENNReal.ofReal (∫ u, sqL2Dist d u v ∂μ) := ENNReal.ofReal_le_ofReal hsum_le
      _ = ∫⁻ u, ENNReal.ofReal (sqL2Dist d u v) ∂μ :=
          ofReal_integral_eq_lintegral_ofReal hint_L2 (ae_of_all _ hnn_L2)

/-- Deterministic barycenter reduction for `estMSEAtENN` (handles unreachable views via `0 * ⊤ = 0`). -/
theorem estMSEAtENN_barycenter_le {W M : Type*} [Fintype W] [Fintype M] [DecidableEq M]
    {n k d : ℕ} (P : ShuffleProtocol (Fin d → Bool) W M n k)
    (A : W → BoundedMultiset M (n * k) → Measure (Fin d → ℝ))
    [∀ w h, IsProbabilityMeasure (A w h)]
    (D : Fin n → (Fin d → Bool)) (v : Fin d → ℝ) :
    ENNReal.ofReal (estMSEAt P (PMF.pure ()) (fun w h _ => barycenterEst A w h) D v) ≤
      estMSEAtENN P A D v := by
  unfold estMSEAt estMSEAtENN
  have hnn_term : ∀ wh : W × BoundedMultiset M (n * k),
      0 ≤ pmfReal (P.shuffleViewPMF D) wh *
        ∑ ω : Unit, pmfReal (PMF.pure ()) ω * sqL2Dist d (barycenterEst A wh.1 wh.2) v :=
    fun wh => mul_nonneg (pmfReal_nonneg _ _)
      (Finset.sum_nonneg fun _ _ => mul_nonneg (pmfReal_nonneg _ _)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  rw [ENNReal.ofReal_sum_of_nonneg (fun wh _ => hnn_term wh)]
  refine Finset.sum_le_sum fun wh _ => ?_
  simp only [Fintype.sum_unique, pmfReal, PMF.pure_apply_self, ENNReal.toReal_one, one_mul]
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal ((P.shuffleViewPMF D).apply_ne_top wh)]
  gcongr
  exact sqL2Dist_barycenter_le_lintegral (A wh.1 wh.2) v

/-- Deterministic barycenter reduction for `popMSEENN`. -/
theorem popMSEENN_barycenter_le {W M : Type*} [Fintype W] [Fintype M] [DecidableEq M]
    {n k d : ℕ} (P : ShuffleProtocol (Fin d → Bool) W M n k)
    (A : W → BoundedMultiset M (n * k) → Measure (Fin d → ℝ))
    [∀ w h, IsProbabilityMeasure (A w h)]
    {γ : ℝ} (hγ : |γ| ≤ 1 / 2) (θ : Fin d → Bool) :
    ENNReal.ofReal (popMSE P (PMF.pure ()) (fun w h _ => barycenterEst A w h) γ θ) ≤
      popMSEENN P A γ θ := by
  unfold popMSE popMSEENN
  have hprod_nn : ∀ D : Fin n → (Fin d → Bool), 0 ≤ ∏ i : Fin n, biasedProd γ θ (D i) :=
    fun D => Finset.prod_nonneg fun i _ => biasedProd_nonneg hγ θ (D i)
  have hest_nn : ∀ D : Fin n → (Fin d → Bool),
      0 ≤ estMSEAt P (PMF.pure ()) (fun w h _ => barycenterEst A w h) D (popMean d γ θ) :=
    fun D => Finset.sum_nonneg fun _ _ => mul_nonneg (pmfReal_nonneg _ _)
      (Finset.sum_nonneg fun _ _ => mul_nonneg (pmfReal_nonneg _ _)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  rw [ENNReal.ofReal_sum_of_nonneg (fun D _ => mul_nonneg (hprod_nn D) (hest_nn D))]
  refine Finset.sum_le_sum fun D _ => ?_
  rw [ENNReal.ofReal_mul (hprod_nn D)]
  gcongr
  exact estMSEAtENN_barycenter_le P A D (popMean d γ θ)

/-- Deterministic barycenter reduction for `empMSEENN`. -/
theorem empMSEENN_barycenter_le {W M : Type*} [Fintype W] [Fintype M] [DecidableEq M]
    {n k d : ℕ} (P : ShuffleProtocol (Fin d → Bool) W M n k)
    (A : W → BoundedMultiset M (n * k) → Measure (Fin d → ℝ))
    [∀ w h, IsProbabilityMeasure (A w h)]
    (D : Fin n → (Fin d → Bool)) :
    ENNReal.ofReal (empMSE P (PMF.pure ()) (fun w h _ => barycenterEst A w h) D) ≤
      empMSEENN P A D :=
  estMSEAtENN_barycenter_le P A D (empMean d n D)

/-- **Theorem 1 (Arbitrary Measurable Analyzer Lift, no `[Fintype ΩA]`)**:
For ANY probability-measure analyzer kernel `A : W → BoundedMultiset M (n * k) → Measure (Fin d → ℝ)`
(including pushforwards of arbitrary continuous or infinite-support randomized post-processing),
there exist `γ ∈ (0, 1/2)` and `θ` with
`ENNReal.ofReal (min (1 / 32) (d / (512 * n * L))) ≤ popMSEENN P A γ θ`. -/
theorem thm_1_biased_vector_mean_mse_arbitrary_analyzer
    {W M : Type*} [Fintype W] [Fintype M] [DecidableEq M]
    {n k d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) (hk : 1 ≤ k)
    (P : ShuffleProtocol (Fin d → Bool) W M n k)
    (A : W → BoundedMultiset M (n * k) → Measure (Fin d → ℝ))
    [∀ w h, IsProbabilityMeasure (A w h)]
    {ε δ : ℝ} (hDP : P.IsShuffleDP ε δ) (hδ : δ ≤ 1 / (8 * (n : ℝ))) :
    let L := ε + (k : ℝ) * Real.log (Real.exp 1 * (n : ℝ))
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 / 2 ∧ ∃ θ : Fin d → Bool,
      ENNReal.ofReal (min (1 / 32) ((d : ℝ) / (512 * (n : ℝ) * L))) ≤ popMSEENN P A γ θ := by
  intro L
  obtain ⟨γ, hγ0, hγ1, θ, hlb⟩ :=
    thm_1_biased_vector_mean_mse hn hd hk P (PMF.pure ()) (fun w h _ => barycenterEst A w h) hDP hδ
  have hγabs : |γ| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, hγ1.le⟩
  exact ⟨γ, hγ0, hγ1, θ, (ENNReal.ofReal_le_ofReal hlb).trans (popMSEENN_barycenter_le P A hγabs θ)⟩

/-- **Theorem A.1 Part 1 (Arbitrary Measurable Analyzer Lift, no `[Fintype ΩA]`)**:
holds for any probability-measure analyzer kernel `A` into `ℝ^d`. -/
theorem thm_A1_sharpened_pop_mse_arbitrary_analyzer
    {W M : Type*} [Fintype W] [Fintype M] [DecidableEq M]
    {n k d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) (hk : 1 ≤ k)
    (P : ShuffleProtocol (Fin d → Bool) W M n k)
    (A : W → BoundedMultiset M (n * k) → Measure (Fin d → ℝ))
    [∀ w h, IsProbabilityMeasure (A w h)]
    {ε δ : ℝ} (hDP : P.IsShuffleDP ε δ) (hδ : δ ≤ 1 / (8 * (n : ℝ))) :
    let L := ε + (k : ℝ) * Real.log (Real.exp 1 * (n : ℝ))
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 / 2 ∧ ∃ θ : Fin d → Bool,
      ENNReal.ofReal (min (1 / 40) ((d : ℝ) / (100 * (n : ℝ) * L))) ≤ popMSEENN P A γ θ := by
  intro L
  obtain ⟨γ, hγ0, hγ1, θ, hlb⟩ :=
    thm_A1_sharpened_pop_mse hn hd hk P (PMF.pure ()) (fun w h _ => barycenterEst A w h) hDP hδ
  have hγabs : |γ| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, hγ1.le⟩
  exact ⟨γ, hγ0, hγ1, θ, (ENNReal.ofReal_le_ofReal hlb).trans (popMSEENN_barycenter_le P A hγabs θ)⟩

/-- **Theorem A.1 Part 2 (Arbitrary Measurable Analyzer Lift, no `[Fintype ΩA]`)**:
holds for any probability-measure analyzer kernel `A` into `ℝ^d` (using `ENNReal.ofReal` for the
extended nonnegative empirical MSE). -/
theorem thm_A1_sharpened_emp_mse_arbitrary_analyzer
    {W M : Type*} [Fintype W] [Fintype M] [DecidableEq M]
    {n k d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) (hk : 1 ≤ k)
    (P : ShuffleProtocol (Fin d → Bool) W M n k)
    (A : W → BoundedMultiset M (n * k) → Measure (Fin d → ℝ))
    [∀ w h, IsProbabilityMeasure (A w h)]
    {ε δ : ℝ} (hDP : P.IsShuffleDP ε δ) (hδ : δ ≤ 1 / (8 * (n : ℝ))) :
    let L := ε + (k : ℝ) * Real.log (Real.exp 1 * (n : ℝ))
    let Pval := min (1 / 40) ((d : ℝ) / (100 * (n : ℝ) * L))
    (∃ D : Fin n → (Fin d → Bool),
      ENNReal.ofReal ((max 0 (Real.sqrt Pval - 1 / Real.sqrt (n : ℝ))) ^ 2) ≤ empMSEENN P A D) ∧
    (160 ≤ n → 400 * L ≤ (d : ℝ) →
      ∃ D : Fin n → (Fin d → Bool),
        ENNReal.ofReal (min (1 / 160) ((d : ℝ) / (400 * (n : ℝ) * L))) ≤ empMSEENN P A D) := by
  intro L Pval
  obtain ⟨⟨D₁, h1⟩, h2⟩ :=
    thm_A1_sharpened_emp_mse hn hd hk P (PMF.pure ()) (fun w h _ => barycenterEst A w h) hDP hδ
  constructor
  · refine ⟨D₁, ?_⟩
    have hemp_nn : 0 ≤ empMSE P (PMF.pure ()) (fun w h _ => barycenterEst A w h) D₁ :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (pmfReal_nonneg _ _)
        (Finset.sum_nonneg fun _ _ => mul_nonneg (pmfReal_nonneg _ _)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have hmax_le : max 0 (Real.sqrt Pval - 1 / Real.sqrt (n : ℝ)) ≤
        Real.sqrt (empMSE P (PMF.pure ()) (fun w h _ => barycenterEst A w h) D₁) :=
      max_le (Real.sqrt_nonneg _) h1
    have hsq : (max 0 (Real.sqrt Pval - 1 / Real.sqrt (n : ℝ))) ^ 2 ≤
        empMSE P (PMF.pure ()) (fun w h _ => barycenterEst A w h) D₁ := by
      have hnn_m : 0 ≤ max 0 (Real.sqrt Pval - 1 / Real.sqrt (n : ℝ)) := le_max_left _ _
      nlinarith [hmax_le, hnn_m, Real.sq_sqrt hemp_nn]
    exact (ENNReal.ofReal_le_ofReal hsq).trans (empMSEENN_barycenter_le P A D₁)
  · intro hn160 hd400
    obtain ⟨D₂, hlb⟩ := h2 hn160 hd400
    exact ⟨D₂, (ENNReal.ofReal_le_ofReal hlb).trans (empMSEENN_barycenter_le P A D₂)⟩

/-- **Corollary 1(1) Population MSE (Arbitrary Measurable Analyzer Lift, no `[Fintype ΩA]`)**. -/
theorem cor_1_optimal_message_bound_pop_arbitrary_analyzer
    {W M : Type*} [Fintype W] [Fintype M] [DecidableEq M]
    {n k d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) (hk : 1 ≤ k)
    (P : ShuffleProtocol (Fin d → Bool) W M n k)
    (A : W → BoundedMultiset M (n * k) → Measure (Fin d → ℝ))
    [∀ w h, IsProbabilityMeasure (A w h)]
    {ε δ C : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / (8 * (n : ℝ))) (hC : 1 ≤ C)
    (hDP : P.IsShuffleDP ε δ)
    (hn_large : 200 * C ≤ (n : ℝ))
    (hd_cap : (d : ℝ) ≤ (1 / (200 * C)) * ((n : ℝ) ^ 2 * ε ^ 2 / Real.log (1 / δ)))
    (hacc : ∀ (γ : ℝ), 0 < γ → γ < 1 / 2 → ∀ θ : Fin d → Bool,
      popMSEENN P A γ θ ≤ ENNReal.ofReal (C * (1 / (n : ℝ) + (d : ℝ) * Real.log (1 / δ) / ((n : ℝ) ^ 2 * ε ^ 2)))) :
    (1 / (2048 * C)) * (min ((n : ℝ) * ε ^ 2 / Real.log (1 / δ)) (d : ℝ) / Real.log (Real.exp 1 * (n : ℝ))) ≤ (k : ℝ) := by
  refine cor_1_optimal_message_bound_pop hn hd hk P (PMF.pure ()) (fun w h _ => barycenterEst A w h)
    hε0 hε1 hδ0 hδ hC hDP hn_large hd_cap fun γ hγ0 hγ1 θ => ?_
  have hγabs : |γ| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, hγ1.le⟩
  have h1 := (popMSEENN_barycenter_le P A hγabs θ).trans (hacc γ hγ0 hγ1 θ)
  have hrhs_nn : 0 ≤ C * (1 / (n : ℝ) + (d : ℝ) * Real.log (1 / δ) / ((n : ℝ) ^ 2 * ε ^ 2)) := by
    have hlogδ : 0 < Real.log (1 / δ) := by
      refine Real.log_pos ?_
      rw [one_lt_div hδ0]
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have : 1 / (8 * (n : ℝ)) < 1 := by rw [div_lt_one (by positivity)]; linarith
      linarith
    positivity
  exact (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp h1

/-- **Corollary 1(2) Population MSE, `ln(1/δ)`-free (Arbitrary Measurable Analyzer Lift)**. -/
theorem cor_1_optimal_message_bound_pop_no_delta_arbitrary_analyzer
    {W M : Type*} [Fintype W] [Fintype M] [DecidableEq M]
    {n k d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) (hk : 1 ≤ k)
    (P : ShuffleProtocol (Fin d → Bool) W M n k)
    (A : W → BoundedMultiset M (n * k) → Measure (Fin d → ℝ))
    [∀ w h, IsProbabilityMeasure (A w h)]
    {ε δ C : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hδ : δ ≤ 1 / (8 * (n : ℝ))) (hC : 1 ≤ C)
    (hDP : P.IsShuffleDP ε δ)
    (hn_large : 200 * C ≤ (n : ℝ))
    (hd_cap : (d : ℝ) ≤ (1 / (200 * C)) * ((n : ℝ) ^ 2 * ε ^ 2))
    (hacc : ∀ (γ : ℝ), 0 < γ → γ < 1 / 2 → ∀ θ : Fin d → Bool,
      popMSEENN P A γ θ ≤ ENNReal.ofReal (C * (1 / (n : ℝ) + (d : ℝ) / ((n : ℝ) ^ 2 * ε ^ 2)))) :
    (1 / (2048 * C)) * (min ((n : ℝ) * ε ^ 2) (d : ℝ) / Real.log (Real.exp 1 * (n : ℝ))) ≤ (k : ℝ) := by
  refine cor_1_optimal_message_bound_pop_no_delta hn hd hk P (PMF.pure ()) (fun w h _ => barycenterEst A w h)
    hε0 hε1 hδ hC hDP hn_large hd_cap fun γ hγ0 hγ1 θ => ?_
  have hγabs : |γ| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, hγ1.le⟩
  have h1 := (popMSEENN_barycenter_le P A hγabs θ).trans (hacc γ hγ0 hγ1 θ)
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1

/-- **Corollary 1(1) Empirical MSE (Arbitrary Measurable Analyzer Lift)**. -/
theorem cor_1_optimal_message_bound_emp_arbitrary_analyzer
    {W M : Type*} [Fintype W] [Fintype M] [DecidableEq M]
    {n k d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) (hk : 1 ≤ k)
    (P : ShuffleProtocol (Fin d → Bool) W M n k)
    (A : W → BoundedMultiset M (n * k) → Measure (Fin d → ℝ))
    [∀ w h, IsProbabilityMeasure (A w h)]
    {ε δ C : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / (8 * (n : ℝ))) (hC : 1 ≤ C)
    (hDP : P.IsShuffleDP ε δ)
    (hn_large : 200 * C ≤ (n : ℝ))
    (hd_cap : (d : ℝ) ≤ (1 / (200 * C)) * ((n : ℝ) ^ 2 * ε ^ 2 / Real.log (1 / δ)))
    (hacc : ∀ D : Fin n → (Fin d → Bool),
      empMSEENN P A D ≤ ENNReal.ofReal (C * ((d : ℝ) * Real.log (1 / δ) / ((n : ℝ) ^ 2 * ε ^ 2)))) :
    (1 / (800 * C)) * (min ((n : ℝ) * ε ^ 2 / Real.log (1 / δ)) (d : ℝ) / Real.log (Real.exp 1 * (n : ℝ))) ≤ (k : ℝ) := by
  refine cor_1_optimal_message_bound_emp hn hd hk P (PMF.pure ()) (fun w h _ => barycenterEst A w h)
    hε0 hε1 hδ0 hδ hC hDP hn_large hd_cap fun D => ?_
  have h1 := (empMSEENN_barycenter_le P A D).trans (hacc D)
  have hrhs_nn : 0 ≤ C * ((d : ℝ) * Real.log (1 / δ) / ((n : ℝ) ^ 2 * ε ^ 2)) := by
    have hlogδ : 0 < Real.log (1 / δ) := by
      refine Real.log_pos ?_
      rw [one_lt_div hδ0]
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have : 1 / (8 * (n : ℝ)) < 1 := by rw [div_lt_one (by positivity)]; linarith
      linarith
    positivity
  exact (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp h1

/-- **Corollary 1(2) Empirical MSE, `ln(1/δ)`-free (Arbitrary Measurable Analyzer Lift)**. -/
theorem cor_1_optimal_message_bound_emp_no_delta_arbitrary_analyzer
    {W M : Type*} [Fintype W] [Fintype M] [DecidableEq M]
    {n k d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) (hk : 1 ≤ k)
    (P : ShuffleProtocol (Fin d → Bool) W M n k)
    (A : W → BoundedMultiset M (n * k) → Measure (Fin d → ℝ))
    [∀ w h, IsProbabilityMeasure (A w h)]
    {ε δ C : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hδ : δ ≤ 1 / (8 * (n : ℝ))) (hC : 1 ≤ C)
    (hDP : P.IsShuffleDP ε δ)
    (hn_large : 200 * C ≤ (n : ℝ))
    (hd_cap : (d : ℝ) ≤ (1 / (200 * C)) * ((n : ℝ) ^ 2 * ε ^ 2))
    (hacc : ∀ D : Fin n → (Fin d → Bool),
      empMSEENN P A D ≤ ENNReal.ofReal (C * ((d : ℝ) / ((n : ℝ) ^ 2 * ε ^ 2)))) :
    (1 / (800 * C)) * (min ((n : ℝ) * ε ^ 2) (d : ℝ) / Real.log (Real.exp 1 * (n : ℝ))) ≤ (k : ℝ) := by
  refine cor_1_optimal_message_bound_emp_no_delta hn hd hk P (PMF.pure ()) (fun w h _ => barycenterEst A w h)
    hε0 hε1 hδ hC hDP hn_large hd_cap fun D => ?_
  have h1 := (empMSEENN_barycenter_le P A D).trans (hacc D)
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1

/-! #### Finite-View Random-Table Realization for Finite-Output Markov Kernels -/

/-- Product PMF on function tables `ι → β` for independent finite-output kernels `K : ι → PMF β`. -/
noncomputable def pmfPiFintype {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β]
    (K : ι → PMF β) : PMF (ι → β) :=
  ⟨fun f => ∏ v : ι, K v (f v), by
    have hsum : (∑ f : ι → β, ∏ v : ι, K v (f v)) = 1 := by
      calc ∑ f : ι → β, ∏ v : ι, K v (f v)
          = ∏ v : ι, ∑ b : β, K v b := (Fintype.prod_sum (fun v b => K v b)).symm
        _ = ∏ _v : ι, (1 : ℝ≥0∞) := Finset.prod_congr rfl fun v _ => by
            simpa [tsum_fintype] using (K v).tsum_coe
        _ = 1 := by simp
    rw [← hsum]
    exact hasSum_fintype _⟩

lemma pmfReal_pmfPiFintype_apply {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β]
    (K : ι → PMF β) (f : ι → β) :
    pmfReal (pmfPiFintype K) f = ∏ v : ι, pmfReal (K v) (f v) := by
  change (∏ v : ι, K v (f v)).toReal = ∏ v : ι, pmfReal (K v) (f v)
  rw [ENNReal.toReal_prod]
  rfl

/-- Marginalizing a random table `tbl ~ pmfPiFintype K` at coordinate `v` recovers `K v` exactly. -/
theorem sum_pmfReal_pmfPiFintype_eval {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β]
    (K : ι → PMF β) (v : ι) (h : β → ℝ) :
    ∑ tbl : ι → β, pmfReal (pmfPiFintype K) tbl * h (tbl v) =
      ∑ b : β, pmfReal (K v) b * h b := by
  simp_rw [pmfReal_pmfPiFintype_apply]
  let q : ι → β → ℝ := fun u b => if u = v then pmfReal (K u) b * h b else pmfReal (K u) b
  have hprod : ∀ tbl : ι → β,
      (∏ u : ι, pmfReal (K u) (tbl u)) * h (tbl v) = ∏ u : ι, q u (tbl u) := by
    intro tbl
    rw [← Finset.mul_prod_erase Finset.univ (fun u => pmfReal (K u) (tbl u)) (Finset.mem_univ v),
        ← Finset.mul_prod_erase Finset.univ (fun u => q u (tbl u)) (Finset.mem_univ v)]
    have hrest : ∏ u ∈ Finset.univ.erase v, q u (tbl u) =
        ∏ u ∈ Finset.univ.erase v, pmfReal (K u) (tbl u) :=
      Finset.prod_congr rfl fun u hu => by simp [q, Finset.ne_of_mem_erase hu]
    rw [hrest]
    simp only [q, ↓reduceIte]
    ring
  simp_rw [hprod]
  rw [← Fintype.prod_sum q, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
  have hones : ∏ u ∈ Finset.univ.erase v, ∑ b : β, q u b = 1 :=
    Finset.prod_eq_one fun u hu => by simp [q, Finset.ne_of_mem_erase hu, pmfReal_sum_one]
  rw [hones, mul_one]
  simp [q]

/-- **Random-Table Realization of Any Finite-Output Markov Kernel**:
for any finite view space `V`, finite output space `β`, and Markov kernel `K : V → PMF β`,
the finite random-table seed `coinTable := pmfPiFintype K` with deterministic evaluation
`evalTable v tbl := tbl v` reproduces every event probability of `K v` exactly. -/
theorem exists_finite_seed_realizing_kernel {V β : Type*} [Fintype V] [DecidableEq V] [Fintype β]
    (K : V → PMF β) :
    ∀ (v : V) (Q : β → Prop) [DecidablePred Q],
      (∑ tbl : V → β, if Q (tbl v) then pmfReal (pmfPiFintype K) tbl else 0) =
        ∑ b : β, if Q b then pmfReal (K v) b else 0 := by
  intro v Q _
  have h1 : ∀ tbl : V → β, (if Q (tbl v) then pmfReal (pmfPiFintype K) tbl else 0) =
      pmfReal (pmfPiFintype K) tbl * (if Q (tbl v) then (1 : ℝ) else 0) := fun tbl => by
    split_ifs <;> ring
  have h2 : ∀ b : β, (if Q b then pmfReal (K v) b else 0) =
      pmfReal (K v) b * (if Q b then (1 : ℝ) else 0) := fun b => by
    split_ifs <;> ring
  simp_rw [h1, h2]
  exact sum_pmfReal_pmfPiFintype_eval K v (fun b => if Q b then (1 : ℝ) else 0)

/-- Any measurable map `f : ΩA → β` from an arbitrary (possibly uncountable) probability space
`(ΩA, μA)` into a finite type `β` pushes forward to a `PMF β` reproducing its exact probabilities. -/
noncomputable def pushforwardPMF {ΩA β : Type*} [MeasurableSpace ΩA] [Fintype β]
    [MeasurableSpace β] [DiscreteMeasurableSpace β]
    (μA : Measure ΩA) [IsProbabilityMeasure μA]
    (f : ΩA → β) (hf : Measurable f) : PMF β :=
  ⟨fun b => μA (f ⁻¹' {b}), by
    have hsum : (∑ b : β, μA (f ⁻¹' {b})) = 1 := by
      have hdisj : Pairwise fun b₁ b₂ : β => Disjoint (f ⁻¹' ({b₁} : Set β)) (f ⁻¹' ({b₂} : Set β)) := by
        intro b₁ b₂ hne
        rw [Set.disjoint_left]
        intro ω h1 h2
        exact hne (Set.mem_singleton_iff.mp h1 ▸ Set.mem_singleton_iff.mp h2)
      rw [← measure_biUnion_finset (fun b₁ _ b₂ _ hne => hdisj hne)
          (fun b _ => hf MeasurableSet.of_discrete)]
      have huniv : (⋃ b ∈ (Finset.univ : Finset β), f ⁻¹' ({b} : Set β)) = Set.univ := by
        ext ω; simp
      rw [huniv, measure_univ]
    rw [← hsum]
    exact hasSum_fintype _⟩

@[simp]
lemma pmfReal_pushforwardPMF {ΩA β : Type*} [MeasurableSpace ΩA] [Fintype β]
    [MeasurableSpace β] [DiscreteMeasurableSpace β]
    (μA : Measure ΩA) [IsProbabilityMeasure μA]
    (f : ΩA → β) (hf : Measurable f) (b : β) :
    pmfReal (pushforwardPMF μA f hf) b = (μA (f ⁻¹' {b})).toReal := rfl

/-- **Theorem 2 — Distributional Attribute Selection (Arbitrary Markov Kernel Lift, no `[Fintype ΩA]`)**:
holds for ANY Markov kernel `K : W → BoundedMultiset M (n * k) → PMF (Fin D)` (including
pushforwards of arbitrary measurable analyzers on any probability space `(ΩA, μA)`). -/
theorem thm_2_attribute_selection_dist_kernel
    {W M : Type*} [Fintype W] [Fintype M] [DecidableEq M]
    {n k D : ℕ} (hn : 2 ≤ n) (hD : 16 ≤ D) (hk : 1 ≤ k)
    (P : ShuffleProtocol (Fin D → Bool) W M n k)
    (K : W → BoundedMultiset M (n * k) → PMF (Fin D))
    {ε δ α : ℝ} (hDP : P.IsShuffleDP ε δ) (hδ : δ ≤ 1 / (16 * (n : ℝ)))
    (hα0 : 0 < α) (hα1 : α ≤ 1 / 2)
    (hsucc : ∀ jStar : Fin D,
      (2 / 3 : ℝ) ≤ ∑ Dset : Fin n → (Fin D → Bool), (∏ i : Fin n, selProd D α jStar (Dset i)) *
        ∑ wh : W × BoundedMultiset M (n * k), pmfReal (P.shuffleViewPMF Dset) wh *
          pmfReal (K wh.1 wh.2) jStar) :
    let L := ε + (k : ℝ) * Real.log (Real.exp 1 * (n : ℝ))
    (25 / 1024 : ℝ) * (D : ℝ) ≤ (n : ℝ) * α ^ 2 * L ∧
      (D : ℝ) / 41 < (n : ℝ) * α ^ 2 * L := by
  classical
  let Kpair : W × BoundedMultiset M (n * k) → PMF (Fin D) := fun wh => K wh.1 wh.2
  refine thm_2_attribute_selection_dist hn hD hk P (pmfPiFintype Kpair)
    (fun w h tbl => tbl (w, h)) hDP hδ hα0 hα1 fun jStar => ?_
  have hreal : ∀ wh : W × BoundedMultiset M (n * k),
      (∑ tbl : (W × BoundedMultiset M (n * k)) → Fin D,
        if tbl wh = jStar then pmfReal (pmfPiFintype Kpair) tbl else 0) =
      pmfReal (K wh.1 wh.2) jStar := by
    intro wh
    rw [exists_finite_seed_realizing_kernel Kpair wh (fun b => b = jStar)]
    simp [Kpair]
  simpa [hreal] using hsucc jStar

/-- **Theorem 2 — Empirical Attribute Selection (Arbitrary Markov Kernel Lift, no `[Fintype ΩA]`)**. -/
theorem thm_2_attribute_selection_emp_kernel
    {W M : Type*} [Fintype W] [Fintype M] [DecidableEq M]
    {n k D : ℕ} (hn : 2 ≤ n) (hD : 16 ≤ D) (hk : 1 ≤ k)
    (P : ShuffleProtocol (Fin D → Bool) W M n k)
    (K : W → BoundedMultiset M (n * k) → PMF (Fin D))
    {ε δ α : ℝ} (hDP : P.IsShuffleDP ε δ) (hδ : δ ≤ 1 / (16 * (n : ℝ)))
    (hα0 : 0 < α) (hα1 : α ≤ 1 / 2)
    (hα_hoeff : Real.sqrt (8 * Real.log (6 * (D : ℝ)) / (n : ℝ)) ≤ α)
    (hemp_succ : ∀ Dset : Fin n → (Fin D → Bool),
      (2 / 3 : ℝ) ≤ ∑ wh : W × BoundedMultiset M (n * k), pmfReal (P.shuffleViewPMF Dset) wh *
        ∑ b : Fin D, if (∀ j : Fin D, empAttrMean Dset j - empAttrMean Dset b ≤ α / 2)
          then pmfReal (K wh.1 wh.2) b else 0) :
    let L := ε + (k : ℝ) * Real.log (Real.exp 1 * (n : ℝ))
    (25 / 1024 : ℝ) * (D : ℝ) ≤ (n : ℝ) * α ^ 2 * L ∧
      (D : ℝ) / 41 < (n : ℝ) * α ^ 2 * L := by
  classical
  let Kpair : W × BoundedMultiset M (n * k) → PMF (Fin D) := fun wh => K wh.1 wh.2
  refine thm_2_attribute_selection_emp hn hD hk P (pmfPiFintype Kpair)
    (fun w h tbl => tbl (w, h)) hDP hδ hα0 hα1 hα_hoeff fun Dset => ?_
  have hreal : ∀ wh : W × BoundedMultiset M (n * k),
      (∑ tbl : (W × BoundedMultiset M (n * k)) → Fin D,
        if (∀ j : Fin D, empAttrMean Dset j - empAttrMean Dset (tbl wh) ≤ α / 2)
          then pmfReal (pmfPiFintype Kpair) tbl else 0) =
      ∑ b : Fin D, if (∀ j : Fin D, empAttrMean Dset j - empAttrMean Dset b ≤ α / 2)
        then pmfReal (K wh.1 wh.2) b else 0 := fun wh =>
    exists_finite_seed_realizing_kernel Kpair wh
      (fun b => ∀ j : Fin D, empAttrMean Dset j - empAttrMean Dset b ≤ α / 2)
  refine (hemp_succ Dset).trans_eq ?_
  refine Finset.sum_congr rfl fun wh _ => ?_
  rw [hreal wh]

/-- **Theorem 3 — Realizable Parity Learning (Arbitrary Markov Kernel Lift, no `[Fintype ΩA]`)**. -/
theorem thm_3_parity_learning_kernel
    {W M : Type*} [Fintype W] [Fintype M] [DecidableEq M]
    {n k d : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hd : 4 ≤ d)
    (P : ShuffleProtocol ((Fin d → Bool) × Bool) W M n k)
    (K : W → BoundedMultiset M (n * k) → PMF (Fin d → Bool))
    {ε δ : ℝ} (hDP : P.IsShuffleDP ε δ) (hδ : δ ≤ 1 / (8 * (n : ℝ)))
    (hsucc : (2 / 3 : ℝ) ≤ (1 / (2 : ℝ) ^ d) * ∑ s : Fin d → Bool,
      ∑ Dset : Fin n → ((Fin d → Bool) × Bool), (∏ i : Fin n, paritySampleDist d s (Dset i)) *
        ∑ wh : W × BoundedMultiset M (n * k), pmfReal (P.shuffleViewPMF Dset) wh *
          pmfReal (K wh.1 wh.2) s) :
    let Γ := Real.exp ε * (Nat.choose (n * k) k : ℝ)
    (2 : ℝ) ^ (d - 1) < (n : ℝ) * (Γ + 1) ∧
    (2 : ℝ) ^ (((d : ℝ) - 1) / ((k : ℝ) + 1)) / Real.exp (((k : ℝ) + ε) / ((k : ℝ) + 1)) < (n : ℝ) := by
  classical
  let Kpair : W × BoundedMultiset M (n * k) → PMF (Fin d → Bool) := fun wh => K wh.1 wh.2
  refine thm_3_parity_learning hn hk hd P (pmfPiFintype Kpair)
    (fun w h tbl => tbl (w, h)) hDP hδ ?_
  have hreal : ∀ (s : Fin d → Bool) (wh : W × BoundedMultiset M (n * k)),
      (∑ tbl : (W × BoundedMultiset M (n * k)) → (Fin d → Bool),
        if tbl wh = s then pmfReal (pmfPiFintype Kpair) tbl else 0) =
      pmfReal (K wh.1 wh.2) s := by
    intro s wh
    rw [exists_finite_seed_realizing_kernel Kpair wh (fun b => b = s)]
    simp [Kpair]
  simpa [hreal] using hsucc

end ArbitraryAnalyzerLifts

/-!
## Section 6: Structural Barriers for Regime B (Appendix D, Theorem 4 & Remark 3)

We formalize from first principles:
1. `thm_4_part1_domination_barrier`: Theorem 4(1) — whenever `|X| ≤ n^k`, the noiseless identity
   randomizer sending `{x, ⊥, ..., ⊥}` is vacuously `(Γ, 0)`-dominated by the uniform reference
   measure over `{x, ⊥, ..., ⊥}`.
2. `ikosProtocol` and `thm_4_part2_ikos_failure_on_n_div_3`: Theorem 4(2) failure side — the
   symmetric, i.i.d., private-coin `k`-message IKOS additive-sharing protocol on `Bool` fails
   `(ε', δ')`-shuffle DP on `m = n / 3` users for every `ε' ≥ 0` and `δ' < 1/2 - 2 exp(ε' - k/22)`.
3. `binomial_half_approxDP` and `probApproxDP_of_tvFin_close`: exact Binomial `(ε, exp(-c_ε² n / 2))`-DP
   bound via `hoeffding_bernoulli_upper` and TV-triangle transfer for `ProbApproxDP`.
4. `rem_asymmetric_2msg_extreme`: Remark 3 — asymmetric 2-message protocol on `n = 2m` users with
   full-cohort `(ε, exp(-c_ε² n / 4))`-shuffle DP vs. exact noiseless `m`-user sum (`δ' = 1`).
5. `parseval_zmod`, `card_functions_with_fiber_sizes`, `stirling_factorial_upper_bound`,
   `multinomial_three_inequalities`, `ikos_analytic_R_bound`, and
   `thm_4_part2_ikos_privacy_on_n`: Theorem 4(2) privacy side on `n` users via Fourier/Parseval on
   `(ZMod p)^{n k}`, direct frequency-profile counting, Stirling/multinomial bounds, and Binomial DP.
-/

section Barriers

/-- **Theorem 4(1) (`thm:barriers`, Domination Barrier)**:
For any nonempty finite domain `X` with `|X| ≤ n^k` (`n ≥ 1, k ≥ 1, ε ≥ 0`), we have
`Γ := exp ε * choose (n * k) k ≥ |X|`, so the noiseless identity randomizer
`R(x) = pure {x, ⊥, ..., ⊥}` (which reveals `x` deterministically via an injection) is vacuously
`(Γ, 0)`-dominated by the uniform reference distribution `Q` over `{{x, ⊥, ..., ⊥} : x ∈ X}`. -/
theorem thm_4_part1_domination_barrier {X : Type*} [Fintype X] [Nonempty X]
    {n k : ℕ} {ε : ℝ} (hk : 1 ≤ k) (hε : 0 ≤ ε)
    (hcard : Fintype.card X ≤ n ^ k) :
    let embed : X → Sym (Option X) k := fun x =>
      padToSym (⟨({x} : Multiset X), by simpa using hk⟩ : BoundedMultiset X k)
    let R : X → PMF (Sym (Option X) k) := fun x => PMF.pure (embed x)
    let Q : PMF (Sym (Option X) k) := (uniformFintypePMF X).map embed
    let Γ : ℝ := Real.exp ε * (Nat.choose (n * k) k : ℝ)
    Function.Injective embed ∧
      (Fintype.card X : ℝ) ≤ Γ ∧
      ∀ (x : X) (y : Sym (Option X) k), pmfReal (R x) y ≤ Γ * pmfReal Q y := by
  intro embed R Q Γ
  have hinj : Function.Injective embed := by
    intro x₁ x₂ h
    have hu := congrArg (fun s => (unpadFromSym s).val) h
    simp only [embed, unpadFromSym_padToSym] at hu
    exact Multiset.singleton_inj.mp hu
  have hΓ_ge : (Fintype.card X : ℝ) ≤ Γ := by
    have hpow : (Fintype.card X : ℝ) ≤ (n : ℝ) ^ k := by exact_mod_cast hcard
    have hch : (n : ℝ) ^ k ≤ (Nat.choose (n * k) k : ℝ) := by
      exact_mod_cast pow_le_choose_nk_k n k
    have hexp : (1 : ℝ) ≤ Real.exp ε := Real.one_le_exp hε
    have hch_nn : (0 : ℝ) ≤ (Nat.choose (n * k) k : ℝ) := Nat.cast_nonneg _
    calc (Fintype.card X : ℝ) ≤ (n : ℝ) ^ k := hpow
      _ ≤ (Nat.choose (n * k) k : ℝ) := hch
      _ = 1 * (Nat.choose (n * k) k : ℝ) := (one_mul _).symm
      _ ≤ Real.exp ε * (Nat.choose (n * k) k : ℝ) := mul_le_mul_of_nonneg_right hexp hch_nn
  refine ⟨hinj, hΓ_ge, ?_⟩
  intro x y
  by_cases hy : y = embed x
  · subst hy
    have hR : pmfReal (R x) (embed x) = 1 := by
      simp [R, pmfReal]
    have hQ : pmfReal Q (embed x) = 1 / (Fintype.card X : ℝ) := by
      unfold Q pmfReal
      rw [PMF.map_apply, tsum_eq_single x]
      · simp only [↓reduceIte]
        exact pmfReal_uniformFintypePMF X x
      · intro a hax
        have hne : embed x ≠ embed a := fun h => hax (hinj h).symm
        simp [hne]
    rw [hR, hQ]
    have hcard_pos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    rw [mul_one_div, one_le_div hcard_pos]
    exact hΓ_ge
  · have hR : pmfReal (R x) y = 0 := by
      simp [R, pmfReal, hy]
    rw [hR]
    exact mul_nonneg (by positivity) (pmfReal_nonneg Q y)

/-! ### IKOS Additive-Sharing Protocol and Failure on `n / 3` Users -/

/-- Construct `k` additive shares of `y : ZMod p` from `k - 1` free shares `r : Fin (k - 1) → ZMod p`:
the first `k - 1` shares are `r` and the final share is `y - ∑ r`. -/
def ikosShares (k : ℕ) (_hk : 1 ≤ k) (p : ℕ) (y : ZMod p) (r : Fin (k - 1) → ZMod p) :
    Fin k → ZMod p :=
  fun j => if h : j.1 < k - 1 then r ⟨j.1, h⟩ else y - ∑ t : Fin (k - 1), r t

lemma ikosShares_sum (k : ℕ) (hk : 1 ≤ k) (p : ℕ) (y : ZMod p) (r : Fin (k - 1) → ZMod p) :
    ∑ j : Fin k, ikosShares k hk p y r j = y := by
  let last : Fin k := ⟨k - 1, by omega⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ last)]
  have hlast : ikosShares k hk p y r last = y - ∑ t : Fin (k - 1), r t := by
    simp [ikosShares, last]
  have herase : ∑ j ∈ Finset.univ.erase last, ikosShares k hk p y r j =
      ∑ t : Fin (k - 1), r t := by
    refine Finset.sum_bij (fun j hj => (⟨j.1, by
      have hne : j ≠ last := Finset.ne_of_mem_erase hj
      have hne' : j.1 ≠ k - 1 := fun h => hne (Fin.ext h)
      omega⟩ : Fin (k - 1))) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro t _
      refine ⟨⟨t.1, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, by ext; rfl⟩
      intro heq
      have := congrArg Fin.val heq
      dsimp [last] at this
      omega
    · intro j hj
      have hne : j ≠ last := Finset.ne_of_mem_erase hj
      have hlt : j.1 < k - 1 := by
        have hne' : j.1 ≠ k - 1 := fun h => hne (Fin.ext h)
        omega
      simp [ikosShares, hlt]
  rw [hlast, herase, sub_add_cancel]

lemma ikosShares_injective (k : ℕ) (hk : 1 ≤ k) (p : ℕ) (y : ZMod p) :
    Function.Injective (ikosShares k hk p y) := by
  intro r₁ r₂ h
  funext t
  have ht := congrFun h ⟨t.1, by omega⟩
  simpa [ikosShares, t.2] using ht

lemma exists_ikosShares_of_sum_eq (k : ℕ) (hk : 1 ≤ k) (p : ℕ) (y : ZMod p)
    (z : Fin k → ZMod p) (hz : ∑ j : Fin k, z j = y) :
    ∃ r : Fin (k - 1) → ZMod p, ikosShares k hk p y r = z := by
  let r : Fin (k - 1) → ZMod p := fun t => z ⟨t.1, by omega⟩
  refine ⟨r, ?_⟩
  funext j
  by_cases hj : j.1 < k - 1
  · simp [ikosShares, hj, r]
  · have hjk : j.1 = k - 1 := by omega
    have hjeq : j = ⟨k - 1, by omega⟩ := Fin.ext hjk
    rw [hjeq]
    simp only [ikosShares, lt_self_iff_false, ↓reduceDIte]
    have hsplit : ∑ i : Fin k, z i = z ⟨k - 1, by omega⟩ + ∑ t : Fin (k - 1), r t := by
      rw [← Finset.add_sum_erase Finset.univ z (Finset.mem_univ (⟨k - 1, by omega⟩ : Fin k))]
      congr 1
      refine Finset.sum_bij (fun i hi => (⟨i.1, by
        have hne : i ≠ ⟨k - 1, by omega⟩ := Finset.ne_of_mem_erase hi
        have hne' : i.1 ≠ k - 1 := fun h => hne (Fin.ext h)
        omega⟩ : Fin (k - 1))) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro t _
        refine ⟨⟨t.1, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, by ext; rfl⟩
        intro heq; have := congrArg Fin.val heq; dsimp at this; omega
      · intro i _; rfl
    rw [← hz, hsplit, add_sub_cancel_right]

/-- Uniform distribution over `k`-tuples of additive shares of `y` in `ZMod p`. -/
noncomputable def ikosShareTuplePMF (k : ℕ) (hk : 1 ≤ k) (p : ℕ) [NeZero p] (y : ZMod p) :
    PMF (Fin k → ZMod p) :=
  (uniformFintypePMF (Fin (k - 1) → ZMod p)).map (ikosShares k hk p y)

lemma pmfReal_ikosShareTuplePMF (k : ℕ) (hk : 1 ≤ k) (p : ℕ) [NeZero p] (y : ZMod p)
    (z : Fin k → ZMod p) :
    pmfReal (ikosShareTuplePMF k hk p y) z =
      if ∑ j : Fin k, z j = y then 1 / (p : ℝ) ^ (k - 1) else 0 := by
  unfold ikosShareTuplePMF pmfReal
  rw [PMF.map_apply]
  by_cases hz : ∑ j : Fin k, z j = y
  · simp only [hz, ↓reduceIte]
    obtain ⟨r₀, hr₀⟩ := exists_ikosShares_of_sum_eq k hk p y z hz
    rw [tsum_eq_single r₀]
    · simp only [hr₀, ↓reduceIte]
      have hval := pmfReal_uniformFintypePMF (Fin (k - 1) → ZMod p) r₀
      unfold pmfReal at hval
      rw [hval]
      simp [Fintype.card_pi, ZMod.card]
    · intro r hne
      have hneq : z ≠ ikosShares k hk p y r := by
        rw [← hr₀]
        intro h
        exact hne (ikosShares_injective k hk p y h).symm
      simp [hneq]
  · simp only [hz, ↓reduceIte]
    rw [tsum_fintype, Finset.sum_eq_zero, ENNReal.toReal_zero]
    intro r _
    split_ifs with h
    · exfalso; apply hz; rw [h]; exact ikosShares_sum k hk p y r
    · rfl

/-- Convert a `k`-tuple of messages into a `BoundedMultiset (ZMod p) k`. -/
def tupleToBoundedMultiset {M : Type*} {k : ℕ} (z : Fin k → M) : BoundedMultiset M k :=
  ⟨Multiset.ofList (List.ofFn z), by simp⟩

/-- Single-user symmetric private-coin randomizer for the IKOS protocol: draw `d ~ Bern(1/2)`,
form `y := x + d ∈ {0, 1, 2}` in `ZMod p`, and emit `k` uniformly random additive shares of `y`. -/
noncomputable def ikosUserRand (k : ℕ) (hk : 1 ≤ k) (p : ℕ) [NeZero p] (x : Bool) :
    PMF (BoundedMultiset (ZMod p) k) :=
  (uniformFintypePMF Bool).bind fun d =>
    (ikosShareTuplePMF k hk p ((if x then (1 : ZMod p) else 0) + (if d then 1 else 0))).map
      tupleToBoundedMultiset

/-- The symmetric, i.i.d., private-coin `k`-message IKOS shuffle protocol on `n` users
(Theorem 4(2) of `prob15_book.tex`). -/
noncomputable def ikosProtocol (n k p : ℕ) (hk : 1 ≤ k) [NeZero p] :
    ShuffleProtocol Bool Unit (ZMod p) n k where
  publicCoin := PMF.pure ()
  randomizer := fun _ _ x => ikosUserRand k hk p x

/-- Numerical bounds on `p = ⌊(19 n / 20)^k⌋` for `n ≥ 3, k ≥ 100`. -/
lemma ikos_p_bounds {n k : ℕ} (hn : 3 ≤ n) (hk : 100 ≤ k) :
    let p := Nat.floor ((19 * (n : ℝ) / 20) ^ k)
    4 ≤ p ∧ (1 / 2 : ℝ) * (19 * (n : ℝ) / 20) ^ k ≤ (p : ℝ) ∧
      (p : ℝ) ≤ (19 * (n : ℝ) / 20) ^ k := by
  intro p
  have hbase : (57 / 20 : ℝ) ≤ 19 * (n : ℝ) / 20 := by
    have hn' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hpow4 : (4 : ℝ) ≤ (19 * (n : ℝ) / 20) ^ k := by
    calc (4 : ℝ) ≤ (57 / 20 : ℝ) ^ 2 := by norm_num
      _ ≤ (57 / 20 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ (19 * (n : ℝ) / 20) ^ k := pow_le_pow_left₀ (by norm_num) hbase k
  have hp_le : (p : ℝ) ≤ (19 * (n : ℝ) / 20) ^ k := Nat.floor_le (by positivity)
  have hp_gt : (19 * (n : ℝ) / 20) ^ k - 1 < (p : ℝ) := by
    have := Nat.lt_floor_add_one ((19 * (n : ℝ) / 20) ^ k)
    linarith
  have hp4 : 4 ≤ p := Nat.le_floor hpow4
  have hp_half : (1 / 2 : ℝ) * (19 * (n : ℝ) / 20) ^ k ≤ (p : ℝ) := by linarith
  exact ⟨hp4, hp_half, hp_le⟩

lemma twenty_e_div_57_lt_exp_neg :
    20 * Real.exp 1 / 57 < Real.exp (-(1 / 22 : ℝ)) := by
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h1 : 20 * Real.exp 1 / 57 < 21 / 22 := by linarith
  have h2 : (21 / 22 : ℝ) ≤ Real.exp (-(1 / 22 : ℝ)) := by
    have := Real.add_one_le_exp (-(1 / 22 : ℝ))
    linarith
  linarith

/-- Shift-bijection lemma for Theorem 4(2) failure: given fixed user sums `y : Fin m → ZMod p`
with `∀ i, y i ≠ 0` and any `k`-element subset `S ⊆ Fin m × Fin k`, the probability that the sum
of shares indexed by `S` equals `0` in `ZMod p` is at most `1 / p`. -/
lemma ikos_subset_sum_zero_prob_le {m k p : ℕ} (hk : 1 ≤ k) [NeZero p]
    (y : Fin m → ZMod p) (hy : ∀ i, y i ≠ 0)
    (S : Finset (Fin m × Fin k)) (hS : S.card = k) :
    ∑ z : Fin m → Fin k → ZMod p,
      (if ∑ idx ∈ S, z idx.1 idx.2 = 0
       then pmfReal (pmfPi (fun i => ikosShareTuplePMF k hk p (y i))) z
       else 0) ≤
    1 / (p : ℝ) := by
  let Pz := pmfPi (fun i => ikosShareTuplePMF k hk p (y i))
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  by_cases hall : ∃ i₀ : Fin m, ∀ idx ∈ S, idx.1 = i₀
  · -- Case 1: S is all k shares of a single user i₀, whose sum is y i₀ ≠ 0.
    obtain ⟨i₀, hi₀⟩ := hall
    have hSeq : S = Finset.univ.image (fun j : Fin k => (i₀, j)) := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro idx hidx
        rw [Finset.mem_image]
        exact ⟨idx.2, Finset.mem_univ _, Prod.ext (hi₀ idx hidx).symm rfl⟩
      · rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2),
            Finset.card_univ, Fintype.card_fin, hS]
    have hzero : ∀ z : Fin m → Fin k → ZMod p,
        (if ∑ idx ∈ S, z idx.1 idx.2 = 0 then pmfReal Pz z else 0) = 0 := by
      intro z
      by_cases hsum0 : ∑ idx ∈ S, z idx.1 idx.2 = 0
      · simp only [hsum0, ↓reduceIte]
        have hsum_i0 : ∑ j : Fin k, z i₀ j = 0 := by
          rw [hSeq, Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).2)] at hsum0
          exact hsum0
        have hne : ∑ j : Fin k, z i₀ j ≠ y i₀ := by rw [hsum_i0]; exact (hy i₀).symm
        rw [pmfPi_real_apply]
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        rw [pmfReal_ikosShareTuplePMF, ite_eq_right_iff.mpr fun h => absurd h hne]
      · rw [ite_eq_right_iff.mpr fun h => absurd h hsum0]
    rw [Finset.sum_eq_zero fun z _ => hzero z]
    positivity
  · -- Case 2: S does not lie in a single user; pick (i₀, j₀) ∈ S and (i₀, j₁) ∉ S.
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨⟨i₀, j₀⟩, hmem0⟩ := hSne
    have hex_out : ∃ j₁ : Fin k, (i₀, j₁) ∉ S := by
      by_contra hnone
      push Not at hnone
      have hsub : Finset.univ.image (fun j : Fin k => (i₀, j)) ⊆ S := by
        intro idx hidx
        rw [Finset.mem_image] at hidx
        obtain ⟨j, _, rfl⟩ := hidx
        exact hnone j
      have hSeq : Finset.univ.image (fun j : Fin k => (i₀, j)) = S := by
        refine Finset.eq_of_subset_of_card_le hsub ?_
        rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2),
            Finset.card_univ, Fintype.card_fin, hS]
      apply hall
      refine ⟨i₀, fun idx hidx => ?_⟩
      rw [← hSeq, Finset.mem_image] at hidx
      obtain ⟨j, _, rfl⟩ := hidx
      rfl
    obtain ⟨j₁, hnotmem1⟩ := hex_out
    have hjne : j₀ ≠ j₁ := fun h => hnotmem1 (h ▸ hmem0)
    -- Shift bijection preserving every user's sum while shifting ∑_{idx ∈ S} z by +c.
    let shift (c : ZMod p) (z : Fin m → Fin k → ZMod p) : Fin m → Fin k → ZMod p :=
      fun i j => if i = i₀ ∧ j = j₀ then z i j + c
                 else if i = i₀ ∧ j = j₁ then z i j - c
                 else z i j
    have hshift_inv : ∀ c z, shift (-c) (shift c z) = z := by
      intro c z
      funext i j
      by_cases h0 : i = i₀ ∧ j = j₀
      · simp [shift, h0]
      · by_cases h1 : i = i₀ ∧ j = j₁
        · simp [shift, h1, hjne.symm]
        · simp [shift, h0, h1]
    have hshift_user_sum : ∀ c z i, ∑ j : Fin k, shift c z i j = ∑ j : Fin k, z i j := by
      intro c z i
      by_cases hi : i = i₀
      · rw [hi]
        have hstep : ∀ j : Fin k, shift c z i₀ j =
            z i₀ j + (if j = j₀ then c else 0) - (if j = j₁ then c else 0) := by
          intro j
          by_cases h0 : j = j₀
          · rw [h0]; simp [shift, hjne]
          · by_cases h1 : j = j₁
            · rw [h1]; simp [shift, hjne.symm]
            · simp [shift, h0, h1]
        simp_rw [hstep, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        simp [Finset.sum_ite_eq']
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp [shift, hi]
    have hshift_prob : ∀ c z, pmfReal Pz (shift c z) = pmfReal Pz z := by
      intro c z
      rw [pmfPi_real_apply, pmfPi_real_apply]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [pmfReal_ikosShareTuplePMF, hshift_user_sum]
    have hshift_S_sum : ∀ c z, ∑ idx ∈ S, shift c z idx.1 idx.2 =
        (∑ idx ∈ S, z idx.1 idx.2) + c := by
      intro c z
      have hterm : ∀ idx ∈ S, shift c z idx.1 idx.2 =
          z idx.1 idx.2 + (if idx = (i₀, j₀) then c else 0) := by
        intro idx hidx
        have hnot1 : ¬ (idx.1 = i₀ ∧ idx.2 = j₁) := fun ⟨h1, h2⟩ =>
          hnotmem1 (by rw [← h1, ← h2]; exact hidx)
        by_cases h0 : idx = (i₀, j₀)
        · rw [h0]; simp [shift]
        · have h0' : ¬ (idx.1 = i₀ ∧ idx.2 = j₀) := fun ⟨h1, h2⟩ =>
            h0 (Prod.ext h1 h2)
          simp [shift, h0, h0', hnot1]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp [hmem0]
    let probAt : ZMod p → ℝ := fun c =>
      ∑ z : Fin m → Fin k → ZMod p, if ∑ idx ∈ S, z idx.1 idx.2 = c then pmfReal Pz z else 0
    have hprob_eq : ∀ c : ZMod p, probAt c = probAt 0 := by
      intro c
      unfold probAt
      refine Finset.sum_bij (fun z _ => shift (-c) z) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h
        have h1 := congrArg (shift c) h
        have ha : shift c (shift (-c) a) = a := by simpa [neg_neg] using hshift_inv (-c) a
        have hb : shift c (shift (-c) b) = b := by simpa [neg_neg] using hshift_inv (-c) b
        rw [ha, hb] at h1
        exact h1
      · intro z _
        exact ⟨shift c z, Finset.mem_univ _, hshift_inv c z⟩
      · intro z _
        have hiff : (∑ idx ∈ S, z idx.1 idx.2 = c) ↔
            (∑ idx ∈ S, shift (-c) z idx.1 idx.2 = 0) := by
          rw [hshift_S_sum]
          constructor <;> intro h
          · rw [h, add_neg_cancel]
          · exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h)
        rw [hshift_prob]
        by_cases hc : ∑ idx ∈ S, z idx.1 idx.2 = c
        · simp [hc, hiff.mp hc]
        · simp [hc, mt hiff.mpr hc]
    have hsum_one : ∑ c : ZMod p, probAt c = 1 := by
      unfold probAt
      rw [Finset.sum_comm]
      have hinner : ∀ z : Fin m → Fin k → ZMod p,
          (∑ c : ZMod p, if ∑ idx ∈ S, z idx.1 idx.2 = c then pmfReal Pz z else 0) =
            pmfReal Pz z := by
        intro z
        simp [Finset.sum_ite_eq]
      simp_rw [hinner]
      exact pmfReal_sum_one Pz
    have hconst : ∑ c : ZMod p, probAt c = (p : ℝ) * probAt 0 := by
      simp_rw [hprob_eq, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    have hval : probAt 0 = 1 / (p : ℝ) := by
      rw [eq_div_iff hp_pos.ne']
      linarith
    exact le_of_eq hval

/-- **Theorem 4(2) Failure Side (`thm:barriers`)**:
For `n ≥ 3` with `3 ∣ n`, `k ≥ 100` (in particular `k ≥ 120 ln n + 100`), and
`p = ⌊(19 n / 20)^k⌋`, restricting the symmetric, i.i.d., private-coin `k`-message IKOS protocol
to `m = n / 3` users CANNOT satisfy `IsShuffleDP` for ANY `ε' ≥ 0` and ANY
`δ' < 1 / 2 - 2 * exp (ε' - k / 22)`. -/
theorem thm_4_part2_ikos_failure_on_n_div_3
    {n k : ℕ} (hn : 3 ≤ n) (h3 : 3 ∣ n) (hk : 100 ≤ k)
    {ε' δ' : ℝ} (hδ' : δ' < 1 / 2 - 2 * Real.exp (ε' - (k : ℝ) / 22)) :
    let p := Nat.floor ((19 * (n : ℝ) / 20) ^ k)
    haveI : NeZero p := ⟨by have := (ikos_p_bounds hn hk).1; omega⟩
    ¬ (ikosProtocol (n / 3) k p (by omega)).IsShuffleDP ε' δ' := by
  intro p hdp
  set m : ℕ := n / 3 with hm_def
  have hm_ge1 : 1 ≤ m := by omega
  have h3m : 3 * m = n := Nat.mul_div_cancel' h3
  have hk1 : 1 ≤ k := by omega
  have ⟨hp4, hp_half, _⟩ := ikos_p_bounds hn hk
  have _ : NeZero p := ⟨by omega⟩
  classical
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  let _ : MeasurableSpace (Unit × BoundedMultiset (ZMod p) (m * k)) := ⊤
  have _ : DiscreteMeasurableSpace (Unit × BoundedMultiset (ZMod p) (m * k)) := ⟨fun _ => trivial⟩
  have hδ'0 : 0 ≤ δ' := hdp.2.2.1
  -- Adjacent datasets X0 = (false, true, ..., true) and X1 = (true, ..., true) on Fin m.
  let i0 : Fin m := ⟨0, by omega⟩
  let X0 : Fin m → Bool := fun i => if i = i0 then false else true
  let X1 : Fin m → Bool := fun _ => true
  have hadj : HammingAdj X0 X1 := by
    have hsub : Finset.univ.filter (fun i : Fin m => X0 i ≠ X1 i) ⊆ {i0} := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, X0, X1, ne_eq] at hi
      by_cases h : i = i0
      · exact Finset.mem_singleton.mpr h
      · simp [h] at hi
    calc (Finset.univ.filter (fun i : Fin m => X0 i ≠ X1 i)).card
        ≤ ({i0} : Finset (Fin m)).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton i0
  -- Event E: the shuffled histogram contains a k-element sub-multiset summing to 0 in ZMod p.
  let E_hist : Set (Multiset (ZMod p)) :=
    { h | ∃ s : Multiset (ZMod p), s ≤ h ∧ s.card = k ∧ s.sum = 0 }
  let E_view : Set (Unit × BoundedMultiset (ZMod p) (m * k)) := { vh | vh.2.val ∈ E_hist }
  have hdp_E := hdp.2.2.2 X0 X1 hadj E_view (MeasurableSet.of_discrete)
  have hdp_real :
      (((ikosProtocol m k p hk1).shuffleViewPMF X0).toMeasure E_view).toReal ≤
        Real.exp ε' * (((ikosProtocol m k p hk1).shuffleViewPMF X1).toMeasure E_view).toReal + δ' := by
    have htr := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _),
        ENNReal.ofReal_ne_top⟩) hdp_E
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
          ENNReal.ofReal_ne_top,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _),
        ENNReal.toReal_ofReal hδ'0] at htr
    exact htr
  -- Express (ikosProtocol m k p hk1).shuffleViewPMF X as pushforward of (d, z).
  let tupleHist : (Fin m → Fin k → ZMod p) → Multiset (ZMod p) :=
    fun z => ∑ i : Fin m, Multiset.ofList (List.ofFn (z i))
  let tupleHistB : (Fin m → Fin k → ZMod p) → BoundedMultiset (ZMod p) (m * k) :=
    fun z => ⟨tupleHist z, by simp [tupleHist, Multiset.card_sum]⟩
  let userSum (X : Fin m → Bool) (d : Fin m → Bool) (i : Fin m) : ZMod p :=
    (if X i then 1 else 0) + (if d i then 1 else 0)
  let dzPMF (X : Fin m → Bool) : PMF ((Fin m → Bool) × (Fin m → Fin k → ZMod p)) :=
    jointPMF (uniformFintypePMF (Fin m → Bool))
      (fun d => pmfPi (fun i => ikosShareTuplePMF k hk1 p (userSum X d i)))
  have hview_eq : ∀ X : Fin m → Bool,
      (ikosProtocol m k p hk1).shuffleViewPMF X =
        (dzPMF X).map (fun dz => ((), tupleHistB dz.2)) := by
    intro X
    ext ⟨u, h⟩
    have hu : u = () := Subsingleton.elim u ()
    subst hu
    simp only [ShuffleProtocol.shuffleViewPMF, ShuffleProtocol.rawJointPMF, ikosProtocol, dzPMF,
      PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, jointPMF_apply, pmfPi_apply,
      PMF.pure_apply, Fintype.sum_unique, ↓reduceIte, one_mul, Prod.mk.injEq, true_and]
    trans (∑ Y : Fin m → BoundedMultiset (ZMod p) k,
        (if h = shuffleHist Y then 1 else 0) *
          ∏ i : Fin m, ∑ d : Bool, uniformFintypePMF Bool d *
            ∑ z : Fin k → ZMod p, if Y i = tupleToBoundedMultiset z
              then ikosShareTuplePMF k hk1 p ((if X i then 1 else 0) + (if d then 1 else 0)) z
              else 0)
    · refine Finset.sum_congr rfl fun Y _ => ?_
      split_ifs with hh
      · rw [one_mul]
        refine Finset.prod_congr rfl fun i _ => ?_
        simp only [ikosUserRand, PMF.bind_apply, PMF.map_apply, tsum_fintype]
        refine Finset.sum_congr rfl fun d _ => congrArg _ (Finset.sum_congr rfl fun z _ => ?_)
        split_ifs <;> rfl
      · simp
    have hprod_d : ∀ Y : Fin m → BoundedMultiset (ZMod p) k,
        (∏ i : Fin m, ∑ d : Bool, uniformFintypePMF Bool d *
          ∑ z : Fin k → ZMod p, if Y i = tupleToBoundedMultiset z
            then ikosShareTuplePMF k hk1 p ((if X i then 1 else 0) + (if d then 1 else 0)) z
            else 0) =
        ∑ d : Fin m → Bool, uniformFintypePMF (Fin m → Bool) d *
          ∑ z : Fin m → Fin k → ZMod p,
            (if Y = fun i => tupleToBoundedMultiset (z i) then 1 else 0) *
              ∏ i : Fin m, ikosShareTuplePMF k hk1 p (userSum X d i) (z i) := by
      intro Y
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.prod_mul_distrib]
      have hunif : (∏ i : Fin m, uniformFintypePMF Bool (d i)) =
          uniformFintypePMF (Fin m → Bool) d := by
        have hcard : Fintype.card (Fin m → Bool) = 2 ^ m := by simp
        change (∏ _i : Fin m, ENNReal.ofReal (1 / (Fintype.card Bool : ℝ))) =
          ENNReal.ofReal (1 / (Fintype.card (Fin m → Bool) : ℝ))
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← ENNReal.ofReal_pow (by positivity), hcard]
        simp
      rw [hunif]
      congr 1
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hY : Y = fun i => tupleToBoundedMultiset (z i)
      · rw [ite_eq_left_iff.mpr fun h' => absurd hY h', one_mul]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hi : Y i = tupleToBoundedMultiset (z i) := congrFun hY i
        rw [ite_eq_left_iff.mpr fun h' => absurd hi h']
      · rw [ite_eq_right_iff.mpr fun h' => absurd h' hY, zero_mul]
        have hex : ∃ i, Y i ≠ tupleToBoundedMultiset (z i) := by
          by_contra hall; push Not at hall; exact hY (funext hall)
        obtain ⟨i, hi⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right_iff.mpr fun h' => absurd h' hi)
    simp_rw [hprod_d]
    rw [Finset.sum_congr rfl fun Y _ => Finset.mul_sum _ _ _]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp_rw [← mul_assoc]
    have hstep1 : (∑ Y : Fin m → BoundedMultiset (ZMod p) k,
        (if h = shuffleHist Y then 1 else 0) * uniformFintypePMF (Fin m → Bool) d *
          ∑ z : Fin m → Fin k → ZMod p,
            (if Y = fun i => tupleToBoundedMultiset (z i) then 1 else 0) *
              ∏ i : Fin m, ikosShareTuplePMF k hk1 p (userSum X d i) (z i)) =
        uniformFintypePMF (Fin m → Bool) d *
          ∑ z : Fin m → Fin k → ZMod p,
            (if h = tupleHistB z then 1 else 0) *
              ∏ i : Fin m, ikosShareTuplePMF k hk1 p (userSum X d i) (z i) := by
      have h1 : ∀ Y : Fin m → BoundedMultiset (ZMod p) k,
          (if h = shuffleHist Y then 1 else 0) * uniformFintypePMF (Fin m → Bool) d *
            (∑ z : Fin m → Fin k → ZMod p,
              (if Y = fun i => tupleToBoundedMultiset (z i) then 1 else 0) *
                ∏ i : Fin m, ikosShareTuplePMF k hk1 p (userSum X d i) (z i)) =
          uniformFintypePMF (Fin m → Bool) d *
            ∑ z : Fin m → Fin k → ZMod p,
              (if Y = fun i => tupleToBoundedMultiset (z i) then
                (if h = shuffleHist Y then 1 else 0) *
                  ∏ i : Fin m, ikosShareTuplePMF k hk1 p (userSum X d i) (z i) else 0) := by
        intro Y
        rw [mul_comm (if h = shuffleHist Y then 1 else 0), mul_assoc, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hY : Y = fun i => tupleToBoundedMultiset (z i)
        · simp [hY]
        · simp [hY]
      simp_rw [h1, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_ite_eq' Finset.univ (fun i => tupleToBoundedMultiset (z i))]
      simp only [Finset.mem_univ, ↓reduceIte]
      have hsh_eq : shuffleHist (fun i => tupleToBoundedMultiset (z i)) = tupleHistB z := by
        apply Subtype.ext
        rfl
      rw [hsh_eq]
    rw [hstep1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hh : h = tupleHistB z
    · rw [ite_eq_left_iff.mpr fun h' => absurd hh h',
          ite_eq_left_iff.mpr fun h' => absurd hh h', one_mul]
    · rw [ite_eq_right_iff.mpr fun h' => absurd h' hh,
          ite_eq_right_iff.mpr fun h' => absurd h' hh, zero_mul, mul_zero]
  -- Evaluate probabilities via dzPMF
  have hprob_dz : ∀ X : Fin m → Bool,
      (((ikosProtocol m k p hk1).shuffleViewPMF X).toMeasure E_view).toReal =
        ∑ d : Fin m → Bool, pmfReal (uniformFintypePMF (Fin m → Bool)) d *
          ∑ z : Fin m → Fin k → ZMod p,
            if tupleHist z ∈ E_hist
            then pmfReal (pmfPi (fun i => ikosShareTuplePMF k hk1 p (userSum X d i))) z
            else 0 := by
    intro X
    let _ : MeasurableSpace ((Fin m → Bool) × (Fin m → Fin k → ZMod p)) := ⊤
    have _ : DiscreteMeasurableSpace ((Fin m → Bool) × (Fin m → Fin k → ZMod p)) := ⟨fun _ => trivial⟩
    rw [hview_eq X, DPTheory.pmf_map_toMeasure,
        Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete]
    rw [pmf_toMeasure_apply_finset]
    simp only [Set.mem_preimage, E_view, Set.mem_ofPred_eq, tupleHistB, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hE : tupleHist z ∈ E_hist
    · rw [ite_eq_left_iff.mpr fun h' => absurd hE h',
          ite_eq_left_iff.mpr fun h' => absurd hE h']
      dsimp only [dzPMF]
      rw [pmfReal_jointPMF]
    · rw [ite_eq_right_iff.mpr fun h' => absurd h' hE,
          ite_eq_right_iff.mpr fun h' => absurd h' hE, mul_zero]
  -- Lower bound on X0: whenever d i0 = false, user i0's shares sum to 0 ∈ E_hist!
  have hX0_ge : (1 / 2 : ℝ) ≤
      (((ikosProtocol m k p hk1).shuffleViewPMF X0).toMeasure E_view).toReal := by
    rw [hprob_dz X0]
    have hterm_ge : ∀ d : Fin m → Bool,
        (if d i0 = false then pmfReal (uniformFintypePMF (Fin m → Bool)) d else 0) ≤
        pmfReal (uniformFintypePMF (Fin m → Bool)) d *
          ∑ z : Fin m → Fin k → ZMod p,
            if tupleHist z ∈ E_hist
            then pmfReal (pmfPi (fun i => ikosShareTuplePMF k hk1 p (userSum X0 d i))) z
            else 0 := by
      intro d
      by_cases hd0 : d i0 = false
      · simp only [hd0, ↓reduceIte]
        have hsum_one_d :
            (∑ z : Fin m → Fin k → ZMod p,
              if tupleHist z ∈ E_hist
              then pmfReal (pmfPi (fun i => ikosShareTuplePMF k hk1 p (userSum X0 d i))) z
              else 0) = 1 := by
          rw [← pmfReal_sum_one (pmfPi (fun i => ikosShareTuplePMF k hk1 p (userSum X0 d i)))]
          refine Finset.sum_congr rfl fun z _ => ?_
          by_cases hz : ∑ j : Fin k, z i0 j = 0
          · have hmem : tupleHist z ∈ E_hist := by
              refine ⟨Multiset.ofList (List.ofFn (z i0)), ?_, by simp, ?_⟩
              · exact Finset.single_le_sum (fun _ _ => Multiset.zero_le _) (Finset.mem_univ i0)
              · rw [Multiset.sum_coe, List.sum_ofFn, hz]
            simp [hmem]
          · have hp0 : pmfReal (pmfPi (fun i => ikosShareTuplePMF k hk1 p (userSum X0 d i))) z = 0 := by
              rw [pmfPi_real_apply]
              refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
              have hus : userSum X0 d i0 = 0 := by simp [userSum, X0, hd0]
              simp [pmfReal_ikosShareTuplePMF, hus, hz]
            by_cases hmem : tupleHist z ∈ E_hist <;> simp [hmem, hp0]
        rw [hsum_one_d, mul_one]
      · simp only [hd0]
        exact mul_nonneg (pmfReal_nonneg _ _) (Finset.sum_nonneg fun z _ => by
          by_cases hmem : tupleHist z ∈ E_hist
          · simp [hmem, pmfReal_nonneg]
          · simp [hmem])
    calc (1 / 2 : ℝ) = ∑ d : Fin m → Bool,
            if d i0 = false then pmfReal (uniformFintypePMF (Fin m → Bool)) d else 0 := by
          have hpmf : ∀ d : Fin m → Bool,
              pmfReal (uniformFintypePMF (Fin m → Bool)) d =
                ∏ i : Fin m, bernBit (1 / 2) (d i) := by
            intro d
            rw [pmfReal_uniformFintypePMF]
            have hprod : ∏ i : Fin m, bernBit (1 / 2) (d i) = (1 / 2 : ℝ) ^ m := by
              have hb : ∀ b : Bool, bernBit (1 / 2) b = 1 / 2 := by
                intro b; cases b <;> norm_num [bernBit]
              simp_rw [hb, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            rw [hprod, one_div_pow, Fintype.card_pi]
            simp
          have hrew : ∀ d : Fin m → Bool,
              (if d i0 = false then pmfReal (uniformFintypePMF (Fin m → Bool)) d else 0) =
                (∏ i : Fin m, bernBit (1 / 2) (d i)) * (if d i0 = false then 1 else 0) := by
            intro d; rw [hpmf]; split_ifs <;> ring
          rw [Finset.sum_congr rfl fun d _ => hrew d]
          rw [sum_prod_eval (p := fun _ => bernBit (1 / 2)) (fun _ => bernBit_sum_one (1 / 2)) i0
            (h := fun b => if b = false then (1 : ℝ) else 0)]
          norm_num [bernBit]
      _ ≤ _ := Finset.sum_le_sum fun d _ => hterm_ge d
  -- Upper bound on X1: every user has y_i ∈ {1, 2} ≠ 0, so union bound over choose (mk) k subsets!
  have hX1_lt :
      (((ikosProtocol m k p hk1).shuffleViewPMF X1).toMeasure E_view).toReal <
        2 * Real.exp (-(k : ℝ) / 22) := by
    rw [hprob_dz X1]
    have hinner_le : ∀ d : Fin m → Bool,
        (∑ z : Fin m → Fin k → ZMod p,
          if tupleHist z ∈ E_hist
          then pmfReal (pmfPi (fun i => ikosShareTuplePMF k hk1 p (userSum X1 d i))) z
          else 0) ≤
        (Nat.choose (m * k) k : ℝ) / (p : ℝ) := by
      intro d
      have hy_ne : ∀ i : Fin m, userSum X1 d i ≠ 0 := by
        intro i
        have hp2 : 2 < p := by omega
        unfold userSum
        simp only [X1, ↓reduceIte]
        cases d i
        · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
          intro h
          have h1 : ((1 : ℕ) : ZMod p).val = 1 := ZMod.val_natCast_of_lt (by omega)
          rw [Nat.cast_one, h, ZMod.val_zero] at h1
          omega
        · simp only [↓reduceIte]
          intro h
          have h2 : ((2 : ℕ) : ZMod p).val = 2 := ZMod.val_natCast_of_lt hp2
          have h11 : (1 : ZMod p) + 1 = ((2 : ℕ) : ZMod p) := by norm_num
          rw [h11] at h
          rw [h, ZMod.val_zero] at h2
          omega
      let Pz := pmfPi (fun i => ikosShareTuplePMF k hk1 p (userSum X1 d i))
      have hpoint : ∀ z : Fin m → Fin k → ZMod p,
          (if tupleHist z ∈ E_hist then pmfReal Pz z else 0) ≤
            ∑ S ∈ (Finset.univ : Finset (Fin m × Fin k)).powersetCard k,
              if ∑ idx ∈ S, z idx.1 idx.2 = 0 then pmfReal Pz z else 0 := by
        intro z
        by_cases hmem : tupleHist z ∈ E_hist
        · simp only [hmem, ↓reduceIte]
          obtain ⟨s, hs_le, hs_card, hs_sum⟩ := hmem
          let v : Fin (m * k) → ZMod p := fun t => z (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2
          have hv_eq : Multiset.ofList (List.ofFn v) = tupleHist z := by
            have h1 : Multiset.ofList (List.ofFn v) = (Finset.univ : Finset (Fin (m * k))).val.map v := by
              have hl : List.ofFn v = (List.finRange (m * k)).map v := by
                apply List.ext_get <;> simp
              change (List.ofFn v : Multiset (ZMod p)) =
                (List.finRange (m * k) : Multiset (Fin (m * k))).map v
              rw [Multiset.map_coe, hl]
            ext a
            rw [h1, Multiset.count_map]
            unfold tupleHist
            rw [Multiset.count_sum']
            have hrow_cnt : ∀ i : Fin m,
                Multiset.count a (Multiset.ofList (List.ofFn (z i))) =
                  (Finset.univ.filter (fun j : Fin k => a = z i j)).card := by
              intro i
              have hl : List.ofFn (z i) = (List.finRange k).map (z i) := by
                apply List.ext_get <;> simp
              change Multiset.count a ((List.ofFn (z i) : List (ZMod p)) : Multiset (ZMod p)) = _
              rw [hl, ← Multiset.map_coe, Multiset.count_map]
              rfl
            simp_rw [hrow_cnt]
            have hbi : (Multiset.filter (fun t : Fin (m * k) => a = v t) Finset.univ.val).card =
                (Finset.univ.filter (fun idx : Fin m × Fin k => a = z idx.1 idx.2)).card := by
              change (Finset.univ.filter (fun t : Fin (m * k) => a = v t)).card = _
              refine Finset.card_bij (fun t _ => finProdFinEquiv.symm t) ?_ ?_ ?_
              · intro t ht
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, v] at ht ⊢
                exact ht
              · intro t₁ _ t₂ _ h; exact finProdFinEquiv.symm.injective h
              · intro idx hidx
                refine ⟨finProdFinEquiv idx, ?_, by simp⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, v] at hidx ⊢
                simpa using hidx
            rw [hbi]
            rw [show (Finset.univ.filter (fun idx : Fin m × Fin k => a = z idx.1 idx.2)).card =
                ∑ i : Fin m, (Finset.univ.filter (fun j : Fin k => a = z i j)).card by
              simp only [Finset.card_filter, Fintype.sum_prod_type]]
          rw [← hv_eq] at hs_le
          obtain ⟨I, hI_mem, hI_eq⟩ := exists_powersetCard_submultiset v ⟨s, hs_card⟩ hs_le
          let S : Finset (Fin m × Fin k) := I.image finProdFinEquiv.symm
          have hS_card : S.card = k := by
            rw [Finset.card_image_of_injective _ finProdFinEquiv.symm.injective]
            exact (Finset.mem_powersetCard.mp hI_mem).2
          have hS_mem : S ∈ (Finset.univ : Finset (Fin m × Fin k)).powersetCard k :=
            Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS_card⟩
          have hS_sum : ∑ idx ∈ S, z idx.1 idx.2 = 0 := by
            rw [Finset.sum_image (fun a _ b _ h => finProdFinEquiv.symm.injective h)]
            change (I.val.map v).sum = 0
            rw [hI_eq, hs_sum]
          calc pmfReal Pz z
              = if ∑ idx ∈ S, z idx.1 idx.2 = 0 then pmfReal Pz z else 0 := by
                rw [ite_eq_left_iff.mpr fun h => absurd hS_sum h]
            _ ≤ ∑ T ∈ (Finset.univ : Finset (Fin m × Fin k)).powersetCard k,
                  if ∑ idx ∈ T, z idx.1 idx.2 = 0 then pmfReal Pz z else 0 :=
                Finset.single_le_sum (f := fun T => if ∑ idx ∈ T, z idx.1 idx.2 = 0 then pmfReal Pz z else 0)
                  (fun T _ => by split_ifs <;> [exact pmfReal_nonneg _ _; exact le_rfl]) hS_mem
        · rw [ite_eq_right_iff.mpr fun h => absurd h hmem]
          exact Finset.sum_nonneg fun T _ => by
            split_ifs <;> [exact pmfReal_nonneg _ _; exact le_rfl]
      calc (∑ z : Fin m → Fin k → ZMod p, if tupleHist z ∈ E_hist then pmfReal Pz z else 0)
          ≤ ∑ z : Fin m → Fin k → ZMod p,
              ∑ S ∈ (Finset.univ : Finset (Fin m × Fin k)).powersetCard k,
                if ∑ idx ∈ S, z idx.1 idx.2 = 0 then pmfReal Pz z else 0 :=
            Finset.sum_le_sum fun z _ => hpoint z
        _ = ∑ S ∈ (Finset.univ : Finset (Fin m × Fin k)).powersetCard k,
              ∑ z : Fin m → Fin k → ZMod p,
                if ∑ idx ∈ S, z idx.1 idx.2 = 0 then pmfReal Pz z else 0 := Finset.sum_comm
        _ ≤ ∑ S ∈ (Finset.univ : Finset (Fin m × Fin k)).powersetCard k, (1 / (p : ℝ)) :=
            Finset.sum_le_sum fun S hS =>
              ikos_subset_sum_zero_prob_le hk1 (userSum X1 d) hy_ne S
                (Finset.mem_powersetCard.mp hS).2
        _ = (Nat.choose (m * k) k : ℝ) / (p : ℝ) := by
            rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
                Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
    have havg_le :
        (∑ d : Fin m → Bool, pmfReal (uniformFintypePMF (Fin m → Bool)) d *
          ∑ z : Fin m → Fin k → ZMod p,
            if tupleHist z ∈ E_hist
            then pmfReal (pmfPi (fun i => ikosShareTuplePMF k hk1 p (userSum X1 d i))) z
            else 0) ≤
        (Nat.choose (m * k) k : ℝ) / (p : ℝ) := by
      calc _ ≤ ∑ d : Fin m → Bool, pmfReal (uniformFintypePMF (Fin m → Bool)) d *
              ((Nat.choose (m * k) k : ℝ) / (p : ℝ)) :=
            Finset.sum_le_sum fun d _ =>
              mul_le_mul_of_nonneg_left (hinner_le d) (pmfReal_nonneg _ _)
        _ = (∑ d : Fin m → Bool, pmfReal (uniformFintypePMF (Fin m → Bool)) d) *
              ((Nat.choose (m * k) k : ℝ) / (p : ℝ)) := (Finset.sum_mul _ _ _).symm
        _ = (Nat.choose (m * k) k : ℝ) / (p : ℝ) := by rw [pmfReal_sum_one, one_mul]
    have hch_lt : (Nat.choose (m * k) k : ℝ) < (Real.exp 1 * (m : ℝ)) ^ k := by
      have h1 := choose_nk_k_lt_half_exp hm_ge1 hk1
      have hpos : (0 : ℝ) < (Real.exp 1 * (m : ℝ)) ^ k := by positivity
      linarith
    have hm_eq : (m : ℝ) = (n : ℝ) / 3 := by
      have h3mR : 3 * (m : ℝ) = (n : ℝ) := by exact_mod_cast h3m
      linarith
    have hdiv_lt : (Nat.choose (m * k) k : ℝ) / (p : ℝ) < 2 * Real.exp (-(k : ℝ) / 22) := by
      have hratio : (Real.exp 1 * (m : ℝ)) ^ k / ((1 / 2 : ℝ) * (19 * (n : ℝ) / 20) ^ k) =
          2 * (20 * Real.exp 1 / 57) ^ k := by
        rw [hm_eq]
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have hstep : Real.exp 1 * ((n : ℝ) / 3) / (19 * (n : ℝ) / 20) = 20 * Real.exp 1 / 57 := by
          have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
          field_simp [hn_ne]
          ring
        have h1 : (Real.exp 1 * ((n : ℝ) / 3)) ^ k / ((1 / 2 : ℝ) * (19 * (n : ℝ) / 20) ^ k) =
            2 * ((Real.exp 1 * ((n : ℝ) / 3)) ^ k / (19 * (n : ℝ) / 20) ^ k) := by ring
        rw [h1, ← div_pow, hstep]
      have hpow_lt : (20 * Real.exp 1 / 57) ^ k < Real.exp (-(k : ℝ) / 22) := by
        have h1 : (20 * Real.exp 1 / 57) ^ k < (Real.exp (-(1 / 22 : ℝ))) ^ k :=
          pow_lt_pow_left₀ twenty_e_div_57_lt_exp_neg (by positivity) (by omega)
        rw [← Real.exp_natCast_mul] at h1
        have h2 : (k : ℝ) * -(1 / 22 : ℝ) = -(k : ℝ) / 22 := by ring
        rwa [h2] at h1
      calc (Nat.choose (m * k) k : ℝ) / (p : ℝ)
          ≤ (Nat.choose (m * k) k : ℝ) / ((1 / 2 : ℝ) * (19 * (n : ℝ) / 20) ^ k) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hp_half
        _ < (Real.exp 1 * (m : ℝ)) ^ k / ((1 / 2 : ℝ) * (19 * (n : ℝ) / 20) ^ k) :=
            div_lt_div_of_pos_right hch_lt (by positivity)
        _ = 2 * (20 * Real.exp 1 / 57) ^ k := hratio
        _ < 2 * Real.exp (-(k : ℝ) / 22) := by linarith
    exact lt_of_le_of_lt havg_le hdiv_lt
  have hprod_lt : Real.exp ε' *
      (((ikosProtocol m k p hk1).shuffleViewPMF X1).toMeasure E_view).toReal <
      2 * Real.exp (ε' - (k : ℝ) / 22) := by
    have h1 := mul_lt_mul_of_pos_left hX1_lt (Real.exp_pos ε')
    have h2 : Real.exp ε' * (2 * Real.exp (-(k : ℝ) / 22)) = 2 * Real.exp (ε' - (k : ℝ) / 22) := by
      rw [mul_left_comm, ← Real.exp_add]
      congr 2; ring
    linarith
  linarith

/-! ### Binomial `(ε, δ)`-DP and TV-Triangle Transfer -/

/-- Count of `true` entries in a Boolean vector `d : Fin n → Bool`, as `Fin (n + 1)`. -/
def boolCountFin {n : ℕ} (d : Fin n → Bool) : Fin (n + 1) :=
  ⟨(Finset.univ.filter (fun i : Fin n => d i = true)).card,
    Nat.lt_succ_of_le (by
      calc (Finset.univ.filter (fun i : Fin n => d i = true)).card
          ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
        _ = n := Fintype.card_fin n)⟩

/-- Exact `Bin(n, 1/2)` PMF on `Fin (n + 1)`. -/
noncomputable def binHalfPMF (n : ℕ) : PMF (Fin (n + 1)) :=
  (uniformFintypePMF (Fin n → Bool)).map boolCountFin

lemma pmfReal_binHalfPMF (n : ℕ) (r : Fin (n + 1)) :
    pmfReal (binHalfPMF n) r = (Nat.choose n r.1 : ℝ) / (2 : ℝ) ^ n := by
  unfold binHalfPMF pmfReal
  rw [PMF.map_apply, tsum_fintype]
  have hfilt : (∑ d : Fin n → Bool,
      @ite ℝ≥0∞ (r = boolCountFin d) (Classical.propDecidable _)
        (uniformFintypePMF (Fin n → Bool) d) 0) =
      ((Finset.univ.filter (fun d : Fin n → Bool =>
          (Finset.univ.filter (fun i : Fin n => d i = true)).card = r.1)).card : ℝ≥0∞) *
        ENNReal.ofReal (1 / (2 : ℝ) ^ n) := by
    have hcon : (∑ d : Fin n → Bool,
        @ite ℝ≥0∞ (r = boolCountFin d) (Classical.propDecidable _)
          (uniformFintypePMF (Fin n → Bool) d) 0) =
        ∑ d : Fin n → Bool,
          if (Finset.univ.filter (fun i : Fin n => d i = true)).card = r.1
          then ENNReal.ofReal (1 / (2 : ℝ) ^ n) else 0 := by
      refine Finset.sum_congr rfl fun d _ => ?_
      have hiff : r = boolCountFin d ↔ (Finset.univ.filter (fun i : Fin n => d i = true)).card = r.1 := by
        constructor
        · intro h; exact (congrArg Fin.val h).symm
        · intro h; exact Fin.ext h.symm
      have hconst : uniformFintypePMF (Fin n → Bool) d = ENNReal.ofReal (1 / (2 : ℝ) ^ n) := by
        change ENNReal.ofReal (1 / (Fintype.card (Fin n → Bool) : ℝ)) = _
        simp
      by_cases hc : (Finset.univ.filter (fun i : Fin n => d i = true)).card = r.1
      · simp [hc, hiff.mpr hc, hconst]
      · simp [hc, mt hiff.mp hc]
    rw [hcon, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hfilt, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)]
  have hcard : (Finset.univ.filter (fun d : Fin n → Bool =>
      (Finset.univ.filter (fun i : Fin n => d i = true)).card = r.1)).card = Nat.choose n r.1 := by
    have hbi : (Finset.univ.filter (fun d : Fin n → Bool =>
        (Finset.univ.filter (fun i : Fin n => d i = true)).card = r.1)).card =
        ((Finset.univ : Finset (Fin n)).powersetCard r.1).card := by
      refine Finset.card_bij (fun d _ => Finset.univ.filter (fun i : Fin n => d i = true)) ?_ ?_ ?_
      · intro d hd
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hd).2⟩
      · intro d₁ _ d₂ _ h
        funext i
        have hi := Finset.ext_iff.mp h i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        cases h1 : d₁ i <;> cases h2 : d₂ i <;> simp_all
      · intro A hA
        refine ⟨fun i => decide (i ∈ A), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
          convert (Finset.mem_powersetCard.mp hA).2
          ext i; simp
        · ext i; simp
    rw [hbi, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hcard, mul_one_div]

/-- `binomial_half_approxDP`: For `n ≥ 1`, `ε > 0`, `c_ε = (exp ε - 1) / (2 * (exp ε + 1))`,
and `n ≥ 4 / (exp ε - 1)`, adding `B ~ Bin(n, 1/2)` to an integer query of sensitivity `≤ 1`
satisfies `ProbApproxDP` with `(ε, exp (-c_ε^2 * n / 2))`. -/
theorem binomial_half_approxDP {X : Type*} {adj : X → X → Prop} {n : ℕ}
    (f : X → ℕ) (hsens : ∀ x₁ x₂, adj x₁ x₂ → f x₁ ≤ f x₂ + 1 ∧ f x₂ ≤ f x₁ + 1)
    {ε : ℝ} (hε : 0 < ε)
    (hn_eps : 4 / (Real.exp ε - 1) ≤ (n : ℝ)) :
    let cε : ℝ := (Real.exp ε - 1) / (2 * (Real.exp ε + 1))
    let M : X → Measure ℕ := fun x => ((binHalfPMF n).map (fun r => f x + r.1)).toMeasure
    ProbApproxDP M adj ε (Real.exp (-(cε ^ 2) * (n : ℝ) / 2)) := by
  intro cε M
  refine ⟨fun x => PMF.toMeasure.isProbabilityMeasure _, hε.le, (Real.exp_pos _).le, ?_⟩
  intro x₁ x₂ hadj E _
  have hexp_gt1 : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hε
  have hcε_pos : 0 < cε := div_pos (by linarith) (by positivity)
  have h1 : f x₁ ≤ f x₂ + 1 := (hsens x₁ x₂ hadj).1
  have h2 : f x₂ ≤ f x₁ + 1 := (hsens x₁ x₂ hadj).2
  -- Prove the real-valued inequality for arbitrary E : Set ℕ
  suffices hreal :
      (M x₁ E).toReal ≤ Real.exp ε * (M x₂ E).toReal + Real.exp (-(cε ^ 2) * (n : ℝ) / 2) by
    have hL : M x₁ E = ENNReal.ofReal (M x₁ E).toReal :=
      (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    have hR : ENNReal.ofReal (Real.exp ε) * M x₂ E +
        ENNReal.ofReal (Real.exp (-(cε ^ 2) * (n : ℝ) / 2)) =
        ENNReal.ofReal (Real.exp ε * (M x₂ E).toReal + Real.exp (-(cε ^ 2) * (n : ℝ) / 2)) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (Real.exp_nonneg _), ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [hL, hR]
    exact ENNReal.ofReal_le_ofReal hreal
  -- Evaluate (M x E).toReal as a finite sum over Fin (n + 1)
  classical
  have hM_eval : ∀ x : X, (M x E).toReal =
      ∑ r : Fin (n + 1), if (f x + r.1) ∈ E then pmfReal (binHalfPMF n) r else 0 := by
    intro x
    change (((binHalfPMF n).map (fun r => f x + r.1)).toMeasure E).toReal = _
    rw [DPTheory.pmf_map_toMeasure, Measure.map_apply (by fun_prop) MeasurableSet.of_discrete,
        pmf_toMeasure_apply_finset]
    rfl
  rw [hM_eval x₁, hM_eval x₂]
  -- Three cases: f x₁ = f x₂, f x₁ = f x₂ + 1, f x₂ = f x₁ + 1
  by_cases heq : f x₁ = f x₂
  · rw [heq]
    have hnn : 0 ≤ ∑ r : Fin (n + 1), if f x₂ + r.1 ∈ E then pmfReal (binHalfPMF n) r else 0 :=
      Finset.sum_nonneg fun r _ => by split_ifs <;> [exact pmfReal_nonneg _ _; exact le_rfl]
    have hpos_e : (0 : ℝ) < Real.exp (-(cε ^ 2) * (n : ℝ) / 2) := Real.exp_pos _
    nlinarith
  -- Key common hockey-stick bound:
  -- ∑_{r : Fin (n + 1)} max (Pr[B = r] - e^ε * Pr[B = r + 1]) 0 ≤ exp(-cε^2 * n / 2)
  let pB : ℕ → ℝ := fun k => if hk : k ≤ n then (Nat.choose n k : ℝ) / (2 : ℝ) ^ n else 0
  have hpB_eq : ∀ r : Fin (n + 1), pmfReal (binHalfPMF n) r = pB r.1 := by
    intro r
    rw [pmfReal_binHalfPMF]
    simp [pB, Nat.le_of_lt_succ r.2]
  have hhs_le : (∑ r : Fin (n + 1), max (pB r.1 - Real.exp ε * pB (r.1 + 1)) 0) ≤
      Real.exp (-(cε ^ 2) * (n : ℝ) / 2) := by
    let t : ℝ := (Real.exp ε * (n : ℝ) - 1) / (Real.exp ε + 1)
    have ht_ge : (n : ℝ) * (1 / 2 + cε / 2) ≤ t := by
      have hden_pos : (0 : ℝ) < Real.exp ε + 1 := by positivity
      have hstep : (Real.exp ε - 1) * (n : ℝ) ≥ 4 := by
        have := (div_le_iff₀ (by linarith : (0 : ℝ) < Real.exp ε - 1)).mp hn_eps
        linarith
      have hdiff : t - (n : ℝ) * (1 / 2 + cε / 2) =
          ((Real.exp ε - 1) * (n : ℝ) - 4) / (4 * (Real.exp ε + 1)) := by
        dsimp [t, cε]
        field_simp [hden_pos.ne']
        ring
      have hnn : 0 ≤ ((Real.exp ε - 1) * (n : ℝ) - 4) / (4 * (Real.exp ε + 1)) :=
        div_nonneg (by linarith) (by positivity)
      linarith
    have hterm_le : ∀ r : Fin (n + 1),
        max (pB r.1 - Real.exp ε * pB (r.1 + 1)) 0 ≤
          if (n : ℝ) * (1 / 2 + cε / 2) ≤ (r.1 : ℝ) then pmfReal (binHalfPMF n) r else 0 := by
      intro r
      rw [hpB_eq r]
      by_cases hr_big : (n : ℝ) * (1 / 2 + cε / 2) ≤ (r.1 : ℝ)
      · simp only [hr_big, ↓reduceIte]
        have hpB_nn : 0 ≤ pB (r.1 + 1) := by
          dsimp [pB]; split_ifs <;> positivity
        have hpB_r_nn : 0 ≤ pB r.1 := by
          dsimp [pB]; split_ifs <;> positivity
        exact max_le (by nlinarith [Real.exp_nonneg ε]) hpB_r_nn
      · simp only [hr_big, ↓reduceIte]
        refine max_le ?_ le_rfl
        have hr_lt_t : (r.1 : ℝ) < t := lt_of_not_ge hr_big |>.trans_le ht_ge
        have hr_lt_n : r.1 < n := by
          have ht_lt_n : t < (n : ℝ) := by
            dsimp [t]
            rw [div_lt_iff₀ (by positivity)]
            have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hn_eps
            linarith
          have : (r.1 : ℝ) < (n : ℝ) := lt_trans hr_lt_t ht_lt_n
          exact_mod_cast this
        have hle1 : r.1 ≤ n := hr_lt_n.le
        have hle2 : r.1 + 1 ≤ n := hr_lt_n
        simp only [pB, hle1, hle2, ↓reduceDIte]
        -- Use (r + 1) * choose n (r + 1) = (n - r) * choose n r
        have hch : (r.1 + 1) * Nat.choose n (r.1 + 1) = (n - r.1) * Nat.choose n r.1 := by
          have h := Nat.add_one_mul_choose_eq n r.1
          -- Nat.add_one_mul_choose_eq : (n - r) * choose n r = (r + 1) * choose n (r + 1) or similar
          -- Actually use Nat.choose_succ_right_eq : choose n (r + 1) * (r + 1) = choose n r * (n - r)
          have h' := Nat.choose_succ_right_eq n r.1
          linarith
        have hchR : ((r.1 : ℝ) + 1) * (Nat.choose n (r.1 + 1) : ℝ) =
            ((n : ℝ) - (r.1 : ℝ)) * (Nat.choose n r.1 : ℝ) := by
          have hsub : ((n - r.1 : ℕ) : ℝ) = (n : ℝ) - (r.1 : ℝ) := Nat.cast_sub hle1
          rw [← hsub]
          exact_mod_cast hch
        have hratio : (r.1 : ℝ) + 1 ≤ Real.exp ε * ((n : ℝ) - (r.1 : ℝ)) := by
          have ht_mul := (lt_div_iff₀ (by positivity : (0 : ℝ) < Real.exp ε + 1)).mp hr_lt_t
          linarith
        have hnum_le : (Nat.choose n r.1 : ℝ) ≤ Real.exp ε * (Nat.choose n (r.1 + 1) : ℝ) := by
          have hr1_pos : (0 : ℝ) < (r.1 : ℝ) + 1 := by positivity
          have h1 : ((r.1 : ℝ) + 1) * (Nat.choose n r.1 : ℝ) ≤
              Real.exp ε * ((n : ℝ) - (r.1 : ℝ)) * (Nat.choose n r.1 : ℝ) :=
            mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg _)
          have h2 : Real.exp ε * ((n : ℝ) - (r.1 : ℝ)) * (Nat.choose n r.1 : ℝ) =
              ((r.1 : ℝ) + 1) * (Real.exp ε * (Nat.choose n (r.1 + 1) : ℝ)) := by
            have := congrArg (Real.exp ε * ·) hchR
            linarith
          nlinarith
        have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        rw [sub_nonpos, mul_div_assoc']
        exact div_le_div_of_nonneg_right hnum_le h2n_pos.le
    calc ∑ r : Fin (n + 1), max (pB r.1 - Real.exp ε * pB (r.1 + 1)) 0
        ≤ ∑ r : Fin (n + 1),
            if (n : ℝ) * (1 / 2 + cε / 2) ≤ (r.1 : ℝ) then pmfReal (binHalfPMF n) r else 0 :=
          Finset.sum_le_sum fun r _ => hterm_le r
      _ = ∑ d : Fin n → Bool,
            if (n : ℝ) * (1 / 2 + cε / 2) ≤ ∑ i : Fin n, (if d i then (1 : ℝ) else 0)
            then ∏ i : Fin n, bernBit (1 / 2) (d i) else 0 := by
          -- Fiber sum over card(d = true) = r.1
          have hprod_eq : ∀ d : Fin n → Bool,
              ∏ i : Fin n, bernBit (1 / 2) (d i) = pmfReal (uniformFintypePMF (Fin n → Bool)) d := by
            intro d
            rw [pmfReal_uniformFintypePMF]
            have hb : ∀ b : Bool, bernBit (1 / 2) b = 1 / 2 := fun b => by cases b <;> norm_num [bernBit]
            simp_rw [hb, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            simp
          have hsum_card : ∀ d : Fin n → Bool,
              (∑ i : Fin n, (if d i then (1 : ℝ) else 0)) =
                ((Finset.univ.filter (fun i : Fin n => d i = true)).card : ℝ) := by
            intro d
            rw [Finset.card_filter]
            simp
          let cardFn : (Fin n → Bool) → Fin (n + 1) := boolCountFin
          simp_rw [hprod_eq, hsum_card]
          symm
          rw [← Finset.sum_fiberwise_of_maps_to (g := cardFn) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
          refine Finset.sum_congr rfl fun r _ => ?_
          have hcond : ∀ d ∈ Finset.univ.filter (fun d => cardFn d = r),
              ((Finset.univ.filter (fun i : Fin n => d i = true)).card : ℝ) = (r.1 : ℝ) := by
            intro d hd
            exact congrArg (fun x : Fin (n + 1) => (x.1 : ℝ)) (Finset.mem_filter.mp hd).2
          by_cases hr : (n : ℝ) * (1 / 2 + cε / 2) ≤ (r.1 : ℝ)
          · simp only [hr, ↓reduceIte]
            have h1 : ∑ d ∈ Finset.univ.filter (fun d => cardFn d = r),
                (if (n : ℝ) * (1 / 2 + cε / 2) ≤
                    ((Finset.univ.filter (fun i : Fin n => d i = true)).card : ℝ)
                 then pmfReal (uniformFintypePMF (Fin n → Bool)) d else 0) =
                ∑ d ∈ Finset.univ.filter (fun d => cardFn d = r),
                  pmfReal (uniformFintypePMF (Fin n → Bool)) d := by
              refine Finset.sum_congr rfl fun d hd => ?_
              rw [hcond d hd]
              simp only [hr, ↓reduceIte]
            rw [h1]
            unfold binHalfPMF pmfReal
            rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun _ _ => by
              split_ifs <;> [exact PMF.apply_ne_top _ _; simp])]
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun d _ => ?_
            by_cases hd : cardFn d = r
            · simp [hd, cardFn]
            · have hd' : r ≠ boolCountFin d := fun h => hd h.symm
              simp [hd, hd']
          · simp only [hr, ↓reduceIte]
            refine Finset.sum_eq_zero fun d hd => ?_
            rw [hcond d hd]
            simp only [hr, ↓reduceIte]
      _ ≤ Real.exp (-2 * (n : ℝ) * (cε / 2) ^ 2) :=
          hoeffding_bernoulli_upper (by norm_num) (by norm_num) (by positivity)
      _ = Real.exp (-(cε ^ 2) * (n : ℝ) / 2) := by congr 1; ring
  -- Now handle both shift directions: f x₁ = f x₂ + 1 and f x₂ = f x₁ + 1
  rcases (show f x₁ = f x₂ + 1 ∨ f x₂ = f x₁ + 1 by omega) with hshift | hshift
  · -- Direction 1: f x₁ = f x₂ + 1
    rw [hshift]
    have hdiff : (∑ r : Fin (n + 1), if f x₂ + 1 + r.1 ∈ E then pmfReal (binHalfPMF n) r else 0) -
        Real.exp ε * (∑ r : Fin (n + 1), if f x₂ + r.1 ∈ E then pmfReal (binHalfPMF n) r else 0) ≤
        ∑ r : Fin (n + 1), max (pB r.1 - Real.exp ε * pB (r.1 + 1)) 0 := by
      -- Bound the sum of (f x₂ + r.1 + 1 ∈ E) terms against the r+1 shifted terms
      have hterm2 :
          (∑ r : Fin (n + 1), if f x₂ + (r.1 + 1) ∈ E then pB (r.1 + 1) else 0) ≤
          ∑ r : Fin (n + 1), if f x₂ + r.1 ∈ E then pmfReal (binHalfPMF n) r else 0 := by
        let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
        let zeroF : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ last)]
        have hlast0 : pB (last.1 + 1) = 0 := by simp [pB, last]
        rw [hlast0, ite_self, zero_add]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ zeroF)]
        have h0_nn : (0 : ℝ) ≤ if f x₂ + zeroF.1 ∈ E then pmfReal (binHalfPMF n) zeroF else 0 := by
          split_ifs <;> [exact pmfReal_nonneg _ _; exact le_rfl]
        have hbi : ∑ r ∈ Finset.univ.erase last, (if f x₂ + (r.1 + 1) ∈ E then pB (r.1 + 1) else 0) =
            ∑ r ∈ Finset.univ.erase zeroF, if f x₂ + r.1 ∈ E then pmfReal (binHalfPMF n) r else 0 := by
          refine Finset.sum_bij (fun r hr => (⟨r.1 + 1, by
            have hne : r ≠ last := Finset.ne_of_mem_erase hr
            have hne' : r.1 ≠ n := fun h => hne (Fin.ext h)
            omega⟩ : Fin (n + 1))) ?_ ?_ ?_ ?_
          · intro r hr
            refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
            intro h; have := congrArg Fin.val h; dsimp [zeroF] at this; omega
          · intro a _ b _ h; exact Fin.ext (Nat.succ.inj (congrArg Fin.val h))
          · intro r hr
            have hne : r ≠ zeroF := Finset.ne_of_mem_erase hr
            have hpos : 0 < r.1 := by
              have hne' : r.1 ≠ 0 := fun h => hne (Fin.ext h)
              omega
            refine ⟨⟨r.1 - 1, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, by ext; dsimp; omega⟩
            intro h; have := congrArg Fin.val h; dsimp [last] at this; omega
          · intro r hr
            simp [hpB_eq]
        linarith
      have h1_rew : (∑ r : Fin (n + 1), if f x₂ + 1 + r.1 ∈ E then pmfReal (binHalfPMF n) r else 0) =
          ∑ r : Fin (n + 1), if f x₂ + (r.1 + 1) ∈ E then pB r.1 else 0 := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [hpB_eq r, show f x₂ + 1 + r.1 = f x₂ + (r.1 + 1) by omega]
      rw [h1_rew]
      have hsub_le : (∑ r : Fin (n + 1), if f x₂ + (r.1 + 1) ∈ E then pB r.1 else 0) -
          Real.exp ε * (∑ r : Fin (n + 1), if f x₂ + (r.1 + 1) ∈ E then pB (r.1 + 1) else 0) ≤
          ∑ r : Fin (n + 1), max (pB r.1 - Real.exp ε * pB (r.1 + 1)) 0 := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun r _ => ?_
        by_cases hmem : f x₂ + (r.1 + 1) ∈ E
        · simp [hmem]
        · simp [hmem]
      have hexp_nn : 0 ≤ Real.exp ε := Real.exp_nonneg ε
      nlinarith
    linarith
  · -- Direction 2: f x₂ = f x₁ + 1; use symmetry pB (n - k) = pB k!
    rw [hshift]
    have hpB_symm : ∀ k ≤ n, pB (n - k) = pB k := by
      intro k hk
      simp only [pB, hk, Nat.sub_le, ↓reduceDIte, Nat.choose_symm hk]
    have hdiff : (∑ r : Fin (n + 1), if f x₁ + r.1 ∈ E then pmfReal (binHalfPMF n) r else 0) -
        Real.exp ε * (∑ r : Fin (n + 1), if f x₁ + 1 + r.1 ∈ E then pmfReal (binHalfPMF n) r else 0) ≤
        ∑ r : Fin (n + 1), max (pB r.1 - Real.exp ε * pB (r.1 + 1)) 0 := by
      -- Reindex by r ↦ n - r on both sums!
      have hsum1 : (∑ r : Fin (n + 1), if f x₁ + r.1 ∈ E then pmfReal (binHalfPMF n) r else 0) =
          ∑ r : Fin (n + 1), if f x₁ + (n - r.1) ∈ E then pB r.1 else 0 := by
        refine Finset.sum_bij (fun r _ => (⟨n - r.1, by omega⟩ : Fin (n + 1))) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a _ b _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
        · intro r _
          exact ⟨⟨n - r.1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
        · intro r _
          have hrle : r.1 ≤ n := Nat.le_of_lt_succ r.2
          rw [hpB_eq r, show n - (n - r.1) = r.1 by omega, hpB_symm r.1 hrle]
      have hsum2 : (∑ r : Fin (n + 1), if f x₁ + (n - r.1) ∈ E then pB (r.1 + 1) else 0) ≤
          ∑ r : Fin (n + 1), if f x₁ + 1 + r.1 ∈ E then pmfReal (binHalfPMF n) r else 0 := by
        let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ last)]
        have hlast0 : pB (last.1 + 1) = 0 := by simp [pB, last]
        rw [hlast0, ite_self, zero_add]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ last)]
        have hlast_nn : (0 : ℝ) ≤ if f x₁ + 1 + last.1 ∈ E then pmfReal (binHalfPMF n) last else 0 := by
          split_ifs <;> [exact pmfReal_nonneg _ _; exact le_rfl]
        have hbi : ∑ r ∈ Finset.univ.erase last, (if f x₁ + (n - r.1) ∈ E then pB (r.1 + 1) else 0) =
            ∑ r ∈ Finset.univ.erase last, if f x₁ + 1 + r.1 ∈ E then pmfReal (binHalfPMF n) r else 0 := by
          refine Finset.sum_bij (fun r hr => (⟨n - 1 - r.1, by
            have hne : r ≠ last := Finset.ne_of_mem_erase hr
            have hne' : r.1 ≠ n := fun h => hne (Fin.ext h)
            omega⟩ : Fin (n + 1))) ?_ ?_ ?_ ?_
          · intro r hr
            have hne : r ≠ last := Finset.ne_of_mem_erase hr
            have hne' : r.1 ≠ n := fun h => hne (Fin.ext h)
            refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
            intro h; have := congrArg Fin.val h; dsimp [last] at this; omega
          · intro a ha b hb h
            have ha' : a.1 ≠ n := fun h' => (Finset.ne_of_mem_erase ha) (Fin.ext h')
            have hb' : b.1 ≠ n := fun h' => (Finset.ne_of_mem_erase hb) (Fin.ext h')
            have hv := congrArg Fin.val h; dsimp at hv
            exact Fin.ext (by omega)
          · intro r hr
            have hr' : r.1 ≠ n := fun h' => (Finset.ne_of_mem_erase hr) (Fin.ext h')
            refine ⟨⟨n - 1 - r.1, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩,
              Fin.ext (by dsimp; omega)⟩
            intro h; have := congrArg Fin.val h; dsimp [last] at this; omega
          · intro r hr
            have hr' : r.1 ≠ n := fun h' => (Finset.ne_of_mem_erase hr) (Fin.ext h')
            have hlt : r.1 < n := by omega
            have heq1 : f x₁ + 1 + (n - 1 - r.1) = f x₁ + (n - r.1) := by omega
            have hsym : pB (n - 1 - r.1) = pB (r.1 + 1) := by
              have : n - 1 - r.1 = n - (r.1 + 1) := by omega
              rw [this, hpB_symm (r.1 + 1) (by omega)]
            rw [heq1, hpB_eq, hsym]
        linarith
      rw [hsum1]
      have hsub_le : (∑ r : Fin (n + 1), if f x₁ + (n - r.1) ∈ E then pB r.1 else 0) -
          Real.exp ε * (∑ r : Fin (n + 1), if f x₁ + (n - r.1) ∈ E then pB (r.1 + 1) else 0) ≤
          ∑ r : Fin (n + 1), max (pB r.1 - Real.exp ε * pB (r.1 + 1)) 0 := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun r _ => ?_
        by_cases hmem : f x₁ + (n - r.1) ∈ E
        · simp [hmem]
        · simp [hmem]
      have hexp_nn : 0 ≤ Real.exp ε := Real.exp_nonneg ε
      nlinarith
    linarith

/-- **TV-Triangle Transfer for `ProbApproxDP`**:
if a finite mechanism `P` is within TV distance `η` of a reference mechanism `Q` on every input `x`,
and `Q` satisfies `ProbApproxDP _ adj ε δ₀` (`δ₀ ≥ 0`), then `P` satisfies
`ProbApproxDP _ adj ε (δ₀ + (1 + exp ε) * η)`. -/
theorem probApproxDP_of_tvFin_close {X Y : Type*} [Fintype Y] [DecidableEq Y]
    [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    {adj : X → X → Prop} {P Q : X → PMF Y} {ε δ₀ η : ℝ}
    (hδ₀ : 0 ≤ δ₀) (hη : 0 ≤ η)
    (hQ : ProbApproxDP (fun x => (Q x).toMeasure) adj ε δ₀)
    (htv : ∀ x, tvFin (pmfReal (P x)) (pmfReal (Q x)) ≤ η) :
    ProbApproxDP (fun x => (P x).toMeasure) adj ε (δ₀ + (1 + Real.exp ε) * η) := by
  refine ⟨fun x => PMF.toMeasure.isProbabilityMeasure _, hQ.2.1, by positivity, ?_⟩
  intro x₁ x₂ hadj E _
  classical
  have hQ_E := hQ.2.2.2 x₁ x₂ hadj E MeasurableSet.of_discrete
  have hQ_real : ((Q x₁).toMeasure E).toReal ≤
      Real.exp ε * ((Q x₂).toMeasure E).toReal + δ₀ := by
    have htr := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _),
        ENNReal.ofReal_ne_top⟩) hQ_E
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
          ENNReal.ofReal_ne_top,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _),
        ENNReal.toReal_ofReal hδ₀] at htr
    exact htr
  have hclose : ∀ x : X, |((P x).toMeasure E).toReal - ((Q x).toMeasure E).toReal| ≤ η := by
    intro x
    rw [pmf_toMeasure_apply_finset, pmf_toMeasure_apply_finset]
    let S : Finset Y := Finset.univ.filter (fun y => y ∈ E)
    have hS : ∀ (f : Y → ℝ), (∑ y : Y, if y ∈ E then f y else 0) = ∑ y ∈ S, f y := fun f => by
      simp [S, Finset.sum_filter]
    rw [hS, hS]
    exact (abs_sum_sub_le_tvFin (pmfReal_sum_one (P x)) (pmfReal_sum_one (Q x)) S).trans (htv x)
  have h1 := (abs_le.mp (hclose x₁)).2
  have h2 := (abs_le.mp (hclose x₂)).1
  have hP_real : ((P x₁).toMeasure E).toReal ≤
      Real.exp ε * ((P x₂).toMeasure E).toReal + (δ₀ + (1 + Real.exp ε) * η) := by
    nlinarith [Real.exp_nonneg ε]
  have hL : (P x₁).toMeasure E = ENNReal.ofReal ((P x₁).toMeasure E).toReal :=
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have hR : ENNReal.ofReal (Real.exp ε) * (P x₂).toMeasure E +
      ENNReal.ofReal (δ₀ + (1 + Real.exp ε) * η) =
      ENNReal.ofReal (Real.exp ε * ((P x₂).toMeasure E).toReal +
        (δ₀ + (1 + Real.exp ε) * η)) := by
    rw [ENNReal.ofReal_add (by positivity : 0 ≤ Real.exp ε * ((P x₂).toMeasure E).toReal)
          (by positivity : 0 ≤ δ₀ + (1 + Real.exp ε) * η),
        ENNReal.ofReal_mul (Real.exp_nonneg _), ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [hL, hR]
  exact ENNReal.ofReal_le_ofReal hP_real

/-! ### Remark 3: An Asymmetric 2-Message Extreme -/

/-- Asymmetric 2-message shuffle protocol on `n = 2 m` users (Remark 3 of `prob15_book.tex`):
users `i < m` send `{x_i}` deterministically (zero noise), while users `i ≥ m` send
`{x_i, d_i}` with independent `d_i ~ Bern(1/2)`. -/
noncomputable def asymTwoMsgProtocol (m : ℕ) : ShuffleProtocol Bool Unit Bool (2 * m) 2 where
  publicCoin := PMF.pure ()
  randomizer := fun i _ x =>
    if i.1 < m then
      PMF.pure ⟨({x} : Multiset Bool), by simp⟩
    else
      (uniformFintypePMF Bool).map fun d => ⟨({x, d} : Multiset Bool), by simp⟩

/-- Restriction of `asymTwoMsgProtocol m` to its first `m` users `{0, ..., m - 1}`. -/
noncomputable def asymTwoMsgRestricted (m : ℕ) : ShuffleProtocol Bool Unit Bool m 2 where
  publicCoin := PMF.pure ()
  randomizer := fun _ _ x => PMF.pure ⟨({x} : Multiset Bool), by simp⟩

/-- **Remark 3 (An Asymmetric 2-Message Extreme)**:
On `n = 2 m` (`m ≥ 1`) users:
1. For any `ε > 0` with `2 m ≥ 8 / (exp ε - 1)`, the full `2 m`-user protocol
   `asymTwoMsgProtocol m` satisfies `IsShuffleDP _ ε (exp (-c_ε^2 * (2 m) / 4))`.
2. Restricted to its first `m` users (`asymTwoMsgRestricted m`), the protocol reveals the exact
   noiseless sum `∑_{i=0}^{m-1} x_i` and fails `IsShuffleDP _ ε' δ'` for EVERY `ε' ≥ 0` and
   EVERY `δ' < 1`. -/
theorem rem_asymmetric_2msg_extreme {m : ℕ} (hm : 1 ≤ m)
    {ε : ℝ} (hε : 0 < ε) (hn_eps : 8 / (Real.exp ε - 1) ≤ ((2 * m : ℕ) : ℝ)) :
    let cε : ℝ := (Real.exp ε - 1) / (2 * (Real.exp ε + 1))
    (asymTwoMsgProtocol m).IsShuffleDP ε (Real.exp (-(cε ^ 2) * ((2 * m : ℕ) : ℝ) / 4)) ∧
      ∀ (ε' δ' : ℝ), δ' < 1 → ¬ (asymTwoMsgRestricted m).IsShuffleDP ε' δ' := by
  intro cε
  refine ⟨?_, ?_⟩
  · -- Part 1: Full 2m-user privacy via post-processing of ∑ x_i + Bin(m, 1/2)
    have hm_eps : 4 / (Real.exp ε - 1) ≤ (m : ℝ) := by
      have h2m : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
      have h8 : 8 / (Real.exp ε - 1) = 2 * (4 / (Real.exp ε - 1)) := by ring
      linarith
    let f : (Fin (2 * m) → Bool) → ℕ :=
      fun X => (Finset.univ.filter (fun i : Fin (2 * m) => X i = true)).card
    have hsens : ∀ X₁ X₂ : Fin (2 * m) → Bool, HammingAdj X₁ X₂ →
        f X₁ ≤ f X₂ + 1 ∧ f X₂ ≤ f X₁ + 1 := by
      have hone : ∀ X₁ X₂ : Fin (2 * m) → Bool, HammingAdj X₁ X₂ → f X₁ ≤ f X₂ + 1 := by
        intro X₁ X₂ hadj
        have hsub : Finset.univ.filter (fun i => X₁ i = true) ⊆
            Finset.univ.filter (fun i => X₂ i = true) ∪
              Finset.univ.filter (fun i => X₁ i ≠ X₂ i) := by
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
          by_cases h : X₂ i = true
          · exact Or.inl h
          · exact Or.inr (by rw [hi]; exact Ne.symm h)
        calc f X₁ ≤ (Finset.univ.filter (fun i => X₂ i = true) ∪
                Finset.univ.filter (fun i => X₁ i ≠ X₂ i)).card := Finset.card_le_card hsub
          _ ≤ (Finset.univ.filter (fun i => X₂ i = true)).card +
                (Finset.univ.filter (fun i => X₁ i ≠ X₂ i)).card := Finset.card_union_le _ _
          _ ≤ f X₂ + 1 := Nat.add_le_add_left hadj _
      exact fun X₁ X₂ hadj => ⟨hone X₁ X₂ hadj, hone X₂ X₁ (by
        unfold HammingAdj HammingDist at hadj ⊢
        rwa [hammingDist_comm])⟩
    have hbin := binomial_half_approxDP f hsens hε hm_eps
    -- Deterministic post-processing of f X + B_m into BoundedMultiset Bool (2 * m * 2)!
    let post : ℕ → Unit × BoundedMultiset Bool (2 * m * 2) := fun s =>
      if hs : s ≤ 3 * m then
        ((), ⟨Multiset.replicate s true + Multiset.replicate (3 * m - s) false, by simp; omega⟩)
      else
        ((), ⟨0, by simp⟩)
    have hview_post : ∀ X : Fin (2 * m) → Bool,
        (asymTwoMsgProtocol m).shuffleViewPMF X =
          ((binHalfPMF m).map (fun r => f X + r.1)).map post := by
      intro X
      let mkY (d : Fin m → Bool) : Fin (2 * m) → BoundedMultiset Bool 2 := fun i =>
        if h : i.1 < m then ⟨({X i} : Multiset Bool), by simp⟩
        else ⟨({X i, d ⟨i.1 - m, by omega⟩} : Multiset Bool), by simp⟩
      have hLHS : (asymTwoMsgProtocol m).shuffleViewPMF X =
          (uniformFintypePMF (Fin m → Bool)).map (fun d => ((), shuffleHist (mkY d))) := by
        ext ⟨u, h⟩
        have hu : u = () := Subsingleton.elim u ()
        subst hu
        unfold ShuffleProtocol.shuffleViewPMF ShuffleProtocol.rawJointPMF asymTwoMsgProtocol
        simp only [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, jointPMF_apply, pmfPi_apply,
          PMF.pure_apply, Fintype.sum_unique, ↓reduceIte, one_mul, Prod.mk.injEq, true_and]
        have hprod_eval : ∀ Y : Fin (2 * m) → BoundedMultiset Bool 2,
            (∏ i : Fin (2 * m),
              (if i.1 < m then PMF.pure ⟨({X i} : Multiset Bool), by simp⟩
               else (uniformFintypePMF Bool).map fun d => ⟨({X i, d} : Multiset Bool), by simp⟩) (Y i)) =
            ∑ d : Fin m → Bool,
              if Y = mkY d then uniformFintypePMF (Fin m → Bool) d else 0 := by
          intro Y
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin (2 * m) => i.1 < m)]
          have hfirst : (∏ i ∈ Finset.univ.filter (fun i : Fin (2 * m) => i.1 < m),
              (if i.1 < m then PMF.pure ⟨({X i} : Multiset Bool), by simp⟩
               else (uniformFintypePMF Bool).map fun d => ⟨({X i, d} : Multiset Bool), by simp⟩) (Y i)) =
              if ∀ i : Fin (2 * m), i.1 < m → Y i = ⟨({X i} : Multiset Bool), by simp⟩ then 1 else 0 := by
            by_cases hall : ∀ i : Fin (2 * m), i.1 < m → Y i = ⟨({X i} : Multiset Bool), by simp⟩
            · rw [ite_eq_left_iff.mpr fun h' => absurd hall h']
              refine Finset.prod_eq_one fun i hi => ?_
              have hlt : i.1 < m := (Finset.mem_filter.mp hi).2
              rw [ite_eq_left_iff.mpr fun h' => absurd hlt h', hall i hlt, PMF.pure_apply_self]
            · rw [ite_eq_right_iff.mpr fun h' => absurd h' hall]
              push Not at hall
              obtain ⟨i, hlt, hne⟩ := hall
              refine Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩) ?_
              rw [ite_eq_left_iff.mpr fun h' => absurd hlt h', PMF.pure_apply]
              split_ifs with heq
              · exact absurd heq hne
              · rfl
          have hsecond : (∏ i ∈ Finset.univ.filter (fun i : Fin (2 * m) => ¬ i.1 < m),
              (if i.1 < m then PMF.pure ⟨({X i} : Multiset Bool), by simp⟩
               else (uniformFintypePMF Bool).map fun d => ⟨({X i, d} : Multiset Bool), by simp⟩) (Y i)) =
              ∑ d : Fin m → Bool,
                if (∀ j : Fin m, Y ⟨m + j.1, by omega⟩ = ⟨({X ⟨m + j.1, by omega⟩, d j} : Multiset Bool), by simp⟩)
                then uniformFintypePMF (Fin m → Bool) d else 0 := by
            have hbi : (∏ i ∈ Finset.univ.filter (fun i : Fin (2 * m) => ¬ i.1 < m),
                (if i.1 < m then PMF.pure ⟨({X i} : Multiset Bool), by simp⟩
                 else (uniformFintypePMF Bool).map fun d => ⟨({X i, d} : Multiset Bool), by simp⟩) (Y i)) =
                ∏ j : Fin m, ∑ b : Bool,
                  if Y ⟨m + j.1, by omega⟩ = ⟨({X ⟨m + j.1, by omega⟩, b} : Multiset Bool), by simp⟩
                  then uniformFintypePMF Bool b else 0 := by
              refine Finset.prod_bij (fun i hi => (⟨i.1 - m, by
                have hnot := (Finset.mem_filter.mp hi).2; omega⟩ : Fin m)) ?_ ?_ ?_ ?_
              · intro _ _; exact Finset.mem_univ _
              · intro a ha b hb h
                have ha' := (Finset.mem_filter.mp ha).2
                have hb' := (Finset.mem_filter.mp hb).2
                have hv : a.1 - m = b.1 - m := by simpa using congrArg Fin.val h
                exact Fin.ext (by omega)
              · intro j _
                refine ⟨⟨m + j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
                  Fin.ext (by dsimp; omega)⟩
              · intro i hi
                have hnot : ¬ i.1 < m := (Finset.mem_filter.mp hi).2
                have heq_idx : (⟨m + (i.1 - m), by omega⟩ : Fin (2 * m)) = i := Fin.ext (by dsimp; omega)
                simp only [hnot, ↓reduceIte, PMF.map_apply, tsum_fintype, heq_idx]
                refine Finset.sum_congr rfl fun b _ => ?_
                by_cases hYb : Y i = ⟨({X i, b} : Multiset Bool), by simp⟩ <;> simp [hYb]
            rw [hbi, Fintype.prod_sum]
            refine Finset.sum_congr rfl fun d _ => ?_
            by_cases hall2 : ∀ j : Fin m,
                Y ⟨m + j.1, by omega⟩ = ⟨({X ⟨m + j.1, by omega⟩, d j} : Multiset Bool), by simp⟩
            · rw [ite_eq_left_iff.mpr fun h => absurd hall2 h]
              have hunif : (∏ j : Fin m, uniformFintypePMF Bool (d j)) =
                  uniformFintypePMF (Fin m → Bool) d := by
                change (∏ _j : Fin m, ENNReal.ofReal (1 / (Fintype.card Bool : ℝ))) =
                  ENNReal.ofReal (1 / (Fintype.card (Fin m → Bool) : ℝ))
                rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
                    ← ENNReal.ofReal_pow (by positivity)]
                simp
              rw [← hunif]
              refine Finset.prod_congr rfl fun j _ => ?_
              have hj := hall2 j
              rw [ite_eq_left_iff.mpr fun h => absurd hj h]
            · rw [ite_eq_right_iff.mpr fun h => absurd h hall2]
              push Not at hall2
              obtain ⟨j, hj⟩ := hall2
              refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
              exact ite_eq_right_iff.mpr fun h => absurd h hj
          rw [hfirst, hsecond]
          by_cases hall1 : ∀ i : Fin (2 * m), i.1 < m → Y i = ⟨({X i} : Multiset Bool), by simp⟩
          · rw [ite_eq_left_iff.mpr fun h => absurd hall1 h, one_mul]
            refine Finset.sum_congr rfl fun d _ => ?_
            have hiff : (∀ j : Fin m, Y ⟨m + j.1, by omega⟩ =
                ⟨({X ⟨m + j.1, by omega⟩, d j} : Multiset Bool), by simp⟩) ↔ Y = mkY d := by
              constructor
              · intro h2
                funext i
                by_cases hlt : i.1 < m
                · simp [mkY, hlt, hall1 i hlt]
                · have hi := h2 ⟨i.1 - m, by omega⟩
                  have heq_i : (⟨m + (i.1 - m), by omega⟩ : Fin (2 * m)) = i := Fin.ext (by dsimp; omega)
                  simp only [heq_i] at hi
                  simpa [mkY, hlt] using hi
              · intro hY j
                have := congrFun hY ⟨m + j.1, by omega⟩
                have hnot : ¬ (m + j.1 < m) := by omega
                have hsub : (⟨m + j.1 - m, by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
                simpa [mkY, hnot, hsub] using this
            by_cases h2 : ∀ j : Fin m, Y ⟨m + j.1, by omega⟩ =
                ⟨({X ⟨m + j.1, by omega⟩, d j} : Multiset Bool), by simp⟩
            · rw [ite_eq_left_iff.mpr fun h => absurd h2 h,
                  ite_eq_left_iff.mpr fun h => absurd (hiff.mp h2) h]
            · rw [ite_eq_right_iff.mpr fun h => absurd h h2,
                  ite_eq_right_iff.mpr fun h => absurd (hiff.mpr h) h2]
          · rw [ite_eq_right_iff.mpr fun h => absurd h hall1, zero_mul]
            symm
            refine Finset.sum_eq_zero fun d _ => ?_
            have hne : Y ≠ mkY d := by
              intro hY
              apply hall1
              intro i hlt
              have := congrFun hY i
              simpa [mkY, hlt] using this
            exact ite_eq_right_iff.mpr fun h => absurd h hne
        simp_rw [hprod_eval]
        have h1 : ∀ Y : Fin (2 * m) → BoundedMultiset Bool 2,
            (if h = shuffleHist Y then ∑ d : Fin m → Bool,
              if Y = mkY d then uniformFintypePMF (Fin m → Bool) d else 0 else 0) =
            ∑ d : Fin m → Bool,
              if Y = mkY d then
                (if h = shuffleHist Y then uniformFintypePMF (Fin m → Bool) d else 0) else 0 := by
          intro Y
          split_ifs with hh
          · refine Finset.sum_congr rfl fun d _ => by split_ifs <;> rfl
          · symm; refine Finset.sum_eq_zero fun d _ => by split_ifs <;> rfl
        trans (∑ Y : Fin (2 * m) → BoundedMultiset Bool 2,
            ∑ d : Fin m → Bool,
              if Y = mkY d then
                (if h = shuffleHist Y then uniformFintypePMF (Fin m → Bool) d else 0) else 0)
        · refine Finset.sum_congr rfl fun Y _ => ?_
          convert h1 Y using 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.sum_ite_eq' Finset.univ (mkY d)]
        simp only [Finset.mem_univ, ↓reduceIte]
      rw [hLHS, binHalfPMF, PMF.map_comp, PMF.map_comp]
      congr 1
      funext d
      -- Show shuffleHist (mkY d) equals post (f X + (boolCountFin d).1)
      have hs_le : f X + (boolCountFin d).1 ≤ 3 * m := by
        have hf_le : f X ≤ 2 * m := by
          calc f X ≤ (Finset.univ : Finset (Fin (2 * m))).card := Finset.card_le_univ _
            _ = 2 * m := Fintype.card_fin _
        have hd_le : (boolCountFin d).1 ≤ m := Nat.le_of_lt_succ (boolCountFin d).2
        omega
      simp only [Function.comp_apply, post, hs_le, ↓reduceDIte]
      refine Prod.ext rfl (Subtype.ext ?_)
      change (∑ i : Fin (2 * m), (mkY d i).val) =
        Multiset.replicate (f X + (boolCountFin d).1) true +
          Multiset.replicate (3 * m - (f X + (boolCountFin d).1)) false
      set H : Multiset Bool := ∑ i : Fin (2 * m), (mkY d i).val
      have hcard_total : H.card = 3 * m := by
        change (∑ i : Fin (2 * m), (mkY d i).val).card = 3 * m
        rw [Multiset.card_sum]
        have hsum_split : (∑ i : Fin (2 * m), (mkY d i).val.card) =
            ∑ i : Fin (2 * m), if i.1 < m then 1 else 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hlt : i.1 < m <;> simp [mkY, hlt]
        rw [hsum_split, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (2 * m) => i.1 < m)]
        have hlt_card : (Finset.univ.filter (fun i : Fin (2 * m) => i.1 < m)).card = m := by
          refine Finset.card_bij (fun i hi => (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin m)) ?_ ?_ ?_
            |>.trans (Fintype.card_fin m)
          · intro _ _; exact Finset.mem_univ _
          · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro j _; exact ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩
        have hge_card : (Finset.univ.filter (fun i : Fin (2 * m) => ¬ i.1 < m)).card = m := by
          have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * m))))
            (p := fun i => i.1 < m)
          rw [hlt_card, Finset.card_univ, Fintype.card_fin] at htot
          omega
        have hs1 : (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m) => i.1 < m),
            if i.1 < m then 1 else 2) = m := by
          have hcon : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m) => i.1 < m),
              (if i.1 < m then 1 else 2) =
              ∑ _i ∈ Finset.univ.filter (fun i : Fin (2 * m) => i.1 < m), 1 :=
            Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2]
          rw [hcon, Finset.sum_const, hlt_card, smul_eq_mul, mul_one]
        have hs2 : (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m) => ¬ i.1 < m),
            if i.1 < m then 1 else 2) = 2 * m := by
          have hcon : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m) => ¬ i.1 < m),
              (if i.1 < m then 1 else 2) =
              ∑ _i ∈ Finset.univ.filter (fun i : Fin (2 * m) => ¬ i.1 < m), 2 :=
            Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2]
          rw [hcon, Finset.sum_const, hge_card, smul_eq_mul]; ring
        omega
      have hcnt_true : Multiset.count true H = f X + (boolCountFin d).1 := by
        change Multiset.count true (∑ i : Fin (2 * m), (mkY d i).val) = _
        rw [Multiset.count_sum']
        have hterm : ∀ i : Fin (2 * m),
            Multiset.count true (mkY d i).val =
            (if X i = true then 1 else 0) +
              (if h : i.1 < m then 0 else if d ⟨i.1 - m, by omega⟩ = true then 1 else 0) := by
          intro i
          by_cases hlt : i.1 < m
          · simp only [mkY, hlt, ↓reduceDIte, add_zero]
            cases X i <;> simp
          · simp only [mkY, hlt, ↓reduceDIte]
            rw [show ({X i, d ⟨i.1 - m, by omega⟩} : Multiset Bool) =
                {X i} + {d ⟨i.1 - m, by omega⟩} by rfl, Multiset.count_add]
            cases X i <;> cases d ⟨i.1 - m, by omega⟩ <;> simp
        simp_rw [hterm, Finset.sum_add_distrib]
        congr 1
        · unfold f
          rw [Finset.card_filter]
        · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (2 * m) => i.1 < m)]
          have hz : (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m) => i.1 < m),
              if h : i.1 < m then 0 else if d ⟨i.1 - m, by omega⟩ = true then 1 else 0) = 0 :=
            Finset.sum_eq_zero fun i hi => by simp [(Finset.mem_filter.mp hi).2]
          rw [hz, zero_add]
          dsimp [boolCountFin]
          rw [Finset.card_filter]
          refine Finset.sum_bij (fun i hi => (⟨i.1 - m, by
            have := (Finset.mem_filter.mp hi).2; omega⟩ : Fin m)) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro a ha b hb h
            have ha' := (Finset.mem_filter.mp ha).2
            have hb' := (Finset.mem_filter.mp hb).2
            have hv : a.1 - m = b.1 - m := by simpa using congrArg Fin.val h
            exact Fin.ext (by omega)
          · intro j _
            refine ⟨⟨m + j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
              Fin.ext (by dsimp; omega)⟩
          · intro i hi
            have hnot := (Finset.mem_filter.mp hi).2
            simp [hnot]
      have hcnt_sum : Multiset.count true H + Multiset.count false H = H.card := by
        clear hcard_total hcnt_true
        induction H using Multiset.induction with
        | empty => simp
        | cons b s ih =>
          cases b <;> simp <;> omega
      have hcnt_false : Multiset.count false H = 3 * m - (f X + (boolCountFin d).1) := by
        omega
      ext b
      cases b
      · rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
        simp [hcnt_false]
      · rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
        simp [hcnt_true]
    -- Apply post-processing to hbin!
    let _ : MeasurableSpace (Unit × BoundedMultiset Bool (2 * m * 2)) := ⊤
    have _ : DiscreteMeasurableSpace (Unit × BoundedMultiset Bool (2 * m * 2)) := ⟨fun _ => trivial⟩
    refine ⟨fun X => PMF.toMeasure.isProbabilityMeasure _, hε.le, (Real.exp_pos _).le, ?_⟩
    have hdelta_eq : Real.exp (-(cε ^ 2) * (m : ℝ) / 2) =
        Real.exp (-(cε ^ 2) * ((2 * m : ℕ) : ℝ) / 4) := by
      congr 1; push_cast; ring
    rw [← hdelta_eq]
    have hpost := DPTheory.ApproxDP.postprocess_map hbin.2.2.2 (f := post) (measurable_of_countable post)
    intro X₁ X₂ hadj E hE
    have heqX : ∀ X, ((asymTwoMsgProtocol m).shuffleViewPMF X).toMeasure =
        (((binHalfPMF m).map (fun r => f X + r.1)).toMeasure).map post := fun X => by
      rw [hview_post X, DPTheory.pmf_map_toMeasure]
    dsimp only
    rw [heqX X₁, heqX X₂]
    exact hpost X₁ X₂ hadj E hE
  · -- Part 2: Restricted to first m users, exact noiseless sum fails for every ε' ≥ 0, δ' < 1
    intro ε' δ' hδ'1 hdp
    let _ : MeasurableSpace (Unit × BoundedMultiset Bool (m * 2)) := ⊤
    have _ : DiscreteMeasurableSpace (Unit × BoundedMultiset Bool (m * 2)) := ⟨fun _ => trivial⟩
    have hδ'0 : 0 ≤ δ' := hdp.2.2.1
    let i0 : Fin m := ⟨0, by omega⟩
    let X0 : Fin m → Bool := fun i => if i = i0 then false else true
    let X1 : Fin m → Bool := fun _ => true
    have hadj : HammingAdj X0 X1 := by
      have hsub : Finset.univ.filter (fun i : Fin m => X0 i ≠ X1 i) ⊆ {i0} := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, X0, X1, ne_eq] at hi
        by_cases h : i = i0
        · exact Finset.mem_singleton.mpr h
        · simp [h] at hi
      calc (Finset.univ.filter (fun i : Fin m => X0 i ≠ X1 i)).card
          ≤ ({i0} : Finset (Fin m)).card := Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton i0
    let mkH (X : Fin m → Bool) : BoundedMultiset Bool (m * 2) :=
      ⟨∑ i : Fin m, ({X i} : Multiset Bool), by simp [Multiset.card_sum]; omega⟩
    let H0 : BoundedMultiset Bool (m * 2) := mkH X0
    let H1 : BoundedMultiset Bool (m * 2) := mkH X1
    have hview_pure : ∀ X : Fin m → Bool,
        (asymTwoMsgRestricted m).shuffleViewPMF X = PMF.pure ((), mkH X) := by
      intro X
      ext ⟨u, h⟩
      have hu : u = () := Subsingleton.elim u ()
      subst hu
      unfold ShuffleProtocol.shuffleViewPMF ShuffleProtocol.rawJointPMF asymTwoMsgRestricted
      simp only [PMF.map_apply, PMF.pure_apply, tsum_fintype, Fintype.sum_prod_type,
        jointPMF_apply, pmfPi_apply, Fintype.sum_unique, ↓reduceIte, one_mul, Prod.mk.injEq, true_and]
      let Y0 : Fin m → BoundedMultiset Bool 2 := fun i => ⟨({X i} : Multiset Bool), by simp⟩
      rw [Finset.sum_eq_single Y0]
      · have hsh : shuffleHist Y0 = mkH X := Subtype.ext rfl
        rw [hsh]
        split_ifs
        · refine Finset.prod_eq_one fun i _ => ?_
          split_ifs with heq
          · rfl
          · exact absurd rfl heq
        · rfl
      · intro Y _ hne
        split_ifs
        · have hex : ∃ i, Y i ≠ Y0 i := by
            by_contra hall; push Not at hall; exact hne (funext hall)
          obtain ⟨i, hi⟩ := hex
          refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
          split_ifs with heq
          · exact absurd heq hi
          · rfl
        · rfl
      · intro h; exact absurd (Finset.mem_univ Y0) h
    have hHne : H0 ≠ H1 := by
      intro heq
      have hcnt := congrArg (fun b : BoundedMultiset Bool (m * 2) => Multiset.count false b.val) heq
      have h0 : Multiset.count false H0.val = 1 := by
        change Multiset.count false (∑ i : Fin m, ({X0 i} : Multiset Bool)) = 1
        rw [Multiset.count_sum', Finset.sum_eq_single i0]
        · simp [X0]
        · intro i _ hne; simp [X0, hne]
        · intro h; exact absurd (Finset.mem_univ i0) h
      have h1 : Multiset.count false H1.val = 0 := by
        change Multiset.count false (∑ i : Fin m, ({X1 i} : Multiset Bool)) = 0
        rw [Multiset.count_sum']
        exact Finset.sum_eq_zero fun i _ => by simp [X1]
      omega
    have hE := hdp.2.2.2 X0 X1 hadj {((), H0)} MeasurableSet.of_discrete
    dsimp only at hE
    rw [hview_pure X0, hview_pure X1] at hE
    change (PMF.pure ((), H0)).toMeasure {((), H0)} ≤
      ENNReal.ofReal (Real.exp ε') * (PMF.pure ((), H1)).toMeasure {((), H0)} + ENNReal.ofReal δ' at hE
    simp only [PMF.toMeasure_pure, Measure.dirac_apply' _ MeasurableSet.of_discrete,
      Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply] at hE
    have hnotmem' : ((), H1) ∉ ({((), H0)} : Set _) := by simp [hHne.symm]
    rw [Set.indicator_of_notMem hnotmem', mul_zero, zero_add] at hE
    have h1le : (1 : ℝ) ≤ δ' := by
      have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hE
      rwa [ENNReal.toReal_one, ENNReal.toReal_ofReal hδ'0] at htr
    linarith

/-! ### Theorem 4(2) Privacy Side: Parseval on `(ZMod p)^{nk}`, Frequency-Profile Counting,
Stirling/Multinomial Bounds, and Full `n`-User IKOS Privacy -/

/-- Additive character `t ↦ exp(2 π i t / p)` on `ZMod p`. -/
noncomputable def eChar (p : ℕ) (t : ZMod p) : ℂ :=
  Complex.exp ((((2 * Real.pi * (t.val : ℝ) / (p : ℝ)) : ℝ) : ℂ) * Complex.I)

lemma eChar_zero (p : ℕ) : eChar p 0 = 1 := by
  simp [eChar]

lemma norm_eChar (p : ℕ) (t : ZMod p) : ‖eChar p t‖ = 1 := by
  unfold eChar
  rw [Complex.norm_exp]
  simp

lemma eChar_add (p : ℕ) [NeZero p] (u v : ZMod p) :
    eChar p (u + v) = eChar p u * eChar p v := by
  unfold eChar
  rw [← Complex.exp_add]
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  have hdiv : u.val + v.val = (u + v).val + p * ((u.val + v.val) / p) := by
    rw [ZMod.val_add]
    exact (Nat.mod_add_div (u.val + v.val) p).symm
  have hdivR : ((u.val : ℝ) + (v.val : ℝ)) =
      ((u + v).val : ℝ) + (p : ℝ) * (((u.val + v.val) / p : ℕ) : ℝ) := by
    exact_mod_cast hdiv
  have harg : ((((2 * Real.pi * (u.val : ℝ) / (p : ℝ)) : ℝ) : ℂ) * Complex.I +
      (((2 * Real.pi * (v.val : ℝ) / (p : ℝ)) : ℝ) : ℂ) * Complex.I) =
      ((((2 * Real.pi * ((u + v).val : ℝ) / (p : ℝ)) : ℝ) : ℂ) * Complex.I) +
      (((u.val + v.val) / p : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    have hR : 2 * Real.pi * (u.val : ℝ) / (p : ℝ) + 2 * Real.pi * (v.val : ℝ) / (p : ℝ) =
        2 * Real.pi * ((u + v).val : ℝ) / (p : ℝ) +
          (((u.val + v.val) / p : ℕ) : ℝ) * (2 * Real.pi) := by
      have h1 : 2 * Real.pi * (u.val : ℝ) / (p : ℝ) + 2 * Real.pi * (v.val : ℝ) / (p : ℝ) =
          2 * Real.pi * ((u.val : ℝ) + (v.val : ℝ)) / (p : ℝ) := by ring
      rw [h1, hdivR]
      field_simp [hp_pos.ne']
    have hC := congrArg (fun r : ℝ => (r : ℂ) * Complex.I) hR
    push_cast at hC ⊢
    linear_combination hC
  rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

lemma eChar_sum {ι : Type*} (s : Finset ι) (p : ℕ) [NeZero p] (f : ι → ZMod p) :
    eChar p (∑ i ∈ s, f i) = ∏ i ∈ s, eChar p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eChar_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, eChar_add, ih]

lemma star_eChar (p : ℕ) [NeZero p] (t : ZMod p) :
    star (eChar p t) = eChar p (-t) := by
  have h1 : eChar p t * eChar p (-t) = 1 := by
    rw [← eChar_add, add_neg_cancel, eChar_zero]
  have h2 : eChar p t * star (eChar p t) = 1 := by
    rw [Complex.star_def, Complex.mul_conj', norm_eChar]; norm_num
  have hne : eChar p t ≠ 0 := by
    intro h
    rw [h, zero_mul] at h1
    exact zero_ne_one h1
  exact mul_left_cancel₀ hne (h2.trans h1.symm)

lemma eChar_ne_one (p : ℕ) [NeZero p] {c : ZMod p} (hc : c ≠ 0) :
    eChar p c ≠ 1 := by
  intro heq
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  have hval_pos : 0 < c.val := by
    by_contra h0
    have hz : c.val = 0 := by omega
    apply hc
    exact (ZMod.val_eq_zero c).mp hz
  have hval_lt : c.val < p := c.val_lt
  set θ : ℝ := 2 * Real.pi * (c.val : ℝ) / (p : ℝ) with hθ_def
  have hθ_pos : 0 < θ := by positivity
  have hθ_lt : θ < 2 * Real.pi := by
    rw [hθ_def, div_lt_iff₀ hp_pos]
    have hltR : (c.val : ℝ) < (p : ℝ) := Nat.cast_lt.mpr hval_lt
    nlinarith [Real.pi_pos]
  have hre : Real.cos θ = 1 := by
    have h := congrArg Complex.re heq
    unfold eChar at h
    rw [← hθ_def, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.one_re] at h
    exact h
  by_cases hle : θ ≤ Real.pi
  · have hlt : Real.cos θ < Real.cos 0 :=
      Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) ⟨hθ_pos.le, hle⟩ hθ_pos
    rw [Real.cos_zero] at hlt
    linarith
  · push Not at hle
    have h2m_pos : 0 < 2 * Real.pi - θ := by linarith
    have h2m_le : 2 * Real.pi - θ ≤ Real.pi := by linarith
    have hlt : Real.cos (2 * Real.pi - θ) < Real.cos 0 :=
      Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) ⟨h2m_pos.le, h2m_le⟩ h2m_pos
    rw [Real.cos_two_pi_sub, Real.cos_zero] at hlt
    linarith

lemma sum_eChar_mul (p : ℕ) [NeZero p] (c : ZMod p) :
    ∑ t : ZMod p, eChar p (c * t) = if c = 0 then (p : ℂ) else 0 := by
  by_cases hc : c = 0
  · subst hc
    simp [eChar_zero, ZMod.card]
  · simp only [hc, ↓reduceIte]
    set S : ℂ := ∑ t : ZMod p, eChar p (c * t)
    have hshift : S = eChar p c * S := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun t _ => t - 1) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h; exact sub_left_inj.mp h
      · intro t _; exact ⟨t + 1, Finset.mem_univ _, by ring⟩
      · intro t _
        rw [← eChar_add]
        congr 1; ring
    have hprod0 : (1 - eChar p c) * S = 0 := by
      have : (1 - eChar p c) * S = S - eChar p c * S := by ring
      rw [this, ← hshift, sub_self]
    have hne : 1 - eChar p c ≠ 0 := sub_ne_zero.mpr (eChar_ne_one p hc).symm
    exact (mul_eq_zero.mp hprod0).resolve_left hne

/-- Fourier transform of a real-valued function on `Fin N → ZMod p`. -/
noncomputable def zmodFourier {N p : ℕ} [NeZero p] (f : (Fin N → ZMod p) → ℝ) (a : Fin N → ZMod p) : ℂ :=
  ∑ w : Fin N → ZMod p, (f w : ℂ) * eChar p (∑ idx : Fin N, a idx * w idx)

/-- **Parseval's Identity on `(ZMod p)^N`**:
`∑_a ‖f̂(a)‖² = p^N ∑_w f(w)²`. -/
theorem parseval_zmod {N p : ℕ} [NeZero p] (f : (Fin N → ZMod p) → ℝ) :
    ∑ a : Fin N → ZMod p, ‖zmodFourier f a‖ ^ 2 =
      (p : ℝ) ^ N * ∑ w : Fin N → ZMod p, (f w) ^ 2 := by
  have hC : ((∑ a : Fin N → ZMod p, ‖zmodFourier f a‖ ^ 2 : ℝ) : ℂ) =
      (((p : ℝ) ^ N * ∑ w : Fin N → ZMod p, (f w) ^ 2 : ℝ) : ℂ) := by
    push_cast
    have hnorm : ∀ a : Fin N → ZMod p,
        ((‖zmodFourier f a‖ : ℂ) ^ 2) = zmodFourier f a * star (zmodFourier f a) := by
      intro a
      rw [Complex.star_def, Complex.mul_conj']
    simp_rw [hnorm, zmodFourier, star_sum, star_mul', Complex.star_def, Complex.conj_ofReal]
    have hexpand : ∀ a : Fin N → ZMod p,
        (∑ w₁ : Fin N → ZMod p, (f w₁ : ℂ) * eChar p (∑ idx : Fin N, a idx * w₁ idx)) *
          (∑ w₂ : Fin N → ZMod p, (f w₂ : ℂ) * (starRingEnd ℂ) (eChar p (∑ idx : Fin N, a idx * w₂ idx))) =
        ∑ w₁ : Fin N → ZMod p, ∑ w₂ : Fin N → ZMod p,
          ((f w₁ : ℂ) * (f w₂ : ℂ)) * eChar p (∑ idx : Fin N, a idx * (w₁ idx - w₂ idx)) := by
      intro a
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun w₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w₂ _ => ?_
      rw [← Complex.star_def, star_eChar]
      have hmul : (f w₁ : ℂ) * eChar p (∑ idx : Fin N, a idx * w₁ idx) *
          ((f w₂ : ℂ) * eChar p (-(∑ idx : Fin N, a idx * w₂ idx))) =
          ((f w₁ : ℂ) * (f w₂ : ℂ)) *
            (eChar p (∑ idx : Fin N, a idx * w₁ idx) * eChar p (-(∑ idx : Fin N, a idx * w₂ idx))) := by
        ring
      rw [hmul, ← eChar_add, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      congr 2
      refine Finset.sum_congr rfl fun idx _ => by ring
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    have hswap : ∀ w₁ : Fin N → ZMod p,
        (∑ a : Fin N → ZMod p, ∑ w₂ : Fin N → ZMod p,
          ((f w₁ : ℂ) * (f w₂ : ℂ)) * eChar p (∑ idx : Fin N, a idx * (w₁ idx - w₂ idx))) =
        ∑ w₂ : Fin N → ZMod p, ((f w₁ : ℂ) * (f w₂ : ℂ)) *
          ∑ a : Fin N → ZMod p, eChar p (∑ idx : Fin N, a idx * (w₁ idx - w₂ idx)) := by
      intro w₁
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w₂ _ => (Finset.mul_sum _ _ _).symm
    simp_rw [hswap]
    have horth : ∀ w₁ w₂ : Fin N → ZMod p,
        (∑ a : Fin N → ZMod p, eChar p (∑ idx : Fin N, a idx * (w₁ idx - w₂ idx))) =
          if w₁ = w₂ then (p : ℂ) ^ N else 0 := by
      intro w₁ w₂
      have hprod : ∀ a : Fin N → ZMod p,
          eChar p (∑ idx : Fin N, a idx * (w₁ idx - w₂ idx)) =
            ∏ idx : Fin N, eChar p ((w₁ idx - w₂ idx) * a idx) := by
        intro a
        rw [eChar_sum]
        refine Finset.prod_congr rfl fun idx _ => by rw [mul_comm]
      simp_rw [hprod]
      rw [← Fintype.prod_sum (fun idx u => eChar p ((w₁ idx - w₂ idx) * u))]
      simp_rw [sum_eChar_mul]
      by_cases h : w₁ = w₂
      · subst h
        simp
      · rw [ite_eq_right_iff.mpr fun heq => absurd heq h]
        have hex : ∃ idx : Fin N, w₁ idx - w₂ idx ≠ 0 := by
          by_contra hall
          push Not at hall
          exact h (funext fun idx => sub_eq_zero.mp (hall idx))
        obtain ⟨idx, hidx⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ idx) (by simp [hidx])
    simp_rw [horth]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w₁ _ => ?_
    rw [Finset.sum_eq_single w₁]
    · simp [sq, mul_comm]
    · intro w₂ _ hne
      have hne' : w₁ ≠ w₂ := hne.symm
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ w₁) h
  exact Complex.ofReal_injective hC

/-- Fourier transform of uniform additive shares `ikosShareTuplePMF m hm p y` on `(ZMod p)^m`:
equals `eChar p (b 0 * y)` when `b` is constant and `0` otherwise. -/
lemma zmodFourier_ikosShareTuplePMF {m p : ℕ} (hm : 1 ≤ m) [NeZero p]
    (y : ZMod p) (b : Fin m → ZMod p) :
    zmodFourier (pmfReal (ikosShareTuplePMF m hm p y)) b =
      if ∀ j₁ j₂ : Fin m, b j₁ = b j₂ then eChar p (b ⟨0, hm⟩ * y) else 0 := by
  unfold zmodFourier
  let last : Fin m := ⟨m - 1, by omega⟩
  have hsum_r : (∑ w : Fin m → ZMod p,
      (pmfReal (ikosShareTuplePMF m hm p y) w : ℂ) * eChar p (∑ j : Fin m, b j * w j)) =
      (1 / (p : ℂ) ^ (m - 1)) *
        ∑ r : Fin (m - 1) → ZMod p, eChar p (∑ j : Fin m, b j * ikosShares m hm p y r j) := by
    rw [Finset.mul_sum]
    -- Restrict LHS to w with ∑ j, w j = y, then biject with r via ikosShares
    have hfilt : (∑ w : Fin m → ZMod p,
        (pmfReal (ikosShareTuplePMF m hm p y) w : ℂ) * eChar p (∑ j : Fin m, b j * w j)) =
        ∑ w ∈ Finset.univ.filter (fun w : Fin m → ZMod p => ∑ j : Fin m, w j = y),
          (1 / (p : ℂ) ^ (m - 1)) * eChar p (∑ j : Fin m, b j * w j) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [pmfReal_ikosShareTuplePMF]
      by_cases hw : ∑ j : Fin m, w j = y
      · simp [hw]
      · simp [hw]
    rw [hfilt]
    symm
    refine Finset.sum_bij (fun r _ => ikosShares m hm p y r) ?_ ?_ ?_ ?_
    · intro r _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ikosShares_sum m hm p y r⟩
    · intro r₁ _ r₂ _ h
      exact ikosShares_injective m hm p y h
    · intro w hw
      obtain ⟨r, hr⟩ := exists_ikosShares_of_sum_eq m hm p y w (Finset.mem_filter.mp hw).2
      exact ⟨r, Finset.mem_univ _, hr⟩
    · intro r _; rfl
  rw [hsum_r]
  let c : Fin (m - 1) → ZMod p := fun t => b ⟨t.1, by omega⟩ - b last
  have hdot : ∀ r : Fin (m - 1) → ZMod p,
      ∑ j : Fin m, b j * ikosShares m hm p y r j =
        b last * y + ∑ t : Fin (m - 1), c t * r t := by
    intro r
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ last)]
    have hlast : b last * ikosShares m hm p y r last =
        b last * y - ∑ t : Fin (m - 1), b last * r t := by
      simp only [ikosShares, last, lt_self_iff_false, ↓reduceDIte, mul_sub, Finset.mul_sum]
    have herase : ∑ j ∈ Finset.univ.erase last, b j * ikosShares m hm p y r j =
        ∑ t : Fin (m - 1), b ⟨t.1, by omega⟩ * r t := by
      refine Finset.sum_bij (fun j hj => (⟨j.1, by
        have hne : j ≠ last := Finset.ne_of_mem_erase hj
        have hne' : j.1 ≠ m - 1 := fun h => hne (Fin.ext h)
        omega⟩ : Fin (m - 1))) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro t _
        refine ⟨⟨t.1, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, by ext; rfl⟩
        intro h; have := congrArg Fin.val h; dsimp [last] at this; omega
      · intro j hj
        have hne : j ≠ last := Finset.ne_of_mem_erase hj
        have hlt : j.1 < m - 1 := by
          have hne' : j.1 ≠ m - 1 := fun h => hne (Fin.ext h)
          omega
        simp [ikosShares, hlt]
    rw [hlast, herase]
    have hcomb : b last * y - ∑ t : Fin (m - 1), b last * r t +
        ∑ t : Fin (m - 1), b ⟨t.1, by omega⟩ * r t =
        b last * y + ∑ t : Fin (m - 1), c t * r t := by
      rw [sub_add_eq_add_sub, add_sub_assoc, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun t _ => by dsimp [c]; ring
    exact hcomb
  simp_rw [hdot, eChar_add, eChar_sum]
  rw [← Finset.mul_sum, ← Fintype.prod_sum (fun t u => eChar p (c t * u))]
  simp_rw [sum_eChar_mul]
  have hconst_iff : (∀ t : Fin (m - 1), c t = 0) ↔
      (∀ j₁ j₂ : Fin m, b j₁ = b j₂) := by
    constructor
    · intro h j₁ j₂
      have hj : ∀ j : Fin m, b j = b last := by
        intro j
        by_cases hlt : j.1 < m - 1
        · exact sub_eq_zero.mp (h ⟨j.1, hlt⟩)
        · have : j = last := Fin.ext (by dsimp [last]; omega)
          rw [this]
      rw [hj j₁, hj j₂]
    · intro h t
      exact sub_eq_zero.mpr (h _ _)
  by_cases hc : ∀ j₁ j₂ : Fin m, b j₁ = b j₂
  · rw [ite_eq_left_iff.mpr fun h => absurd hc h]
    have hall : ∀ t : Fin (m - 1), c t = 0 := hconst_iff.mpr hc
    have hprod : (∏ t : Fin (m - 1), if c t = 0 then (p : ℂ) else 0) =
        (p : ℂ) ^ (m - 1) := by
      have hcon : (∏ t : Fin (m - 1), if c t = 0 then (p : ℂ) else 0) =
          ∏ _t : Fin (m - 1), (p : ℂ) :=
        Finset.prod_congr rfl fun t _ => by simp [hall t]
      rw [hcon, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hprod]
    have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
    rw [show b last = b ⟨0, hm⟩ from hc last ⟨0, hm⟩]
    field_simp [hp_ne]
  · rw [ite_eq_right_iff.mpr fun h => absurd h hc]
    have hex : ∃ t : Fin (m - 1), c t ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hc (hconst_iff.mp hall)
    obtain ⟨t, ht⟩ := hex
    have hprod0 : (∏ s : Fin (m - 1), if c s = 0 then (p : ℂ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht])
    rw [hprod0, mul_zero, mul_zero]

/-- Permuted share tuple of all `n * k` shares under permutation `σ : Equiv.Perm (Fin (n * k))`. -/
def permuteShares {n k : ℕ} {α : Type*} (σ : Equiv.Perm (Fin (n * k))) (z : Fin n → Fin k → α) :
    Fin (n * k) → α :=
  fun idx => z (finProdFinEquiv.symm (σ.symm idx)).1 (finProdFinEquiv.symm (σ.symm idx)).2

/-- Randomly permuted `n * k`-tuple of additive shares `M(y)` for fixed user sums `y : Fin n → ZMod p`. -/
noncomputable def ikosPermutedTuplePMF (n k p : ℕ) (hk : 1 ≤ k) [NeZero p]
    (y : Fin n → ZMod p) : PMF (Fin (n * k) → ZMod p) :=
  (jointPMF (uniformFintypePMF (Equiv.Perm (Fin (n * k))))
    (fun _ => pmfPi (fun i => ikosShareTuplePMF k hk p (y i)))).map
      (fun σz => permuteShares σz.1 σz.2)

/-- Predicate that a frequency vector `a : Fin (n * k) → ZMod p` is constant on every
`k`-element user block under permutation `σ`. -/
def isBlockConst {n k p : ℕ} (σ : Equiv.Perm (Fin (n * k))) (a : Fin (n * k) → ZMod p) : Prop :=
  ∀ (i : Fin n) (j₁ j₂ : Fin k),
    a (σ (finProdFinEquiv (i, j₁))) = a (σ (finProdFinEquiv (i, j₂)))

instance instDecidableIsBlockConst {n k p : ℕ} (σ : Equiv.Perm (Fin (n * k)))
    (a : Fin (n * k) → ZMod p) : Decidable (isBlockConst σ a) := by
  unfold isBlockConst; infer_instance

/-- **Fourier / Parseval TV Bound for Randomly Permuted IKOS Shares**:
for `n ≥ 1, k ≥ 1, [NeZero p]`, and any `y : Fin n → ZMod p` with `S = ∑ i, y i`,
`4 * tvFin (M y) (U_S)^2 ≤ (1 / p) * ∑_{a non-const} Pr_σ[isBlockConst σ a]^2`. -/
theorem ikos_tv_sq_le_fourier_sum {n k p : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) [NeZero p]
    (y : Fin n → ZMod p) :
    let N := n * k
    have hN : 1 ≤ N := Nat.mul_pos hn hk
    let M := ikosPermutedTuplePMF n k p hk y
    let U := ikosShareTuplePMF N hN p (∑ i : Fin n, y i)
    4 * tvFin (pmfReal M) (pmfReal U) ^ 2 ≤
      (1 / (p : ℝ)) *
        ∑ a ∈ Finset.univ.filter (fun a : Fin N → ZMod p => ¬ ∀ t₁ t₂ : Fin N, a t₁ = a t₂),
          (((Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => isBlockConst σ a)).card : ℝ) /
            (Nat.factorial N : ℝ)) ^ 2 := by
  intro N hN M U
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  have hNfac_pos : (0 : ℝ) < (Nat.factorial N : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
  -- Step 1: Both M and U are supported on H_S = {w | ∑ idx, w idx = S}, of cardinality p^(N - 1).
  let S : ZMod p := ∑ i : Fin n, y i
  let H : Finset (Fin N → ZMod p) := Finset.univ.filter (fun w => ∑ idx : Fin N, w idx = S)
  have hH_card : (H.card : ℝ) = (p : ℝ) ^ (N - 1) := by
    have hbi : H.card = Fintype.card (Fin (N - 1) → ZMod p) := by
      refine Finset.card_bij (fun w _ => (fun t : Fin (N - 1) => w ⟨t.1, by omega⟩)) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro w₁ hw₁ w₂ hw₂ h
        have hsum1 : ∑ idx : Fin N, w₁ idx = S := (Finset.mem_filter.mp hw₁).2
        have hsum2 : ∑ idx : Fin N, w₂ idx = S := (Finset.mem_filter.mp hw₂).2
        obtain ⟨r₁, hr₁⟩ := exists_ikosShares_of_sum_eq N hN p S w₁ hsum1
        obtain ⟨r₂, hr₂⟩ := exists_ikosShares_of_sum_eq N hN p S w₂ hsum2
        have hr_eq : r₁ = r₂ := by
          funext t
          have h1 : ikosShares N hN p S r₁ ⟨t.1, by omega⟩ = w₁ ⟨t.1, by omega⟩ := congrFun hr₁ _
          have h2 : ikosShares N hN p S r₂ ⟨t.1, by omega⟩ = w₂ ⟨t.1, by omega⟩ := congrFun hr₂ _
          simp only [ikosShares, t.2, ↓reduceDIte] at h1 h2
          rw [h1, h2]
          exact congrFun h t
        rw [← hr₁, ← hr₂, hr_eq]
      · intro r _
        refine ⟨ikosShares N hN p S r,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ikosShares_sum N hN p S r⟩, ?_⟩
        funext t; simp [ikosShares, t.2]
    rw [hbi]
    simp [Fintype.card_pi, ZMod.card]
  have hsupp_M : ∀ w : Fin N → ZMod p, w ∉ H → pmfReal M w = 0 := by
    intro w hw
    have hne : ∑ idx : Fin N, w idx ≠ S := by
      intro h; exact hw (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    unfold M ikosPermutedTuplePMF pmfReal
    rw [PMF.map_apply, tsum_fintype]
    have hz : (∑ b : Equiv.Perm (Fin (n * k)) × (Fin n → Fin k → ZMod p),
        @ite ℝ≥0∞ (w = permuteShares b.1 b.2) (Classical.propDecidable _)
          (jointPMF (uniformFintypePMF (Equiv.Perm (Fin (n * k))))
            (fun _ => pmfPi (fun i => ikosShareTuplePMF k hk p (y i))) b)
          0) = 0 := by
      refine Finset.sum_eq_zero fun ⟨σ, z⟩ _ => ?_
      split_ifs with hwz
      · rw [jointPMF_apply, pmfPi_apply]
        have hsum_z : ∑ i : Fin n, ∑ j : Fin k, z i j ≠ S := by
          have heq : ∑ idx : Fin N, permuteShares σ z idx = ∑ i : Fin n, ∑ j : Fin k, z i j := by
            unfold permuteShares
            rw [← Fintype.sum_prod_type']
            refine Finset.sum_bij (fun idx _ => finProdFinEquiv.symm (σ.symm idx)) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro a _ b _ h; exact σ.symm.injective (finProdFinEquiv.symm.injective h)
            · intro p' _; exact ⟨σ (finProdFinEquiv p'), Finset.mem_univ _, by simp⟩
            · intro _ _; rfl
          rw [← hwz] at heq
          rwa [← heq]
        have hex : ∃ i : Fin n, ∑ j : Fin k, z i j ≠ y i := by
          by_contra hall
          push Not at hall
          apply hsum_z
          exact Finset.sum_congr rfl fun i _ => hall i
        obtain ⟨i, hi⟩ := hex
        have hzero_i : ikosShareTuplePMF k hk p (y i) (z i) = 0 := by
          have hr := pmfReal_ikosShareTuplePMF k hk p (y i) (z i)
          simp only [hi, ↓reduceIte, pmfReal] at hr
          exact (ENNReal.toReal_eq_zero_iff _).mp hr |>.resolve_right (PMF.apply_ne_top _ _)
        rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero_i, mul_zero]
      · rfl
    rw [hz, ENNReal.toReal_zero]
  have hsupp_U : ∀ w : Fin N → ZMod p, w ∉ H → pmfReal U w = 0 := by
    intro w hw
    have hne : ∑ idx : Fin N, w idx ≠ S := by
      intro h; exact hw (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    simp [U, pmfReal_ikosShareTuplePMF, hne, S]
  -- Step 2: Cauchy-Schwarz on H: 4 * tvFin(M, U)^2 ≤ p^(N-1) * ∑_w (M w - U w)^2
  have hcs : 4 * tvFin (pmfReal M) (pmfReal U) ^ 2 ≤
      (p : ℝ) ^ (N - 1) * ∑ w : Fin N → ZMod p, (pmfReal M w - pmfReal U w) ^ 2 := by
    have htv_eq : 2 * tvFin (pmfReal M) (pmfReal U) =
        ∑ w ∈ H, |pmfReal M w - pmfReal U w| := by
      unfold tvFin
      have hsub : ∑ w : Fin N → ZMod p, |pmfReal M w - pmfReal U w| =
          ∑ w ∈ H, |pmfReal M w - pmfReal U w| := by
        symm
        refine Finset.sum_subset (Finset.subset_univ H) fun w _ hw => ?_
        rw [hsupp_M w hw, hsupp_U w hw]; simp
      linarith
    have hsq_eq : 4 * tvFin (pmfReal M) (pmfReal U) ^ 2 =
        (∑ w ∈ H, |pmfReal M w - pmfReal U w|) ^ 2 := by
      have : 4 * tvFin (pmfReal M) (pmfReal U) ^ 2 = (2 * tvFin (pmfReal M) (pmfReal U)) ^ 2 := by ring
      rw [this, htv_eq]
    rw [hsq_eq, ← hH_card]
    have hcs' : (∑ w ∈ H, |pmfReal M w - pmfReal U w|) ^ 2 ≤
        (H.card : ℝ) * ∑ w ∈ H, |pmfReal M w - pmfReal U w| ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq H (fun _ => (1 : ℝ)) (fun w => |pmfReal M w - pmfReal U w|)
      simpa using h
    have hsq_sub : ∑ w ∈ H, |pmfReal M w - pmfReal U w| ^ 2 =
        ∑ w : Fin N → ZMod p, (pmfReal M w - pmfReal U w) ^ 2 := by
      simp_rw [sq_abs]
      refine Finset.sum_subset (Finset.subset_univ H) fun w _ hw => ?_
      rw [hsupp_M w hw, hsupp_U w hw]; simp
    calc (∑ w ∈ H, |pmfReal M w - pmfReal U w|) ^ 2
        ≤ (H.card : ℝ) * ∑ w ∈ H, |pmfReal M w - pmfReal U w| ^ 2 := hcs'
      _ = (H.card : ℝ) * ∑ w : Fin N → ZMod p, (pmfReal M w - pmfReal U w) ^ 2 := by rw [hsq_sub]
  -- Step 3: Parseval gives p^(N-1) * ∑_w (M w - U w)^2 = (1/p) * ∑_a ‖f̂(a)‖^2
  let diff : (Fin N → ZMod p) → ℝ := fun w => pmfReal M w - pmfReal U w
  have hparseval : (p : ℝ) ^ (N - 1) * ∑ w : Fin N → ZMod p, (diff w) ^ 2 =
      (1 / (p : ℝ)) * ∑ a : Fin N → ZMod p, ‖zmodFourier diff a‖ ^ 2 := by
    rw [parseval_zmod diff]
    have hpow : (p : ℝ) ^ N = (p : ℝ) * (p : ℝ) ^ (N - 1) := by
      have hN' : N = (N - 1) + 1 := by omega
      conv_lhs => rw [hN']
      rw [pow_succ, mul_comm]
    rw [hpow]
    field_simp [hp_pos.ne']
  -- Step 4: Compute zmodFourier (pmfReal M) a cleanly!
  have hfour_M : ∀ a : Fin N → ZMod p,
      zmodFourier (pmfReal M) a =
        (1 / (Nat.factorial N : ℂ)) * ∑ σ : Equiv.Perm (Fin N),
          if isBlockConst σ a then
            ∏ i : Fin n, eChar p (a (σ (finProdFinEquiv (i, ⟨0, hk⟩))) * y i)
          else 0 := by
    intro a
    unfold zmodFourier
    -- Pull expectation back along permuteShares to (σ, z)
    have hpull : (∑ w : Fin N → ZMod p, (pmfReal M w : ℂ) * eChar p (∑ idx : Fin N, a idx * w idx)) =
        ∑ σ : Equiv.Perm (Fin N), ∑ z : Fin n → Fin k → ZMod p,
          ((pmfReal (uniformFintypePMF (Equiv.Perm (Fin N))) σ : ℂ) *
            (pmfReal (pmfPi (fun i => ikosShareTuplePMF k hk p (y i))) z : ℂ)) *
            eChar p (∑ idx : Fin N, a idx * permuteShares σ z idx) := by
      have hM_sum : ∀ w : Fin N → ZMod p, (pmfReal M w : ℂ) =
          ∑ σ : Equiv.Perm (Fin N), ∑ z : Fin n → Fin k → ZMod p,
            if w = permuteShares σ z then
              (pmfReal (uniformFintypePMF (Equiv.Perm (Fin N))) σ : ℂ) *
                (pmfReal (pmfPi (fun i => ikosShareTuplePMF k hk p (y i))) z : ℂ)
            else 0 := by
        intro w
        unfold M ikosPermutedTuplePMF pmfReal
        rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun _ _ => by
          split_ifs <;> [exact PMF.apply_ne_top _ _; simp])]
        rw [Fintype.sum_prod_type]
        push_cast
        refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun z _ => ?_
        split_ifs with hw
        · have hj := pmfReal_jointPMF (uniformFintypePMF (Equiv.Perm (Fin (n * k))))
            (fun _ => pmfPi (fun i => ikosShareTuplePMF k hk p (y i))) σ z
          change ((pmfReal _ (σ, z)) : ℂ) = _
          rw [hj, Complex.ofReal_mul]
          rfl
        · rw [ENNReal.toReal_zero, Complex.ofReal_zero]
      simp_rw [hM_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_eq_single (permuteShares σ z)]
      · simp
      · intro w _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hpull]
    have hunif_perm : ∀ σ : Equiv.Perm (Fin N),
        (pmfReal (uniformFintypePMF (Equiv.Perm (Fin N))) σ : ℂ) = 1 / (Nat.factorial N : ℂ) := by
      intro σ
      rw [pmfReal_uniformFintypePMF]
      simp [Fintype.card_perm, Fintype.card_fin]
    simp_rw [hunif_perm, mul_assoc, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    -- Reindex ∑ idx, a idx * permuteShares σ z idx as ∑ i, ∑ j, a (σ (finProdFinEquiv (i, j))) * z i j
    have hdot_σ : ∀ z : Fin n → Fin k → ZMod p,
        ∑ idx : Fin N, a idx * permuteShares σ z idx =
          ∑ i : Fin n, ∑ j : Fin k, a (σ (finProdFinEquiv (i, j))) * z i j := by
      intro z
      rw [← Fintype.sum_prod_type']
      refine Finset.sum_bij (fun idx _ => finProdFinEquiv.symm (σ.symm idx)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro u _ v _ h; exact σ.symm.injective (finProdFinEquiv.symm.injective h)
      · intro p' _; exact ⟨σ (finProdFinEquiv p'), Finset.mem_univ _, by simp⟩
      · intro idx _
        rw [permuteShares, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have hprod_z : ∀ z : Fin n → Fin k → ZMod p,
        (pmfReal (pmfPi (fun i => ikosShareTuplePMF k hk p (y i))) z : ℂ) *
          eChar p (∑ idx : Fin N, a idx * permuteShares σ z idx) =
        ∏ i : Fin n, ((pmfReal (ikosShareTuplePMF k hk p (y i)) (z i) : ℂ) *
          eChar p (∑ j : Fin k, a (σ (finProdFinEquiv (i, j))) * z i j)) := by
      intro z
      rw [hdot_σ z, pmfPi_real_apply, eChar_sum]
      push_cast
      exact Finset.prod_mul_distrib.symm
    simp_rw [hprod_z]
    rw [← Fintype.prod_sum (fun i zi =>
      (pmfReal (ikosShareTuplePMF k hk p (y i)) zi : ℂ) *
        eChar p (∑ j : Fin k, a (σ (finProdFinEquiv (i, j))) * zi j))]
    have hblock : ∀ i : Fin n,
        (∑ zi : Fin k → ZMod p, (pmfReal (ikosShareTuplePMF k hk p (y i)) zi : ℂ) *
          eChar p (∑ j : Fin k, a (σ (finProdFinEquiv (i, j))) * zi j)) =
        if ∀ j₁ j₂ : Fin k, a (σ (finProdFinEquiv (i, j₁))) = a (σ (finProdFinEquiv (i, j₂)))
        then eChar p (a (σ (finProdFinEquiv (i, ⟨0, hk⟩))) * y i) else 0 := fun i =>
      zmodFourier_ikosShareTuplePMF hk (y i) (fun j => a (σ (finProdFinEquiv (i, j))))
    simp_rw [hblock]
    by_cases hbc : isBlockConst σ a
    · rw [ite_eq_left_iff.mpr fun h => absurd hbc h]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hi := hbc i
      rw [ite_eq_left_iff.mpr fun h => absurd hi h]
    · rw [ite_eq_right_iff.mpr fun h => absurd h hbc]
      unfold isBlockConst at hbc
      push Not at hbc
      obtain ⟨i, j₁, j₂, hne⟩ := hbc
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      exact ite_eq_right_iff.mpr fun h => absurd (h j₁ j₂) hne
  -- Step 5: Compute zmodFourier diff a for constant vs non-constant a
  have hdiff_lin : ∀ a : Fin N → ZMod p,
      zmodFourier diff a = zmodFourier (pmfReal M) a - zmodFourier (pmfReal U) a := by
    intro a
    unfold zmodFourier diff
    simp_rw [Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]
    rfl
  have hconst_zero : ∀ a : Fin N → ZMod p,
      (∀ t₁ t₂ : Fin N, a t₁ = a t₂) → zmodFourier diff a = 0 := by
    intro a ha
    rw [hdiff_lin a, hfour_M a, zmodFourier_ikosShareTuplePMF hN S a]
    rw [ite_eq_left_iff.mpr fun h => absurd ha h]
    have hM_val : (1 / (Nat.factorial N : ℂ)) * ∑ σ : Equiv.Perm (Fin N),
        (if isBlockConst σ a then
          ∏ i : Fin n, eChar p (a (σ (finProdFinEquiv (i, ⟨0, hk⟩))) * y i)
        else 0) = eChar p (a ⟨0, hN⟩ * S) := by
      have hterm : ∀ σ : Equiv.Perm (Fin N),
          (if isBlockConst σ a then
            ∏ i : Fin n, eChar p (a (σ (finProdFinEquiv (i, ⟨0, hk⟩))) * y i)
          else 0) = eChar p (a ⟨0, hN⟩ * S) := by
        intro σ
        have hbc : isBlockConst σ a := fun _ _ _ => ha _ _
        rw [ite_eq_left_iff.mpr fun h => absurd hbc h]
        have heq : ∏ i : Fin n, eChar p (a (σ (finProdFinEquiv (i, ⟨0, hk⟩))) * y i) =
            ∏ i : Fin n, eChar p (a ⟨0, hN⟩ * y i) :=
          Finset.prod_congr rfl fun i _ => by rw [ha _ ⟨0, hN⟩]
        rw [heq, ← eChar_sum, ← Finset.mul_sum]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul]
      have hne : (Nat.factorial N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
      field_simp [hne]
    rw [hM_val, sub_self]
  have hnonconst_bound : ∀ a : Fin N → ZMod p,
      ¬ (∀ t₁ t₂ : Fin N, a t₁ = a t₂) →
      ‖zmodFourier diff a‖ ≤
        ((Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => isBlockConst σ a)).card : ℝ) /
          (Nat.factorial N : ℝ) := by
    intro a hnc
    rw [hdiff_lin a, hfour_M a, zmodFourier_ikosShareTuplePMF hN S a]
    rw [ite_eq_right_iff.mpr fun h => absurd h hnc, sub_zero, norm_mul]
    have hnorm_inv : ‖(1 / (Nat.factorial N : ℂ))‖ = 1 / (Nat.factorial N : ℝ) := by
      simp
    rw [hnorm_inv]
    have hsum_norm : ‖∑ σ : Equiv.Perm (Fin N),
        if isBlockConst σ a then
          ∏ i : Fin n, eChar p (a (σ (finProdFinEquiv (i, ⟨0, hk⟩))) * y i)
        else 0‖ ≤
        ((Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => isBlockConst σ a)).card : ℝ) := by
      calc _ ≤ ∑ σ : Equiv.Perm (Fin N),
              ‖if isBlockConst σ a then
                ∏ i : Fin n, eChar p (a (σ (finProdFinEquiv (i, ⟨0, hk⟩))) * y i)
              else 0‖ := norm_sum_le _ _
        _ = ∑ σ : Equiv.Perm (Fin N), if isBlockConst σ a then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun σ _ => ?_
            by_cases hbc : isBlockConst σ a
            · simp only [hbc, ↓reduceIte, norm_prod, norm_eChar, Finset.prod_const_one]
            · simp [hbc]
        _ = ((Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => isBlockConst σ a)).card : ℝ) := by
            rw [Finset.card_filter]; simp
    calc (1 / (Nat.factorial N : ℝ)) * _ ≤ (1 / (Nat.factorial N : ℝ)) * _ :=
          mul_le_mul_of_nonneg_left hsum_norm (by positivity)
      _ = _ := by ring
  -- Combine Steps 2–5!
  have hsum_le : ∑ a : Fin N → ZMod p, ‖zmodFourier diff a‖ ^ 2 ≤
      ∑ a ∈ Finset.univ.filter (fun a : Fin N → ZMod p => ¬ ∀ t₁ t₂ : Fin N, a t₁ = a t₂),
        (((Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => isBlockConst σ a)).card : ℝ) /
          (Nat.factorial N : ℝ)) ^ 2 := by
    have hsplit : ∑ a : Fin N → ZMod p, ‖zmodFourier diff a‖ ^ 2 =
        ∑ a ∈ Finset.univ.filter (fun a : Fin N → ZMod p => ¬ ∀ t₁ t₂ : Fin N, a t₁ = a t₂),
          ‖zmodFourier diff a‖ ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at ha
      simp [hconst_zero a ha]
    rw [hsplit]
    refine Finset.sum_le_sum fun a ha => ?_
    have hnc : ¬ ∀ t₁ t₂ : Fin N, a t₁ = a t₂ := (Finset.mem_filter.mp ha).2
    exact pow_le_pow_left₀ (norm_nonneg _) (hnonconst_bound a hnc) 2
  calc 4 * tvFin (pmfReal M) (pmfReal U) ^ 2
      ≤ (p : ℝ) ^ (N - 1) * ∑ w : Fin N → ZMod p, (diff w) ^ 2 := hcs
    _ = (1 / (p : ℝ)) * ∑ a : Fin N → ZMod p, ‖zmodFourier diff a‖ ^ 2 := hparseval
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum_le (by positivity)

/-! ### Multinomial Fiber-Size Counting & Direct Frequency-Profile Bound -/

/-- **Core Multinomial Counting Lemma**:
for any finite type `α` and fiber sizes `t : Fin c → ℕ` summing to `|α|`,
the number of functions `f : α → Fin c` with `|f⁻¹(r)| = t r` for all `r` satisfies
`(#{f | ∀ r, |f⁻¹(r)| = t r}) * ∏ r, (Nat.factorial (t r)) = |α|!`. -/
theorem card_functions_with_fiber_sizes :
    ∀ (c : ℕ) {α : Type*} [Fintype α] [DecidableEq α] (t : Fin c → ℕ),
      (∑ r : Fin c, t r = Fintype.card α) →
      (Finset.univ.filter (fun f : α → Fin c =>
        ∀ r : Fin c, (Finset.univ.filter (fun x : α => f x = r)).card = t r)).card *
        (∏ r : Fin c, (Nat.factorial (t r))) = (Nat.factorial (Fintype.card α))
  | 0, α, _, _, t, hsum => by
    have h0 : Fintype.card α = 0 := by simpa using hsum.symm
    have hempty : IsEmpty α := Fintype.card_eq_zero_iff.mp h0
    have h1 : (Finset.univ.filter (fun f : α → Fin 0 =>
        ∀ r : Fin 0, (Finset.univ.filter (fun x : α => f x = r)).card = t r)).card = 1 := by
      have huniq : Unique (α → Fin 0) :=
        ⟨⟨fun x => (hempty.false x).elim⟩, fun f => funext fun x => (hempty.false x).elim⟩
      have hfilt : Finset.univ.filter (fun f : α → Fin 0 =>
          ∀ r : Fin 0, (Finset.univ.filter (fun x : α => f x = r)).card = t r) = Finset.univ := by
        ext f; simp
      rw [hfilt, Finset.card_univ, Fintype.card_unique]
    rw [h0, h1]
    simp
  | c + 1, α, _, _, t, hsum => by
    let last : Fin (c + 1) := Fin.last c
    let t' : Fin c → ℕ := fun r => t r.castSucc
    have hsum_split : (∑ r : Fin c, t' r) + t last = Fintype.card α := by
      rw [← Fin.sum_univ_castSucc]; exact hsum
    have htlast_le : t last ≤ Fintype.card α := by omega
    -- Partition valid functions by A := f⁻¹(last) ∈ powersetCard (t last) univ
    let S_all := Finset.univ.filter (fun f : α → Fin (c + 1) =>
      ∀ r : Fin (c + 1), (Finset.univ.filter (fun x : α => f x = r)).card = t r)
    let fiberLast (f : α → Fin (c + 1)) : Finset α := Finset.univ.filter (fun x => f x = last)
    have hcard_eq : S_all.card =
        ∑ A ∈ (Finset.univ : Finset α).powersetCard (t last),
          (S_all.filter (fun f => fiberLast f = A)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext f
        simp only [Finset.mem_biUnion, Finset.mem_powersetCard, Finset.subset_univ, true_and,
          Finset.mem_filter]
        constructor
        · intro hf
          exact ⟨fiberLast f, (Finset.mem_filter.mp hf).2 last, hf, rfl⟩
        · rintro ⟨_, _, hf, _⟩; exact hf
      · intro A _ B _ hAB
        exact Finset.disjoint_left.mpr fun f hA hB =>
          hAB ((Finset.mem_filter.mp hA).2.symm.trans (Finset.mem_filter.mp hB).2)
    -- For each A of size t last, fiber has size (|α| - t last)! / ∏ t'!
    have hfiber : ∀ A ∈ (Finset.univ : Finset α).powersetCard (t last),
        (S_all.filter (fun f => fiberLast f = A)).card * (∏ r : Fin c, (Nat.factorial (t' r))) =
          (Nat.factorial (Fintype.card α - t last)) := by
      intro A hA
      have hA_card : A.card = t last := (Finset.mem_powersetCard.mp hA).2
      let β := { x : α // x ∉ A }
      have hβ_card : Fintype.card β = Fintype.card α - t last := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe, hA_card]
      have hsum' : ∑ r : Fin c, t' r = Fintype.card β := by omega
      have ih := card_functions_with_fiber_sizes c (α := β) t' hsum'
      rw [hβ_card] at ih
      suffices hbij : (S_all.filter (fun f => fiberLast f = A)).card =
          (Finset.univ.filter (fun g : β → Fin c =>
            ∀ r : Fin c, (Finset.univ.filter (fun x : β => g x = r)).card = t' r)).card by
        rw [hbij]; exact ih
      refine Finset.card_bij
        (fun f hf => (fun x : β =>
          ⟨(f x.1).1, by
            have hfA : fiberLast f = A := (Finset.mem_filter.mp hf).2
            have hne : f x.1 ≠ last := by
              intro h
              have : x.1 ∈ fiberLast f := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
              rw [hfA] at this
              exact x.2 this
            have hlt : (f x.1).1 < c + 1 := (f x.1).2
            have hne' : (f x.1).1 ≠ c := fun h => hne (Fin.ext h)
            omega⟩ : β → Fin c)) ?_ ?_ ?_
      · intro f hf
        have hfS := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
        have hfA : fiberLast f = A := (Finset.mem_filter.mp hf).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r => ?_⟩
        change _ = t r.castSucc
        rw [← hfS r.castSucc]
        refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
        · intro x hx
          have hval := (Finset.mem_filter.mp hx).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext (by simpa using congrArg Fin.val hval)⟩
        · intro a _ b _ h; exact Subtype.ext h
        · intro a ha
          have hfa : f a = r.castSucc := (Finset.mem_filter.mp ha).2
          have hnotA : a ∉ A := by
            rw [← hfA]
            intro hm
            have hfl : f a = last := (Finset.mem_filter.mp hm).2
            rw [hfa] at hfl
            exact (Fin.castSucc_lt_last r).ne hfl
          refine ⟨⟨a, hnotA⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext (by simpa using congrArg Fin.val hfa)⟩, rfl⟩
      · intro f₁ hf₁ f₂ hf₂ h
        have hf₁A : fiberLast f₁ = A := (Finset.mem_filter.mp hf₁).2
        have hf₂A : fiberLast f₂ = A := (Finset.mem_filter.mp hf₂).2
        funext a
        by_cases ha : a ∈ A
        · have h1 : f₁ a = last := (Finset.mem_filter.mp (show a ∈ fiberLast f₁ by rw [hf₁A]; exact ha)).2
          have h2 : f₂ a = last := (Finset.mem_filter.mp (show a ∈ fiberLast f₂ by rw [hf₂A]; exact ha)).2
          rw [h1, h2]
        · have h' := congrFun h ⟨a, ha⟩
          exact Fin.ext (by simpa using congrArg Fin.val h')
      · intro g hg
        have hg' := (Finset.mem_filter.mp hg).2
        let f : α → Fin (c + 1) := fun a => if h : a ∈ A then last else (g ⟨a, h⟩).castSucc
        have hfA : fiberLast f = A := by
          ext a
          simp only [fiberLast, Finset.mem_filter, Finset.mem_univ, true_and, f]
          by_cases ha : a ∈ A
          · simp [ha]
          · simp only [ha, ↓reduceDIte, iff_false]
            exact (Fin.castSucc_lt_last _).ne
        refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r => ?_⟩, hfA⟩, ?_⟩
        · refine Fin.lastCases ?_ (fun r₀ => ?_) r
          · change (fiberLast f).card = t last
            rw [hfA, hA_card]
          · change _ = t' r₀
            rw [← hg' r₀]
            refine Finset.card_bij (fun a ha => (⟨a, by
              have hfa : f a = r₀.castSucc := (Finset.mem_filter.mp ha).2
              intro hA'
              simp only [f, hA', ↓reduceDIte] at hfa
              exact (Fin.castSucc_lt_last r₀).ne hfa.symm⟩ : β)) ?_ ?_ ?_
            · intro a ha
              have hfa : f a = r₀.castSucc := (Finset.mem_filter.mp ha).2
              have hnot : a ∉ A := by
                intro hA'; simp only [f, hA', ↓reduceDIte] at hfa
                exact (Fin.castSucc_lt_last r₀).ne hfa.symm
              simp only [f, hnot, ↓reduceDIte] at hfa
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.castSucc_injective c hfa⟩
            · intro a _ b _ h; exact congrArg Subtype.val h
            · intro x hx
              have hgx : g x = r₀ := (Finset.mem_filter.mp hx).2
              refine ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Subtype.eta x _⟩
              simp [f, x.2, hgx]
        · funext x
          exact Fin.ext (by simp [f, x.2])
    have hprod_split : ∏ r : Fin (c + 1), (Nat.factorial (t r)) = (∏ r : Fin c, (Nat.factorial (t' r))) * (Nat.factorial (t last)) := by
      rw [Fin.prod_univ_castSucc]
    rw [hprod_split, ← mul_assoc, hcard_eq, Finset.sum_mul]
    have hsum_const : ∑ A ∈ (Finset.univ : Finset α).powersetCard (t last),
        (S_all.filter (fun f => fiberLast f = A)).card * (∏ r : Fin c, (Nat.factorial (t' r))) =
        Nat.choose (Fintype.card α) (t last) * (Nat.factorial (Fintype.card α - t last)) := by
      rw [Finset.sum_congr rfl hfiber, Finset.sum_const, Finset.card_powersetCard,
          Finset.card_univ, smul_eq_mul]
    rw [hsum_const, mul_assoc, mul_comm ((Nat.factorial (Fintype.card α - t last))) ((Nat.factorial (t last))), ← mul_assoc]
    exact Nat.choose_mul_factorial_mul_factorial htlast_le

/-- Positive `c`-compositions of `n`: tuples `s : Fin c → ℕ` with `1 ≤ s r` and `∑ r, s r = n`. -/
def posComp (n c : ℕ) : Finset (Fin c → ℕ) :=
  (Fintype.piFinset (fun _ : Fin c => Finset.Icc 1 n)).filter (fun s => ∑ r : Fin c, s r = n)

lemma mem_posComp_iff {n c : ℕ} {s : Fin c → ℕ} :
    s ∈ posComp n c ↔ (∀ r : Fin c, 1 ≤ s r) ∧ ∑ r : Fin c, s r = n := by
  unfold posComp
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨fun r => (h1 r).1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun r => ⟨h1 r, ?_⟩, h2⟩
    rw [← h2]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)

/-- Exact count of permutations `σ : Equiv.Perm (Fin (n * k))` for which `isBlockConst σ a` holds,
given an injection `val : Fin c ↪ ZMod p` enumerating the values of `a` with fiber sizes `s r * k`. -/
lemma card_blockConst_perms {n k p c : ℕ} (hk : 1 ≤ k)
    (a : Fin (n * k) → ZMod p) (val : Fin c ↪ ZMod p) (s : Fin c → ℕ)
    (hsum : ∑ r : Fin c, s r = n)
    (hfiber : ∀ r : Fin c, (Finset.univ.filter (fun idx : Fin (n * k) => a idx = val r)).card = s r * k) :
    ((Finset.univ.filter (fun σ : Equiv.Perm (Fin (n * k)) => isBlockConst σ a)).card : ℝ) /
      (Nat.factorial (n * k) : ℝ) =
      ((Nat.factorial n : ℝ) / ∏ r : Fin c, (Nat.factorial (s r) : ℝ)) /
        ((Nat.factorial (n * k) : ℝ) / ∏ r : Fin c, (Nat.factorial (s r * k) : ℝ)) := by
  -- Every idx ∈ Fin (n * k) takes value val r for a unique r : Fin c (by fiber card sum = n * k).
  have hcover : ∀ idx : Fin (n * k), ∃ r : Fin c, a idx = val r := by
    let U : Finset (Fin (n * k)) :=
      Finset.univ.biUnion (fun r : Fin c => Finset.univ.filter (fun idx => a idx = val r))
    have hU_card : U.card = n * k := by
      rw [Finset.card_biUnion]
      · simp_rw [hfiber, ← Finset.sum_mul, hsum]
      · intro r₁ _ r₂ _ hne
        exact Finset.disjoint_left.mpr fun idx h1 h2 =>
          hne (val.injective ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
    have hU_univ : U = Finset.univ :=
      Finset.eq_univ_of_card U (by rw [hU_card, Fintype.card_fin])
    intro idx
    have hmem : idx ∈ U := hU_univ.symm ▸ Finset.mem_univ idx
    obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp hmem
    exact ⟨r, (Finset.mem_filter.mp hr).2⟩
  -- Define block-color map g(σ) : Fin n → Fin c for σ with isBlockConst σ a
  let valOf : Fin (n * k) → Fin c := fun idx => (hcover idx).choose
  have hvalOf_spec : ∀ idx, a idx = val (valOf idx) := fun idx => (hcover idx).choose_spec
  have hvalOf_eq_iff : ∀ idx r, valOf idx = r ↔ a idx = val r := fun idx r => by
    constructor
    · intro h; rw [← h]; exact hvalOf_spec idx
    · intro h; exact val.injective ((hvalOf_spec idx).symm.trans h)
  let G_valid : Finset (Fin n → Fin c) :=
    Finset.univ.filter (fun g : Fin n → Fin c =>
      ∀ r : Fin c, (Finset.univ.filter (fun i : Fin n => g i = r)).card = s r)
  let S_perm : Finset (Equiv.Perm (Fin (n * k))) :=
    Finset.univ.filter (fun σ => isBlockConst σ a)
  let blockColor (σ : Equiv.Perm (Fin (n * k))) : Fin n → Fin c :=
    fun i => valOf (σ (finProdFinEquiv (i, ⟨0, hk⟩)))
  -- Each σ ∈ S_perm has blockColor σ ∈ G_valid
  have hmem_G : ∀ σ ∈ S_perm, blockColor σ ∈ G_valid := by
    intro σ hσ
    have hbc : isBlockConst σ a := (Finset.mem_filter.mp hσ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r => ?_⟩
    -- Count {(i, j) | a (σ (finProdFinEquiv (i, j))) = val r} = s r * k
    have hcnt1 : (Finset.univ.filter (fun ij : Fin n × Fin k =>
        a (σ (finProdFinEquiv ij)) = val r)).card = s r * k := by
      rw [← hfiber r]
      refine Finset.card_bij (fun ij _ => σ (finProdFinEquiv ij)) ?_ ?_ ?_
      · intro ij hij
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hij).2⟩
      · intro u _ v _ h; exact finProdFinEquiv.injective (σ.injective h)
      · intro idx hidx
        refine ⟨finProdFinEquiv.symm (σ.symm idx), ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          exact (Finset.mem_filter.mp hidx).2
        · rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have hcnt2 : (Finset.univ.filter (fun ij : Fin n × Fin k =>
        a (σ (finProdFinEquiv ij)) = val r)).card =
        (Finset.univ.filter (fun i : Fin n => blockColor σ i = r)).card * k := by
      have heq_set : Finset.univ.filter (fun ij : Fin n × Fin k =>
          a (σ (finProdFinEquiv ij)) = val r) =
          (Finset.univ.filter (fun i : Fin n => blockColor σ i = r)) ×ˢ (Finset.univ : Finset (Fin k)) := by
        ext ⟨i, j⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true,
          blockColor, hvalOf_eq_iff]
        rw [hbc i j ⟨0, hk⟩]
      rw [heq_set, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    have hk_pos : 0 < k := by omega
    exact Nat.eq_of_mul_eq_mul_right hk_pos (hcnt2.symm.trans hcnt1)
  -- For each g ∈ G_valid, the fiber {σ ∈ S_perm | blockColor σ = g} has cardinality ∏ r, (s r * k)!
  have hfiber_g : ∀ g ∈ G_valid,
      (S_perm.filter (fun σ => blockColor σ = g)).card = ∏ r : Fin c, (Nat.factorial (s r * k)) := by
    intro g hg
    have hg_card : ∀ r : Fin c, (Finset.univ.filter (fun i : Fin n => g i = r)).card = s r :=
      (Finset.mem_filter.mp hg).2
    let Dom (r : Fin c) := { idx : Fin (n * k) // g (finProdFinEquiv.symm idx).1 = r }
    let Cod (r : Fin c) := { u : Fin (n * k) // a u = val r }
    have hDom_card : ∀ r : Fin c, Fintype.card (Dom r) = s r * k := by
      intro r
      rw [Fintype.card_subtype]
      have hbi : (Finset.univ.filter (fun idx : Fin (n * k) => g (finProdFinEquiv.symm idx).1 = r)).card =
          ((Finset.univ.filter (fun i : Fin n => g i = r)) ×ˢ (Finset.univ : Finset (Fin k))).card := by
        refine Finset.card_bij (fun idx _ => finProdFinEquiv.symm idx) ?_ ?_ ?_
        · intro idx hidx
          exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hidx).2⟩, Finset.mem_univ _⟩
        · intro u _ v _ h; exact finProdFinEquiv.symm.injective h
        · intro ij hij
          refine ⟨finProdFinEquiv ij, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
          simpa using (Finset.mem_filter.mp (Finset.mem_product.mp hij).1).2
      rw [hbi, Finset.card_product, hg_card r, Finset.card_univ, Fintype.card_fin]
    have hCod_card : ∀ r : Fin c, Fintype.card (Cod r) = s r * k := by
      intro r
      rw [Fintype.card_subtype]
      exact hfiber r
    -- Biject {σ ∈ S_perm | blockColor σ = g} with (r : Fin c) → (Dom r ≃ Cod r)
    have hbij : (S_perm.filter (fun σ => blockColor σ = g)).card =
        Fintype.card ((r : Fin c) → (Dom r ≃ Cod r)) := by
      have hiff_σ : ∀ σ : Equiv.Perm (Fin (n * k)),
          (σ ∈ S_perm.filter (fun σ => blockColor σ = g)) ↔
            (∀ idx : Fin (n * k), a (σ idx) = val (g (finProdFinEquiv.symm idx).1)) := by
        intro σ
        simp only [S_perm, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hbc, hbg⟩ idx
          set ij := finProdFinEquiv.symm idx
          have hidx : idx = finProdFinEquiv ij := (finProdFinEquiv.apply_symm_apply idx).symm
          rw [hidx, hbc ij.1 ij.2 ⟨0, hk⟩]
          have := congrFun hbg ij.1
          exact (hvalOf_eq_iff _ _).mp this
        · intro h
          refine ⟨fun i j₁ j₂ => ?_, funext fun i => ?_⟩
          · have h1 := h (finProdFinEquiv (i, j₁))
            have h2 := h (finProdFinEquiv (i, j₂))
            simp only [Equiv.symm_apply_apply] at h1 h2
            rw [h1, h2]
          · apply (hvalOf_eq_iff _ _).mpr
            have h0 := h (finProdFinEquiv (i, ⟨0, hk⟩))
            simpa using h0
      rw [← Finset.card_univ]
      refine Finset.card_bij
        (fun σ hσ => fun r =>
          { toFun := fun x => ⟨σ x.1, by
              have h := (hiff_σ σ).mp hσ x.1
              rw [x.2] at h; exact h⟩
            invFun := fun y => ⟨σ.symm y.1, by
              have h := (hiff_σ σ).mp hσ (σ.symm y.1)
              rw [Equiv.apply_symm_apply, y.2] at h
              exact val.injective h.symm⟩
            left_inv := fun x => Subtype.ext (σ.symm_apply_apply x.1)
            right_inv := fun y => Subtype.ext (σ.apply_symm_apply y.1) }) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro σ₁ hσ₁ σ₂ hσ₂ h
        ext idx
        have h' := congrArg (fun (e : Dom (g (finProdFinEquiv.symm idx).1) ≃ Cod (g (finProdFinEquiv.symm idx).1)) =>
          (e ⟨idx, rfl⟩).1) (congrFun h (g (finProdFinEquiv.symm idx).1))
        exact congrArg Fin.val h'
      · intro fam _
        let toF : Fin (n * k) → Fin (n * k) := fun idx =>
          (fam (g (finProdFinEquiv.symm idx).1) ⟨idx, rfl⟩).1
        let invF : Fin (n * k) → Fin (n * k) := fun u =>
          ((fam (valOf u)).symm ⟨u, hvalOf_spec u⟩).1
        have hleft : Function.LeftInverse invF toF := by
          intro idx
          set r := g (finProdFinEquiv.symm idx).1
          have hv : valOf (toF idx) = r :=
            (hvalOf_eq_iff _ _).mpr (fam r ⟨idx, rfl⟩).2
          have hgen : ∀ (r' : Fin c) (heq : r' = r) (y : Cod r'),
              y.1 = (fam r ⟨idx, rfl⟩).1 → ((fam r').symm y).1 = idx := by
            rintro _ rfl y hy
            have hy' : y = fam r ⟨idx, rfl⟩ := Subtype.ext hy
            rw [hy']
            exact congrArg Subtype.val ((fam r).symm_apply_apply ⟨idx, rfl⟩)
          exact hgen (valOf (toF idx)) hv ⟨toF idx, hvalOf_spec (toF idx)⟩ rfl
        have hright : Function.RightInverse invF toF := by
          intro u
          set r := valOf u
          have hg_eq : g (finProdFinEquiv.symm (invF u)).1 = r :=
            ((fam r).symm ⟨u, hvalOf_spec u⟩).2
          have hgen : ∀ (r' : Fin c) (heq : r' = r) (x : Dom r'),
              x.1 = ((fam r).symm ⟨u, hvalOf_spec u⟩).1 → (fam r' x).1 = u := by
            rintro _ rfl x hx
            have hx' : x = (fam r).symm ⟨u, hvalOf_spec u⟩ := Subtype.ext hx
            rw [hx']
            exact congrArg Subtype.val ((fam r).apply_symm_apply ⟨u, hvalOf_spec u⟩)
          exact hgen (g (finProdFinEquiv.symm (invF u)).1) hg_eq ⟨invF u, rfl⟩ rfl
        let σ : Equiv.Perm (Fin (n * k)) := ⟨toF, invF, hleft, hright⟩
        have hσ_mem : σ ∈ S_perm.filter (fun σ => blockColor σ = g) := by
          rw [hiff_σ]
          intro idx
          exact (fam (g (finProdFinEquiv.symm idx).1) ⟨idx, rfl⟩).2
        refine ⟨σ, hσ_mem, ?_⟩
        funext r
        ext ⟨idx, hidx⟩
        dsimp [σ, toF]
        cases hidx
        rfl
    rw [hbij, Fintype.card_pi]
    refine Finset.prod_congr rfl fun r _ => ?_
    have heq : Fintype.card (Dom r) = Fintype.card (Cod r) := by rw [hDom_card r, hCod_card r]
    let e : Dom r ≃ Cod r := Fintype.equivOfCardEq heq
    have hcard_e : Fintype.card (Dom r ≃ Cod r) = Fintype.card (Equiv.Perm (Dom r)) :=
      Fintype.card_congr { toFun := fun f => f.trans e.symm
                           invFun := fun g => g.trans e
                           left_inv := fun f => by ext x; simp
                           right_inv := fun g => by ext x; simp }
    rw [hcard_e, Fintype.card_perm, hDom_card r]
  -- Total count: S_perm.card = G_valid.card * ∏ r, (s r * k)!
  have hS_card : S_perm.card = G_valid.card * ∏ r : Fin c, (Nat.factorial (s r * k)) := by
    have hpart : S_perm.card = ∑ g ∈ G_valid, (S_perm.filter (fun σ => blockColor σ = g)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext σ
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · intro hσ; exact ⟨blockColor σ, hmem_G σ hσ, hσ, rfl⟩
        · rintro ⟨_, _, hσ, _⟩; exact hσ
      · intro g₁ _ g₂ _ hne
        exact Finset.disjoint_left.mpr fun σ h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hpart, Finset.sum_congr rfl hfiber_g, Finset.sum_const, smul_eq_mul]
  have hG_eq := card_functions_with_fiber_sizes c (α := Fin n) s (by simpa using hsum)
  have hG_real : (G_valid.card : ℝ) = (Nat.factorial n : ℝ) / ∏ r : Fin c, (Nat.factorial (s r) : ℝ) := by
    have hprod_pos : (0 : ℝ) < ∏ r : Fin c, (Nat.factorial (s r) : ℝ) :=
      Finset.prod_pos fun r _ => Nat.cast_pos.mpr (Nat.factorial_pos _)
    rw [eq_div_iff hprod_pos.ne']
    have hG_nat : G_valid.card * ∏ r : Fin c, (Nat.factorial (s r)) = Nat.factorial n := by
      simpa [G_valid] using hG_eq
    exact_mod_cast hG_nat
  have hS_real : (S_perm.card : ℝ) =
      ((Nat.factorial n : ℝ) / ∏ r : Fin c, (Nat.factorial (s r) : ℝ)) *
        ∏ r : Fin c, (Nat.factorial (s r * k) : ℝ) := by
    rw [hS_card, Nat.cast_mul, hG_real, Nat.cast_prod]
  have hnk_pos : (0 : ℝ) < (Nat.factorial (n * k) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hprod_sk_pos : (0 : ℝ) < ∏ r : Fin c, (Nat.factorial (s r * k) : ℝ) :=
    Finset.prod_pos fun r _ => Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [show (Finset.univ.filter (fun σ : Equiv.Perm (Fin (n * k)) => isBlockConst σ a)).card =
      S_perm.card from rfl, hS_real]
  field_simp [hnk_pos.ne', hprod_sk_pos.ne']

/-- **Direct Frequency-Profile Counting Bound (Line 593 of `prob15_book.tex`)**:
for `n ≥ 2, k ≥ 1, [NeZero p]`,
`(1/p) * ∑_{a non-const} Pr_σ[isBlockConst σ a]^2 ≤ ∑_{c=2}^n (p^(c-1) / c!) * ∑_{s ∈ posComp n c} multinomial(n; s)^2 / multinomial(nk; s*k)`. -/
theorem ikos_freq_profile_sum_le {n k p : ℕ} (_hn : 2 ≤ n) (hk : 1 ≤ k) [NeZero p] :
    (1 / (p : ℝ)) *
      ∑ a ∈ Finset.univ.filter (fun a : Fin (n * k) → ZMod p => ¬ ∀ t₁ t₂ : Fin (n * k), a t₁ = a t₂),
        (((Finset.univ.filter (fun σ : Equiv.Perm (Fin (n * k)) => isBlockConst σ a)).card : ℝ) /
          (Nat.factorial (n * k) : ℝ)) ^ 2 ≤
    ∑ c ∈ Finset.Icc 2 n, ((p : ℝ) ^ (c - 1) / (Nat.factorial c : ℝ)) *
      ∑ s ∈ posComp n c,
        (((Nat.factorial n : ℝ) / ∏ r : Fin c, (Nat.factorial (s r) : ℝ)) ^ 2 /
          ((Nat.factorial (n * k) : ℝ) / ∏ r : Fin c, (Nat.factorial (s r * k) : ℝ))) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  have hk_pos : 0 < k := by omega
  let A_nc : Finset (Fin (n * k) → ZMod p) :=
    Finset.univ.filter (fun a => ¬ ∀ t₁ t₂ : Fin (n * k), a t₁ = a t₂)
  let A_act : Finset (Fin (n * k) → ZMod p) :=
    A_nc.filter (fun a => ∃ σ : Equiv.Perm (Fin (n * k)), isBlockConst σ a)
  let prob (a : Fin (n * k) → ZMod p) : ℝ :=
    ((Finset.univ.filter (fun σ : Equiv.Perm (Fin (n * k)) => isBlockConst σ a)).card : ℝ) /
      (Nat.factorial (n * k) : ℝ)
  -- Only active vectors a ∈ A_act contribute nonzero prob(a)^2
  have hrestrict : ∑ a ∈ A_nc, prob a ^ 2 = ∑ a ∈ A_act, prob a ^ 2 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun a ha hnot => ?_
    have hnone : ¬ ∃ σ : Equiv.Perm (Fin (n * k)), isBlockConst σ a := fun hex =>
      hnot (Finset.mem_filter.mpr ⟨ha, hex⟩)
    have hcard0 : (Finset.univ.filter (fun σ : Equiv.Perm (Fin (n * k)) => isBlockConst σ a)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro σ _ hbc; exact hnone ⟨σ, hbc⟩
    simp [prob, hcard0]
  -- Every a ∈ A_act has c := (Finset.univ.image a).card ∈ Finset.Icc 2 n
  have hcard_in_Icc : ∀ a ∈ A_act, (Finset.univ.image a).card ∈ Finset.Icc 2 n := by
    intro a ha
    have hnc : ¬ ∀ t₁ t₂ : Fin (n * k), a t₁ = a t₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
    obtain ⟨σ, hbc⟩ := (Finset.mem_filter.mp ha).2
    refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
    · -- Non-constant ⇒ at least 2 distinct values in image
      push Not at hnc
      obtain ⟨t₁, t₂, hne⟩ := hnc
      have hsub : ({a t₁, a t₂} : Finset (ZMod p)) ⊆ Finset.univ.image a := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact Finset.mem_image_of_mem a (Finset.mem_univ t₁)
        · rw [Finset.mem_singleton.mp hv']; exact Finset.mem_image_of_mem a (Finset.mem_univ t₂)
      calc 2 = ({a t₁, a t₂} : Finset (ZMod p)).card := (Finset.card_pair hne).symm
        _ ≤ (Finset.univ.image a).card := Finset.card_le_card hsub
    · -- Constant on each of the n blocks of σ ⇒ image has size ≤ n
      have hsub : Finset.univ.image a ⊆ Finset.univ.image (fun i : Fin n => a (σ (finProdFinEquiv (i, ⟨0, hk⟩)))) := by
        intro v hv
        obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hv
        set ij := finProdFinEquiv.symm (σ.symm idx)
        refine Finset.mem_image.mpr ⟨ij.1, Finset.mem_univ _, ?_⟩
        have hidx : idx = σ (finProdFinEquiv ij) := by
          dsimp [ij]; rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        rw [hidx, hbc ij.1 ⟨0, hk⟩ ij.2]
      calc (Finset.univ.image a).card
          ≤ (Finset.univ.image (fun i : Fin n => a (σ (finProdFinEquiv (i, ⟨0, hk⟩))))).card :=
            Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
        _ = n := Fintype.card_fin n
  -- Group A_act by c = (Finset.univ.image a).card ∈ Icc 2 n
  have hgroup : ∑ a ∈ A_act, prob a ^ 2 =
      ∑ c ∈ Finset.Icc 2 n, ∑ a ∈ A_act.filter (fun a => (Finset.univ.image a).card = c), prob a ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to hcard_in_Icc]
  -- For each c ∈ Icc 2 n, prove:
  -- c! * ∑_{a ∈ A_act, |image a| = c} prob(a)^2 ≤ p^c * ∑_{s ∈ posComp n c} mult(n; s)^2 / mult(nk; s*k)
  have hlayer : ∀ c ∈ Finset.Icc 2 n,
      (Nat.factorial c : ℝ) * ∑ a ∈ A_act.filter (fun a => (Finset.univ.image a).card = c), prob a ^ 2 ≤
        (p : ℝ) ^ c * ∑ s ∈ posComp n c,
          (((Nat.factorial n : ℝ) / ∏ r : Fin c, (Nat.factorial (s r) : ℝ)) ^ 2 /
            ((Nat.factorial (n * k) : ℝ) / ∏ r : Fin c, (Nat.factorial (s r * k) : ℝ))) := by
    intro c hc
    let A_c := A_act.filter (fun a => (Finset.univ.image a).card = c)
    -- Every a ∈ A_c has all fibers divisible by k, and exactly c! injections val : Fin c ↪ ZMod p onto image(a)!
    let InjSet : Finset (Fin c → ZMod p) := Finset.univ.filter Function.Injective
    have hInj_card : (InjSet.card : ℝ) ≤ (p : ℝ) ^ c := by
      have hle : InjSet.card ≤ Fintype.card (Fin c → ZMod p) := Finset.card_le_univ _
      have hcard : Fintype.card (Fin c → ZMod p) = p ^ c := by simp [Fintype.card_pi, ZMod.card]
      rw [hcard] at hle
      exact_mod_cast hle
    -- Count pairs (val ∈ InjSet, s ∈ posComp n c, a ∈ A_c matching (val, s)) in two ways!
    let matchesPair (val : Fin c → ZMod p) (s : Fin c → ℕ) (a : Fin (n * k) → ZMod p) : Prop :=
      ∀ r : Fin c, (Finset.univ.filter (fun idx : Fin (n * k) => a idx = val r)).card = s r * k
    have hdouble_eq : (Nat.factorial c : ℝ) * ∑ a ∈ A_c, prob a ^ 2 =
        ∑ val ∈ InjSet, ∑ s ∈ posComp n c,
          ∑ a ∈ A_c.filter (fun a => matchesPair val s a), prob a ^ 2 := by
      -- For each a ∈ A_c, how many (val ∈ InjSet, s ∈ posComp n c) satisfy matchesPair val s a?
      -- EXACTLY c! (one for each bijection Fin c ≃ image a, with unique s r = |a⁻¹(val r)| / k)!
      have hper_a : ∀ a ∈ A_c,
          (((InjSet ×ˢ posComp n c).filter (fun vs : (Fin c → ZMod p) × (Fin c → ℕ) =>
            matchesPair vs.1 vs.2 a)).card : ℝ) =
            (Nat.factorial c : ℝ) := by
        intro a ha
        have himg_card : (Finset.univ.image a).card = c := (Finset.mem_filter.mp ha).2
        obtain ⟨σ, hbc⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
        -- Every v ∈ image a has fiber size a positive multiple of k
        have hdiv_k : ∀ v ∈ Finset.univ.image a,
            k ∣ (Finset.univ.filter (fun idx : Fin (n * k) => a idx = v)).card ∧
              0 < (Finset.univ.filter (fun idx : Fin (n * k) => a idx = v)).card := by
          intro v hv
          have hcnt : (Finset.univ.filter (fun idx : Fin (n * k) => a idx = v)).card =
              (Finset.univ.filter (fun i : Fin n => a (σ (finProdFinEquiv (i, ⟨0, hk⟩))) = v)).card * k := by
            have hbi : (Finset.univ.filter (fun idx : Fin (n * k) => a idx = v)).card =
                ((Finset.univ.filter (fun i : Fin n => a (σ (finProdFinEquiv (i, ⟨0, hk⟩))) = v)) ×ˢ
                  (Finset.univ : Finset (Fin k))).card := by
              refine Finset.card_bij (fun idx _ => finProdFinEquiv.symm (σ.symm idx)) ?_ ?_ ?_
              · intro idx hidx
                set ij := finProdFinEquiv.symm (σ.symm idx)
                have hidx_eq : idx = σ (finProdFinEquiv ij) := by
                  dsimp [ij]; rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
                have hav : a (σ (finProdFinEquiv ij)) = v := by
                  rw [← hidx_eq]; exact (Finset.mem_filter.mp hidx).2
                rw [hbc ij.1 ij.2 ⟨0, hk⟩] at hav
                exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hav⟩, Finset.mem_univ _⟩
              · intro u _ w _ h; exact σ.symm.injective (finProdFinEquiv.symm.injective h)
              · intro ij hij
                refine ⟨σ (finProdFinEquiv ij), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
                rw [hbc ij.1 ij.2 ⟨0, hk⟩]
                exact (Finset.mem_filter.mp (Finset.mem_product.mp hij).1).2
            rw [hbi, Finset.card_product, Finset.card_univ, Fintype.card_fin]
          refine ⟨⟨_, by rw [hcnt, mul_comm]⟩, ?_⟩
          obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hv
          exact Finset.card_pos.mpr ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        -- Biject valid (val, s) ∈ (InjSet ×ˢ posComp n c).filter ... with Equiv (Fin c) V, of card c!
        let V := { v : ZMod p // v ∈ Finset.univ.image a }
        have hV_card : Fintype.card V = c := by rw [Fintype.card_coe, himg_card]
        have hbij : ((InjSet ×ˢ posComp n c).filter (fun vs : (Fin c → ZMod p) × (Fin c → ℕ) =>
            matchesPair vs.1 vs.2 a)).card =
            Fintype.card (Fin c ≃ V) := by
          rw [← Finset.card_univ]
          refine Finset.card_bij
            (fun vs hvs =>
              have hprod := Finset.mem_product.mp (Finset.mem_filter.mp hvs).1
              have hinj : Function.Injective vs.1 := (Finset.mem_filter.mp hprod.1).2
              have hs := mem_posComp_iff.mp hprod.2
              have hmt := (Finset.mem_filter.mp hvs).2
              have hrange : ∀ r : Fin c, vs.1 r ∈ Finset.univ.image a := fun r => by
                have hpos : 0 < (Finset.univ.filter (fun idx => a idx = vs.1 r)).card := by
                  rw [hmt r]; exact Nat.mul_pos (hs.1 r) hk_pos
                obtain ⟨idx, hidx⟩ := Finset.card_pos.mp hpos
                exact Finset.mem_image.mpr ⟨idx, Finset.mem_univ _, (Finset.mem_filter.mp hidx).2⟩
              Equiv.ofBijective (fun r => ⟨vs.1 r, hrange r⟩)
                ((Fintype.bijective_iff_injective_and_card _).mpr
                  ⟨fun r₁ r₂ h => hinj (congrArg Subtype.val h), by rw [Fintype.card_fin, hV_card]⟩))
            ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro vs₁ hvs₁ vs₂ hvs₂ h
            have hv1 : vs₁.1 = vs₂.1 := funext fun r =>
              congrArg Subtype.val (Equiv.congr_fun h r)
            have hs1 : vs₁.2 = vs₂.2 := funext fun r => by
              have hm1 := (Finset.mem_filter.mp hvs₁).2 r
              have hm2 := (Finset.mem_filter.mp hvs₂).2 r
              rw [hv1] at hm1
              exact Nat.eq_of_mul_eq_mul_right hk_pos (hm1.symm.trans hm2)
            exact Prod.ext hv1 hs1
          · intro e _
            let val : Fin c → ZMod p := fun r => (e r).1
            let s : Fin c → ℕ := fun r => (Finset.univ.filter (fun idx : Fin (n * k) => a idx = val r)).card / k
            have hinj : Function.Injective val := fun r₁ r₂ h => e.injective (Subtype.ext h)
            have hmt : matchesPair val s a := fun r => by
              have hdiv := (hdiv_k (e r).1 (e r).2).1
              exact (Nat.div_mul_cancel hdiv).symm
            have hs_ge1 : ∀ r, 1 ≤ s r := fun r => by
              have hpos : 0 < (Finset.univ.filter (fun idx : Fin (n * k) => a idx = val r)).card :=
                (hdiv_k (e r).1 (e r).2).2
              have hmul : (Finset.univ.filter (fun idx : Fin (n * k) => a idx = val r)).card = s r * k := hmt r
              by_contra h0
              have hs0 : s r = 0 := by omega
              rw [hs0, zero_mul] at hmul
              omega
            have hs_sum : ∑ r : Fin c, s r = n := by
              have htot : (∑ r : Fin c, s r) * k = n * k := by
                rw [Finset.sum_mul]
                have hmt_symm : ∀ r : Fin c, s r * k =
                    (Finset.univ.filter (fun idx : Fin (n * k) => a idx = val r)).card :=
                  fun r => (hmt r).symm
                simp_rw [hmt_symm]
                have hbiU : (Finset.univ.biUnion (fun r : Fin c =>
                    Finset.univ.filter (fun idx : Fin (n * k) => a idx = val r))).card = n * k := by
                  have huniv : Finset.univ.biUnion (fun r : Fin c =>
                      Finset.univ.filter (fun idx : Fin (n * k) => a idx = val r)) = Finset.univ := by
                    ext idx
                    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, iff_true]
                    refine ⟨e.symm ⟨a idx, Finset.mem_image_of_mem a (Finset.mem_univ idx)⟩, ?_⟩
                    simp [val]
                  rw [huniv, Finset.card_univ, Fintype.card_fin]
                calc ∑ r : Fin c, (Finset.univ.filter (fun idx : Fin (n * k) => a idx = val r)).card
                    = (Finset.univ.biUnion (fun r : Fin c =>
                        Finset.univ.filter (fun idx : Fin (n * k) => a idx = val r))).card := by
                      symm
                      refine Finset.card_biUnion fun r₁ _ r₂ _ hne => ?_
                      exact Finset.disjoint_left.mpr fun idx h1 h2 =>
                        hne (hinj ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
                  _ = n * k := hbiU
              exact Nat.eq_of_mul_eq_mul_right hk_pos htot
            refine ⟨(val, s), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj⟩,
              mem_posComp_iff.mpr ⟨hs_ge1, hs_sum⟩⟩, hmt⟩, ?_⟩
            ext r; rfl
        have heq : Fintype.card (Fin c) = Fintype.card V := by rw [Fintype.card_fin, hV_card]
        let e0 : Fin c ≃ V := Fintype.equivOfCardEq heq
        have hperm : Fintype.card (Fin c ≃ V) = Nat.factorial c := by
          have h1 : Fintype.card (Fin c ≃ V) = Fintype.card (Equiv.Perm (Fin c)) :=
            Fintype.card_congr { toFun := fun f => f.trans e0.symm
                                 invFun := fun g => g.trans e0
                                 left_inv := fun f => by ext x; simp
                                 right_inv := fun g => by ext x; simp }
          rw [h1, Fintype.card_perm, Fintype.card_fin]
        rw [hbij, hperm]
      -- Swap sum over a ∈ A_c and (val ∈ InjSet, s ∈ posComp n c)
      calc (Nat.factorial c : ℝ) * ∑ a ∈ A_c, prob a ^ 2
          = ∑ a ∈ A_c, (Nat.factorial c : ℝ) * prob a ^ 2 := Finset.mul_sum _ _ _
        _ = ∑ a ∈ A_c, ∑ _vs ∈ (InjSet ×ˢ posComp n c).filter (fun vs : (Fin c → ZMod p) × (Fin c → ℕ) =>
              matchesPair vs.1 vs.2 a), prob a ^ 2 := by
            refine Finset.sum_congr rfl fun a ha => ?_
            rw [Finset.sum_const, nsmul_eq_mul, hper_a a ha]
        _ = ∑ a ∈ A_c, ∑ val ∈ InjSet, ∑ s ∈ posComp n c,
              if matchesPair val s a then prob a ^ 2 else 0 := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_filter, Finset.sum_product]
        _ = ∑ val ∈ InjSet, ∑ s ∈ posComp n c,
              ∑ a ∈ A_c.filter (fun a => matchesPair val s a), prob a ^ 2 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun val _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ => (Finset.sum_filter _ _).symm
    -- For each fixed val ∈ InjSet and s ∈ posComp n c:
    -- every a matching (val, s) has exact prob(a) = mult(n; s) / mult(nk; s*k),
    -- and there are at most mult(nk; s*k) such a!
    have hinner : ∀ val ∈ InjSet, ∀ s ∈ posComp n c,
        ∑ a ∈ A_c.filter (fun a => matchesPair val s a), prob a ^ 2 ≤
          ((Nat.factorial n : ℝ) / ∏ r : Fin c, (Nat.factorial (s r) : ℝ)) ^ 2 /
            ((Nat.factorial (n * k) : ℝ) / ∏ r : Fin c, (Nat.factorial (s r * k) : ℝ)) := by
      intro val hval s hs
      have hinj : Function.Injective val := (Finset.mem_filter.mp hval).2
      have hsum_s : ∑ r : Fin c, s r = n := (mem_posComp_iff.mp hs).2
      let emb : Fin c ↪ ZMod p := ⟨val, hinj⟩
      have hprob_const : ∀ a ∈ A_c.filter (fun a => matchesPair val s a),
          prob a = ((Nat.factorial n : ℝ) / ∏ r : Fin c, (Nat.factorial (s r) : ℝ)) /
            ((Nat.factorial (n * k) : ℝ) / ∏ r : Fin c, (Nat.factorial (s r * k) : ℝ)) := fun a ha =>
        card_blockConst_perms hk a emb s hsum_s (Finset.mem_filter.mp ha).2
      rw [Finset.sum_congr rfl fun a ha => congrArg (· ^ 2) (hprob_const a ha),
          Finset.sum_const, nsmul_eq_mul]
      -- Count of a matching (val, s) is ≤ (n * k)! / ∏ (s r * k)!
      have hcnt_le : ((A_c.filter (fun a => matchesPair val s a)).card : ℝ) ≤
          (Nat.factorial (n * k) : ℝ) / ∏ r : Fin c, (Nat.factorial (s r * k) : ℝ) := by
        have hF := card_functions_with_fiber_sizes c (α := Fin (n * k)) (fun r => s r * k)
          (by rw [← Finset.sum_mul, hsum_s, Fintype.card_fin])
        have hcard_le_nat : (A_c.filter (fun a => matchesPair val s a)).card ≤
            (Finset.univ.filter (fun f : Fin (n * k) → Fin c =>
              ∀ r : Fin c, (Finset.univ.filter (fun idx : Fin (n * k) => f idx = r)).card = s r * k)).card := by
          refine Finset.card_le_card_of_injOn (fun a => fun idx =>
            if h : ∃ r : Fin c, a idx = val r then h.choose else ⟨0, by
              have := (Finset.mem_Icc.mp hc).1; omega⟩) ?_ ?_
          · intro a ha
            have hmt : ∀ r : Fin c, (Finset.univ.filter (fun idx : Fin (n * k) => a idx = val r)).card = s r * k :=
              (Finset.mem_filter.mp ha).2
            -- Every idx takes some value val r
            have hcov : ∀ idx : Fin (n * k), ∃ r : Fin c, a idx = val r := by
              let U := Finset.univ.biUnion (fun r : Fin c => Finset.univ.filter (fun idx => a idx = val r))
              have hUc : U.card = n * k := by
                rw [Finset.card_biUnion]
                · simp_rw [hmt]
                  rw [← Finset.sum_mul, hsum_s]
                · intro r₁ _ r₂ _ hne
                  exact Finset.disjoint_left.mpr fun idx h1 h2 =>
                    hne (hinj ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
              have hUu : U = Finset.univ := Finset.eq_univ_of_card U (by rw [hUc, Fintype.card_fin])
              intro idx
              obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp (hUu.symm ▸ Finset.mem_univ idx)
              exact ⟨r, (Finset.mem_filter.mp hr).2⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r => ?_⟩
            rw [← hmt r]
            congr 1
            ext idx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            split_ifs with hcov_i
            · constructor
              · intro h; rw [← h]; exact hcov_i.choose_spec
              · intro h; exact hinj (hcov_i.choose_spec.symm.trans h)
            · exact absurd (hcov idx) hcov_i
          · intro a₁ ha₁ a₂ ha₂ h
            have hcov : ∀ a ∈ A_c.filter (fun a => matchesPair val s a),
                ∀ idx : Fin (n * k), ∃ r : Fin c, a idx = val r := by
              intro a ha
              have hmt : ∀ r : Fin c, (Finset.univ.filter (fun idx : Fin (n * k) => a idx = val r)).card = s r * k :=
                (Finset.mem_filter.mp ha).2
              let U := Finset.univ.biUnion (fun r : Fin c => Finset.univ.filter (fun idx => a idx = val r))
              have hUc : U.card = n * k := by
                rw [Finset.card_biUnion]
                · simp_rw [hmt]
                  rw [← Finset.sum_mul, hsum_s]
                · intro r₁ _ r₂ _ hne
                  exact Finset.disjoint_left.mpr fun idx h1 h2 =>
                    hne (hinj ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
              have hUu : U = Finset.univ := Finset.eq_univ_of_card U (by rw [hUc, Fintype.card_fin])
              intro idx
              obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp (hUu.symm ▸ Finset.mem_univ idx)
              exact ⟨r, (Finset.mem_filter.mp hr).2⟩
            funext idx
            have h1 := hcov a₁ ha₁ idx
            have h2 := hcov a₂ ha₂ idx
            have heq := congrFun h idx
            dsimp only at heq
            rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)] at heq
            rw [h1.choose_spec, heq, ← h2.choose_spec]
        have hprod_pos : (0 : ℝ) < ∏ r : Fin c, (Nat.factorial (s r * k) : ℝ) :=
          Finset.prod_pos fun r _ => Nat.cast_pos.mpr (Nat.factorial_pos _)
        rw [le_div_iff₀ hprod_pos]
        have hnat : (A_c.filter (fun a => matchesPair val s a)).card * ∏ r : Fin c, (Nat.factorial (s r * k)) ≤ (Nat.factorial (n * k)) := by
          calc _ ≤ _ * ∏ r : Fin c, (Nat.factorial (s r * k)) := Nat.mul_le_mul_right _ hcard_le_nat
            _ = (Nat.factorial (n * k)) := by simpa [Fintype.card_fin] using hF
        exact_mod_cast hnat
      set A := (Nat.factorial n : ℝ) / ∏ r : Fin c, (Nat.factorial (s r) : ℝ)
      set B := (Nat.factorial (n * k) : ℝ) / ∏ r : Fin c, (Nat.factorial (s r * k) : ℝ)
      have hB_pos : 0 < B := div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
        (Finset.prod_pos fun r _ => Nat.cast_pos.mpr (Nat.factorial_pos _))
      calc ((A_c.filter (fun a => matchesPair val s a)).card : ℝ) * (A / B) ^ 2
          ≤ B * (A / B) ^ 2 := mul_le_mul_of_nonneg_right hcnt_le (sq_nonneg _)
        _ = A ^ 2 / B := by field_simp [hB_pos.ne']
    rw [hdouble_eq]
    calc ∑ val ∈ InjSet, ∑ s ∈ posComp n c,
            ∑ a ∈ A_c.filter (fun a => matchesPair val s a), prob a ^ 2
        ≤ ∑ _val ∈ InjSet, ∑ s ∈ posComp n c,
            (((Nat.factorial n : ℝ) / ∏ r : Fin c, (Nat.factorial (s r) : ℝ)) ^ 2 /
              ((Nat.factorial (n * k) : ℝ) / ∏ r : Fin c, (Nat.factorial (s r * k) : ℝ))) :=
          Finset.sum_le_sum fun val hval => Finset.sum_le_sum fun s hs => hinner val hval s hs
      _ = (InjSet.card : ℝ) * ∑ s ∈ posComp n c,
            (((Nat.factorial n : ℝ) / ∏ r : Fin c, (Nat.factorial (s r) : ℝ)) ^ 2 /
              ((Nat.factorial (n * k) : ℝ) / ∏ r : Fin c, (Nat.factorial (s r * k) : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (p : ℝ) ^ c * _ :=
          mul_le_mul_of_nonneg_right hInj_card (Finset.sum_nonneg fun s _ => by positivity)
  -- Divide each layer by p * c! and sum over c ∈ Icc 2 n
  rw [hrestrict, hgroup, Finset.mul_sum]
  refine Finset.sum_le_sum fun c hc => ?_
  have hc2 : 2 ≤ c := (Finset.mem_Icc.mp hc).1
  have hcfac_pos : (0 : ℝ) < (Nat.factorial c : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos c)
  have hpow_c : (p : ℝ) ^ c = (p : ℝ) * (p : ℝ) ^ (c - 1) := by
    have hc' : c = (c - 1) + 1 := by omega
    conv_lhs => rw [hc']
    rw [pow_succ, mul_comm]
  have hdiv := div_le_div_of_nonneg_right (hlayer c hc) (by positivity : (0 : ℝ) ≤ (p : ℝ) * (Nat.factorial c : ℝ))
  have hL : (Nat.factorial c : ℝ) *
      (∑ a ∈ A_act.filter (fun a => (Finset.univ.image a).card = c), prob a ^ 2) /
      ((p : ℝ) * (Nat.factorial c : ℝ)) =
      (1 / (p : ℝ)) * ∑ a ∈ A_act.filter (fun a => (Finset.univ.image a).card = c), prob a ^ 2 := by
    field_simp [hp_pos.ne', hcfac_pos.ne']
  have hR : (p : ℝ) ^ c *
      (∑ s ∈ posComp n c,
        (((Nat.factorial n : ℝ) / ∏ r : Fin c, (Nat.factorial (s r) : ℝ)) ^ 2 /
          ((Nat.factorial (n * k) : ℝ) / ∏ r : Fin c, (Nat.factorial (s r * k) : ℝ)))) /
      ((p : ℝ) * (Nat.factorial c : ℝ)) =
      ((p : ℝ) ^ (c - 1) / (Nat.factorial c : ℝ)) *
      ∑ s ∈ posComp n c,
        (((Nat.factorial n : ℝ) / ∏ r : Fin c, (Nat.factorial (s r) : ℝ)) ^ 2 /
          ((Nat.factorial (n * k) : ℝ) / ∏ r : Fin c, (Nat.factorial (s r * k) : ℝ))) := by
    rw [hpow_c, mul_assoc, mul_div_mul_left _ _ hp_pos.ne', mul_div_right_comm]
  linarith

/-! ### Three Multinomial Inequalities, Stirling Upper Bound, and Analytic `R` Bound -/

/-- **Stirling Factorial Upper Bound** (directly from Mathlib's `Stirling.stirlingSeq'_antitone`):
for all `m ≥ 1`, `(m ! : ℝ) ≤ e * √m * (m / e)^m`. -/
theorem stirling_factorial_upper_bound {m : ℕ} (hm : 1 ≤ m) :
    (Nat.factorial m : ℝ) ≤ Real.exp 1 * Real.sqrt (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m := by
  have hanti : Stirling.stirlingSeq m ≤ Stirling.stirlingSeq 1 := by
    have h := Stirling.stirlingSeq'_antitone (show 0 ≤ m - 1 by omega)
    simpa [Function.comp_apply, Nat.sub_add_cancel hm] using h
  rw [Stirling.stirlingSeq_one] at hanti
  unfold Stirling.stirlingSeq at hanti
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_pos : (0 : ℝ) < Real.sqrt (2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m := by positivity
  have hmul := (div_le_iff₀ hden_pos).mp hanti
  have hsqrt : Real.sqrt (2 * (m : ℝ)) = Real.sqrt 2 * Real.sqrt (m : ℝ) :=
    Real.sqrt_mul (by norm_num) (m : ℝ)
  have hr : Real.exp 1 / Real.sqrt 2 * (Real.sqrt (2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m) =
      Real.exp 1 * Real.sqrt (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m := by
    rw [hsqrt]
    have h2 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [h2]
  linarith

/-- **Multinomial Inequality 1 (Line 597)**:
`n! / ∏ (s_r)! ≤ M(s) := n^n / ∏ s_r^{s_r}` (one term in the expansion of `1 = (∑ s_r / n)^n`). -/
lemma multinomial_le_M {n c : ℕ} (hn : 1 ≤ n) {s : Fin c → ℕ} (hs : s ∈ posComp n c) :
    (Nat.factorial n : ℝ) / ∏ r : Fin c, (Nat.factorial (s r) : ℝ) ≤
      (n : ℝ) ^ n / ∏ r : Fin c, (s r : ℝ) ^ (s r) := by
  have ⟨hs1, hsum⟩ := mem_posComp_iff.mp hs
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hprod_s_pos : (0 : ℝ) < ∏ r : Fin c, (s r : ℝ) ^ (s r) :=
    Finset.prod_pos fun r _ => pow_pos (Nat.cast_pos.mpr (by have := hs1 r; omega)) _
  have hprod_fac_pos : (0 : ℝ) < ∏ r : Fin c, (Nat.factorial (s r) : ℝ) :=
    Finset.prod_pos fun r _ => Nat.cast_pos.mpr (Nat.factorial_pos _)
  -- Compare via (∑ r, s_r / n)^n = 1
  let p : Fin c → ℝ := fun r => (s r : ℝ) / (n : ℝ)
  have hp_nn : ∀ r, 0 ≤ p r := fun r => by positivity
  have hp_sum : ∑ r : Fin c, p r = 1 := by
    simp only [p, ← Finset.sum_div]
    have hsumR : ∑ r : Fin c, (s r : ℝ) = (n : ℝ) := by exact_mod_cast hsum
    rw [hsumR, div_self hn_pos.ne']
  have hpow1 : ∑ f : Fin n → Fin c, ∏ i : Fin n, p (f i) = 1 := by
    rw [← Fintype.prod_sum]
    simp [hp_sum]
  let G := Finset.univ.filter (fun f : Fin n → Fin c =>
    ∀ r : Fin c, (Finset.univ.filter (fun i : Fin n => f i = r)).card = s r)
  have hG_term : ∀ f ∈ G, ∏ i : Fin n, p (f i) = ∏ r : Fin c, p r ^ s r := by
    intro f hf
    have hfc := (Finset.mem_filter.mp hf).2
    rw [← Finset.prod_fiberwise_of_maps_to (g := f) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun r _ => ?_
    have hcon : ∏ i ∈ Finset.univ.filter (fun i : Fin n => f i = r), p (f i) =
        ∏ _i ∈ Finset.univ.filter (fun i : Fin n => f i = r), p r :=
      Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
    rw [hcon, Finset.prod_const, hfc r]
  have hsub_le : (G.card : ℝ) * ∏ r : Fin c, p r ^ s r ≤ 1 := by
    calc (G.card : ℝ) * ∏ r : Fin c, p r ^ s r
        = ∑ f ∈ G, ∏ i : Fin n, p (f i) := by
          rw [Finset.sum_congr rfl hG_term, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ f : Fin n → Fin c, ∏ i : Fin n, p (f i) :=
          Finset.sum_le_univ_sum_of_nonneg fun f => Finset.prod_nonneg fun i _ => hp_nn _
      _ = 1 := hpow1
  have hG_eq : (G.card : ℝ) = (Nat.factorial n : ℝ) / ∏ r : Fin c, (Nat.factorial (s r) : ℝ) := by
    have hnat : G.card * ∏ r : Fin c, Nat.factorial (s r) = Nat.factorial n := by
      simpa [G, Fintype.card_fin] using card_functions_with_fiber_sizes c (α := Fin n) s (by simpa using hsum)
    rw [eq_div_iff hprod_fac_pos.ne']
    exact_mod_cast hnat
  have hp_prod : ∏ r : Fin c, p r ^ s r = (∏ r : Fin c, (s r : ℝ) ^ (s r)) / (n : ℝ) ^ n := by
    simp only [p, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hsum]
  rw [hG_eq, hp_prod] at hsub_le
  have hnn_pos : (0 : ℝ) < (n : ℝ) ^ n := pow_pos hn_pos n
  have hmul := mul_le_mul_of_nonneg_right hsub_le (div_nonneg hnn_pos.le hprod_s_pos.le)
  have hL : (Nat.factorial n : ℝ) / (∏ r : Fin c, (Nat.factorial (s r) : ℝ)) *
      ((∏ r : Fin c, (s r : ℝ) ^ s r) / (n : ℝ) ^ n) *
      ((n : ℝ) ^ n / ∏ r : Fin c, (s r : ℝ) ^ s r) =
      (Nat.factorial n : ℝ) / ∏ r : Fin c, (Nat.factorial (s r) : ℝ) := by
    field_simp [hprod_s_pos.ne', hnn_pos.ne']
  linarith

/-- **Multinomial Inequality 2 (Line 600–603)**:
for `2 ≤ c`, `1 ≤ n`, `1 ≤ k`, and `s ∈ posComp n c`:
`(3 √(nk))^{-(c-1)} * M(s)^k ≤ (nk)! / ∏ (s_r k)!`. -/
lemma multinomial_scaled_ge {n k c : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hc : 2 ≤ c)
    {s : Fin c → ℕ} (hs : s ∈ posComp n c) :
    ((3 * Real.sqrt ((n : ℝ) * (k : ℝ))) ^ (c - 1))⁻¹ *
      ((n : ℝ) ^ n / ∏ r : Fin c, (s r : ℝ) ^ (s r)) ^ k ≤
      (Nat.factorial (n * k) : ℝ) / ∏ r : Fin c, (Nat.factorial (s r * k) : ℝ) := by
  have ⟨hs1, hsum⟩ := mem_posComp_iff.mp hs
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnk_pos : (0 : ℝ) < (n : ℝ) * (k : ℝ) := by positivity
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  -- Lower bound numerator (nk)! via Stirling.le_factorial_stirling
  have hnum_ge : Real.sqrt (2 * Real.pi * ((n * k : ℕ) : ℝ)) *
      (((n * k : ℕ) : ℝ) / Real.exp 1) ^ (n * k) ≤ (Nat.factorial (n * k) : ℝ) :=
    Stirling.le_factorial_stirling (n * k)
  -- Upper bound denominator ∏ (s_r k)! via stirling_factorial_upper_bound
  have hden_le : ∏ r : Fin c, (Nat.factorial (s r * k) : ℝ) ≤
      ∏ r : Fin c, (Real.exp 1 * Real.sqrt ((s r * k : ℕ) : ℝ) *
        (((s r * k : ℕ) : ℝ) / Real.exp 1) ^ (s r * k)) :=
    prod_le_prod_nonneg Finset.univ _ _ (fun r _ => Nat.cast_nonneg _)
      (fun r _ => stirling_factorial_upper_bound (Nat.mul_pos (hs1 r) (by omega)))
  -- Simplify the exponential/power ratio to M(s)^k
  have hpow_ratio : (((n * k : ℕ) : ℝ) / Real.exp 1) ^ (n * k) /
      (∏ r : Fin c, (((s r * k : ℕ) : ℝ) / Real.exp 1) ^ (s r * k)) =
      ((n : ℝ) ^ n / ∏ r : Fin c, (s r : ℝ) ^ (s r)) ^ k := by
    have hnum : (((n * k : ℕ) : ℝ) / Real.exp 1) ^ (n * k) =
        ((n : ℝ) ^ n) ^ k * ((k : ℝ) / Real.exp 1) ^ (n * k) := by
      rw [Nat.cast_mul, mul_div_assoc, mul_pow, pow_mul]
    have hden : ∏ r : Fin c, (((s r * k : ℕ) : ℝ) / Real.exp 1) ^ (s r * k) =
        (∏ r : Fin c, (s r : ℝ) ^ (s r)) ^ k * ((k : ℝ) / Real.exp 1) ^ (n * k) := by
      have hterm : ∀ r : Fin c, (((s r * k : ℕ) : ℝ) / Real.exp 1) ^ (s r * k) =
          ((s r : ℝ) ^ (s r)) ^ k * ((k : ℝ) / Real.exp 1) ^ (s r * k) := fun r => by
        rw [Nat.cast_mul, mul_div_assoc, mul_pow, pow_mul]
      simp_rw [hterm, Finset.prod_mul_distrib, ← Finset.prod_pow, Finset.prod_pow_eq_pow_sum,
        ← Finset.sum_mul, hsum]
    rw [hnum, hden]
    have hk_e_ne : ((k : ℝ) / Real.exp 1) ^ (n * k) ≠ 0 := by positivity
    rw [mul_div_mul_right _ _ hk_e_ne, div_pow]
  -- Simplify the prefactor bound: ∏ (e * √(s_r k)) / √(2 π n k) ≤ (3 √(n k))^(c - 1)
  have hec_le : (Real.exp 1) ^ c / Real.sqrt (2 * Real.pi) ≤ (3 : ℝ) ^ (c - 1) := by
    have he_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    have hsqrt2pi : (2.5065 : ℝ) < Real.sqrt (2 * Real.pi) := by
      rw [Real.lt_sqrt (by norm_num)]; linarith
    have hbase : (Real.exp 1) ^ 2 / Real.sqrt (2 * Real.pi) ≤ 3 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hpow_step : ∀ m : ℕ, (Real.exp 1) ^ (m + 2) / Real.sqrt (2 * Real.pi) ≤ (3 : ℝ) ^ (m + 1) := by
      intro m
      induction m with
      | zero => simpa using hbase
      | succ m ih =>
        rw [show m + 1 + 2 = (m + 2) + 1 by omega, pow_succ, mul_div_right_comm,
            show m + 1 + 1 = (m + 1) + 1 by omega, pow_succ]
        exact mul_le_mul ih (by linarith) (Real.exp_nonneg 1) (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) _)
    have hcm : c = (c - 2) + 2 := by omega
    have hcm1 : c - 1 = (c - 2) + 1 := by omega
    conv_lhs => rw [hcm]
    conv_rhs => rw [hcm1]
    exact hpow_step (c - 2)
  have hpref_le : (∏ r : Fin c, (Real.exp 1 * Real.sqrt ((s r * k : ℕ) : ℝ))) ≤
      Real.sqrt (2 * Real.pi * ((n * k : ℕ) : ℝ)) * (3 * Real.sqrt ((n : ℝ) * (k : ℝ))) ^ (c - 1) := by
    have hsr_le : ∀ r : Fin c, Real.sqrt ((s r * k : ℕ) : ℝ) ≤ Real.sqrt ((n : ℝ) * (k : ℝ)) := by
      intro r
      apply Real.sqrt_le_sqrt
      have hsrn : s r ≤ n := by
        rw [← hsum]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
      have hsrnR : (s r : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hsrn
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right hsrnR hk_pos.le
    have hprod_le : (∏ r : Fin c, (Real.exp 1 * Real.sqrt ((s r * k : ℕ) : ℝ))) ≤
        (Real.exp 1) ^ c * (Real.sqrt ((n : ℝ) * (k : ℝ))) ^ c := by
      calc _ ≤ ∏ _r : Fin c, (Real.exp 1 * Real.sqrt ((n : ℝ) * (k : ℝ))) :=
            prod_le_prod_nonneg Finset.univ _ _ (fun _ _ => by positivity)
              (fun r _ => mul_le_mul_of_nonneg_left (hsr_le r) he_pos.le)
        _ = (Real.exp 1 * Real.sqrt ((n : ℝ) * (k : ℝ))) ^ c := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ = (Real.exp 1) ^ c * (Real.sqrt ((n : ℝ) * (k : ℝ))) ^ c := mul_pow _ _ _
    have hsqrt_split : Real.sqrt (2 * Real.pi * ((n * k : ℕ) : ℝ)) =
        Real.sqrt (2 * Real.pi) * Real.sqrt ((n : ℝ) * (k : ℝ)) := by
      rw [Nat.cast_mul, Real.sqrt_mul (by positivity)]
    have hpow_sqrt : (Real.sqrt ((n : ℝ) * (k : ℝ))) ^ c =
        Real.sqrt ((n : ℝ) * (k : ℝ)) * (Real.sqrt ((n : ℝ) * (k : ℝ))) ^ (c - 1) := by
      have hc' : c = (c - 1) + 1 := by omega
      conv_lhs => rw [hc']
      rw [pow_succ, mul_comm]
    have hmul_ec : (Real.exp 1) ^ c ≤ Real.sqrt (2 * Real.pi) * (3 : ℝ) ^ (c - 1) := by
      have := (div_le_iff₀ (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi))).mp hec_le
      linarith
    calc _ ≤ (Real.exp 1) ^ c * (Real.sqrt ((n : ℝ) * (k : ℝ))) ^ c := hprod_le
      _ ≤ (Real.sqrt (2 * Real.pi) * (3 : ℝ) ^ (c - 1)) *
            (Real.sqrt ((n : ℝ) * (k : ℝ)) * (Real.sqrt ((n : ℝ) * (k : ℝ))) ^ (c - 1)) := by
          rw [hpow_sqrt]
          exact mul_le_mul_of_nonneg_right hmul_ec (by positivity)
      _ = Real.sqrt (2 * Real.pi * ((n * k : ℕ) : ℝ)) *
            (3 * Real.sqrt ((n : ℝ) * (k : ℝ))) ^ (c - 1) := by
          rw [hsqrt_split, mul_pow]; ring
  -- Combine numerator, denominator, and prefactor!
  have hden_split : ∏ r : Fin c, (Real.exp 1 * Real.sqrt ((s r * k : ℕ) : ℝ) *
      (((s r * k : ℕ) : ℝ) / Real.exp 1) ^ (s r * k)) =
      (∏ r : Fin c, (Real.exp 1 * Real.sqrt ((s r * k : ℕ) : ℝ))) *
      (∏ r : Fin c, (((s r * k : ℕ) : ℝ) / Real.exp 1) ^ (s r * k)) :=
    Finset.prod_mul_distrib
  have hden_pos : (0 : ℝ) < ∏ r : Fin c, (Nat.factorial (s r * k) : ℝ) :=
    Finset.prod_pos fun r _ => Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hden_ub_pos : (0 : ℝ) <
      (∏ r : Fin c, (Real.exp 1 * Real.sqrt ((s r * k : ℕ) : ℝ))) *
      (∏ r : Fin c, (((s r * k : ℕ) : ℝ) / Real.exp 1) ^ (s r * k)) := by
    refine mul_pos (Finset.prod_pos fun r _ => ?_) (Finset.prod_pos fun r _ => ?_)
    · have : 0 < ((s r * k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (hs1 r) (by omega))
      positivity
    · have : 0 < ((s r * k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (hs1 r) (by omega))
      positivity
  have hstep1 : (Real.sqrt (2 * Real.pi * ((n * k : ℕ) : ℝ)) /
      (∏ r : Fin c, (Real.exp 1 * Real.sqrt ((s r * k : ℕ) : ℝ)))) *
      ((n : ℝ) ^ n / ∏ r : Fin c, (s r : ℝ) ^ (s r)) ^ k ≤
      (Nat.factorial (n * k) : ℝ) / ∏ r : Fin c, (Nat.factorial (s r * k) : ℝ) := by
    rw [← hpow_ratio, div_mul_div_comm]
    calc _ ≤ (Real.sqrt (2 * Real.pi * ((n * k : ℕ) : ℝ)) *
              (((n * k : ℕ) : ℝ) / Real.exp 1) ^ (n * k)) /
              ∏ r : Fin c, (Nat.factorial (s r * k) : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos (hden_split ▸ hden_le)
      _ ≤ _ := div_le_div_of_nonneg_right hnum_ge hden_pos.le
  have hstep2 : ((3 * Real.sqrt ((n : ℝ) * (k : ℝ))) ^ (c - 1))⁻¹ ≤
      Real.sqrt (2 * Real.pi * ((n * k : ℕ) : ℝ)) /
        (∏ r : Fin c, (Real.exp 1 * Real.sqrt ((s r * k : ℕ) : ℝ))) := by
    have hprod_pref_pos : (0 : ℝ) < ∏ r : Fin c, (Real.exp 1 * Real.sqrt ((s r * k : ℕ) : ℝ)) :=
      Finset.prod_pos fun r _ => by
        have : 0 < ((s r * k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (hs1 r) (by omega))
        positivity
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hprod_pref_pos, one_mul]
    exact hpref_le
  exact (mul_le_mul_of_nonneg_right hstep2 (by positivity)).trans hstep1

/-- Helper: `a^a * b^b ≤ (a + b - 1)^(a + b - 1)` for integers `a ≥ 1, b ≥ 1`, via monotonicity
of `t ↦ (t + d) log(t + d) - t log t` on `[1, ∞)`. -/
lemma pow_self_mul_pow_self_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (a : ℝ) ^ a * (b : ℝ) ^ b ≤ ((a + b - 1 : ℕ) : ℝ) ^ (a + b - 1) := by
  have haR : (1 : ℝ) ≤ (a : ℝ) := Nat.one_le_cast.mpr ha
  have hbR : (1 : ℝ) ≤ (b : ℝ) := Nat.one_le_cast.mpr hb
  set d : ℝ := (b : ℝ) - 1 with hd_def
  have hd0 : 0 ≤ d := by linarith
  let h : ℝ → ℝ := fun t => (t + d) * Real.log (t + d) - t * Real.log t
  have hderiv : ∀ t ∈ Set.Ici (1 : ℝ), HasDerivAt h (Real.log (t + d) - Real.log t) t := by
    intro t ht
    have ht_pos : (0 : ℝ) < t := lt_of_lt_of_le zero_lt_one ht
    have htd_pos : (0 : ℝ) < t + d := by linarith
    have hd1 : HasDerivAt (fun x => (x + d) * Real.log (x + d)) (Real.log (t + d) + 1) t := by
      have ha1 : HasDerivAt (fun x => x + d) 1 t := (hasDerivAt_id t).add_const d
      have hl1 : HasDerivAt (fun x => Real.log (x + d)) (1 / (t + d)) t := by
        simpa [one_div] using ha1.log htd_pos.ne'
      convert ha1.mul hl1 using 1
      field_simp [htd_pos.ne']
    have hd2 : HasDerivAt (fun x => x * Real.log x) (Real.log t + 1) t := by
      have hl2 : HasDerivAt (fun x => Real.log x) (1 / t) t := by
        simpa [one_div] using Real.hasDerivAt_log ht_pos.ne'
      have hmul := (hasDerivAt_id t).mul hl2
      have hfn : (fun x : ℝ => x * Real.log x) = (id * fun x => Real.log x) := rfl
      rw [hfn]
      convert hmul using 1
      simp only [id_eq]
      field_simp [ht_pos.ne']
    convert hd1.sub hd2 using 1
    ring
  have hmono : MonotoneOn h (Set.Ici (1 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht1 : (1 : ℝ) ≤ t := interior_subset ht
      rw [(hderiv t ht1).deriv]
      exact sub_nonneg.mpr (Real.log_le_log (by linarith) (by linarith))
  have h1a : h 1 ≤ h (a : ℝ) := hmono (by simp : (1 : ℝ) ∈ Set.Ici (1 : ℝ)) haR haR
  have hab_cast : ((a + b - 1 : ℕ) : ℝ) = (a : ℝ) + d := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one, hd_def]; ring
  have hlog_ineq : (a : ℝ) * Real.log (a : ℝ) + (b : ℝ) * Real.log (b : ℝ) ≤
      ((a + b - 1 : ℕ) : ℝ) * Real.log ((a + b - 1 : ℕ) : ℝ) := by
    simp only [h, Real.log_one, mul_zero, sub_zero, show (1 : ℝ) + d = (b : ℝ) by rw [hd_def]; ring] at h1a
    rw [hab_cast]
    linarith
  have hexp := Real.exp_le_exp.mpr hlog_ineq
  have hL : Real.exp ((a : ℝ) * Real.log (a : ℝ) + (b : ℝ) * Real.log (b : ℝ)) =
      (a : ℝ) ^ a * (b : ℝ) ^ b := by
    rw [Real.exp_add, ← Real.log_pow, ← Real.log_pow,
        Real.exp_log (by positivity), Real.exp_log (by positivity)]
  have hR : Real.exp (((a + b - 1 : ℕ) : ℝ) * Real.log ((a + b - 1 : ℕ) : ℝ)) =
      ((a + b - 1 : ℕ) : ℝ) ^ (a + b - 1) := by
    have hab_pos : (0 : ℝ) < ((a + b - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [← Real.log_pow, Real.exp_log (pow_pos hab_pos _)]
  rw [hL, hR] at hexp
  exact hexp

/-- **Multinomial Inequality 3 (Line 604)**:
for `1 ≤ c`, `s ∈ posComp n c`, `∏ s_r^{s_r} ≤ n^{n - c + 1}`, hence `M(s) ≥ n^{c - 1}`. -/
lemma M_ge_pow_n_sub_one :
    ∀ (c : ℕ), 1 ≤ c → ∀ (n : ℕ) (s : Fin c → ℕ), s ∈ posComp n c →
      (∏ r : Fin c, (s r : ℝ) ^ (s r)) ≤ ((n - c + 1 : ℕ) : ℝ) ^ (n - c + 1)
  | 0, hc, _, _, _ => by omega
  | 1, _, n, s, hs => by
    have ⟨_, hsum⟩ := mem_posComp_iff.mp hs
    have hs0 : s 0 = n := by simpa using hsum
    have hn1 : n - 1 + 1 = n := by
      have := (mem_posComp_iff.mp hs).1 0; omega
    simp [hs0, hn1]
  | c + 2, _, n, s, hs => by
    have ⟨hs1, hsum⟩ := mem_posComp_iff.mp hs
    let s' : Fin (c + 1) → ℕ := fun r => s r.castSucc
    set n' : ℕ := ∑ r : Fin (c + 1), s' r with hn'_def
    have hn'_eq : n' + s (Fin.last (c + 1)) = n := by
      rw [← Fin.sum_univ_castSucc]; exact hsum
    have hs'_mem : s' ∈ posComp n' (c + 1) :=
      mem_posComp_iff.mpr ⟨fun r => hs1 r.castSucc, rfl⟩
    have hn'_ge : c + 1 ≤ n' := by
      calc c + 1 = ∑ _r : Fin (c + 1), 1 := by simp
        _ ≤ ∑ r : Fin (c + 1), s' r := Finset.sum_le_sum fun r _ => hs1 r.castSucc
    have ih := M_ge_pow_n_sub_one (c + 1) (by omega) n' s' hs'_mem
    rw [Fin.prod_univ_castSucc]
    have hstep1 : (∏ r : Fin (c + 1), (s' r : ℝ) ^ (s' r)) *
        (s (Fin.last (c + 1)) : ℝ) ^ (s (Fin.last (c + 1))) ≤
        ((n' - (c + 1) + 1 : ℕ) : ℝ) ^ (n' - (c + 1) + 1) *
          (s (Fin.last (c + 1)) : ℝ) ^ (s (Fin.last (c + 1))) :=
      mul_le_mul_of_nonneg_right ih (by positivity)
    have hstep2 := pow_self_mul_pow_self_le (a := n' - (c + 1) + 1) (b := s (Fin.last (c + 1)))
      (by omega) (hs1 (Fin.last (c + 1)))
    have hidx : (n' - (c + 1) + 1) + s (Fin.last (c + 1)) - 1 = n - (c + 2) + 1 := by
      have h1 : c + 1 ≤ n' := hn'_ge
      have h2 : n' + s (Fin.last (c + 1)) = n := hn'_eq
      have h3 : 1 ≤ s (Fin.last (c + 1)) := hs1 (Fin.last (c + 1))
      omega
    rw [hidx] at hstep2
    exact hstep1.trans hstep2

lemma M_ge_n_pow_sub_one {n c : ℕ} (hc : 1 ≤ c) {s : Fin c → ℕ} (hs : s ∈ posComp n c) :
    (n : ℝ) ^ (c - 1) ≤ (n : ℝ) ^ n / ∏ r : Fin c, (s r : ℝ) ^ (s r) := by
  have ⟨hs1, hsum⟩ := mem_posComp_iff.mp hs
  have hcn : c ≤ n := by
    calc c = ∑ _r : Fin c, 1 := by simp
      _ ≤ ∑ r : Fin c, s r := Finset.sum_le_sum fun r _ => hs1 r
      _ = n := hsum
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hprod_pos : (0 : ℝ) < ∏ r : Fin c, (s r : ℝ) ^ (s r) :=
    Finset.prod_pos fun r _ => pow_pos (Nat.cast_pos.mpr (by have := hs1 r; omega)) _
  have hprod_le : (∏ r : Fin c, (s r : ℝ) ^ (s r)) ≤ (n : ℝ) ^ (n - c + 1) := by
    calc _ ≤ ((n - c + 1 : ℕ) : ℝ) ^ (n - c + 1) := M_ge_pow_n_sub_one c hc n s hs
      _ ≤ (n : ℝ) ^ (n - c + 1) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (by omega)) _
  rw [le_div_iff₀ hprod_pos]
  calc (n : ℝ) ^ (c - 1) * ∏ r : Fin c, (s r : ℝ) ^ (s r)
      ≤ (n : ℝ) ^ (c - 1) * (n : ℝ) ^ (n - c + 1) :=
        mul_le_mul_of_nonneg_left hprod_le (by positivity)
    _ = (n : ℝ) ^ ((c - 1) + (n - c + 1)) := (pow_add _ _ _).symm
    _ = (n : ℝ) ^ n := by congr 1; omega

/-- Number of positive `c`-compositions of `n` is at most `choose (n - 1) (c - 1) ≤ n^(c-1) / (c-1)!`. -/
lemma card_posComp_le {n c : ℕ} (hc : 1 ≤ c) (_hcn : c ≤ n) :
    ((posComp n c).card : ℝ) ≤ (n : ℝ) ^ (c - 1) / (Nat.factorial (c - 1) : ℝ) := by
  have hcard_choose : (posComp n c).card ≤ Nat.choose (n - 1) (c - 1) := by
    -- Stars-and-bars injection: s ↦ { P(0) - 1, P(1) - 1, ..., P(c - 2) - 1 } ⊆ range (n - 1)
    let pref (s : Fin c → ℕ) (m : ℕ) : ℕ :=
      ∑ r ∈ Finset.univ.filter (fun r : Fin c => r.1 ≤ m), s r
    let toSet (s : Fin c → ℕ) : Finset ℕ := (Finset.range (c - 1)).image (fun m => pref s m - 1)
    have hpref_strict : ∀ s ∈ posComp n c, ∀ {m₁ m₂ : ℕ}, m₁ < m₂ → m₂ < c →
        pref s m₁ < pref s m₂ := by
      intro s hs m₁ m₂ hlt hm₂
      have ⟨hs1, _⟩ := mem_posComp_iff.mp hs
      have hsub : Finset.univ.filter (fun r : Fin c => r.1 ≤ m₁) ⊂
          Finset.univ.filter (fun r : Fin c => r.1 ≤ m₂) := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨fun r hr => ?_, fun heq => ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans (Finset.mem_filter.mp hr).2 hlt.le⟩
        · have hmem : (⟨m₂, hm₂⟩ : Fin c) ∈ Finset.univ.filter (fun r : Fin c => r.1 ≤ m₂) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
          rw [← heq] at hmem
          have := (Finset.mem_filter.mp hmem).2
          dsimp at this; omega
      have hpos_m₂ : 0 < s ⟨m₂, hm₂⟩ := by have := hs1 ⟨m₂, hm₂⟩; omega
      have hadd := Finset.sum_lt_sum_of_subset hsub.subset
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩)
        (by simp [Finset.mem_filter, not_le.mpr hlt])
        hpos_m₂ (fun _ _ _ => Nat.zero_le _)
      exact hadd
    have hpref_pos : ∀ s ∈ posComp n c, ∀ m < c, 1 ≤ pref s m := by
      intro s hs m hm
      have ⟨hs1, _⟩ := mem_posComp_iff.mp hs
      calc 1 ≤ s ⟨0, by omega⟩ := hs1 ⟨0, by omega⟩
        _ ≤ pref s m := Finset.single_le_sum (fun _ _ => Nat.zero_le _)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le m⟩)
    have hpref_last : ∀ s ∈ posComp n c, pref s (c - 1) = n := by
      intro s hs
      have hfilt : Finset.univ.filter (fun r : Fin c => r.1 ≤ c - 1) = Finset.univ := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
      simp [pref, hfilt, (mem_posComp_iff.mp hs).2]
    have htoSet_mem : ∀ s ∈ posComp n c, toSet s ∈ (Finset.range (n - 1)).powersetCard (c - 1) := by
      intro s hs
      refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
      · intro x hx
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
        have hm' : m < c - 1 := Finset.mem_range.mp hm
        have hlt : pref s m < pref s (c - 1) := hpref_strict s hs hm' (by omega)
        rw [hpref_last s hs] at hlt
        have hge1 := hpref_pos s hs m (by omega)
        exact Finset.mem_range.mpr (by omega)
      · rw [Finset.card_image_of_injOn, Finset.card_range]
        intro m₁ hm₁ m₂ hm₂ h
        have h1 : m₁ < c - 1 := Finset.mem_range.mp hm₁
        have h2 : m₂ < c - 1 := Finset.mem_range.mp hm₂
        have hp1 := hpref_pos s hs m₁ (by omega)
        have hp2 := hpref_pos s hs m₂ (by omega)
        dsimp only at h
        have hpeq : pref s m₁ = pref s m₂ := by omega
        rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
        · exact absurd hpeq (hpref_strict s hs hlt (by omega)).ne
        · rfl
        · exact absurd hpeq.symm (hpref_strict s hs hgt (by omega)).ne
    have htoSet_inj : Set.InjOn toSet (posComp n c) := by
      intro s₁ hs₁ s₂ hs₂ heq
      -- Since both maps m ↦ pref s m - 1 are strictly increasing on range (c - 1) with the same image,
      -- they must agree at every m < c - 1 (by strong induction on m)!
      have hpref_eq : ∀ m < c - 1, pref s₁ m = pref s₂ m := by
        intro m
        induction m using Nat.strongRecOn with
        | ind m ih =>
          intro hm
          -- Both pref s₁ m - 1 and pref s₂ m - 1 are the unique minimum of toSet \ {pref 0 - 1, ..., pref (m-1) - 1}
          have hmem1 : pref s₁ m - 1 ∈ toSet s₂ := heq ▸ Finset.mem_image_of_mem _ (Finset.mem_range.mpr hm)
          obtain ⟨m₂, hm₂, heq12⟩ := Finset.mem_image.mp hmem1
          have hm₂' : m₂ < c - 1 := Finset.mem_range.mp hm₂
          have hge1 := hpref_pos s₁ hs₁ m (by omega)
          have hge2 := hpref_pos s₂ hs₂ m₂ (by omega)
          have hpeq12 : pref s₂ m₂ = pref s₁ m := by omega
          have hm_le : m ≤ m₂ := by
            by_contra hlt
            push Not at hlt
            have hlt1 : pref s₁ m₂ < pref s₁ m := hpref_strict s₁ hs₁ hlt (by omega)
            rw [ih m₂ hlt hm₂'] at hlt1
            omega
          have hmem2 : pref s₂ m - 1 ∈ toSet s₁ := heq.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_range.mpr hm)
          obtain ⟨m₁, hm₁, heq21⟩ := Finset.mem_image.mp hmem2
          have hm₁' : m₁ < c - 1 := Finset.mem_range.mp hm₁
          have hge1' := hpref_pos s₁ hs₁ m₁ (by omega)
          have hge2' := hpref_pos s₂ hs₂ m (by omega)
          have hpeq21 : pref s₁ m₁ = pref s₂ m := by omega
          have hm_le' : m ≤ m₁ := by
            by_contra hlt
            push Not at hlt
            have hlt2 : pref s₂ m₁ < pref s₂ m := hpref_strict s₂ hs₂ hlt (by omega)
            rw [← ih m₁ hlt hm₁'] at hlt2
            omega
          have hle1 : pref s₂ m ≤ pref s₂ m₂ := by
            rcases eq_or_lt_of_le hm_le with rfl | hlt
            · exact le_rfl
            · exact (hpref_strict s₂ hs₂ hlt (by omega)).le
          have hle2 : pref s₁ m ≤ pref s₁ m₁ := by
            rcases eq_or_lt_of_le hm_le' with rfl | hlt
            · exact le_rfl
            · exact (hpref_strict s₁ hs₁ hlt (by omega)).le
          omega
      have hpref_all : ∀ m < c, pref s₁ m = pref s₂ m := by
        intro m hm
        by_cases hlt : m < c - 1
        · exact hpref_eq m hlt
        · have : m = c - 1 := by omega
          rw [this, hpref_last s₁ hs₁, hpref_last s₂ hs₂]
      funext r
      by_cases hr0 : r.1 = 0
      · have h0 : ∀ s, pref s 0 = s ⟨0, by omega⟩ := fun s => by
          have hfilt : Finset.univ.filter (fun j : Fin c => j.1 ≤ 0) = {⟨0, by omega⟩} := by
            ext j; simp [Fin.ext_iff]
          dsimp only [pref]
          rw [hfilt, Finset.sum_singleton]
        have hr_eq : r = ⟨0, by omega⟩ := Fin.ext hr0
        rw [hr_eq, ← h0 s₁, ← h0 s₂]
        exact hpref_all 0 (by omega)
      · have hstep : ∀ s, pref s r.1 = pref s (r.1 - 1) + s r := fun s => by
          have hfilt : Finset.univ.filter (fun j : Fin c => j.1 ≤ r.1) =
              insert r (Finset.univ.filter (fun j : Fin c => j.1 ≤ r.1 - 1)) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
            omega
          have hnot : r ∉ Finset.univ.filter (fun j : Fin c => j.1 ≤ r.1 - 1) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          simp only [pref, hfilt, Finset.sum_insert hnot, add_comm]
        have h1 := hpref_all r.1 r.2
        have h2 := hpref_all (r.1 - 1) (by omega)
        rw [hstep s₁, hstep s₂, h2] at h1
        exact Nat.add_left_cancel h1
    calc (posComp n c).card
        ≤ ((Finset.range (n - 1)).powersetCard (c - 1)).card :=
          Finset.card_le_card_of_injOn toSet htoSet_mem htoSet_inj
      _ = Nat.choose (n - 1) (c - 1) := by rw [Finset.card_powersetCard, Finset.card_range]
  have hfac_pos : (0 : ℝ) < (Nat.factorial (c - 1) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [le_div_iff₀ hfac_pos]
  have hnat : (posComp n c).card * (Nat.factorial (c - 1)) ≤ n ^ (c - 1) := by
    calc (posComp n c).card * (Nat.factorial (c - 1))
        ≤ Nat.choose (n - 1) (c - 1) * (Nat.factorial (c - 1)) := Nat.mul_le_mul_right _ hcard_choose
      _ = (n - 1).descFactorial (c - 1) := by rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
      _ ≤ (n - 1) ^ (c - 1) := Nat.descFactorial_le_pow _ _
      _ ≤ n ^ (c - 1) := Nat.pow_le_pow_left (Nat.sub_le n 1) _
  exact_mod_cast hnat

/-- **Analytic IKOS TV Bound (Lines 606–617 of `prob15_book.tex`)**:
for `n ≥ 3`, `k ≥ 100` with `k ≥ 120 ln n + 100`, `p ≥ 1` with `p ≤ (19 n / 20)^k`, and any
`y : Fin n → ZMod p`,
`tvFin (M y) (U_{∑ y}) ≤ (1 / (2 √2)) * exp (-(3 / 160) * (k - 120 ln n - 100))`. -/
theorem ikos_analytic_tv_bound {n k p : ℕ} [NeZero p] (hn : 3 ≤ n) (hk100 : 100 ≤ k)
    (hk_real : 120 * Real.log (n : ℝ) + 100 ≤ (k : ℝ))
    (hp_le : (p : ℝ) ≤ (19 * (n : ℝ) / 20) ^ k)
    (y : Fin n → ZMod p) :
    let hN : 1 ≤ n * k := Nat.mul_pos (by omega) (by omega)
    tvFin (pmfReal (ikosPermutedTuplePMF n k p (by omega) y))
      (pmfReal (ikosShareTuplePMF (n * k) hN p (∑ i : Fin n, y i))) ≤
    (1 / (2 * Real.sqrt 2)) * Real.exp (-(3 / 160 : ℝ) * ((k : ℝ) - 120 * Real.log (n : ℝ) - 100)) := by
  intro hN
  have hk1 : 1 ≤ k := by omega
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  let R : ℝ := 3 * (n : ℝ) ^ (7 / 2 : ℝ) * Real.sqrt (k : ℝ) * (19 / 20 : ℝ) ^ k
  have hR_pos : 0 < R := by positivity
  -- Step 1: Bound 4 * tvFin^2 ≤ ∑_{c=2}^n R^(c-1) / (c! * (c-1)!)
  have hfour_sq : 4 * tvFin (pmfReal (ikosPermutedTuplePMF n k p hk1 y))
      (pmfReal (ikosShareTuplePMF (n * k) hN p (∑ i : Fin n, y i))) ^ 2 ≤
      ∑ c ∈ Finset.Icc 2 n, R ^ (c - 1) / ((Nat.factorial c : ℝ) * (Nat.factorial (c - 1) : ℝ)) := by
    have h1 := ikos_tv_sq_le_fourier_sum hn1 hk1 y
    have h2 := ikos_freq_profile_sum_le (p := p) hn2 hk1
    refine (h1.trans h2).trans (Finset.sum_le_sum fun c hc => ?_)
    have hc2 : 2 ≤ c := (Finset.mem_Icc.mp hc).1
    have hcn : c ≤ n := (Finset.mem_Icc.mp hc).2
    have hcfac_pos : (0 : ℝ) < (Nat.factorial c : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos c)
    -- Bound each summand s ∈ posComp n c by (3 √(nk))^(c-1) / n^((c-1)(k-2))
    have hterm_s : ∀ s ∈ posComp n c,
        ((Nat.factorial n : ℝ) / ∏ r : Fin c, (Nat.factorial (s r) : ℝ)) ^ 2 /
          ((Nat.factorial (n * k) : ℝ) / ∏ r : Fin c, (Nat.factorial (s r * k) : ℝ)) ≤
        (3 * Real.sqrt ((n : ℝ) * (k : ℝ))) ^ (c - 1) / (n : ℝ) ^ ((c - 1) * (k - 2)) := by
      intro s hs
      set Ms : ℝ := (n : ℝ) ^ n / ∏ r : Fin c, (s r : ℝ) ^ (s r)
      have hMs_ge : (n : ℝ) ^ (c - 1) ≤ Ms := M_ge_n_pow_sub_one (by omega) hs
      have hMs_pos : 0 < Ms := lt_of_lt_of_le (by positivity) hMs_ge
      have h1_s := multinomial_le_M hn1 hs
      have h2_s := multinomial_scaled_ge hn1 hk1 hc2 hs
      have hden_pos : 0 < (Nat.factorial (n * k) : ℝ) / ∏ r : Fin c, (Nat.factorial (s r * k) : ℝ) :=
        div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
          (Finset.prod_pos fun r _ => Nat.cast_pos.mpr (Nat.factorial_pos _))
      have hnum_le : ((Nat.factorial n : ℝ) / ∏ r : Fin c, (Nat.factorial (s r) : ℝ)) ^ 2 ≤ Ms ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1_s 2
      have hratio1 : ((Nat.factorial n : ℝ) / ∏ r : Fin c, (Nat.factorial (s r) : ℝ)) ^ 2 /
          ((Nat.factorial (n * k) : ℝ) / ∏ r : Fin c, (Nat.factorial (s r * k) : ℝ)) ≤
          Ms ^ 2 / (((3 * Real.sqrt ((n : ℝ) * (k : ℝ))) ^ (c - 1))⁻¹ * Ms ^ k) :=
        div_le_div₀ (by positivity) hnum_le (by positivity) h2_s
      have hMs_pow : Ms ^ 2 / (((3 * Real.sqrt ((n : ℝ) * (k : ℝ))) ^ (c - 1))⁻¹ * Ms ^ k) =
          (3 * Real.sqrt ((n : ℝ) * (k : ℝ))) ^ (c - 1) / Ms ^ (k - 2) := by
        have hMs_k : Ms ^ k = Ms ^ 2 * Ms ^ (k - 2) := by
          rw [← pow_add, show 2 + (k - 2) = k by omega]
        rw [hMs_k]
        field_simp [hMs_pos.ne']
      have hpow_ge : (n : ℝ) ^ ((c - 1) * (k - 2)) ≤ Ms ^ (k - 2) := by
        rw [pow_mul]
        exact pow_le_pow_left₀ (by positivity) hMs_ge (k - 2)
      calc _ ≤ Ms ^ 2 / (((3 * Real.sqrt ((n : ℝ) * (k : ℝ))) ^ (c - 1))⁻¹ * Ms ^ k) := hratio1
        _ = (3 * Real.sqrt ((n : ℝ) * (k : ℝ))) ^ (c - 1) / Ms ^ (k - 2) := hMs_pow
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_ge
    have hsum_s : ∑ s ∈ posComp n c,
        (((Nat.factorial n : ℝ) / ∏ r : Fin c, (Nat.factorial (s r) : ℝ)) ^ 2 /
          ((Nat.factorial (n * k) : ℝ) / ∏ r : Fin c, (Nat.factorial (s r * k) : ℝ))) ≤
        ((n : ℝ) ^ (c - 1) / (Nat.factorial (c - 1) : ℝ)) *
          ((3 * Real.sqrt ((n : ℝ) * (k : ℝ))) ^ (c - 1) / (n : ℝ) ^ ((c - 1) * (k - 2))) := by
      calc _ ≤ ∑ _s ∈ posComp n c,
              ((3 * Real.sqrt ((n : ℝ) * (k : ℝ))) ^ (c - 1) / (n : ℝ) ^ ((c - 1) * (k - 2))) :=
            Finset.sum_le_sum hterm_s
        _ = ((posComp n c).card : ℝ) *
              ((3 * Real.sqrt ((n : ℝ) * (k : ℝ))) ^ (c - 1) / (n : ℝ) ^ ((c - 1) * (k - 2))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (card_posComp_le (by omega) hcn) (by positivity)
    -- Combine with p^(c-1) / c! and simplify to R^(c-1) / (c! * (c-1)!)
    have hp_pow : (p : ℝ) ^ (c - 1) ≤ ((19 / 20 : ℝ) ^ k * (n : ℝ) ^ k) ^ (c - 1) := by
      have hrew : (19 * (n : ℝ) / 20) ^ k = (19 / 20 : ℝ) ^ k * (n : ℝ) ^ k := by
        rw [show 19 * (n : ℝ) / 20 = (19 / 20 : ℝ) * (n : ℝ) by ring, mul_pow]
      rw [← hrew]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hp_le (c - 1)
    have hR_eq : ((19 / 20 : ℝ) ^ k * (n : ℝ) ^ k) ^ (c - 1) *
        (n : ℝ) ^ (c - 1) * (3 * Real.sqrt ((n : ℝ) * (k : ℝ))) ^ (c - 1) /
        (n : ℝ) ^ ((c - 1) * (k - 2)) = R ^ (c - 1) := by
      have hfactor : ((19 / 20 : ℝ) ^ k * (n : ℝ) ^ k) ^ (c - 1) *
          (n : ℝ) ^ (c - 1) * (3 * Real.sqrt ((n : ℝ) * (k : ℝ))) ^ (c - 1) /
          (n : ℝ) ^ ((c - 1) * (k - 2)) =
          ((19 / 20 : ℝ) ^ k * (n : ℝ) ^ k * (n : ℝ) * (3 * Real.sqrt ((n : ℝ) * (k : ℝ))) /
            (n : ℝ) ^ (k - 2)) ^ (c - 1) := by
        calc ((19 / 20 : ℝ) ^ k * (n : ℝ) ^ k) ^ (c - 1) *
              (n : ℝ) ^ (c - 1) * (3 * Real.sqrt ((n : ℝ) * (k : ℝ))) ^ (c - 1) /
              (n : ℝ) ^ ((c - 1) * (k - 2))
            = (((19 / 20 : ℝ) ^ k * (n : ℝ) ^ k) * (n : ℝ) *
                (3 * Real.sqrt ((n : ℝ) * (k : ℝ)))) ^ (c - 1) /
              ((n : ℝ) ^ (k - 2)) ^ (c - 1) := by
              rw [← mul_pow, ← mul_pow, ← pow_mul, mul_comm (k - 2) (c - 1)]
          _ = _ := (div_pow _ _ _).symm
      rw [hfactor]
      congr 1
      have hbase : (n : ℝ) ^ k * (n : ℝ) * Real.sqrt ((n : ℝ) * (k : ℝ)) / (n : ℝ) ^ (k - 2) =
          (n : ℝ) ^ (7 / 2 : ℝ) * Real.sqrt (k : ℝ) := by
        have hnk : (n : ℝ) ^ k = (n : ℝ) ^ (k - 2) * (n : ℝ) ^ 2 := by
          rw [← pow_add, show k - 2 + 2 = k by omega]
        have hn_rpow : (n : ℝ) ^ (7 / 2 : ℝ) = (n : ℝ) ^ 3 * Real.sqrt (n : ℝ) := by
          rw [show (7 / 2 : ℝ) = ((3 : ℕ) : ℝ) + (1 / 2 : ℝ) by norm_num,
              Real.rpow_add hn_pos, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
        rw [hn_rpow, Real.sqrt_mul hn_pos.le, hnk]
        have hnk2_ne : (n : ℝ) ^ (k - 2) ≠ 0 := by positivity
        field_simp [hnk2_ne]
      dsimp [R]
      calc (19 / 20 : ℝ) ^ k * (n : ℝ) ^ k * (n : ℝ) * (3 * Real.sqrt ((n : ℝ) * (k : ℝ))) /
              (n : ℝ) ^ (k - 2)
          = 3 * ((n : ℝ) ^ k * (n : ℝ) * Real.sqrt ((n : ℝ) * (k : ℝ)) / (n : ℝ) ^ (k - 2)) *
              (19 / 20 : ℝ) ^ k := by ring
        _ = 3 * ((n : ℝ) ^ (7 / 2 : ℝ) * Real.sqrt (k : ℝ)) * (19 / 20 : ℝ) ^ k := by rw [hbase]
        _ = 3 * (n : ℝ) ^ (7 / 2 : ℝ) * Real.sqrt (k : ℝ) * (19 / 20 : ℝ) ^ k := by ring
    calc ((p : ℝ) ^ (c - 1) / (Nat.factorial c : ℝ)) * _
        ≤ ((p : ℝ) ^ (c - 1) / (Nat.factorial c : ℝ)) *
            (((n : ℝ) ^ (c - 1) / (Nat.factorial (c - 1) : ℝ)) *
              ((3 * Real.sqrt ((n : ℝ) * (k : ℝ))) ^ (c - 1) / (n : ℝ) ^ ((c - 1) * (k - 2)))) :=
          mul_le_mul_of_nonneg_left hsum_s (by positivity)
      _ ≤ (((19 / 20 : ℝ) ^ k * (n : ℝ) ^ k) ^ (c - 1) / (Nat.factorial c : ℝ)) *
            (((n : ℝ) ^ (c - 1) / (Nat.factorial (c - 1) : ℝ)) *
              ((3 * Real.sqrt ((n : ℝ) * (k : ℝ))) ^ (c - 1) / (n : ℝ) ^ ((c - 1) * (k - 2)))) := by
          gcongr
      _ = (((19 / 20 : ℝ) ^ k * (n : ℝ) ^ k) ^ (c - 1) *
            (n : ℝ) ^ (c - 1) * (3 * Real.sqrt ((n : ℝ) * (k : ℝ))) ^ (c - 1) /
            (n : ℝ) ^ ((c - 1) * (k - 2))) /
            ((Nat.factorial c : ℝ) * (Nat.factorial (c - 1) : ℝ)) := by ring
      _ = R ^ (c - 1) / ((Nat.factorial c : ℝ) * (Nat.factorial (c - 1) : ℝ)) := by rw [hR_eq]
  -- Step 2: Analytic upper bound on R: R ≤ (1/2) * exp(-(3/80)*(k - 120 ln n - 100)) ≤ 1/2
  have hR_le : R ≤ (1 / 2 : ℝ) * Real.exp (-(3 / 80 : ℝ) * ((k : ℝ) - 120 * Real.log (n : ℝ) - 100)) := by
    have h1920 : (19 / 20 : ℝ) ^ k ≤ Real.exp (-(k : ℝ) / 20) := by
      have h1 : (19 / 20 : ℝ) ≤ Real.exp (-(1 / 20 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 20 : ℝ))]
      calc (19 / 20 : ℝ) ^ k ≤ (Real.exp (-(1 / 20 : ℝ))) ^ k := pow_le_pow_left₀ (by norm_num) h1 k
        _ = Real.exp ((k : ℝ) * (-(1 / 20 : ℝ))) := (Real.exp_natCast_mul k _).symm
        _ = Real.exp (-(k : ℝ) / 20) := by congr 1; ring
    have hsqrtk : Real.sqrt (k : ℝ) ≤ 7 * Real.exp ((k : ℝ) / 80) := by
      have h1 : (k : ℝ) / 40 ≤ Real.exp ((k : ℝ) / 40) := by
        linarith [Real.add_one_le_exp ((k : ℝ) / 40)]
      have hsq : (k : ℝ) ≤ (7 * Real.exp ((k : ℝ) / 80)) ^ 2 := by
        have h2 : (7 * Real.exp ((k : ℝ) / 80)) ^ 2 = 49 * Real.exp ((k : ℝ) / 40) := by
          rw [mul_pow, ← Real.exp_natCast_mul]; norm_num; ring_nf
        rw [h2]; nlinarith [Real.exp_pos ((k : ℝ) / 40)]
      exact (Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩)
    have hR1 : R ≤ 21 * (n : ℝ) ^ (7 / 2 : ℝ) * Real.exp (-(3 / 80 : ℝ) * (k : ℝ)) := by
      calc R = 3 * (n : ℝ) ^ (7 / 2 : ℝ) * (Real.sqrt (k : ℝ) * (19 / 20 : ℝ) ^ k) := by dsimp [R]; ring
        _ ≤ 3 * (n : ℝ) ^ (7 / 2 : ℝ) * (7 * Real.exp ((k : ℝ) / 80) * Real.exp (-(k : ℝ) / 20)) := by
            gcongr
        _ = 21 * (n : ℝ) ^ (7 / 2 : ℝ) * Real.exp (-(3 / 80 : ℝ) * (k : ℝ)) := by
            rw [mul_assoc 7, ← Real.exp_add]
            have : (k : ℝ) / 80 + -(k : ℝ) / 20 = -(3 / 80 : ℝ) * (k : ℝ) := by ring
            rw [this]; ring
    have h42 : (42 : ℝ) < Real.exp (15 / 4 : ℝ) := by
      have he1 : (2.71828 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have he16 : (15 / 16 : ℝ) ≤ Real.exp (-(1 / 16 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 16 : ℝ))]
      have he4 : (Real.exp 1) ^ 4 * (Real.exp (-(1 / 16 : ℝ))) ^ 4 = Real.exp (15 / 4 : ℝ) := by
        rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
        congr 1; norm_num
      have hpow1 : (2.71828 : ℝ) ^ 4 < (Real.exp 1) ^ 4 :=
        pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
      have hpow2 : (15 / 16 : ℝ) ^ 4 ≤ (Real.exp (-(1 / 16 : ℝ))) ^ 4 :=
        pow_le_pow_left₀ (by norm_num) he16 4
      calc (42 : ℝ) < (2.71828 : ℝ) ^ 4 * (15 / 16 : ℝ) ^ 4 := by norm_num
        _ ≤ (Real.exp 1) ^ 4 * (Real.exp (-(1 / 16 : ℝ))) ^ 4 :=
            mul_le_mul hpow1.le hpow2 (by positivity) (by positivity)
        _ = Real.exp (15 / 4 : ℝ) := he4
    have h21_le : 21 * Real.exp (-(15 / 4 : ℝ)) ≤ 1 / 2 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      linarith
    have hn_cancel : (n : ℝ) ^ (7 / 2 : ℝ) * Real.exp (-(9 / 2 : ℝ) * Real.log (n : ℝ)) ≤ 1 := by
      rw [show -(9 / 2 : ℝ) * Real.log (n : ℝ) = Real.log (n : ℝ) * (-(9 / 2 : ℝ)) by ring,
          ← Real.rpow_def_of_pos hn_pos, ← Real.rpow_add hn_pos]
      rw [show (7 / 2 : ℝ) + -(9 / 2 : ℝ) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
      have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      exact inv_le_one_of_one_le₀ hn1R
    have hexp_split : Real.exp (-(3 / 80 : ℝ) * (k : ℝ)) =
        Real.exp (-(15 / 4 : ℝ)) * Real.exp (-(9 / 2 : ℝ) * Real.log (n : ℝ)) *
          Real.exp (-(3 / 80 : ℝ) * ((k : ℝ) - 120 * Real.log (n : ℝ) - 100)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    calc R ≤ 21 * (n : ℝ) ^ (7 / 2 : ℝ) * Real.exp (-(3 / 80 : ℝ) * (k : ℝ)) := hR1
      _ = (21 * Real.exp (-(15 / 4 : ℝ))) *
            ((n : ℝ) ^ (7 / 2 : ℝ) * Real.exp (-(9 / 2 : ℝ) * Real.log (n : ℝ))) *
            Real.exp (-(3 / 80 : ℝ) * ((k : ℝ) - 120 * Real.log (n : ℝ) - 100)) := by
          rw [hexp_split]; ring
      _ ≤ (1 / 2 : ℝ) * 1 *
            Real.exp (-(3 / 80 : ℝ) * ((k : ℝ) - 120 * Real.log (n : ℝ) - 100)) := by
          have hprod := mul_le_mul h21_le hn_cancel (by positivity) (by norm_num)
          exact mul_le_mul_of_nonneg_right hprod (Real.exp_nonneg _)
      _ = (1 / 2 : ℝ) * Real.exp (-(3 / 80 : ℝ) * ((k : ℝ) - 120 * Real.log (n : ℝ) - 100)) := by ring
  have hR_half : R ≤ 1 / 2 := by
    have hexp1 : Real.exp (-(3 / 80 : ℝ) * ((k : ℝ) - 120 * Real.log (n : ℝ) - 100)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    linarith
  -- Step 3: Geometric series bound ∑_{c=2}^n R^(c-1) / (c! * (c-1)!) ≤ R
  have hseries_le : ∑ c ∈ Finset.Icc 2 n, R ^ (c - 1) / ((Nat.factorial c : ℝ) * (Nat.factorial (c - 1) : ℝ)) ≤ R := by
    have hterm : ∀ c ∈ Finset.Icc 2 n,
        R ^ (c - 1) / ((Nat.factorial c : ℝ) * (Nat.factorial (c - 1) : ℝ)) ≤ (R / 2) * (1 / 2 : ℝ) ^ (c - 2) := by
      intro c hc
      have hc2 : 2 ≤ c := (Finset.mem_Icc.mp hc).1
      have hfac2 : (2 : ℝ) ≤ (Nat.factorial c : ℝ) * (Nat.factorial (c - 1) : ℝ) := by
        have h1 : 2 ≤ Nat.factorial c := by
          calc 2 = Nat.factorial 2 := by decide
            _ ≤ Nat.factorial c := Nat.factorial_le hc2
        have h2 : 1 ≤ (Nat.factorial (c - 1)) := Nat.factorial_pos _
        exact_mod_cast (show 2 ≤ Nat.factorial c * Nat.factorial (c - 1) by nlinarith)
      have hpow : R ^ (c - 1) ≤ R * (1 / 2 : ℝ) ^ (c - 2) := by
        have hce : c - 1 = 1 + (c - 2) := by omega
        rw [hce, pow_add, pow_one]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR_pos.le hR_half (c - 2)) hR_pos.le
      calc R ^ (c - 1) / ((Nat.factorial c : ℝ) * (Nat.factorial (c - 1) : ℝ))
          ≤ R ^ (c - 1) / 2 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hfac2
        _ ≤ (R * (1 / 2 : ℝ) ^ (c - 2)) / 2 := div_le_div_of_nonneg_right hpow (by norm_num)
        _ = (R / 2) * (1 / 2 : ℝ) ^ (c - 2) := by ring
    have hgeom : ∑ c ∈ Finset.Icc 2 n, (1 / 2 : ℝ) ^ (c - 2) ≤ 2 := by
      have hshift : ∑ c ∈ Finset.Icc 2 n, (1 / 2 : ℝ) ^ (c - 2) =
          ∑ j ∈ Finset.range (n - 1), (1 / 2 : ℝ) ^ j := by
        refine Finset.sum_bij (fun c _ => c - 2) ?_ ?_ ?_ ?_
        · intro c hc; exact Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hc; omega)
        · intro a ha b hb h; have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega
        · intro j hj
          refine ⟨j + 2, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩
        · intro _ _; rfl
      rw [hshift, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n - 1) := by positivity
      have hsimp : ((1 / 2 : ℝ) ^ (n - 1) - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ (n - 1) := by ring
      linarith
    calc ∑ c ∈ Finset.Icc 2 n, R ^ (c - 1) / ((Nat.factorial c : ℝ) * (Nat.factorial (c - 1) : ℝ))
        ≤ ∑ c ∈ Finset.Icc 2 n, (R / 2) * (1 / 2 : ℝ) ^ (c - 2) := Finset.sum_le_sum hterm
      _ = (R / 2) * ∑ c ∈ Finset.Icc 2 n, (1 / 2 : ℝ) ^ (c - 2) := (Finset.mul_sum _ _ _).symm
      _ ≤ (R / 2) * 2 := mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = R := by ring
  -- Step 4: Take square root!
  set tv := tvFin (pmfReal (ikosPermutedTuplePMF n k p hk1 y))
    (pmfReal (ikosShareTuplePMF (n * k) hN p (∑ i : Fin n, y i)))
  have htv_nn : 0 ≤ tv := tvFin_nonneg _ _
  have hsq_le : (2 * tv) ^ 2 ≤
      (1 / 2 : ℝ) * Real.exp (-(3 / 80 : ℝ) * ((k : ℝ) - 120 * Real.log (n : ℝ) - 100)) := by
    have : (2 * tv) ^ 2 = 4 * tv ^ 2 := by ring
    linarith
  have hsqrt := Real.sqrt_le_sqrt hsq_le
  rw [Real.sqrt_sq (by positivity), Real.sqrt_mul (by norm_num)] at hsqrt
  have hsqrt_half : Real.sqrt (1 / 2 : ℝ) = 1 / Real.sqrt 2 := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
  have hsqrt_exp : Real.sqrt (Real.exp (-(3 / 80 : ℝ) * ((k : ℝ) - 120 * Real.log (n : ℝ) - 100))) =
      Real.exp (-(3 / 160 : ℝ) * ((k : ℝ) - 120 * Real.log (n : ℝ) - 100)) := by
    rw [← Real.exp_half]
    congr 1; ring
  rw [hsqrt_half, hsqrt_exp] at hsqrt
  have hdiv2 : (1 / Real.sqrt 2 * Real.exp (-(3 / 160 : ℝ) * ((k : ℝ) - 120 * Real.log (n : ℝ) - 100))) / 2 =
      1 / (2 * Real.sqrt 2) * Real.exp (-(3 / 160 : ℝ) * ((k : ℝ) - 120 * Real.log (n : ℝ) - 100)) := by
    ring
  linarith

/-- Helper for `thm_4_part2_ikos_privacy_on_n` parameterized over an opaque modulus `p` with
`p ≤ (19 n / 20)^k`, avoiding unfolding `Nat.floor` during elaboration. -/
private theorem thm_4_part2_ikos_privacy_on_n_aux
    {n k p : ℕ} [NeZero p] (hn : 3 ≤ n) (hk100 : 100 ≤ k) {ε : ℝ} (hε : 0 < ε)
    (hn_eps : 4 / (Real.exp ε - 1) ≤ (n : ℝ))
    (hk_real : 120 * Real.log (n : ℝ) + 100 ≤ (k : ℝ))
    (hp_le : (p : ℝ) ≤ (19 * (n : ℝ) / 20) ^ k) :
    let cε : ℝ := (Real.exp ε - 1) / (2 * (Real.exp ε + 1))
    (ikosProtocol n k p (by omega)).IsShuffleDP ε
      (Real.exp (-(cε ^ 2) * (n : ℝ) / 2) +
        ((1 + Real.exp ε) / (2 * Real.sqrt 2)) *
          Real.exp (-(3 / 160 : ℝ) * ((k : ℝ) - 120 * Real.log (n : ℝ) - 100))) := by
  intro cε
  have hk1 : 1 ≤ k := by omega
  have hN : 1 ≤ n * k := Nat.mul_pos (by omega) hk1
  set η : ℝ := (1 / (2 * Real.sqrt 2)) *
    Real.exp (-(3 / 160 : ℝ) * ((k : ℝ) - 120 * Real.log (n : ℝ) - 100)) with hη_def
  have hη_nn : 0 ≤ η := by positivity
  -- Define the map from a flat (n*k)-tuple to the view ((), BoundedMultiset (ZMod p) (n * k))
  let flatToView : (Fin (n * k) → ZMod p) → Unit × BoundedMultiset (ZMod p) (n * k) :=
    fun w => ((), ⟨Multiset.ofList (List.ofFn w), by simp⟩)
  let userSum (X : Fin n → Bool) (d : Fin n → Bool) (i : Fin n) : ZMod p :=
    (if X i then 1 else 0) + (if d i then 1 else 0)
  -- Reference protocol Q(X): draw d ~ Unif(Bool^n), draw w ~ U_{∑ userSum X d}, emit flatToView w
  let fX (X : Fin n → Bool) : ℕ := (Finset.univ.filter (fun i : Fin n => X i = true)).card
  let idealTuplePMF (X : Fin n → Bool) : PMF (Fin (n * k) → ZMod p) :=
    (uniformFintypePMF (Fin n → Bool)).bind fun d =>
      ikosShareTuplePMF (n * k) hN p (∑ i : Fin n, userSum X d i)
  let permTupleMixPMF (X : Fin n → Bool) : PMF (Fin (n * k) → ZMod p) :=
    (uniformFintypePMF (Fin n → Bool)).bind fun d =>
      ikosPermutedTuplePMF n k p hk1 (userSum X d)
  let QView (X : Fin n → Bool) : PMF (Unit × BoundedMultiset (ZMod p) (n * k)) :=
    (idealTuplePMF X).map flatToView
  -- Step 1: (ikosProtocol n k p hk1).shuffleViewPMF X = (permTupleMixPMF X).map flatToView!
  have hperm_hist : ∀ (σ : Equiv.Perm (Fin (n * k))) (z : Fin n → Fin k → ZMod p),
      flatToView (permuteShares σ z) =
        ((), shuffleHist (fun i : Fin n => tupleToBoundedMultiset (z i))) := by
    intro σ z
    refine Prod.ext rfl (Subtype.ext ?_)
    change Multiset.ofList (List.ofFn (permuteShares σ z)) =
      ∑ i : Fin n, Multiset.ofList (List.ofFn (z i))
    have h1 : Multiset.ofList (List.ofFn (permuteShares σ z)) =
        (Finset.univ : Finset (Fin (n * k))).val.map (permuteShares σ z) := by
      have hl : List.ofFn (permuteShares σ z) = (List.finRange (n * k)).map (permuteShares σ z) := by
        apply List.ext_get <;> simp
      change (List.ofFn (permuteShares σ z) : Multiset (ZMod p)) =
        (List.finRange (n * k) : Multiset (Fin (n * k))).map (permuteShares σ z)
      rw [Multiset.map_coe, hl]
    ext a
    rw [h1, Multiset.count_map, Multiset.count_sum']
    have hrow : ∀ i : Fin n,
        Multiset.count a (Multiset.ofList (List.ofFn (z i))) =
          (Finset.univ.filter (fun j : Fin k => a = z i j)).card := by
      intro i
      have hl : List.ofFn (z i) = (List.finRange k).map (z i) := by
        apply List.ext_get <;> simp
      change Multiset.count a ((List.ofFn (z i) : List (ZMod p)) : Multiset (ZMod p)) = _
      rw [hl, ← Multiset.map_coe, Multiset.count_map]
      rfl
    simp_rw [hrow]
    change (Finset.univ.filter (fun t : Fin (n * k) => a = permuteShares σ z t)).card = _
    have hbi : (Finset.univ.filter (fun t : Fin (n * k) => a = permuteShares σ z t)).card =
        (Finset.univ.filter (fun idx : Fin n × Fin k => a = z idx.1 idx.2)).card := by
      refine Finset.card_bij (fun t _ => finProdFinEquiv.symm (σ.symm t)) ?_ ?_ ?_
      · intro t ht
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩
      · intro t₁ _ t₂ _ h; exact σ.symm.injective (finProdFinEquiv.symm.injective h)
      · intro idx hidx
        refine ⟨σ (finProdFinEquiv idx), ?_, by simp⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [permuteShares] using (Finset.mem_filter.mp hidx).2⟩
    rw [hbi]
    simp only [Finset.card_filter, Fintype.sum_prod_type]
  have hP_eq_map : ∀ X : Fin n → Bool,
      (ikosProtocol n k p hk1).shuffleViewPMF X = (permTupleMixPMF X).map flatToView := by
    intro X
    -- Both equal (jointPMF unifBool (fun d => pmfPi (ikosShareTuplePMF ...))).map (fun dz => ((), shuffleHist ...))
    have hRHS : (permTupleMixPMF X).map flatToView =
        (uniformFintypePMF (Fin n → Bool)).bind fun d =>
          (pmfPi (fun i => ikosShareTuplePMF k hk1 p (userSum X d i))).map
            (fun z => ((), shuffleHist (fun i : Fin n => tupleToBoundedMultiset (z i)))) := by
      unfold permTupleMixPMF
      rw [PMF.map_bind]
      congr 1
      funext d
      unfold ikosPermutedTuplePMF jointPMF
      rw [PMF.map_comp, PMF.map_bind]
      have hconst_σ : ∀ σ : Equiv.Perm (Fin (n * k)),
          PMF.map (flatToView ∘ fun σz : Equiv.Perm (Fin (n * k)) × (Fin n → Fin k → ZMod p) =>
            permuteShares σz.1 σz.2)
            ((pmfPi (fun i => ikosShareTuplePMF k hk1 p (userSum X d i))).map (fun z => (σ, z))) =
          (pmfPi (fun i => ikosShareTuplePMF k hk1 p (userSum X d i))).map
            (fun z => ((), shuffleHist (fun i : Fin n => tupleToBoundedMultiset (z i)))) := by
        intro σ
        rw [PMF.map_comp]
        congr 1
        funext z
        exact hperm_hist σ z
      simp_rw [hconst_σ, PMF.bind_const]
    rw [hRHS]
    ext ⟨u, h⟩
    have hu : u = () := Subsingleton.elim u ()
    subst hu
    simp only [ShuffleProtocol.shuffleViewPMF, ShuffleProtocol.rawJointPMF, ikosProtocol,
      PMF.map_apply, PMF.bind_apply, tsum_fintype, Fintype.sum_prod_type, jointPMF_apply,
      pmfPi_apply, PMF.pure_apply, Fintype.sum_unique, ↓reduceIte, one_mul, Prod.mk.injEq, true_and]
    trans (∑ Y : Fin n → BoundedMultiset (ZMod p) k,
        (if h = shuffleHist Y then 1 else 0) *
          ∏ i : Fin n, ∑ d : Bool, uniformFintypePMF Bool d *
            ∑ z : Fin k → ZMod p, if Y i = tupleToBoundedMultiset z
              then ikosShareTuplePMF k hk1 p ((if X i then 1 else 0) + (if d then 1 else 0)) z
              else 0)
    · refine Finset.sum_congr rfl fun Y _ => ?_
      split_ifs with hh
      · rw [one_mul]
        refine Finset.prod_congr rfl fun i _ => ?_
        simp only [ikosUserRand, PMF.bind_apply, PMF.map_apply, tsum_fintype]
        refine Finset.sum_congr rfl fun d _ => congrArg _ (Finset.sum_congr rfl fun z _ => ?_)
        split_ifs <;> rfl
      · rw [zero_mul]
    have hprod_d : ∀ Y : Fin n → BoundedMultiset (ZMod p) k,
        (∏ i : Fin n, ∑ d : Bool, uniformFintypePMF Bool d *
          ∑ z : Fin k → ZMod p, if Y i = tupleToBoundedMultiset z
            then ikosShareTuplePMF k hk1 p ((if X i then 1 else 0) + (if d then 1 else 0)) z
            else 0) =
        ∑ d : Fin n → Bool, uniformFintypePMF (Fin n → Bool) d *
          ∑ z : Fin n → Fin k → ZMod p,
            (if Y = fun i => tupleToBoundedMultiset (z i) then 1 else 0) *
              ∏ i : Fin n, ikosShareTuplePMF k hk1 p (userSum X d i) (z i) := by
      intro Y
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.prod_mul_distrib]
      have hunif : (∏ i : Fin n, uniformFintypePMF Bool (d i)) =
          uniformFintypePMF (Fin n → Bool) d := by
        change (∏ _i : Fin n, ENNReal.ofReal (1 / (Fintype.card Bool : ℝ))) =
          ENNReal.ofReal (1 / (Fintype.card (Fin n → Bool) : ℝ))
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← ENNReal.ofReal_pow (by positivity)]
        simp
      rw [hunif]
      congr 1
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hY : Y = fun i => tupleToBoundedMultiset (z i)
      · rw [ite_eq_left_iff.mpr fun h => absurd hY h, one_mul]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hi : Y i = tupleToBoundedMultiset (z i) := congrFun hY i
        rw [ite_eq_left_iff.mpr fun h => absurd hi h]
      · rw [ite_eq_right_iff.mpr fun h => absurd h hY, zero_mul]
        have hex : ∃ i, Y i ≠ tupleToBoundedMultiset (z i) := by
          by_contra hall; push Not at hall; exact hY (funext hall)
        obtain ⟨i, hi⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right_iff.mpr fun h => absurd h hi)
    simp_rw [hprod_d]
    rw [Finset.sum_congr rfl fun Y _ => Finset.mul_sum _ _ _]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    have h1 : ∀ Y : Fin n → BoundedMultiset (ZMod p) k,
        (if h = shuffleHist Y then 1 else 0) * (uniformFintypePMF (Fin n → Bool) d *
          ∑ z : Fin n → Fin k → ZMod p,
            (if Y = fun i => tupleToBoundedMultiset (z i) then 1 else 0) *
              ∏ i : Fin n, ikosShareTuplePMF k hk1 p (userSum X d i) (z i)) =
        uniformFintypePMF (Fin n → Bool) d *
          ∑ z : Fin n → Fin k → ZMod p,
            if Y = fun i => tupleToBoundedMultiset (z i) then
              (if h = shuffleHist Y then ∏ i : Fin n, ikosShareTuplePMF k hk1 p (userSum X d i) (z i) else 0)
            else 0 := by
      intro Y
      rw [mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hY : Y = fun i => tupleToBoundedMultiset (z i) <;>
        by_cases hh : h = shuffleHist Y <;> simp [hY, hh]
    simp_rw [h1, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_ite_eq' Finset.univ (fun i => tupleToBoundedMultiset (z i))]
    simp only [Finset.mem_univ, ↓reduceIte]
  -- Step 2: TV bound between (ikosProtocol n k p hk1).shuffleViewPMF X and QView X is ≤ η
  have htv_X : ∀ X : Fin n → Bool,
      tvFin (pmfReal ((ikosProtocol n k p hk1).shuffleViewPMF X)) (pmfReal (QView X)) ≤ η := by
    intro X
    rw [hP_eq_map X]
    have hmap_le : tvFin (pmfReal ((permTupleMixPMF X).map flatToView)) (pmfReal (QView X)) ≤
        tvFin (pmfReal (permTupleMixPMF X)) (pmfReal (idealTuplePMF X)) := by
      have hreal_map : ∀ (P : PMF (Fin (n * k) → ZMod p)) (v : Unit × BoundedMultiset (ZMod p) (n * k)),
          pmfReal (P.map flatToView) v =
            ∑ w : Fin (n * k) → ZMod p, if flatToView w = v then pmfReal P w else 0 := by
        intro P v
        unfold pmfReal
        rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun _ _ => by
          split_ifs <;> [exact PMF.apply_ne_top _ _; simp])]
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases h : flatToView w = v
        · rw [h]; simp only [↓reduceIte]
        · simp only [h, Ne.symm h, ↓reduceIte, ENNReal.toReal_zero]
      have h1 : pmfReal ((permTupleMixPMF X).map flatToView) =
          fun v => ∑ w : Fin (n * k) → ZMod p, if flatToView w = v then pmfReal (permTupleMixPMF X) w else 0 :=
        funext (hreal_map _)
      have h2 : pmfReal (QView X) =
          fun v => ∑ w : Fin (n * k) → ZMod p, if flatToView w = v then pmfReal (idealTuplePMF X) w else 0 :=
        funext (hreal_map _)
      rw [h1, h2]
      exact tvFin_map_le (pmfReal (permTupleMixPMF X)) (pmfReal (idealTuplePMF X)) flatToView
    have hmix_le : tvFin (pmfReal (permTupleMixPMF X)) (pmfReal (idealTuplePMF X)) ≤ η := by
      have hbind_real : ∀ (K : (Fin n → Bool) → PMF (Fin (n * k) → ZMod p)) (w : Fin (n * k) → ZMod p),
          pmfReal ((uniformFintypePMF (Fin n → Bool)).bind K) w =
            ∑ d : Fin n → Bool, pmfReal (uniformFintypePMF (Fin n → Bool)) d * pmfReal (K d) w := by
        intro K w
        unfold pmfReal
        rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun _ _ =>
          ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
        refine Finset.sum_congr rfl fun d _ => ENNReal.toReal_mul
      have h1 : pmfReal (permTupleMixPMF X) = fun w =>
          ∑ d : Fin n → Bool, pmfReal (uniformFintypePMF (Fin n → Bool)) d *
            pmfReal (ikosPermutedTuplePMF n k p hk1 (userSum X d)) w :=
        funext (hbind_real _)
      have h2 : pmfReal (idealTuplePMF X) = fun w =>
          ∑ d : Fin n → Bool, pmfReal (uniformFintypePMF (Fin n → Bool)) d *
            pmfReal (ikosShareTuplePMF (n * k) hN p (∑ i : Fin n, userSum X d i)) w :=
        funext (hbind_real _)
      rw [h1, h2]
      have hper_d : ∀ d : Fin n → Bool,
          tvFin (pmfReal (ikosPermutedTuplePMF n k p hk1 (userSum X d)))
            (pmfReal (ikosShareTuplePMF (n * k) hN p (∑ i : Fin n, userSum X d i))) ≤ η := by
        intro d
        exact ikos_analytic_tv_bound hn hk100 hk_real hp_le (userSum X d)
      calc _ ≤ ∑ d : Fin n → Bool, pmfReal (uniformFintypePMF (Fin n → Bool)) d *
              tvFin (pmfReal (ikosPermutedTuplePMF n k p hk1 (userSum X d)))
                (pmfReal (ikosShareTuplePMF (n * k) hN p (∑ i : Fin n, userSum X d i))) :=
            tvFin_mix_le
              (fun d => pmfReal (uniformFintypePMF (Fin n → Bool)) d)
              (fun d => pmfReal_nonneg _ _)
              (fun d => pmfReal (ikosPermutedTuplePMF n k p hk1 (userSum X d)))
              (fun d => pmfReal (ikosShareTuplePMF (n * k) hN p (∑ i : Fin n, userSum X d i)))
        _ ≤ ∑ d : Fin n → Bool, pmfReal (uniformFintypePMF (Fin n → Bool)) d * η :=
            Finset.sum_le_sum fun d _ =>
              mul_le_mul_of_nonneg_left (hper_d d) (pmfReal_nonneg _ _)
        _ = (∑ d : Fin n → Bool, pmfReal (uniformFintypePMF (Fin n → Bool)) d) * η :=
            (Finset.sum_mul _ _ _).symm
        _ = η := by rw [pmfReal_sum_one, one_mul]
    exact hmap_le.trans hmix_le
  -- Step 3: QView X is a randomized post-processing of fX X + Bin(n, 1/2), hence satisfies
  -- ProbApproxDP _ HammingAdj ε (exp(-cε^2 * n / 2))!
  have hQ_dp :
      letI : MeasurableSpace (Unit × BoundedMultiset (ZMod p) (n * k)) := ⊤
      ProbApproxDP (fun X => (QView X).toMeasure) HammingAdj ε
        (Real.exp (-(cε ^ 2) * (n : ℝ) / 2)) := by
    let _ : MeasurableSpace (Unit × BoundedMultiset (ZMod p) (n * k)) := ⊤
    have _ : DiscreteMeasurableSpace (Unit × BoundedMultiset (ZMod p) (n * k)) := ⟨fun _ => trivial⟩
    have hsens : ∀ X₁ X₂ : Fin n → Bool, HammingAdj X₁ X₂ →
        fX X₁ ≤ fX X₂ + 1 ∧ fX X₂ ≤ fX X₁ + 1 := by
      have hone : ∀ X₁ X₂ : Fin n → Bool, HammingAdj X₁ X₂ → fX X₁ ≤ fX X₂ + 1 := by
        intro X₁ X₂ hadj
        have hsub : Finset.univ.filter (fun i => X₁ i = true) ⊆
            Finset.univ.filter (fun i => X₂ i = true) ∪
              Finset.univ.filter (fun i => X₁ i ≠ X₂ i) := by
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
          by_cases h : X₂ i = true
          · exact Or.inl h
          · exact Or.inr (by rw [hi]; exact Ne.symm h)
        calc fX X₁ ≤ (Finset.univ.filter (fun i => X₂ i = true) ∪
                Finset.univ.filter (fun i => X₁ i ≠ X₂ i)).card := Finset.card_le_card hsub
          _ ≤ (Finset.univ.filter (fun i => X₂ i = true)).card +
                (Finset.univ.filter (fun i => X₁ i ≠ X₂ i)).card := Finset.card_union_le _ _
          _ ≤ fX X₂ + 1 := Nat.add_le_add_left hadj _
      exact fun X₁ X₂ hadj => ⟨hone X₁ X₂ hadj, hone X₂ X₁ (by
        unfold HammingAdj HammingDist at hadj ⊢
        rwa [hammingDist_comm])⟩
    have hbin := binomial_half_approxDP fX hsens hε hn_eps
    -- Express QView X as (binHalfPMF n).map (fun r => fX X + r.1) >>= K!
    let K : ℕ → PMF (Unit × BoundedMultiset (ZMod p) (n * k)) := fun s =>
      (ikosShareTuplePMF (n * k) hN p (s : ZMod p)).map flatToView
    have hQ_bind : ∀ X : Fin n → Bool,
        QView X = ((binHalfPMF n).map (fun r => fX X + r.1)).bind K := by
      intro X
      unfold QView idealTuplePMF binHalfPMF
      rw [PMF.map_bind, PMF.bind_map, PMF.bind_map]
      congr 1
      funext d
      simp only [Function.comp_apply, K]
      congr 2
      -- Show ∑ i : Fin n, userSum X d i = ((fX X + (boolCountFin d).1 : ℕ) : ZMod p)
      unfold userSum fX boolCountFin
      rw [Finset.sum_add_distrib, Nat.cast_add]
      congr 1
      · rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun i _ => by cases X i <;> simp
      · change (∑ i : Fin n, if d i = true then (1 : ZMod p) else 0) =
          ((Finset.univ.filter (fun i : Fin n => d i = true)).card : ZMod p)
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun i _ => by cases d i <;> simp
    -- Post-processing of ProbApproxDP along a discrete Markov kernel K!
    refine ⟨fun X => PMF.toMeasure.isProbabilityMeasure _, hε.le, (Real.exp_pos _).le, ?_⟩
    intro X₁ X₂ hadj E _
    classical
    -- Write (QView X).toMeasure E = ∑ s ∈ range (2 * n + 1), (M_bin X {s}) * (K s).toMeasure E
    -- Wait: simpler! Use Measure.bind_apply directly via DPTheory.ApproxDP.postprocess_bind!
    let S_meas (X : Fin n → Bool) : Measure ℕ := ((binHalfPMF n).map (fun r => fX X + r.1)).toMeasure
    have hK_map : ∀ s : ℕ, K s = (uniformFintypePMF (Fin (n * k - 1) → ZMod p)).map
        (fun r => flatToView (ikosShares (n * k) hN p (s : ZMod p) r)) := fun s => by
      unfold K ikosShareTuplePMF
      rw [PMF.map_comp]
      rfl
    have hQ_avg : ∀ X : Fin n → Bool, (QView X).toMeasure E =
        ∑ r : Fin (n * k - 1) → ZMod p,
          uniformFintypePMF (Fin (n * k - 1) → ZMod p) r *
            S_meas X { s : ℕ | flatToView (ikosShares (n * k) hN p (s : ZMod p) r) ∈ E } := by
      intro X
      rw [hQ_bind X, PMF.toMeasure_apply_fintype _ E]
      have hS_eval : ∀ (T : Set ℕ),
          S_meas X T = ∑ b : Fin (n + 1), if fX X + b.1 ∈ T then binHalfPMF n b else 0 := by
        intro T
        unfold S_meas
        rw [DPTheory.pmf_map_toMeasure, Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete,
            PMF.toMeasure_apply_fintype]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hb : fX X + b.1 ∈ T <;> simp [hb]
      simp_rw [hS_eval, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hLHS_bind : ∑ v : Unit × BoundedMultiset (ZMod p) (n * k),
          E.indicator (fun a => (((binHalfPMF n).map (fun r => fX X + r.1)).bind K) a) v =
          ∑ b : Fin (n + 1), binHalfPMF n b *
            ∑ r : Fin (n * k - 1) → ZMod p,
              if flatToView (ikosShares (n * k) hN p ((fX X + b.1 : ℕ) : ZMod p) r) ∈ E
              then uniformFintypePMF (Fin (n * k - 1) → ZMod p) r else 0 := by
        have hstep1 : ∀ v : Unit × BoundedMultiset (ZMod p) (n * k),
            (((binHalfPMF n).map (fun r => fX X + r.1)).bind K) v =
              ∑ b : Fin (n + 1), binHalfPMF n b * K (fX X + b.1) v := by
          intro v
          rw [PMF.bind_map, PMF.bind_apply, tsum_fintype]
          rfl
        have hstep2 : ∀ s : ℕ,
            ∑ v : Unit × BoundedMultiset (ZMod p) (n * k), E.indicator (fun a => K s a) v =
              ∑ r : Fin (n * k - 1) → ZMod p,
                if flatToView (ikosShares (n * k) hN p (s : ZMod p) r) ∈ E
                then uniformFintypePMF (Fin (n * k - 1) → ZMod p) r else 0 := by
          intro s
          rw [hK_map s]
          have h1 : ∑ v : Unit × BoundedMultiset (ZMod p) (n * k),
              E.indicator (fun a => ((uniformFintypePMF (Fin (n * k - 1) → ZMod p)).map
                (fun r => flatToView (ikosShares (n * k) hN p (s : ZMod p) r))) a) v =
              (((uniformFintypePMF (Fin (n * k - 1) → ZMod p)).map
                (fun r => flatToView (ikosShares (n * k) hN p (s : ZMod p) r))).toMeasure E) :=
            (PMF.toMeasure_apply_fintype _ E).symm
          rw [h1, DPTheory.pmf_map_toMeasure, Measure.map_apply (by fun_prop) MeasurableSet.of_discrete,
              PMF.toMeasure_apply_fintype]
          refine Finset.sum_congr rfl fun r _ => ?_
          by_cases hr : flatToView (ikosShares (n * k) hN p (s : ZMod p) r) ∈ E <;> simp [hr]
        simp_rw [hstep1]
        have hind : ∀ v : Unit × BoundedMultiset (ZMod p) (n * k),
            E.indicator (fun a => ∑ b : Fin (n + 1), binHalfPMF n b * K (fX X + b.1) a) v =
              ∑ b : Fin (n + 1), binHalfPMF n b * E.indicator (fun a => K (fX X + b.1) a) v := by
          intro v
          by_cases hv : v ∈ E <;> simp [hv]
        simp_rw [hind]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← Finset.mul_sum, hstep2]
      rw [hLHS_bind]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp [mul_comm]
    -- Apply hbin.2.2.2 to each r and sum over r!
    rw [hQ_avg X₁, hQ_avg X₂]
    have hsum_unif : ∑ r : Fin (n * k - 1) → ZMod p,
        uniformFintypePMF (Fin (n * k - 1) → ZMod p) r = 1 := by
      simpa [tsum_fintype] using (uniformFintypePMF (Fin (n * k - 1) → ZMod p)).tsum_coe
    calc ∑ r : Fin (n * k - 1) → ZMod p,
            uniformFintypePMF (Fin (n * k - 1) → ZMod p) r *
              S_meas X₁ { s : ℕ | flatToView (ikosShares (n * k) hN p (s : ZMod p) r) ∈ E }
        ≤ ∑ r : Fin (n * k - 1) → ZMod p,
            uniformFintypePMF (Fin (n * k - 1) → ZMod p) r *
              (ENNReal.ofReal (Real.exp ε) *
                S_meas X₂ { s : ℕ | flatToView (ikosShares (n * k) hN p (s : ZMod p) r) ∈ E } +
                ENNReal.ofReal (Real.exp (-(cε ^ 2) * (n : ℝ) / 2))) :=
          Finset.sum_le_sum fun r _ => by
            gcongr
            exact hbin.2.2.2 X₁ X₂ hadj _ MeasurableSet.of_discrete
      _ = ENNReal.ofReal (Real.exp ε) *
            (∑ r : Fin (n * k - 1) → ZMod p,
              uniformFintypePMF (Fin (n * k - 1) → ZMod p) r *
                S_meas X₂ { s : ℕ | flatToView (ikosShares (n * k) hN p (s : ZMod p) r) ∈ E }) +
            ENNReal.ofReal (Real.exp (-(cε ^ 2) * (n : ℝ) / 2)) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_unif, one_mul,
            Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun r _ => by ring
  -- Step 4: Transfer ProbApproxDP from QView to (ikosProtocol n k p hk1).shuffleViewPMF via TV triangle!
  let _ : MeasurableSpace (Unit × BoundedMultiset (ZMod p) (n * k)) := ⊤
  have _ : DiscreteMeasurableSpace (Unit × BoundedMultiset (ZMod p) (n * k)) := ⟨fun _ => trivial⟩
  have hfinal := probApproxDP_of_tvFin_close (Real.exp_pos _).le hη_nn hQ_dp htv_X
  have hdelta_eq : Real.exp (-(cε ^ 2) * (n : ℝ) / 2) + (1 + Real.exp ε) * η =
      Real.exp (-(cε ^ 2) * (n : ℝ) / 2) +
        ((1 + Real.exp ε) / (2 * Real.sqrt 2)) *
          Real.exp (-(3 / 160 : ℝ) * ((k : ℝ) - 120 * Real.log (n : ℝ) - 100)) := by
    rw [hη_def]; ring
  rw [ShuffleProtocol.IsShuffleDP, ← hdelta_eq]
  exact hfinal

/-- **Theorem 4(2) Privacy Side (`thm:barriers`)**:
For `n ≥ 3`, `ε > 0` with `n ≥ 4 / (exp ε - 1)`, `k ≥ 120 ln n + 100`, and
`p = ⌊(19 n / 20)^k⌋`, the full `n`-user symmetric, i.i.d., private-coin `k`-message IKOS
protocol `ikosProtocol n k p` satisfies `IsShuffleDP` with:
`δ = exp(-c_ε^2 * n / 2) + ((1 + exp ε) / (2 √2)) * exp(-(3 / 160) * (k - 120 ln n - 100))`,
where `c_ε = (exp ε - 1) / (2 * (exp ε + 1))`. -/
theorem thm_4_part2_ikos_privacy_on_n
    {n k : ℕ} (hn : 3 ≤ n) {ε : ℝ} (hε : 0 < ε)
    (hn_eps : 4 / (Real.exp ε - 1) ≤ (n : ℝ))
    (hk_real : 120 * Real.log (n : ℝ) + 100 ≤ (k : ℝ)) :
    let p := Nat.floor ((19 * (n : ℝ) / 20) ^ k)
    haveI : NeZero p := ⟨by
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      have hk100 : 100 ≤ k := by exact_mod_cast (show (100 : ℝ) ≤ (k : ℝ) by linarith)
      have := (ikos_p_bounds hn hk100).1; omega⟩
    let cε : ℝ := (Real.exp ε - 1) / (2 * (Real.exp ε + 1))
    (ikosProtocol n k p (by
        have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
        have hk100 : 100 ≤ k := by exact_mod_cast (show (100 : ℝ) ≤ (k : ℝ) by linarith)
        omega)).IsShuffleDP ε
      (Real.exp (-(cε ^ 2) * (n : ℝ) / 2) +
        ((1 + Real.exp ε) / (2 * Real.sqrt 2)) *
          Real.exp (-(3 / 160 : ℝ) * ((k : ℝ) - 120 * Real.log (n : ℝ) - 100))) := by
  intro p cε
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hk100 : 100 ≤ k := by exact_mod_cast (show (100 : ℝ) ≤ (k : ℝ) by linarith)
  have _ : NeZero p := ⟨by have := (ikos_p_bounds hn hk100).1; omega⟩
  exact thm_4_part2_ikos_privacy_on_n_aux hn hk100 hε hn_eps hk_real (ikos_p_bounds hn hk100).2.2

end Barriers

/-!
## Section 7: Non-Vacuity Witnesses & Negative Controls

We verify concrete satisfiability (non-vacuity) of the privacy definition and headline theorems:
1. Anti-vacuity (`zero_measure_not_probApproxDP`) and pure-DP protocol witnesses
   (`witness_const_shuffleProtocol_isShuffleDP`, `witness_rr_1msg_shuffleProtocol_isShuffleDP`,
   `witness_qaryRR_shuffleProtocol_isShuffleDP`).
2. Direct instantiations of the utility and privacy hypotheses of:
   - `thm_1_biased_vector_mean_mse` (`witness_thm1_hypotheses_satisfiable`),
   - `cor_1_optimal_message_bound_pop_no_delta` (`witness_cor1_pop_no_delta_hypotheses_satisfiable`),
   - `thm_2_attribute_selection_dist` (`witness_thm2_selection_dist_hypotheses_satisfiable`),
   - `thm_3_parity_learning` (`witness_thm3_parity_hypotheses_satisfiable`),
   - `thm_4_part2_ikos_failure_on_n_div_3` (`witness_ikos_failure_n3_k100`), and
   - `thm_4_part2_ikos_privacy_on_n` together with `thm_4_part2_ikos_failure_on_n_div_3`
     simultaneously (`witness_ikos_simultaneous_gap`).
3. Negative controls: dropping noise breaks `IsShuffleDP ε δ` for every `δ < 1`
   (`negcontrol_noiseless_identity_not_shuffleDP`), while setting `δ = 1` allows a noiseless
   `(0, 1)`-shuffle DP protocol (`negcontrol_delta_one_allows_noiseless_exact_mean`) with an
   explicit exact empirical-mean decoder achieving `empMSE = 0` in the positive simplified
   `n ≥ 160, d ≥ 400 L` regime (`negcontrol_delta_one_violates_emp_mse_bound`), showing that
   some restriction `δ < 1` is necessary for the empirical MSE lower bound (without claiming
   sharpness of the constant `1 / (8 n)`).
-/

section NonVacuityAndNegativeControls

/-- **Zero-Measure Anti-Vacuity Check**:
the zero measure on `Unit` satisfies bare `DPTheory.ApproxDP` for EVERY `ε, δ : ℝ`
(including negative parameters!), yet FAILS probability-guarded `DPTheory.ProbApproxDP`
(which `ShuffleProtocol.IsShuffleDP` requires). -/
theorem zero_measure_not_probApproxDP (ε δ : ℝ) :
    letI : MeasurableSpace Unit := ⊤
    let M : (Fin 2 → Bool) → Measure Unit := fun _ => 0
    DPTheory.ApproxDP M DPTheory.HammingAdj ε δ ∧
      ¬ DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ := by
  let _ : MeasurableSpace Unit := ⊤
  refine ⟨?_, ?_⟩
  · intro _ _ _ _ _
    simp
  · intro hprob
    have h1 := (hprob.1 (fun _ => false)).measure_univ
    simp at h1

/-- Trivial constant shuffle protocol: every user ignores their input and sends the empty
multiset `0 : BoundedMultiset Unit k`. -/
noncomputable def constShuffleProtocol (X : Type*) (n k : ℕ) : ShuffleProtocol X Unit Unit n k where
  publicCoin := PMF.pure ()
  randomizer := fun _ _ _ => PMF.pure ⟨0, Nat.zero_le k⟩

/-- **Non-Vacuity Witness 1**: `constShuffleProtocol X n k` satisfies `IsShuffleDP ε δ`
for EVERY `ε ≥ 0` and `δ ≥ 0` (in particular `(0, 0)`-shuffle DP). -/
theorem witness_const_shuffleProtocol_isShuffleDP (X : Type*) [DecidableEq X] (n k : ℕ)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    (constShuffleProtocol X n k).IsShuffleDP ε δ := by
  let _ : MeasurableSpace (Unit × BoundedMultiset Unit (n * k)) := ⊤
  refine ⟨fun D => PMF.toMeasure.isProbabilityMeasure _, hε, hδ, ?_⟩
  intro D₁ D₂ _ E _
  dsimp only
  have heq : (constShuffleProtocol X n k).shuffleViewPMF D₁ =
      (constShuffleProtocol X n k).shuffleViewPMF D₂ := rfl
  rw [heq]
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp ε) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hε)
  calc ((constShuffleProtocol X n k).shuffleViewPMF D₂).toMeasure E
      = 1 * ((constShuffleProtocol X n k).shuffleViewPMF D₂).toMeasure E := (one_mul _).symm
    _ ≤ ENNReal.ofReal (Real.exp ε) * ((constShuffleProtocol X n k).shuffleViewPMF D₂).toMeasure E := by
        gcongr
    _ ≤ _ := le_self_add

/-- **Non-Vacuity Witness 2 (Main Theorem 1 Hypotheses Jointly Satisfiable)**:
at `n = 2, k = 1, d = 1, ε = 1, δ = 1/16` (satisfying the audited `δ ≤ 1 / (8 n)` bound),
`constShuffleProtocol (Fin 1 → Bool) 2 1` satisfies every hypothesis of
`thm_1_biased_vector_mean_mse` and yields its exact positive MSE lower bound. -/
theorem witness_thm1_hypotheses_satisfiable :
    ∃ (P : ShuffleProtocol (Fin 1 → Bool) Unit Unit 2 1),
      P.IsShuffleDP 1 (1 / 16) ∧
      ∀ (est : Unit → BoundedMultiset Unit (2 * 1) → Unit → Fin 1 → ℝ),
        ∃ γ : ℝ, 0 < γ ∧ γ < 1 / 2 ∧ ∃ θ : Fin 1 → Bool,
          let L : ℝ := 1 + Real.log (Real.exp 1 * 2)
          min (1 / 32 : ℝ) (1 / (512 * 2 * L)) ≤ popMSE P (PMF.pure ()) est γ θ := by
  refine ⟨constShuffleProtocol (Fin 1 → Bool) 2 1,
    witness_const_shuffleProtocol_isShuffleDP _ 2 1 (by norm_num) (by norm_num), ?_⟩
  intro est
  obtain ⟨γ, hγ0, hγ1, θ, hmse⟩ :=
    thm_1_biased_vector_mean_mse (n := 2) (d := 1) (k := 1)
      (by omega) (by omega) (by omega)
      (constShuffleProtocol (Fin 1 → Bool) 2 1) (PMF.pure ()) est
      (ε := 1) (δ := 1 / 16)
      (witness_const_shuffleProtocol_isShuffleDP _ 2 1 (by norm_num) (by norm_num))
      (by norm_num)
  exact ⟨γ, hγ0, hγ1, θ, by simpa using hmse⟩

/-- Concrete non-trivial 1-message binary randomized-response shuffle protocol built on
`DPTheory.rrBoolPMF ε`. -/
noncomputable def rrOneMsgShuffleProtocol (n : ℕ) (ε : ℝ) : ShuffleProtocol Bool Unit Bool n 1 where
  publicCoin := PMF.pure ()
  randomizer := fun _ _ x => (DPTheory.rrBoolPMF ε x).map (fun b => ⟨({b} : Multiset Bool), by simp⟩)

/-- **Non-Vacuity Witness 3 (Genuine Input-Dependent Shuffle Protocol)**:
for every `n : ℕ` and `ε ≥ 0`, `rrOneMsgShuffleProtocol n ε` satisfies `IsShuffleDP ε 0`,
proved directly from `DPTheory.rrBoolPMF_pureDP` and `DPTheory.ApproxDP.postprocess_map`. -/
theorem witness_rr_1msg_shuffleProtocol_isShuffleDP (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    (rrOneMsgShuffleProtocol n ε).IsShuffleDP ε 0 := by
  let _ : MeasurableSpace (Unit × BoundedMultiset Bool (n * 1)) := ⊤
  have _ : DiscreteMeasurableSpace (Unit × BoundedMultiset Bool (n * 1)) := ⟨fun _ => trivial⟩
  let _ : MeasurableSpace (Unit × (Fin n → BoundedMultiset Bool 1)) := ⊤
  have _ : DiscreteMeasurableSpace (Unit × (Fin n → BoundedMultiset Bool 1)) := ⟨fun _ => trivial⟩
  refine ⟨fun D => PMF.toMeasure.isProbabilityMeasure _, hε, le_rfl, ?_⟩
  -- First prove PureDP (hence (ε, 0)-ApproxDP) on rawJointPMF, then postprocess via shuffleHist!
  have hraw : DPTheory.ApproxDP (fun D => ((rrOneMsgShuffleProtocol n ε).rawJointPMF D).toMeasure)
      DPTheory.HammingAdj ε 0 := by
    have hrr := (DPTheory.pureDP_pmf_iff (Adj := fun _ _ : Bool => True)).mp
      (DPTheory.rrBoolPMF_pureDP (Adj := fun _ _ : Bool => True) hε)
    have hpt : ∀ (D₁ D₂ : Fin n → Bool), HammingAdj D₁ D₂ →
        ∀ p : Unit × (Fin n → BoundedMultiset Bool 1),
          (rrOneMsgShuffleProtocol n ε).rawJointPMF D₁ p ≤
            ENNReal.ofReal (Real.exp ε) * (rrOneMsgShuffleProtocol n ε).rawJointPMF D₂ p := by
      intro D₁ D₂ hadj ⟨u, Y⟩
      have hu : u = () := Subsingleton.elim u ()
      subst hu
      simp only [ShuffleProtocol.rawJointPMF, rrOneMsgShuffleProtocol, jointPMF_apply, pmfPi_apply]
      by_cases heq : D₁ = D₂
      · subst heq
        have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp ε) := by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hε)
        calc PMF.pure () () * ∏ i : Fin n,
                (PMF.map (fun b => (⟨{b}, by simp⟩ : BoundedMultiset Bool 1)) (rrBoolPMF ε (D₁ i))) (Y i)
            = 1 * _ := (one_mul _).symm
          _ ≤ ENNReal.ofReal (Real.exp ε) * _ := by gcongr
      · -- Exactly one coordinate i₀ where D₁ i₀ ≠ D₂ i₀
        have hex : ∃ i₀ : Fin n, D₁ i₀ ≠ D₂ i₀ := by
          by_contra hall; push Not at hall; exact heq (funext hall)
        obtain ⟨i₀, hi₀⟩ := hex
        have huniq : ∀ i : Fin n, i ≠ i₀ → D₁ i = D₂ i := by
          intro i hne
          by_contra hdi
          have hsub : ({i₀, i} : Finset (Fin n)) ⊆ Finset.univ.filter (fun j => D₁ j ≠ D₂ j) := by
            intro j hj
            rcases Finset.mem_insert.mp hj with rfl | hj'
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩
            · rw [Finset.mem_singleton.mp hj']
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdi⟩
          have h2 : 2 ≤ (Finset.univ.filter (fun j => D₁ j ≠ D₂ j)).card := by
            calc 2 = ({i₀, i} : Finset (Fin n)).card := (Finset.card_pair hne.symm).symm
              _ ≤ _ := Finset.card_le_card hsub
          unfold HammingAdj HammingDist hammingDist at hadj
          omega
        -- Split product at i₀
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
        have hrest :
            ∏ i ∈ Finset.univ.erase i₀,
              (PMF.map (fun b => (⟨{b}, by simp⟩ : BoundedMultiset Bool 1)) (rrBoolPMF ε (D₁ i))) (Y i) =
            ∏ i ∈ Finset.univ.erase i₀,
              (PMF.map (fun b => (⟨{b}, by simp⟩ : BoundedMultiset Bool 1)) (rrBoolPMF ε (D₂ i))) (Y i) :=
          Finset.prod_congr rfl fun i hi => by rw [huniq i (Finset.ne_of_mem_erase hi)]
        rw [hrest]
        have hi0_le :
            (PMF.map (fun b => (⟨{b}, by simp⟩ : BoundedMultiset Bool 1)) (rrBoolPMF ε (D₁ i₀))) (Y i₀) ≤
            ENNReal.ofReal (Real.exp ε) *
              (PMF.map (fun b => (⟨{b}, by simp⟩ : BoundedMultiset Bool 1)) (rrBoolPMF ε (D₂ i₀))) (Y i₀) := by
          simp only [PMF.map_apply, tsum_fintype, Finset.mul_sum]
          refine Finset.sum_le_sum fun b _ => ?_
          split_ifs with hb
          · exact hrr (D₁ i₀) (D₂ i₀) trivial b
          · rw [mul_zero]
        have hrearr :
            ENNReal.ofReal (Real.exp ε) *
              (PMF.pure () () *
                ((PMF.map (fun b => (⟨{b}, by simp⟩ : BoundedMultiset Bool 1)) (rrBoolPMF ε (D₂ i₀))) (Y i₀) *
                  ∏ i ∈ Finset.univ.erase i₀,
                    (PMF.map (fun b => (⟨{b}, by simp⟩ : BoundedMultiset Bool 1)) (rrBoolPMF ε (D₂ i))) (Y i))) =
            PMF.pure () () *
              ((ENNReal.ofReal (Real.exp ε) *
                (PMF.map (fun b => (⟨{b}, by simp⟩ : BoundedMultiset Bool 1)) (rrBoolPMF ε (D₂ i₀))) (Y i₀)) *
                ∏ i ∈ Finset.univ.erase i₀,
                  (PMF.map (fun b => (⟨{b}, by simp⟩ : BoundedMultiset Bool 1)) (rrBoolPMF ε (D₂ i))) (Y i)) := by
          ring
        rw [hrearr]
        gcongr
    intro D₁ D₂ hadj E _
    rw [PMF.toMeasure_apply_fintype _ E, PMF.toMeasure_apply_fintype _ E, ENNReal.ofReal_zero,
        add_zero, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    by_cases hp : p ∈ E
    · simp only [Set.indicator_of_mem hp]
      exact hpt D₁ D₂ hadj p
    · simp [Set.indicator_of_notMem hp]
  have hpost := DPTheory.ApproxDP.postprocess_map hraw
    (f := fun wy : Unit × (Fin n → BoundedMultiset Bool 1) => (wy.1, shuffleHist wy.2))
    (measurable_of_countable _)
  intro D₁ D₂ hadj E hE
  have heq : ∀ D, ((rrOneMsgShuffleProtocol n ε).shuffleViewPMF D).toMeasure =
      (((rrOneMsgShuffleProtocol n ε).rawJointPMF D).toMeasure).map
        (fun wy : Unit × (Fin n → BoundedMultiset Bool 1) => (wy.1, shuffleHist wy.2)) := fun D => by
    rw [ShuffleProtocol.shuffleViewPMF, DPTheory.pmf_map_toMeasure]
  dsimp only
  rw [heq D₁, heq D₂]
  exact hpost D₁ D₂ hadj E hE

/-- **Non-Vacuity Witness 4 (Concrete IKOS Failure at `n = 3, k = 100`)**:
instantiates `thm_4_part2_ikos_failure_on_n_div_3` at `n = 3, k = 100, ε' = 0, δ' = 1 / 4`. -/
theorem witness_ikos_failure_n3_k100 :
    let p := Nat.floor ((19 * (3 : ℝ) / 20) ^ 100)
    haveI : NeZero p :=
      ⟨Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 4) (ikos_p_bounds (n := 3) (k := 100) le_rfl le_rfl).1)⟩
    ¬ (ikosProtocol (3 / 3) 100 p (by omega)).IsShuffleDP 0 (1 / 4) := by
  have hδ' : (1 / 4 : ℝ) < 1 / 2 - 2 * Real.exp (0 - (100 : ℝ) / 22) := by
    have he1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have he4 : (8 : ℝ) < Real.exp ((100 : ℝ) / 22) := by
      calc (8 : ℝ) < (2.7 : ℝ) ^ 4 := by norm_num
        _ < (Real.exp 1) ^ 4 := pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
        _ = Real.exp 4 := by rw [← Real.exp_natCast_mul]; norm_num
        _ < Real.exp ((100 : ℝ) / 22) := Real.exp_lt_exp.mpr (by norm_num)
    have hinv : Real.exp (0 - (100 : ℝ) / 22) < 1 / 8 := by
      rw [zero_sub, Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith
    linarith
  exact thm_4_part2_ikos_failure_on_n_div_3 (n := 3) (k := 100) le_rfl (dvd_refl 3) le_rfl hδ'

/-- Concrete deterministic noiseless 1-message identity shuffle protocol on `Bool`. -/
noncomputable def noiselessIdShuffleProtocol (n : ℕ) : ShuffleProtocol Bool Unit Bool n 1 where
  publicCoin := PMF.pure ()
  randomizer := fun _ _ x => PMF.pure ⟨({x} : Multiset Bool), by simp⟩

/-- **Negative Control 1 (Noiseless Identity Protocol Fails `IsShuffleDP` for Every `δ < 1`)**:
for every `n ≥ 1`, every `ε : ℝ`, and every `δ < 1`, `noiselessIdShuffleProtocol n` violates
`IsShuffleDP ε δ`. -/
theorem negcontrol_noiseless_identity_not_shuffleDP {n : ℕ} (hn : 1 ≤ n)
    (ε δ : ℝ) (hδ : δ < 1) :
    ¬ (noiselessIdShuffleProtocol n).IsShuffleDP ε δ := by
  intro hdp
  let _ : MeasurableSpace (Unit × BoundedMultiset Bool (n * 1)) := ⊤
  have _ : DiscreteMeasurableSpace (Unit × BoundedMultiset Bool (n * 1)) := ⟨fun _ => trivial⟩
  have hδ0 : 0 ≤ δ := hdp.2.2.1
  let i0 : Fin n := ⟨0, by omega⟩
  let X0 : Fin n → Bool := fun i => if i = i0 then false else true
  let X1 : Fin n → Bool := fun _ => true
  have hadj : HammingAdj X0 X1 := by
    have hsub : Finset.univ.filter (fun i : Fin n => X0 i ≠ X1 i) ⊆ {i0} := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, X0, X1, ne_eq] at hi
      by_cases h : i = i0
      · exact Finset.mem_singleton.mpr h
      · simp [h] at hi
    calc (Finset.univ.filter (fun i : Fin n => X0 i ≠ X1 i)).card
        ≤ ({i0} : Finset (Fin n)).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton i0
  let mkH (X : Fin n → Bool) : BoundedMultiset Bool (n * 1) :=
    ⟨∑ i : Fin n, ({X i} : Multiset Bool), by simp [Multiset.card_sum]⟩
  have hview_pure : ∀ X : Fin n → Bool,
      (noiselessIdShuffleProtocol n).shuffleViewPMF X = PMF.pure ((), mkH X) := by
    intro X
    ext ⟨u, h⟩
    have hu : u = () := Subsingleton.elim u ()
    subst hu
    simp only [ShuffleProtocol.shuffleViewPMF, ShuffleProtocol.rawJointPMF,
      noiselessIdShuffleProtocol, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type,
      jointPMF_apply, pmfPi_apply, PMF.pure_apply, Fintype.sum_unique, ↓reduceIte, one_mul,
      Prod.mk.injEq, true_and]
    let Y0 : Fin n → BoundedMultiset Bool 1 := fun i => ⟨({X i} : Multiset Bool), by simp⟩
    rw [Finset.sum_eq_single Y0]
    · have hsh : shuffleHist Y0 = mkH X := Subtype.ext rfl
      rw [hsh]
      split_ifs
      · refine Finset.prod_eq_one fun i _ => ?_
        split_ifs with heq
        · rfl
        · exact absurd rfl heq
      · rfl
    · intro Y _ hne
      split_ifs
      · have hex : ∃ i, Y i ≠ Y0 i := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        obtain ⟨i, hi⟩ := hex
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        split_ifs with heq
        · exact absurd heq hi
        · rfl
      · rfl
    · intro h; exact absurd (Finset.mem_univ Y0) h
  have hHne : mkH X0 ≠ mkH X1 := by
    intro heq
    have hcnt := congrArg (fun b : BoundedMultiset Bool (n * 1) => Multiset.count false b.val) heq
    have h0 : Multiset.count false (mkH X0).val = 1 := by
      change Multiset.count false (∑ i : Fin n, ({X0 i} : Multiset Bool)) = 1
      rw [Multiset.count_sum', Finset.sum_eq_single i0]
      · simp [X0]
      · intro i _ hne; simp [X0, hne]
      · intro h; exact absurd (Finset.mem_univ i0) h
    have h1 : Multiset.count false (mkH X1).val = 0 := by
      change Multiset.count false (∑ i : Fin n, ({X1 i} : Multiset Bool)) = 0
      rw [Multiset.count_sum']
      exact Finset.sum_eq_zero fun i _ => by simp [X1]
    omega
  have hE := hdp.2.2.2 X0 X1 hadj {((), mkH X0)} MeasurableSet.of_discrete
  dsimp only at hE
  rw [hview_pure X0, hview_pure X1] at hE
  simp only [PMF.toMeasure_pure, Measure.dirac_apply' _ MeasurableSet.of_discrete,
    Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply] at hE
  have hnotmem : ((), mkH X1) ∉ ({((), mkH X0)} : Set _) := by simp [hHne.symm]
  rw [Set.indicator_of_notMem hnotmem, mul_zero, zero_add] at hE
  have h1le : (1 : ℝ) ≤ δ := by
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hE
    rwa [ENNReal.toReal_one, ENNReal.toReal_ofReal hδ0] at htr
  linarith

/-- **Negative Control 2 (Trivial `(0, 1)`-Shuffle DP of the Noiseless Identity Protocol)**:
when `δ = 1`, `noiselessIdShuffleProtocol n` trivially satisfies `(0, 1)`-shuffle DP.
See `negcontrol_delta_one_violates_emp_mse_bound` below for the end-to-end vector decoder achieving
exact `empMSE = 0` in the positive simplified `n ≥ 160, d ≥ 400 L` regime. -/
theorem negcontrol_delta_one_allows_noiseless_exact_mean (n : ℕ) :
    (noiselessIdShuffleProtocol n).IsShuffleDP 0 1 := by
  let _ : MeasurableSpace (Unit × BoundedMultiset Bool (n * 1)) := ⊤
  refine ⟨fun D => PMF.toMeasure.isProbabilityMeasure _, le_rfl, zero_le_one, ?_⟩
  intro D₁ D₂ _ E _
  calc ((noiselessIdShuffleProtocol n).shuffleViewPMF D₁).toMeasure E
      ≤ 1 := prob_le_one
    _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
    _ ≤ ENNReal.ofReal (Real.exp 0) * ((noiselessIdShuffleProtocol n).shuffleViewPMF D₂).toMeasure E +
          ENNReal.ofReal 1 := le_add_self

/-- Deterministic noiseless 1-message identity shuffle protocol on hypercube vectors `Fin d → Bool`. -/
noncomputable def noiselessVecShuffleProtocol (d n : ℕ) :
    ShuffleProtocol (Fin d → Bool) Unit (Fin d → Bool) n 1 where
  publicCoin := PMF.pure ()
  randomizer := fun _ _ x => PMF.pure ⟨({x} : Multiset (Fin d → Bool)), by simp⟩

/-- Exact empirical-mean decoder on the shuffled multiset of hypercube vectors. -/
noncomputable def exactEmpMeanDecoder (d n : ℕ) :
    Unit → BoundedMultiset (Fin d → Bool) (n * 1) → Unit → (Fin d → ℝ) :=
  fun _ h _ j => (1 / (n : ℝ)) * (h.val.map (fun z => embedHypercube d z j)).sum

/-- **Negative Control 3 (End-to-End `δ = 1` Empirical MSE Violation with Explicit Decoder)**:
At `δ = 1`, `noiselessVecShuffleProtocol d n` satisfies `(0, 1)`-shuffle DP and
`exactEmpMeanDecoder d n` achieves `empMSE = 0` on EVERY dataset `D`, strictly violating the
positive simplified empirical MSE lower bound `min (1/160) (d / (400 * n * L)) > 0` whenever
`n ≥ 160` and `d ≥ 400 * L` (`L = 0 + 1 * log (e * n)`). This shows that some upper bound
`δ < 1` is required for Theorem A.1(2) (without claiming sharpness of the constant `1 / (8 n)`). -/
theorem negcontrol_delta_one_violates_emp_mse_bound {n d : ℕ} (hn : 160 ≤ n)
    (hd_ge : 400 * Real.log (Real.exp 1 * (n : ℝ)) ≤ (d : ℝ)) :
    let L : ℝ := 0 + (1 : ℝ) * Real.log (Real.exp 1 * (n : ℝ))
    (noiselessVecShuffleProtocol d n).IsShuffleDP 0 1 ∧
    (∀ D : Fin n → (Fin d → Bool),
      empMSE (noiselessVecShuffleProtocol d n) (PMF.pure ()) (exactEmpMeanDecoder d n) D = 0) ∧
    0 < min (1 / 160 : ℝ) ((d : ℝ) / (400 * (n : ℝ) * L)) := by
  intro L
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have he : 1 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hL_pos : 0 < L := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
    have hlog : 0 < Real.log (Real.exp 1 * (n : ℝ)) := Real.log_pos (by nlinarith)
    dsimp only [L]; linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    have : 0 < 400 * Real.log (Real.exp 1 * (n : ℝ)) := by dsimp only [L] at hL_pos; linarith
    linarith
  refine ⟨?_, ?_, lt_min (by norm_num) (by positivity)⟩
  · let _ : MeasurableSpace (Unit × BoundedMultiset (Fin d → Bool) (n * 1)) := ⊤
    refine ⟨fun D => PMF.toMeasure.isProbabilityMeasure _, le_rfl, zero_le_one, ?_⟩
    intro D₁ D₂ _ E _
    calc ((noiselessVecShuffleProtocol d n).shuffleViewPMF D₁).toMeasure E
        ≤ 1 := prob_le_one
      _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal (Real.exp 0) *
            ((noiselessVecShuffleProtocol d n).shuffleViewPMF D₂).toMeasure E +
            ENNReal.ofReal 1 := le_add_self
  · intro D
    let mkH : BoundedMultiset (Fin d → Bool) (n * 1) :=
      ⟨∑ i : Fin n, ({D i} : Multiset (Fin d → Bool)), by simp [Multiset.card_sum]⟩
    have hview_pure : (noiselessVecShuffleProtocol d n).shuffleViewPMF D = PMF.pure ((), mkH) := by
      ext ⟨u, h⟩
      have hu : u = () := Subsingleton.elim u ()
      subst hu
      simp only [ShuffleProtocol.shuffleViewPMF, ShuffleProtocol.rawJointPMF,
        noiselessVecShuffleProtocol, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type,
        jointPMF_apply, pmfPi_apply, PMF.pure_apply, Fintype.sum_unique, ↓reduceIte, one_mul,
        Prod.mk.injEq, true_and]
      let Y0 : Fin n → BoundedMultiset (Fin d → Bool) 1 := fun i => ⟨({D i} : Multiset _), by simp⟩
      rw [Finset.sum_eq_single Y0]
      · have hsh : shuffleHist Y0 = mkH := Subtype.ext rfl
        rw [hsh]
        split_ifs
        · exact Finset.prod_eq_one fun i _ => by split_ifs with h <;> [rfl; exact absurd rfl h]
        · rfl
      · intro Y _ hne
        split_ifs
        · have hex : ∃ i, Y i ≠ Y0 i := by
            by_contra hall; push Not at hall; exact hne (funext hall)
          obtain ⟨i, hi⟩ := hex
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by split_ifs with h <;> [exact absurd h hi; rfl])
        · rfl
      · intro h; exact absurd (Finset.mem_univ Y0) h
    have hmap_sum : ∀ (s : Finset (Fin n)) (g : Fin n → Multiset (Fin d → Bool))
        (f : (Fin d → Bool) → ℝ),
        (Multiset.map f (∑ i ∈ s, g i)).sum = ∑ i ∈ s, (Multiset.map f (g i)).sum := by
      intro s g f
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.map_add, Multiset.sum_add, ih]
    have hdec : exactEmpMeanDecoder d n () mkH () = empMean d n D := by
      ext j
      unfold exactEmpMeanDecoder empMean
      congr 1
      change (Multiset.map (fun z => embedHypercube d z j) (∑ i : Fin n, ({D i} : Multiset _))).sum =
        ∑ i : Fin n, embedHypercube d (D i) j
      rw [hmap_sum]
      refine Finset.sum_congr rfl fun i _ => by simp
    unfold empMSE estMSEAt
    rw [hview_pure]
    rw [Finset.sum_eq_single ((), mkH)]
    · simp only [pmfReal, PMF.pure_apply_self, ENNReal.toReal_one, one_mul,
        hdec, sqL2Dist, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero]
    · intro wh _ hne
      simp [pmfReal, PMF.pure_apply, hne]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- **Non-Vacuity Witness 5 (Simultaneous IKOS Full-Cohort Privacy vs. `n/3` Failure Gap)**:
At `n = 300`, `k = 40000`, `ε = log 3`, the SAME symmetric, i.i.d., private-coin `ikosProtocol`
simultaneously satisfies `(log 3, δ)`-shuffle DP with `δ < 1/4` on all `n = 300` users AND
fails `(log 3, 1/4)`-shuffle DP when restricted to `n / 3 = 100` users. -/
theorem witness_ikos_simultaneous_gap :
    let p := Nat.floor ((19 * (300 : ℝ) / 20) ^ 40000)
    haveI : NeZero p :=
      ⟨Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 4) (ikos_p_bounds (n := 300) (k := 40000) (by omega) (by omega)).1)⟩
    ∃ δ : ℝ, δ < 1 / 4 ∧
      (ikosProtocol 300 40000 p (by decide)).IsShuffleDP (Real.log 3) δ ∧
      ¬ (ikosProtocol (300 / 3) 40000 p (by decide)).IsShuffleDP (Real.log 3) (1 / 4) := by
  have hsmallExp : ∀ {x : ℝ}, 9 ≤ x → Real.exp (-x) ≤ 1 / 10 := fun {x} hx => by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp x])
  have hlog300 : Real.log 300 ≤ 299 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 300)]
  have hlog3_le : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
  have hexp3 : Real.exp (Real.log 3) = 3 := Real.exp_log (by norm_num)
  have hε_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hn_eps : 4 / (Real.exp (Real.log 3) - 1) ≤ (300 : ℝ) := by rw [hexp3]; norm_num
  have hk_real : 120 * Real.log (300 : ℝ) + 100 ≤ (40000 : ℝ) := by linarith
  have hpriv := thm_4_part2_ikos_privacy_on_n (n := 300) (k := 40000) (by decide) hε_pos
    (by push_cast; exact hn_eps) (by push_cast; exact hk_real)
  have hfail_cond : (1 / 4 : ℝ) < 1 / 2 - 2 * Real.exp (Real.log 3 - (40000 : ℝ) / 22) := by
    have h1 := hsmallExp (show (9 : ℝ) ≤ -(Real.log 3 - (40000 : ℝ) / 22) by linarith)
    rw [neg_neg] at h1
    linarith
  have hfail := thm_4_part2_ikos_failure_on_n_div_3 (n := 300) (k := 40000)
    (ε' := Real.log 3) (δ' := 1 / 4) (by decide) (by decide) (by decide) (by push_cast; exact hfail_cond)
  refine ⟨_, ?_, hpriv, hfail⟩
  push_cast
  rw [hexp3]
  have hs : (7 / 5 : ℝ) ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hc : (1 + 3 : ℝ) / (2 * Real.sqrt 2) ≤ 10 / 7 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  rw [neg_mul, neg_div, neg_mul]
  have ha := hsmallExp (show (9 : ℝ) ≤ ((3 - 1) / (2 * (3 + 1))) ^ 2 * 300 / 2 by norm_num)
  have hb := hsmallExp (show (9 : ℝ) ≤ (3 / 160 : ℝ) * (40000 - 120 * Real.log 300 - 100) by linarith)
  linarith [mul_le_mul hc hb (Real.exp_pos _).le (by norm_num : (0 : ℝ) ≤ 10 / 7)]

/-- `q`-ary randomized response PMF on a finite nonempty domain `X`: outputs `x` with probability
`exp ε / (exp ε + |X| - 1)` and each `y ≠ x` with probability `1 / (exp ε + |X| - 1)`. -/
noncomputable def qaryRRPMF (X : Type*) [Fintype X] [DecidableEq X] [Nonempty X]
    (ε : ℝ) (x : X) : PMF X :=
  let denom : ℝ := Real.exp ε + ((Fintype.card X : ℝ) - 1)
  pmfOfReal (fun y => if y = x then Real.exp ε / denom else 1 / denom)
    (fun y => by
      have hcard1 : (1 : ℝ) ≤ (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos (α := X)
      have hden_pos : 0 < denom := by dsimp only [denom]; linarith [Real.exp_pos ε]
      split_ifs <;> positivity)
    (by
      have hcard1 : (1 : ℝ) ≤ (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos (α := X)
      have hden_pos : 0 < denom := by dsimp only [denom]; linarith [Real.exp_pos ε]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)]
      have herase : ∑ y ∈ Finset.univ.erase x, (if y = x then Real.exp ε / denom else 1 / denom) =
          ((Fintype.card X : ℝ) - 1) * (1 / denom) := by
        have hcongr : ∑ y ∈ Finset.univ.erase x, (if y = x then Real.exp ε / denom else 1 / denom) =
            ∑ _y ∈ Finset.univ.erase x, (1 / denom) :=
          Finset.sum_congr rfl fun y hy => by simp [Finset.ne_of_mem_erase hy]
        rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ,
            nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
      simp only [↓reduceIte, herase]
      dsimp only [denom]
      field_simp [hden_pos.ne'])

/-- 1-message `q`-ary randomized-response shuffle protocol on finite nonempty domain `X`. -/
noncomputable def qaryRRShuffleProtocol (X : Type*) [Fintype X] [DecidableEq X] [Nonempty X]
    (n : ℕ) (ε : ℝ) : ShuffleProtocol X Unit X n 1 where
  publicCoin := PMF.pure ()
  randomizer := fun _ _ x => (qaryRRPMF X ε x).map (fun y => ⟨({y} : Multiset X), by simp⟩)

/-- **Pure `(ε, 0)`-Shuffle DP of `qaryRRShuffleProtocol`** for any finite nonempty `X` and `ε ≥ 0`. -/
theorem witness_qaryRR_shuffleProtocol_isShuffleDP
    (X : Type*) [Fintype X] [DecidableEq X] [Nonempty X] (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    (qaryRRShuffleProtocol X n ε).IsShuffleDP ε 0 := by
  let _ : MeasurableSpace (Unit × BoundedMultiset X (n * 1)) := ⊤
  have _ : DiscreteMeasurableSpace (Unit × BoundedMultiset X (n * 1)) := ⟨fun _ => trivial⟩
  let _ : MeasurableSpace (Unit × (Fin n → BoundedMultiset X 1)) := ⊤
  have _ : DiscreteMeasurableSpace (Unit × (Fin n → BoundedMultiset X 1)) := ⟨fun _ => trivial⟩
  refine ⟨fun D => PMF.toMeasure.isProbabilityMeasure _, hε, le_rfl, ?_⟩
  have hcard1 : (1 : ℝ) ≤ (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos (α := X)
  have hden_pos : 0 < Real.exp ε + ((Fintype.card X : ℝ) - 1) := by linarith [Real.exp_pos ε]
  have hq_pt : ∀ x₁ x₂ y : X, qaryRRPMF X ε x₁ y ≤ ENNReal.ofReal (Real.exp ε) * qaryRRPMF X ε x₂ y := by
    intro x₁ x₂ y
    change ENNReal.ofReal _ ≤ ENNReal.ofReal (Real.exp ε) * ENNReal.ofReal _
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg ε)]
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp only
    have he1 : 1 ≤ Real.exp ε := Real.one_le_exp hε
    split_ifs <;> nlinarith [div_pos (Real.exp_pos ε) hden_pos, div_pos zero_lt_one hden_pos,
      show Real.exp ε * (1 / (Real.exp ε + ((Fintype.card X : ℝ) - 1))) =
        Real.exp ε / (Real.exp ε + ((Fintype.card X : ℝ) - 1)) by ring]
  have hraw : DPTheory.ApproxDP (fun D => ((qaryRRShuffleProtocol X n ε).rawJointPMF D).toMeasure)
      DPTheory.HammingAdj ε 0 := by
    have hpt : ∀ (D₁ D₂ : Fin n → X), HammingAdj D₁ D₂ →
        ∀ p : Unit × (Fin n → BoundedMultiset X 1),
          (qaryRRShuffleProtocol X n ε).rawJointPMF D₁ p ≤
            ENNReal.ofReal (Real.exp ε) * (qaryRRShuffleProtocol X n ε).rawJointPMF D₂ p := by
      intro D₁ D₂ hadj ⟨u, Y⟩
      have hu : u = () := Subsingleton.elim u ()
      subst hu
      simp only [ShuffleProtocol.rawJointPMF, qaryRRShuffleProtocol, jointPMF_apply, pmfPi_apply]
      by_cases heq : D₁ = D₂
      · subst heq
        have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp ε) := by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hε)
        calc PMF.pure () () * ∏ i : Fin n,
                (PMF.map (fun y => (⟨{y}, by simp⟩ : BoundedMultiset X 1)) (qaryRRPMF X ε (D₁ i))) (Y i)
            = 1 * _ := (one_mul _).symm
          _ ≤ ENNReal.ofReal (Real.exp ε) * _ := by gcongr
      · have hex : ∃ i₀ : Fin n, D₁ i₀ ≠ D₂ i₀ := by
          by_contra hall; push Not at hall; exact heq (funext hall)
        obtain ⟨i₀, hi₀⟩ := hex
        have huniq : ∀ i : Fin n, i ≠ i₀ → D₁ i = D₂ i := by
          intro i hne
          by_contra hdi
          have hsub : ({i₀, i} : Finset (Fin n)) ⊆ Finset.univ.filter (fun j => D₁ j ≠ D₂ j) := by
            intro j hj
            rcases Finset.mem_insert.mp hj with rfl | hj'
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩
            · rw [Finset.mem_singleton.mp hj']
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdi⟩
          have h2 : 2 ≤ (Finset.univ.filter (fun j => D₁ j ≠ D₂ j)).card := by
            calc 2 = ({i₀, i} : Finset (Fin n)).card := (Finset.card_pair hne.symm).symm
              _ ≤ _ := Finset.card_le_card hsub
          unfold HammingAdj HammingDist hammingDist at hadj
          omega
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
        have hrest :
            ∏ i ∈ Finset.univ.erase i₀,
              (PMF.map (fun y => (⟨{y}, by simp⟩ : BoundedMultiset X 1)) (qaryRRPMF X ε (D₁ i))) (Y i) =
            ∏ i ∈ Finset.univ.erase i₀,
              (PMF.map (fun y => (⟨{y}, by simp⟩ : BoundedMultiset X 1)) (qaryRRPMF X ε (D₂ i))) (Y i) :=
          Finset.prod_congr rfl fun i hi => by rw [huniq i (Finset.ne_of_mem_erase hi)]
        rw [hrest]
        have hi0_le :
            (PMF.map (fun y => (⟨{y}, by simp⟩ : BoundedMultiset X 1)) (qaryRRPMF X ε (D₁ i₀))) (Y i₀) ≤
            ENNReal.ofReal (Real.exp ε) *
              (PMF.map (fun y => (⟨{y}, by simp⟩ : BoundedMultiset X 1)) (qaryRRPMF X ε (D₂ i₀))) (Y i₀) := by
          simp only [PMF.map_apply, tsum_fintype, Finset.mul_sum]
          refine Finset.sum_le_sum fun y _ => ?_
          split_ifs
          · exact hq_pt (D₁ i₀) (D₂ i₀) y
          · rw [mul_zero]
        have hrearr :
            ENNReal.ofReal (Real.exp ε) *
              (PMF.pure () () *
                ((PMF.map (fun y => (⟨{y}, by simp⟩ : BoundedMultiset X 1)) (qaryRRPMF X ε (D₂ i₀))) (Y i₀) *
                  ∏ i ∈ Finset.univ.erase i₀,
                    (PMF.map (fun y => (⟨{y}, by simp⟩ : BoundedMultiset X 1)) (qaryRRPMF X ε (D₂ i))) (Y i))) =
            PMF.pure () () *
              ((ENNReal.ofReal (Real.exp ε) *
                (PMF.map (fun y => (⟨{y}, by simp⟩ : BoundedMultiset X 1)) (qaryRRPMF X ε (D₂ i₀))) (Y i₀)) *
                ∏ i ∈ Finset.univ.erase i₀,
                  (PMF.map (fun y => (⟨{y}, by simp⟩ : BoundedMultiset X 1)) (qaryRRPMF X ε (D₂ i))) (Y i)) := by
          ring
        rw [hrearr]
        gcongr
    intro D₁ D₂ hadj E _
    rw [PMF.toMeasure_apply_fintype _ E, PMF.toMeasure_apply_fintype _ E, ENNReal.ofReal_zero,
        add_zero, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    by_cases hp : p ∈ E
    · simp only [Set.indicator_of_mem hp]
      exact hpt D₁ D₂ hadj p
    · simp [Set.indicator_of_notMem hp]
  have hpost := DPTheory.ApproxDP.postprocess_map hraw
    (f := fun wy : Unit × (Fin n → BoundedMultiset X 1) => (wy.1, shuffleHist wy.2))
    (measurable_of_countable _)
  intro D₁ D₂ hadj E hE
  have heq : ∀ D, ((qaryRRShuffleProtocol X n ε).shuffleViewPMF D).toMeasure =
      (((qaryRRShuffleProtocol X n ε).rawJointPMF D).toMeasure).map
        (fun wy : Unit × (Fin n → BoundedMultiset X 1) => (wy.1, shuffleHist wy.2)) := fun D => by
    rw [ShuffleProtocol.shuffleViewPMF, DPTheory.pmf_map_toMeasure]
  dsimp only
  rw [heq D₁, heq D₂]
  exact hpost D₁ D₂ hadj E hE

/-- Lower bound on the truthful-report probability of `qaryRRShuffleProtocol X n ε`:
the exact dataset histogram `⟨∑ i, {D i}, _⟩` occurs with probability at least
`(exp ε / (exp ε + |X| - 1))^n`. -/
lemma qaryRR_truthful_hist_prob_ge
    (X : Type*) [Fintype X] [DecidableEq X] [Nonempty X] (n : ℕ) (ε : ℝ) (D : Fin n → X) :
    let mkH : BoundedMultiset X (n * 1) := ⟨∑ i : Fin n, ({D i} : Multiset X), by simp [Multiset.card_sum]⟩
    (Real.exp ε / (Real.exp ε + ((Fintype.card X : ℝ) - 1))) ^ n ≤
      pmfReal ((qaryRRShuffleProtocol X n ε).shuffleViewPMF D) ((), mkH) := by
  intro mkH
  have hcard1 : (1 : ℝ) ≤ (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos (α := X)
  have hden_pos : 0 < Real.exp ε + ((Fintype.card X : ℝ) - 1) := by linarith [Real.exp_pos ε]
  let Y0 : Fin n → BoundedMultiset X 1 := fun i => ⟨({D i} : Multiset X), by simp⟩
  have hY0_hist : shuffleHist Y0 = mkH := Subtype.ext rfl
  have hterm : pmfReal ((qaryRRShuffleProtocol X n ε).rawJointPMF D) ((), Y0) =
      (Real.exp ε / (Real.exp ε + ((Fintype.card X : ℝ) - 1))) ^ n := by
    rw [ShuffleProtocol.rawJointPMF, pmfReal_jointPMF, pmfPi_real_apply]
    simp only [qaryRRShuffleProtocol, pmfReal, PMF.pure_apply_self, ENNReal.toReal_one, one_mul]
    have h1 : ∀ i : Fin n,
        ((PMF.map (fun y => (⟨{y}, by simp⟩ : BoundedMultiset X 1)) (qaryRRPMF X ε (D i))) (Y0 i)).toReal =
          Real.exp ε / (Real.exp ε + ((Fintype.card X : ℝ) - 1)) := by
      intro i
      rw [PMF.map_apply, tsum_eq_single (D i)]
      · simp only [Y0, ↓reduceIte]
        change pmfReal (qaryRRPMF X ε (D i)) (D i) = _
        unfold qaryRRPMF
        rw [pmfReal_pmfOfReal]
        simp
      · intro y hy
        have hne : Y0 i ≠ ⟨({y} : Multiset X), by simp⟩ := by
          intro h
          have hval : ({D i} : Multiset X) = {y} := congrArg Subtype.val h
          exact hy ((Multiset.singleton_inj.mp hval).symm)
        simp [hne]
    simp_rw [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← hterm]
  unfold pmfReal ShuffleProtocol.shuffleViewPMF
  refine ENNReal.toReal_mono ((PMF.map _ _).apply_ne_top _) ?_
  rw [PMF.map_apply, tsum_fintype]
  calc (qaryRRShuffleProtocol X n ε).rawJointPMF D ((), Y0)
      = (if ((), mkH) = ((), shuffleHist Y0) then (qaryRRShuffleProtocol X n ε).rawJointPMF D ((), Y0) else 0) := by
          simp [hY0_hist]
    _ ≤ ∑ a : Unit × (Fin n → BoundedMultiset X 1),
          if ((), mkH) = (a.1, shuffleHist a.2) then (qaryRRShuffleProtocol X n ε).rawJointPMF D a else 0 :=
        Finset.single_le_sum
          (f := fun a : Unit × (Fin n → BoundedMultiset X 1) =>
            if ((), mkH) = (a.1, shuffleHist a.2) then (qaryRRShuffleProtocol X n ε).rawJointPMF D a else 0)
          (fun _ _ => bot_le) (Finset.mem_univ ((), Y0))
    _ = _ := Finset.sum_congr rfl fun a _ => by split_ifs <;> rfl

/-- **Non-Vacuity Witness 6 (Theorem 2 Distributional Attribute Selection Hypotheses Satisfiable)**:
At `D = 16`, `n = 10`, `k = 1`, `α = 1/2`, `ε = 30`, `δ = 0`, `qaryRRShuffleProtocol (Fin 16 → Bool) 10 30`
satisfies `(30, 0)`-shuffle DP and identifies the unique tilted coordinate `jStar` with probability
`≥ 2/3`, directly instantiating `thm_2_attribute_selection_dist`. -/
theorem witness_thm2_selection_dist_hypotheses_satisfiable :
    ∃ (P : ShuffleProtocol (Fin 16 → Bool) Unit (Fin 16 → Bool) 10 1)
      (sel : Unit → BoundedMultiset (Fin 16 → Bool) (10 * 1) → Unit → Fin 16),
      P.IsShuffleDP 30 0 ∧
      (∀ jStar : Fin 16,
        (2 / 3 : ℝ) ≤ ∑ Dset : Fin 10 → (Fin 16 → Bool), (∏ i : Fin 10, selProd 16 (1 / 2) jStar (Dset i)) *
          ∑ wh : Unit × BoundedMultiset (Fin 16 → Bool) (10 * 1), pmfReal (P.shuffleViewPMF Dset) wh *
            ∑ ω : Unit, if sel wh.1 wh.2 ω = jStar then pmfReal (PMF.pure ()) ω else 0) ∧
      (25 / 1024 : ℝ) * 16 ≤ 10 * (1 / 2 : ℝ) ^ 2 * (30 + (1 : ℝ) * Real.log (Real.exp 1 * 10)) := by
  classical
  let P := qaryRRShuffleProtocol (Fin 16 → Bool) 10 30
  let sel : Unit → BoundedMultiset (Fin 16 → Bool) (10 * 1) → Unit → Fin 16 :=
    fun _ h _ =>
      if hex : ∃ j : Fin 16, ∀ z ∈ h.val, z j = true then Classical.choose hex else ⟨0, by decide⟩
  have hDP : P.IsShuffleDP 30 0 := witness_qaryRR_shuffleProtocol_isShuffleDP _ 10 (by norm_num)
  have hsucc : ∀ jStar : Fin 16,
      (2 / 3 : ℝ) ≤ ∑ Dset : Fin 10 → (Fin 16 → Bool), (∏ i : Fin 10, selProd 16 (1 / 2) jStar (Dset i)) *
        ∑ wh : Unit × BoundedMultiset (Fin 16 → Bool) (10 * 1), pmfReal (P.shuffleViewPMF Dset) wh *
          ∑ ω : Unit, if sel wh.1 wh.2 ω = jStar then pmfReal (PMF.pure ()) ω else 0 := by
    intro jStar
    have hexp30 : (10 ^ 10 : ℝ) ≤ Real.exp 30 := by
      have he1 : (2.5 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have h1 : (2.5 : ℝ) ^ 30 ≤ (Real.exp 1) ^ 30 := pow_le_pow_left₀ (by norm_num) he1.le 30
      have h2 : (Real.exp 1) ^ 30 = Real.exp 30 := by rw [← Real.exp_natCast_mul]; norm_num
      have h3 : (10 ^ 10 : ℝ) ≤ (2.5 : ℝ) ^ 30 := by norm_num
      linarith
    have hcardX : (Fintype.card (Fin 16 → Bool) : ℝ) = 65536 := by
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; norm_num
    have hp_ge : (99 / 100 : ℝ) ≤ Real.exp 30 / (Real.exp 30 + ((Fintype.card (Fin 16 → Bool) : ℝ) - 1)) := by
      rw [hcardX, le_div_iff₀ (by linarith)]
      linarith
    have hpow_ge : (9 / 10 : ℝ) ≤
        (Real.exp 30 / (Real.exp 30 + ((Fintype.card (Fin 16 → Bool) : ℝ) - 1))) ^ 10 := by
      have h1 : (99 / 100 : ℝ) ^ 10 ≤ _ := pow_le_pow_left₀ (by norm_num) hp_ge 10
      have h2 : (9 / 10 : ℝ) ≤ (99 / 100 : ℝ) ^ 10 := by norm_num
      linarith
    let isGood : (Fin 10 → (Fin 16 → Bool)) → Prop := fun Dset =>
      (∀ i : Fin 10, Dset i jStar = true) ∧ (∀ j : Fin 16, j ≠ jStar → ∃ i : Fin 10, Dset i j = false)
    have hgood_sel : ∀ Dset : Fin 10 → (Fin 16 → Bool), isGood Dset →
        (9 / 10 : ℝ) ≤ ∑ wh : Unit × BoundedMultiset (Fin 16 → Bool) (10 * 1), pmfReal (P.shuffleViewPMF Dset) wh *
          ∑ ω : Unit, if sel wh.1 wh.2 ω = jStar then pmfReal (PMF.pure ()) ω else 0 := by
      intro Dset ⟨hT, hF⟩
      let mkH : BoundedMultiset (Fin 16 → Bool) (10 * 1) :=
        ⟨∑ i : Fin 10, ({Dset i} : Multiset (Fin 16 → Bool)), by simp [Multiset.card_sum]⟩
      have hmem_mkH : ∀ z : Fin 16 → Bool, z ∈ mkH.val ↔ ∃ i : Fin 10, Dset i = z := by
        intro z
        change z ∈ ∑ i : Fin 10, ({Dset i} : Multiset (Fin 16 → Bool)) ↔ _
        rw [Multiset.mem_sum]
        simp [eq_comm]
      have hsel_eq : sel () mkH () = jStar := by
        have hex : ∃ j : Fin 16, ∀ z ∈ mkH.val, z j = true :=
          ⟨jStar, fun z hz => by obtain ⟨i, rfl⟩ := (hmem_mkH z).mp hz; exact hT i⟩
        have hdef : sel () mkH () = Classical.choose hex := by
          unfold sel
          split_ifs
          rfl
        rw [hdef]
        have hch := Classical.choose_spec hex
        by_contra hne
        obtain ⟨i, hi⟩ := hF (Classical.choose hex) hne
        have := hch (Dset i) ((hmem_mkH (Dset i)).mpr ⟨i, rfl⟩)
        rw [hi] at this
        cases this
      have hsingle := Finset.single_le_sum
        (f := fun wh : Unit × BoundedMultiset (Fin 16 → Bool) (10 * 1) =>
          pmfReal (P.shuffleViewPMF Dset) wh *
            ∑ ω : Unit, if sel wh.1 wh.2 ω = jStar then pmfReal (PMF.pure ()) ω else 0)
        (fun wh _ => mul_nonneg (pmfReal_nonneg _ _)
          (Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact pmfReal_nonneg _ _; exact le_rfl]))
        (Finset.mem_univ ((), mkH))
      have hterm_eq : pmfReal (P.shuffleViewPMF Dset) ((), mkH) *
          (∑ ω : Unit, if sel () mkH ω = jStar then pmfReal (PMF.pure ()) ω else 0) =
          pmfReal (P.shuffleViewPMF Dset) ((), mkH) := by
        simp [hsel_eq, pmfReal]
      rw [hterm_eq] at hsingle
      exact hpow_ge.trans ((qaryRR_truthful_hist_prob_ge (Fin 16 → Bool) 10 30 Dset).trans hsingle)
    have hprod_nn : ∀ Dset : Fin 10 → (Fin 16 → Bool), 0 ≤ ∏ i : Fin 10, selProd 16 (1 / 2) jStar (Dset i) :=
      fun Dset => Finset.prod_nonneg fun i _ => selProd_nonneg (by norm_num) (by norm_num) jStar (Dset i)
    have hprod_sum1 : ∑ Dset : Fin 10 → (Fin 16 → Bool), ∏ i : Fin 10, selProd 16 (1 / 2) jStar (Dset i) = 1 := by
      rw [← Fintype.prod_sum (fun _ : Fin 10 => selProd 16 (1 / 2) jStar)]
      exact Finset.prod_eq_one fun _ _ => selProd_sum_one 16 (1 / 2) jStar
    have hbad_j : ∀ j : Fin 16, j ≠ jStar →
        (∑ Dset : Fin 10 → (Fin 16 → Bool),
          if (∀ i : Fin 10, Dset i j = true) then ∏ i : Fin 10, selProd 16 (1 / 2) jStar (Dset i) else 0) =
        (1 / 2 : ℝ) ^ 10 := by
      intro j hj
      have hind : ∀ Dset : Fin 10 → (Fin 16 → Bool),
          (if (∀ i : Fin 10, Dset i j = true) then ∏ i : Fin 10, selProd 16 (1 / 2) jStar (Dset i) else 0) =
            ∏ i : Fin 10, (if Dset i j = true then selProd 16 (1 / 2) jStar (Dset i) else 0) := by
        intro Dset
        by_cases hall : ∀ i : Fin 10, Dset i j = true
        · rw [ite_eq_left_iff.mpr fun h => absurd hall h]
          exact Finset.prod_congr rfl fun i _ => (ite_eq_left_iff.mpr fun h => absurd (hall i) h).symm
        · rw [ite_eq_right_iff.mpr fun h => absurd h hall]
          push Not at hall
          obtain ⟨i₀, hi₀⟩ := hall
          exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right_iff.mpr fun h => absurd h hi₀)).symm
      simp_rw [hind]
      rw [← Fintype.prod_sum (fun (_ : Fin 10) (z : Fin 16 → Bool) =>
        if z j = true then selProd 16 (1 / 2) jStar z else 0)]
      have hmarg : (∑ z : Fin 16 → Bool, if z j = true then selProd 16 (1 / 2) jStar z else 0) = 1 / 2 := by
        have hrew : ∀ z : Fin 16 → Bool,
            (if z j = true then selProd 16 (1 / 2) jStar z else 0) =
              (∏ r : Fin 16, selBit (1 / 2) jStar r (z r)) *
                (if z j = true then (1 : ℝ) else 0) := by
          intro z; unfold selProd; split_ifs <;> ring
        simp_rw [hrew]
        rw [sum_prod_eval (fun r b => selBit (1 / 2) jStar r b)
          (fun r => selBit_sum_one (1 / 2) jStar r) j (fun b => if b = true then (1 : ℝ) else 0)]
        rw [Fintype.sum_bool]
        simp [hj, selBit]
      simp_rw [hmarg, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hbad_zero : ∀ Dset : Fin 10 → (Fin 16 → Bool),
        ¬ (∀ i : Fin 10, Dset i jStar = true) →
        ∏ i : Fin 10, selProd 16 (1 / 2) jStar (Dset i) = 0 := by
      intro Dset hnot
      push Not at hnot
      obtain ⟨i₀, hi₀⟩ := hnot
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      unfold selProd
      refine Finset.prod_eq_zero (Finset.mem_univ jStar) ?_
      have hfalse : Dset i₀ jStar = false := Bool.eq_false_iff.mpr hi₀
      unfold selBit DPTheory.signBool
      rw [ite_eq_left_iff.mpr fun h => absurd rfl h, hfalse]
      norm_num
    have hgood_prob : (1 - 15 * (1 / 2 : ℝ) ^ 10) ≤
        ∑ Dset : Fin 10 → (Fin 16 → Bool),
          if isGood Dset then ∏ i : Fin 10, selProd 16 (1 / 2) jStar (Dset i) else 0 := by
      have hcompl_le :
          (∑ Dset : Fin 10 → (Fin 16 → Bool),
            if ¬ isGood Dset then ∏ i : Fin 10, selProd 16 (1 / 2) jStar (Dset i) else 0) ≤
          ∑ j ∈ Finset.univ.erase jStar,
            ∑ Dset : Fin 10 → (Fin 16 → Bool),
              if (∀ i : Fin 10, Dset i j = true) then ∏ i : Fin 10, selProd 16 (1 / 2) jStar (Dset i) else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun Dset _ => ?_
        by_cases hnot : ¬ isGood Dset
        · rw [ite_eq_left_iff.mpr fun h => absurd hnot h]
          by_cases hT : ∀ i : Fin 10, Dset i jStar = true
          · have hnotF : ¬ (∀ j : Fin 16, j ≠ jStar → ∃ i : Fin 10, Dset i j = false) :=
              fun hF => hnot ⟨hT, hF⟩
            push Not at hnotF
            obtain ⟨j₀, hj₀ne, hj₀all⟩ := hnotF
            have hj₀true : ∀ i : Fin 10, Dset i j₀ = true := fun i => Bool.eq_true_of_not_eq_false (hj₀all i)
            calc ∏ i : Fin 10, selProd 16 (1 / 2) jStar (Dset i)
                = (if (∀ i : Fin 10, Dset i j₀ = true) then ∏ i : Fin 10, selProd 16 (1 / 2) jStar (Dset i) else 0) :=
                    (ite_eq_left_iff.mpr fun h => absurd hj₀true h).symm
              _ ≤ ∑ j ∈ Finset.univ.erase jStar,
                    if (∀ i : Fin 10, Dset i j = true) then ∏ i : Fin 10, selProd 16 (1 / 2) jStar (Dset i) else 0 :=
                  Finset.single_le_sum
                    (f := fun j : Fin 16 => if (∀ i : Fin 10, Dset i j = true) then ∏ i : Fin 10, selProd 16 (1 / 2) jStar (Dset i) else 0)
                    (fun _ _ => by split_ifs <;> [exact hprod_nn Dset; exact le_rfl])
                    (Finset.mem_erase.mpr ⟨hj₀ne, Finset.mem_univ _⟩)
          · rw [hbad_zero Dset hT]
            exact Finset.sum_nonneg fun _ _ => by split_ifs <;> exact le_rfl
        · rw [ite_eq_right_iff.mpr fun h => absurd h hnot]
          exact Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact hprod_nn Dset; exact le_rfl]
      have hrhs_eq :
          (∑ j ∈ Finset.univ.erase jStar,
            ∑ Dset : Fin 10 → (Fin 16 → Bool),
              if (∀ i : Fin 10, Dset i j = true) then ∏ i : Fin 10, selProd 16 (1 / 2) jStar (Dset i) else 0) =
          15 * (1 / 2 : ℝ) ^ 10 := by
        rw [Finset.sum_congr rfl (fun j hj => hbad_j j (Finset.ne_of_mem_erase hj)),
            Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ jStar), Finset.card_univ,
            Fintype.card_fin]
        norm_num
      have htot :
          (∑ Dset : Fin 10 → (Fin 16 → Bool),
            if isGood Dset then ∏ i : Fin 10, selProd 16 (1 / 2) jStar (Dset i) else 0) +
          (∑ Dset : Fin 10 → (Fin 16 → Bool),
            if ¬ isGood Dset then ∏ i : Fin 10, selProd 16 (1 / 2) jStar (Dset i) else 0) = 1 := by
        rw [← Finset.sum_add_distrib]
        calc (∑ Dset : Fin 10 → (Fin 16 → Bool),
              ((if isGood Dset then ∏ i : Fin 10, selProd 16 (1 / 2) jStar (Dset i) else 0) +
               (if ¬ isGood Dset then ∏ i : Fin 10, selProd 16 (1 / 2) jStar (Dset i) else 0)))
            = ∑ Dset : Fin 10 → (Fin 16 → Bool), ∏ i : Fin 10, selProd 16 (1 / 2) jStar (Dset i) :=
              Finset.sum_congr rfl fun Dset _ => by split_ifs <;> linarith
          _ = 1 := hprod_sum1
      linarith
    calc (2 / 3 : ℝ)
        ≤ (1 - 15 * (1 / 2 : ℝ) ^ 10) * (9 / 10) := by norm_num
      _ ≤ (∑ Dset : Fin 10 → (Fin 16 → Bool),
            if isGood Dset then ∏ i : Fin 10, selProd 16 (1 / 2) jStar (Dset i) else 0) * (9 / 10) :=
          mul_le_mul_of_nonneg_right hgood_prob (by norm_num)
      _ = ∑ Dset : Fin 10 → (Fin 16 → Bool),
            (if isGood Dset then ∏ i : Fin 10, selProd 16 (1 / 2) jStar (Dset i) else 0) * (9 / 10) :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ Dset : Fin 10 → (Fin 16 → Bool), (∏ i : Fin 10, selProd 16 (1 / 2) jStar (Dset i)) *
            ∑ wh : Unit × BoundedMultiset (Fin 16 → Bool) (10 * 1), pmfReal (P.shuffleViewPMF Dset) wh *
              ∑ ω : Unit, if sel wh.1 wh.2 ω = jStar then pmfReal (PMF.pure ()) ω else 0 := by
          refine Finset.sum_le_sum fun Dset _ => ?_
          by_cases hg : isGood Dset
          · rw [ite_eq_left_iff.mpr fun h => absurd hg h]
            exact mul_le_mul_of_nonneg_left (hgood_sel Dset hg) (hprod_nn Dset)
          · rw [ite_eq_right_iff.mpr fun h => absurd h hg, zero_mul]
            exact mul_nonneg (hprod_nn Dset)
              (Finset.sum_nonneg fun wh _ => mul_nonneg (pmfReal_nonneg _ _)
                (Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact pmfReal_nonneg _ _; exact le_rfl]))
  have hthm := (thm_2_attribute_selection_dist (n := 10) (D := 16) (k := 1)
    (by decide) (by decide) (by decide) P (PMF.pure ()) sel hDP (by norm_num)
    (by norm_num) (by norm_num) hsucc).1
  refine ⟨P, sel, hDP, hsucc, ?_⟩
  push_cast at hthm
  exact hthm

/-- **Non-Vacuity Witness 7 (Theorem 3 Realizable Parity Learning Hypotheses Satisfiable)**:
At `d = 4`, `n = 10`, `k = 1`, `ε = 10`, `δ = 0`, `qaryRRShuffleProtocol ((Fin 4 → Bool) × Bool) 10 10`
satisfies `(10, 0)`-shuffle DP and recovers a uniform parity secret `s ∈ {0, 1}^4` with probability
`≥ 2/3` via consistent-secret decoding, directly instantiating `thm_3_parity_learning`. -/
theorem witness_thm3_parity_hypotheses_satisfiable :
    ∃ (P : ShuffleProtocol ((Fin 4 → Bool) × Bool) Unit ((Fin 4 → Bool) × Bool) 10 1)
      (learner : Unit → BoundedMultiset ((Fin 4 → Bool) × Bool) (10 * 1) → Unit → (Fin 4 → Bool)),
      P.IsShuffleDP 10 0 ∧
      ((2 / 3 : ℝ) ≤ (1 / (2 : ℝ) ^ 4) * ∑ s : Fin 4 → Bool,
        ∑ Dset : Fin 10 → ((Fin 4 → Bool) × Bool), (∏ i : Fin 10, paritySampleDist 4 s (Dset i)) *
          ∑ wh : Unit × BoundedMultiset ((Fin 4 → Bool) × Bool) (10 * 1), pmfReal (P.shuffleViewPMF Dset) wh *
            ∑ ω : Unit, if learner wh.1 wh.2 ω = s then pmfReal (PMF.pure ()) ω else 0) ∧
      (2 : ℝ) ^ (4 - 1) < (10 : ℝ) * (Real.exp 10 * (Nat.choose (10 * 1) 1 : ℝ) + 1) := by
  classical
  let P := qaryRRShuffleProtocol ((Fin 4 → Bool) × Bool) 10 10
  let learner : Unit → BoundedMultiset ((Fin 4 → Bool) × Bool) (10 * 1) → Unit → (Fin 4 → Bool) :=
    fun _ h _ =>
      if hex : ∃ s : Fin 4 → Bool, ∀ x ∈ h.val, x.2 = parityBit x.1 s then Classical.choose hex
      else fun _ => false
  have hDP : P.IsShuffleDP 10 0 := witness_qaryRR_shuffleProtocol_isShuffleDP _ 10 (by norm_num)
  have hexp10 : (20000 : ℝ) ≤ Real.exp 10 := by
    have he1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have h1 : (2.7 : ℝ) ^ 10 ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) he1.le 10
    have h2 : (Real.exp 1) ^ 10 = Real.exp 10 := by rw [← Real.exp_natCast_mul]; norm_num
    have h3 : (20000 : ℝ) ≤ (2.7 : ℝ) ^ 10 := by norm_num
    linarith
  have hcardX : (Fintype.card ((Fin 4 → Bool) × Bool) : ℝ) = 32 := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; norm_num
  have hp_ge : (99 / 100 : ℝ) ≤ Real.exp 10 / (Real.exp 10 + ((Fintype.card ((Fin 4 → Bool) × Bool) : ℝ) - 1)) := by
    rw [hcardX, le_div_iff₀ (by linarith)]
    linarith
  have hpow_ge : (9 / 10 : ℝ) ≤
      (Real.exp 10 / (Real.exp 10 + ((Fintype.card ((Fin 4 → Bool) × Bool) : ℝ) - 1))) ^ 10 := by
    have h1 : (99 / 100 : ℝ) ^ 10 ≤ _ := pow_le_pow_left₀ (by norm_num) hp_ge 10
    have h2 : (9 / 10 : ℝ) ≤ (99 / 100 : ℝ) ^ 10 := by norm_num
    linarith
  have hper_s : ∀ s : Fin 4 → Bool,
      (2 / 3 : ℝ) ≤ ∑ Dset : Fin 10 → ((Fin 4 → Bool) × Bool), (∏ i : Fin 10, paritySampleDist 4 s (Dset i)) *
        ∑ wh : Unit × BoundedMultiset ((Fin 4 → Bool) × Bool) (10 * 1), pmfReal (P.shuffleViewPMF Dset) wh *
          ∑ ω : Unit, if learner wh.1 wh.2 ω = s then pmfReal (PMF.pure ()) ω else 0 := by
    intro s
    let isGood : (Fin 10 → ((Fin 4 → Bool) × Bool)) → Prop := fun Dset =>
      (∀ i : Fin 10, (Dset i).2 = parityBit (Dset i).1 s) ∧
      (∀ s' : Fin 4 → Bool, s' ≠ s → ∃ i : Fin 10, (Dset i).2 ≠ parityBit (Dset i).1 s')
    have hgood_learn : ∀ Dset : Fin 10 → ((Fin 4 → Bool) × Bool), isGood Dset →
        (9 / 10 : ℝ) ≤ ∑ wh : Unit × BoundedMultiset ((Fin 4 → Bool) × Bool) (10 * 1),
          pmfReal (P.shuffleViewPMF Dset) wh *
            ∑ ω : Unit, if learner wh.1 wh.2 ω = s then pmfReal (PMF.pure ()) ω else 0 := by
      intro Dset ⟨hcons, huniq⟩
      let mkH : BoundedMultiset ((Fin 4 → Bool) × Bool) (10 * 1) :=
        ⟨∑ i : Fin 10, ({Dset i} : Multiset _), by simp [Multiset.card_sum]⟩
      have hmem_mkH : ∀ x : (Fin 4 → Bool) × Bool, x ∈ mkH.val ↔ ∃ i : Fin 10, Dset i = x := by
        intro x
        change x ∈ ∑ i : Fin 10, ({Dset i} : Multiset _) ↔ _
        rw [Multiset.mem_sum]; simp [eq_comm]
      have hlearn_eq : learner () mkH () = s := by
        have hex : ∃ s₀ : Fin 4 → Bool, ∀ x ∈ mkH.val, x.2 = parityBit x.1 s₀ :=
          ⟨s, fun x hx => by obtain ⟨i, rfl⟩ := (hmem_mkH x).mp hx; exact hcons i⟩
        have hdef : learner () mkH () = Classical.choose hex := by
          unfold learner
          split_ifs
          rfl
        rw [hdef]
        have hch := Classical.choose_spec hex
        by_contra hne
        obtain ⟨i, hi⟩ := huniq (Classical.choose hex) hne
        exact hi (hch (Dset i) ((hmem_mkH (Dset i)).mpr ⟨i, rfl⟩))
      have hsingle := Finset.single_le_sum
        (f := fun wh : Unit × BoundedMultiset ((Fin 4 → Bool) × Bool) (10 * 1) =>
          pmfReal (P.shuffleViewPMF Dset) wh *
            ∑ ω : Unit, if learner wh.1 wh.2 ω = s then pmfReal (PMF.pure ()) ω else 0)
        (fun wh _ => mul_nonneg (pmfReal_nonneg _ _)
          (Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact pmfReal_nonneg _ _; exact le_rfl]))
        (Finset.mem_univ ((), mkH))
      have hterm_eq : pmfReal (P.shuffleViewPMF Dset) ((), mkH) *
          (∑ ω : Unit, if learner () mkH ω = s then pmfReal (PMF.pure ()) ω else 0) =
          pmfReal (P.shuffleViewPMF Dset) ((), mkH) := by
        simp [hlearn_eq, pmfReal]
      rw [hterm_eq] at hsingle
      exact hpow_ge.trans ((qaryRR_truthful_hist_prob_ge _ 10 10 Dset).trans hsingle)
    have hprod_nn : ∀ Dset : Fin 10 → ((Fin 4 → Bool) × Bool),
        0 ≤ ∏ i : Fin 10, paritySampleDist 4 s (Dset i) :=
      fun Dset => Finset.prod_nonneg fun i _ => paritySampleDist_nonneg 4 s (Dset i)
    have hprod_sum1 : ∑ Dset : Fin 10 → ((Fin 4 → Bool) × Bool),
        ∏ i : Fin 10, paritySampleDist 4 s (Dset i) = 1 := by
      rw [← Fintype.prod_sum (fun _ : Fin 10 => paritySampleDist 4 s)]
      exact Finset.prod_eq_one fun _ _ => paritySampleDist_sum_one 4 s
    have hagree_half : ∀ s' : Fin 4 → Bool, s' ≠ s →
        (∑ x : (Fin 4 → Bool) × Bool,
          if x.2 = parityBit x.1 s' then paritySampleDist 4 s x else 0) = 1 / 2 := by
      intro s' hs'
      have horth : ∑ a : Fin 4 → Bool, walshChar s a * walshChar s' a = 0 := by
        have h := walshChar_orthog s s'
        rw [ite_eq_right_iff.mpr fun heq => absurd heq.symm hs'] at h
        have hsym : ∀ a b : Fin 4 → Bool, walshChar a b = walshChar b a := fun a b =>
          Finset.prod_congr rfl fun j _ => by rw [Bool.and_comm]
        simpa [hsym] using h
      have hsum_a : ∑ a : Fin 4 → Bool,
          (if parityBit a s = parityBit a s' then (1 : ℝ) else 0) = (2 : ℝ) ^ 4 / 2 := by
        have hrel : ∀ a : Fin 4 → Bool,
            walshChar s a * walshChar s' a =
              2 * (if parityBit a s = parityBit a s' then (1 : ℝ) else 0) - 1 := by
          intro a
          rw [walshChar_eq_if_parityBit, walshChar_eq_if_parityBit]
          cases parityBit a s <;> cases parityBit a s' <;> norm_num
        have horth' : ∑ a : Fin 4 → Bool, (2 * (if parityBit a s = parityBit a s' then (1 : ℝ) else 0) - 1) = 0 := by
          simpa [hrel] using horth
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at horth'
        norm_num at horth' ⊢
        linarith
      rw [Fintype.sum_prod_type]
      have hinner : ∀ a : Fin 4 → Bool,
          (∑ b : Bool, if b = parityBit a s' then paritySampleDist 4 s (a, b) else 0) =
            (1 / (2 : ℝ) ^ 4) * (if parityBit a s = parityBit a s' then (1 : ℝ) else 0) := by
        intro a
        rw [Fintype.sum_bool]
        unfold paritySampleDist
        cases parityBit a s <;> cases parityBit a s' <;> simp
      simp_rw [hinner, ← Finset.mul_sum, hsum_a]
      norm_num
    have hbad_s' : ∀ s' : Fin 4 → Bool, s' ≠ s →
        (∑ Dset : Fin 10 → ((Fin 4 → Bool) × Bool),
          if (∀ i : Fin 10, (Dset i).2 = parityBit (Dset i).1 s') then
            ∏ i : Fin 10, paritySampleDist 4 s (Dset i) else 0) = (1 / 2 : ℝ) ^ 10 := by
      intro s' hs'
      have hind : ∀ Dset : Fin 10 → ((Fin 4 → Bool) × Bool),
          (if (∀ i : Fin 10, (Dset i).2 = parityBit (Dset i).1 s') then
              ∏ i : Fin 10, paritySampleDist 4 s (Dset i) else 0) =
            ∏ i : Fin 10, (if (Dset i).2 = parityBit (Dset i).1 s' then paritySampleDist 4 s (Dset i) else 0) := by
        intro Dset
        by_cases hall : ∀ i : Fin 10, (Dset i).2 = parityBit (Dset i).1 s'
        · rw [ite_eq_left_iff.mpr fun h => absurd hall h]
          exact Finset.prod_congr rfl fun i _ => (ite_eq_left_iff.mpr fun h => absurd (hall i) h).symm
        · rw [ite_eq_right_iff.mpr fun h => absurd h hall]
          push Not at hall
          obtain ⟨i₀, hi₀⟩ := hall
          exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right_iff.mpr fun h => absurd h hi₀)).symm
      simp_rw [hind]
      rw [← Fintype.prod_sum (fun (_ : Fin 10) (x : (Fin 4 → Bool) × Bool) =>
        if x.2 = parityBit x.1 s' then paritySampleDist 4 s x else 0)]
      simp_rw [hagree_half s' hs', Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hbad_zero : ∀ Dset : Fin 10 → ((Fin 4 → Bool) × Bool),
        ¬ (∀ i : Fin 10, (Dset i).2 = parityBit (Dset i).1 s) →
        ∏ i : Fin 10, paritySampleDist 4 s (Dset i) = 0 := by
      intro Dset hnot
      push Not at hnot
      obtain ⟨i₀, hi₀⟩ := hnot
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      simp [paritySampleDist, hi₀]
    have hgood_prob : (1 - 15 * (1 / 2 : ℝ) ^ 10) ≤
        ∑ Dset : Fin 10 → ((Fin 4 → Bool) × Bool),
          if isGood Dset then ∏ i : Fin 10, paritySampleDist 4 s (Dset i) else 0 := by
      have hcompl_le :
          (∑ Dset : Fin 10 → ((Fin 4 → Bool) × Bool),
            if ¬ isGood Dset then ∏ i : Fin 10, paritySampleDist 4 s (Dset i) else 0) ≤
          ∑ s' ∈ Finset.univ.erase s,
            ∑ Dset : Fin 10 → ((Fin 4 → Bool) × Bool),
              if (∀ i : Fin 10, (Dset i).2 = parityBit (Dset i).1 s') then
                ∏ i : Fin 10, paritySampleDist 4 s (Dset i) else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun Dset _ => ?_
        by_cases hnot : ¬ isGood Dset
        · rw [ite_eq_left_iff.mpr fun h => absurd hnot h]
          by_cases hC : ∀ i : Fin 10, (Dset i).2 = parityBit (Dset i).1 s
          · have hnotU : ¬ (∀ s' : Fin 4 → Bool, s' ≠ s → ∃ i : Fin 10, (Dset i).2 ≠ parityBit (Dset i).1 s') :=
              fun hU => hnot ⟨hC, hU⟩
            push Not at hnotU
            obtain ⟨s₀, hs₀ne, hs₀all⟩ := hnotU
            calc ∏ i : Fin 10, paritySampleDist 4 s (Dset i)
                = (if (∀ i : Fin 10, (Dset i).2 = parityBit (Dset i).1 s₀) then
                    ∏ i : Fin 10, paritySampleDist 4 s (Dset i) else 0) :=
                    (ite_eq_left_iff.mpr fun h => absurd hs₀all h).symm
              _ ≤ ∑ s' ∈ Finset.univ.erase s,
                    if (∀ i : Fin 10, (Dset i).2 = parityBit (Dset i).1 s') then
                      ∏ i : Fin 10, paritySampleDist 4 s (Dset i) else 0 :=
                  Finset.single_le_sum
                    (f := fun s' : Fin 4 → Bool =>
                      if (∀ i : Fin 10, (Dset i).2 = parityBit (Dset i).1 s') then
                        ∏ i : Fin 10, paritySampleDist 4 s (Dset i) else 0)
                    (fun _ _ => by split_ifs <;> [exact hprod_nn Dset; exact le_rfl])
                    (Finset.mem_erase.mpr ⟨hs₀ne, Finset.mem_univ _⟩)
          · rw [hbad_zero Dset hC]
            exact Finset.sum_nonneg fun _ _ => by split_ifs <;> exact le_rfl
        · rw [ite_eq_right_iff.mpr fun h => absurd h hnot]
          exact Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact hprod_nn Dset; exact le_rfl]
      have hrhs_eq :
          (∑ s' ∈ Finset.univ.erase s,
            ∑ Dset : Fin 10 → ((Fin 4 → Bool) × Bool),
              if (∀ i : Fin 10, (Dset i).2 = parityBit (Dset i).1 s') then
                ∏ i : Fin 10, paritySampleDist 4 s (Dset i) else 0) = 15 * (1 / 2 : ℝ) ^ 10 := by
        rw [Finset.sum_congr rfl (fun s' hs' => hbad_s' s' (Finset.ne_of_mem_erase hs')),
            Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ,
            Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        norm_num
      have htot :
          (∑ Dset : Fin 10 → ((Fin 4 → Bool) × Bool),
            if isGood Dset then ∏ i : Fin 10, paritySampleDist 4 s (Dset i) else 0) +
          (∑ Dset : Fin 10 → ((Fin 4 → Bool) × Bool),
            if ¬ isGood Dset then ∏ i : Fin 10, paritySampleDist 4 s (Dset i) else 0) = 1 := by
        rw [← Finset.sum_add_distrib, ← hprod_sum1]
        exact Finset.sum_congr rfl fun Dset _ => by split_ifs <;> linarith
      linarith
    calc (2 / 3 : ℝ)
        ≤ (1 - 15 * (1 / 2 : ℝ) ^ 10) * (9 / 10) := by norm_num
      _ ≤ (∑ Dset : Fin 10 → ((Fin 4 → Bool) × Bool),
            if isGood Dset then ∏ i : Fin 10, paritySampleDist 4 s (Dset i) else 0) * (9 / 10) :=
          mul_le_mul_of_nonneg_right hgood_prob (by norm_num)
      _ = ∑ Dset : Fin 10 → ((Fin 4 → Bool) × Bool),
            (if isGood Dset then ∏ i : Fin 10, paritySampleDist 4 s (Dset i) else 0) * (9 / 10) :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ Dset : Fin 10 → ((Fin 4 → Bool) × Bool), (∏ i : Fin 10, paritySampleDist 4 s (Dset i)) *
            ∑ wh : Unit × BoundedMultiset ((Fin 4 → Bool) × Bool) (10 * 1),
              pmfReal (P.shuffleViewPMF Dset) wh *
                ∑ ω : Unit, if learner wh.1 wh.2 ω = s then pmfReal (PMF.pure ()) ω else 0 := by
          refine Finset.sum_le_sum fun Dset _ => ?_
          by_cases hg : isGood Dset
          · rw [ite_eq_left_iff.mpr fun h => absurd hg h]
            exact mul_le_mul_of_nonneg_left (hgood_learn Dset hg) (hprod_nn Dset)
          · rw [ite_eq_right_iff.mpr fun h => absurd h hg, zero_mul]
            exact mul_nonneg (hprod_nn Dset)
              (Finset.sum_nonneg fun wh _ => mul_nonneg (pmfReal_nonneg _ _)
                (Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact pmfReal_nonneg _ _; exact le_rfl]))
  have hsucc : (2 / 3 : ℝ) ≤ (1 / (2 : ℝ) ^ 4) * ∑ s : Fin 4 → Bool,
      ∑ Dset : Fin 10 → ((Fin 4 → Bool) × Bool), (∏ i : Fin 10, paritySampleDist 4 s (Dset i)) *
        ∑ wh : Unit × BoundedMultiset ((Fin 4 → Bool) × Bool) (10 * 1), pmfReal (P.shuffleViewPMF Dset) wh *
          ∑ ω : Unit, if learner wh.1 wh.2 ω = s then pmfReal (PMF.pure ()) ω else 0 := by
    calc (2 / 3 : ℝ)
        = (1 / (2 : ℝ) ^ 4) * ∑ _s : Fin 4 → Bool, (2 / 3 : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
                Fintype.card_fin]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => hper_s s) (by positivity)
  have hthm := (thm_3_parity_learning (n := 10) (k := 1) (d := 4)
    (by decide) (by decide) (by decide) P (PMF.pure ()) learner hDP (by norm_num) hsucc).1
  exact ⟨P, learner, hDP, hsucc, hthm⟩

/-- Symbolic `n`-user MSE bound for 1-message binary randomized response on `Fin 1 → Bool` at `ε = 1`
(factored out with symbolic `n` to keep elaboration O(1) at `n = 1000`). -/
private lemma rr_popMSE_le_five_div_n (n : ℕ) (hn : 1 ≤ n) :
    let P := qaryRRShuffleProtocol (Fin 1 → Bool) n 1
    let c : ℝ := (Real.exp 1 + 1) / (Real.exp 1 - 1)
    let est : Unit → BoundedMultiset (Fin 1 → Bool) (n * 1) → Unit → (Fin 1 → ℝ) :=
      fun _ h _ _ => (c / (n : ℝ)) * (h.val.map (fun z => DPTheory.signBool (z 0))).sum
    ∀ (γ : ℝ), 0 < γ → γ < 1 / 2 → ∀ θ : Fin 1 → Bool,
      popMSE P (PMF.pure ()) est γ θ ≤ 5 / (n : ℝ) := by
  classical
  intro P c est γ hγ0 hγ1 θ
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hγabs : |γ| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, hγ1.le⟩
  have he_gt : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he_lt : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
  have hc_pos : 0 < c := by dsimp only [c]; exact div_pos (by linarith) (by linarith)
  have hc_sq_le : c ^ 2 ≤ 5 := by
    have h1 : c ≤ 2.2 := by dsimp only [c]; rw [div_le_iff₀ (by linarith)]; linarith
    nlinarith
  let q : (Fin 1 → Bool) → ℝ := fun y =>
    ∑ z : Fin 1 → Bool, biasedProd γ θ z * pmfReal (qaryRRPMF (Fin 1 → Bool) 1 z) y
  have hq_sum1 : ∑ y : Fin 1 → Bool, q y = 1 := by
    unfold q; rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, pmfReal_sum_one, mul_one]
    exact biasedProd_sum_one γ θ
  have hcard_f1 : (Fintype.card (Fin 1 → Bool) : ℝ) = 2 := by norm_num
  have hq_mean : ∑ y : Fin 1 → Bool, q y * (c * DPTheory.signBool (y 0)) = 2 * γ * DPTheory.signBool (θ 0) := by
    unfold q
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ z : Fin 1 → Bool,
        (∑ y : Fin 1 → Bool, biasedProd γ θ z * pmfReal (qaryRRPMF (Fin 1 → Bool) 1 z) y *
          (c * DPTheory.signBool (y 0))) = biasedProd γ θ z * DPTheory.signBool (z 0) := by
      intro z
      have h1 : ∀ y : Fin 1 → Bool,
          biasedProd γ θ z * pmfReal (qaryRRPMF (Fin 1 → Bool) 1 z) y * (c * DPTheory.signBool (y 0)) =
            biasedProd γ θ z * (pmfReal (qaryRRPMF (Fin 1 → Bool) 1 z) y * (c * DPTheory.signBool (y 0))) :=
        fun y => by ring
      simp_rw [h1, ← Finset.mul_sum]
      congr 1
      let zNeg : Fin 1 → Bool := fun _ => !(z 0)
      have hne : zNeg ≠ z := by
        intro heq
        have h0 := congrFun heq 0
        cases hz : z 0 <;> simp [zNeg, hz] at h0
      have huniv : (Finset.univ : Finset (Fin 1 → Bool)) = {z, zNeg} := by
        ext y
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        by_cases hy : y 0 = z 0
        · left; ext i; rw [Fin.eq_zero i]; exact hy
        · right; ext i; rw [Fin.eq_zero i]; simp only [zNeg]
          cases hy0 : y 0 <;> cases hz0 : z 0 <;> simp_all
      rw [huniv, Finset.sum_pair hne.symm]
      unfold qaryRRPMF
      rw [pmfReal_pmfOfReal, pmfReal_pmfOfReal, hcard_f1]
      simp only [↓reduceIte, hne, zNeg, DPTheory.signBool]
      dsimp only [c]
      rcases Bool.eq_false_or_eq_true (z 0) with hz0 | hz0 <;> simp [hz0] <;>
        field_simp [(by linarith : Real.exp 1 + 1 ≠ 0), (by linarith : Real.exp 1 - 1 ≠ 0)] <;> ring
    simp_rw [hinner]
    have hpop := popMean_eq_expectation γ θ 0
    unfold embedHypercube popMean at hpop
    simp only [Nat.cast_one, Real.sqrt_one, div_one] at hpop
    exact hpop
  have hq_sq : ∑ y : Fin 1 → Bool, q y * (c * DPTheory.signBool (y 0)) ^ 2 = c ^ 2 := by
    have hpt : ∀ y : Fin 1 → Bool, (c * DPTheory.signBool (y 0)) ^ 2 = c ^ 2 := by
      intro y; unfold DPTheory.signBool; cases y 0 <;> simp
    simp_rw [hpt, ← Finset.sum_mul, hq_sum1, one_mul]
  have hmap_sum : ∀ (s : Finset (Fin n)) (g : Fin n → Multiset (Fin 1 → Bool))
      (f : (Fin 1 → Bool) → ℝ),
      (Multiset.map f (∑ i ∈ s, g i)).sum = ∑ i ∈ s, (Multiset.map f (g i)).sum := by
    intro s g f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.map_add, Multiset.sum_add, ih]
  let ξ : (Fin 1 → Bool) → ℝ := fun y => c * DPTheory.signBool (y 0) - 2 * γ * DPTheory.signBool (θ 0)
  have hpop_eq : popMSE P (PMF.pure ()) est γ θ =
      ∑ Y : Fin n → (Fin 1 → Bool), (∏ i : Fin n, q (Y i)) *
        ((1 / (n : ℝ)) * ∑ i : Fin n, ξ (Y i)) ^ 2 := by
    have hD_eq : ∀ D : Fin n → (Fin 1 → Bool),
        estMSEAt P (PMF.pure ()) est D (popMean 1 γ θ) =
          ∑ Y : Fin n → (Fin 1 → Bool),
            (∏ i : Fin n, pmfReal (qaryRRPMF (Fin 1 → Bool) 1 (D i)) (Y i)) *
              ((1 / (n : ℝ)) * ∑ i : Fin n, ξ (Y i)) ^ 2 := by
      intro D
      unfold estMSEAt
      let eSingle : (Fin 1 → Bool) → BoundedMultiset (Fin 1 → Bool) 1 := fun y => ⟨({y} : Multiset _), by simp⟩
      let fMap : (Fin n → (Fin 1 → Bool)) → Unit × BoundedMultiset (Fin 1 → Bool) (n * 1) :=
        fun Y => ((), shuffleHist (fun i => eSingle (Y i)))
      have hview_eq : P.shuffleViewPMF D = (pmfPi (fun i => qaryRRPMF (Fin 1 → Bool) 1 (D i))).map fMap := by
        ext ⟨u, h⟩
        have hu : u = () := Subsingleton.elim u ()
        subst hu
        simp only [ShuffleProtocol.shuffleViewPMF, ShuffleProtocol.rawJointPMF, P, qaryRRShuffleProtocol,
          PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, jointPMF_apply, pmfPi_apply,
          PMF.pure_apply, Fintype.sum_unique, ↓reduceIte, one_mul, Prod.mk.injEq, true_and]
        have hprod_sum : ∀ b : Fin n → BoundedMultiset (Fin 1 → Bool) 1,
            (∏ i : Fin n, ∑ y : Fin 1 → Bool,
              if b i = eSingle y then qaryRRPMF (Fin 1 → Bool) 1 (D i) y else 0) =
              ∑ Y : Fin n → (Fin 1 → Bool),
                if b = (fun i => eSingle (Y i)) then ∏ i : Fin n, qaryRRPMF (Fin 1 → Bool) 1 (D i) (Y i) else 0 := by
          intro b
          rw [Fintype.prod_sum]
          refine Finset.sum_congr rfl fun Y _ => ?_
          by_cases hb : b = fun i => eSingle (Y i)
          · subst hb; simp
          · rw [ite_eq_right_iff.mpr fun h => absurd h hb]
            have hex : ∃ i, b i ≠ eSingle (Y i) := by
              by_contra hall; push Not at hall; exact hb (funext hall)
            obtain ⟨i, hi⟩ := hex
            exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right_iff.mpr fun h => absurd h hi)
        have hpull : ∀ b : Fin n → BoundedMultiset (Fin 1 → Bool) 1,
            (if h = shuffleHist b then
              ∏ i : Fin n, ∑ y : Fin 1 → Bool,
                if b i = eSingle y then qaryRRPMF (Fin 1 → Bool) 1 (D i) y else 0
            else 0) =
            ∑ Y : Fin n → (Fin 1 → Bool),
              if b = (fun i => eSingle (Y i)) then
                (if h = shuffleHist (fun i => eSingle (Y i)) then ∏ i : Fin n, qaryRRPMF (Fin 1 → Bool) 1 (D i) (Y i) else 0)
              else 0 := by
          intro b
          rw [hprod_sum b]
          by_cases hh : h = shuffleHist b
          · rw [ite_eq_left_iff.mpr fun h' => absurd hh h']
            refine Finset.sum_congr rfl fun Y _ => ?_
            by_cases hb : b = fun i => eSingle (Y i)
            · subst hb; simp [hh]
            · simp [hb]
          · rw [ite_eq_right_iff.mpr fun h' => absurd h' hh]
            exact (Finset.sum_eq_zero fun Y _ => by
              split_ifs with hb h2
              · subst hb; exact absurd h2 hh
              · rfl
              · rfl).symm
        trans (∑ b : Fin n → BoundedMultiset (Fin 1 → Bool) 1,
          ∑ Y : Fin n → (Fin 1 → Bool),
            if b = (fun i => eSingle (Y i)) then
              (if h = shuffleHist (fun i => eSingle (Y i)) then ∏ i : Fin n, qaryRRPMF (Fin 1 → Bool) 1 (D i) (Y i) else 0)
            else 0)
        · refine Finset.sum_congr rfl fun b _ => ?_
          rw [← hpull b]
          split_ifs
          · refine Finset.prod_congr rfl fun i _ => Finset.sum_congr rfl fun y _ => by split_ifs <;> rfl
          · rfl
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun Y _ => ?_
          rw [Finset.sum_eq_single (fun i => eSingle (Y i))]
          · simp only [↓reduceIte, fMap, eSingle, Prod.mk.injEq, true_and]
          · intro b _ hne; exact ite_eq_right_iff.mpr fun h => absurd h hne
          · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hview_eq]
      have hmap_real : ∀ wh, pmfReal ((pmfPi (fun i => qaryRRPMF (Fin 1 → Bool) 1 (D i))).map fMap) wh =
          ∑ Y : Fin n → (Fin 1 → Bool),
            if wh = fMap Y then ∏ i : Fin n, pmfReal (qaryRRPMF (Fin 1 → Bool) 1 (D i)) (Y i) else 0 := by
        intro wh
        unfold pmfReal
        rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun Y _ => by
          split_ifs
          · exact (pmfPi (fun i => qaryRRPMF (Fin 1 → Bool) 1 (D i))).apply_ne_top Y
          · simp)]
        refine Finset.sum_congr rfl fun Y _ => by
          split_ifs
          · exact pmfPi_real_apply _ _
          · simp
      simp_rw [hmap_real, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun Y _ => ?_
      rw [Finset.sum_eq_single (fMap Y)]
      · rw [ite_eq_left_iff.mpr fun h => absurd rfl h]
        congr 1
        rw [Fintype.sum_unique]
        simp only [pmfReal, PMF.pure_apply_self, ENNReal.toReal_one, one_mul]
        unfold sqL2Dist
        rw [Fin.sum_univ_one]
        congr 1
        have hest_val : est (fMap Y).1 (fMap Y).2 () 0 =
            (1 / (n : ℝ)) * ∑ i : Fin n, (c * DPTheory.signBool (Y i 0)) := by
          unfold est fMap eSingle shuffleHist
          change (c / (n : ℝ)) * (Multiset.map (fun z => DPTheory.signBool (z 0))
            (∑ i : Fin n, ({Y i} : Multiset _))).sum = _
          rw [hmap_sum]
          have hsimp : ∑ i : Fin n, (Multiset.map (fun z : Fin 1 → Bool => DPTheory.signBool (z 0)) ({Y i} : Multiset _)).sum =
              ∑ i : Fin n, DPTheory.signBool (Y i 0) :=
            Finset.sum_congr rfl fun i _ => by simp
          rw [hsimp, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
        have hpop_val : popMean 1 γ θ 0 = 2 * γ * DPTheory.signBool (θ 0) := by
          unfold popMean; simp
        rw [hest_val, hpop_val]
        have hdiff : (1 / (n : ℝ)) * ∑ i : Fin n, c * DPTheory.signBool (Y i 0) -
            2 * γ * DPTheory.signBool (θ 0) =
            (1 / (n : ℝ)) * ∑ i : Fin n, ξ (Y i) := by
          unfold ξ
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hn_pos.ne']
        rw [hdiff]
      · intro wh _ hne; rw [ite_eq_right_iff.mpr fun h => absurd h hne, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    unfold popMSE
    simp_rw [hD_eq]
    have hmul_D : ∀ D : Fin n → (Fin 1 → Bool),
        (∏ i : Fin n, biasedProd γ θ (D i)) *
          (∑ Y : Fin n → (Fin 1 → Bool),
            (∏ i : Fin n, pmfReal (qaryRRPMF (Fin 1 → Bool) 1 (D i)) (Y i)) *
              ((1 / (n : ℝ)) * ∑ i : Fin n, ξ (Y i)) ^ 2) =
        ∑ Y : Fin n → (Fin 1 → Bool),
          (∏ i : Fin n, biasedProd γ θ (D i) * pmfReal (qaryRRPMF (Fin 1 → Bool) 1 (D i)) (Y i)) *
            ((1 / (n : ℝ)) * ∑ i : Fin n, ξ (Y i)) ^ 2 := by
      intro D
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun Y _ => ?_
      rw [Finset.prod_mul_distrib]; ring
    simp_rw [hmul_D]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Y _ => ?_
    rw [← Finset.sum_mul]
    congr 1
    exact (Fintype.prod_sum (fun i z => biasedProd γ θ z * pmfReal (qaryRRPMF (Fin 1 → Bool) 1 z) (Y i))).symm
  have hξ_mean : ∑ y : Fin 1 → Bool, q y * ξ y = 0 := by
    unfold ξ
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq_sum1, one_mul, hq_mean, sub_self]
  have hξ_sq_le : ∑ y : Fin 1 → Bool, q y * (ξ y) ^ 2 ≤ c ^ 2 := by
    have hexp : ∀ y : Fin 1 → Bool, q y * (ξ y) ^ 2 =
        q y * (c * DPTheory.signBool (y 0)) ^ 2 -
          4 * γ * DPTheory.signBool (θ 0) * (q y * (c * DPTheory.signBool (y 0))) +
          (2 * γ * DPTheory.signBool (θ 0)) ^ 2 * q y := fun y => by unfold ξ; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hq_sq, hq_mean, hq_sum1]
    nlinarith [sq_nonneg (2 * γ * DPTheory.signBool (θ 0))]
  have hvar_eq : (∑ Y : Fin n → (Fin 1 → Bool), (∏ i : Fin n, q (Y i)) *
        ((1 / (n : ℝ)) * ∑ i : Fin n, ξ (Y i)) ^ 2) =
      (1 / (n : ℝ)) * ∑ y : Fin 1 → Bool, q y * (ξ y) ^ 2 := by
    have hsq_exp : ∀ Y : Fin n → (Fin 1 → Bool),
        (∏ i : Fin n, q (Y i)) * ((1 / (n : ℝ)) * ∑ i : Fin n, ξ (Y i)) ^ 2 =
          (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n,
            (∏ r : Fin n, q (Y r)) * (ξ (Y i) * ξ (Y j)) := by
      intro Y
      have h1 : (∑ i : Fin n, ξ (Y i)) ^ 2 = ∑ i : Fin n, ∑ j : Fin n, ξ (Y i) * ξ (Y j) := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
      rw [mul_pow, h1, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hsq_exp]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hpair : ∀ i : Fin n,
        (∑ Y : Fin n → (Fin 1 → Bool), ∑ j : Fin n,
          (∏ r : Fin n, q (Y r)) * (ξ (Y i) * ξ (Y j))) =
        ∑ y : Fin 1 → Bool, q y * (ξ y) ^ 2 := by
      intro i
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single i]
      · have hdiag := sum_prod_eval (fun _ : Fin n => q) (fun _ => hq_sum1) i (fun y => (ξ y) ^ 2)
        simpa [sq] using hdiag
      · intro j _ hne
        let p' : Fin n → (Fin 1 → Bool) → ℝ := fun r y =>
          if r = i then q y * ξ y else if r = j then q y * ξ y else q y
        have hprod : ∀ Y : Fin n → (Fin 1 → Bool),
            (∏ r : Fin n, q (Y r)) * (ξ (Y i) * ξ (Y j)) = ∏ r : Fin n, p' r (Y r) := by
          intro Y
          have h1 := (Finset.mul_prod_erase Finset.univ (fun r => q (Y r)) (Finset.mem_univ i)).symm
          have h2 := (Finset.mul_prod_erase (Finset.univ.erase i) (fun r => q (Y r))
            (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)).symm
          have h3 := (Finset.mul_prod_erase Finset.univ (fun r => p' r (Y r)) (Finset.mem_univ i)).symm
          have h4 := (Finset.mul_prod_erase (Finset.univ.erase i) (fun r => p' r (Y r))
            (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)).symm
          have hrest : ∏ r ∈ (Finset.univ.erase i).erase j, p' r (Y r) =
              ∏ r ∈ (Finset.univ.erase i).erase j, q (Y r) :=
            Finset.prod_congr rfl fun r hr => by
              have hrj := Finset.ne_of_mem_erase hr
              have hri := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)
              simp [p', hri, hrj]
          rw [h1, h2, h3, h4, hrest]
          simp only [p', ↓reduceIte, hne]
          ring
        simp_rw [hprod]
        rw [← Fintype.prod_sum p']
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        simp [p', hξ_mean]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    simp_rw [hpair, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']
  rw [hpop_eq, hvar_eq]
  calc (1 / (n : ℝ)) * ∑ y : Fin 1 → Bool, q y * (ξ y) ^ 2
      ≤ (1 / (n : ℝ)) * c ^ 2 := mul_le_mul_of_nonneg_left hξ_sq_le (by positivity)
    _ ≤ (1 / (n : ℝ)) * 5 := mul_le_mul_of_nonneg_left hc_sq_le (by positivity)
    _ = 5 / (n : ℝ) := by ring

/-- **Non-Vacuity Witness 8 (Corollary 1 Uniform Population-MSE Accuracy Hypothesis Satisfiable)**:
At `d = 1`, `n = 1000`, `k = 1`, `ε = 1`, `δ = 0`, `C = 5` (`n ≥ 200 C`, `d ≤ n² ε² / (200 C)`),
1-message binary randomized response `qaryRRShuffleProtocol (Fin 1 → Bool) 1000 1` with the
debiased histogram estimator satisfies `(1, 0)`-shuffle DP AND achieves
`popMSE ≤ 5 * (1 / 1000 + 1 / (1000^2 * 1^2))` uniformly over all `γ ∈ (0, 1/2)` and `θ`,
directly instantiating `cor_1_optimal_message_bound_pop_no_delta`. -/
theorem witness_cor1_pop_no_delta_hypotheses_satisfiable :
    ∃ (P : ShuffleProtocol (Fin 1 → Bool) Unit (Fin 1 → Bool) 1000 1)
      (est : Unit → BoundedMultiset (Fin 1 → Bool) (1000 * 1) → Unit → (Fin 1 → ℝ)),
      P.IsShuffleDP 1 0 ∧
      (∀ (γ : ℝ), 0 < γ → γ < 1 / 2 → ∀ θ : Fin 1 → Bool,
        popMSE P (PMF.pure ()) est γ θ ≤ 5 * (1 / (1000 : ℝ) + (1 : ℝ) / ((1000 : ℝ) ^ 2 * 1 ^ 2))) ∧
      (1 / (2048 * (5 : ℝ))) * (min ((1000 : ℝ) * 1 ^ 2) (1 : ℝ) / Real.log (Real.exp 1 * (1000 : ℝ))) ≤ (1 : ℝ) := by
  let P := qaryRRShuffleProtocol (Fin 1 → Bool) 1000 1
  let c : ℝ := (Real.exp 1 + 1) / (Real.exp 1 - 1)
  let est : Unit → BoundedMultiset (Fin 1 → Bool) (1000 * 1) → Unit → (Fin 1 → ℝ) :=
    fun _ h _ _ => (c / (1000 : ℝ)) * (h.val.map (fun z => DPTheory.signBool (z 0))).sum
  have hDP : P.IsShuffleDP 1 0 := witness_qaryRR_shuffleProtocol_isShuffleDP _ 1000 (by norm_num)
  have hacc : ∀ (γ : ℝ), 0 < γ → γ < 1 / 2 → ∀ θ : Fin 1 → Bool,
      popMSE P (PMF.pure ()) est γ θ ≤ 5 * (1 / (1000 : ℝ) + (1 : ℝ) / ((1000 : ℝ) ^ 2 * 1 ^ 2)) := by
    intro γ hγ0 hγ1 θ
    have h1 := rr_popMSE_le_five_div_n 1000 (by decide) γ hγ0 hγ1 θ
    have h2 : (5 : ℝ) / (1000 : ℝ) ≤ 5 * (1 / (1000 : ℝ) + (1 : ℝ) / ((1000 : ℝ) ^ 2 * 1 ^ 2)) := by norm_num
    exact h1.trans h2
  have hcor := cor_1_optimal_message_bound_pop_no_delta (n := 1000) (d := 1) (k := 1)
    (by decide) (by decide) (by decide) P (PMF.pure ()) est
    (ε := 1) (δ := 0) (C := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hDP (by norm_num) (by norm_num) (by simpa using hacc)
  exact ⟨P, est, hDP, hacc, by simpa using hcor⟩

end NonVacuityAndNegativeControls

end Paper13
end DPTheory

/-!
## Automated Axiom & Hygiene Gate

Verifies that every local declaration in `Paper13_ShuffleDP` uses ONLY the standard Lean 4
axioms `{propext, Classical.choice, Quot.sound}` and introduces zero user-written `unsafe`,
`partial`, `opaque`, `axiom`, `@[implemented_by]`, or `@[extern]` declarations. Nothing is
declared after this gate.
-/

#print axioms DPTheory.Paper13.ShuffleProtocol.IsShuffleDP.padded
#print axioms DPTheory.Paper13.choose_nk_k_lt_half_exp
#print axioms DPTheory.Paper13.pow_le_choose_nk_k
#print axioms DPTheory.Paper13.log_gamma_add_one_lt_L
#print axioms DPTheory.Paper13.lemma1_public_coin_domination
#print axioms DPTheory.Paper13.lemma2_q_redistribution_clipping
#print axioms DPTheory.Paper13.lemma3_biased_level1
#print axioms DPTheory.Paper13.lemma4_chi2_contraction
#print axioms DPTheory.Paper13.thm_1_biased_vector_mean_mse
#print axioms DPTheory.Paper13.thm_A1_sharpened_pop_mse_logGamma
#print axioms DPTheory.Paper13.thm_A1_sharpened_pop_mse
#print axioms DPTheory.Paper13.thm_A1_sharpened_emp_mse_logGamma
#print axioms DPTheory.Paper13.thm_A1_sharpened_emp_mse
#print axioms DPTheory.Paper13.cor_1_optimal_message_bound_pop
#print axioms DPTheory.Paper13.cor_1_optimal_message_bound_pop_no_delta
#print axioms DPTheory.Paper13.cor_1_optimal_message_bound_emp
#print axioms DPTheory.Paper13.cor_1_optimal_message_bound_emp_no_delta
#print axioms DPTheory.Paper13.cor_2_d_eq_n_separation
#print axioms DPTheory.Paper13.cor_3_polylog_bit_separation
#print axioms DPTheory.Paper13.hoeffding_bernoulli_upper
#print axioms DPTheory.Paper13.hoeffding_bernoulli_lower
#print axioms DPTheory.Paper13.prop_1_unbiased_level1
#print axioms DPTheory.Paper13.prop_1_selection_chi2
#print axioms DPTheory.Paper13.thm_2_attribute_selection_dist
#print axioms DPTheory.Paper13.thm_2_attribute_selection_emp
#print axioms DPTheory.Paper13.cor_4_selection_separation
#print axioms DPTheory.Paper13.rem_2_selection_boundary_ties
#print axioms DPTheory.Paper13.cor_4_selection_emp_at_D_eq_n_sq
#print axioms DPTheory.Paper13.parseval_boolean_cube
#print axioms DPTheory.Paper13.parity_chi2_contraction
#print axioms DPTheory.Paper13.thm_3_parity_learning
#print axioms DPTheory.Paper13.estMSEAtENN_pushforward
#print axioms DPTheory.Paper13.sqL2Dist_barycenter_le_lintegral
#print axioms DPTheory.Paper13.thm_1_biased_vector_mean_mse_arbitrary_analyzer
#print axioms DPTheory.Paper13.thm_A1_sharpened_pop_mse_arbitrary_analyzer
#print axioms DPTheory.Paper13.thm_A1_sharpened_emp_mse_arbitrary_analyzer
#print axioms DPTheory.Paper13.cor_1_optimal_message_bound_pop_arbitrary_analyzer
#print axioms DPTheory.Paper13.cor_1_optimal_message_bound_pop_no_delta_arbitrary_analyzer
#print axioms DPTheory.Paper13.cor_1_optimal_message_bound_emp_arbitrary_analyzer
#print axioms DPTheory.Paper13.cor_1_optimal_message_bound_emp_no_delta_arbitrary_analyzer
#print axioms DPTheory.Paper13.exists_finite_seed_realizing_kernel
#print axioms DPTheory.Paper13.thm_2_attribute_selection_dist_kernel
#print axioms DPTheory.Paper13.thm_2_attribute_selection_emp_kernel
#print axioms DPTheory.Paper13.thm_3_parity_learning_kernel
#print axioms DPTheory.Paper13.thm_4_part1_domination_barrier
#print axioms DPTheory.Paper13.thm_4_part2_ikos_failure_on_n_div_3
#print axioms DPTheory.Paper13.binomial_half_approxDP
#print axioms DPTheory.Paper13.probApproxDP_of_tvFin_close
#print axioms DPTheory.Paper13.rem_asymmetric_2msg_extreme
#print axioms DPTheory.Paper13.parseval_zmod
#print axioms DPTheory.Paper13.card_functions_with_fiber_sizes
#print axioms DPTheory.Paper13.ikos_freq_profile_sum_le
#print axioms DPTheory.Paper13.stirling_factorial_upper_bound
#print axioms DPTheory.Paper13.ikos_analytic_tv_bound
#print axioms DPTheory.Paper13.thm_4_part2_ikos_privacy_on_n
#print axioms DPTheory.Paper13.zero_measure_not_probApproxDP
#print axioms DPTheory.Paper13.witness_const_shuffleProtocol_isShuffleDP
#print axioms DPTheory.Paper13.witness_thm1_hypotheses_satisfiable
#print axioms DPTheory.Paper13.witness_rr_1msg_shuffleProtocol_isShuffleDP
#print axioms DPTheory.Paper13.witness_ikos_failure_n3_k100
#print axioms DPTheory.Paper13.negcontrol_noiseless_identity_not_shuffleDP
#print axioms DPTheory.Paper13.negcontrol_delta_one_allows_noiseless_exact_mean
#print axioms DPTheory.Paper13.negcontrol_delta_one_violates_emp_mse_bound
#print axioms DPTheory.Paper13.witness_ikos_simultaneous_gap
#print axioms DPTheory.Paper13.witness_qaryRR_shuffleProtocol_isShuffleDP
#print axioms DPTheory.Paper13.witness_thm2_selection_dist_hypotheses_satisfiable
#print axioms DPTheory.Paper13.witness_thm3_parity_hypotheses_satisfiable
#print axioms DPTheory.Paper13.witness_cor1_pop_no_delta_hypotheses_satisfiable

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  for (c, ci) in env.constants.map₂.toList do
    if ci.isUnsafe && !(c.toString.endsWith ".ctorIdx._impl") then
      throwError "Paper13 audit gate failed: unsafe declaration {c}"
    if ci.isPartial && !(c.toString.endsWith "._unsafe_rec") then
      throwError "Paper13 audit gate failed: partial declaration {c}"
    if let some impl := Lean.Compiler.getImplementedBy? env c then
      unless impl == c.str "_impl" && c.toString.endsWith ".ctorIdx" do
        throwError "Paper13 audit gate failed: @[implemented_by] declaration {c} -> {impl}"
    if Lean.isExtern env c then
      throwError "Paper13 audit gate failed: @[extern] declaration {c}"
    match ci with
    | .axiomInfo _ =>
      throwError "Paper13 audit gate failed: custom axiom {c} declared in module"
    | .opaqueInfo _ =>
      throwError "Paper13 audit gate failed: opaque declaration {c} declared in module"
    | _ => pure ()
    let axioms ← liftCoreM <| Lean.collectAxioms c
    for ax in axioms do
      if !allowed.contains ax then
        throwError "Paper13 audit gate failed: {c} depends on disallowed axiom {ax}"
    checked := checked + 1
  if checked == 0 then
    throwError "Paper13 audit gate failed: no declarations checked"
  logInfo m!"Paper13_ShuffleDP automated axiom gate PASSED: {checked} declarations checked; all axioms ⊆ \{propext, Classical.choice, Quot.sound}; zero user-written unsafe/partial/opaque/implemented_by/extern (exempting only compiler-generated ._unsafe_rec and *.ctorIdx._impl)."
