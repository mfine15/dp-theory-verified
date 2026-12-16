/-
Copyright (c) 2026 DPTheory Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DPTheory
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Probability.Moments.SubGaussian
meta import Lean.Util.CollectAxioms

/-!
# Private online learning, selected results for problem 29

This is a partial formalization of *Adaptive Lower Bounds for Private Online
Prediction from Experts and Proper Online Classification, with Companion
Analysis of Continual-Release OCO*. All results below are proved in this file
from DPTheory and Mathlib.

* Sections 3–4. `Causal` and `OnlineGame` impose distributional prefix
  causality. `Neighbors` allows one fixed exceptional round between legal
  feedback strategies. A learner is represented by its family of transcript
  laws. The realizable bound `adaptiveExperts` needs only privacy and uses
  B blocks of K rounds with n^B discrete experts. From block two onward the
  target depends on earlier predictions. `logBudget` and `realizableLogLower`
  give the half-horizon regime under Kε ≤ min(log(n/4), log(1/(4Kδ))).
* `Adaptive.sharp` treats arbitrary causal private full-simplex transcripts
  against legal strategies differing in one round. For T ≥ 64, N ≥ (64T)^2,
  0 < ε ≤ 1 and δ ≤ ε/(4√T), a deterministic burn strategy forces at least
  min(T, √(T log N) + √T log(N)/ε)/18432 - 2 expected binary regret.
  `Adaptive.sharpRate` removes the additive slack with a complementary
  first-round pair, giving the same minimum divided by 92160.
  The constants differ from the paper. We use integer symmetric Beta shapes,
  integrate out each bias, and bound the count of good empirical columns
  by its variance. `Adaptive.burnLower` gives the underlying parameterized
  bound. `Adaptive.example4096` certifies 80 expected regret in 4096 rounds.
  This proof does not give the explicit N ≥ 200T theorem or the user-level
  corollary.
* Section 5. `properClassification` presents binary vectors labelled false
  to coordinate projections. `littlestone` proves the exact dimension when
  n^B = 2^d. The rate is that of the realizable construction above.
* Section 7, oblivious OLO. `betaStein` uses the exact normalized Beta(2,2)
  density on [-1,1]. `obliviousStein` bounds Bayesian regret for conditional
  i.i.d. binary signs. `scalarOLO` and `scalarExpectedRegret` extract a fixed stream with regret at
  least min(T,1/ε)/32 on the one-dimensional ball. The loss is minus the
  sign times the action. `pred` expresses its mean via a [0,1] rescaling.
* Section 7, Algorithm 2. `rawZCDP` covers the joint Gaussian tree and dummy
  nodes. `paddedPrivacy` and `paddedCausal` cover the action transcript.
  `paddedRegret` proves the scalar oblivious bound r/2 + T/(2r) +
  2 sqrt((L+1)v) for inverse learning rate r, node variance v and T ≤ 2^L.
  `paddedSupport` checks action feasibility and `paddedFTRL` sets r = sqrt(T).
  The tree uses L+1 levels including the root. `commonLaw` transfers expected
  loss to one perturbation without equating the two joint laws.
* `VectorTree` uses EuclideanSpace ℝ (Fin d) with unit-ball subtypes for
  both gradients and actions. `VectorTree.paddedFTRL` proves action privacy,
  prefix causality and regret ≤ √T + 2√(d(L+1)v). `VectorTree.jointZCDP`
  applies to the joint release before postprocessing. `VectorTree.productStein`
  uses independent Beta(2,2) columns. Removing an entire row gives the
  centered cross terms in `VectorTree.decoupled`. `VectorTree.expectedRegret`
  proves min(T,√d/ε)/32 and `VectorTree.lower` combines this with a separate
  √T/2 random-walk lower bound. The witnesses use d = 2 and d = 4.
* `DyadicAttack.allRates` compares the constant and level-one attacks for
  every inverse learning rate r > 0. With full depth L+2, the regret lower
  bound is min(T/D², √(Tσ)/D)/4194304, where D = 1 without padding and
  D = √(L+2) with padding. The numerical constants are weaker than in the
  paper. `sharedNode` and `paddingCounts` prove the prefix decompositions.
  `states` propagates the joint law of the coarse tree and cumulative gradient
  at block boundaries. `transition` identifies the fourth-round loss using
  the third action. We compute expected regret to fixed comparators directly
  in this block simulation. We do not construct a coupling to a separate
  joint law of the entire adaptive action transcript.
* `SpecAuditWitnesses` includes input-dependent, causal randomized-response
  examples, numerical bounds, and failure cases. Input-independent learners
  may be private and causal. `independentRejected` rules out low regret.
* Outside scope here are stochastic classification, blocked OGD and Hedge,
  FTPL and the discussion of open problems.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal BigOperators

namespace DPTheory.PrivateOnlineLearning
noncomputable section

/-- Equality in law of every output prefix, including the action before the next input. -/
def Causal {T : ℕ} {X A : Type} [MeasurableSpace A]
    (M : (Fin T → X) → Measure (Fin T → A)) : Prop :=
  ∀ t : Fin T, ∀ x y, (∀ i, i < t → x i = y i) →
    (M x).map (fun a (i : Set.Iic t) => a i) =
    (M y).map (fun a (i : Set.Iic t) => a i)

section Experts
variable {B K n : ℕ} [NeZero n]
abbrev Word (B n : ℕ) := Fin B → Fin n
abbrev Play (B K n : ℕ) := Fin B → Fin K → Word B n
abbrev Game (B K n : ℕ) := Fin B → Fin K → Play B K n → Word B n → Bool

/-- Strategies use only earlier actions in lexicographic time. -/
def Legal (g : Game B K n) : Prop :=
  ∀ b t a a', (∀ j i, j < b ∨ j = b ∧ i < t → a j i = a' j i) →
    g b t a = g b t a'

def Neighbors (g h : Game B K n) : Prop :=
  Legal g ∧ Legal h ∧ ∃ b t, ∀ j i, (j,i) ≠ (b,t) → g j i = h j i

def OnlineGame (M : Game B K n → Measure (Play B K n)) : Prop :=
  ∀ b t g h, Legal g → Legal h →
    (∀ j i, j < b ∨ j = b ∧ i < t → g j i = h j i) →
    (M g).map (fun a (p : {p : Fin B × Fin K // p.1 < b ∨ p.1 = b ∧ p.2 ≤ t}) =>
      a p.val.1 p.val.2) =
    (M h).map (fun a (p : {p : Fin B × Fin K // p.1 < b ∨ p.1 = b ∧ p.2 ≤ t}) =>
      a p.val.1 p.val.2)

/-- The correct symbol is shifted by a past action. -/
def shift (b : Fin B) (a : Play B K n) : Fin n :=
  ∑ j : Fin B, if j < b then ∑ i : Fin K, a j i b else 0

def challenge (x : Word B n) : Game B K n :=
  fun b _ a w => decide (w b ≠ x b + shift b a)

lemma shift_eq {b : Fin B} {a a' : Play B K n}
    (h : ∀ j i, j < b → a j i = a' j i) : shift b a = shift b a' := by
  apply sum_congr rfl
  intro j _
  split_ifs with hj
  · exact sum_congr rfl fun i _ => by rw [h j i hj]
  · rfl

lemma challenge_legal (x : Word B n) : Legal (challenge (K := K) x) := by
  intro b t a a' h
  unfold challenge
  rw [shift_eq (b := b) (a := a) (a' := a') (fun j i hj => h j i (.inl hj))]

theorem realizable (x : Word B n) (a : Play B K n) :
    ∃ w, ∀ b t, challenge x b t a w = false := by
  exact ⟨fun b => x b + shift b a, fun b t => by simp [challenge]⟩

lemma blockChain (x : Word B n) (b : Fin B) (v : Fin n) :
    AdjChain (Neighbors (K := K)) K (challenge (Function.update x b v)) (challenge x) := by
  let G : ℕ → Game B K n := fun m j i =>
    if i.val < m then challenge (Function.update x b v) j i else challenge x j i
  have lg : ∀ m, Legal (G m) := by
    intro m j i a a' h
    unfold G
    split_ifs <;> exact challenge_legal _ j i a a' h
  have aux : ∀ m, m ≤ K → AdjChain Neighbors m (G m) (challenge x) := by
    intro m hm
    induction m with
    | zero =>
      have : G 0 = challenge x := by ext; simp [G]
      rw [this]
      exact .refl _
    | succ m ih =>
      refine .step ⟨lg _, lg _, b, ⟨m, hm⟩, ?_⟩ (ih (by omega))
      intro j i h
      by_cases hj : j = b
      · have : i.val ≠ m := fun e => h (Prod.ext hj (Fin.ext e))
        simp [G, show i.val < m + 1 ↔ i.val < m by omega]
      · unfold G; split_ifs <;> funext a w <;> simp [challenge, Function.update_of_ne hj]
  have e : G K = challenge (Function.update x b v) := by
    funext j i
    simp [G]
  rw [← e]
  exact aux K le_rfl

def hit (b : Fin B) (t : Fin K) (v : Fin n) (a : Play B K n) : ℝ :=
  if a b t b - shift b a = v then 1 else 0

def score (M : Game B K n → Measure (Play B K n)) (x : Word B n) (b : Fin B) (t : Fin K) :=
  ∫ a, hit b t (x b) a ∂M (challenge x)

def mistakes (M : Game B K n → Measure (Play B K n)) (x : Word B n) :=
  ∑ b, ∑ t, (1 - score M x b t)

lemma loss_eq (x : Word B n) (b : Fin B) (t : Fin K) (a : Play B K n) :
    1 - hit b t (x b) a = if challenge x b t a (a b t) then 1 else 0 := by
  simp [hit, challenge, sub_eq_iff_eq_add]
  split <;> simp_all

omit [NeZero n] in
lemma avg_update (b : Fin B) (f : Word B n → ℝ) :
    ∑ x : Word B n, ∑ v : Fin n, f (Function.update x b v) = ∑ x, (n : ℝ) * f x := by
  let swap : Word B n × Fin n → Word B n × Fin n :=
    fun p => (Function.update p.1 b p.2, p.1 b)
  have inv : Function.Involutive swap := fun p => by simp [swap]
  simpa [Fintype.sum_prod_type, Function.Involutive.toPerm, swap, nsmul_eq_mul] using
    (Equiv.sum_comp inv.toPerm fun p => f p.1)

def slack (K : ℕ) (ε δ : ℝ) := (∑ j ∈ range K, Real.exp (j * ε)) * δ

theorem adaptiveExperts {M : Game B K n → Measure (Play B K n)} {ε δ : ℝ}
    (dp : ProbApproxDP M Neighbors ε δ) :
    ∃ x : Word B n, Legal (challenge (K := K) x) ∧
      (∀ a : Play B K n, ∃ w, ∀ b t, challenge x b t a w = false) ∧
      B * (K : ℝ) * (1 - (Real.exp (K * ε) / n + slack K ε δ)) ≤ mistakes M x := by
  let c := Real.exp (K * ε) / n + slack K ε δ
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have := dp.1
  have d0 : 0 ≤ slack K ε δ := mul_nonneg (sum_nonneg fun _ _ => (Real.exp_pos _).le) dp.2.2.1
  have step (b : Fin B) (t : Fin K) (x : Word B n) :
      ∑ v, score M (Function.update x b v) b t ≤ n * c := by
    let μ := M (challenge x)
    have : IsProbabilityMeasure μ := dp.1 _
    have total : ∑ v, ∫ a, hit b t v a ∂μ = 1 := by
      rw [← integral_finsetSum]
      · simp [hit]
      · exact fun _ _ => Integrable.of_finite
    calc
      _ ≤ ∑ v, (Real.exp (K * ε) * (∫ a, hit b t v a ∂μ) + slack K ε δ) := by
        refine sum_le_sum fun v _ => ?_
        unfold score
        rw [Function.update_self]
        exact integral_le_of_approxDP_pair d0
          (dp.2.2.2.group_privacy dp.2.2.1 K _ _ (blockChain x b v))
          (measurable_of_finite _) (by intro a; unfold hit; split <;> norm_num)
          (by intro a; unfold hit; split <;> norm_num)
      _ = _ := by
        rw [sum_add_distrib, ← mul_sum, total]
        simp [c, nsmul_eq_mul]
        field_simp
  have bound (b : Fin B) (t : Fin K) :
      ∑ x, score M x b t ≤ ∑ _x : Word B n, c := by
    have H := sum_le_sum (s := univ) (fun x _ => step b t x)
    rw [avg_update b (fun x => score M x b t), ← mul_sum, ← mul_sum] at H
    exact le_of_mul_le_mul_left H (by positivity)
  by_contra! h
  have H := sum_lt_sum_of_nonempty (univ_nonempty (α := Word B n))
    (fun x _ => h x (challenge_legal x) (realizable x))
  apply (not_le_of_gt H)
  unfold mistakes
  rw [sum_comm]
  calc
    _ = ∑ _b : Fin B, ∑ _t : Fin K, ∑ _x : Word B n, (1 - c) := by
      simp [nsmul_eq_mul, c]; ring
    _ ≤ _ := by
      refine sum_le_sum fun b _ => ?_
      rw [sum_comm (s := (univ : Finset (Word B n)))]
      refine sum_le_sum fun t _ => ?_
      rw [sum_sub_distrib, sum_sub_distrib]
      exact sub_le_sub_left (bound b t) _

/-- Proper hypotheses are the coordinate projections. Each presented vector is
labelled false. The mistake is the corresponding bit. -/
def projection (w : Word B n) (z : Word B n → Bool) := z w

def properLoss (g : Game B K n) (a : Play B K n) (b : Fin B) (t : Fin K) : ℝ :=
  if projection (a b t) (g b t a) ≠ false then 1 else 0

def Shatters (B n d : ℕ) :=
  ∃ tree : Fin d → (Fin d → Bool) → Word B n → Bool,
    (∀ i x y, (∀ j, j < i → x j = y j) → tree i x = tree i y) ∧
    ∀ x, ∃ w, ∀ i, projection w (tree i x) = x i

omit [NeZero n] in
theorem littlestone {d : ℕ} (card : n^B = 2^d) :
    Shatters B n d ∧ ∀ k, Shatters B n k → k ≤ d := by
  have hc : Fintype.card (Word B n) = Fintype.card (Fin d → Bool) := by
    simp [Word, card]
  constructor
  · let e := Fintype.equivOfCardEq hc
    exact ⟨fun i _ w => e w i, fun _ _ _ _ => rfl, fun x =>
      ⟨e.symm x, fun i => by simp [projection]⟩⟩
  rintro k ⟨tree, ht, hw⟩
  choose w hw using hw
  have inj : Function.Injective w := by
    intro x y he
    funext i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      rw [← hw x i, ← hw y i, he, ht i x y ih]
  have h := Fintype.card_le_of_injective w inj
  rw [hc] at h
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
  exact (pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp h

theorem properClassification {M : Game B K n → Measure (Play B K n)} {ε δ : ℝ}
    (dp : ProbApproxDP M Neighbors ε δ) :
    ∃ g : Game B K n, Legal g ∧ (∀ a, ∃ w, ∀ b t, projection w (g b t a) = false) ∧
    B * (K : ℝ) * (1 - (Real.exp (K * ε) / n + slack K ε δ)) ≤
      ∑ b, ∑ t, ∫ a, properLoss g a b t ∂M g := by
  obtain ⟨x, hl, hr, h⟩ := adaptiveExperts dp
  refine ⟨challenge x, hl, hr, h.trans_eq ?_⟩
  have := dp.1
  refine sum_congr rfl fun b _ => sum_congr rfl fun t _ => ?_
  have eq : (fun a : Play B K n => properLoss (challenge x) a b t) = fun a : Play B K n => 1 - hit b t (x b) a := by
    funext a
    simp [properLoss, projection, loss_eq]
  change 1 - score M x b t = ∫ a, properLoss (challenge x) a b t ∂M (challenge x)
  simp_rw [show ∀ a : Play B K n, properLoss (challenge x) a b t = 1 - hit b t (x b) a from
    fun a => congrFun eq a]
  rw [integral_sub (integrable_const _) Integrable.of_finite]
  simp [score]

omit [NeZero n] in
theorem logBudget {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ) (hk : 0 < K)
    (hn : 0 < n) (h : K * ε ≤ min (Real.log (n / 4 : ℝ)) (Real.log (1 / (4 * K * δ)))) :
    Real.exp (K * ε) / n + slack K ε δ ≤ 1/2 := by
  have a := (Real.le_log_iff_exp_le (by positivity)).mp (le_min_iff.mp h).1
  have b := (Real.le_log_iff_exp_le (by positivity)).mp (le_min_iff.mp h).2
  have c : slack K ε δ ≤ (K * Real.exp (K * ε)) * δ := by
    apply mul_le_mul_of_nonneg_right _ hδ.le
    simpa [nsmul_eq_mul] using sum_le_sum (s := range K)
      (fun j hj => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (show (j : ℝ) ≤ K by exact_mod_cast (mem_range.mp hj).le) hε))
  have e : Real.exp (K * ε) / n ≤ 1/4 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  linarith [(le_div_iff₀ (by positivity)).mp b]

/-- The expected loss of a proper learner with arbitrary legal adaptive
inputs is an integral over its full interaction transcript. -/
theorem expectedMistakes {M : Game B K n → Measure (Play B K n)}
    (x : Word B n) [IsProbabilityMeasure (M (challenge x))] :
    mistakes M x = ∫ a, ∑ b, ∑ t, properLoss (challenge x) a b t ∂M (challenge x) := by
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  refine sum_congr rfl fun b _ => ?_
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  refine sum_congr rfl fun t _ => ?_
  have eq (a : Play B K n) : properLoss (challenge x) a b t = 1 - hit b t (x b) a := by
    simp [properLoss, projection, loss_eq]
  simp_rw [eq]
  rw [integral_sub (integrable_const _) Integrable.of_finite]
  simp [score]

/-- An explicit realizable lower bound for all online private transcript laws.
The online condition also holds for the concrete learner in gameNonvacuous. -/
theorem realizableLogLower {M : Game B K n → Measure (Play B K n)} {ε δ : ℝ}
    (dp : ProbApproxDP M Neighbors ε δ) (hd : 0 < δ) (hk : 0 < K)
    (budget : K * ε ≤ min (Real.log (n / 4 : ℝ)) (Real.log (1 / (4 * K * δ)))) :
    ∃ g : Game B K n, Legal g ∧ (∀ a, ∃ w, ∀ b t, g b t a w = false) ∧
      B * (K : ℝ) / 2 ≤ ∫ a, ∑ b, ∑ t, properLoss g a b t ∂M g := by
  have := dp.1
  obtain ⟨x, hl, hr, h⟩ := adaptiveExperts dp
  refine ⟨challenge x, hl, hr, ?_⟩
  rw [← expectedMistakes]
  refine le_trans ?_ h
  have c := logBudget dp.2.1 hd hk (NeZero.pos n) budget
  linarith [mul_le_mul_of_nonneg_left c (show 0 ≤ B * (K : ℝ) by positivity)]

end Experts

section Transfer
variable {Ω : Type} [MeasurableSpace Ω] {μ ν : Measure Ω}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {ε δ M : ℝ}

lemma scaledTransfer (dp : EpsDeltaClose μ ν ε δ) (hd : 0 ≤ δ) (hm : 0 < M)
    {f : Ω → ℝ} (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ M) :
    (∫ x, f x ∂μ) ≤ Real.exp ε * (∫ x, f x ∂ν) + δ*M := by
  have h := integral_le_of_approxDP_pair hd dp (hf.div_const M)
    (fun x => div_nonneg (h0 x) hm.le) (fun x => (div_le_one hm).mpr (h1 x))
  rw [integral_div, integral_div, ← mul_div_assoc, div_le_iff₀ hm, add_mul,
    div_mul_cancel₀ _ hm.ne'] at h
  exact h

theorem transferDifference (dp : EpsDeltaClose μ ν ε δ) (rev : EpsDeltaClose ν μ ε δ)
    (he : 0 ≤ ε) (he' : ε ≤ 1) (hd : 0 ≤ δ) (hm : 0 < M)
    {f : Ω → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ M) :
    (∫ x, f x ∂μ) - (∫ x, f x ∂ν) ≤ 2*ε*Real.sqrt (∫ x, f x ^ 2 ∂ν) + 2*δ*M := by
  let p := fun x => max (f x) 0
  let n := fun x => max (-f x) 0
  have hp : Measurable p := hf.max measurable_const
  have hn : Measurable n := hf.neg.max measurable_const
  have bp (x) : p x ≤ M := max_le (le_trans (le_abs_self _) (hb x)) hm.le
  have bn (x) : n x ≤ M := max_le (le_trans (neg_le_abs _) (hb x)) hm.le
  have plus := scaledTransfer dp hd hm hp (fun _ => le_max_right _ _) bp
  have minus := scaledTransfer rev hd hm hn (fun _ => le_max_right _ _) bn
  have ip (ξ : Measure Ω) [IsProbabilityMeasure ξ] : Integrable p ξ :=
    Integrable.of_bound hp.aestronglyMeasurable M (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ p x from le_max_right _ _)]; exact bp x)
  have inn (ξ : Measure Ω) [IsProbabilityMeasure ξ] : Integrable n ξ :=
    Integrable.of_bound hn.aestronglyMeasurable M (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ n x from le_max_right _ _)]; exact bn x)
  have sub (ξ : Measure Ω) [IsProbabilityMeasure ξ] :
      (∫ x, f x ∂ξ) = (∫ x, p x ∂ξ) - ∫ x, n x ∂ξ := by
    rw [← integral_sub (ip ξ) (inn ξ)]
    congr 1; funext x; unfold p n; grind
  have av : (∫ x, p x ∂ν) + (∫ x, n x ∂ν) ≤ Real.sqrt (∫ x, f x ^ 2 ∂ν) := by
    have mem : MemLp (fun x => |f x|) 2 ν := MemLp.of_bound (show Measurable (fun x => |f x|) by fun_prop).aestronglyMeasurable M
      (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hb x)
    have var := variance_nonneg (fun x => |f x|) ν
    rw [variance_eq_sub mem] at var
    simp only [Pi.pow_apply, sq_abs] at var
    rw [← integral_add (ip ν) (inn ν), show (fun x => p x + n x) = fun x => |f x| by
      funext x; unfold p n; rw [abs_eq_max_neg]; grind]
    exact Real.le_sqrt_of_sq_le (sub_nonneg.mp var)
  have e : Real.exp ε ≤ 1 + 2*ε := by
    have m := convexOn_exp.2 (Set.mem_univ (1 : ℝ)) (Set.mem_univ 0)
      he (sub_nonneg.mpr he') (by ring)
    simp only [smul_eq_mul, mul_one, mul_zero, add_zero, Real.exp_zero] at m
    nlinarith [Real.exp_one_lt_d9]
  have nn : 0 ≤ ∫ x, n x ∂ν := integral_nonneg (fun _ => le_max_right _ _)
  have np : 0 ≤ ∫ x, p x ∂ν := integral_nonneg (fun _ => le_max_right _ _)
  have low : (2 - Real.exp ε) * (∫ x, n x ∂ν) - δ*M ≤ ∫ x, n x ∂μ := by
    apply le_of_mul_le_mul_left _ (Real.exp_pos ε)
    linarith [mul_nonneg (sq_nonneg (Real.exp ε - 1)) nn,
      mul_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr he)) (mul_nonneg hd hm.le)]
  rw [sub μ, sub ν]
  linarith [mul_le_mul_of_nonneg_right e (add_nonneg np nn),
    mul_le_mul_of_nonneg_left av he]

theorem expectationTransfer (dp : EpsDeltaClose μ ν ε δ) (rev : EpsDeltaClose ν μ ε δ)
    (he : 0 ≤ ε) (he' : ε ≤ 1) (hd : 0 ≤ δ) (hm : 0 < M)
    {f : Ω → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ M) (hz : (∫ x, f x ∂ν) = 0) :
    (∫ x, f x ∂μ) ≤ 2*ε*Real.sqrt (∫ x, f x ^ 2 ∂ν) + 2*δ*M := by
  simpa only [hz, sub_zero] using transferDifference dp rev he he' hd hm hf hb

end Transfer

section Burn
variable {T N : ℕ}

abbrev Simplex (N : ℕ) := {p : Fin N → ℝ // (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

def usage (p : Fin T → Simplex N) (t : ℕ) (i : Fin N) :=
  ∑ j : Fin T, if j.val < t then (p j).val i else 0

def burn (X : Fin T → Fin N → Bool) (p : Fin T → Simplex N) (t : Fin T) (i : Fin N) :=
  if usage p t.val i < 1 then X t i else true

def capped (p : Fin T → Simplex N) (i : Fin N) :=
  ∑ t : Fin T, if usage p t.val i < 1 then (p t).val i else 0

lemma burn_legal (X : Fin T → Fin N → Bool) (p q : Fin T → Simplex N) (t : Fin T)
    (e : ∀ j, j < t → p j = q j) : burn X p t = burn X q t := by
  funext i
  have eq : usage p t.val i = usage q t.val i := by
    refine sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rw [e j h]
    · rfl
  simp [burn, eq]

lemma usage_mass (p : Fin T → Simplex N) : ∑ i, usage p T i = T := by
  unfold usage
  rw [sum_comm]
  simp [fun j => (p j).property.2]

theorem burn_comparator (p : Fin T → Simplex N) (X : Fin T → Fin N → Bool)
    (good : Finset (Fin N)) (h : T < good.card) :
    ∃ i ∈ good, ∀ t, burn X p t i = X t i := by
  have few : ∃ i ∈ good, usage p T i < 1 := by
    by_contra! e
    have H := calc
      (good.card : ℝ) = ∑ _i ∈ good, (1 : ℝ) := by simp
      _ ≤ ∑ i ∈ good, usage p T i := sum_le_sum e
      _ ≤ ∑ i, usage p T i := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by
        intro i _ _
        unfold usage
        exact sum_nonneg fun j _ => by simp [(p j).property.1 i])
      _ = T := usage_mass p
    exact h.not_ge (by exact_mod_cast H)
  obtain ⟨i, hi, he⟩ := few
  refine ⟨i, hi, fun t => ?_⟩
  have he' : usage p t.val i ≤ usage p T i := by
    refine sum_le_sum fun j _ => ?_
    simp only [j.isLt, ↓reduceIte]
    split <;> first | exact le_rfl | exact (p j).property.1 i
  simp [burn, he'.trans_lt he]

lemma capped_bounds (p : Fin T → Simplex N) (i : Fin N) :
    0 ≤ capped p i ∧ capped p i < 2 ∧ capped p i ≤ usage p T i := by
  have hn (t : Fin T) := (p t).property.1 i
  refine ⟨sum_nonneg fun t _ => by split <;> simp [hn], ?_,
    sum_le_sum fun t _ => by simp only [t.isLt, ↓reduceIte]; split <;> simp [hn]⟩
  let S := univ.filter (fun t : Fin T => usage p t.val i < 1)
  have he : capped p i = ∑ t ∈ S, (p t).val i := by simp [S, sum_filter, capped]
  rw [he]
  by_cases hs : S.Nonempty
  · let m := S.max' hs
    have hm : m ∈ S := max'_mem _ _
    have ht := (mem_filter.mp hm).2
    have hu : (p m).val i ≤ 1 := by
      refine le_trans ?_ (p m).property.2.le
      exact single_le_sum (fun j _ => (p m).property.1 j) (Finset.mem_univ _)
    rw [← add_sum_erase _ _ hm]
    suffices ∑ j ∈ S.erase m, (p j).val i ≤ usage p m.val i by linarith
    unfold usage
    rw [← sum_filter]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => hn j)
    intro j hj
    exact mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mp (lt_of_le_of_ne
      (le_max' S j (mem_erase.mp hj).2) (mem_erase.mp hj).1)⟩
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

theorem burn_energy (p : Fin T → Simplex N) : ∑ i, capped p i ^ 2 ≤ 2 * T := by
  rw [← usage_mass p, mul_sum]
  exact sum_le_sum fun i _ => by
    obtain ⟨a,b,c⟩ := capped_bounds p i
    nlinarith
end Burn

section Stein
variable {T : ℕ}

def signBit (b : Bool) : ℝ := if b then 1 else -1
def coin (s u : ℝ) (b : Bool) := (1 + s * u * signBit b) / 2
def wt (s u : ℝ) (x : Fin T → Bool) := ∏ i, coin s u (x i)
def iid (s : ℝ) (f : (Fin T → Bool) → ℝ) (u : ℝ) := ∑ x, wt s u x * f x

lemma mass (s u : ℝ) : ∑ x : Fin T → Bool, wt s u x = 1 := by
  have h : ∑ b, coin s u b = 1 := by simp [coin, signBit]; ring
  simpa only [wt, h, prod_const_one] using (Fintype.prod_sum (fun (_ : Fin T) b => coin s u b)).symm

lemma wt_pos {s u : ℝ} (hs : 0 ≤ s) (h : s ≤ 1) (hu : u ∈ Set.Icc (-1 : ℝ) 1)
    (x : Fin T → Bool) : 0 ≤ wt s u x := by
  apply prod_nonneg
  intro i _
  unfold coin signBit
  split <;> nlinarith [hu.1, hu.2]

/-- Summing over the removed bit counts both assignments once. -/
lemma eraseSum (s u : ℝ) (f : (Fin T → Bool) → ℝ) (i : Fin T) :
    ∑ x : Fin T → Bool, (∏ j ∈ univ.erase i, coin s u (x j)) * f x =
    ∑ x, wt s u x * (f (Function.update x i true) + f (Function.update x i false)) := by
  let swap : (Fin T → Bool) × Bool → (Fin T → Bool) × Bool :=
    fun p => (Function.update p.1 i p.2, p.1 i)
  have inv : Function.Involutive swap := fun p => by simp [swap]
  have e := Equiv.sum_comp inv.toPerm (fun p => wt s u p.1 * f (Function.update p.1 i p.2))
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at e
  rw [← show (∑ x, ∑ b, wt s u x * f (Function.update x i b)) =
    ∑ x, wt s u x * (f (Function.update x i true) + f (Function.update x i false)) by
      simp [mul_add, add_comm], ← e]
  refine sum_congr rfl fun x _ => ?_
  have eq (b : Bool) : wt s u (Function.update x i b) =
      coin s u b * ∏ j ∈ univ.erase i, coin s u (x j) := by
    unfold wt
    rw [← mul_prod_erase _ _ (mem_univ i), Function.update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  change _ = ∑ b, wt s u (Function.update x i b) * f (Function.update (Function.update x i b) i (x i))
  simp [eq, coin, signBit]
  ring

def slope (s : ℝ) (f : (Fin T → Bool) → ℝ) (u : ℝ) :=
  ∑ i : Fin T, ∑ x, wt s u x * (s / 2 *
    (f (Function.update x i true) - f (Function.update x i false)))

lemma iid_deriv (s : ℝ) (f : (Fin T → Bool) → ℝ) (u : ℝ) :
    HasDerivAt (iid s f) (slope s f u) u := by
  have hc (x : Fin T → Bool) (i : Fin T) :
      HasDerivAt (fun v => coin s v (x i)) (s * signBit (x i) / 2) u := by
    unfold coin
    convert (((hasDerivAt_id' u).const_mul s |>.mul_const (signBit (x i))).const_add 1).div_const 2 using 1
    ring
  have hd := HasDerivAt.fun_sum (u := univ) (fun x _ =>
    (HasDerivAt.fun_finsetProd (u := univ) (fun i _ => hc x i)).mul_const (f x))
  convert hd using 1
  · rfl
  simp only [smul_eq_mul, sum_mul]
  rw [sum_comm (s := (univ : Finset (Fin T → Bool)))]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [show ∀ x : Fin T → Bool, ((∏ j ∈ univ.erase i, coin s u (x j)) * (s * signBit (x i) / 2)) * f x = (∏ j ∈ univ.erase i, coin s u (x j)) * (s * signBit (x i) / 2 * f x) from fun _ => mul_assoc _ _ _]
  rw [eraseSum s u (fun x => s * signBit (x i) / 2 * f x) i]
  refine sum_congr rfl fun x _ => ?_
  simp only [Function.update_self]; congr 1; simp [signBit]
  ring

def beta (u : ℝ) := 3/4 * (1-u^2)
def kernel (u : ℝ) := 3/16 * (1-u^2)^2

lemma slope_cont (s : ℝ) (f : (Fin T → Bool) → ℝ) : Continuous (slope s f) := by
  unfold slope wt coin
  fun_prop

theorem betaStein (s : ℝ) (f : (Fin T → Bool) → ℝ) :
    (∫ u in (-1 : ℝ)..1, beta u * u * iid s f u) =
    ∫ u in (-1 : ℝ)..1, kernel u * slope s f u := by
  have hc : Continuous (iid s f) := continuous_iff_continuousAt.mpr fun u =>
    (iid_deriv s f u).continuousAt
  have hd (u : ℝ) : HasDerivAt (fun x => kernel x * iid s f x)
      (kernel u * slope s f u - beta u * u * iid s f u) u := by
    have hk : HasDerivAt kernel (-(beta u * u)) u := by
      unfold kernel beta
      convert ((((hasDerivAt_id' u).pow 2).const_sub 1).pow 2).const_mul (3/16 : ℝ) using 1
      simp only [Pi.pow_apply]
      ring
    convert hk.mul (iid_deriv s f u) using 1
    ring
  have h1 : Continuous (fun u => kernel u * slope s f u) :=
    Continuous.mul (by unfold kernel; fun_prop) (slope_cont s f)
  have h2 : Continuous (fun u => beta u * u * iid s f u) := by unfold beta; fun_prop
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -1) (b := 1)
    (fun u _ => hd u) ((h1.sub h2).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _)] at e
  norm_num [kernel] at e
  exact (sub_eq_zero.mp e).symm

lemma beta_abs : (∫ u in (-1 : ℝ)..1, beta u * |u|) = 3/8 := by
  let F := fun u : ℝ => 3/8 * u^2 - 3/16 * u^4
  have hd (u : ℝ) : HasDerivAt F (beta u * u) u := by
    unfold F beta
    convert (((hasDerivAt_id' u).pow 2).const_mul (3/8 : ℝ)).sub
      (((hasDerivAt_id' u).pow 4).const_mul (3/16 : ℝ)) using 1
    ring
  have hc : Continuous (fun u => beta u * |u|) := by unfold beta; fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-1) 0)
    (hc.intervalIntegrable 0 1)]
  have l : (∫ u in (-1 : ℝ)..0, beta u * |u|) = -F 0 - -F (-1) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => -F u) _ (hc.intervalIntegrable _ _)
    intro u hu
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hu
    rw [abs_of_nonpos hu.2, mul_neg]
    exact (hd u).neg
  have r : (∫ u in (0 : ℝ)..1, beta u * |u|) = F 1 - F 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) _ (hc.intervalIntegrable _ _)
    intro u hu
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    rw [abs_of_nonneg hu.1]
    exact hd u
  rw [l,r]
  norm_num [F]

lemma kernel_mass : (∫ u in (-1 : ℝ)..1, kernel u) = 1/5 := by
  have hd (u : ℝ) : HasDerivAt (fun x => 3/16 * (x - 2/3*x^3 + x^5/5)) (kernel u) u := by
    unfold kernel
    convert (((hasDerivAt_id' u).sub (((hasDerivAt_id' u).pow 3).const_mul (2/3 : ℝ))).add
      (((hasDerivAt_id' u).pow 5).div_const 5)).const_mul (3/16 : ℝ) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    ((show Continuous kernel by unfold kernel; fun_prop).intervalIntegrable _ _)]
  norm_num

abbrev Action := Set.Icc (-1 : ℝ) 1
abbrev Learner (T : ℕ) := (Fin T → Bool) → Measure (Fin T → Action)
def pred (M : Learner T) (t : Fin T) (x : Fin T → Bool) : ℝ :=
  2 * (∫ a, ((a t : ℝ) + 1)/2 ∂M x) - 1

lemma pred_change {M : Learner T} {ε δ : ℝ} (dp : ProbApproxDP M HammingAdj ε δ)
    (t : Fin T) {x y : Fin T → Bool} (h : HammingAdj x y) :
    pred M t x - pred M t y ≤ 2 * (Real.exp ε - 1 + δ) := by
  have := dp.1
  let p := fun a : Fin T → Action => ((a t : ℝ)+1)/2
  have hm : Measurable p := by unfold p; fun_prop
  have h0 (a) : 0 ≤ p a := by unfold p; linarith [(a t).property.1]
  have h1 (a) : p a ≤ 1 := by unfold p; linarith [(a t).property.2]
  have hi : Integrable p (M y) := Integrable.of_bound hm.aestronglyMeasurable 1
    (ae_of_all _ fun a => by rw [Real.norm_eq_abs, abs_of_nonneg (h0 a)]; exact h1 a)
  have hp : (∫ a, p a ∂M y) ≤ 1 := by
    simpa using integral_mono hi (integrable_const (1 : ℝ)) h1
  have hd := integral_le_of_approxDP_pair dp.2.2.1 (dp.2.2.2 x y h) hm h0 h1
  change 2 * (∫ a, p a ∂M x) - 1 - (2 * (∫ a, p a ∂M y) - 1) ≤ _
  nlinarith [Real.one_le_exp_iff.mpr dp.2.1]

lemma slope_bound {M : Learner T} {ε δ s u : ℝ} (dp : ProbApproxDP M HammingAdj ε δ)
    (hs : 0 ≤ s) (h : s ≤ 1) (hu : u ∈ Set.Icc (-1 : ℝ) 1) (t : Fin T) :
    slope s (pred M t) u ≤ T * (s * (Real.exp ε - 1 + δ)) := by
  let c := s * (Real.exp ε - 1 + δ)
  suffices slope s (pred M t) u ≤ ∑ _i : Fin T, c by simpa [nsmul_eq_mul] using this
  refine sum_le_sum fun i _ => ?_
  calc
    _ ≤ ∑ x : Fin T → Bool, wt s u x * c := by
      refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (wt_pos hs h hu x)
      have adj : HammingAdj (Function.update x i true) (Function.update x i false) := by
        simpa using hammingAdj_update (Function.update x i true) i false
      unfold c
      nlinarith [mul_le_mul_of_nonneg_left (pred_change dp t adj) hs]
    _ = _ := by rw [← sum_mul, mass, one_mul]

lemma conditionBit (s u : ℝ) (t : Fin T) (f : (Fin T → Bool) → ℝ) : iid s f u =
      ∑ x, wt s u x * (coin s u true * f (Function.update x t true) +
        coin s u false * f (Function.update x t false)) := by
    have a := eraseSum s u (fun x => coin s u (x t) * f x) t
    simp only [Function.update_self] at a
    rw [← a]
    refine sum_congr rfl fun x _ => ?_
    unfold wt
    rw [← mul_prod_erase _ _ (mem_univ t)]
    ring

lemma causal_reward {M : Learner T} (hc : Causal M) (s u : ℝ) (t : Fin T) :
    iid s (fun x => signBit (x t) * pred M t x) u = s * u * iid s (pred M t) u := by
  have hp (x : Fin T → Bool) (b : Bool) : pred M t (Function.update x t b) = pred M t x := by
    have e := hc t (Function.update x t b) x (fun i hi => Function.update_of_ne hi.ne _ _)
    let F := fun a : Set.Iic t → Action => ((a ⟨t, Set.mem_Iic.mpr le_rfl⟩ : ℝ) + 1)/2
    have hm : Measurable F := by unfold F; fun_prop
    have eq := congrArg (fun μ => ∫ a, F a ∂μ) e
    rw [integral_map ((Measurable.of_eval fun i : Set.Iic t => measurable_pi_apply i.val).aemeasurable) hm.aestronglyMeasurable,
      integral_map ((Measurable.of_eval fun i : Set.Iic t => measurable_pi_apply i.val).aemeasurable) hm.aestronglyMeasurable] at eq
    unfold pred
    exact congrArg (fun v => 2 * v - 1) eq
  rw [conditionBit s u t, conditionBit s u t, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp [hp, coin, signBit]
  ring

def bayesRegret (M : Learner T) (s : ℝ) :=
  ∑ t : Fin T, ∫ u in (-1 : ℝ)..1, beta u *
    (s * |u| - iid s (fun x => signBit (x t) * pred M t x) u)

theorem obliviousStein {M : Learner T} {ε δ s : ℝ} (dp : ProbApproxDP M HammingAdj ε δ)
    (hc : Causal M) (hs : 0 ≤ s) (h : s ≤ 1) :
    T * (s * (3/8 - T * (s * (Real.exp ε - 1 + δ)) / 5)) ≤ bayesRegret M s := by
  let c := T * (s * (Real.exp ε - 1 + δ))
  conv_lhs => lhs; rw [← Fintype.card_fin T, ← card_univ]
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun t _ => ?_
  have hk : Continuous kernel := by unfold kernel; fun_prop
  have hi : Continuous (iid s (pred M t)) :=
    continuous_iff_continuousAt.mpr fun u => (iid_deriv _ _ u).continuousAt
  have hb := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (-1 : ℝ) ≤ 1)
    ((hk.mul (slope_cont s (pred M t))).intervalIntegrable _ _)
    ((hk.mul (continuous_const (y := c))).intervalIntegrable _ _)
    (fun u hu => mul_le_mul_of_nonneg_left (slope_bound dp hs h hu t)
      (by unfold kernel; positivity))
  simp only [Pi.mul_apply] at hb
  rw [intervalIntegral.integral_mul_const, kernel_mass, ← betaStein] at hb
  simp_rw [causal_reward hc, show ∀ u : ℝ, beta u * (s * |u| - s * u * iid s (pred M t) u) =
    s * (beta u * |u| - beta u * u * iid s (pred M t) u) by intro; ring]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub,
    beta_abs]
  · exact mul_le_mul_of_nonneg_left (by unfold c at hb; linarith) hs
  · exact (show Continuous (fun u => beta u * |u|) by unfold beta; fun_prop).intervalIntegrable _ _
  · exact (show Continuous (fun u => beta u * u * iid s (pred M t) u) by
      unfold beta; fun_prop).intervalIntegrable _ _
lemma beta_mass : (∫ u in (-1 : ℝ)..1, beta u) = 1 := by
  have hd (u : ℝ) : HasDerivAt (fun x => 3/4 * (x - x^3/3)) (beta u) u := by
    unfold beta
    convert ((hasDerivAt_id' u).sub (((hasDerivAt_id' u).pow 3).div_const 3)).const_mul
      (3/4 : ℝ) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    ((show Continuous beta by unfold beta; fun_prop).intervalIntegrable _ _)]
  norm_num

def linearRegret (M : Learner T) (x : Fin T → Bool) (a : Action) :=
  ∑ t, signBit (x t) * (a.val - pred M t x)

lemma bayes_le {s c : ℝ} (M : Learner T) (hs : 0 ≤ s) (h : s ≤ 1)
    (bound : ∀ x a, linearRegret M x a ≤ c) : bayesRegret M s ≤ c := by
  let f := fun (t : Fin T) (u : ℝ) =>
    s * |u| - iid s (fun x => signBit (x t) * pred M t x) u
  have hf (t) : Continuous (fun u => beta u * f t u) := by
    have hc : Continuous (iid s (fun x => signBit (x t) * pred M t x)) :=
      continuous_iff_continuousAt.mpr fun u => (iid_deriv _ _ u).continuousAt
    unfold beta f
    fun_prop
  have hb : Continuous beta := by unfold beta; fun_prop
  have hi := intervalIntegral.integral_finsetSum (s := univ) (μ := volume)
    (fun t _ => (hf t).intervalIntegrable (-1) 1)
  change ∑ t, (∫ u in (-1 : ℝ)..1, beta u * f t u) ≤ c
  rw [← hi]
  calc
    _ ≤ ∫ u in (-1 : ℝ)..1, beta u * c := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        ((continuous_finsetSum _ (fun t _ => hf t)).intervalIntegrable _ _)
        ((hb.mul continuous_const).intervalIntegrable _ _) ?_
      intro u hu
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by unfold beta; nlinarith [hu.1,hu.2])
      let a : Action := if 0 ≤ u then ⟨1,by norm_num⟩ else ⟨-1,by norm_num⟩
      have ha : u * a.val = |u| := by
        unfold a
        split
        · rename_i h; simp [abs_of_nonneg h]
        · rename_i h; simp [abs_of_neg (lt_of_not_ge h)]
      have eq (t : Fin T) : f t u =
          iid s (fun x => signBit (x t) * (a.val - pred M t x)) u := by
        have m : iid s (fun x => signBit (x t) * a.val) u = s * |u| := by
          rw [conditionBit s u t]
          simp only [Function.update_self]
          rw [← sum_mul, mass, one_mul, ← ha]
          simp [coin, signBit]
          ring
        unfold f
        rw [← m]
        simp only [iid, mul_sub, sum_sub_distrib]
      simp_rw [eq, iid]
      rw [sum_comm]
      calc
        _ ≤ ∑ x : Fin T → Bool, wt s u x * c := by
          refine sum_le_sum fun x _ => ?_
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (bound x a) (wt_pos hs h hu x)
        _ = c := by rw [← sum_mul, mass, one_mul]
    _ = _ := by rw [intervalIntegral.integral_mul_const, beta_mass, one_mul]

theorem scalarOLO {M : Learner T} {ε δ : ℝ} (dp : ProbApproxDP M HammingAdj ε δ)
    (hc : Causal M) (ht : 0 < T) (he : 0 < ε) (he' : ε ≤ 1) (hd : δ ≤ 1/(8*T)) :
    ∃ x a, 1/32 * min (T : ℝ) (1/ε) ≤ linearRegret M x a := by
  let s := min (1/2 : ℝ) (1/(2*T*ε))
  have hs : 0 < s := by unfold s; positivity
  have h1 : s ≤ 1/2 := min_le_left _ _
  have h2 : s * (2*T*ε) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have e : Real.exp ε ≤ 1 + 2*ε := by
    have m := convexOn_exp.2 (Set.mem_univ (1 : ℝ)) (Set.mem_univ 0)
      he.le (sub_nonneg.mpr he') (by ring)
    simp only [smul_eq_mul, mul_one, mul_zero, add_zero, Real.exp_zero] at m
    nlinarith [Real.exp_one_lt_d9]
  have c : T * (s * (Real.exp ε - 1 + δ)) ≤ 1 + 1/16 := by
    have d := (le_div_iff₀ (by positivity)).mp hd
    nlinarith [mul_le_mul_of_nonneg_left e (show 0 ≤ T*s by positivity),
      mul_le_mul_of_nonneg_left d hs.le]
  have eq : min (T : ℝ) (1/ε) = 2*T*s := by
    unfold s
    rw [mul_min_of_nonneg _ _ (by positivity)]
    congr 1 <;> field_simp
  by_contra! h
  have a := (obliviousStein dp hc hs.le (by linarith)).trans
    (bayes_le M hs.le (by linarith) fun x y => (h x y).le)
  rw [eq] at a
  nlinarith [mul_le_mul_of_nonneg_left c (show 0 ≤ T*s by positivity),
    show 0 < T*s by positivity]
lemma action_integrable (μ : Measure (Fin T → Action)) [IsProbabilityMeasure μ] (t : Fin T) :
    Integrable (fun a => (a t).val) μ := by
  refine Integrable.of_bound (measurable_subtypeVal.comp (measurable_pi_apply t)).aestronglyMeasurable
    1 (ae_of_all _ fun a => ?_)
  rw [Real.norm_eq_abs]
  exact abs_le.mpr (a t).property

lemma mean_action (M : Learner T) (x : Fin T → Bool) [IsProbabilityMeasure (M x)] (t : Fin T) :
    pred M t x = ∫ a, (a t).val ∂M x := by
  unfold pred
  rw [integral_div, integral_add (action_integrable _ _) (integrable_const _),
    integral_const, probReal_univ, one_smul]
  ring

theorem scalarExpectedRegret {M : Learner T} {ε δ : ℝ} (dp : ProbApproxDP M HammingAdj ε δ)
    (hc : Causal M) (ht : 0 < T) (he : 0 < ε) (he' : ε ≤ 1) (hd : δ ≤ 1/(8*T)) :
    ∃ x : Fin T → Bool, ∃ u : Action, 1/32 * min (T : ℝ) (1/ε) ≤
      ∫ a, ∑ t, (-signBit (x t)) * ((a t).val - u.val) ∂M x := by
  have := dp.1
  obtain ⟨x, u, h⟩ := scalarOLO dp hc ht he he' hd
  refine ⟨x, u, h.trans_eq ?_⟩
  rw [integral_finsetSum]
  · refine sum_congr rfl fun t _ => ?_
    rw [integral_const_mul, integral_sub (action_integrable _ _) (integrable_const _),
      integral_const, probReal_univ, one_smul, mean_action]
    ring
  · intro t _
    exact ((action_integrable _ t).sub (integrable_const _)).const_mul _
end Stein

/- The following probability and dyadic primitives are adapted from
DPTheory contributors' Paper08_TurnstileCountDistinct (Apache 2.0), so that
this module depends only on the core library and Mathlib. -/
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

/-- **Dyadic tree `ℓ₂`-sensitivity bound**:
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
end DPPrimitives

section FTRL
variable {T L : ℕ}

def clip (r y : ℝ) := max (-1) (min 1 (-y / r))
lemma clip_mem (r y : ℝ) : clip r y ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

def potential (r y : ℝ) := y * clip r y + r/2 * clip r y ^ 2

lemma strong {r : ℝ} (hr : 0 < r) (y : ℝ) (u : Action) :
    potential r y + r/2 * (u.val - clip r y)^2 ≤ y * u.val + r/2 * u.val^2 := by
  suffices 0 ≤ (y + r * clip r y) * (u.val - clip r y) by
    unfold potential
    linarith
  unfold clip
  by_cases a : -y / r ≤ -1
  · rw [max_eq_left ((min_le_right _ _).trans a)]
    exact mul_nonneg (by linarith [(div_le_iff₀ hr).mp a]) (sub_nonneg.mpr u.property.1)
  by_cases b : 1 ≤ -y / r
  · rw [min_eq_left b, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith [(le_div_iff₀ hr).mp b])
      (sub_nonpos.mpr u.property.2)
  rw [min_eq_right (le_of_not_ge b), max_eq_right (le_of_not_ge a), mul_div_cancel₀ _ hr.ne',
    add_neg_cancel, zero_mul]

lemma oneStep {r : ℝ} (hr : 0 < r) (y : ℝ) (g : Action) :
    g.val * clip r y ≤ potential r (y + g.val) - potential r y + 1/(2*r) := by
  have h := strong hr y ⟨_, clip_mem r (y + g.val)⟩
  dsimp only at h
  have e : g.val * (clip r y - clip r (y + g.val)) ≤
      r/2 * (clip r (y + g.val) - clip r y)^2 + 1/(2*r) := by
    rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (r * (clip r y - clip r (y + g.val)) - g.val),
      mul_nonneg (sub_nonneg.mpr g.property.2) (sub_nonneg.mpr g.property.1)]
  unfold potential at *
  linarith

def past (g : Fin T → Action) (t : ℕ) := ∑ i : Fin T, if i.val < t then (g i).val else 0

lemma past_step (g : Fin T → Action) (t : Fin T) :
    past g (t.val+1) = past g t.val + (g t).val := by
  unfold past
  rw [← sub_eq_iff_eq_add', ← sum_sub_distrib, sum_eq_single t]
  · simp
  · intro j _ hj
    have := Fin.val_ne_of_ne hj
    simp [show j.val < t.val+1 ↔ j.val < t.val by omega]
  · simp

lemma fixedNoise {r R : ℝ} (hr : 0 < r) (hR : 0 < R) (z : ℝ)
    (g : Fin T → Action) (u : Action) :
    ∑ t : Fin T, (g t).val * (clip r (z + past g t.val) - u.val) ≤
      r/2 + T * (1/(2*r)) + R + z^2/R := by
  let F := fun t => potential r (z + past g t)
  have st (t : Fin T) : (g t).val * (clip r (z + past g t.val) - u.val) ≤
      F (t.val+1) - F t.val + 1/(2*r) - (g t).val * u.val := by
    unfold F
    rw [past_step, ← add_assoc, mul_sub]
    exact sub_le_sub (oneStep hr _ _) le_rfl
  have tel : ∑ t : Fin T, (F (t.val+1) - F t.val) = F T - F 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => F (i+1) - F i), sum_range_sub]
  have h := sum_le_sum (s := univ) (fun t _ => st t)
  rw [sum_sub_distrib, sum_add_distrib, tel, ← sum_mul, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h
  have last : F T ≤ (z + ∑ t, (g t).val) * u.val + r/2 := by
    have e : past g T = ∑ t, (g t).val := by simp [past]
    unfold F
    rw [e]
    have hu : u.val^2 ≤ 1 := by nlinarith [u.property.1, u.property.2]
    nlinarith [strong hr (z + ∑ t, (g t).val) u,
      mul_nonneg hr.le (sq_nonneg (u.val - clip r (z + ∑ t, (g t).val)))]
  have first : z * u.val - F 0 ≤ R + z^2/R := by
    have e : F 0 = potential r z := by simp [F, past]
    rw [e]
    have hc := clip_mem r z
    have hs : (u.val - clip r z)^2 ≤ 4 := by
      nlinarith [mul_nonneg (show 0 ≤ 2 - (u.val - clip r z) by linarith [u.property.2,hc.1])
        (show 0 ≤ 2 + (u.val - clip r z) by linarith [u.property.1,hc.2])]
    have m : z * (u.val - clip r z) ≤ R + z^2/R := by
      rw [← sub_le_iff_le_add', le_div_iff₀ hR]
      nlinarith [sq_nonneg (2*z - R*(u.val-clip r z)),
        mul_le_mul_of_nonneg_left hs (sq_nonneg R)]
    unfold potential
    nlinarith [mul_nonneg hr.le (sq_nonneg (clip r z))]
  linarith

abbrev Node (T L : ℕ) := DyadicNode L ⊕ (Fin T × Fin (L+1))
def query (L : ℕ) (g : Fin T → Action) : Node T L → ℝ :=
  Sum.elim (dyadicNodeSum L (fun i => (g i).val)) (fun _ => 0)

def cells (L : ℕ) (t : Fin T) : Finset (Node T L) :=
  let S := dyadicPrefixNodes L t.val
  S.disjSum (univ.map (⟨fun i : Fin (L+1-S.card) =>
    (t, Fin.castLE (Nat.sub_le _ _) i), fun _ _ h =>
      Fin.ext (congrArg (fun p : Fin T × Fin (L+1) => p.2.val) h)⟩))

lemma cells_card (L : ℕ) (t : Fin T) : (cells L t).card = L+1 := by
  simp [cells, Nat.add_sub_of_le (dyadicPrefixNodes_card_le L t.val)]

lemma cells_sum (h : T ≤ 2^L) (t : Fin T) (g : Fin T → Action) :
    ∑ i ∈ cells L t, query L g i = past g t.val := by
  unfold cells
  rw [sum_disjSum]
  simpa [query, past] using
    sum_dyadicPrefixNodes_eq_prefixSum h (fun i => (g i).val) t.isLt.le

lemma treeSensitivity (g h : Fin T → Action) (adj : HammingAdj g h) :
    ∑ i : Node T L, (query L g i - query L h i)^2 ≤ Real.sqrt (4*(L+1 : ℝ)) ^ 2 := by
  classical
  rw [Real.sq_sqrt (by positivity), Fintype.sum_sum_type]
  let a := fun i => (g i).val
  let b := fun i => (h i).val
  have supp : (univ.filter fun i => a i ≠ b i).card ≤ 1 := by
    refine le_trans (card_le_card ?_) (show (univ.filter fun i => g i ≠ h i).card ≤ 1 from adj)
    intro i hi
    exact mem_filter.mpr ⟨Finset.mem_univ _, fun e => (mem_filter.mp hi).2 (congrArg Subtype.val e)⟩
  have hb (node : DyadicNode L) : |dyadicNodeSum L a node - dyadicNodeSum L b node| ≤ 2 := by
    unfold dyadicNodeSum
    rw [← sum_sub_distrib]
    let S := univ.filter fun i => a i ≠ b i
    have hs : (S.card : ℝ) ≤ 1 := by exact_mod_cast supp
    apply le_trans (abs_sum_le_sum_abs _ _)
    calc
      _ ≤ ∑ i : Fin T, if i ∈ S then (2 : ℝ) else 0 := by
        refine sum_le_sum fun i _ => ?_
        by_cases hi : a i = b i
        · simp [S, hi]
        rw [ite_eq_left (show i ∈ S from mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)]
        split
        · unfold a b
          exact abs_le.mpr ⟨by linarith [(g i).property.1,(h i).property.2],
            by linarith [(g i).property.2,(h i).property.1]⟩
        · norm_num
      _ ≤ 2 := by rw [← sum_filter]; simp [nsmul_eq_mul]; linarith
  simpa [query, a, b, show (2:ℝ)^2 = 4 by norm_num] using dyadicTree_l2_sq_le a b (by norm_num : (0 : ℝ) ≤ 2) supp hb

def noise (T L : ℕ) (v : ℝ≥0) : Measure (Node T L → ℝ) :=
  Measure.pi (fun _ => gaussianReal 0 v)
instance (v : ℝ≥0) : IsProbabilityMeasure (noise T L v) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Node T L => gaussianReal 0 v)))

lemma noise_sum (S : Finset (Node T L)) (v : ℝ≥0) :
    (noise T L v).map (fun z => ∑ i ∈ S, z i) = gaussianReal 0 (S.card * v) := by
  classical
  let X := fun i : Node T L => fun z : Node T L → ℝ => z i
  have hind : iIndepFun X (noise T L v) :=
    iIndepFun_pi (μ := fun _ => gaussianReal 0 v) (X := fun _ => id)
      (fun _ => measurable_id.aemeasurable)
  induction S using Finset.induction_on with
  | empty => simp [Measure.map_const, gaussianReal_zero_var]
  | @insert i S hi ih =>
    have h1 : HasLaw (∑ j ∈ S, X j) (gaussianReal 0 (S.card * v)) (noise T L v) := by
      refine ⟨(show Measurable (∑ j ∈ S, X j) by unfold X; fun_prop).aemeasurable, ?_⟩
      rw [show (∑ j ∈ S, X j) = fun z => ∑ j ∈ S, z j by funext z; simp [X]]
      exact ih
    have h2 : HasLaw (X i) (gaussianReal 0 v) (noise T L v) :=
      (measurePreserving_eval (fun _ => gaussianReal 0 v) i).hasLaw
    have eq := gaussianReal_add_gaussianReal_of_indepFun
      (hind.indepFun_finsetSum_of_notMem (fun j => measurable_pi_apply j) hi).symm h2 h1
    have e : (fun z : Node T L → ℝ => ∑ j ∈ insert i S, z j) = X i + ∑ j ∈ S, X j := by
      funext z; simp [sum_insert hi, X]
    rw [e, eq, card_insert_of_notMem hi]
    simp [add_mul, add_comm]

def decode (T L : ℕ) (r : ℝ) (z : Node T L → ℝ) (t : Fin T) :=
  clip r (∑ i ∈ cells L t, z i)
lemma decode_meas (r : ℝ) : Measurable (decode T L r) := by
  unfold decode clip
  fun_prop

def padded (L : ℕ) (r : ℝ) (v : ℝ≥0) (g : Fin T → Action) :=
  (gaussianVecMech (query L) v g).map (decode T L r)

theorem paddedPrivacy {ε δ r : ℝ} {v : ℝ≥0} (he : 0 < ε) (he' : ε ≤ 1)
    (hd : 0 < δ) (hd' : δ < 1/2) (hv : v ≠ 0)
    (hvar : 32 * (L+1 : ℝ) * Real.log (1/δ) / ε^2 ≤ v) :
    ProbApproxDP (padded (T := T) L r v) HammingAdj ε δ := by
  have dp := gaussianVecMech_probApproxDP (Real.sqrt_nonneg (4*(L+1 : ℝ))) he he' hd hd'
    (treeSensitivity (T := T)) hv (by rw [Real.sq_sqrt (by positivity)]; convert hvar using 1; ring)
  exact ⟨fun _ => (Measure.isProbabilityMeasure_map_iff (decode_meas _).aemeasurable).mpr inferInstance,
    he.le, hd.le, dp.2.2.2.postprocess_map (decode_meas _)⟩

theorem rawZCDP {ρ : ℝ} {v : ℝ≥0} (hp : 0 < ρ) (hv : v ≠ 0)
    (hvar : 4 * (L+1 : ℝ) / (2*ρ) ≤ v) :
    ProbZCDP (gaussianVecMech (query (T := T) L) v) HammingAdj ρ :=
  ⟨fun _ => inferInstance, hp.le, gaussianVecMech_zcdp (Real.sqrt_nonneg _) hp treeSensitivity hv
    (by rw [Real.sq_sqrt (by positivity)]; exact hvar)⟩

def simulate (L : ℕ) (r : ℝ) (g : Fin T → Action) (z : Node T L → ℝ) (t : Fin T) :=
  clip r ((∑ i ∈ cells L t, z i) + past g t.val)
lemma sim_meas (r : ℝ) (g : Fin T → Action) : Measurable (simulate L r g) := by
  unfold simulate clip
  fun_prop

lemma simulation (h : T ≤ 2^L) (r : ℝ) (v : ℝ≥0) (g : Fin T → Action) :
    padded L r v g = (noise T L v).map (simulate L r g) := by
  let add := fun i z => z + query L g i
  have hm (i) : Measurable (add i) := measurable_id.add_const _
  have law (i) : (gaussianReal 0 v).map (add i) = gaussianReal (query L g i) v := by
    simp [add, gaussianReal_map_add_const]
  have inst (i) : IsProbabilityMeasure ((gaussianReal 0 v).map (add i)) :=
    (Measure.isProbabilityMeasure_map_iff (hm i).aemeasurable).mpr inferInstance
  have eq : (noise T L v).map (fun z i => add i (z i)) = gaussianVecMech (query L) v g := by
    unfold noise
    rw [Measure.pi_map_pi (f := add) (fun i => (hm i).aemeasurable)]
    simp_rw [law]
    rfl
  unfold padded
  rw [← eq, Measure.map_map (decode_meas _) (by unfold add; fun_prop)]
  congr 1
  funext z t
  simp [decode, simulate, add, sum_add_distrib, cells_sum h]

theorem paddedCausal (h : T ≤ 2^L) (r : ℝ) (v : ℝ≥0) : Causal (padded (T := T) L r v) := by
  intro t x y e
  rw [simulation h, simulation h, Measure.map_map (Measurable.of_eval fun i : Set.Iic t => measurable_pi_apply i.val) (sim_meas _ _),
    Measure.map_map (Measurable.of_eval fun i : Set.Iic t => measurable_pi_apply i.val) (sim_meas _ _)]
  congr 1
  funext z i
  have a : past x i.val.val = past y i.val.val := by
    refine sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · rw [e j (lt_of_lt_of_le (show j < i.val from hj) i.property)]
    · rfl
  simp [simulate, a]

def regret (L : ℕ) (r : ℝ) (v : ℝ≥0) (g : Fin T → Action) (u : Action) :=
  ∑ t : Fin T, ∫ a, (g t).val * (a t - u.val) ∂padded L r v g

lemma commonLaw (h : T ≤ 2^L) (r : ℝ) (v : ℝ≥0) (g : Fin T → Action) (u : Action) :
    regret L r v g u =
      ∫ z, ∑ t : Fin T, (g t).val * (clip r (z + past g t.val) - u.val)
        ∂gaussianReal 0 ((L+1 : ℝ≥0)*v) := by
  unfold regret
  rw [integral_finsetSum]
  · refine sum_congr rfl fun t _ => ?_
    have eq := noise_sum (cells L t) v
    rw [cells_card, Nat.cast_add, Nat.cast_one] at eq
    rw [simulation h, ← eq, integral_map (sim_meas _ _).aemeasurable ((show Measurable (fun a : Fin T → ℝ => (g t).val * (a t - u.val)) by fun_prop).aestronglyMeasurable),
      integral_map ((show Measurable (fun z : Node T L → ℝ => ∑ i ∈ cells L t, z i) by fun_prop).aemeasurable) ((show Measurable (fun z : ℝ => (g t).val * (clip r (z + past g t.val) - u.val)) by unfold clip; fun_prop).aestronglyMeasurable)]
    rfl
  · intro t _
    refine Integrable.const_mul ?_ _
    refine Integrable.sub ?_ (integrable_const _)
    apply Integrable.of_bound (by unfold clip; fun_prop) 1
    exact ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact abs_le.mpr (clip_mem _ _)

theorem paddedRegret (h : T ≤ 2^L) {r : ℝ} (hr : 0 < r) {v : ℝ≥0}
    (hv : v ≠ 0) (g : Fin T → Action) (u : Action) :
    regret L r v g u ≤ r/2 + T * (1/(2*r)) + 2 * Real.sqrt ((L+1 : ℝ)*v) := by
  let V := (L+1 : ℝ≥0)*v
  let R := Real.sqrt (V : ℝ)
  have hv' : 0 < v := pos_iff_ne_zero.mpr hv
  have hR : 0 < R := by unfold R V; positivity
  let μ := gaussianReal 0 V
  have sq : (∫ z, z^2 ∂μ) = (V : ℝ) := by
    have e := variance_eq_integral (μ := μ) (X := fun x : ℝ => x) measurable_id.aemeasurable
    simp only [μ, variance_fun_id_gaussianReal, integral_id_gaussianReal, sub_zero] at e
    exact e.symm
  have hi : Integrable (fun z : ℝ => z^2) μ :=
    (memLp_id_gaussianReal' 2 (by norm_num)).integrable_sq
  let C := r/2 + T * (1/(2*r)) + R
  rw [commonLaw h]
  calc
    _ ≤ ∫ z, C + z^2/R ∂μ := by
      refine integral_mono (integrable_finsetSum _ fun t _ => ?_)
        ((integrable_const _).add (hi.div_const _)) (fun z => fixedNoise hr hR z g u)
      refine Integrable.const_mul ?_ _
      refine Integrable.sub ?_ (integrable_const _)
      apply Integrable.of_bound (by unfold clip; fun_prop) 1
      exact ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact abs_le.mpr (clip_mem _ _)
    _ = _ := by
      rw [integral_add (integrable_const _) (hi.div_const _), integral_div, sq,
        integral_const, probReal_univ, one_smul]
      have e : (V : ℝ)/R = R := (div_eq_iff hR.ne').mpr (by
        rw [← pow_two]; exact (Real.sq_sqrt (by positivity)).symm)
      rw [e]
      simp only [C, R, V, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
      ring
theorem paddedSupport (r : ℝ) (v : ℝ≥0) (g : Fin T → Action) :
    ∀ᵐ a ∂padded L r v g, ∀ t, a t ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [ae_all_iff]
  intro t
  unfold padded
  rw [ae_map_iff (decode_meas _).aemeasurable (measurableSet_Icc.preimage (measurable_pi_apply t))]
  exact ae_of_all _ fun _ => clip_mem _ _

/-- Algorithm 2 in dimension one, including the prescribed learning rate. -/
theorem paddedFTRL {ε δ : ℝ} {v : ℝ≥0} (ht : 0 < T) (h : T ≤ 2^L)
    (he : 0 < ε) (he' : ε ≤ 1) (hd : 0 < δ) (hd' : δ < 1/2) (hv : v ≠ 0)
    (var : 32 * (L+1 : ℝ) * Real.log (1/δ) / ε^2 ≤ v) :
    ProbApproxDP (padded (T := T) L (Real.sqrt T) v) HammingAdj ε δ ∧
    Causal (padded (T := T) L (Real.sqrt T) v) ∧
    ∀ (g : Fin T → Action) (u : Action),
      regret L (Real.sqrt T) v g u ≤ Real.sqrt T + 2 * Real.sqrt ((L+1 : ℝ)*v) := by
  refine ⟨paddedPrivacy he he' hd hd' hv var, paddedCausal h _ _, fun g u => ?_⟩
  have hr : 0 < Real.sqrt T := by positivity
  refine (paddedRegret h hr hv g u).trans_eq ?_
  congr 1
  field_simp
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) T)]

end FTRL

namespace VectorTree
open scoped RealInnerProductSpace
variable {d T L : ℕ}

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Ball (d : ℕ) := {x : E d // ‖x‖ ≤ 1}

def play (r : ℝ) (y : E d) : E d := (-(max r ‖y‖)⁻¹) • y

lemma feasible {r : ℝ} (hr : 0 < r) (y : E d) : ‖play r y‖ ≤ 1 := by
  have hp := hr.trans_le (le_max_left r ‖y‖)
  rw [play, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr hp),
    inv_mul_le_iff₀ hp, mul_one]
  exact le_max_right _ _

def value (r : ℝ) (y : E d) := ⟪y, play r y⟫ + r/2 * ‖play r y‖^2

lemma optimal {r : ℝ} (hr : 0 < r) (y u : E d) (hu : ‖u‖ ≤ 1) :
    value r y + r/2 * ‖u - play r y‖^2 ≤ ⟪y,u⟫ + r/2 * ‖u‖^2 := by
  let m := max r ‖y‖
  have hp : 0 < m := hr.trans_le (le_max_left _ _)
  have he : y = (-m) • play r y := by
    change y = (-m) • (-m⁻¹) • y
    rw [smul_smul, neg_mul_neg, mul_inv_cancel₀ hp.ne', one_smul]
  have aux : 0 ≤ (m-r) * (‖play r y‖^2 - ⟪play r y,u⟫) := by
    rcases le_total ‖y‖ r with h|h
    · simp [m, max_eq_left h]
    have hn : ‖play r y‖ = 1 := by
      rw [play, norm_smul, Real.norm_eq_abs, abs_neg, max_eq_right h,
        abs_of_pos (inv_pos.mpr (hr.trans_le h)), inv_mul_cancel₀ (hr.trans_le h).ne']
    exact mul_nonneg (sub_nonneg.mpr (le_max_left _ _)) (sub_nonneg.mpr
      ((real_inner_le_norm _ _).trans (by rw [hn, one_mul, one_pow]; exact hu)))
  unfold value
  rw [norm_sub_sq_real, real_inner_comm (play r y) u, congrArg (fun z => ⟪z, u⟫) he,
    congrArg (fun z => ⟪z, play r y⟫) he, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  linarith

lemma step {r : ℝ} (hr : 0 < r) (y : E d) (g : Ball d) :
    ⟪g.val,play r y⟫ ≤ value r (y+g.val) - value r y + 1/(2*r) := by
  let w := play r (y+g.val)
  have h := optimal hr y w (feasible hr _)
  have a : ⟪g.val,play r y - w⟫ ≤ r/2 * ‖w - play r y‖^2 + 1/(2*r) := by
    refine (real_inner_le_norm _ _).trans ?_
    rw [norm_sub_rev, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (r * ‖w - play r y‖ - ‖g.val‖), g.property, norm_nonneg g.val]
  rw [inner_sub_right] at a
  change _ ≤ (⟪y + g.val,w⟫ + r/2 * ‖w‖^2) - _ + _
  rw [inner_add_left]
  linarith

def history (g : Fin T → Ball d) (t : ℕ) : E d :=
  ∑ i : Fin T, if i.val < t then (g i).val else 0

lemma fixed {r R : ℝ} (hr : 0 < r) (hR : 0 < R) (z : E d)
    (g : Fin T → Ball d) (u : Ball d) :
    ∑ t : Fin T, ⟪(g t).val, play r (z + history g t.val) - u.val⟫ ≤
      r/2 + T * (1/(2*r)) + R + ‖z‖^2/R := by
  let F := fun t => value r (z + history g t)
  have st (t : Fin T) : ⟪(g t).val, play r (z + history g t.val) - u.val⟫ ≤
      F (t.val+1) - F t.val + 1/(2*r) - ⟪(g t).val,u.val⟫ := by
    have e : history g (t.val+1) = history g t.val + (g t).val := by
      unfold history
      rw [← sub_eq_iff_eq_add', ← sum_sub_distrib, sum_eq_single t]
      · simp
      · intro j _ hj
        have := Fin.val_ne_of_ne hj
        simp [show j.val < t.val+1 ↔ j.val < t.val by omega]
      · simp
    unfold F
    rw [e, ← add_assoc, inner_sub_right]
    exact sub_le_sub (step hr _ _) le_rfl
  have tel : ∑ t : Fin T, (F (t.val+1) - F t.val) = F T - F 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => F (i+1) - F i), sum_range_sub]
  have h := sum_le_sum (s := univ) (fun t _ => st t)
  rw [sum_sub_distrib, sum_add_distrib, tel, ← sum_inner, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h
  have last : F T ≤ ⟪z,u.val⟫ + ⟪∑ t, (g t).val,u.val⟫ + r/2 := by
    have e : history g T = ∑ t, (g t).val := by simp [history]
    unfold F
    rw [e, ← inner_add_left]
    have hu : ‖u.val‖^2 ≤ 1 := by nlinarith [u.property, norm_nonneg u.val]
    nlinarith [optimal hr (z + ∑ t, (g t).val) u.val u.property,
      mul_nonneg hr.le (sq_nonneg ‖u.val - play r (z + ∑ t, (g t).val)‖)]
  have first : ⟪z,u.val⟫ - F 0 ≤ R + ‖z‖^2/R := by
    have e : F 0 = value r z := by simp [F, history]
    rw [e]
    have m : ⟪z,u.val - play r z⟫ ≤ R + ‖z‖^2/R := by
      refine (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (add_le_add u.property (feasible hr z))) (norm_nonneg z)).trans ?_)
      rw [← sub_le_iff_le_add', le_div_iff₀ hR]
      nlinarith [sq_nonneg (‖z‖ - R)]
    rw [inner_sub_right] at m
    unfold value
    nlinarith [mul_nonneg hr.le (sq_nonneg ‖play r z‖)]
  linarith

lemma flatLaw {ι κ : Type} [Fintype ι] [Fintype κ] (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (Measure.pi (fun _ : ι => Measure.pi (fun _ : κ => μ))).map
      (fun z (i : ι × κ) => z i.1 i.2) = Measure.pi (fun _ => μ) := by
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hs)]
  have e : (fun (z : ι → κ → ℝ) (i : ι × κ) => z i.1 i.2) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun j => Set.univ.pi fun k => s (j,k)) := by
    ext z
    simp [Set.mem_pi]
  rw [e, Measure.pi_pi, Fintype.prod_prod_type]
  simp only [Measure.pi_pi]

def tree (L : ℕ) (g : Fin T → Ball d) (i : Fin d × Node T L) :=
  Sum.elim (dyadicNodeSum L (fun t => (g t).val i.1)) (fun _ => 0) i.2

lemma sensitivity (g h : Fin T → Ball d) (adj : HammingAdj g h) :
    ∑ i, (tree L g i - tree L h i)^2 ≤ Real.sqrt (4*(L+1 : ℝ)) ^ 2 := by
  classical
  rw [Real.sq_sqrt (by positivity), Fintype.sum_prod_type]
  by_cases eq : g = h
  · subst h
    simp
    positivity
  obtain ⟨k,hk⟩ := Function.ne_iff.mp eq
  have same (i : Fin T) (hi : i ≠ k) : g i = h i := by
    by_contra hn
    exact hi (Finset.card_le_one.mp (show (univ.filter fun t => g t ≠ h t).card ≤ 1 from adj)
      i (mem_filter.mpr ⟨mem_univ _,hn⟩) k (mem_filter.mpr ⟨mem_univ _,hk⟩))
  let w := (g k).val - (h k).val
  have hnorm : ‖w‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [(g k).property,(h k).property])
  calc
    _ ≤ ∑ j : Fin d, ‖w j‖^2 * (L+1 : ℝ) := by
      refine sum_le_sum fun j _ => ?_
      let a := fun t => (g t).val j
      let b := fun t => (h t).val j
      have supp : (univ.filter fun t => a t ≠ b t).card ≤ 1 := by
        apply card_le_one.mpr
        have aux (i) (hi : i ∈ univ.filter fun t => a t ≠ b t) : i = k := by
          by_contra he
          exact (mem_filter.mp hi).2 (by simp [a,b,same i he])
        exact fun i hi l hl => (aux i hi).trans (aux l hl).symm
      have hb (node : DyadicNode L) :
          |dyadicNodeSum L a node - dyadicNodeSum L b node| ≤ ‖w j‖ := by
        unfold dyadicNodeSum
        rw [← sum_sub_distrib, sum_eq_single k]
        · split
          · simp [w,a,b]
          · simp
        · intro i _ hi
          simp [a,b,same i hi]
        · simp
      rw [Fintype.sum_sum_type]
      simpa [tree,a,b] using dyadicTree_l2_sq_le a b (norm_nonneg _) supp hb
    _ ≤ _ := by
      rw [← sum_mul, ← EuclideanSpace.norm_sq_eq]
      gcongr
      nlinarith [norm_nonneg w]

def total (t : Fin T) (z : Fin d × Node T L → ℝ) : E d :=
  WithLp.toLp 2 fun j => ∑ i ∈ cells L t, z (j,i)

lemma total_meas (t : Fin T) : Measurable (@total d T L t) := by
  unfold total
  fun_prop

lemma total_tree (h : T ≤ 2^L) (t : Fin T) (g : Fin T → Ball d) :
    total t (tree L g) = history g t.val := by
  ext j
  change (∑ i ∈ cells L t, tree L g (j,i)) = _
  unfold cells history
  rw [sum_disjSum, WithLp.ofLp_sum, Finset.sum_apply]
  simpa [tree, apply_ite, ite_apply] using
    sum_dyadicPrefixNodes_eq_prefixSum h (fun i => (g i).val j) t.isLt.le

def draw (d T L : ℕ) (v : ℝ≥0) : Measure (Fin d × Node T L → ℝ) :=
  Measure.pi (fun _ => gaussianReal 0 v)

def normal (d : ℕ) (v : ℝ≥0) : Measure (Fin d → ℝ) :=
  Measure.pi (fun _ => gaussianReal 0 v)

instance (v : ℝ≥0) : IsProbabilityMeasure (normal d v) := by unfold normal; infer_instance

lemma marginal (t : Fin T) (v : ℝ≥0) :
    (draw d T L v).map (total t) =
      (normal d ((L+1)*v)).map (WithLp.toLp 2) := by
  unfold draw
  rw [← flatLaw, Measure.map_map (total_meas _) (by fun_prop)]
  let f := fun (_ : Fin d) (z : Node T L → ℝ) => ∑ i ∈ cells L t, z i
  have hm (j) : Measurable (f j) := by unfold f; fun_prop
  have law (j) : (noise T L v).map (f j) = gaussianReal 0 ((L+1)*v) := by
    simp [f, noise_sum, cells_card]
  have inst (j) : IsProbabilityMeasure ((noise T L v).map (f j)) := by rw [law j]; infer_instance
  change (Measure.pi (fun _ : Fin d => noise T L v)).map
    (WithLp.toLp 2 ∘ fun z j => f j (z j)) = _
  rw [← Measure.map_map (by fun_prop) (by unfold f; fun_prop),
    Measure.pi_map_pi (f := f) (fun j => (hm j).aemeasurable)]
  simp_rw [law]
  rfl

def act {r : ℝ} (hr : 0 < r) (y : E d) : Ball d := ⟨play r y, feasible hr y⟩

lemma act_meas {r : ℝ} (hr : 0 < r) : Measurable (@act d r hr) := by
  unfold act play
  fun_prop

def release {r : ℝ} (hr : 0 < r) (z : Fin d × Node T L → ℝ) (t : Fin T) :=
  act hr (total t z)

lemma release_meas {r : ℝ} (hr : 0 < r) : Measurable (@release d T L r hr) :=
  Measurable.of_eval fun t => (act_meas hr).comp (total_meas t)

def algorithm (L : ℕ) {r : ℝ} (hr : 0 < r) (v : ℝ≥0) (g : Fin T → Ball d) :=
  (gaussianVecMech (tree L) v g).map (release hr)

theorem jointZCDP {ρ : ℝ} {v : ℝ≥0} (hp : 0 < ρ) (hv : v ≠ 0)
    (hvar : 4 * (L+1 : ℝ) / (2*ρ) ≤ v) :
    ProbZCDP (gaussianVecMech (@tree d T L) v) HammingAdj ρ :=
  ⟨fun _ => inferInstance, hp.le, gaussianVecMech_zcdp (Real.sqrt_nonneg _) hp sensitivity hv
    (by rw [Real.sq_sqrt (by positivity)]; exact hvar)⟩

theorem privacy {ε δ r : ℝ} (hr : 0 < r) {v : ℝ≥0} (he : 0 < ε) (he' : ε ≤ 1)
    (hd : 0 < δ) (hd' : δ < 1/2) (hv : v ≠ 0)
    (hvar : 32 * (L+1 : ℝ) * Real.log (1/δ) / ε^2 ≤ v) :
    ProbApproxDP (algorithm (d := d) (T := T) L hr v) HammingAdj ε δ := by
  have dp := gaussianVecMech_probApproxDP (Real.sqrt_nonneg (4*(L+1 : ℝ))) he he' hd hd'
    (sensitivity (T := T) (d := d)) hv (by rw [Real.sq_sqrt (by positivity)]; convert hvar using 1; ring)
  exact ⟨fun _ => (Measure.isProbabilityMeasure_map_iff (release_meas hr).aemeasurable).mpr inferInstance,
    he.le, hd.le, dp.2.2.2.postprocess_map (release_meas hr)⟩

def runTree {r : ℝ} (hr : 0 < r) (g : Fin T → Ball d)
    (z : Fin d × Node T L → ℝ) (t : Fin T) := act hr (total t z + history g t.val)

lemma run_meas {r : ℝ} (hr : 0 < r) (g : Fin T → Ball d) :
    Measurable (runTree (L := L) hr g) :=
  Measurable.of_eval fun t => (act_meas hr).comp ((total_meas t).add_const _)

lemma coupling (h : T ≤ 2^L) {r : ℝ} (hr : 0 < r) (v : ℝ≥0) (g : Fin T → Ball d) :
    algorithm L hr v g = (draw d T L v).map (runTree hr g) := by
  let add := fun i z => z + tree L g i
  have hm (i) : Measurable (add i) := measurable_id.add_const _
  have law (i) : (gaussianReal 0 v).map (add i) = gaussianReal (tree L g i) v := by
    simp [add, gaussianReal_map_add_const]
  have inst (i) : IsProbabilityMeasure ((gaussianReal 0 v).map (add i)) :=
    (Measure.isProbabilityMeasure_map_iff (hm i).aemeasurable).mpr inferInstance
  have eq : (draw d T L v).map (fun z i => add i (z i)) = gaussianVecMech (tree L) v g := by
    unfold draw
    rw [Measure.pi_map_pi (f := add) (fun i => (hm i).aemeasurable)]
    simp_rw [law]
    rfl
  unfold algorithm
  rw [← eq, Measure.map_map (release_meas hr) (by unfold add; fun_prop)]
  congr 1
  funext z t
  simp only [Function.comp_apply, release, runTree, ← total_tree h t g]
  congr 1
  ext j
  simp [total, add, sum_add_distrib]

theorem causal (h : T ≤ 2^L) {r : ℝ} (hr : 0 < r) (v : ℝ≥0) :
    Causal (algorithm (d := d) (T := T) L hr v) := by
  intro t x y e
  rw [coupling h, coupling h,
    Measure.map_map (Measurable.of_eval fun i : Set.Iic t => measurable_pi_apply i.val) (run_meas _ _),
    Measure.map_map (Measurable.of_eval fun i : Set.Iic t => measurable_pi_apply i.val) (run_meas _ _)]
  congr 1
  funext z i
  have a : history x i.val.val = history y i.val.val := by
    refine sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · rw [e j (lt_of_lt_of_le (show j < i.val from hj) i.property)]
    · rfl
  simp [runTree, a]

abbrev Policy (T d : ℕ) := (Fin T → Ball d) → Measure (Fin T → Ball d)

def risk (M : Policy T d) (g : Fin T → Ball d) (u : Ball d) :=
  ∑ t : Fin T, ∫ a, ⟪(g t).val, (a t).val - u.val⟫ ∂M g

lemma loss_bound (g u x : Ball d) : |⟪g.val,x.val - u.val⟫| ≤ 2 := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  have h : ‖x.val - u.val‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [x.property,u.property])
  exact (mul_le_mul g.property h (norm_nonneg _) zero_le_one).trans (by norm_num)

lemma sameRisk (h : T ≤ 2^L) {r : ℝ} (hr : 0 < r) (v : ℝ≥0)
    (g : Fin T → Ball d) (u : Ball d) :
    risk (algorithm L hr v) g u =
      ∫ z, ∑ t : Fin T, ⟪(g t).val,play r (WithLp.toLp 2 z + history g t.val) - u.val⟫
        ∂normal d ((L+1)*v) := by
  unfold risk
  rw [integral_finsetSum]
  · refine sum_congr rfl fun t _ => ?_
    let F := fun y : E d => ⟪(g t).val,play r (y + history g t.val) - u.val⟫
    have hm : Measurable F := by unfold F play; fun_prop
    have e := congrArg (fun μ => ∫ y, F y ∂μ) (marginal (d := d) (L := L) t v)
    rw [integral_map (total_meas _).aemeasurable hm.aestronglyMeasurable,
      integral_map (by fun_prop) hm.aestronglyMeasurable] at e
    rw [coupling h, integral_map (run_meas _ _).aemeasurable
      ((show Measurable (fun a : Fin T → Ball d => ⟪(g t).val,(a t).val - u.val⟫) by
        fun_prop).aestronglyMeasurable)]
    exact e
  · intro t _
    apply Integrable.of_bound (by unfold play; fun_prop) 2
    exact ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]
      exact loss_bound (g t) u (act hr _)

lemma moment (d : ℕ) (v : ℝ≥0) :
    Integrable (fun z => ‖(WithLp.toLp 2 z : E d)‖^2) (normal d v) ∧
    (∫ z, ‖(WithLp.toLp 2 z : E d)‖^2 ∂normal d v) = d * (v : ℝ) := by
  have sq : (∫ z, z^2 ∂gaussianReal 0 v) = (v : ℝ) := by
    have e := variance_eq_integral (μ := gaussianReal 0 v) (X := fun x : ℝ => x)
      measurable_id.aemeasurable
    simp only [variance_fun_id_gaussianReal, integral_id_gaussianReal, sub_zero] at e
    exact e.symm
  have hi : Integrable (fun z : ℝ => z^2) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal' 2 (by norm_num)).integrable_sq
  have mp (j : Fin d) : MeasurePreserving (fun z => z j) (normal d v) (gaussianReal 0 v) :=
    measurePreserving_eval _ j
  have hj (j : Fin d) : Integrable (fun z => z j ^ 2) (normal d v) :=
    ((mp j).integrable_comp (by fun_prop)).mpr hi
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  refine ⟨integrable_finsetSum _ (fun j _ => hj j), ?_⟩
  rw [integral_finsetSum _ (fun j _ => hj j)]
  have he (j : Fin d) : (∫ z, z j ^ 2 ∂normal d v) = (v : ℝ) := by
    rw [← sq, ← (mp j).map_eq, integral_map (mp j).measurable.aemeasurable (by fun_prop)]
  simp [he]

theorem upper (h : T ≤ 2^L) {r : ℝ} (hr : 0 < r) {v : ℝ≥0}
    (hd : 0 < d) (hv : v ≠ 0) (g : Fin T → Ball d) (u : Ball d) :
    risk (algorithm L hr v) g u ≤ r/2 + T * (1/(2*r)) + 2 * Real.sqrt (d*((L+1 : ℝ)*v)) := by
  let V := (L+1 : ℝ≥0)*v
  let R := Real.sqrt (d*(V : ℝ))
  have hv' : 0 < v := pos_iff_ne_zero.mpr hv
  have hR : 0 < R := by unfold R V; positivity
  let C := r/2 + T * (1/(2*r)) + R
  obtain ⟨hi,sq⟩ := moment d V
  rw [sameRisk h]
  calc
    _ ≤ ∫ z, C + ‖(WithLp.toLp 2 z : E d)‖^2/R ∂normal d V := by
      refine integral_mono (integrable_finsetSum _ fun t _ => ?_)
        ((integrable_const _).add (hi.div_const _)) (fun z => fixed hr hR _ g u)
      apply Integrable.of_bound (by unfold play; fun_prop) 2
      exact ae_of_all _ fun z => by
        rw [Real.norm_eq_abs]
        exact loss_bound (g t) u (act hr _)
    _ = _ := by
      rw [integral_add (integrable_const _) (hi.div_const _), integral_div, sq,
        integral_const, probReal_univ, one_smul]
      have e : d*(V : ℝ)/R = R := (div_eq_iff hR.ne').mpr (by
        rw [← pow_two]; exact (Real.sq_sqrt (by positivity)).symm)
      rw [e]
      simp only [C, R, V, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
      ring

theorem paddedFTRL {ε δ : ℝ} {v : ℝ≥0} (hdim : 0 < d) (ht : 0 < T) (h : T ≤ 2^L)
    (he : 0 < ε) (he' : ε ≤ 1) (hd : 0 < δ) (hd' : δ < 1/2) (hv : v ≠ 0)
    (var : 32 * (L+1 : ℝ) * Real.log (1/δ) / ε^2 ≤ v) :
    let hr : 0 < Real.sqrt T := by positivity
    ProbApproxDP (algorithm (d := d) (T := T) L hr v) HammingAdj ε δ ∧
    Causal (algorithm (d := d) (T := T) L hr v) ∧
    ∀ (g : Fin T → Ball d) (u : Ball d),
      risk (algorithm L hr v) g u ≤ Real.sqrt T + 2 * Real.sqrt (d*((L+1 : ℝ)*v)) := by
  intro hr
  refine ⟨privacy hr he he' hd hd' hv var, causal h hr _, fun g u => ?_⟩
  refine (upper h hr hdim hv g u).trans_eq ?_
  congr 1
  field_simp
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) T)]

theorem treeExample :
    let hr : (0 : ℝ) < 32 := by norm_num
    ProbZCDP (gaussianVecMech (@tree 2 1024 10) 1600) HammingAdj (1/64) ∧
    ProbApproxDP (algorithm (d := 2) (T := 1024) 10 hr 1600) HammingAdj 1 (1/4) ∧
    Causal (algorithm (d := 2) (T := 1024) 10 hr 1600) ∧
    ∀ (g : Fin 1024 → Ball 2) (u : Ball 2), risk (algorithm 10 hr 1600) g u ≤ 408 := by
  intro hr
  refine ⟨jointZCDP (by norm_num) (by norm_num) (by norm_num),
    privacy hr (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) ?_,
    causal (by norm_num) _ _, ?_⟩
  · norm_num
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
  · intro g u
    refine le_trans (upper (by norm_num) hr (by norm_num) (by norm_num) g u) ?_
    norm_num
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 35200)]

section Fingerprint

abbrev Col (T : ℕ) := Fin T → Bool
abbrev Data (T d : ℕ) := Fin d → Col T

def prob (s : ℝ) (x : Col T) := ∫ u in (-1 : ℝ)..1, beta u * wt s u x

def density (s : ℝ) (t : Fin T) (x : Col T) (u : ℝ) :=
  kernel u * (s/2 * signBit (x t)) * ∏ i ∈ univ.erase t, coin s u (x i)

def coeff (s : ℝ) (t : Fin T) (x : Col T) :=
  ∫ u in (-1 : ℝ)..1, density s t x u

def score (s : ℝ) (t : Fin T) (x : Col T) := coeff s t x / prob s x

variable {s : ℝ}

lemma prob_avg (s : ℝ) (f : Col T → ℝ) :
    ∑ x, prob s x * f x = ∫ u in (-1 : ℝ)..1, beta u * iid s f u := by
  simp only [prob, ← intervalIntegral.integral_mul_const, iid, mul_sum, ← mul_assoc]
  rw [intervalIntegral.integral_finsetSum]
  intro x _
  exact Continuous.intervalIntegrable (by unfold beta wt coin; fun_prop) _ _

lemma prob_sum (s : ℝ) : ∑ x : Col T, prob s x = 1 := by
  simpa [iid, mass, beta_mass] using prob_avg s (fun _ : Col T => 1)

lemma prob_nn (hs : 0 ≤ s) (h : s ≤ 1/3) (x : Col T) : 0 ≤ prob s x := by
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro u hu
  exact mul_nonneg (by unfold beta; nlinarith [hu.1,hu.2]) (wt_pos hs (by linarith) hu x)

lemma coeff_le (hs : 0 ≤ s) (h : s ≤ 1/3) (t : Fin T) (x : Col T) :
    |coeff s t x| ≤ prob s x * (3*s/8) := by
  unfold coeff prob
  rw [← intervalIntegral.integral_mul_const]
  have hc : Continuous (density s t x) := by unfold density kernel coin; fun_prop
  have hb : Continuous (fun u => beta u * wt s u x * (3*s/8)) := by
    unfold beta wt coin; fun_prop
  refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans ?_
  refine intervalIntegral.integral_mono_on (by norm_num) (hc.abs.intervalIntegrable _ _)
    (hb.intervalIntegrable _ _) ?_
  intro u hu
  have co (i : Fin T) : 1/3 ≤ coin s u (x i) := by
    unfold coin signBit
    split <;> nlinarith [hu.1, hu.2]
  have hn := prod_nonneg (s := univ.erase t) (fun i _ => (by norm_num : (0 : ℝ) ≤ 1/3).trans (co i))
  have hk : kernel u ≤ beta u / 4 := by
    unfold kernel beta
    nlinarith [mul_nonneg (sq_nonneg u) (show 0 ≤ 1-u^2 by nlinarith [hu.1,hu.2])]
  have he : |signBit (x t)| = 1 := by unfold signBit; split <;> norm_num
  have bk : 0 ≤ kernel u := by unfold kernel; positivity
  unfold density wt
  rw [← mul_prod_erase _ _ (mem_univ t), abs_mul, abs_mul, abs_mul, he,
    abs_of_nonneg hn, abs_of_nonneg bk, abs_of_nonneg (by positivity : 0 ≤ s/2)]
  have he' := mul_le_mul_of_nonneg_right
    (show kernel u ≤ beta u * coin s u (x t) * (3/4) by
      nlinarith [mul_le_mul_of_nonneg_left (co t) (show 0 ≤ beta u by linarith)])
    (mul_nonneg hs hn)
  linarith

lemma score_spec (hs : 0 ≤ s) (h : s ≤ 1/3) (t : Fin T) (x : Col T) :
    prob s x * score s t x = coeff s t x ∧ |score s t x| ≤ 3*s/8 := by
  have b := coeff_le hs h t x
  rcases (prob_nn hs h x).eq_or_lt with e|e
  · rw [← e, zero_mul] at b
    simp [score, ← e, abs_nonpos_iff.mp b]
    positivity
  · rw [score, mul_div_cancel₀ _ e.ne', abs_div, abs_of_pos e, div_le_iff₀ e, mul_comm]
    exact ⟨rfl,b⟩

lemma score_avg (hs : 0 ≤ s) (h : s ≤ 1/3) (t : Fin T) (f : Col T → ℝ) :
    ∑ x, prob s x * (score s t x * f x) =
    ∫ u in (-1 : ℝ)..1, kernel u * ∑ x, wt s u x * (s / 2 *
      (f (Function.update x t true) - f (Function.update x t false))) := by
  simp only [← mul_assoc, (score_spec hs h t _).1, coeff, ← intervalIntegral.integral_mul_const]
  rw [← intervalIntegral.integral_finsetSum]
  · apply intervalIntegral.integral_congr
    intro u _
    have a := eraseSum s u (fun x => kernel u * (s/2 * signBit (x t)) * f x) t
    refine Eq.trans (sum_congr rfl fun x _ => by unfold density; ring) (a.trans ?_)
    dsimp only
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    simp [signBit]
    ring
  · intro x _
    exact Continuous.intervalIntegrable (by unfold density kernel coin; fun_prop) _ _

def Blind (t : Fin T) (f : Col T → ℝ) :=
  ∀ x b, f (Function.update x t b) = f x

lemma cancel (hs : 0 ≤ s) (h : s ≤ 1/3) (t : Fin T) (f : Col T → ℝ) (hf : Blind t f) :
    ∑ x, prob s x * (score s t x * f x) = 0 := by
  rw [score_avg hs h]
  simp [show ∀ x b, f (Function.update x t b) = f x from hf]

lemma columnStein (hs : 0 ≤ s) (h : s ≤ 1/3) (t : Fin T) (f : Col T → ℝ) (hf : Blind t f) :
    ∑ x, prob s x * (signBit (x t) * f x) =
    s * ∑ i : Fin T, ∑ x, prob s x * (score s i x * f x) := by
  have aux (u : ℝ) : iid s (fun x => signBit (x t) * f x) u = s * u * iid s f u := by
    rw [conditionBit s u t, conditionBit s u t, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    simp [show ∀ x b, f (Function.update x t b) = f x from hf, coin, signBit]
    ring
  rw [prob_avg]
  simp_rw [aux, show ∀ u, beta u * (s * u * iid s f u) = s * (beta u * u * iid s f u)
    by intro; ring]
  rw [intervalIntegral.integral_const_mul, betaStein]
  simp_rw [score_avg hs h, slope, mul_sum]
  rw [intervalIntegral.integral_finsetSum, mul_sum]
  intro i _
  exact Continuous.intervalIntegrable (by unfold kernel wt coin; fun_prop) _ _

def best (x : Col T) : ℝ := if 0 ≤ ∑ t, signBit (x t) then 1 else -1

lemma gain (hs : 0 ≤ s) (h : s ≤ 1/3) :
    T * (s * (3/8)) ≤ ∑ x : Col T, prob s x * ∑ t, signBit (x t) * best x := by
  rw [prob_avg, ← beta_abs, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (by norm_num)
    (Continuous.intervalIntegrable (by unfold beta; fun_prop) _ _)
    (Continuous.intervalIntegrable (by unfold beta iid wt coin; fun_prop) _ _)
  intro u hu
  let a : ℝ := if 0 ≤ u then 1 else -1
  have ha : u * a = |u| := by
    unfold a; split <;> rename_i hh
    · simp [abs_of_nonneg hh]
    · simp [abs_of_neg (lt_of_not_ge hh)]
  have he (t : Fin T) : iid s (fun x => signBit (x t) * a) u = s * |u| := by
    rw [conditionBit s u t]
    simp only [Function.update_self]
    rw [← sum_mul, mass, one_mul, ← ha]
    simp [coin,signBit]
    ring
  have hm := sum_congr (s₁ := univ) rfl (fun t _ => he t)
  simp only [iid, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hm
  rw [sum_comm] at hm
  rw [show (T : ℝ) * (s * (beta u * |u|)) = beta u * (T * (s * |u|)) by ring, ← hm]
  apply mul_le_mul_of_nonneg_left _ (by unfold beta; nlinarith [hu.1,hu.2])
  unfold iid
  refine sum_le_sum fun x _ => ?_
  dsimp only
  rw [← mul_sum, ← sum_mul, ← sum_mul]
  apply mul_le_mul_of_nonneg_left _ (wt_pos hs (by linarith) hu x)
  unfold best a
  split_ifs <;> linarith

def weight (s : ℝ) (x : Data T d) := ∏ j, prob s (x j)

lemma weights (s : ℝ) : ∑ x : Data T d, weight s x = 1 := by
  simpa only [weight, prob_sum, prod_const_one] using
    (Fintype.prod_sum (fun (_ : Fin d) (x : Col T) => prob s x)).symm

lemma integrateColumn (s : ℝ) (j : Fin d) (f : Data T d → ℝ) :
    ∑ x, weight s x * f x =
      ∑ x, weight s x * ∑ y, prob s y * f (Function.update x j y) := by
  let swap : Data T d × Col T → Data T d × Col T :=
    fun p => (Function.update p.1 j p.2, p.1 j)
  have inv : Function.Involutive swap := fun p => by simp [swap]
  have e := Equiv.sum_comp inv.toPerm (fun p => weight s p.1 * (prob s p.2 * f p.1))
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at e
  simp only [← mul_sum, ← sum_mul, prob_sum, one_mul] at e
  rw [← e]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  have eq : weight s (Function.update x j y) =
      prob s y * ∏ k ∈ univ.erase j, prob s (x k) := by
    unfold weight
    rw [← mul_prod_erase _ _ (mem_univ j), Function.update_self]
    congr 1
    exact prod_congr rfl fun k hk => by rw [Function.update_of_ne (mem_erase.mp hk).1]
  change weight s (Function.update x j y) * (prob s (x j) * f (Function.update x j y)) = _
  rw [eq, weight, ← mul_prod_erase _ _ (mem_univ j)]
  ring

lemma centered (hs : 0 ≤ s) (h : s ≤ 1/3) (i : Fin T) (j : Fin d)
    (f : Data T d → ℝ)
    (hf : ∀ x b, f (Function.update x j (Function.update (x j) i b)) = f x) :
    ∑ x, weight s x * (score s i (x j) * f x) = 0 := by
  rw [integrateColumn s j]
  refine sum_eq_zero fun x _ => ?_
  simp only [Function.update_self]
  rw [cancel hs h i _ (by
    intro y b
    simpa using hf (Function.update x j y) b), mul_zero]

theorem productStein (hs : 0 ≤ s) (h : s ≤ 1/3) (t : Fin T) (j : Fin d)
    (f : Data T d → ℝ)
    (hf : ∀ x b, f (Function.update x j (Function.update (x j) t b)) = f x) :
    ∑ x, weight s x * (signBit (x j t) * f x) =
    s * ∑ i : Fin T, ∑ x, weight s x * (score s i (x j) * f x) := by
  rw [integrateColumn s j]
  conv_rhs => enter [2,2,i]; rw [integrateColumn s j]
  rw [sum_comm (f := fun i x => weight s x * ∑ y, prob s y *
    (score s i (Function.update x j y j) * f (Function.update x j y))), mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [Function.update_self, ← mul_sum]
  rw [columnStein hs h t (fun y => f (Function.update x j y)) (by
    intro y b
    simpa using hf (Function.update x j y) b)]
  ring

abbrev Law (T d : ℕ) := Measure (Fin T → Ball d)
def coord (t : Fin T) (j : Fin d) (a : Fin T → Ball d) := (a t).val j

lemma coord_meas (t : Fin T) (j : Fin d) : Measurable (coord t j) := by
  unfold coord
  fun_prop

lemma coord_bd (t : Fin T) (j : Fin d) (a : Fin T → Ball d) : |coord t j a| ≤ 1 :=
  (Real.norm_eq_abs _).symm.le.trans ((PiLp.norm_apply_le (a t).val j).trans (a t).property)

lemma coord_int (t : Fin T) (j : Fin d) (μ : Law T d) [IsProbabilityMeasure μ] :
    Integrable (coord t j) μ :=
  Integrable.of_bound (coord_meas _ _).aestronglyMeasurable 1
    (ae_of_all _ fun a => by rw [Real.norm_eq_abs]; exact coord_bd _ _ _)

lemma pair_int (t : Fin T) (j k : Fin d) (μ : Law T d) [IsProbabilityMeasure μ] :
    Integrable (fun a => coord t j a * coord t k a) μ := by
  apply Integrable.of_bound ((coord_meas _ _).mul (coord_meas _ _)).aestronglyMeasurable 1
  refine ae_of_all _ fun a => ?_
  rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
  exact (mul_le_mul (coord_bd _ _ _) (coord_bd _ _ _) (abs_nonneg _) zero_le_one).trans (by norm_num)

def traceRow (s : ℝ) (i t : Fin T) (x : Data T d) (a : Fin T → Ball d) :=
  ∑ j, score s i (x j) * coord t j a

lemma row_meas (s : ℝ) (i t : Fin T) (x : Data T d) : Measurable (traceRow s i t x) :=
  Finset.measurable_fun_sum _ fun _ _ => measurable_const.mul (coord_meas _ _)

lemma energy (t : Fin T) (a : Fin T → Ball d) : ∑ j, coord t j a ^ 2 ≤ 1 := by
  have he : ‖(a t).val‖^2 ≤ 1 := by nlinarith [(a t).property, norm_nonneg (a t).val]
  simpa [EuclideanSpace.norm_sq_eq, coord] using he

lemma row_bound (hs : 0 ≤ s) (h : s ≤ 1/3) (i t : Fin T) (x : Data T d)
    (a : Fin T → Ball d) : |traceRow s i t x a| ≤ Real.sqrt d * (3*s/8) := by
  have hc : ∑ j, score s i (x j)^2 ≤ d * (3*s/8)^2 := by
    simpa using sum_le_sum (s := univ) (fun j _ => sq_le_sq.mpr
      ((score_spec hs h i (x j)).2.trans (le_abs_self _)))
  have hb := (sum_mul_sq_le_sq_mul_sq univ (fun j => score s i (x j)) (fun j => coord t j a)).trans
    (mul_le_mul hc (energy t a) (by positivity) (by positivity))
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity)]
  simpa [traceRow] using hb

lemma row_mean (s : ℝ) (i t : Fin T) (x : Data T d) (μ : Law T d) [IsProbabilityMeasure μ] :
    (∫ a, traceRow s i t x a ∂μ) = ∑ j, score s i (x j) * ∫ a, coord t j a ∂μ := by
  unfold traceRow
  rw [integral_finsetSum _ (fun j _ => (coord_int t j μ).const_mul _)]
  simp_rw [integral_const_mul]

lemma row_sq (s : ℝ) (i t : Fin T) (x : Data T d) (μ : Law T d) [IsProbabilityMeasure μ] :
    (∫ a, traceRow s i t x a ^ 2 ∂μ) =
      ∑ j, ∑ k, score s i (x j) * (score s i (x k) *
        ∫ a, coord t j a * coord t k a ∂μ) := by
  simp_rw [← integral_const_mul]
  have e (a) : traceRow s i t x a ^ 2 = ∑ j, ∑ k, score s i (x j) * (score s i (x k) *
      (coord t j a * coord t k a)) := by
    unfold traceRow
    rw [sq, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by ring
  simp_rw [e]
  have hi (j k : Fin d) := ((pair_int t j k μ).const_mul (score s i (x k))).const_mul
    (score s i (x j))
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun k _ => hi j k)]
  exact sum_congr rfl fun j _ => integral_finsetSum _ fun k _ => hi j k

def omitRow (i : Fin T) (x : Data T d) : Data T d := fun j => Function.update (x j) i false

lemma omit_update (i : Fin T) (x : Data T d) (j : Fin d) (b : Bool) :
    omitRow i (Function.update x j (Function.update (x j) i b)) = omitRow i x := by
  funext k
  by_cases hk : k = j
  · subst k; simp [omitRow]
  · simp [omitRow,hk]

lemma weight_nn (hs : 0 ≤ s) (h : s ≤ 1/3) (x : Data T d) : 0 ≤ weight s x :=
  prod_nonneg fun _ _ => prob_nn hs h _

lemma decoupled (hs : 0 ≤ s) (h : s ≤ 1/3) (i t : Fin T) (P : Data T d → Law T d)
    [∀ x, IsProbabilityMeasure (P x)] :
    (∑ x, weight s x * ∫ a, traceRow s i t x a ∂P (omitRow i x)) = 0 ∧
    (∑ x, weight s x * ∫ a, traceRow s i t x a ^ 2 ∂P (omitRow i x)) ≤ (3*s/8)^2 := by
  constructor
  · simp_rw [row_mean, mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun j _ => centered hs h i j
      (fun x => ∫ a, coord t j a ∂P (omitRow i x)) ?_
    intro x b
    rw [omit_update]
  let A := fun (x : Data T d) j k =>
    ∫ a, coord t j a * coord t k a ∂P (omitRow i x)
  let F := fun (j k : Fin d) (x : Data T d) =>
    weight s x * (score s i (x j) * (score s i (x k) * A x j k))
  have cross (j k) (hk : k ≠ j) : ∑ x, F j k x = 0 := by
    refine centered hs h i j (fun x => score s i (x k) * A x j k) ?_
    intro x b
    simp [A,hk,omit_update]
  simp_rw [row_sq, mul_sum]
  change ∑ x, ∑ j, ∑ k, F j k x ≤ _
  rw [sum_comm]
  have diag (j) : ∑ x, ∑ k, F j k x = ∑ x, F j j x := by
    rw [sum_comm, sum_eq_single j]
    · exact fun k _ hk => cross j k hk
    · simp
  simp_rw [diag]
  rw [sum_comm]
  calc
    _ ≤ ∑ x : Data T d, weight s x * (3*s/8)^2 := by
      refine sum_le_sum fun x _ => ?_
      unfold F
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (weight_nn hs h x)
      have hd : ∑ j, A x j j ≤ 1 := by
        unfold A
        rw [← integral_finsetSum _ (fun j _ => pair_int t j j _)]
        refine (integral_mono (integrable_finsetSum _ (fun j _ => pair_int t j j _))
          (integrable_const (1 : ℝ)) (fun a => ?_)).trans (by simp)
        simpa only [sq] using energy t a
      refine le_trans ?_ ((mul_le_mul_of_nonneg_left hd (sq_nonneg (3*s/8))).trans_eq (mul_one _))
      rw [mul_sum]
      refine sum_le_sum fun j _ => ?_
      rw [← mul_assoc, ← sq]
      exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr
        ((score_spec hs h i _).2.trans (le_abs_self _))) (integral_nonneg fun _ => mul_self_nonneg _)
    _ = _ := by rw [← sum_mul, weights, one_mul]

lemma weightedRoot (hs : 0 ≤ s) (h : s ≤ 1/3) (f : Data T d → ℝ)
    (hf : ∑ x, weight s x * f x ≤ (3*s/8)^2) (hn : ∀ x, 0 ≤ f x) :
    ∑ x, weight s x * Real.sqrt (f x) ≤ 3*s/8 := by
  let c := ∑ x, weight s x * Real.sqrt (f x)
  have he := sum_nonneg (s := univ) (fun x _ => mul_nonneg (weight_nn hs h x)
    (sq_nonneg (Real.sqrt (f x) - c)))
  simp_rw [sub_sq, Real.sq_sqrt (hn _), mul_add, mul_sub,
    show ∀ x, weight s x * (2 * Real.sqrt (f x) * c) =
      weight s x * Real.sqrt (f x) * (2*c) by intro; ring,
    sum_add_distrib, sum_sub_distrib, ← sum_mul, weights] at he
  change c ≤ _
  change 0 ≤ ∑ x, weight s x * f x - c * (2*c) + 1 * c^2 at he
  nlinarith

def pack (z : Fin d → ℝ) (hz : ∀ j, |z j| = 1) : Ball d :=
  ⟨WithLp.toLp 2 (fun j => z j / Real.sqrt d), by
    apply le_of_sq_le_sq _ zero_le_one
    rw [EuclideanSpace.norm_sq_eq]
    change ∑ j, ‖z j / Real.sqrt d‖^2 ≤ _
    simp only [Real.norm_eq_abs, abs_div, hz, abs_of_nonneg (Real.sqrt_nonneg _), div_pow,
      Real.sq_sqrt (Nat.cast_nonneg _), sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, one_pow]
    by_cases hd : (d : ℝ) = 0
    · simp [hd]
    · rw [mul_one_div_cancel hd]⟩

def gradients (x : Data T d) (t : Fin T) : Ball d :=
  pack (fun j => -signBit (x j t)) (by intro j; unfold signBit; split <;> norm_num)

def benchmark (x : Data T d) : Ball d :=
  pack (fun j => best (x j)) (by intro j; unfold best; split <;> norm_num)

lemma rowAdjacent (x : Data T d) (i : Fin T) :
    HammingAdj (gradients x) (gradients (omitRow i x)) := by
  classical
  have eq (k : Fin T) (hk : k ≠ i) : gradients x k = gradients (omitRow i x) k := by
    ext j
    simp [gradients,pack,omitRow,hk]
  change (univ.filter fun k => gradients x k ≠ gradients (omitRow i x) k).card ≤ 1
  apply card_le_one.mpr
  intro k hk l hl
  exact (of_not_not fun h => (mem_filter.mp hk).2 (eq k h) : k = i).trans
    (of_not_not fun h => (mem_filter.mp hl).2 (eq l h) : l = i).symm

variable {M : Policy T d} {ε δ : ℝ}

lemma privateTrace (hs : 0 < s) (h : s ≤ 1/3) (hd : 0 < d)
    (dp : ProbApproxDP M HammingAdj ε δ) (he : ε ≤ 1) (i t : Fin T) :
    ∑ x, weight s x * (∫ a, traceRow s i t x a ∂M (gradients x)) ≤
      2*ε*(3*s/8) + 2*δ*(Real.sqrt d * (3*s/8)) := by
  have := dp.1
  let P := fun x => M (gradients x)
  have inst (x) : IsProbabilityMeasure (P x) := dp.1 _
  obtain ⟨hz,hv⟩ := decoupled hs.le h i t P
  let f := fun x => ∫ a, traceRow s i t x a ^ 2 ∂P (omitRow i x)
  have hb := weightedRoot hs.le h f hv (fun _ => integral_nonneg fun _ => sq_nonneg _)
  let C := 2*δ*(Real.sqrt d * (3*s/8))
  have hi (x) :
      weight s x * ((∫ a, traceRow s i t x a ∂P x) -
        ∫ a, traceRow s i t x a ∂P (omitRow i x)) ≤
      weight s x * (2*ε*Real.sqrt (f x) + C) := by
    refine mul_le_mul_of_nonneg_left ?_ (weight_nn hs.le h x)
    exact transferDifference (dp.2.2.2 _ _ (rowAdjacent x i))
      (dp.2.2.2 _ _ (hammingAdj_symm (rowAdjacent x i))) dp.2.1 he dp.2.2.1
      (by positivity) (row_meas s i t x) (row_bound hs.le h i t x)
  have ha := sum_le_sum (s := univ) (fun x _ => hi x)
  simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, hz, sub_zero,
    ← sum_mul (a := C), weights, one_mul, mul_left_comm (weight s _) (2*ε), ← mul_sum] at ha
  exact ha.trans (add_le_add_left (mul_le_mul_of_nonneg_left hb
    (mul_nonneg (by norm_num) dp.2.1)) _)

def mean (M : Policy T d) (t : Fin T) (j : Fin d) (x : Data T d) :=
  ∫ a, coord t j a ∂M (gradients x)

lemma pastOnly (hc : Causal M) (t : Fin T) (j : Fin d) (x : Data T d) (b : Bool) :
    mean M t j (Function.update x j (Function.update (x j) t b)) = mean M t j x := by
  let y := Function.update x j (Function.update (x j) t b)
  have e := hc t (gradients y) (gradients x) (by
    intro i hi
    ext k
    by_cases hk : k = j
    · subst k; simp [gradients,pack,y,hi.ne]
    · simp [gradients,pack,y,hk])
  let F := fun a : Set.Iic t → Ball d => (a ⟨t, Set.mem_Iic.mpr le_rfl⟩).val j
  have hm : Measurable F := by unfold F; fun_prop
  have eq := congrArg (fun μ => ∫ a, F a ∂μ) e
  rw [integral_map ((Measurable.of_eval fun i : Set.Iic t => measurable_pi_apply i.val).aemeasurable)
    hm.aestronglyMeasurable, integral_map
    ((Measurable.of_eval fun i : Set.Iic t => measurable_pi_apply i.val).aemeasurable)
    hm.aestronglyMeasurable] at eq
  exact eq

def reward (M : Policy T d) (t : Fin T) (x : Data T d) :=
  ∑ j, signBit (x j t) * mean M t j x

lemma rewardBound (hs : 0 < s) (h : s ≤ 1/3) (hd : 0 < d)
    (dp : ProbApproxDP M HammingAdj ε δ) (he : ε ≤ 1) (hc : Causal M) (t : Fin T) :
    ∑ x, weight s x * reward M t x ≤
      s * (T * (2*ε*(3*s/8) + 2*δ*(Real.sqrt d * (3*s/8)))) := by
  have := dp.1
  unfold reward
  simp_rw [mul_sum]
  rw [sum_comm]
  simp_rw [productStein hs.le h t _ _ (pastOnly hc t _), ← mul_sum]
  rw [sum_comm]
  apply mul_le_mul_of_nonneg_left _ hs.le
  conv_rhs => lhs; rw [← Fintype.card_fin T, ← card_univ]
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm]
  have e := privateTrace hs h hd dp he i t
  simp_rw [row_mean, mul_sum] at e
  exact e

def winnings (x : Data T d) := ∑ j, ∑ t, signBit (x j t) * best (x j)

lemma winningsBound (hs : 0 ≤ s) (h : s ≤ 1/3) :
    d * (T * (s * (3/8))) ≤ ∑ x : Data T d, weight s x * winnings x := by
  unfold winnings
  simp_rw [mul_sum]
  rw [sum_comm]
  conv_lhs => lhs; rw [← Fintype.card_fin d, ← card_univ]
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun j _ => ?_
  simp_rw [← mul_sum]
  rw [integrateColumn s j]
  simp only [Function.update_self]
  rw [← sum_mul, weights, one_mul]
  exact gain hs h

lemma risk_eq (hd : 0 < d) (M : Policy T d) (x : Data T d)
    [IsProbabilityMeasure (M (gradients x))] :
    risk M (gradients x) (benchmark x) =
      winnings x / d - (∑ t, reward M t x) / Real.sqrt d := by
  unfold risk winnings reward
  rw [sum_comm (f := fun j t => signBit (x j t) * best (x j)), sum_div, sum_div, ← sum_sub_distrib]
  refine sum_congr rfl fun t _ => ?_
  let μ := M (gradients x)
  have e (a : Fin T → Ball d) :
      ⟪(gradients x t).val,(a t).val - (benchmark x).val⟫ =
        ∑ j, (signBit (x j t) * best (x j) / d -
          signBit (x j t) * coord t j a / Real.sqrt d) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine sum_congr rfl fun j _ => ?_
    simp [gradients,benchmark,pack,coord]
    have hq : 0 < Real.sqrt d := by positivity
    field_simp
    linear_combination -signBit (x j t) * best (x j) * Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) d)
  simp_rw [e]
  have hi (j : Fin d) : Integrable (fun a =>
      signBit (x j t) * best (x j) / d - signBit (x j t) * coord t j a / Real.sqrt d) μ :=
    (integrable_const _).sub (((coord_int t j μ).const_mul _).div_const _)
  rw [integral_finsetSum _ (fun j _ => hi j), sum_div, sum_div, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_sub (integrable_const _) (((coord_int t j μ).const_mul _).div_const _),
    integral_const, probReal_univ, one_smul, integral_div, integral_const_mul]
  rfl

theorem obliviousStein (hs : 0 < s) (h : s ≤ 1/3) (hd : 0 < d)
    (dp : ProbApproxDP M HammingAdj ε δ) (he : ε ≤ 1) (hc : Causal M) :
    T * (s * (3/8)) - T * (s * (T * (2*ε*(3*s/8) +
      2*δ*(Real.sqrt d * (3*s/8))))) / Real.sqrt d ≤
    ∑ x, weight s x * risk M (gradients x) (benchmark x) := by
  have := dp.1
  simp_rw [risk_eq hd, mul_sub, ← mul_div_assoc (weight s _), sum_sub_distrib, ← sum_div]
  refine sub_le_sub ?_ ?_
  · rw [le_div_iff₀ (by positivity), mul_comm]
    exact winningsBound hs.le h
  · apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    simp_rw [mul_sum]
    rw [sum_comm]
    simpa using sum_le_sum (s := univ) (fun t _ => rewardBound hs h hd dp he hc t)

theorem expectedRegret (dp : ProbApproxDP M HammingAdj ε δ) (hc : Causal M)
    (hd : 0 < d) (ht : 0 < T) (he : 0 < ε) (he' : ε ≤ 1) (hδ : δ ≤ 1/(8*T)) :
    ∃ (g : Fin T → Ball d) (u : Ball d),
      1/32 * min (T : ℝ) (Real.sqrt d / ε) ≤ risk M g u := by
  let s := min (1/3 : ℝ) (Real.sqrt d / (3*T*ε))
  have hs : 0 < s := by unfold s; positivity
  have h : s ≤ 1/3 := min_le_left _ _
  have h1 : s * (3*T*ε) ≤ Real.sqrt d := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have h2 : δ * (8*T) ≤ 1 := (le_div_iff₀ (by positivity)).mp hδ
  have h3 : δ * (8*T) * s ≤ 1/3 := (mul_le_mul_of_nonneg_right h2 hs.le).trans (by simpa using h)
  have b : T * (2*ε*(3*s/8) + 2*δ*(Real.sqrt d * (3*s/8))) ≤ Real.sqrt d * (9/32) := by
    linarith [mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg (d : ℝ))]
  have eq : min (T : ℝ) (Real.sqrt d/ε) = 3*T*s := by
    unfold s
    rw [mul_min_of_nonneg _ _ (by positivity)]
    congr 1 <;> field_simp
  obtain ⟨x,_,hx⟩ := Finset.exists_max_image (univ : Finset (Data T d))
    (fun x => risk M (gradients x) (benchmark x)) univ_nonempty
  refine ⟨gradients x, benchmark x, ?_⟩
  rw [eq]
  calc
    _ ≤ _ := ?_
    _ ≤ _ := obliviousStein hs h hd dp he' hc
    _ ≤ ∑ y : Data T d, weight s y * risk M (gradients x) (benchmark x) :=
      sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hx y hy) (weight_nn hs.le h y)
    _ = _ := by rw [← sum_mul, weights, one_mul]
  rw [le_sub_comm, div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left b (show 0 ≤ T*s by positivity)]

theorem lowerExample (P : Policy 1024 4) (hc : Causal P)
    (dp : ProbApproxDP P HammingAdj (1/256) (1/8192)) :
    ∃ (g : Fin 1024 → Ball 4) (u : Ball 4), 16 ≤ risk P g u := by
  have e := expectedRegret dp hc (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨g,u,h⟩ := e
  refine ⟨g,u,le_trans ?_ h⟩
  norm_num [show Real.sqrt 4 = 2 by rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]; norm_num]

/-- Backwards fourth-moment polynomial for the simple random walk. -/
def envelope (T : ℕ) (k y : ℝ) :=
  12*T*(y^2+k) - (y^4 + 6*k*y^2 + 3*k^2 - 2*k)

lemma walk (S : Finset (Fin T)) :
    iid 0 (fun x => envelope T (T - (S.card : ℝ)) (∑ i ∈ S, signBit (x i))) 0 =
      envelope T T 0 := by
  induction S using Finset.induction_on with
  | empty => simp [iid, ← sum_mul, mass]
  | @insert i S hi ih =>
    rw [conditionBit 0 0 i, ← ih]
    unfold iid
    refine sum_congr rfl fun x _ => ?_
    have e (b : Bool) : ∑ j ∈ insert i S, signBit (Function.update x i b j) =
        signBit b + ∑ j ∈ S, signBit (x j) := by
      rw [sum_insert hi, Function.update_self]
      congr 1
      exact sum_congr rfl fun j hj => by
        rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]
    simp only [e]
    simp only [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, coin, signBit,
      Bool.false_eq_true, ↓reduceIte, envelope]
    ring

lemma walk_gain (ht : 0 < T) :
    Real.sqrt T / 2 ≤ ∑ x : Col T, prob 0 x * ∑ t, signBit (x t) * best x := by
  let R := Real.sqrt T
  have hr : 0 < R := by unfold R; positivity
  have he : R^2 = T := Real.sq_sqrt (by positivity)
  have heq (x : Col T) : prob 0 x = wt 0 0 x := by
    have e (u : ℝ) : wt 0 u x = wt 0 0 x := by simp [wt,coin]
    unfold prob
    simp_rw [e, intervalIntegral.integral_mul_const, beta_mass, one_mul]
  have hw := walk (univ : Finset (Fin T))
  rw [card_univ, Fintype.card_fin, sub_self] at hw
  apply le_of_mul_le_mul_left _ (show 0 < 16 * R^3 by positivity)
  calc
    _ ≤ envelope T T 0 := by
      change 16 * R^3 * (R/2) ≤ _
      unfold envelope
      rw [← he]
      nlinarith [sq_nonneg (R^2)]
    _ = _ := hw.symm
    _ ≤ _ := by
      unfold iid
      rw [mul_sum]
      refine sum_le_sum fun x _ => ?_
      rw [heq, mul_left_comm, ← sum_mul]
      apply mul_le_mul_of_nonneg_left _ (wt_pos le_rfl (by norm_num) (by norm_num) x)
      let y := ∑ t, signBit (x t)
      have e : y * best x = |y| := by
        unfold best
        split
        · rename_i h; rw [mul_one, abs_of_nonneg h]
        · rename_i h; rw [mul_neg_one, abs_of_neg (lt_of_not_ge h)]
      change envelope T 0 y ≤ 16 * R^3 * (y * best x)
      rw [e]
      have hp := mul_nonneg (abs_nonneg y) (mul_nonneg (sq_nonneg (|y| - 2*R))
        (show 0 ≤ |y| + 4*R by positivity))
      have h4 : |y|^4 = y^4 := by rw [show 4 = 2*2 by rfl, pow_mul, sq_abs, pow_mul]
      unfold envelope
      rw [← he]
      nlinarith [congrArg (fun z => R^2*z) (sq_abs y)]

theorem nonprivate (hc : Causal M) (hp : ∀ g, IsProbabilityMeasure (M g))
    (hd : 0 < d) (ht : 0 < T) :
    ∃ (g : Fin T → Ball d) (u : Ball d), Real.sqrt T / 2 ≤ risk M g u := by
  have zero (t : Fin T) : ∑ x, weight 0 x * reward M t x = 0 := by
    unfold reward
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun j _ => ?_
    rw [productStein le_rfl (by norm_num) t j _ (pastOnly hc t j), zero_mul]
  have win : d * (Real.sqrt T / 2) ≤ ∑ x : Data T d, weight 0 x * winnings x := by
    unfold winnings
    simp_rw [mul_sum]
    rw [sum_comm]
    conv_lhs => lhs; rw [← Fintype.card_fin d, ← card_univ]
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun j _ => ?_
    simp_rw [← mul_sum]
    rw [integrateColumn 0 j]
    simp only [Function.update_self]
    rw [← sum_mul, weights, one_mul]
    exact walk_gain ht
  obtain ⟨x,_,hx⟩ := Finset.exists_max_image (univ : Finset (Data T d))
    (fun x => risk M (gradients x) (benchmark x)) univ_nonempty
  refine ⟨gradients x, benchmark x, ?_⟩
  calc
    _ ≤ ∑ y, weight 0 y * risk M (gradients y) (benchmark y) := by
      simp_rw [risk_eq hd, mul_sub, ← mul_div_assoc (weight 0 _), sum_sub_distrib, ← sum_div]
      simp_rw [mul_sum]
      rw [sum_comm (f := fun x t => weight 0 x * reward M t x)]
      simp only [zero, sum_const_zero, zero_div, sub_zero]
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact win
    _ ≤ ∑ y : Data T d, weight 0 y * risk M (gradients x) (benchmark x) :=
      sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hx y hy)
        (weight_nn le_rfl (by norm_num) y)
    _ = _ := by rw [← sum_mul, weights, one_mul]

theorem lower (dp : ProbApproxDP M HammingAdj ε δ) (hc : Causal M)
    (hd : 0 < d) (ht : 0 < T) (he : 0 < ε) (he' : ε ≤ 1) (hδ : δ ≤ 1/(8*T)) :
    ∃ (g : Fin T → Ball d) (u : Ball d),
      (Real.sqrt T + min (T : ℝ) (Real.sqrt d / ε)) / 34 ≤ risk M g u := by
  obtain ⟨g,u,h⟩ := expectedRegret dp hc hd ht he he' hδ
  obtain ⟨g',u',h'⟩ := nonprivate hc dp.1 hd ht
  rcases le_total (risk M g u) (risk M g' u') with e|e
  · exact ⟨g',u',by linarith⟩
  · exact ⟨g,u,by linarith⟩

end Fingerprint
end VectorTree

namespace Adaptive
open VectorTree (Data Col)
variable {T d : ℕ} (m : ℕ)

def Z := ∫ u in (-1 : ℝ)..1, (1-u^2)^m
def prior (u : ℝ) := (1-u^2)^m / Z m
def steinK (u : ℝ) := (1-u^2)^(m+1) / (Z m * (2*(m+1 : ℝ)))
def scale (s : ℝ) := 3*s/(4*(m+1 : ℝ))

lemma Zpos : 0 < Z m := by
  apply intervalIntegral.integral_pos
    (by norm_num) (by fun_prop)
  · intro u hu
    exact pow_nonneg (by nlinarith [hu.1,hu.2]) _
  · exact ⟨0,by norm_num,by simp⟩

lemma prior_nn {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) : 0 ≤ prior m u :=
  div_nonneg (pow_nonneg (by nlinarith [hu.1,hu.2]) _) (Zpos m).le

lemma prior_mass : (∫ u in (-1 : ℝ)..1, prior m u) = 1 := by
  unfold prior
  rw [intervalIntegral.integral_div, show (∫ u in (-1 : ℝ)..1, (1-u^2)^m) = Z m from rfl,
    div_self (Zpos m).ne']

lemma stein_eq (u : ℝ) : steinK m u = prior m u * (1-u^2) / (2*(m+1 : ℝ)) := by
  unfold steinK prior
  rw [pow_succ, ← div_div, div_mul_eq_mul_div]

theorem generalStein (s : ℝ) (f : Col T → ℝ) :
    (∫ u in (-1 : ℝ)..1, prior m u * u * iid s f u) =
    ∫ u in (-1 : ℝ)..1, steinK m u * slope s f u := by
  have hc : Continuous (iid s f) := continuous_iff_continuousAt.mpr fun u =>
    (iid_deriv s f u).continuousAt
  have hd (u : ℝ) : HasDerivAt (fun x => steinK m x * iid s f x)
      (steinK m u * slope s f u - prior m u * u * iid s f u) u := by
    have hk : HasDerivAt (steinK m) (-(prior m u * u)) u := by
      unfold steinK prior
      convert ((((hasDerivAt_id' u).pow 2).const_sub 1).pow (m+1)).div_const
        (Z m * (2*(m+1 : ℝ))) using 1
      simp only [Pi.pow_apply, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Nat.reduceSub,
        pow_one]
      have := Zpos m
      field_simp
      ring
    convert hk.mul (iid_deriv s f u) using 1
    ring
  have h1 : Continuous (fun u => steinK m u * slope s f u) :=
    Continuous.mul (by unfold steinK; fun_prop) (slope_cont s f)
  have h2 : Continuous (fun u => prior m u * u * iid s f u) := by unfold prior; fun_prop
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -1) (b := 1)
    (fun u _ => hd u) ((h1.sub h2).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _)] at e
  simp [steinK] at e
  exact (sub_eq_zero.mp e).symm

def prob (s : ℝ) (x : Col T) := ∫ u in (-1 : ℝ)..1, prior m u * wt s u x

def density (s : ℝ) (t : Fin T) (x : Col T) (u : ℝ) :=
  steinK m u * (s/2 * signBit (x t)) * ∏ i ∈ univ.erase t, coin s u (x i)

def coeff (s : ℝ) (t : Fin T) (x : Col T) :=
  ∫ u in (-1 : ℝ)..1, density m s t x u

def score (s : ℝ) (t : Fin T) (x : Col T) := coeff m s t x / prob m s x

variable {s : ℝ}

lemma prob_avg (s : ℝ) (f : Col T → ℝ) :
    ∑ x, prob m s x * f x = ∫ u in (-1 : ℝ)..1, prior m u * iid s f u := by
  simp only [prob, ← intervalIntegral.integral_mul_const, iid, mul_sum, ← mul_assoc]
  rw [intervalIntegral.integral_finsetSum]
  intro x _
  exact Continuous.intervalIntegrable (by unfold prior wt coin; fun_prop) _ _

lemma prob_sum (s : ℝ) : ∑ x : Col T, prob m s x = 1 := by
  simpa [iid, mass, prior_mass] using prob_avg m s (fun _ : Col T => 1)

lemma prob_nn (hs : 0 ≤ s) (h : s ≤ 1/3) (x : Col T) : 0 ≤ prob m s x := by
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro u hu
  exact mul_nonneg (prior_nn m hu) (wt_pos hs (by linarith) hu x)

lemma coeff_le (hs : 0 ≤ s) (h : s ≤ 1/3) (t : Fin T) (x : Col T) :
    |coeff m s t x| ≤ prob m s x * (scale m s) := by
  unfold coeff prob
  rw [← intervalIntegral.integral_mul_const]
  have hc : Continuous (density m s t x) := by unfold density steinK coin; fun_prop
  have hb : Continuous (fun u => prior m u * wt s u x * (scale m s)) := by
    unfold prior wt coin; fun_prop
  refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans ?_
  refine intervalIntegral.integral_mono_on (by norm_num) (hc.abs.intervalIntegrable _ _)
    (hb.intervalIntegrable _ _) ?_
  intro u hu
  have co (i : Fin T) : 1/3 ≤ coin s u (x i) := by
    unfold coin signBit
    split <;> nlinarith [hu.1, hu.2]
  have hn := prod_nonneg (s := univ.erase t) (fun i _ => (by norm_num : (0 : ℝ) ≤ 1/3).trans (co i))
  have hk : steinK m u * (s / 2) ≤ prior m u * coin s u (x t) * scale m s := by
    rw [stein_eq, scale]
    have hn' := prior_nn m hu
    field_simp
    nlinarith [mul_nonneg (mul_nonneg hn' hs) (sq_nonneg u),
      mul_le_mul_of_nonneg_left (co t) (mul_nonneg hn' hs)]
  have he : |signBit (x t)| = 1 := by unfold signBit; split <;> norm_num
  have bk : 0 ≤ steinK m u := by
    rw [stein_eq]
    exact div_nonneg (mul_nonneg (prior_nn m hu) (by nlinarith [hu.1,hu.2])) (by positivity)
  unfold density wt
  rw [← mul_prod_erase _ _ (mem_univ t), abs_mul, abs_mul, abs_mul, he,
    abs_of_nonneg hn, abs_of_nonneg bk, abs_of_nonneg (by positivity : 0 ≤ s/2)]
  linarith [mul_le_mul_of_nonneg_right hk hn]

lemma score_spec (hs : 0 ≤ s) (h : s ≤ 1/3) (t : Fin T) (x : Col T) :
    prob m s x * score m s t x = coeff m s t x ∧ |score m s t x| ≤ scale m s := by
  have b := coeff_le m hs h t x
  rcases (prob_nn m hs h x).eq_or_lt with e|e
  · rw [← e, zero_mul] at b
    simp [score, ← e, abs_nonpos_iff.mp b]
    unfold scale; positivity
  · rw [score, mul_div_cancel₀ _ e.ne', abs_div, abs_of_pos e, div_le_iff₀ e, mul_comm]
    exact ⟨rfl,b⟩

lemma score_avg (hs : 0 ≤ s) (h : s ≤ 1/3) (t : Fin T) (f : Col T → ℝ) :
    ∑ x, prob m s x * (score m s t x * f x) =
    ∫ u in (-1 : ℝ)..1, steinK m u * ∑ x, wt s u x * (s / 2 *
      (f (Function.update x t true) - f (Function.update x t false))) := by
  simp only [← mul_assoc, (score_spec m hs h t _).1, coeff, ← intervalIntegral.integral_mul_const]
  rw [← intervalIntegral.integral_finsetSum]
  · apply intervalIntegral.integral_congr
    intro u _
    have a := eraseSum s u (fun x => steinK m u * (s/2 * signBit (x t)) * f x) t
    refine Eq.trans (sum_congr rfl fun x _ => by unfold density; ring) (a.trans ?_)
    dsimp only
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    simp [signBit]
    ring
  · intro x _
    exact Continuous.intervalIntegrable (by unfold density steinK coin; fun_prop) _ _

def Blind (t : Fin T) (f : Col T → ℝ) :=
  ∀ x b, f (Function.update x t b) = f x

lemma cancel (hs : 0 ≤ s) (h : s ≤ 1/3) (t : Fin T) (f : Col T → ℝ) (hf : Blind t f) :
    ∑ x, prob m s x * (score m s t x * f x) = 0 := by
  rw [score_avg m hs h]
  simp [show ∀ x b, f (Function.update x t b) = f x from hf]

lemma columnStein (hs : 0 ≤ s) (h : s ≤ 1/3) (t : Fin T) (f : Col T → ℝ) (hf : Blind t f) :
    ∑ x, prob m s x * (signBit (x t) * f x) =
    s * ∑ i : Fin T, ∑ x, prob m s x * (score m s i x * f x) := by
  have aux (u : ℝ) : iid s (fun x => signBit (x t) * f x) u = s * u * iid s f u := by
    rw [conditionBit s u t, conditionBit s u t, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    simp [show ∀ x b, f (Function.update x t b) = f x from hf, coin, signBit]
    ring
  rw [prob_avg]
  simp_rw [aux, show ∀ u, prior m u * (s * u * iid s f u) = s * (prior m u * u * iid s f u)
    by intro; ring]
  rw [intervalIntegral.integral_const_mul, generalStein]
  simp_rw [score_avg m hs h, slope, mul_sum]
  rw [intervalIntegral.integral_finsetSum, mul_sum]
  intro i _
  exact Continuous.intervalIntegrable (by unfold steinK wt coin; fun_prop) _ _

def weight (s : ℝ) (x : Data T d) := ∏ j, prob m s (x j)

lemma weights (s : ℝ) : ∑ x : Data T d, weight m s x = 1 := by
  simpa only [weight, prob_sum, prod_const_one] using
    (Fintype.prod_sum (fun (_ : Fin d) (x : Col T) => prob m s x)).symm

lemma integrateColumn (s : ℝ) (j : Fin d) (f : Data T d → ℝ) :
    ∑ x, weight m s x * f x =
      ∑ x, weight m s x * ∑ y, prob m s y * f (Function.update x j y) := by
  let swap : Data T d × Col T → Data T d × Col T :=
    fun p => (Function.update p.1 j p.2, p.1 j)
  have inv : Function.Involutive swap := fun p => by simp [swap]
  have e := Equiv.sum_comp inv.toPerm (fun p => weight m s p.1 * (prob m s p.2 * f p.1))
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at e
  simp only [← mul_sum, ← sum_mul, prob_sum, one_mul] at e
  rw [← e]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  have eq : weight m s (Function.update x j y) =
      prob m s y * ∏ k ∈ univ.erase j, prob m s (x k) := by
    unfold weight
    rw [← mul_prod_erase _ _ (mem_univ j), Function.update_self]
    congr 1
    exact prod_congr rfl fun k hk => by rw [Function.update_of_ne (mem_erase.mp hk).1]
  change weight m s (Function.update x j y) * (prob m s (x j) * f (Function.update x j y)) = _
  rw [eq, weight, ← mul_prod_erase _ _ (mem_univ j)]
  ring

lemma centered (hs : 0 ≤ s) (h : s ≤ 1/3) (i : Fin T) (j : Fin d)
    (f : Data T d → ℝ)
    (hf : ∀ x b, f (Function.update x j (Function.update (x j) i b)) = f x) :
    ∑ x, weight m s x * (score m s i (x j) * f x) = 0 := by
  rw [integrateColumn m s j]
  refine sum_eq_zero fun x _ => ?_
  simp only [Function.update_self]
  rw [cancel m hs h i _ (by
    intro y b
    simpa using hf (Function.update x j y) b), mul_zero]

theorem productStein (hs : 0 ≤ s) (h : s ≤ 1/3) (t : Fin T) (j : Fin d)
    (f : Data T d → ℝ)
    (hf : ∀ x b, f (Function.update x j (Function.update (x j) t b)) = f x) :
    ∑ x, weight m s x * (signBit (x j t) * f x) =
    s * ∑ i : Fin T, ∑ x, weight m s x * (score m s i (x j) * f x) := by
  rw [integrateColumn m s j]
  conv_rhs => enter [2,2,i]; rw [integrateColumn m s j]
  rw [sum_comm (f := fun i x => weight m s x * ∑ y, prob m s y *
    (score m s i (Function.update x j y j) * f (Function.update x j y))), mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [Function.update_self, ← mul_sum]
  rw [columnStein m hs h t (fun y => f (Function.update x j y)) (by
    intro y b
    simpa using hf (Function.update x j y) b)]
  ring

def mark (s : ℝ) (x : Col T) : ℝ :=
  if T*s/4 ≤ ∑ t, signBit (x t) then 1 else 0

def chance (m : ℕ) (T : ℕ) (s : ℝ) := ∑ x : Col T, prob m s x * mark s x

lemma mark_nn (s : ℝ) (x : Col T) : 0 ≤ mark s x := by unfold mark; split <;> norm_num

lemma sign_mean (s u : ℝ) :
    iid s (fun x : Col T => ∑ t, signBit (x t)) u = T * (s*u) := by
  have he (t : Fin T) : iid s (fun x => signBit (x t)) u = s*u := by
    rw [conditionBit s u t]
    simp only [Function.update_self]
    rw [← sum_mul, mass, one_mul]
    simp [coin,signBit]
    ring
  have e := sum_congr (s₁ := univ) rfl (fun t _ => he t)
  simp only [iid, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at e
  rw [sum_comm] at e
  simpa only [iid,mul_sum] using e

lemma hit_tail (hs : 0 ≤ s) (h : s ≤ 1/3) (ht : 0 < T)
    {u : ℝ} (hu : u ∈ Set.Icc (1/2 : ℝ) (3/4)) :
    s/4 ≤ iid s (@mark T s) u := by
  have a : T * (s*u) ≤ T*s/4 + T * iid s (@mark T s) u := by
    rw [← sign_mean]
    unfold iid
    rw [mul_sum, ← one_mul ((T : ℝ)*s/4), ← mass (T := T) s u, sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    rw [mul_left_comm (T : ℝ), ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (wt_pos hs (by linarith) ⟨by linarith [hu.1],by linarith [hu.2]⟩ x)
    unfold mark
    split
    · have h1 : ∑ t, signBit (x t) ≤ T := by
        simpa using sum_le_sum (s := univ) (fun t _ =>
          show signBit (x t) ≤ 1 by unfold signBit; split <;> norm_num)
      nlinarith
    · linarith
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < T by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hu.1 (show 0 ≤ T*s by positivity)]

theorem tail (hs : 0 ≤ s) (h : s ≤ 1/3) (ht : 0 < T) :
    s / (32 * 4^m) ≤ chance m T s := by
  have hz : Z m ≤ 2 := by
    have e := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (-1 : ℝ) ≤ 1)
      (show IntervalIntegrable (fun u => (1-u^2)^m) volume (-1 : ℝ) 1 from
        Continuous.intervalIntegrable (by fun_prop) _ _)
      (intervalIntegrable_const (c := (1 : ℝ))) (fun u hu => pow_le_one₀
        (by nlinarith [hu.1,hu.2]) (by nlinarith))
    norm_num [Z] at e ⊢
    exact e
  unfold chance
  rw [prob_avg]
  have hc : Continuous (fun u => prior m u * iid s (@mark T s) u) := by
    unfold prior iid wt coin; fun_prop
  refine le_trans ?_ (intervalIntegral.integral_mono_interval
    (by norm_num : (-1 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) ≤ 3/4)
    (by norm_num) ?_ (hc.intervalIntegrable _ _))
  · calc
      _ = ∫ _ in (1/2 : ℝ)..(3/4), (1/4 : ℝ)^m / 2 * (s/4) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, div_pow, one_pow]
        ring
      _ ≤ _ := by
        refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
          (hc.intervalIntegrable _ _) ?_
        intro u hu
        refine mul_le_mul ?_ (hit_tail hs h ht hu) (by positivity)
          (prior_nn m ⟨by linarith [hu.1],by linarith [hu.2]⟩)
        have e : (1/4 : ℝ)^m ≤ (1-u^2)^m :=
          pow_le_pow_left₀ (by norm_num) (by nlinarith [hu.1,hu.2]) _
        exact div_le_div₀ (le_trans (by positivity) e) e (Zpos m) hz
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu' := Set.Ioc_subset_Icc_self hu
    exact mul_nonneg (prior_nn m hu') (sum_nonneg fun x _ =>
      mul_nonneg (wt_pos hs (by linarith) hu' x) (mark_nn _ _))

abbrev Law (T d : ℕ) := Measure (Fin T → Simplex d)
def coord (j : Fin d) (a : Fin T → Simplex d) := capped a j

def active (t : Fin T) (j : Fin d) (a : Fin T → Simplex d) :=
  if usage a t.val j < 1 then (a t).val j else 0

lemma active_meas (t : Fin T) (j : Fin d) : Measurable (active t j) := by
  have hm (i : Fin T) : Measurable (fun a : Fin T → Simplex d => (a i).val j) :=
    (measurable_pi_apply j).comp (measurable_subtypeVal.comp (measurable_pi_apply i))
  refine Measurable.ite (measurableSet_lt ?_ measurable_const) (hm t) measurable_const
  refine Finset.measurable_fun_sum _ fun i _ => ?_
  by_cases hi : i.val < t.val
  · simpa only [hi, ↓reduceIte] using hm i
  · simp only [hi, ↓reduceIte]; exact measurable_const

lemma coord_meas (j : Fin d) : Measurable (@coord T d j) := by
  exact Finset.measurable_fun_sum univ fun t _ => active_meas (T := T) t j

lemma coord_bd (j : Fin d) (a : Fin T → Simplex d) : |coord j a| ≤ 2 := by
  unfold coord
  rw [abs_of_nonneg (capped_bounds a j).1]
  exact (capped_bounds a j).2.1.le

lemma coord_int (j : Fin d) (μ : Law T d) [IsProbabilityMeasure μ] :
    Integrable (coord j) μ :=
  Integrable.of_bound (coord_meas _).aestronglyMeasurable 2
    (ae_of_all _ fun a => by rw [Real.norm_eq_abs]; exact coord_bd _ _)

lemma pair_int (j k : Fin d) (μ : Law T d) [IsProbabilityMeasure μ] :
    Integrable (fun a => coord j a * coord k a) μ := by
  apply Integrable.of_bound ((coord_meas _).mul (coord_meas _)).aestronglyMeasurable 4
  refine ae_of_all _ fun a => ?_
  rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
  exact (mul_le_mul (coord_bd _ _) (coord_bd _ _) (abs_nonneg _) (by norm_num)).trans (by norm_num)

def traceRow (s : ℝ) (i : Fin T) (x : Data T d) (a : Fin T → Simplex d) :=
  ∑ j, score m s i (x j) * coord j a

lemma row_meas (s : ℝ) (i : Fin T) (x : Data T d) : Measurable (traceRow m s i x) :=
  Finset.measurable_fun_sum _ fun _ _ => measurable_const.mul (coord_meas _)

lemma row_bound (hs : 0 ≤ s) (h : s ≤ 1/3) (i : Fin T) (x : Data T d)
    (a : Fin T → Simplex d) : |traceRow m s i x a| ≤ scale m s * T := by
  rw [← usage_mass a]
  unfold traceRow
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [abs_mul, abs_of_nonneg (show 0 ≤ coord j a from (capped_bounds a j).1)]
  exact mul_le_mul (score_spec m hs h i _).2 (capped_bounds a j).2.2
    (capped_bounds a j).1 (by unfold scale; positivity)

lemma row_mean (s : ℝ) (i : Fin T) (x : Data T d) (μ : Law T d) [IsProbabilityMeasure μ] :
    (∫ a, traceRow m s i x a ∂μ) = ∑ j, score m s i (x j) * ∫ a, coord j a ∂μ := by
  unfold traceRow
  rw [integral_finsetSum _ (fun j _ => (coord_int j μ).const_mul _)]
  simp_rw [integral_const_mul]

lemma row_sq (s : ℝ) (i : Fin T) (x : Data T d) (μ : Law T d) [IsProbabilityMeasure μ] :
    (∫ a, traceRow m s i x a ^ 2 ∂μ) =
      ∑ j, ∑ k, score m s i (x j) * (score m s i (x k) *
        ∫ a, coord j a * coord k a ∂μ) := by
  simp_rw [← integral_const_mul]
  have e (a) : traceRow m s i x a ^ 2 = ∑ j, ∑ k, score m s i (x j) * (score m s i (x k) *
      (coord j a * coord k a)) := by
    unfold traceRow
    rw [sq, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by ring
  simp_rw [e]
  have hi (j k : Fin d) := ((pair_int j k μ).const_mul (score m s i (x k))).const_mul
    (score m s i (x j))
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun k _ => hi j k)]
  exact sum_congr rfl fun j _ => integral_finsetSum _ fun k _ => hi j k

def omitRow (i : Fin T) (x : Data T d) : Data T d := fun j => Function.update (x j) i false

lemma omit_update (i : Fin T) (x : Data T d) (j : Fin d) (b : Bool) :
    omitRow i (Function.update x j (Function.update (x j) i b)) = omitRow i x := by
  funext k
  by_cases hk : k = j
  · subst k; simp [omitRow]
  · simp [omitRow,hk]

lemma weight_nn (hs : 0 ≤ s) (h : s ≤ 1/3) (x : Data T d) : 0 ≤ weight m s x :=
  prod_nonneg fun _ _ => prob_nn m hs h _

lemma decoupled (hs : 0 ≤ s) (h : s ≤ 1/3) (i : Fin T) (P : Data T d → Law T d)
    [∀ x, IsProbabilityMeasure (P x)] :
    (∑ x, weight m s x * ∫ a, traceRow m s i x a ∂P (omitRow i x)) = 0 ∧
    (∑ x, weight m s x * ∫ a, traceRow m s i x a ^ 2 ∂P (omitRow i x)) ≤ (scale m s)^2 * (2*T) := by
  constructor
  · simp_rw [row_mean, mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun j _ => centered m hs h i j
      (fun x => ∫ a, coord j a ∂P (omitRow i x)) ?_
    intro x b
    rw [omit_update]
  let A := fun (x : Data T d) j k =>
    ∫ a, coord j a * coord k a ∂P (omitRow i x)
  let F := fun (j k : Fin d) (x : Data T d) =>
    weight m s x * (score m s i (x j) * (score m s i (x k) * A x j k))
  have cross (j k) (hk : k ≠ j) : ∑ x, F j k x = 0 := by
    refine centered m hs h i j (fun x => score m s i (x k) * A x j k) ?_
    intro x b
    simp [A,hk,omit_update]
  simp_rw [row_sq, mul_sum]
  change ∑ x, ∑ j, ∑ k, F j k x ≤ _
  rw [sum_comm]
  have diag (j) : ∑ x, ∑ k, F j k x = ∑ x, F j j x := by
    rw [sum_comm, sum_eq_single j]
    · exact fun k _ hk => cross j k hk
    · simp
  simp_rw [diag]
  rw [sum_comm]
  calc
    _ ≤ ∑ x : Data T d, weight m s x * ((scale m s)^2 * (2*T)) := by
      refine sum_le_sum fun x _ => ?_
      unfold F
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (weight_nn m hs h x)
      have hd : ∑ j, A x j j ≤ 2*T := by
        unfold A
        rw [← integral_finsetSum _ (fun j _ => pair_int j j _)]
        refine (integral_mono (integrable_finsetSum _ (fun j _ => pair_int j j _))
          (integrable_const (2*T : ℝ)) (fun a => ?_)).trans (by simp)
        simpa only [coord,sq] using burn_energy a
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hd (sq_nonneg (scale m s)))
      rw [mul_sum]
      refine sum_le_sum fun j _ => ?_
      rw [← mul_assoc, ← sq]
      exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr
        ((score_spec m hs h i _).2.trans (le_abs_self _))) (integral_nonneg fun _ => mul_self_nonneg _)
    _ = _ := by rw [← sum_mul, weights, one_mul]

lemma weightedRoot (hs : 0 ≤ s) (h : s ≤ 1/3) (f : Data T d → ℝ)
    (hf : ∑ x, weight m s x * f x ≤ (scale m s)^2 * (2*T)) (hn : ∀ x, 0 ≤ f x) :
    ∑ x, weight m s x * Real.sqrt (f x) ≤ scale m s * Real.sqrt (2*T) := by
  let c := ∑ x, weight m s x * Real.sqrt (f x)
  have he := sum_nonneg (s := univ) (fun x _ => mul_nonneg (weight_nn m hs h x)
    (sq_nonneg (Real.sqrt (f x) - c)))
  simp_rw [sub_sq, Real.sq_sqrt (hn _), mul_add, mul_sub,
    show ∀ x, weight m s x * (2 * Real.sqrt (f x) * c) =
      weight m s x * Real.sqrt (f x) * (2*c) by intro; ring,
    sum_add_distrib, sum_sub_distrib, ← sum_mul, weights] at he
  change c ≤ _
  change 0 ≤ ∑ x, weight m s x * f x - c * (2*c) + 1 * c^2 at he
  have hp : 0 ≤ scale m s * Real.sqrt (2*T) := by unfold scale; positivity
  apply le_of_sq_le_sq _ hp
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  linarith

abbrev Plays (T d : ℕ) := Fin T → Simplex d
abbrev Strategy (T d : ℕ) := Fin T → Plays T d → Fin d → Bool
abbrev Player (T d : ℕ) := Strategy T d → Law T d

def legal (B : Strategy T d) :=
  ∀ t a b, (∀ i, i < t → a i = b i) → B t a = B t b

def adjacent (B C : Strategy T d) :=
  legal B ∧ legal C ∧ ∃ i, ∀ t, t ≠ i → B t = C t

def attack (x : Data T d) : Strategy T d :=
  fun t a => burn (fun i j => !(x j i)) a t

lemma attackLegal (x : Data T d) : legal (attack x) :=
  fun t a b he => burn_legal _ a b t he

lemma attackAdjacent (x : Data T d) (i : Fin T) : adjacent (attack x) (attack (omitRow i x)) := by
  refine ⟨attackLegal _, attackLegal _, i, fun t ht => ?_⟩
  funext a j
  simp [attack, burn, omitRow, ht]

variable {P : Player T d} {ε δ : ℝ}

lemma privateTrace (hs : 0 < s) (h : s ≤ 1/3) (ht : 0 < T)
    (dp : ProbApproxDP P adjacent ε δ) (he : ε ≤ 1) (i : Fin T) :
    ∑ x, weight m s x * (∫ a, traceRow m s i x a ∂P (attack x)) ≤
      2*ε*(scale m s * Real.sqrt (2*T)) + 2*δ*(scale m s * T) := by
  have := dp.1
  let Q := fun x => P (attack x)
  have inst (x) : IsProbabilityMeasure (Q x) := dp.1 _
  obtain ⟨hz,hv⟩ := decoupled m hs.le h i Q
  let f := fun x => ∫ a, traceRow m s i x a ^ 2 ∂Q (omitRow i x)
  have hb := weightedRoot m hs.le h f hv (fun _ => integral_nonneg fun _ => sq_nonneg _)
  let C := 2*δ*(scale m s * T)
  have hi (x) :
      weight m s x * ((∫ a, traceRow m s i x a ∂Q x) -
        ∫ a, traceRow m s i x a ∂Q (omitRow i x)) ≤
      weight m s x * (2*ε*Real.sqrt (f x) + C) := by
    refine mul_le_mul_of_nonneg_left ?_ (weight_nn m hs.le h x)
    have had := attackAdjacent x i
    exact transferDifference (dp.2.2.2 _ _ had)
      (dp.2.2.2 _ _ ⟨had.2.1,had.1, i,fun t ht => by
        funext a j; simp [attack,burn,omitRow,ht]⟩) dp.2.1 he dp.2.2.1
      (by unfold scale; positivity) (row_meas m s i x) (row_bound m hs.le h i x)
  have ha := sum_le_sum (s := univ) (fun x _ => hi x)
  simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, hz, sub_zero,
    ← sum_mul (a := C), weights, one_mul, mul_left_comm (weight m s _) (2*ε), ← mul_sum] at ha
  exact ha.trans (add_le_add_left (mul_le_mul_of_nonneg_left hb
    (mul_nonneg (by norm_num) dp.2.1)) _)

lemma active_int (t : Fin T) (j : Fin d) (μ : Law T d) [IsProbabilityMeasure μ] :
    Integrable (active t j) μ := by
  apply Integrable.of_bound (active_meas t j).aestronglyMeasurable 1
  refine ae_of_all _ fun a => ?_
  unfold active
  split
  · rw [Real.norm_eq_abs, abs_of_nonneg ((a t).property.1 j)]
    apply le_trans _ (a t).property.2.le
    exact single_le_sum (fun i _ => (a t).property.1 i) (mem_univ j)
  · simp

def playMean (P : Player T d) (t : Fin T) (j : Fin d) (x : Data T d) :=
  ∫ a, active t j a ∂P (attack x)

lemma blindPlay (hc : Causal P) (t : Fin T) (j : Fin d) (x : Data T d) (b : Bool) :
    playMean P t j (Function.update x j (Function.update (x j) t b)) = playMean P t j x := by
  let y := Function.update x j (Function.update (x j) t b)
  have e := hc t (attack y) (attack x) (by
    intro i hi
    funext a k
    by_cases hk : k = j
    · subst k; simp [attack,burn,y,hi.ne]
    · simp [attack,burn,y,hk])
  let ext := fun (a : Set.Iic t → Simplex d) (i : Fin T) =>
    if h : i ≤ t then a ⟨i,h⟩ else a ⟨t,Set.mem_Iic.mpr le_rfl⟩
  have hm : Measurable ext := by
    refine Measurable.of_eval fun i => ?_
    unfold ext
    by_cases h : i ≤ t <;> simp only [h, ↓reduceDIte] <;> exact measurable_pi_apply _
  have proj : Measurable (fun a : Plays T d => fun i : Set.Iic t => a i) :=
    Measurable.of_eval fun i => measurable_pi_apply i.val
  have eq := congrArg (fun μ => ∫ a, (active t j ∘ ext) a ∂μ) e
  have H := ((active_meas t j).comp hm).aestronglyMeasurable (μ := (P (attack y)).map
    (fun a i => a (i : Set.Iic t)))
  rw [integral_map proj.aemeasurable H, integral_map proj.aemeasurable
    ((active_meas t j).comp hm).aestronglyMeasurable] at eq
  have he (a : Plays T d) : active t j (ext (fun i => a i)) = active t j a := by
    have hu : usage (ext (fun i => a i)) t.val j = usage a t.val j := by
      refine sum_congr rfl fun i _ => ?_
      split_ifs with h
      · simp [ext,(show i < t from h).le]
      · rfl
    rw [active, active, hu]; simp [ext]
  simp only [Function.comp_apply,he] at eq
  exact eq

def advantage (P : Player T d) (x : Data T d) :=
  ∑ j, ∑ t, signBit (x j t) * playMean P t j x

lemma aggregate (hs : 0 < s) (h : s ≤ 1/3) (ht : 0 < T)
    (dp : ProbApproxDP P adjacent ε δ) (he : ε ≤ 1) (hc : Causal P) :
    ∑ x, weight m s x * advantage P x ≤
      s * (T * (2*ε*(scale m s * Real.sqrt (2*T)) + 2*δ*(scale m s * T))) := by
  have := dp.1
  have eq (j : Fin d) (x : Data T d) :
      ∑ t, playMean P t j x = ∫ a, coord j a ∂P (attack x) :=
    (integral_finsetSum univ (fun t _ => active_int t j _)).symm
  unfold advantage
  simp_rw [mul_sum]
  rw [sum_comm]
  have e (j) : (∑ x, ∑ t, weight m s x * (signBit (x j t) * playMean P t j x)) =
      s * ∑ i, ∑ x, weight m s x * (score m s i (x j) *
        ∫ a, coord j a ∂P (attack x)) := by
    rw [sum_comm]
    simp_rw [productStein m hs.le h _ j _ (blindPlay hc _ j), ← mul_sum]
    rw [sum_comm]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    simp_rw [← mul_sum, eq]
  simp_rw [e, ← mul_sum]
  rw [sum_comm]
  apply mul_le_mul_of_nonneg_left _ hs.le
  conv_rhs => lhs; rw [← Fintype.card_fin T, ← card_univ]
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm]
  have e' := privateTrace m hs h ht dp he i
  simp_rw [row_mean, mul_sum] at e'
  exact e'

def countGood (s : ℝ) (x : Data T d) := ∑ j, mark s (x j)

lemma varianceBound (s : ℝ) :
    ∑ x : Data T d, weight m s x * (countGood s x - d * chance m T s)^2 ≤
      d * chance m T s := by
  let p := chance m T s
  let U := fun (x : Data T d) j => mark s (x j) - p
  have e (x : Data T d) : countGood s x - d * chance m T s = ∑ j, U x j := by
    simp [U,p,countGood,sum_sub_distrib]
  have mean (j : Fin d) (f : Data T d → ℝ)
      (hf : ∀ x y, f (Function.update x j y) = f x) :
      ∑ x, weight m s x * (U x j * f x) = 0 := by
    rw [integrateColumn m s j]
    refine sum_eq_zero fun x _ => ?_
    simp only [U, Function.update_self,hf,← mul_assoc,← sum_mul, mul_sub,sum_sub_distrib,
      prob_sum,one_mul]
    simp [p,chance]
  have one (j : Fin d) : ∑ x : Data T d, weight m s x * (U x j * U x j) ≤ p := by
    rw [integrateColumn m s j]
    have b (x : Col T) : (mark s x - p) * (mark s x - p) =
        mark s x * (1-2*p) + p^2 := by unfold mark; split <;> ring
    simp only [U,Function.update_self,b,← sum_mul,weights,one_mul]
    simp only [mul_add,← mul_assoc,sum_add_distrib,← sum_mul,prob_sum,one_mul]
    change p * (1-2*p) + p^2 ≤ p
    nlinarith
  simp_rw [e,sq,sum_mul,mul_sum]
  rw [sum_comm]
  conv_rhs => lhs; rw [← Fintype.card_fin d, ← card_univ]
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun j _ => ?_
  rw [sum_comm,sum_eq_single j]
  · exact one j
  · intro k _ hk
    exact mean j (fun x => U x k) (fun x y => by simp [U,hk])
  · simp

variable [NeZero d]

/-- Twice binary reward minus one. True is a loss. -/
def net (B : Strategy T d) (t : Fin T) (j : Fin d) (a : Plays T d) : ℝ :=
  if B t a j then -1 else 1

def champion (B : Strategy T d) : Plays T d → ℝ :=
  univ.sup' univ_nonempty (fun j a => ∑ t, net B t j a)

def earned (B : Strategy T d) (a : Plays T d) :=
  ∑ j, ∑ t, net B t j a * (a t).val j

/-- Expected regret for binary losses, expressed in signed rewards. -/
def regret (P : Player T d) (B : Strategy T d) :=
  ∫ a, (champion B a - earned B a)/2 ∂P B

omit [NeZero d] in
lemma net_meas (x : Data T d) (t : Fin T) (j : Fin d) :
    Measurable (net (attack x) t j) := by
  have hm : Measurable (fun a : Plays T d => usage a t.val j) := by
    refine Finset.measurable_fun_sum _ fun i _ => ?_
    by_cases hi : i.val < t.val
    · simp only [hi, ↓reduceIte]
      exact (measurable_pi_apply j).comp (measurable_subtypeVal.comp (measurable_pi_apply i))
    · simp [hi]
  have e : net (attack x) t j = fun a =>
      if usage a t.val j < 1 then signBit (x j t) else -1 := by
    funext a
    unfold net attack burn
    split <;> cases h : x j t <;> simp [signBit,h]
  rw [e]
  exact Measurable.ite (measurableSet_lt hm measurable_const) measurable_const measurable_const

lemma champ_int (x : Data T d) (μ : Law T d) [IsProbabilityMeasure μ] :
    Integrable (champion (attack x)) μ := by
  have hm : Measurable (champion (attack x)) := Finset.measurable_sup' univ_nonempty
    (fun j _ => Finset.measurable_fun_sum univ fun t _ => net_meas x t j)
  apply Integrable.of_bound hm.aestronglyMeasurable T
  refine ae_of_all _ fun a => ?_
  have h (j : Fin d) : |∑ t, net (attack x) t j a| ≤ T := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa using sum_le_sum (s := univ) (fun t _ => show |net (attack x) t j a| ≤ 1 by
      unfold net; split <;> norm_num)
  rw [Real.norm_eq_abs, champion, Finset.sup'_apply, abs_le]
  exact ⟨(abs_le.mp (h 0)).1.trans (le_sup' (fun j => ∑ t, net (attack x) t j a) (mem_univ 0)),
    sup'_le _ _ (fun j _ => (abs_le.mp (h j)).2)⟩

omit [NeZero d] in
lemma earned_int (x : Data T d) (μ : Law T d) [IsProbabilityMeasure μ] :
    Integrable (earned (attack x)) μ := by
  refine integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun t _ => ?_
  have hm : Measurable (fun a : Plays T d => (a t).val j) :=
    (measurable_pi_apply j).comp (measurable_subtypeVal.comp (measurable_pi_apply t))
  apply Integrable.of_bound ((net_meas x t j).mul hm).aestronglyMeasurable 1
  refine ae_of_all _ fun a => ?_
  rw [Pi.mul_apply,Real.norm_eq_abs,abs_mul,abs_of_nonneg ((a t).property.1 j)]
  have he : |net (attack x) t j a| = 1 := by unfold net; split <;> norm_num
  rw [he,one_mul]
  exact (single_le_sum (fun i _ => (a t).property.1 i) (mem_univ j)).trans (a t).property.2.le

omit [NeZero d] in
lemma advantage_le (x : Data T d) [IsProbabilityMeasure (P (attack x))] :
    (∫ a, earned (attack x) a ∂P (attack x)) ≤ advantage P x := by
  let f := fun j t (a : Plays T d) => signBit (x j t) * active t j a
  have hi (j t) : Integrable (f j t) (P (attack x)) :=
    (active_int t j _).const_mul _
  calc
    _ ≤ ∫ a, ∑ j, ∑ t, f j t a ∂P (attack x) := by
      refine integral_mono (earned_int _ _)
        (integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun t _ => hi j t)
        (fun a => sum_le_sum fun j _ => sum_le_sum fun t _ => ?_)
      unfold net attack burn f active
      split
      · cases h : x j t <;> simp [signBit,h]
      · simp [(a t).property.1 j]
    _ = _ := by
      rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun t _ => hi j t)]
      refine sum_congr rfl fun j _ => ?_
      rw [integral_finsetSum _ (fun t _ => hi j t)]
      simp [f,playMean,integral_const_mul]

def penalty (s : ℝ) (x : Data T d) :=
  2 * (countGood s x - d * chance m T s)^2 / (d * chance m T s)

lemma champ_lower (_hs : 0 ≤ s) (h : s ≤ 1/3) (ht : 0 < T)
    (many : 2*T ≤ d * chance m T s) (x : Data T d) (a : Plays T d) :
    T*s/4 - 2*penalty m s x ≤ champion (attack x) a := by
  let S := univ.filter fun j => T*s/4 ≤ ∑ t, signBit (x j t)
  have he : countGood s x = (S.card : ℝ) := by simp [S,countGood,mark]
  have hp : 0 < d * chance m T s := lt_of_lt_of_le (by positivity) many
  rw [champion,Finset.sup'_apply]
  by_cases hg : T < S.card
  · obtain ⟨j,hj,hb⟩ := burn_comparator a (fun i j => !(x j i)) S hg
    refine le_trans ?_ (le_sup' (fun k => ∑ t, net (attack x) t k a) (mem_univ j))
    have hj' := (mem_filter.mp hj).2
    have e (t) : net (attack x) t j a = signBit (x j t) := by
      unfold net attack
      rw [hb]
      cases h' : x j t <;> simp [signBit]
    simp_rw [e]
    exact (sub_le_self _ (by unfold penalty; positivity)).trans hj'
  · refine le_trans ?_ (le_sup' (fun k => ∑ t, net (attack x) t k a) (mem_univ 0))
    have hn : -(T : ℝ) ≤ ∑ t, net (attack x) t 0 a := by
      simpa using sum_le_sum (s := univ) (fun t _ => show -1 ≤ net (attack x) t 0 a by
        unfold net; split <;> norm_num)
    have hc : countGood s x ≤ T := by rw [he]; exact_mod_cast not_lt.mp hg
    have hk : T ≤ penalty m s x := by
      rw [penalty, le_div_iff₀ hp]
      nlinarith [sq_le_sq₀ (by positivity : 0 ≤ d*chance m T s/2)
        (show 0 ≤ d*chance m T s - countGood s x by linarith) |>.mpr
          (show d*chance m T s/2 ≤ d*chance m T s - countGood s x by linarith),
        mul_le_mul_of_nonneg_right many hp.le]
    nlinarith

theorem burnLower (hs : 0 < s) (h : s ≤ 1/3) (ht : 0 < T)
    (dp : ProbApproxDP P adjacent ε δ) (he : ε ≤ 1) (hc : Causal P)
    (size : 64 * T * 4^m ≤ d * s)
    (budget : 2*ε*(scale m s * Real.sqrt (2*T)) + 2*δ*(scale m s * T) ≤ 1/8) :
    ∃ x : Data T d, legal (attack x) ∧ T*s/16 - 2 ≤ regret P (attack x) := by
  have := dp.1
  have many : 2*T ≤ d * chance m T s := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (tail m hs.le h ht) (Nat.cast_nonneg d))
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith
  have hp : 0 < d * chance m T s := lt_of_lt_of_le (by positivity) many
  have hp' : ∑ x : Data T d, weight m s x * penalty m s x ≤ 2 := by
    unfold penalty
    simp_rw [← mul_div_assoc, mul_left_comm (weight m s _) 2, ← sum_div, ← mul_sum]
    rw [div_le_iff₀ hp]
    exact mul_le_mul_of_nonneg_left (varianceBound m s) (by norm_num)
  have had : ∑ x, weight m s x * advantage P x ≤ s * (T * (1/8)) :=
    (aggregate m hs h ht dp he hc).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left budget (Nat.cast_nonneg _)) hs.le)
  obtain ⟨x,_,hx⟩ := Finset.exists_max_image (univ : Finset (Data T d))
    (fun x => regret P (attack x)) univ_nonempty
  have point (y : Data T d) :
      T*s/4 - 2*penalty m s y - advantage P y ≤ 2 * regret P (attack x) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hx y (mem_univ _)) (by norm_num : (0 : ℝ) ≤ 2))
    unfold regret
    rw [integral_div, integral_sub (champ_int _ _) (earned_int _ _), mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    refine sub_le_sub ?_ (advantage_le y)
    simpa using integral_mono (integrable_const _) (champ_int y (P (attack y)))
      (champ_lower m hs.le h ht many y)
  have b := sum_le_sum (s := univ) (fun y _ => mul_le_mul_of_nonneg_left (point y)
    (weight_nn m hs.le h y))
  simp only [mul_sub, mul_left_comm (weight m s _) 2, sum_sub_distrib,
    ← sum_mul, ← mul_sum, weights, one_mul] at b
  exact ⟨x, attackLegal _, by linarith⟩

lemma budget_ok (hs : 0 ≤ s) (he : 0 ≤ ε) (ht : 0 < T)
    (hd : δ ≤ ε/(4*Real.sqrt T)) (hb : s*(24*ε*Real.sqrt T) ≤ m+1) :
    2*ε*(scale m s * Real.sqrt (2*T)) + 2*δ*(scale m s * T) ≤ 1/8 := by
  have hr : 0 < Real.sqrt T := by positivity
  have h1 : Real.sqrt (2*T) ≤ 3/2 * Real.sqrt T := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
    linarith
  have h2 : δ * T ≤ ε * Real.sqrt T / 4 := by
    have e := (le_div_iff₀ (by positivity)).mp hd
    have a := mul_le_mul_of_nonneg_right e hr.le
    nlinarith [congrArg (fun z => δ*z) (Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) T))]
  have h3 : 2*ε*Real.sqrt (2*T) + 2*δ*T ≤ 4*ε*Real.sqrt T := by
    nlinarith [mul_le_mul_of_nonneg_left h1 he]
  calc
    _ = scale m s * (2*ε*Real.sqrt (2*T) + 2*δ*T) := by ring
    _ ≤ scale m s * (4*ε*Real.sqrt T) :=
      mul_le_mul_of_nonneg_left h3 (by unfold scale; positivity)
    _ ≤ _ := by
      unfold scale
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith

theorem example4096 (M : Player 4096 68719476736) (hc : Causal M)
    (dp : ProbApproxDP M adjacent (1/256) (1/65536)) :
    ∃ x : Data 4096 68719476736, legal (attack x) ∧ 80 ≤ regret M (attack x) := by
  obtain ⟨x,hx,h⟩ := burnLower 1 (by norm_num : (0 : ℝ) < 1/3) le_rfl (by norm_num)
    dp (by norm_num) hc (by norm_num)
    (budget_ok 1 (by norm_num) (by norm_num) (by norm_num)
      (by rw [show Real.sqrt (4096 : ℕ) = 64 from
            (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).mpr (by norm_num)]; norm_num)
      (by rw [show Real.sqrt (4096 : ℕ) = 64 from
            (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).mpr (by norm_num)]; norm_num))
  exact ⟨x,hx,le_trans (by norm_num) h⟩

omit [NeZero d] in
lemma tableSize (ht : 64 ≤ T) (hd : (64*T)^2 ≤ d) :
    ∃ k : ℕ, 1536 * (T : ℝ) * Real.sqrt T * 4^k ≤ d ∧
      Real.log d ≤ 24 * (k+1 : ℝ) := by
  have hn : 256 ≤ d := by nlinarith
  have hl : 4 ≤ Nat.log 4 d := Nat.le_log_of_pow_le (by norm_num) hn
  let k := Nat.log 4 d / 4 - 1
  have h1 : 4*(k+1) ≤ Nat.log 4 d := by unfold k; omega
  have h2 : Nat.log 4 d < 8*(k+1) := by unfold k; omega
  have he : (4 * (4 : ℝ)^k)^4 ≤ d := by
    have e := Nat.pow_le_of_le_log (by omega : d ≠ 0) h1
    rw [mul_comm 4 (k+1), pow_mul, pow_succ 4 k, mul_comm (4^k) 4] at e
    exact_mod_cast e
  have ht' : (64*(T : ℝ))^2 ≤ d := by exact_mod_cast hd
  refine ⟨k,?_,?_⟩
  · apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (4 : ℕ) ≠ 0)).mp
    calc
      _ = 384^4 * (T : ℝ)^6 * (4 * (4 : ℝ)^k)^4 := by
        rw [mul_pow, mul_pow, show Real.sqrt T ^ 4 = (T : ℝ)^2 by
          rw [show 4 = 2*2 by rfl, pow_mul, Real.sq_sqrt (by positivity)]]
        ring
      _ ≤ 64^6 * (T : ℝ)^6 * d := by gcongr; norm_num
      _ = ((64*(T : ℝ))^2)^3 * d := by ring
      _ ≤ (d : ℝ)^3 * d := by gcongr
      _ = _ := by ring
  · have e := Nat.lt_pow_of_log_lt (by norm_num : 1 < 4) h2
    have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    have l := Real.log_le_log hd' (show (d : ℝ) ≤ 4^(8*(k+1)) by exact_mod_cast e.le)
    rw [Real.log_pow] at l
    push_cast at l
    nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]

theorem sharp (dp : ProbApproxDP P adjacent ε δ) (hc : Causal P)
    (ht : 64 ≤ T) (hd : (64*T)^2 ≤ d) (he : 0 < ε) (he' : ε ≤ 1)
    (hδ : δ ≤ ε/(4*Real.sqrt T)) :
    ∃ x : Data T d, legal (attack x) ∧
      min (T : ℝ) (Real.sqrt (T * Real.log d) + Real.sqrt T * Real.log d / ε) / 18432 - 2 ≤
        regret P (attack x) := by
  obtain ⟨k,hk,hlog⟩ := tableSize ht hd
  have ht' : 0 < T := by omega
  have hr : 0 < Real.sqrt T := by positivity
  have hr' : 1 ≤ Real.sqrt T := by
    apply Real.le_sqrt_of_sq_le
    norm_num
    omega
  let s := min (1/3 : ℝ) ((k+1)/(24*ε*Real.sqrt T))
  have hs : 0 < s := by unfold s; positivity
  have ha : s ≤ 1/3 := min_le_left _ _
  have hb : s*(24*ε*Real.sqrt T) ≤ k+1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hlo : 1 / (24*Real.sqrt T) ≤ s := by
    refine le_min ((div_le_iff₀ (by positivity)).mpr (by linarith)) ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right he' hr.le]
  have size : 64 * T * 4^k ≤ (d : ℝ) * s := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg d))
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith
  obtain ⟨x,hx,b⟩ := burnLower k hs ha ht' dp he' hc size (budget_ok k hs.le he.le ht' hδ hb)
  refine ⟨x,hx,le_trans (sub_le_sub ?_ le_rfl) b⟩
  have hl : 1 ≤ Real.log d := by
    rw [← Real.exp_le_exp, Real.exp_log (show (0 : ℝ) < d by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d))]
    have : (4 : ℝ) ≤ d := by exact_mod_cast (show 4 ≤ d by nlinarith)
    linarith [Real.exp_one_lt_d9]
  have hroot : Real.sqrt (T * Real.log d) ≤ Real.sqrt T * Real.log d / ε := by
    rw [Real.sqrt_mul (by positivity),le_div_iff₀ he,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (Real.sqrt_nonneg _) he').trans
      (Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩)) hr.le
  unfold s
  rw [mul_min_of_nonneg _ _ (by positivity), le_div_iff₀ (by norm_num : (0 : ℝ) < 16)]
  refine le_min ?_ ?_
  · linarith [min_le_left (T : ℝ) (Real.sqrt (T * Real.log d) + Real.sqrt T * Real.log d / ε)]
  · rw [← le_div_iff₀ (by norm_num : (0 : ℝ) < 16)]
    refine le_trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)) ?_
    refine le_trans (div_le_div_of_nonneg_right (add_le_add_left hroot _) (by norm_num)) ?_
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) T),
      congrArg (fun z => z * Real.log d) (Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) T))]


/-- Two complementary losses at time zero. All later losses vanish. -/
def opening [NeZero T] (j : Fin d) (b : Bool) : Strategy T d :=
  fun t _ k => if t = 0 then if k = j then b else !b else false

lemma openingRegret [NeZero T] (j k : Fin d) (hne : k ≠ j) (b : Bool) (a : Plays T d) :
    (champion (opening j b) a - earned (opening j b) a)/2 =
      if b then (a 0).val j else 1 - (a 0).val j := by
  have hc : champion (opening j b) a = T := by
    rw [champion,Finset.sup'_apply]
    apply le_antisymm
    · apply sup'_le
      intro i _
      simpa using sum_le_sum (s := univ) (fun t _ => show net (opening j b) t i a ≤ 1 by
        unfold net; split <;> norm_num)
    · cases b
      · refine le_trans ?_ (le_sup' (fun i => ∑ t, net (opening j false) t i a) (mem_univ j))
        simp [net,opening]
      · refine le_trans ?_ (le_sup' (fun i => ∑ t, net (opening j true) t i a) (mem_univ k))
        simp [net,opening,hne]
  have e (t : Fin T) : ∑ i, net (opening j b) t i a * (a t).val i =
      1 - if t = 0 then 2 * (if b then (a 0).val j else 1 - (a 0).val j) else 0 := by
    by_cases h : t = 0
    · subst t
      have z (i : Fin d) : net (opening j b) 0 i a * (a 0).val i =
          (if b then 1 else -1 : ℝ) * (a 0).val i -
          (if i = j then (if b then 2 else -2 : ℝ) * (a 0).val j else 0) := by
        by_cases hi : i = j <;> cases b <;> simp [net,opening,hi] <;> ring
      simp_rw [z, sum_sub_distrib, ← mul_sum, (a 0).property.2]
      cases b <;> simp; ring
    · simp [net,opening,h,(a t).property.2]
  rw [hc,earned,sum_comm]
  simp_rw [e, sum_sub_distrib]
  cases b <;> simp

omit [NeZero d] in
lemma firstIntegrable (t : Fin T) (j : Fin d) (μ : Law T d) [IsProbabilityMeasure μ] :
    Integrable (fun a => (a t).val j) μ := by
  have hm : Measurable (fun a : Plays T d => (a t).val j) :=
    (measurable_pi_apply j).comp (measurable_subtypeVal.comp (measurable_pi_apply t))
  apply Integrable.of_bound hm.aestronglyMeasurable 1
  refine ae_of_all _ fun a => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg ((a t).property.1 j)]
  exact (single_le_sum (fun i _ => (a t).property.1 i) (mem_univ j)).trans (a t).property.2.le

theorem sharpRate (dp : ProbApproxDP P adjacent ε δ) (hc : Causal P)
    (ht : 64 ≤ T) (hd : (64*T)^2 ≤ d) (he : 0 < ε) (he' : ε ≤ 1)
    (hδ : δ ≤ ε/(4*Real.sqrt T)) :
    ∃ B, legal B ∧ min (T : ℝ)
      (Real.sqrt (T * Real.log d) + Real.sqrt T * Real.log d / ε) / 92160 ≤ regret P B := by
  have : NeZero T := ⟨by omega⟩
  have := dp.1
  let j : Fin d := 0
  let k : Fin d := ⟨1,by nlinarith⟩
  have hn : k ≠ j := by intro e; have h := congrArg Fin.val e; simp [k,j] at h
  have eq := hc 0 (opening j true) (opening j false) (by intro i hi; exact (not_lt_of_ge
    (Fin.zero_le i) hi).elim)
  let F := fun a : Set.Iic (0 : Fin T) → Simplex d => (a ⟨0,Set.mem_Iic.mpr le_rfl⟩).val j
  have hm : Measurable F :=
    (measurable_pi_apply j).comp (measurable_subtypeVal.comp (measurable_pi_apply _))
  have proj : Measurable (fun a : Plays T d => fun i : Set.Iic (0 : Fin T) => a i) :=
    Measurable.of_eval fun i => measurable_pi_apply i.val
  have a := congrArg (fun μ => ∫ y, F y ∂μ) eq
  rw [integral_map proj.aemeasurable hm.aestronglyMeasurable,
    integral_map proj.aemeasurable hm.aestronglyMeasurable] at a
  have pair : regret P (opening j true) + regret P (opening j false) = 1 := by
    simp only [regret,openingRegret j k hn, Bool.false_eq_true, ↓reduceIte]
    rw [integral_sub (integrable_const _) (firstIntegrable _ _ _),
      integral_const,probReal_univ,one_smul]
    dsimp [F] at a
    linarith
  obtain ⟨x,hx,b⟩ := sharp dp hc ht hd he he' hδ
  by_contra! h
  have hl (b : Bool) : legal (@opening T d _ j b) := fun _ _ _ _ => rfl
  linarith [h _ hx,h _ (hl true),h _ (hl false)]

theorem sharpPure (dp : ProbPureDP P adjacent ε) (hc : Causal P)
    (ht : 64 ≤ T) (hd : (64*T)^2 ≤ d) (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ B, legal B ∧ min (T : ℝ)
      (Real.sqrt (T * Real.log d) + Real.sqrt T * Real.log d / ε) / 92160 ≤ regret P B :=
  sharpRate (dp.toProbApproxDP le_rfl) hc ht hd he he' (by positivity)

end Adaptive

namespace DyadicAttack

abbrev std := gaussianReal 0 1

lemma mass_lower {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2) :
    (b-a)/32 ≤ std.real (Set.Ioc a b) := by
  rw [Measure.real, gaussianReal_apply_eq_integral _ (by norm_num : (1 : ℝ≥0) ≠ 0),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun x _ =>
      gaussianPDFReal_nonneg _ _ _), ← intervalIntegral.integral_of_le hab]
  have c : Continuous (gaussianPDFReal 0 1) := by unfold gaussianPDFReal; fun_prop
  calc
    _ = ∫ _ in a..b, (1/32 : ℝ) := by rw [intervalIntegral.integral_const,smul_eq_mul]; ring
    _ ≤ _ := by
      refine intervalIntegral.integral_mono_on hab intervalIntegrable_const
        (c.intervalIntegrable _ _) ?_
      intro x hx
      simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero]
      have h1 : Real.sqrt (2*Real.pi) ≤ 3 := Real.sqrt_le_iff.mpr
        ⟨by norm_num,by linarith [Real.pi_lt_four]⟩
      have h2 : Real.exp (x^2/2) ≤ 9 := by
        refine (Real.exp_le_exp.mpr (show x^2/2 ≤ 1+1 by nlinarith [hx.1,hx.2])).trans ?_
        rw [Real.exp_add]
        nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
      rw [neg_div, Real.exp_neg, ← mul_inv, ← one_div, div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith [mul_le_mul h1 h2 (Real.exp_pos _).le (by norm_num : (0 : ℝ) ≤ 3)]

lemma paired {f : ℝ → ℝ} (hf : Integrable f std) :
    (∫ x, f x + f (-x) ∂std) = 2 * ∫ x, f x ∂std := by
  have mp : MeasurePreserving (fun x : ℝ => -x) std std :=
    ⟨by fun_prop, by rw [gaussianReal_map_neg,neg_zero]⟩
  have hn : Integrable (fun x => f (-x)) std := mp.integrable_comp_of_integrable hf
  have e := integral_map mp.measurable.aemeasurable
    (show AEStronglyMeasurable f (std.map (fun x => -x)) by
      rw [mp.map_eq]; exact hf.aestronglyMeasurable)
  rw [mp.map_eq] at e
  rw [integral_add hf hn, ← e, two_mul]

lemma window {f : ℝ → ℝ} (hf : Integrable f std) {a b c : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2) (hc : 0 ≤ c)
    (hn : ∀ x, 0 ≤ f x + f (-x))
    (hw : ∀ x ∈ Set.Ioc a b, c ≤ f x + f (-x)) :
    (b-a)/64*c ≤ ∫ x, f x ∂std := by
  have mp : MeasurePreserving (fun x : ℝ => -x) std std :=
    ⟨by fun_prop, by rw [gaussianReal_map_neg,neg_zero]⟩
  have h := integral_mono ((integrable_const c).indicator measurableSet_Ioc)
    (show Integrable (fun x => f x + f (-x)) std from hf.add (mp.integrable_comp_of_integrable hf))
    (show ∀ x, (Set.Ioc a b).indicator (fun _ => c) x ≤ f x + f (-x) from fun x => by
      by_cases hx : x ∈ Set.Ioc a b
      · rw [Set.indicator_of_mem hx]; exact hw x hx
      · rw [Set.indicator_of_notMem hx]; exact hn x)
  rw [paired hf, integral_indicator_const _ measurableSet_Ioc,smul_eq_mul] at h
  linarith [mul_le_mul_of_nonneg_right (mass_lower ha hab hb) hc]


/-- The adversary plays +1 on a tie, as in Construction 2. -/
def direction (x : ℝ) : ℝ := if x ≤ 0 then 1 else -1

lemma observed {r : ℝ} (hr : 0 < r) (y : ℝ) :
    direction y = if clip r y < 0 then -1 else 1 := by
  by_cases h : y ≤ 0
  · have h' := div_nonneg (neg_nonneg.mpr h) hr.le
    unfold clip direction
    grind
  · have h' := div_neg_of_neg_of_pos (neg_neg_of_pos (lt_of_not_ge h)) hr
    unfold clip direction
    grind

lemma dir_pair (s w : ℝ) :
    0 ≤ direction s * direction (s+w) + direction s * direction (s-w) := by
  unfold direction
  split_ifs <;> linarith

lemma clip_pair {r : ℝ} (hr : 0 < r) (s w : ℝ) :
    0 ≤ direction s * clip r (s+w) + direction s * clip r (s-w) := by
  have anti (x y : ℝ) (h : x ≤ y) : clip r y ≤ clip r x :=
    max_le_max le_rfl (min_le_min le_rfl (div_le_div_of_nonneg_right (neg_le_neg h) hr.le))
  have odd (x : ℝ) : clip r (-x) = -clip r x := by
    unfold clip
    rw [neg_neg,neg_div]
    grind
  unfold direction
  split
  · have e := anti (s+w) (-(s-w)) (by linarith)
    rw [odd] at e
    linarith
  · have e := anti (-(s-w)) (s+w) (by linarith)
    rw [odd] at e
    linarith

lemma aligned {r σ s w : ℝ} (hr : 0 < r) (hσ : 0 < σ)
    (hs : σ ≤ |s|) (hw : |w| ≤ σ/2) :
    direction s * direction (s+w) = 1 ∧
    min 1 (σ/(2*r)) ≤ direction s * clip r (s+w) := by
  have hw' := abs_le.mp hw
  have he : σ/(2*r) = σ/2/r := by ring
  rw [he]
  unfold direction clip
  rcases le_abs.mp hs with h|h
  · have e := div_le_div_of_nonneg_right (show -(s+w) ≤ -(σ/2) by linarith) hr.le
    rw [neg_div] at e
    rw [ite_eq_right (by linarith : ¬s ≤ 0), ite_eq_right (by linarith : ¬s+w ≤ 0)]
    grind
  · have e := div_le_div_of_nonneg_right (show σ/2 ≤ -(s+w) by linarith) hr.le
    rw [ite_eq_left (by linarith : s ≤ 0), ite_eq_left (by linarith : s+w ≤ 0)]
    grind

def responseMean (f : ℝ → ℝ) (v s : ℝ) := ∫ z, f (s+v*z) ∂std

lemma unitInt {f : ℝ → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) :
    Integrable f std :=
  Integrable.of_bound hf.aestronglyMeasurable 1
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb x)

lemma dir_meas : Measurable direction :=
  Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const measurable_const

lemma dir_abs (x : ℝ) : |direction x| = 1 := by unfold direction; split <;> norm_num

lemma clip_abs (r x : ℝ) : |clip r x| ≤ 1 := abs_le.mpr (clip_mem _ _)

lemma mean_lower {σ s v D c : ℝ} (hd : 1 ≤ D) (hv : |v| ≤ D*σ) (hc : 0 ≤ c)
    {f : ℝ → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1)
    (hn : ∀ w, 0 ≤ direction s * f (s+w) + direction s * f (s-w))
    (hw : ∀ w, |w| ≤ σ/2 → c ≤ direction s * f (s+w)) :
    1/(64*D)*c ≤ direction s * responseMean f v s := by
  have hp : 0 < D := by linarith
  unfold responseMean
  rw [← integral_const_mul]
  have hi := (unitInt (show Measurable (fun z => f (s+v*z)) by fun_prop)
    (fun z => hb _)).const_mul (direction s)
  have e : 1/(64*D)*c = (1/(2*D)-0)/64*(2*c) := by ring
  rw [e]
  apply window hi le_rfl (by positivity) ((div_le_iff₀ (by positivity)).mpr (by linarith))
    (by positivity)
  · intro x
    simpa [sub_eq_add_neg] using hn (v*x)
  · intro x hx
    have hs : 0 ≤ σ := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hv) hp
    have h : |v*x| ≤ σ/2 := by
      rw [abs_mul, abs_of_pos hx.1]
      refine (mul_le_mul hv hx.2 hx.1.le (by positivity)).trans_eq ?_
      field_simp
    rw [mul_neg]
    linarith [hw _ h,hw (-(v*x)) (by rw [abs_neg]; exact h)]


lemma mean_nn {s v : ℝ} {f : ℝ → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1)
    (hn : ∀ w, 0 ≤ direction s * f (s+w) + direction s * f (s-w)) :
    0 ≤ direction s * responseMean f v s := by
  unfold responseMean
  rw [← integral_const_mul]
  have hi := (unitInt (show Measurable (fun z => f (s+v*z)) by fun_prop)
    (fun z => hb _)).const_mul (direction s)
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0 : ℝ) < 2)
  rw [← paired hi]
  apply integral_nonneg
  intro z
  simpa [sub_eq_add_neg] using hn (v*z)

lemma mean_meas {f : ℝ → ℝ} (hf : Measurable f) (v : ℝ) : Measurable (responseMean f v) :=
  (show Measurable (fun p : ℝ × ℝ => f (p.1 + v*p.2)) by fun_prop).stronglyMeasurable.integral_prod_right'.measurable

lemma mean_abs {f : ℝ → ℝ} (hb : ∀ x, |f x| ≤ 1) (v s : ℝ) :
    |responseMean f v s| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const (ae_of_all _ fun z => by
    rw [Real.norm_eq_abs]; exact hb _) |>.trans (by simp)

def payoff (r v w s : ℝ) :=
  responseMean direction v s * responseMean (clip r) w s

lemma clip_meas (r : ℝ) : Measurable (clip r) := by unfold clip; fun_prop

lemma payoff_meas (r v w : ℝ) : Measurable (payoff r v w) :=
  (mean_meas dir_meas v).mul (mean_meas (clip_meas r) w)

lemma payoff_abs (r v w s : ℝ) : |payoff r v w s| ≤ 1 := by
  rw [payoff, abs_mul]
  exact (mul_le_mul (mean_abs (fun x => (dir_abs x).le) v s)
    (mean_abs (clip_abs r) w s) (abs_nonneg _) zero_le_one).trans (by norm_num)

lemma payoff_eq (r v w s : ℝ) : payoff r v w s =
    (direction s * responseMean direction v s) *
    (direction s * responseMean (clip r) w s) := by
  unfold payoff
  have he : direction s * direction s = 1 := by unfold direction; split <;> norm_num
  rw [mul_mul_mul_comm (direction s),he,one_mul]

lemma payoff_nn {r : ℝ} (hr : 0 < r) (v w s : ℝ) : 0 ≤ payoff r v w s := by
  rw [payoff_eq]
  exact mul_nonneg (mean_nn dir_meas (fun x => (dir_abs x).le) (dir_pair s))
    (mean_nn (clip_meas r) (clip_abs r) (clip_pair hr s))

lemma payoff_lower {r σ D v w s : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hd : 1 ≤ D)
    (hv : |v| ≤ D*σ) (hw : |w| ≤ D*σ) (hs : σ ≤ |s|) :
    (1/(64*D))^2 * min 1 (σ/(2*r)) ≤ payoff r v w s := by
  have hD : 0 < D := by linarith
  rw [payoff_eq, sq, mul_assoc]
  have h := mean_lower hd hv zero_le_one dir_meas (fun x => (dir_abs x).le)
    (dir_pair s) (fun _ hz => (aligned hr hσ hs hz).1.ge)
  rw [mul_one] at h
  exact mul_le_mul h (mean_lower hd hw (by positivity) (clip_meas r) (clip_abs r)
    (clip_pair hr s) (fun _ hz => (aligned hr hσ hs hz).2)) (by positivity)
    (mean_nn dir_meas (fun x => (dir_abs x).le) (dir_pair s))

/-- The shared level-one node contributes σz to both actions. Conditional on it,
the two independent residuals have scales v and w. -/
def block (r σ v w y : ℝ) := ∫ z, payoff r v w (y + σ*z) ∂std

theorem block_lower {r σ D v w : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hd : 1 ≤ D)
    (hv : |v| ≤ D*σ) (hw : |w| ≤ D*σ) (y : ℝ) :
    1/64 * ((1/(64*D))^2 * min 1 (σ/(2*r))) ≤ block r σ v w y := by
  have hD : 0 < D := by linarith
  have hi := unitInt ((payoff_meas r v w).comp
    (show Measurable (fun z : ℝ => y + σ*z) by fun_prop)) (fun z => payoff_abs _ _ _ _)
  rw [show (1:ℝ)/64 = (2-1)/64 by norm_num]
  refine window hi (by norm_num) (by norm_num) le_rfl (by positivity)
    (fun z => add_nonneg (payoff_nn hr _ _ _) (payoff_nn hr _ _ _)) ?_
  intro z hz
  have e : σ ≤ σ*z := by nlinarith [hz.1]
  dsimp only [Function.comp_apply]
  by_cases hy : 0 ≤ y
  · exact le_add_of_le_of_nonneg (payoff_lower hr hσ hd hv hw
      (le_trans (by linarith) (le_abs_self _))) (payoff_nn hr _ _ _)
  · exact le_add_of_nonneg_of_le (payoff_nn hr _ _ _) (payoff_lower hr hσ hd hv hw
      (le_trans (by linarith) (neg_le_abs _)))


variable {L T : ℕ}

/-- Trees on complete four-round blocks. Coarse nodes, including the root,
are sampled once. The second component is the cumulative gradient. -/
abbrev State (L : ℕ) := (DyadicNode L → ℝ) × ℝ

def drift (σ : ℝ) (i : ℕ) (q : State L) :=
  q.2 + σ * ∑ j ∈ dyadicPrefixNodes L i, q.1 j

lemma drift_meas (σ : ℝ) (i : ℕ) : Measurable (@drift L σ i) := by
  unfold drift; fun_prop

/-- After the common length-two node the third round has only padding
left. On the fourth round one leaf takes the place of one padding draw. -/
def residual (pad : Bool) (L i : ℕ) (σ : ℝ) : ℝ :=
  if pad then Real.sqrt (L+2 - (dyadicPrefixNodes L i).card : ℕ)*σ else 0

def lastNoise (pad : Bool) (L i : ℕ) (σ : ℝ) :=
  if pad then residual pad L i σ else σ

def depthFactor (pad : Bool) (L : ℕ) := if pad then Real.sqrt (L+2 : ℝ) else 1

lemma factor_ge (pad : Bool) (L : ℕ) : 1 ≤ depthFactor pad L := by
  cases pad
  · exact le_rfl
  · exact Real.le_sqrt_of_sq_le (by linarith)

lemma widths (pad : Bool) (L i : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    |residual pad L i σ| ≤ depthFactor pad L * σ ∧
    |lastNoise pad L i σ| ≤ depthFactor pad L * σ := by
  cases pad
  · simp [residual,lastNoise,depthFactor,hσ.le,abs_of_pos hσ]
  · simp only [lastNoise,residual,depthFactor,↓reduceIte,and_self,abs_of_nonneg
      (show 0 ≤ Real.sqrt (L+2 - (dyadicPrefixNodes L i).card : ℕ)*σ by positivity)]
    gcongr
    exact_mod_cast Nat.sub_le _ _

def advance (pad : Bool) (σ : ℝ) (i : ℕ) (p : State L × ℝ × ℝ) : State L :=
  (p.1.1, p.1.2 + direction (drift σ i p.1 + σ*p.2.1 + residual pad L i σ*p.2.2))

lemma advance_meas (pad : Bool) (σ : ℝ) (i : ℕ) :
    Measurable (@advance L pad σ i) := by
  unfold advance
  apply Measurable.prodMk (by fun_prop)
  apply Measurable.add (by fun_prop)
  exact dir_meas.comp ((((drift_meas σ i).comp measurable_fst).add
    (measurable_const.mul (measurable_fst.comp measurable_snd))).add
    (measurable_const.mul (measurable_snd.comp measurable_snd)))

def states (pad : Bool) (L : ℕ) (σ : ℝ) : ℕ → Measure (State L)
  | 0 => (Measure.pi (fun _ : DyadicNode L => std)).map (fun z => (z,0))
  | i+1 => ((states pad L σ i).prod (std.prod std)).map (advance pad σ i)

instance statesProb (pad : Bool) (L : ℕ) (σ : ℝ) (i : ℕ) :
    IsProbabilityMeasure (states pad L σ i) := by
  induction i with
  | zero =>
    rw [states]
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  | succ i ih =>
    rw [states]
    exact (Measure.isProbabilityMeasure_map_iff (advance_meas _ _ _).aemeasurable).mpr inferInstance

/-- Expected regret against zero. Only the fourth action in each complete
block incurs a nonzero loss. The two integration variables after z are
fresh and independent, conditional on the common length-two noise. -/
def dyadicLoss (pad : Bool) (T L : ℕ) (r σ : ℝ) :=
  ∑ i ∈ range (T/4), ∫ q, block r σ (residual pad L i σ) (lastNoise pad L i σ)
    (drift σ i q) ∂states pad L σ i

lemma block_actions {r : ℝ} (hr : 0 < r) (σ v w y : ℝ) :
    block r σ v w y =
      ∫ z, ∫ a, ∫ b, (if clip r (y+σ*z+v*a) < 0 then (-1 : ℝ) else 1) *
        clip r (y+σ*z+w*b) ∂std ∂std ∂std := by
  simp_rw [← observed hr,integral_const_mul,integral_mul_const]
  rfl

theorem persistence (pad : Bool) (T L : ℕ) {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) :
    (↑(T/4) : ℝ) * (1/64 * ((1/(64*depthFactor pad L))^2 * min 1 (σ/(2*r)))) ≤
      dyadicLoss pad T L r σ := by
  rw [← nsmul_eq_mul, ← card_range (T/4), ← sum_const]
  refine sum_le_sum fun i _ => ?_
  let v := residual pad L i σ
  let w := lastNoise pad L i σ
  have hm : Measurable (fun q : State L => block r σ v w (drift σ i q)) :=
    (mean_meas (payoff_meas r v w) σ).comp (drift_meas _ _)
  have hi := Integrable.of_bound (hm.aestronglyMeasurable (μ := states pad L σ i)) 1
    (ae_of_all _ fun q => by
      rw [Real.norm_eq_abs]
      exact mean_abs (payoff_abs r v w) σ _)
  simpa using integral_mono (integrable_const _) hi (fun q =>
    block_lower hr hσ (factor_ge pad L) (widths pad L i hσ).1 (widths pad L i hσ).2
      (drift σ i q))


def totalScale (pad : Bool) (L i : ℕ) (σ : ℝ) :=
  if pad then Real.sqrt (L+3 : ℝ)*σ
  else Real.sqrt (dyadicPrefixNodes (L+2) i).card * σ

/-- Regret against -1 on the constant +1 stream. Here L counts the
levels above the four-round blocks, with a separate root. -/
def constantLoss (pad : Bool) (T L : ℕ) (r σ : ℝ) :=
  ∑ t ∈ range T, ∫ z, 1 + clip r (t + totalScale pad L t σ*z) ∂std

lemma early {r t : ℝ} (hr : 0 < r) (ht : t ≤ r/2) (v : ℝ) :
    1/4 ≤ ∫ z, 1 + clip r (t + v*z) ∂std := by
  let f := fun z => 1 + clip r (t+v*z)
  have hi : Integrable f std := (integrable_const _).add
    (unitInt ((clip_meas r).comp (show Measurable (fun z : ℝ => t+v*z) by fun_prop))
      (fun z => clip_abs _ _))
  have e (x : ℝ) (hx : x ≤ r/2) : -(1/2) ≤ clip r x := by
    refine le_trans (le_min (by norm_num) ((le_div_iff₀ hr).mpr ?_)) (le_max_right _ _)
    linarith
  have hp (z) : (1/2 : ℝ) ≤ f z + f (-z) := by
    unfold f
    rcases le_total (v*z) 0 with h|h
    · linarith [e (t+v*z) (by linarith), (clip_mem r (t+v*(-z))).1]
    · linarith [e (t+v*(-z)) (by linarith), (clip_mem r (t+v*z)).1]
  have mp : MeasurePreserving (fun x : ℝ => -x) std std :=
    ⟨by fun_prop, by rw [gaussianReal_map_neg,neg_zero]⟩
  have h := integral_mono (integrable_const _) (show Integrable (fun z => f z + f (-z)) std
    from hi.add (mp.integrable_comp_of_integrable hi)) hp
  rw [paired hi,integral_const,probReal_univ,one_smul] at h
  change 1/4 ≤ ∫ z, f z ∂std
  linarith

lemma constant_lower (pad : Bool) (T L : ℕ) {r : ℝ} (hr : 0 < r) (σ : ℝ) :
    min (T : ℝ) r / 8 ≤ constantLoss pad T L r σ := by
  let n := min T (⌊r/2⌋₊+1)
  have hn : min (T : ℝ) r / 8 ≤ n * (1/4 : ℝ) := by
    unfold n
    rw [Nat.cast_min,mul_comm _ (1/4 : ℝ),mul_min_of_nonneg _ _ (by norm_num)]
    push_cast
    exact le_min (by linarith [min_le_left (T : ℝ) r])
      (by linarith [min_le_right (T : ℝ) r,Nat.lt_floor_add_one (r/2)])
  refine hn.trans ?_
  rw [← nsmul_eq_mul, ← card_range n, ← sum_const]
  unfold constantLoss
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono (show n ≤ T from min_le_left _ _))
    (fun t _ _ => integral_nonneg (fun z => by change (0 : ℝ) ≤ _; linarith [(clip_mem r
      ((t : ℝ) + totalScale pad L t σ*z)).1])))
  refine sum_le_sum fun t ht => early hr ?_ _
  exact (Nat.cast_le.mpr (Nat.le_of_lt_succ ((mem_range.mp ht).trans_le
    (min_le_right _ _)))).trans (Nat.floor_le (by positivity))

/-- All positive inverse learning rates. The block tree has depth L+2.
The two lower bounds use fixed comparators -1 and 0 respectively. -/
theorem allRates (pad : Bool) (L : ℕ) {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ)
    (ht : 16 ≤ T) (_depth : T ≤ 2^(L+2)) :
    let D := depthFactor pad L
    min (T / D^2) (Real.sqrt (T*σ) / D) / 4194304 ≤
      max (constantLoss pad T L r σ) (dyadicLoss pad T L r σ) := by
  intro D
  have hD : 1 ≤ D := factor_ge _ _
  have hp : 0 < D := by linarith
  let A := min (T / D^2) (Real.sqrt (T*σ) / D)
  have ha : 0 ≤ A := by unfold A; positivity
  have h1 : A * D^2 ≤ T := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have h2 : A * D ≤ Real.sqrt (T*σ) := (le_div_iff₀ hp).mp (min_le_right _ _)
  have h3 : A ≤ T := by
    nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ D^2 by nlinarith) ha]
  change A / 4194304 ≤ _
  rcases le_total A r with h|h
  · exact le_max_of_le_left (le_trans (by linarith [show A ≤ min (T : ℝ) r from le_min h3 h])
      (constant_lower pad T L hr σ))
  refine le_max_of_le_right (le_trans ?_ (persistence pad T L hr hσ))
  have hn : (T : ℝ) ≤ 8 * (↑(T/4) : ℝ) := by exact_mod_cast (show T ≤ 8*(T/4) by omega)
  have hb : A * D^2 ≤ 16 * (↑(T/4) : ℝ) * min 1 (σ/(2*r)) := by
    rw [mul_min_of_nonneg _ _ (by positivity)]
    refine le_min (by linarith) ?_
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    have e := pow_le_pow_left₀ (by positivity) h2 2
    rw [Real.sq_sqrt (by positivity)] at e
    linarith [mul_le_mul_of_nonneg_right h (show 0 ≤ A * D^2 by positivity),
      mul_le_mul_of_nonneg_right hn hσ.le]
  change A / 4194304 ≤ (↑(T/4) : ℝ) * (1/64 * ((1/(64*D))^2 * min 1 (σ/(2*r))))
  field_simp
  linarith


/-- A node on the block tree represents an interval four times as long
on the full tree. -/
def coarse (n : DyadicNode L) : DyadicNode (L+2) :=
  ⟨⟨n.1.val, by omega⟩, n.2⟩

lemma coarse_injective : Function.Injective (@coarse L) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ he
  have h : i = k := Fin.ext (congrArg (fun n : DyadicNode (L+2) => n.1.val) he)
  subst k
  have h' : j = l := Fin.ext (congrArg (fun n : DyadicNode (L+2) => n.2.val) he)
  subst l
  rfl

lemma coarsePrefix (m r : ℕ) (hr : r < 4) (hm : m < 2^L) (k : ℕ) (hk : k ≤ L) :
    dyadicPrefixNodesAux (L+2) k (by omega) (4*m+r) =
      (dyadicPrefixNodesAux L k hk m).image coarse := by
  have h : 4*m+r < 2^(L+2) := by rw [pow_add]; omega
  induction k with
  | zero => simp [dyadicPrefixNodesAux,not_le.mpr h,not_le.mpr hm]
  | succ k ih =>
    have e : (4*m+r) / 2^(L+2-(k+1)) = m / 2^(L-(k+1)) := by
      rw [show L+2-(k+1) = 2+(L-(k+1)) by omega,pow_add,← Nat.div_div_eq_div_mul]
      rw [show (4*m+r) / 2^2 = m by omega]
    rw [dyadicPrefixNodesAux,dyadicPrefixNodesAux]
    dsimp only
    simp only [e,h,hm,and_true,ih (by omega)]
    split
    · rw [image_insert]
      rfl
    · rfl

/-- Prefix lengths 4m+2 and 4m+3 share the fresh node indexed by 2m.
The additional fourth-round leaf has index 4m+2. -/
theorem sharedNode (m : ℕ) (hm : m < 2^L) :
    let a : DyadicNode (L+2) :=
      ⟨⟨L+1,by omega⟩,⟨2*m,by change 2*m < 2^(L+1); rw [pow_succ]; omega⟩⟩
    let b : DyadicNode (L+2) :=
      ⟨⟨L+2,by omega⟩,⟨4*m+2,by change 4*m+2 < 2^(L+2); rw [pow_add]; omega⟩⟩
    let S := (dyadicPrefixNodes L m).image coarse
    dyadicPrefixNodes (L+2) (4*m+2) = insert a S ∧
    dyadicPrefixNodes (L+2) (4*m+3) = insert b (insert a S) ∧
    (insert a S).card = (dyadicPrefixNodes L m).card + 1 ∧
    (insert b (insert a S)).card = (dyadicPrefixNodes L m).card + 2 := by
  intro a b S
  have na : a ∉ S := by
    intro he
    obtain ⟨n,_,e⟩ := mem_image.mp he
    have := congrArg (fun z : DyadicNode (L+2) => z.1.val) e
    change n.1.val = L+1 at this
    omega
  have nb : b ∉ insert a S := by
    intro he
    rcases mem_insert.mp he with e|e
    · have := congrArg (fun z : DyadicNode (L+2) => z.1.val) e
      change L+2 = L+1 at this
      omega
    obtain ⟨n,_,en⟩ := mem_image.mp e
    have := congrArg (fun z : DyadicNode (L+2) => z.1.val) en
    change n.1.val = L+2 at this
    omega
  have mid (r : ℕ) (hr : 2 ≤ r) (hr' : r < 4) :
      dyadicPrefixNodesAux (L+2) (L+1) (by omega) (4*m+r) = insert a S := by
    rw [dyadicPrefixNodesAux]
    dsimp only
    rw [dite_eq_left (by rw [pow_succ 2 L,pow_add]; simp; omega),
      coarsePrefix m r hr' hm L le_rfl]
    congr 1
    change (⟨_,_⟩ : DyadicNode (L+2)) = a
    unfold a
    congr 1
    apply Fin.ext
    simp only [show L+2-(L+1) = 1 by omega, pow_one]
    omega
  constructor
  · rw [dyadicPrefixNodes,dyadicPrefixNodesAux]
    dsimp only
    rw [dite_eq_right (by simp; omega)]
    exact mid 2 le_rfl (by decide)
  refine ⟨?_,by rw [card_insert_of_notMem na, show S.card = _ from card_image_of_injective _ coarse_injective],
    by rw [card_insert_of_notMem nb,card_insert_of_notMem na,
      show S.card = _ from card_image_of_injective _ coarse_injective]⟩
  rw [dyadicPrefixNodes,dyadicPrefixNodesAux]
  dsimp only
  rw [dite_eq_left (by rw [pow_add]; simp; omega),mid 3 (by decide) (by decide)]
  congr 1
  unfold b
  congr 1
  apply Fin.ext
  simp only [show L+2-(L+1+1) = 0 by omega, pow_zero,Nat.div_one]
  omega

theorem paddingCounts (m : ℕ) (hm : m < 2^L) :
    L+3 - (dyadicPrefixNodes (L+2) (4*m+2)).card =
      L+2 - (dyadicPrefixNodes L m).card ∧
    1 + (L+3 - (dyadicPrefixNodes (L+2) (4*m+3)).card) =
      L+2 - (dyadicPrefixNodes L m).card := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := sharedNode m hm
  rw [h₁,h₂,h₃,h₄]
  have := dyadicPrefixNodes_card_le L m
  omega

/-- The state increment uses only the sign of the preceding action.
The last independent residual is sampled after the gradient is chosen. -/
theorem transition (pad : Bool) {r : ℝ} (hr : 0 < r) (σ : ℝ) (i : ℕ) (q : State L) :
    block r σ (residual pad L i σ) (lastNoise pad L i σ) (drift σ i q) =
      ∫ z, ∫ a, ∫ b, ((advance pad σ i (q,z,a)).2 - q.2) *
        clip r (drift σ i q + σ*z + lastNoise pad L i σ*b) ∂std ∂std ∂std := by
  rw [block_actions hr]
  simp only [advance,add_sub_cancel_left,observed hr]

end DyadicAttack

section SpecAuditWitnesses

theorem expertWitness (M : Game 8 8 16 → Measure (Play 8 8 16))
    (dp : ProbApproxDP M Neighbors (1/8) (1/4096)) :
    ∃ x : Word 8 16, Legal (challenge (K := 8) x) ∧
      (∀ a : Play 8 8 16, ∃ w, ∀ b t, challenge x b t a w = false) ∧
      32 ≤ mistakes M x := by
  obtain ⟨x, hl, hr, h⟩ := adaptiveExperts dp
  refine ⟨x, hl, hr, le_trans ?_ h⟩
  have e := logBudget (n := 16) (K := 8) (by norm_num : (0 : ℝ) ≤ 1/8)
    (by norm_num : (0 : ℝ) < 1/4096) (by decide) (by decide)
    (le_min ((Real.le_log_iff_exp_le (by norm_num)).mpr (by norm_num; linarith [Real.exp_one_lt_d9]))
      ((Real.le_log_iff_exp_le (by norm_num)).mpr (by norm_num; linarith [Real.exp_one_lt_d9])))
  push_cast at *
  linarith

theorem properWitness (M : Game 8 8 16 → Measure (Play 8 8 16))
    (dp : ProbApproxDP M Neighbors (1/8) (1/4096)) :
    Shatters 8 16 32 ∧ (∀ k, Shatters 8 16 k → k ≤ 32) ∧
    ∃ g : Game 8 8 16, Legal g ∧ (∀ a, ∃ w, ∀ b t, projection w (g b t a) = false) ∧
      32 ≤ ∑ b, ∑ t, ∫ a, properLoss g a b t ∂M g := by
  obtain ⟨hs, hc⟩ := littlestone (by norm_num : (16 : ℕ)^8 = 2^32)
  obtain ⟨g, hl, hr, h⟩ := properClassification dp
  refine ⟨hs, hc, g, hl, hr, le_trans ?_ h⟩
  have e := logBudget (n := 16) (K := 8) (by norm_num : (0 : ℝ) ≤ 1/8)
    (by norm_num : (0 : ℝ) < 1/4096) (by decide) (by decide)
    (le_min ((Real.le_log_iff_exp_le (by norm_num)).mpr (by norm_num; linarith [Real.exp_one_lt_d9]))
      ((Real.le_log_iff_exp_le (by norm_num)).mpr (by norm_num; linarith [Real.exp_one_lt_d9])))
  push_cast at *
  linarith

theorem steinWitness (M : Learner 64) (hc : Causal M)
    (dp : ProbApproxDP M HammingAdj (1/64) (1/512)) :
    5 ≤ bayesRegret M (1/2) := by
  refine le_trans ?_ (obliviousStein dp hc (by norm_num) (by norm_num))
  have e := Real.exp_bound_div_one_sub_of_interval (by norm_num : (0 : ℝ) ≤ 1/64) (by norm_num)
  push_cast
  linarith

theorem treeWitness :
    ProbZCDP (gaussianVecMech (query (T := 1024) 10) 1600) HammingAdj (1/64) ∧
    ProbApproxDP (padded (T := 1024) 10 32 1600) HammingAdj 1 (1/4) ∧
    Causal (padded (T := 1024) 10 32 1600) ∧
    ∀ (g : Fin 1024 → Action) (u : Action), regret 10 32 1600 g u ≤ 300 := by
  refine ⟨rawZCDP (by norm_num) (by norm_num) (by norm_num),
    paddedPrivacy (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) ?_,
    paddedCausal (by norm_num) _ _, ?_⟩
  · norm_num
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
  · intro g u
    refine le_trans (paddedRegret (by norm_num) (by norm_num) (by norm_num) g u) ?_
    norm_num
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 17600)]

theorem zeroRejected (ε δ : ℝ) :
    ¬ ProbApproxDP (fun _ : Bool => (0 : Measure Bool)) (fun _ _ => True) ε δ := by
  intro h
  have := h.1 true
  have e := this.measure_univ
  simp at e

theorem identityRejected (ε : ℝ) {δ : ℝ} (hd : δ < 1) :
    ¬ ProbApproxDP (fun x : Bool => Measure.dirac x) (fun _ _ => True) ε δ := by
  exact fun h => deterministic_not_approxDP (f := id) (Adj := fun _ _ => True)
    (x := true) (y := false) trivial (by decide) ε hd h.2.2.2

theorem futureRejected :
    ¬ Causal (fun x : Fin 2 → Bool => Measure.dirac (fun _ : Fin 2 => x 1)) := by
  intro h
  have e := h 0 (fun _ => true) (fun _ => false) (by intro i hi; omega)
  let p := fun a : Fin 2 → Bool => fun i : Set.Iic (0 : Fin 2) => a i
  have hp : Measurable p := measurable_of_finite _
  change (Measure.dirac (fun _ : Fin 2 => true)).map p = (Measure.dirac (fun _ : Fin 2 => false)).map p at e
  rw [Measure.map_dirac' hp, Measure.map_dirac' hp] at e
  have eq := injective_dirac e
  exact (by decide : true ≠ false) (congrFun eq ⟨0, Set.mem_Iic.mpr le_rfl⟩)

theorem independentRejected {T : ℕ} (μ : Measure (Fin T → Action)) :
    ∃ b : Bool, (T : ℝ) ≤ ∑ t : Fin T, (1 - signBit b * pred (fun _ => μ) t (fun _ => b)) := by
  let a := fun t : Fin T => pred (fun _ => μ) t (fun _ => true)
  by_cases h : 0 ≤ ∑ t, a t
  · refine ⟨false, ?_⟩
    change _ ≤ ∑ t, (1 - signBit false * a t)
    simp [signBit, sum_add_distrib, h]
  · refine ⟨true, ?_⟩
    change _ ≤ ∑ t, (1 - signBit true * a t)
    simp [signBit, sum_sub_distrib, le_of_not_ge h]

/-- A nonconstant causal learner. Randomize a bit of feedback from the first
round and publish it only on subsequent rounds. -/
def response {X Y : Type} [MeasurableSpace Y] (ε : ℝ) (read : X → Bool) (out : Bool → Y)
    (x : X) := (rrBoolPMF ε (read x)).toMeasure.map out

theorem responsePrivate {X Y : Type} [MeasurableSpace Y] {ε : ℝ} (he : 0 ≤ ε)
    (read : X → Bool) (out : Bool → Y) (adj : X → X → Prop) :
    ProbPureDP (response ε read out) adj ε := by
  have hm := measurable_of_finite out
  have d := (rrBoolPMF_pureDP (Adj := fun _ _ => True) he).postprocess_map hm
  exact ⟨fun _ => (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance,
    he, fun x y _ => d (read x) (read y) trivial⟩

lemma responseDifferent {X Y : Type} [MeasurableSpace Y] {ε : ℝ} (he : 0 < ε)
    {read : X → Bool} {out : Bool → Y} {x y : X} (hx : read x = true) (hy : read y = false)
    (decodeBit : Y → Bool) (hm : Measurable decodeBit) (inv : Function.LeftInverse decodeBit out) :
    response ε read out x ≠ response ε read out y := by
  intro eq
  have e := congrArg (Measure.map decodeBit) eq
  unfold response at e
  rw [Measure.map_map hm (measurable_of_finite _), Measure.map_map hm (measurable_of_finite _),
    inv.id, Measure.map_id, Measure.map_id, hx, hy] at e
  apply rrBoolPMF_tight (Adj := fun _ _ => True) trivial he
  intro b c _ s _
  cases b <;> cases c <;> simp [e]

def gameRead (g : Game 8 8 16) := g 0 0 (fun _ _ _ => 0) (fun _ => 0)
def gameOut (v : Bool) : Play 8 8 16 := fun b _ _ => if b = 0 then 0 else if v then 1 else 0
def demoGame := response (1/8) gameRead gameOut

theorem gameNonvacuous :
    ProbPureDP demoGame Neighbors (1/8) ∧ OnlineGame demoGame ∧
    demoGame (fun _ _ _ _ => true) ≠ demoGame (fun _ _ _ _ => false) ∧
    ∃ x, 32 ≤ mistakes demoGame x := by
  have d : ProbPureDP demoGame Neighbors (1/8) :=
    responsePrivate (by norm_num) _ _ _
  refine ⟨d, ?_, ?_, ?_⟩
  · intro b t g h _ _ e
    unfold demoGame response
    by_cases hb : b = 0
    · subst b
      let F := fun a : Play 8 8 16 => fun p : {p : Fin 8 × Fin 8 //
        p.1 < 0 ∨ p.1 = 0 ∧ p.2 ≤ t} => a p.val.1 p.val.2
      have c : F ∘ gameOut = fun _ => fun _ _ => (0 : Fin 16) := by
        funext v i w
        have hi : i.val.1 = 0 := i.property.elim (fun h => by omega) And.left
        simp [F, gameOut, hi]
      rw [Measure.map_map (measurable_of_finite F) (measurable_of_finite _),
        Measure.map_map (measurable_of_finite F) (measurable_of_finite _), c]
      rw [Measure.map_const, Measure.map_const, measure_univ, measure_univ]
    · have he : gameRead g = gameRead h := by
        unfold gameRead
        rw [e 0 0 (.inl (by omega))]
      rw [he]
  · exact responseDifferent (by norm_num) (read := gameRead) (out := gameOut) rfl rfl
      (fun a => decide (a 1 0 0 = 1)) (measurable_of_finite _) (by intro b; cases b <;> decide)
  · obtain ⟨x, _, _, hx⟩ := expertWitness demoGame (d.toProbApproxDP (by norm_num))
    exact ⟨x, hx⟩

def oloOut (v : Bool) : Fin 64 → Action := fun t =>
  if t = 0 then ⟨0, by norm_num⟩ else if v then ⟨1, by norm_num⟩ else ⟨-1, by norm_num⟩
def demoOLO : Learner 64 := response (1/64) (fun x => x 0) oloOut

theorem oloNonvacuous :
    ProbPureDP demoOLO HammingAdj (1/64) ∧ Causal demoOLO ∧
    demoOLO (fun _ => true) ≠ demoOLO (fun _ => false) ∧
    5 ≤ bayesRegret demoOLO (1/2) := by
  have d : ProbPureDP demoOLO HammingAdj (1/64) := responsePrivate (by norm_num) _ _ _
  have hc : Causal demoOLO := by
    intro t x y h
    unfold demoOLO response
    by_cases ht : t = 0
    · subst t
      let F := fun a : Fin 64 → Action => fun i : Set.Iic (0 : Fin 64) => a i
      have hm : Measurable F := Measurable.of_eval fun i => measurable_pi_apply i.val
      have c : F ∘ oloOut = fun _ => fun _ => (⟨0, by norm_num⟩ : Action) := by
        funext v i
        have hi : i.val = 0 := le_bot_iff.mp i.property
        simp [F, oloOut, hi]
      rw [Measure.map_map hm (measurable_of_finite _), Measure.map_map hm (measurable_of_finite _), c]
      rw [Measure.map_const, Measure.map_const, measure_univ, measure_univ]
    · dsimp only; rw [h 0 (by omega)]
  refine ⟨d, hc, ?_, steinWitness _ hc (d.toProbApproxDP (by norm_num))⟩
  exact responseDifferent (by norm_num) (read := fun x : Fin 64 → Bool => x 0) (out := oloOut)
    rfl rfl (fun a => if (a 1).val = 1 then true else false)
    (Measurable.ite (measurableSet_eq_fun
      (measurable_subtypeVal.comp (measurable_pi_apply _)) measurable_const)
      measurable_const measurable_const)
    (by intro b; cases b <;> norm_num [oloOut])

end SpecAuditWitnesses

#print axioms Adaptive.sharpPure
#print axioms DyadicAttack.sharedNode
#print axioms DyadicAttack.paddingCounts
#print axioms DyadicAttack.transition
#print axioms DyadicAttack.block_actions
#print axioms DyadicAttack.block_lower
#print axioms DyadicAttack.persistence
#print axioms DyadicAttack.constant_lower
#print axioms DyadicAttack.allRates
#print axioms Adaptive.sharp
#print axioms Adaptive.sharpRate
#print axioms Adaptive.generalStein
#print axioms Adaptive.tail
#print axioms Adaptive.productStein
#print axioms Adaptive.attackAdjacent
#print axioms Adaptive.privateTrace
#print axioms Adaptive.aggregate
#print axioms Adaptive.varianceBound
#print axioms Adaptive.burnLower
#print axioms Adaptive.example4096
#print axioms VectorTree.optimal
#print axioms VectorTree.sensitivity
#print axioms VectorTree.marginal
#print axioms VectorTree.jointZCDP
#print axioms VectorTree.privacy
#print axioms VectorTree.causal
#print axioms VectorTree.upper
#print axioms VectorTree.paddedFTRL
#print axioms VectorTree.treeExample
#print axioms VectorTree.productStein
#print axioms VectorTree.decoupled
#print axioms VectorTree.obliviousStein
#print axioms VectorTree.expectedRegret
#print axioms VectorTree.nonprivate
#print axioms VectorTree.lower
#print axioms VectorTree.lowerExample
#print axioms expectationTransfer
#print axioms burn_legal
#print axioms burn_comparator
#print axioms burn_energy
#print axioms adaptiveExperts
#print axioms properClassification
#print axioms littlestone
#print axioms logBudget
#print axioms betaStein
#print axioms obliviousStein
#print axioms scalarOLO
#print axioms rawZCDP
#print axioms paddedPrivacy
#print axioms paddedCausal
#print axioms paddedRegret
#print axioms expertWitness
#print axioms properWitness
#print axioms steinWitness
#print axioms realizableLogLower
#print axioms scalarExpectedRegret
#print axioms paddedSupport
#print axioms paddedFTRL
#print axioms treeWitness
#print axioms gameNonvacuous
#print axioms oloNonvacuous

end
end DPTheory.PrivateOnlineLearning
end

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
  logInfo m!"PrivateOnlineLearning automated axiom gate PASSED: {checked} declarations axiom-checked ({unsafeExempted} compiler-generated ctorIdx._impl unsafe {unsafeNoun} and {partialExempted} compiler-generated _unsafe_rec partial {partialNoun} verified and still axiom-checked); 0 custom axioms, 0 opaque declarations, 0 user partial definitions, 0 user unsafe/extern/implemented_by; all axioms ⊆ \{propext, Classical.choice, Quot.sound}."
