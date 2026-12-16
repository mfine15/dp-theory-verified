module

public import DPTheory
public import DPTheory.Papers.EuclideanClusteringDP
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
meta import Lean.Util.CollectAxioms

/-!
# Profile-Optimal User-Level Differential Privacy Under Heterogeneous Contribution Budgets

Partial formalization. The paper describes a conditional / partial characterization.
Its comparison of rates needs a tail condition, with additional restrictions in
the discrete dense regime. This module does not establish that full comparison.

* §2. `Data`, `Replace`, `PrivateData`, `PrivateReplace` encode fixed and variable
  row lengths. Replacement includes equality on nonempty user sets.
* Theorem 3.1. `waterLevel`, `energy`, `attained`, `waterFilling`, `dualBound`,
  `dualAttained` prove the root, normalized weights, unique primal minimum
  and exact dual value in coordinates aᵢ = √mᵢ. `mass a s` at the root is Meff.
  `everyPartition` and `partitionBound` give both sides of the comparison
  (the constructive side uses natural counts). `compareMass` and `tailRegularity`
  give the coordinate comparison, with dropped users padded by zeros.
  Dual uniqueness, the full structural proposition, the logarithmic sandwich
  and asymptotic baseline families remain outside this file.
* §4. `profilePacking`, `headDrop` and `transferTest` use group privacy.
  `binaryFisher` computes the iid sign score second moment. `profileLower`
  and `tailLower` use Hellinger affinity, a hybrid over users and Le Cam testing.
  They bound expected truncated absolute error on iid signs for arbitrary
  probability-guarded DP kernels at (exp ε - 1 + δ)² Λ ≤ 1.
  The latter drops any head whose accumulated additive slack is at most 1/8.
  In dimension d, `vecFisher` computes the Fisher trace for product signs.
  `cubePacking` tests all 2^d sign boxes. `cubeRisk` averages over a uniform
  sign prior and independent data columns. `vectorMinimax` and
  `vectorTailMinimax` extract a single hard mean for expected Euclidean
  error truncated at √d, with the same condition on Λ as the scalar result.
  The √d factor comes from combining the coordinate tests. The stronger
  Λ = d/ε² regime, Bayesian Stein score attack, general three-task lower
  bound and Gaussian Fano theorem remain outside this file.
* §5. `waterPrivacy` and `profileUpper` treat one Gaussian refinement of
  Algorithm 1 with fixed centers. `vecWaterPrivacy` proves zCDP for Euclidean
  ball clipping using the product Gaussian theorem in EuclideanClusteringDP.
  `vecProfileUpper` bounds total MSE by d/Meff on independent sign columns
  when the balls contain the sample range. `quadraticSCO` specializes to one
  scalar quadratic step. The private Stage 1 PTR release, adaptive contraction,
  general distribution utility, Algorithm 2 and runtime are omitted.
* Theorem 5.6, privacy. `algorithmThreeDP` proves probability-guarded DP
  for the adaptive transcript with measurable row-local gradients, public
  prefix sets, bucket assignments and a measurable state update. The input
  rows may already be capped. Public sizes, radius comparisons and noise
  calibration are explicit hypotheses. `dyadicCharge` gives the bucket
  bound and `gdOutputPrivacy` covers the final average or initial state.
  Choosing the public cap, scales, stopping horizon and step size from raw
  multiplicities, and the SCO utility and computational claims, are omitted.
  `centerSensitivity` proves the local 17r/|U| bound, including the case
  where just one neighbor passes the deterministic safety test.
  `joint` multiplies an unhalted path density by normalized first-hit
  probabilities. `prefixOnly` erases the unused suffix with public zeros.
  `guardedCoupling` integrates out those coordinates on safe prefix events.
  `guardedAlgorithmThree` applies `threeWay` to the extended transcript.
  `unsafeFull` bounds false passes by translating the Laplace tape.
  `stoppedPathVille` uses a Gaussian exponential tilt stopped at the first
  barrier crossing. Its comparison query agrees with the original on
  unsafe steps. No probability is conditioned on a data-dependent safe event.
  `zeroAnchor` and `falsePass` retain the specification gap witnesses.
  `smoothCenter` returns the zero vector when its denominator vanishes,
  then the usual clipping and Gaussian release continue if the SVT passes.
* §6. Only the adjacency model is included. The unknown-profile lower and
  adaptive upper bounds are unformalized.
* `SpecAuditWitnesses` uses counts (1,4,16), Λ = 2 and Meff = 10. Its upper
  and lower examples have different privacy budgets. `strictUniformGap`
  compares objectives for every uniform cap at least one.
  `demoVecUpper`, `demoVecGap` and `demoVecMinimax` use the same profile
  with d = 2 and separate upper and lower privacy budgets. `adaptivePrivacy`
  and `adaptiveFallback` use two users, two dimensions and two steps.
  Their deficit is independent of the private bits at each fixed iterate,
  allowing a smaller SVT scale than the generic minimum-size calibration.
-/

@[expose] public section
noncomputable section
namespace DPTheory.HeterogeneousUserDP

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal BigOperators

variable {ι : Type} [Fintype ι]

abbrev Data (m : ι → ℕ) (X : Type) := (i : ι) → Fin (m i) → X

def Replace {m : ι → ℕ} {X : Type} (x y : Data m X) : Prop :=
  ∃ i, ∀ j, j ≠ i → x j = y j

abbrev PrivateData (n M : ℕ) (X : Type) :=
  Fin n → (Σ k : Set.Icc 1 M, Fin k.val → X)

def PrivateReplace {n M : ℕ} {X : Type} (x y : PrivateData n M X) : Prop :=
  ∃ i, ∀ j, j ≠ i → x j = y j

section Profile

/-- Coordinates are aᵢ = √mᵢ, xᵢ = wᵢ / aᵢ and b bounds max xᵢ. -/
def Feasible (a x : ι → ℝ) (b : ℝ) :=
  (∑ i, a i * x i) = 1 ∧ ∀ i, 0 ≤ x i ∧ x i ≤ b

def cost (L : ℝ) (x : ι → ℝ) (b : ℝ) :=
  (∑ i, x i ^ 2) + L * b ^ 2

def excess (a : ι → ℝ) (s : ℝ) := ∑ i, max (a i - s) 0

def mass (a : ι → ℝ) (s : ℝ) := ∑ i, a i * min (a i) s

def Root (a : ι → ℝ) (L s : ℝ) := L * s = excess a s

variable {a : ι → ℝ} {L s : ℝ}

theorem excess_anti (a : ι → ℝ) : Antitone (excess a) :=
  fun _ _ h => sum_le_sum fun _ _ => max_le_max (sub_le_sub_left h _) le_rfl

theorem waterLevel [Nonempty ι] (ha : ∀ i, 0 < a i) (hL : 0 < L) :
    ∃! s, 0 < s ∧ Root a L s := by
  let f := fun t => L * t - excess a t
  have hf : Continuous f := by unfold f excess; fun_prop
  have hmono : StrictMono f := fun x y h =>
    by linarith [mul_lt_mul_of_pos_left h hL, excess_anti a h.le]
  have hz : f 0 < 0 := by
    simp only [f, mul_zero, zero_sub, neg_lt_zero, excess, sub_zero]
    exact sum_pos (fun i _ => lt_of_lt_of_le (ha i) (le_max_left _ _)) univ_nonempty
  let u := excess a 0 / L
  have hu : 0 ≤ u := div_nonneg (sum_nonneg fun _ _ => le_max_right _ _) hL.le
  have he : 0 ≤ f u := sub_nonneg.mpr (by
    rw [show L * u = excess a 0 by unfold u; field_simp]
    exact excess_anti a hu)
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc hu hf.continuousOn ⟨hz.le, he⟩
  exact ⟨t, ⟨hmono.lt_iff_lt.mp (hz.trans_eq ht.symm), sub_eq_zero.mp ht⟩,
    fun y hy => hmono.injective ((sub_eq_zero.mpr hy.2).trans ht.symm)⟩

theorem mass_pos [Nonempty ι] (ha : ∀ i, 0 < a i) (hs : 0 < s) : 0 < mass a s :=
  sum_pos (fun i _ => mul_pos (ha i) (lt_min (ha i) hs)) univ_nonempty

theorem energy (hr : Root a L s) :
    mass a s = cost L (fun i => min (a i) s) s := by
  unfold cost mass
  rw [sq s, ← mul_assoc, hr, excess, sum_mul, ← sum_add_distrib]
  dsimp only
  refine sum_congr rfl fun i _ => ?_
  rcases le_total (a i) s with h|h
  · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h)]; ring
  · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]; ring

def scaled (a : ι → ℝ) (s : ℝ) (i : ι) := min (a i) s / mass a s

theorem attained [Nonempty ι] (ha : ∀ i, 0 < a i) (hs : 0 < s) (hr : Root a L s) :
    Feasible a (scaled a s) (s / mass a s) ∧
    cost L (scaled a s) (s / mass a s) = 1 / mass a s := by
  have hm := mass_pos ha hs
  constructor
  · refine ⟨?_, fun i => ⟨div_nonneg (le_min (ha i).le hs.le) hm.le,
      div_le_div_of_nonneg_right (min_le_right _ _) hm.le⟩⟩
    simp only [scaled, ← mul_div_assoc, ← sum_div]
    exact div_self hm.ne'
  · simp only [cost, scaled, div_pow, ← sum_div, ← mul_div_assoc, ← add_div]
    change cost L (fun i => min (a i) s) s / _ = _
    rw [← energy hr]; field_simp

theorem supporting (hr : Root a L s) {x : ι → ℝ} {b : ℝ} (hx : Feasible a x b) :
    1 ≤ (∑ i, min (a i) s * x i) + L * s * b := by
  rw [hr, excess, sum_mul, ← sum_add_distrib, ← hx.1]
  refine sum_le_sum fun i _ => ?_
  rcases le_total (a i) s with h|h
  · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h)]; simp
  · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
    nlinarith [mul_le_mul_of_nonneg_left (hx.2 i).2 (sub_nonneg.mpr h)]

theorem primalGap (hm : 0 ≤ mass a s) (hr : Root a L s) {x : ι → ℝ} {b : ℝ} (hx : Feasible a x b) :
    cost L (fun i => mass a s * x i - min (a i) s) (mass a s * b - s) ≤
      mass a s ^ 2 * cost L x b - mass a s := by
  have h := mul_le_mul_of_nonneg_left (supporting hr hx) hm
  let M := mass a s
  have e : (∑ i, (M * x i - min (a i) s)^2) =
      M^2 * (∑ i, x i ^ 2) - 2*M*(∑ i, min (a i) s * x i) +
        ∑ i, min (a i) s ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have he := energy hr
  unfold cost at he ⊢
  unfold M at e
  rw [e]
  linarith

theorem waterFilling [Nonempty ι] (ha : ∀ i, 0 < a i) (hL : 0 < L)
    (hs : 0 < s) (hr : Root a L s) {x : ι → ℝ} {b : ℝ} (hx : Feasible a x b) :
    1 / mass a s ≤ cost L x b ∧
    (cost L x b = 1 / mass a s → x = scaled a s ∧ b = s / mass a s) := by
  have hm := mass_pos ha hs
  have g := primalGap hm.le hr hx
  unfold cost at g
  have hn := sum_nonneg (s := univ)
    (f := fun i => (mass a s * x i - min (a i) s)^2) (fun _ _ => sq_nonneg _)
  have hb := mul_nonneg hL.le (sq_nonneg (mass a s * b - s))
  constructor
  · rw [div_le_iff₀ hm]
    apply le_of_mul_le_mul_left _ hm
    unfold cost
    linarith
  · intro he
    rw [eq_div_iff hm.ne'] at he
    unfold cost at he
    have hz := congrArg (mass a s * ·) he
    have hsum : (∑ i, (mass a s * x i - min (a i) s)^2) = 0 := by linarith
    have hbs : (mass a s * b - s)^2 = 0 :=
      (mul_eq_zero.mp (show L * (mass a s * b - s)^2 = 0 by linarith)).resolve_left hL.ne'
    constructor
    · funext i
      have hi := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hsum i (mem_univ i)
      exact (eq_div_iff hm.ne').mpr (by linarith [sq_eq_zero_iff.mp hi])
    · exact (eq_div_iff hm.ne').mpr (by linarith [sq_eq_zero_iff.mp hbs])

/-- Dual coordinates uᵢ = Λ vᵢ. -/
def dual (a u : ι → ℝ) := ∑ i, a i ^ 2 / (1 + u i)

theorem dualBound (hs : 0 < s) (hr : Root a L s) (ha : ∀ i, 0 ≤ a i)
    (u : ι → ℝ) (hu : ∀ i, 0 ≤ u i) (huL : ∑ i, u i = L) :
    mass a s ≤ dual a u := by
  have h : ∑ i, (2 * (a i * min (a i) s) - min (a i) s ^ 2 - u i * s^2) ≤
      dual a u := by
    refine sum_le_sum fun i _ => ?_
    have hp := hu i
    have hm := pow_le_pow_left₀ (le_min (ha i) hs.le) (min_le_right (a i) s) 2
    apply le_trans (b := 2 * (a i * min (a i) s) - min (a i) s ^ 2 -
      u i * min (a i) s ^ 2) (by linarith [mul_le_mul_of_nonneg_left hm hp])
    rw [le_div_iff₀ (by linarith : 0 < 1 + u i)]
    nlinarith [sq_nonneg (a i - (1 + u i) * min (a i) s)]
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, huL] at h
  have he := energy hr
  unfold cost mass at he
  unfold mass
  linarith

theorem dualAttained (hs : 0 < s) (hr : Root a L s) :
    ∃ u : ι → ℝ, (∀ i, 0 ≤ u i) ∧ ∑ i, u i = L ∧ dual a u = mass a s := by
  refine ⟨fun i => max (a i - s) 0 / s,
    fun _ => div_nonneg (le_max_right _ _) hs.le, ?_, ?_⟩
  · rw [← sum_div]; exact (div_eq_iff hs.ne').mpr hr.symm
  · refine sum_congr rfl fun i _ => ?_
    dsimp only
    rcases le_total (a i) s with h|h
    · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h)]; simp [sq]
    · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
      have hp := hs.trans_le h
      rw [show 1 + (a i - s) / s = a i / s by field_simp; ring]
      field_simp

theorem compareMass {b : ι → ℝ} {u K : ℝ} (ha : ∀ i, 0 ≤ a i)
    (hs : 0 < s) (hr : Root a L s) (hu : 0 < u) (hb : Root b L u)
    (h : ∀ i, a i ^ 2 ≤ K * b i ^ 2) :
    mass a s ≤ K * mass b u := by
  obtain ⟨v,hv,he,hf⟩ := dualAttained hu hb
  apply (dualBound hs hr ha v hv he).trans
  rw [← hf]
  unfold dual
  rw [mul_sum]
  exact sum_le_sum fun i _ => by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (h i) (add_nonneg zero_le_one (hv i))

/-- Drop a head by zero padding. Coordinates and cap are square roots of counts. -/
theorem tailRegularity [DecidableEq ι] (H : Finset ι) (ha : ∀ i, 0 ≤ a i)
    {B K u : ℝ} (hK : 1 ≤ K) (h : ∀ i ∉ H, a i ^ 2 ≤ K * B^2)
    (hs : 0 < s) (ht : Root (fun i => if i ∈ H then 0 else a i) L s)
    (hu : 0 < u) (hc : Root (fun i => min (a i) B) L u) :
    mass (fun i => if i ∈ H then 0 else a i) s ≤ K * mass (fun i => min (a i) B) u := by
  refine compareMass (fun i => by split; exact le_rfl; exact ha i) hs ht hu hc ?_
  intro i
  by_cases hi : i ∈ H
  · rw [ite_eq_left hi, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (by linarith) (sq_nonneg _)
  rw [ite_eq_right hi]
  rcases le_total (a i) B with h'|h'
  · rw [min_eq_left h']
    exact le_mul_of_one_le_left (sq_nonneg _) hK
  · rw [min_eq_right h']; exact h i hi

/-- Every partition bounds effective size from above via Cauchy-Schwarz. -/
theorem everyPartition [Nonempty ι] [DecidableEq ι] (ha : ∀ i, 0 < a i)
    (hs : 0 < s) (hL : 0 < L) (hr : Root a L s) (H : Finset ι) :
    √(mass a s) ≤ √(∑ i ∈ Hᶜ, a i ^ 2) + (∑ i ∈ H, a i) / √L := by
  let M := mass a s
  have hm : 0 < M := mass_pos ha hs
  have he : M = (∑ i, min (a i) s ^ 2) + L * s^2 := energy hr
  have ht : 0 ≤ ∑ i, min (a i) s ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hb : s ≤ √M / √L := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hL)]
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, Real.sq_sqrt hL.le]
    linarith
  have hl : (∑ i ∈ Hᶜ, min (a i) s ^ 2) ≤ M :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans
      (by linarith [mul_nonneg hL.le (sq_nonneg s)])
  have h₁ : ∑ i ∈ Hᶜ, a i * min (a i) s ≤ √(∑ i ∈ Hᶜ, a i ^ 2) * √M := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.le_sqrt_of_sq_le ((sum_mul_sq_le_sq_mul_sq Hᶜ a (fun i => min (a i) s)).trans
      (mul_le_mul_of_nonneg_left hl (by positivity)))
  have h₂ : ∑ i ∈ H, a i * min (a i) s ≤ (∑ i ∈ H, a i) * (√M / √L) := by
    rw [sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((min_le_right _ _).trans hb) (ha i).le
  have h := add_le_add h₂ h₁
  rw [sum_add_sum_compl] at h
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hm)
  change √M * √M ≤ _
  rw [Real.mul_self_sqrt hm.le]
  exact h.trans_eq (by unfold M; ring)

end Profile

section Head

variable {m : ι → ℕ} {X Y : Type} [MeasurableSpace Y]
    {M : Data m X → Measure Y} {ε δ : ℝ}

omit [Fintype ι] in
theorem chainOfAgree (H : Finset ι) (x y : Data m X)
    (h : ∀ i, i ∉ H → x i = y i) : AdjChain Replace H.card x y := by
  classical
  induction H using Finset.induction_on generalizing x with
  | empty =>
    rw [card_empty, show x = y from funext fun i => h i (notMem_empty _)]
    exact .refl _
  | @insert i H hi ih =>
    rw [card_insert_of_notMem hi]
    refine .step (y := Function.update x i (y i)) ⟨i, fun j hj => by simp [hj]⟩ (ih _ ?_)
    intro j hj
    by_cases he : j = i
    · subst j; simp
    · simpa [he] using h j (by simp [he, hj])

omit [Fintype ι] in
theorem profilePacking {κ : Type} [Fintype κ] (hp : ProbApproxDP M Replace ε δ)
    (H : Finset ι) (base : Data m X) (x : κ → Data m X)
    (h : ∀ j i, i ∉ H → x j i = base i) (E : κ → Set Y)
    (he : ∀ j, MeasurableSet (E j)) (hd : Pairwise fun i j => Disjoint (E i) (E j))
    {β : ℝ} (ha : ∀ j, ENNReal.ofReal (1 - β) ≤ M (x j) (E j)) :
    (Fintype.card κ : ℝ) *
      (1 - β - (∑ j ∈ range H.card, Real.exp (j * ε)) * δ) ≤ Real.exp (H.card * ε) := by
  let := hp.1 base
  exact packing_lower_bound_approxDP hp.2.2.2 hp.2.2.1 base H.card x
    (fun j => chainOfAgree H _ _ (h j)) E he hd ha

variable [DecidableEq ι]

def fill (H : Finset ι) (dummy x : Data m X) : Data m X :=
  fun i => if i ∈ H then dummy i else x i

omit [Fintype ι] in
theorem headDrop (hp : ProbApproxDP M Replace ε δ) (H : Finset ι) (d : Data m X) :
    ProbApproxDP (fun x => M (fill H d x)) Replace ε δ ∧
    ∀ (x : Data m X) (f : Y → ℝ), Measurable f → (∀ y, 0 ≤ f y) → (∀ y, f y ≤ 1) →
      (∫ y, f y ∂M (fill H d x)) ≤ Real.exp (H.card * ε) * (∫ y, f y ∂M x) +
        (∑ j ∈ range H.card, Real.exp (j * ε)) * δ := by
  constructor
  · refine ⟨fun _ => hp.1 _, hp.2.1, hp.2.2.1, fun x y h => hp.2.2.2 _ _ ?_⟩
    obtain ⟨i, hi⟩ := h
    exact ⟨i, fun j hj => by simp [fill, hi j hj]⟩
  · intro x f hf hf0 hf1
    let := hp.1 x
    let := hp.1 (fill H d x)
    have hc := chainOfAgree H (fill H d x) x (fun i hi => by simp [fill, hi])
    exact integral_le_of_approxDP_pair
      (mul_nonneg (sum_nonneg fun _ _ => Real.exp_nonneg _) hp.2.2.1)
      (hp.2.2.2.group_privacy hp.2.2.1 H.card _ _ hc) hf hf0 hf1

end Head

section Binary

/-- Square roots of the atom probabilities of a sign with expectation t. -/
def atom (t : ℝ) (b : Bool) : ℝ := √((1 + (if b then t else -t)) / 2)

def row (t : ℝ) {k : ℕ} (x : Fin k → Bool) := ∏ j, atom t (x j)

theorem rowNorm {t : ℝ} (ht : |t| ≤ 1) (k : ℕ) :
    ∑ x : Fin k → Bool, row t x ^ 2 = 1 := by
  obtain ⟨hl,hu⟩ := abs_le.mp ht
  simp only [row, ← prod_pow]
  rw [← Fintype.prod_sum (κ := fun _ : Fin k => Bool) (fun _ b => atom t b ^ 2)]
  have he : ∑ b, atom t b ^ 2 = 1 := by
    simp only [Fintype.sum_bool, atom, ite_true, Bool.false_eq_true, ite_false]
    rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
    ring
  exact prod_eq_one fun _ _ => he

theorem rowAffinity {t : ℝ} (ht : |t| ≤ 1) (k : ℕ) :
    1 - k * t^2 ≤ ∑ x : Fin k → Bool, row t x * row (-t) x := by
  obtain ⟨hl,hu⟩ := abs_le.mp ht
  simp only [row, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : Fin k => Bool) (fun _ b => atom t b * atom (-t) b)]
  have he : ∑ b, atom t b * atom (-t) b = √(1 - t^2) := by
    simp only [Fintype.sum_bool, atom, ite_true, Bool.false_eq_true, ite_false, neg_neg]
    rw [mul_comm (√((1 + -t) / 2)), ← two_mul]
    symm
    rw [Real.sqrt_eq_iff_eq_sq (by nlinarith) (by positivity)]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
    ring
  simp only [he, prod_const, card_univ, Fintype.card_fin]
  have h : 0 ≤ 1 - t^2 := by nlinarith
  calc
    _ = 1 + k * (-(t^2)) := by ring
    _ ≤ (1 + -(t^2))^k := one_add_mul_le_pow (by linarith) _
    _ ≤ _ := pow_le_pow_left₀ (by linarith)
      (Real.le_sqrt_of_sq_le (by nlinarith [mul_nonneg h (sq_nonneg t)])) _

theorem hellinger {α : Type} [Fintype α] (p q f : α → ℝ)
    (hp : ∑ x, p x ^ 2 = 1) (hq : ∑ x, q x ^ 2 = 1)
    {r b : ℝ} (hr : 0 ≤ r) (hb : 0 ≤ b) (hf : ∀ x, |f x| ≤ b)
    (hc : 1 - r^2 ≤ ∑ x, p x * q x) :
    |(∑ x, p x ^ 2 * f x) - ∑ x, q x ^ 2 * f x| ≤ 3 * r * b := by
  have hd : (∑ x, (p x - q x)^2) ≤ 2*r^2 := by
    simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, mul_assoc, ← mul_sum, hp, hq]
    linarith
  have ha : (∑ x, ((p x + q x) * f x)^2) ≤ 4*b^2 := by
    calc
      _ ≤ ∑ x, (2 * p x ^ 2 + 2 * q x ^ 2) * b^2 := by
        refine sum_le_sum fun i _ => ?_
        rw [mul_pow]
        exact mul_le_mul (by nlinarith [sq_nonneg (p i - q i)])
          (by simpa using pow_le_pow_left₀ (abs_nonneg _) (hf i) 2)
          (sq_nonneg _) (by positivity)
      _ = _ := by rw [← sum_mul, sum_add_distrib, ← mul_sum, ← mul_sum, hp, hq]; ring
  have h := (sum_mul_sq_le_sq_mul_sq univ (fun x => p x - q x)
    (fun x => (p x + q x) * f x)).trans
      (mul_le_mul hd ha (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  rw [← sum_sub_distrib]
  simp_rw [show ∀ x, p x ^ 2 * f x - q x ^ 2 * f x =
    (p x - q x) * ((p x + q x) * f x) from fun _ => by ring]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  exact h.trans (by nlinarith [sq_nonneg (r*b)])

variable [DecidableEq ι] {m : ι → ℕ}

def amplitude (t : ι → ℝ) (x : Data m Bool) := ∏ i, row (t i) (x i)
def avg (t : ι → ℝ) (f : Data m Bool → ℝ) := ∑ x, amplitude t x ^ 2 * f x

theorem ampNorm {t : ι → ℝ} (ht : ∀ i, |t i| ≤ 1) (m : ι → ℕ) :
    ∑ x : Data m Bool, amplitude t x ^ 2 = 1 := by
  simp only [amplitude, ← prod_pow]
  rw [← Fintype.prod_sum (κ := fun i => Fin (m i) → Bool) (fun i x => row (t i) x ^ 2)]
  exact prod_eq_one fun i _ => rowNorm (ht i) _

theorem avgIgnore {u v : ι → ℝ} (i : ι) (h : ∀ j, j ≠ i → u j = v j)
    (hu : |u i| ≤ 1) (hv : |v i| ≤ 1) (f : Data m Bool → ℝ)
    (hf : ∀ x y, (∀ j, j ≠ i → x j = y j) → f x = f y) :
    avg u f = avg v f := by
  let e := (Equiv.piSplitAt i (fun j => Fin (m j) → Bool)).symm
  unfold avg
  rw [← e.sum_comp, ← e.sum_comp (fun x => amplitude v x ^ 2 * f x),
    Fintype.sum_prod_type, Fintype.sum_prod_type, sum_comm, sum_comm (f := fun b z =>
    amplitude v (e (b,z)) ^ 2 * f (e (b,z)))]
  refine sum_congr rfl fun z _ => ?_
  let y := e (fun _ => false, z)
  let c := (∏ j ∈ univ.erase i, row (u j) (y j)) ^ 2 * f y
  have he (w : ι → ℝ) (hw : ∀ j, j ≠ i → w j = u j) (b : Fin (m i) → Bool) :
      amplitude w (e (b,z)) ^ 2 * f (e (b,z)) = row (w i) b ^ 2 * c := by
    have hg : ∀ j, j ≠ i → e (b,z) j = y j := by
      intro j hj
      simp [e, y, Equiv.piSplitAt_symm_apply, hj]
    unfold amplitude
    rw [← prod_erase_mul _ _ (mem_univ i), hf _ _ hg,
      show e (b,z) i = b by simp [e, Equiv.piSplitAt_symm_apply]]
    have hm : (∏ j ∈ univ.erase i, row (w j) (e (b,z) j)) =
        ∏ j ∈ univ.erase i, row (u j) (y j) := by
      refine prod_congr rfl fun j hj => ?_
      have hn := (mem_erase.mp hj).1
      rw [hw j hn, hg j hn]
    rw [hm]; unfold c; ring
  simp_rw [he u (fun _ _ => rfl), he v (fun j hj => (h j hj).symm)]
  rw [← sum_mul, ← sum_mul, rowNorm hu, rowNorm hv]

theorem affinity {u v : ι → ℝ} (hu : ∀ i, |u i| ≤ 1)
    (hv : ∀ i, v i = u i ∨ v i = -u i) (d : ι → ℝ)
    (hd : ∀ i, 0 ≤ d i) (hc : ∀ i, v i ≠ u i → m i * u i ^ 2 ≤ d i) :
    1 - ∑ i, d i ≤ ∑ x : Data m Bool, amplitude u x * amplitude v x := by
  simp only [amplitude, ← prod_mul_distrib]
  let r := fun i => ∑ x : Fin (m i) → Bool, row (u i) x * row (v i) x
  rw [← Fintype.prod_sum (κ := fun i => Fin (m i) → Bool)
    (fun i x => row (u i) x * row (v i) x)]
  have hn : ∀ i, 0 ≤ r i := fun _ => sum_nonneg fun _ _ =>
    mul_nonneg (prod_nonneg fun _ _ => Real.sqrt_nonneg _)
      (prod_nonneg fun _ _ => Real.sqrt_nonneg _)
  have he : ∀ i, 1 - d i ≤ r i := by
    intro i
    unfold r
    by_cases h : v i = u i
    · simp_rw [h, ← sq, rowNorm (hu i)]; linarith [hd i]
    · rw [(hv i).resolve_left h]
      exact (sub_le_sub_left (hc i h) 1).trans (rowAffinity (hu i) _)
  change 1 - ∑ i, d i ≤ ∏ i, r i
  suffices ∀ S : Finset ι, 1 - ∑ i ∈ S, d i ≤ ∏ i ∈ S, r i from this _
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi, prod_insert hi]
    have hs := sum_nonneg (s := S) (f := d) (fun j _ => hd j)
    by_cases h : 0 ≤ 1 - ∑ j ∈ S, d j
    · exact le_trans (by nlinarith [mul_nonneg (hd i) hs])
        (mul_le_mul (he i) ih h (hn i))
    · exact le_trans (by linarith [hd i])
        (mul_nonneg (hn i) (prod_nonneg fun j _ => hn j))

theorem switchUser {u v : ι → ℝ} (i : ι) (h : ∀ j, j ≠ i → u j = v j)
    (hu : ∀ j, |u j| ≤ 1) (hv : v i = -u i) (f : Data m Bool → ℝ)
    {b : ℝ} (hb : 0 ≤ b) (hf : ∀ x y, Replace x y → |f x - f y| ≤ b) :
    |avg u f - avg v f| ≤ 3 * (√(m i) * |u i|) * b := by
  have hm : ∀ j, |v j| ≤ 1 := by
    intro j
    by_cases hj : j = i
    · subst j; simpa [hv] using hu i
    · rw [← h j hj]; exact hu _
  let g := fun x => f (Function.update x i (fun _ => false))
  have hg : avg u g = avg v g := by
    refine avgIgnore i h (hu i) (hm i) g ?_
    intro x y he
    apply congrArg f
    funext j
    by_cases hj : j = i
    · subst j; simp
    · simp [hj, he j hj]
  have hc := affinity (m := m) hu (v := v)
    (fun j => by by_cases hj : j = i; · subst j; exact Or.inr hv
                 exact Or.inl (h j hj).symm)
    (fun j => if j = i then (m i : ℝ) * u i ^ 2 else 0)
    (fun j => by split <;> positivity)
    (fun j hj => by
      have he : j = i := by_contra fun hn => hj (h j hn).symm
      subst j; simp)
  simp only [sum_ite_eq', mem_univ, ite_true] at hc
  have ht := hellinger (amplitude u) (amplitude v) (fun x => f x - g x)
    (ampNorm hu m) (ampNorm hm m) (mul_nonneg (Real.sqrt_nonneg (m i)) (abs_nonneg (u i)))
    hb (fun x => hf x _ ⟨i, fun j hj => by simp [hj]⟩)
    (by rw [mul_pow, Real.sq_sqrt (by positivity), sq_abs]; exact hc)
  simp only [mul_sub, sum_sub_distrib] at ht
  unfold avg at hg ⊢
  rw [hg, sub_sub_sub_cancel_right] at ht
  exact ht

def signs (H : Finset ι) (t : ℝ) (i : ι) := if i ∈ H then -t else t

theorem hybrid (H : Finset ι) {t b : ℝ} (ht : |t| ≤ 1) (hb : 0 ≤ b)
    (f : Data m Bool → ℝ) (hf : ∀ x y, Replace x y → |f x - f y| ≤ b) :
    |avg (fun _ => t) f - avg (signs H t) f| ≤ 3 * |t| * b * ∑ i ∈ H, √(m i) := by
  induction H using Finset.induction_on with
  | empty => simp [show signs (∅ : Finset ι) t = (fun _ => t) by ext; simp [signs]]
  | @insert i H hi ih =>
    have h := switchUser (u := signs H t) (v := signs (insert i H) t) i
      (fun j hj => by simp [signs, hj])
      (fun j => by unfold signs; split <;> simpa using ht) (by simp [signs, hi]) f hb hf
    rw [show signs H t i = t by simp [signs, hi]] at h
    rw [sum_insert hi]
    exact (abs_sub_le _ (avg (signs H t) f) _).trans (by linarith)

theorem testing (H : Finset ι) {t b : ℝ} (ht : |t| ≤ 1) (hb : 0 ≤ b)
    (f : Data m Bool → ℝ) (hf : ∀ x y, Replace x y → |f x - f y| ≤ b)
    (hf1 : ∀ x, |f x| ≤ 1) :
    |avg (fun _ => t) f - avg (fun _ => -t) f| ≤
      3 * |t| * (b * (∑ i ∈ H, √(m i)) + √(∑ i ∈ Hᶜ, (m i : ℝ))) := by
  have hu : ∀ i, |signs H t i| ≤ 1 := fun i => by
    unfold signs; split <;> simpa using ht
  have hc := affinity (m := m) hu (v := fun _ => -t)
    (fun j => by unfold signs; split <;> simp)
    (fun j => if j ∈ Hᶜ then (m j : ℝ) * t^2 else 0)
    (fun j => by split <;> positivity)
    (fun j hj => by
      have hh : j ∉ H := fun h => hj (by simp [signs, h])
      simp [signs, hh])
  rw [← sum_filter, show univ.filter (· ∈ Hᶜ) = Hᶜ by ext; simp, ← sum_mul] at hc
  have h := hellinger _ _ f (ampNorm hu m)
    (ampNorm (t := fun _ => -t) (fun _ => by simpa using ht) m)
    (mul_nonneg (Real.sqrt_nonneg (∑ i ∈ Hᶜ, (m i : ℝ))) (abs_nonneg t))
    zero_le_one hf1 (by rw [mul_pow, Real.sq_sqrt (by positivity), sq_abs]; exact hc)
  change |avg (signs H t) f - avg (fun _ => -t) f| ≤ _ at h
  exact (abs_sub_le _ (avg (signs H t) f) _).trans (by linarith [hybrid H ht hb f hf])

def roots (m : ι → ℕ) (i : ι) : ℝ := √(m i)

theorem partitionBound (m : ι → ℕ) {L s : ℝ} (hs : 0 < s) (hr : Root (roots m) L s) :
    ∃ H : Finset ι, (∑ i ∈ Hᶜ, (m i : ℝ)) ≤ 2 * mass (roots m) s ∧
      (∑ i ∈ H, √(m i)) ^ 2 ≤ 2 * L * mass (roots m) s := by
  let a := roots m
  let H := univ.filter fun i => 2 * s ≤ a i
  have ha (i : ι) : 0 ≤ a i := Real.sqrt_nonneg _
  have hn (i : ι) : 0 ≤ a i * min (a i) s := mul_nonneg (ha _) (le_min (ha _) hs.le)
  have he (S : Finset ι) : ∑ i ∈ S, a i * min (a i) s ≤ mass a s :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hn i)
  refine ⟨H, ?_, ?_⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_left (he Hᶜ) (by norm_num : (0:ℝ) ≤ 2))
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    have h : a i < 2*s := by simpa [H] using hi
    rw [← show a i ^ 2 = (m i : ℝ) from Real.sq_sqrt (by positivity)]
    rcases le_total (a i) s with h'|h'
    · rw [min_eq_left h']; nlinarith
    · rw [min_eq_right h']; nlinarith [ha i]
  · have h₁ : ∑ i ∈ H, a i ≤ 2 * (L*s) := by
      rw [hr]
      apply le_trans _ (mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (f := fun i => max (a i - s) 0)
          (subset_univ H) (fun _ _ _ => le_max_right _ _)) (by norm_num : (0:ℝ) ≤ 2))
      rw [mul_sum]
      exact sum_le_sum fun i hi => by linarith [(mem_filter.mp hi).2, le_max_left (a i - s) 0]
    have h₂ : (∑ i ∈ H, a i) * s ≤ mass a s := by
      rw [sum_mul]
      exact le_trans (sum_le_sum fun i hi => le_of_eq (by
        rw [min_eq_right (show s ≤ a i by linarith [(mem_filter.mp hi).2])])) (he H)
    have hL : 0 ≤ L := nonneg_of_mul_nonneg_left
      (hr.symm ▸ (show 0 ≤ excess (roots m) s from sum_nonneg fun _ _ => le_max_right _ _)) hs
    change (∑ i ∈ H, a i)^2 ≤ 2*L*mass a s
    linarith [mul_le_mul_of_nonneg_right h₁ (sum_nonneg (s := H) fun i _ => ha i),
      mul_le_mul_of_nonneg_left h₂ hL]

variable {ε δ : ℝ} {M : Data m Bool → Measure ℝ}

omit [Fintype ι] [DecidableEq ι] in
theorem eventOscillation (hp : ProbApproxDP M Replace ε δ) {E : Set ℝ}
    (he : MeasurableSet E) (x y : Data m Bool) (h : Replace x y) :
    |(M x).real E - (M y).real E| ≤ Real.exp ε - 1 + δ := by
  have aux (u v : Data m Bool) (hu : Replace u v) :
      (M u).real E - (M v).real E ≤ Real.exp ε - 1 + δ := by
    let := hp.1 v
    have hh := ENNReal.toReal_mono (by finiteness) (hp.2.2.2 u v hu E he)
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal hp.2.2.1] at hh
    change (M u).real E ≤ Real.exp ε * (M v).real E + δ at hh
    nlinarith [mul_nonneg (sub_nonneg.mpr (Real.one_le_exp hp.2.1))
      (sub_nonneg.mpr (measureReal_le_one (μ := M v) (s := E)))]
  obtain ⟨i,hi⟩ := h
  exact abs_sub_le_iff.mpr ⟨aux _ _ ⟨i,hi⟩, aux _ _ ⟨i,fun j hj => (hi j hj).symm⟩⟩

/-- Bounded absolute loss, hence also valid for estimators without a first moment. -/
def risk (M : Data m Bool → Measure ℝ) (t : ℝ) :=
  avg (fun _ => t) fun x => ∫ y, min 1 |y - t| ∂M x

omit [Fintype ι] [DecidableEq ι] in
theorem riskEvent (μ : Measure ℝ) [IsProbabilityMeasure μ] {E : Set ℝ}
    (he : MeasurableSet E) {t : ℝ} (ht : |t| ≤ 1) (h : ∀ y ∈ E, |t| ≤ |y-t|) :
    |t| * μ.real E ≤ ∫ y, min 1 |y-t| ∂μ := by
  have hi : Integrable (fun y => min 1 |y-t|) μ :=
    (integrable_const (1:ℝ)).mono' (by fun_prop)
      (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (abs_nonneg _))]
        exact min_le_left _ _)
  rw [mul_comm, ← smul_eq_mul, ← setIntegral_const, ← integral_indicator he]
  apply integral_mono ((integrable_const _).indicator he) hi
  intro y
  by_cases hy : y ∈ E
  · simpa [hy] using le_min ht (h y hy)
  · simp [hy, le_min_iff]

def testProb (M : Data m Bool → Measure ℝ) (t : ℝ) :=
  avg (fun _ => t) fun x => (M x).real (Set.Ici 0)

theorem testingRisk (hp : ProbApproxDP M Replace ε δ) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    t * (1 - testProb M t) ≤ risk M t ∧ t * testProb M (-t) ≤ risk M (-t) := by
  let f := fun x => (M x).real (Set.Ici 0)
  have he : |t| ≤ 1 := by rwa [abs_of_nonneg ht]
  have h₁ : t * (1 - avg (fun _ => t) f) ≤ risk M t := by
    unfold risk avg
    conv_lhs => rw [← ampNorm (t := fun _ => t) (fun _ => he) m]
    rw [← sum_sub_distrib, mul_sum]
    refine sum_le_sum fun x _ => ?_
    let := hp.1 x
    have hh := riskEvent (M x) measurableSet_Ici.compl he (fun y hy => by
      have hy' : y < 0 := by simpa using hy
      rw [abs_of_nonneg ht]; linarith [neg_le_abs (y-t)])
    rw [measureReal_compl measurableSet_Ici, probReal_univ, abs_of_nonneg ht] at hh
    unfold f
    linarith [mul_le_mul_of_nonneg_left hh (sq_nonneg (amplitude (fun _ => t) x))]
  have h₂ : t * avg (fun _ => -t) f ≤ risk M (-t) := by
    unfold risk avg
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    let := hp.1 x
    have hh := riskEvent (M x) (measurableSet_Ici (a := (0:ℝ)))
      (show |-t| ≤ 1 by simpa using he) (fun y hy => by
        rw [abs_neg, abs_of_nonneg ht]; linarith [Set.mem_Ici.mp hy, le_abs_self (y - -t)])
    rw [abs_neg, abs_of_nonneg ht] at hh
    unfold f
    linarith [mul_le_mul_of_nonneg_left hh (sq_nonneg (amplitude (fun _ => -t) x))]
  exact ⟨h₁,h₂⟩

theorem binaryLeCam (hp : ProbApproxDP M Replace ε δ) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (h : |avg (fun _ => t) (fun x => (M x).real (Set.Ici 0)) -
      avg (fun _ => -t) (fun x => (M x).real (Set.Ici 0))| ≤ 1/2) :
    t/4 ≤ max (risk M t) (risk M (-t)) := by
  obtain ⟨h₁,h₂⟩ := testingRisk hp ht ht1
  unfold testProb at h₁ h₂
  linarith [mul_le_mul_of_nonneg_left (abs_le.mp h).2 ht, le_max_left (risk M t) (risk M (-t)),
    le_max_right (risk M t) (risk M (-t))]

theorem profileTest (hp : ProbApproxDP M Replace ε δ) {L s : ℝ}
    (hs : 0 < s) (hr : Root (roots m) L s)
    (hL : (Real.exp ε - 1 + δ)^2 * L ≤ 1) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ 1 / (48 * max 1 (√(2 * mass (roots m) s))) = t/4 ∧
      |testProb M t - testProb M (-t)| ≤ 1/2 := by
  obtain ⟨H, hl, hh⟩ := partitionBound m hs hr
  let b := Real.exp ε - 1 + δ
  have hb : 0 ≤ b := add_nonneg (sub_nonneg.mpr (Real.one_le_exp hp.2.1)) hp.2.2.1
  let R := max 1 (√(2 * mass (roots m) s))
  have hR : 1 ≤ R := le_max_left _ _
  have hR0 : 0 < R := by linarith
  have hM : 0 ≤ mass (roots m) s := by linarith [show 0 ≤ ∑ i ∈ Hᶜ, (m i : ℝ) by positivity]
  have h₁ : b * (∑ i ∈ H, √(m i)) ≤ R := by
    apply le_trans _ (le_max_right _ _)
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow]
    change b^2 * L ≤ 1 at hL
    linarith [mul_le_mul_of_nonneg_left hh (sq_nonneg b), mul_le_mul_of_nonneg_right hL hM]
  have h₂ : √(∑ i ∈ Hᶜ, (m i : ℝ)) ≤ R :=
    (Real.sqrt_le_sqrt hl).trans (le_max_right _ _)
  let t := 1 / (12*R)
  have ht : 0 ≤ t := by unfold t; positivity
  have ht1 : t ≤ 1 := by unfold t; rw [div_le_iff₀ (by positivity)]; linarith
  refine ⟨t, ht, ht1, by unfold t R; ring, ?_⟩
  unfold testProb
  apply le_trans (testing H (show |t| ≤ 1 by rwa [abs_of_nonneg ht]) hb _
    (eventOscillation hp measurableSet_Ici) (fun x => by
      let := hp.1 x
      rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one))
  rw [abs_of_nonneg ht]
  have he : t * R = 1/12 := by unfold t; field_simp
  linarith [mul_le_mul_of_nonneg_left h₁ ht, mul_le_mul_of_nonneg_left h₂ ht]

/-- Scalar minimax lower bound at Λ with (exp ε - 1 + δ)² Λ ≤ 1. -/
theorem profileLower (hp : ProbApproxDP M Replace ε δ) {L s : ℝ}
    (hs : 0 < s) (hr : Root (roots m) L s)
    (hL : (Real.exp ε - 1 + δ)^2 * L ≤ 1) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      1 / (48 * max 1 (√(2 * mass (roots m) s))) ≤ max (risk M t) (risk M (-t)) := by
  obtain ⟨t,ht,ht1,he,h⟩ := profileTest hp hs hr hL
  exact ⟨t, ht, ht1, he.symm ▸ binaryLeCam hp ht ht1 h⟩

abbrev tailM (m : ι → ℕ) (H : Finset ι) (i : {j // j ∉ H}) := m i

def reduced (M : Data m Bool → Measure ℝ) (H : Finset ι) (x : Data (tailM m H) Bool) :=
  M (fun i => if h : i ∈ H then fun _ => false else x ⟨i,h⟩)

omit [Fintype ι] in
theorem reducedPrivacy (hp : ProbApproxDP M Replace ε δ) (H : Finset ι) :
    ProbApproxDP (reduced M H) Replace ε δ := by
  refine ⟨fun _ => hp.1 _, hp.2.1, hp.2.2.1, ?_⟩
  intro x y h
  obtain ⟨i,hi⟩ := h
  refine hp.2.2.2 _ _ ⟨i.val, ?_⟩
  intro j hj
  dsimp only
  split
  · rfl
  · exact hi _ (fun h => hj (congrArg Subtype.val h))

theorem marginal (H : Finset ι) {t : ℝ} (ht : |t| ≤ 1) (f : Data (tailM m H) Bool → ℝ) :
    avg (fun _ => t) f =
      avg (m := m) (fun _ => t) (fun x => f (fun i => x i)) := by
  let e := Equiv.piEquivPiSubtypeProd (fun i => i ∈ H) (fun i => Fin (m i) → Bool)
  let a := fun x : Data (fun i : {j // j ∈ H} => m i) Bool => amplitude (fun _ => t) x ^ 2
  let b := fun y : Data (tailM m H) Bool => amplitude (fun _ => t) y ^ 2 * f y
  have ha : ∑ x, a x = 1 := ampNorm (fun _ => ht) _
  change (∑ y, b y) = _
  calc
    _ = ∑ z : Data (fun i : {j // j ∈ H} => m i) Bool × Data (tailM m H) Bool, a z.1 * b z.2 := by rw [Fintype.sum_prod_type]; simp_rw [← mul_sum]; rw [← sum_mul, ha, one_mul]
    _ = _ := by
      rw [← e.sum_comp]
      refine sum_congr rfl fun x _ => ?_
      unfold a b amplitude
      rw [← mul_assoc, ← mul_pow]
      congr 2
      convert Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ H) (fun i => row t (x i)) using 3 <;> congr 1; subsingleton

def groupDelta (k : ℕ) (ε δ : ℝ) := (∑ j ∈ range k, Real.exp (j * ε)) * δ

theorem transferTest (hp : ProbApproxDP M Replace ε δ) (H : Finset ι)
    {t : ℝ} (ht : |t| ≤ 1) (E : Set ℝ) (he : MeasurableSet E) :
    avg (fun _ => t) (fun x => (reduced M H x).real E) ≤
    Real.exp (H.card*ε) * avg (fun _ => t) (fun x => (M x).real E) + groupDelta H.card ε δ := by
  rw [marginal H ht]
  unfold avg
  conv_rhs => rhs; rw [← one_mul (groupDelta _ _ _), ← ampNorm (t := fun _ => t) (fun _ => ht) m]
  rw [mul_sum, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  let y : Data m Bool := fun i => if _h : i ∈ H then fun _ => false else x i
  have hh : AdjChain Replace H.card y x :=
    chainOfAgree H y x (fun i hi => by simp [y, hi])
  let := hp.1 x
  have h := ENNReal.toReal_mono (by finiteness)
    (hp.2.2.2.group_privacy hp.2.2.1 H.card y x hh E he)
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal
      (mul_nonneg (sum_nonneg fun _ _ => Real.exp_nonneg _) hp.2.2.1)] at h
  change (M y).real E ≤ Real.exp (H.card * ε) * (M x).real E + groupDelta H.card ε δ at h
  change amplitude (fun _ => t) x ^ 2 * (M y).real E ≤ _
  linarith [mul_le_mul_of_nonneg_left h (sq_nonneg (amplitude (fun _ => t) x))]

theorem testCompl (hp : ProbApproxDP M Replace ε δ) {t : ℝ} (ht : |t| ≤ 1) :
    avg (fun _ => t) (fun x => (M x).real (Set.Ici 0)ᶜ) = 1 - testProb M t := by
  have he (x : Data m Bool) : (M x).real (Set.Ici 0)ᶜ = 1 - (M x).real (Set.Ici 0) := by
    let := hp.1 x
    rw [measureReal_compl measurableSet_Ici, probReal_univ]
  unfold testProb avg
  simp_rw [he, mul_sub, mul_one, sum_sub_distrib, ampNorm (t := fun _ => t) (fun _ => ht) m]

theorem tailLower (hp : ProbApproxDP M Replace ε δ) (H : Finset ι) {L s : ℝ}
    (hs : 0 < s) (hr : Root (roots (tailM m H)) L s)
    (hL : (Real.exp ε - 1 + δ)^2 * L ≤ 1) (hd : groupDelta H.card ε δ ≤ 1/8) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      1 / (48 * max 1 (√(2 * mass (roots (tailM m H)) s))) ≤
        2 * Real.exp (H.card * ε) * max (risk M t) (risk M (-t)) := by
  have hp' := reducedPrivacy hp H
  obtain ⟨t,ht,ht1,he,h⟩ := profileTest hp' hs hr hL
  refine ⟨t,ht,ht1,?_⟩
  rw [he]
  have ht' : |t| ≤ 1 := by rwa [abs_of_nonneg ht]
  have h₁ := transferTest hp H ht' _ (measurableSet_Ici (a := (0:ℝ))).compl
  rw [testCompl hp' ht', testCompl hp ht'] at h₁
  have h₂ := transferTest hp H (t := -t) (by simpa using ht') _ (measurableSet_Ici (a := (0:ℝ)))
  change testProb (reduced M H) (-t) ≤ Real.exp (H.card * ε) * testProb M (-t) + _ at h₂
  have h₃ : 1/4 ≤ Real.exp (H.card * ε) * (1 - testProb M t + testProb M (-t)) := by
    linarith [(abs_le.mp h).2]
  obtain ⟨ha,hb⟩ := testingRisk hp ht ht1
  have hc := add_le_add (ha.trans (le_max_left _ (risk M (-t)))) (hb.trans (le_max_right (risk M t) _))
  linarith [mul_le_mul_of_nonneg_left hc (Real.exp_pos (H.card*ε)).le,
    mul_le_mul_of_nonneg_left h₃ ht]

end Binary

section Release

variable {m : ι → ℕ}

def localMean (x : Data m ℝ) (i : ι) := (∑ j, x i j) / m i

def clip (c r y : ℝ) := max (c - r) (min (c + r) y)

def clipped (w c r : ι → ℝ) (x : Data m ℝ) :=
  ∑ i, w i * clip (c i) (r i) (localMean x i)

theorem sensitivity {w c r : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hr : ∀ i, 0 ≤ r i)
    {B : ℝ} (hb : ∀ i, w i * r i ≤ B) (x y : Data m ℝ) (h : Replace x y) :
    |clipped w c r x - clipped w c r y| ≤ 2*B := by
  obtain ⟨i,hi⟩ := h
  unfold clipped
  rw [← sum_sub_distrib, sum_eq_single i]
  · have hc (z : ℝ) : c i - r i ≤ clip (c i) (r i) z ∧ clip (c i) (r i) z ≤ c i + r i :=
      ⟨le_max_left _ _, max_le (by linarith [hr i]) (min_le_left _ _)⟩
    rw [← mul_sub, abs_mul, abs_of_nonneg (hw i)]
    apply le_trans (b := w i * (2*r i)) _ (by linarith [hb i])
    exact mul_le_mul_of_nonneg_left (abs_le.mpr (by
      constructor <;> linarith [hc (localMean x i), hc (localMean y i)])) (hw i)
  · intro j _ hj
    simp [localMean, hi j hj]
  · simp

theorem refinementPrivacy {w c r : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hr : ∀ i, 0 ≤ r i)
    {B ρ : ℝ} (hB : 0 ≤ B) (hb : ∀ i, w i * r i ≤ B) (hρ : 0 < ρ)
    {v : ℝ≥0} (hv : v ≠ 0) (hvar : (2*B)^2 / (2*ρ) ≤ (v : ℝ)) :
    ProbZCDP (gaussianMech (clipped (m := m) w c r) v) Replace ρ :=
  ⟨fun _ => by unfold gaussianMech; infer_instance, hρ.le,
    gaussianMech_zcdp (by positivity) hρ (sensitivity hw hr hb) hv hvar⟩

def weights (a : ι → ℝ) (s : ℝ) (i : ι) := a i * scaled a s i

def estimate (m : ι → ℕ) (s C : ℝ) (c : ι → ℝ) (v : ℝ≥0) :=
  gaussianMech (clipped (m := m) (weights (roots m) s) c (fun i => C / roots m i)) v

theorem waterPrivacy [Nonempty ι] (hm : ∀ i, 0 < m i) {s C : ℝ} (hs : 0 < s) (hC : 0 < C)
    (c : ι → ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ProbZCDP (estimate m s C c v) Replace
      ((2 * (s / mass (roots m) s * C))^2 / (2 * (v : ℝ))) := by
  have ha (i : ι) : 0 < roots m i := Real.sqrt_pos.mpr (by exact_mod_cast hm i)
  have he := mass_pos ha hs
  have hv' : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  apply refinementPrivacy (B := s / mass (roots m) s * C) _ _ (by positivity) _ (by positivity) hv
  · apply le_of_eq; field_simp
  · intro i
    exact mul_nonneg (ha i).le (div_nonneg (le_min (ha i).le hs.le) he.le)
  · intro i
    exact div_nonneg hC.le (ha i).le
  · intro i
    unfold weights
    rw [show roots m i * scaled (roots m) s i * (C / roots m i) =
      scaled (roots m) s i * C by have := ha i; field_simp]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (min_le_right _ _) he.le) hC.le

theorem gaussianMSE (q μ : ℝ) (v : ℝ≥0) :
    (∫ y, (y-μ)^2 ∂gaussianReal q v) = (q-μ)^2 + (v : ℝ) := by
  have hv := variance_fun_id_gaussianReal (μ := q) (v := v)
  rw [variance_eq_integral (by fun_prop), integral_id_gaussianReal] at hv
  have hm : MemLp (fun x : ℝ => x - q) 2 (gaussianReal q v) :=
    (memLp_id_gaussianReal' 2 (by norm_num)).sub (memLp_const q)
  have hi := hm.integrable (by norm_num)
  rw [show (fun y : ℝ => (y-μ)^2) = (fun y => (y-q)^2 + (2*(q-μ))*(y-q) + (q-μ)^2) by ext; ring]
  rw [integral_add (f := fun y => (y-q)^2 + (2*(q-μ))*(y-q)) (hm.integrable_sq.add (hi.const_mul (2*(q-μ)))) (integrable_const _),
    integral_add hm.integrable_sq (hi.const_mul (2*(q-μ))), hv, integral_const_mul,
    integral_sub (f := fun x : ℝ => x) (memLp_id_gaussianReal' 2 (by norm_num) |>.integrable (by norm_num))
      (integrable_const _), integral_id_gaussianReal]
  simp [integral_const, add_comm]

end Release

section Ville

/-- Gaussian privacy loss for a predictable difference d and noise variance v. -/
def loss (v d z : ℝ) := d*z/v + d^2/(2*v)

def charge (v D l : ℝ) := l*(l+1)*D^2/(2*v)

theorem oneStepMGF {v : ℝ≥0} (hv : 0 < (v : ℝ)) {d D l : ℝ}
    (hd : |d| ≤ D) (hl : 0 < l) (a : ℝ) :
    (∫⁻ z, ENNReal.ofReal (Real.exp (a + l * loss v d z)) ∂gaussianReal 0 v) ≤
      ENNReal.ofReal (Real.exp (a + charge v D l)) := by
  let t := l*d/v
  let b := a + l*d^2/(2*v)
  have he : ∀ z, a + l * loss v d z = b + t*z := fun z => by
    unfold b t loss; ring
  simp_rw [he, Real.exp_add b, ENNReal.ofReal_mul (Real.exp_pos b).le]
  rw [lintegral_const_mul _ (by fun_prop), ← ofReal_integral_eq_lintegral_ofReal
    (integrable_exp_mul_gaussianReal t) (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  change ENNReal.ofReal (Real.exp b) * ENNReal.ofReal (mgf (fun x => x) (gaussianReal 0 v) t) ≤ _
  rw [mgf_fun_id_gaussianReal, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have hh : d^2 ≤ D^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hd 2
  calc
    _ = a + charge v d l := by unfold charge b t; field_simp; ring
    _ ≤ _ := add_le_add_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity :
      0 ≤ l*(l+1))) (by positivity : 0 ≤ 2*(v : ℝ))) _

/-- Raw nested integrals of the first passage event of the unhalted Gaussian
trajectory. The shift reads only the past (newest first). Once a shift is
unsafe, all subsequent increments are zero, independently of any SVT halt. -/
def crossing (v : ℝ≥0) (D A : ℝ) (shift : List ℝ → ℝ) :
    ℕ → List ℝ → ℝ → ℝ≥0∞ :=
  Nat.rec (fun _ y => if A ≤ y then 1 else 0)
    (fun _ prev h y =>
      if A ≤ y then 1 else if |shift h| ≤ D then
        ∫⁻ z, prev (z :: h) (y + loss v (shift h) z) ∂gaussianReal 0 v
      else 0)

theorem stoppedVille {v : ℝ≥0} (hv : 0 < (v : ℝ)) (D A : ℝ)
    (shift : List ℝ → ℝ) {l : ℝ} (hl : 0 < l) (T : ℕ) (h : List ℝ) (y : ℝ) :
    crossing v D A shift T h y ≤
      ENNReal.ofReal (Real.exp (l*(y-A) + T * charge v D l)) := by
  have high (n : ℕ) (x : ℝ) (hx : A ≤ x) :
      1 ≤ ENNReal.ofReal (Real.exp (l*(x-A) + n * charge v D l)) := by
    rw [ENNReal.one_le_ofReal]
    exact Real.one_le_exp (add_nonneg (mul_nonneg hl.le (sub_nonneg.mpr hx))
      (by unfold charge; positivity))
  induction T generalizing h y with
  | zero =>
    change (if A ≤ y then 1 else 0) ≤ _
    split
    · exact high _ _ ‹_›
    · exact zero_le
  | succ n ih =>
    change (if A ≤ y then 1 else if |shift h| ≤ D then
      ∫⁻ z, crossing v D A shift n (z :: h) (y + loss v (shift h) z) ∂gaussianReal 0 v
      else 0) ≤ _
    split
    · exact high _ _ ‹_›
    split
    · rename_i hd
      apply le_trans (lintegral_mono fun z => ih (z :: h) (y + loss v (shift h) z))
      have he (z : ℝ) : l*(y + loss v (shift h) z - A) + n * charge v D l =
          l*(y-A) + n * charge v D l + l * loss v (shift h) z := by ring
      simp_rw [he]
      rw [show l*(y-A) + ↑(n+1) * charge v D l =
        l*(y-A) + n * charge v D l + charge v D l by push_cast; ring]
      exact oneStepMGF hv hd hl _
    · exact zero_le

theorem unsafeNoise {q ξ ν : ℝ} (hq : 1/64 ≤ q) (hpass : q + ξ < 1/128 + ν) :
    1/256 < ν ∨ 1/256 < -ξ := by
  by_contra! h
  linarith

theorem calibratedVille {v : ℝ≥0} (hv : 0 < (v : ℝ)) (D : ℝ) (T : ℕ)
    (shift : List ℝ → ℝ) {ε δ : ℝ} (he : 0 < ε) (he' : ε ≤ 1) (hd : 0 < δ)
    (hd' : δ ≤ 1/4) (hvar : T * D^2 / (2*(v : ℝ)) = ε^2 / (32 * Real.log (2/δ))) :
    crossing v D (3/4*ε) shift T [] 0 ≤ ENNReal.ofReal (δ/2) := by
  let B := Real.log (2/δ)
  have hB : 1/2 ≤ B := by
    have h := Real.log_le_sub_one_of_pos (show 0 < δ/2 by positivity)
    unfold B
    rw [show 2/δ = (δ/2)⁻¹ by field_simp, Real.log_inv]
    linarith
  have hB' : 0 < B := by linarith
  let l := 4*B/ε
  apply (stoppedVille hv D _ shift (show 0 < l by unfold l; positivity) T [] 0).trans
  apply ENNReal.ofReal_le_ofReal
  have h : Real.exp (-B) = δ/2 := by
    unfold B
    rw [Real.exp_neg, Real.exp_log (by positivity)]
    field_simp
  apply le_trans _ h.le
  apply Real.exp_le_exp.mpr
  rw [show T * charge v D l = l*(l+1)*(T * D^2/(2*(v : ℝ))) by unfold charge; ring, hvar]
  change l * (0-3/4*ε) + l*(l+1)*(ε^2/(32*B)) ≤ -B
  have hc : l * (0-3/4*ε) + l*(l+1)*(ε^2/(32*B)) = -3*B+B/2+ε/8 := by
    unfold l; field_simp; ring
  linarith

end Ville

section AboveThreshold

abbrev Tape (ι : Type) := ℝ × (ι → ℝ)

def tagSet (q : ι → ℝ) (miss hit : Finset ι) : Set (Tape ι) :=
  {z | (∀ i ∈ miss, q i + z.2 i < 1/128 + z.1) ∧
       (∀ i ∈ hit, 1/128 + z.1 ≤ q i + z.2 i)}

theorem measurableTag (q : ι → ℝ) (miss hit : Finset ι) :
    MeasurableSet (tagSet q miss hit) := by
  unfold tagSet
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact MeasurableSet.inter
    (MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_lt (by fun_prop) (by fun_prop))
    (MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_le (by fun_prop) (by fun_prop))

/-- Joint Laplace density up to the query-independent normalization. -/
def tapeDensity (ε Δ : ℝ) (z : Tape ι) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(ε / (16*Δ)) * (2*|z.1| + ∑ i, |z.2 i|)))

def tagMass (ε Δ : ℝ) (q : ι → ℝ) (miss hit : Finset ι) :=
  ∫⁻ z : Tape ι, (tagSet q miss hit).indicator (tapeDensity ε Δ) z

theorem svtRatio [DecidableEq ι] {q q' : ι → ℝ} (miss hit : Finset ι)
    (hd : Disjoint miss hit) (hh : hit.card ≤ 1) {ε Δ : ℝ}
    (he : 0 ≤ ε) (hD : 0 < Δ) (hq : ∀ i, |q i - q' i| ≤ Δ) :
    tagMass ε Δ q miss hit ≤ ENNReal.ofReal (Real.exp (ε/4)) * tagMass ε Δ q' miss hit := by
  let d : Tape ι := (Δ, fun i => if i ∈ hit then 2*Δ else 0)
  have hc : (∑ i, |d.2 i|) ≤ 2*Δ := by
    have hh' : (hit.card : ℝ) ≤ 1 := by exact_mod_cast hh
    simp only [d, apply_ite abs, abs_zero, abs_of_pos (by positivity : 0 < 2*Δ),
      ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
    exact mul_le_of_le_one_left (by positivity) hh'
  unfold tagMass
  let : (volume : Measure (Tape ι)).IsAddRightInvariant := by
    change ((volume : Measure ℝ).prod (volume : Measure (ι → ℝ))).IsAddRightInvariant
    infer_instance
  rw [← lintegral_add_right_eq_self ((tagSet q' miss hit).indicator (tapeDensity ε Δ)) d,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  by_cases hz : z ∈ tagSet q miss hit
  · have hz' : z + d ∈ tagSet q' miss hit := by
      constructor
      · intro i hi
        have hn := disjoint_left.mp hd hi
        change q' i + (z.2 i + (if i ∈ hit then 2*Δ else 0)) < 1/128 + (z.1 + Δ)
        rw [ite_eq_right hn]
        linarith [hz.1 i hi, (abs_le.mp (hq i)).1]
      · intro i hi
        change 1/128 + (z.1 + Δ) ≤ q' i + (z.2 i + (if i ∈ hit then 2*Δ else 0))
        rw [ite_eq_left hi]
        linarith [hz.2 i hi, (abs_le.mp (hq i)).2]
    rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz']
    unfold tapeDensity
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have ht : |(z+d).1| ≤ |z.1| + Δ := by
      simpa [abs_of_pos hD] using abs_add_le z.1 Δ
    have hs : ∑ i, |(z+d).2 i| ≤ (∑ i, |z.2 i|) + 2*Δ := by
      exact (sum_le_sum (s := univ) (fun i _ => abs_add_le (z.2 i) (d.2 i))).trans
        (by rw [sum_add_distrib]; exact add_le_add_right hc _)
    have h : 2*|(z+d).1| + (∑ i, |(z+d).2 i|) ≤
        2*|z.1| + (∑ i, |z.2 i|) + 4*Δ := by linarith
    have heq : ε/(16*Δ)*(4*Δ) = ε/4 := by field_simp; ring
    linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ ε/(16*Δ) by positivity)]
  · rw [Set.indicator_of_notMem hz]; exact zero_le

end AboveThreshold

section Transcript

variable {Ω U : Type} [MeasurableSpace Ω] [MeasurableSpace U]

/-- Probability over the independent test tape of seeing the specified
termination tag, with released gradient prefix fixed to x. -/
def tagProb (ν : Measure U) (tag : Set (Ω × U)) (x : Ω) : ℝ≥0∞ :=
  ν (Prod.mk x ⁻¹' tag)

/-- The sublaw of a tagged transcript, without normalizing by tag probability. -/
theorem transcriptFactor (μ : Measure Ω) (ν : Measure U) [IsProbabilityMeasure ν]
    {p : Ω → ℝ≥0∞} (hp : Measurable p) {tag : Set (Ω × U)} (ht : MeasurableSet tag) :
    (((μ.withDensity p).prod ν).restrict tag).map Prod.fst =
      μ.withDensity (p * tagProb ν tag) := by
  have ht' : Measurable (tagProb ν tag) := measurable_measure_prodMk_left ht
  rw [withDensity_mul μ hp ht']
  ext S hS
  rw [Measure.map_apply measurable_fst hS, Measure.restrict_apply' ht,
    Measure.prod_apply ((measurable_fst hS).inter ht), withDensity_apply _ hS,
    ← lintegral_indicator hS]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx]
    unfold tagProb
    congr 1
    ext y
    simp [hx]
  · rw [Set.indicator_of_notMem hx]
    have he : Prod.mk x ⁻¹' (Prod.fst ⁻¹' S ∩ tag) = ∅ := by ext; simp [hx]
    rw [he, measure_empty]

/-- Unconditional transfer. The two exceptional budgets are masses under
the original transcript law, including all halt tags. -/
theorem threeWay (μ : Measure Ω) {p q : Ω → ℝ≥0∞} (hq : Measurable q)
    {safe good : Set Ω} (hs : MeasurableSet safe) (hg : MeasurableSet good)
    {ε δ₁ δ₂ : ℝ} (h₁ : 0 ≤ δ₁) (h₂ : 0 ≤ δ₂)
    (hu : μ.withDensity p safeᶜ ≤ ENNReal.ofReal δ₁)
    (hb : μ.withDensity p (safe \ good) ≤ ENNReal.ofReal δ₂)
    (hr : ∀ x ∈ safe ∩ good, p x ≤ ENNReal.ofReal (Real.exp ε) * q x) :
    EpsDeltaClose (μ.withDensity p) (μ.withDensity q) ε (δ₁+δ₂) := by
  intro S hS
  have hh := (hS.inter hs).inter hg
  have ht : μ.withDensity p (S ∩ safe ∩ good) ≤
      ENNReal.ofReal (Real.exp ε) * μ.withDensity q S := by
    apply le_trans _ (mul_le_mul_right (measure_mono
      (show S ∩ safe ∩ good ⊆ S from fun _ h => h.1.1)) _)
    rw [withDensity_apply _ hh, withDensity_apply _ hh, ← lintegral_const_mul _ hq]
    exact setLIntegral_mono' hh fun x hx => hr x ⟨hx.1.2,hx.2⟩
  rw [← measure_inter_add_sdiff S hs, ← measure_inter_add_sdiff (S ∩ safe) hg,
    ENNReal.ofReal_add h₁ h₂, add_comm (ENNReal.ofReal δ₁), ← add_assoc]
  exact add_le_add (add_le_add ht ((measure_mono (show (S ∩ safe) \ good ⊆ safe \ good from fun _ h => ⟨h.1.2,h.2⟩)).trans hb))
    ((measure_mono (show S \ safe ⊆ safeᶜ from fun _ h => h.2)).trans hu)

end Transcript

section Anchor

def degree (y : ι → ℝ) (r : ℝ) (j : ι) : ℝ :=
  ∑ k, if |y j - y k| ≤ 2*r then (1:ℝ) else 0

def avgDegree (y : ι → ℝ) (r : ℝ) := (∑ i, degree y r i) / Fintype.card ι

theorem degreeSensitivity (x y : ι → ℝ) (r : ℝ) (k : ι)
    (h : ∀ i, i ≠ k → x i = y i) :
    |avgDegree x r - avgDegree y r| ≤ 2 - 2 / Fintype.card ι := by
  classical
  let n : ℝ := Fintype.card ι
  have hn : 0 < n := by
    let : Nonempty ι := ⟨k⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  let e (i : ι) := if i = k then (1:ℝ) else 0
  have he : ∑ i, e i = 1 := by simp [e]
  have h₀ : ∑ i, (1 - e i) = n - 1 := by rw [sum_sub_distrib, he]; simp [n]
  unfold avgDegree
  rw [← sub_div, abs_div, abs_of_pos hn, div_le_iff₀ hn, ← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _)
  have heq : (∑ i, ∑ j, (e i * (1 - e j) + (1 - e i) * e j)) = (2 - 2/n)*n := by
    simp_rw [sum_add_distrib, ← mul_sum, he, h₀, ← sum_mul, he, h₀]
    field_simp
    ring
  rw [← heq]
  refine sum_le_sum fun i _ => ?_
  unfold degree
  rw [← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _)
  refine sum_le_sum fun j _ => ?_
  by_cases hi : i = k
  · subst i
    by_cases hj : j = k
    · subst j; simp [e]
    · simp only [e, ite_eq_left rfl, ite_eq_right hj]
      split_ifs <;> norm_num
  · by_cases hj : j = k
    · subst j
      simp only [e, ite_eq_left rfl, ite_eq_right hi]
      split_ifs <;> norm_num
    · simp [e, hi, hj, h i hi, h j hj]

def anchorWeight (y : ι → ℝ) (r : ℝ) (j : ι) :=
  min 1 (max 0 ((degree y r j - Fintype.card ι / 2) / (Fintype.card ι / 4 : ℝ)))

def splitGrad {k : ℕ} (j : Bool × Fin k) : ℝ := if j.1 then 1 else -1

theorem zeroAnchor (k : ℕ) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    (∀ i : Bool × Fin k, degree splitGrad r i = k) ∧
    (∑ i : Bool × Fin k, anchorWeight splitGrad r i) = 0 := by
  have he (i : Bool × Fin k) : degree splitGrad r i = k := by
    obtain ⟨b,i⟩ := i
    unfold degree
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    have h₀ : (0:ℝ) ≤ 2*r := by linarith
    have h₂ : ¬ (2:ℝ) ≤ 2*r := by linarith
    cases b <;> norm_num [splitGrad, h₀, h₂]
  refine ⟨he, sum_eq_zero fun j _ => ?_⟩
  simp [anchorWeight, he, Fintype.card_prod]

theorem falsePass (q : ℝ) (hq : q ≤ 1) (ν ξ : ℝ) (hn : 0 < ν) (hx : ξ < -1) :
    q + ξ < 1/128 + ν := by linarith

end Anchor

section Statistics

variable [DecidableEq ι]

def signValue (x : Bool) : ℝ := if x then 1 else -1

theorem atomNorm {t : ℝ} (ht : |t| ≤ 1) :
    ∑ b, atom t b ^ 2 = 1 ∧
    (∑ b, atom t b ^ 2 * (signValue b - t)) = 0 ∧
    (∑ b, atom t b ^ 2 * (signValue b - t)^2) = 1 - t^2 := by
  obtain ⟨hl,hu⟩ := abs_le.mp ht
  simp only [Fintype.sum_bool, atom, signValue, ite_true, Bool.false_eq_true, ite_false,
    Real.sq_sqrt (show 0 ≤ (1+t)/2 by linarith), Real.sq_sqrt (show 0 ≤ (1 + -t)/2 by linarith)]
  constructor
  · ring
  constructor <;> ring

def prob (t : ℝ) (x : ι → Bool) := ∏ i, atom t (x i)^2

theorem factorMoment (t : ℝ) (f : ι → Bool → ℝ) :
    (∑ x : ι → Bool, prob t x * ∏ i, f i (x i)) =
      ∏ i, ∑ b, atom t b ^ 2 * f i b := by
  rw [Fintype.prod_sum (κ := fun _ => Bool)]
  simp [prob, prod_mul_distrib]

theorem signCovariance {t : ℝ} (ht : |t| ≤ 1) (i j : ι) :
    (∑ x : ι → Bool, prob t x * ((signValue (x i) - t) * (signValue (x j) - t))) =
      if i = j then 1 - t^2 else 0 := by
  let f (u k : ι) (b : Bool) := if k = u then signValue b - t else 1
  have h := factorMoment t (fun k b => f i k b * f j k b)
  have he (u : ι) (x : ι → Bool) : (∏ k, f u k (x k)) = signValue (x u) - t := by simp [f]
  simp only [prod_mul_distrib, he] at h
  rw [h]
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl, prod_eq_single i]
    · simpa only [f, ite_true, ← sq] using (atomNorm ht).2.2
    · intro k _ hk
      simpa only [f, ite_eq_right hk, one_mul, mul_one] using (atomNorm ht).1
    · simp
  · rw [ite_eq_right hij]
    exact prod_eq_zero (mem_univ i) (by simpa [f, hij] using (atomNorm ht).2.1)

theorem weightedVariance {t : ℝ} (ht : |t| ≤ 1) (w : ι → ℝ) :
    (∑ x : ι → Bool, prob t x * (∑ i, w i * (signValue (x i) - t))^2) =
      (∑ i, w i ^ 2) * (1 - t^2) := by
  simp only [sq (∑ i, w i * _), sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm, sum_eq_single i]
  · have hh := signCovariance ht i i
    rw [ite_eq_left rfl] at hh
    rw [← hh, mul_sum]
    exact sum_congr rfl fun x _ => by ring
  · intro j _ hj
    have hh := signCovariance ht i j
    rw [ite_eq_right hj.symm] at hh
    rw [← mul_zero (w i * w j), ← hh, mul_sum]
    exact sum_congr rfl fun x _ => by ring
  · simp

abbrev Sample (m : ι → ℕ) := (Σ i, Fin (m i)) → Bool

def dataOf {m : ι → ℕ} (x : Sample m) : Data m ℝ :=
  fun i j => signValue (x ⟨i,j⟩)

def mse {m : ι → ℕ} (K : Data m ℝ → Measure ℝ) (t : ℝ) :=
  ∑ x : Sample m, prob t x * ∫ y, (y-t)^2 ∂K (dataOf x)

theorem sampleNorm {t : ℝ} (ht : |t| ≤ 1) (m : ι → ℕ) :
    ∑ x : Sample m, prob t x = 1 := by
  unfold prob
  rw [← Fintype.prod_sum (κ := fun _ : Σ i, Fin (m i) => Bool) (fun _ b => atom t b ^ 2)]
  exact prod_eq_one fun _ _ => (atomNorm ht).1

variable {m : ι → ℕ}

omit [DecidableEq ι] [Fintype ι] in
theorem sampleMeanBound (hm : ∀ i, 0 < m i) (x : Sample m) (i : ι) :
    |localMean (dataOf x) i| ≤ 1 := by
  unfold localMean
  rw [abs_div, abs_of_nonneg (show 0 ≤ (m i : ℝ) by positivity), div_le_iff₀ (by exact_mod_cast hm i), one_mul]
  apply le_trans (abs_sum_le_sum_abs _ _)
  have he (b : Bool) : |signValue b| = 1 := by cases b <;> norm_num [signValue]
  simp [dataOf, he]

omit [DecidableEq ι] in
theorem rawQuery (hm : ∀ i, 0 < m i) {C : ℝ} (hC : ∀ i, roots m i ≤ C)
    (w : ι → ℝ) (hw : ∑ i, w i = 1) (t : ℝ) (x : Sample m) :
    clipped w (fun _ => 0) (fun i => C / roots m i) (dataOf x) - t =
    ∑ j : Σ i, Fin (m i), w j.1 / m j.1 * (signValue (x j) - t) := by
  unfold clipped
  rw [Fintype.sum_sigma]
  conv_lhs => rw [← one_mul t, ← hw, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hi : 0 < (m i : ℝ) := by exact_mod_cast hm i
  have hh : 1 ≤ C / roots m i := (one_le_div (Real.sqrt_pos.mpr hi)).mpr (hC i)
  have hb := abs_le.mp (sampleMeanBound hm x i)
  rw [show clip 0 (C / roots m i) (localMean (dataOf x) i) = localMean (dataOf x) i by
    unfold clip; rw [min_eq_right (by linarith), max_eq_right (by linarith)]]
  dsimp only
  rw [← mul_sum, sum_sub_distrib]
  simp only [localMean, dataOf, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- Exact iid binary MSE for a public interval containing the sample range. -/
theorem profileUpper [Nonempty ι] (hm : ∀ i, 0 < m i) {s C L t : ℝ}
    (hC : ∀ i, roots m i ≤ C) (hs : 0 < s) (hr : Root (roots m) L s)
    (ht : |t| ≤ 1) {v : ℝ≥0} (hv : (v : ℝ) = L * (s / mass (roots m) s)^2) :
    mse (estimate m s C (fun _ => 0) v) t ≤ 1 / mass (roots m) s := by
  let a := roots m
  let w := weights a s
  have ha (i : ι) : 0 < a i := Real.sqrt_pos.mpr (by exact_mod_cast hm i)
  obtain ⟨hf,ho⟩ := attained ha hs hr
  have hw : ∑ i, w i = 1 := hf.1
  have he : (∑ j : Σ i, Fin (m i), (w j.1 / m j.1)^2) = ∑ i, scaled a s i ^ 2 := by
    rw [Fintype.sum_sigma]
    refine sum_congr rfl fun i _ => ?_
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hi := ha i
    change (m i : ℝ) * (a i * scaled a s i / m i)^2 = _
    rw [← show a i ^ 2 = (m i : ℝ) from Real.sq_sqrt (by positivity)]
    field_simp
  unfold mse estimate gaussianMech
  simp only [gaussianMSE, rawQuery hm hC (weights (roots m) s) hw t, mul_add, sum_add_distrib]
  rw [weightedVariance ht (fun j : Σ i, Fin (m i) => w j.1 / m j.1), he,
    ← sum_mul, sampleNorm ht, one_mul, hv, ← show cost L (scaled (roots m) s) (s / mass (roots m) s) = 1 / mass (roots m) s from ho]
  unfold cost
  exact add_le_add_left (mul_le_of_le_one_right (sum_nonneg fun _ _ => sq_nonneg _)
    (by linarith [sq_nonneg t])) _

/-- Fisher information of the iid sign experiment in mean coordinates.
The single-observation score is (sign - t)/(1-t²). -/
theorem binaryFisher (m : ι → ℕ) {t : ℝ} (ht : |t| < 1) :
    (∑ x : Sample m, prob t x *
      (∑ i, (1 / (1 - t^2)) * (signValue (x i) - t))^2) =
      (∑ i, (m i : ℝ)) / (1-t^2) := by
  rw [weightedVariance ht.le (fun _ => 1 / (1 - t^2)), Fintype.sum_sigma]
  simp only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, ← sum_mul]
  have h : 0 < 1 - t^2 := by obtain ⟨hl,hu⟩ := abs_lt.mp ht; nlinarith
  field_simp

/-- Population objective of the quadratic loss (w-X)²/2. -/
def population (t w : ℝ) :=
  ((1+t)/2 * (w-1)^2 + (1-t)/2 * (w+1)^2)/2

theorem quadraticExcess (t w : ℝ) :
    population t w - population t t = (w-t)^2 / 2 := by unfold population; ring

/-- A single unit gradient step from zero on the scalar quadratic.
The noisy negative gradient is the released noisy mean. -/
theorem quadraticSCO [Nonempty ι] (hm : ∀ i, 0 < m i) {s C L t : ℝ}
    (hC : ∀ i, roots m i ≤ C) (hs : 0 < s) (hr : Root (roots m) L s)
    (ht : |t| ≤ 1) {v : ℝ≥0} (hv : (v : ℝ) = L * (s / mass (roots m) s)^2) :
    (∑ x : Sample m, prob t x * ∫ w, population t w - population t t
      ∂estimate m s C (fun _ => 0) v (dataOf x)) ≤ 1 / mass (roots m) s / 2 := by
  simp_rw [quadraticExcess, integral_div, ← mul_div_assoc, ← sum_div]
  exact div_le_div_of_nonneg_right (profileUpper hm hC hs hr ht hv) (by norm_num)

end Statistics

section SpecAuditWitnesses

def demo : Fin 3 → ℕ := ![1,4,16]
def sizes : Fin 3 → ℝ := ![1,2,4]

theorem demoRoots : roots demo = sizes := by
  funext i
  fin_cases i <;> norm_num [roots, demo, sizes, Real.sqrt_eq_iff_eq_sq]

theorem demoLevel : Root sizes 2 (3/2) ∧ mass sizes (3/2) = 10 := by
  norm_num [Root, excess, mass, sizes, Fin.sum_univ_succ, max_def, min_def]

theorem demoOptimal :
    Feasible sizes (scaled sizes (3/2)) (3/20) ∧
    cost 2 (scaled sizes (3/2)) (3/20) = 1/10 := by
  have h := attained (a := sizes) (by intro i; fin_cases i <;> norm_num [sizes])
    (by norm_num) demoLevel.1
  rw [demoLevel.2] at h
  convert h using 2 <;> norm_num

/-- All uniform caps u ≥ 1, including uniform weighting at u = 1 and
sample proportional weighting for u ≥ 16. The normalizer is denoted by z. -/
theorem strictUniformGap (u z b : ℝ) (hu : 1 ≤ u) (x : Fin 3 → ℝ)
    (hx : Feasible sizes x b)
    (hc : ∀ i, sizes i * x i * z = min (sizes i ^ 2) u) :
    1/10 < cost 2 x b := by
  have h := waterFilling (a := sizes) (by intro i; fin_cases i <;> norm_num [sizes])
    (by norm_num) (by norm_num) demoLevel.1 hx
  rw [demoLevel.2] at h
  refine lt_of_le_of_ne h.1 fun he => ?_
  rw [(h.2 he.symm).1] at hc
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  simp only [scaled, demoLevel.2] at h0 h1 h2
  norm_num [sizes, min_def] at h0 h1 h2
  split_ifs at h0 h1 h2 <;> linarith

theorem demoLower {M : Data demo Bool → Measure ℝ}
    (hp : ProbApproxDP M Replace (Real.log (3/2)) 0) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ 1 / (48 * max 1 (√20)) ≤ max (risk M t) (risk M (-t)) := by
  have h := profileLower hp (s := 3/2) (L := 2) (by norm_num)
    (by rw [demoRoots]; exact demoLevel.1) (by rw [Real.exp_log (by norm_num)]; norm_num)
  rw [demoRoots, demoLevel.2, show (2:ℝ)*10 = 20 by norm_num] at h
  exact h

def demoMechanism := estimate demo (3/2) 4 (fun _ => 0) (9/200)

theorem demoUpper :
    ProbZCDP demoMechanism Replace 16 ∧
      ∀ t : ℝ, |t| ≤ 1 → mse demoMechanism t ≤ 1/10 := by
  have hm : ∀ i, 0 < demo i := by intro i; fin_cases i <;> decide
  have he : mass (roots demo) (3/2) = 10 := by rw [demoRoots]; exact demoLevel.2
  constructor
  · have hh := waterPrivacy hm (s := 3/2) (C := 4) (by norm_num) (by norm_num)
      (fun _ => 0) (v := 9/200) (by norm_num)
    rw [he] at hh
    norm_num at hh
    exact hh
  · intro t ht
    rw [← he]
    apply profileUpper hm (L := 2) _ (by norm_num) _ ht
    · rw [he]; norm_num
    · rw [demoRoots]; intro i; fin_cases i <;> norm_num [sizes]
    · rw [demoRoots]; exact demoLevel.1

theorem demoResponds :
    demoMechanism (fun _ _ => 1) ≠ demoMechanism (fun _ _ => -1) := by
  have h (b : Bool) : (∫ y, y ∂demoMechanism (dataOf (fun _ => b))) = signValue b := by
    unfold demoMechanism estimate gaussianMech
    rw [integral_id_gaussianReal]
    have hm : ∀ i, 0 < demo i := by intro i; fin_cases i <;> decide
    have hc : ∀ i, roots demo i ≤ 4 := by rw [demoRoots]; intro i; fin_cases i <;> norm_num [sizes]
    apply sub_eq_zero.mp
    rw [rawQuery hm hc _ (by rw [demoRoots]; exact demoOptimal.1.1)]
    simp
  intro he
  have h₁ := h true
  have h₂ := h false
  change (∫ y, y ∂demoMechanism (fun _ _ => 1)) = 1 at h₁
  change (∫ y, y ∂demoMechanism (fun _ _ => -1)) = -1 at h₂
  rw [he, h₂] at h₁
  norm_num at h₁

theorem zeroRejected (ε δ : ℝ) :
    ¬ ProbApproxDP (fun _ : Data demo Bool => (0 : Measure ℝ)) Replace ε δ := by
  intro h
  have hh := (h.1 (fun _ _ => false)).measure_univ
  simp at hh

theorem identityRejected (ε : ℝ) {δ : ℝ} (hd : δ < 1) :
    ¬ ProbApproxDP (fun x : Data demo Bool => Measure.dirac x) Replace ε δ := by
  let x : Data demo Bool := fun _ _ => false
  let y : Data demo Bool := fun i _ => decide (i = 0)
  have he : x ≠ y := fun h => by
    have := congrFun (congrFun h 0) (⟨0, by decide⟩ : Fin (demo 0))
    simp [x,y] at this
  have ha : Replace x y := ⟨0, fun j hj => by simp [x,y,hj]⟩
  exact fun hp => deterministic_not_approxDP (f := id) ha he ε hd hp.2.2.2

theorem independentRejected (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    1/2 ≤ μ.real (Set.Ici 0) ∨ 1/2 ≤ μ.real (Set.Ici 0)ᶜ := by
  rw [measureReal_compl measurableSet_Ici, probReal_univ]
  by_cases h : 1/2 ≤ μ.real (Set.Ici 0)
  · exact .inl h
  · exact .inr (by linarith)

theorem constantRisk (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    1/2 ≤ max (risk (m := demo) (fun _ => μ) 1) (risk (m := demo) (fun _ => μ) (-1)) := by
  have he (t : ℝ) (ht : |t| ≤ 1) :
      risk (m := demo) (fun _ => μ) t = ∫ y, min 1 |y-t| ∂μ := by
    unfold risk avg
    rw [← sum_mul, ampNorm (t := fun _ => t) (fun _ => ht) demo, one_mul]
  rw [he 1 (by norm_num), he (-1) (by norm_num)]
  rcases independentRejected μ with h|h
  · apply le_trans _ (le_max_right _ _)
    have hh := riskEvent μ (measurableSet_Ici (a := (0:ℝ))) (show |(-1:ℝ)| ≤ 1 by norm_num)
      (fun y hy => by norm_num; linarith [Set.mem_Ici.mp hy, le_abs_self (y+1)])
    rw [abs_neg, abs_one, one_mul] at hh
    exact h.trans hh
  · apply le_trans _ (le_max_left _ _)
    have hh := riskEvent μ (measurableSet_Ici (a := (0:ℝ))).compl (show |(1:ℝ)| ≤ 1 by norm_num)
      (fun y hy => by
        have hn : y < 0 := by simpa using hy
        rw [abs_one]; linarith [neg_le_abs (y-1)])
    rw [abs_one, one_mul] at hh
    exact h.trans hh

end SpecAuditWitnesses


section Vectors
open EuclideanClustering.Gaussian
variable {d : ℕ} {m : ι → ℕ}

abbrev Vec (d : ℕ) := Fin d → ℝ

def sqDist (x y : Vec d) := ∑ j, (x j - y j)^2

def ballClip (c : Vec d) (r : ℝ) (x : Vec d) : Vec d :=
  if sqDist x c ≤ r^2 then x else
    fun j => c j + r / √(sqDist x c) * (x j - c j)

theorem ballClip_bound (c : Vec d) (r : ℝ) (x : Vec d) :
    sqDist (ballClip c r x) c ≤ r^2 := by
  unfold ballClip
  split
  · assumption
  · rename_i h
    have hp : 0 < sqDist x c := lt_of_le_of_lt (sq_nonneg r) (lt_of_not_ge h)
    simp only [sqDist, add_sub_cancel_left, mul_pow, ← mul_sum, div_pow]
    change r^2 / (√(sqDist x c))^2 * sqDist x c ≤ _
    rw [Real.sq_sqrt hp.le, div_mul_cancel₀ _ hp.ne']

def vecMean (x : Data m (Vec d)) (i : ι) : Vec d :=
  fun j => localMean (fun a b => x a b j) i

def vecQuery (w r : ι → ℝ) (c : ι → Vec d) (x : Data m (Vec d)) : Vec d :=
  fun j => ∑ i, w i * ballClip (c i) (r i) (vecMean x i) j

theorem vecSensitivity {w r : ι → ℝ} (c : ι → Vec d)
    {B : ℝ} (hb : ∀ i, (w i * r i)^2 ≤ B^2)
    (x y : Data m (Vec d)) (h : Replace x y) :
    sqDist (vecQuery w r c x) (vecQuery w r c y) ≤ (2*B)^2 := by
  obtain ⟨i,hi⟩ := h
  let z (u : Data m (Vec d)) := ballClip (c i) (r i) (vecMean u i)
  have he (j : Fin d) : vecQuery w r c x j - vecQuery w r c y j =
      w i * (z x j - z y j) := by
    unfold vecQuery
    rw [← sum_sub_distrib, sum_eq_single i, mul_sub]
    · intro k _ hk
      have heq : vecMean x k = vecMean y k := by
        funext a
        unfold vecMean localMean
        dsimp only; rw [hi k hk]
      rw [heq, sub_self]
    · simp
  unfold sqDist
  simp_rw [he, mul_pow, ← mul_sum]
  have hxy : sqDist (z x) (z y) ≤ 2 * sqDist (z x) (c i) + 2 * sqDist (z y) (c i) := by
    unfold sqDist
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun j _ => by nlinarith [sq_nonneg (z x j + z y j - 2*c i j)]
  have hu (u : Data m (Vec d)) : sqDist (z u) (c i) ≤ (r i)^2 := ballClip_bound _ _ _
  have hx : sqDist (z x) (z y) ≤ 4 * (r i)^2 := by linarith [hu x, hu y]
  refine (mul_le_mul_of_nonneg_left hx (sq_nonneg (w i))).trans ?_
  nlinarith [hb i]

def vecEstimate (m : ι → ℕ) (s C : ℝ) (c : ι → Vec d) (v : ℝ≥0) :=
  gaussianVecMech (vecQuery (m := m) (weights (roots m) s) (fun i => C / roots m i) c) v

theorem vecWaterPrivacy [Nonempty ι] (hm : ∀ i, 0 < m i) {s C : ℝ}
    (hs : 0 < s) (hC : 0 < C) (c : ι → Vec d) {v : ℝ≥0} (hv : v ≠ 0) :
    ProbZCDP (vecEstimate m s C c v) Replace
      ((2 * (s / mass (roots m) s * C))^2 / (2 * (v : ℝ))) := by
  have ha (i : ι) : 0 < roots m i := Real.sqrt_pos.mpr (by exact_mod_cast hm i)
  have he := mass_pos ha hs
  have hv' : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  refine gaussianVecMech_probZCDP (Δ₂ := 2 * (s / mass (roots m) s * C))
    (by positivity) (by positivity) (vecSensitivity c ?_) hv (by apply le_of_eq; field_simp)
  intro i
  have hi := ha i
  rw [show weights (roots m) s i * (C / roots m i) =
    scaled (roots m) s i * C by unfold weights; field_simp]
  exact pow_le_pow_left₀ (mul_nonneg (div_nonneg (le_min hi.le hs.le) he.le) hC.le)
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (min_le_right _ _) he.le) hC.le) _

variable [DecidableEq ι]

theorem columnMoment {A : Type} [Fintype A] (p : Fin d → A → ℝ)
    (hp : ∀ j, ∑ a, p j a = 1) (j : Fin d) (f : A → ℝ) :
    (∑ x : Fin d → A, (∏ k, p k (x k)) * f (x j)) = ∑ a, p j a * f a := by
  let g (k : Fin d) (a : A) := p k a * (if k = j then f a else 1)
  have he (x : Fin d → A) : (∏ k, g k (x k)) = (∏ k, p k (x k)) * f (x j) := by
    unfold g; rw [prod_mul_distrib]; simp
  simp_rw [← he]
  rw [← Fintype.prod_sum (κ := fun _ : Fin d => A) g, prod_eq_single j]
  · simp [g]
  · intro k _ hk
    simp [g, hk, hp]
  · simp

def vecData (x : Fin d → Sample m) : Data m (Vec d) := fun i a j => dataOf (x j) i a

def vecMSE (K : Data m (Vec d) → Measure (Vec d)) (t : Vec d) :=
  ∑ x : Fin d → Sample m, (∏ k, prob (t k) (x k)) *
    ∑ j, ∫ y, (y j - t j)^2 ∂K (vecData x)

theorem vecFisher (m : ι → ℕ) {t : Vec d} (ht : ∀ j, |t j| < 1) :
    (∑ x : Fin d → Sample m, (∏ k, prob (t k) (x k)) *
      ∑ j, (∑ i, (1 / (1 - (t j)^2)) * (signValue (x j i) - t j))^2) =
      ∑ j, (∑ i, (m i : ℝ)) / (1-(t j)^2) := by
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  exact (columnMoment (fun k => prob (t k)) (fun k => sampleNorm (ht k).le m) j
    (fun z => (∑ i, (1 / (1 - (t j)^2)) * (signValue (z i) - t j))^2)).trans
      (binaryFisher m (ht j))

end Vectors


section VectorRisk
open EuclideanClustering.Gaussian
variable [DecidableEq ι] {d : ℕ} {m : ι → ℕ}

theorem vecProfileUpper [Nonempty ι] (hm : ∀ i, 0 < m i) {s C L : ℝ} {t : Vec d}
    (hC : ∀ i, roots m i ≤ C) (hball : ∀ i, (d : ℝ) ≤ (C / roots m i)^2)
    (hs : 0 < s) (hr : Root (roots m) L s) (ht : ∀ j, |t j| ≤ 1) {v : ℝ≥0}
    (hv : (v : ℝ) = L * (s / mass (roots m) s)^2) :
    vecMSE (vecEstimate m s C (fun _ => 0) v) t ≤ d / mass (roots m) s := by
  let w := weights (roots m) s
  let r := fun i => C / roots m i
  have he (x : Fin d → Sample m) (j : Fin d) :
      vecQuery w r (fun _ => 0) (vecData x) j =
      clipped w (fun _ => 0) r (dataOf (x j)) := by
    refine sum_congr rfl fun i _ => ?_
    have hb : sqDist (vecMean (vecData x) i) 0 ≤ (r i)^2 := by
      refine le_trans (b := ∑ _ : Fin d, (1:ℝ)) (sum_le_sum fun k _ => ?_) ?_
      · simp only [Pi.zero_apply, sub_zero]
        simpa [vecMean, vecData] using pow_le_pow_left₀ (abs_nonneg _) (sampleMeanBound hm (x k) i) 2
      · simpa [r] using hball i
    have hh : 1 ≤ r i := (one_le_div (Real.sqrt_pos.mpr
      (show 0 < (m i : ℝ) by exact_mod_cast hm i))).mpr (hC i)
    have h := abs_le.mp (sampleMeanBound hm (x j) i)
    rw [ballClip, ite_eq_left hb, clip, min_eq_right (by linarith), max_eq_right (by linarith)]
    rfl
  have hi (x : Fin d → Sample m) (j : Fin d) :
      (∫ y, (y j - t j)^2 ∂vecEstimate m s C (fun _ => 0) v (vecData x)) =
      ∫ y, (y - t j)^2 ∂estimate m s C (fun _ => 0) v (dataOf (x j)) := by
    have hp := measurePreserving_eval
      (fun k => gaussianReal (vecQuery w r (fun _ => 0) (vecData x) k) v) j
    rw [he x j] at hp
    exact (integral_map hp.measurable.aemeasurable
      (show Measurable (fun y : ℝ => (y - t j)^2) by fun_prop).aestronglyMeasurable).symm.trans
      (by unfold vecEstimate gaussianVecMech; rw [hp.map_eq]; rfl)
  unfold vecMSE
  simp_rw [hi, mul_sum]
  rw [sum_comm]
  refine le_trans (b := ∑ _ : Fin d, 1 / mass (roots m) s) (sum_le_sum fun j _ => ?_)
    (by simp [div_eq_mul_inv])
  rw [columnMoment (fun k => prob (t k)) (fun k => sampleNorm (ht k) m) j
    (fun z => ∫ y, (y - t j)^2 ∂estimate m s C (fun _ => 0) v (dataOf z))]
  exact profileUpper hm hC hs hr (ht j) hv

variable {M : Data m (Vec d) → Measure (Vec d)} {ε δ : ℝ}

/-- Hold the other sample columns fixed and read one output coordinate. -/
def columnKernel (M : Data m (Vec d) → Measure (Vec d)) (j : Fin d)
    (z : Data m (Vec d)) (x : Data m Bool) :=
  (M (fun i a => Function.update (z i a) j (signValue (x i a)))).map (Function.eval j)

omit [Fintype ι] [DecidableEq ι] in
theorem columnPrivacy (hp : ProbApproxDP M Replace ε δ) (j : Fin d)
    (z : Data m (Vec d)) : ProbApproxDP (columnKernel M j z) Replace ε δ := by
  let e (x : Data m Bool) : Data m (Vec d) :=
    fun i a => Function.update (z i a) j (signValue (x i a))
  refine ⟨fun x => ?_, hp.2.1, hp.2.2.1, fun x y h => ?_⟩
  · let := hp.1 (e x)
    change IsProbabilityMeasure ((M (e x)).map (Function.eval j))
    exact ⟨by rw [Measure.map_apply (measurable_pi_apply j) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  · obtain ⟨i,hi⟩ := h
    exact hp.2.2.2.postprocess_map (measurable_pi_apply j) (e x) (e y)
      ⟨i,fun k hk => by simp [e, hi k hk]⟩

theorem vecTailLower (hp : ProbApproxDP M Replace ε δ) (H : Finset ι) {L s : ℝ}
    (hs : 0 < s) (hr : Root (roots (tailM m H)) L s)
    (hL : (Real.exp ε - 1 + δ)^2 * L ≤ 1) (hd : groupDelta H.card ε δ ≤ 1/8)
    (j : Fin d) (z : Data m (Vec d)) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      1 / (48 * max 1 (√(2 * mass (roots (tailM m H)) s))) ≤
        2 * Real.exp (H.card * ε) *
          max (risk (columnKernel M j z) t) (risk (columnKernel M j z) (-t)) :=
  tailLower (columnPrivacy hp j z) H hs hr hL hd

omit [Fintype ι] [DecidableEq ι] in
theorem cubePacking (hp : ProbApproxDP M Replace ε δ) (H : Finset ι)
    (base : Data m (Vec d)) (x : (Fin d → Bool) → Data m (Vec d))
    (h : ∀ b i, i ∉ H → x b i = base i) {β : ℝ}
    (ha : ∀ b, ENNReal.ofReal (1 - β) ≤ M (x b) {y | ∀ j, |y j - signValue (b j)| < 1}) :
    (2:ℝ)^d * (1 - β - groupDelta H.card ε δ) ≤ Real.exp (H.card * ε) := by
  have he (b : Fin d → Bool) : MeasurableSet {y : Vec d | ∀ j, |y j - signValue (b j)| < 1} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun _ => measurableSet_lt (by fun_prop) (by fun_prop)
  have hd : Pairwise fun b c : Fin d → Bool =>
      Disjoint {y : Vec d | ∀ j, |y j - signValue (b j)| < 1}
        {y : Vec d | ∀ j, |y j - signValue (c j)| < 1} := by
    intro b c hbc
    refine Set.disjoint_left.mpr fun y hb hc => hbc (funext fun j => ?_)
    have h₁ := abs_lt.mp (hb j)
    have h₂ := abs_lt.mp (hc j)
    revert h₁ h₂
    cases b j <;> cases c j <;> norm_num [signValue] <;> intros <;> linarith
  simpa [Fintype.card_fun, groupDelta] using profilePacking hp H base x h _ he hd ha

end VectorRisk

-- Finite Fubini, adapted from Paper08_TurnstileCountDistinct.
private lemma integrateProduct : ∀ {n : ℕ} {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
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
    rw [hprod, integrateProduct (fun j => μ (Fin.succAbove 0 j))
        (fun j => f (Fin.succAbove 0 j)) (fun j => hf (Fin.succAbove 0 j)),
        Fin.prod_univ_succ]
    simp only [Fin.succAbove_zero]
    rfl


section Paths
variable {d n : ℕ} {H : Type} [MeasurableSpace H]

abbrev Path (d n : ℕ) := Fin n → Vec d

def expo (x : ℝ) := ENNReal.ofReal (Real.exp x)

theorem expo_add (x y : ℝ) : expo (x+y) = expo x * expo y := by
  rw [expo, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]; rfl

theorem expo_mono {x y : ℝ} (h : x ≤ y) : expo x ≤ expo y :=
  ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr h)

def gPDF (v : ℝ≥0) (a z : Vec d) := ∏ j, gaussianPDF (a j) v (z j)

theorem gPDF_norm {v : ℝ≥0} (hv : v ≠ 0) (a : Vec d) :
    ∫⁻ z, gPDF v a z = 1 := by
  unfold gPDF
  change (∫⁻ z : Vec d, ∏ j, gaussianPDF (a j) v (z j) ∂Measure.pi (fun _ => volume)) = 1
  rw [integrateProduct (fun _ : Fin d => (volume : Measure ℝ))
    (fun j => gaussianPDF (a j) v) (fun _ => measurable_gaussianPDF _ _)]
  exact prod_eq_one fun _ _ => lintegral_gaussianPDF_eq_one _ hv

def pathPDF (v : ℝ≥0) (q : H → Vec d) (step : H → Vec d → H) :
    (n : ℕ) → H → Path d n → ℝ≥0∞
  | 0, _, _ => 1
  | n+1, h, z => gPDF v (q h) (z 0) *
      pathPDF v q step n (step h (z 0)) (fun j => z j.succ)

variable {v : ℝ≥0} {q p : H → Vec d} {step : H → Vec d → H}

theorem measurablePath (hq : Measurable q) (hs : Measurable (Function.uncurry step))
    (n : ℕ) : Measurable (Function.uncurry (pathPDF v q step n)) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    refine Measurable.mul ?_ (ih.comp (Measurable.prodMk
      (hs.comp (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd)))
      (measurable_pi_iff.mpr fun j => (measurable_pi_apply j.succ).comp measurable_snd)))
    exact Finset.measurable_prod univ fun j _ =>
      measurable_uncurry_gaussianPDF.comp (((measurable_pi_apply j).comp
        (hq.comp measurable_fst)).prodMk (measurable_const.prodMk
        ((measurable_pi_apply j).comp ((measurable_pi_apply 0).comp measurable_snd))))

theorem splitPath {f : Path d (n+1) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z) = ∫⁻ a : Vec d, ∫⁻ z : Path d n,
      f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Vec d) 0).symm (a,z)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Vec d) 0
  have hp := (measurePreserving_piFinSuccAbove
    (fun _ : Fin (n+1) => (volume : Measure (Vec d))) 0).symm
  exact (congrArg (fun μ => ∫⁻ z, f z ∂μ) hp.map_eq.symm).trans
    ((lintegral_map hf e.symm.measurable).trans
      (lintegral_prod _ (hf.comp e.symm.measurable).aemeasurable))

theorem pathNorm (hv : v ≠ 0) (hq : Measurable q) (hs : Measurable (Function.uncurry step))
    (n : ℕ) (h : H) : ∫⁻ z, pathPDF v q step n h z = 1 := by
  induction n generalizing h with
  | zero =>
    simp only [pathPDF, lintegral_const, one_mul]
    exact (Measure.pi_univ (fun _ : Fin 0 => (volume : Measure (Vec d)))).trans (by simp)
  | succ n ih =>
    have hm : Measurable (pathPDF v q step (n+1) h) :=
      (measurablePath hq hs _).comp measurable_prodMk_left
    rw [splitPath hm, ← gPDF_norm hv (q h)]
    refine lintegral_congr fun a => ?_
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Vec d) 0
    have he (z : Path d n) : pathPDF v q step (n+1) h (e.symm (a,z)) =
        gPDF v (q h) a * pathPDF v q step n (step h a) z := by
      have hh : e (e.symm (a,z)) = (a,z) := e.apply_symm_apply _
      have h0 : e.symm (a,z) 0 = a := congrArg Prod.fst hh
      have ht : (fun j : Fin n => e.symm (a,z) j.succ) = z := by
        funext j
        rw [← Fin.succAbove_zero]
        exact congrFun (congrArg Prod.snd hh) j
      rw [pathPDF, h0, ht]
    change (∫⁻ z : Path d n, pathPDF v q step (n+1) h (e.symm (a,z))) = _
    simp_rw [he]
    rw [lintegral_const_mul _ (show Measurable (pathPDF v q step n (step h a)) from
      (measurablePath hq hs _).comp measurable_prodMk_left), ih, mul_one]

end Paths


section Stopping
variable {d n : ℕ} {H : Type} [MeasurableSpace H]

theorem gPDF_form (v : ℝ≥0) (a z : Vec d) :
    gPDF v a z = (ENNReal.ofReal (√(2 * Real.pi * v))⁻¹)^d *
      expo (-sqDist z a / (2*v)) := by
  unfold gPDF gaussianPDF gaussianPDFReal
  simp_rw [ENNReal.ofReal_mul (show 0 ≤ (√(2 * Real.pi * v))⁻¹ by positivity)]
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  congr 1
  unfold sqDist
  rw [← sum_neg_distrib, sum_div]
  let f := fun j => -(z j - a j)^2 / (2*(v:ℝ))
  change (∏ j, expo (f j)) = expo (∑ j, f j)
  induction (univ : Finset (Fin d)) using Finset.induction_on with
  | empty => simp [expo]
  | @insert i s hi ih => rw [prod_insert hi, sum_insert hi, expo_add, ih]

def increment (v : ℝ≥0) (a b z : Vec d) : ℝ :=
  (sqDist z b - sqDist z a) / (2*v)

def tilt (a b : Vec d) (l : ℝ) : Vec d := fun j => a j + l * (a j - b j)

theorem shiftPDF (v : ℝ≥0) (a b z : Vec d) :
    gPDF v a z = expo (increment v a b z) * gPDF v b z := by
  rw [gPDF_form, gPDF_form, mul_left_comm, ← expo_add]
  congr 2
  unfold increment
  ring

theorem tiltPDF (v : ℝ≥0) (a b z : Vec d) (l : ℝ) :
    gPDF v a z * expo (l * increment v a b z) =
    expo (l*(l+1)*sqDist a b / (2*v)) * gPDF v (tilt a b l) z := by
  have he : sqDist z (tilt a b l) =
      (1+l) * sqDist z a - l * sqDist z b + l*(l+1)*sqDist a b := by
    unfold sqDist tilt
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [gPDF_form, gPDF_form, he, mul_assoc, mul_left_comm (expo _), ← expo_add, ← expo_add]
  congr 2
  unfold increment
  ring

variable (q p : H → Vec d) (step : H → Vec d → H)
def tiltedQuery (A l : ℝ) (u : H × ℝ) :=
  if A ≤ u.2 then q u.1 else tilt (q u.1) (p u.1) l

def stoppedStep (v : ℝ≥0) (A : ℝ) (u : H × ℝ) (z : Vec d) : H × ℝ :=
  (step u.1 z, if A ≤ u.2 then u.2 else u.2 + increment v (q u.1) (p u.1) z)

def crosses (v : ℝ≥0) (A : ℝ) : (n : ℕ) → H → ℝ → Path d n → Prop
  | 0, _, y, _ => A ≤ y
  | n+1, h, y, z => A ≤ y ∨ crosses v A n (step h (z 0))
      (y + increment v (q h) (p h) (z 0)) (fun j => z j.succ)

end Stopping

section PathBound
variable {d n : ℕ} {H : Type}
variable {v : ℝ≥0} {q p : H → Vec d} {step : H → Vec d → H}
    {A D l : ℝ}

theorem belowBarrier (n : ℕ) (h : H) (y : ℝ) (z : Path d n)
    (hc : ¬ crosses q p step v A n h y z) :
    expo y * pathPDF v q step n h z ≤ expo A * pathPDF v p step n h z := by
  induction n generalizing h y with
  | zero =>
    simp only [crosses, not_le] at hc
    simpa [pathPDF] using expo_mono hc.le
  | succ n ih =>
    rw [crosses, not_or] at hc
    rw [pathPDF, pathPDF, shiftPDF v (q h) (p h), mul_assoc,
      mul_left_comm (expo (increment _ _ _ _)), mul_left_comm (expo y),
      mul_left_comm (expo A), ← mul_assoc (expo y), ← expo_add]
    exact mul_le_mul_right (ih _ _ _ hc.2) _

/-- Stopped change of measure. Past the first crossing the tilted experiment
uses the original query again, so later releases cannot erase the crossing. -/
theorem crossingDensity (hl : 0 < l) (hd : ∀ h, sqDist (q h) (p h) ≤ D^2)
    (n : ℕ) (h : H) (y : ℝ) (z : Path d n) (hc : crosses q p step v A n h y z) :
    pathPDF v q step n h z ≤ expo (l*(y-A) + n * charge v D l) *
      pathPDF v (tiltedQuery q p A l) (stoppedStep q p step v A) n (h,y) z := by
  induction n generalizing h y with
  | zero =>
    simp only [crosses] at hc
    simp only [pathPDF, Nat.cast_zero, zero_mul, add_zero, mul_one, expo]
    exact ENNReal.one_le_ofReal.mpr (Real.one_le_exp (mul_nonneg hl.le (sub_nonneg.mpr hc)))
  | succ n ih =>
    let z' : Path d n := fun j => z j.succ
    let a := z 0
    let h' := step h a
    let C := charge v D l
    let b := if A ≤ y then y else y + increment v (q h) (p h) a
    have hc' : crosses q p step v A n h' b z' := by
      unfold b
      split
      · rename_i hy
        cases n <;> simp [crosses, hy]
      · rw [crosses] at hc
        exact hc.resolve_left ‹_›
    have hi := ih h' b z' hc'
    have hstep : gPDF v (q h) a * expo (l*(b-A) + n*C) ≤
        expo (l*(y-A) + (↑(n+1):ℝ)*C) * gPDF v (tiltedQuery q p A l (h,y)) a := by
      unfold b tiltedQuery
      dsimp only
      split
      · rw [mul_comm]
        apply mul_le_mul_left (expo_mono _) _
        have hC : 0 ≤ C := by unfold C charge; positivity
        push_cast
        linarith
      · rw [show l*(y + increment v (q h) (p h) a - A) + n*C =
            l*increment v (q h) (p h) a + (l*(y-A) + n*C) by ring,
          expo_add, ← mul_assoc, tiltPDF, mul_right_comm, ← expo_add]
        apply mul_le_mul_left (expo_mono _) _
        have hle : l*(l+1)*sqDist (q h) (p h)/(2*v) ≤ C :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hd h) (by positivity))
            (by positivity)
        push_cast
        linarith
    rw [pathPDF, pathPDF]
    refine le_trans (mul_le_mul_right hi (gPDF v (q h) a)) ?_
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_left hstep _

end PathBound

section TagLaw
variable {N : ℕ}

def misses (N k : ℕ) := univ.filter (fun i : Fin N => i.val < k)
def hits (N k : ℕ) := univ.filter (fun i : Fin N => i.val = k)

theorem haltPartition (q : Fin N → ℝ) (z : Tape (Fin N)) :
    (∑ k : Fin (N+1), (tagSet q (misses N k.val) (hits N k.val)).indicator
      (fun _ => (1:ℝ≥0∞)) z) = 1 := by
  let pass (k : ℕ) := ∀ i ∈ misses N k, q i + z.2 i < 1/128 + z.1
  let hit (k : ℕ) := ∀ i ∈ hits N k, 1/128 + z.1 ≤ q i + z.2 i
  classical
  have he (k : ℕ) (hk : k < N) : pass (k+1) ↔ pass k ∧ ¬ hit k := by
    have hh : hit k ↔ 1/128 + z.1 ≤ q ⟨k,hk⟩ + z.2 ⟨k,hk⟩ := by
      refine ⟨fun h => h _ (by simp [hits]), fun h i hi => ?_⟩
      have : i = ⟨k,hk⟩ := Fin.ext (by simpa [hits] using hi)
      rwa [this]
    rw [hh, not_le]
    simp only [pass, misses, mem_filter, mem_univ, true_and]
    constructor
    · exact fun h => ⟨fun i hi => h i (by omega), h _ (by simp)⟩
    · rintro ⟨h,hk'⟩ i hi
      by_cases hi' : i.val < k
      · exact h i hi'
      · rwa [show i = ⟨k,hk⟩ from Fin.ext (by simp; omega)]
  have hs (k : ℕ) (hk : k ≤ N) :
      (∑ i ∈ range k, if pass i ∧ hit i then (1:ℝ≥0∞) else 0) +
        (if pass k then 1 else 0) = 1 := by
    induction k with
    | zero => simp [pass, misses]
    | succ k ih =>
      rw [sum_range_succ, add_assoc]
      refine Eq.trans ?_ (ih (by omega))
      congr 1
      by_cases hp : pass k <;> by_cases hh : hit k <;> simp [he k hk, hp, hh]
  have hl : hit N := by intro i hi; simp [hits, i.isLt.ne] at hi
  rw [Fin.sum_univ_castSucc]
  have hsum : ∀ i : Fin (N+1),
      (tagSet q (misses N i.val) (hits N i.val)).indicator (fun _ => (1:ℝ≥0∞)) z =
      if pass i.val ∧ hit i.val then 1 else 0 := by
    intro i
    rw [Set.indicator]
    exact if_congr Iff.rfl rfl rfl
  simp_rw [hsum]
  simp only [Fin.val_castSucc, Fin.val_last, hl, and_true]
  rw [Fin.sum_univ_eq_sum_range (fun i => if pass i ∧ hit i then (1:ℝ≥0∞) else 0)]
  exact hs N le_rfl

theorem laplaceIntegral {a : ℝ} (ha : 0 < a) :
    (∫⁻ x : ℝ, expo (-a * |x|)) = ENNReal.ofReal (2/a) := by
  have hi : (∫⁻ x : ℝ in Set.Ioi 0, expo (-a * |x|)) = ENNReal.ofReal (1/a) := by
    have hm : IntegrableOn (fun x : ℝ => Real.exp (-a * x)) (Set.Ioi 0) :=
      integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0
    rw [show 1/a = ∫ x : ℝ in Set.Ioi 0, Real.exp (-a*x) by
      rw [integral_exp_mul_Ioi (neg_neg_of_pos ha)]; simp,
      ofReal_integral_eq_lintegral_ofReal hm (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    exact setLIntegral_congr_fun measurableSet_Ioi fun x hx => by rw [abs_of_pos hx]; rfl
  have hn : (∫⁻ x : ℝ in Set.Iic 0, expo (-a * |x|)) = ENNReal.ofReal (1/a) := by
    rw [← lintegral_indicator measurableSet_Iic, ← lintegral_neg_eq_self]
    rw [← hi, ← lintegral_indicator measurableSet_Ioi]
    apply lintegral_congr_ae
    filter_upwards [show ∀ᵐ x : ℝ, x ≠ 0 from (ae_iff.mpr (by simp))] with x hx
    simp [Set.indicator, abs_neg, le_iff_lt_or_eq, hx]
  rw [← lintegral_add_compl _ measurableSet_Ioi, Set.compl_Ioi, hi, hn,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

def tapeNorm (N : ℕ) (a : ℝ) := ENNReal.ofReal (2/(2*a)) * ENNReal.ofReal (2/a)^N

theorem tapeIntegral {ε Δ : ℝ} (he : 0 < ε) (hd : 0 < Δ) (N : ℕ) :
    (∫⁻ z : Tape (Fin N), tapeDensity ε Δ z) = tapeNorm N (ε/(16*Δ)) := by
  let a := ε/(16*Δ)
  have ha : 0 < a := by unfold a; positivity
  have heq : tapeDensity (ι := Fin N) ε Δ = fun z =>
      expo (-(2*a)*|z.1|) * ∏ i, expo (-a*|z.2 i|) := by
    funext z
    have hsum (s : Finset (Fin N)) :
        (∏ i ∈ s, expo (-a*|z.2 i|)) = expo (-a * ∑ i ∈ s, |z.2 i|) := by
      induction s using Finset.induction_on with
      | empty => simp [expo]
      | @insert i s hi ih => rw [prod_insert hi, sum_insert hi, mul_add, expo_add, ih]
    rw [hsum, ← expo_add]
    change expo (-a * _) = _
    congr 1
    ring
  rw [heq]
  change (∫⁻ z : Tape (Fin N), expo (-(2*a)*|z.1|) * ∏ i, expo (-a*|z.2 i|)
    ∂(volume : Measure ℝ).prod (Measure.pi (fun _ => volume))) = _
  rw [lintegral_prod_mul (f := fun x => expo (-(2*a)*|x|))
    (g := fun z : Vec N => ∏ i, expo (-a*|z i|))
    (by apply Measurable.aemeasurable; unfold expo; fun_prop) (by apply Measurable.aemeasurable; unfold expo; fun_prop),
    integrateProduct (fun _ : Fin N => (volume : Measure ℝ)) (fun _ x => expo (-a*|x|))
      (by intros; unfold expo; fun_prop), laplaceIntegral (by positivity : 0 < 2*a)]
  simp only [laplaceIntegral ha, prod_const, card_univ, Fintype.card_fin]; rfl

end TagLaw

section TagProbability
variable {N : ℕ} {ε Δ : ℝ}

def svtProb (ε Δ : ℝ) (q : Fin N → ℝ) (k : Fin (N+1)) :=
  tagMass ε Δ q (misses N k.val) (hits N k.val) / tapeNorm N (ε/(16*Δ))

theorem svtTotal (he : 0 < ε) (hd : 0 < Δ) (q : Fin N → ℝ) :
    ∑ k, svtProb ε Δ q k = 1 := by
  let a := ε/(16*Δ)
  have ha : 0 < a := by unfold a; positivity
  have hn : tapeNorm N a ≠ 0 := by unfold tapeNorm; positivity
  have hf : tapeNorm N a ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  unfold svtProb tagMass
  rw [← ENNReal.sum_div, ← lintegral_finsetSum _ (fun k _ =>
    (show Measurable (tapeDensity (ι := Fin N) ε Δ) by unfold tapeDensity; fun_prop).indicator
    (measurableTag _ _ _))]
  refine Eq.trans ?_ (ENNReal.div_self hn hf)
  congr 1
  rw [← tapeIntegral he hd N]
  refine lintegral_congr fun z => ?_
  conv_rhs => rw [← one_mul (tapeDensity ε Δ z), ← haltPartition q z, sum_mul]
  refine sum_congr rfl fun k _ => ?_
  simp only [Set.indicator]
  split <;> simp

theorem svtDominated (he : 0 < ε) (hd : 0 < Δ) {q p : Fin N → ℝ}
    (h : ∀ i, |q i - p i| ≤ Δ) (k : Fin (N+1)) :
    svtProb ε Δ q k ≤ expo (ε/4) * svtProb ε Δ p k := by
  have hdis : Disjoint (misses N k.val) (hits N k.val) := by
    simp only [disjoint_left, misses, hits, mem_filter, mem_univ, true_and]
    exact fun _ hi => hi.ne
  have hcard : (hits N k.val).card ≤ 1 := by
    simp only [card_le_one, hits, mem_filter, mem_univ, true_and]
    exact fun _ hi _ hj => Fin.ext (hi.trans hj.symm)
  unfold svtProb
  rw [← mul_div_assoc]
  exact ENNReal.div_le_div_right (svtRatio _ _ hdis hcard he.le hd h) _

theorem measurableTagMass {X : Type} [MeasurableSpace X] {q : X → Fin N → ℝ}
    (hq : Measurable q) (m k : Finset (Fin N)) :
    Measurable (fun x => tagMass ε Δ (q x) m k) := by
  let S : Set (X × Tape (Fin N)) := {u | u.2 ∈ tagSet (q u.1) m k}
  have hs : MeasurableSet S := by
    have hh : S = (fun u : X × Tape (Fin N) =>
        (u.2.1, q u.1 + u.2.2)) ⁻¹' tagSet 0 m k := by
      ext u
      simp [S, tagSet]
    rw [hh]
    exact (measurableTag _ _ _).preimage (by fun_prop)
  have ht : Measurable (fun u : X × Tape (Fin N) => tapeDensity ε Δ u.2) := by
    unfold tapeDensity
    fun_prop
  have he : (fun x => tagMass ε Δ (q x) m k) =
      fun x => ∫⁻ z : Tape (Fin N), S.indicator (fun u => tapeDensity ε Δ u.2) (x,z) := by
    funext x
    refine lintegral_congr fun z => ?_
    classical
    simp only [Set.indicator]
    exact if_congr Iff.rfl rfl rfl
  rw [he]
  exact (ht.indicator hs).lintegral_prod_right'

theorem measurableSVT {X : Type} [MeasurableSpace X] {q : X → Fin N → ℝ}
    (hq : Measurable q) (i : Fin (N+1)) :
    Measurable (fun x => svtProb ε Δ (q x) i) := by
  unfold svtProb
  apply Measurable.div _ measurable_const
  exact measurableTagMass hq _ _

end TagProbability

section Joint
variable {d n N : ℕ} {H X : Type} [MeasurableSpace H]

abbrev Full (d n N : ℕ) := Path d n × Fin (N+1)

def reference (d n N : ℕ) : Measure (Full d n N) := volume.prod Measure.count

def joint (ε Δ : ℝ) (v : ℝ≥0) (q : H → Vec d) (step : H → Vec d → H)
    (h : H) (r : Path d n → Vec N) (u : Full d n N) :=
  pathPDF v q step n h u.1 * svtProb ε Δ (r u.1) u.2

variable {ε Δ A D l : ℝ} {v : ℝ≥0} {q p : H → Vec d} {step : H → Vec d → H}
    {r s : Path d n → Vec N}

theorem measurableJoint (hq : Measurable q) (hs : Measurable (Function.uncurry step))
    (h : H) (hr : Measurable r) : Measurable (joint ε Δ v q step h r) :=
  measurable_from_prod_countable_left fun k =>
    (show Measurable (pathPDF v q step n h) from
      (measurablePath hq hs _).comp measurable_prodMk_left).mul (measurableSVT hr k)

theorem jointNorm (he : 0 < ε) (hd : 0 < Δ) (hv : v ≠ 0)
    (hq : Measurable q) (hs : Measurable (Function.uncurry step))
    (h : H) (hr : Measurable r) :
    ∫⁻ u, joint ε Δ v q step h r u ∂reference d n N = 1 := by
  unfold reference
  rw [lintegral_prod _ (measurableJoint hq hs h hr).aemeasurable, ← pathNorm hv hq hs n h]
  refine lintegral_congr fun z => ?_
  rw [lintegral_count, tsum_fintype]
  simp only [joint, ← mul_sum, svtTotal he hd, mul_one]

theorem stoppedPathVille (he : 0 < ε) (hd : 0 < Δ) (hv : v ≠ 0) (hl : 0 < l)
    (hq : Measurable q) (hp : Measurable p) (hs : Measurable (Function.uncurry step))
    (h : H) (hr : Measurable r) (hb : ∀ u, sqDist (q u) (p u) ≤ D^2)
    {E : Set (Full d n N)} (hE : MeasurableSet E)
    (hc : ∀ u ∈ E, crosses q p step v A n h 0 u.1) :
    (reference d n N).withDensity (joint ε Δ v q step h r) E ≤
      expo (l*(0-A) + n * charge v D l) := by
  have ht : Measurable (tiltedQuery q p A l) := by
    unfold tiltedQuery tilt
    exact Measurable.ite (measurableSet_le measurable_const measurable_snd)
      (hq.comp measurable_fst) (by fun_prop)
  have hu : Measurable (Function.uncurry (stoppedStep q p step v A)) := by
    refine Measurable.prodMk (hs.comp ((measurable_fst.comp measurable_fst).prodMk
      measurable_snd)) (Measurable.ite
        (measurableSet_le measurable_const (measurable_snd.comp measurable_fst))
          (measurable_snd.comp measurable_fst) ?_)
    unfold increment sqDist
    fun_prop
  let f := joint ε Δ v (tiltedQuery q p A l) (stoppedStep q p step v A) (h,0) r
  let C := expo (l*(0-A) + n * charge v D l)
  have hf : Measurable f := measurableJoint ht hu _ hr
  have hf1 : ∫⁻ u, f u ∂reference d n N = 1 := jointNorm he hd hv ht hu _ hr
  rw [withDensity_apply _ hE]
  refine le_trans (b := ∫⁻ u in E, C * f u ∂reference d n N)
    (setLIntegral_mono' hE fun u hmem => ?_) ?_
  · unfold joint
    unfold f joint
    rw [← mul_assoc]
    exact mul_le_mul_left (crossingDensity hl hb n h 0 u.1 (hc u hmem)) _
  · rw [lintegral_const_mul C hf]
    exact (mul_le_mul_right (setLIntegral_le_lintegral E f) C).trans
      (by rw [hf1, mul_one])

def experiment (ε Δ : ℝ) (v : ℝ≥0) (Q : X → H → Vec d) (step : H → Vec d → H)
    (h : H) (R : X → Path d n → Vec N) (x : X) :=
  (reference d n N).withDensity (joint ε Δ v (Q x) step h (R x))

theorem jointPrivacy {Adj : X → X → Prop} (he : 0 < ε) (hd : 0 < Δ) (hv : v ≠ 0)
    (hl : 0 < l) (ha : 0 ≤ A) {Q : X → H → Vec d} (hq : ∀ x, Measurable (Q x))
    (hs : Measurable (Function.uncurry step)) (h : H) {R : X → Path d n → Vec N}
    (hr : ∀ x, Measurable (R x))
    (hb : ∀ x y, Adj x y → ∀ u, sqDist (Q x u) (Q y u) ≤ D^2)
    (ht : ∀ x y, Adj x y → ∀ z i, |R x z i - R y z i| ≤ Δ) :
    ProbApproxDP (experiment ε Δ v Q step h R) Adj (A + ε/4)
      (Real.exp (l*(0-A) + n * charge v D l)) := by
  refine ⟨fun x => ⟨?_⟩, by positivity, (Real.exp_pos _).le, fun x y hxy => ?_⟩
  · rw [experiment, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact jointNorm he hd hv (hq x) hs h (hr x)
  let G : Set (Full d n N) := {u | pathPDF v (Q x) step n h u.1 ≤
    expo A * pathPDF v (Q y) step n h u.1}
  have hm (a : X) : Measurable (pathPDF v (Q a) step n h) :=
    (measurablePath (hq a) hs _).comp measurable_prodMk_left
  have hg : MeasurableSet G := measurableSet_le ((hm x).comp measurable_fst)
    (measurable_const.mul ((hm y).comp measurable_fst))
  rw [← zero_add (Real.exp _)]
  refine threeWay _ (measurableJoint (hq y) hs h (hr y)) MeasurableSet.univ hg le_rfl
    (Real.exp_pos _).le (by simp) ?_ ?_
  · refine stoppedPathVille he hd hv hl (hq x) (hq y) hs h (hr x) (hb x y hxy)
      (MeasurableSet.univ.diff hg) ?_
    intro u hu
    by_contra hn
    apply hu.2
    simpa [G, expo] using belowBarrier n h 0 u.1 hn
  · intro u hu
    change _ ≤ expo (A + ε/4) * _
    unfold joint
    rw [expo_add, mul_mul_mul_comm]
    exact mul_le_mul' hu.2 (svtDominated he hd (ht x y hxy u.1) u.2)

end Joint

section Smooth
variable {d J : ℕ}

def neighbors (U : Finset ι) (r : ℝ) (g : ι → Vec d) (i : ι) :=
  ∑ j ∈ U, if sqDist (g i) (g j) ≤ (2*r)^2 then (1:ℝ) else 0

def deficit (U : Finset ι) (r : ℝ) (g : ι → Vec d) :=
  1 - (∑ i ∈ U, neighbors U r g i) / (U.card : ℝ)^2

def smoothWeight (U : Finset ι) (r : ℝ) (g : ι → Vec d) (i : ι) :=
  min 1 (max 0 ((neighbors U r g i - U.card / 2) / (U.card / 4 : ℝ)))

def smoothCenter (U : Finset ι) (r : ℝ) (g : ι → Vec d) : Vec d :=
  let w := smoothWeight U r g
  let W := ∑ i ∈ U, w i
  if W = 0 then 0 else fun j => (∑ i ∈ U, w i * g i j) / W

def anchored (U : Fin J → Finset ι) (owner : ι → Fin J) (ρ : Fin J → ℝ)
    (w r : ι → ℝ) (g : ι → Vec d) : Vec d :=
  fun j => ∑ i, w i *
    ballClip (smoothCenter (U (owner i)) (ρ (owner i)) g) (3*r i) (g i) j

omit [Fintype ι] in
theorem deficitRange (U : Finset ι) (r : ℝ) (g : ι → Vec d) :
    0 ≤ deficit U r g ∧ deficit U r g ≤ 1 := by
  have hn : 0 ≤ ∑ i ∈ U, neighbors U r g i := by
    unfold neighbors
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num
  have hu : (∑ i ∈ U, neighbors U r g i) ≤ (U.card : ℝ)^2 := by
    refine le_trans (b := ∑ _ ∈ U, ∑ _ ∈ U, (1:ℝ))
      (sum_le_sum fun _ _ => sum_le_sum fun _ _ => by split <;> norm_num) ?_
    simp [sq]
  exact ⟨sub_nonneg.mpr (div_le_one_of_le₀ hu (sq_nonneg _)),
    sub_le_self _ (div_nonneg hn (sq_nonneg _))⟩

omit [Fintype ι] in
theorem centerRange (U : Finset ι) (r : ℝ) {g : ι → Vec d} {B : ℝ}
    (hb : 0 ≤ B) (hg : ∀ i j, |g i j| ≤ B) (j : Fin d) :
    |smoothCenter U r g j| ≤ B := by
  let w := smoothWeight U r g
  have hw (i : ι) : 0 ≤ w i := le_min zero_le_one (le_max_left _ _)
  unfold smoothCenter
  split
  · simpa using hb
  · rename_i h
    have hp : 0 < ∑ i ∈ U, w i :=
      lt_of_le_of_ne (sum_nonneg fun i _ => hw i) (Ne.symm h)
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, mul_sum]
    refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_of_nonneg (hw i), mul_comm B]
    exact mul_le_mul_of_nonneg_left (hg i j) (hw i)

theorem clipRange {x c : Vec d} {r B : ℝ} (hr : 0 ≤ r) (j : Fin d)
    (hx : |x j| ≤ B) (hc : |c j| ≤ B) : |ballClip c r x j| ≤ B := by
  unfold ballClip
  split
  · exact hx
  · rename_i h
    have ht : r < √(sqDist x c) := Real.lt_sqrt_of_sq_lt (lt_of_not_ge h)
    let t := r / √(sqDist x c)
    have ht0 : 0 ≤ t := by unfold t; positivity
    have ht1 : 0 ≤ 1-t := sub_nonneg.mpr (div_le_one_of_le₀ ht.le (Real.sqrt_nonneg _))
    dsimp only
    rw [show c j + r / √(sqDist x c) * (x j - c j) = (1-t)*c j + t*x j by unfold t; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ht0, abs_of_nonneg ht1]
    linarith [mul_le_mul_of_nonneg_left hx ht0, mul_le_mul_of_nonneg_left hc ht1]

theorem anchoredRange (U : Fin J → Finset ι) (owner : ι → Fin J) (ρ : Fin J → ℝ)
    {w r : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1) (hr : ∀ i, 0 ≤ r i)
    {g : ι → Vec d} {B : ℝ} (hb : 0 ≤ B) (hg : ∀ i j, |g i j| ≤ B) (j : Fin d) :
    |anchored U owner ρ w r g j| ≤ B := by
  unfold anchored
  refine le_trans (abs_sum_le_sum_abs _ _) (le_trans (b := ∑ i, w i * B)
    (sum_le_sum fun i _ => ?_) (by rw [← sum_mul, hn, one_mul]))
  rw [abs_mul, abs_of_nonneg (hw i)]
  exact mul_le_mul_of_nonneg_left (clipRange (mul_nonneg (by norm_num) (hr i)) j
    (hg i j) (centerRange _ _ hb hg j)) (hw i)

variable {H : Type} [MeasurableSpace H] {g : H → ι → Vec d}

omit [Fintype ι] in
theorem measurableNeighbors (hg : Measurable g) (U : Finset ι) (r : ℝ) (i : ι) :
    Measurable (fun h => neighbors U r (g h) i) := by
  unfold neighbors
  exact Finset.measurable_sum _ fun j _ =>
    Measurable.ite (measurableSet_le (by unfold sqDist; fun_prop) measurable_const)
      measurable_const measurable_const

omit [Fintype ι] in
theorem measurableCenter (hg : Measurable g) (U : Finset ι) (r : ℝ) :
    Measurable (fun h => smoothCenter U r (g h)) := by
  have hw (i : ι) : Measurable (fun h => smoothWeight U r (g h) i) := by
    have hm := measurableNeighbors hg U r i
    unfold smoothWeight
    fun_prop
  have hs : Measurable (fun h => ∑ i ∈ U, smoothWeight U r (g h) i) :=
    Finset.measurable_sum _ fun i _ => hw i
  unfold smoothCenter
  exact Measurable.ite (measurableSet_eq_fun hs measurable_const) measurable_const
    (measurable_pi_iff.mpr fun j => (Finset.measurable_sum _ fun i _ =>
      (hw i).mul (by fun_prop)).div hs)

theorem measurableAnchored (hg : Measurable g) (U : Fin J → Finset ι)
    (owner : ι → Fin J) (ρ : Fin J → ℝ) (w r : ι → ℝ) :
    Measurable (fun h => anchored U owner ρ w r (g h)) := by
  refine measurable_pi_iff.mpr fun j => Finset.measurable_sum _ fun i _ =>
    measurable_const.mul ((measurable_pi_apply j).comp ?_)
  have hc := measurableCenter hg (U (owner i)) (ρ (owner i))
  exact Measurable.ite (measurableSet_le (by unfold sqDist; fun_prop) measurable_const)
    ((measurable_pi_apply i).comp hg) (by unfold sqDist; fun_prop)

end Smooth

section AlgorithmThree
variable {d n J : ℕ} {H X : Type} [MeasurableSpace H]

def stateAt (step : H → Vec d → H) (h : H) (z : Path d n) : ℕ → H
  | 0 => h
  | k+1 => if hk : k < n then step (stateAt step h z k) (z ⟨k,hk⟩) else h

def monitor (U : Fin J → Finset ι) (ρ : Fin J → ℝ)
    (step : H → Vec d → H) (h : H) (g : X → H → ι → Vec d)
    (x : X) (z : Path d n) (i : Fin (n*J)) :=
  let t : Fin n × Fin J := finProdFinEquiv.symm i
  deficit (U t.2) (ρ t.2) (g x (stateAt step h z t.1.val))

/-- The first hit has index k (zero based). k = nJ means completion.
Replace unreleased vectors by public zeros, retaining the exact halt tag. -/
def prefixOnly (J : ℕ) (u : Full d n (n*J)) : Full d n (n*J) :=
  (fun t => if (t.val+1)*J ≤ u.2.val then u.1 t else 0, u.2)

theorem measurablePrefix (J : ℕ) : Measurable (prefixOnly (d := d) (n := n) J) := by
  refine Measurable.prodMk (measurable_pi_iff.mpr fun t =>
    Measurable.ite ?_ ((measurable_pi_apply t).comp measurable_fst) measurable_const)
    measurable_snd
  exact measurable_snd (Set.to_countable {k : Fin (n*J+1) | (t.val+1)*J ≤ k.val}).measurableSet

def algorithmThree (n : ℕ) (ε Δ : ℝ) (v : ℝ≥0)
    (U : Fin J → Finset ι) (owner : ι → Fin J) (ρ : Fin J → ℝ) (w r : ι → ℝ)
    (step : H → Vec d → H) (h : H) (g : X → H → ι → Vec d) (x : X) :=
  (experiment ε Δ v (fun a b => anchored U owner ρ w r (g a b)) step h
    (monitor (n := n) U ρ step h g) x).map (prefixOnly J)

omit [Fintype ι] in
theorem measurableMonitor {step : H → Vec d → H} (hs : Measurable (Function.uncurry step))
    (h : H) (U : Fin J → Finset ι) (ρ : Fin J → ℝ) {g : X → H → ι → Vec d}
    (hg : ∀ x, Measurable (g x)) (x : X) : Measurable (monitor (n := n) U ρ step h g x) := by
  have hm (k : ℕ) : Measurable (fun z : Path d n => stateAt step h z k) := by
    induction k with
    | zero => exact measurable_const
    | succ k ih =>
      by_cases hk : k < n
      · simp only [stateAt, dite_eq_left hk]
        exact hs.comp (ih.prodMk (measurable_pi_apply _))
      · simp only [stateAt, dite_eq_right hk]
        exact measurable_const
  refine measurable_pi_iff.mpr fun i => ?_
  let t : Fin n × Fin J := finProdFinEquiv.symm i
  have ha := (hg x).comp (hm t.1.val)
  exact measurable_const.sub ((Finset.measurable_sum (U t.2) fun j _ =>
    measurableNeighbors ha (U t.2) (ρ t.2) j).div measurable_const)

theorem algorithmThreePrivacy {Adj : X → X → Prop} {ε Δ A D l : ℝ} {v : ℝ≥0}
    (he : 0 < ε) (hd : 0 < Δ) (hv : v ≠ 0) (hl : 0 < l) (ha : 0 ≤ A)
    {U : Fin J → Finset ι} {owner : ι → Fin J} {ρ : Fin J → ℝ} {w r : ι → ℝ}
    {step : H → Vec d → H} (hs : Measurable (Function.uncurry step)) (h : H)
    {g : X → H → ι → Vec d} (hg : ∀ x, Measurable (g x))
    (hb : ∀ x y, Adj x y → ∀ u, sqDist (anchored U owner ρ w r (g x u))
      (anchored U owner ρ w r (g y u)) ≤ D^2)
    (ht : ∀ x y, Adj x y → ∀ u j,
      |deficit (U j) (ρ j) (g x u) - deficit (U j) (ρ j) (g y u)| ≤ Δ) (n : ℕ) :
    ProbApproxDP (algorithmThree n ε Δ v U owner ρ w r step h g) Adj
      (A + ε/4) (Real.exp (l*(0-A) + n * charge v D l)) := by
  have hp := jointPrivacy (Adj := Adj) he hd hv hl ha
    (fun x => measurableAnchored (hg x) U owner ρ w r) hs h
    (measurableMonitor (n := n) hs h U ρ hg) hb (fun x y hxy z i => ht x y hxy _ _)
  refine ⟨fun x => ⟨?_⟩, hp.2.1, hp.2.2.1,
    hp.2.2.2.postprocess_map (measurablePrefix J)⟩
  rw [algorithmThree, Measure.map_apply (measurablePrefix J) MeasurableSet.univ,
    Set.preimage_univ]
  exact (hp.1 x).measure_univ

theorem boundedAlgorithmThree {Adj : X → X → Prop} {ε A D B l : ℝ} {v : ℝ≥0}
    (he : 0 < ε) (hv : v ≠ 0) (hl : 0 < l) (ha : 0 ≤ A)
    (U : Fin J → Finset ι) (owner : ι → Fin J) (ρ : Fin J → ℝ) {w r : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1) (hr : ∀ i, 0 ≤ r i)
    {step : H → Vec d → H} (hs : Measurable (Function.uncurry step)) (h : H)
    {g : X → H → ι → Vec d} (hg : ∀ x, Measurable (g x))
    (hb : 0 ≤ B) (hbound : ∀ x u i j, |g x u i j| ≤ B)
    (hD : d * (2*B)^2 ≤ D^2) (n : ℕ) :
    ProbApproxDP (algorithmThree n ε 1 v U owner ρ w r step h g) Adj
      (A + ε/4) (Real.exp (l*(0-A) + n * charge v D l)) := by
  refine algorithmThreePrivacy he zero_lt_one hv hl ha hs h hg ?_ ?_ n
  · intro x y _ u
    refine le_trans (b := ∑ _ : Fin d, (2*B)^2) (sum_le_sum fun j _ => ?_)
      (by simpa using hD)
    have h₁ := anchoredRange U owner ρ hw hn hr hb (hbound x u) j
    have h₂ := anchoredRange U owner ρ hw hn hr hb (hbound y u) j
    have hh := (abs_sub _ _).trans (add_le_add h₁ h₂)
    rw [← two_mul] at hh
    simpa using pow_le_pow_left₀ (abs_nonneg _) hh 2
  · intro x y _ u j
    have hx := deficitRange (U j) (ρ j) (g x u)
    have hy := deficitRange (U j) (ρ j) (g y u)
    exact abs_le.mpr (by constructor <;> linarith)

end AlgorithmThree

section Examples

def demoVec := vecEstimate (d := 2) demo (3/2) 6 (fun _ => 0) (9/200)

theorem demoVecUpper :
    ProbZCDP demoVec Replace 36 ∧
    ∀ t : Vec 2, (∀ j, |t j| ≤ 1) → vecMSE demoVec t ≤ 1/5 := by
  have hm : ∀ i, 0 < demo i := by intro i; fin_cases i <;> decide
  have he : mass (roots demo) (3/2) = 10 := by rw [demoRoots]; exact demoLevel.2
  constructor
  · have hh := vecWaterPrivacy hm (s := 3/2) (C := 6) (by norm_num) (by norm_num)
      (fun _ => (0 : Vec 2)) (v := 9/200) (by norm_num)
    rw [he] at hh
    norm_num at hh
    exact hh
  · intro t ht
    have hh := vecProfileUpper hm (C := 6) (s := 3/2) (L := 2)
      (by rw [demoRoots]; intro i; fin_cases i <;> norm_num [sizes])
      (by rw [demoRoots]; intro i; fin_cases i <;> norm_num [sizes])
      (by norm_num) (by rw [demoRoots]; exact demoLevel.1) ht (v := 9/200)
      (by rw [he]; norm_num)
    rw [he] at hh
    norm_num at hh
    exact hh

theorem demoVecGap (u z b : ℝ) (hu : 1 ≤ u) (x : Fin 3 → ℝ)
    (hx : Feasible sizes x b)
    (hc : ∀ i, sizes i * x i * z = min (sizes i ^ 2) u)
    (t : Vec 2) (ht : ∀ j, |t j| ≤ 1) :
    vecMSE demoVec t < 2 * cost 2 x b := by
  linarith [strictUniformGap u z b hu x hx hc, demoVecUpper.2 t ht]

abbrev PairInput := Data (fun _ : Bool => 1) Bool

def pairG (x : PairInput) (u : Vec 2) (i : Bool) (j : Fin 2) :=
  clip 0 1 (signValue (x i 0) + u j)

def pairStep (u z : Vec 2) : Vec 2 := fun j => clip 0 1 (u j - z j)

def pairTranscript := algorithmThree 2 1 1 200
  (fun _ : Fin 1 => (univ : Finset Bool)) (fun _ => 0) (fun _ => 1/4)
  (fun _ => 1/2) (fun _ => 1/6) pairStep 0 pairG

theorem pairPrivacy : ProbApproxDP pairTranscript Replace 1 (Real.exp (-51/20)) := by
  have hs : Measurable (Function.uncurry pairStep) := by
    unfold Function.uncurry pairStep clip
    fun_prop
  have hg (x : PairInput) : Measurable (pairG x) := by unfold pairG clip; fun_prop
  have hb (x : PairInput) (u : Vec 2) (i : Bool) (j : Fin 2) :
      |pairG x u i j| ≤ 1 := by
    unfold pairG clip
    apply abs_le.mpr
    constructor
    · simp
    · exact max_le (by norm_num) ((min_le_left _ _).trans (by norm_num))
  have hp := boundedAlgorithmThree (Adj := Replace) (ε := 1) (v := 200) (l := 10)
    (A := 3/4) (D := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ : Fin 1 => (univ : Finset Bool)) (fun _ => 0) (fun _ => 1/4)
    (w := fun _ => 1/2) (r := fun _ => 1/6) (by intro; norm_num)
    (by norm_num [Fintype.sum_bool]) (by intro; norm_num) hs 0 hg zero_le_one hb
    (by norm_num) 2
  norm_num [charge, pairTranscript] at hp ⊢
  exact hp

theorem pairFallback :
    let g := pairG (fun i _ => i) 0
    (∑ i, smoothWeight univ (1/4) g i) = 0 ∧ smoothCenter univ (1/4) g = 0 ∧
    deficit univ (1/4) g = 1/2 ∧
    (∃ z : Tape (Fin 2), z ∈ tagSet (fun _ => 1/2) univ ∅) := by
  intro g
  have he (i : Bool) : neighbors univ (1/4) g i = 1 := by
    unfold neighbors
    rw [Fintype.sum_bool]
    cases i <;> norm_num [sqDist, g, pairG, clip, signValue, Fin.sum_univ_succ, min_def, max_def]
  have hw : (∑ i, smoothWeight univ (1/4) g i) = 0 := by
    simp only [smoothWeight, he]
    norm_num [min_def, max_def]
  refine ⟨hw, by simp only [smoothCenter, hw, ite_true], ?_, ⟨(1,fun _ => -2), ?_⟩⟩
  · simp only [deficit, he]
    norm_num
  · norm_num [tagSet]

end Examples

section Cube
variable {d : ℕ} [DecidableEq ι] {m : ι → ℕ} {ε δ : ℝ}

/-- Integrating one column again against its own law preserves the product law. -/
theorem resample {A : Type} [Fintype A] (p : A → ℝ) (hp : ∑ a, p a = 1)
    (j : Fin d) (f : (Fin d → A) → ℝ) :
    (∑ x : Fin d → A, (∏ k, p (x k)) * ∑ a, p a * f (Function.update x j a)) =
    ∑ x : Fin d → A, (∏ k, p (x k)) * f x := by
  let e : ((Fin d → A) × A) ≃ ((Fin d → A) × A) :=
    Function.Involutive.toPerm (fun u => (Function.update u.1 j u.2, u.1 j))
      (by rintro ⟨x,a⟩; simp)
  let g (u : (Fin d → A) × A) := (∏ k, p (u.1 k)) * (p u.2 * f u.1)
  have he (x : Fin d → A) (a : A) :
      g (e (x,a)) = (∏ k, p (x k)) * (p a * f (Function.update x j a)) := by
    change (∏ k, p (Function.update x j a k)) * (p (x j) * f (Function.update x j a)) = _
    have h : (∏ k ∈ univ.erase j, p (Function.update x j a k)) =
        ∏ k ∈ univ.erase j, p (x k) :=
      prod_congr rfl fun k hk => by rw [Function.update_of_ne (ne_of_mem_erase hk)]
    rw [← prod_erase_mul _ _ (mem_univ j), h, Function.update_self,
      ← prod_erase_mul univ (fun k => p (x k)) (mem_univ j)]
    ring
  have hh := Equiv.sum_comp e g
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hh
  simp_rw [he] at hh
  simpa only [g, ← mul_sum, ← sum_mul, hp, one_mul] using hh

abbrev Column (m : ι → ℕ) := Bool × Data m Bool

def prior (t : ℝ) (a : Column m) :=
  amplitude (fun _ => if a.1 then t else -t) a.2 ^ 2 / 2

def cubeData (x : Fin d → Column m) : Data m (Vec d) := fun i a j =>
  signValue ((x j).2 i a)

def columnLoss (M : Data m (Vec d) → Measure (Vec d)) (t : ℝ)
    (j : Fin d) (x : Fin d → Column m) :=
  ∫ y, min 1 |y - (if (x j).1 then t else -t)| ∂(M (cubeData x)).map (Function.eval j)

def cubeRisk (M : Data m (Vec d) → Measure (Vec d)) (t : ℝ) :=
  ∑ x : Fin d → Column m, (∏ j, prior t (x j)) * ∑ j, columnLoss M t j x

theorem priorNorm (m : ι → ℕ) {t : ℝ} (ht : |t| ≤ 1) :
    ∑ a : Column m, prior t a = 1 := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [prior, ite_true, Bool.false_eq_true, ite_false, ← sum_div,
    ampNorm (t := fun _ => t) (fun _ => ht) m,
    ampNorm (t := fun _ => -t) (fun _ => by simpa using ht) m]
  norm_num

variable {M : Data m (Vec d) → Measure (Vec d)}

theorem riskSlice (M : Data m (Vec d) → Measure (Vec d)) (t : ℝ)
    (j : Fin d) (x : Fin d → Column m) :
    (∑ a : Column m, prior t a * columnLoss M t j (Function.update x j a)) =
    (risk (columnKernel M j (cubeData x)) t + risk (columnKernel M j (cubeData x)) (-t))/2 := by
  have he (a : Column m) : cubeData (Function.update x j a) =
      fun i k => Function.update (cubeData x i k) j (signValue (a.2 i k)) := by
    funext i k b
    by_cases h : b = j <;> simp [cubeData, h]
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [prior, columnLoss, he, Function.update_self, ite_true, Bool.false_eq_true,
    ite_false, risk, avg, columnKernel, div_mul_eq_mul_div, ← sum_div, add_div]

def separation (a : ι → ℝ) (s : ℝ) := 1 / (48 * max 1 (√(2 * mass a s)))

theorem cubeFromSlices {t b : ℝ} (ht : |t| ≤ 1)
    (h : ∀ j (z : Data m (Vec d)), b ≤
      (risk (columnKernel M j z) t + risk (columnKernel M j z) (-t))/2) :
    d * b ≤ cubeRisk M t := by
  unfold cubeRisk
  simp_rw [mul_sum]
  rw [sum_comm]
  have hn : (∑ x : Fin d → Column m, ∏ k, prior t (x k)) = 1 := by
    rw [← Fintype.prod_sum (κ := fun _ : Fin d => Column m) (fun _ => prior t)]
    exact prod_eq_one fun _ _ => priorNorm m ht
  refine le_trans (b := ∑ _ : Fin d, b) (by simp) (sum_le_sum fun j _ => ?_)
  rw [← resample (prior t) (priorNorm m ht) j (columnLoss M t j)]
  conv_lhs => rw [← one_mul b, ← hn, sum_mul]
  refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_
    (prod_nonneg fun _ _ => by unfold prior; positivity)
  rw [riskSlice]
  exact h j _

theorem vecProfileLower (hp : ProbApproxDP M Replace ε δ) {L s : ℝ}
    (hs : 0 < s) (hr : Root (roots m) L s) (hL : (Real.exp ε - 1 + δ)^2 * L ≤ 1) :
    d * separation (roots m) s ≤ cubeRisk M (4 * separation (roots m) s) := by
  have ht : |4 * separation (roots m) s| ≤ 1 := by
    unfold separation
    rw [abs_of_nonneg (by positivity)]
    field_simp
    linarith [le_max_left (1:ℝ) (√(2 * mass (roots m) s))]
  refine cubeFromSlices ht fun j z => ?_
  have hk := columnPrivacy hp j z
  obtain ⟨t,ht0,ht1,he,h⟩ := profileTest hk hs hr hL
  change separation (roots m) s = t/4 at he
  rw [he, show 4*(t/4) = t by ring]
  obtain ⟨h₁,h₂⟩ := testingRisk hk ht0 ht1
  linarith [mul_le_mul_of_nonneg_left (abs_le.mp h).2 ht0]

end Cube

section TailBudget
variable {N : ℕ} {ε Δ : ℝ}

def tailCost (N : ℕ) (ε Δ : ℝ) := (N+1 : ℝ) * Real.exp (-(ε/(16*Δ))/256)

def moveNoise (i : Option (Fin N)) : Tape (Fin N) :=
  match i with
  | none => (-(1/256), 0)
  | some j => (0, fun k => if k = j then 1/256 else 0)

theorem shiftTail (he : 0 < ε) (hd : 0 < Δ) (z : Tape (Fin N)) (j : Fin N)
    (h : 1/256 < z.1 ∨ 1/256 < -z.2 j) :
    tapeDensity ε Δ z ≤ expo (-(ε/(16*Δ))/256) *
      ∑ i : Option (Fin N), tapeDensity ε Δ (z + moveNoise i) := by
  let L (w : Tape (Fin N)) := 2*|w.1| + ∑ k, |w.2 k|
  have hex : ∃ i : Option (Fin N), L (z + moveNoise i) + 1/256 ≤ L z := by
    rcases h with h|h
    · refine ⟨none, ?_⟩
      simp only [L, moveNoise, Prod.fst_add, Prod.snd_add, add_zero,
        abs_of_pos (by linarith : 0 < z.1 + -(1/256)), abs_of_pos (by linarith : 0 < z.1)]
      linarith
    · refine ⟨some j, ?_⟩
      have hh : (∑ k, |(z + moveNoise (some j)).2 k|) =
          ∑ k, (|z.2 k| - if k = j then 1/256 else 0) := by
        refine sum_congr rfl fun k _ => ?_
        by_cases hk : k = j
        · subst k
          simp only [moveNoise, Prod.snd_add, Pi.add_apply, ite_true,
            abs_of_neg (by linarith : z.2 j + 1/256 < 0), abs_of_neg (by linarith : z.2 j < 0)]
          ring
        · simp [moveNoise, hk]
      unfold L
      rw [hh, sum_sub_distrib]
      simp only [moveNoise, Prod.fst_add, add_zero, sum_ite_eq', mem_univ, ite_true]
      linarith
  obtain ⟨i,hi⟩ := hex
  refine le_trans ?_ (mul_le_mul_right (single_le_sum
    (f := fun i : Option (Fin N) => tapeDensity ε Δ (z + moveNoise i))
      (fun _ _ => zero_le) (mem_univ i)) _)
  change expo (-(ε/(16*Δ))*L z) ≤ expo _ * expo (-(ε/(16*Δ))*L (z + moveNoise i))
  rw [← expo_add]
  apply expo_mono
  linarith [mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ ε/(16*Δ))]

theorem unsafeTags (he : 0 < ε) (hd : 0 < Δ) (q : Fin N → ℝ)
    (S : Finset (Fin (N+1))) (hs : ∀ k ∈ S, ∃ i ∈ misses N k.val, 1/64 ≤ q i) :
    ∑ k ∈ S, svtProb ε Δ q k ≤ ENNReal.ofReal (tailCost N ε Δ) := by
  let C := expo (-(ε/(16*Δ))/256)
  let f (z : Tape (Fin N)) := tapeDensity ε Δ z
  let m := tapeNorm N (ε/(16*Δ))
  have hm : m ≠ 0 := by unfold m tapeNorm; positivity
  have hf : m ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have hmf : Measurable f := by unfold f tapeDensity; fun_prop
  let g (k : Fin (N+1)) := (tagSet q (misses N k.val) (hits N k.val)).indicator f
  have hg (k) : Measurable (g k) := hmf.indicator (measurableTag _ _ _)
  have hh (z : Tape (Fin N)) : ∑ k ∈ S, g k z ≤ C *
      ∑ i : Option (Fin N), f (z + moveNoise i) := by
    by_cases h : ∃ k ∈ S, z ∈ tagSet q (misses N k.val) (hits N k.val)
    · obtain ⟨k,hk,hz⟩ := h
      obtain ⟨i,hi,hq⟩ := hs k hk
      refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ S)
        (fun _ _ _ => zero_le)) (le_trans (b := f z) ?_ (shiftTail he hd z i
          (unsafeNoise hq (hz.1 i hi))))
      conv_rhs => rw [← one_mul (f z), ← haltPartition q z, sum_mul]
      refine sum_le_sum fun k _ => ?_
      simp only [g, Set.indicator]
      split <;> simp
    · push Not at h
      rw [sum_eq_zero (fun k hk => Set.indicator_of_notMem (h k hk) f)]
      exact zero_le
  have hi (i : Option (Fin N)) : Measurable (fun z => f (z + moveNoise i)) :=
    hmf.comp (measurable_id.add measurable_const)
  have ht (i : Option (Fin N)) : ∫⁻ z, f (z + moveNoise i) = m := by
    let : (volume : Measure (Tape (Fin N))).IsAddRightInvariant := by
      change ((volume : Measure ℝ).prod (volume : Measure (Fin N → ℝ))).IsAddRightInvariant
      infer_instance
    rw [lintegral_add_right_eq_self]
    exact tapeIntegral he hd N
  change (∑ k ∈ S, (∫⁻ z, g k z) / m) ≤ _
  rw [← ENNReal.sum_div, ← lintegral_finsetSum _ (fun k _ => hg k)]
  refine (ENNReal.div_le_div_right (lintegral_mono hh) m).trans ?_
  rw [lintegral_const_mul C (Finset.measurable_sum _ fun i _ => hi i),
    lintegral_finsetSum _ (fun i _ => hi i)]
  simp only [ht, sum_const, card_univ, Fintype.card_option, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, ENNReal.mul_div_cancel_right hm hf, tailCost,
    ENNReal.ofReal_mul (by positivity), mul_comm C]
  simp [C, expo, ENNReal.ofReal_add (Nat.cast_nonneg N) zero_le_one]

end TailBudget

section Coupling
variable {d n : ℕ} {H : Type} [MeasurableSpace H] {step : H → Vec d → H}

def consPath (u : Vec d × Path d n) : Path d (n+1) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Vec d) 0).symm u

theorem consHead (a : Vec d) (z : Path d n) : consPath (a,z) 0 = a := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Vec d) 0
  exact congrArg Prod.fst (e.apply_symm_apply (a,z))

theorem consTail (a : Vec d) (z : Path d n) (i : Fin n) : consPath (a,z) i.succ = z i := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Vec d) 0
  rw [← Fin.succAbove_zero]
  exact congrFun (congrArg Prod.snd (e.apply_symm_apply (a,z))) i

omit [MeasurableSpace H] in
theorem stateCons (h : H) (a : Vec d) (z : Path d n) (k : ℕ) (hk : k ≤ n) :
    stateAt step h (consPath (a,z)) (k+1) = stateAt step (step h a) z k := by
  induction k with
  | zero => simp [stateAt, consHead]
  | succ k ih =>
    conv_rhs => rw [stateAt, dite_eq_left (show k < n from hk)]
    rw [stateAt, dite_eq_left (by omega), ih (by omega)]
    exact congrArg _ (consTail a z ⟨k,hk⟩)

theorem pathSlice {v : ℝ≥0} {q : H → Vec d} (hq : Measurable q)
    (hs : Measurable (Function.uncurry step)) (h : H) {f : Path d (n+1) → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ z, pathPDF v q step (n+1) h z * f z) =
    ∫⁻ a : Vec d, gPDF v (q h) a *
      ∫⁻ z : Path d n, pathPDF v q step n (step h a) z * f (consPath (a,z)) := by
  have hm : Measurable (pathPDF v q step (n+1) h) :=
    (measurablePath hq hs _).comp measurable_prodMk_left
  rw [splitPath (f := fun z => pathPDF v q step (n+1) h z * f z) (hm.mul hf)]
  refine lintegral_congr fun a => ?_
  have ht : Measurable (fun z : Path d n => f (consPath (a,z))) :=
    hf.comp ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Vec d) 0).symm.measurable.comp
      measurable_prodMk_left)
  have hp : Measurable (pathPDF v q step n (step h a)) :=
    (measurablePath hq hs _).comp measurable_prodMk_left
  rw [← lintegral_const_mul _ (show Measurable (fun z => pathPDF v q step n (step h a) z * f (consPath (a,z))) from hp.mul ht)]
  refine lintegral_congr fun z => ?_
  change pathPDF v q step (n+1) h (consPath (a,z)) * f (consPath (a,z)) = _
  rw [pathPDF, consHead, show (fun j => consPath (a,z) j.succ) = z from funext (consTail a z),
    mul_assoc]

/-- When the two queries first differ, the integrand already ignores the
entire remaining trajectory. Integrate that suffix out without conditioning. -/
theorem prefixCoupling {v : ℝ≥0} (hv : v ≠ 0) {q p : H → Vec d}
    (hq : Measurable q) (hp : Measurable p) (hs : Measurable (Function.uncurry step))
    (h : H) {f : Path d n → ℝ≥0∞} (hf : Measurable f)
    (hc : ∀ z z' (i : Fin n), (∀ j, j < i → z j = z' j) →
      q (stateAt step h z i.val) ≠ p (stateAt step h z i.val) → f z = f z') :
    (∫⁻ z, pathPDF v q step n h z * f z) = ∫⁻ z, pathPDF v p step n h z * f z := by
  induction n generalizing h with
  | zero => simp [pathPDF]
  | succ n ih =>
    by_cases he : q h = p h
    · rw [pathSlice hq hs h hf, pathSlice hp hs h hf, he]
      refine lintegral_congr fun a => congrArg (_ * ·) ?_
      have ht : Measurable (fun z : Path d n => f (consPath (a,z))) :=
        hf.comp ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Vec d) 0).symm.measurable.comp
          measurable_prodMk_left)
      refine ih (step h a) ht fun z z' i hz hne => hc _ _ i.succ ?_ ?_
      · intro j hj
        cases j using Fin.cases with
        | zero => rw [consHead, consHead]
        | succ k => rw [consTail, consTail, hz k (Fin.succ_lt_succ_iff.mp hj)]
      · rw [Fin.val_succ, stateCons h a z _ i.isLt.le]
        exact hne
    · have hconst : f = fun _ => f 0 := funext fun z =>
        hc z 0 0 (fun j hj => by simp at hj) (by simpa [stateAt] using he)
      have hm (r : H → Vec d) (hr : Measurable r) : Measurable (pathPDF v r step (n+1) h) :=
        (measurablePath hr hs _).comp measurable_prodMk_left
      rw [hconst, lintegral_mul_const _ (hm q hq), lintegral_mul_const _ (hm p hp),
        pathNorm hv hq hs, pathNorm hv hp hs]

end Coupling

section Guard
variable {d n J : ℕ} {H X : Type} [MeasurableSpace H]

def safePrefix (J : ℕ) (R S : Path d n → Vec (n*J)) : Set (Full d n (n*J)) :=
  {u | ∀ t : Fin n, ∀ j : Fin J, (t.val+1)*J ≤ u.2.val →
    min (R u.1 (finProdFinEquiv (t,j))) (S u.1 (finProdFinEquiv (t,j))) < 1/64}

theorem measurableSafe {R S : Path d n → Vec (n*J)} (hr : Measurable R) (hs : Measurable S) :
    MeasurableSet (safePrefix J R S) := by
  simp only [safePrefix, Set.ofPred_forall]
  refine MeasurableSet.iInter fun t => MeasurableSet.iInter fun j => ?_
  simp only [imp_iff_not_or, Set.ofPred_or]
  have h : MeasurableSet {u : Full d n (n*J) | (t.val+1)*J ≤ u.2.val} :=
    measurable_snd (Set.to_countable {k : Fin (n*J+1) | (t.val+1)*J ≤ k.val}).measurableSet
  exact h.compl.union
    (measurableSet_lt (by fun_prop) measurable_const)

theorem unsafeFull {ε Δ : ℝ} {v : ℝ≥0} (he : 0 < ε) (hd : 0 < Δ) (hv : v ≠ 0)
    {q : H → Vec d} (hq : Measurable q) {step : H → Vec d → H}
    (hs : Measurable (Function.uncurry step)) (h : H) {R S : Path d n → Vec (n*J)}
    (hr : Measurable R) (ht : Measurable S) :
    (reference d n (n*J)).withDensity (joint ε Δ v q step h R) (safePrefix J R S)ᶜ ≤
      ENNReal.ofReal (tailCost (n*J) ε Δ) := by
  classical
  have hm := (measurableSafe hr ht).compl
  have ha : Measurable (pathPDF v q step n h) :=
    (measurablePath hq hs _).comp measurable_prodMk_left
  rw [withDensity_apply _ hm, ← lintegral_indicator hm, reference,
    lintegral_prod _ ((measurableJoint hq hs h hr).indicator hm).aemeasurable]
  refine le_trans (b := ∫⁻ z, pathPDF v q step n h z * ENNReal.ofReal (tailCost (n*J) ε Δ))
    (lintegral_mono fun z => ?_) (by rw [lintegral_mul_const _ ha, pathNorm hv hq hs, one_mul])
  let B := univ.filter (fun k => (z,k) ∉ safePrefix J R S)
  have hh (k) (hk : k ∈ B) : ∃ i ∈ misses (n*J) k.val, 1/64 ≤ R z i := by
    have hu := (mem_filter.mp hk).2
    simp only [safePrefix, Set.mem_ofPred] at hu
    push Not at hu
    obtain ⟨t,j,hk',hb⟩ := hu
    refine ⟨finProdFinEquiv (t,j), mem_filter.mpr ⟨mem_univ _, ?_⟩, (le_min_iff.mp hb).1⟩
    change j.val + J*t.val < k.val
    rw [Nat.succ_mul, Nat.mul_comm t.val] at hk'
    omega
  rw [lintegral_count, tsum_fintype]
  refine le_trans ?_ (mul_le_mul_right (unsafeTags he hd (R z) B hh) (pathPDF v q step n h z))
  rw [mul_sum]
  unfold B
  rw [sum_filter]
  exact le_of_eq (sum_congr rfl fun k _ => by simp [Set.indicator, joint])

omit [MeasurableSpace H] in
theorem stateAgree (step : H → Vec d → H) (h : H) {z z' : Path d n} {t : Fin n}
    (hz : ∀ j, j < t → z j = z' j) (k : ℕ) (hk : k ≤ t.val) :
    stateAt step h z k = stateAt step h z' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hkn : k < n := by omega
    conv_rhs => rw [stateAt, dite_eq_left hkn]
    rw [stateAt, dite_eq_left hkn,
      ih (by omega), hz _ hk]

omit [Fintype ι] [MeasurableSpace H] in
theorem monitorAt (step : H → Vec d → H) (h : H) (U : Fin J → Finset ι)
    (ρ : Fin J → ℝ) (g : X → H → ι → Vec d) (x : X) (z : Path d n) (t : Fin n) (j : Fin J) :
    monitor U ρ step h g x z (finProdFinEquiv (t,j)) =
      deficit (U j) (ρ j) (g x (stateAt step h z t.val)) := by
  simp [monitor]

omit [Fintype ι] [MeasurableSpace H] in
theorem monitorAgree (step : H → Vec d → H) (h : H) (U : Fin J → Finset ι)
    (ρ : Fin J → ℝ) (g : X → H → ι → Vec d) (x : X) {z z' : Path d n} {t : Fin n}
    (hz : ∀ j, j < t → z j = z' j) (i : Fin (n*J)) (hi : i.val < (t.val+1)*J) :
    monitor U ρ step h g x z i = monitor U ρ step h g x z' i := by
  obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective i
  change b.val + J*a.val < _ at hi
  have ha : a.val ≤ t.val := by
    by_contra! hne
    have hh := Nat.mul_le_mul_right J (show t.val+1 ≤ a.val from hne)
    rw [Nat.mul_comm a.val] at hh
    omega
  rw [monitorAt, monitorAt, stateAgree step h hz _ ha]

theorem tagAgree {N : ℕ} {q p : Vec N} (k : Fin (N+1)) (ε Δ : ℝ)
    (he : ∀ i : Fin N, i.val ≤ k.val → q i = p i) :
    svtProb ε Δ q k = svtProb ε Δ p k := by
  have hh : tagSet q (misses N k.val) (hits N k.val) =
      tagSet p (misses N k.val) (hits N k.val) := by
    ext z
    simp only [tagSet, Set.mem_ofPred, misses, hits, mem_filter, mem_univ, true_and]
    exact and_congr (forall_congr' fun i => forall_congr' fun hi => by rw [he i hi.le])
      (forall_congr' fun i => forall_congr' fun hi => by rw [he i hi.le])
  unfold svtProb tagMass
  rw [hh]

end Guard

section GuardTransfer
variable {d n J : ℕ} {H X : Type} [MeasurableSpace H] {v : ℝ≥0} {ε Δ : ℝ}
    {step : H → Vec d → H} {U : Fin J → Finset ι} {ρ : Fin J → ℝ}
    {g : X → H → ι → Vec d}

def locallySafe (U : Fin J → Finset ι) (ρ : Fin J → ℝ) (g : X → H → ι → Vec d)
    (x y : X) (u : H) :=
  ∀ j, min (deficit (U j) (ρ j) (g x u)) (deficit (U j) (ρ j) (g y u)) < 1/64

omit [Fintype ι] in
theorem measurableLocal (hg : ∀ x, Measurable (g x)) (x y : X) :
    MeasurableSet {u | locallySafe U ρ g x y u} := by
  have hh (a : X) (j : Fin J) : Measurable (fun u => deficit (U j) (ρ j) (g a u)) :=
    measurable_const.sub ((Finset.measurable_sum (U j) fun i _ =>
      measurableNeighbors (hg a) (U j) (ρ j) i).div measurable_const)
  simp only [locallySafe, Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => measurableSet_lt ((hh x j).min (hh y j)) measurable_const

omit [Fintype ι] [MeasurableSpace H] in
theorem safeIff (h : H) (x y : X) (z : Path d n) (k : Fin (n*J+1)) :
    (z,k) ∈ safePrefix J (monitor U ρ step h g x) (monitor U ρ step h g y) ↔
      ∀ t : Fin n, (t.val+1)*J ≤ k.val → locallySafe U ρ g x y (stateAt step h z t.val) := by
  simp only [safePrefix, Set.mem_ofPred, monitorAt, locallySafe]
  exact forall_congr' fun _ => ⟨fun h hk j => h j hk, fun h j hk => h hk j⟩

omit [Fintype ι] in
theorem guardedCoupling (hv : v ≠ 0) (hs : Measurable (Function.uncurry step))
    (h : H) (hg : ∀ x, Measurable (g x)) (x y : X) {p q : H → Vec d}
    (hp : Measurable p) (hq : Measurable q)
    (he : ∀ u, locallySafe U ρ g x y u → p u = q u)
    {E : Set (Full d n (n*J))} (hE : MeasurableSet E) :
    let R := monitor (n := n) U ρ step h g
    let B := (prefixOnly J ⁻¹' E) ∩ safePrefix J (R x) (R y)
    (reference d n (n*J)).withDensity (joint ε Δ v p step h (R y)) B =
      (reference d n (n*J)).withDensity (joint ε Δ v q step h (R y)) B := by
  intro R B
  have hm (a : X) : Measurable (R a) := measurableMonitor hs h U ρ hg a
  have hb : MeasurableSet B := ((measurablePrefix J) hE).inter (measurableSafe (hm x) (hm y))
  have hi (a : H → Vec d) (ha : Measurable a) :
      (reference d n (n*J)).withDensity (joint ε Δ v a step h (R y)) B =
        ∑ k : Fin (n*J+1), ∫⁻ z : Path d n, pathPDF v a step n h z *
          (B.indicator (fun u => svtProb ε Δ (R y u.1) u.2) (z,k)) := by
    rw [withDensity_apply _ hb, ← lintegral_indicator hb, reference, lintegral_prod_symm _
      ((measurableJoint ha hs h (hm y)).indicator hb).aemeasurable, lintegral_count, tsum_fintype]
    refine sum_congr rfl fun k _ => lintegral_congr fun z => ?_
    by_cases hz : (z,k) ∈ B <;> simp [hz, joint]
  rw [hi p hp, hi q hq]
  refine sum_congr rfl fun k _ => ?_
  have htag : Measurable (fun u : Full d n (n*J) => svtProb ε Δ (R y u.1) u.2) :=
    measurable_from_prod_countable_left fun i => measurableSVT (hm y) i
  refine prefixCoupling hv hp hq hs h
    (f := fun z => B.indicator (fun u => svtProb ε Δ (R y u.1) u.2) (z,k))
    ((htag.indicator hb).comp measurable_prodMk_right) ?_
  intro z z' t hz hne
  have hu : ¬ locallySafe U ρ g x y (stateAt step h z t.val) := mt (he _) hne
  by_cases hk : (t.val+1)*J ≤ k.val
  · have hn : (z,k) ∉ B := fun hmem => hu ((safeIff h x y z k).mp hmem.2 t hk)
    have hn' : (z',k) ∉ B := by
      intro hmem
      apply hu
      rw [stateAgree step h hz t.val le_rfl]
      exact (safeIff h x y z' k).mp hmem.2 t hk
    rw [Set.indicator_of_notMem hn, Set.indicator_of_notMem hn']
  have hlt (a : Fin n) (ha : (a.val+1)*J ≤ k.val) : a < t := by
    by_contra! hne
    exact hk ((Nat.mul_le_mul_right J (Nat.succ_le_succ hne)).trans ha)
  have heq : prefixOnly J (z,k) = prefixOnly J (z',k) := by
    refine Prod.ext (funext fun a => ?_) rfl
    simp only [prefixOnly]
    split
    · exact hz a (hlt a ‹_›)
    · rfl
  have hiff : (z,k) ∈ B ↔ (z',k) ∈ B := by
    simp only [B, R, Set.mem_inter_iff, Set.mem_preimage, heq, safeIff]
    exact and_congr_right fun _ => forall_congr' fun a => forall_congr' fun ha =>
      by rw [stateAgree step h hz a.val (hlt a ha).le]
  have htv : svtProb ε Δ (R y z) k = svtProb ε Δ (R y z') k :=
    tagAgree k ε Δ fun i hi => monitorAgree step h U ρ g y hz i (hi.trans_lt (lt_of_not_ge hk))
  by_cases hz' : (z,k) ∈ B
  · rw [Set.indicator_of_mem hz', Set.indicator_of_mem (hiff.mp hz')]
    exact htv
  · rw [Set.indicator_of_notMem hz', Set.indicator_of_notMem (mt hiff.mpr hz')]

end GuardTransfer

section LocalPrivacy
variable {d n J : ℕ} {H X : Type} [MeasurableSpace H]

/-- Local Algorithm 3 accounting. The pair-dependent comparison query agrees
with the neighbor until an unsafe check. Its continuation can be changed
freely on safe tagged events by prefixCoupling. -/
theorem guardedAlgorithmThree {Adj : X → X → Prop} {ε Δ A D l : ℝ} {v : ℝ≥0}
    (he : 0 < ε) (hd : 0 < Δ) (hv : v ≠ 0) (hl : 0 < l) (ha : 0 ≤ A)
    {U : Fin J → Finset ι} {owner : ι → Fin J} {ρ : Fin J → ℝ} {w r : ι → ℝ}
    {step : H → Vec d → H} (hs : Measurable (Function.uncurry step)) (h : H)
    {g : X → H → ι → Vec d} (hg : ∀ x, Measurable (g x))
    (hb : ∀ x y, Adj x y → ∀ u, locallySafe U ρ g x y u →
      sqDist (anchored U owner ρ w r (g x u)) (anchored U owner ρ w r (g y u)) ≤ D^2)
    (ht : ∀ x y, Adj x y → ∀ u j,
      |deficit (U j) (ρ j) (g x u) - deficit (U j) (ρ j) (g y u)| ≤ Δ) (n : ℕ) :
    ProbApproxDP (algorithmThree n ε Δ v U owner ρ w r step h g) Adj
      (A + ε/4) (tailCost (n*J) ε Δ + Real.exp (l*(0-A) + n * charge v D l)) := by
  classical
  let Q := fun x u => anchored U owner ρ w r (g x u)
  let R := monitor (n := n) U ρ step h g
  have hq (a : X) : Measurable (Q a) := measurableAnchored (hg a) U owner ρ w r
  have hr (a : X) : Measurable (R a) := measurableMonitor hs h U ρ hg a
  have hu : 0 ≤ tailCost (n*J) ε Δ := by unfold tailCost; positivity
  refine ⟨fun x => ⟨?_⟩, by positivity, by positivity, fun x y hxy E hE => ?_⟩
  · rw [algorithmThree, Measure.map_apply (measurablePrefix J) MeasurableSet.univ,
      Set.preimage_univ, experiment, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    exact jointNorm he hd hv (hq x) hs h (hr x)
  let p := fun u => if locallySafe U ρ g x y u then Q y u else Q x u
  have hp : Measurable p := Measurable.ite (measurableLocal hg x y) (hq y) (hq x)
  have heq (u) (hh : locallySafe U ρ g x y u) : p u = Q y u := ite_eq_left hh
  have hD (u) : sqDist (Q x u) (p u) ≤ D^2 := by
    by_cases hh : locallySafe U ρ g x y u
    · rw [heq u hh]; exact hb x y hxy u hh
    · simp [p, hh, sqDist, sq_nonneg]
  let S := safePrefix J (R x) (R y)
  have hS : MeasurableSet S := measurableSafe (hr x) (hr y)
  let G : Set (Full d n (n*J)) := {u | pathPDF v (Q x) step n h u.1 ≤
    expo A * pathPDF v p step n h u.1}
  have hm (a : H → Vec d) (ham : Measurable a) : Measurable (pathPDF v a step n h) :=
    (measurablePath ham hs _).comp measurable_prodMk_left
  have hG : MeasurableSet G := measurableSet_le ((hm _ (hq x)).comp measurable_fst)
    (measurable_const.mul ((hm _ hp).comp measurable_fst))
  have hbad : (reference d n (n*J)).withDensity (joint ε Δ v (Q x) step h (R x)) (S \ G)
      ≤ expo (l*(0-A) + n * charge v D l) := by
    refine stoppedPathVille he hd hv hl (hq x) hp hs h (hr x) hD (hS.diff hG) ?_
    intro u hh
    by_contra hn
    apply hh.2
    simpa [G, expo] using belowBarrier n h 0 u.1 hn
  have hratio (u : Full d n (n*J)) (hh : u ∈ S ∩ G) :
      joint ε Δ v (Q x) step h (R x) u ≤ expo (A + ε/4) *
        S.indicator (joint ε Δ v p step h (R y)) u := by
    rw [Set.indicator_of_mem hh.1, expo_add]
    unfold joint
    rw [mul_mul_mul_comm]
    exact mul_le_mul' hh.2 (svtDominated he hd (fun i => ht x y hxy _ _) u.2)
  have hclose := threeWay (reference d n (n*J))
    ((measurableJoint hp hs h (hr y)).indicator hS) hS hG hu
    (Real.exp_pos _).le (unsafeFull he hd hv (hq x) hs h (hr x) (hr y)) hbad hratio
  let F := prefixOnly J (n := n) (d := d) ⁻¹' E
  have hF : MeasurableSet F := measurablePrefix J hE
  have hcmp := hclose F hF
  rw [algorithmThree, algorithmThree, Measure.map_apply (measurablePrefix J) hE,
    Measure.map_apply (measurablePrefix J) hE]
  refine hcmp.trans (add_le_add_left (mul_le_mul_right ?_ _) _)
  have hevent : (reference d n (n*J)).withDensity (S.indicator (joint ε Δ v p step h (R y))) F =
      (reference d n (n*J)).withDensity (joint ε Δ v p step h (R y)) (F ∩ S) := by
    rw [withDensity_apply _ hF, withDensity_apply _ (hF.inter hS),
      lintegral_indicator hS, Measure.restrict_restrict hS, Set.inter_comm]
  rw [hevent]
  exact (guardedCoupling hv hs h hg x y hp (hq y) heq hE).le.trans
    (measure_mono Set.inter_subset_left)

end LocalPrivacy

section VectorTail
variable [DecidableEq ι] {d : ℕ} {m : ι → ℕ} {ε δ : ℝ}
    {M : Data m (Vec d) → Measure (Vec d)}

theorem cubeTailLower (hp : ProbApproxDP M Replace ε δ) (H : Finset ι) {L s : ℝ}
    (hs : 0 < s) (hr : Root (roots (tailM m H)) L s)
    (hL : (Real.exp ε - 1 + δ)^2 * L ≤ 1) (hd : groupDelta H.card ε δ ≤ 1/8) :
    let b := separation (roots (tailM m H)) s
    d * (b / (2 * Real.exp (H.card * ε))) ≤ cubeRisk M (4*b) := by
  intro b
  have ht : |4*b| ≤ 1 := by
    unfold b separation
    rw [abs_of_nonneg (by positivity)]
    field_simp
    linarith [le_max_left (1:ℝ) (√(2 * mass (roots (tailM m H)) s))]
  refine cubeFromSlices ht fun j z => ?_
  let K := columnKernel M j z
  have hk := columnPrivacy hp j z
  have hk' := reducedPrivacy hk H
  obtain ⟨t,ht0,ht1,he,h⟩ := profileTest hk' hs hr hL
  change b = t/4 at he
  rw [he, show 4*(t/4) = t by ring, div_le_iff₀ (by positivity)]
  have ht' : |t| ≤ 1 := by rwa [abs_of_nonneg ht0]
  have h₁ := transferTest hk H ht' _ (measurableSet_Ici (a := (0:ℝ))).compl
  rw [testCompl hk' ht', testCompl hk ht'] at h₁
  have h₂ := transferTest hk H (t := -t) (by simpa using ht') _ (measurableSet_Ici (a := (0:ℝ)))
  change testProb (reduced K H) (-t) ≤ Real.exp (H.card * ε) * testProb K (-t) + _ at h₂
  have h₃ : 1/4 ≤ Real.exp (H.card * ε) * (1 - testProb K t + testProb K (-t)) := by
    unfold K at *
    linarith [(abs_le.mp h).2]
  obtain ⟨ha,hb⟩ := testingRisk hk ht0 ht1
  unfold K at h₃
  linarith [mul_le_mul_of_nonneg_left (add_le_add ha hb) (Real.exp_pos (H.card*ε)).le,
    mul_le_mul_of_nonneg_left h₃ ht0]

theorem demoVecLower {M : Data demo (Vec 2) → Measure (Vec 2)}
    (hp : ProbApproxDP M Replace (Real.log (3/2)) 0) :
    2 * separation sizes (3/2) ≤ cubeRisk M (4 * separation sizes (3/2)) := by
  have h := vecProfileLower hp (s := 3/2) (L := 2) (by norm_num)
    (by rw [demoRoots]; exact demoLevel.1) (by rw [Real.exp_log (by norm_num)]; norm_num)
  simpa only [demoRoots, Nat.cast_ofNat] using h

end VectorTail

section AdaptiveWitness

/-- At the origin, the two users have nearby data-dependent gradients.
A positive first iterate splits them into opposite clusters. -/
def adaptiveG (x : PairInput) (u : Vec 2) (i : Bool) (j : Fin 2) :=
  if 0 < u 0 then signValue i else
    if i = (j.val == 0) then signValue (x i 0) / 8 else 0

theorem adaptiveDeficit (x : PairInput) (u : Vec 2) :
    deficit univ (1/4) (adaptiveG x u) = if 0 < u 0 then 1/2 else 0 := by
  have he (i : Bool) : neighbors univ (1/4) (adaptiveG x u) i =
      if 0 < u 0 then 1 else 2 := by
    unfold neighbors
    rw [Fintype.sum_bool]
    by_cases h : 0 < u 0
    · cases i <;> norm_num [adaptiveG, h, signValue, sqDist, Fin.sum_univ_succ]
    · cases i <;> cases ht : x true 0 <;> cases hf : x false 0 <;>
        norm_num [adaptiveG, h, ht, hf, signValue, sqDist, Fin.sum_univ_succ]
  simp only [deficit, he]
  split <;> norm_num

def adaptiveRun := algorithmThree 2 1 (1/32768) 10
  (fun _ : Fin 1 => (univ : Finset Bool)) (fun _ => 0) (fun _ => 1/4)
  (fun _ => 1/2) (fun _ => 1/6) pairStep 0 adaptiveG

theorem adaptiveSmall (x : PairInput) (u : Vec 2) (hu : ¬ 0 < u 0) (i : Bool) (j : Fin 2) :
      |adaptiveG x u i j| ≤ 1/8 := by
    unfold adaptiveG
    split
    · contradiction
    · split
      · cases x i 0 <;> norm_num [signValue]
      · norm_num

theorem adaptiveSignal (x : PairInput) (j : Fin 2) :
    anchored (fun _ : Fin 1 => univ) (fun _ => 0) (fun _ => 1/4) (fun _ => 1/2)
      (fun _ => 1/6) (adaptiveG x 0) j = signValue (x (j.val == 0) 0) / 16 := by
  let c := smoothCenter univ (1/4) (adaptiveG x 0)
  have he (i : Bool) : ballClip c (3*(1/6)) (adaptiveG x 0 i) = adaptiveG x 0 i := by
    refine ite_eq_left ?_
    refine le_trans (b := ∑ _ : Fin 2, (1/4:ℝ)^2) (sum_le_sum fun k _ => ?_) (by norm_num)
    have hc : |c k| ≤ 1/8 := centerRange _ _ (by norm_num) (adaptiveSmall x 0 (by simp)) k
    have hh := (abs_sub _ _).trans (add_le_add (adaptiveSmall x 0 (by simp) i k) hc)
    rw [show (1:ℝ)/8+1/8 = 1/4 by norm_num] at hh
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hh 2
  change (∑ i, (1:ℝ)/2 * ballClip c (3*(1/6)) (adaptiveG x 0 i) j) = _
  simp_rw [he]
  fin_cases j <;> norm_num [adaptiveG, Fintype.sum_bool] <;> ring_nf <;> rfl

theorem adaptivePrivacy : ProbApproxDP adaptiveRun Replace 1
    (3 * Real.exp (-8) + Real.exp (-(19/4))) := by
  have hs : Measurable (Function.uncurry pairStep) := by
    unfold Function.uncurry pairStep clip
    fun_prop
  have hg (x : PairInput) : Measurable (adaptiveG x) := by
    exact measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
      Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply 0))
        measurable_const measurable_const
  have hh := guardedAlgorithmThree (Adj := Replace) (ε := 1) (Δ := 1/32768)
    (v := 10) (l := 10) (A := 3/4) (D := 1/2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (U := fun _ : Fin 1 => (univ : Finset Bool)) (owner := fun _ => 0)
    (ρ := fun _ => 1/4) (w := fun _ => 1/2) (r := fun _ => 1/6) hs 0 hg
    (by
      intro x y _ u hu
      have h := hu 0
      rw [adaptiveDeficit, adaptiveDeficit, min_self] at h
      have hn : ¬ 0 < u 0 := by intro hv; rw [ite_eq_left hv] at h; norm_num at h
      refine le_trans (b := ∑ _ : Fin 2, (1/4:ℝ)^2) (sum_le_sum fun j _ => ?_) (by norm_num)
      have hr (a : PairInput) := anchoredRange (fun _ : Fin 1 => (univ : Finset Bool))
        (fun _ => 0) (fun _ => 1/4) (w := fun _ => 1/2) (r := fun _ => 1/6)
        (by intro; norm_num) (by norm_num) (by intro; norm_num) (by norm_num) (adaptiveSmall a u hn) j
      have ht := (abs_sub _ _).trans (add_le_add (hr x) (hr y))
      rw [show (1:ℝ)/8+1/8 = 1/4 by norm_num] at ht
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ht 2)
    (by intros; rw [adaptiveDeficit, adaptiveDeficit, sub_self, abs_zero]; norm_num) 2
  norm_num [charge, tailCost, adaptiveRun] at hh ⊢
  exact hh

theorem adaptiveFallback (x : PairInput) (z : Path 2 2) (hz : z 0 0 < 0) :
    let u := stateAt pairStep 0 z 1
    deficit univ (1/4) (adaptiveG x 0) = 0 ∧
    deficit univ (1/4) (adaptiveG x u) = 1/2 ∧
    (∑ i, smoothWeight univ (1/4) (adaptiveG x u) i) = 0 ∧
    smoothCenter univ (1/4) (adaptiveG x u) = 0 := by
  intro u
  have hu : 0 < u 0 := by
    change 0 < clip 0 1 ((0 : Vec 2) 0 - z 0 0)
    exact lt_max_of_lt_right (lt_min (by norm_num) (by simp [hz]))
  have he : adaptiveG x u = pairG (fun i _ => i) 0 := by
    funext i j
    cases i <;> norm_num [adaptiveG, hu, pairG, signValue, clip, min_def, max_def]
  rw [adaptiveDeficit, adaptiveDeficit, he]
  exact ⟨by simp, ite_eq_left hu, pairFallback.1, pairFallback.2.1⟩

theorem adaptiveFalsePass (x : PairInput) (z : Path 2 2) (hz : z 0 0 < 0) :
    let U := fun _ : Fin 1 => (univ : Finset Bool)
    let q := monitor U (fun _ => 1/4) pairStep 0 adaptiveG x z
    (1, fun _ => -2) ∈ tagSet q (misses 2 2) (hits 2 2) ∧
    smoothCenter univ (1/4) (adaptiveG x (stateAt pairStep 0 z 1)) = 0 := by
  intro U q
  refine ⟨⟨fun i _ => ?_, fun i hi => ?_⟩, (adaptiveFallback x z hz).2.2.2⟩
  · have hh : q i ≤ 1 := (deficitRange _ _ _).2
    change q i + -2 < 1/128 + 1
    linarith
  · exact False.elim (i.isLt.ne (mem_filter.mp hi).2)

theorem adaptiveBudget : ProbApproxDP adaptiveRun Replace 1 (1/4) := by
  refine ⟨adaptivePrivacy.1, zero_le_one, by norm_num,
    adaptivePrivacy.2.2.2.mono le_rfl ?_⟩
  have he (a : ℝ) (ha : 0 ≤ a) : (1+a)^2 ≤ Real.exp (2*a) := by
    rw [two_mul, Real.exp_add, ← sq, add_comm 1]
    exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
  have h₁ : Real.exp (-8) ≤ 1/25 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by have h := he 4 (by norm_num); norm_num at h; exact h)
  have h₂ : Real.exp (-(19/4)) ≤ 1/10 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [he (19/8) (by norm_num)])
  linarith

end AdaptiveWitness

section Geometry
variable {d : ℕ}

def eu (x : Vec d) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x

theorem normSq (x y : Vec d) : ‖eu x - eu y‖^2 = sqDist x y :=
  EuclideanSpace.real_norm_sq_eq _

theorem closeOfSq {x y : Vec d} {r : ℝ} (hr : 0 ≤ r) (h : sqDist x y ≤ r^2) :
    ‖eu x - eu y‖ ≤ r :=
  (sq_le_sq₀ (norm_nonneg _) hr).mp (by rwa [normSq])

theorem clipDistance {r : ℝ} (hr : 0 ≤ r) (x c : Vec d) :
    ‖eu (ballClip c r x) - eu c‖ ≤ r := closeOfSq hr (ballClip_bound c r x)

open scoped RealInnerProductSpace in
theorem clipOptimal {r : ℝ} (hr : 0 ≤ r) (x c : Vec d)
    (z : EuclideanSpace ℝ (Fin d)) (hz : ‖z‖ ≤ r) :
    0 ≤ ⟪eu x - eu (ballClip c r x), eu (ballClip c r x) - eu c - z⟫ := by
  unfold ballClip
  split
  · simp
  · rename_i h
    let u := eu x - eu c
    have hu : r < ‖u‖ := lt_of_not_ge fun hh =>
      h ((normSq x c).symm.le.trans (pow_le_pow_left₀ (norm_nonneg u) hh 2))
    have hu0 := hr.trans_lt hu
    have ht : 0 ≤ 1 - r / ‖u‖ := sub_nonneg.mpr (div_le_one_of_le₀ hu.le hu0.le)
    rw [← normSq, Real.sqrt_sq (norm_nonneg _)]
    have he : eu (fun j => c j + r / ‖eu x - eu c‖ * (x j - c j)) =
        eu c + (r/‖u‖) • u := by ext; rfl
    rw [he, add_sub_cancel_left, show eu x - (eu c + (r/‖u‖) • u) =
      (1-r/‖u‖) • u by unfold u; module, real_inner_smul_left, inner_sub_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
    refine mul_nonneg ht (sub_nonneg.mpr ((real_inner_le_norm _ _).trans ?_))
    rw [show r/‖u‖*‖u‖^2 = ‖u‖*r by field_simp]
    exact mul_le_mul_of_nonneg_left hz (norm_nonneg _)

open scoped RealInnerProductSpace in
theorem clipCenterLipschitz {r : ℝ} (hr : 0 ≤ r) (x c b : Vec d) :
    ‖eu (ballClip c r x) - eu (ballClip b r x)‖ ≤ ‖eu c - eu b‖ := by
  let a := eu (ballClip c r x)
  let e := eu (ballClip b r x)
  let t := a - eu c - (e - eu b)
  have h₁ : 0 ≤ ⟪eu x - a, t⟫ := clipOptimal hr x c _ (clipDistance hr x b)
  have h₂ : 0 ≤ ⟪eu x - e, -t⟫ := by
    unfold t
    rw [neg_sub]
    exact clipOptimal hr x b _ (clipDistance hr x c)
  rw [inner_neg_right] at h₂
  have hh : ⟪a-e,t⟫ ≤ 0 := by
    rw [show a-e = (eu x-e) - (eu x-a) by abel, inner_sub_left]
    linarith
  rw [show t = (a-e) - (eu c-eu b) by unfold t; abel, inner_sub_right,
    real_inner_self_eq_norm_sq] at hh
  change ‖a-e‖ ≤ _
  nlinarith [real_inner_le_norm (a-e) (eu c-eu b), norm_nonneg (eu c-eu b)]

variable [DecidableEq ι] {U : Finset ι} {r : ℝ} {x y : ι → Vec d} {k : ι}

omit [Fintype ι] [DecidableEq ι] in
theorem neighborBound (U : Finset ι) (r : ℝ) (x : ι → Vec d) (i : ι) :
    neighbors U r x i ≤ U.card := by
  simpa only [sum_const, nsmul_eq_mul, mul_one] using
    (show neighbors U r x i ≤ ∑ _ ∈ U, (1:ℝ) from
      sum_le_sum fun _ _ => by split <;> norm_num)

omit [Fintype ι] in
theorem neighborChange (U : Finset ι) (r : ℝ) (h : ∀ i, i ≠ k → x i = y i)
    {i : ι} (hi : i ≠ k) : |neighbors U r x i - neighbors U r y i| ≤ 1 := by
  unfold neighbors
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (b := ∑ j ∈ U, if j = k then (1:ℝ) else 0)
    (sum_le_sum fun j _ => ?_) (by simp; split <;> norm_num))
  by_cases hj : j = k
  · rw [ite_eq_left hj]
    split_ifs <;> norm_num
  · simp [h i hi, h j hj, hj]

omit [Fintype ι] [DecidableEq ι] in
theorem weightBounds (U : Finset ι) (r : ℝ) (x : ι → Vec d) (j : ι) :
    0 ≤ smoothWeight U r x j ∧ smoothWeight U r x j ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

omit [Fintype ι] [DecidableEq ι] in
theorem supportDiameter {i j : ι} (hr : 0 ≤ r)
    (hi : 0 < smoothWeight U r x i) (hj : 0 < smoothWeight U r x j) :
    ‖eu (x i) - eu (x j)‖ ≤ 4*r := by
  have hd (a : ι) (ha : 0 < smoothWeight U r x a) :
      U.card / 2 < neighbors U r x a := by
    by_contra! hh
    have h0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh)
      (by positivity : 0 ≤ (U.card : ℝ)/4)
    simp [smoothWeight, max_eq_left h0] at ha
  have hex : ∃ a ∈ U, sqDist (x i) (x a) ≤ (2*r)^2 ∧ sqDist (x j) (x a) ≤ (2*r)^2 := by
    by_contra! hn
    have he : neighbors U r x i + neighbors U r x j ≤ ∑ _ ∈ U, (1:ℝ) := by
      unfold neighbors
      rw [← sum_add_distrib]
      refine sum_le_sum fun a ha => ?_
      specialize hn a ha
      split_ifs <;> norm_num; grind
    simp only [sum_const, nsmul_eq_mul, mul_one] at he
    linarith [hd i hi, hd j hj]
  obtain ⟨a,_,h₁,h₂⟩ := hex
  exact (norm_sub_le_norm_sub_add_norm_sub _ (eu (x a)) _).trans
    (by rw [norm_sub_rev (eu (x a))]; linarith [closeOfSq (by positivity) h₁,
      closeOfSq (by positivity) h₂])

end Geometry

section WeightStability
variable {d : ℕ} [DecidableEq ι] {U : Finset ι} {r : ℝ} {x y : ι → Vec d} {k : ι}

omit [Fintype ι] in
theorem deficitChange (U : Finset ι) (r : ℝ) (h : ∀ i, i ≠ k → x i = y i)
    (hu : 0 < (U.card : ℝ)) : |deficit U r x - deficit U r y| ≤ 2 / U.card := by
  unfold deficit
  rw [sub_sub_sub_cancel_left, ← sub_div, abs_div, abs_of_pos (by positivity : 0 < (U.card : ℝ)^2),
    div_le_iff₀ (by positivity), ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans
    (b := ∑ i ∈ U, (1 + if i = k then (U.card : ℝ) else 0)) (sum_le_sum fun i _ => ?_) ?_)
  · by_cases hi : i = k
    · have h0 (a : ι → Vec d) : 0 ≤ neighbors U r a i :=
        sum_nonneg fun _ _ => by split <;> norm_num
      rw [ite_eq_left hi]
      apply abs_le.mpr
      constructor <;> linarith [neighborBound U r x i,
        neighborBound U r y i, h0 x, h0 y]
    · rw [ite_eq_right hi, add_zero, abs_sub_comm]
      exact neighborChange U r h hi
  · rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, sum_ite_eq']
    field_simp
    split <;> linarith

omit [Fintype ι] [DecidableEq ι] in
theorem massDefect (hu : 0 < (U.card : ℝ)) (hs : deficit U r x < 1/64) :
    (∑ i ∈ U, ((U.card : ℝ) - neighbors U r x i)) ≤ (U.card : ℝ)^2 / 64 := by
  unfold deficit at hs
  have hh := (lt_div_iff₀ (show 0 < (U.card : ℝ)^2 by positivity)).mp
    (show 63/64 < (∑ i ∈ U, neighbors U r x i) / (U.card : ℝ)^2 by linarith)
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  nlinarith

omit [Fintype ι] [DecidableEq ι] in
theorem weightMass (hu : 0 < (U.card : ℝ)) (hs : deficit U r x < 1/64) :
    15/16 * U.card ≤ ∑ i ∈ U, smoothWeight U r x i := by
  let n : ℝ := U.card
  have hn : 0 < n := hu
  have hh : (∑ i ∈ U, (1 - smoothWeight U r x i) * n) ≤
      ∑ i ∈ U, 4 * (n - neighbors U r x i) := by
    refine sum_le_sum fun i _ => ?_
    have hf : neighbors U r x i ≤ n := neighborBound U r x i
    change (1 - min 1 (max 0 ((neighbors U r x i - n/2)/(n/4)))) * n ≤ _
    rw [min_def]
    split
    · linarith
    · have hi := le_max_right (0:ℝ) ((neighbors U r x i - n/2)/(n/4))
      have := (div_le_iff₀ (by positivity : 0 < n/4)).mp hi
      linarith
  rw [← sum_mul, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, ← mul_sum] at hh
  apply le_of_mul_le_mul_right _ hu
  unfold n at hh
  nlinarith [massDefect hu hs]

omit [Fintype ι] in
theorem weightVariation (hu : 32 ≤ (U.card : ℝ)) (h : ∀ i, i ≠ k → x i = y i)
    (hs : deficit U r x < 1/64) :
    (∑ i ∈ U, if i = k then (0:ℝ) else |smoothWeight U r x i - smoothWeight U r y i|) ≤ 2/7 := by
  let n : ℝ := U.card
  have hn : 0 < n := by unfold n; linarith
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hn)
  rw [mul_sum]
  refine le_trans (b := ∑ i ∈ U, 128/7 * (n - neighbors U r x i))
    (sum_le_sum fun i _ => ?_) ?_
  · have hf : neighbors U r x i ≤ n := neighborBound U r x i
    have hz : 0 ≤ 128/7 * (n - neighbors U r x i) := by linarith
    split
    · simpa only [mul_zero] using hz
    · rename_i hi
      have hh := neighborChange U r h hi
      by_cases hg : 3*n/4 + 1 ≤ neighbors U r x i
      · have hw (a : ι → Vec d) (ha : 3*n/4 ≤ neighbors U r a i) :
            smoothWeight U r a i = 1 := by
          exact min_eq_left ((one_le_div (by positivity : 0 < n/4)).mpr
            (by linarith : n/4 ≤ neighbors U r a i - n/2) |>.trans (le_max_right _ _))
        rw [hw x (by linarith), hw y (by linarith [(abs_le.mp hh).2]), sub_self, abs_zero, mul_zero]
        exact hz
      have hv : |smoothWeight U r x i - smoothWeight U r y i| ≤ 1/(n/4) := by
        unfold smoothWeight
        refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp; positivity) ?_)
        refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp; positivity) ?_)
        rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos (by positivity : 0 < (U.card : ℝ)/4)]
        exact div_le_div_of_nonneg_right hh (by positivity)
      refine (mul_le_mul_of_nonneg_left hv (sq_nonneg _)).trans ?_
      rw [show n^2 * (1/(n/4)) = 4*n by field_simp]
      have : 32 ≤ n := hu
      linarith
  · rw [← mul_sum]
    have hh := massDefect (U := U) hn hs
    unfold n
    linarith

end WeightStability

section CenterStability
variable {d : ℕ} [DecidableEq ι] {U : Finset ι} {r : ℝ} {x y : ι → Vec d} {k : ι}

omit [Fintype ι] [DecidableEq ι] in
theorem centerIdentity (x : ι → Vec d) (U : Finset ι) (r : ℝ) (z : EuclideanSpace ℝ (Fin d))
    (ha : 0 < ∑ i ∈ U, smoothWeight U r x i) :
    (∑ i ∈ U, smoothWeight U r x i) • (eu (smoothCenter U r x) - z) =
    ∑ i ∈ U, smoothWeight U r x i • (eu (x i) - z) := by
  simp_rw [smul_sub, sum_sub_distrib, ← sum_smul]
  congr 1
  ext j
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [eu, smoothCenter, ha.ne', ite_false, PiLp.smul_apply, smul_eq_mul]
  field_simp

omit [Fintype ι] [DecidableEq ι] in
theorem centerNear (hr : 0 ≤ r) {i : ι} (hi : 0 < smoothWeight U r x i)
    (ha : 0 < ∑ a ∈ U, smoothWeight U r x a) :
    ‖eu (smoothCenter U r x) - eu (x i)‖ ≤ 4*r := by
  apply le_of_mul_le_mul_left _ ha
  rw [← Real.norm_of_nonneg ha.le, ← norm_smul, centerIdentity _ _ _ _ ha,
    Real.norm_of_nonneg ha.le, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
  rw [norm_smul, Real.norm_of_nonneg (weightBounds U r x a).1]
  rcases (weightBounds U r x a).1.eq_or_lt with h|h
  · rw [← h, zero_mul, zero_mul]
  exact mul_le_mul_of_nonneg_left (supportDiameter hr h hi) h.le

omit [Fintype ι] in
theorem centerSensitivityOne (hu : 32 ≤ (U.card : ℝ)) (hr : 0 ≤ r)
    (h : ∀ i, i ≠ k → x i = y i) (hs : deficit U r x < 1/64) :
    ‖eu (smoothCenter U r x) - eu (smoothCenter U r y)‖ ≤ 17*r / U.card := by
  let a := smoothWeight U r x
  let b := smoothWeight U r y
  let e (i : ι) := if i = k then (1:ℝ) else 0
  let v (i : ι) := if i = k then (0:ℝ) else |a i - b i|
  have hn : 0 < (U.card : ℝ) := by linarith
  have he : ∑ i ∈ U, e i ≤ 1 := by unfold e; rw [sum_ite_eq']; split <;> norm_num
  have hv : ∑ i ∈ U, v i ≤ 2/7 := weightVariation hu h hs
  have ha (i : ι) : 0 ≤ a i ∧ a i ≤ 1 := weightBounds _ _ _ _
  have hb (i : ι) : 0 ≤ b i ∧ b i ≤ 1 := weightBounds _ _ _ _
  have hm : 15/16 * U.card ≤ ∑ i ∈ U, a i := weightMass hn hs
  have hA : 0 < ∑ i ∈ U, a i := by linarith
  have hd : |(∑ i ∈ U, a i) - ∑ i ∈ U, b i| ≤ 9/7 := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans (b := ∑ i ∈ U, (e i + v i))
      (sum_le_sum fun i _ => ?_) (by rw [sum_add_distrib]; linarith))
    unfold e v
    split
    · exact abs_le.mpr (by constructor <;> linarith [ha i, hb i])
    · simp
  have hB : 7/8 * U.card ≤ ∑ i ∈ U, b i := by linarith [(abs_le.mp hd).2]
  have hB' : 0 < ∑ i ∈ U, b i := by linarith
  have hex : ∃ j ∈ U, j ≠ k ∧ 0 < a j ∧ 0 < b j := by
    by_contra! hh
    have hh' : (∑ j ∈ U, a j) ≤ ∑ j ∈ U, (e j + v j) := by
      refine sum_le_sum fun j hj => ?_
      unfold e v
      split
      · simpa using (ha j).2
      · rename_i hjk
        by_cases hp : 0 < a j
        · linarith [hh j hj hjk hp, le_abs_self (a j-b j)]
        · linarith [abs_nonneg (a j-b j)]
    rw [sum_add_distrib] at hh'
    linarith
  obtain ⟨j,_,hj,hx,hy⟩ := hex
  let z := eu (x j)
  let c := eu (smoothCenter U r x)
  let c' := eu (smoothCenter U r y)
  have hc : ‖c-z‖ ≤ 4*r := centerNear hr hx hA
  have h₁ (i : ι) (hi : 0 < a i) : ‖eu (x i) - z‖ ≤ 4*r := supportDiameter hr hi hx
  have h₂ (i : ι) (hi : 0 < b i) : ‖eu (y i) - z‖ ≤ 4*r := by
    unfold z
    rw [h j hj]
    exact supportDiameter hr hi hy
  have hterm (i : ι) :
      ‖a i • (eu (x i)-z) - b i • (eu (y i)-z)‖ ≤ 8*r*e i + 4*r*v i := by
    unfold e v
    split
    · refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (ha i).1, Real.norm_of_nonneg (hb i).1]
      have hax : a i * ‖eu (x i)-z‖ ≤ 4*r := by
        rcases (ha i).1.eq_or_lt with h0|h0
        · rw [← h0, zero_mul]; positivity
        exact (mul_le_of_le_one_left (norm_nonneg _) (ha i).2).trans (h₁ i h0)
      have hby : b i * ‖eu (y i)-z‖ ≤ 4*r := by
        rcases (hb i).1.eq_or_lt with h0|h0
        · rw [← h0, zero_mul]; positivity
        exact (mul_le_of_le_one_left (norm_nonneg _) (hb i).2).trans (h₂ i h0)
      linarith
    · rename_i hi
      rw [h i hi, ← sub_smul, norm_smul, Real.norm_eq_abs, mul_zero, zero_add, mul_comm (4*r)]
      by_cases h0 : a i = b i
      · simp [h0]
      have hh : ‖eu (y i)-z‖ ≤ 4*r := by
        by_cases hy' : 0 < b i
        · exact h₂ i hy'
        rw [← h i hi]
        exact h₁ i (by rcases lt_or_gt_of_ne h0 with h'|h' <;> linarith [ha i, hb i])
      exact mul_le_mul_of_nonneg_left hh (abs_nonneg _)
  have hN : ‖(∑ i ∈ U, a i) • (c-z) - (∑ i ∈ U, b i) • (c'-z)‖ ≤ 64/7*r := by
    rw [show (∑ i ∈ U, a i) • (c-z) = _ from centerIdentity x U r z hA,
        show (∑ i ∈ U, b i) • (c'-z) = _ from centerIdentity y U r z hB', ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => hterm i).trans ?_)
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    nlinarith
  have ht := norm_sub_le ((∑ i ∈ U, a i) • (c-z) - (∑ i ∈ U, b i) • (c'-z))
    (((∑ i ∈ U, a i) - ∑ i ∈ U, b i) • (c-z))
  rw [show (∑ i ∈ U, a i) • (c-z) - (∑ i ∈ U, b i) • (c'-z) -
    ((∑ i ∈ U, a i) - ∑ i ∈ U, b i) • (c-z) = (∑ i ∈ U, b i) • (c-c') by module,
    norm_smul, Real.norm_of_nonneg hB'.le, norm_smul, Real.norm_eq_abs] at ht
  change ‖c-c'‖ ≤ _
  rw [le_div_iff₀ hn]
  nlinarith [mul_le_mul hd hc (norm_nonneg _) (by norm_num),
    mul_le_mul_of_nonneg_right hB (norm_nonneg (c-c'))]

omit [Fintype ι] in
theorem centerSensitivity (hu : 32 ≤ (U.card : ℝ)) (hr : 0 ≤ r)
    (h : ∀ i, i ≠ k → x i = y i) (hs : min (deficit U r x) (deficit U r y) < 1/64) :
    ‖eu (smoothCenter U r x) - eu (smoothCenter U r y)‖ ≤ 17*r / U.card := by
  rcases min_lt_iff.mp hs with hx|hy
  · exact centerSensitivityOne hu hr h hx
  · rw [norm_sub_rev]
    exact centerSensitivityOne hu hr (fun i hi => (h i hi).symm) hy

end CenterStability

section AnchoredBound
variable {d J : ℕ} [DecidableEq ι] {U : Fin J → Finset ι} {ρ : Fin J → ℝ}
    {w r : ι → ℝ} {x y : ι → Vec d} {k : ι}

omit [DecidableEq ι] in
theorem euSum (a : ι → ℝ) (z : ι → Vec d) :
    eu (fun j => ∑ i, a i * z i j) = ∑ i, a i • eu (z i) := by
  ext j
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  rfl

theorem anchoredSensitivity (owner : ι → Fin J) {B D : ℝ}
    (hu : ∀ j, 32 ≤ ((U j).card : ℝ)) (hρ : ∀ j, 0 ≤ ρ j)
    (hw : ∀ i, 0 ≤ w i) (hr : ∀ i, 0 ≤ r i) (hb : ∀ i, w i*r i ≤ B)
    (hD : 6*B + (∑ i, w i * (17 * ρ (owner i) / (U (owner i)).card)) ≤ D)
    (h : ∀ i, i ≠ k → x i = y i)
    (hs : ∀ j, min (deficit (U j) (ρ j) x) (deficit (U j) (ρ j) y) < 1/64) :
    sqDist (anchored U owner ρ w r x) (anchored U owner ρ w r y) ≤ D^2 := by
  let c (a : ι → Vec d) (i : ι) := smoothCenter (U (owner i)) (ρ (owner i)) a
  let z (a : ι → Vec d) (i : ι) := ballClip (c a i) (3*r i) (a i)
  let b (i : ι) := 17 * ρ (owner i) / (U (owner i)).card
  have hc (i : ι) : ‖eu (c x i) - eu (c y i)‖ ≤ b i :=
    centerSensitivity (hu _) (hρ _) h (hs _)
  rw [← normSq]
  refine pow_le_pow_left₀ (norm_nonneg _) (le_trans ?_ hD) _
  have he (a : ι → Vec d) : eu (anchored U owner ρ w r a) = ∑ i, w i • eu (z a i) :=
    euSum w (z a)
  rw [he, he, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans (b :=
    ∑ i, ((if i = k then 6*B else 0) + w i * b i))
      (sum_le_sum fun i _ => ?_) (by rw [sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ k)]))
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hw i)]
  have hi : 0 ≤ 3*r i := mul_nonneg (by norm_num) (hr i)
  split
  · have hx : ‖eu (z x i) - eu (c x i)‖ ≤ 3*r i := clipDistance hi _ _
    have hy : ‖eu (z y i) - eu (c y i)‖ ≤ 3*r i := clipDistance hi _ _
    have hh : ‖eu (z x i) - eu (z y i)‖ ≤ 6*r i + b i := by
      rw [norm_sub_rev] at hy
      linarith [hc i, norm_sub_le_norm_sub_add_norm_sub (eu (z x i)) (eu (c x i)) (eu (z y i)),
        norm_sub_le_norm_sub_add_norm_sub (eu (c x i)) (eu (c y i)) (eu (z y i))]
    linarith [mul_le_mul_of_nonneg_left hh (hw i), hb i]
  · rename_i hne
    rw [zero_add]
    apply mul_le_mul_of_nonneg_left _ (hw i)
    unfold z
    rw [h i hne]
    exact (clipCenterLipschitz hi _ _ _).trans (hc i)

end AnchoredBound

section Calibration
variable {d J : ℕ} {H X : Type} [MeasurableSpace H]

theorem calibratedTail {ε δ K : ℝ} (he : 0 < ε) (hd : 0 < δ) (_hk : 0 < K) (N : ℕ)
    (h : 8192/ε * Real.log (2*(N+1:ℝ)/δ) ≤ K) :
    tailCost N ε (2/K) ≤ δ/2 := by
  have hh : Real.log (2*(N+1:ℝ)/δ) ≤ ε/(16*(2/K))/256 := by
    field_simp at h ⊢
    linarith
  have ht := Real.exp_le_exp.mpr (neg_le_neg hh)
  rw [Real.exp_neg (Real.log _), Real.exp_log (by positivity)] at ht
  unfold tailCost
  rw [neg_div]
  refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (N:ℝ)+1)).trans ?_
  apply le_of_eq
  field_simp

theorem calibratedGaussian {ε δ D : ℝ} {v : ℝ≥0} (he : 0 < ε) (he' : ε ≤ 1)
    (hd : 0 < δ) (hd' : δ ≤ 1/4) (T : ℕ)
    (hvar : T * D^2 / (2*(v : ℝ)) = ε^2 / (32 * Real.log (2/δ))) :
    0 < 4 * Real.log (2/δ) / ε ∧
      Real.exp ((4 * Real.log (2/δ) / ε) * (0-3/4*ε) +
        T * charge v D (4 * Real.log (2/δ) / ε)) ≤ δ/2 := by
  let B := Real.log (2/δ)
  have hB : 1/2 ≤ B := by
    have h := Real.log_le_sub_one_of_pos (show 0 < δ/2 by positivity)
    unfold B
    rw [show 2/δ = (δ/2)⁻¹ by field_simp, Real.log_inv]
    linarith
  have hB' : 0 < B := by linarith
  let l := 4*B/ε
  refine ⟨show 0 < l by unfold l; positivity, ?_⟩
  have hh : Real.exp (-B) = δ/2 := by
    unfold B
    rw [Real.exp_neg, Real.exp_log (by positivity)]
    field_simp
  apply le_trans _ hh.le
  apply Real.exp_le_exp.mpr
  change l * (0-3/4*ε) + T * charge v D l ≤ -B
  rw [show T * charge v D l = l*(l+1)*(T * D^2/(2*(v : ℝ))) by unfold charge; ring, hvar]
  change l * (0-3/4*ε) + l*(l+1)*(ε^2/(32*B)) ≤ -B
  have hc : l * (0-3/4*ε) + l*(l+1)*(ε^2/(32*B)) = -3*B+B/2+ε/8 := by
    unfold l; field_simp; ring
  linarith

/-- Algorithm 3 with public prefixes and row-local gradients. K is the
minimum prefix size used for calibration. D may be any public upper bound
on the displayed weighted radius expression. No sensitivity, probability
or privacy hypothesis is required of the row-local gradient functions. -/
theorem algorithmThreeDP [DecidableEq ι] {m : ι → ℕ} {ε δ K B D : ℝ} {v : ℝ≥0}
    (T : ℕ) (he : 0 < ε) (he' : ε ≤ 1) (hd : 0 < δ) (hd' : δ ≤ 1/4)
    (hv : v ≠ 0) (hk : 32 ≤ K) (hk' : 8192/ε * Real.log (2*((T*J:ℕ)+1:ℝ)/δ) ≤ K)
    (hvar : T * D^2 / (2*(v : ℝ)) = ε^2 / (32 * Real.log (2/δ)))
    {U : Fin J → Finset ι} (owner : ι → Fin J) {ρ : Fin J → ℝ} {w r : ι → ℝ}
    (hu : ∀ j, K ≤ ((U j).card : ℝ)) (hρ : ∀ j, 0 ≤ ρ j)
    (hw : ∀ i, 0 ≤ w i) (hr : ∀ i, 0 ≤ r i) (hb : ∀ i, w i*r i ≤ B)
    (hD : 6*B + (∑ i, w i * (17 * ρ (owner i) / (U (owner i)).card)) ≤ D)
    {step : H → Vec d → H} (hs : Measurable (Function.uncurry step)) (h : H)
    (grad : (i : ι) → (Fin (m i) → X) → H → Vec d) (hg : ∀ i a, Measurable (grad i a)) :
    ProbApproxDP (algorithmThree T ε (2/K) v U owner ρ w r step h
      (fun x u i => grad i (x i) u)) (Replace (m := m)) ε δ := by
  let g (x : Data m X) (u : H) (i : ι) := grad i (x i) u
  have hm (x : Data m X) : Measurable (g x) := measurable_pi_iff.mpr fun i => hg i _
  have hn : 0 < K := by linarith
  obtain ⟨hl,hl'⟩ := calibratedGaussian he he' hd hd' T hvar
  have hp := guardedAlgorithmThree (Adj := Replace) he (Δ := 2/K) (by positivity) hv
    hl (A := 3/4*ε) (by positivity) (U := U) (owner := owner) (ρ := ρ)
    (w := w) (r := r) (D := D) hs h hm
    (by
      rintro x y ⟨k,hk₁⟩ u hs'
      exact anchoredSensitivity owner (fun j => hk.trans (hu j)) hρ hw hr hb hD
        (k := k) (fun i hi => by simp [g, hk₁ i hi]) hs')
    (by
      rintro x y ⟨k,hk₁⟩ u j
      exact (deficitChange (U j) (ρ j) (k := k) (x := g x u) (y := g y u)
        (fun i hi => by simp [g, hk₁ i hi]) (hn.trans_le (hu j))).trans
        (div_le_div_of_nonneg_left (by norm_num) hn (hu j))) T
  have ht := calibratedTail he hd hn (T*J) hk'
  exact ⟨hp.1, he.le, hd.le, hp.2.2.2.mono (by linarith) (by linarith)⟩

end Calibration

section Minimax
variable [DecidableEq ι] {d : ℕ} {m : ι → ℕ}
    {M : Data m (Vec d) → Measure (Vec d)} {ε δ : ℝ}

def euclideanRisk (M : Data m (Vec d) → Measure (Vec d)) (θ : Vec d) :=
  ∑ x : Fin d → Data m Bool, (∏ j, amplitude (fun _ => θ j) (x j)^2) *
    ∫ y, min (√d) (√(sqDist y θ)) ∂M (fun i a j => signValue (x j i a))

theorem coordinateToEuclidean (μ : Measure (Vec d)) [IsProbabilityMeasure μ] (θ : Vec d) :
    (∑ j, ∫ y, min 1 |y - θ j| ∂μ.map (Function.eval j)) ≤
      √d * ∫ y, min (√d) (√(sqDist y θ)) ∂μ := by
  let f (j : Fin d) (y : Vec d) := min 1 |y j - θ j|
  let g (y : Vec d) := min (√d) (√(sqDist y θ))
  have hi (j) : Integrable (f j) μ :=
    (integrable_const (1:ℝ)).mono' (by apply Measurable.aestronglyMeasurable; unfold f; fun_prop)
      (ae_of_all _ fun y => by
        unfold f
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (abs_nonneg _))]
        exact min_le_left _ _)
  have hg : Integrable g μ :=
    (integrable_const (√d)).mono' (by apply Measurable.aestronglyMeasurable; unfold g sqDist; fun_prop)
      (ae_of_all _ fun y => by
        unfold g
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
        exact min_le_left _ _)
  have he (j) : (∫ y, min 1 |y - θ j| ∂μ.map (Function.eval j)) = ∫ y, f j y ∂μ :=
    integral_map (measurable_pi_apply j).aemeasurable
      (show Measurable (fun y : ℝ => min 1 |y-θ j|) by fun_prop).aestronglyMeasurable
  simp_rw [he]
  rw [← integral_finsetSum _ (fun j _ => hi j), ← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ (fun j _ => hi j)) (hg.const_mul _) fun y => ?_
  change ∑ j, f j y ≤ √d * min (√d) (√(sqDist y θ))
  rw [mul_min_of_nonneg _ _ (Real.sqrt_nonneg _), Real.mul_self_sqrt (by positivity)]
  refine le_min (le_trans (b := ∑ _ : Fin d, (1:ℝ)) (sum_le_sum fun _ _ => min_le_left _ _)
    (by simp)) ?_
  refine le_trans (sum_le_sum (s := univ) (fun j _ => min_le_right (1:ℝ) |y j - θ j|)) ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (show 0 ≤ sqDist y θ from sum_nonneg fun _ _ => sq_nonneg _)]
  simpa [sqDist] using sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin d => (1:ℝ))
    (fun j => |y j - θ j|)

theorem minimaxFromCube (hp : ProbApproxDP M Replace ε δ) {t b : ℝ}
    (hd : 0 < d) (ht : |t| ≤ 1) (hl : d*b ≤ cubeRisk M t) :
    ∃ θ : Vec d, (∀ j, |θ j| ≤ 1) ∧ √d * b ≤ euclideanRisk M θ := by
  let θ (a : Fin d → Bool) : Vec d := fun j => if a j then t else -t
  let e := Equiv.arrowProdEquivProdArrow (Fin d) (fun _ => Bool) (fun _ => Data m Bool)
  unfold cubeRisk at hl
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type] at hl
  have hh (a : Fin d → Bool) :
      (∑ x : Fin d → Data m Bool, (∏ j, prior t (e.symm (a,x) j)) *
        ∑ j, columnLoss M t j (e.symm (a,x))) ≤
        √d * euclideanRisk M (θ a) / 2^d := by
    unfold euclideanRisk
    rw [mul_sum, sum_div]
    refine sum_le_sum fun x _ => ?_
    let u : Data m (Vec d) := fun i k j => signValue (x j i k)
    let := hp.1 u
    let P := ∏ j, amplitude (fun _ => θ a j) (x j)^2
    have he : (∏ j, prior t (e.symm (a,x) j)) = P / 2^d := by
      unfold prior
      rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
      rfl
    rw [he]
    have hP : 0 ≤ P := prod_nonneg fun _ _ => sq_nonneg _
    refine le_trans (mul_le_mul_of_nonneg_left (coordinateToEuclidean (M u) (θ a))
      (div_nonneg hP (by positivity))) ?_
    change P / 2^d * (√d * _) ≤ √d * (P * _) / 2^d
    exact le_of_eq (by ring)
  have hh' := hl.trans (sum_le_sum fun a _ => hh a)
  have hcard : (∑ _ : Fin d → Bool, (d:ℝ)*b / 2^d) = d*b := by
    simp
    field_simp
  rw [← hcard] at hh'
  obtain ⟨a,_,ha⟩ := exists_le_of_sum_le univ_nonempty hh'
  refine ⟨θ a, fun j => by unfold θ; split <;> simpa using ht, ?_⟩
  have hpos : 0 < √d := by positivity
  apply le_of_mul_le_mul_left _ hpos
  rw [← mul_assoc, Real.mul_self_sqrt (by positivity)]
  exact (div_le_div_iff_of_pos_right (by positivity : 0 < (2:ℝ)^d)).mp ha

theorem vectorTailMinimax (hp : ProbApproxDP M Replace ε δ) (hdim : 0 < d)
    (H : Finset ι) {L s : ℝ} (hs : 0 < s) (hr : Root (roots (tailM m H)) L s)
    (hL : (Real.exp ε - 1 + δ)^2 * L ≤ 1) (hd : groupDelta H.card ε δ ≤ 1/8) :
    ∃ θ : Vec d, (∀ j, |θ j| ≤ 1) ∧
      √d * (separation (roots (tailM m H)) s / (2 * Real.exp (H.card * ε))) ≤
        euclideanRisk M θ := by
  refine minimaxFromCube hp hdim ?_ (cubeTailLower hp H hs hr hL hd)
  unfold separation
  rw [abs_of_nonneg (by positivity)]
  field_simp
  linarith [le_max_left (1:ℝ) (√(2 * mass (roots (tailM m H)) s))]

theorem vectorMinimax (hp : ProbApproxDP M Replace ε δ) (hdim : 0 < d)
    {L s : ℝ} (hs : 0 < s) (hr : Root (roots m) L s)
    (hL : (Real.exp ε - 1 + δ)^2 * L ≤ 1) :
    ∃ θ : Vec d, (∀ j, |θ j| ≤ 1) ∧
      √d * separation (roots m) s ≤ euclideanRisk M θ := by
  refine minimaxFromCube hp hdim ?_ (vecProfileLower hp hs hr hL)
  unfold separation
  rw [abs_of_nonneg (by positivity)]
  field_simp
  linarith [le_max_left (1:ℝ) (√(2 * mass (roots m) s))]

end Minimax

section PublicCalibration
variable {J d : ℕ}

/-- The public bucket calculation, including the tail assigned to the first
prefix. The two radius hypotheses are exactly the comparisons needed from
dyadic membership. Prefixes need not be disjoint. -/
theorem dyadicCharge [DecidableEq ι] [Nonempty ι] {U : Fin J → Finset ι}
    (owner : ι → Fin J) {ρ : Fin J → ℝ} {w r : ι → ℝ} {K B : ℝ}
    (hk : 0 < K) (hB : 0 ≤ B) (hu : ∀ j, K ≤ ((U j).card : ℝ))
    (hw : ∀ i, 0 ≤ w i) (hb : ∀ i, w i*r i ≤ B)
    (hmain : ∀ i, i ∈ U (owner i) → ρ (owner i) ≤ √2*r i)
    (htail : ∀ i, i ∉ U (owner i) → ρ (owner i) ≤ √2*r i / Fintype.card ι) :
    6*B + (∑ i, w i * (17 * ρ (owner i) / (U (owner i)).card)) ≤
      (6 + 17*√2*(J + 1/K))*B := by
  let C := 17*√2*B
  have hc : 0 ≤ C := by unfold C; positivity
  have hn : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hp (j) : 0 < ((U j).card : ℝ) := hk.trans_le (hu j)
  let f (i : ι) (j : Fin J) := if i ∈ U j then C / (U j).card else 0
  have hf (i j) : 0 ≤ f i j := by unfold f; split <;> positivity
  have he (j) : (∑ i, f i j) = C := by
    unfold f
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul,
      mul_div_cancel₀ _ (hp j).ne']
  have hi (i : ι) : w i * (17 * ρ (owner i) / (U (owner i)).card) ≤
      (∑ j, f i j) + C / Fintype.card ι / K := by
    rw [← mul_div_assoc]
    have h₀ : w i * (17 * (√2*r i)) ≤ C := by
      unfold C
      linarith [mul_le_mul_of_nonneg_left (hb i) (by positivity : 0 ≤ 17*√2)]
    by_cases h : i ∈ U (owner i)
    · refine le_add_of_le_of_nonneg (le_trans ?_ (single_le_sum
        (fun j _ => hf i j) (mem_univ (owner i)))) (by positivity)
      unfold f
      rw [ite_eq_left h]
      exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hmain i h) (by norm_num)) (hw i)).trans h₀) (hp _).le
    · refine le_add_of_nonneg_of_le (sum_nonneg fun j _ => hf i j) (le_trans ?_
        (div_le_div_of_nonneg_left (by positivity) hk (hu (owner i))))
      apply div_le_div_of_nonneg_right _ (hp _).le
      refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (htail i h) (by norm_num)) (hw i)) ?_
      rw [← mul_div_assoc, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right h₀ hn.le
  refine (add_le_add_right (sum_le_sum fun i _ => hi i) _).trans ?_
  rw [sum_add_distrib, sum_comm]
  simp only [he, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold C
  apply le_of_eq
  field_simp

theorem demoVecMinimax {M : Data demo (Vec 2) → Measure (Vec 2)}
    (hp : ProbApproxDP M Replace (Real.log (3/2)) 0) :
    ∃ θ : Vec 2, (∀ j, |θ j| ≤ 1) ∧ √2 * separation sizes (3/2) ≤ euclideanRisk M θ := by
  have h := vectorMinimax hp (by decide) (s := 3/2) (L := 2) (by norm_num)
    (by rw [demoRoots]; exact demoLevel.1) (by rw [Real.exp_log (by norm_num)]; norm_num)
  simpa only [demoRoots, Nat.cast_ofNat] using h

/-- Average the pre-update states on completion. Every halt returns the
initial state, including a halt at the last scale of the final iteration. -/
def gdOutput (n J : ℕ) (step : Vec d → Vec d → Vec d) (h : Vec d)
    (u : Full d n (n*J)) : Vec d :=
  if u.2.val = n*J then fun j => (∑ t : Fin n, stateAt step h u.1 t.val j) / n else h

theorem gdOutputPrivacy {X : Type} {n : ℕ} {ε δ : ℝ} {Adj : X → X → Prop}
    {M : X → Measure (Full d n (n*J))} (hp : ProbApproxDP M Adj ε δ)
    {step : Vec d → Vec d → Vec d} (hs : Measurable (Function.uncurry step)) (h : Vec d) :
    ProbApproxDP (fun x => (M x).map (gdOutput n J step h)) Adj ε δ := by
  have hm (k : ℕ) : Measurable (fun z : Path d n => stateAt step h z k) := by
    induction k with
    | zero => exact measurable_const
    | succ k ih =>
      by_cases hk : k < n
      · simp only [stateAt, dite_eq_left hk]
        exact hs.comp (ih.prodMk (measurable_pi_apply _))
      · simp only [stateAt, dite_eq_right hk]
        exact measurable_const
  have hf : Measurable (gdOutput n J step h) := by
    refine Measurable.ite (measurable_snd (Set.to_countable
      {k : Fin (n*J+1) | k.val = n*J}).measurableSet) ?_ measurable_const
    exact measurable_pi_iff.mpr fun j => (Finset.measurable_sum (univ : Finset (Fin n)) fun t _ =>
      (measurable_pi_apply j).comp ((hm t.val).comp measurable_fst)).div measurable_const
  refine ⟨fun x => ⟨?_⟩, hp.2.1, hp.2.2.1, hp.2.2.2.postprocess_map hf⟩
  rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ]
  exact (hp.1 x).measure_univ

end PublicCalibration
#print axioms ballClip_bound
#print axioms vecSensitivity
#print axioms vecWaterPrivacy
#print axioms columnMoment
#print axioms vecFisher
#print axioms vecProfileUpper
#print axioms columnPrivacy
#print axioms vecTailLower
#print axioms cubePacking
#print axioms expo_add
#print axioms expo_mono
#print axioms gPDF_norm
#print axioms measurablePath
#print axioms splitPath
#print axioms pathNorm
#print axioms gPDF_form
#print axioms shiftPDF
#print axioms tiltPDF
#print axioms belowBarrier
#print axioms crossingDensity
#print axioms haltPartition
#print axioms laplaceIntegral
#print axioms tapeIntegral
#print axioms svtTotal
#print axioms svtDominated
#print axioms measurableTagMass
#print axioms measurableSVT
#print axioms measurableJoint
#print axioms jointNorm
#print axioms stoppedPathVille
#print axioms jointPrivacy
#print axioms deficitRange
#print axioms centerRange
#print axioms clipRange
#print axioms anchoredRange
#print axioms measurableNeighbors
#print axioms measurableCenter
#print axioms measurableAnchored
#print axioms measurablePrefix
#print axioms measurableMonitor
#print axioms algorithmThreePrivacy
#print axioms boundedAlgorithmThree
#print axioms demoVecUpper
#print axioms demoVecGap
#print axioms pairPrivacy
#print axioms pairFallback
#print axioms resample
#print axioms priorNorm
#print axioms riskSlice
#print axioms cubeFromSlices
#print axioms vecProfileLower
#print axioms shiftTail
#print axioms unsafeTags
#print axioms consHead
#print axioms consTail
#print axioms stateCons
#print axioms pathSlice
#print axioms prefixCoupling
#print axioms measurableSafe
#print axioms unsafeFull
#print axioms stateAgree
#print axioms monitorAt
#print axioms monitorAgree
#print axioms tagAgree
#print axioms measurableLocal
#print axioms safeIff
#print axioms guardedCoupling
#print axioms guardedAlgorithmThree
#print axioms cubeTailLower
#print axioms demoVecLower
#print axioms adaptiveDeficit
#print axioms adaptiveSmall
#print axioms adaptiveSignal
#print axioms adaptivePrivacy
#print axioms adaptiveFallback
#print axioms adaptiveFalsePass
#print axioms adaptiveBudget
#print axioms normSq
#print axioms closeOfSq
#print axioms clipDistance
#print axioms clipOptimal
#print axioms clipCenterLipschitz
#print axioms neighborBound
#print axioms neighborChange
#print axioms weightBounds
#print axioms supportDiameter
#print axioms deficitChange
#print axioms massDefect
#print axioms weightMass
#print axioms weightVariation
#print axioms centerIdentity
#print axioms centerNear
#print axioms centerSensitivityOne
#print axioms centerSensitivity
#print axioms euSum
#print axioms anchoredSensitivity
#print axioms calibratedTail
#print axioms calibratedGaussian
#print axioms algorithmThreeDP
#print axioms coordinateToEuclidean
#print axioms minimaxFromCube
#print axioms vectorTailMinimax
#print axioms vectorMinimax
#print axioms dyadicCharge
#print axioms demoVecMinimax
#print axioms gdOutputPrivacy

#print axioms excess_anti
#print axioms waterLevel
#print axioms mass_pos
#print axioms energy
#print axioms attained
#print axioms supporting
#print axioms primalGap
#print axioms waterFilling
#print axioms dualBound
#print axioms dualAttained
#print axioms compareMass
#print axioms tailRegularity
#print axioms everyPartition
#print axioms chainOfAgree
#print axioms profilePacking
#print axioms headDrop
#print axioms rowNorm
#print axioms rowAffinity
#print axioms hellinger
#print axioms ampNorm
#print axioms avgIgnore
#print axioms affinity
#print axioms switchUser
#print axioms hybrid
#print axioms testing
#print axioms partitionBound
#print axioms eventOscillation
#print axioms riskEvent
#print axioms testingRisk
#print axioms binaryLeCam
#print axioms profileTest
#print axioms profileLower
#print axioms reducedPrivacy
#print axioms marginal
#print axioms transferTest
#print axioms testCompl
#print axioms tailLower
#print axioms sensitivity
#print axioms refinementPrivacy
#print axioms waterPrivacy
#print axioms gaussianMSE
#print axioms oneStepMGF
#print axioms stoppedVille
#print axioms unsafeNoise
#print axioms calibratedVille
#print axioms measurableTag
#print axioms svtRatio
#print axioms transcriptFactor
#print axioms threeWay
#print axioms degreeSensitivity
#print axioms zeroAnchor
#print axioms falsePass
#print axioms atomNorm
#print axioms factorMoment
#print axioms signCovariance
#print axioms weightedVariance
#print axioms sampleNorm
#print axioms sampleMeanBound
#print axioms rawQuery
#print axioms profileUpper
#print axioms binaryFisher
#print axioms quadraticExcess
#print axioms quadraticSCO
#print axioms demoRoots
#print axioms demoLevel
#print axioms demoOptimal
#print axioms strictUniformGap
#print axioms demoLower
#print axioms demoUpper
#print axioms demoResponds
#print axioms zeroRejected
#print axioms identityRejected
#print axioms independentRejected
#print axioms constantRisk

end DPTheory.HeterogeneousUserDP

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
  logInfo m!"HeterogeneousUserDP automated axiom gate PASSED: {checked} declarations axiom-checked ({unsafeExempted} compiler-generated ctorIdx._impl unsafe {unsafeNoun} and {partialExempted} compiler-generated _unsafe_rec partial {partialNoun} verified and still axiom-checked); 0 custom axioms, 0 opaque declarations, 0 user partial definitions, 0 user unsafe/extern/implemented_by; all axioms ⊆ \{propext, Classical.choice, Quot.sound}."
