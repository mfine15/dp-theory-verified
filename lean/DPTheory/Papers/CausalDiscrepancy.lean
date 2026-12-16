module

public import DPTheory
public import Mathlib.Computability.Halting
public import DPTheory.Papers.Paper08_TurnstileCountDistinct
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Probability.Kernel.Composition.RadonNikodym
meta import Lean.Util.CollectAxioms

/-!
# Causal Discrepancy, Reconstruction Trees, and a Fourth-Root Barrier

Partial formalization of the paper. All results below are internal proofs.
The closing gate audits dependencies and declaration kinds. It does not test coverage.

* §2. `ellipsoid` proves the closed-unit-ball characterization by separation, including
  singular operators. `Factors` uses squared bounds on the two factor norms.
* §3. `overlapMass`, `goodMass` and `pairPSD` prove the overlap and truncated
  quadratic-form bounds on measurable spaces. `commonCovariance` proves the finite-input
  symmetrized marginal inequality for each test vector with integrable truncated losses.
  `dualCausal` gives a simultaneous triangular factorization by normalized Gram–Schmidt.
* §4. `Budget` is the uniform bias/factor program for scale 1/√n. `P2_strict`
  and `P4_strict` compare the infima. `P4_certificate` checks both the exact
  squared norm 1.14 and normalized absolute Gram sum 1.1386. No private risk gap
  follows here from this program comparison.
* §§5,9. `sylvester` constructs sign Hadamard matrices of all power-of-two sizes.
  `cubeLower` proves a simultaneous-radius lower bound by testing all columns.
  `sameDirections` and `headerUpper` use the sign matrix and a public index with
  only the selected bit retained. The nonzero differences agree with the full cube.
* §6. `Online` tests all measurable prefix events. `reconstruction` encodes real
  outputs by realizable radius-r labels. `finiteCriterion` expands the tree into
  leaf weights with a linear constraint per event, including prefix constraints.
  `candidateRadius` and `exactMinimax` prove equality of the infima and attainment
  at a half-distance or zero. This uses all leaf events rather than budget variables.
* §7. `strictSchedule`, `singleEdit`, `checkpointBalance` and `actualRead`
  implement the private phase and paired public insert/undo blocks using indexed
  time slots. `turnstileLower` and `secantLower` give fourth-root lower bounds
  for both conventions at horizon n+4n². The self-column in `secants` is zero.
  `commonMoments` bounds expected total squared error in the single-item
  checkpoint model. `affineBarrier`, `timeBarrier` and `fourthRoot` give the
  nearly affine upper barrier via coefficient clipping for positive sensitivity
  bounds. The abstract block version accepts any anchors with bounded drift.
* §7. `SecantTree.explicitFactors` and `allSecantUpper` cover all pairs
  of finite-universe turnstile streams in the Paper08 model. Chronological
  replacement gives suffix masks at fixed multiplicities. `prefixRows`,
  `prefixCovariance` and `secantPSD` give prefix-consistent domination.
  `fourthRootUpper` sets w = ⌊√T⌋+1 and L = ⌈log₂ T⌉ for squared cost
  16(w+1)(L+1)². The earlier lower bound uses the separate Slot indexing.
* §3. `Adaptive.likelihood` proves a normalized likelihood moment identity for
  predictable scalar Gaussian innovations. `adaptiveGaussian`, `adaptiveApprox`,
  `adaptiveOnline` and `innovationLaw` give pathwise-budget zCDP, approximate DP,
  prefix-event equality and the centered innovation law. `Calibration.zeroEpsilon`
  and `adaptiveTV` cover the second calibration. `Correlated.displacement`,
  `correlatedOnline` and `correlatedGaussian` treat predictable means in
  observed coordinates with a public triangular factor and triangular inverse.
* §4. `Shrinking.shrinkingPrivacy`, `shrinkingOnline`, `exactLoss`, `biasBound`,
  `shrinkingUpper` and `weightedUpper` construct a centered factor mechanism on
  the binary cube. They give offline and triangular upper bounds for the uniform
  and weighted programs. `MeanGap.secondMomentGap` and `varianceGap` prove the
  scalar mean inequalities by clipping, including pure privacy.
* §5. `Peeling.peelZCDP`, `peelTail`, `nonlinearPeeling` and `peelingRisk`
  use a finite-grid variant. A single exponential draw chooses an index and
  replacement by residual improvement. Indices may recur. The bounds cover
  simultaneous tails and expected squared maximum error for the row-oriented
  Hadamard workload. `AffineMean.affineLower` bounds the worst row error for
  affine means. `Amplify.amplify`, `repeatedLower` and `sylvesterRisk` use
  repeated inputs and group privacy for unrestricted row-risk lower bounds
  with explicit group overlap. Both lower bounds use the column convention.
* §6. `FiniteRisk.budgetIff` and `budgetCriterion` replace all privacy events
  by leaf slack variables. `representativeRounding` preserves prefix laws and
  privacy, with factor two coordinate error and factor four squared maximum
  risk. `Decision.exactIff` and `undecidable` reduce halting to the one-step
  exact-release decision problem over the natural numbers.
* The SpecAuditWitnesses sections retain the original examples and controls.
  New tests cover the dyadic bound, nonlinear feedback, biased final count,
  private peeling, a tight feedback budget, nonzero secants and failure of
  input-independent Hadamard estimates.

Still outside this development are the full norm and nuclear norm calculus,
general minimax risk and translation-rich corollaries, the logistic shrinking
lower bound and full weighted minimax characterization, the paper's exact
exponential–Laplace sampler, recursive cones, rational decision algorithm,
mesh approximation, duals, finite adaptive games, anonymous reduction,
private turnstile upper and item-level rates, flippancy and padding bounds,
common-law quantiles and further domain examples. The results are finite
inequalities. No asymptotic equivalence is asserted.
-/

@[expose] public section
noncomputable section
namespace DPTheory.CausalDiscrepancy
open MeasureTheory Finset
open scoped ENNReal

abbrev Mat (n : ℕ) := Fin n → Fin n → ℝ

def prefixMat (n : ℕ) : Mat n := fun i j => if j ≤ i then 1 else 0

def Triangular {n} (B : Mat n) : Prop := ∀ i j, i < j → B i j = 0

def Correlation {n} (Q : Mat n) : Prop :=
  (∀ i, Q i i = 1) ∧ (∀ i j, Q i j = Q j i) ∧
  (∀ i j, |Q i j| ≤ 1) ∧ ∀ v : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, v i * v j * Q i j

def gram {n} (E : Mat n) : Mat n := fun i j => ∑ k, E k i * E k j

/-- Uniform program at s = 1/√n, in feasibility form with unsquared budget t. -/
def Budget {n} (A B : Mat n) (t : ℝ) : Prop :=
  0 ≤ t ∧ (∃ (d : ℕ) (L R : Fin n → Fin d → ℝ),
    (∀ i j, B i j = ∑ k, L i k * R j k) ∧
    (∑ i, ∑ k, (L i k)^2) ≤ t^2 ∧ (∀ j, ∑ k, (R j k)^2 ≤ 1)) ∧
  ∀ Q : Mat n, Correlation Q → (∑ i, ∑ j, gram (A - B) i j * Q i j) ≤ n * t^2

theorem rankOne_budget {n} (u v : Fin n → ℝ) (q : ℝ)
    (hu : ∑ i, u i ^ 2 = q) (hv : ∀ i, v i ^ 2 ≤ 1)
    (he : (∑ i, ∑ j, |gram (prefixMat n - fun a b => u a * v b) i j|) ≤ n * q) :
    Budget (prefixMat n) (fun a b => u a * v b) (Real.sqrt q) := by
  have hq : 0 ≤ q := hu ▸ sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨Real.sqrt_nonneg _, ⟨1, fun i _ => u i, fun j _ => v j, ?_, ?_, ?_⟩, ?_⟩
  · simp
  · simp [Real.sq_sqrt hq, hu]
  · simpa using hv
  · intro Q hQ
    rw [Real.sq_sqrt hq]
    refine le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ => ?_) he
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hQ.2.2.1 i j)

def u4 : Fin 4 → ℝ := ![0.2, 0.5, 0.6, 0.7]
def v4 : Fin 4 → ℝ := ![1, 1, 1, 0.4]

set_option maxHeartbeats 1600000 in
theorem P4_certificate :
    (∑ i, u4 i ^ 2) = 1.14 ∧
    (∑ i, ∑ j, |gram (prefixMat 4 - fun a b => u4 a * v4 b) i j|) = 4 * 1.1386 ∧
    (1.14 : ℝ) < 25 / (2 + Real.sqrt 6)^2 ∧
    Budget (prefixMat 4) (fun a b => u4 a * v4 b) (Real.sqrt 1.14) := by
  have hu : (∑ i, u4 i ^ 2) = 1.14 := by norm_num [Fin.sum_univ_succ, u4]
  have he : (∑ i, ∑ j, |gram (prefixMat 4 - fun a b => u4 a * v4 b) i j|) =
      4 * 1.1386 := by
    norm_num [Fin.sum_univ_succ, gram, prefixMat, u4, v4]
  refine ⟨hu, he, ?_, rankOne_budget _ _ _ hu ?_ ?_⟩
  · rw [lt_div_iff₀ (by positivity)]
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 6 by norm_num), sq_nonneg (Real.sqrt 6 - 2.5)]
  · intro i
    fin_cases i <;> norm_num [v4]
  · rw [he]
    norm_num

theorem P2_certificate :
    Budget (prefixMat 2) (fun _ _ => 1/2) (Real.sqrt (1/2)) := by
  simpa using rankOne_budget (n := 2) (fun _ => 1/2) (fun _ => 1) (1/2)
    (by norm_num [Fin.sum_univ_succ]) (by norm_num)
    (by norm_num [Fin.sum_univ_succ, gram, prefixMat])

def total {n} (B : Mat n) := ∑ i, ∑ j, B i j

theorem dualTest {n} {A B : Mat n} {t d : ℝ} (hb : Budget A B t)
    (M : Mat n) (hd : 0 ≤ d)
    (hM : ∀ v : Fin n → ℝ, (∑ i, (∑ j, M i j * v j)^2) ≤ d * ∑ j, v j ^ 2)
    (hpair : (∑ i, ∑ j, M i j * B i j) = total B) :
    (total B)^2 ≤ t^2 * (d * n) := by
  obtain ⟨_, ⟨m,L,R,h,hl,hr⟩, _⟩ := hb
  let V := fun i k => ∑ j, M i j * R j k
  have hv : (∑ i, ∑ k, V i k ^ 2) ≤ d * n := by
    rw [sum_comm]
    calc
      _ ≤ ∑ k, d * ∑ j, R j k ^ 2 := sum_le_sum fun k _ => hM (fun j => R j k)
      _ ≤ d * n := by
        rw [← mul_sum, sum_comm]
        apply mul_le_mul_of_nonneg_left _ hd
        simpa using sum_le_sum (s := univ) (fun j _ => hr j)
  have eq : total B = ∑ i, ∑ k, L i k * V i k := by
    rw [← hpair]
    refine sum_congr rfl fun i _ => ?_
    simp only [h, V, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => by ring
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun p : Fin n × Fin m => L p.1 p.2)
    (fun p => V p.1 p.2)
  simp only [Fintype.sum_prod_type] at cs
  rw [eq]
  exact cs.trans (mul_le_mul hl hv (by positivity) (sq_nonneg _))

theorem onesTest {n} {A B : Mat n} {t : ℝ} (hb : Budget A B t) :
    (total A - total B)^2 ≤ (n * t)^2 := by
  have h := hb.2.2 (fun _ _ => 1) ⟨by simp, by simp, by simp, by
    intro v
    simp only [mul_one, ← mul_sum, ← sum_mul]
    exact mul_self_nonneg _⟩
  have he : (∑ i, ∑ j, gram (A - B) i j * 1) =
      ∑ k, (∑ i, (A k i - B k i)) ^ 2 := by
    simp only [gram, Pi.sub_apply, mul_one, sq]
    simp only [sum_mul]
    simp only [mul_sum]
    rw [sum_comm (f := fun k i => ∑ j, (A k i - B k i) * (A k j - B k j))]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [he] at h
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin n => (1:ℝ))
    (fun k => ∑ i, (A k i - B k i))
  simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at cs
  unfold total
  rw [← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  exact cs.trans ((mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans (by ring_nf; exact le_rfl))

def M4 : Mat 4 := ![![1,-1,0,0], ![1,1,-2,0], ![1,1,1,-1], ![1,1,1,1]]
def M2 : Mat 2 := ![![1,-1], ![1,1]]

theorem triangularPair {n} {B : Mat n} (hb : Triangular B) (M : Mat n)
    (hm : ∀ i j, j ≤ i → M i j = 1) : (∑ i, ∑ j, M i j * B i j) = total B := by
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rcases le_or_gt j i with h | h
  · rw [hm i j h, one_mul]
  · rw [hb i j h, mul_zero]

theorem P4_causal {B : Mat 4} {t} (ht : Triangular B) (hb : Budget (prefixMat 4) B t) :
    5 / (2 + Real.sqrt 6) ≤ t := by
  have h := dualTest hb M4 (d := 6) (by norm_num) (by
    intro v
    simp [Fin.sum_univ_succ, M4]
    nlinarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 3)])
    (triangularPair ht _ (by intro i j; fin_cases i <;> fin_cases j <;> norm_num [M4]))
  have r := onesTest hb
  have a : total (prefixMat 4) = 10 := by simp only [total, Fin.sum_univ_succ]; norm_num [prefixMat]
  rw [a] at r
  norm_num at h r
  have b : total B ≤ 2 * Real.sqrt 6 * t := by
    apply le_of_sq_le_sq _ (by have := hb.1; positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    linarith
  have c := le_of_sq_le_sq r (by have := hb.1; positivity)
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem P2_causal {B : Mat 2} {t} (ht : Triangular B) (hb : Budget (prefixMat 2) B t) :
    3/4 ≤ t := by
  have h := dualTest hb M2 (d := 2) (by norm_num) (by
    intro v
    simp [Fin.sum_univ_succ, M2]
    nlinarith)
    (triangularPair ht _ (by intro i j; fin_cases i <;> fin_cases j <;> norm_num [M2]))
  have r := onesTest hb
  have a : total (prefixMat 2) = 3 := by simp only [total, Fin.sum_univ_succ]; norm_num [prefixMat]
  rw [a] at r
  norm_num at h r
  have b : total B ≤ 2*t := le_of_sq_le_sq (by linarith) (by have := hb.1; positivity)
  linarith [le_of_sq_le_sq r (by have := hb.1; positivity)]

section Reconstruction

variable {X Y Z : Type} {m : ℕ} [MeasurableSpace Y] [MeasurableSpace Z]
variable {U : Fin m → X → X → Prop} {E : X → X → Prop} {ε δ β r : ℝ}

/-- Equality of probabilities of every measurable event determined by a released prefix.
U i x y means that the input prefixes visible through release i coincide. -/
def Online (U : Fin m → X → X → Prop) (P : X → Measure (Fin m → Y)) : Prop :=
  ∀ i x y, U i x y → ∀ S, MeasurableSet S →
    (∀ a b : Fin m → Y, (∀ j, j ≤ i → a j = b j) → (a ∈ S ↔ b ∈ S)) →
    P x S = P y S

theorem Online.transform {P : X → Measure (Fin m → Y)} (h : Online U P)
    (g : Fin m → Y → Z) (hg : ∀ i, Measurable (g i)) :
    Online U (fun x => (P x).map (fun a i => g i (a i))) := by
  intro i x y hxy S hs he
  have hm : Measurable (fun (a : Fin m → Y) i => g i (a i)) :=
    Measurable.of_eval fun j => (hg j).comp (measurable_pi_apply j)
  rw [Measure.map_apply hm hs, Measure.map_apply hm hs]
  exact h i x y hxy _ (hm hs) fun a b hab => he _ _ fun j hj => congrArg (g j) (hab j hj)

theorem privateMap {P : X → Measure Y} (h : ProbApproxDP P E ε δ)
    {g : Y → Z} (hg : Measurable g) :
    ProbApproxDP (fun x => (P x).map g) E ε δ := by
  refine ⟨fun x => ?_, h.2.1, h.2.2.1, h.2.2.2.postprocess_map hg⟩
  have := h.1 x
  exact ⟨by rw [Measure.map_apply hg MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

def success (f : X → Fin m → ℝ) (r : ℝ) (x : X) : Set (Fin m → ℝ) :=
  {z | ∀ i, |z i - f x i| ≤ r}

theorem success_measurable (f : X → Fin m → ℝ) (r : ℝ) (x : X) :
    MeasurableSet (success f r x) := by
  unfold success
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i =>
    measurableSet_le (show Measurable (fun z : Fin m → ℝ => |z i - f x i|) from ((continuous_apply i).sub continuous_const).abs.measurable) measurable_const

def Feasible (U : Fin m → X → X → Prop) (E : X → X → Prop)
    (f : X → Fin m → ℝ) (ε δ β r : ℝ) : Prop :=
  ∃ P : X → Measure (Fin m → ℝ), Online U P ∧ ProbApproxDP P E ε δ ∧
    ∀ x, ENNReal.ofReal (1-β) ≤ P x (success f r x)

def label (f : X → Fin m → ℝ) (r : ℝ) (i : Fin m) (z : ℝ) (x : X) : Bool :=
  if |z - f x i| ≤ r then true else false

theorem label_measurable (f : X → Fin m → ℝ) (r : ℝ) (i : Fin m) :
    Measurable (label f r i) := by
  refine Measurable.of_eval fun x => ?_
  exact Measurable.ite (measurableSet_le (show Measurable (fun z : ℝ => |z - f x i|) from (continuous_id.sub continuous_const).abs.measurable) measurable_const)
    measurable_const measurable_const

/-- A surviving leaf requires a common radius-r center at every node on its path. -/
def survives (f : X → Fin m → ℝ) (r : ℝ) (x : X) : Set (Fin m → X → Bool) :=
  {c | ∀ i, c i x = true ∧ ∃ z, label f r i z = c i}

def Tree (U : Fin m → X → X → Prop) (E : X → X → Prop)
    (f : X → Fin m → ℝ) (ε δ β r : ℝ) : Prop :=
  ∃ P : X → Measure (Fin m → X → Bool), Online U P ∧ ProbApproxDP P E ε δ ∧
    ∀ x, ENNReal.ofReal (1-β) ≤ P x (survives f r x)

theorem reconstruction [Fintype X] (f : X → Fin m → ℝ) :
    Feasible U E f ε δ β r ↔ Tree U E f ε δ β r := by
  classical
  constructor
  · rintro ⟨P,hp,hd,ha⟩
    have hm := label_measurable f r
    have hg : Measurable (fun (a : Fin m → ℝ) i => label f r i (a i)) :=
      Measurable.of_eval fun i => (hm i).comp (measurable_pi_apply i)
    refine ⟨_, hp.transform _ hm, privateMap hd hg, fun x => ?_⟩
    rw [Measure.map_apply hg (Set.toFinite _).measurableSet]
    refine (ha x).trans (measure_mono ?_)
    intro z hz i
    exact ⟨by simp [label, hz i], z i, rfl⟩
  · rintro ⟨P,hp,hd,ha⟩
    let g : Fin m → (X → Bool) → ℝ := fun i c =>
      if h : ∃ z, label f r i z = c then h.choose else 0
    have hm : ∀ i, Measurable (g i) := fun _ => measurable_of_finite _
    have hg : Measurable (fun (a : Fin m → X → Bool) i => g i (a i)) :=
      Measurable.of_eval fun i => (hm i).comp (measurable_pi_apply i)
    refine ⟨_, hp.transform _ hm, privateMap hd hg, fun x => ?_⟩
    rw [Measure.map_apply hg (success_measurable _ _ _)]
    refine (ha x).trans (measure_mono ?_)
    intro c hc i
    obtain ⟨hx, hex⟩ := hc i
    have eq : label f r i (g i (c i)) = c i := by
      simp only [g, dite_eq_left hex]
      exact hex.choose_spec
    rw [← eq] at hx
    simpa [label] using hx

end Reconstruction

section Encodings

variable {n : ℕ} {s η : ℝ}

def clip (s a : ℝ) := max (-s) (min s a)

lemma clip_bound (hs : 0 ≤ s) (a : ℝ) : |clip s a| ≤ s := by
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

lemma clip_dist (a b s : ℝ) : |clip s a - clip s b| ≤ |a - b| := by
  unfold clip
  rw [abs_le]
  have := le_abs_self (a-b)
  have := neg_le_abs (a-b)
  simp only [max_def, min_def]
  split_ifs <;> constructor <;> linarith

lemma subset_norm (w : Fin n → ℝ) (b : ℝ)
    (h : ∀ x : Finset (Fin n), |∑ j ∈ x, w j| ≤ b) :
    (∑ j, |w j|) ≤ 2*b := by
  rw [← sum_filter_add_sum_filter_not univ (fun j => 0 ≤ w j)]
  have hp := (abs_le.mp (h (univ.filter fun j => 0 ≤ w j))).2
  have hn := (abs_le.mp (h (univ.filter fun j => ¬0 ≤ w j))).1
  rw [sum_congr (s₁ := univ.filter fun j => 0 ≤ w j) rfl
    (fun j hj => abs_of_nonneg (mem_filter.mp hj).2)]
  rw [sum_congr (s₁ := univ.filter fun j => ¬0 ≤ w j) rfl
    (fun j hj => abs_of_neg (lt_of_not_ge (mem_filter.mp hj).2)), sum_neg_distrib]
  linarith

def Sensitive (g : Finset (Fin n) → ℝ) (s : ℝ) : Prop :=
  ∀ x j, j ∉ x → |g (insert j x) - g x| ≤ s

lemma from_empty {g : Finset (Fin n) → ℝ} (h : Sensitive g s) (x : Finset (Fin n)) :
    |g x - g ∅| ≤ x.card * s := by
  induction x using Finset.induction_on with
  | empty => simp
  | @insert j x hj ih =>
    rw [card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one]
    exact (abs_sub_le _ (g x) _).trans (by linarith [h x j hj])

def Approximates (g : Finset (Fin n) → ℝ) (a : ℝ) (A : Fin n → ℝ) (η : ℝ) :=
  ∀ x, |g x - a - ∑ j ∈ x, A j| ≤ η

lemma clipped_error {g : Finset (Fin n) → ℝ} {a : ℝ} {A : Fin n → ℝ}
    (hs : 0 ≤ s) (hg : Sensitive g s) (ha : Approximates g a A η) :
    (∑ j, |A j - clip s (A j)|) ≤ 4*η := by
  have h : ∀ x : Finset (Fin n), |∑ j ∈ x, A j| ≤ x.card * s + 2*η := by
    intro x
    have hz := abs_le.mp (ha ∅)
    simp only [sum_empty] at hz
    have hx := abs_le.mp (ha x)
    have hd := abs_le.mp (from_empty hg x)
    rw [abs_le]
    constructor <;> linarith
  let p := fun j => s < A j
  let q := fun j => A j < -s
  have e : ∀ j, |A j - clip s (A j)| =
      (if p j then A j - s else 0) + (if q j then -A j - s else 0) := by
    intro j
    simp only [clip, p, q, abs_eq_max_neg, max_def, min_def]
    split_ifs <;> linarith
  simp_rw [e]
  rw [sum_add_distrib, ← sum_filter, ← sum_filter, sum_sub_distrib, sum_sub_distrib,
    sum_neg_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  linarith [(abs_le.mp (h (univ.filter p))).2, (abs_le.mp (h (univ.filter q))).1]

lemma row_distance {g h : Finset (Fin n) → ℝ} {a b D : ℝ} {A B : Fin n → ℝ}
    (ha : Approximates g a A η) (hb : Approximates h b B η)
    (hd : ∀ x, |g x - h x| ≤ D) :
    (∑ j, |A j - B j|) ≤ 2 * (2*D + 4*η) := by
  apply subset_norm (fun j => A j - B j)
  intro x
  rw [sum_sub_distrib, abs_le]
  have h0 := abs_le.mp (ha ∅)
  have h1 := abs_le.mp (hb ∅)
  simp only [sum_empty] at h0 h1
  have h2 := abs_le.mp (ha x)
  have h3 := abs_le.mp (hb x)
  have h4 := abs_le.mp (hd x)
  have h5 := abs_le.mp (hd ∅)
  constructor <;> linarith

lemma residual {g h : Finset (Fin n) → ℝ} {a b D : ℝ} {A B : Fin n → ℝ}
    (hs : 0 ≤ s) (hg : Sensitive g s) (ha : Approximates g a A η)
    (hb : Approximates h b B η) (hd : ∀ x, |g x - h x| ≤ D) :
    (∑ j, (A j - clip s (B j))^2) ≤ 32*η^2 + 8*s*(2*D + 4*η) := by
  let e := fun j => |A j - clip s (A j)|
  have he : ∑ j, e j ≤ 4*η := clipped_error hs hg ha
  have hn : 0 ≤ 4*η := (sum_nonneg fun j _ => abs_nonneg _).trans he
  have hz : ∀ j, (A j - clip s (B j))^2 ≤ 8*η*e j + 4*s*|A j - B j| := by
    intro j
    have hj : e j ≤ 4*η :=
      (single_le_sum (f := e) (fun i _ => abs_nonneg _) (mem_univ j)).trans he
    have hk : |clip s (A j) - clip s (B j)| ≤ 2*s := by
      have ha' := abs_le.mp (clip_bound hs (A j))
      have hb' := abs_le.mp (clip_bound hs (B j))
      rw [abs_le]
      constructor <;> linarith
    have h1 := mul_le_mul hk (clip_dist (A j) (B j) s) (abs_nonneg _) (by linarith)
    rw [← sq, sq_abs] at h1
    have h2 := mul_le_mul_of_nonneg_right hj (show 0 ≤ e j from abs_nonneg _)
    dsimp [e] at h2 ⊢
    rw [← sq, sq_abs] at h2
    nlinarith [sq_nonneg ((A j - clip s (A j)) - (clip s (A j) - clip s (B j)))]
  apply (sum_le_sum (fun j _ => hz j)).trans
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  nlinarith [mul_le_mul_of_nonneg_left he hn, mul_le_mul_of_nonneg_left (row_distance ha hb hd) hs]

/-- A factorization with product of squared row and column budgets at most q. -/
def Factors {I J : Type} (A : I → J → ℝ) (q : ℝ) :=
  ∃ (D : Type) (_inst : Fintype D) (L : I → D → ℝ) (R : J → D → ℝ) (l r : ℝ),
    0 ≤ l ∧ 0 ≤ r ∧ l*r ≤ q ∧ (∀ i j, A i j = ∑ d, L i d * R j d) ∧
    (∀ i, ∑ d, L i d ^ 2 ≤ l) ∧ (∀ j, ∑ d, R j d ^ 2 ≤ r)

/-- Arbitrary checkpoint blocks, with D bounding drift to a block representative. -/
theorem affineBarrier {I : Type} {K : ℕ} (block : I → Fin K) (anchor : Fin K → I)
    (g : I → Finset (Fin n) → ℝ) (a : I → ℝ) (A : I → Fin n → ℝ)
    {D : ℝ} (hk : 0 < K) (hs : 0 < s) (hη : 0 ≤ η) (hD : 0 ≤ D)
    (hg : ∀ i, Sensitive (g i) s) (ha : ∀ i, Approximates (g i) (a i) (A i) η)
    (hd : ∀ i x, |g i x - g (anchor (block i)) x| ≤ D) :
    Factors A ((K*s^2 + (32*η^2 + 8*s*(2*D + 4*η))) * 2) := by
  let c := Real.sqrt (K*s^2)
  have hc : 0 < c := by unfold c; positivity
  have hc2 : c^2 = K*s^2 := Real.sq_sqrt (by positivity)
  let B := fun k j => clip s (A (anchor k) j)
  let L : I → Fin K ⊕ Fin n → ℝ := fun i =>
    Sum.elim (fun k => if block i = k then c else 0) (fun j => A i j - B (block i) j)
  let R : Fin n → Fin K ⊕ Fin n → ℝ := fun j =>
    Sum.elim (fun k => B k j / c) (fun u => if j = u then 1 else 0)
  refine ⟨Fin K ⊕ Fin n, inferInstance, L, R, K*s^2 + (32*η^2 + 8*s*(2*D + 4*η)),
    2, by positivity, by norm_num, le_rfl, ?_, ?_, ?_⟩
  · intro i j
    simp [Fintype.sum_sum_type, L, R, ite_mul, mul_ite]
    field_simp
    ring
  · intro i
    have hr := residual hs.le (hg i) (ha i) (ha (anchor (block i))) (hd i)
    simpa [Fintype.sum_sum_type, L, ite_pow, hc2, B] using
      add_le_add_right hr (K*s^2)
  · intro j
    have hb : ∑ k, B k j ^ 2 ≤ K*s^2 := by
      calc
        _ ≤ ∑ _ : Fin K, s^2 := sum_le_sum fun k _ => by
          simpa using pow_le_pow_left₀ (abs_nonneg _) (clip_bound hs.le (A (anchor k) j)) 2
        _ = _ := by simp
    have hr : ∑ k, (B k j / c)^2 ≤ 1 := by
      simp only [div_pow, ← sum_div]
      rw [div_le_iff₀ (by positivity), one_mul, hc2]
      exact hb
    simp [Fintype.sum_sum_type, R, ite_pow]
    linarith

theorem temporalDrift {T : ℕ} (g : Fin T → ℝ) {v : ℝ}
    (hv : ∀ (i j : Fin T), i.val + 1 = j.val → |g j - g i| ≤ v)
    (i j : Fin T) (hij : i ≤ j) : |g j - g i| ≤ (↑(j.val-i.val) : ℝ)*v := by
  suffices h : ∀ d : ℕ, ∀ k : Fin T, k.val = i.val + d → |g k - g i| ≤ d*v by
    exact h _ j (by omega)
  intro d
  induction d with
  | zero =>
    intro k hk
    have : k = i := Fin.ext (by omega)
    simp [this]
  | succ d ih =>
    intro k hk
    let u : Fin T := ⟨i.val + d, by omega⟩
    have h := ih u rfl
    have b := hv u k (by dsimp [u]; omega)
    rw [Nat.cast_succ]
    exact (abs_sub_le _ (g u) _).trans (by linarith)

/-- Squared γ₂ cost, for any covering K·L ≥ T (including the ceiling choice). -/
theorem timeBarrier {T K L : ℕ} (ht : 0 < T) (hl : 0 < L) (cover : T ≤ K*L)
    (g : Fin T → Finset (Fin n) → ℝ) (a : Fin T → ℝ) (A : Fin T → Fin n → ℝ)
    {v : ℝ} (hs : 0 < s) (hη : 0 ≤ η) (hv : 0 ≤ v)
    (hg : ∀ i, Sensitive (g i) s) (ha : ∀ i, Approximates (g i) (a i) (A i) η)
    (speed : ∀ (i j : Fin T), i.val + 1 = j.val → ∀ x, |g j x - g i x| ≤ v) :
    Factors A ((K*s^2 + (32*η^2 + 8*s*(2*(L*v) + 4*η))) * 2) := by
  have hk : 0 < K := Nat.pos_of_ne_zero (by intro h; simp [h] at cover; omega)
  let b := fun i : Fin T => (⟨i.val / L, (Nat.div_lt_iff_lt_mul hl).mpr
    (i.isLt.trans_le cover)⟩ : Fin K)
  let u := fun k : Fin K => (⟨min (k.val*L) (T-1), by omega⟩ : Fin T)
  refine affineBarrier b u g a A hk hs hη (by positivity) hg ha ?_
  intro i x
  have h1 := Nat.div_mul_le_self i.val L
  have hu : (u (b i)).val = i.val / L * L := by
    dsimp [u, b]
    exact min_eq_left (by omega)
  have he := temporalDrift (fun t => g t x) (fun j k h => speed j k h x)
    (u (b i)) i (by omega)
  apply he.trans
  apply mul_le_mul_of_nonneg_right _ hv
  apply Nat.cast_le.mpr
  have h2 := Nat.mod_add_div i.val L
  rw [Nat.mul_comm L] at h2
  have := Nat.mod_lt i.val hl
  omega

theorem fourthRoot {k : ℕ} (hk : 0 < k)
    (g : Fin (k*k) → Finset (Fin n) → ℝ) (a : Fin (k*k) → ℝ)
    (A : Fin (k*k) → Fin n → ℝ)
    (hg : ∀ i, Sensitive (g i) 1) (ha : ∀ i, Approximates (g i) (a i) (A i) 0)
    (speed : ∀ (i j : Fin (k*k)), i.val + 1 = j.val → ∀ x, |g j x - g i x| ≤ 1) :
    Factors A (34*k) := by
  convert timeBarrier (by positivity) hk (K := k) le_rfl g a A (by norm_num)
    le_rfl (by norm_num) hg ha speed using 1
  ring

end Encodings

section Overlap

variable {Y : Type} [MeasurableSpace Y] {μ ν : Measure Y} {ε δ β : ℝ}

def overlap (ε δ : ℝ) := 2*(1-δ)/(1+Real.exp ε)

lemma realPrivacy [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hd : 0 ≤ δ) (hp : EpsDeltaClose μ ν ε δ) {S : Set Y} (hs : MeasurableSet S) :
    μ.real S ≤ Real.exp ε * ν.real S + δ := by
  have h := (ENNReal.toReal_le_toReal (measure_ne_top μ S) (by finiteness)).mpr (hp S hs)
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_nonneg _), ENNReal.toReal_ofReal hd] at h
  exact h

theorem overlapMass [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hd : 0 ≤ δ) (hp : EpsDeltaClose μ ν ε δ) (hq : EpsDeltaClose ν μ ε δ) :
    overlap ε δ ≤ (μ ⊓ ν).real Set.univ := by
  have hf : (μ ⊓ ν) Set.univ ≠ ∞ :=
    ne_of_lt (lt_of_le_of_lt (Measure.le_iff.mp inf_le_left _ MeasurableSet.univ) (measure_lt_top μ _))
  rw [measureReal_def, ← ENNReal.ofReal_le_iff_le_toReal hf, Measure.inf_apply MeasurableSet.univ]
  apply le_sInf
  rintro _ ⟨t,rfl⟩
  rw [Set.inter_univ, Set.inter_univ, ENNReal.ofReal_le_iff_le_toReal (by finiteness),
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  let S := toMeasurable μ t
  have hs : MeasurableSet S := measurableSet_toMeasurable _ _
  have hx := realPrivacy hd hp hs.compl
  have hy := realPrivacy hd hq hs
  rw [measureReal_compl hs, measureReal_compl hs] at hx
  have hm : ν.real Sᶜ ≤ ν.real tᶜ := measureReal_mono (Set.compl_subset_compl.mpr
    (subset_toMeasurable μ t))
  rw [measureReal_compl hs] at hm
  have ht : μ.real S = μ.real t := by simp [S, measureReal_def]
  have hμ : μ.real Set.univ = 1 := by simp [measureReal_def]
  have hν : ν.real Set.univ = 1 := by simp [measureReal_def]
  change overlap ε δ ≤ μ.real t + ν.real tᶜ
  unfold overlap
  rw [div_le_iff₀ (by positivity)]
  rw [ht, hμ, hν] at hx
  rw [ht] at hy
  rw [hν] at hm
  nlinarith [mul_le_mul_of_nonneg_right hm (Real.exp_nonneg ε)]

lemma goodMass [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hd : 0 ≤ δ) (hp : EpsDeltaClose μ ν ε δ) (hq : EpsDeltaClose ν μ ε δ)
    {G H : Set Y} (hG : MeasurableSet G) (hH : MeasurableSet H)
    (hx : μ.real Gᶜ ≤ β) (hy : ν.real Hᶜ ≤ β) :
    max (overlap ε δ - 2*β) 0 ≤ (μ ⊓ ν).real (G ∩ H) := by
  let ρ := μ ⊓ ν
  have hl : ρ ≤ μ := inf_le_left
  have hr : ρ ≤ ν := inf_le_right
  have : IsFiniteMeasure ρ := ⟨lt_of_le_of_lt (Measure.le_iff.mp hl _ MeasurableSet.univ) (measure_lt_top μ _)⟩
  have h₁ : ρ.real Gᶜ ≤ β := (ENNReal.toReal_mono (measure_ne_top _ _)
    (Measure.le_iff.mp hl _ hG.compl)).trans hx
  have h₂ : ρ.real Hᶜ ≤ β := (ENNReal.toReal_mono (measure_ne_top _ _)
    (Measure.le_iff.mp hr _ hH.compl)).trans hy
  have h : ρ.real (G ∩ H)ᶜ ≤ β+β := by
    rw [Set.compl_inter]
    exact (measureReal_union_le _ _).trans (add_le_add h₁ h₂)
  rw [measureReal_compl (hG.inter hH)] at h
  have ho : overlap ε δ ≤ ρ.real Set.univ := overlapMass hd hp hq
  change _ ≤ ρ.real (G ∩ H)
  exact max_le (by linarith) measureReal_nonneg

def moment (μ : Measure Y) (G : Set Y) (z : Y → ℝ) (a : ℝ) :=
  ∫ y in G, (z y - a)^2 ∂μ

theorem pairPSD [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hd : 0 ≤ δ) (hp : EpsDeltaClose μ ν ε δ) (hq : EpsDeltaClose ν μ ε δ)
    {G H : Set Y} (hG : MeasurableSet G) (hH : MeasurableSet H)
    (hx : μ.real Gᶜ ≤ β) (hy : ν.real Hᶜ ≤ β)
    (z : Y → ℝ) (a b : ℝ)
    (hi : IntegrableOn (fun y => (z y - a)^2) G μ)
    (hj : IntegrableOn (fun y => (z y - b)^2) H ν) :
    max (overlap ε δ - 2*β) 0 * (a-b)^2 ≤ 2*(moment μ G z a + moment ν H z b) := by
  let ρ := (μ ⊓ ν).restrict (G ∩ H)
  have hl : ρ ≤ μ.restrict G := Measure.restrict_mono Set.inter_subset_left inf_le_left
  have hr : ρ ≤ ν.restrict H := Measure.restrict_mono Set.inter_subset_right inf_le_right
  have : IsFiniteMeasure ρ := ⟨lt_of_le_of_lt (Measure.le_iff.mp hl _ MeasurableSet.univ) (measure_lt_top _ _)⟩
  have hm : max (overlap ε δ - 2*β) 0 ≤ ρ.real Set.univ := by
    simpa [ρ, measureReal_def] using goodMass hd hp hq hG hH hx hy
  have h₁ := integral_mono_measure hl (Filter.Eventually.of_forall fun y => sq_nonneg (z y-a)) hi
  have h₂ := integral_mono_measure hr (Filter.Eventually.of_forall fun y => sq_nonneg (z y-b)) hj
  have hu := Integrable.mono_measure hi hl
  have hv := Integrable.mono_measure hj hr
  have h := integral_mono (integrable_const (μ := ρ) ((a-b)^2)) ((hu.add hv).const_mul 2)
    (fun y => by change (a-b)^2 ≤ 2*((z y-a)^2+(z y-b)^2); nlinarith [sq_nonneg (2*z y-a-b)])
  simp only [integral_const, smul_eq_mul, integral_const_mul, Pi.add_apply, integral_add hu hv] at h
  unfold moment
  linarith [mul_le_mul_of_nonneg_right hm (sq_nonneg (a-b))]

end Overlap

section Covariance
variable {X J I : Type} [Fintype I] [Fintype X] {ε δ β : ℝ}

def proj (v z : I → ℝ) : ℝ := ∑ i, v i * z i

def quadratic (P : X → Measure (I → ℝ)) (G : X → Set (I → ℝ))
    (f : X → I → ℝ) (x : X) (v : I → ℝ) :=
  moment (P x) (G x) (proj v) (proj v (f x))

/-- The common covariance inequality evaluated on an arbitrary test vector.
The marginal condition is stated by testing against all real functions on X. -/
theorem commonCovariance {E : X → X → Prop} {P : X → Measure (I → ℝ)}
    (priv : ProbApproxDP P E ε δ) (symm : ∀ x y, E x y → E y x)
    (f : X → I → ℝ) (G : X → Set (I → ℝ)) (hG : ∀ x, MeasurableSet (G x))
    (good : ∀ x, (P x).real (G x)ᶜ ≤ β)
    (π : X → ℝ) (p : J → X → X → ℝ) (B : J → I → ℝ)
    (pos : ∀ j x y, 0 ≤ p j x y) (mass : ∀ j, (∑ x, ∑ y, p j x y) = 1)
    (marginal : ∀ j (w : X → ℝ),
      (∑ x, ∑ y, p j x y * (w x + w y)) = 2 * ∑ x, π x * w x)
    (support : ∀ j x y, 0 < p j x y → E x y ∧ f x - f y = B j)
    (v : I → ℝ) (hi : ∀ x, IntegrableOn (fun z => (proj v z - proj v (f x))^2) (G x) (P x))
    (j : J) :
    max (overlap ε δ - 2*β) 0 * (proj v (B j))^2 ≤
      4 * ∑ x, π x * quadratic P G f x v := by
  let w := fun x => quadratic P G f x v
  let c := max (overlap ε δ - 2*β) 0 * (proj v (B j))^2
  have he : ∀ x y, p j x y * c ≤ 2 * (p j x y * (w x + w y)) := by
    intro x y
    rcases (pos j x y).eq_or_lt with h | h
    · simp [← h]
    obtain ⟨e, diff⟩ := support j x y h
    have := priv.1 x
    have := priv.1 y
    have hd := priv.2.2.2
    have t := pairPSD priv.2.2.1 (hd x y e) (hd y x (symm x y e)) (hG x) (hG y)
      (good x) (good y) (proj v) (proj v (f x)) (proj v (f y)) (hi x) (hi y)
    have hv : proj v (B j) = proj v (f x) - proj v (f y) := by
      simp [← diff, proj, mul_sub, sum_sub_distrib]
    dsimp [c]
    rw [hv, mul_left_comm 2]
    exact mul_le_mul_of_nonneg_left t h.le
  have h := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ) fun y _ => he x y
  simp only [← sum_mul, ← mul_sum, mass, one_mul, marginal] at h
  change c ≤ 4 * ∑ x, π x * w x
  linarith

end Covariance

section Domain

variable {I : Type} [Fintype I]

/-- Column representation of a real sign Hadamard matrix. -/
def Had (H : I → I → ℝ) : Prop :=
  (∀ j i, (H j i)^2 = 1) ∧
  ∀ z, (∑ j, (proj (H j) z)^2) = Fintype.card I * ∑ i, (z i)^2

def doubleH (H : I → I → ℝ) : I ⊕ I → I ⊕ I → ℝ :=
  Sum.elim (fun j => Sum.elim (H j) (H j)) (fun j => Sum.elim (H j) (-H j))

theorem Had.double {H : I → I → ℝ} (h : Had H) : Had (doubleH H) := by
  constructor
  · intro j i
    cases j <;> cases i <;> simp [doubleH, h.1]
  · intro z
    let x := fun i => z (Sum.inl i)
    let y := fun i => z (Sum.inr i)
    have hx := h.2 x
    have hy := h.2 y
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.card_sum, Nat.cast_add]
    rw [← sum_add_distrib]
    calc
      _ = ∑ j, (2*(proj (H j) x)^2 + 2*(proj (H j) y)^2) := by
        refine sum_congr rfl fun j _ => ?_
        simp [proj, doubleH, Fintype.sum_sum_type, x, y, sum_neg_distrib]
        ring
      _ = _ := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, hx, hy]
        dsimp [x,y]
        ring

theorem sylvester (q : ℕ) :
    ∃ (I : Type) (_inst : Fintype I) (H : I → I → ℝ), Fintype.card I = 2^q ∧ Had H := by
  induction q with
  | zero =>
    exact ⟨Unit, inferInstance, fun _ _ => 1, by simp, by simp [Had, proj]⟩
  | succ q ih =>
    obtain ⟨I, inst, H, hc, hh⟩ := ih
    exact ⟨I ⊕ I, inferInstance, doubleH H, by simp [hc, pow_succ, Nat.mul_two], hh.double⟩

def goodBox (a : I → ℝ) (r : ℝ) := {z : I → ℝ | ∀ i, |z i - a i| ≤ r}

lemma box_measurable (a : I → ℝ) (r : ℝ) : MeasurableSet (goodBox a r) := by
  unfold goodBox
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i =>
    measurableSet_le (show Measurable (fun z : I → ℝ => |z i - a i|) from
      ((continuous_apply i).sub continuous_const).abs.measurable) measurable_const

theorem hadMoments {H : I → I → ℝ} (hh : Had H) (μ : Measure (I → ℝ))
    [IsProbabilityMeasure μ] (a : I → ℝ) (r : ℝ) :
    (∀ j, IntegrableOn (fun z => (proj (H j) z - proj (H j) a)^2) (goodBox a r) μ) ∧
    (∑ j, moment μ (goodBox a r) (proj (H j)) (proj (H j) a)) ≤
      (Fintype.card I : ℝ)^2 * r^2 := by
  let w := fun j z => (proj (H j) z - proj (H j) a)^2
  let C := (Fintype.card I : ℝ)^2 * r^2
  have hb : ∀ z ∈ goodBox a r, ∑ j, w j z ≤ C := by
    intro z hz
    have h := hh.2 (z-a)
    have hu : ∑ i, ((z-a) i)^2 ≤ ∑ _ : I, r^2 := by
      apply sum_le_sum
      intro i _
      simpa using pow_le_pow_left₀ (abs_nonneg _) (hz i) 2
    have eq : ∀ j, w j z = proj (H j) (z-a)^2 := by
      intro j
      simp [w, proj, mul_sub, sum_sub_distrib]
    simp_rw [eq]
    rw [h]
    apply (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)).trans
    simp [C, sq, mul_assoc]
  have hi : ∀ j, IntegrableOn (w j) (goodBox a r) μ := by
    intro j
    apply IntegrableOn.of_bound (measure_lt_top _ _) _ C
    · filter_upwards [ae_restrict_mem (box_measurable a r)] with z hz
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ w j z from sq_nonneg _)]
      exact (single_le_sum (f := fun k => w k z) (fun k _ => sq_nonneg _) (mem_univ j)).trans (hb z hz)
    · apply Continuous.aestronglyMeasurable
      unfold w proj
      fun_prop
  refine ⟨hi, ?_⟩
  let ρ := μ.restrict (goodBox a r)
  have hi' : ∀ j ∈ univ, Integrable (w j) ρ := fun j _ => hi j
  have hbound : (fun z => ∑ j, w j z) ≤ᵐ[ρ] fun _ => C :=
    (ae_restrict_mem (box_measurable a r)).mono hb
  have h := integral_mono_ae (integrable_finsetSum univ hi') (integrable_const C) hbound
  rw [integral_finsetSum _ hi', integral_const, smul_eq_mul] at h
  have hm : ρ.real Set.univ ≤ 1 := by
    simp only [ρ, measureReal_def, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one
  exact h.trans (mul_le_of_le_one_left (by unfold C; positivity) hm)

variable [DecidableEq I]

def toggle (j : I) (x : I → Bool) : I → Bool := fun i => if i = j then !(x i) else x i

omit [Fintype I] in
lemma toggle_twice (j : I) (x : I → Bool) : toggle j (toggle j x) = x := by
  ext i
  by_cases h : i = j <;> simp [toggle, h]

def cubeEdge (x y : I → Bool) : Prop := ∃ j, toggle j x = y

def hard (H : I → I → ℝ) (x : I → Bool) (i : I) := ∑ j, if x j then H j i else 0

lemma hard_diff (H : I → I → ℝ) (x : I → Bool) (j i : I) :
    hard H x i - hard H (toggle j x) i = (if x j then 1 else -1 : ℝ) * H j i := by
  unfold hard
  rw [← sum_sub_distrib, sum_eq_single j]
  · cases h : x j <;> simp [toggle, h]
  · intro k _ h
    simp [toggle, h]
  · simp

lemma projected_flip {H : I → I → ℝ} (hh : Had H) (x : I → Bool) (j : I) :
    (proj (H j) (hard H x) - proj (H j) (hard H (toggle j x)))^2 =
      (Fintype.card I : ℝ)^2 := by
  unfold proj
  rw [← sum_sub_distrib]
  simp_rw [← mul_sub, hard_diff]
  cases h : x j <;> simp [← sq, hh.1]

theorem cubeLower [Nonempty I] {H : I → I → ℝ} (hh : Had H)
    {P : (I → Bool) → Measure (I → ℝ)} {ε δ β r : ℝ}
    (priv : ProbApproxDP P cubeEdge ε δ)
    (acc : ∀ x, (P x).real (goodBox (hard H x) r)ᶜ ≤ β) :
    max (overlap ε δ - 2*β) 0 * Fintype.card I ≤ 4*r^2 := by
  let N := (Fintype.card I : ℝ)
  let c := max (overlap ε δ - 2*β) 0
  let G := fun x => goodBox (hard H x) r
  let w := fun x j => moment (P x) (G x) (proj (H j)) (proj (H j) (hard H x))
  have edge : ∀ j x, c*N^2 ≤ 2*(w x j + w (toggle j x) j) := by
    intro j x
    let y := toggle j x
    have := priv.1 x
    have := priv.1 y
    have dp := priv.2.2.2
    have h := pairPSD priv.2.2.1 (dp x y ⟨j,rfl⟩) (dp y x ⟨j,toggle_twice _ _⟩)
      (box_measurable _ _) (box_measurable _ _) (acc x) (acc y) (proj (H j))
      (proj (H j) (hard H x)) (proj (H j) (hard H y))
      ((hadMoments hh (P x) (hard H x) r).1 j) ((hadMoments hh (P y) (hard H y) r).1 j)
    rw [show y = toggle j x from rfl, projected_flip hh] at h
    exact h
  let M := (Fintype.card (I → Bool) : ℝ)
  have col : ∀ j, M*(c*N^2) ≤ 4 * ∑ x, w x j := by
    intro j
    let e : Equiv.Perm (I → Bool) := ⟨toggle j, toggle j, toggle_twice j, toggle_twice j⟩
    have h := sum_le_sum (s := univ) (fun x _ => edge j x)
    have he : (∑ x, w (toggle j x) j) = ∑ x, w x j := Equiv.sum_comp e (fun x => w x j)
    rw [sum_const, card_univ, nsmul_eq_mul, ← mul_sum, sum_add_distrib, he] at h
    dsimp [M]
    linarith
  have ht := sum_le_sum (s := univ) (fun j _ => col j)
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_sum, sum_comm] at ht
  have row : ∀ x, (∑ j, w x j) ≤ N^2*r^2 := by
    intro x
    have := priv.1 x
    exact (hadMoments hh (P x) (hard H x) r).2
  have hu := sum_le_sum (s := univ) fun x _ => row x
  rw [sum_const, card_univ, nsmul_eq_mul] at hu
  have hN : 0 < N := by unfold N; positivity
  have hM : 0 < M := by unfold M; positivity
  change N * (M * (c*N^2)) ≤ _ at ht
  change _ ≤ M * (N^2*r^2) at hu
  change c*N ≤ _
  apply le_of_mul_le_mul_left _ (show 0 < M*N^2 by positivity)
  linarith


/-- The selected bit with its column index public. -/
def selected (H : I → I → ℝ) (x : I × Bool) (i : I) := if x.2 then H x.1 i else 0

def headerEdge (x y : I × Bool) := x.1 = y.1 ∧ x.2 ≠ y.2

def differences {X : Type} (E : X → X → Prop) (f : X → I → ℝ) :=
  {z | ∃ x y, E x y ∧ f x - f y = z}

omit [Fintype I] [DecidableEq I] in
lemma selected_diff (H : I → I → ℝ) (j : I) (b : Bool) (i : I) :
    selected H (j,b) i - selected H (j,!b) i = (if b then 1 else -1 : ℝ) * H j i := by
  cases b <;> simp [selected]

theorem sameDirections (H : I → I → ℝ) :
    differences cubeEdge (hard H) = differences headerEdge (selected H) := by
  ext z
  constructor
  · rintro ⟨x,_,⟨j,rfl⟩,rfl⟩
    refine ⟨(j,x j), (j,!(x j)), ⟨rfl, by simp⟩, ?_⟩
    ext i
    exact (selected_diff H j (x j) i).trans (hard_diff H x j i).symm
  · rintro ⟨⟨j,b⟩,⟨k,c⟩,⟨e,h⟩,rfl⟩
    change j = k at e
    subst k
    change b ≠ c at h
    have hc : c = !b := by cases b <;> cases c <;> simp_all
    subst c
    refine ⟨fun _ => b, _, ⟨j,rfl⟩, ?_⟩
    ext i
    exact (hard_diff H (fun _ => b) j i).trans (selected_diff H j b i).symm

def mid (H : I → I → ℝ) (x : I × Bool) (i : I) := H x.1 i / 2

omit [DecidableEq I] in
theorem headerUpper {H : I → I → ℝ} (hh : Had H) :
    ProbPureDP (fun x => Measure.dirac (mid H x)) headerEdge 0 ∧
    ∀ x, (Measure.dirac (mid H x)).real (goodBox (selected H x) (1/2))ᶜ = 0 := by
  constructor
  · refine ⟨fun _ => inferInstance, le_rfl, ?_⟩
    intro x y he S _
    have eq : mid H x = mid H y := by unfold mid; rw [he.1]
    simp [eq]
  · intro x
    have hm : mid H x ∈ goodBox (selected H x) (1/2) := by
      intro i
      apply le_of_sq_le_sq _ (by norm_num)
      rw [sq_abs]
      unfold mid selected
      split <;> nlinarith [hh.1 x.1 i]
    rw [measureReal_def, Measure.dirac_apply' _ (box_measurable _ _).compl,
      Set.indicator_of_notMem (show mid H x ∉ (goodBox (selected H x) (1/2))ᶜ from not_not.mpr hm)]
    simp

def mask (H : I → I → ℝ) (i j : I) := (H j i + 1)/2

omit [DecidableEq I] in
theorem checkpointLower [Nonempty I] {H : I → I → ℝ} (hh : Had H)
    {q : ℝ} (hf : Factors (mask H) q) :
    (Fintype.card I : ℝ) - 2 ≤ 8*q := by
  obtain ⟨D,inst,L,R,l,r,_,hr,hq,hf,hl,hR⟩ := hf
  let N := (Fintype.card I : ℝ)
  let V := fun j d => proj (H j) (fun i => L i d)
  let p := fun j => proj (H j) (fun i => mask H i j)
  let b := fun j => proj (H j) (fun _ => 1)
  have he : ∀ j, 2*p j = N + b j := by
    intro j
    have hu : N = ∑ _ : I, (1 : ℝ) := by simp [N]
    unfold p b proj
    rw [hu, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    unfold mask
    nlinarith [hh.1 j i]
  have hp : ∀ j, p j = ∑ d, V j d * R j d := by
    intro j
    simp only [p, V, proj, hf, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun d _ => sum_congr rfl fun i _ => by ring
  have ht : ∀ j, N^2 ≤ 8*((∑ d, V j d ^ 2)*r) + 2*b j ^ 2 := by
    intro j
    have cs := sum_mul_sq_le_sq_mul_sq univ (V j) (R j)
    rw [← hp] at cs
    have hu := cs.trans (mul_le_mul_of_nonneg_left (hR j) (by positivity))
    have hj : N = 2*p j - b j := by linarith [he j]
    rw [hj]
    nlinarith [sq_nonneg (2*p j + b j)]
  have hb : ∑ j, b j ^ 2 = N^2 := by
    simpa [b, N, sq] using hh.2 (fun _ => 1)
  have hv : (∑ j, ∑ d, V j d ^ 2) ≤ N*(N*l) := by
    rw [sum_comm]
    unfold V
    simp_rw [hh.2]
    rw [← mul_sum, sum_comm]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    simpa [N] using sum_le_sum (s := univ) (fun i _ => hl i)
  have h := sum_le_sum (s := univ) (fun j _ => ht j)
  rw [sum_const, card_univ, nsmul_eq_mul, sum_add_distrib, ← mul_sum, ← mul_sum,
    ← sum_mul, hb] at h
  have hn : 0 < N := by unfold N; positivity
  change N*N^2 ≤ _ at h
  change N-2 ≤ _
  apply le_of_mul_le_mul_left _ (show 0 < N^2 by positivity)
  linarith [mul_le_mul_of_nonneg_right hv hr, mul_le_mul_of_nonneg_left hq (sq_nonneg N)]

end Domain

section CheckpointPrivacy
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Every item starts with its private bit. For each row and each sign, temporarily
insert one extra copy of each item of the opposite sign, read, and undo the copies. -/
def copies (H : I → I → ℝ) (x : I → Bool) (i : I) (b : Bool) (j : I) : ℕ :=
  (if x j then 1 else 0) + (if H j i = (if b then 1 else -1) then 0 else 1)

def distinct (H : I → I → ℝ) (x : I → Bool) (i : I) (b : Bool) : ℝ :=
  ∑ j, if 0 < copies H x i b j then (1:ℝ) else 0

def recover (H : I → I → ℝ) (z : I → Bool → ℝ) (i : I) :=
  z i true - z i false + ∑ j, H j i

omit [DecidableEq I] in
theorem recover_exact {H : I → I → ℝ} (hh : Had H) (x : I → Bool) :
    recover H (distinct H x) = hard H x := by
  ext i
  unfold recover distinct hard
  rw [← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have h : H j i = 1 ∨ H j i = -1 := by
    exact sq_eq_one_iff.mp (hh.1 j i)
  rcases h with h | h <;> cases hx : x j <;> norm_num [copies, h, hx]

/-- Two checkpoints per Hadamard row, at most n + 4n² slots including all undos. -/
theorem checkpointPrivacy [Nonempty I] {H : I → I → ℝ} (hh : Had H)
    {P : (I → Bool) → Measure (I → Bool → ℝ)} {ε δ β r : ℝ}
    (priv : ProbApproxDP P cubeEdge ε δ)
    (acc : ∀ x, (P x).real {z | ∀ i b, |z i b - distinct H x i b| ≤ r}ᶜ ≤ β) :
    max (overlap ε δ - 2*β) 0 * Fintype.card I ≤ 16*r^2 := by
  have hm : Measurable (recover H) := by
    unfold recover
    fun_prop
  have ha : ∀ x, ((P x).map (recover H)).real (goodBox (hard H x) (2*r))ᶜ ≤ β := by
    intro x
    have := priv.1 x
    rw [measureReal_def, Measure.map_apply hm (box_measurable _ _).compl]
    apply le_trans _ (acc x)
    refine measureReal_mono ?_
    intro z hz h
    apply hz
    intro i
    rw [← recover_exact hh x]
    have h₁ := abs_le.mp (h i true)
    have h₂ := abs_le.mp (h i false)
    unfold recover
    rw [abs_le]
    constructor <;> linarith
  linarith [cubeLower hh (privateMap priv hm) ha]

end CheckpointPrivacy

section SpecAuditWitnesses

theorem strictGaps :
    (∃ B : Mat 4, Budget (prefixMat 4) B (Real.sqrt 1.14) ∧ ¬ Triangular B) ∧
    (∃ B : Mat 2, Budget (prefixMat 2) B (Real.sqrt (1/2)) ∧ ¬ Triangular B) := by
  refine ⟨⟨_, P4_certificate.2.2.2, fun ht => ?_⟩, ⟨_, P2_certificate, fun ht => ?_⟩⟩
  · have h := pow_le_pow_left₀ (by positivity) (P4_causal ht P4_certificate.2.2.2) 2
    rw [div_pow, Real.sq_sqrt (by norm_num)] at h
    linarith [P4_certificate.2.2.1]
  · have h := pow_le_pow_left₀ (by norm_num) (P2_causal ht P2_certificate) 2
    rw [Real.sq_sqrt (by norm_num)] at h
    norm_num at h

theorem separation1024 :
    ∃ (I : Type) (_inst : Fintype I) (_dec : DecidableEq I) (H : I → I → ℝ),
      Fintype.card I = 1024 ∧ Had H ∧
      differences cubeEdge (hard H) = differences headerEdge (selected H) ∧
      ProbPureDP (fun x => Measure.dirac (mid H x)) headerEdge 0 ∧
      (∀ x, (Measure.dirac (mid H x)).real (goodBox (selected H x) (1/2))ᶜ = 0) ∧
      (∀ P, ProbApproxDP P cubeEdge (Real.log 3) 0 →
        ¬ ∀ x, (P x).real (goodBox (hard H x) 10)ᶜ ≤ 1/100) ∧
      (∀ q, Factors (mask H) q → 127 < q) ∧
      (∀ P, ProbApproxDP P cubeEdge (Real.log 3) 0 →
        ¬ ∀ x, (P x).real {z : I → Bool → ℝ | ∀ i b, |z i b - distinct H x i b| ≤ 5}ᶜ ≤ 1/100) := by
  classical
  obtain ⟨I, inst, H, hc, hh⟩ := sylvester 10
  norm_num at hc
  have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  refine ⟨I, inst, inferInstance, H, hc, hh, sameDirections H, (headerUpper hh).1,
    (headerUpper hh).2, ?_, ?_, ?_⟩
  · intro P hp ha
    have h := cubeLower hh hp ha
    norm_num [hc, overlap, Real.exp_log (by norm_num : (0:ℝ) < 3), max_def] at h
  · intro q hq
    have h := checkpointLower hh hq
    rw [hc] at h
    norm_num at h
    linarith
  · intro P hp ha
    have h := checkpointPrivacy hh hp ha
    norm_num [hc, overlap, Real.exp_log (by norm_num : (0:ℝ) < 3), max_def] at h

theorem zeroFails :
    ¬ ProbApproxDP (fun _ : Bool => (0 : Measure Bool)) (fun _ _ => True) 1 0 := by
  intro h
  have h1 := (h.1 true).measure_univ
  simp at h1

theorem identityFails (ε δ : ℝ) (h : δ < 1) :
    ¬ ProbApproxDP (fun b : Bool => Measure.dirac b) (fun _ _ => True) ε δ := by
  intro hp
  exact deterministic_not_approxDP (f := id) (Adj := fun _ _ => True)
    (x := true) (y := false) trivial (by decide) ε h hp.2.2.2

def visible (i : Fin 2) (x y : Fin 2 → Bool) := ∀ j, j ≤ i → x j = y j

theorem futureFails :
    ¬ Online visible (fun x => Measure.dirac (fun _ : Fin 2 => x 1)) := by
  intro h
  let S := {z : Fin 2 → Bool | z 0 = true}
  have hs : MeasurableSet S := (Set.toFinite _).measurableSet
  have he := h 0 ![false,true] ![false,false] (by
    intro j hj
    have : j = 0 := by omega
    subst j
    rfl) S hs (by intro a b hab; simp [S, hab 0 le_rfl])
  rw [Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs] at he
  simp [Set.indicator, S] at he

abbrev Count := Fin 1025
def countQ (x : Count) : ℤ := x.val
def countEdge (x y : Count) := |countQ x - countQ y| ≤ 1
def countPrefix (i : Fin 2) (x y : Count) := i = 0 ∨ x = y
def release (k : ℤ) : Fin 2 → ℝ := ![0, (k : ℝ)]
def countWork (x : Count) := release (countQ x)
lemma logTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
def noisy (x : Count) := (discLapMech countQ 1 (by decide) _ logTwo x).toMeasure.map release

theorem sublinearWitness :
    Online countPrefix noisy ∧ ProbPureDP noisy countEdge (Real.log 2) ∧
    ∀ x, ENNReal.ofReal (1-1/100) ≤ noisy x (success countWork 7 x) := by
  have hm : Measurable release := measurable_of_countable _
  have dp : PureDP noisy countEdge (Real.log 2) :=
    (discLapMech_pureDP (q := countQ) (Adj := countEdge) (Δ := 1) (by decide)
      logTwo (fun _ _ h => h)).postprocess_map hm
  have prob : ∀ x, IsProbabilityMeasure (noisy x) := by
    intro x
    exact ⟨by unfold noisy; rw [Measure.map_apply hm MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  refine ⟨?_, ⟨prob,logTwo.le,dp⟩, ?_⟩
  · intro i x y h S hS he
    rcases h with rfl | rfl
    · have hpre : ∀ k, release k ∈ S ↔ release 0 ∈ S := by
        intro k
        apply he
        intro j hj
        have : j = 0 := by omega
        subst j
        rfl
      unfold noisy
      rw [Measure.map_apply hm hS, Measure.map_apply hm hS]
      by_cases h : release 0 ∈ S
      · have : release ⁻¹' S = Set.univ := Set.eq_univ_of_forall (fun k => (hpre k).mpr h)
        rw [this, measure_univ, measure_univ]
      · have : release ⁻¹' S = ∅ := Set.eq_empty_of_forall_notMem (fun k hk => h ((hpre k).mp hk))
        rw [this, measure_empty, measure_empty]
    · rfl
  · intro x
    have := prob x
    have hb : noisy x (success countWork 7 x)ᶜ ≤ ENNReal.ofReal (1/100) := by
      unfold noisy discLapMech
      rw [Measure.map_apply hm (success_measurable _ _ _).compl,
        PMF.toMeasure_map_apply _ _ _ (measurable_of_countable _) (hm (success_measurable _ _ _).compl)]
      apply le_trans _ ((discLapPMF_tail_eq
        (div_pos logTwo (Nat.cast_pos.mpr (show 0 < (1:ℕ) by decide))) 7).le.trans
        (ENNReal.ofReal_le_ofReal (by norm_num [Real.exp_neg, Real.exp_log])))
      apply measure_mono
      intro k hk
      change (↑(7:ℕ) : ℤ) < |k|
      by_contra! h
      apply hk
      intro i
      change |release (countQ x + k) i - release (countQ x) i| ≤ 7
      fin_cases i
      · norm_num [release]
      · simp [release]
        exact_mod_cast h
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
    rw [ENNReal.toReal_ofReal (by norm_num)] at h
    change (noisy x).real (success countWork 7 x)ᶜ ≤ _ at h
    rw [measureReal_compl (success_measurable _ _ _)] at h
    rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one] at h
    linarith

theorem noConstant (μ : Measure (Fin 2 → ℝ)) [IsProbabilityMeasure μ] :
    ¬ ∀ x, ENNReal.ofReal (1-1/100) ≤ μ (success countWork 7 x) := by
  intro h
  have hd : Disjoint (success countWork 7 0) (success countWork 7 1024) := by
    apply Set.disjoint_left.mpr
    intro z hz hw
    have h0 := abs_le.mp (hz 1)
    have h1 := abs_le.mp (hw 1)
    norm_num [countWork, countQ, release] at h0 h1
    linarith
  have hp : ∀ x, 1-1/100 ≤ μ.real (success countWork 7 x) :=
    fun x => (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp (h x)
  have hu : μ.real (success countWork 7 0 ∪ success countWork 7 1024) ≤ 1 :=
    (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one
  rw [measureReal_union hd (success_measurable _ _ _)] at hu
  linarith [hp 0, hp 1024]

theorem treeWitness : Tree countPrefix countEdge countWork (Real.log 2) 0 (1/100) 7 := by
  obtain ⟨ho, ⟨hn, he, hp⟩, ha⟩ := sublinearWitness
  exact (reconstruction countWork).mp ⟨noisy, ho, ⟨hn,he,le_rfl,hp.approxDP⟩,ha⟩

end SpecAuditWitnesses

section LinearTest
open scoped Classical
variable {Y : Type} [Fintype Y]

def mass (p : Y → ℝ) (S : Set Y) := ∑ y ∈ S.toFinset, p y

lemma realMass [MeasurableSpace Y] [MeasurableSingletonClass Y] (μ : Measure Y)
    [IsProbabilityMeasure μ] (S : Set Y) : mass (fun y => μ.real {y}) S = μ.real S := by
  have hd : Set.PairwiseDisjoint (↑S.toFinset) (fun y => ({y} : Set Y)) := by
    intro x _ y _ h
    exact Set.disjoint_singleton.mpr h
  have h := measureReal_biUnion_finset (μ := μ) hd (fun y _ => measurableSet_singleton y)
  rw [mass, ← h]
  simp

lemma realizeMass [MeasurableSpace Y] [MeasurableSingletonClass Y] (p : Y → ℝ)
    (hp : ∀ y, 0 ≤ p y) (hu : mass p Set.univ = 1) :
    ∃ μ : Measure Y, IsProbabilityMeasure μ ∧ ∀ S, μ.real S = mass p S := by
  have hn : ∑ y, ENNReal.ofReal (p y) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ => hp y)]
    simp [mass] at hu
    rw [hu, ENNReal.ofReal_one]
  let P := PMF.ofFintype (fun y => ENNReal.ofReal (p y)) hn
  refine ⟨P.toMeasure, inferInstance, fun S => ?_⟩
  rw [← realMass]
  have h : (fun y => P.toMeasure.real {y}) = p := by
    ext y
    rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    exact ENNReal.toReal_ofReal (hp y)
  rw [h]

abbrev Leaf (X : Type) (m : ℕ) := Fin m → X → Bool

/-- Expanded finite feasibility system. The DP rows enumerate leaf events, including
the maximizing hockey-stick event. Prefix rows sum the descendant leaf weights. -/
def LeafLP {X : Type} [Fintype X] {m : ℕ} (U : Fin m → X → X → Prop)
    (E : X → X → Prop) (f : X → Fin m → ℝ) (ε δ β r : ℝ) : Prop :=
  0 ≤ ε ∧ 0 ≤ δ ∧ ∃ p : X → Leaf X m → ℝ,
    (∀ x y, 0 ≤ p x y) ∧ (∀ x, mass (p x) Set.univ = 1) ∧
    (∀ x, 1-β ≤ mass (p x) (survives f r x)) ∧
    (∀ x y, E x y → ∀ S, mass (p x) S ≤ Real.exp ε * mass (p y) S + δ) ∧
    (∀ i x y, U i x y → ∀ S : Set (Leaf X m),
      (∀ a b : Leaf X m, (∀ j, j ≤ i → a j = b j) → (a ∈ S ↔ b ∈ S)) →
      mass (p x) S = mass (p y) S)

theorem finiteCriterion {X : Type} [Fintype X] {m : ℕ} {U : Fin m → X → X → Prop}
    {E : X → X → Prop} {f : X → Fin m → ℝ} {ε δ β r : ℝ} :
    Feasible U E f ε δ β r ↔ LeafLP U E f ε δ β r := by
  rw [reconstruction]
  constructor
  · rintro ⟨P,ho,hp,ha⟩
    have := hp.1
    refine ⟨hp.2.1,hp.2.2.1,fun x y => (P x).real {y},fun _ _ => measureReal_nonneg,
      fun x => ?_, fun x => ?_, fun x y e S => ?_, fun i x y u S he => ?_⟩
    · rw [realMass]
      simp [measureReal_def]
    · rw [realMass]
      exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp (ha x)
    · rw [realMass, realMass]
      exact realPrivacy hp.2.2.1 (hp.2.2.2 x y e) (Set.toFinite _).measurableSet
    · rw [realMass, realMass, measureReal_def, measureReal_def, ho i x y u S
        (Set.toFinite _).measurableSet he]
  · rintro ⟨he,hd,p,hp,hu,ha,hb,hc⟩
    choose P hP hreal using fun x => realizeMass (p x) (hp x) (hu x)
    refine ⟨P, ?_, ⟨hP,he,hd,?_⟩, ?_⟩
    · intro i x y u S _ hs
      apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
      change (P x).real S = (P y).real S
      rw [hreal, hreal, hc i x y u S hs]
    · intro x y e S _
      apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (by finiteness)).mp
      rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (Real.exp_nonneg _), ENNReal.toReal_ofReal hd]
      change (P x).real S ≤ Real.exp ε * (P y).real S + δ
      rw [hreal, hreal]
      exact hb x y e S
    · intro x
      rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
      exact (ha x).trans_eq (hreal x _).symm

theorem concreteLP : LeafLP countPrefix countEdge countWork (Real.log 2) 0 (1/100) 7 :=
  finiteCriterion.mp ((reconstruction _).mpr treeWitness)

end LinearTest

section Radii
open scoped Classical
variable {X : Type} [Fintype X] {m : ℕ} {U : Fin m → X → X → Prop}
    {E : X → X → Prop} {f : X → Fin m → ℝ} {ε δ β r s : ℝ}

theorem shrink (h : Feasible U E f ε δ β r) (_hs : 0 ≤ s)
    (keep : ∀ i x y, |f x i - f y i| ≤ 2*r → |f x i - f y i| ≤ 2*s) :
    Feasible U E f ε δ β s := by
  obtain ⟨P,ho,hp,ha⟩ := (reconstruction _).mp h
  have center : ∀ i (c : X → Bool), ∃ z : ℝ, ∀ x, c x = true →
      (∃ y, label f r i y = c) → |z - f x i| ≤ s := by
    intro i c
    let C := univ.filter (fun x => c x = true)
    by_cases hc : C.Nonempty
    · obtain ⟨x,hx,maximal⟩ := C.exists_max_image (fun x => f x i) hc
      refine ⟨f x i - s, fun y hy hex => ?_⟩
      have hxy := maximal y (show y ∈ C from mem_filter.mpr ⟨mem_univ _,hy⟩)
      have hm : c x = true := (mem_filter.mp hx).2
      obtain ⟨z,hz⟩ := hex
      rw [← hz] at hm hy
      simp only [label, ite_eq_left_iff, Bool.false_eq_true, imp_false, not_not] at hm hy
      have hab := abs_le.mp (keep i x y (by
        have h1 := abs_le.mp hm
        have h2 := abs_le.mp hy
        rw [abs_le]
        constructor <;> linarith))
      rw [abs_le]
      constructor <;> linarith
    · exact ⟨0,fun x hx => (hc ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩).elim⟩
  choose g hg using center
  have hm : ∀ i, Measurable (g i) := fun _ => measurable_of_finite _
  have ht : Measurable (fun (c : Leaf X m) i => g i (c i)) :=
    Measurable.of_eval fun i => (hm i).comp (measurable_pi_apply i)
  refine ⟨_,ho.transform g hm,privateMap hp ht,fun x => ?_⟩
  rw [Measure.map_apply ht (success_measurable _ _ _)]
  refine (ha x).trans (measure_mono ?_)
  intro c hc i
  exact hg i (c i) x (hc i).1 (hc i).2

def candidates (f : X → Fin m → ℝ) :=
  insert (0:ℝ) (univ.image (fun p : Fin m × X × X => |f p.2.1 p.1 - f p.2.2 p.1| / 2))

theorem candidateRadius (hr : 0 ≤ r) (h : Feasible U E f ε δ β r) :
    ∃ s ∈ candidates f, 0 ≤ s ∧ s ≤ r ∧ LeafLP U E f ε δ β s := by
  let C := (candidates f).filter (fun z => z ≤ r)
  have hc : 0 ∈ C := mem_filter.mpr ⟨mem_insert_self _ _, hr⟩
  let s := C.max' ⟨0,hc⟩
  have hmem : s ∈ C := max'_mem _ _
  have hs : 0 ≤ s := le_max' _ _ hc
  refine ⟨s,(mem_filter.mp hmem).1,hs,(mem_filter.mp hmem).2,finiteCriterion.mp
    (shrink h hs ?_)⟩
  intro i x y hxy
  have hm : |f x i - f y i| / 2 ∈ C := by
    exact mem_filter.mpr ⟨mem_insert_of_mem (mem_image.mpr ⟨(i,x,y),mem_univ _,rfl⟩),
      by linarith⟩
  have : |f x i - f y i| / 2 ≤ s := le_max' _ _ hm
  linarith

end Radii

section SpecAuditWitnesses

theorem affineWitness :
    Factors (fun (_ : Fin (16*16)) (_ : Fin 1024) => (1:ℝ)) (34*16) := by
  convert fourthRoot (n := 1024) (k := 16) (by decide)
    (fun _ x => (x.card : ℝ)) (fun _ => 0) (fun _ _ => 1) ?_ ?_ ?_ using 1
  · intro _ x j hj
    simp [card_insert_of_notMem hj]
  · intro _ x
    simp
  · intros
    simp

theorem overlapWitness :
    overlap (Real.log 2) 0 ≤ (noisy 0 ⊓ noisy 1).real Set.univ ∧
    overlap (Real.log 2) 0 = 2/3 := by
  have hp := sublinearWitness.2.1
  have := hp.1 0
  have := hp.1 1
  exact ⟨overlapMass le_rfl (hp.2.2.approxDP 0 1 (by norm_num [countEdge, countQ]))
    (hp.2.2.approxDP 1 0 (by norm_num [countEdge, countQ])), by norm_num [overlap, Real.exp_log]⟩

end SpecAuditWitnesses

section DualCausal
open InnerProductSpace
open scoped RealInnerProductSpace
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

lemma expansion {D : Type} [Fintype D] {e : D → V} (he : Orthonormal ℝ e)
    (x : V) (hx : x ∈ Submodule.span ℝ (Set.range e)) (y : V) :
    ⟪x,y⟫_ℝ = ∑ d, ⟪e d,x⟫_ℝ * ⟪e d,y⟫_ℝ := by
  classical
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨j,rfl⟩ := hz
    simp [orthonormal_iff_ite.mp he, ite_mul]
  | zero => simp
  | add a b _ _ ha hb =>
    simp only [inner_add_left, inner_add_right, add_mul, sum_add_distrib, ha, hb]
  | smul a b _ hb =>
    simp only [real_inner_smul_left, real_inner_smul_right, hb, mul_sum, mul_assoc]

/-- The factor coordinate d is born at release date d.val. Dependent rows
create no coordinates. Dates of input availability use the same public clock. -/
theorem dualCausal {m : ℕ} {J : Type} (L : Fin m → V) (R : J → V) (date : J → Fin m)
    (causal : ∀ i j, i < date j → ⟪L i,R j⟫_ℝ = 0) :
    ∃ (D : Type) (_inst : Fintype D) (born : D → Fin m)
      (A : Fin m → D → ℝ) (B : J → D → ℝ),
      (∀ i j, ⟪L i,R j⟫_ℝ = ∑ d, A i d * B j d) ∧
      (∀ i, ∑ d, (A i d)^2 = ‖L i‖^2) ∧ (∀ j, ∑ d, (B j d)^2 ≤ ‖R j‖^2) ∧
      (∀ i d, i < born d → A i d = 0) ∧ (∀ j d, born d < date j → B j d = 0) := by
  classical
  let D := {i : Fin m // gramSchmidtNormed ℝ L i ≠ 0}
  let e : D → V := fun i => gramSchmidtNormed ℝ L i.val
  have he : Orthonormal ℝ e := gramSchmidtNormed_orthonormal' L
  have hl : ∀ i, L i ∈ Submodule.span ℝ (Set.range e) := by
    intro i
    have h : Submodule.span ℝ (Set.range (gramSchmidtNormed ℝ L)) ≤
        Submodule.span ℝ (Set.range e) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      by_cases hj : gramSchmidtNormed ℝ L j = 0
      · rw [hj]
        exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨⟨j,hj⟩,rfl⟩
    rw [span_gramSchmidtNormed_range, span_gramSchmidt] at h
    exact h (Submodule.subset_span ⟨i,rfl⟩)
  have zero : ∀ (k : Fin m) (x : V), ⟪gramSchmidt ℝ L k,x⟫_ℝ = 0 →
      ⟪gramSchmidtNormed ℝ L k,x⟫_ℝ = 0 := by
    intro k x h
    rw [gramSchmidtNormed, real_inner_smul_left, h, mul_zero]
  refine ⟨D,inferInstance,Subtype.val, fun i d => ⟪e d,L i⟫_ℝ, fun j d => ⟪e d,R j⟫_ℝ,
    fun i j => expansion he _ (hl i) _, ?_, ?_, ?_, ?_⟩
  · intro i
    simpa [sq, real_inner_self_eq_norm_mul_norm] using (expansion he _ (hl i) (L i)).symm
  · intro j
    simpa [Real.norm_eq_abs, sq_abs] using he.sum_inner_products_le (s := univ) (R j)
  · intro i d hi
    exact zero _ _ (gramSchmidt_inv_triangular ℝ L hi)
  · intro j d hd
    have hz : ∀ x ∈ Submodule.span ℝ (L '' Set.Iic d.val), ⟪x,R j⟫_ℝ = 0 := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem z h =>
        obtain ⟨k,hk,rfl⟩ := h
        exact causal k j (lt_of_le_of_lt hk hd)
      | zero => simp
      | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
      | smul a b _ hb => rw [real_inner_smul_left, hb, mul_zero]
    exact zero _ _ (hz _ (gramSchmidt_mem_span ℝ L le_rfl))

end DualCausal

section Ellipsoids
open InnerProductSpace ContinuousLinearMap
open scoped RealInnerProductSpace
variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

/-- LLᵀ dominates bbᵀ iff b is in the image of the closed unit ball.
No invertibility hypothesis on L. -/
theorem ellipsoid (L : V →L[ℝ] W) (b : W) :
    (∀ v : W, ⟪v,b⟫_ℝ^2 ≤ ‖adjoint L v‖^2) ↔ ∃ r : V, ‖r‖ ≤ 1 ∧ L r = b := by
  constructor
  · intro h
    suffices hb : b ∈ L '' Metric.closedBall (0:V) 1 by
      simpa [Set.mem_image, Metric.mem_closedBall] using hb
    by_contra hb
    have hc : Convex ℝ (L '' Metric.closedBall (0:V) 1) :=
      (convex_closedBall (0:V) 1).linear_image L.toLinearMap
    have hd := ((isCompact_closedBall (0:V) 1).image L.continuous).isClosed
    obtain ⟨f,u,hu,hb'⟩ := geometric_hahn_banach_closed_point hc hd hb
    let v := (toDual ℝ W).symm f
    let a := adjoint L v
    have hv : ∀ y, ⟪v,y⟫_ℝ = f y := fun _ => toDual_symm_apply
    have hle : f b ≤ ‖a‖ := by
      rw [← hv]
      exact le_of_sq_le_sq (h v) (norm_nonneg _)
    have hlt : ∀ x : V, ‖x‖ ≤ 1 → ⟪a,x⟫_ℝ < ‖a‖ := by
      intro x hx
      dsimp [a]
      rw [adjoint_inner_left, hv]
      exact (hu _ ⟨x, by simpa [Metric.mem_closedBall], rfl⟩).trans_le (hb'.le.trans hle)
    by_cases hz : a = 0
    · simpa [hz] using hlt 0 (by simp)
    have hpos := norm_pos_iff.mpr hz
    have hn : ‖‖a‖⁻¹ • a‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_cancel₀ hpos.ne']
    have hh := hlt _ hn
    rw [real_inner_smul_right, real_inner_self_eq_norm_mul_norm, ← mul_assoc,
      inv_mul_cancel₀ hpos.ne', one_mul] at hh
    exact (lt_irrefl _ hh)
  · rintro ⟨r, hr, rfl⟩ v
    rw [← adjoint_inner_left, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) hr)) _

end Ellipsoids


section Programs
def objective {n} (A : Mat n) (allowed : Mat n → Prop) : ℝ :=
  sInf {t | ∃ B, allowed B ∧ Budget A B t}

theorem causalFeasible (n : ℕ) :
    ∃ t B, Triangular B ∧ Budget (prefixMat n) B t := by
  let A := prefixMat n
  let t := Real.sqrt (∑ i, ∑ j, (A i j)^2)
  refine ⟨t,A, fun i j h => ite_eq_right (not_le.mpr h), Real.sqrt_nonneg _,
    ⟨n,A,fun j k => if j = k then 1 else 0, ?_, ?_, ?_⟩, ?_⟩
  · intro i j
    simp [mul_ite]
  · unfold t
    rw [Real.sq_sqrt (by positivity)]
  · intro j
    simp [ite_pow]
  · intro Q _
    change (∑ i, ∑ j, gram (A - A) i j * Q i j) ≤ _
    simp only [sub_self, gram, Pi.zero_apply, zero_mul, sum_const_zero]
    positivity

theorem programGap {n} {a b : ℝ} {B : Mat n} (hu : Budget (prefixMat n) B a)
    (hl : ∀ {C t}, Triangular C → Budget (prefixMat n) C t → b ≤ t) (hab : a < b) :
    objective (prefixMat n) (fun _ => True) < objective (prefixMat n) Triangular := by
  obtain ⟨t,C,hc,ht⟩ := causalFeasible n
  exact lt_of_le_of_lt (csInf_le ⟨0, by rintro _ ⟨_,_,h⟩; exact h.1⟩ ⟨B,trivial,hu⟩)
    (hab.trans_le (le_csInf ⟨t,C,hc,ht⟩ (by rintro _ ⟨_,h,g⟩; exact hl h g)))

theorem P4_strict :
    objective (prefixMat 4) (fun _ => True) < objective (prefixMat 4) Triangular := by
  apply programGap P4_certificate.2.2.2 P4_causal
  apply lt_of_not_ge
  intro h
  have hh := pow_le_pow_left₀ (by positivity) h 2
  rw [div_pow, Real.sq_sqrt (by norm_num)] at hh
  linarith [P4_certificate.2.2.1]

theorem P2_strict :
    objective (prefixMat 2) (fun _ => True) < objective (prefixMat 2) Triangular := by
  apply programGap P2_certificate P2_causal
  apply lt_of_not_ge
  intro h
  have hh := pow_le_pow_left₀ (by norm_num) h 2
  rw [Real.sq_sqrt (by norm_num)] at hh
  norm_num at hh
end Programs



section Minimax
open scoped Classical
variable {X : Type} [Fintype X] {m : ℕ} (U : Fin m → X → X → Prop)
    (E : X → X → Prop) (f : X → Fin m → ℝ) (ε δ β : ℝ)

def minimax := sInf {r | 0 ≤ r ∧ Feasible U E f ε δ β r}
def reconstructionRadius := sInf {r | 0 ≤ r ∧ LeafLP U E f ε δ β r}

theorem exactMinimax (he : 0 ≤ ε) (hd : 0 ≤ δ) (hb : 0 ≤ β) :
    minimax U E f ε δ β = reconstructionRadius U E f ε δ β ∧
    minimax U E f ε δ β ∈ candidates f ∧
    IsLeast {r | 0 ≤ r ∧ Feasible U E f ε δ β r} (minimax U E f ε δ β) := by
  let R := ∑ x, ∑ i, |f x i|
  have hr : 0 ≤ R := by unfold R; positivity
  have hf : Feasible U E f ε δ β R := by
    refine ⟨fun _ => Measure.dirac 0, fun _ _ _ _ _ _ _ => rfl,
      ⟨fun _ => inferInstance, he, hd, ?_⟩, ?_⟩
    · intro x y _ S _
      have h : 1 ≤ ENNReal.ofReal (Real.exp ε) := by
        simpa using ENNReal.ofReal_le_ofReal (Real.one_le_exp he)
      exact le_trans (le_mul_of_one_le_left (by positivity) h) le_self_add
    · intro x
      have hm : (0 : Fin m → ℝ) ∈ success f R x := by
        intro i
        rw [Pi.zero_apply, zero_sub, abs_neg]
        exact (single_le_sum (f := fun j => |f x j|) (fun _ _ => abs_nonneg _) (mem_univ i)).trans
          (single_le_sum (f := fun y => ∑ j, |f y j|) (fun _ _ => by positivity) (mem_univ x))
      rw [Measure.dirac_apply' _ (success_measurable _ _ _), Set.indicator_of_mem hm]
      simpa using ENNReal.ofReal_le_ofReal (sub_le_self (1:ℝ) hb)
  let C := (candidates f).filter fun r => 0 ≤ r ∧ LeafLP U E f ε δ β r
  obtain ⟨r,hc,h0,_,hp⟩ := candidateRadius hr hf
  have hne : C.Nonempty := ⟨r, mem_filter.mpr ⟨hc,h0,hp⟩⟩
  let s := C.min' hne
  have hm : s ∈ C := min'_mem _ _
  have hs : IsLeast {r | 0 ≤ r ∧ Feasible U E f ε δ β r} s := by
    obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hm
    refine ⟨⟨h₁,finiteCriterion.mpr h₂⟩, ?_⟩
    rintro z ⟨hz,hz'⟩
    obtain ⟨t,ht,ht0,htz,htp⟩ := candidateRadius hz hz'
    exact (min'_le _ _ (show t ∈ C from mem_filter.mpr ⟨ht,ht0,htp⟩)).trans htz
  have eq : minimax U E f ε δ β = s := hs.csInf_eq
  refine ⟨?_, eq.symm ▸ (mem_filter.mp hm).1, eq.symm ▸ hs⟩
  simp only [minimax, reconstructionRadius, finiteCriterion]

end Minimax



section CommonMoments

variable {I : Type} [Fintype I] [Nonempty I] {ε δ : ℝ}

/-- Each public column chooses a sequence of temporary copies of a single item.
At checkpoint i, the private initial bit is visible exactly when H j i is positive. -/
def oneItem (H : I → I → ℝ) (x : I × Bool) (i : I) :=
  if x.2 then (1:ℝ) else 1 - mask H i x.1

theorem commonMoments {H : I → I → ℝ} (hh : Had H)
    {P : I × Bool → Measure (I → ℝ)} (hp : ProbApproxDP P headerEdge ε δ)
    (hi : ∀ x v, Integrable (fun z => (proj v z - proj v (oneItem H x))^2) (P x))
    (same : ∀ x y v, quadratic P (fun _ => Set.univ) (oneItem H) x v =
      quadratic P (fun _ => Set.univ) (oneItem H) y v) (x : I × Bool) :
    max (overlap ε δ) 0 * ((Fintype.card I : ℝ) - 2) * Fintype.card I ≤
      32 * ∫ z, ∑ i, (z i - oneItem H x i)^2 ∂P x := by
  let c := max (overlap ε δ) 0
  let N := (Fintype.card I : ℝ)
  let p := fun j => proj (H j) (fun i => mask H i j)
  let b := fun j => proj (H j) (fun _ => 1)
  let w := fun j => quadratic P (fun _ => Set.univ) (oneItem H) x (H j)
  have he : ∀ j, c*N^2 ≤ 32*w j + 2*c*b j ^ 2 := by
    intro j
    have := hp.1 (j,true)
    have := hp.1 (j,false)
    have dp := hp.2.2.2
    have ht := pairPSD (β := 0) hp.2.2.1
      (dp (j,true) (j,false) ⟨rfl,by simp⟩) (dp (j,false) (j,true) ⟨rfl,by simp⟩)
      MeasurableSet.univ MeasurableSet.univ (by simp) (by simp)
      (proj (H j)) (proj (H j) (oneItem H (j,true))) (proj (H j) (oneItem H (j,false)))
      (by rw [integrableOn_univ]; apply hi) (by rw [integrableOn_univ]; apply hi)
    have diff : proj (H j) (oneItem H (j,true)) - proj (H j) (oneItem H (j,false)) = p j := by
      simp only [proj, ← sum_sub_distrib, ← mul_sub]
      simp [oneItem, p, proj]
    rw [diff, mul_zero, sub_zero] at ht
    change c*(p j)^2 ≤ 2*(quadratic P (fun _ => Set.univ) (oneItem H) (j,true) (H j)
      + quadratic P (fun _ => Set.univ) (oneItem H) (j,false) (H j)) at ht
    rw [same _ x, same (j,false) x] at ht
    change c*(p j)^2 ≤ 2*(w j + w j) at ht
    have eq : N = 2*p j - b j := by
      unfold p b proj
      rw [mul_sum, ← sum_sub_distrib]
      have hN : N = ∑ _ : I, (1:ℝ) := by simp [N]
      rw [hN]
      refine sum_congr rfl fun i _ => ?_
      unfold mask
      nlinarith [hh.1 j i]
    rw [eq]
    have hc : 0 ≤ c := le_max_right _ _
    nlinarith [mul_nonneg hc (sq_nonneg (2*p j + b j))]
  have hb : ∑ j, b j ^ 2 = N^2 := by simpa [b,N,sq] using hh.2 (fun _ => 1)
  have hw : (∑ j, w j) = N * ∫ z, ∑ i, (z i - oneItem H x i)^2 ∂P x := by
    simp only [w, quadratic, moment, Measure.restrict_univ]
    rw [← integral_finsetSum _ (fun j _ => hi x (H j)), ← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z => by
      simpa [proj, mul_sub, sum_sub_distrib, N] using hh.2 (z-oneItem H x)
  have ht := sum_le_sum (s := univ) (fun j _ => he j)
  rw [sum_const, card_univ, nsmul_eq_mul, sum_add_distrib, ← mul_sum, ← mul_sum, hb, hw] at ht
  have hn : 0 < N := by unfold N; positivity
  change N*(c*N^2) ≤ _ at ht
  change c*(N-2)*N ≤ _
  apply le_of_mul_le_mul_left _ hn
  linarith

end CommonMoments



section Turnstile

/-- Slot order consists of the private phase and one block per signed row.
Within a block false denotes insertion phase and true denotes deletion phase. -/
abbrev Slot (I : Type) := I ⊕ ((I × Bool) × Bool × I)
abbrev Stream (I : Type) := Slot I → Option (I × Bool)

variable {I : Type} [Fintype I]

theorem horizon (I : Type) [Fintype I] :
    Fintype.card (Slot I) = Fintype.card I + 4*(Fintype.card I)^2 := by
  simp [Slot, Fintype.card_sum, Fintype.card_prod]
  ring

def orderIndex (p : I × Bool) := Fintype.equivFin (I × Bool) p
def itemIndex (i : I) := Fintype.equivFin I i

def seen (t u : Slot I) : Prop :=
  match t,u with
  | .inl i, .inl j => itemIndex j ≤ itemIndex i
  | .inl _, .inr _ => False
  | .inr _, .inl _ => True
  | .inr (p,b,i), .inr (q,c,j) => orderIndex q < orderIndex p ∨
      (q = p ∧ (c < b ∨ (c = b ∧ itemIndex j ≤ itemIndex i)))

open scoped Classical

def delta (j : I) : Option (I × Bool) → ℤ
  | none => 0
  | some (k,b) => if k = j then (if b then -1 else 1) else 0

def partialUpdate (X : Stream I) (t : Slot I) (j : I) (u : Slot I) : ℤ :=
  if seen t u then delta j (X u) else 0

def balance (X : Stream I) (t : Slot I) (j : I) : ℤ :=
  ∑ u, partialUpdate X t j u

def Strict (X : Stream I) := ∀ t j, 0 ≤ balance X t j

def eventEdge (X Y : Stream I) : Prop :=
  Strict X ∧ Strict Y ∧ ∃ u, (X u = none ∨ Y u = none) ∧ X u ≠ Y u ∧
    ∀ v, v ≠ u → X v = Y v

def schedule (H : I → I → ℝ) (x : I → Bool) : Stream I
  | .inl j => if x j then some (j,false) else none
  | .inr ((i,b),d,j) => if H j i = (if b then 1 else -1) then none else some (j,d)

def blockChange (H : I → I → ℝ) (x : I → Bool) (t : Slot I) (j : I) (p : I × Bool) :=
  ∑ k, (partialUpdate (schedule H x) t j (.inr (p,true,k)) +
    partialUpdate (schedule H x) t j (.inr (p,false,k)))

lemma balance_eq (H : I → I → ℝ) (x : I → Bool) (t : Slot I) (j : I) :
    balance (schedule H x) t j =
      (∑ k, partialUpdate (schedule H x) t j (.inl k)) + ∑ p, blockChange H x t j p := by
  unfold balance
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_bool, ← sum_add_distrib]
  rfl

lemma seen_before (t : Slot I) (p : I × Bool) (k : I)
    (h : seen t (.inr (p,true,k))) : seen t (.inr (p,false,k)) := by
  rcases t with i | ⟨q,b,i⟩
  · exact h
  · cases b <;> simp [seen] at h ⊢ <;> tauto

theorem strictSchedule (H : I → I → ℝ) (x : I → Bool) : Strict (schedule H x) := by
  intro t j
  rw [balance_eq]
  apply add_nonneg
  · apply sum_nonneg
    intro k _
    unfold partialUpdate
    split
    · cases h : x k <;> simp [schedule, h, delta] ; split <;> norm_num
    · exact le_rfl
  · apply sum_nonneg
    rintro ⟨i,b⟩ _
    unfold blockChange
    apply sum_nonneg
    intro k _
    have h := seen_before t (i,b) k
    unfold partialUpdate
    by_cases hm : H k i = (if b then 1 else -1)
    · simp [schedule, hm, delta]
    · simp only [schedule, ite_eq_right hm, delta]
      split_ifs <;> norm_num
      all_goals tauto

variable [Nonempty I]
def lastItem (I : Type) [Fintype I] [Nonempty I] : I :=
  (Fintype.equivFin I).symm (univ.max' univ_nonempty)

lemma last_le (k : I) : itemIndex k ≤ itemIndex (lastItem I) := by
  simp only [itemIndex, lastItem, Equiv.apply_symm_apply]
  exact le_max' _ _ (mem_univ _)

def readAt (p : I × Bool) : Slot I := .inr (p,false,lastItem I)

lemma checkpointBalance (H : I → I → ℝ) (x : I → Bool) (i : I) (b : Bool) (j : I) :
    balance (schedule H x) (readAt (i,b)) j = copies H x i b j := by
  rw [balance_eq, sum_eq_single j, sum_eq_single (i,b)]
  · unfold blockChange
    rw [sum_eq_single j]
    · simp [partialUpdate, readAt, seen, last_le, schedule, copies]
      split_ifs <;> simp [delta] <;> exact absurd (by assumption : true < false) (by decide)
    · intro k _ h
      simp [partialUpdate, readAt, seen, last_le, schedule]
      split_ifs <;> simp [delta,h]
    · simp
  · rintro ⟨u,c⟩ _ h
    apply sum_eq_zero
    intro k _
    simp [partialUpdate, readAt, seen, h, schedule]
    split_ifs <;> simp [delta] <;> split_ifs <;> norm_num
  · simp
  · intro k _ h
    cases hx : x k <;> simp [partialUpdate, readAt, seen, schedule, hx, delta, h]
  · simp

end Turnstile



section TurnstileLower
open scoped Classical
variable {I : Type} [Fintype I]

def countDistinct (nz : Bool) (X : Stream I) (t : Slot I) : ℝ :=
  ∑ j, if (if nz then balance X t j ≠ 0 else 0 < balance X t j) then 1 else 0

def edits (X Y : Stream I) : ℕ :=
  ∑ u, if X u = Y u then 0 else if X u = none ∨ Y u = none then 1 else 2

def secants (nz : Bool) (X : Stream I) (t : Slot I) (Y : {Y : Stream I // Strict Y}) :=
  (countDistinct nz Y.val t - countDistinct nz X t) / edits X Y.val

lemma edgeCost {X Y : Stream I} (h : eventEdge X Y) : edits X Y = 1 := by
  obtain ⟨_,_,u,h0,h1,h2⟩ := h
  unfold edits
  rw [sum_eq_single u]
  · simp [h0,h1]
  · intro v _ hv
    simp [h2 v hv]
  · simp

theorem singleEdit [DecidableEq I] (H : I → I → ℝ) (x : I → Bool) (j : I) :
    eventEdge (schedule H x) (schedule H (toggle j x)) := by
  refine ⟨strictSchedule _ _, strictSchedule _ _, .inl j, ?_, ?_, ?_⟩
  · cases h : x j <;> simp [schedule, toggle, h]
  · cases h : x j <;> simp [schedule, toggle, h]
  · rintro (k | ⟨⟨i,b⟩,d,k⟩) hk
    · simp only [ne_eq, Sum.inl.injEq] at hk
      simp [schedule, toggle, hk]
    · rfl

variable [Nonempty I]
lemma actualRead (H : I → I → ℝ) (x : I → Bool) (nz : Bool) (i : I) (b : Bool) :
    countDistinct nz (schedule H x) (readAt (i,b)) = distinct H x i b := by
  unfold countDistinct distinct
  apply sum_congr rfl
  intro j _
  rw [checkpointBalance]
  cases nz <;> simp [Nat.pos_iff_ne_zero]

theorem secantLower {H : I → I → ℝ} (hh : Had H) (nz : Bool) {q : ℝ}
    (h : Factors (secants nz (schedule H (fun _ => false))) q) :
    (Fintype.card I : ℝ) - 2 ≤ 8*q := by
  let z := fun _ : I => false
  let Y : I → {Y : Stream I // Strict Y} := fun j =>
    ⟨schedule H (toggle j z), strictSchedule _ _⟩
  have he : ∀ i j, secants nz (schedule H z) (readAt (i,true)) (Y j) = mask H i j := by
    intro i j
    simp only [secants, Y, edgeCost (singleEdit H z j), Nat.cast_one, div_one, actualRead]
    unfold distinct
    rw [← sum_sub_distrib, sum_eq_single j]
    · rcases sq_eq_one_iff.mp (hh.1 j i) with h | h <;>
        norm_num [copies,toggle,z,h,mask]
    · intro k _ h
      simp [copies,toggle,h]
    · simp
  obtain ⟨D,inst,L,R,l,r,hl,hr,hq,hf,hL,hR⟩ := h
  refine checkpointLower hh ⟨D,inst,fun i => L (readAt (i,true)),fun j => R (Y j),
    l,r,hl,hr,hq,?_,fun i => hL _, fun j => hR _⟩
  intro i j
  exact (he i j).symm.trans (hf _ _)

theorem turnstileLower {H : I → I → ℝ} (hh : Had H) (nz : Bool)
    {P : Stream I → Measure (Slot I → ℝ)} {ε δ β r : ℝ}
    (priv : ProbApproxDP P eventEdge ε δ)
    (acc : ∀ X, Strict X → (P X).real (goodBox (countDistinct nz X) r)ᶜ ≤ β) :
    max (overlap ε δ - 2*β) 0 * Fintype.card I ≤ 16*r^2 := by
  let Q := fun x => P (schedule H x)
  have dp : ProbApproxDP Q cubeEdge ε δ := by
    refine ⟨fun _ => priv.1 _,priv.2.1,priv.2.2.1,?_⟩
    rintro x _ ⟨j,rfl⟩
    exact priv.2.2.2 _ _ (singleEdit H x j)
  let g := fun (z : Slot I → ℝ) i b => z (readAt (i,b))
  have hg : Measurable g := Measurable.of_eval fun _ =>
    Measurable.of_eval fun _ => measurable_pi_apply _
  apply checkpointPrivacy hh (privateMap dp hg)
  intro x
  have := dp.1 x
  have hm : MeasurableSet {z : I → Bool → ℝ | ∀ i b, |z i b - distinct H x i b| ≤ r} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun b =>
      measurableSet_le (show Measurable (fun z : I → Bool → ℝ => |z i b - distinct H x i b|)
        from (show Continuous _ by fun_prop).measurable) measurable_const
  rw [measureReal_def, Measure.map_apply hg hm.compl]
  apply le_trans _ (acc _ (strictSchedule H x))
  refine measureReal_mono ?_
  intro z hz h
  apply hz
  intro i b
  rw [← actualRead H x nz]
  exact h _

end TurnstileLower



section SpecAuditWitnesses

theorem turnstileWitness :
    ∃ (I : Type) (_inst : Fintype I) (_ne : Nonempty I) (H : I → I → ℝ),
      Had H ∧ Fintype.card I = 1024 ∧ Fintype.card (Slot I) = 4195328 ∧
      Strict (schedule H (fun _ => false)) ∧
      ∀ nz : Bool,
        (∀ q, Factors (secants nz (schedule H (fun _ => false))) q → 127 < q) ∧
        ∀ P : Stream I → Measure (Slot I → ℝ), ProbApproxDP P eventEdge (Real.log 3) 0 →
          ¬ ∀ X, Strict X → (P X).real (goodBox (countDistinct nz X) 5)ᶜ ≤ 1/100 := by
  obtain ⟨I, inst, H, hc, hh⟩ := sylvester 10
  norm_num at hc
  have hn : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  refine ⟨I,inst,hn,H,hh,hc,by rw [horizon,hc]; norm_num,strictSchedule _ _,fun nz => ⟨?_,?_⟩⟩
  · intro q hq
    have h := secantLower hh nz hq
    rw [hc] at h
    norm_num at h
    linarith
  · intro P hp ha
    have h := turnstileLower hh nz hp ha
    norm_num [hc, overlap, Real.exp_log (by norm_num : (0:ℝ) < 3), max_def] at h

theorem minimumWitness :
    0 ≤ minimax countPrefix countEdge countWork (Real.log 2) 0 (1/100) ∧
    minimax countPrefix countEdge countWork (Real.log 2) 0 (1/100) ≤ 7 := by
  have h := (exactMinimax countPrefix countEdge countWork _ _ _ logTwo.le
    (le_refl 0) (by norm_num : (0:ℝ) ≤ 1/100)).2.2
  exact ⟨h.1.1, h.2 ⟨by norm_num, finiteCriterion.mpr concreteLP⟩⟩

open scoped RealInnerProductSpace
def leftTwo (i : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  if i = 0 then !₂[1, 0] else !₂[1, 1]
def rightTwo (i : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  if i = 0 then !₂[1, 0] else !₂[0, 1]

theorem dualWitness :
    ∃ (D : Type) (_inst : Fintype D) (born : D → Fin 2)
      (A B : Fin 2 → D → ℝ),
      (∀ i j, prefixMat 2 i j = ∑ d, A i d * B j d) ∧
      (∀ i, ∑ d, (A i d)^2 = ‖leftTwo i‖^2) ∧ (∀ j, ∑ d, (B j d)^2 ≤ ‖rightTwo j‖^2) ∧
      (∀ i d, i < born d → A i d = 0) ∧ (∀ j d, born d < j → B j d = 0) := by
  have h : ∀ i j, inner ℝ (leftTwo i) (rightTwo j) = prefixMat 2 i j := by
    intro i j
    rw [PiLp.inner_apply]
    fin_cases i <;> fin_cases j <;>
      norm_num [leftTwo, rightTwo, prefixMat, Fin.sum_univ_succ]
  simpa only [h, id_eq] using dualCausal leftTwo rightTwo id
    (fun i j hij => by rw [h]; exact ite_eq_right (not_le.mpr hij))

def smallInput (x : Bool) : Count := if x then 1 else 0
def smallLaw (x : Bool) := noisy (smallInput x)
def smallTruth (x : Bool) := countWork (smallInput x)
def smallGood (x : Bool) := success countWork 7 (smallInput x)

theorem covarianceWitness :
    2/3 - 2*(1/100 : ℝ) ≤ 4 * ∑ x : Bool,
      (1/2) * quadratic smallLaw smallGood smallTruth x ![0,1] := by
  have h := sublinearWitness
  have priv : ProbApproxDP smallLaw (fun _ _ => True) (Real.log 2) 0 := by
    refine ⟨fun _ => h.2.1.1 _, logTwo.le, le_rfl, ?_⟩
    intro x y _
    apply h.2.1.2.2.approxDP
    cases x <;> cases y <;> norm_num [countEdge, smallInput, countQ]
  have good : ∀ x, (smallLaw x).real (smallGood x)ᶜ ≤ 1/100 := by
    intro x
    have := priv.1 x
    have hm : 1-1/100 ≤ (smallLaw x).real (smallGood x) :=
      (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp (h.2.2 _)
    rw [measureReal_compl (show MeasurableSet (smallGood x) from success_measurable _ _ _)]
    have hu : (smallLaw x).real Set.univ = 1 := by simp [measureReal_def]
    linarith
  have hi : ∀ x, IntegrableOn
      (fun z => (proj ![0,1] z - proj ![0,1] (smallTruth x))^2) (smallGood x) (smallLaw x) := by
    intro x
    have := priv.1 x
    refine IntegrableOn.of_bound (measure_lt_top _ _) ?_ 49 ?_
    · apply Continuous.aestronglyMeasurable
      unfold proj
      fun_prop
    · filter_upwards [ae_restrict_mem (show MeasurableSet (smallGood x) from
        success_measurable _ _ _)] with z hz
      have hh := pow_le_pow_left₀ (abs_nonneg _) (hz 1) 2
      rw [sq_abs] at hh
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      norm_num [proj, Fin.sum_univ_succ, smallTruth] at hh ⊢
      exact hh
  have hw := commonCovariance priv (fun _ _ _ => trivial) smallTruth smallGood
    (fun _ => success_measurable _ _ _) good (fun _ => 1/2)
    (fun (_ : Unit) x y => if x = true ∧ y = false then 1 else 0) (fun _ => ![0,1])
    (by intros; split <;> norm_num) (by simp only [Fintype.sum_bool]; norm_num)
    (by intro j w; simp; ring)
    (by
      intro j x y hxy
      split at hxy
      · rename_i e
        obtain ⟨rfl,rfl⟩ := e
        refine ⟨trivial, ?_⟩
        ext i
        fin_cases i <;> norm_num [smallTruth, countWork, smallInput, release, countQ]
      · norm_num at hxy) ![0,1] hi ()
  have hx : proj (![0,1] : Fin 2 → ℝ) ![0,1] = 1 := by norm_num [proj, Fin.sum_univ_succ]
  rw [hx, overlapWitness.2, one_pow, mul_one] at hw
  exact (le_max_left _ _).trans hw

end SpecAuditWitnesses


namespace SecantTree
open Paper08
open scoped Classical

variable {T w L : ℕ} {U : Type} [DecidableEq U] [Fintype U]

def diff (T : ℕ) (g : ℕ → ℝ) (i : Fin T) := g (i.val+1) - g i.val

lemma telescope (g : ℕ → ℝ) (k : ℕ) :
    (∑ i : Fin T, if i.val < k then diff T g i else 0) = g (min k T) - g 0 := by
  let f := fun j => if j < k then g (j+1) - g j else 0
  change (∑ i : Fin T, f i.val) = _
  rw [Fin.sum_univ_eq_sum_range, ← sum_range_sub g, ← sum_filter]
  congr 1
  ext i
  simp [lt_min_iff, and_comm]

def path (L t : ℕ) (d : DyadicNode L) : ℝ := if d ∈ dyadicPrefixNodes L t then 1 else 0

lemma pathSq (L t : ℕ) : ∑ d, path L t d ^ 2 ≤ (L : ℝ) + 1 := by
  simp only [path, ite_pow, one_pow, show (0:ℝ)^2 = 0 by norm_num, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast dyadicPrefixNodes_card_le L t

lemma readTree (h : T ≤ 2^L) (g : ℕ → ℝ) (hz : g 0 = 0) (t : Fin T) :
    ∑ d, path L (t.val+1) d * dyadicNodeSum L (diff T g) d = g (t.val+1) := by
  simp only [path, ite_mul, one_mul, zero_mul, ← sum_filter, filter_mem_eq_inter, univ_inter]
  rw [sum_dyadicPrefixNodes_eq_prefixSum h _ t.isLt, telescope, min_eq_left t.isLt, hz, sub_zero]

lemma energy (g : ℕ → ℝ) (hg : ∀ t, g t = 0 ∨ g t = 1)
    (hs : (univ.filter fun i : Fin T => diff T g i ≠ 0).card ≤ w) :
    ∑ d, dyadicNodeSum L (diff T g) d ^ 2 ≤ w * ((L : ℝ)+1) := by
  have he : ∀ d, dyadicNodeSum L (fun _ : Fin T => 0) d = 0 := by simp [dyadicNodeSum]
  have hi : ∀ d, |dyadicNodeSum L (diff T g) d - dyadicNodeSum L (fun _ : Fin T => 0) d| ≤ 1 := by
    intro d
    rw [he, sub_zero]
    have hab : dyadicLeft L d ≤ dyadicRight L d := Nat.mul_le_mul_right _ (Nat.le_succ _)
    have e : dyadicNodeSum L (diff T g) d =
        (∑ i : Fin T, if i.val < dyadicRight L d then diff T g i else 0) -
        (∑ i : Fin T, if i.val < dyadicLeft L d then diff T g i else 0) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      split_ifs <;> first | omega | ring
    rw [e, telescope, telescope, sub_sub_sub_cancel_right]
    rcases hg (min (dyadicRight L d) T) with a|a <;>
      rcases hg (min (dyadicLeft L d) T) with b|b <;> norm_num [a,b]
  simpa [he] using dyadicTree_l2_sq_le (diff T g) (fun _ => 0) (by norm_num : (0:ℝ) ≤ 1) hs hi

def pulse (s : Fin T) (t : ℕ) : ℝ := if s.val < t then 1 else 0

def light (x : TurnstileStream U T) (w : ℕ) (u : U) (c : ℤ) (s : Fin T) (t : ℕ) : ℝ :=
  if activity x t u < w ∧ mult x t u = c then pulse s t else 0

omit [Fintype U] in
lemma lightSupport (x : TurnstileStream U T) (u : U) (c : ℤ) (s : Fin T) :
    (univ.filter fun i : Fin T => diff T (light x w u c s) i ≠ 0).card ≤ w+1 := by
  let a := fun j => min (activity x j u) w
  let b := fun j : ℕ => if s.val < j then 1 else 0
  let f := fun j => a j + b j
  have hm : Monotone f := fun i j hij => Nat.add_le_add
    (min_le_min (activity_mono x u hij) le_rfl) (by unfold b; split_ifs <;> omega)
  have he : ∀ i : Fin T, diff T (light x w u c s) i ≠ 0 → f i.val < f (i.val+1) := by
    intro i hi
    have ha := activity_mono x u (show i.val ≤ i.val+1 by omega)
    have hd := abs_deltaEvent_eq_activityEvent u (x i)
    have hac := activity_succ x i u
    by_cases hw : w ≤ activity x i.val u
    · simp [diff, light, not_lt.mpr hw, not_lt.mpr (hw.trans ha)] at hi
    by_cases hh : deltaEvent u (x i) = 0
    · have hsame : activity x (i.val+1) u = activity x i.val u := by
        rw [hh, abs_zero] at hd
        omega
      by_cases h : s.val = i.val
      · simp [f,a,b,h,hsame]
      have hiff : s.val < i.val+1 ↔ s.val < i.val := by omega
      simp [diff, light, hsame, mult_succ, hh, pulse, hiff] at hi
    · have hp : 0 < activityEvent u (x i) := by
        have : (0:ℤ) < activityEvent u (x i) := hd ▸ abs_pos.mpr hh
        exact_mod_cast this
      apply Nat.add_lt_add_of_lt_of_le
      · unfold a
        omega
      · unfold b
        split_ifs <;> omega
  let inj := fun (i : Fin T) => f i.val
  have hc : Set.MapsTo inj ↑(univ.filter fun i : Fin T => diff T (light x w u c s) i ≠ 0)
      ↑(range (w+1)) := by
    intro i hi
    apply mem_range.mpr
    apply (he i (mem_filter.mp hi).2).trans_le
    unfold f a b
    split <;> omega
  refine (card_le_card_of_injOn inj hc ?_).trans (card_range _).le
  intro i hi j hj hij
  rcases lt_trichotomy i.val j.val with h|h|h
  · exact False.elim ((he i (mem_filter.mp hi).2).not_ge ((hm h).trans (le_of_eq hij.symm)))
  · exact Fin.ext h
  · exact False.elim ((he j (mem_filter.mp hj).2).not_ge ((hm h).trans (le_of_eq hij)))

abbrev Level (T : ℕ) := ↥(Icc (-(T:ℤ)) (T:ℤ))
abbrev Axis (U : Type) (T L : ℕ) := DyadicNode L ⊕ (U × Level T) × DyadicNode L

def row (x : TurnstileStream U T) (w L : ℕ) (b : ℝ) (t : Fin T) : Axis U T L → ℝ :=
  Sum.elim (fun d => b * path L (t.val+1) d) fun p =>
    if w ≤ activity x (t.val+1) p.1.1 ∧ mult x (t.val+1) p.1.1 = p.1.2.val
    then path L (t.val+1) p.2 else 0

def atom (x : TurnstileStream U T) (w L : ℕ) (b : ℝ) (u : U) (c : ℤ) (s : Fin T) :
    Axis U T L → ℝ :=
  Sum.elim (fun d => dyadicNodeSum L (diff T (light x w u c s)) d / b) fun p =>
    if p.1.1 = u ∧ p.1.2.val = c then dyadicNodeSum L (diff T (pulse s)) p.2 else 0

lemma oneLevel (c : ℤ) (f : Level T → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (hf : ∀ k, f k ≤ a) : (∑ k, if k.val = c then f k else 0) ≤ a := by
  by_cases h : c ∈ Icc (-(T:ℤ)) (T:ℤ)
  · let k : Level T := ⟨c,h⟩
    simp_rw [show ∀ j : Level T, j.val = c ↔ j = k from fun j => ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩]
    simpa only [sum_ite_eq', mem_univ, ite_true] using hf k
  · simpa [show ∀ j : Level T, j.val ≠ c from fun j e => h (e ▸ j.property)] using ha

omit [Fintype U] in
lemma levelBound (x : TurnstileStream U T) (t : ℕ) (u : U) :
    mult x t u ∈ Icc (-(T:ℤ)) (T:ℤ) := by
  have ha := sum_activity_le_min x {u} t
  rw [sum_singleton] at ha
  have := abs_le.mp (abs_mult_le_activity x t u)
  rw [mem_Icc]
  omega

omit [Fintype U] in
lemma byLevel (x : TurnstileStream U T) (t : ℕ) (u : U) (f : ℤ → ℝ) :
    (∑ k : Level T, if mult x t u = k.val then f k.val else 0) = f (mult x t u) := by
  let k : Level T := ⟨_, levelBound x t u⟩
  rw [sum_eq_single k]
  · simp [k]
  · intro j _ hj
    exact ite_eq_right_iff.mpr fun h => (hj (Subtype.ext h.symm)).elim
  · simp

lemma rowBound (x : TurnstileStream U T) (t : Fin T) {b : ℝ} (hw : 0 < w)
    (ht : (T:ℝ) ≤ w * b^2) :
    ∑ d, row x w L b t d ^ 2 ≤ 2*b^2*((L:ℝ)+1) := by
  let z := t.val+1
  let p := ∑ d, path L z d ^ 2
  have hp : p ≤ (L:ℝ)+1 := pathSq _ _
  let S := univ.filter fun u => w ≤ activity x z u
  have hc : (S.card:ℝ) ≤ b^2 := by
    have hh : w * S.card ≤ T := calc
      _ = ∑ _u ∈ S, w := by simp [mul_comm]
      _ ≤ ∑ u ∈ S, activity x z u := sum_le_sum fun u hu => (mem_filter.mp hu).2
      _ ≤ T := (sum_activity_le_min x S z).trans (min_le_right _ _)
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hw : (0:ℝ) < w)
    exact le_trans (by exact_mod_cast hh : (w:ℝ)*S.card ≤ T) ht
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have e : ∀ u : U, (∑ k : Level T, ∑ d : DyadicNode L,
      row x w L b t (.inr ((u,k),d)) ^ 2) = if w ≤ activity x z u then p else 0 := by
    intro u
    by_cases h : w ≤ activity x z u
    · convert byLevel x z u (fun _ => p) using 1
      · refine sum_congr rfl fun k _ => ?_
        by_cases he : mult x z u = k.val <;> simp [row, ← show z = t.val+1 from rfl, h,he,p]
      · simp [h]
    · simp [row, ← show z = t.val+1 from rfl, h]
  simp_rw [e]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  change (∑ d, (b * path L z d)^2) + S.card * p ≤ _
  simp_rw [mul_pow, ← mul_sum]
  change b^2*p + S.card*p ≤ _
  nlinarith [mul_le_mul_of_nonneg_left hp (sq_nonneg b),
    mul_le_mul hc hp (show 0 ≤ p from sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg b)]

lemma atomBound (x : TurnstileStream U T) (u : U) (c : ℤ) (s : Fin T)
    {b : ℝ} (hb : 0 < b) (hw : (w:ℝ)+1 ≤ b^2) :
    ∑ d, atom x w L b u c s d ^ 2 ≤ 2*((L:ℝ)+1) := by
  have h1 := energy (L := L) (light x w u c s)
    (by intro t; unfold light pulse; split_ifs <;> simp) (lightSupport x u c s)
  have h2 := energy (T := T) (L := L) (w := 1) (pulse s)
    (by intro t; unfold pulse; split <;> simp) (by
      apply le_trans (card_le_card (t := {s}) ?_) (card_singleton _).le
      intro i hi
      have hh := (mem_filter.mp hi).2
      rw [mem_singleton]
      apply Fin.ext
      unfold diff pulse at hh
      split_ifs at hh <;> first | omega | simp at hh)
  push_cast at h1 h2
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine le_trans (b := ((L:ℝ)+1) + (L+1)) (add_le_add ?_ ?_) (by linarith)
  · change (∑ d, (dyadicNodeSum L (diff T (light x w u c s)) d / b)^2) ≤ _
    simp_rw [div_pow, ← sum_div]
    rw [div_le_iff₀ (by positivity)]
    exact h1.trans (by rw [mul_comm]; gcongr)
  · rw [sum_eq_single u]
    · refine le_trans ?_ (oneLevel c (fun _ : Level T => (L:ℝ)+1) _ (by positivity) (fun _ => le_rfl))
      refine sum_le_sum fun k _ => ?_
      by_cases h : k.val = c
      · simpa [atom,h] using h2
      · simp [atom,h]
    · intro v _ hv
      simp [atom,hv]
    · simp

lemma readAtom (x : TurnstileStream U T) (u : U) (c : ℤ) (s t : Fin T)
    {b : ℝ} (hb : 0 < b) (ht : T ≤ 2^L) :
    ∑ d, row x w L b t d * atom x w L b u c s d =
      if s ≤ t ∧ mult x (t.val+1) u = c then 1 else 0 := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have e : (∑ d : DyadicNode L, row x w L b t (.inl d) * atom x w L b u c s (.inl d)) =
      light x w u c s (t.val+1) := by
    refine Eq.trans ?_ (readTree ht (light x w u c s) (by simp [light,pulse]) t)
    refine sum_congr rfl fun d _ => ?_
    simp only [row, atom, Sum.elim_inl]
    field_simp
  rw [e, sum_eq_single u]
  · let k : Level T := ⟨_,levelBound x (t.val+1) u⟩
    rw [sum_eq_single k]
    · have h := readTree ht (pulse s) (by simp [pulse]) t
      by_cases hw : w ≤ activity x (t.val+1) u <;>
        by_cases hc : mult x (t.val+1) u = c <;>
        simp [row,atom,k,hw,hc,h,light,pulse,
          show activity x (t.val+1) u < w ↔ ¬ w ≤ activity x (t.val+1) u by omega]
    · intro j _ hj
      have hn : mult x (t.val+1) u ≠ j.val := fun h => hj (Subtype.ext h.symm)
      simp [row,hn]
    · simp
  · intro v _ hv
    simp [atom,hv]
  · simp

variable {b : ℝ}

def rise (x : TurnstileStream U T) (w L : ℕ) (b : ℝ) (m : PresenceMode) (s : Fin T)
    (u : U) (a : ℤ) : EuclideanSpace ℝ (Axis U T L) :=
  WithLp.toLp 2 (atom x w L b u (-a) s) -
    match m with
    | .threshold => 0
    | .nonzero => WithLp.toLp 2 (atom x w L b u (-a-1) s)

def evalRow {D : Type} [Fintype D] (p : D → ℝ) (r : EuclideanSpace ℝ D) :=
  ∑ d, p d * r d

lemma evalSub {D : Type} [Fintype D] (p : D → ℝ) (r q : EuclideanSpace ℝ D) :
    evalRow p (r-q) = evalRow p r - evalRow p q := by
  simp [evalRow, mul_sub, sum_sub_distrib]

lemma readRise (x : TurnstileStream U T) (m : PresenceMode) (s t : Fin T)
    (u : U) (a : ℤ) (hb : 0 < b) (ht : T ≤ 2^L) :
    evalRow (row x w L b t) (rise x w L b m s u a) =
      if s ≤ t then presenceInd m (mult x (t.val+1) u + a + 1) -
        presenceInd m (mult x (t.val+1) u + a) else 0 := by
  unfold rise
  rw [evalSub]
  cases m <;> simp only [evalRow, readAtom x u _ s t hb ht,
    PiLp.zero_apply, mul_zero, sum_const_zero, presenceInd, presenceBool, decide_eq_true_eq]
  all_goals split_ifs <;> first | omega | ring

def unitCost : TurnstileEvent U → ℕ
  | .noop => 0
  | _ => 1

def price (e f : TurnstileEvent U) := if e = f then 0 else unitCost e + unitCost f

def changeVec (x : TurnstileStream U T) (w L : ℕ) (b : ℝ) (m : PresenceMode) (s : Fin T)
    (a : U → ℤ) : TurnstileEvent U → EuclideanSpace ℝ (Axis U T L)
  | .noop => 0
  | .insert u => rise x w L b m s u (a u)
  | .delete u => -rise x w L b m s u (a u - 1)

lemma changeBound (x : TurnstileStream U T) (m : PresenceMode) (s : Fin T)
    (a : U → ℤ) (e : TurnstileEvent U) (hb : 0 < b) (hw : (w:ℝ)+1 ≤ b^2) :
    ‖changeVec x w L b m s a e‖ ≤ unitCost e * (2 * Real.sqrt (2*((L:ℝ)+1))) := by
  have ha (u : U) (c : ℤ) :
      ‖(WithLp.toLp 2 (atom x w L b u c s) : EuclideanSpace ℝ _)‖ ≤
        Real.sqrt (2*((L:ℝ)+1)) := by
    apply Real.le_sqrt_of_sq_le
    simpa [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs] using atomBound (L := L) x u c s hb hw
  have hr (u : U) (z : ℤ) : ‖rise x w L b m s u z‖ ≤ 2 * Real.sqrt (2*((L:ℝ)+1)) := by
    cases m
    · simp only [rise, sub_zero]
      linarith [ha u (-z), Real.sqrt_nonneg (2*((L:ℝ)+1))]
    · exact (norm_sub_le _ _).trans ((add_le_add (ha u (-z)) (ha u (-z-1))).trans (by linarith))
  cases e <;> simp only [changeVec,unitCost,norm_neg,norm_zero,Nat.cast_one,one_mul,Nat.cast_zero,zero_mul,hr,le_refl]

def score (m : PresenceMode) (c : U → ℤ) := ∑ u, presenceInd m (c u)

lemma readChange (x : TurnstileStream U T) (m : PresenceMode) (s t : Fin T)
    (a : U → ℤ) (e : TurnstileEvent U) (hb : 0 < b) (ht : T ≤ 2^L) :
    evalRow (row x w L b t) (changeVec x w L b m s a e) =
      if s ≤ t then score m (fun u => mult x (t.val+1) u + a u + deltaEvent u e) -
        score m (fun u => mult x (t.val+1) u + a u) else 0 := by
  have hn : ∀ r, evalRow (row x w L b t) (-r) = -evalRow (row x w L b t) r := by
    simp [evalRow,sum_neg_distrib]
  cases e with
  | noop => simp [changeVec, evalRow,deltaEvent]
  | insert u =>
    rw [changeVec,readRise x m s t u _ hb ht]
    split
    · unfold score
      rw [← sum_sub_distrib, sum_eq_single u]
      · simp [deltaEvent]
      · intro v _ hv
        simp [deltaEvent,Ne.symm hv]
      · simp
    · rfl
  | delete u =>
    rw [changeVec,hn,readRise x m s t u _ hb ht]
    split
    · unfold score
      rw [← sum_sub_distrib, sum_eq_single u]
      · simp [deltaEvent,sub_eq_add_neg,add_assoc]
      · intro v _ hv
        simp [deltaEvent,Ne.symm hv]
      · simp
    · simp

def shift (x y : TurnstileStream U T) (j : ℕ) (u : U) := mult y j u - mult x j u

def stepVec (x y : TurnstileStream U T) (w L : ℕ) (b : ℝ) (m : PresenceMode) (s : Fin T) :=
  let v := changeVec x w L b m s (fun u => shift x y s.val u - deltaEvent u (x s))
  v (y s) - v (x s)

def hybrid (x y : TurnstileStream U T) (m : PresenceMode) (t : Fin T) (j : ℕ) :=
  score m (fun u => mult x (t.val+1) u + shift x y (min j (t.val+1)) u)

lemma readStep (x y : TurnstileStream U T) (m : PresenceMode) (s t : Fin T)
    (hb : 0 < b) (ht : T ≤ 2^L) :
    evalRow (row x w L b t) (stepVec x y w L b m s) =
      hybrid x y m t (s.val+1) - hybrid x y m t s.val := by
  simp only [stepVec,evalSub, readChange x m s t _ _ hb ht,hybrid]
  split
  next h =>
    rw [sub_sub_sub_cancel_right,min_eq_left (show s.val+1 ≤ t.val+1 by omega),
      min_eq_left (show s.val ≤ t.val+1 by omega)]
    unfold shift
    simp_rw [mult_succ y s, mult_succ x s]
    congr 2 <;> funext u <;> ring
  next h =>
    simp [min_eq_right (show t.val+1 ≤ s.val+1 by omega),
      min_eq_right (show t.val+1 ≤ s.val by omega)]

def cost (x y : TurnstileStream U T) := ∑ s, price (x s) (y s)

def totalVec (x y : TurnstileStream U T) (w L : ℕ) (b : ℝ) (m : PresenceMode) :=
  ∑ s, stepVec x y w L b m s

lemma totalBound (x y : TurnstileStream U T) (m : PresenceMode)
    (hb : 0 < b) (hw : (w:ℝ)+1 ≤ b^2) :
    ‖totalVec x y w L b m‖ ≤ cost x y * (2 * Real.sqrt (2*((L:ℝ)+1))) := by
  unfold cost totalVec
  rw [Nat.cast_sum,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun s _ => ?_)
  by_cases h : x s = y s
  · simp [stepVec,h,price]
  · rw [price, ite_eq_right_iff.mpr (fun he => (h he).elim),Nat.cast_add,add_comm (unitCost (x s):ℝ),add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (changeBound _ _ _ _ _ hb hw)
      (changeBound _ _ _ _ _ hb hw))

lemma readTotal (x y : TurnstileStream U T) (m : PresenceMode) (t : Fin T)
    (hb : 0 < b) (ht : T ≤ 2^L) :
    evalRow (row x w L b t) (totalVec x y w L b m) =
      score m (mult y (t.val+1)) - score m (mult x (t.val+1)) := by
  have e : evalRow (row x w L b t) (totalVec x y w L b m) =
      ∑ s, evalRow (row x w L b t) (stepVec x y w L b m s) := by
    simp only [evalRow,totalVec,WithLp.ofLp_sum,Finset.sum_apply,mul_sum]
    rw [sum_comm]
  rw [e]
  simp_rw [readStep x y m _ t hb ht]
  rw [Fin.sum_univ_eq_sum_range (fun j => hybrid x y m t (j+1) - hybrid x y m t j),
    sum_range_sub]
  simp [hybrid,shift]

omit [Fintype U] in
theorem prefixRows {x y : TurnstileStream U T} (t : Fin T) (h : ∀ i ≤ t, x i = y i) :
    row x w L b t = row y w L b t := by
  have ha (u : U) : activity x (t.val+1) u = activity y (t.val+1) u := by
    refine sum_congr rfl fun i _ => ?_
    split
    next hi => rw [h i (by omega)]
    next => rfl
  have hm (u : U) : mult x (t.val+1) u = mult y (t.val+1) u := by
    refine sum_congr rfl fun i _ => ?_
    split
    next hi => rw [h i (by omega)]
    next => rfl
  funext d
  cases d <;> simp [row, ha, hm]

def secantMap (m : PresenceMode) (x : TurnstileStream U T)
    (k : TurnstileStream U T → ℕ) (t : Fin T) (y : TurnstileStream U T) :=
  (score m (mult y (t.val+1)) - score m (mult x (t.val+1))) / k y

/-- A common left factor for every normalized column, including larger
denominators such as intrinsic distances. The bound is on the squared cost. -/
theorem explicitFactors (x : TurnstileStream U T) (m : PresenceMode)
    (k : TurnstileStream U T → ℕ) (hk : ∀ y, cost x y ≤ k y)
    (hw : 0 < w) (hT : T ≤ w*w) (hl : T ≤ 2^L) :
    ∃ R : TurnstileStream U T → Axis U T L → ℝ,
      (∀ t y, secantMap m x k t y =
        ∑ d, row x w L (Real.sqrt ((w:ℝ)+1)) t d * R y d) ∧
      (∀ t, ∑ d, row x w L (Real.sqrt ((w:ℝ)+1)) t d ^ 2 ≤
        2*((w:ℝ)+1)*((L:ℝ)+1)) ∧ (∀ y, ∑ d, R y d ^ 2 ≤ 8*((L:ℝ)+1)) := by
  let a := Real.sqrt ((w:ℝ)+1)
  have ha : 0 < a := by unfold a; positivity
  have he : a^2 = (w:ℝ)+1 := Real.sq_sqrt (by positivity)
  let r := fun y => ((k y:ℝ)⁻¹) • totalVec x y w L a m
  refine ⟨fun y => (r y).ofLp,?_,?_,?_⟩
  · intro t y
    unfold secantMap
    rw [← readTotal (w := w) x y m t ha hl]
    simp only [evalRow,r,PiLp.smul_apply,smul_eq_mul,div_eq_mul_inv,sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  · intro t
    change ∑ d, row x w L a t d ^ 2 ≤ 2*((w:ℝ)+1)*((L:ℝ)+1)
    refine (rowBound x t hw ?_).trans (by rw [he])
    rw [he]
    exact (show (T:ℝ) ≤ w*w by exact_mod_cast hT).trans (by nlinarith [(Nat.cast_nonneg w : (0:ℝ) ≤ w)])
  · intro y
    have hr : ‖r y‖ ≤ 2 * Real.sqrt (2*((L:ℝ)+1)) := by
      unfold r
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      by_cases hz : k y = 0
      · simp [hz]
      rw [inv_mul_le_iff₀ (by positivity)]
      exact (totalBound x y m ha he.ge).trans (by gcongr; exact hk y)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hr 2
    rw [EuclideanSpace.norm_sq_eq,mul_pow,Real.sq_sqrt (by positivity)] at hsq
    simpa [Real.norm_eq_abs,show (2:ℝ)^2 * (2*(L+1:ℝ)) = 8*(L+1:ℝ) by ring] using hsq

theorem allSecantUpper (x : TurnstileStream U T) (m : PresenceMode)
    (k : TurnstileStream U T → ℕ) (hk : ∀ y, cost x y ≤ k y)
    (hw : 0 < w) (hT : T ≤ w*w) (hl : T ≤ 2^L) :
    Factors (secantMap m x k) (16*((w:ℝ)+1)*((L:ℝ)+1)^2) := by
  obtain ⟨R,hf,hL,hR⟩ := explicitFactors x m k hk hw hT hl
  exact ⟨Axis U T L,inferInstance,row x w L (Real.sqrt ((w:ℝ)+1)),R,
    2*((w:ℝ)+1)*((L:ℝ)+1),8*((L:ℝ)+1),by positivity,by positivity,
    by ring_nf; exact le_rfl,hf,hL,hR⟩

theorem fourthRootUpper (x : TurnstileStream U T) (m : PresenceMode) :
    Factors (secantMap m x (cost x))
      (16*((T.sqrt:ℝ)+2)*((Nat.clog 2 T:ℝ)+1)^2) := by
  simpa [add_assoc,one_add_one_eq_two] using allSecantUpper x m (cost x) (fun _ => le_rfl)
    (Nat.succ_pos T.sqrt) (Nat.lt_succ_sqrt T).le (Nat.le_pow_clog (by decide : 1 < 2) T)

def covariance (w L : ℕ) (x : TurnstileStream U T) (i j : Fin T) :=
  let A := row x w L (Real.sqrt ((w:ℝ)+1))
  8*((L:ℝ)+1) * ∑ d, A i d * A j d

theorem prefixCovariance {x y : TurnstileStream U T} (t : Fin T)
    (h : ∀ i ≤ t, x i = y i) (i j : Fin T) (hi : i ≤ t) (hj : j ≤ t) :
    covariance w L x i j = covariance w L y i j := by
  unfold covariance
  dsimp only
  rw [prefixRows i (fun k hk => h k (hk.trans hi)),prefixRows j (fun k hk => h k (hk.trans hj))]

theorem secantPSD (x : TurnstileStream U T) (m : PresenceMode)
    (k : TurnstileStream U T → ℕ) (hk : ∀ y, cost x y ≤ k y)
    (hw : 0 < w) (hT : T ≤ w*w) (hl : T ≤ 2^L) :
    (∀ i, covariance w L x i i ≤ 16*((w:ℝ)+1)*((L:ℝ)+1)^2) ∧
    ∀ y (v : Fin T → ℝ), (∑ i, v i * secantMap m x k i y)^2 ≤
      ∑ i, ∑ j, v i * v j * covariance w L x i j := by
  obtain ⟨R,hf,hL,hR⟩ := explicitFactors x m k hk hw hT hl
  let A := row x w L (Real.sqrt ((w:ℝ)+1))
  constructor
  · intro i
    unfold covariance
    simp only [← sq]
    exact (mul_le_mul_of_nonneg_left (hL i) (by positivity : 0 ≤ 8*((L:ℝ)+1))).trans
      (by ring_nf; exact le_rfl)
  intro y v
  let z := fun d => ∑ i, v i * A i d
  have he : (∑ i, v i * secantMap m x k i y) = ∑ d, z d * R y d := by
    simp only [hf,z,A,mul_sum,sum_mul,mul_assoc]
    rw [sum_comm]
  rw [he]
  refine (sum_mul_sq_le_sq_mul_sq univ z (R y)).trans ?_
  refine (mul_le_mul_of_nonneg_left (hR y) (sum_nonneg fun _ _ => sq_nonneg _)).trans ?_
  apply le_of_eq
  simp only [z,sq,covariance,A,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun _ _ => by ring

section SpecAuditWitnesses

theorem secantUpperWitness (x : TurnstileStream (Fin 65536) 4294967296) (m : PresenceMode) :
    ∃ q : ℝ, Factors (secantMap m x (cost x)) q ∧ q < 4294967296 := by
  refine ⟨_,allSecantUpper x m _ (fun _ => le_rfl) (w := 65536) (L := 32)
    (by decide) (by decide) (by decide), ?_⟩
  norm_num

end SpecAuditWitnesses
end SecantTree

namespace Adaptive
open ProbabilityTheory
open scoped NNReal

/- Scalar likelihood calculations adapted from DPTheory.Paper06. They are
included here to keep this proof independent of the halfspace development. -/
/-- Helper: conclude `renyiDiv r P Q ≤ ofReal a` from absolute continuity and moment bound. -/
lemma renyiDiv_le_of_moment {β : Type*} [MeasurableSpace β]
    {r : ℝ} (hr : 1 < r) (P Q : Measure β)
    {a : ℝ} (ha : 0 ≤ a) (hac : P ≪ Q)
    (hI_le : ∫⁻ x, (P.rnDeriv Q x) ^ r ∂Q ≤ ENNReal.ofReal (Real.exp ((r - 1) * a))) :
    renyiDiv r P Q ≤ ENNReal.ofReal a := by
  have hr1 : 0 < r - 1 := by linarith
  have hI_ne_top : ∫⁻ x, (P.rnDeriv Q x) ^ r ∂Q ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hI_le
  rw [renyiDiv_of_ac hr hac hI_ne_top]
  refine ENNReal.ofReal_le_ofReal ?_
  have htoReal : (∫⁻ x, (P.rnDeriv Q x) ^ r ∂Q).toReal ≤ Real.exp ((r - 1) * a) := by
    have h := (ENNReal.toReal_le_toReal hI_ne_top ENNReal.ofReal_ne_top).mpr hI_le
    rwa [ENNReal.toReal_ofReal (Real.exp_nonneg _)] at h
  by_cases h0 : (∫⁻ x, (P.rnDeriv Q x) ^ r ∂Q).toReal = 0
  · rw [h0, Real.log_zero, mul_zero]; exact ha
  · have hpos : 0 < (∫⁻ x, (P.rnDeriv Q x) ^ r ∂Q).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h0)
    have hlog := Real.log_le_log hpos htoReal
    rw [Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (inv_pos.mpr hr1).le
    rwa [← mul_assoc, inv_mul_cancel₀ hr1.ne', one_mul] at hmul

/-- Joint measurability of `gaussianPDF (q ω) v (x ω)` in `ω` for measurable `q, x : Ω → ℝ`. -/
lemma measurable_gaussianPDF_comp {Ω : Type*} [MeasurableSpace Ω]
    {q x : Ω → ℝ} (hq : Measurable q) (hx : Measurable x) (v : ℝ≥0) :
    Measurable (fun ω => gaussianPDF (q ω) v (x ω)) := by
  unfold gaussianPDF gaussianPDFReal
  refine Measurable.ennreal_ofReal ?_
  refine measurable_const.mul (Real.measurable_exp.comp ?_)
  exact (((hx.sub hq).pow_const 2).neg).div measurable_const

/-- Joint measurability of `gaussianPDF (q b) v x` in `(b, x)` whenever `q : β → ℝ` is measurable. -/
lemma measurable_gaussianPDF_uncurry {β : Type*} [MeasurableSpace β]
    {q : β → ℝ} (hq : Measurable q) (v : ℝ≥0) :
    Measurable (fun p : β × ℝ => gaussianPDF (q p.1) v p.2) :=
  measurable_gaussianPDF_comp (hq.comp measurable_fst) measurable_snd v

/-- Measurability of the adaptive Gaussian kernel `b ↦ gaussianReal (q b) v`. -/
lemma measurable_gaussianReal_comp {β : Type*} [MeasurableSpace β]
    {q : β → ℝ} (hq : Measurable q) {v : ℝ≥0} (hv : v ≠ 0) :
    Measurable (fun b => gaussianReal (q b) v) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have heq : (fun b => gaussianReal (q b) v s) =
      fun b => ∫⁻ x, s.indicator (fun x => gaussianPDF (q b) v x) x ∂volume := by
    funext b
    rw [gaussianReal_of_var_ne_zero (q b) hv, withDensity_apply _ hs, ← lintegral_indicator hs]
  rw [heq]
  have hind : Measurable (fun p : β × ℝ => s.indicator (fun x => gaussianPDF (q p.1) v x) p.2) := by
    have hset : MeasurableSet (Set.univ ×ˢ s : Set (β × ℝ)) := MeasurableSet.univ.prod hs
    have heq' : (fun p : β × ℝ => s.indicator (fun x => gaussianPDF (q p.1) v x) p.2) =
        (Set.univ ×ˢ s).indicator (fun p : β × ℝ => gaussianPDF (q p.1) v p.2) := by
      funext ⟨b, x⟩
      by_cases hx : x ∈ s <;> simp [hx]
    rw [heq']
    exact (measurable_gaussianPDF_uncurry hq v).indicator hset
  exact hind.lintegral_prod_right'

/-- Adaptive scalar Gaussian Markov kernel `b ↦ N(q b, v)`. -/
noncomputable def gaussianRealKernel {β : Type*} [MeasurableSpace β]
    (q : β → ℝ) (hq : Measurable q) (v : ℝ≥0) (hv : v ≠ 0) : Kernel β ℝ where
  toFun b := gaussianReal (q b) v
  measurable' := measurable_gaussianReal_comp hq hv

instance instIsMarkovKernelGaussianReal {β : Type*} [MeasurableSpace β]
    (q : β → ℝ) (hq : Measurable q) (v : ℝ≥0) (hv : v ≠ 0) :
    IsMarkovKernel (gaussianRealKernel q hq v hv) :=
  ⟨fun b => inferInstanceAs (IsProbabilityMeasure (gaussianReal (q b) v))⟩

/-- Exact `r`-th moment of the Gaussian PDF ratio under `N(μ₂, v)`. -/
lemma lintegral_gaussianPDF_ratio_rpow {r : ℝ} (_hr : 1 < r) (μ₁ μ₂ : ℝ)
    {v : ℝ≥0} (hv : v ≠ 0) :
    ∫⁻ x, (gaussianPDF μ₁ v x / gaussianPDF μ₂ v x) ^ r ∂(gaussianReal μ₂ v) =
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
  calc ∫⁻ x, (gaussianPDF μ₁ v x / gaussianPDF μ₂ v x) ^ r ∂(gaussianReal μ₂ v)
      = ∫⁻ x, (gaussianPDF μ₁ v x / gaussianPDF μ₂ v x) ^ r * gaussianPDF μ₂ v x := by
          rw [gaussianReal_of_var_ne_zero μ₂ hv]
          have hm : AEMeasurable (fun x => (gaussianPDF μ₁ v x / gaussianPDF μ₂ v x) ^ r) volume :=
            (((measurable_gaussianPDF μ₁ v).div (measurable_gaussianPDF μ₂ v)).pow_const r).aemeasurable
          rw [lintegral_withDensity_eq_lintegral_mul₀ (measurable_gaussianPDF μ₂ v).aemeasurable hm]
          exact lintegral_congr fun x => mul_comm _ _
    _ = ∫⁻ x, ENNReal.ofReal C * gaussianPDF μr v x := lintegral_congr hpoint
    _ = ENNReal.ofReal C * ∫⁻ x, gaussianPDF μr v x :=
          lintegral_const_mul _ (measurable_gaussianPDF μr v)
    _ = ENNReal.ofReal C := by rw [lintegral_gaussianPDF_eq_one μr hv, mul_one]

/-- Exact density relation between two Gaussians with the same variance `v ≠ 0`. -/
lemma gaussianReal_eq_withDensity_ratio (μ₁ μ₂ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianReal μ₁ v =
      (gaussianReal μ₂ v).withDensity (fun x => gaussianPDF μ₁ v x / gaussianPDF μ₂ v x) := by
  rw [gaussianReal_of_var_ne_zero μ₁ hv, gaussianReal_of_var_ne_zero μ₂ hv]
  change volume.withDensity (gaussianPDF μ₁ v) =
    (volume.withDensity (gaussianPDF μ₂ v)).withDensity (gaussianPDF μ₁ v / gaussianPDF μ₂ v)
  rw [← withDensity_mul volume (measurable_gaussianPDF μ₂ v)
        ((measurable_gaussianPDF μ₁ v).div (measurable_gaussianPDF μ₂ v))]
  congr 1
  funext x
  have hpos : gaussianPDF μ₂ v x ≠ 0 := (gaussianPDF_pos μ₂ hv x).ne'
  exact (ENNReal.mul_div_cancel hpos gaussianPDF_ne_top).symm

lemma jointDensity {B : Type} [MeasurableSpace B] (P₁ Q₁ : Measure B)
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure Q₁]
    (κ₁ κ₂ : Kernel B ℝ) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    (f₁ : B → ℝ≥0∞) (hf₁m : Measurable f₁) (hP₁ : P₁ = Q₁.withDensity f₁)
    (g : B × ℝ → ℝ≥0∞) (hg : Measurable g)
    (hwd_k : ∀ b, κ₁ b = (κ₂ b).withDensity (fun c => g (b, c))) :
    P₁.compProd κ₁ = (Q₁.compProd κ₂).withDensity (fun p => f₁ p.1 * g p) := by
  have hfgm : Measurable (fun p : B × ℝ => f₁ p.1 * g p) :=
    (hf₁m.comp measurable_fst).mul hg
  have hwd : P₁.compProd κ₁ = (Q₁.compProd κ₂).withDensity (fun p => f₁ p.1 * g p) := by
    ext S hS
    rw [withDensity_apply _ hS, Measure.compProd_apply hS, ← lintegral_indicator hS,
        Measure.lintegral_compProd (hfgm.indicator hS)]
    conv_lhs => rw [hP₁]
    rw [lintegral_withDensity_eq_lintegral_mul₀ hf₁m.aemeasurable
          (Kernel.measurable_kernel_prodMk_left hS).aemeasurable]
    refine lintegral_congr fun b => ?_
    change f₁ b * κ₁ b (Prod.mk b ⁻¹' S) = _
    have hgi : Measurable ((Prod.mk b ⁻¹' S).indicator (fun c => g (b, c))) :=
      (hg.comp (measurable_const.prodMk measurable_id)).indicator (measurable_prodMk_left hS)
    rw [hwd_k b, withDensity_apply _ (measurable_prodMk_left hS),
        ← lintegral_indicator (measurable_prodMk_left hS),
        ← lintegral_const_mul _ hgi]
    refine lintegral_congr fun c => ?_
    by_cases hbc : (b, c) ∈ S
    · simp [Set.indicator_of_mem hbc, Set.indicator_of_mem (show c ∈ Prod.mk b ⁻¹' S from hbc)]
    · simp [Set.indicator_of_notMem hbc,
            Set.indicator_of_notMem (show c ∉ Prod.mk b ⁻¹' S from hbc)]
  exact hwd

abbrev Hist (n : ℕ) := Fin n → ℝ
abbrev Query (X : Type) := ∀ n : ℕ, X → Hist n → ℝ

variable {X : Type} {v : ℝ≥0} {n : ℕ}

def append (p : Hist n × ℝ) : Hist (n+1) := Fin.snoc p.1 p.2
def splitHist (z : Hist (n+1)) : Hist n × ℝ := (fun j => z j.castSucc, z (Fin.last n))

lemma split_append (p : Hist n × ℝ) : splitHist (append p) = p := by
  ext <;> simp [splitHist,append]

lemma splitMeas : Measurable (@splitHist n) :=
  by
  unfold splitHist
  fun_prop

lemma pushDensity (P Q : Measure (Hist n × ℝ)) (f : Hist n × ℝ → ℝ≥0∞)
    (hf : Measurable f) (h : P = Q.withDensity f) :
    P.map append = (Q.map append).withDensity (f ∘ splitHist) := by
  ext S hS
  have hm : Measurable (@append n) := measurable_finSnoc
  rw [Measure.map_apply hm hS,h,withDensity_apply _ (hm hS),withDensity_apply _ hS,
    ← lintegral_indicator hS,lintegral_map ((hf.comp splitMeas).indicator hS) hm,
    ← lintegral_indicator (hm hS)]
  refine lintegral_congr fun p => ?_
  by_cases hp : append p ∈ S
  · rw [Set.indicator_of_mem (show p ∈ append ⁻¹' S from hp),Set.indicator_of_mem hp]
    simp [split_append]
  · rw [Set.indicator_of_notMem (show p ∉ append ⁻¹' S from hp),Set.indicator_of_notMem hp]

def transcript (q : Query X) (hq : ∀ i x, Measurable (q i x)) (hv : v ≠ 0) :=
  adaptivePi (fun i x => gaussianRealKernel (q i x) (hq i x) v hv)

instance probTranscript (q : Query X) (hq : ∀ i x, Measurable (q i x)) (hv : v ≠ 0)
    (x : X) : IsProbabilityMeasure (transcript q hq hv n x) := by
  unfold transcript
  infer_instance

def spent (q : Query X) (x y : X) : ∀ n, Hist n → ℝ
  | 0, _ => 0
  | i+1, z => let h := (splitHist z).1
              spent q x y i h + (q i x h - q i y h)^2

lemma spentMeas (q : Query X) (hq : ∀ i x, Measurable (q i x)) (x y : X) (n : ℕ) :
    Measurable (spent q x y n) := by
  induction n with
  | zero => simp only [spent]; exact measurable_const
  | succ i ih =>
    simp only [spent]
    exact (ih.comp splitMeas.fst).add ((((hq i x).sub (hq i y)).pow_const 2).comp splitMeas.fst)

def ef (a : ℝ) := ENNReal.ofReal (Real.exp a)

lemma efAdd (a b : ℝ) : ef (a+b) = ef a * ef b := by
  rw [ef,Real.exp_add,ENNReal.ofReal_mul (Real.exp_nonneg _)]
  rfl

set_option maxHeartbeats 800000 in
/-- The normalized likelihood power has expectation one even when the
squared displacement of each next Gaussian depends on the observed path. -/
theorem likelihood (q : Query X) (hq : ∀ i x, Measurable (q i x)) (hv : v ≠ 0)
    (x y : X) {r : ℝ} (hr : 1 < r) (n : ℕ) :
    ∃ f : Hist n → ℝ≥0∞, Measurable f ∧
      transcript q hq hv n x = (transcript q hq hv n y).withDensity f ∧
      ∫⁻ z, f z ^ r * ef (-(r*(r-1)*spent q x y n z / (2*v))) ∂transcript q hq hv n y = 1 := by
  induction n with
  | zero =>
    refine ⟨fun _ => 1,measurable_const,?_,?_⟩
    · simp [transcript,adaptivePi]
    · simp [spent,ef]
  | succ i ih =>
    obtain ⟨f,hf,hd,hi⟩ := ih
    let K := fun a => gaussianRealKernel (q i a) (hq i a) v hv
    let P := fun a => (transcript q hq hv i a).compProd (K a)
    let g := fun p : Hist i × ℝ => gaussianPDF (q i x p.1) v p.2 / gaussianPDF (q i y p.1) v p.2
    have hg : Measurable g :=
      (measurable_gaussianPDF_uncurry (hq i x) v).div (measurable_gaussianPDF_uncurry (hq i y) v)
    let F := fun p : Hist i × ℝ => f p.1 * g p
    have hF : Measurable F := (hf.comp measurable_fst).mul hg
    have hP : P x = (P y).withDensity F :=
      jointDensity _ _ (K x) (K y) f hf hd g hg (fun h => gaussianReal_eq_withDensity_ratio _ _ hv)
    refine ⟨F ∘ splitHist,hF.comp splitMeas,pushDensity _ _ F hF hP,?_⟩
    let W := fun z : Hist (i+1) =>
      (F (splitHist z)) ^ r * ef (-(r*(r-1)*spent q x y (i+1) z / (2*v)))
    have hW : Measurable W := by
      exact ((hF.comp splitMeas).pow_const r).mul
        (Real.measurable_exp.comp (((measurable_const.mul (spentMeas q hq x y _)).div
          measurable_const).neg)).ennreal_ofReal
    change ∫⁻ z, W z ∂(P y).map append = 1
    have hm : Measurable (@append i) := measurable_finSnoc
    rw [lintegral_map hW hm, ← hi]
    unfold P
    rw [Measure.lintegral_compProd (show Measurable (fun p => W (append p)) from hW.comp hm)]
    refine lintegral_congr fun h => ?_
    let A := r*(r-1)*spent q x y i h / (2*v)
    let B := r*(r-1)*(q i x h - q i y h)^2 / (2*v)
    have hpoint (z : ℝ) : W (append (h,z)) = f h ^ r * g (h,z) ^ r * ef (-(A+B)) := by
      simp only [W,spent,split_append,F,ENNReal.mul_rpow_of_nonneg _ _ (by linarith : 0 ≤ r)]
      simp only [A,B,mul_add,add_div]
    change ∫⁻ z, W (append (h,z)) ∂gaussianReal (q i y h) v = f h ^ r * ef (-A)
    have hg' : Measurable (fun z => g (h,z)^r) :=
      (hg.comp (measurable_const.prodMk measurable_id)).pow_const _
    simp_rw [hpoint]
    rw [lintegral_mul_const _ (show Measurable (fun z => f h ^ r * g (h,z)^r) from measurable_const.mul hg'),lintegral_const_mul _ hg']
    have hgI : ∫⁻ z, g (h,z)^r ∂gaussianReal (q i y h) v = ef B :=
      lintegral_gaussianPDF_ratio_rpow hr (q i x h) (q i y h) hv
    rw [hgI,mul_assoc (f h ^ r),← efAdd,show B + -(A+B) = -A by ring]

theorem adaptiveGaussian (q : Query X) (hq : ∀ i x, Measurable (q i x)) (hv : v ≠ 0)
    {E : X → X → Prop} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hs : ∀ x y, E x y → ∀ z, spent q x y n z ≤ 2*v*ρ) :
    ProbZCDP (transcript q hq hv n) E ρ := by
  refine ⟨fun _ => inferInstance,hρ,?_⟩
  intro x y he r hr
  obtain ⟨f,hf,hd,hi⟩ := likelihood q hq hv x y hr n
  let P := transcript q hq hv n x
  let Q := transcript q hq hv n y
  have hac : P ≪ Q := by
    unfold P Q
    rw [hd]
    exact withDensity_absolutelyContinuous _ _
  have hn : P.rnDeriv Q =ᵐ[Q] f := by
    unfold P Q
    rw [hd]
    exact Measure.rnDeriv_withDensity _ hf
  have hr0 : 0 < r := by linarith
  refine renyiDiv_le_of_moment hr P Q (mul_nonneg hr0.le hρ) hac ?_
  let c := (r-1)*(r*ρ)
  let W := fun z => ef (-(r*(r-1)*spent q x y n z/(2*v)))
  have hm : Measurable W :=
    (Real.measurable_exp.comp (((measurable_const.mul (spentMeas q hq x y _)).div
      measurable_const).neg)).ennreal_ofReal
  calc
    _ = ∫⁻ z, f z ^ r ∂Q := lintegral_congr_ae (hn.mono fun _ h => by rw [h])
    _ ≤ ∫⁻ z, f z ^ r * W z * ef c ∂Q := by
      refine lintegral_mono fun z => ?_
      unfold W
      rw [mul_assoc,← efAdd]
      apply le_mul_of_one_le_right'
      have hv' : (0:ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
      have hd' : r*(r-1)*spent q x y n z / (2*v) ≤ c := by
        rw [div_le_iff₀ (by positivity)]
        exact (mul_le_mul_of_nonneg_left (hs x y he z)
          (mul_nonneg hr0.le (by linarith))).trans (by unfold c; ring_nf; exact le_rfl)
      exact ENNReal.one_le_ofReal.mpr (Real.one_le_exp_iff.mpr (by linarith))
    _ = _ := by
      rw [lintegral_mul_const _ (show Measurable (fun z => f z ^ r * W z) from (hf.pow_const r).mul hm)]
      change (∫⁻ z, f z ^ r * W z ∂Q) * ef c = ef c
      exact congrArg (· * ef c) hi |>.trans (one_mul _)

theorem adaptiveApprox (q : Query X) (hq : ∀ i x, Measurable (q i x)) (hv : v ≠ 0)
    {E : X → X → Prop} {ε δ : ℝ} (he : 0 < ε) (he' : ε ≤ 1) (hd : 0 < δ) (hd' : δ < 1/2)
    (hs : ∀ x y, E x y → ∀ z, spent q x y n z ≤ 2*v*(ε^2/(16*Real.log (1/δ)))) :
    ProbApproxDP (transcript q hq hv n) E ε δ := by
  have hl : 0 < Real.log (1/δ) := Real.log_pos ((one_lt_div hd).mpr (by linarith))
  refine ⟨fun _ => inferInstance,he.le,hd.le,Paper08.zcdp_to_approxDP_calibrated he he' hd hd' ?_⟩
  exact (adaptiveGaussian q hq hv (by positivity : 0 ≤ ε^2/(16*Real.log (1/δ))) hs).2.2

lemma transcriptEq (q : Query X) (hq : ∀ i x, Measurable (q i x)) (hv : v ≠ 0)
    (x y : X) (h : ∀ j < n, q j x = q j y) :
    transcript q hq hv n x = transcript q hq hv n y := by
  induction n with
  | zero => rfl
  | succ i ih =>
    have hk : gaussianRealKernel (q i x) (hq i x) v hv = gaussianRealKernel (q i y) (hq i y) v hv := by
      apply Kernel.ext
      intro z
      change gaussianReal (q i x z) v = gaussianReal (q i y z) v
      rw [h i (by omega)]
    have prev := ih fun j hj => h j (by omega)
    unfold transcript at *
    rw [adaptivePi,adaptivePi,prev,hk]

theorem adaptiveOnline (q : Query X) (hq : ∀ i x, Measurable (q i x)) (hv : v ≠ 0)
    {U : Fin n → X → X → Prop}
    (hu : ∀ i x y, U i x y → ∀ j ≤ i.val, q j x = q j y) :
    Online U (transcript q hq hv n) := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ i ih =>
    intro j x y h S hS hp
    by_cases hj : j.val = i
    · rw [transcriptEq q hq hv x y (fun l hl => hu j x y h l (by omega))]
    let k : Fin i := ⟨j.val, by omega⟩
    let A := (fun z : Hist i => append (z,0)) ⁻¹' S
    have hm : Measurable (@append i) := measurable_finSnoc
    have ha : MeasurableSet A := (hm.comp (measurable_id.prodMk measurable_const)) hS
    have he (z : Hist i) (a b : ℝ) : append (z,a) ∈ S ↔ append (z,b) ∈ S := by
      apply hp
      intro l hl
      let d : Fin i := ⟨l.val,by omega⟩
      rw [show l = d.castSucc by rfl]
      simp [append]
    have eq (a : X) : transcript q hq hv (i+1) a S = transcript q hq hv i a A := by
      let K := gaussianRealKernel (q i a) (hq i a) v hv
      change ((transcript q hq hv i a).compProd K).map append S = _
      rw [Measure.map_apply hm hS,Measure.compProd_apply (hm hS),
        ← lintegral_indicator_one ha]
      refine lintegral_congr fun z => ?_
      by_cases hz : z ∈ A
      · have hall : Prod.mk z ⁻¹' (append ⁻¹' S) = Set.univ :=
          Set.eq_univ_of_forall fun b => (he z b 0).mpr hz
        rw [hall,measure_univ,Set.indicator_of_mem hz]
        rfl
      · have hem : Prod.mk z ⁻¹' (append ⁻¹' S) = ∅ :=
          Set.eq_empty_of_forall_notMem fun b hb => hz ((he z b 0).mp hb)
        rw [hem,measure_empty,Set.indicator_of_notMem hz]
    rw [eq,eq]
    refine ih (U := fun l => U l.castSucc) (fun l => hu l.castSucc) k x y h A ha ?_
    intro z z' hz
    apply hp
    intro l hl
    let d : Fin i := ⟨l.val,by omega⟩
    rw [show l = d.castSucc by rfl]
    simpa [append] using hz d (by exact hl)

/-- Recovering the innovation at a step gives the same centered law for
every input, even when the conditional mean is nonlinear in the past. -/
theorem innovationLaw (q : Query X) (hq : ∀ i x, Measurable (q i x)) (hv : v ≠ 0)
    (x : X) (i : ℕ) :
    (transcript q hq hv (i+1) x).map
      (fun z => (splitHist z).2 - q i x (splitHist z).1) = gaussianReal 0 v := by
  let K := gaussianRealKernel (q i x) (hq i x) v hv
  let f := fun z : Hist (i+1) => (splitHist z).2 - q i x (splitHist z).1
  have hm : Measurable f := splitMeas.snd.sub ((hq i x).comp splitMeas.fst)
  have ha : Measurable (@append i) := measurable_finSnoc
  change (((transcript q hq hv i x).compProd K).map append).map f = _
  ext S hS
  rw [Measure.map_apply hm hS,Measure.map_apply ha (hm hS),Measure.compProd_apply (ha (hm hS))]
  have he (z : Hist i) : K z (Prod.mk z ⁻¹' (append ⁻¹' (f ⁻¹' S))) = gaussianReal 0 v S := by
    have e : Prod.mk z ⁻¹' (append ⁻¹' (f ⁻¹' S)) = (· - q i x z) ⁻¹' S := by
      ext a
      simp only [Set.mem_preimage,f,split_append]
    rw [e]
    change gaussianReal (q i x z) v _ = _
    rw [← Measure.map_apply (show Measurable (fun a : ℝ => a - q i x z) by fun_prop) hS,gaussianReal_map_sub_const,sub_self]
  simp_rw [he]
  simp

section SpecAuditWitnesses

def feedback : Query Count
  | 0, _, _ => 0
  | i+1, x, z => (x.val:ℝ) + |z (Fin.last i)|

lemma feedbackMeas (i : ℕ) (x : Count) : Measurable (feedback i x) := by
  cases i with
  | zero => exact measurable_const
  | succ i =>
    change Measurable (fun z : Hist (i+1) => (x.val:ℝ) + |z (Fin.last i)|)
    fun_prop

def feedbackLaw := transcript feedback feedbackMeas (by norm_num : (128:ℝ≥0) ≠ 0) 2

theorem adaptiveWitness :
    Online countPrefix feedbackLaw ∧ ProbZCDP feedbackLaw countEdge (1/256) ∧
    ProbApproxDP feedbackLaw countEdge (1/2) (1/16) ∧
    ∀ x, (∫ z, ((splitHist z).2 - feedback 1 x (splitHist z).1)^2 ∂feedbackLaw x) < 512^2 := by
  have hv : (128:ℝ≥0) ≠ 0 := by norm_num
  have hs : ∀ x y, countEdge x y → ∀ z, spent feedback x y 2 z ≤ 1 := by
    intro x y he z
    have hh : |(x.val:ℝ) - y.val| ≤ 1 := by
      unfold countEdge countQ at he
      exact_mod_cast he
    have h := pow_le_pow_left₀ (abs_nonneg _) hh 2
    simpa [spent,feedback] using h
  refine ⟨adaptiveOnline feedback feedbackMeas hv ?_,
    adaptiveGaussian feedback feedbackMeas hv (by norm_num) ?_,
    adaptiveApprox feedback feedbackMeas hv (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ?_,?_⟩
  · intro i x y h j hj
    rcases h with rfl|rfl
    · have : j = 0 := by omega
      subst j
      rfl
    · rfl
  · intro x y h z
    exact (hs x y h z).trans (by norm_num)
  · intro x y h z
    refine (hs x y h z).trans ?_
    rw [show (1:ℝ)/(1/16) = 2^4 by norm_num,Real.log_pow]
    have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    push_cast
    linarith [Real.log_two_lt_d9]
  · intro x
    have hm : Measurable (fun z : Hist 2 => (splitHist z).2 - feedback 1 x (splitHist z).1) :=
      splitMeas.snd.sub ((feedbackMeas 1 x).comp splitMeas.fst)
    have h := variance_fun_id_gaussianReal (μ := 0) (v := 128)
    rw [variance_eq_integral (by fun_prop),integral_id_gaussianReal] at h
    simp only [sub_zero] at h
    unfold feedbackLaw
    rw [← integral_map hm.aemeasurable (f := fun a : ℝ => a^2)
      ((measurable_id.pow_const 2).aestronglyMeasurable),innovationLaw,h]
    norm_num

end SpecAuditWitnesses
end Adaptive

namespace Shrinking
open ProbabilityTheory Paper08
open scoped NNReal

variable {n d : ℕ} {v : ℝ≥0}

def signBit (x : Bool) : ℝ := if x then 1 else -1

def centered (x : Fin n → Bool) (j : Fin n) := signBit (x j)/2

def encode (R : Fin n → Fin d → ℝ) (x : Fin n → Bool) (k : Fin d) :=
  ∑ j, R j k * centered x j

def base (A : Mat n) (i : Fin n) := ∑ j, A i j/2

def decode (A : Mat n) (L : Fin n → Fin d → ℝ) (z : Fin d → ℝ) (i : Fin n) :=
  base A i + proj (L i) z

def truth (A : Mat n) (x : Fin n → Bool) (i : Fin n) := ∑ j, if x j then A i j else 0

def mechanism (A : Mat n) (L R : Fin n → Fin d → ℝ) (v : ℝ≥0) (x : Fin n → Bool) :=
  (gaussianVecMech (encode R) v x).map (decode A L)

lemma decMeas (A : Mat n) (L : Fin n → Fin d → ℝ) : Measurable (decode A L) := by
  unfold decode proj
  fun_prop

lemma sensitive (R : Fin n → Fin d → ℝ) (hr : ∀ j, ∑ k, R j k ^ 2 ≤ 1) :
    ∀ x y, cubeEdge x y → ∑ k, (encode R x k - encode R y k)^2 ≤ (1:ℝ)^2 := by
  rintro x _ ⟨j,rfl⟩
  rw [one_pow]
  refine le_trans (sum_le_sum fun k _ => ?_) (hr j)
  unfold encode
  rw [← sum_sub_distrib,sum_eq_single j]
  · cases h : x j <;> simp [centered,signBit,toggle,h] <;> ring_nf <;> exact le_rfl
  · intro l _ hl
    simp [centered,toggle,hl]
  · simp

theorem shrinkingPrivacy (A : Mat n) (L R : Fin n → Fin d → ℝ)
    (hr : ∀ j, ∑ k, R j k ^ 2 ≤ 1) (hv : v ≠ 0)
    {ε δ : ℝ} (he : 0 < ε) (he' : ε ≤ 1) (hd : 0 < δ) (hd' : δ < 1/2)
    (hcal : 8 * Real.log (1/δ) / ε^2 ≤ (v:ℝ)) :
    ProbZCDP (gaussianVecMech (encode R) v) cubeEdge (1/(2*(v:ℝ))) ∧
    ProbApproxDP (mechanism A L R v) cubeEdge ε δ := by
  have hp := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  refine ⟨⟨fun _ => inferInstance,by positivity,gaussianVecMech_zcdp (by norm_num : (0:ℝ) ≤ 1)
    (by positivity) (sensitive R hr) hv (by field_simp; exact le_rfl)⟩,
    privateMap (gaussianVecMech_probApproxDP (by norm_num : (0:ℝ) ≤ 1) he he' hd hd'
      (sensitive R hr) hv (by simpa using hcal)) (decMeas A L)⟩

lemma dotEncode {B : Mat n} {L R : Fin n → Fin d → ℝ}
    (hf : ∀ i j, B i j = ∑ k, L i k * R j k) (x : Fin n → Bool) (i : Fin n) :
    proj (L i) (encode R x) = proj (B i) (centered x) := by
  simp only [proj,encode,hf,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

def same (i : Fin n) (x y : Fin n → Bool) := ∀ j ≤ i, x j = y j

lemma translate (z : Fin d → ℝ) (v : ℝ≥0) :
    (Measure.pi (fun _ : Fin d => gaussianReal 0 v)).map (fun a j => a j + z j) =
      Measure.pi (fun j => gaussianReal (z j) v) := by
  have hi (j : Fin d) : IsProbabilityMeasure ((gaussianReal 0 v).map (· + z j)) := by
    rw [gaussianReal_map_add_const]; infer_instance
  rw [Measure.pi_map_pi (f := fun j a => a + z j) (fun _ => by fun_prop)]
  simp [gaussianReal_map_add_const]

theorem shrinkingOnline (A : Mat n) {B : Mat n} {L R : Fin n → Fin d → ℝ}
    (hf : ∀ i j, B i j = ∑ k, L i k * R j k) (ht : Triangular B) (v : ℝ≥0) :
    Online same (mechanism A L R v) := by
  intro i x y h S hS hp
  have he (z : Fin n → Bool) : gaussianVecMech (encode R) v z =
      (Measure.pi (fun _ : Fin d => gaussianReal 0 v)).map (fun a j => a j + encode R z j) :=
    (translate _ _).symm
  have hm (z : Fin n → Bool) : Measurable (fun (a : Fin d → ℝ) j => a j + encode R z j) := by fun_prop
  unfold mechanism
  rw [Measure.map_apply (decMeas A L) hS,Measure.map_apply (decMeas A L) hS,he,he,
    Measure.map_apply (hm x) (decMeas A L hS),Measure.map_apply (hm y) (decMeas A L hS)]
  congr 1
  ext a
  apply hp
  intro j hj
  have eq (z : Fin n → Bool) : decode A L (fun k => a k + encode R z k) j =
      base A j + (proj (L j) a + proj (B j) (centered z)) := by
    rw [← dotEncode hf]
    simp [decode,proj,mul_add,sum_add_distrib]
  rw [eq,eq]
  congr 2
  refine sum_congr rfl fun k _ => ?_
  rcases le_or_gt k j with hk|hk
  · simp [centered,h k (hk.trans hj)]
  · rw [ht j k hk,zero_mul,zero_mul]

lemma rowMoment (l z : Fin d → ℝ) (v : ℝ≥0) (a : ℝ) :
    (∫ y, (proj l y + a)^2 ∂Measure.pi (fun j => gaussianReal (z j) v)) =
      (∑ j, l j ^ 2)*v + (proj l z + a)^2 := by
  let μ := fun j => gaussianReal (z j) v
  let P := Measure.pi μ
  have h (j : Fin d) : MemLp (fun b : ℝ => l j * b) 2 (μ j) :=
    (memLp_id_gaussianReal' 2 (by simp)).const_mul _
  have hm (j : Fin d) : MemLp (fun y : Fin d → ℝ => l j * y j) 2 P :=
    (h j).comp_measurePreserving (measurePreserving_eval μ j)
  have hl : MemLp (proj l) 2 P := memLp_finsetSum _ (fun j _ => hm j)
  have hv : variance (proj l) P = (∑ j, l j ^ 2)*v := by
    have hh := variance_sum_pi h
    have eq : (∑ j, fun y : Fin d → ℝ => l j * y j) = proj l := by
      funext y
      simp [proj]
    rw [eq] at hh
    rw [sum_mul]
    refine hh.trans (sum_congr rfl fun j _ => ?_)
    exact (variance_const_mul (l j) id (μ j)).trans (congrArg (l j ^ 2 * ·) variance_id_gaussianReal)
  have he : ∫ y, proj l y ∂P = proj l z := by
    unfold proj
    rw [integral_finsetSum _ (fun j _ => (hm j).integrable one_le_two)]
    refine sum_congr rfl fun j _ => ?_
    rw [integral_const_mul]
    have e := (measurePreserving_eval μ j).map_eq
    have hh := integral_map (μ := P) (measurable_pi_apply j).aemeasurable
      (f := fun x : ℝ => x) (by fun_prop)
    rw [show P.map (fun y => y j) = μ j from e] at hh
    rw [← hh]
    simp [μ,integral_id_gaussianReal]
  have hv' := variance_add_const hl.aestronglyMeasurable a
  have hp : MemLp (fun y => proj l y + a) 2 P := hl.add (memLp_const a)
  rw [variance_eq_sub hp,hv,integral_add (hl.integrable one_le_two) (integrable_const a),
    he,integral_const,probReal_univ,one_smul] at hv'
  exact sub_eq_iff_eq_add.mp hv'

def totalLoss (A : Mat n) (M : (Fin n → Bool) → Measure (Fin n → ℝ)) (x : Fin n → Bool) :=
  ∑ i, ∫ y, (y i - truth A x i)^2 ∂M x

lemma exactRowLoss (A : Mat n) {B : Mat n} {L R : Fin n → Fin d → ℝ}
    (hf : ∀ i j, B i j = ∑ k, L i k * R j k) (v : ℝ≥0) (x : Fin n → Bool) (i : Fin n) :
    (∫ y, (y i - truth A x i)^2 ∂mechanism A L R v x) =
      (∑ k, L i k ^ 2)*v + (proj ((A-B) i) (centered x))^2 := by
  unfold mechanism
  rw [integral_map (decMeas A L).aemeasurable (((measurable_pi_apply i).sub_const (truth A x i)).pow_const 2).aestronglyMeasurable]
  have he : (fun y => (decode A L y i - truth A x i)^2) =
      fun y => (proj (L i) y + (base A i - truth A x i))^2 := by
    funext y
    unfold decode
    ring
  rw [he]
  refine (rowMoment (L i) (encode R x) v _).trans ?_
  rw [dotEncode hf]
  have e : proj (B i) (centered x) + (base A i - truth A x i) =
      -proj ((A-B) i) (centered x) := by
    unfold proj base truth
    rw [← sum_sub_distrib,← sum_add_distrib,← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    cases h : x j <;> simp [centered,signBit,h] <;> ring
  rw [e,neg_sq]

lemma exactLoss (A : Mat n) {B : Mat n} {L R : Fin n → Fin d → ℝ}
    (hf : ∀ i j, B i j = ∑ k, L i k * R j k) (v : ℝ≥0) (x : Fin n → Bool) :
    totalLoss A (mechanism A L R v) x =
      (∑ i, ∑ k, L i k ^ 2)*v + ∑ i, (proj ((A-B) i) (centered x))^2 := by
  unfold totalLoss
  rw [sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  exact exactRowLoss A hf v x i

lemma signCorrelation (x : Fin n → Bool) :
    Correlation (fun i j => signBit (x i)*signBit (x j)) := by
  let z := fun j => signBit (x j)
  have hc : Correlation (fun i j => z i*z j) := by
    refine ⟨fun i => ?_, fun i j => mul_comm _ _,fun i j => ?_,fun a => ?_⟩
    · simp [z,signBit]; split <;> norm_num
    · simp only [z,signBit]
      split_ifs <;> norm_num
    · convert sq_nonneg (∑ i, a i*z i) using 1
      rw [sq,sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
  exact hc

lemma biasBound {A B : Mat n} {t : ℝ} (hb : Budget A B t) (x : Fin n → Bool) :
    ∑ i, (proj ((A-B) i) (centered x))^2 ≤ n*t^2/4 := by
  let z := fun j => signBit (x j)
  have hc : Correlation (fun i j => z i*z j) := signCorrelation x
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 4)).mpr
  refine le_trans (le_of_eq ?_) (hb.2.2 _ hc)
  simp only [gram,proj,sq,sum_mul,mul_sum]
  rw [sum_comm (f := fun i j => ∑ k, (A-B) k i * (A-B) k j * (z i*z j))]
  conv_rhs =>
    enter [2,j]
    rw [sum_comm]
  rw [sum_comm (f := fun j k => ∑ i, (A-B) k i * (A-B) k j * (z i*z j))]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by unfold centered z; ring

/-- Uniform program at scale 1/√n. The offline result drops the triangular
side condition. The loss is the sum over rows, before dividing by n. -/
theorem shrinkingUpper {A B : Mat n} {t ε δ : ℝ} (hb : Budget A B t) (hv : v ≠ 0)
    (he : 0 < ε) (he' : ε ≤ 1) (hd : 0 < δ) (hd' : δ < 1/2)
    (hcal : 8 * Real.log (1/δ) / ε^2 ≤ (v:ℝ)) :
    ∃ (d : ℕ) (L R : Fin n → Fin d → ℝ),
      ProbZCDP (gaussianVecMech (encode R) v) cubeEdge (1/(2*(v:ℝ))) ∧
      ProbApproxDP (mechanism A L R v) cubeEdge ε δ ∧
      (Triangular B → Online same (mechanism A L R v)) ∧
      ∀ x, totalLoss A (mechanism A L R v) x ≤ t^2*v + n*t^2/4 := by
  obtain ⟨d,L,R,hf,hl,hr⟩ := hb.2.1
  obtain ⟨hz,hp⟩ := shrinkingPrivacy A L R hr hv he he' hd hd' hcal
  refine ⟨d,L,R,hz,hp,fun ht => shrinkingOnline A hf ht v,fun x => ?_⟩
  rw [exactLoss A hf]
  exact add_le_add (mul_le_mul_of_nonneg_right hl v.coe_nonneg) (biasBound hb x)

def WeightedBudget (A B : Mat n) (w : Fin n → ℝ) (s t : ℝ) :=
  (∃ (d : ℕ) (L R : Fin n → Fin d → ℝ),
    (∀ i j, B i j = ∑ k, L i k * R j k) ∧
    (∑ i, w i * ∑ k, L i k ^ 2) ≤ (s*t)^2 ∧ (∀ j, ∑ k, R j k ^ 2 ≤ 1)) ∧
  ∀ Q, Correlation Q →
    (∑ i, w i * ∑ j, ∑ k, (A-B) i j * (A-B) i k * Q j k) ≤ t^2

/-- The factor and correlation objective implies the weighted Gaussian upper
bound at arbitrary scale. No nondegeneracy of the left factor is required. -/
theorem weightedUpper {A B : Mat n} {w : Fin n → ℝ} {t ε δ : ℝ}
    (hb : WeightedBudget A B w ε t) (hv : v ≠ 0)
    (he : 0 < ε) (he' : ε ≤ 1) (hd : 0 < δ) (hd' : δ < 1/2)
    (hcal : 8 * Real.log (1/δ) / ε^2 ≤ (v:ℝ)) :
    ∃ (d : ℕ) (L R : Fin n → Fin d → ℝ),
      ProbApproxDP (mechanism A L R v) cubeEdge ε δ ∧
      (Triangular B → Online same (mechanism A L R v)) ∧
      ∀ x, (∑ i, w i * ∫ y, (y i - truth A x i)^2 ∂mechanism A L R v x) ≤
        (ε*t)^2*v + t^2/4 := by
  obtain ⟨d,L,R,hf,hl,hr⟩ := hb.1
  refine ⟨d,L,R,(shrinkingPrivacy A L R hr hv he he' hd hd' hcal).2,
    fun ht => shrinkingOnline A hf ht v,fun x => ?_⟩
  simp_rw [exactRowLoss A hf, mul_add,← mul_assoc]
  rw [sum_add_distrib,← sum_mul]
  refine add_le_add (mul_le_mul_of_nonneg_right hl v.coe_nonneg) ?_
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 4)).mpr
  refine le_trans (le_of_eq ?_) (hb.2 _ (signCorrelation x))
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  simp only [proj,sq,sum_mul,mul_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  unfold centered
  ring

section SpecAuditWitnesses

def lastCount (c : ℝ) : Mat 64 := fun i _ => if i = Fin.last 63 then c else 0
def countL (i : Fin 64) (_ : Fin 1) : ℝ := if i = Fin.last 63 then 1/2 else 0
def countR (_ : Fin 64) (_ : Fin 1) : ℝ := 1

theorem shrinkingWitness :
    ProbApproxDP (mechanism (lastCount 1) countL countR 128) cubeEdge (1/2) (1/16) ∧
    Online same (mechanism (lastCount 1) countL countR 128) ∧
    ∀ x, totalLoss (lastCount 1) (mechanism (lastCount 1) countL countR 128) x < 32^2 := by
  have hf : ∀ i j, lastCount (1/2) i j = ∑ k, countL i k * countR j k := by
    simp [lastCount,countL,countR]
  have ht : Triangular (lastCount (1/2)) := by
    intro i j hij
    unfold lastCount
    exact ite_eq_right (ne_of_lt (hij.trans_le (Fin.le_last j)))
  have hc : 8 * Real.log (1/(1/16)) / (1/2)^2 ≤ ((128:ℝ≥0):ℝ) := by
    rw [show (1:ℝ)/(1/16) = 2^4 by norm_num,Real.log_pow]
    push_cast
    norm_num
    linarith [Real.log_two_lt_d9]
  refine ⟨(shrinkingPrivacy _ countL countR (by simp [countR]) (by norm_num : (128:ℝ≥0) ≠ 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc).2,
    shrinkingOnline _ hf ht _,fun x => ?_⟩
  rw [exactLoss _ hf,sum_eq_single (Fin.last 63),sum_eq_single (Fin.last 63)]
  · have hh : |proj ((lastCount 1 - lastCount (1/2)) (Fin.last 63)) (centered x)| ≤ 16 := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine le_trans (sum_le_sum (g := fun _ => (1:ℝ)/4) fun j _ => ?_) (by norm_num)
      cases h : x j <;> norm_num [lastCount,centered,signBit,h]
    have hs := pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [sq_abs] at hs
    norm_num [countL] at hs ⊢
    linarith
  · intro j _ hj
    simp only [proj,Pi.sub_apply,lastCount,ite_eq_right hj,sub_zero,zero_mul,sum_const_zero]
    norm_num
  · simp
  · intro j _ hj
    simp only [countL,ite_eq_right hj]
    norm_num
  · simp

end SpecAuditWitnesses
end Shrinking

namespace Peeling
open ProbabilityTheory
open scoped NNReal Classical

/- The finite pure-DP conversion and adaptive composition proofs below
are adapted from DPTheory.Paper01, §6.1. -/
set_option maxHeartbeats 1500000 in
/-- **Bun–Steinke Proposition 1.4 (`PureDP → ZCDP`)** on finite `PMF` mechanisms:
every `ε₀`-PureDP discrete mechanism (`0 ≤ ε₀`, symmetric adjacency `Adj`) satisfies
`(ε₀² / 2)`-`DPTheory.ZCDP`. -/
theorem pureDP_to_zcdp_pmf {α Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    {P : α → PMF Ω} {Adj : α → α → Prop} {ε₀ : ℝ}
    (hsymm : ∀ x y, Adj x y → Adj y x) (hε : 0 ≤ ε₀)
    (hP : DPTheory.PureDP (fun x => (P x).toMeasure) Adj ε₀) :
    DPTheory.ZCDP (fun x => (P x).toMeasure) Adj (ε₀ ^ 2 / 2) := by
  intro x y hxy r hr
  rw [DPTheory.renyiDiv_pmf_eq]
  have hr1 : 0 < r - 1 := by linarith
  have hpt_xy : ∀ ω : Ω, P x ω ≤ ENNReal.ofReal (Real.exp ε₀) * P y ω :=
    DPTheory.pureDP_pmf_iff.mp hP x y hxy
  have hpt_yx : ∀ ω : Ω, P y ω ≤ ENNReal.ofReal (Real.exp ε₀) * P x ω :=
    DPTheory.pureDP_pmf_iff.mp hP y x (hsymm x y hxy)
  have hac : ∀ ω : Ω, P y ω = 0 → P x ω = 0 := fun ω h0 => by
    have h := hpt_xy ω; rw [h0, mul_zero] at h; exact le_antisymm h zero_le
  -- Handle `ε₀ = 0` separately (identical distributions)
  by_cases hε0 : ε₀ = 0
  · subst hε0
    have heq : P x = P y := by
      ext ω
      have h1 := hpt_xy ω
      have h2 := hpt_yx ω
      simp only [Real.exp_zero, ENNReal.ofReal_one, one_mul] at h1 h2
      exact le_antisymm h1 h2
    rw [heq, ← DPTheory.renyiDiv_pmf_eq, DPTheory.renyiDiv_self]
    simp
  have hε_pos : 0 < ε₀ := lt_of_le_of_ne hε (Ne.symm hε0)
  -- Express `I = ∑ ω, (p_ω / q_ω)^r * q_ω` in `ℝ`
  let p : Ω → ℝ := fun ω => (P x ω).toReal
  let q : Ω → ℝ := fun ω => (P y ω).toReal
  have hp_nn : ∀ ω, 0 ≤ p ω := fun _ => ENNReal.toReal_nonneg
  have hq_nn : ∀ ω, 0 ≤ q ω := fun _ => ENNReal.toReal_nonneg
  have hp_sum : ∑ ω : Ω, p ω = 1 := by
    have h := P x |>.tsum_coe
    rw [tsum_fintype] at h
    have hne : ∀ ω ∈ (Finset.univ : Finset Ω), P x ω ≠ ⊤ := fun ω _ => (P x).apply_ne_top ω
    have htr := ENNReal.toReal_sum hne
    rw [h, ENNReal.toReal_one] at htr
    exact htr.symm
  have hq_sum : ∑ ω : Ω, q ω = 1 := by
    have h := P y |>.tsum_coe
    rw [tsum_fintype] at h
    have hne : ∀ ω ∈ (Finset.univ : Finset Ω), P y ω ≠ ⊤ := fun ω _ => (P y).apply_ne_top ω
    have htr := ENNReal.toReal_sum hne
    rw [h, ENNReal.toReal_one] at htr
    exact htr.symm
  have hratio : ∀ ω : Ω, Real.exp (-ε₀) * q ω ≤ p ω ∧ p ω ≤ Real.exp ε₀ * q ω := by
    intro ω
    have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((P y).apply_ne_top ω))
      (hpt_xy ω)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)] at h1
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((P x).apply_ne_top ω))
      (hpt_yx ω)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)] at h2
    refine ⟨?_, h1⟩
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos ε₀)]
    exact h2
  -- Key 1D calculus bound: with `w₁ = 1 / (e^{ε₀} + 1)`, `w₂ = e^{ε₀} / (e^{ε₀} + 1)`,
  -- `ln(w₁ e^{r ε₀} + w₂ e^{-r ε₀}) ≤ r (r - 1) ε₀² / 2` for all `r > 1`.
  let w₁ : ℝ := 1 / (Real.exp ε₀ + 1)
  let w₂ : ℝ := Real.exp ε₀ / (Real.exp ε₀ + 1)
  have hw_pos1 : 0 < w₁ := by dsimp only [w₁]; positivity
  have hw_pos2 : 0 < w₂ := by dsimp only [w₂]; positivity
  have hw_sum : w₁ + w₂ = 1 := by
    dsimp only [w₁, w₂]; field_simp [(by positivity : Real.exp ε₀ + 1 ≠ 0)]; ring
  have hw_mean : w₁ * Real.exp ε₀ + w₂ * Real.exp (-ε₀) = 1 := by
    dsimp only [w₁, w₂]
    have hinv : Real.exp ε₀ * Real.exp (-ε₀) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    field_simp [(by positivity : Real.exp ε₀ + 1 ≠ 0)]
    linarith [hinv]
  have hlog_mgf : Real.log (w₁ * Real.exp (r * ε₀) + w₂ * Real.exp (-(r * ε₀))) ≤
      r * (r - 1) * ε₀ ^ 2 / 2 := by
    let D : ℝ → ℝ := fun t => w₁ * Real.exp (t * ε₀) + w₂ * Real.exp (-(t * ε₀))
    let N : ℝ → ℝ := fun t => w₁ * Real.exp (t * ε₀) - w₂ * Real.exp (-(t * ε₀))
    have hD_pos : ∀ t : ℝ, 0 < D t := fun t => by dsimp only [D]; positivity
    let φ : ℝ → ℝ := fun t => t * (t - 1) * ε₀ ^ 2 / 2 - Real.log (D t)
    let φ' : ℝ → ℝ := fun t => (t - 1 / 2) * ε₀ ^ 2 - ε₀ * (N t / D t)
    have hD_d : ∀ t : ℝ, HasDerivAt D (ε₀ * N t) t := fun t => by
      have hlin : HasDerivAt (fun s : ℝ => s * ε₀) ε₀ t := by
        simpa using (hasDerivAt_id t).mul_const ε₀
      have hlin_neg : HasDerivAt (fun s : ℝ => -(s * ε₀)) (-ε₀) t := hlin.neg
      have ha : HasDerivAt (fun s : ℝ => w₁ * Real.exp (s * ε₀))
          (w₁ * (Real.exp (t * ε₀) * ε₀)) t :=
        hlin.exp.const_mul w₁
      have hb : HasDerivAt (fun s : ℝ => w₂ * Real.exp (-(s * ε₀)))
          (w₂ * (Real.exp (-(t * ε₀)) * (-ε₀))) t :=
        hlin_neg.exp.const_mul w₂
      exact (ha.add hb).congr_deriv (by dsimp only [N]; ring)
    have hN_d : ∀ t : ℝ, HasDerivAt N (ε₀ * D t) t := fun t => by
      have hlin : HasDerivAt (fun s : ℝ => s * ε₀) ε₀ t := by
        simpa using (hasDerivAt_id t).mul_const ε₀
      have hlin_neg : HasDerivAt (fun s : ℝ => -(s * ε₀)) (-ε₀) t := hlin.neg
      have ha : HasDerivAt (fun s : ℝ => w₁ * Real.exp (s * ε₀))
          (w₁ * (Real.exp (t * ε₀) * ε₀)) t :=
        hlin.exp.const_mul w₁
      have hb : HasDerivAt (fun s : ℝ => w₂ * Real.exp (-(s * ε₀)))
          (w₂ * (Real.exp (-(t * ε₀)) * (-ε₀))) t :=
        hlin_neg.exp.const_mul w₂
      exact (ha.sub hb).congr_deriv (by dsimp only [D]; ring)
    have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (φ' t) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ => s * (s - 1) * ε₀ ^ 2 / 2) ((t - 1 / 2) * ε₀ ^ 2) t := by
        have ha : HasDerivAt (fun s : ℝ => s * (s - 1)) (1 * (t - 1) + t * 1) t :=
          (hasDerivAt_id t).mul ((hasDerivAt_id t).sub_const 1)
        exact ((ha.mul_const (ε₀ ^ 2)).div_const 2).congr_deriv (by ring)
      have hlog_d : HasDerivAt (fun s => Real.log (D s)) (ε₀ * (N t / D t)) t :=
        ((hD_d t).log (hD_pos t).ne').congr_deriv (by ring)
      exact h1.sub hlog_d
    have hφ'_deriv : ∀ t : ℝ, HasDerivAt φ' (ε₀ ^ 2 * (N t / D t) ^ 2) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ => (s - 1 / 2) * ε₀ ^ 2) (ε₀ ^ 2) t :=
        (((hasDerivAt_id t).sub_const (1 / 2)).mul_const (ε₀ ^ 2)).congr_deriv (by ring)
      have hq_d : HasDerivAt (fun s => N s / D s) ((ε₀ * D t * D t - N t * (ε₀ * N t)) / (D t) ^ 2) t :=
        (hN_d t).div (hD_d t) (hD_pos t).ne'
      have h2 := hq_d.const_mul ε₀
      exact (h1.sub h2).congr_deriv (by
        have hDne : D t ≠ 0 := (hD_pos t).ne'
        field_simp [hDne]; ring)
    have hφ'_mono : Monotone φ' := monotone_of_deriv_nonneg
      (fun t => (hφ'_deriv t).differentiableAt)
      (fun t => by rw [(hφ'_deriv t).deriv]; positivity)
    -- MVT on `[0, 1]` and `[1, r]` using `φ 0 = 0` and `φ 1 = 0`
    have hφ0 : φ 0 = 0 := by simp [φ, D, hw_sum]
    have hφ1 : φ 1 = 0 := by simp [φ, D, hw_mean]
    obtain ⟨c₁, hc₁, hc₁_eq⟩ := exists_hasDerivAt_eq_slope φ φ' zero_lt_one
      (fun t _ => (hφ_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => hφ_deriv t)
    obtain ⟨c₂, hc₂, hc₂_eq⟩ := exists_hasDerivAt_eq_slope φ φ' hr
      (fun t _ => (hφ_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => hφ_deriv t)
    rw [hφ1, hφ0, sub_self, zero_div] at hc₁_eq
    rw [hφ1, sub_zero] at hc₂_eq
    have hc_le : c₁ ≤ c₂ := le_trans hc₁.2.le hc₂.1.le
    have h0_le : 0 ≤ φ r / (r - 1) := by rw [← hc₁_eq, ← hc₂_eq]; exact hφ'_mono hc_le
    have hφr_nn : 0 ≤ φ r := (div_nonneg_iff.mp h0_le).elim (fun h => h.1) (fun h => by linarith)
    dsimp only [φ, D] at hφr_nn
    linarith
  -- Convexity bound on `[e^{-ε₀}, e^{ε₀}]` for `t ↦ t^r` (`r > 1`)
  have hchord : ∀ t : ℝ, Real.exp (-ε₀) ≤ t → t ≤ Real.exp ε₀ →
      t ^ r ≤ ((Real.exp ε₀ - t) * Real.exp (-(r * ε₀)) +
        (t - Real.exp (-ε₀)) * Real.exp (r * ε₀)) / (Real.exp ε₀ - Real.exp (-ε₀)) := by
    intro t ht1 ht2
    have hgap : 0 < Real.exp ε₀ - Real.exp (-ε₀) :=
      sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
    let lam : ℝ := (t - Real.exp (-ε₀)) / (Real.exp ε₀ - Real.exp (-ε₀))
    have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.mpr ht1) hgap.le
    have hlam1 : 0 ≤ 1 - lam := by
      dsimp only [lam]; rw [sub_nonneg, div_le_one hgap]; linarith
    have ht_eq : t = (1 - lam) * Real.exp (-ε₀) + lam * Real.exp ε₀ := by
      dsimp only [lam]; field_simp [hgap.ne']; ring
    have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun u : ℝ => u ^ r) :=
      convexOn_rpow hr.le
    have hineq := hconv.2 (Real.exp_pos (-ε₀)).le (Real.exp_pos ε₀).le hlam1 hlam0 (by ring)
    simp only [smul_eq_mul] at hineq
    rw [← ht_eq] at hineq
    have hp1 : (Real.exp (-ε₀)) ^ r = Real.exp (-(r * ε₀)) := by
      rw [← Real.exp_mul]; congr 1; ring
    have hp2 : (Real.exp ε₀) ^ r = Real.exp (r * ε₀) := by
      rw [← Real.exp_mul]; congr 1; ring
    rw [hp1, hp2] at hineq
    refine le_trans hineq (le_of_eq ?_)
    dsimp only [lam]; field_simp [hgap.ne']; ring
  -- Sum over `ω : Ω` to bound `I_real = ∑ ω, (p ω / q ω)^r * q ω`
  let I_real : ℝ := ∑ ω : Ω, (p ω / q ω) ^ r * q ω
  have hI_real_le : I_real ≤ w₁ * Real.exp (r * ε₀) + w₂ * Real.exp (-(r * ε₀)) := by
    have hgap : 0 < Real.exp ε₀ - Real.exp (-ε₀) :=
      sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
    have hterm : ∀ ω : Ω, (p ω / q ω) ^ r * q ω ≤
        ((Real.exp ε₀ * q ω - p ω) * Real.exp (-(r * ε₀)) +
          (p ω - Real.exp (-ε₀) * q ω) * Real.exp (r * ε₀)) / (Real.exp ε₀ - Real.exp (-ε₀)) := by
      intro ω
      by_cases hq0 : q ω = 0
      · have hp0 : p ω = 0 := by
          have := (hratio ω).2; rw [hq0, mul_zero] at this; exact le_antisymm this (hp_nn ω)
        simp [hq0, hp0]
      · have hqp : 0 < q ω := lt_of_le_of_ne (hq_nn ω) (Ne.symm hq0)
        have h1 : Real.exp (-ε₀) ≤ p ω / q ω := (le_div_iff₀ hqp).mpr (hratio ω).1
        have h2 : p ω / q ω ≤ Real.exp ε₀ := (div_le_iff₀ hqp).mpr (hratio ω).2
        have hc := mul_le_mul_of_nonneg_right (hchord (p ω / q ω) h1 h2) hqp.le
        refine le_trans hc (le_of_eq ?_)
        field_simp [hqp.ne', hgap.ne']
    have hsum : I_real ≤
        ((Real.exp ε₀ * (∑ ω, q ω) - ∑ ω, p ω) * Real.exp (-(r * ε₀)) +
          ((∑ ω, p ω) - Real.exp (-ε₀) * ∑ ω, q ω) * Real.exp (r * ε₀)) /
          (Real.exp ε₀ - Real.exp (-ε₀)) := by
      calc
        I_real ≤ ∑ ω : Ω,
            ((Real.exp ε₀ * q ω - p ω) * Real.exp (-(r * ε₀)) +
              (p ω - Real.exp (-ε₀) * q ω) * Real.exp (r * ε₀)) /
              (Real.exp ε₀ - Real.exp (-ε₀)) := Finset.sum_le_sum fun ω _ => hterm ω
        _ = _ := by
            rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
                Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hp_sum, hq_sum, mul_one, mul_one] at hsum
    refine le_trans hsum (le_of_eq ?_)
    dsimp only [w₁, w₂]
    have hinv : Real.exp ε₀ * Real.exp (-ε₀) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hene : Real.exp ε₀ + 1 ≠ 0 := by positivity
    field_simp [hgap.ne', hene]
    have hA : (Real.exp ε₀ - 1) * (Real.exp ε₀ + 1) =
        (Real.exp ε₀ - Real.exp (-ε₀)) * Real.exp ε₀ := by nlinarith [hinv]
    have hB : (1 - Real.exp (-ε₀)) * (Real.exp ε₀ + 1) =
        Real.exp ε₀ - Real.exp (-ε₀) := by nlinarith [hinv]
    linear_combination Real.exp (-(r * ε₀)) * hA + Real.exp (r * ε₀) * hB
  -- Connect `∑' ω, (P x ω / P y ω)^r * P y ω` to `ENNReal.ofReal I_real`
  have hI_eq : ∑' ω : Ω, (P x ω / P y ω) ^ r * P y ω = ENNReal.ofReal I_real := by
    rw [tsum_fintype, ENNReal.ofReal_sum_of_nonneg (fun ω _ =>
      mul_nonneg (Real.rpow_nonneg (div_nonneg (hp_nn ω) (hq_nn ω)) r) (hq_nn ω))]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hq0 : P y ω = 0
    · simp [hq0, hac ω hq0, p, q]
    · have hq_top : P y ω ≠ ⊤ := (P y).apply_ne_top ω
      have hp_top : P x ω ≠ ⊤ := (P x).apply_ne_top ω
      have hq_pos : 0 < q ω := ENNReal.toReal_pos hq0 hq_top
      rw [← ENNReal.ofReal_toReal hp_top, ← ENNReal.ofReal_toReal hq_top]
      change (ENNReal.ofReal (p ω) / ENNReal.ofReal (q ω)) ^ r * ENNReal.ofReal (q ω) = _
      rw [← ENNReal.ofReal_div_of_pos hq_pos,
          ENNReal.ofReal_rpow_of_nonneg (div_nonneg (hp_nn ω) (hq_nn ω)) (by linarith),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (div_nonneg (hp_nn ω) (hq_nn ω)) r)]
  have hI_nn : 0 ≤ I_real := Finset.sum_nonneg fun ω _ =>
    mul_nonneg (Real.rpow_nonneg (div_nonneg (hp_nn ω) (hq_nn ω)) r) (hq_nn ω)
  -- Conclude `renyiDivPMF r (P x) (P y) ≤ ENNReal.ofReal (r * (ε₀^2 / 2))`
  unfold DPTheory.renyiDivPMF
  simp only [hr, ↓reduceIte, hI_eq, ENNReal.ofReal_ne_top]
  rw [ENNReal.toReal_ofReal hI_nn]
  split_ifs
  refine ENNReal.ofReal_le_ofReal ?_
  by_cases hI0 : I_real = 0
  · rw [hI0, Real.log_zero, mul_zero]; positivity
  have hI_pos : 0 < I_real := lt_of_le_of_ne hI_nn (Ne.symm hI0)
  have hlog_I : Real.log I_real ≤ r * (r - 1) * ε₀ ^ 2 / 2 :=
    le_trans (Real.log_le_log hI_pos hI_real_le) hlog_mgf
  calc
    (r - 1)⁻¹ * Real.log I_real
      ≤ (r - 1)⁻¹ * (r * (r - 1) * ε₀ ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hlog_I (inv_nonneg.mpr hr1.le)
    _ = r * (ε₀ ^ 2 / 2) := by field_simp [hr1.ne']

/-- Exact moment characterization of Rényi divergence bounds for probability measures:
for `r > 1` and `ε ≥ 0`, `D_r(μ ‖ ν) ≤ ε` iff `μ ≪ ν` and
`∫⁻ (dμ/dν)^r dν ≤ exp((r - 1) ε)`. -/
lemma renyiDiv_le_iff_moment_le {β : Type*} [MeasurableSpace β]
    {μ ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {r ε : ℝ} (hr : 1 < r) (hε : 0 ≤ ε) :
    DPTheory.renyiDiv r μ ν ≤ ENNReal.ofReal ε ↔
      μ ≪ ν ∧ ∫⁻ x, (μ.rnDeriv ν x) ^ r ∂ν ≤ ENNReal.ofReal (Real.exp ((r - 1) * ε)) := by
  have hr1 : 0 < r - 1 := by linarith
  constructor
  · intro hren
    have hac : μ ≪ ν := by
      by_contra hnot
      rw [DPTheory.renyiDiv_of_not_ac hr hnot] at hren
      exact ENNReal.ofReal_ne_top (top_le_iff.mp hren)
    have hI_ne_top : ∫⁻ x, (μ.rnDeriv ν x) ^ r ∂ν ≠ ⊤ := by
      intro htop
      have htop' : DPTheory.renyiDiv r μ ν = ⊤ := by
        simp [DPTheory.renyiDiv, hr, hac, htop]
      rw [htop'] at hren
      exact ENNReal.ofReal_ne_top (top_le_iff.mp hren)
    rw [DPTheory.renyiDiv_of_ac hr hac hI_ne_top] at hren
    refine ⟨hac, ?_⟩
    have hI_ne0 : ∫⁻ x, (μ.rnDeriv ν x) ^ r ∂ν ≠ 0 := by
      intro h0
      have hae0 : (fun x => (μ.rnDeriv ν x) ^ r) =ᵐ[ν] 0 :=
        (lintegral_eq_zero_iff ((Measure.measurable_rnDeriv μ ν).pow_const r)).mp h0
      have haeL : μ.rnDeriv ν =ᵐ[ν] 0 := hae0.mono fun x hx => by
        have hpos : (0 : ℝ) < r := by linarith
        exact (ENNReal.rpow_eq_zero_iff.mp hx).elim (fun h => h.1)
          (fun h => absurd h.2 (not_lt_of_ge hpos.le))
      have h1 : (1 : ℝ≥0∞) = μ Set.univ := measure_univ.symm
      rw [← Measure.withDensity_rnDeriv_eq μ ν hac, withDensity_apply _ MeasurableSet.univ,
          Measure.restrict_univ] at h1
      have h0' : ∫⁻ x, μ.rnDeriv ν x ∂ν = 0 := by rw [lintegral_congr_ae haeL]; simp
      exact one_ne_zero (h1.trans h0')
    have hI_pos : 0 < (∫⁻ x, (μ.rnDeriv ν x) ^ r ∂ν).toReal :=
      ENNReal.toReal_pos hI_ne0 hI_ne_top
    have hlog_le : (r - 1)⁻¹ * Real.log (∫⁻ x, (μ.rnDeriv ν x) ^ r ∂ν).toReal ≤ ε :=
      (ENNReal.ofReal_le_ofReal_iff hε).mp hren
    rw [← ENNReal.ofReal_toReal hI_ne_top]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Real.exp_log hI_pos]
    refine Real.exp_le_exp.mpr ?_
    have hmul := mul_le_mul_of_nonneg_left hlog_le hr1.le
    rw [← mul_assoc, mul_inv_cancel₀ hr1.ne', one_mul] at hmul
    exact hmul
  · rintro ⟨hac, hI⟩
    have hI_ne_top : ∫⁻ x, (μ.rnDeriv ν x) ^ r ∂ν ≠ ⊤ :=
      (lt_of_le_of_lt hI ENNReal.ofReal_lt_top).ne
    rw [DPTheory.renyiDiv_of_ac hr hac hI_ne_top]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hI0 : (∫⁻ x, (μ.rnDeriv ν x) ^ r ∂ν).toReal = 0
    · rw [hI0, Real.log_zero, mul_zero]; exact hε
    · have hI_pos : 0 < (∫⁻ x, (μ.rnDeriv ν x) ^ r ∂ν).toReal :=
        lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hI0)
      have hI_real : (∫⁻ x, (μ.rnDeriv ν x) ^ r ∂ν).toReal ≤ Real.exp ((r - 1) * ε) := by
        have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hI
        rwa [ENNReal.toReal_ofReal (Real.exp_nonneg _)] at h1
      have hlog := Real.log_le_log hI_pos hI_real
      rw [Real.log_exp] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hr1.le)
      rw [← mul_assoc, inv_mul_cancel₀ hr1.ne', one_mul] at hmul
      exact hmul

/-- Rényi divergence is invariant under measurable equivalences (`e : β ≃ᵐ γ`). -/
theorem renyiDiv_map_measurableEquiv {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    (e : β ≃ᵐ γ) (r : ℝ) (μ ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    DPTheory.renyiDiv r (μ.map e) (ν.map e) = DPTheory.renyiDiv r μ ν := by
  by_cases hr : 1 < r
  · have hac_iff : μ.map e ≪ ν.map e ↔ μ ≪ ν := by
      constructor
      · intro h
        have h' := h.map e.symm.measurable
        rw [Measure.map_map e.symm.measurable e.measurable,
            Measure.map_map e.symm.measurable e.measurable,
            MeasurableEquiv.symm_comp_self, Measure.map_id, Measure.map_id] at h'
        exact h'
      · intro h
        exact h.map e.measurable
    by_cases hac : μ ≪ ν
    · have hac' : μ.map e ≪ ν.map e := hac_iff.mpr hac
      let f : γ → ℝ≥0∞ := fun y => μ.rnDeriv ν (e.symm y)
      have hf_meas : Measurable f := (Measure.measurable_rnDeriv μ ν).comp e.symm.measurable
      have hwd : μ.map e = (ν.map e).withDensity f := by
        ext s hs
        rw [Measure.map_apply e.measurable hs, withDensity_apply f hs,
            setLIntegral_map hs hf_meas e.measurable]
        have hcomp : ∀ x : β, f (e x) = μ.rnDeriv ν x := fun x => by simp [f]
        simp_rw [hcomp]
        rw [← withDensity_apply (μ.rnDeriv ν) (e.measurable hs),
            Measure.withDensity_rnDeriv_eq μ ν hac]
      have hrn : (μ.map e).rnDeriv (ν.map e) =ᵐ[ν.map e] f := by
        conv_lhs => rw [hwd]
        exact Measure.rnDeriv_withDensity (ν.map e) hf_meas
      have hI_eq : ∫⁻ y, ((μ.map e).rnDeriv (ν.map e) y) ^ r ∂(ν.map e) =
          ∫⁻ x, (μ.rnDeriv ν x) ^ r ∂ν := by
        calc
          ∫⁻ y, ((μ.map e).rnDeriv (ν.map e) y) ^ r ∂(ν.map e)
            = ∫⁻ y, (f y) ^ r ∂(ν.map e) :=
                lintegral_congr_ae (hrn.mono fun y hy => by simp [hy])
          _ = ∫⁻ x, (f (e x)) ^ r ∂ν :=
                lintegral_map (hf_meas.pow_const r) e.measurable
          _ = ∫⁻ x, (μ.rnDeriv ν x) ^ r ∂ν := by
                refine lintegral_congr fun x => by simp [f]
      simp only [DPTheory.renyiDiv, hr, ↓reduceIte, hac, hac', hI_eq]
    · have hac' : ¬ μ.map e ≪ ν.map e := fun h => hac (hac_iff.mp h)
      simp only [DPTheory.renyiDiv, hr, ↓reduceIte, hac, hac']
  · simp [DPTheory.renyiDiv, hr]

/-- **`zCDP` invariance under measurable equivalences** (`e : β ≃ᵐ γ`). -/
theorem zcdp_postprocess_measurableEquiv {α β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    {M : α → Measure β} [∀ x, IsProbabilityMeasure (M x)]
    {Adj : α → α → Prop} {ρ : ℝ} (e : β ≃ᵐ γ)
    (hM : DPTheory.ZCDP M Adj ρ) :
    DPTheory.ZCDP (fun x => (M x).map e) Adj ρ := by
  intro x y hxy r hr
  rw [renyiDiv_map_measurableEquiv e r (M x) (M y)]
  exact hM x y hxy r hr

/-- **Adaptive 2-step sequential composition for `DPTheory.RDP`** (via `Measure.compProd`):
if `M₁` is `(r, ε₁)`-RDP and for every fixed first output `b`, `x ↦ κ₂ x b` is `(r, ε₂)`-RDP
(`0 ≤ ε₁`, `0 ≤ ε₂`), then `x ↦ (M₁ x).compProd (κ₂ x)` is `(r, ε₁ + ε₂)`-RDP. -/
theorem rdp_adaptive_compProd {α β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSpace.CountableOrCountablyGenerated β γ]
    {Adj : α → α → Prop}
    {M₁ : α → Measure β} [∀ x, IsProbabilityMeasure (M₁ x)]
    {κ₂ : α → Kernel β γ} [∀ x, IsMarkovKernel (κ₂ x)]
    {r ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (h₁ : DPTheory.RDP M₁ Adj r ε₁)
    (h₂ : ∀ b, DPTheory.RDP (fun x => κ₂ x b) Adj r ε₂) :
    DPTheory.RDP (fun x => (M₁ x).compProd (κ₂ x)) Adj r (ε₁ + ε₂) := by
  have hr : 1 < r := h₁.1
  have hr_pos : 0 < r := by linarith
  refine ⟨hr, fun x y hxy => ?_⟩
  have h1 := (renyiDiv_le_iff_moment_le hr hε₁).mp (h₁.2 x y hxy)
  have h2 : ∀ b : β, κ₂ x b ≪ κ₂ y b ∧
      ∫⁻ c, ((κ₂ x b).rnDeriv (κ₂ y b) c) ^ r ∂(κ₂ y b) ≤
        ENNReal.ofReal (Real.exp ((r - 1) * ε₂)) :=
    fun b => (renyiDiv_le_iff_moment_le hr hε₂).mp ((h₂ b).2 x y hxy)
  rw [renyiDiv_le_iff_moment_le hr (add_nonneg hε₁ hε₂)]
  refine ⟨h1.1.compProd (ae_of_all _ fun b => (h2 b).1), ?_⟩
  have hrn := ProbabilityTheory.rnDeriv_measure_compProd (M₁ x) (M₁ y) (κ₂ x) (κ₂ y)
  have hm_prod : Measurable (fun p : β × γ =>
      ((M₁ x).rnDeriv (M₁ y) p.1) ^ r * ((κ₂ x).rnDeriv (κ₂ y) p.1 p.2) ^ r) :=
    (((Measure.measurable_rnDeriv (M₁ x) (M₁ y)).comp measurable_fst).pow_const r).mul
      ((ProbabilityTheory.Kernel.measurable_rnDeriv (κ₂ x) (κ₂ y)).pow_const r)
  have hI_eq : ∫⁻ p, (((M₁ x).compProd (κ₂ x)).rnDeriv ((M₁ y).compProd (κ₂ y)) p) ^ r
        ∂((M₁ y).compProd (κ₂ y)) =
      ∫⁻ b, ((M₁ x).rnDeriv (M₁ y) b) ^ r *
        (∫⁻ c, ((κ₂ x b).rnDeriv (κ₂ y b) c) ^ r ∂(κ₂ y b)) ∂(M₁ y) := by
    calc
      ∫⁻ p, (((M₁ x).compProd (κ₂ x)).rnDeriv ((M₁ y).compProd (κ₂ y)) p) ^ r
          ∂((M₁ y).compProd (κ₂ y))
        = ∫⁻ p, (((M₁ x).rnDeriv (M₁ y) p.1) ^ r * ((κ₂ x).rnDeriv (κ₂ y) p.1 p.2) ^ r)
            ∂((M₁ y).compProd (κ₂ y)) := by
          refine lintegral_congr_ae (hrn.mono fun p hp => ?_)
          dsimp only
          rw [hp, ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le]
      _ = ∫⁻ b, ∫⁻ c, (((M₁ x).rnDeriv (M₁ y) b) ^ r * ((κ₂ x).rnDeriv (κ₂ y) b c) ^ r)
            ∂(κ₂ y b) ∂(M₁ y) :=
          Measure.lintegral_compProd hm_prod
      _ = ∫⁻ b, ((M₁ x).rnDeriv (M₁ y) b) ^ r *
            (∫⁻ c, ((κ₂ x).rnDeriv (κ₂ y) b c) ^ r ∂(κ₂ y b)) ∂(M₁ y) := by
          refine lintegral_congr fun b => ?_
          exact lintegral_const_mul _ (((ProbabilityTheory.Kernel.measurable_rnDeriv (κ₂ x) (κ₂ y)).comp
            (measurable_prodMk_left)).pow_const r)
      _ = ∫⁻ b, ((M₁ x).rnDeriv (M₁ y) b) ^ r *
            (∫⁻ c, ((κ₂ x b).rnDeriv (κ₂ y b) c) ^ r ∂(κ₂ y b)) ∂(M₁ y) := by
          refine lintegral_congr fun b => ?_
          congr 1
          refine lintegral_congr_ae ?_
          filter_upwards [ProbabilityTheory.Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ₂ x) (η := κ₂ y) (a := b)]
            with c hc
          simp [hc]
  rw [hI_eq]
  calc
    ∫⁻ b, ((M₁ x).rnDeriv (M₁ y) b) ^ r *
        (∫⁻ c, ((κ₂ x b).rnDeriv (κ₂ y b) c) ^ r ∂(κ₂ y b)) ∂(M₁ y)
      ≤ ∫⁻ b, ((M₁ x).rnDeriv (M₁ y) b) ^ r *
          ENNReal.ofReal (Real.exp ((r - 1) * ε₂)) ∂(M₁ y) := by
        refine lintegral_mono fun b => ?_
        have hb := (h2 b).2
        gcongr
    _ = (∫⁻ b, ((M₁ x).rnDeriv (M₁ y) b) ^ r ∂(M₁ y)) *
          ENNReal.ofReal (Real.exp ((r - 1) * ε₂)) :=
        lintegral_mul_const _ ((Measure.measurable_rnDeriv (M₁ x) (M₁ y)).pow_const r)
    _ ≤ ENNReal.ofReal (Real.exp ((r - 1) * ε₁)) *
          ENNReal.ofReal (Real.exp ((r - 1) * ε₂)) := by
        have h1b := h1.2
        gcongr
    _ = ENNReal.ofReal (Real.exp ((r - 1) * (ε₁ + ε₂))) := by
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        congr 2; ring

/-- **Adaptive 2-step sequential composition for `DPTheory.ZCDP`** (Bun–Steinke Lemma 2.3):
if `M₁` is `ρ₁`-zCDP and for every fixed first output `b`, `x ↦ κ₂ x b` is `ρ₂`-zCDP
(`0 ≤ ρ₁`, `0 ≤ ρ₂`), then `x ↦ (M₁ x).compProd (κ₂ x)` is `(ρ₁ + ρ₂)`-zCDP. -/
theorem zcdp_adaptive_compProd {α β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSpace.CountableOrCountablyGenerated β γ]
    {Adj : α → α → Prop}
    {M₁ : α → Measure β} [∀ x, IsProbabilityMeasure (M₁ x)]
    {κ₂ : α → Kernel β γ} [∀ x, IsMarkovKernel (κ₂ x)]
    {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂)
    (h₁ : DPTheory.ZCDP M₁ Adj ρ₁)
    (h₂ : ∀ b, DPTheory.ZCDP (fun x => κ₂ x b) Adj ρ₂) :
    DPTheory.ZCDP (fun x => (M₁ x).compProd (κ₂ x)) Adj (ρ₁ + ρ₂) := by
  rw [DPTheory.zcdp_iff_forall_rdp] at h₁ ⊢
  intro r hr
  have hr_pos : 0 ≤ r := by linarith
  have hcomp := rdp_adaptive_compProd (mul_nonneg hr_pos hρ₁) (mul_nonneg hr_pos hρ₂)
    (h₁ r hr) (fun b => (DPTheory.zcdp_iff_forall_rdp.mp (h₂ b)) r hr)
  have heq : r * ρ₁ + r * ρ₂ = r * (ρ₁ + ρ₂) := by ring
  rwa [heq] at hcomp

/-- Measurable equivalence `(Fin k → β) × β ≃ᵐ (Fin (k + 1) → β)` given by `Fin.snoc`. -/
def measurableEquivFinSnoc (k : ℕ) (β : Type*) [MeasurableSpace β] :
    ((Fin k → β) × β) ≃ᵐ (Fin (k + 1) → β) where
  toFun p := Fin.snoc (α := fun _ => β) p.1 p.2
  invFun f := (Fin.init f, f (Fin.last k))
  left_inv p := by
    ext i
    · simp [Fin.init, Fin.snoc_castSucc]
    · simp [Fin.snoc_last]
  right_inv f := Fin.snoc_init_self f
  measurable_toFun := DPTheory.measurable_finSnoc
  measurable_invFun :=
    (measurable_pi_iff.mpr fun j => measurable_pi_apply j.castSucc).prodMk
      (measurable_pi_apply (Fin.last k))

/-- **`T`-round adaptive sequential composition for `DPTheory.ZCDP`** (Bun–Steinke Lemma 2.3):
if round `j` kernel `κ j` is `ρ j`-zCDP (`0 ≤ ρ j`) for every fixed prior transcript
`h : Fin j → β`, then the `T`-round adaptive transcript `DPTheory.adaptivePi κ T` is
`(∑ j : Fin T, ρ j)`-zCDP. -/
theorem zcdp_adaptive_pi {α β : Type*} [MeasurableSpace β] [MeasurableSpace.CountablyGenerated β]
    {Adj : α → α → Prop}
    {κ : ∀ j : ℕ, α → Kernel (Fin j → β) β} [∀ j x, IsMarkovKernel (κ j x)]
    {ρ : ℕ → ℝ} (hρ : ∀ j, 0 ≤ ρ j)
    (hκ : ∀ j (h : Fin j → β), DPTheory.ZCDP (fun x => κ j x h) Adj (ρ j)) (T : ℕ) :
    DPTheory.ZCDP (DPTheory.adaptivePi κ T) Adj (∑ j : Fin T, ρ j) := by
  induction T with
  | zero =>
    intro x y _ r _
    simp [DPTheory.adaptivePi, DPTheory.renyiDiv_self]
  | succ T ih =>
    have hsum_nn : 0 ≤ ∑ j : Fin T, ρ j := Finset.sum_nonneg fun j _ => hρ j
    have hcomp : DPTheory.ZCDP (fun x => (DPTheory.adaptivePi κ T x).compProd (κ T x)) Adj
        ((∑ j : Fin T, ρ j) + ρ T) :=
      zcdp_adaptive_compProd hsum_nn (hρ T) ih (hκ T)
    have hmap := zcdp_postprocess_measurableEquiv (measurableEquivFinSnoc T β) hcomp
    simpa [DPTheory.adaptivePi, measurableEquivFinSnoc, Fin.sum_univ_castSucc] using hmap

variable {I : Type} [Fintype I]

abbrev Move (I : Type) [Fintype I] := I × Fin (Fintype.card I + 1)

def level (u : Fin (Fintype.card I + 1)) : ℝ := u.val - (Fintype.card I:ℝ)/2

def answer (H : I → I → ℝ) (x : I → Bool) (i : I) :=
  proj (H i) (fun j => if x j then 1/2 else -1/2)

lemma onGrid {H : I → I → ℝ} (hh : Had H) (x : I → Bool) (i : I) :
    ∃ k : Fin (Fintype.card I + 1), level (I := I) k = answer H x i := by
  let f := fun j => H i j * (if x j then 1/2 else -1/2)
  let S := univ.filter fun j => f j = 1/2
  have hc : S.card ≤ Fintype.card I := card_le_univ _
  refine ⟨⟨S.card, by omega⟩,?_⟩
  have he (j : I) : f j = (if f j = 1/2 then 1 else 0) - 1/2 := by
    have hs : f j ^ 2 = 1/4 := by
      unfold f
      rw [mul_pow,hh.1]
      split <;> norm_num
    have he : f j = 1/2 ∨ f j = -(1/2) := sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith)
    rcases he with he|he <;> norm_num [he]
  change (S.card:ℝ) - (Fintype.card I:ℝ)/2 = ∑ j, f j
  rw [sum_congr rfl (fun j _ => he j),sum_sub_distrib,← sum_filter]
  simp [S]
  ring

def residual (z a : I → ℝ) (i : I) := |z i - a i|

def gain (H : I → I → ℝ) (a : I → ℝ) (x : I → Bool) (p : Move I) :=
  residual (answer H x) a p.1 - |answer H x p.1 - level (I := I) p.2|

variable [DecidableEq I]

lemma sensitivity {H : I → I → ℝ} (hh : Had H) (a : I → ℝ) (x y : I → Bool)
    (h : cubeEdge x y) (p : Move I) : |gain H a x p - gain H a y p| ≤ 2 := by
  have hs : |answer H x p.1 - answer H y p.1| ≤ 1 := by
    obtain ⟨j,rfl⟩ := h
    unfold answer proj
    rw [← sum_sub_distrib,sum_eq_single j]
    · apply le_of_sq_le_sq _ (by norm_num)
      rw [sq_abs]
      cases he : x j <;> simp only [toggle,ite_true,he,Bool.not_false,Bool.not_true, Bool.false_eq_true,ite_false] <;> nlinarith [hh.1 p.1 j]
    · intro l _ hl
      simp [toggle,hl]
    · simp
  have hl (c : ℝ) : abs (|answer H x p.1 - c| - |answer H y p.1 - c|) ≤ 1 :=
    (abs_abs_sub_abs_le _ _).trans (by rwa [sub_sub_sub_cancel_right])
  unfold gain residual
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (hl (a p.1)),abs_le.mp (hl (level (I := I) p.2))]

def revise (a : I → ℝ) (p : Move I) (i : I) :=
  if i = p.1 then level (I := I) p.2 else a i

def state : ∀ {k : ℕ}, (Fin k → Move I) → I → ℝ
  | 0, _ => 0
  | k+1, h => revise (state (Fin.init h)) (h (Fin.last k))

def energy (z a : I → ℝ) := ∑ i, residual z a i ^ 2

def Safe (z a : I → ℝ) (r t : ℝ) (k : ℕ) :=
  (∀ i, residual z a i ≤ r+t) ∨
    energy z a + k*r^2 ≤ (Fintype.card I:ℝ)^2/4

omit [DecidableEq I] in
lemma start {H : I → I → ℝ} (hh : Had H) (x : I → Bool) (r t : ℝ) :
    Safe (answer H x) 0 r t 0 := by
  right
  simp only [energy,residual,Pi.zero_apply,sub_zero,sq_abs,answer,hh.2]
  have e (i : I) : (if x i then (1:ℝ)/2 else -1/2)^2 = 1/4 := by split <;> norm_num
  simp_rw [e]
  simp
  nlinarith

variable [Nonempty I]

lemma descent {H : I → I → ℝ} (hh : Had H) (x : I → Bool) (a : I → ℝ)
    {r t : ℝ} (hr : 0 ≤ r) {k : ℕ} (h : Safe (answer H x) a r t k) (p : Move I)
    (hg : optScore (gain H a) x - t < gain H a x p) :
    Safe (answer H x) (revise a p) r t (k+1) := by
  have hi (i : I) : residual (answer H x) a i - t < gain H a x p := by
    obtain ⟨j,hj⟩ := onGrid hh x i
    have hl := le_sup' (gain H a x) (mem_univ ((i,j) : Move I))
    unfold optScore at hg
    exact lt_of_le_of_lt (sub_le_sub_right (by simpa only [gain,hj,sub_self,abs_zero,sub_zero] using hl) _) hg
  have hp := hi p.1
  unfold gain at hp
  have hm : residual (answer H x) (revise a p) p.1 ≤ t := by
    simp only [residual,revise,ite_true]
    linarith
  by_cases ha : ∀ i, residual (answer H x) a i ≤ r+t
  · left
    intro i
    by_cases he : i = p.1
    · subst i; linarith
    · simpa [residual,revise,he] using ha i
  right
  obtain ⟨j,hj⟩ := not_forall.mp ha
  have hd : r < gain H a x p := by linarith [hi j]
  have he : energy (answer H x) a - energy (answer H x) (revise a p) =
      residual (answer H x) a p.1 ^ 2 - |answer H x p.1 - level (I := I) p.2| ^ 2 := by
    unfold energy
    rw [← sum_sub_distrib,sum_eq_single p.1]
    · simp [residual,revise]
    · intro i _ hne
      simp [residual,revise,hne]
    · simp
  unfold gain at hd
  have h0 := h.resolve_left ha
  push_cast
  nlinarith [abs_nonneg (answer H x p.1 - level (I := I) p.2),
    mul_nonneg hr (abs_nonneg (answer H x p.1 - level (I := I) p.2))]

variable [MeasurableSpace I] [MeasurableSingletonClass I]

def draw (H : I → I → ℝ) (η : ℝ) (k : ℕ) (x : I → Bool) :
    Kernel (Fin k → Move I) (Move I) where
  toFun h := (expMechPMF (gain H (state h)) 2 η x).toMeasure
  measurable' := measurable_of_countable _

instance drawMarkov (H : I → I → ℝ) (η : ℝ) (k : ℕ) (x : I → Bool) :
    IsMarkovKernel (draw H η k x) :=
  ⟨fun h => inferInstanceAs (IsProbabilityMeasure (expMechPMF (gain H (state h)) 2 η x).toMeasure)⟩

theorem peelZCDP {H : I → I → ℝ} (hh : Had H) {η : ℝ} (hη : 0 ≤ η) (k : ℕ) :
    ProbZCDP (adaptivePi (draw H η) k) cubeEdge (k*(η^2/2)) := by
  refine ⟨fun _ => inferInstance,by positivity,?_⟩
  have hs : ∀ x y : I → Bool, cubeEdge x y → cubeEdge y x := by
    rintro x _ ⟨j,rfl⟩
    exact ⟨j,toggle_twice _ _⟩
  have hz := zcdp_adaptive_pi (κ := draw H η) (Adj := cubeEdge) (ρ := fun _ => η^2/2)
    (fun _ => by positivity) (fun _ h =>
      pureDP_to_zcdp_pmf hs hη (expMechPMF_pureDP (by norm_num : (0:ℝ) < 2) hη
        (sensitivity hh (state h)))) k
  simpa using hz

def failure (H : I → I → ℝ) (x : I → Bool) (r t : ℝ) (k : ℕ) :=
  {h : Fin k → Move I | ¬ Safe (answer H x) (state h) r t k}

def tail (I : Type) [Fintype I] (η t : ℝ) :=
  ENNReal.ofReal ((Fintype.card (Move I):ℝ) * Real.exp (-(η*t/(2*2))))

theorem peelTail {H : I → I → ℝ} (hh : Had H) {η r : ℝ} (hη : 0 ≤ η)
    (hr : 0 ≤ r) (t : ℝ) (x : I → Bool) (k : ℕ) :
    adaptivePi (draw H η) k x (failure H x r t k) ≤ k * tail I η t := by
  induction k with
  | zero =>
    have he : failure H x r t 0 = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ h => h (start hh x r t)
    simp [he]
  | succ k ih =>
    let P := adaptivePi (draw H η) k x
    let B := failure H x r t k
    let S := failure H x r t (k+1)
    let sn := fun p : (Fin k → Move I) × Move I => Fin.snoc (α := fun _ => Move I) p.1 p.2
    have hm : MeasurableSet B := (Set.to_countable _).measurableSet
    have hs : MeasurableSet S := (Set.to_countable _).measurableSet
    change ((P.compProd (draw H η k x)).map sn) S ≤ _
    rw [Measure.map_apply measurable_finSnoc hs,Measure.compProd_apply (measurable_finSnoc hs)]
    calc
      _ ≤ ∫⁻ h, B.indicator 1 h + tail I η t ∂P := by
        refine lintegral_mono fun h => ?_
        by_cases hb : h ∈ B
        · rw [Set.indicator_of_mem hb]
          exact (prob_le_one).trans (le_add_right le_rfl)
        rw [Set.indicator_of_notMem hb,zero_add]
        have hgood : Safe (answer H x) (state h) r t k := not_not.mp hb
        refine le_trans (measure_mono ?_) (expMechPMF_utility_tail (gain H (state h))
          (by norm_num : (0:ℝ) < 2) hη x t)
        intro p hp
        change ¬ Safe (answer H x) (state (sn (h,p))) r t (k+1) at hp
        change gain H (state h) x p ≤ optScore (gain H (state h)) x - t
        apply le_of_not_gt
        intro hg
        apply hp
        have hst : state (sn (h,p)) = revise (state h) p := by
          simp [sn,state]
        rw [hst]
        exact descent hh x _ hr hgood p hg
      _ = P B + tail I η t := by
        rw [lintegral_add_right _ measurable_const,lintegral_indicator_one hm]
        simp
      _ ≤ _ := by
        rw [Nat.cast_succ,add_mul,one_mul]
        exact add_le_add_left ih _

def estimates (H : I → I → ℝ) {k : ℕ} (h : Fin k → Move I) (i : I) :=
  (∑ j, H i j/2) + state h i

def workload (H : I → I → ℝ) (x : I → Bool) (i : I) := ∑ j, if x j then H i j else 0

def peel (H : I → I → ℝ) (η : ℝ) (k : ℕ) (x : I → Bool) :=
  (adaptivePi (draw H η) k x).map (estimates H)

theorem nonlinearPeeling {H : I → I → ℝ} (hh : Had H) {η r ε δ : ℝ} (hη : 0 ≤ η)
    (hr : 0 ≤ r) (t : ℝ) (k : ℕ) (hk : (Fintype.card I:ℝ)^2/4 < k*r^2)
    (he : 0 < ε) (he' : ε ≤ 1) (hd : 0 < δ) (hd' : δ < 1/2)
    (hcal : k*(η^2/2) ≤ ε^2/(16*Real.log (1/δ))) :
    ProbApproxDP (peel H η k) cubeEdge ε δ ∧
    ∀ x, peel H η k x (goodBox (workload H x) (r+t))ᶜ ≤ k * tail I η t := by
  have hm : Measurable (@estimates I _ _ H k) := measurable_of_countable _
  constructor
  · have hp : ProbApproxDP (adaptivePi (draw H η) k) cubeEdge ε δ :=
      ⟨fun _ => inferInstance,he.le,hd.le,Paper08.zcdp_to_approxDP_calibrated he he' hd hd'
        ((peelZCDP hh hη k).2.2.mono hcal)⟩
    exact privateMap hp hm
  intro x
  unfold peel
  rw [Measure.map_apply hm (box_measurable _ _).compl]
  refine le_trans (measure_mono ?_) (peelTail hh hη hr t x k)
  intro h hbad hs
  apply hbad
  intro i
  have e : workload H x i = (∑ j, H i j/2) + answer H x i := by
    unfold workload answer proj
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    cases hj : x j <;> simp [hj] <;> ring
  rw [e,estimates,add_sub_add_left_eq_sub,abs_sub_comm]
  rcases hs with hs|hs
  · exact hs i
  · have hn : 0 ≤ energy (answer H x) (state h) := sum_nonneg fun _ _ => sq_nonneg _
    linarith

omit [Nonempty I] [MeasurableSpace I] [MeasurableSingletonClass I] in
lemma stateRange {k : ℕ} (h : Fin k → Move I) (i : I) :
    |state h i| ≤ (Fintype.card I:ℝ)/2 := by
  induction k with
  | zero => simp [state]; positivity
  | succ k ih =>
    rw [state,revise]
    split
    · have he : ((h (Fin.last k)).2.val:ℝ) ≤ Fintype.card I :=
        by exact_mod_cast Nat.le_of_lt_succ (h (Fin.last k)).2.isLt
      unfold level
      rw [abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (h (Fin.last k)).2.val]
    · exact ih _

/-- Integrating the simultaneous error with the deterministic range bound
charges at most n² times the failure probability. -/
theorem peelingRisk {H : I → I → ℝ} (hh : Had H) {η r t ε δ : ℝ} (hη : 0 ≤ η)
    (hr : 0 ≤ r) (ht : 0 ≤ t) (k : ℕ) (hk : (Fintype.card I:ℝ)^2/4 < k*r^2)
    (he : 0 < ε) (he' : ε ≤ 1) (hd : 0 < δ) (hd' : δ < 1/2)
    (hcal : k*(η^2/2) ≤ ε^2/(16*Real.log (1/δ))) (x : I → Bool) :
    (∫ y, ‖y - workload H x‖^2 ∂peel H η k x) ≤
      (r+t)^2 + (k * tail I η t : ℝ≥0∞).toReal * (Fintype.card I:ℝ)^2 := by
  let P := adaptivePi (draw H η) k x
  let S := (estimates H (k := k)) ⁻¹' (goodBox (workload H x) (r+t))ᶜ
  have hm : Measurable (@estimates I _ _ H k) := measurable_of_countable _
  have hs : MeasurableSet S := hm (box_measurable _ _).compl
  have hp := (nonlinearPeeling hh hη hr t k hk he he' hd hd' hcal).2 x
  unfold peel at hp ⊢
  rw [Measure.map_apply hm (box_measurable _ _).compl] at hp
  rw [integral_map hm.aemeasurable (by
    exact (show Measurable (fun y => ‖y - workload H x‖^2) by fun_prop).aestronglyMeasurable)]
  calc
    _ ≤ ∫ h, (r+t)^2 + S.indicator (fun _ => (Fintype.card I:ℝ)^2) h ∂P := by
      apply integral_mono Integrable.of_finite Integrable.of_finite
      intro h
      dsimp only
      by_cases hb : h ∈ S
      · rw [Set.indicator_of_mem hb]
        refine le_add_of_nonneg_of_le (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
        rw [pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)]
        intro i
        have e : workload H x i = (∑ j, H i j/2) + answer H x i := by
          unfold workload answer proj
          rw [← sum_add_distrib]
          refine sum_congr rfl fun j _ => ?_
          cases hj : x j <;> simp [hj] <;> ring
        obtain ⟨j,hj⟩ := onGrid hh x i
        have hl : (j.val:ℝ) ≤ Fintype.card I := by exact_mod_cast Nat.le_of_lt_succ j.isLt
        rw [Pi.sub_apply,Real.norm_eq_abs,e,estimates,add_sub_add_left_eq_sub,← hj,level,abs_le]
        constructor <;> linarith [abs_le.mp (stateRange h i),Nat.cast_nonneg (α := ℝ) j.val]
      · rw [Set.indicator_of_notMem hb,add_zero]
        apply pow_le_pow_left₀ (norm_nonneg _)
        rw [pi_norm_le_iff_of_nonneg (add_nonneg hr ht)]
        have hh' : estimates H h ∈ goodBox (workload H x) (r+t) := not_not.mp hb
        intro i
        rw [Pi.sub_apply,Real.norm_eq_abs]
        exact hh' i
    _ ≤ _ := by
      rw [integral_add (integrable_const _) Integrable.of_finite,integral_const,
        probReal_univ,one_smul,integral_indicator_const _ hs,smul_eq_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (ENNReal.toReal_mono (by unfold tail; finiteness) hp) (sq_nonneg _))

section SpecAuditWitnesses

theorem peelingWitness :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (_ : Nonempty J)
      (_ : MeasurableSpace J) (_ : MeasurableSingletonClass J) (H : J → J → ℝ),
      Fintype.card J = 1048576 ∧ Had H ∧
      ProbApproxDP (peel H (1/128) 16) cubeEdge (1/2) (1/16) ∧
      (327680:ℝ) < Fintype.card J / 2 ∧
      ∀ x, peel H (1/128) 16 x (goodBox (workload H x) 327680)ᶜ ≤ ENNReal.ofReal (1/100) := by
  obtain ⟨J,f,H,hj,hh⟩ := sylvester 20
  have hn : Nonempty J := Fintype.card_pos_iff.mp (by rw [hj]; decide)
  let _ : MeasurableSpace J := ⊤
  have _ : MeasurableSingletonClass J := ⟨fun _ => trivial⟩
  have hc : (16:ℝ)*((1/128)^2/2) ≤ (1/2)^2/(16*Real.log (1/(1/16))) := by
    rw [show (1:ℝ)/(1/16) = 2^4 by norm_num,Real.log_pow]
    have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
    rw [le_div_iff₀ (by positivity)]
    push_cast
    linarith [Real.log_two_lt_d9]
  obtain ⟨hp,ha⟩ := nonlinearPeeling hh (by norm_num : (0:ℝ) ≤ 1/128)
    (by norm_num : (0:ℝ) ≤ 262144) 65536 16 (by norm_num [hj])
    (by norm_num : (0:ℝ) < 1/2) (by norm_num) (by norm_num : (0:ℝ) < 1/16) (by norm_num)
    (by exact_mod_cast hc)
  refine ⟨J,f,inferInstance,hn,⊤,inferInstance,H,hj,hh,hp,by norm_num [hj],fun x => ?_⟩
  have ht : Real.exp (-128) ≤ ((2:ℝ)^128)⁻¹ := by
    rw [Real.exp_neg]
    apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
    rw [← Real.exp_log (by positivity : 0 < (2:ℝ)^128),Real.log_pow,Real.exp_le_exp]
    push_cast
    linarith [Real.log_two_lt_d9]
  specialize ha x
  rw [show (262144:ℝ)+65536 = 327680 by norm_num] at ha
  refine ha.trans ?_
  unfold tail
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  norm_num [Move,hj]
  linarith

end SpecAuditWitnesses
end Peeling

namespace Decision
open Nat.Partrec Nat.Partrec.Code

/-- Bounded evaluation is primitive recursive (Mathlib's Code.primrec_evaln).
The one-step workload always answers false at the distinguished input zero. -/
def bounded (c : Code) (n : ℕ) := (evaln n c 0).isSome

def exactPrivate (ε δ : ℝ) (c : Code) :=
  ProbApproxDP (fun n => Measure.dirac (bounded c n)) (fun _ _ => True) ε δ

theorem exactIff {ε δ : ℝ} (he : 0 ≤ ε) (hd : 0 ≤ δ) (hd' : δ < 1) (c : Code) :
    exactPrivate ε δ c ↔ ¬ (eval c 0).Dom := by
  constructor
  · intro hp hh
    obtain ⟨a,ha⟩ := Part.dom_iff_mem.mp hh
    obtain ⟨k,hk⟩ := evaln_complete.mp ha
    have hn : bounded c k ≠ bounded c 0 := by
      change evaln k c 0 = some a at hk
      simp [bounded,hk,evaln]
    exact deterministic_not_approxDP (Adj := fun _ _ => True) trivial hn ε hd' hp.2.2.2
  · intro hh
    have hz (n : ℕ) : bounded c n = false := by
      unfold bounded
      cases h : evaln n c 0 with
      | none => rfl
      | some a => exact (hh (Part.dom_iff_mem.mpr ⟨a,evaln_sound h⟩)).elim
    refine ⟨fun _ => inferInstance,he,hd,?_⟩
    intro x y _ S _
    simp only [hz]
    exact le_add_right (le_mul_of_one_le_left' (ENNReal.one_le_ofReal.mpr
      (Real.one_le_exp_iff.mpr he)))

/-- Even on this uniformly bounded-time family of one-step workloads,
zero-error privacy on the natural numbers is not semidecidable. -/
theorem undecidable {ε δ : ℝ} (he : 0 ≤ ε) (hd : 0 ≤ δ) (hd' : δ < 1) :
    ¬ ComputablePred (exactPrivate ε δ) := by
  intro h
  exact ComputablePred.halting_problem_not_re 0 ((h.of_eq (exactIff he hd hd')).to_re)

end Decision

namespace Calibration
open scoped NNReal

lemma secondMoment {Y : Type} [MeasurableSpace Y] (P Q : Measure Y)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (ha : P ≪ Q) :
    chiSqDiv P Q + 2 = (∫⁻ y, (P.rnDeriv Q y)^2 ∂Q) + 1 := by
  let f := P.rnDeriv Q
  have hm : Measurable f := P.measurable_rnDeriv Q
  have hi : ∫⁻ y, f y ∂Q = 1 := by rw [Measure.lintegral_rnDeriv ha,measure_univ]
  simp only [chiSqDiv,ha,↓reduceIte]
  have h2 : (2:ℝ≥0∞) = ∫⁻ y, 2 * f y ∂Q := by rw [lintegral_const_mul _ hm,hi,mul_one]
  have h1 : (1:ℝ≥0∞) = ∫⁻ _y, (1:ℝ≥0∞) ∂Q := by simp
  rw [h2,← lintegral_add_right _ (show Measurable (fun y => 2 * f y) from measurable_const.mul hm)]
  conv_rhs => rhs; rw [h1]
  rw [← lintegral_add_right _ measurable_const]
  apply lintegral_congr_ae
  filter_upwards [Measure.rnDeriv_lt_top P Q] with y hy
  change ENNReal.ofReal (((f y).toReal - 1)^2) + 2 * f y = f y ^ 2 + 1
  apply (ENNReal.toReal_eq_toReal_iff' (by have : f y ≠ ⊤ := hy.ne; finiteness)
    (by have : f y ≠ ⊤ := hy.ne; finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by have : f y ≠ ⊤ := hy.ne; finiteness),
    ENNReal.toReal_add (by have : f y ≠ ⊤ := hy.ne; finiteness) (by finiteness),
    ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_mul,ENNReal.toReal_pow]
  norm_num
  ring

theorem zeroEpsilon {X Y : Type} [MeasurableSpace Y] {M : X → Measure Y}
    {E : X → X → Prop} {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1/2)
    (h : ProbZCDP M E (δ^2/2)) : ProbApproxDP M E 0 δ := by
  refine ⟨h.1,le_rfl,hd,?_⟩
  intro x y he S hs
  have := h.1 x
  have := h.1 y
  obtain ⟨ha,hi⟩ := (Peeling.renyiDiv_le_iff_moment_le (by norm_num : (1:ℝ) < 2)
    (by positivity : 0 ≤ 2*(δ^2/2))).mp (h.2.2 x y he 2 (by norm_num))
  rw [show (2:ℝ)-1 = 1 by norm_num,one_mul,show 2*(δ^2/2) = δ^2 by ring] at hi
  simp_rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,ENNReal.rpow_natCast] at hi
  have hx : Real.exp (δ^2) ≤ 1 + 2*δ^2 := by
    have hu : δ^2 ≤ 1 := by nlinarith
    have h1 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le
      (show |δ^2| ≤ 1 by rwa [abs_of_nonneg (sq_nonneg _) ]))).2
    nlinarith [mul_nonneg (sq_nonneg δ) (sub_nonneg.mpr hu)]
  have hc : ENNReal.ofReal (2*tvProb (M x) (M y)^2) + 2 ≤ ENNReal.ofReal (1 + 2*δ^2) + 1 := by
    refine le_trans (add_le_add ((pinsker_inequality _ _).trans (klDiv_le_chiSqDiv _ _)) le_rfl) ?_
    rw [secondMoment _ _ ha]
    exact add_le_add (hi.trans (ENNReal.ofReal_le_ofReal hx)) le_rfl
  have hr := ENNReal.toReal_mono (by finiteness) hc
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (by positivity)] at hr
  norm_num at hr
  have ht : tvProb (M x) (M y) ≤ δ := le_of_sq_le_sq (by linarith) hd
  rw [Real.exp_zero,ENNReal.ofReal_one,one_mul]
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (by finiteness)).mp
  rw [ENNReal.toReal_add (measure_ne_top _ _) (by finiteness),ENNReal.toReal_ofReal hd]
  linarith [(abs_le.mp (abs_sub_le_tvProb (M x) (M y) hs)).2]

theorem adaptiveTV {X : Type} {v : ℝ≥0} {n : ℕ} (q : Adaptive.Query X)
    (hq : ∀ i x, Measurable (q i x)) (hv : v ≠ 0) {E : X → X → Prop}
    {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1/2)
    (hs : ∀ x y, E x y → ∀ z, Adaptive.spent q x y n z ≤ (v:ℝ)*δ^2) :
    ProbApproxDP (Adaptive.transcript q hq hv n) E 0 δ :=
  zeroEpsilon hd hd' (Adaptive.adaptiveGaussian q hq hv (by positivity)
    (fun x y h z => (hs x y h z).trans (by ring_nf; exact le_rfl)))

end Calibration

namespace Correlated
open Adaptive
open scoped NNReal
variable {n : ℕ} {X : Type}

def act (A : Mat n) (z : Hist n) : Hist n := fun i => proj (A i) z

lemma measurableAct (A : Mat n) : Measurable (act A) := by
  unfold act proj
  fun_prop

lemma causalAct {A : Mat n} (ha : Triangular A) (z z' : Hist n) (i : Fin n)
    (h : ∀ j ≤ i, z j = z' j) : act A z i = act A z' i := by
  unfold act proj
  refine sum_congr rfl fun j _ => ?_
  rcases le_or_gt j i with hj|hj
  · rw [h j hj]
  · rw [ha i j hj,zero_mul,zero_mul]

def Predictable (w : X → Hist n → Hist n) :=
  ∀ x z z' i, (∀ j < i, z j = z' j) → w x z i = w x z' i

def whiten (L W : Mat n) (w : X → Hist n → Hist n) (x : X) (z : Hist n) :=
  act W (w x (act L z))

lemma predictableWhiten {L W : Mat n} (hl : Triangular L) (hw : Triangular W)
    {w : X → Hist n → Hist n} (hp : Predictable w) :
    Predictable (whiten L W w) := by
  intro x z z' i h
  apply causalAct hw
  intro j hj
  apply hp
  intro l hlj
  exact causalAct hl _ _ _ (fun d hd => h d (lt_of_le_of_lt hd (hlj.trans_le hj)))

def pad {k : ℕ} (a : Hist k) (i : Fin n) := if h : i.val < k then a ⟨i.val,h⟩ else 0

def serial (q : X → Hist n → Hist n) : Query X :=
  fun k x h => if hk : k < n then q x (pad h) ⟨k,hk⟩ else 0

lemma serialMeas (q : X → Hist n → Hist n) (hq : ∀ x, Measurable (q x)) :
    ∀ k x, Measurable (serial q k x) := by
  intro k x
  have hm : Measurable (@pad n k) := by
    apply Measurable.of_eval
    intro i
    unfold pad
    split
    · exact measurable_pi_apply _
    · exact measurable_const
  unfold serial
  split
  next h => exact (measurable_pi_apply ⟨k,h⟩).comp ((hq x).comp hm)
  next => exact measurable_const

def takeHist (z : Hist n) (k : ℕ) (hk : k ≤ n) : Hist k :=
  fun i => z ⟨i.val,i.isLt.trans_le hk⟩

lemma displacement {q : X → Hist n → Hist n} (hp : Predictable q) (x y : X) (z : Hist n) :
    spent (serial q) x y n z = ∑ i, (q x z i - q y z i)^2 := by
  suffices hh : ∀ k (hk : k ≤ n), spent (serial q) x y k (takeHist z k hk) =
      ∑ i : Fin k, (q x z ⟨i.val,i.isLt.trans_le hk⟩ - q y z ⟨i.val,i.isLt.trans_le hk⟩)^2 from
    hh n le_rfl
  intro k
  induction k with
  | zero => intro hk; simp [spent]
  | succ k ih =>
    intro hk
    have hk' : k ≤ n := by omega
    have e : (splitHist (takeHist z (k+1) hk)).1 = takeHist z k hk' := rfl
    have hs (a : X) : serial q k a (takeHist z k hk') = q a z ⟨k,hk⟩ := by
      simp only [serial,dite_eq_left (show k < n from hk)]
      apply hp
      intro j hj
      simp [pad,takeHist,show j.val < k from hj]
    rw [spent,Fin.sum_univ_castSucc]
    simp only [e,ih hk',hs]
    rfl

def queries (L W : Mat n) (w : X → Hist n → Hist n) := serial (whiten L W w)

lemma queriesMeas (L W : Mat n) {w : X → Hist n → Hist n} (hm : ∀ x, Measurable (w x)) :
    ∀ k x, Measurable (queries L W w k x) :=
  serialMeas _ (fun x => (measurableAct W).comp ((hm x).comp (measurableAct L)))

variable {v : ℝ≥0}

def release (L W : Mat n) {w : X → Hist n → Hist n} (hm : ∀ x, Measurable (w x))
    (hv : v ≠ 0) (x : X) :=
  (transcript (queries L W w) (queriesMeas L W hm) hv n x).map (act L)

theorem correlatedOnline {L W : Mat n} (hl : Triangular L) (hw : Triangular W)
    {w : X → Hist n → Hist n} (hm : ∀ x, Measurable (w x)) (hv : v ≠ 0)
    {U : Fin n → X → X → Prop}
    (hu : ∀ i x y, U i x y → ∀ z j, j ≤ i → w x z j = w y z j) :
    Online U (release L W hm hv) := by
  have ho : Online U (transcript (queries L W w) (queriesMeas L W hm) hv n) := by
    apply adaptiveOnline
    intro i x y h j hj
    funext a
    have hj' : j < n := hj.trans_lt i.isLt
    simp only [queries,serial,dite_eq_left hj',whiten]
    exact causalAct hw _ _ _ (fun k hk => hu i x y h _ k (hk.trans hj))
  intro i x y h S hS he
  unfold release
  rw [Measure.map_apply (measurableAct L) hS,Measure.map_apply (measurableAct L) hS]
  exact ho i x y h _ (measurableAct L hS) fun a b hab =>
    he _ _ fun j hj => causalAct hl a b j fun k hk => hab k (hk.trans hj)

/-- W is the public inverse of L. The two privacy calibrations are expressed
as alternatives on the variance v. The displacement bound is pathwise. -/
theorem correlatedGaussian {L W : Mat n} (hl : Triangular L) (hw : Triangular W)
    (hi : ∀ z, act L (act W z) = z)
    {w : X → Hist n → Hist n} (hp : Predictable w) (hm : ∀ x, Measurable (w x)) (hv : v ≠ 0)
    {E : X → X → Prop} (hs : ∀ x y, E x y → ∀ z,
      ∑ i, (act W (w x z) i - act W (w y z) i)^2 ≤ 1)
    {ε δ : ℝ} (he : 0 ≤ ε) (he' : ε ≤ 1) (hd : 0 < δ) (hd' : δ < 1/2)
    (hc : 1 ≤ (v:ℝ)*δ^2 ∨ (0 < ε ∧ 8*Real.log (1/δ)/ε^2 ≤ (v:ℝ))) :
    ProbApproxDP (release L W hm hv) E ε δ ∧
    ∀ x z, act L z - w x (act L z) = act L (z - whiten L W w x z) := by
  have hb : ∀ x y, E x y → ∀ z, spent (queries L W w) x y n z ≤ 1 := by
    intro x y hexy z
    unfold queries
    rw [displacement (predictableWhiten hl hw hp)]
    exact hs x y hexy (act L z)
  constructor
  · apply privateMap (g := act L) _ (measurableAct L)
    rcases hc with h|⟨he0,h⟩
    · have h0 := Calibration.adaptiveTV (queries L W w) (queriesMeas L W hm) hv hd.le hd'.le
        (E := E) (n := n) (fun x y hxy z => (hb x y hxy z).trans h)
      exact ⟨h0.1,he,hd.le,h0.2.2.2.mono he le_rfl⟩
    · apply adaptiveApprox _ _ hv he0 he' hd hd'
      intro x y hxy z
      refine (hb x y hxy z).trans ?_
      have hl' : 0 < Real.log (1/δ) := Real.log_pos ((one_lt_div hd).mpr (by linarith))
      rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
      rw [div_le_iff₀ (by positivity)] at h
      linarith
  · intro x z
    have heq (a b : Hist n) : act L (a-b) = act L a - act L b := by
      funext i
      simp [act,proj,mul_sub,sum_sub_distrib]
    rw [heq,whiten,hi]

end Correlated

namespace Controls
open Paper08 SecantTree

section SpecAuditWitnesses

theorem feedbackBudgetTight :
    ¬ ∀ x y, countEdge x y → ∀ z, Adaptive.spent Adaptive.feedback x y 2 z ≤ 1/2 := by
  intro h
  have hh := h 0 1 (by norm_num [countEdge,countQ]) 0
  norm_num [Adaptive.spent,Adaptive.feedback] at hh

theorem secantNonzero (m : PresenceMode) :
    let x : TurnstileStream Unit 1 := fun _ => .noop
    ¬ Factors (secantMap m x (cost x)) 0 := by
  intro x hf
  let y : TurnstileStream Unit 1 := fun _ => .insert ()
  have h : secantMap m x (cost x) 0 y = 1 := by
    cases m <;> norm_num [secantMap,x,y,cost,price,unitCost,score,mult,
      deltaEvent,presenceInd,presenceBool]
  obtain ⟨D,inst,L,R,l,r,_,hr,hq,he,hl,hr'⟩ := hf
  have hc := (sum_mul_sq_le_sq_mul_sq univ (L 0) (R y)).trans
    ((mul_le_mul (hl 0) (hr' y) (by positivity) (le_trans (by positivity) (hl 0))).trans hq)
  rw [← he,h] at hc
  norm_num at hc

theorem noPublicPeeling {I : Type} [Fintype I] [Nonempty I] {H : I → I → ℝ}
    (hh : Had H) {r : ℝ} (hr : 2*r < Fintype.card I)
    (P : Measure (I → ℝ)) [IsProbabilityMeasure P] :
    ¬ ∀ x, P.real (goodBox (Peeling.workload H x) r) > 1/2 := by
  intro ha
  let i := Classical.arbitrary I
  let x := fun j => decide (0 < H i j)
  let y := fun j => !(x j)
  have he : Peeling.workload H x i - Peeling.workload H y i = Fintype.card I := by
    unfold Peeling.workload
    rw [← sum_sub_distrib]
    refine (sum_congr rfl (g := fun _ => (1:ℝ)) ?_).trans (by simp)
    intro j _
    have hj : H i j = 1 ∨ H i j = -1 := sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa using hh.1 i j)
    rcases hj with hj|hj <;> norm_num [y,x,hj]
  have hdis : Disjoint (goodBox (Peeling.workload H x) r) (goodBox (Peeling.workload H y) r) := by
    apply Set.disjoint_left.mpr
    intro z hx hy
    linarith [abs_le.mp (hx i),abs_le.mp (hy i)]
  have hu : P.real (goodBox (Peeling.workload H x) r ∪ goodBox (Peeling.workload H y) r) ≤ 1 :=
    (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one
  rw [measureReal_union hdis (box_measurable _ _)] at hu
  linarith [ha x,ha y]

end SpecAuditWitnesses
end Controls

namespace MeanGap
variable {Y : Type} [MeasurableSpace Y] {μ ν : Measure Y} [IsProbabilityMeasure μ]
  [IsProbabilityMeasure ν] {ε δ : ℝ}

def test (f : Y → ℝ) (a : ℝ) (z : Y) := min 1 (max 0 (a*f z))

omit [MeasurableSpace Y] in
lemma bounds (f : Y → ℝ) (a : ℝ) (z : Y) :
    0 ≤ test f a z ∧ test f a z ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

lemma clipped (he : 0 ≤ ε) (he' : ε ≤ 1) (hd : 0 ≤ δ)
    (hp : EpsDeltaClose μ ν ε δ) {f : Y → ℝ} (hm : Measurable f)
    (hf : Integrable f μ) (hs : Integrable (fun z => f z ^ 2) μ) (a : ℝ) :
    a * (∫ z, f z ∂μ) ≤ Real.exp ε * (∫ z, test f a z ∂ν) -
      Real.exp ε * (∫ z, test f (-a) z ∂μ) + a^2*(∫ z, f z^2 ∂μ) + ε^2 + δ := by
  have ht (b : ℝ) : Measurable (test f b) := by unfold test; fun_prop
  have hi (b : ℝ) : Integrable (test f b) μ :=
    (integrable_const (1:ℝ)).mono' (ht b).aestronglyMeasurable (Filter.Eventually.of_forall
      fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (bounds f b z).1]; exact (bounds f b z).2)
  have he2 : Real.exp ε ≤ 1+2*ε := by
    have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (by rwa [abs_of_nonneg he] : |ε| ≤ 1))).2
    nlinarith
  have hc := integral_le_of_approxDP_pair hd hp (ht a)
    (fun z => (bounds f a z).1) (fun z => (bounds f a z).2)
  have hu : (∫ z, a*f z ∂μ) ≤
      ∫ z, test f a z - Real.exp ε * test f (-a) z + a^2*f z^2 + ε^2 ∂μ := by
    refine integral_mono (hf.const_mul a)
      ((((hi a).sub ((hi (-a)).const_mul _)).add (hs.const_mul _)).add (integrable_const _)) ?_
    intro z
    dsimp only [test]
    rw [neg_mul, ← mul_pow]
    generalize a * f z = u
    by_cases h : 0 ≤ u
    · rw [max_eq_left (neg_nonpos.mpr h),min_eq_right zero_le_one,max_eq_right h]
      rcases le_total u 1 with h1|h1
      · rw [min_eq_right h1]; nlinarith [sq_nonneg u,sq_nonneg ε]
      · rw [min_eq_left h1]; nlinarith [sq_nonneg ε]
    · have h' := le_of_not_ge h
      rw [max_eq_left h',min_eq_right zero_le_one,max_eq_right (neg_nonneg.mpr h')]
      have hh := mul_le_mul he2 (min_le_right 1 (-u)) (le_min zero_le_one (neg_nonneg.mpr h'))
        (by positivity)
      nlinarith [sq_nonneg (ε+u)]
  have hi1 : Integrable (fun z => test f a z - Real.exp ε * test f (-a) z) μ :=
    (hi a).sub ((hi (-a)).const_mul _)
  have hi2 : Integrable (fun z => test f a z - Real.exp ε * test f (-a) z + a^2*f z^2) μ :=
    hi1.add (hs.const_mul _)
  rw [integral_const_mul,integral_add hi2 (integrable_const _),integral_add hi1
    (hs.const_mul _),integral_sub (hi a) ((hi (-a)).const_mul _),integral_const_mul,
    integral_const_mul,integral_const,probReal_univ,one_smul] at hu
  linarith

theorem secondMomentGap (he : 0 ≤ ε) (he' : ε ≤ 1) (hd : 0 ≤ δ)
    (hp : EpsDeltaClose μ ν ε δ) (hq : EpsDeltaClose ν μ ε δ)
    {f : Y → ℝ} (hm : Measurable f) (hf : MemLp f 2 μ) (hg : MemLp f 2 ν) :
    ((∫ z, f z ∂μ) - ∫ z, f z ∂ν)^2 ≤
      8*(ε^2 + δ)*((∫ z, f z^2 ∂μ) + ∫ z, f z^2 ∂ν) := by
  have hh : ∀ a : ℝ, 0 ≤ ((∫ z, f z^2 ∂μ) + ∫ z, f z^2 ∂ν)*(a*a) +
      ((∫ z, f z ∂ν) - ∫ z, f z ∂μ)*a + 2*(ε^2+δ) := by
    intro a
    have h1 := clipped he he' hd hp hm (hf.integrable one_le_two) hf.integrable_sq a
    have h2 := clipped he he' hd hq hm (hg.integrable one_le_two) hg.integrable_sq (-a)
    rw [neg_neg] at h2
    linarith
  have h := discrim_le_zero hh
  unfold discrim at h
  linarith

open ProbabilityTheory

theorem varianceGap (he : 0 ≤ ε) (he' : ε ≤ 1) (hd : 0 ≤ δ) (hd' : δ ≤ 1/10)
    (hp : EpsDeltaClose μ ν ε δ) (hq : EpsDeltaClose ν μ ε δ)
    {f : Y → ℝ} (hm : Measurable f) (hf : MemLp f 2 μ) (hg : MemLp f 2 ν) :
    ((∫ z, f z ∂μ) - ∫ z, f z ∂ν)^2 ≤
      48*(ε^2 + δ)*(variance f μ + variance f ν) := by
  let a := ∫ z, f z ∂μ
  let b := ∫ z, f z ∂ν
  have h1 : MemLp (fun z => f z - a) 2 μ := hf.sub (memLp_const a)
  have h2 : MemLp (fun z => f z - a) 2 ν := hg.sub (memLp_const a)
  have h3 : MemLp (fun z => f z - b) 2 ν := hg.sub (memLp_const b)
  have hu := pairPSD (β := 0) hd hp hq MeasurableSet.univ MeasurableSet.univ
    (by simp) (by simp) f a b (by simpa using h1.integrable_sq) (by simpa using h3.integrable_sq)
  have ho : 2/5 ≤ overlap ε δ := by
    unfold overlap
    rw [le_div_iff₀ (by positivity)]
    linarith [Real.exp_le_exp.mpr he',Real.exp_one_lt_d9]
  have hμ : variance f μ = ∫ z, (f z-a)^2 ∂μ := variance_eq_integral hm.aemeasurable
  have hν : variance f ν = ∫ z, (f z-b)^2 ∂ν := variance_eq_integral hm.aemeasurable
  simp only [moment,Measure.restrict_univ,mul_zero,sub_zero,← hμ,← hν] at hu
  have hv : (a-b)^2 ≤ 5*(variance f μ + variance f ν) := by
    linarith [mul_le_mul_of_nonneg_right (ho.trans (le_max_left _ 0)) (sq_nonneg (a-b))]
  have eμ : (∫ z, f z - a ∂μ) = 0 := by
    rw [integral_sub (hf.integrable one_le_two) (integrable_const _),integral_const,
      probReal_univ,one_smul,sub_self]
  have eν : (∫ z, f z - a ∂ν) = b-a := by
    rw [integral_sub (hg.integrable one_le_two) (integrable_const _),integral_const,
      probReal_univ,one_smul]
  have hs : (∫ z, (f z-a)^2 ∂ν) = variance f ν + (b-a)^2 := by
    have hh := variance_eq_sub h2
    rw [variance_sub_const hm.aestronglyMeasurable,eν] at hh
    exact sub_eq_iff_eq_add.mp hh.symm
  have h := secondMomentGap he he' hd hp hq (hm.sub_const a) h1 h2
  rw [eμ,eν,zero_sub,neg_sq,← hμ,hs,sub_sq_comm b a] at h
  change (a-b)^2 ≤ _
  linarith [mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ ε^2+δ)]

end MeanGap

namespace AffineMean
open ProbabilityTheory
variable {I : Type} [Fintype I] {H B : I → I → ℝ} {a : I → ℝ} {R : ℝ}

omit [Fintype I] in
lemma mse (P : Measure (I → ℝ)) [IsProbabilityMeasure P] (f : (I → ℝ) → ℝ)
    (hf : MemLp f 2 P) (c : ℝ) :
    (∫ z, (f z - c)^2 ∂P) = variance f P + ((∫ z, f z ∂P) - c)^2 := by
  have h : MemLp (fun z => f z - c) 2 P := hf.sub (memLp_const c)
  have he := variance_eq_sub h
  rw [variance_sub_const hf.aestronglyMeasurable,integral_sub (hf.integrable one_le_two)
    (integrable_const _),integral_const,probReal_univ,one_smul] at he
  exact sub_eq_iff_eq_add.mp he.symm

lemma traceBound (hh : Had H) (P : Measure (I → ℝ)) [IsProbabilityMeasure P]
    (c : I → ℝ) (hi : ∀ i, MemLp (fun z => z i) 2 P)
    (hr : ∀ i, (∫ z, (z i - c i)^2 ∂P) ≤ R^2) :
    ∑ j, variance (proj (H j)) P ≤ (Fintype.card I:ℝ)^2*R^2 := by
  let f := fun j z => (proj (H j) z - proj (H j) c)^2
  have hm (j : I) : MemLp (proj (H j)) 2 P :=
    memLp_finsetSum _ (fun i _ => (hi i).const_mul (H j i))
  have hf (j : I) : Integrable (f j) P := by
    have hu : MemLp (fun z => proj (H j) z - proj (H j) c) 2 P :=
      (hm j).sub (memLp_const _)
    exact hu.integrable_sq
  have hg (i : I) : Integrable (fun z => (z i - c i)^2) P := by
    have hu : MemLp (fun z => z i - c i) 2 P := (hi i).sub (memLp_const _)
    exact hu.integrable_sq
  have he (z : I → ℝ) : ∑ j, f j z = Fintype.card I * ∑ i, (z i - c i)^2 := by
    simpa [f,proj,mul_sub,sum_sub_distrib] using hh.2 (z-c)
  calc
    _ ≤ ∑ j, ∫ z, f j z ∂P := by
      refine sum_le_sum fun j _ => ?_
      unfold f
      rw [mse P _ (hm j)]
      exact le_add_of_nonneg_right (sq_nonneg _)
    _ = Fintype.card I * ∑ i, ∫ z, (z i - c i)^2 ∂P := by
      rw [← integral_finsetSum _ (fun j _ => hf j)]
      simp_rw [he]
      rw [integral_const_mul,integral_finsetSum _ (fun i _ => hg i)]
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) (fun i _ => hr i))
        (Nat.cast_nonneg _)).trans ?_
      simp [sq,mul_assoc]

lemma biasTrace (hh : Had H) (hb : ∀ x i, |a i + hard B x i - hard H x i| ≤ R) :
    (Fintype.card I:ℝ)^2 - 2*Fintype.card I*R ≤ ∑ j, proj (H j) (B j) := by
  have row (i : I) : (Fintype.card I:ℝ) - 2*R ≤ ∑ j, H j i * B j i := by
    let x := fun j => decide (0 < H j i)
    let y := fun j => !(x j)
    have h : hard H x i - hard B x i - (hard H y i - hard B y i) =
        Fintype.card I - (∑ j, H j i * B j i : ℝ) := by
      unfold hard
      conv_rhs => lhs; rw [show (Fintype.card I:ℝ) = ∑ _ : I, (1:ℝ) by simp]
      simp only [← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      have he : H j i = 1 ∨ H j i = -1 := sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa using hh.1 j i)
      rcases he with he|he <;> norm_num [x,y,he]; ring
    linarith [abs_le.mp (hb x i),abs_le.mp (hb y i)]
  have hs := sum_le_sum (s := univ) fun i _ => row i
  rw [sum_const,card_univ,nsmul_eq_mul,sum_comm] at hs
  unfold proj
  linarith

variable [DecidableEq I]

theorem affineLower [Nonempty I] (hh : Had H) {P : (I → Bool) → Measure (I → ℝ)}
    {ε δ : ℝ} (priv : ProbApproxDP P cubeEdge ε δ) (he : ε ≤ 1) (hd : δ ≤ 1/10)
    (hi : ∀ x i, MemLp (fun z => z i) 2 (P x))
    (ha : ∀ x i, (∫ z, z i ∂P x) = a i + hard B x i)
    (hr : 0 ≤ R) (risk : ∀ x i, (∫ z, (z i - hard H x i)^2 ∂P x) ≤ R^2) :
    (Fintype.card I:ℝ) ≤ (2 + Real.sqrt (96*Fintype.card I*(ε^2+δ)))*R := by
  have hp := priv.1
  let N := (Fintype.card I:ℝ)
  let M := (Fintype.card (I → Bool):ℝ)
  let w := fun x j => variance (proj (H j)) (P x)
  let c := 48*(ε^2+δ)
  let d := fun j => proj (H j) (B j)
  have hc : 0 ≤ c := by have := priv.2.2.1; unfold c; positivity
  have hM : 0 < M := by unfold M; positivity
  have hn : 0 < N := by unfold N; positivity
  have hm (x : I → Bool) (j : I) : MemLp (proj (H j)) 2 (P x) :=
    memLp_finsetSum _ (fun i _ => (hi x i).const_mul (H j i))
  have edge (j : I) (x : I → Bool) : d j ^ 2 ≤ c*(w x j + w (toggle j x) j) := by
    let y := toggle j x
    have hh' := MeanGap.varianceGap priv.2.1 he priv.2.2.1 hd
      (priv.2.2.2 x y ⟨j,rfl⟩) (priv.2.2.2 y x ⟨j,toggle_twice _ _⟩)
      (by unfold proj; fun_prop) (hm x j) (hm y j)
    have heq (u : I → Bool) : (∫ z, proj (H j) z ∂P u) = ∑ i, H j i * (a i + hard B u i) := by
      unfold proj
      rw [integral_finsetSum _ (fun i _ => ((hi u i).integrable one_le_two).const_mul _)]
      simp_rw [integral_const_mul,ha]
    rw [heq,heq,← sum_sub_distrib] at hh'
    have key : (∑ i, (H j i * (a i + hard B x i) - H j i * (a i + hard B y i))) =
        (if x j then 1 else -1 : ℝ)*d j := by
      unfold d proj y
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_sub,add_sub_add_left_eq_sub,hard_diff]
      ring
    rw [key,mul_pow] at hh'
    split at hh' <;> norm_num at hh' <;> exact hh'
  have col (j : I) : M*d j ^ 2 ≤ 2*c * ∑ x, w x j := by
    let e : Equiv.Perm (I → Bool) := ⟨toggle j, toggle j, toggle_twice j, toggle_twice j⟩
    have h := sum_le_sum (s := univ) fun x _ => edge j x
    have heq : (∑ x, w (toggle j x) j) = ∑ x, w x j := Equiv.sum_comp e (fun x => w x j)
    rw [sum_const,card_univ,nsmul_eq_mul,← mul_sum,sum_add_distrib,heq] at h
    unfold M
    linarith
  have hs := sum_le_sum (s := univ) fun j _ => col j
  rw [← mul_sum,← mul_sum,sum_comm (f := fun j x => w x j)] at hs
  have ht := sum_le_sum (s := univ) fun x _ => traceBound hh (P x) (hard H x) (hi x) (risk x)
  rw [sum_const,card_univ,nsmul_eq_mul] at ht
  change (∑ x, ∑ j, w x j) ≤ M*(N^2*R^2) at ht
  have hu : ∑ j, d j ^ 2 ≤ 2*c*(N^2*R^2) := by
    apply le_of_mul_le_mul_left _ hM
    exact (hs.trans (mul_le_mul_of_nonneg_left ht (by positivity))).trans (by ring_nf; exact le_rfl)
  have hb : N^2-2*N*R ≤ ∑ j, d j := by
    refine biasTrace (B := B) (a := a) hh ?_
    intro x i
    have h := risk x i
    rw [mse _ _ (hi x i),ha] at h
    apply le_of_sq_le_sq _ hr
    rw [sq_abs]
    linarith [variance_nonneg (fun z => z i) (P x)]
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun _ : I => (1:ℝ)) d
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at cs
  have hd0 := priv.2.2.1
  have hu' : (∑ j, d j) ≤ N*Real.sqrt (96*N*(ε^2+δ))*R := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
    change (∑ j, d j)^2 ≤ N * ∑ j, d j^2 at cs
    exact (cs.trans (mul_le_mul_of_nonneg_left hu hn.le)).trans
      (by unfold c; ring_nf; exact le_rfl)
  change N ≤ (2 + Real.sqrt (96*N*(ε^2+δ)))*R
  apply le_of_mul_le_mul_left _ hn
  linarith

end AffineMean

namespace Amplify

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

omit [Fintype J] in
lemma dupChain {k : ℕ} {x y : J → Bool} (h : AdjChain cubeEdge k x y) :
    AdjChain cubeEdge (k+k) (Sum.elim x x) (Sum.elim y y) := by
  have left (a : J → Bool) : AdjChain cubeEdge k (Sum.elim x a) (Sum.elim y a) := by
    induction h with
    | refl => exact .refl _
    | @step k x y z h _ ih =>
      obtain ⟨j,rfl⟩ := h
      refine .step ⟨Sum.inl j,?_⟩ ih
      funext i
      cases i <;> simp [toggle]
  have right (a : J → Bool) : AdjChain cubeEdge k (Sum.elim a x) (Sum.elim a y) := by
    clear left
    induction h with
    | refl => exact .refl _
    | @step k x y z h _ ih =>
      obtain ⟨j,rfl⟩ := h
      refine .step ⟨Sum.inr j,?_⟩ ih
      funext i
      cases i <;> simp [toggle]
  exact (left x).trans (right y)

lemma amplify {H : I → I → ℝ} (hh : Had H) (q : ℕ) :
    ∃ (K : Type) (_ : Fintype K) (_ : DecidableEq K) (G : K → K → ℝ)
      (enc : (I → Bool) → K → Bool) (out : I → K),
      Had G ∧ Fintype.card K = Fintype.card I * 2^q ∧
      (∀ x y, cubeEdge x y → AdjChain cubeEdge (2^q) (enc x) (enc y)) ∧
      ∀ x i, hard G (enc x) (out i) = (2:ℝ)^q * hard H x i := by
  induction q with
  | zero =>
    exact ⟨I,_,_,H,id,id,hh,by simp,fun _ _ h => .single h,by simp⟩
  | succ q ih =>
    obtain ⟨K,f,d,G,e,o,hg,hc,he,ho⟩ := ih
    refine ⟨K ⊕ K,inferInstance,inferInstance,doubleH G,fun x => Sum.elim (e x) (e x),fun i => Sum.inl (o i),
      hg.double,?_,?_,?_⟩
    · rw [Fintype.card_sum,hc,pow_succ]; ring
    · intro x y h
      rw [pow_succ,Nat.mul_two]
      exact dupChain (he x y h)
    · intro x i
      have h : hard (doubleH G) (Sum.elim (e x) (e x)) (.inl (o i)) =
          hard G (e x) (o i) + hard G (e x) (o i) := by
        simp [hard,Fintype.sum_sum_type,doubleH]
        rfl
      rw [h,ho,pow_succ]
      ring

def groupDelta (k : ℕ) (ε δ : ℝ) :=
  (∑ j ∈ range k, Real.exp ((j:ℝ)*ε))*δ

theorem repeatedLower [Nonempty I] {H : I → I → ℝ} (hh : Had H)
    (G : J → J → ℝ)
    (enc : (I → Bool) → J → Bool) (out : I → J) {k : ℕ}
    (chain : ∀ x y, cubeEdge x y → AdjChain cubeEdge k (enc x) (enc y))
    (scale : ∀ x i, hard G (enc x) (out i) = (k:ℝ)*hard H x i)
    {P : (J → Bool) → Measure (J → ℝ)} {ε δ R : ℝ}
    (priv : ProbApproxDP P cubeEdge ε δ)
    (hi : ∀ x i, MemLp (fun z => z i) 2 (P x))
    (risk : ∀ x i, (∫ z, (z i - hard G x i)^2 ∂P x) ≤ R^2) :
    max (overlap (k*ε) (groupDelta k ε δ)) 0 * Fintype.card I * (k:ℝ)^2 ≤ 4*R^2 := by
  let N := (Fintype.card I : ℝ)
  let c := max (overlap (k*ε) (groupDelta k ε δ)) 0
  let f := fun j (z : J → ℝ) => proj (H j) (fun i => z (out i))
  let a := fun x j => proj (H j) (fun i => hard G (enc x) (out i))
  let w := fun x j => ∫ z, (f j z - a x j)^2 ∂P (enc x)
  have hp := priv.1
  have hd : 0 ≤ groupDelta k ε δ := mul_nonneg (sum_nonneg fun _ _ => (Real.exp_pos _).le) priv.2.2.1
  have dp := priv.2.2.2.group_privacy priv.2.2.1 k
  have hm (x : I → Bool) (j : I) : Integrable (fun z => (f j z - a x j)^2) (P (enc x)) := by
    have hu : MemLp (f j) 2 (P (enc x)) :=
      memLp_finsetSum _ (fun i _ => (hi _ (out i)).const_mul (H j i))
    have hv : MemLp (fun z => f j z - a x j) 2 (P (enc x)) := hu.sub (memLp_const _)
    exact hv.integrable_sq
  have edge (j : I) (x : I → Bool) : c*((k:ℝ)^2*N^2) ≤ 2*(w x j + w (toggle j x) j) := by
    let y := toggle j x
    have h := pairPSD (β := 0) hd (dp _ _ (chain x y ⟨j,rfl⟩))
      (dp _ _ (chain y x ⟨j,toggle_twice _ _⟩)) MeasurableSet.univ MeasurableSet.univ
      (by simp) (by simp) (f j) (a x j) (a y j) (by simpa using hm x j) (by simpa using hm y j)
    have he (u : I → Bool) : a u j = k * proj (H j) (hard H u) := by
      unfold a proj
      simp_rw [scale,mul_left_comm (H j _) (k:ℝ),← mul_sum]
    rw [show (a x j - a y j)^2 = (k:ℝ)^2*N^2 by
      rw [he,he,← mul_sub,mul_pow,show y = toggle j x from rfl,projected_flip hh]] at h
    simpa only [moment,Measure.restrict_univ,mul_zero,sub_zero] using h
  have row (x : I → Bool) : ∑ j, w x j ≤ N^2*R^2 := by
    have he (z : J → ℝ) : ∑ j, (f j z - a x j)^2 =
        N * ∑ i, (z (out i) - hard G (enc x) (out i))^2 := by
      simpa [f,a,N,proj,mul_sub,sum_sub_distrib] using
        hh.2 (fun i => z (out i) - hard G (enc x) (out i))
    have hu (i : I) : Integrable (fun z => (z (out i) - hard G (enc x) (out i))^2) (P (enc x)) := by
      have hv : MemLp (fun z => z (out i) - hard G (enc x) (out i)) 2 (P (enc x)) :=
        (hi _ _).sub (memLp_const _)
      exact hv.integrable_sq
    unfold w
    rw [← integral_finsetSum _ (fun j _ => hm x j)]
    simp_rw [he]
    rw [integral_const_mul,integral_finsetSum _ (fun i _ => hu i)]
    refine (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) (fun i _ => risk (enc x) (out i)))
      (Nat.cast_nonneg _)).trans ?_
    simp [N,sq,mul_assoc]
  let M := (Fintype.card (I → Bool) : ℝ)
  have col (j : I) : M*(c*((k:ℝ)^2*N^2)) ≤ 4 * ∑ x, w x j := by
    let e : Equiv.Perm (I → Bool) := ⟨toggle j, toggle j, toggle_twice j, toggle_twice j⟩
    have h := sum_le_sum (s := univ) (fun x _ => edge j x)
    have he : (∑ x, w (toggle j x) j) = ∑ x, w x j := Equiv.sum_comp e (fun x => w x j)
    rw [sum_const,card_univ,nsmul_eq_mul,← mul_sum,sum_add_distrib,he] at h
    unfold M
    linarith
  have ht := sum_le_sum (s := univ) fun j _ => col j
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_sum,sum_comm] at ht
  have hu := sum_le_sum (s := univ) fun x _ => row x
  rw [sum_const,card_univ,nsmul_eq_mul] at hu
  change N*(M*(c*((k:ℝ)^2*N^2))) ≤ _ at ht
  change _ ≤ M*(N^2*R^2) at hu
  change c*N*(k:ℝ)^2 ≤ _
  apply le_of_mul_le_mul_left _ (show 0 < M*N^2 by unfold M N; positivity)
  linarith

/-- For n = 2^p · k and k = 2^q the squared row-risk lower bound
is n k times the group overlap divided by four. -/
theorem sylvesterRisk (p q : ℕ) :
    ∃ (K : Type) (_ : Fintype K) (_ : DecidableEq K) (G : K → K → ℝ),
      Had G ∧ Fintype.card K = 2^(p+q) ∧
      ∀ (P : (K → Bool) → Measure (K → ℝ)) (ε δ R : ℝ),
      ProbApproxDP P cubeEdge ε δ →
      (∀ x i, MemLp (fun z => z i) 2 (P x)) →
      (∀ x i, (∫ z, (z i - hard G x i)^2 ∂P x) ≤ R^2) →
      max (overlap ((2:ℝ)^q*ε) (groupDelta (2^q) ε δ)) 0 *
        Fintype.card K * (2:ℝ)^q ≤ 4*R^2 := by
  classical
  obtain ⟨A,f,H,ha,hh⟩ := sylvester p
  have hn : Nonempty A := Fintype.card_pos_iff.mp (by rw [ha]; positivity)
  obtain ⟨K,g,d,G,e,o,hg,hc,he,ho⟩ := amplify hh q
  refine ⟨K,g,d,G,hg,by rw [hc,ha,pow_add],?_⟩
  intro P ε δ R priv hi risk
  have hu := repeatedLower hh G e o he (by push_cast; exact ho) priv hi risk
  rw [hc]
  push_cast at hu ⊢
  exact le_trans (by ring_nf; exact le_rfl) hu

end Amplify

namespace FiniteRisk
open scoped Classical

variable {X Y : Type} [Fintype X] [Fintype Y] {m : ℕ}

theorem budgetIff (p q : Y → ℝ) (a δ : ℝ) :
    (∀ S, mass p S ≤ a*mass q S + δ) ↔
      (∑ y, max (p y - a*q y) 0) ≤ δ := by
  constructor
  · intro h
    let S := univ.filter fun y => 0 ≤ p y - a*q y
    specialize h ↑S
    unfold mass at h
    simp at h
    have e : ∑ y, max (p y-a*q y) 0 = ∑ y ∈ S, (p y-a*q y) := by
      unfold S
      rw [sum_filter]
      refine sum_congr rfl fun y _ => ?_
      split
      next h => exact max_eq_left h
      next h => exact max_eq_right (le_of_not_ge h)
    rw [e,sum_sub_distrib,← mul_sum]
    linarith
  · intro h S
    unfold mass
    rw [← sub_le_iff_le_add',mul_sum,← sum_sub_distrib]
    refine le_trans (sum_le_sum fun y _ => le_max_left _ (0:ℝ)) ?_
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => le_max_right _ _)).trans h

/-- A single nonnegative budget per directed edge and leaf suffices. -/
theorem budgetCriterion {U : Fin m → X → X → Prop} {E : X → X → Prop}
    {f : X → Fin m → ℝ} {ε δ β r : ℝ} :
    Feasible U E f ε δ β r ↔
    0 ≤ ε ∧ 0 ≤ δ ∧ ∃ (p : X → Leaf X m → ℝ) (b : X → X → Leaf X m → ℝ),
      (∀ x y, 0 ≤ p x y) ∧ (∀ x, mass (p x) Set.univ = 1) ∧
      (∀ x, 1-β ≤ mass (p x) (survives f r x)) ∧
      (∀ x y, E x y → (∀ l, 0 ≤ b x y l ∧ p x l - Real.exp ε * p y l ≤ b x y l) ∧
        ∑ l, b x y l ≤ δ) ∧
      (∀ i x y, U i x y → ∀ S : Set (Leaf X m),
        (∀ a b : Leaf X m, (∀ j, j ≤ i → a j = b j) → (a ∈ S ↔ b ∈ S)) →
        mass (p x) S = mass (p y) S) := by
  rw [finiteCriterion]
  constructor
  · rintro ⟨he,hd,p,hp,hn,ha,hb,hc⟩
    exact ⟨he,hd,p,fun x y l => max (p x l - Real.exp ε*p y l) 0,hp,hn,ha,
      fun x y h => ⟨fun _ => ⟨le_max_right _ _,le_max_left _ _⟩,
        (budgetIff _ _ _ _).mp (hb x y h)⟩,hc⟩
  · rintro ⟨he,hd,p,b,hp,hn,ha,hb,hc⟩
    refine ⟨he,hd,p,hp,hn,ha,fun x y h => (budgetIff _ _ _ _).mpr ?_,hc⟩
    exact (sum_le_sum fun l _ =>
      max_le ((hb x y h).1 l).2 ((hb x y h).1 l).1).trans (hb x y h).2

omit [Fintype X] in
lemma nearest (f : X → ℝ) (s : Finset X) (hs : s.Nonempty) :
    ∃ g : ℝ → ℝ, Measurable g ∧ (∀ y, ∃ i ∈ s, g y = f i) ∧
      ∀ y i, i ∈ s → |y - g y| ≤ |y - f i| := by
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert j s hj ih =>
    by_cases h : s.Nonempty
    · obtain ⟨g,hm,hr,ho⟩ := ih h
      let S := {y : ℝ | |y-f j| ≤ |y-g y|}
      have hS : MeasurableSet S := measurableSet_le
        (continuous_id.sub continuous_const).abs.measurable (continuous_abs.measurable.comp (measurable_id.sub hm))
      refine ⟨S.piecewise (fun _ => f j) g,measurable_const.piecewise hS hm,?_,?_⟩
      · intro y
        by_cases hy : y ∈ S
        · exact ⟨j,mem_insert_self _ _,Set.piecewise_eq_of_mem _ _ _ hy⟩
        obtain ⟨i,hi,he⟩ := hr y
        exact ⟨i,mem_insert_of_mem hi,by simpa [hy] using he⟩
      · intro y i hi
        by_cases hy : y ∈ S
        · rw [Set.piecewise_eq_of_mem _ _ _ hy]
          rcases mem_insert.mp hi with rfl|hi
          · exact le_rfl
          · exact le_trans hy (ho y i hi)
        rw [Set.piecewise_eq_of_notMem _ _ _ hy]
        rcases mem_insert.mp hi with rfl|hi
        · exact le_of_not_ge hy
        · exact ho y i hi
    · rw [not_nonempty_iff_eq_empty.mp h]
      exact ⟨fun _ => f j,measurable_const,by simp,by simp⟩

theorem representativeRounding [Nonempty X] {U : Fin m → X → X → Prop} {E : X → X → Prop}
    (f : X → Fin m → ℝ) {ε δ : ℝ} {P : X → Measure (Fin m → ℝ)}
    (hp : ProbApproxDP P E ε δ) (ho : Online U P) :
    ∃ g : (Fin m → ℝ) → Fin m → ℝ, Measurable g ∧
      Online U (fun x => (P x).map g) ∧ ProbApproxDP (fun x => (P x).map g) E ε δ ∧
      (∀ y i, ∃ x, g y i = f x i) ∧ (∀ x y i, |g y i - f x i| ≤ 2*|y i - f x i|) ∧
      ∀ x, (∫⁻ y, ENNReal.ofReal (‖y - f x‖^2) ∂(P x).map g) ≤
        4 * ∫⁻ y, ENNReal.ofReal (‖y - f x‖^2) ∂P x := by
  choose h hm hr hb using fun i => nearest (fun x => f x i) univ univ_nonempty
  let g := fun y : Fin m → ℝ => fun i => h i (y i)
  have hg : Measurable g := Measurable.of_eval fun i => (hm i).comp (measurable_pi_apply i)
  have he (x : X) (y : Fin m → ℝ) (i : Fin m) : |g y i - f x i| ≤ 2*|y i - f x i| := by
    refine (abs_sub_le _ (y i) _).trans ?_
    rw [abs_sub_comm (g y i)]
    unfold g
    linarith [hb i (y i) x (mem_univ _)]
  refine ⟨g,hg,ho.transform h hm,privateMap hp hg,fun y i => ?_,he,fun x => ?_⟩
  · obtain ⟨j,_,hj⟩ := hr i (y i)
    exact ⟨j,hj⟩
  · have hm' : Measurable (fun y => ENNReal.ofReal (‖y - f x‖^2)) := by fun_prop
    rw [lintegral_map hm' hg,← lintegral_const_mul _ hm']
    refine lintegral_mono fun y => ?_
    have hl : ‖g y - f x‖ ≤ 2*‖y - f x‖ := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      rw [Pi.sub_apply,Real.norm_eq_abs]
      refine (he x y i).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (y - f x) i
    have hs := pow_le_pow_left₀ (norm_nonneg _) hl 2
    rw [mul_pow] at hs
    rw [show (2:ℝ)^2 = 4 by norm_num] at hs
    simpa [ENNReal.ofReal_mul] using ENNReal.ofReal_le_ofReal hs

end FiniteRisk

end DPTheory.CausalDiscrepancy
end

#print axioms DPTheory.CausalDiscrepancy.rankOne_budget
#print axioms DPTheory.CausalDiscrepancy.P4_certificate
#print axioms DPTheory.CausalDiscrepancy.P2_certificate
#print axioms DPTheory.CausalDiscrepancy.dualTest
#print axioms DPTheory.CausalDiscrepancy.onesTest
#print axioms DPTheory.CausalDiscrepancy.triangularPair
#print axioms DPTheory.CausalDiscrepancy.P4_causal
#print axioms DPTheory.CausalDiscrepancy.P2_causal
#print axioms DPTheory.CausalDiscrepancy.Online.transform
#print axioms DPTheory.CausalDiscrepancy.privateMap
#print axioms DPTheory.CausalDiscrepancy.success_measurable
#print axioms DPTheory.CausalDiscrepancy.label_measurable
#print axioms DPTheory.CausalDiscrepancy.reconstruction
#print axioms DPTheory.CausalDiscrepancy.affineBarrier
#print axioms DPTheory.CausalDiscrepancy.temporalDrift
#print axioms DPTheory.CausalDiscrepancy.timeBarrier
#print axioms DPTheory.CausalDiscrepancy.fourthRoot
#print axioms DPTheory.CausalDiscrepancy.overlapMass
#print axioms DPTheory.CausalDiscrepancy.pairPSD
#print axioms DPTheory.CausalDiscrepancy.commonCovariance
#print axioms DPTheory.CausalDiscrepancy.Had.double
#print axioms DPTheory.CausalDiscrepancy.sylvester
#print axioms DPTheory.CausalDiscrepancy.hadMoments
#print axioms DPTheory.CausalDiscrepancy.cubeLower
#print axioms DPTheory.CausalDiscrepancy.sameDirections
#print axioms DPTheory.CausalDiscrepancy.headerUpper
#print axioms DPTheory.CausalDiscrepancy.checkpointLower
#print axioms DPTheory.CausalDiscrepancy.recover_exact
#print axioms DPTheory.CausalDiscrepancy.checkpointPrivacy
#print axioms DPTheory.CausalDiscrepancy.strictGaps
#print axioms DPTheory.CausalDiscrepancy.separation1024
#print axioms DPTheory.CausalDiscrepancy.zeroFails
#print axioms DPTheory.CausalDiscrepancy.identityFails
#print axioms DPTheory.CausalDiscrepancy.futureFails
#print axioms DPTheory.CausalDiscrepancy.sublinearWitness
#print axioms DPTheory.CausalDiscrepancy.noConstant
#print axioms DPTheory.CausalDiscrepancy.treeWitness
#print axioms DPTheory.CausalDiscrepancy.finiteCriterion
#print axioms DPTheory.CausalDiscrepancy.concreteLP
#print axioms DPTheory.CausalDiscrepancy.shrink
#print axioms DPTheory.CausalDiscrepancy.candidateRadius
#print axioms DPTheory.CausalDiscrepancy.affineWitness
#print axioms DPTheory.CausalDiscrepancy.overlapWitness
#print axioms DPTheory.CausalDiscrepancy.dualCausal
#print axioms DPTheory.CausalDiscrepancy.ellipsoid
#print axioms DPTheory.CausalDiscrepancy.causalFeasible
#print axioms DPTheory.CausalDiscrepancy.programGap
#print axioms DPTheory.CausalDiscrepancy.P4_strict
#print axioms DPTheory.CausalDiscrepancy.P2_strict
#print axioms DPTheory.CausalDiscrepancy.exactMinimax
#print axioms DPTheory.CausalDiscrepancy.commonMoments
#print axioms DPTheory.CausalDiscrepancy.horizon
#print axioms DPTheory.CausalDiscrepancy.strictSchedule
#print axioms DPTheory.CausalDiscrepancy.singleEdit
#print axioms DPTheory.CausalDiscrepancy.secantLower
#print axioms DPTheory.CausalDiscrepancy.turnstileLower
#print axioms DPTheory.CausalDiscrepancy.turnstileWitness
#print axioms DPTheory.CausalDiscrepancy.minimumWitness
#print axioms DPTheory.CausalDiscrepancy.dualWitness
#print axioms DPTheory.CausalDiscrepancy.covarianceWitness
#print axioms DPTheory.CausalDiscrepancy.SecantTree.prefixRows
#print axioms DPTheory.CausalDiscrepancy.SecantTree.allSecantUpper
#print axioms DPTheory.CausalDiscrepancy.SecantTree.secantUpperWitness
#print axioms DPTheory.CausalDiscrepancy.Adaptive.likelihood
#print axioms DPTheory.CausalDiscrepancy.Adaptive.adaptiveGaussian
#print axioms DPTheory.CausalDiscrepancy.Adaptive.adaptiveApprox
#print axioms DPTheory.CausalDiscrepancy.Adaptive.adaptiveOnline
#print axioms DPTheory.CausalDiscrepancy.Adaptive.innovationLaw
#print axioms DPTheory.CausalDiscrepancy.Adaptive.adaptiveWitness
#print axioms DPTheory.CausalDiscrepancy.Shrinking.shrinkingPrivacy
#print axioms DPTheory.CausalDiscrepancy.Shrinking.shrinkingOnline
#print axioms DPTheory.CausalDiscrepancy.Shrinking.exactLoss
#print axioms DPTheory.CausalDiscrepancy.Shrinking.biasBound
#print axioms DPTheory.CausalDiscrepancy.Shrinking.shrinkingUpper
#print axioms DPTheory.CausalDiscrepancy.Shrinking.shrinkingWitness
#print axioms DPTheory.CausalDiscrepancy.Peeling.peelZCDP
#print axioms DPTheory.CausalDiscrepancy.Peeling.peelTail
#print axioms DPTheory.CausalDiscrepancy.Peeling.nonlinearPeeling
#print axioms DPTheory.CausalDiscrepancy.Peeling.peelingWitness
#print axioms DPTheory.CausalDiscrepancy.Shrinking.weightedUpper
#print axioms DPTheory.CausalDiscrepancy.Peeling.peelingRisk
#print axioms DPTheory.CausalDiscrepancy.Decision.exactIff
#print axioms DPTheory.CausalDiscrepancy.Decision.undecidable
#print axioms DPTheory.CausalDiscrepancy.SecantTree.explicitFactors
#print axioms DPTheory.CausalDiscrepancy.SecantTree.fourthRootUpper
#print axioms DPTheory.CausalDiscrepancy.SecantTree.prefixCovariance
#print axioms DPTheory.CausalDiscrepancy.SecantTree.secantPSD
#print axioms DPTheory.CausalDiscrepancy.Calibration.zeroEpsilon
#print axioms DPTheory.CausalDiscrepancy.Calibration.adaptiveTV
#print axioms DPTheory.CausalDiscrepancy.Correlated.displacement
#print axioms DPTheory.CausalDiscrepancy.Correlated.correlatedOnline
#print axioms DPTheory.CausalDiscrepancy.Correlated.correlatedGaussian
#print axioms DPTheory.CausalDiscrepancy.Controls.feedbackBudgetTight
#print axioms DPTheory.CausalDiscrepancy.Controls.secantNonzero
#print axioms DPTheory.CausalDiscrepancy.Controls.noPublicPeeling
#print axioms DPTheory.CausalDiscrepancy.MeanGap.secondMomentGap
#print axioms DPTheory.CausalDiscrepancy.MeanGap.varianceGap
#print axioms DPTheory.CausalDiscrepancy.AffineMean.affineLower
#print axioms DPTheory.CausalDiscrepancy.Amplify.amplify
#print axioms DPTheory.CausalDiscrepancy.Amplify.repeatedLower
#print axioms DPTheory.CausalDiscrepancy.Amplify.sylvesterRisk
#print axioms DPTheory.CausalDiscrepancy.FiniteRisk.budgetIff
#print axioms DPTheory.CausalDiscrepancy.FiniteRisk.budgetCriterion
#print axioms DPTheory.CausalDiscrepancy.FiniteRisk.representativeRounding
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
  logInfo m!"CausalDiscrepancy automated axiom gate PASSED: {checked} declarations axiom-checked ({unsafeExempted} compiler-generated ctorIdx._impl unsafe {unsafeNoun} and {partialExempted} compiler-generated _unsafe_rec partial {partialNoun} verified and still axiom-checked); 0 custom axioms, 0 opaque declarations, 0 user partial definitions, 0 user unsafe/extern/implemented_by; all axioms ⊆ \{propext, Classical.choice, Quot.sound}."
