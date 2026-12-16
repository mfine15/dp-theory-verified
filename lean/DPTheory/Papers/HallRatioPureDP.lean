module

public import DPTheory
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import DPTheory.Papers.Paper05_ProperPureDP
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.MeasuredSets
meta import Lean.Util.CollectAxioms

/-!
# Unweighted Hall ratios and pure private learning

This file formalizes the main Hall characterization, saturation cutoff,
proper floor and tradeoff theorems of the companion paper. The statements
quantify over the specified models and parameters. The proofs use no
assumed mathematical results outside the imported Lean libraries.

## Conventions

* `HallLE C t` is the upper cut H(C) ≤ t. It includes the unit term for
  nontrivial classes. `HallWitness` indexes labelings by distinct supports,
  and `compatible_iff` identifies independence with common extension.
  `Guarantee C m d` means that every finite weighted game admits an
  extension of weight at least d times its total weight, i.e. 1/Wₘ ≥ d.
  `Saturates` and `CDexact` use this characterization.
* `Learns` and `ListCover` use accuracy and failure 1/4. `PACAt` and
  `ListAt` allow varying parameters. Replacement privacy is probability
  guarded on all datasets, including unrealizable ones. Output laws live
  on the subtype of allowed Boolean hypotheses with the cylinder σ-algebra.
  `samples` and `PRDim` require existence so undefined minima are excluded.
  PRDim uses binary logarithms. Lean's `Real.log` is the natural logarithm.
* Tests are expressed with Paper05.FinDist. `countable_learner_at` and
  `countable_list_at` prove the same failure bounds for every nonnegative
  mass function of sum one, using the full i.i.d. product weights for
  samples. `countable_learner` and `countable_list` specialize to 1/4.
  `countable_prior` gives the same extension for fractional covers.

## Main results

* `exact_weight_removal` and `restriction_weight_removal` give the paper's
  width 2m, support union of size n and exactly ⌈4n·2^(m/2)⌉ members for
  m ≥ 4, n ≥ 16m. The proof uses exponential reweighting and fresh
  supports. `finite_hall_prior` gives a second choice of parameters useful
  for Gibbs sampling. `capped_equivalence` handles both Hall conventions.
* `hall_characterization` packages both directions of `hall_equivalence`
  for all nonempty classes on discrete domains, including singletons.
  Given H ≤ B, PRDim ≤ 128000 B, ε n ≤ 12800 B
  for 0 < ε ≤ 1 and public-coin cost ≤ 386 B bits. Reverse factors are
  1024, 1024 and 2048. `finite_hall_equivalence` improves the first
  factor to 384, and `finite_hall_communication` uses finite uniform seeds.
  The arbitrary-domain results use compactness, clopen tests and extension
  of privacy from cylinders. `fixed_accuracy_equivalence` and
  `fixed_communication_equivalence` choose universal comparison constants
  for any fixed error and failure parameters in (0,1/2).
* `universal_cd_two_collapse` assumes only nonsaturation at width three.
  It proves Wₘ ≤ 2(14m)³, a 15-bit public-coin protocol and constant
  improper list and normalized sample costs. The proof combines cycles,
  column compression, peeling and hashing.
* `moment_cd_three`, `prime_profile`, `cd_three_profile_sup`,
  `amsy_uniform_polynomial_false`, `moment_explosion` and `moment_rates`
  prove the opposite behavior on moment-curve lines over prime fields.
  They give exact dimension three, the sharp uniform supremum 2^m and
  logarithmic costs in q. `cd_three_unbounded` exhibits one prime
  exceeding any cost bound simultaneously for all privacy levels.
  `sharp_profile` proves the uniform optimum over arbitrary domains.
  `moment_proper_list` and `moment_proper_samples`
  give 3q³/4 ≤ K and 3q³/4 ≤ exp(nε). The argument uses a signed
  perturbation and commuting averaging projections.
* `proper_optimum`, `effective_columns` and `optimal_proper_floor` give
  attainment, ln n_X ≤ 720 M/(1−2α)² and the second-order floor
  ln M ≥ ln L − ln(1 + ln L) − O_α(1) with L = ln |C|.
  `iterative_rounding` uses discrete sampling, relative label costs and
  a telescoping bound. `proper_cover_finite` and `proper_iff_finite_at`
  give the finiteness conclusions.
* `necessary_tradeoff` combines `necessary_list_tradeoff` and
  `necessary_sample_tradeoff` with existence of all four minima.
  `matching_realization` constructs exactly N rows for
  every 1 ≤ i ≤ p ≤ log₂ N. One class realizes both target orders for
  lists and samples simultaneously for every 0 < ε ≤ 1. `Tracks` uses
  one explicit universal factor. The construction uses a low-agreement
  code, a cube, isolated points and padding.
* The audit examples include `cube_two_full_audit`, `prime_257_audit`,
  `tagged_costs`, `cd_three_separation` and `cd_three_sample_separation`.
  `moment_hash_list` and `moment_list_separation` compare the list sizes
  on these lines. `prime_257_list_separation` gives at most 4112 entries
  improperly and at least 12730945 properly on the same exploding family.
  `zero_rejected`, `deterministic_rejected` and `independent_rejected`
  test degenerate mechanisms.

The alternative proofs do not formalize the paper's Gaussian process or
its numerical constant, the Fourier calculation, or the probabilistic
padding argument itself. Secondary material outside this file includes
the general girth-eight lemma beyond the instances used here, remaining
benchmark calculations, rational lines, finite integer grids and interactive
communication. The AMSY refutation concerns a uniform polynomial across
classes. A class-dependent multiplier is a separate question.
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset Real
open scoped ENNReal
namespace DPTheory.HallRatio
open Paper05

variable {X : Type} [DecidableEq X]

/-- Success is averaged over the i.i.d. labeled sample, for every target and law. -/
def Learns [MeasurableSpace X] (C H : Set (X → Bool)) (n : ℕ) (ε : ℝ)
    (A : (Fin n → X × Bool) → Measure ↥H) : Prop :=
  ProbPureDP A HammingAdj ε ∧
  ∀ c ∈ C, ∀ D : FinDist X, ENNReal.ofReal (3/4) ≤
    ∫⁻ S, A S (errorBall H D c (1/4)) ∂sampleMeasure D c n

/-- The parameterized PAC test uses the same privacy and sampling model. -/
def PACAt [MeasurableSpace X] (C H : Set (X → Bool)) (n : ℕ) (ε α β : ℝ)
    (A : (Fin n → X × Bool) → Measure ↥H) : Prop :=
  ProbPureDP A HammingAdj ε ∧
  ∀ c ∈ C, ∀ D : FinDist X, ENNReal.ofReal (1-β) ≤
    ∫⁻ S, A S (errorBall H D c α) ∂sampleMeasure D c n

def ListAt (C H : Set (X → Bool)) (K : ℕ) (α β : ℝ) (ν : Measure (Fin K → ↥H)) : Prop :=
  0 < K ∧ IsProbabilityMeasure ν ∧
  ∀ c ∈ C, ∀ D : FinDist X, ENNReal.ofReal (1-β) ≤
    ν (⋃ i : Fin K, (fun L : Fin K → ↥H => L i) ⁻¹' errorBall H D c α)

theorem learns_iff [MeasurableSpace X] {C H : Set (X → Bool)} {n : ℕ} {ε : ℝ}
    {A : (Fin n → X × Bool) → Measure ↥H} :
    Learns C H n ε A ↔ 0 ≤ ε ∧ IsPureDPPACLearner C H n ε (1/4) (1/4) A := by
  unfold Learns ProbPureDP IsPureDPPACLearner
  norm_num
  tauto

theorem proper_iff_finite [MeasurableSpace X] [DiscreteMeasurableSpace X]
    {C : Set (X → Bool)} (hc : C.Nonempty) {ε : ℝ} (he : 0 < ε) :
    (∃ n A, Learns C C n ε A) ↔ C.Finite := by
  simp only [learns_iff, he.le, true_and]
  exact infinite_class_dichotomy C hc he (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem proper_upper [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (C : Finset (X → Bool)) (hc : C.Nonempty) {ε : ℝ} (he : 0 < ε) :
    ∃ A, Learns (C : Set (X → Bool)) (C : Set (X → Bool)) ⌈log (C.card / (1/4 : ℝ)) / ((1/4) * (1 - exp (-(ε/2))))⌉₊ ε A := by
  simp only [learns_iff, he.le, true_and]
  exact finite_admits_proper_pureDP C hc he (by norm_num) (by norm_num)

/-- A family indexed by the supports themselves rules out all repeated supports. -/
def Fits (c h : X → Bool) (s : Finset X) : Prop := ∀ x ∈ s, h x = c x

instance (c h : X → Bool) (s : Finset X) : Decidable (Fits c h s) :=
  inferInstanceAs (Decidable (∀ x ∈ s, h x = c x))

def hits (F : Finset (Finset X)) (c : Finset X → X → Bool) (h : X → Bool) : ℝ :=
  ∑ s ∈ F, if Fits (c s) h s then (1:ℝ) else 0

def HallWitness (C : Set (X → Bool)) (r : ℕ) (F : Finset (Finset X))
    (c : Finset X → X → Bool) : Prop :=
  0 < r ∧ F.Nonempty ∧ (∀ s ∈ F, s.card = r ∧ c s ∈ C) ∧
    ∀ h, hits F c h ≤ exp (-(r:ℝ) * log 2 / 8) * F.card

theorem compatible_iff {F : Finset (Finset X)} {c : Finset X → X → Bool} :
    (∀ s ∈ F, ∀ t ∈ F, ∀ x ∈ s, x ∈ t → c s x = c t x) ↔
      ∃ h, ∀ s ∈ F, Fits (c s) h s := by
  classical
  constructor
  · intro a
    refine ⟨fun x => if e : ∃ t ∈ F, x ∈ t then c e.choose x else false, ?_⟩
    intro s hs x hx
    have e : ∃ t ∈ F, x ∈ t := ⟨s,hs,hx⟩
    simp only [dite_eq_left e]
    exact a _ e.choose_spec.1 s hs x e.choose_spec.2 hx
  · rintro ⟨h,hh⟩ s hs t ht x hx hy
    exact (hh s hs x hx).symm.trans (hh t ht x hy)

variable [Fintype X]

/-- Exact mass of a cylinder under independent, coordinate-dependent labels. -/
lemma cylinder (p : X → Bool → ℝ) (hp : ∀ x, ∑ b, p x b = 1)
    (s : Finset X) (c : X → Bool) :
    (∑ h : X → Bool, (∏ x, p x (h x)) * if Fits c h s then 1 else 0) =
      ∏ x ∈ s, p x (c x) := by
  let f := fun x b => if x ∈ s → b = c x then p x b else 0
  calc
    _ = ∑ h : X → Bool, ∏ x, f x (h x) := by
      refine sum_congr rfl fun h _ => ?_
      split_ifs with a
      · rw [mul_one]
        exact prod_congr rfl fun x _ => (ite_eq_left (a x)).symm
      · unfold Fits at a
        push Not at a
        obtain ⟨x,hx,hn⟩ := a
        rw [mul_zero]
        exact (prod_eq_zero (mem_univ x) (ite_eq_right (fun e => hn (e hx)))).symm
    _ = ∏ x, ∑ b, f x b := (Fintype.prod_sum f).symm
    _ = ∏ x ∈ s, p x (c x) := by
      rw [← prod_subset (subset_univ s) (f := fun x => ∑ b, f x b)
        (fun x _ hx => by simpa [f,hx] using hp x)]
      exact prod_congr rfl fun x hx => by simp [f,hx]

/-- If every test event has mass δ or more, one outcome serves at least a
δ fraction of the family. No independence between the events is needed. -/
lemma common_outcome {Y I : Type} [MeasurableSpace Y] [Nonempty Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] (F : Finset I) (E : I → Set Y)
    (hm : ∀ i, MeasurableSet (E i)) {δ : ℝ} (he : ∀ i ∈ F, ENNReal.ofReal δ ≤ μ (E i)) :
    ∃ y : Y, ∃ G : Finset I, G ⊆ F ∧ δ * F.card ≤ (G.card : ℝ) ∧ ∀ i ∈ G, y ∈ E i := by
  classical
  let G := fun y => F.filter (fun i => y ∈ E i)
  have hf : (Set.range G).Finite := (F.powerset.finite_toSet).subset (by
    rintro _ ⟨y,rfl⟩
    exact mem_powerset.mpr (filter_subset _ _))
  obtain ⟨v,hv,hmax⟩ := hf.toFinset.exists_max_image card (by simpa using Set.range_nonempty G)
  obtain ⟨y,rfl⟩ := hf.mem_toFinset.mp hv
  refine ⟨y,G y,filter_subset _ _,?_,fun i hi => (mem_filter.mp hi).2⟩
  let f := fun i => (E i).indicator (1 : Y → ℝ)
  have hi : ∀ i ∈ F, Integrable (f i) μ := fun i _ =>
    (integrable_const _).indicator (hm i)
  calc
    _ = ∑ _i ∈ F, δ := by simp [mul_comm]
    _ ≤ ∑ i ∈ F, ∫ z, f i z ∂μ := by
      refine sum_le_sum fun i hi' => ?_
      dsimp [f]
      rw [integral_indicator_one (hm i)]
      exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).mp (he i hi')
    _ = ∫ z, ∑ i ∈ F, f i z ∂μ := (integral_finsetSum F hi).symm
    _ ≤ ∫ _z, ((G y).card : ℝ) ∂μ := by
      refine integral_mono (integrable_finsetSum _ hi) (integrable_const _) fun z => ?_
      have h : (G z).card ≤ (G y).card := hmax _ (hf.mem_toFinset.mpr (Set.mem_range_self z))
      simpa [f, Set.indicator, ← sum_filter, G] using (show ((G z).card:ℝ) ≤ (G y).card by exact_mod_cast h)
    _ = _ := by simp


def odds (u : X → ℝ) (x : X) (b : Bool) : ℝ :=
  exp (if b then -u x else u x)

def update (u : X → ℝ) (h : X → Bool) (x : X) : ℝ :=
  u x + if h x then log 2 else -log 2

omit [DecidableEq X] [Fintype X] in
lemma odds_update (u : X → ℝ) (h : X → Bool) (x : X) (b : Bool) :
    odds (update u h) x b = odds u x b * (1/2 + 3/2 * if h x ≠ b then 1 else 0) := by
  cases b <;> cases e : h x <;>
    simp [odds,update,e,exp_add,exp_neg,exp_log] <;> ring

def potential (s : Finset X) (c : X → Bool) (u : X → ℝ) : ℝ :=
  ∑ x ∈ s, odds u x (c x)

def tilt (s : Finset X) (c : X → Bool) (u : X → ℝ) (hs : s.Nonempty) : FinDist X where
  supp := s
  weight x := if x ∈ s then odds u x (c x) / potential s c u else 0
  weight_nonneg x := by unfold potential odds; split <;> positivity
  weight_eq_zero_of_notMem x hx := ite_eq_right hx
  sum_weight := by
    have ht : 0 < potential s c u := sum_pos (fun _ _ => exp_pos _) hs
    simp only [sum_ite_mem, inter_self, ← sum_div]
    exact div_self ht.ne'

omit [Fintype X] in
lemma improves (s : Finset X) (c h : X → Bool) (u : X → ℝ) (hs : s.Nonempty)
    (ha : trueErr (tilt s c u hs) c h ≤ 1/4) :
    potential s c (update u h) ≤ (7/8) * potential s c u := by
  have ht : 0 < potential s c u := sum_pos (fun _ _ => exp_pos _) hs
  have a := mul_le_mul_of_nonneg_left ha ht.le
  unfold trueErr at a
  simp only [tilt, mul_sum] at a
  have e : (∑ x ∈ s, potential s c u * ((if x ∈ s then odds u x (c x) /
      potential s c u else 0) * if h x ≠ c x then 1 else 0)) =
      ∑ x ∈ s, odds u x (c x) * if h x ≠ c x then 1 else 0 := by
    refine sum_congr rfl fun x hx => ?_
    rw [ite_eq_left hx, ← mul_assoc, mul_div_cancel₀ _ ht.ne']
  rw [e] at a
  calc
    _ = (1/2) * potential s c u + 3/2 *
        ∑ x ∈ s, odds u x (c x) * if h x ≠ c x then 1 else 0 := by
      unfold potential
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [odds_update]
      ring
    _ ≤ _ := by linarith

omit [Fintype X] in
theorem boost {C H : Set (X → Bool)} {μ : Measure ↥H} {δ : ℝ}
    (hc : IsFracCover C H (1/4) δ μ) (hd : 0 ≤ δ)
    {F : Finset (Finset X)} {c : Finset X → X → Bool} {r : ℕ}
    (hw : HallWitness C r F c) (k : ℕ) :
    ∃ (G : Finset (Finset X)) (u : X → ℝ), G ⊆ F ∧ δ^k * F.card ≤ (G.card : ℝ) ∧
      ∀ s ∈ G, potential s (c s) u ≤ (7/8)^k * r := by
  classical
  induction k with
  | zero =>
    refine ⟨F,fun _ => 0,Subset.rfl,by simp,fun s hs => ?_⟩
    simp [potential,odds,(hw.2.2.1 s hs).1]
  | succ k ih =>
    obtain ⟨G,u,hg,hsize,hpot⟩ := ih
    have := hc.1
    have : Nonempty ↥H := MeasureTheory.nonempty_of_isProbabilityMeasure μ
    let D (s : Finset X) := if e : s.Nonempty then tilt s (c s) u e
      else FinDist.dirac (Classical.choose (show ∃ x : X, True by
        obtain ⟨t,ht⟩ := hw.2.1
        obtain ⟨x,_⟩ := card_pos.mp ((hw.2.2.1 t ht).1.symm ▸ hw.1 : 0 < t.card)
        exact ⟨x,trivial⟩))
    obtain ⟨h,J,hj,hcard,hfit⟩ := common_outcome μ G
      (fun s => errorBall H (D s) (c s) (1/4)) (fun _ => measurableSet_errorBall _ _ _ _)
      (δ := δ) (fun s hs => hc.2 _ (hw.2.2.1 s (hg hs)).2 _)
    refine ⟨J, update u h.val, hj.trans hg, ?_, fun s hs => ?_⟩
    · rw [pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left hsize hd).trans hcard
    · have hne : s.Nonempty := card_pos.mp (by rw [(hw.2.2.1 s (hg (hj hs))).1]; exact hw.1)
      have a : trueErr (D s) (c s) h.val ≤ 1/4 := hfit s hs
      simp only [D,dite_eq_left hne] at a
      rw [pow_succ',mul_assoc]
      exact (improves s _ _ _ hne a).trans (mul_le_mul_of_nonneg_left (hpot s (hj hs)) (by norm_num))

/- Product rounding on an arbitrary domain. Only finite cylinders enter the bound. -/
omit [DecidableEq X] [Fintype X] in
lemma average_hits (p : X → Bool → ℝ) (hp : ∀ x, ∑ b, p x b = 1)
    (hn : ∀ x b, 0 ≤ p x b) (F : Finset (Finset X)) (c : Finset X → X → Bool)
    {B : ℝ} (hb : ∀ h, hits F c h ≤ B) :
    ∑ s ∈ F, ∏ x ∈ s, p x (c s x) ≤ B := by
  let μ : X → Measure Bool := fun x => Measure.sum (fun b =>
    ENNReal.ofReal (p x b) • Measure.dirac b)
  have hi (x : X) : IsProbabilityMeasure (μ x) := by
    constructor
    unfold μ
    rw [Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
    simp only [smul_apply,smul_eq_mul,measure_univ,mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ => hn x b),hp,ENNReal.ofReal_one]
  have atom (x : X) (b : Bool) : (μ x {b}).toReal = p x b := by
    unfold μ
    rw [Measure.sum_apply _ (measurableSet_singleton _),tsum_fintype]
    simp only [smul_apply,smul_eq_mul,Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator, Set.mem_singleton_iff, Pi.one_apply,mul_ite,mul_one,mul_zero,
      sum_ite_eq',mem_univ,ite_true,ENNReal.toReal_ofReal (hn x b)]
  let ν := Measure.infinitePi μ
  let E := fun s : Finset X => Set.pi (s : Set X) (fun x => {c s x})
  have hm (s) : MeasurableSet (E s) :=
    MeasurableSet.pi (countable_toSet _) (fun _ _ => measurableSet_singleton _)
  let f := fun s => (E s).indicator (1 : (X → Bool) → ℝ)
  have hfi : ∀ s ∈ F, Integrable (f s) ν := fun s _ => (integrable_const _).indicator (hm s)
  calc
    _ = ∑ s ∈ F, ∫ h, f s h ∂ν := by
      refine sum_congr rfl fun s _ => ?_
      unfold f
      rw [integral_indicator_one (hm s)]
      unfold Measure.real ν E
      rw [Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _),ENNReal.toReal_prod]
      exact prod_congr rfl fun x _ => (atom _ _).symm
    _ = ∫ h, ∑ s ∈ F, f s h ∂ν := (integral_finsetSum F hfi).symm
    _ ≤ ∫ _h, B ∂ν := by
      refine integral_mono (integrable_finsetSum _ hfi) (integrable_const _) fun h => ?_
      exact (show (∑ s ∈ F, f s h) = hits F c h by
        refine sum_congr rfl fun s _ => ?_
        have e : h ∈ E s ↔ Fits (c s) h s := Iff.rfl
        simp only [f, Set.indicator,e,Pi.one_apply]).le.trans (hb h)
    _ = B := by simp

def logistic (u : X → ℝ) (x : X) (b : Bool) : ℝ := (1 + odds u x b)⁻¹

omit [Fintype X] [DecidableEq X] in
lemma logistic_sum (u : X → ℝ) (x : X) : ∑ b, logistic u x b = 1 := by
  simp [logistic,odds,exp_neg]
  have h := exp_pos (u x)
  field_simp
  ring

omit [Fintype X] [DecidableEq X] in
lemma logistic_lower (u : X → ℝ) (s : Finset X) (c : X → Bool) :
    exp (-potential s c u) ≤ ∏ x ∈ s, logistic u x (c x) := by
  rw [exp_neg,potential,Real.exp_sum]
  unfold logistic
  rw [prod_inv_distrib]
  refine (inv_le_inv₀ (by positivity) (prod_pos fun x _ => by unfold odds; positivity)).mpr ?_
  exact Finset.prod_le_prod₀ (fun x _ => by unfold odds; positivity)
    (fun x _ => by rw [add_comm]; exact Real.add_one_le_exp _)

omit [Fintype X] in
theorem hall_cover_lower {C H : Set (X → Bool)} {μ : Measure ↥H} {δ : ℝ}
    (hc : IsFracCover C H (1/4) δ μ) (hd : 0 < δ)
    {F : Finset (Finset X)} {c : Finset X → X → Bool} {r : ℕ}
    (hw : HallWitness C r F c) : (r:ℝ) ≤ 512 * (-log δ) := by
  obtain ⟨G,u,hg,hsize,hpot⟩ := boost hc hd.le hw 32
  have hn : ∀ x b, 0 ≤ logistic u x b := fun x b => by unfold logistic odds; positivity
  have h : exp (-((7/8:ℝ)^32 * r)) * δ^32 * F.card ≤ exp (-(r:ℝ) * log 2 / 8) * F.card := by
    rw [mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left hsize (exp_pos _).le) ?_
    have hb := average_hits (logistic u) (logistic_sum u) hn F c hw.2.2.2
    refine le_trans ?_ hb
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    exact (sum_le_sum (s := G) fun s hs =>
      (exp_le_exp.mpr (neg_le_neg (hpot s hs))).trans (logistic_lower u s (c s))).trans
      (sum_le_sum_of_subset_of_nonneg hg (fun s _ _ => prod_nonneg fun _ _ => hn _ _))
  have a := le_of_mul_le_mul_right h (Nat.cast_pos.mpr (card_pos.mpr hw.2.1))
  have b := Real.log_le_log (by positivity) a
  rw [log_mul (exp_pos _).ne' (by positivity),log_pow,log_exp,log_exp] at b
  norm_num at b
  nlinarith [mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) r)]

omit [Fintype X] in
theorem hall_private_lower [MeasurableSpace X] {C H : Set (X → Bool)} {n : ℕ} {ε : ℝ}
    {A : (Fin n → X × Bool) → Measure ↥H} (ha : Learns C H n ε A)
    {F : Finset (Finset X)} {c : Finset X → X → Bool} {r : ℕ}
    (hw : HallWitness C r F c) : (r:ℝ) ≤ 512 * (n * ε + log (4/3)) := by
  obtain ⟨s,hs⟩ := hw.2.1
  obtain ⟨x,_⟩ := card_pos.mp (show 0 < s.card by rw [(hw.2.2.1 s hs).1]; exact hw.1)
  have hc := (learns_iff.mp ha).2.to_fracCover (fun _ => (x,false))
  have b := hall_cover_lower hc (by positivity) hw
  rw [log_mul (by norm_num) (exp_pos _).ne', log_exp] at b
  rw [show (4:ℝ)/3 = (1-1/4)⁻¹ by norm_num,log_inv]
  linarith

/-- Random lists are allowed arbitrary dependence between their entries. -/
def ListCover (C H : Set (X → Bool)) (K : ℕ) (ν : Measure (Fin K → ↥H)) : Prop :=
  0 < K ∧ IsProbabilityMeasure ν ∧
  ∀ c ∈ C, ∀ D : FinDist X, ENNReal.ofReal (3/4) ≤
    ν (⋃ i : Fin K, (fun L : Fin K → ↥H => L i) ⁻¹' errorBall H D c (1/4))

omit [Fintype X] [DecidableEq X] in
theorem list_prior {C H : Set (X → Bool)} {K : ℕ} {ν : Measure (Fin K → ↥H)}
    (hl : ListCover C H K ν) :
    ∃ μ, IsFracCover C H (1/4) ((3/4)/K) μ := by
  have := hl.2.1
  have hk : (K : ℝ≥0∞) ≠ 0 := by exact_mod_cast hl.1.ne'
  let μ : Measure ↥H := Measure.sum fun i : Fin K => ν.map (fun L : Fin K → ↥H => L i)
  have he (E : Set ↥H) (hm : MeasurableSet E) :
      μ E = ∑ i : Fin K, ν ((fun L : Fin K → ↥H => L i) ⁻¹' E) := by
    unfold μ
    rw [Measure.sum_apply _ hm,tsum_fintype]
    exact sum_congr rfl fun i _ => Measure.map_apply (measurable_pi_apply i) hm
  refine ⟨(K:ℝ≥0∞)⁻¹ • μ,⟨?_⟩,fun c hc D => ?_⟩
  · rw [smul_apply,he _ MeasurableSet.univ]
    simp [ENNReal.inv_mul_cancel hk (ENNReal.natCast_ne_top K)]
  · rw [smul_apply,smul_eq_mul,he _ (measurableSet_errorBall _ _ _ _),
      ENNReal.ofReal_div_of_pos (by exact_mod_cast hl.1), ENNReal.ofReal_natCast,
      div_eq_mul_inv,mul_comm]
    apply mul_le_mul_right
    have hu := measure_iUnion_le (μ := ν) (fun i : Fin K => (fun L : Fin K → ↥H => L i) ⁻¹' errorBall H D c (1/4))
    rw [tsum_fintype] at hu
    exact (hl.2.2 c hc D).trans hu


omit [Fintype X] [DecidableEq X] in
theorem prior_list {C H : Set (X → Bool)} {δ : ℝ} {μ : Measure ↥H}
    (hc : IsFracCover C H (1/4) δ μ) {K : ℕ} (hk : 0 < K) (hn : log 4 ≤ K * δ) :
    ListCover C H K (Measure.pi (fun _ : Fin K => μ)) := by
  have := hc.1
  let ν := Measure.pi (fun _ : Fin K => μ)
  refine ⟨hk,inferInstance,fun c h D => ?_⟩
  let E := errorBall H D c (1/4)
  have hm : MeasurableSet E := measurableSet_errorBall _ _ _ _
  let U := ⋃ i : Fin K, (fun L : Fin K → ↥H => L i) ⁻¹' E
  have hu : MeasurableSet U := MeasurableSet.iUnion fun i => (measurable_pi_apply i) hm
  have eq : ν Uᶜ = (μ Eᶜ)^K := by
    have e : Uᶜ = Set.pi Set.univ (fun _ : Fin K => Eᶜ) := by ext L; simp [U,Set.mem_pi]
    rw [e]
    simp [ν]
  have low : δ ≤ (μ E).toReal := (ENNReal.ofReal_le_iff_le_toReal
    (measure_ne_top μ E)).mp (hc.2 c h D)
  have step : (μ Eᶜ).toReal ≤ exp (-δ) := by
    rw [prob_compl_eq_one_sub hm,ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,ENNReal.toReal_one]
    linarith [Real.add_one_le_exp (-δ)]
  have miss : (ν Uᶜ).toReal ≤ 1/4 := by
    rw [eq, ENNReal.toReal_pow]
    refine (pow_le_pow_left₀ ENNReal.toReal_nonneg step K).trans ?_
    rw [← Real.exp_natCast_mul,show (1:ℝ)/4 = exp (-log 4) by rw [exp_neg, exp_log (by norm_num)]; ring]
    exact exp_le_exp.mpr (by linarith)
  rw [prob_compl_eq_one_sub hu,ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,ENNReal.toReal_one] at miss
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top ν U)).mpr (by linarith)

omit [Fintype X] in
theorem hall_list_lower {C H : Set (X → Bool)} {K : ℕ} {ν : Measure (Fin K → ↥H)}
    (hl : ListCover C H K ν) {F : Finset (Finset X)} {c : Finset X → X → Bool} {r : ℕ}
    (hw : HallWitness C r F c) : (r:ℝ) ≤ 512 * (log K + log (4/3)) := by
  obtain ⟨μ,hμ⟩ := list_prior hl
  have hk := hl.1
  have b := hall_cover_lower hμ (by positivity) hw
  rw [log_div (by norm_num) (by positivity)] at b
  rw [show (4:ℝ)/3 = (3/4)⁻¹ by norm_num,log_inv]
  linarith

omit [Fintype X] in
theorem private_list [MeasurableSpace X] [Nonempty X] {C H : Set (X → Bool)} {n : ℕ} {ε : ℝ}
    {A : (Fin n → X × Bool) → Measure ↥H} (ha : Learns C H n ε A) :
    ∃ ν, ListCover C H ⌈log 4 / ((3/4) * exp (-(n*ε)))⌉₊ ν := by
  have hc := (learns_iff.mp ha).2.to_fracCover (fun _ => (Classical.arbitrary X,false))
  rw [show (1:ℝ)-1/4 = 3/4 by norm_num] at hc
  have : 0 < log 4 := log_pos (by norm_num)
  exact ⟨_,prior_list hc (Nat.ceil_pos.mpr (by positivity))
    ((div_le_iff₀ (by positivity)).mp (Nat.le_ceil _))⟩

/-- The reciprocal profile is at least q. Indices may repeat tests.
Unnormalized weights allow both the uniform and weighted games. -/
def Guarantee (C : Set (X → Bool)) (m : ℕ) (q : ℝ) : Prop :=
  ∀ (I : Type) (J : Finset I) (s : I → Finset X) (c : I → X → Bool) (w : I → ℝ),
    (∀ i ∈ J, (s i).Nonempty ∧ (s i).card ≤ m ∧ c i ∈ C ∧ 0 ≤ w i) →
    ∃ h, q * (∑ i ∈ J, w i) ≤ ∑ i ∈ J, w i * if Fits (c i) h (s i) then 1 else 0

def Saturates (C : Set (X → Bool)) (m : ℕ) : Prop :=
  0 < m ∧ Guarantee C m ((1/2)^m) ∧ ∀ q : ℝ, Guarantee C m q → q ≤ (1/2)^m

def CDexact (C : Set (X → Bool)) (d : ℕ) : Prop :=
  Saturates C d ∧ ∀ m, d < m → ¬ Saturates C m

theorem fair_bound (C : Set (X → Bool)) (m d : ℕ)
    (hd : m ≤ d ∨ Fintype.card X ≤ d) : Guarantee C m ((1/2)^d) := by
  intro I J s c w ht
  let p := fun (_ : X) (_ : Bool) => (1/2 : ℝ)
  have hp : ∀ x, ∑ b, p x b = 1 := by intro x; norm_num [p]
  let score := fun h => ∑ i ∈ J, w i * if Fits (c i) h (s i) then 1 else 0
  obtain ⟨h,_,hh⟩ := univ.exists_max_image score univ_nonempty
  refine ⟨h,?_⟩
  let a := fun h : X → Bool => ∏ x, p x (h x)
  have ha : ∑ h, a h = 1 := by
    unfold a
    rw [← Fintype.prod_sum p]
    simp only [hp,prod_const_one]
  calc
    _ ≤ ∑ i ∈ J, w i * ∏ x ∈ s i, p x (c i x) := by
      rw [mul_sum]
      refine sum_le_sum fun i hi => ?_
      rw [mul_comm,show (∏ x ∈ s i, p x (c i x)) = (1/2:ℝ)^(s i).card by simp [p]]
      apply mul_le_mul_of_nonneg_left _ (ht i hi).2.2.2
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (hd.elim (fun e => (ht i hi).2.1.trans e) (fun e => (card_le_univ _).trans e))
    _ = ∑ h, a h * score h := by
      unfold score
      simp only [mul_sum]
      rw [sum_comm (s := univ)]
      refine sum_congr rfl fun i _ => ?_
      rw [← cylinder p hp (s i) (c i),mul_sum]
      exact sum_congr rfl fun g _ => mul_left_comm _ _ _
    _ ≤ ∑ g, a g * score h :=
      sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (hh g (mem_univ _))
        (prod_nonneg fun _ _ => by unfold p; norm_num)
    _ = score h := by rw [← sum_mul,ha,one_mul]

theorem cube_CD (d : ℕ) (hd : 0 < d) :
    CDexact (Set.univ : Set (Fin d → Bool)) d := by
  have : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  refine ⟨⟨hd,fair_bound _ _ _ (Or.inl le_rfl),?_⟩,?_⟩
  · intro q hq
    obtain ⟨h,hh⟩ := hq (Fin d → Bool) univ (fun _ => univ) id (fun _ => 1)
      (by intro i _; exact ⟨univ_nonempty,by simp,Set.mem_univ _,by norm_num⟩)
    have e (i : Fin d → Bool) : Fits i h univ ↔ i = h :=
      ⟨fun a => funext fun x => (a x (mem_univ x)).symm, by rintro rfl; exact fun _ _ => rfl⟩
    simp [e] at hh
    rw [one_div, inv_pow, ← one_div,le_div_iff₀ (by positivity)]
    exact hh
  · intro m hm hs
    have a := hs.2.2 _ (fair_bound _ _ d (Or.inr (by simp)))
    exact (pow_lt_pow_right_of_lt_one₀ (by norm_num : (0:ℝ) < 1/2) (by norm_num) hm).not_ge a

omit [Fintype X] in
lemma disagreement_bound {C H : Set (X → Bool)} {μ : Measure ↥H} {δ : ℝ}
    (hc : IsFracCover C H (1/4) δ μ) {c d : X → Bool} (h : c ∈ C) (k : d ∈ C)
    (x : X) (hx : c x ≠ d x) : δ ≤ 1/2 := by
  have := hc.1
  let E := fun g => errorBall H (FinDist.dirac x) g (1/4)
  have he (g) : g ∈ C → δ ≤ (μ (E g)).toReal := fun hg =>
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).mp (hc.2 g hg _)
  have hd : Disjoint (E c) (E d) := by
    rw [Set.disjoint_left]
    intro a ac ad
    simp only [E,errorBall,Set.mem_ofPred_eq,trueErr_dirac] at ac ad
    split_ifs at ac ad <;> grind
  have a : (μ (E c ∪ E d)).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := μ) (s := E c ∪ E d))
  rw [measure_union hd (measurableSet_errorBall _ _ _ _), ENNReal.toReal_add
    (measure_ne_top _ _) (measure_ne_top _ _)] at a
  linarith [he c h,he d k]

section SpecAuditWitnesses

theorem cd_two : CDexact (Set.univ : Set (Fin 2 → Bool)) 2 := cube_CD _ (by decide)

theorem cd_three : CDexact (Set.univ : Set (Fin 3 → Bool)) 3 := cube_CD _ (by decide)

theorem point_separation {ε : ℝ} (he : 0 < ε) :
    ∃ n₀, ∀ N : ℕ, 1 ≤ N →
      (∃ A, Learns (POINT (Fin N)) Set.univ n₀ ε A) ∧
      ∀ n A, Learns (POINT (Fin N)) (POINT (Fin N)) n ε A →
        log N - log (4/3) ≤ (n:ℝ) * ε := by
  obtain ⟨n₀,h,_⟩ := proper_vs_improper_separation (α := 1/4) (β := 1/4) he
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨n₀, fun N hn => ?_⟩
  obtain ⟨⟨A,hA⟩,hl⟩ := h N hn
  refine ⟨⟨A,learns_iff.mpr ⟨he.le,hA⟩⟩,fun n B hB => ?_⟩
  rw [show (4:ℝ)/3 = 1/(1-1/4) by norm_num]
  exact hl n B (learns_iff.mp hB).2

theorem zero_rejected (ε : ℝ) :
    ¬ ProbPureDP (fun _ : Fin 1 → Fin 2 × Bool => (0 : Measure ↥(POINT (Fin 2))))
      HammingAdj ε :=
  (neg_ctrl_zero_measure_not_learner_or_cover ε 0 0 0).2.1

theorem deterministic_rejected (ε : ℝ) :
    ¬ ProbPureDP (fun S : Fin 1 → Fin 2 × Bool =>
      Measure.dirac (⟨pointConcept (S 0).1,(S 0).1,rfl⟩ : ↥(POINT (Fin 2)))) HammingAdj ε :=
  fun h => neg_ctrl_deterministic_point_learner_not_pureDP.1 ε h.2.2

theorem independent_rejected (n : ℕ) (ε : ℝ) (H : Set (Fin 2 → Bool)) (μ : Measure ↥H) :
    ¬ Learns (POINT (Fin 2)) H n ε (fun _ => μ) := by
  intro ha
  have hb : Learns (POINT (Fin 2)) H n 0 (fun _ => μ) :=
    ⟨⟨ha.1.1,le_rfl,fun _ _ _ _ _ => by simp⟩,ha.2⟩
  have hc := (learns_iff.mp hb).2.to_fracCover (fun _ => (0,false))
  have a := disagreement_bound hc (c := pointConcept 0) (d := pointConcept 1)
    ⟨0,rfl⟩ ⟨1,rfl⟩ 0 (by decide)
  norm_num at a

/-- The extra point encodes the word in the support, with no repeated supports. -/
abbrev Tagged (d : ℕ) := Fin d ⊕ (Fin d → Bool)

def word {d : ℕ} (a : Fin d → Bool) : Tagged d → Bool := Sum.elim a (fun _ => false)

def tag {d : ℕ} (a : Fin d → Bool) : Finset (Tagged d) :=
  insert (.inr a) (univ.image Sum.inl)

lemma tag_inj (d : ℕ) : Function.Injective (tag (d := d)) := by
  intro a b hab
  have h : Sum.inr a ∈ tag b := hab ▸ (mem_insert_self _ _ : Sum.inr a ∈ tag a)
  simpa [tag] using h

theorem tagged_witness (d : ℕ) (hd : 0 < d) :
    ∃ F c, HallWitness (Set.range (word (d := d))) (d+1) F c := by
  classical
  let c := fun s => word (Function.invFun (tag (d := d)) s)
  have hc (a : Fin d → Bool) : c (tag a) = word a :=
    congrArg word (Function.leftInverse_invFun (tag_inj d) a)
  refine ⟨univ.image tag,c, Nat.succ_pos _,univ_nonempty.image _,?_,?_⟩
  · intro s hs
    obtain ⟨a,_,rfl⟩ := mem_image.mp hs
    refine ⟨?_,⟨a,(hc a).symm⟩⟩
    rw [tag,card_insert_of_notMem (by simp),card_image_of_injective _ Sum.inl_injective]
    simp
  · intro h
    have hu : hits (univ.image tag) c h ≤ 1 := by
      unfold hits
      rw [sum_image (tag_inj d).injOn]
      let b := fun i : Fin d => h (Sum.inl i)
      calc
        _ ≤ ∑ a : Fin d → Bool, if a = b then (1:ℝ) else 0 := by
          refine sum_le_sum fun a _ => ?_
          rw [hc]
          split_ifs with ha hb
          · exact le_rfl
          · exact False.elim (hb (funext fun i => (ha (.inl i) (by simp [tag])).symm))
          · norm_num
          · exact le_rfl
        _ = 1 := by simp
    refine hu.trans ?_
    rw [card_image_of_injective _ (tag_inj d),card_univ]
    simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,
      Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
    have e : (2:ℝ)^d = exp (d * log 2) := by rw [Real.exp_natCast_mul,exp_log (by norm_num)]
    rw [e,← exp_add,one_le_exp_iff]
    have h1 : (1:ℝ) ≤ d := by exact_mod_cast hd
    nlinarith [log_pos (by norm_num : (1:ℝ) < 2)]

theorem tagged_private_lower (d : ℕ) (hd : 0 < d) {n : ℕ} {ε : ℝ}
    {H : Set (Tagged d → Bool)} {A : (Fin n → Tagged d × Bool) → Measure ↥H}
    (ha : Learns (Set.range (word (d := d))) H n ε A) :
    ((d+1:ℕ):ℝ) ≤ 512 * (n * ε + log (4/3)) := by
  obtain ⟨_,_,hw⟩ := tagged_witness d hd
  exact hall_private_lower ha hw

theorem tagged_list_lower (d : ℕ) (hd : 0 < d) {K : ℕ}
    {H : Set (Tagged d → Bool)} {ν : Measure (Fin K → ↥H)}
    (hl : ListCover (Set.range (word (d := d))) H K ν) :
    ((d+1:ℕ):ℝ) ≤ 512 * (log K + log (4/3)) := by
  obtain ⟨_,_,hw⟩ := tagged_witness d hd
  exact hall_list_lower hl hw

end SpecAuditWitnesses

section Dimensions
variable {C H : Set (X → Bool)}

/-- Admitting a learner or list is part of the domain of the minimum. -/
def ListExists (C H : Set (X → Bool)) := ∃ K ν, ListCover C H K ν

def listSize (l : ListExists C H) : ℕ := by
  classical
  exact Nat.find l

omit [Fintype X] [DecidableEq X] in
lemma listSize_spec (l : ListExists C H) : ∃ ν, ListCover C H (listSize l) ν := by
  classical
  exact Nat.find_spec l

def PRDim (l : ListExists C H) : ℝ := log (listSize l) / log 2

def Learnable [MeasurableSpace X] (C H : Set (X → Bool)) (ε : ℝ) :=
  ∃ n A, Learns C H n ε A

def samples [MeasurableSpace X] {ε : ℝ} (l : Learnable C H ε) : ℕ := by
  classical
  exact Nat.find l

omit [Fintype X] in
lemma samples_spec [MeasurableSpace X] {ε : ℝ} (l : Learnable C H ε) :
    ∃ A, Learns C H (samples l) ε A := by
  classical
  exact Nat.find_spec l

omit [Fintype X] in
theorem allow_improper [MeasurableSpace X] {ε : ℝ} {n : ℕ}
    {A : (Fin n → X × Bool) → Measure ↥C} (ha : Learns C C n ε A) :
    ∃ B, Learns C Set.univ n ε B := by
  let f : ↥C → ↥(Set.univ : Set (X → Bool)) := fun c => ⟨c.val,trivial⟩
  have hm : Measurable f := measurable_subtypeVal.subtype_mk
  refine ⟨fun S => (A S).map f,⟨fun S => ?_,ha.1.2.1,ha.1.2.2.postprocess_map hm⟩,?_⟩
  · have := ha.1.1 S
    constructor
    rw [Measure.map_apply hm MeasurableSet.univ,Set.preimage_univ,measure_univ]
  · intro c hc D
    refine (ha.2 c hc D).trans (lintegral_mono fun S => ?_)
    rw [Measure.map_apply hm (measurableSet_errorBall _ _ _ _)]
    exact le_rfl

omit [Fintype X] in
theorem proper_dominates [MeasurableSpace X] {ε : ℝ}
    (p : Learnable C C ε) (i : Learnable C Set.univ ε) : samples i ≤ samples p := by
  classical
  obtain ⟨A,ha⟩ := samples_spec p
  exact Nat.find_min' i (allow_improper ha)

/-- Downward bounds on the supremum also apply when the domain is infinite. -/
def HallLE (C : Set (X → Bool)) (B : ℝ) : Prop :=
  0 ≤ B ∧ (C.Nontrivial → 1 ≤ B) ∧ ∀ r F c, HallWitness C r F c → (r:ℝ) ≤ B

omit [Fintype X] in
theorem hall_PRDim (l : ListExists C H) :
    HallLE C (512 * (PRDim l * log 2 + log (4/3))) := by
  obtain ⟨ν,hν⟩ := listSize_spec l
  have h2 := log_pos (by norm_num : (1:ℝ) < 2)
  rw [PRDim,div_mul_cancel₀ _ h2.ne']
  have hk : 1 ≤ (listSize l : ℝ) := by exact_mod_cast hν.1
  have h4 : 1/4 ≤ log (4/3) := by
    have := Real.add_one_le_exp (-log (4/3))
    rw [exp_neg, exp_log (by norm_num)] at this
    linarith
  exact ⟨by linarith [log_nonneg hk],fun _ => by linarith [log_nonneg hk],
    fun _ _ _ hw => hall_list_lower hν hw⟩

omit [Fintype X] in
theorem hall_samples [MeasurableSpace X] {ε : ℝ} (l : Learnable C H ε) :
    HallLE C (512 * (samples l * ε + log (4/3))) := by
  obtain ⟨A,ha⟩ := samples_spec l
  have h4 := Real.add_one_le_exp (-log (4/3))
  rw [exp_neg, exp_log (by norm_num)] at h4
  have he := mul_nonneg (Nat.cast_nonneg (α := ℝ) (samples l)) ha.1.2.1
  exact ⟨by linarith,fun _ => by linarith,fun _ _ _ hw => hall_private_lower ha hw⟩

omit [Fintype X] in
theorem PRDim_samples [MeasurableSpace X] [Nonempty X] {ε : ℝ} (l : Learnable C H ε)
    (k : ListExists C H) :
    PRDim k ≤ log ⌈log 4 / ((3/4) * exp (-(samples l * ε)))⌉₊ / log 2 := by
  classical
  obtain ⟨A,ha⟩ := samples_spec l
  obtain ⟨_,hk⟩ := listSize_spec k
  have a : listSize k ≤ ⌈log 4 / ((3/4) * exp (-(samples l * ε)))⌉₊ :=
    Nat.find_min' k (private_list ha)
  exact div_le_div_of_nonneg_right (log_le_log (Nat.cast_pos.mpr hk.1)
    (Nat.cast_le.mpr a)) (log_nonneg (by norm_num))

end Dimensions

section MomentCurve
variable {K : Type} [Field K] [DecidableEq K]

abbrev Triple (K : Type) := K × K × K

def point (l : Triple K) (x : K) : Triple K :=
  (x,l.1*x+l.2.1,l.1^2*x+l.2.2)

def line (l : Triple K) (p : Triple K) : Bool := decide (point l p.1 = p)

def Lines (K : Type) [Field K] [DecidableEq K] : Set (Triple K → Bool) :=
  Set.range line

omit [DecidableEq K] in
lemma point_unique {l m : Triple K} {x y : K} (h : x ≠ y)
    (hx : point l x = point m x) (hy : point l y = point m y) : l = m := by
  simp only [point,Prod.mk.injEq,true_and] at hx hy
  have ht : l.1 = m.1 := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (l.1-m.1)*(x-y) = 0 by linear_combination hx.1 - hy.1)).resolve_right
    exact sub_ne_zero.mpr h
  rw [ht] at hx
  exact Prod.ext ht (Prod.ext (add_left_cancel hx.1) (add_left_cancel hx.2))

omit [DecidableEq K] in
theorem no_triangle (l m n : Triple K) (x y z : K)
    (a : point l x = point m x) (b : point m y = point n y) (c : point n z = point l z)
    (hxy : x ≠ y) (hzx : z ≠ x) : l = m := by
  have aa := a
  have bb := b
  have cc := c
  simp only [point,Prod.mk.injEq,true_and] at aa bb cc
  have e : (l.1 - m.1) * (l.1 - n.1) * (x-z) = 0 := by
    linear_combination aa.2 + bb.2 + cc.2 - (m.1+n.1)*(aa.1+bb.1+cc.1)
  rcases mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr hzx.symm)) with h|h
  · have t := sub_eq_zero.mp h
    rw [t] at aa
    exact Prod.ext t (Prod.ext (add_left_cancel aa.1) (add_left_cancel aa.2))
  · have t := sub_eq_zero.mp h
    rw [t] at cc
    have d : n = l := Prod.ext t.symm (Prod.ext (add_left_cancel cc.1) (add_left_cancel cc.2))
    rw [d] at b
    exact point_unique hxy a b.symm

omit [DecidableEq K] in
lemma endpoints (l : Triple K) : point l 0 ≠ point l 1 :=
  fun h => zero_ne_one (congrArg Prod.fst h)

lemma line_identification (l m : Triple K)
    (h : trueErr (FinDist.twoPoint _ _ (endpoints l)) (line l) (line m) ≤ 1/4) : m = l := by
  rw [trueErr_twoPoint] at h
  have e (x : K) : line l (point l x) = true := by simp [line,point]
  rw [e,e] at h
  have hh : line m (point l 0) = true ∧ line m (point l 1) = true := by
    split_ifs at h <;> grind
  simp only [line,decide_eq_true_eq] at hh
  exact point_unique zero_ne_one hh.1 hh.2

theorem lines_cover_lower [Fintype K] {μ : Measure ↥(Lines K)} {δ : ℝ}
    (hc : IsFracCover (Lines K) (Lines K) (1/4) δ μ) :
    δ * (Fintype.card K:ℝ)^3 ≤ 1 := by
  have := hc.1
  have : Nonempty ↥(Lines K) := nonempty_of_isProbabilityMeasure μ
  let D := fun l : Triple K => FinDist.twoPoint _ _ (endpoints l)
  obtain ⟨h,J,_,hj,hgood⟩ := common_outcome μ (univ : Finset (Triple K))
    (fun l => errorBall (Lines K) (D l) (line l) (1/4))
    (fun _ => measurableSet_errorBall _ _ _ _) (δ := δ)
    (fun l _ => hc.2 _ ⟨l,rfl⟩ _)
  obtain ⟨m,hm⟩ := h.property
  have he (l) (hl : l ∈ J) : m = l := by
    have a : trueErr (D l) (line l) h.val ≤ 1/4 := hgood l hl
    rw [← hm] at a
    exact line_identification _ _ a
  have hu : J.card ≤ 1 := card_le_one.mpr (fun i hi j hj => (he i hi).symm.trans (he j hj))
  have eq : ((univ : Finset (Triple K)).card:ℝ) = (Fintype.card K:ℝ)^3 := by
    simp [Triple]; ring
  rw [eq] at hj
  exact hj.trans (by exact_mod_cast hu)

theorem moment_proper_list (q : ℕ) [Fact q.Prime] {k : ℕ}
    {ν : Measure (Fin k → ↥(Lines (ZMod q)))} (hl : ListCover (Lines (ZMod q)) (Lines (ZMod q)) k ν) :
    3/4 * (q:ℝ)^3 ≤ k := by
  obtain ⟨_,hc⟩ := list_prior hl
  have a := lines_cover_lower hc
  rw [ZMod.card,div_mul_eq_mul_div] at a
  have hk := hl.1
  simpa using (div_le_iff₀ (by positivity)).mp a

theorem moment_proper_samples (q : ℕ) [Fact q.Prime] [MeasurableSpace (ZMod q)] {n : ℕ} {ε : ℝ}
    {A : (Fin n → Triple (ZMod q) × Bool) → Measure ↥(Lines (ZMod q))}
    (ha : Learns (Lines (ZMod q)) (Lines (ZMod q)) n ε A) :
    3/4 * (q:ℝ)^3 ≤ exp (n*ε) := by
  have a := lines_cover_lower ((learns_iff.mp ha).2.to_fracCover (fun _ => ((0,0,0),false)))
  rw [ZMod.card,exp_neg,show (1:ℝ)-1/4 = 3/4 by norm_num, mul_right_comm, ← div_eq_mul_inv] at a
  simpa using (div_le_iff₀ (exp_pos _)).mp a

end MomentCurve

section FiniteClasses

omit [Fintype X] [DecidableEq X] in
theorem enumeration {I : Type} [Fintype I] [Nonempty I] (f : I → X → Bool)
    {H : Set (X → Bool)} (hh : Set.range f ⊆ H) :
    ∃ ν, ListCover (Set.range f) H (Fintype.card I) ν := by
  let L : Fin (Fintype.card I) → ↥H :=
    fun i => ⟨f ((Fintype.equivFin I).symm i),hh ⟨_,rfl⟩⟩
  refine ⟨Measure.dirac L,Fintype.card_pos,inferInstance,?_⟩
  rintro _ ⟨i,rfl⟩ D
  rw [Measure.dirac_apply' _ (MeasurableSet.iUnion fun j =>
    (measurable_pi_apply j) (measurableSet_errorBall _ _ _ _)), Set.indicator_of_mem]
  · norm_num
  · apply Set.mem_iUnion.mpr
    refine ⟨Fintype.equivFin I i,?_⟩
    change trueErr D (f i) (f ((Fintype.equivFin I).symm (Fintype.equivFin I i))) ≤ 1/4
    rw [Equiv.symm_apply_apply,trueErr_self]
    norm_num

omit [Fintype X] in
theorem finite_normalized_upper [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (C : Finset (X → Bool)) (hc : C.Nonempty) {ε : ℝ} (he : 0 < ε) (he1 : ε ≤ 1) :
    ∃ n A, Learns (C : Set (X → Bool)) (C : Set (X → Bool)) n ε A ∧
      (n:ℝ) * ε ≤ 12 * log (4 * C.card) + 1 := by
  obtain ⟨A,ha⟩ := proper_upper C hc he
  refine ⟨_,A,ha,?_⟩
  have hh : ε/3 ≤ 1 - exp (-(ε/2)) := by
    rw [exp_neg]
    have a := Real.add_one_le_exp (ε/2)
    have b : (exp (ε/2))⁻¹ ≤ 1 - ε/3 := by
      rw [inv_le_iff_one_le_mul₀ (exp_pos _)]
      nlinarith [mul_le_mul_of_nonneg_right a (show 0 ≤ 1 - ε/3 by linarith)]
    linarith
  have ht : 0 < 1/4 * (1 - exp (-(ε/2))) := by linarith
  have hcard : (1:ℝ) ≤ C.card := by exact_mod_cast card_pos.mpr hc
  have hlog : 0 ≤ log (4 * C.card) := log_nonneg (by linarith)
  rw [show (C.card:ℝ)/(1/4) = 4*C.card by ring]
  let t := log (4*C.card) / (1/4 * (1 - exp (-(ε/2))))
  have hceil : (⌈t⌉₊:ℝ) < t + 1 := Nat.ceil_lt_add_one (div_nonneg hlog ht.le)
  have ht' : t * ε ≤ 12 * log (4*C.card) := by
    unfold t
    rw [div_mul_eq_mul_div,div_le_iff₀ ht]
    nlinarith [mul_le_mul_of_nonneg_left hh hlog]
  exact (mul_le_mul_of_nonneg_right hceil.le he.le).trans (by linarith)

end FiniteClasses

section SpecAuditWitnesses

theorem moment_three_lists :
    (∃ ν, ListCover (Lines (ZMod 3)) (Lines (ZMod 3)) 27 ν) ∧
    ∀ k ν, ListCover (Lines (ZMod 3)) (Lines (ZMod 3)) k ν → 21 ≤ k := by
  constructor
  · rw [show 27 = Fintype.card (Triple (ZMod 3)) by simp [Triple,ZMod.card]]
    exact
      (enumeration (line (K := ZMod 3)) (H := Lines (ZMod 3)) (Set.Subset.refl _))
  · intro k ν hk
    have h := moment_proper_list 3 hk
    norm_num at h
    by_contra! hlt
    have : (k:ℝ) ≤ 20 := by exact_mod_cast (show k ≤ 20 by omega)
    linarith

theorem tagged_list_exists (d : ℕ) :
    ∃ ν, ListCover (Set.range (word (d := d))) Set.univ (2^d) ν := by
  rw [show 2^d = Fintype.card (Fin d → Bool) by simp]
  exact enumeration (word (d := d)) (Set.subset_univ _)

theorem tagged_learner_exists (d : ℕ) {ε : ℝ} (he : 0 < ε) :
    Learnable (Set.range (word (d := d))) Set.univ ε := by
  have : DiscreteMeasurableSpace (Tagged d) := by
    constructor
    intro s
    exact ⟨(show MeasurableSet ((Sum.inl : Fin d → Tagged d) ⁻¹' s) from MeasurableSet.of_discrete),
      (show MeasurableSet ((Sum.inr : (Fin d → Bool) → Tagged d) ⁻¹' s) from MeasurableSet.of_discrete)⟩
  obtain ⟨n,A,ha⟩ := (proper_iff_finite (Set.range_nonempty (word (d := d))) he).mpr
    (Set.finite_range _)
  exact ⟨n,allow_improper ha⟩

end SpecAuditWitnesses

section Padding
variable {I : Type} {m : ℕ}

omit [Fintype X] in
lemma fresh [Infinite X] (J : Finset I) (s : I → Finset X)
    (hs : ∀ i ∈ J, (s i).card ≤ m) :
    ∃ t : I → Finset X, Set.InjOn t J ∧ ∀ i ∈ J, s i ⊆ t i ∧ (t i).card = m+1 := by
  classical
  induction J using Finset.induction_on with
  | empty => exact ⟨s,by simp,by simp⟩
  | @insert a J ha ih =>
    obtain ⟨t,hi,ht⟩ := ih (fun i h => hs i (mem_insert_of_mem h))
    obtain ⟨x,hx⟩ := Infinite.exists_notMem_finset (J.biUnion t)
    obtain ⟨u,hu,hcard⟩ := Infinite.exists_superset_card_eq (insert x (s a)) (m+1)
      ((card_insert_le _ _).trans (Nat.add_le_add_right (hs a (mem_insert_self _ _)) 1))
    have hne (i) (h : i ∈ J) : u ≠ t i := by
      intro e
      exact hx (mem_biUnion.mpr ⟨i,h,e ▸ hu (mem_insert_self _ _)⟩)
    let f := Function.update t a u
    have e (i) (h : i ∈ J) : f i = t i := Function.update_of_ne (by rintro rfl; contradiction) _ _
    have ea : f a = u := Function.update_self _ _ _
    refine ⟨f,?_,?_⟩
    · intro i hi₀ j hj₀ eq
      rcases mem_insert.mp hi₀ with rfl|h <;> rcases mem_insert.mp hj₀ with rfl|k
      · rfl
      · rw [ea,e _ k] at eq
        exact (hne _ k eq).elim
      · rw [ea,e _ h] at eq
        exact (hne _ h eq.symm).elim
      · rw [e _ h,e _ k] at eq
        exact hi h k eq
    · intro i h
      rcases mem_insert.mp h with rfl|h
      · rw [ea]
        exact ⟨(subset_insert _ _).trans hu,hcard⟩
      · rw [e _ h]
        exact ht _ h

omit [Fintype X] in
theorem padded_witness [Infinite X] {C : Set (X → Bool)} (J : Finset I) (hj : J.Nonempty)
    (s : I → Finset X) (c : I → X → Bool) (hs : ∀ i ∈ J, (s i).card ≤ m ∧ c i ∈ C)
    (hh : ∀ h, (∑ i ∈ J, if Fits (c i) h (s i) then (1:ℝ) else 0) ≤
      exp (-((m+1:ℕ):ℝ) * log 2 / 8) * J.card) :
    ∃ F d, HallWitness C (m+1) F d := by
  classical
  obtain ⟨t,hi,ht⟩ := fresh J s (m := m) (fun i h => (hs i h).1)
  have : Nonempty I := hj.to_subtype.map Subtype.val
  let d := c ∘ Function.invFunOn t (J : Set I)
  have e (i) (h : i ∈ J) : d (t i) = c i := congrArg c (hi.leftInvOn_invFunOn h)
  refine ⟨J.image t,d,Nat.succ_pos _,hj.image _,?_,?_⟩
  · intro u hu
    obtain ⟨i,h,rfl⟩ := mem_image.mp hu
    exact ⟨(ht i h).2,by rw [e _ h]; exact (hs i h).2⟩
  · intro h
    rw [hits,sum_image hi,card_image_of_injOn hi]
    refine le_trans (sum_le_sum fun i hi' => ?_) (hh h)
    rw [e i hi']
    have a : Fits (c i) h (t i) → Fits (c i) h (s i) :=
      fun b x hx => b x ((ht i hi').1 hx)
    split_ifs <;> grind

omit [Fintype X] in
theorem infinite_weight_removal [Infinite X] {C : Set (X → Bool)}
    (hn : ¬ ∃ F d, HallWitness C (m+1) F d) :
    Guarantee C m (exp (-((m+1:ℕ):ℝ) * log 2 / 8) / 2) := by
  classical
  intro I J s c w ht
  let W := ∑ i ∈ J, w i
  have hw : 0 ≤ W := sum_nonneg fun i h => (ht i h).2.2.2
  rcases hw.eq_or_lt with he|hp
  · refine ⟨fun _ => false,?_⟩
    change _ * W ≤ _
    rw [← he,mul_zero]
    exact sum_nonneg fun i hi => mul_nonneg (ht i hi).2.2.2 (by split <;> norm_num)
  have hj : 0 < (J.card:ℝ) := by
    have e : J ≠ ∅ := by intro e; simp [W,e] at hp
    exact Nat.cast_pos.mpr (card_pos.mpr (ne_empty_iff_nonempty.mp e))
  let a := 2 * J.card / W
  have ha : 0 < a := by unfold a; positivity
  have eq : a * W = 2 * J.card := div_mul_cancel₀ _ hp.ne'
  let n := fun i => ⌊a * w i⌋₊
  let L := J.sigma (fun i => range (n i))
  have hl : (J.card:ℝ) ≤ L.card := by
    have h : (∑ i ∈ J, a * w i) ≤ ∑ i ∈ J, ((n i:ℝ) + 1) :=
      sum_le_sum fun i _ => (Nat.lt_floor_add_one _).le
    rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at h
    simp only [L,card_sigma,card_range,Nat.cast_sum]
    change a * W ≤ _ at h
    linarith
  let q := exp (-((m+1:ℕ):ℝ) * log 2 / 8)
  by_contra! h
  apply hn
  refine padded_witness L (card_pos.mp (Nat.cast_pos.mp (hj.trans_le hl)))
    (fun p => s p.1) (fun p => c p.1) ?_ ?_
  · intro p h
    have t := ht p.1 (mem_sigma.mp h).1
    exact ⟨t.2.1,t.2.2.1⟩
  · intro g
    let u := fun i => if Fits (c i) g (s i) then (1:ℝ) else 0
    have b : (∑ i ∈ J, w i * u i) < q / 2 * W := h g
    unfold L
    rw [sum_sigma]
    change (∑ i ∈ J, ∑ _j ∈ range (n i), u i) ≤ q * L.card
    simp only [sum_const,card_range,nsmul_eq_mul]
    calc
      _ ≤ ∑ i ∈ J, a * w i * u i := by
        refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
          (Nat.floor_le (mul_nonneg ha.le (ht i hi).2.2.2)) ?_
        unfold u; split <;> norm_num
      _ = a * ∑ i ∈ J, w i * u i := by simp only [mul_sum,mul_assoc]
      _ ≤ a * (q / 2 * W) := mul_le_mul_of_nonneg_left b.le ha.le
      _ = q * J.card := by linear_combination q/2 * eq
      _ ≤ q * L.card := mul_le_mul_of_nonneg_left hl (exp_pos _).le

end Padding

section Multiplicative
variable {C H : Set (X → Bool)}

omit [Fintype X] in
lemma cover_nontrivial {μ : Measure ↥H} {δ : ℝ} (hc : IsFracCover C H (1/4) δ μ)
    (ht : C.Nontrivial) : δ ≤ 1/2 := by
  obtain ⟨c,hc',d,hd,hne⟩ := ht
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hne
  exact disagreement_bound hc hc' hd x hx

omit [Fintype X] in
lemma normalized_floor [MeasurableSpace X] {ε : ℝ} (l : Learnable C H ε)
    (ht : C.Nontrivial) : log (3/2) ≤ samples l * ε := by
  obtain ⟨A,ha⟩ := samples_spec l
  have ht' := ht
  obtain ⟨c,_,d,_,hne⟩ := ht'
  obtain ⟨x,_⟩ := Function.ne_iff.mp hne
  have b := cover_nontrivial ((learns_iff.mp ha).2.to_fracCover (fun _ => (x,false))) ht
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)] at b
  exact (log_le_iff_le_exp (by norm_num)).mpr (by linarith)

omit [Fintype X] [DecidableEq X] in
lemma HallLE.mono {a b : ℝ} (h : HallLE C a) (e : a ≤ b) : HallLE C b :=
  ⟨h.1.trans e,fun t => (h.2.1 t).trans e,fun _ _ _ hw => (h.2.2 _ _ _ hw).trans e⟩

omit [Fintype X] in
theorem hall_le_normalized [MeasurableSpace X] {ε : ℝ} (l : Learnable C H ε)
    (ht : C.Nontrivial) : HallLE C (1024 * (samples l * ε)) := by
  apply (hall_samples l).mono
  linarith [normalized_floor l ht,log_le_log (by norm_num : (0:ℝ) < 4/3)
    (by norm_num : (4:ℝ)/3 ≤ 3/2)]

omit [Fintype X] in
theorem hall_le_dimension (k : ListExists C H) (ht : C.Nontrivial) :
    HallLE C (1024 * PRDim k) := by
  obtain ⟨_,hl⟩ := listSize_spec k
  obtain ⟨_,hc⟩ := list_prior hl
  have hk : (0:ℝ) < listSize k := Nat.cast_pos.mpr hl.1
  have h := (div_le_iff₀ hk).mp (cover_nontrivial hc ht)
  have e : log (4/3) ≤ log (listSize k) := log_le_log (by norm_num) (by linarith)
  have a : log (listSize k) ≤ PRDim k := by
    unfold PRDim
    exact le_div_self (log_nonneg (by linarith)) (log_pos (by norm_num))
      (Real.log_two_lt_d9.le.trans (by norm_num))
  apply (hall_PRDim k).mono
  rw [PRDim,div_mul_cancel₀ _ (log_pos (by norm_num : (1:ℝ) < 2)).ne']
  unfold PRDim at a
  linarith

omit [Fintype X] in
theorem dimension_le_normalized [MeasurableSpace X] [Nonempty X] {ε : ℝ}
    (l : Learnable C H ε) (k : ListExists C H) (ht : C.Nontrivial) :
    PRDim k ≤ 10 * (samples l * ε) := by
  let t := (samples l:ℝ) * ε
  have h : log (3/2) ≤ t := normalized_floor l ht
  have he : 3/2 ≤ exp t := (log_le_iff_le_exp (by norm_num)).mp h
  have hp : 0 < t := (log_pos (by norm_num : (1:ℝ) < 3/2)).trans_le h
  have h4 : log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  let a := log 4 / ((3/4) * exp (-t))
  have ha : 0 < a := div_pos (log_pos (by norm_num)) (by positivity)
  have hh : (⌈a⌉₊:ℝ) ≤ 4 * exp t := by
    refine (Nat.ceil_lt_add_one ha.le).le.trans ?_
    have e : a = log 4 * exp t / (3/4) := by
      unfold a
      rw [exp_neg]
      field_simp
    rw [e]
    nlinarith
  have b := log_le_log (Nat.cast_pos.mpr (Nat.ceil_pos.mpr ha)) hh
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at b
  have f : log 4 ≤ 4 * t := by
    have e := log_le_log (by norm_num : (0:ℝ) < 4) (by norm_num : (4:ℝ) ≤ (3/2)^4)
    rw [log_pow] at e
    norm_num at e
    linarith
  refine (PRDim_samples l k).trans ?_
  change log ⌈a⌉₊ / log 2 ≤ 10 * t
  rw [div_le_iff₀ (log_pos (by norm_num))]
  nlinarith [Real.log_two_gt_d9]

end Multiplicative

section SpecAuditWitnesses

theorem tagged_costs (d : ℕ) (hd : 0 < d) {ε : ℝ} (he : 0 < ε) (he1 : ε ≤ 1) :
    let C := Set.range (word (d := d))
    ∃ (l : ListExists C Set.univ) (i : Learnable C Set.univ ε) (p : Learnable C C ε),
      (d:ℝ) + 1 ≤ 1024 * PRDim l ∧ PRDim l ≤ 10 * (samples i * ε) ∧
      (d:ℝ) + 1 ≤ 1024 * (samples i * ε) ∧ samples i ≤ samples p ∧
      (samples p:ℝ) * ε ≤ 12 * log (4 * (2:ℝ)^d) + 1 := by
  classical
  intro C
  have ht : C.Nontrivial := by
    refine ⟨word (fun _ => false),⟨_,rfl⟩,word (fun _ => true),⟨_,rfl⟩,?_⟩
    intro e
    have := congrFun e (.inl ⟨0,hd⟩)
    simp [word] at this
  have : DiscreteMeasurableSpace (Tagged d) := by
    constructor
    intro s
    exact ⟨(show MeasurableSet ((Sum.inl : Fin d → Tagged d) ⁻¹' s) from MeasurableSet.of_discrete),
      (show MeasurableSet ((Sum.inr : (Fin d → Bool) → Tagged d) ⁻¹' s) from MeasurableSet.of_discrete)⟩
  let T := univ.image (word (d := d))
  have eq : (T : Set (Tagged d → Bool)) = C := by simp [T,C]
  have hi : Function.Injective (word (d := d)) :=
    fun a b e => funext fun x => congrFun e (.inl x)
  have hc : T.card = 2^d := by rw [show T = univ.image word from rfl,card_image_of_injective _ hi]; simp
  obtain ⟨n,A,ha,hb⟩ := finite_normalized_upper T (univ_nonempty.image _) he he1
  rw [hc,Nat.cast_pow,Nat.cast_ofNat] at hb
  have a : ∃ A, Learns C C n ε A := by rw [← eq]; exact ⟨A,ha⟩
  have p : Learnable C C ε := ⟨n,a⟩
  have i : Learnable C Set.univ ε := tagged_learner_exists d he
  have l : ListExists C Set.univ := ⟨_,tagged_list_exists d⟩
  obtain ⟨F,c,hw⟩ := tagged_witness d hd
  refine ⟨l,i,p,?_,dimension_le_normalized i l ht,?_,proper_dominates p i,?_⟩
  · simpa using (hall_le_dimension l ht).2.2 _ F c hw
  · simpa using (hall_le_normalized i ht).2.2 _ F c hw
  · have h : samples p ≤ n := Nat.find_min' p a
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) he.le).trans hb

end SpecAuditWitnesses


section FiniteRemoval

omit [Fintype X] [DecidableEq X] in
lemma many_subsets (n k : ℕ) (hn : 8*k ≤ n) : 8^k ≤ n.choose k := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos k)
      rw [← Nat.add_one_mul_choose_eq, pow_succ]
      calc
        _ = (8 * (k+1)) * 8^k := by rw [Nat.succ_eq_add_one]; ring
        _ ≤ _ := Nat.mul_le_mul hn (ih n (by omega))

lemma fresh_support (m : ℕ) (hm : 4 ≤ m) (hn : 16*m ≤ Fintype.card X)
    (s : Finset X) (hs : s.card ≤ m) (x : X) (F : Finset (Finset X))
    (hf : F.card < 4 * Fintype.card X * 2^(m-2)) :
    ∃ t : Finset X, t ∉ F ∧ s ⊆ t ∧ x ∈ t ∧ t.card = 2*m := by
  obtain ⟨b,hb,_,hc⟩ := exists_subsuperset_card_eq (subset_univ (insert x s))
    (show (insert x s).card ≤ m+1 from (card_insert_le _ _).trans (by omega))
    (by rw [card_univ]; omega)
  let a := univ \ b
  have ha : a.card = Fintype.card X - (m+1) := by
    rw [show a = univ \ b from rfl,card_sdiff_of_subset (subset_univ _),card_univ,hc]
  let r := m-2
  have hr : r + 2 = m := by unfold r; omega
  have aux : 32 * (r+1) ≤ 7 * 4^r := by
    have h : 2 ≤ r := by omega
    clear_value r
    clear * - h
    induction r, h using Nat.le_induction with
    | base => decide
    | succ r h ih => rw [pow_succ]; omega
  have big : 4 * Fintype.card X * 2^r ≤ a.card.choose (r+1) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos r)
    have h : a.card = (a.card-1)+1 := by omega
    conv_rhs => lhs; lhs; rw [h]
    rw [← Nat.add_one_mul_choose_eq,← h]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 8 by decide)
    calc
      _ = Fintype.card X * (32*(r+1)) * 2^r := by rw [Nat.succ_eq_add_one]; ring
      _ ≤ Fintype.card X * (7*4^r) * 2^r := by gcongr
      _ = (7*Fintype.card X) * 8^r := by rw [show (8:ℕ) = 4*2 by decide,mul_pow]; ring
      _ ≤ (8*a.card) * (a.card-1).choose r :=
        Nat.mul_le_mul (by omega) (many_subsets _ _ (by omega))
      _ = _ := by ring
  let P := a.powersetCard (r+1)
  have dis (u : Finset X) (hu : u ∈ P) : Disjoint b u := by
    exact disjoint_left.mpr fun _ h h' => (mem_sdiff.mp ((mem_powersetCard.mp hu).1 h')).2 h
  have inj : Set.InjOn (fun u => b ∪ u) (P : Set (Finset X)) := by
    intro u hu v hv e
    have h₁ := disjoint_left.mp (dis u hu)
    have h₂ := disjoint_left.mp (dis v hv)
    change b ∪ u = b ∪ v at e
    ext z
    have := Finset.ext_iff.mp e z
    simp only [mem_union] at this
    grind
  have hnF : ¬ P.image (fun u => b ∪ u) ⊆ F := by
    intro e
    have h := card_le_card e
    rw [card_image_of_injOn inj,show P = _ from rfl,card_powersetCard] at h
    exact hf.not_ge (big.trans h)
  obtain ⟨t,ht,ht'⟩ := not_subset.mp hnF
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
  exact ⟨_,ht',((subset_insert _ _).trans hb).trans subset_union_left,
    mem_union_left _ (hb (mem_insert_self _ _)),by
      rw [card_union_of_disjoint (dis u hu),hc,(mem_powersetCard.mp hu).2]; omega⟩

lemma room_for_padding (k : ℕ) (hk : 1 ≤ k) (hn : 64*k ≤ Fintype.card X)
    (s : Finset X) (hs : s.card ≤ 4*k) (x : X) (F : Finset (Finset X))
    (hf : F.card < 4 * Fintype.card X * 2^k) :
    ∃ t : Finset X, t ∉ F ∧ s ⊆ t ∧ x ∈ t ∧ t.card = 8*k := by
  obtain ⟨t,a,b,c,d⟩ := fresh_support (4*k) (by omega) (by omega) s hs x F
    (hf.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))))
  exact ⟨t,a,b,c,by omega⟩

lemma reweighted_prior {C : Set (X → Bool)} (m J : ℕ) (q : ℝ)
    (hm : 4 ≤ m) (hn : 16*m ≤ Fintype.card X)
    (hnj : Fintype.card X ≤ J) (cap : J ≤ 4 * Fintype.card X * 2^(m-2))
    (bound : Fintype.card X * log 2 + J*q ≤
      exp (-(m:ℝ) * log 2 / 4) * J * log 2)
    (noHall : ¬ ∃ F c, HallWitness C (2*m) F c ∧ F.biUnion id = univ ∧ F.card = J) :
    ∃ w : (X → Bool) → ℝ, (∀ h, 0 < w h) ∧ (∑ h, w h) = 1 ∧
      ∀ c ∈ C, ∀ s : Finset X, s.card ≤ m →
        q ≤ ∑ h, w h * if Fits c h s then 1 else 0 := by
  classical
  let n := Fintype.card X
  have hn' : 0 < n := by unfold n; omega
  let val := fun F c h => exp (hits (X := X) F c h * log 2)
  have bad (v : (X → Bool) → ℝ) (hv : ∀ h, 0 < v h)
      (neg : ¬ ∃ w : (X → Bool) → ℝ, (∀ h, 0 < w h) ∧ (∑ h, w h) = 1 ∧
        ∀ c ∈ C, ∀ s : Finset X, s.card ≤ m →
          q ≤ ∑ h, w h * if Fits c h s then 1 else 0) :
      ∃ c ∈ C, ∃ s : Finset X, s.card ≤ m ∧
        (∑ h, v h * if Fits c h s then 1 else 0) < q * ∑ h, v h := by
    have hp := sum_pos (fun h (_ : h ∈ univ) => hv h) univ_nonempty
    by_contra! e
    apply neg
    refine ⟨fun h => v h / ∑ g, v g,fun h => div_pos (hv h) hp,
      by rw [← sum_div,div_self hp.ne'],fun c hc s hs => ?_⟩
    simp only [div_mul_eq_mul_div,← sum_div]
    exact (le_div_iff₀ hp).mpr (e c hc s hs)
  by_contra neg
  have build (j : ℕ) (hj : j ≤ J) :
      ∃ F c, F.card = j ∧ (∀ s ∈ F, s.card = 2*m ∧ c s ∈ C) ∧
        (∀ x, (Fintype.equivFin X x).val < j → x ∈ F.biUnion id) ∧
        (∑ h, val F c h) ≤ exp (n * log 2 + j * q) := by
    induction j with
    | zero =>
      refine ⟨∅,fun _ _ => false,rfl,by simp,by simp,?_⟩
      simp [val,hits,n,Real.exp_natCast_mul,Real.exp_log]
    | succ j ih =>
      obtain ⟨F,c,hf,hc,hx,hv⟩ := ih (by omega)
      obtain ⟨d,hd,s,hs,low⟩ := bad (val F c) (fun _ => exp_pos _) neg
      let x := (Fintype.equivFin X).symm ⟨j%n,Nat.mod_lt _ hn'⟩
      obtain ⟨t,ht,hst,hxt,hcard⟩ := fresh_support m hm hn s hs x F ((show F.card < J by omega).trans_le cap)
      let b := Function.update c t d
      have bt : b t = d := Function.update_self _ _ _
      have be (u) (hu : u ∈ F) : b u = c u :=
        Function.update_of_ne (by rintro rfl; contradiction) _ _
      refine ⟨insert t F,b,by rw [card_insert_of_notMem ht,hf],?_,?_,?_⟩
      · intro u hu
        rcases mem_insert.mp hu with rfl|h
        · exact ⟨hcard,by rw [bt]; exact hd⟩
        · rw [be _ h]; exact hc _ h
      · intro y hy
        rw [biUnion_insert]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hy with h|h
        · exact mem_union_right _ (hx _ h)
        · have e : y = x := by
            apply (Fintype.equivFin X).injective
            unfold x
            rw [Equiv.apply_symm_apply]
            exact Fin.ext (h.trans (Nat.mod_eq_of_lt (h ▸ (Fintype.equivFin X y).isLt : j < n)).symm)
          exact mem_union_left _ (e.symm ▸ hxt)
      · calc
          _ ≤ ∑ h, (val F c h + val F c h * if Fits d h s then 1 else 0) := by
            refine sum_le_sum fun h _ => ?_
            have e : hits (insert t F) b h = (if Fits d h t then 1 else 0) + hits F c h := by
              rw [hits,sum_insert ht,bt,hits]
              congr 1
              exact sum_congr rfl fun u hu => by rw [be _ hu]
            unfold val
            rw [e,add_mul,exp_add]
            by_cases a : Fits d h t
            · have a' : Fits d h s := fun z hz => a z (hst hz)
              rw [ite_eq_left a,ite_eq_left a',one_mul,exp_log (by norm_num)]; linarith
            · rw [ite_eq_right a,zero_mul,exp_zero,one_mul]
              exact le_add_of_nonneg_right (by split <;> positivity)
          _ ≤ exp q * exp (n * log 2 + j * q) := by
            rw [sum_add_distrib]
            refine le_trans ?_ (mul_le_mul_of_nonneg_left hv (exp_pos q).le)
            have vs : 0 ≤ ∑ h, val F c h := sum_nonneg fun _ _ => (exp_pos _).le
            linarith [mul_le_mul_of_nonneg_right (add_one_le_exp q) vs]
          _ = _ := by rw [← exp_add,Nat.cast_succ]; ring_nf
  obtain ⟨F,c,hf,hc,hx,hv⟩ := build J le_rfl
  apply noHall
  refine ⟨F,c,⟨by omega,card_pos.mp (by omega),hc,?_⟩,
    eq_univ_of_forall (fun x => hx x ((Fintype.equivFin X x).isLt.trans_le hnj)),hf⟩
  intro h
  have hle := (single_le_sum (f := val F c) (fun _ _ => (exp_pos _).le) (mem_univ h)).trans hv
  have a := exp_le_exp.mp hle
  rw [hf,show -(↑(2*m:ℕ):ℝ)*log 2/8 = -(m:ℝ)*log 2/4 by push_cast; ring]
  exact le_of_mul_le_mul_right (a.trans bound) (log_pos (by norm_num))

/-- Finite prior obtained by stopping exponential reweighting before a capped
Hall witness can form. Each new support is forced to cover the next point. -/
theorem finite_hall_prior {C : Set (X → Bool)} (k : ℕ) (hk : 1 ≤ k)
    (hn : 64*k ≤ Fintype.card X)
    (noHall : ¬ ∃ F c, HallWitness C (8*k) F c ∧ F.biUnion id = univ ∧
      F.card = 4 * Fintype.card X * 2^k) :
    ∃ w : (X → Bool) → ℝ, (∀ h, 0 < w h) ∧ (∑ h, w h) = 1 ∧
      ∀ c ∈ C, ∀ s : Finset X, s.card ≤ 4*k →
        (1/2:ℝ)^k / 4 ≤ ∑ h, w h * if Fits c h s then 1 else 0 := by
  classical
  let n := Fintype.card X
  have hn' : 0 < n := by unfold n; omega
  let J := 4*n*2^k
  let q := (1/2:ℝ)^k / 4
  have low : n ≤ J := by
    have : 1 ≤ 2^k := Nat.one_le_pow _ _ (by decide)
    unfold J; nlinarith
  apply reweighted_prior (4*k) J q (by omega) (by omega) low
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
  swap
  · rw [show 2*(4*k) = 8*k by ring]
    exact noHall
  have e : exp (-(↑(4*k:ℕ):ℝ)*log 2/4) * J = 4*n := by
    rw [show -(↑(4*k:ℕ):ℝ)*log 2/4 = -(k * log 2) by push_cast; ring,
      exp_neg,exp_natCast_mul,exp_log (by norm_num)]
    unfold J; push_cast; field_simp
  have b : (J:ℝ)*q = n := by
    unfold J q; push_cast; rw [one_div,inv_pow]; field_simp
  rw [e,b]
  change n * log 2 + (n:ℝ) ≤ _
  nlinarith [Real.log_two_gt_d9,show 0 ≤ (n:ℝ) by positivity]

lemma guarantee_of_strategy {C : Set (X → Bool)} {m : ℕ} {q : ℝ}
    (v : (X → Bool) → ℝ) (hv : ∀ h, 0 < v h) (he : ∑ h, v h = 1)
    (hp : ∀ c ∈ C, ∀ s : Finset X, s.card ≤ m →
        q ≤ ∑ h, v h * if Fits c h s then 1 else 0) : Guarantee C m q := by
  intro I J s c w ht
  let score := fun h => ∑ i ∈ J, w i * if Fits (c i) h (s i) then 1 else 0
  obtain ⟨h,_,hh⟩ := univ.exists_max_image score univ_nonempty
  refine ⟨h,?_⟩
  calc
    _ ≤ ∑ i ∈ J, w i * ∑ g, v g * if Fits (c i) g (s i) then 1 else 0 := by
      rw [mul_sum]
      refine sum_le_sum fun i hi => ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hp _ (ht i hi).2.2.1 _ (ht i hi).2.1) (ht i hi).2.2.2
    _ = ∑ g, v g * score g := by
      unfold score
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun g _ => sum_congr rfl fun i _ => mul_left_comm _ _ _
    _ ≤ ∑ g, v g * score h := sum_le_sum fun g hg =>
      mul_le_mul_of_nonneg_left (hh g hg) (hv g).le
    _ = score h := by rw [← sum_mul,he,one_mul]

theorem finite_weight_removal {C : Set (X → Bool)} (k : ℕ) (hk : 1 ≤ k)
    (hn : 64*k ≤ Fintype.card X)
    (noHall : ¬ ∃ F c, HallWitness C (8*k) F c ∧ F.biUnion id = univ ∧
      F.card = 4 * Fintype.card X * 2^k) :
    Guarantee C (4*k) ((1/2)^k / 4) := by
  obtain ⟨v,hv,he,hp⟩ := finite_hall_prior k hk hn noHall
  exact guarantee_of_strategy v hv he hp


theorem exact_weight_removal {C : Set (X → Bool)} (m : ℕ) (hm : 4 ≤ m)
    (hn : 16*m ≤ Fintype.card X)
    (bad : ¬ Guarantee C m (exp (-(m:ℝ)*log 2/2))) :
    ∃ F c, HallWitness C (2*m) F c ∧ F.biUnion id = univ ∧
      F.card = ⌈4*(Fintype.card X:ℝ)*exp (m*log 2/2)⌉₊ := by
  classical
  let n := (Fintype.card X:ℝ)
  let a := (m:ℝ)*log 2/4
  let J := ⌈4*n*exp (m*log 2/2)⌉₊
  have nn : 0 ≤ n := Nat.cast_nonneg _
  have l : 4 ≤ (m:ℝ) := by exact_mod_cast hm
  have h2 := log_pos (by norm_num : (1:ℝ) < 2)
  have e : (m:ℝ)*log 2/2 = a+a := by unfold a; ring
  have h : log 2 ≤ a := by unfold a; nlinarith
  have lo : 4*n*exp (a+a) ≤ J := by rw [← e]; exact Nat.le_ceil _
  have nj : n ≤ J := by nlinarith [one_le_exp (show 0 ≤ a+a by linarith)]
  have cap : J ≤ 4 * Fintype.card X * 2^(m-2) := by
    refine Nat.ceil_le.mpr ?_
    push_cast
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← le_log_iff_exp_le (by positivity),log_pow,Nat.cast_sub (by omega)]
    push_cast
    nlinarith [Real.log_two_gt_d9]
  have z : 4*n ≤ J * exp (-(a+a)) := by
    rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
    exact lo
  have j : 2 * (J:ℝ) * exp (-(a+a)) ≤ exp (-a) * J := by
    have r := exp_le_exp.mpr (show log 2 + -(a+a) ≤ -a by linarith)
    rw [exp_add,exp_log (by norm_num)] at r
    linarith [mul_le_mul_of_nonneg_right r (Nat.cast_nonneg (α := ℝ) J)]
  by_contra neg
  apply bad
  obtain ⟨v,hv,he,hp⟩ := reweighted_prior (C := C) m J (exp (-(m:ℝ)*log 2/2)) hm hn
    (Nat.cast_le (α := ℝ) |>.mp nj) cap (by
      rw [neg_mul,neg_div,e,neg_div]
      change n*log 2 + ↑J * exp (-(a+a)) ≤ exp (-a)*↑J*log 2
      have u : 0 ≤ (J:ℝ) * exp (-(a+a)) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le u,
        mul_le_mul_of_nonneg_right j h2.le, mul_le_mul_of_nonneg_right z h2.le]) neg
  exact guarantee_of_strategy v hv he hp

/-- Successively query a point eliminating at least a quarter of the surviving
bad mass. Repeated queries do not increase the width. -/
lemma shrink_bad (c : X → Bool) (D : FinDist X) (w : (X → Bool) → ℝ)
    (hw : ∀ h, 0 ≤ w h) (he : ∑ h, w h = 1) (m : ℕ) :
    ∃ s : Finset X, s.card ≤ m ∧
      (∑ h, w h * if Fits c h s then 1 else 0) ≤
      (∑ h, if trueErr D c h ≤ 1/4 then w h else 0) + (3/4:ℝ)^m := by
  classical
  let B := univ.filter fun h => ¬ trueErr D c h ≤ 1/4
  let v := fun s h => w h * if Fits c h s then 1 else 0
  have hv (s h) : 0 ≤ v s h := mul_nonneg (hw _) (by split <;> norm_num)
  have aux (j : ℕ) : ∃ s : Finset X, s.card ≤ j ∧ ∑ h ∈ B, v s h ≤ (3/4:ℝ)^j := by
    induction j with
    | zero =>
      refine ⟨∅,by simp,?_⟩
      simp only [v,Fits,notMem_empty,false_implies,implies_true,↓reduceIte,mul_one,pow_zero]
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ B) (fun h _ _ => hw h)).trans he.le
    | succ j ih =>
      obtain ⟨s,hs,hh⟩ := ih
      let f := fun x => ∑ h ∈ B, v (insert x s) h
      have ne : D.supp.Nonempty := by
        by_contra! h
        have := D.sum_weight
        simp [h] at this
      obtain ⟨x,_,hx⟩ := D.supp.exists_min_image f ne
      refine ⟨insert x s,(card_insert_le _ _).trans (by omega),?_⟩
      calc
        f x = ∑ y ∈ D.supp, D.weight y * f x := by rw [← sum_mul,D.sum_weight,one_mul]
        _ ≤ ∑ y ∈ D.supp, D.weight y * f y :=
          sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hx y hy) (D.weight_nonneg y)
        _ ≤ (∑ h ∈ B, v s h) * (3/4) := by
          unfold f
          simp only [mul_sum]
          rw [sum_comm,sum_mul]
          refine sum_le_sum fun h hB => ?_
          have hbad := (mem_filter.mp hB).2
          calc
            _ = v s h * (1 - trueErr D c h) := by
              unfold trueErr
              conv_rhs => rhs; lhs; rw [← D.sum_weight]
              rw [← sum_sub_distrib,mul_sum]
              refine sum_congr rfl fun y _ => ?_
              have e : Fits c h (insert y s) ↔ h y = c y ∧ Fits c h s := by simp [Fits]
              unfold v
              simp only [e]
              by_cases a : h y = c y <;> simp [a] ; ring_nf
            _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (hv _ _)
        _ ≤ _ := by rw [pow_succ]; gcongr
  obtain ⟨s,hs,h⟩ := aux m
  refine ⟨s,hs,?_⟩
  apply le_trans _ (add_le_add_right h _)
  unfold B
  rw [sum_filter,← sum_add_distrib]
  refine sum_le_sum fun g _ => ?_
  unfold v
  split_ifs <;> linarith [hw g]


theorem finite_hall_cover {C : Set (X → Bool)} (k : ℕ) (hk : 6 ≤ k)
    (hn : 64*k ≤ Fintype.card X)
    (noHall : ¬ ∃ F c, HallWitness C (8*k) F c ∧ F.biUnion id = univ ∧
      F.card = 4 * Fintype.card X * 2^k) :
    ∃ μ, IsFracCover C Set.univ (1/4) ((1/2)^k / 8) μ := by
  obtain ⟨w,hw,he,hp⟩ := finite_hall_prior k (by omega) hn noHall
  let f : (X → Bool) → ↥(Set.univ : Set (X → Bool)) := fun h => ⟨h,trivial⟩
  let μ := Measure.sum fun h => ENNReal.ofReal (w h) • Measure.dirac (f h)
  refine ⟨μ,⟨?_⟩,fun c hc D => ?_⟩
  · rw [show μ = _ from rfl,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
    simp only [smul_apply,measure_univ,smul_eq_mul,mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun h _ => (hw h).le),he,ENNReal.ofReal_one]
  · have dec : (3/4:ℝ)^(4*k) ≤ (1/2:ℝ)^k / 8 := by
      rw [pow_mul]
      suffices ∀ j : ℕ, 6 ≤ j → ((3/4:ℝ)^4)^j ≤ (1/2:ℝ)^j / 8 from this k hk
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => norm_num
      | succ j _ ih =>
        rw [pow_succ _ j,pow_succ _ j]
        nlinarith [show 0 ≤ (1/2:ℝ)^j by positivity]
    obtain ⟨s,hs,h⟩ := shrink_bad c D w (fun h => (hw h).le) he (4*k)
    let E := errorBall Set.univ D c (1/4)
    have hm : MeasurableSet E := measurableSet_errorBall _ _ _ _
    change _ ≤ μ E
    unfold μ
    rw [Measure.sum_apply _ hm,tsum_fintype]
    have a : (1/2:ℝ)^k / 8 ≤ ∑ g, if trueErr D c g ≤ 1/4 then w g else 0 := by
      linarith [hp c hc s hs]
    refine (ENNReal.ofReal_le_ofReal a).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg (by intro g _; split; exact (hw g).le; exact le_rfl)]
    refine sum_le_sum fun g _ => ?_
    rw [smul_apply,Measure.dirac_apply' _ hm,smul_eq_mul]
    by_cases b : trueErr D c g ≤ 1/4
    · rw [Set.indicator_of_mem (show f g ∈ E from b),ite_eq_left b]; simp
    · rw [ite_eq_right b,ENNReal.ofReal_zero]; exact bot_le


/-- The capped Hall converse on every finite domain, including the small
domain regime where the full truth table fits in the budget. -/
theorem finite_hall_lists {C : Set (X → Bool)} (k : ℕ) (hk : 6 ≤ k)
    (noHall : ¬ ∃ F c, HallWitness C (8*k) F c ∧ F.biUnion id = univ ∧
      F.card = 4 * Fintype.card X * 2^k) :
    ∃ K ≤ 2^(64*k), ∃ ν, ListCover C Set.univ K ν := by
  by_cases hn : 64*k ≤ Fintype.card X
  · obtain ⟨μ,hμ⟩ := finite_hall_cover k hk hn noHall
    refine ⟨2^(k+4),Nat.pow_le_pow_right (by decide) (by omega),_,
      prior_list hμ (by positivity) ?_⟩
    push_cast
    rw [pow_add,one_div,inv_pow]
    have h : (2:ℝ)^k * 2^4 * ((2^k)⁻¹ / 8) = 2 := by field_simp; ring
    rw [h,show (4:ℝ) = 2^2 by norm_num,log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  · obtain ⟨ν,hν⟩ := enumeration (id : (X → Bool) → X → Bool) (Set.subset_univ _)
    refine ⟨_,?_,ν,hν.1,hν.2.1,fun c _ => hν.2.2 c ⟨c,rfl⟩⟩
    simp only [Fintype.card_fun,Fintype.card_bool]
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem finite_dimension_le_hall {C : Set (X → Bool)} (ht : C.Nontrivial)
    {B : ℝ} (hb : HallLE C B) :
    ∃ l : ListExists C Set.univ, PRDim l ≤ 384 * B := by
  classical
  let k := ⌊B⌋₊ + 5
  have b := hb.2.1 ht
  have hk : 6 ≤ k := Nat.add_le_add_right (Nat.le_floor (by simpa using b : ((1:ℕ):ℝ) ≤ B)) 5
  have ek : (k:ℝ) = ⌊B⌋₊ + (5:ℝ) := by unfold k; push_cast; rfl
  obtain ⟨K,hK,ν,hν⟩ := finite_hall_lists (C := C) k hk (by
    rintro ⟨F,c,h,_,_⟩
    have e := hb.2.2 _ F c h
    push_cast at e
    linarith [Nat.lt_floor_add_one B])
  let l : ListExists C Set.univ := ⟨K,ν,hν⟩
  have h : listSize l ≤ K := Nat.find_min' l ⟨ν,hν⟩
  obtain ⟨_,hl⟩ := listSize_spec l
  have a := log_le_log (Nat.cast_pos.mpr hl.1 : (0:ℝ) < listSize l)
    (Nat.cast_le.mpr (h.trans hK))
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at a
  refine ⟨l, (div_le_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))).mpr (a.trans ?_)⟩
  apply mul_le_mul_of_nonneg_right _ (log_nonneg (by norm_num))
  push_cast
  linarith [Nat.floor_le hb.1]


end FiniteRemoval

section Necessary

def packingConstant : ℝ := 80 * (1 + 1 / (log 2 - binEntNat (1/4)))

lemma packingConstant_pos : 0 < packingConstant := by
  have := log_two_sub_binEntNat_pos (by norm_num : (0:ℝ) < 1/4) (by norm_num)
  unfold packingConstant
  positivity

/- Only the column separation step needs a proper prior. Both shattering
dimensions can be bounded using the cheaper, unrestricted prior. -/
omit [Fintype X] in
theorem mixed_packing (C : Finset (X → Bool)) (ht : (C : Set (X → Bool)).Nontrivial)
    {H : Set (X → Bool)} {δ η : ℝ} {μ : Measure ↥H} {ν : Measure ↥(C : Set (X → Bool))}
    (hi : IsFracCover (C : Set (X → Bool)) H (1/4) δ μ) (hp : IsFracCover (C : Set (X → Bool)) (C : Set (X → Bool)) (1/4) η ν)
    (hd : 0 < δ) (he : 0 < η) :
    log C.card ≤ packingConstant * (1 / δ)^2 * log (1 / η) := by
  let G := log 2 - binEntNat (1/4)
  have hg : 0 < G := log_two_sub_binEntNat_pos (by norm_num) (by norm_num)
  let u := 1 / δ
  let p := log (1 / η)
  have hd' := cover_nontrivial hi ht
  have he' := cover_nontrivial hp ht
  have hu : 1 ≤ u := (one_le_div hd).mpr (by linarith)
  have hl : log 2 ≤ p := log_le_log (by norm_num) ((le_div_iff₀ he).mpr (by linarith))
  have hl' : 1/2 ≤ p := by linarith [Real.log_two_gt_d9]
  have hu' : 0 < u := by linarith
  let d := ⌊(1 + 1/G)*u⌋₊
  let t := ⌊4*u⌋₊
  have hd1 : 1 ≤ d := Nat.le_floor (by rw [Nat.cast_one]; nlinarith [one_div_pos.mpr hg])
  have ht1 : 1 ≤ t := Nat.le_floor (by rw [Nat.cast_one]; linarith)
  have primal (S) (hs : PrimalShatters (C : Set (X → Bool)) S) : S.card ≤ d := by
    refine Nat.le_floor ((primal_vc_bound hi (by norm_num) (by norm_num) hd
      (by linarith) hs).trans ?_)
    change log u / G ≤ _
    have a := div_le_div_of_nonneg_right (log_le_sub_one_of_pos hu') hg.le
    rw [add_mul,one_mul,one_div,inv_mul_eq_div]
    exact a.trans (by linarith [div_nonneg hu'.le hg.le,one_div_pos.mpr hg,
      show (u-1)/G = u/G - 1/G by ring])
  have dual (m) (hs : DualShatters (C : Set (X → Bool)) m) : m ≤ t := by
    refine Nat.le_floor ?_
    unfold u
    rw [← mul_div_assoc,le_div_iff₀ hd]
    linarith [parseval_dual_vc_bound hi (by norm_num) hs]
  have bd := dual_vc_packing_bound_class C hp (by norm_num) he (by linarith)
    hd1 ht1 primal dual
  let z := 2*p + 4*log 2 + 2
  have hz : 1 ≤ z := by unfold z; linarith [Real.log_two_gt_d9]
  have a : p + log z + log 2 + 2 ≤ 20*p := by
    have := log_le_sub_one_of_pos (show 0 < z by linarith)
    unfold z at *
    linarith [Real.log_two_lt_d9]
  calc
    _ ≤ (d:ℝ)*t * (p + log z + log 2 + 2) := bd
    _ ≤ ((1+1/G)*u)*(4*u)*(20*p) := by
      have : 0 ≤ p + log z + log 2 + 2 := by linarith [log_nonneg hz,Real.log_two_gt_d9]
      exact mul_le_mul (mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
        (by positivity) (by positivity)) a this (by positivity)
    _ = _ := by unfold packingConstant G u p; ring


omit [Fintype X] in
lemma cost_packing (C : Finset (X → Bool)) (ht : (C : Set (X → Bool)).Nontrivial)
    {H : Set (X → Bool)} {δ η I P : ℝ} {μ : Measure ↥H} {ν : Measure ↥(C : Set (X → Bool))}
    (hi : IsFracCover (C : Set (X → Bool)) H (1/4) δ μ) (hp : IsFracCover (C : Set (X → Bool)) (C : Set (X → Bool)) (1/4) η ν)
    (hd : 0 < δ) (he : 0 < η) (hI : log (1/δ) ≤ 2*I) (hP : log (1/η) ≤ 2*P) :
    1 + max 0 (log (log C.card / P)) ≤ (8 + 8*packingConstant)*I := by
  have ha := packingConstant_pos
  have low {x : ℝ} (hx : 0 < x) (hb : x ≤ 1/2) : 1/2 ≤ log (1/x) := by
    have : log 2 ≤ log (1/x) := log_le_log (by norm_num : (0:ℝ) < 2) ((le_div_iff₀ hx).mpr (by linarith))
    linarith [Real.log_two_gt_d9]
  have i := low hd (cover_nontrivial hi ht)
  have p := low he (cover_nontrivial hp ht)
  have pp : 0 < P := by linarith
  have a : log C.card / P ≤ 2*packingConstant * (1/δ)^2 := by
    rw [div_le_iff₀ pp]
    refine (mixed_packing C ht hi hp hd he).trans ?_
    linarith [mul_le_mul_of_nonneg_left hP (show 0 ≤ packingConstant * (1/δ)^2 by positivity)]
  have hc : 1 < C.card := by
    obtain ⟨x,hx,y,hy,hxy⟩ := ht
    exact one_lt_card.mpr ⟨x,hx,y,hy,hxy⟩
  have l := log_le_log (div_pos (log_pos (by exact_mod_cast hc)) pp) a
  rw [log_mul (by positivity) (by positivity),log_pow] at l
  norm_num only [Nat.cast_ofNat] at l
  have b := log_le_sub_one_of_pos (show 0 < 2*packingConstant by positivity)
  rw [add_comm,← le_sub_iff_add_le,max_le_iff]
  constructor <;> nlinarith

omit [Fintype X] in
lemma list_cost {C H : Set (X → Bool)} (ht : C.Nontrivial) (l : ListExists C H) :
    ∃ δ μ, IsFracCover C H (1/4) δ μ ∧ 0 < δ ∧ log (1/δ) ≤ 2 * PRDim l := by
  obtain ⟨_,hl⟩ := listSize_spec l
  obtain ⟨μ,hμ⟩ := list_prior hl
  have hk : (0:ℝ) < listSize l := Nat.cast_pos.mpr hl.1
  refine ⟨_,μ,hμ,by positivity,?_⟩
  have b := (div_le_iff₀ hk).mp (cover_nontrivial hμ ht)
  have e : log (4/3) ≤ log (listSize l) := log_le_log (by norm_num) (by linarith)
  have a : log (listSize l) ≤ PRDim l := le_div_self (log_nonneg (by linarith))
    (log_pos (by norm_num)) (Real.log_two_lt_d9.le.trans (by norm_num))
  rw [show 1 / ((3/4:ℝ)/listSize l) = 4/3 * listSize l by field_simp,
    log_mul (by norm_num) hk.ne']
  linarith

omit [Fintype X] in
lemma sample_cost [MeasurableSpace X] {C H : Set (X → Bool)} (ht : C.Nontrivial)
    {ε : ℝ} (l : Learnable C H ε) :
    ∃ δ μ, IsFracCover C H (1/4) δ μ ∧ 0 < δ ∧ log (1/δ) ≤ 2 * (samples l * ε) := by
  obtain ⟨A,ha⟩ := samples_spec l
  have low := normalized_floor l ht
  obtain ⟨c,_,d,_,hne⟩ := ht
  obtain ⟨x,_⟩ := Function.ne_iff.mp hne
  refine ⟨_,_,(learns_iff.mp ha).2.to_fracCover (fun _ => (x,false)),by positivity,?_⟩
  rw [one_div,log_inv,log_mul (by norm_num) (exp_pos _).ne',log_exp]
  have e := log_le_log (by norm_num : (0:ℝ) < (3/4)⁻¹) (by norm_num : (3/4:ℝ)⁻¹ ≤ 3/2)
  rw [log_inv] at e
  linarith

omit [Fintype X] in
theorem necessary_sample_tradeoff [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (C : Finset (X → Bool)) (ht : (C : Set (X → Bool)).Nontrivial)
    {ε : ℝ} (he : 0 < ε) (he1 : ε ≤ 1)
    (i : Learnable (C : Set (X → Bool)) Set.univ ε) (p : Learnable (C : Set (X → Bool)) (C : Set (X → Bool)) ε) :
    samples i * ε ≤ samples p * ε ∧ samples p * ε ≤ 12 * log (4 * C.card) + 1 ∧
    1 + max 0 (log (log C.card / (samples p * ε))) ≤
      (8 + 8*packingConstant)*(samples i * ε) := by
  classical
  obtain ⟨_,_,hi,hd,hI⟩ := sample_cost ht i
  obtain ⟨_,_,hp,hη,hP⟩ := sample_cost ht p
  refine ⟨mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (proper_dominates p i)) he.le,?_,
    cost_packing C ht hi hp hd hη hI hP⟩
  obtain ⟨n,A,ha,hb⟩ := finite_normalized_upper C ht.nonempty he he1
  have h : samples p ≤ n := Nat.find_min' p ⟨A,ha⟩
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) he.le).trans hb


omit [Fintype X] [DecidableEq X] in
theorem allow_improper_list {C : Set (X → Bool)} {K : ℕ} {ν : Measure (Fin K → ↥C)}
    (hl : ListCover C C K ν) : ∃ ν', ListCover C Set.univ K ν' := by
  let f : (Fin K → ↥C) → Fin K → ↥(Set.univ : Set (X → Bool)) :=
    fun L j => ⟨(L j).val,trivial⟩
  have hm : Measurable f := by
    apply Measurable.of_eval
    intro j
    exact (measurable_subtypeVal.comp (measurable_pi_apply j)).subtype_mk
  refine ⟨ν.map f,hl.1,⟨?_⟩,fun c hc D => ?_⟩
  · have := hl.2.1
    rw [Measure.map_apply hm MeasurableSet.univ,Set.preimage_univ,measure_univ]
  · rw [Measure.map_apply hm (MeasurableSet.iUnion fun j =>
      (measurable_pi_apply j) (measurableSet_errorBall _ _ _ _)),Set.preimage_iUnion]
    exact hl.2.2 c hc D

omit [Fintype X] in
theorem necessary_list_tradeoff (C : Finset (X → Bool)) (ht : (C : Set (X → Bool)).Nontrivial)
    (i : ListExists (C : Set (X → Bool)) Set.univ) (p : ListExists (C : Set (X → Bool)) (C : Set (X → Bool))) :
    PRDim i ≤ PRDim p ∧ PRDim p ≤ log C.card / log 2 ∧
    1 + max 0 (log (log C.card / PRDim p)) ≤ (8 + 8*packingConstant)*PRDim i := by
  classical
  obtain ⟨_,_,hi,hd,hI⟩ := list_cost ht i
  obtain ⟨_,_,hp,hη,hP⟩ := list_cost ht p
  obtain ⟨_,hl⟩ := listSize_spec p
  obtain ⟨_,hl'⟩ := listSize_spec i
  have a : listSize i ≤ listSize p := Nat.find_min' i (allow_improper_list hl)
  have : Nonempty ↥C := ht.nonempty.to_subtype
  have e : Set.range (fun c : ↥C => c.val) = (C : Set (X → Bool)) := by ext; simp
  have l := enumeration (fun c : ↥C => c.val) e.subset
  rw [e,Fintype.card_coe] at l
  have b : listSize p ≤ C.card := Nat.find_min' p l
  exact ⟨div_le_div_of_nonneg_right (log_le_log (Nat.cast_pos.mpr hl'.1) (Nat.cast_le.mpr a))
    (log_nonneg (by norm_num)),
    div_le_div_of_nonneg_right (log_le_log (Nat.cast_pos.mpr hl.1) (Nat.cast_le.mpr b))
      (log_nonneg (by norm_num)),cost_packing C ht hi hp hd hη hI hP⟩


end Necessary

section Sparse

/-- A cube on A and a disjoint block of isolated positive points. -/
def island (A : Finset X) : Set (X → Bool) :=
  {c | (∀ x, x ∉ A → c x = false) ∨ ∃ x ∉ A, c = pointConcept x}

def bias (A : Finset X) (p q : ℝ) (x : X) (b : Bool) : ℝ :=
  let t := if x ∈ A then p else q
  if b then t else 1-t

omit [Fintype X] in
lemma island_product (A s : Finset X) (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1/2)
    (c : X → Bool) (hc : c ∈ island A) :
    let a := (s ∩ A).card
    let b := (s \ A).card
    let u := ∏ x ∈ s, bias A (1/2) q x (c x)
    let v := ∏ x ∈ s, bias A 0 q x (c x)
    ((1/2:ℝ)^a * (1-q)^b ≤ u ∧ 0 ≤ v) ∨
      (0 < b ∧ (1/2:ℝ)^a * (q * (1-q)^(b-1)) ≤ u ∧ q * (1-q)^(b-1) ≤ v) := by
  intro a b u v
  have hq1 : 0 ≤ 1-q := by linarith
  let z := ∏ x ∈ s \ A, bias A (1/2) q x (c x)
  have eq (p : ℝ) : (∏ x ∈ s, bias A p q x (c x)) =
      (∏ x ∈ s ∩ A, bias A p q x (c x)) * z := by
    rw [← prod_inter_mul_prod_sdiff s A]
    exact congrArg (_ * ·) (prod_congr rfl fun x hx => by simp [bias,(mem_sdiff.mp hx).2])
  have eu : u = (1/2:ℝ)^a * z := by
    unfold u
    rw [eq]
    congr 1
    exact (prod_congr rfl (g := fun _ => (1/2:ℝ)) fun x hx => by
      cases h : c x <;> norm_num [bias,h,(mem_inter.mp hx).2]).trans (by simp [a])
  by_cases e : ∀ x ∈ s \ A, c x = false
  · left
    have ez : z = (1-q)^b := by
      exact (prod_congr rfl (g := fun _ => 1-q) fun x hx => by
        simp [bias,e x hx,(mem_sdiff.mp hx).2]).trans (by simp [b])
    rw [eu,ez]
    refine ⟨le_rfl,prod_nonneg fun x _ => ?_⟩
    unfold bias
    dsimp
    split_ifs <;> linarith
  push Not at e
  obtain ⟨x,hx,h⟩ := e
  rcases hc with r|⟨y,hy,rfl⟩
  · exact (h (r x (mem_sdiff.mp hx).2)).elim
  have ex : x = y := by simpa [pointConcept] using h
  subst y
  have ez : z = q * (1-q)^(b-1) := by
    unfold z
    rw [← mul_prod_erase _ _ hx]
    have a1 : bias A (1/2) q x (pointConcept x x) = q := by simp [bias,pointConcept,hy]
    rw [a1]
    congr 1
    exact (prod_congr rfl (g := fun _ => 1-q) fun y hy' => by
      obtain ⟨hne,hh⟩ := mem_erase.mp hy'
      simp [bias,pointConcept,hne,(mem_sdiff.mp hh).2]).trans
        (by simp [card_erase_of_mem hx,b])
  right
  refine ⟨card_pos.mpr ⟨x,hx⟩,by rw [eu,ez],?_⟩
  unfold v
  rw [eq,ez]
  have h1 : (∏ y ∈ s ∩ A, bias A 0 q y (pointConcept x y)) = 1 := by
    refine prod_eq_one fun y hy' => ?_
    have hya := (mem_inter.mp hy').2
    have hne : y ≠ x := by rintro rfl; contradiction
    simp [bias,pointConcept,hya,hne]
  rw [h1,one_mul]


lemma mixture_guarantee (A : Finset X) {m : ℕ} {q t : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1/2)
    (ht : ∀ c ∈ island A, ∀ s : Finset X, s.card = m →
      t ≤ 17/25 * (∏ x ∈ s, bias A (1/2) q x (c x)) +
        8/25 * (∏ x ∈ s, bias A 0 q x (c x))) (hm : m ≤ Fintype.card X) :
    Guarantee (island A) m t := by
  intro I J s c w h
  let score := fun g => ∑ i ∈ J, w i * if Fits (c i) g (s i) then 1 else 0
  obtain ⟨g,_,hg⟩ := univ.exists_max_image score univ_nonempty
  have aux (i) (hi : i ∈ J) : ∃ u : Finset X, s i ⊆ u ∧ u.card = m := by
    obtain ⟨u,a,_,b⟩ := exists_subsuperset_card_eq (subset_univ (s i)) (h i hi).2.1
      (by simpa using hm)
    exact ⟨u,a,b⟩
  classical
  choose! u hu he using aux
  let z := fun p => ∑ i ∈ J, w i * ∏ x ∈ u i, bias A p q x (c i x)
  have bound (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) : z p ≤ score g := by
    let B := bias A p q
    have e (x) : ∑ b, B x b = 1 := by simp [B,bias]
    let v := fun f : X → Bool => ∏ x, B x (f x)
    have hv (f) : 0 ≤ v f := by
      refine prod_nonneg fun x _ => ?_
      unfold B bias
      dsimp
      split_ifs <;> linarith
    have ev : ∑ f, v f = 1 := by
      unfold v
      rw [← Fintype.prod_sum B]
      simp only [e,prod_const_one]
    calc
      z p = ∑ f, v f * ∑ i ∈ J, w i * if Fits (c i) f (u i) then 1 else 0 := by
        unfold z
        simp only [mul_sum]
        rw [sum_comm (s := univ)]
        refine sum_congr rfl fun i _ => ?_
        rw [← cylinder B e (u i) (c i),mul_sum]
        exact sum_congr rfl fun f _ => mul_left_comm _ _ _
      _ ≤ ∑ f, v f * score g := by
        refine sum_le_sum fun f hf => mul_le_mul_of_nonneg_left
          (le_trans (sum_le_sum fun i hi => ?_) (hg _ hf)) (hv _)
        refine mul_le_mul_of_nonneg_left ?_ (h i hi).2.2.2
        have a : Fits (c i) f (u i) → Fits (c i) f (s i) := fun b x hx => b x (hu i hi hx)
        split_ifs <;> grind
      _ = score g := by rw [← sum_mul,ev,one_mul]
  refine ⟨g,?_⟩
  calc
    _ ≤ 17/25 * z (1/2) + 8/25 * z 0 := by
      unfold z
      rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
      refine sum_le_sum fun i hi => ?_
      linarith only [mul_le_mul_of_nonneg_left (ht _ (h i hi).2.2.1 _ (he i hi)) (h i hi).2.2.2]
    _ ≤ score g := by linarith [bound (1/2) (by norm_num) (by norm_num),bound 0 le_rfl (by norm_num)]

omit [Fintype X] [DecidableEq X] in
lemma point_mixture_gain (a b : ℕ) (ha : a ≤ 3) (hb : 0 < b) (hm : 4 ≤ a+b) :
    101/100 * (1/2:ℝ)^(a+b) ≤
      17/25 * ((1/2:ℝ)^a * (1/4 * (3/4:ℝ)^(b-1))) +
      8/25 * (1/4 * (3/4:ℝ)^(b-1)) := by
  have h : 4-a ≤ b := by omega
  induction b, h using Nat.le_induction with
  | base => interval_cases a <;> norm_num
  | succ b h ih =>
    have i := ih (by omega) (by omega)
    rw [← Nat.add_assoc,pow_succ,show b+1-1 = (b-1)+1 by omega,pow_succ _ (b-1)]
    linarith [show 0 ≤ (1/2:ℝ)^(a+b) by positivity]

theorem island_strict (A : Finset X) (ha : A.card ≤ 3) (m : ℕ) (hm : 4 ≤ m) :
    ¬ Saturates (island A) m := by
  intro h
  by_cases hn : m ≤ Fintype.card X
  · have g : Guarantee (island A) m (101/100 * (1/2)^m) := by
      refine mixture_guarantee A (q := 1/4) (by norm_num) (by norm_num) ?_ hn
      intro c hc s hs
      let a := (s ∩ A).card
      let b := (s \ A).card
      have ha' : a ≤ 3 := (card_le_card inter_subset_right).trans ha
      have e : a+b = m := (card_inter_add_card_sdiff s A).trans hs
      rw [← e]
      have r := island_product A s (1/4) (by norm_num) (by norm_num) c hc
      rw [show (1:ℝ)-1/4 = 3/4 by norm_num] at r
      rcases r with ⟨u,v⟩|⟨hb,u,v⟩
      · have hb : 1 ≤ b := by omega
        have z : (3/2:ℝ)^1 ≤ (3/2:ℝ)^b := pow_le_pow_right₀ (by norm_num) hb
        have y := mul_le_mul_of_nonneg_right z (show 0 ≤ (1/2:ℝ)^(a+b) by positivity)
        rw [pow_one,pow_add,mul_left_comm ((3/2:ℝ)^b),← mul_pow,show (3/2:ℝ)*(1/2) = 3/4 by norm_num] at y
        rw [pow_add]
        linarith [show 0 ≤ (1/2:ℝ)^a * (1/2:ℝ)^b by positivity]
      · linarith [point_mixture_gain a b ha' hb (by omega)]
    have := h.2.2 _ g
    linarith [show 0 < (1/2:ℝ)^m by positivity]
  · have b := h.2.2 _ (fair_bound _ _ (Fintype.card X) (Or.inr le_rfl))
    exact (pow_lt_pow_right_of_lt_one₀ (by norm_num : (0:ℝ) < 1/2) (by norm_num)
      (lt_of_not_ge hn)).not_ge b


theorem island_cd_three (A : Finset X) (ha : A.card = 3) : CDexact (island A) 3 := by
  refine ⟨⟨by decide,fair_bound _ _ _ (Or.inl le_rfl),?_⟩,
    fun m hm => island_strict A ha.le m hm⟩
  intro q hq
  let f := fun (i : ↥A → Bool) (x : X) => if h : x ∈ A then i ⟨x,h⟩ else false
  have hc (i) : f i ∈ island A := Or.inl (fun x hx => by simp [f,hx])
  obtain ⟨h,hh⟩ := hq (↥A → Bool) univ (fun _ => A) f (fun _ => 1)
    (fun i _ => ⟨card_pos.mp (by omega),ha.le,hc i,by norm_num⟩)
  have e (i) : Fits (f i) h A ↔ i = fun x : ↥A => h x.val := by
    constructor
    · intro a; funext x; simpa [f,x.property] using (a x x.property).symm
    · rintro rfl x hx; simp [f,hx]
  norm_num [e,ha] at hh
  linarith

omit [Fintype X] [DecidableEq X] in
theorem sparse_hall {C : Set (X → Bool)} (d : ℕ)
    (hc : ∀ c ∈ C, ∀ s : Finset X, (s.filter fun x => c x = true).card ≤ d) :
    HallLE C (1 + 256*d) := by
  classical
  refine ⟨by positivity,fun _ => by simp,?_⟩
  intro r F c hw
  let p := fun (_ : X) (b : Bool) => if b then (1/32:ℝ) else 31/32
  have h := average_hits p (by intro x; norm_num [p])
    (by intro x b; cases b <;> norm_num [p]) F c hw.2.2.2
  have low (s) (hs : s ∈ F) :
      exp (-(d:ℝ)*5*log 2 - r/16) ≤ ∏ x ∈ s, p x (c s x) := by
    let a := s.filter fun x => c s x = true
    let b := s.filter fun x => ¬ c s x = true
    have ha : a.card ≤ d := hc _ (hw.2.2.1 s hs).2 s
    have hb : b.card ≤ r := (card_filter_le _ _).trans (hw.2.2.1 s hs).1.le
    have eq : (∏ x ∈ s, p x (c s x)) = (1/32:ℝ)^a.card * (31/32:ℝ)^b.card := by
      rw [← prod_filter_mul_prod_filter_not (s := s) (fun x => c s x = true)]
      congr 1
      · exact (prod_congr rfl (g := fun _ => (1/32:ℝ)) fun x hx => by
          simp [p,(mem_filter.mp hx).2]).trans (by simp [a])
      · exact (prod_congr rfl (g := fun _ => (31/32:ℝ)) fun x hx => by
          simp [p,(mem_filter.mp hx).2]).trans (by simp [b,div_pow])
    rw [eq,sub_eq_add_neg,exp_add]
    apply mul_le_mul _ _ (exp_pos _).le (by positivity)
    · rw [show -(d:ℝ)*5*log 2 = -(↑(d*5:ℕ)*log 2) by push_cast; ring,exp_neg,
        exp_natCast_mul,exp_log (by norm_num),Nat.mul_comm,pow_mul,← inv_pow]
      norm_num
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) ha
    · rw [show -((r:ℝ)/16) = r * (-(1/16:ℝ)) by ring,exp_natCast_mul]
      refine (pow_le_pow_left₀ (exp_pos _).le ?_ r).trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hb)
      rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
      linarith [add_one_le_exp (1/16)]
  have t := (sum_le_sum low).trans h
  rw [sum_const,nsmul_eq_mul,mul_comm (F.card:ℝ)] at t
  have e := exp_le_exp.mp (le_of_mul_le_mul_right t (Nat.cast_pos.mpr (card_pos.mpr hw.2.1)))
  nlinarith [Real.log_two_gt_d9,Real.log_two_lt_d9,show (0:ℝ) ≤ d by positivity,
    show (0:ℝ) ≤ r by positivity]


omit [Fintype X] in
theorem island_proper_floor (A T : Finset X) (hd : Disjoint A T)
    {δ : ℝ} {μ : Measure ↥(island A)} (hc : IsFracCover (island A) (island A) (1/4) δ μ) :
    δ * T.card ≤ 1 := by
  have := hc.1
  have : Nonempty ↥(island A) := nonempty_of_isProbabilityMeasure μ
  obtain ⟨g,J,hj,hb,he⟩ := common_outcome μ T
    (fun x => errorBall (island A) (FinDist.dirac x) (pointConcept x) (1/4))
    (fun _ => measurableSet_errorBall _ _ _ _) (δ := δ)
    (fun x hx => hc.2 _ (Or.inr ⟨x,disjoint_right.mp hd hx,rfl⟩) _)
  have f (x) (hx : x ∈ J) : g.val x = true := by
    have e : trueErr (FinDist.dirac x) (pointConcept x) g.val ≤ 1/4 := he x hx
    rw [trueErr_dirac] at e
    by_contra h
    simp [pointConcept,h] at e
    norm_num at e
  have a : J.card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    rcases g.property with b|⟨z,_,e⟩
    · have h := b x (disjoint_right.mp hd (hj hx))
      rw [f x hx] at h
      contradiction
    · have u := f x hx
      have v := f y hy
      simp [e,pointConcept] at u v
      exact u.trans v.symm
  exact hb.trans (by exact_mod_cast a)

section SpecAuditWitnesses

theorem cd_three_separation (B : ℝ) :
    ∃ (n : ℕ) (A : Finset (Fin n)) (i : ListExists (island A) Set.univ)
      (p : ListExists (island A) (island A)),
      CDexact (island A) 3 ∧ HallLE (island A) 769 ∧ PRDim i ≤ 295296 ∧
        B < PRDim p ∧ PRDim i < PRDim p := by
  classical
  let b := max B 295296
  obtain ⟨n,hn⟩ := exists_nat_gt (4/3 * exp (b * log 2))
  obtain ⟨A,_,ha⟩ := exists_subset_card_eq
    (show 3 ≤ (univ : Finset (Fin (n+3))).card by simp)
  have sparse : HallLE (island A) 769 := by
    have a := sparse_hall (C := island A) 3 (by
      intro c hc s
      rcases hc with h|⟨x,_,rfl⟩
      · apply le_trans _ ha.le
        apply card_le_card
        intro x hx
        by_contra hn
        have := (mem_filter.mp hx).2
        rw [h _ hn] at this
        contradiction
      · have : (s.filter fun y => pointConcept x y = true) ⊆ {x} := by
          intro y hy
          simpa [pointConcept] using (mem_filter.mp hy).2
        exact (card_le_card this).trans (by simp))
    norm_num at a
    exact a
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < A.card)
  have ht : (island A).Nontrivial := by
    refine ⟨fun _ => false,Or.inl (by simp),pointConcept x,Or.inl ?_,?_⟩
    · intro y hy
      have h : y ≠ x := by rintro rfl; contradiction
      simp [pointConcept,h]
    · intro h
      simpa [pointConcept] using congrFun h x
  obtain ⟨i,hi⟩ := finite_dimension_le_hall ht sparse
  have : Nonempty ↥(island A) := ht.nonempty.to_subtype
  have e : Set.range (fun c : ↥(island A) => c.val) = island A := by ext; simp
  have l := enumeration (fun c : ↥(island A) => c.val) e.subset
  rw [e] at l
  let p : ListExists (island A) (island A) := ⟨_,l⟩
  obtain ⟨_,hl⟩ := listSize_spec p
  obtain ⟨_,hc⟩ := list_prior hl
  have h := island_proper_floor A (univ \ A) (disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h) hc
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,ha,Nat.add_sub_cancel] at h
  have hk : (0:ℝ) < listSize p := Nat.cast_pos.mpr hl.1
  rw [div_mul_eq_mul_div,div_le_iff₀ hk] at h
  have bp : b < PRDim p := by
    rw [PRDim,lt_div_iff₀ (log_pos (by norm_num)),lt_log_iff_exp_lt hk]
    linarith
  exact ⟨_,A,i,p,island_cd_three A ha,sparse,by linarith,(le_max_left _ _).trans_lt bp,
    lt_of_le_of_lt (by linarith [show (295296:ℝ) ≤ b from le_max_right _ _]) bp⟩

end SpecAuditWitnesses


end Sparse

section Gibbs

/-- Average the cylinder guarantee over ordered subsamples with replacement.
The exponential kernel dominates the resulting consistency probability. -/
lemma gibbs_partition {n m : ℕ} (hn : 0 < (n:ℝ)) {r δ : ℝ} (hr : n*r = m)
    (w : (X → Bool) → ℝ) (hw : ∀ h, 0 < w h) (c : X → Bool)
    (hp : ∀ s : Finset X, s.card ≤ m → δ ≤ ∑ h, w h * if Fits c h s then 1 else 0)
    (x : Fin n → X) :
    δ ≤ ∑ h, w h * exp (-r * empErrCount (fun i => (x i,c (x i))) h) := by
  let s := fun f : Fin m → Fin n => univ.image (x ∘ f)
  let a := fun (h : X → Bool) (i : Fin n) => if h (x i) = c (x i) then (1:ℝ) else 0
  have eq (h : X → Bool) (f : Fin m → Fin n) :
      (if Fits c h (s f) then (1:ℝ) else 0) = ∏ j, a h (f j) := by
    have e : Fits c h (s f) ↔ ∀ j, h (x (f j)) = c (x (f j)) := by simp [Fits,s]
    simp only [e]
    split_ifs with h'
    · simp [a,h']
    · push Not at h'
      obtain ⟨j,hj⟩ := h'
      exact (prod_eq_zero (mem_univ j) (by simp [a,hj])).symm
  have hsum (h : X → Bool) :
      (∑ f : Fin m → Fin n, if Fits c h (s f) then (1:ℝ) else 0) ≤
        (n:ℝ)^m * exp (-r * empErrCount (fun i => (x i,c (x i))) h) := by
    simp_rw [eq]
    rw [← Fintype.prod_sum (fun (_ : Fin m) => a h),prod_const,card_univ,Fintype.card_fin]
    let t : ℝ := empErrCount (fun i => (x i,c (x i))) h
    have e : (∑ i, a h i) + t = n := by
      unfold t empErrCount
      rw [card_eq_sum_ones,Nat.cast_sum,sum_filter,← sum_add_distrib]
      calc
        _ = ∑ _ : Fin n, (1:ℝ) := by
          refine sum_congr rfl fun i _ => ?_
          unfold a; split_ifs <;> simp only [Nat.cast_one,zero_add,add_zero]; grind
        _ = _ := by simp
    have b : ∑ i, a h i ≤ (n:ℝ)*exp (-t/n) := by
      have u := mul_le_mul_of_nonneg_left (add_one_le_exp (-t/n)) hn.le
      rw [mul_add,mul_div_cancel₀ _ hn.ne'] at u
      linarith
    refine (pow_le_pow_left₀ (sum_nonneg fun i _ => by unfold a; split <;> norm_num) b m).trans ?_
    rw [mul_pow,← exp_natCast_mul,← hr,show (n:ℝ)*r*(-t/n) = -r*t by field_simp]
  apply le_of_mul_le_mul_left _ (pow_pos hn m)
  calc
    _ = ∑ _ : Fin m → Fin n, δ := by simp [nsmul_eq_mul]
    _ ≤ ∑ f : Fin m → Fin n, ∑ h, w h * if Fits c h (s f) then 1 else 0 :=
      sum_le_sum fun f _ => hp _ (card_image_le.trans (by simp))
    _ ≤ _ := by
      rw [sum_comm,mul_sum]
      refine sum_le_sum fun h _ => ?_
      rw [← mul_sum,mul_left_comm ((n:ℝ)^m)]
      exact mul_le_mul_of_nonneg_left (hsum h) (hw h).le


omit [Fintype X] in
/-- Weighted finite exponential mechanism with an empirical partition bound.
The calculation for each hypothesis follows Paper05.finite_admits_proper_pureDP. -/
theorem weighted_accuracy {α β : ℝ} (hβ0 : 0 < β) [MeasurableSpace X] [DiscreteMeasurableSpace X]
    {Ω : Type} [Fintype Ω] [Nonempty Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {C H : Set (X → Bool)} (fout : Ω → X → Bool) (hout : ∀ i, fout i ∈ H)
    {n : ℕ} {r δ ε : ℝ} (hr0 : 0 < r) (hd : 0 < δ) (hε : 2*r ≤ ε)
    (w : Ω → ℝ) (hw : ∀ h, 0 < w h)
    (hp : ∀ c ∈ C, ∀ x : Fin n → X,
      δ ≤ ∑ j, w j * exp (-r * empErrCount (fun i => (x i,c (x i))) (fout j)))
    (htail : (∑ ω, w ω)/δ * exp (-(n * (α * (1 - exp (-r))))) ≤ β) :
    ∃ A, PACAt C H n ε α β A := by
  classical
  have hη_pos : 0 < 1 - exp (-r) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have hη_le1 : 1 - exp (-r) ≤ 1 := by linarith [exp_pos (-r)]
  let score := fun (S : Fin n → X × Bool) (g : Ω) =>
    log (w g) / r - empErrCount S (fout g)
  let M := expMechPMF score 1 (2*r)
  have dp : PureDP (fun S => (M S).toMeasure) HammingAdj (2*r) := by
    refine expMechPMF_pureDP (u := score) zero_lt_one (by positivity) ?_
    intro S S' hadj g
    unfold score
    rw [sub_sub_sub_cancel_left,abs_sub_comm]
    exact empErrCount_sensitivity hadj (fout g)
  let toSetC : Ω → ↥H := fun h => ⟨fout h,hout h⟩
  have hmeas_toSetC : Measurable toSetC := measurable_of_finite _
  let A := fun S => Measure.map toSetC (M S).toMeasure
  have hprob : ∀ S, IsProbabilityMeasure (A S) := fun S =>
    ⟨by rw [Measure.map_apply hmeas_toSetC MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine ⟨A,⟨hprob,by linarith,(dp.mono hε).postprocess_map hmeas_toSetC⟩,?_⟩
  intro c hc D
  set B := errorBall H D c α with hB_def
  have hBm : MeasurableSet B := measurableSet_errorBall _ _ _ _
  have hpmf_le : ∀ (f : Fin n → D.supp) (ω : Ω),
      let S : Fin n → X × Bool := fun i => ((f i).1, c (f i).1)
      M S ω ≤ ENNReal.ofReal (w ω / δ) *
        ENNReal.ofReal (exp (-r * (empErrCount S (fout ω) : ℝ))) := by
    intro f ω S
    unfold M expMechPMF boltzmannPMF
    simp only [PMF.ofFintype_apply]
    rw [← ENNReal.ofReal_mul (div_nonneg (hw ω).le hd.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have eq (g) : exp (2*r / (2*1) * score S g) = w g * exp (-r * empErrCount S (fout g)) := by
      unfold score
      rw [show 2*r/(2*1) = r by ring,mul_sub,mul_div_cancel₀ _ hr0.ne',sub_eq_add_neg,
        exp_add,exp_log (hw g),neg_mul]
    rw [eq,div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_left (mul_nonneg (hw _).le (exp_pos _).le) hd ?_
    unfold expPartition
    simp_rw [eq]
    exact hp c hc (fun i => (f i).val)
  -- Exact MGF calculation for a single hypothesis h under S ~ (D, c)^n.
  have hmgf : ∀ h : X → Bool,
      ∑ f : Fin n → D.supp,
        (∏ i : Fin n, D.weight (f i).1) *
          Real.exp (-r * (empErrCount (fun i => ((f i).1, c (f i).1)) h : ℝ)) =
        (1 - trueErr D c h * (1 - Real.exp (-r))) ^ n := by
    intro h
    have hprod_eq : ∀ f : Fin n → D.supp,
        (∏ i : Fin n, D.weight (f i).1) *
            Real.exp (-r * (empErrCount (fun i => ((f i).1, c (f i).1)) h : ℝ)) =
          ∏ i : Fin n, (D.weight (f i).1 *
            Real.exp (-r * if h (f i).1 ≠ c (f i).1 then (1 : ℝ) else 0)) := by
      intro f
      have hcnt :
          (empErrCount (fun i => ((f i).1, c (f i).1)) h : ℝ) =
            ∑ i : Fin n, if h (f i).1 ≠ c (f i).1 then (1 : ℝ) else 0 := by
        unfold empErrCount
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => by simp
      rw [hcnt, Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
    simp_rw [hprod_eq]
    rw [(Fintype.prod_sum (fun (_ : Fin n) (x : D.supp) =>
      D.weight x.1 * Real.exp (-r * if h x.1 ≠ c x.1 then (1 : ℝ) else 0))).symm]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    have hinner :
        ∑ x : D.supp,
            D.weight x.1 * Real.exp (-r * if h x.1 ≠ c x.1 then (1 : ℝ) else 0) =
          ∑ x ∈ D.supp,
            (D.weight x - D.weight x * (if h x ≠ c x then (1 : ℝ) else 0) *
              (1 - Real.exp (-r))) := by
      rw [Finset.univ_eq_attach,
        Finset.sum_attach D.supp (fun x =>
          D.weight x * Real.exp (-r * if h x ≠ c x then (1 : ℝ) else 0))]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : h x ≠ c x
      · simp [hx]; ring
      · simp [hx]
    rw [hinner, Finset.sum_sub_distrib, D.sum_weight, ← Finset.sum_mul]
    rfl
  -- Sum the single-hypothesis tails with their prior weights.
  have hbad_β : ∫⁻ S, A S Bᶜ ∂(sampleMeasure D c n) ≤ ENNReal.ofReal β := by
    rw [lintegral_sampleMeasure_of_measurableSingleton]
    have hrewrite : ∀ f : Fin n → D.supp,
        A (fun i => ((f i).1, c (f i).1)) Bᶜ =
          ∑ ω : Ω,
            if α < trueErr D c (fout ω) then
              M (fun i => ((f i).1, c (f i).1)) ω
            else 0 := by
      intro f
      rw [Measure.map_apply hmeas_toSetC hBm.compl, PMF.toMeasure_apply_fintype]
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases hω : α < trueErr D c (fout ω)
      · have hmem : toSetC ω ∉ B := by simp [hB_def, errorBall, toSetC, hω]
        simp [hω, hmem]
      · have hmem : toSetC ω ∈ B := by
          simp only [hB_def, errorBall, Set.mem_ofPred_eq, toSetC]
          linarith
        simp [hω, hmem]
    simp_rw [hrewrite, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm_ω : ∀ ω : Ω,
        ∑ f : Fin n → D.supp,
          ENNReal.ofReal (∏ i : Fin n, D.weight (f i).1) *
            (if α < trueErr D c (fout ω) then
              M (fun i => ((f i).1, c (f i).1)) ω
            else 0) ≤
          ENNReal.ofReal (w ω / δ * Real.exp (-((n : ℝ) * (α * (1 - Real.exp (-r)))))) := by
      intro ω
      by_cases hω : α < trueErr D c (fout ω)
      · simp only [hω, ↓reduceIte]
        have hstep1 :
            ∑ f : Fin n → D.supp,
              ENNReal.ofReal (∏ i : Fin n, D.weight (f i).1) *
                M (fun i => ((f i).1, c (f i).1)) ω ≤
              ENNReal.ofReal (w ω / δ * ∑ f : Fin n → D.supp,
                (∏ i : Fin n, D.weight (f i).1) *
                  Real.exp (-r *
                    (empErrCount (fun i => ((f i).1, c (f i).1)) (fout ω) : ℝ))) := by
          rw [ENNReal.ofReal_mul (div_nonneg (hw ω).le hd.le),
            ENNReal.ofReal_sum_of_nonneg (fun f _ =>
              mul_nonneg (prod_weight_nonneg D f) (Real.exp_nonneg _)),mul_sum]
          refine Finset.sum_le_sum fun f _ => ?_
          rw [ENNReal.ofReal_mul (prod_weight_nonneg D f)]
          rw [mul_left_comm]
          exact mul_le_mul_right (hpmf_le f ω) _
        refine hstep1.trans ?_
        rw [hmgf (fout ω)]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (div_nonneg (hw ω).le hd.le))
        have hp_le1 : trueErr D c (fout ω) ≤ 1 := trueErr_le_one D c (fout ω)
        have hbase_nn : 0 ≤ 1 - trueErr D c (fout ω) * (1 - Real.exp (-r)) := by
          have : trueErr D c (fout ω) * (1 - Real.exp (-r)) ≤ 1 * 1 :=
            mul_le_mul hp_le1 hη_le1 hη_pos.le zero_le_one
          linarith
        have hbase_le :
            1 - trueErr D c (fout ω) * (1 - Real.exp (-r)) ≤
              Real.exp (-(α * (1 - Real.exp (-r)))) := by
          have h1 : 1 - trueErr D c (fout ω) * (1 - Real.exp (-r)) ≤
              1 - α * (1 - Real.exp (-r)) := by
            have := mul_le_mul_of_nonneg_right hω.le hη_pos.le
            linarith
          exact h1.trans (by linarith [Real.add_one_le_exp (-(α * (1 - Real.exp (-r))))])
        calc
          (1 - trueErr D c (fout ω) * (1 - Real.exp (-r))) ^ n
            ≤ (Real.exp (-(α * (1 - Real.exp (-r))))) ^ n :=
              pow_le_pow_left₀ hbase_nn hbase_le n
          _ = Real.exp (-((n : ℝ) * (α * (1 - Real.exp (-r))))) := by
              rw [← Real.exp_natCast_mul]
              congr 1; ring
      · simp only [hω, ↓reduceIte, mul_zero, Finset.sum_const_zero]
        exact zero_le
    refine (sum_le_sum (fun ω _ => hterm_ω ω)).trans ?_
    have hsum : ∑ ω, w ω / δ = (∑ ω, w ω)/δ := by rw [← sum_div]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ => mul_nonneg
      (div_nonneg (hw ω).le hd.le) (exp_pos _).le),← sum_mul,hsum]
    exact ENNReal.ofReal_le_ofReal htail
  -- Convert complement upper bound to errorBall lower bound via exact finite sum.
  have hsum_one :
      (∫⁻ S, A S B ∂(sampleMeasure D c n)) + (∫⁻ S, A S Bᶜ ∂(sampleMeasure D c n)) = 1 := by
    have h1 : ∀ S : Fin n → X × Bool, A S B + A S Bᶜ = 1 := fun S => by
      have := hprob S
      rw [measure_add_measure_compl hBm, measure_univ]
    have h2 : ∫⁻ _S, (1 : ℝ≥0∞) ∂(sampleMeasure D c n) = 1 := by simp
    rw [← h2, lintegral_sampleMeasure_of_measurableSingleton,
      lintegral_sampleMeasure_of_measurableSingleton,
      lintegral_sampleMeasure_of_measurableSingleton, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← mul_add, h1]
  have hbad_ne_top : (∫⁻ S, A S Bᶜ ∂(sampleMeasure D c n)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbad_β
  rw [ENNReal.eq_sub_of_add_eq hbad_ne_top hsum_one, ENNReal.ofReal_sub 1 hβ0.le, ENNReal.ofReal_one]
  exact tsub_le_tsub_left hbad_β 1



omit [Fintype X] in
theorem weighted_mechanism [MeasurableSpace X] [DiscreteMeasurableSpace X]
    {Ω : Type} [Fintype Ω] [Nonempty Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {C H : Set (X → Bool)} (fout : Ω → X → Bool) (hout : ∀ i, fout i ∈ H)
    {n : ℕ} {r δ ε : ℝ} (hr0 : 0 < r) (hd : 0 < δ) (hε : 2*r ≤ ε)
    (w : Ω → ℝ) (hw : ∀ h, 0 < w h)
    (hp : ∀ c ∈ C, ∀ x : Fin n → X,
      δ ≤ ∑ j, w j * exp (-r * empErrCount (fun i => (x i,c (x i))) (fout j)))
    (htail : (∑ ω, w ω)/δ * exp (-(n * (1/4 * (1 - exp (-r))))) ≤ 1/4) :
    ∃ A, Learns C H n ε A := by
  simpa only [PACAt,Learns,show (1:ℝ)-1/4 = 3/4 by norm_num] using
    weighted_accuracy (α := 1/4) (β := 1/4) (by norm_num) fout hout hr0 hd hε w hw hp htail

/-- The cylinder prior suffices for improper learning. -/
theorem gibbs_learner [MeasurableSpace X] [DiscreteMeasurableSpace X]
    {C : Set (X → Bool)} {n m : ℕ} (hn : 0 < (n:ℝ)) {r δ ε : ℝ} (hr : n*r = m)
    (hr0 : 0 < r) (hd : 0 < δ) (hε : 2*r ≤ ε)
    (w : (X → Bool) → ℝ) (hw : ∀ h, 0 < w h) (he : ∑ h, w h = 1)
    (hp : ∀ c ∈ C, ∀ s : Finset X, s.card ≤ m → δ ≤ ∑ h, w h * if Fits c h s then 1 else 0)
    (htail : 1/δ * exp (-(n * (1/4 * (1 - exp (-r))))) ≤ 1/4) :
    ∃ A, Learns C Set.univ n ε A := by
  exact weighted_mechanism id (fun _ => trivial) hr0 hd hε w hw
    (fun c hc => gibbs_partition hn hr w hw c (hp c hc)) (by rw [he]; exact htail)

theorem fixed_hall_private [MeasurableSpace X] [DiscreteMeasurableSpace X]
    {C : Set (X → Bool)} (k : ℕ) (hk : 16 ≤ k)
    (hn : 64*k ≤ Fintype.card X) (noHall : ¬ ∃ F c, HallWitness C (8*k) F c ∧ F.biUnion id = univ ∧
      F.card = 4 * Fintype.card X * 2^k)
    {ε : ℝ} (he : 0 < ε) (he1 : ε ≤ 1) :
    let n := ⌈64 * (k:ℝ) / ε⌉₊
    ∃ A, Learns C Set.univ n ε A ∧ (n:ℝ)*ε ≤ 800*k := by
  classical
  have hk' : (16:ℝ) ≤ k := by exact_mod_cast hk
  · obtain ⟨w,hw,hs,hp⟩ := finite_hall_prior k (by omega) hn noHall
    let n := ⌈64 * (k:ℝ) / ε⌉₊
    have low : 64*(k:ℝ) ≤ n*ε := (div_le_iff₀ he).mp (Nat.le_ceil _)
    have np : 0 < (n:ℝ) := pos_of_mul_pos_left (by linarith : 0 < (n:ℝ)*ε) he.le
    let r := 4*(k:ℝ)/n
    have rp : 0 < r := div_pos (by linarith) np
    have er : (n:ℝ)*r = 4*k := mul_div_cancel₀ _ np.ne'
    have rε : 16*r ≤ ε := by apply le_of_mul_le_mul_left _ np; nlinarith
    have tail : 9/10*r ≤ 1 - exp (-r) := by
      rw [exp_neg,le_sub_comm,inv_le_iff_one_le_mul₀ (exp_pos _)]
      nlinarith [mul_le_mul_of_nonneg_right (add_one_le_exp r)
        (by linarith : 0 ≤ 1-9/10*r)]
    have expb : 1/((1/2:ℝ)^k / 4) * exp (-(n * (1/4 * (1 - exp (-r))))) ≤ 1/4 := by
      rw [one_div,inv_mul_le_iff₀ (by positivity)]
      have b : (1/4:ℝ)*((1/2)^k/4) = exp (-(k*log 2 + 4*log 2)) := by
        rw [exp_neg,exp_add,exp_natCast_mul,show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,
          exp_natCast_mul,exp_log (by norm_num),one_div,one_div,inv_pow]
        ring
      rw [mul_comm _ (1/4:ℝ),b,exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_left tail np.le,Real.log_two_lt_d9]
    obtain ⟨A,hA⟩ := gibbs_learner np (by push_cast; exact er : (n:ℝ)*r = ((4*k:ℕ):ℝ))
      rp (by positivity : 0 < (1/2:ℝ)^k / 4) (by linarith : 2*r ≤ ε) w hw hs hp expb
    refine ⟨A,hA,?_⟩
    have u : (n:ℝ) < 64*k/ε+1 := Nat.ceil_lt_add_one (by positivity)
    have b := mul_lt_mul_of_pos_right u he
    rw [add_mul,div_mul_cancel₀ _ he.ne'] at b
    linarith

theorem finite_hall_private [MeasurableSpace X] [DiscreteMeasurableSpace X]
    {C : Set (X → Bool)} (k : ℕ) (hk : 16 ≤ k)
    (noHall : ¬ ∃ F c, HallWitness C (8*k) F c ∧ F.biUnion id = univ ∧
      F.card = 4 * Fintype.card X * 2^k)
    {ε : ℝ} (he : 0 < ε) (he1 : ε ≤ 1) :
    ∃ n A, Learns C Set.univ n ε A ∧ (n:ℝ)*ε ≤ 800*k := by
  classical
  have hk' : (16:ℝ) ≤ k := by exact_mod_cast hk
  by_cases hn : 64*k ≤ Fintype.card X
  · exact ⟨_,fixed_hall_private k hk hn noHall he he1⟩
  · have full := finite_normalized_upper (univ : Finset (X → Bool)) univ_nonempty he he1
    rw [coe_univ] at full
    obtain ⟨n,A,hA,hb⟩ := full
    refine ⟨n,A,⟨hA.1,fun c _ => hA.2 c trivial⟩,?_⟩
    rw [card_univ,Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat,
      log_mul (by norm_num) (by positivity),log_pow,show (4:ℝ) = 2^2 by norm_num,log_pow] at hb
    norm_num only [Nat.cast_ofNat] at hb
    have x : (Fintype.card X:ℝ) ≤ 64*k := by exact_mod_cast le_of_not_ge hn
    nlinarith [Real.log_two_lt_d9,show (0:ℝ) ≤ Fintype.card X by positivity]

theorem finite_normalized_le_hall [MeasurableSpace X] [DiscreteMeasurableSpace X]
    {C : Set (X → Bool)} (ht : C.Nontrivial) {B ε : ℝ} (hb : HallLE C B)
    (he : 0 < ε) (he1 : ε ≤ 1) :
    ∃ l : Learnable C Set.univ ε, samples l * ε ≤ 12800 * B := by
  classical
  let k := ⌊B⌋₊ + 15
  have b := hb.2.1 ht
  have hk : 16 ≤ k := Nat.add_le_add_right (Nat.le_floor (by simpa using b : ((1:ℕ):ℝ) ≤ B)) 15
  have ek : (k:ℝ) = ⌊B⌋₊ + (15:ℝ) := by unfold k; push_cast; rfl
  obtain ⟨n,A,hA,hn⟩ := finite_hall_private (C := C) k hk (by
    rintro ⟨F,c,h,_,_⟩
    have e := hb.2.2 _ F c h
    push_cast at e
    linarith [Nat.lt_floor_add_one B]) he he1
  let l : Learnable C Set.univ ε := ⟨n,A,hA⟩
  have h : samples l ≤ n := Nat.find_min' l ⟨A,hA⟩
  exact ⟨l,(mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) he.le).trans
    (hn.trans (by linarith [Nat.floor_le hb.1]))⟩


/-- Both upper bounds with their reverse Hall inequalities, at the same
nontrivial class and privacy parameter. -/
theorem finite_hall_equivalence [MeasurableSpace X] [DiscreteMeasurableSpace X]
    {C : Set (X → Bool)} (ht : C.Nontrivial) {B ε : ℝ} (hb : HallLE C B)
    (he : 0 < ε) (he1 : ε ≤ 1) :
    ∃ (l : ListExists C Set.univ) (i : Learnable C Set.univ ε),
      PRDim l ≤ 384 * B ∧ samples i * ε ≤ 12800 * B ∧
      HallLE C (1024 * PRDim l) ∧ HallLE C (1024 * (samples i * ε)) := by
  obtain ⟨l,hl⟩ := finite_dimension_le_hall ht hb
  obtain ⟨i,hi⟩ := finite_normalized_le_hall ht hb he he1
  exact ⟨l,i,hl,hi,hall_le_dimension l ht,hall_le_normalized i ht⟩

section SpecAuditWitnesses

theorem cd_two_collapse {ε : ℝ} (he : 0 < ε) (he1 : ε ≤ 1) :
    let C := (Set.univ : Set (Fin 2 → Bool))
    CDexact C 2 ∧ HallLE C 2 ∧
    ∃ (l : ListExists C Set.univ) (i : Learnable C Set.univ ε),
      PRDim l ≤ 2 ∧ samples i * ε ≤ 12 * log 16 + 1 ∧
      HallLE C (1024 * PRDim l) ∧ HallLE C (1024 * (samples i * ε)) := by
  classical
  intro C
  have ht : C.Nontrivial := ⟨fun _ => false,trivial,fun _ => true,trivial,
    fun h => Bool.false_ne_true (congrFun h 0)⟩
  have hb : HallLE C 2 := by
    refine ⟨by norm_num,by norm_num,fun r F c hw => ?_⟩
    obtain ⟨s,hs⟩ := hw.2.1
    rw [← (hw.2.2.1 s hs).1]
    exact_mod_cast (show s.card ≤ 2 by simpa using card_le_univ s)
  have full := finite_normalized_upper (univ : Finset (Fin 2 → Bool)) univ_nonempty he he1
  rw [coe_univ] at full
  obtain ⟨n,A,hA,hn⟩ := full
  let i : Learnable C Set.univ ε := ⟨n,A,hA⟩
  have l0 := enumeration (id : (Fin 2 → Bool) → Fin 2 → Bool) (Set.subset_univ _)
  rw [Set.range_id] at l0
  let l : ListExists C Set.univ := ⟨_,l0⟩
  refine ⟨cd_two,hb,l,i,?_,?_,hall_le_dimension l ht,hall_le_normalized i ht⟩
  · have a : listSize l ≤ Fintype.card (Fin 2 → Bool) := Nat.find_min' l l0
    obtain ⟨_,hl⟩ := listSize_spec l
    have e : (listSize l:ℝ) ≤ 2^2 := by exact_mod_cast (by simpa using a : listSize l ≤ 2^2)
    have b := log_le_log (Nat.cast_pos.mpr hl.1) e
    rw [log_pow] at b
    rw [PRDim,div_le_iff₀ (log_pos (by norm_num))]
    simpa using b
  · have a : samples i ≤ n := Nat.find_min' i ⟨A,hA⟩
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr a) he.le).trans ?_
    norm_num at hn
    exact hn

theorem cd_three_sample_separation (B : ℝ) {ε : ℝ} (he : 0 < ε) (he1 : ε ≤ 1) :
    ∃ (n : ℕ) (A : Finset (Fin n)) (i : Learnable (island A) Set.univ ε)
      (p : Learnable (island A) (island A) ε),
      CDexact (island A) 3 ∧ samples i * ε ≤ 9843200 ∧ B < samples p * ε ∧
      samples i < samples p := by
  classical
  obtain ⟨n,A,_,l,hcd,hb,_,hl,_⟩ := cd_three_separation (10 * max B 9843200)
  have ne : Nonempty (Fin n) := by
    by_contra! h
    have b := hcd.1.2.2 _ (fair_bound _ _ 0 (Or.inr (by simp)))
    norm_num at b
  have ht : (island A).Nontrivial := by
    obtain ⟨x⟩ := ne
    refine ⟨fun _ => false,Or.inl (by simp),pointConcept x,?_,?_⟩
    · by_cases hx : x ∈ A
      · exact Or.inl fun y hy => by
          have h : y ≠ x := by rintro rfl; contradiction
          simp [pointConcept,h]
      · exact Or.inr ⟨x,hx,rfl⟩
    · intro h
      simpa [pointConcept] using congrFun h x
  obtain ⟨i,hi⟩ := finite_normalized_le_hall ht hb he he1
  have p : Learnable (island A) (island A) ε :=
    (proper_iff_finite ht.nonempty he).mpr (Set.toFinite _)
  have hp := dimension_le_normalized p l ht
  have b : max B 9843200 < samples p * ε := by linarith
  refine ⟨n,A,i,p,hcd,by linarith,(le_max_left _ _).trans_lt b,?_⟩
  apply (Nat.cast_lt (α := ℝ)).mp
  exact lt_of_mul_lt_mul_right (by linarith [le_max_right B 9843200] :
    samples i * ε < samples p * ε) he.le

end SpecAuditWitnesses


end Gibbs

section Communication

/-- Uniform finite public randomness, a b-bit alphabet, worst-case error 1/3.
Unused messages and repetitions of a deterministic strategy are allowed. -/
def OneWay (C : Set (X → Bool)) (b : ℕ) : Prop :=
  ∃ (N : ℕ) (_ : 0 < N) (E : Fin N → ↥C → Fin (2^b))
    (D : Fin N → Fin (2^b) → X → Bool),
    ∀ c : ↥C, ∀ x, (∑ j, if D j (E j c) x ≠ c.val x then (1:ℝ) else 0) ≤ N/3

omit [Fintype X] [DecidableEq X] in
lemma weighted_hit {Y I : Type} [MeasurableSpace Y] [Nonempty Y] [Fintype Y] [Fintype I]
    (μ : Measure Y) [IsProbabilityMeasure μ] (E : I → Set Y)
    (hm : ∀ i, MeasurableSet (E i)) {δ : ℝ} (he : ∀ i, ENNReal.ofReal δ ≤ μ (E i))
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ y, δ * (∑ i, w i) ≤ ∑ i, (E i).indicator (fun _ => w i) y := by
  let f := fun i => (E i).indicator (fun _ => w i)
  obtain ⟨y,_,hy⟩ := univ.exists_max_image (fun z => ∑ i, f i z) univ_nonempty
  have hi : ∀ i ∈ univ, Integrable (f i) μ := fun i _ =>
    (integrable_const _).indicator (hm i)
  refine ⟨y,?_⟩
  calc
    _ ≤ ∑ i, ∫ z, f i z ∂μ := by
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      unfold f
      rw [integral_indicator (hm i),setIntegral_const,smul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        ((ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).mp (he i)) (hw i)
    _ = ∫ z, ∑ i, f i z ∂μ := (integral_finsetSum univ hi).symm
    _ ≤ ∫ _z, ∑ i, f i y ∂μ :=
      integral_mono (integrable_finsetSum _ hi) (integrable_const _) fun z => hy z (mem_univ _)
    _ = _ := by simp [f]

omit [DecidableEq X] in
lemma decoder_pool {C : Set (X → Bool)} [Fintype ↥C] {K : ℕ}
    {ν : Measure (Fin K → ↥(Set.univ : Set (X → Bool)))}
    (hl : ListCover C Set.univ K ν) (D : ↥C → FinDist X)
    (w : ↥C → ℝ) (hw : ∀ c, 0 ≤ w c) (t : ℕ) :
    ∃ L : Fin (t*K) → X → Bool,
      (∑ c : ↥C, if ∀ j, ¬ trueErr (D c) c.val (L j) ≤ 1/4 then w c else 0) ≤
        (1/4:ℝ)^t * ∑ c, w c := by
  classical
  induction t with
  | zero => exact ⟨fun _ _ => false,by simp⟩
  | succ t ih =>
    obtain ⟨L,hL⟩ := ih
    let u := fun c : ↥C => if ∀ j, ¬ trueErr (D c) c.val (L j) ≤ 1/4 then w c else 0
    have hu (c) : 0 ≤ u c := by unfold u; split; exact hw _; exact le_rfl
    let E := fun c : ↥C => ⋃ j : Fin K,
      (fun l : Fin K → ↥(Set.univ : Set (X → Bool)) => l j) ⁻¹' errorBall Set.univ (D c) c.val (1/4)
    have := hl.2.1
    obtain ⟨l,h⟩ := weighted_hit ν E
      (fun c => MeasurableSet.iUnion fun j => (measurable_pi_apply j) (measurableSet_errorBall _ _ _ _))
      (fun c => hl.2.2 _ c.property _) u hu
    rw [Nat.succ_mul]
    let g := Fin.append L (fun j => (l j).val)
    refine ⟨g,?_⟩
    calc
      _ ≤ ∑ c, (u c - (E c).indicator (fun _ => u c) l) := by
        refine sum_le_sum fun c _ => ?_
        by_cases e : l ∈ E c
        · rw [Set.indicator_of_mem e,sub_self]
          obtain ⟨j,hj⟩ := Set.mem_iUnion.mp e
          have a : trueErr (D c) c.val (g (Fin.natAdd (t*K) j)) ≤ 1/4 := by
            rw [show g _ = (l j).val from Fin.append_right _ _ _]; exact hj
          rw [ite_eq_right (fun b => b _ a)]
        · rw [Set.indicator_of_notMem e,sub_zero]
          split_ifs with a
          · unfold u
            rw [ite_eq_left (fun j b => a (Fin.castAdd K j) (by
              unfold g; rw [Fin.append_left]; exact b))]
          · exact hu _
      _ ≤ _ := by
        rw [sum_sub_distrib,pow_succ]
        change (∑ c, u c) ≤ _ at hL
        linarith


omit [DecidableEq X] in
lemma weighted_protocol [Nonempty X] {C : Set (X → Bool)} [Fintype ↥C]
    {K b : ℕ} {ν : Measure (Fin K → ↥(Set.univ : Set (X → Bool)))}
    (hl : ListCover C Set.univ K ν) (hk : 3*K ≤ 2^b)
    (w : ↥C → X → ℝ) (hw : ∀ c x, 0 < w c x) :
    ∃ (E : ↥C → Fin (2^b)) (L : Fin (2^b) → X → Bool),
      (∑ c, ∑ x, w c x * if L (E c) x ≠ c.val x then (1:ℝ) else 0) ≤
        17/64 * ∑ c, ∑ x, w c x := by
  classical
  let W := fun c => ∑ x, w c x
  have hp (c) : 0 < W c := sum_pos (fun _ _ => hw _ _) univ_nonempty
  let D := fun c => (⟨univ,fun x => w c x / W c,fun x => (div_pos (hw _ _) (hp _)).le,
    fun x h => (h (mem_univ x)).elim,by rw [← sum_div]; exact div_self (hp c).ne'⟩ : FinDist X)
  obtain ⟨L,hL⟩ := decoder_pool hl D W (fun c => (hp c).le) 3
  have hK := hl.1
  have : Nonempty (Fin (3*K)) := ⟨⟨0,by omega⟩⟩
  let a := fun c : ↥C => fun j => trueErr (D c) c.val (L j)
  choose e _ he using fun c => univ.exists_min_image (a c) univ_nonempty
  let g := Fin.castLE hk
  have hg : Function.Injective g := fun i j h => Fin.ext (congrArg (fun z : Fin (2^b) => z.val) h)
  refine ⟨g ∘ e,L ∘ Function.invFun g,?_⟩
  calc
    _ ≤ ∑ c : ↥C, (1/4 * W c +
        if ∀ j, ¬ trueErr (D c) c.val (L j) ≤ 1/4 then W c else 0) := by
      refine sum_le_sum fun c _ => ?_
      simp only [Function.comp_apply,Function.leftInverse_invFun hg (e c)]
      have eq : (∑ x, w c x * if L (e c) x ≠ c.val x then (1:ℝ) else 0) =
          a c (e c) * W c := by
        simp only [a,trueErr,D,div_mul_eq_mul_div,← sum_div,div_mul_cancel₀ _ (hp c).ne']
      rw [eq]
      split_ifs with h
      · have u : a c (e c) ≤ 1 := trueErr_le_one _ _ _
        nlinarith [hp c]
      · push Not at h
        obtain ⟨j,hj⟩ := h
        rw [add_zero]
        exact mul_le_mul_of_nonneg_right ((he c _ (mem_univ j)).trans hj) (hp c).le
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum]
      unfold W at *
      linarith

omit [DecidableEq X] in
theorem list_one_way [Nonempty X] {C : Set (X → Bool)} [Fintype ↥C]
    {K b : ℕ} {ν : Measure (Fin K → ↥(Set.univ : Set (X → Bool)))}
    (hl : ListCover C Set.univ K ν) (hk : 3*K ≤ 2^b) : OneWay C b := by
  classical
  let M := Fintype.card ↥C * Fintype.card X
  let loss := fun (t : ℕ) (E : Fin t → ↥C → Fin (2^b))
    (D : Fin t → Fin (2^b) → X → Bool) (c : ↥C) (x : X) =>
      ∑ j, if D j (E j c) x ≠ c.val x then (1:ℝ) else 0
  have build (t : ℕ) :
      ∃ (E : Fin t → ↥C → Fin (2^b)) (D : Fin t → Fin (2^b) → X → Bool),
        (∑ c, ∑ x, exp (loss t E D c x / 10)) ≤ exp (M + t * (4/125:ℝ)) := by
    induction t with
    | zero =>
      refine ⟨Fin.elim0,Fin.elim0,?_⟩
      simpa [loss,M] using (show (M:ℝ) ≤ exp M by linarith [add_one_le_exp M])
    | succ t ih =>
      obtain ⟨E,D,ih⟩ := ih
      let w := fun c x => exp (loss t E D c x / 10)
      obtain ⟨e,d,h⟩ := weighted_protocol hl hk w (fun _ _ => exp_pos _)
      refine ⟨Fin.cons e E,Fin.cons d D,?_⟩
      have step (c : ↥C) (x : X) :
          exp (loss (t+1) (Fin.cons e E) (Fin.cons d D) c x / 10) ≤
            w c x + (3/25)*(w c x * if d (e c) x ≠ c.val x then (1:ℝ) else 0) := by
        have a : exp (1/10) ≤ 28/25 := by
          rw [← neg_neg (1/10:ℝ),exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
          linarith [add_one_le_exp (-(1/10))]
        have u : 0 ≤ w c x := (exp_pos _).le
        have eq : loss (t+1) (Fin.cons e E) (Fin.cons d D) c x =
            (if d (e c) x ≠ c.val x then 1 else 0) + loss t E D c x := by
          simp [loss,Fin.sum_univ_succ]
        rw [eq,add_div,exp_add]
        change _ * w c x ≤ _
        split_ifs
        · nlinarith
        · simp
      calc
        _ ≤ _ := sum_le_sum fun c _ => sum_le_sum fun x _ => step c x
        _ ≤ exp (4/125) * (∑ c, ∑ x, w c x) := by
          simp only [sum_add_distrib,← mul_sum]
          have u : 0 ≤ ∑ c, ∑ x, w c x := sum_nonneg fun _ _ =>
            sum_nonneg fun _ _ => (exp_pos _).le
          linarith [mul_le_mul_of_nonneg_right (add_one_le_exp (4/125)) u]
        _ ≤ exp (4/125) * exp (M + t * (4/125:ℝ)) :=
          mul_le_mul_of_nonneg_left ih (exp_pos _).le
        _ = _ := by rw [← exp_add,Nat.cast_succ]; ring_nf
  let N := 750*M+1
  obtain ⟨E,D,h⟩ := build N
  refine ⟨N,Nat.succ_pos _,E,D,fun c x => ?_⟩
  have u := (single_le_sum (f := fun y => exp (loss N E D c y/10))
    (fun _ _ => (exp_pos _).le) (mem_univ x)).trans
    ((single_le_sum (f := fun a => ∑ y, exp (loss N E D a y/10))
      (fun _ _ => sum_nonneg fun _ _ => (exp_pos _).le) (mem_univ c)).trans h)
  change loss N E D c x ≤ _
  have e : (N:ℝ) = 750*M+1 := by unfold N; push_cast; rfl
  linarith [exp_le_exp.mp u]


/-- General public coins. Only the pointwise error events need to be measurable. -/
def PublicCoin (C : Set (X → Bool)) (b : ℕ) : Prop :=
  ∃ (Y : Type) (_ : MeasurableSpace Y) (μ : Measure Y) (_ : IsProbabilityMeasure μ)
    (E : Y → ↥C → Fin (2^b)) (D : Y → Fin (2^b) → X → Bool),
    ∀ c : ↥C, ∀ x, MeasurableSet {y | D y (E y c) x ≠ c.val x} ∧
      μ {y | D y (E y c) x ≠ c.val x} ≤ ENNReal.ofReal (1/3)

def uniformSeed (n : ℕ) : Measure (Fin n) :=
  Measure.sum fun j => ENNReal.ofReal (1/(n:ℝ)) • Measure.dirac j

lemma seed_prob (n : ℕ) (hn : 0 < n) : IsProbabilityMeasure (uniformSeed n) := by
  constructor
  unfold uniformSeed
  rw [Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
  simp only [smul_apply,measure_univ,smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (by intros; positivity),sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one_div,div_self (by positivity),ENNReal.ofReal_one]

lemma seed_bound {n : ℕ} (hn : 0 < n) (p : Fin n → Prop) [DecidablePred p]
    (hp : (∑ j, if p j then (1:ℝ) else 0) ≤ n/3) :
    uniformSeed n {j | p j} ≤ ENNReal.ofReal (1/3) := by
  unfold uniformSeed
  rw [Measure.sum_apply _ (Set.toFinite _).measurableSet,tsum_fintype]
  have e : (∑ j, (if p j then (1:ℝ) else 0) / n) ≤ 1/3 := by
    rw [← sum_div,div_le_iff₀ (by positivity)]
    linarith
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal e)
  rw [ENNReal.ofReal_sum_of_nonneg (by intro j _; split <;> positivity)]
  exact sum_le_sum fun j _ => by by_cases h : p j <;> simp [h]

omit [Fintype X] [DecidableEq X] in
lemma finite_seed_coin {C : Set (X → Bool)} {b : ℕ} (p : OneWay C b) : PublicCoin C b := by
  obtain ⟨n,hn,E,D,h⟩ := p
  exact ⟨Fin n,inferInstance,uniformSeed n,seed_prob n hn,E,D,
    fun c x => ⟨(Set.toFinite _).measurableSet,seed_bound hn _ (h c x)⟩⟩

omit [Fintype X] [DecidableEq X] in
theorem public_coin_hall {C : Set (X → Bool)} {b : ℕ} (p : PublicCoin C b) :
    HallLE C (2048*b) := by
  classical
  obtain ⟨Y,m,μ,hμ,E,D,err⟩ := p
  let miss := fun (c : ↥C) x => {y | D y (E y c) x ≠ c.val x}
  let bad := fun (c : ↥C) x => (miss c x).indicator (1 : Y → ℝ)
  have integ (c x) : Integrable (bad c x) μ :=
    (integrable_const _).indicator (err c x).1
  have risk (c x) : (∫ y, bad c x y ∂μ) ≤ 1/3 := by
    unfold bad miss
    rw [integral_indicator_one (err c x).1,measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (err c x).2).trans
      (ENNReal.toReal_ofReal (by norm_num)).le
  refine ⟨by positivity,?_,?_⟩
  · rintro ⟨c,hc,d,hd,hcd⟩
    have hb : 1 ≤ b := by
      by_contra! h
      have bz : b = 0 := by omega
      subst b
      obtain ⟨x,hx⟩ := Function.ne_iff.mp hcd
      let i : ↥C := ⟨c,hc⟩
      let j : ↥C := ⟨d,hd⟩
      have a : (∫ _ : Y, (1:ℝ) ∂μ) ≤ ∫ y, bad i x y + bad j x y ∂μ := by
        refine integral_mono (integrable_const _) ((integ i x).add (integ j x)) fun y => ?_
        have eq : E y i = E y j := by apply Fin.ext; omega
        have e : i.val x ≠ j.val x := hx
        simp only [bad,miss,Set.indicator,Set.mem_ofPred_eq,Pi.one_apply,eq]
        split_ifs <;> grind
      rw [integral_add (integ i x) (integ j x)] at a
      simp only [integral_const,probReal_univ,one_smul] at a
      linarith [risk i x,risk j x]
    linarith [show (1:ℝ) ≤ b by exact_mod_cast hb]
  intro r F c hw
  obtain ⟨s₀,hs₀⟩ := hw.2.1
  let row : Finset X → ↥C := fun s => if h : c s ∈ C then ⟨c s,h⟩ else ⟨c s₀,(hw.2.2.1 _ hs₀).2⟩
  have er (s) (hs : s ∈ F) : (row s).val = c s := by simp [row,(hw.2.2.1 s hs).2]
  let step := fun (u : X → ℝ) (g : X → Bool) x =>
    u x + if g x then log (4/3) else -log (4/3)
  have update_eq (u : X → ℝ) (g : X → Bool) (x : X) (v : Bool) :
      odds (step u g) x v = odds u x v * (3/4 + 7/12 * if g x ≠ v then 1 else 0) := by
    cases v <;> cases e : g x <;>
      simp [odds,step,e,exp_add,exp_neg,exp_log] <;> ring
  let loss := fun (u : Finset X → X → ℝ) => ∑ s ∈ F, potential s (c s) (u s)
  have build (t : ℕ) : ∃ u : Finset X → X → ℝ, (F.image u).card ≤ (2^b)^t ∧
      loss u ≤ (17/18)^t * r * F.card := by
    induction t with
    | zero =>
      refine ⟨fun _ _ => 0,?_,?_⟩
      · rw [pow_zero]; apply card_le_one.mpr; simp only [mem_image]; grind
      · unfold loss
        rw [pow_zero,one_mul,mul_comm,← nsmul_eq_mul,← sum_const]
        exact sum_le_sum fun s hs => by simp [potential,odds,(hw.2.2.1 s hs).1]
    | succ t ih =>
      obtain ⟨u,hc,h⟩ := ih
      let v := fun j s => step (u s) (D j (E j (row s)))
      have pointwise (s) (hs : s ∈ F) (x) :
          Integrable (fun y => odds (v y s) x (c s x)) μ ∧
          (∫ y, odds (v y s) x (c s x) ∂μ) ≤ 17/18 * odds (u s) x (c s x) := by
        let z := odds (u s) x (c s x)
        have eq (y) : odds (v y s) x (c s x) = z * (3/4 + 7/12 * bad (row s) x y) := by
          unfold v
          rw [update_eq]
          simp only [bad,miss,Set.indicator,Set.mem_ofPred_eq,Pi.one_apply,er s hs,z]
        simp_rw [eq]
        have a := (integ (row s) x).const_mul (7/12:ℝ)
        refine ⟨((integrable_const _).add a).const_mul _,?_⟩
        rw [integral_const_mul,integral_add (integrable_const _) a,integral_const_mul]
        simp only [integral_const,probReal_univ,one_smul]
        change _ ≤ 17/18*z
        linarith [mul_le_mul_of_nonneg_left (risk (row s) x) (show 0 ≤ z from (exp_pos _).le)]
      have int (s) (hs : s ∈ F) : Integrable (fun y => potential s (c s) (v y s)) μ :=
        integrable_finsetSum s fun x _ => (pointwise s hs x).1
      obtain ⟨j,hj⟩ := exists_le_integral (integrable_finsetSum F int)
      have bound : loss (v j) ≤ 17/18 * loss u := by
        refine hj.trans ?_
        rw [integral_finsetSum F int]
        unfold loss
        rw [mul_sum]
        refine sum_le_sum fun s hs => ?_
        unfold potential
        rw [integral_finsetSum s (fun x _ => (pointwise s hs x).1),mul_sum]
        exact sum_le_sum fun x _ => (pointwise s hs x).2
      refine ⟨v j,?_,?_⟩
      · let f := fun y : (X → ℝ) × Fin (2^b) => step y.1 (D j y.2)
        have sub : F.image (v j) ⊆ ((F.image u) ×ˢ univ).image f := by
          intro z hz
          obtain ⟨s,hs,rfl⟩ := mem_image.mp hz
          exact mem_image.mpr ⟨(u s,E j (row s)),mem_product.mpr ⟨mem_image_of_mem u hs,mem_univ _⟩,rfl⟩
        refine (card_le_card sub).trans (card_image_le.trans ?_)
        rw [card_product,card_univ,Fintype.card_fin,pow_succ]
        exact Nat.mul_le_mul_right _ hc
      · rw [pow_succ]; linarith
  obtain ⟨u,hcard,h⟩ := build 128
  let G := F.image u
  let a := (r:ℝ)/32
  let B := exp (-(r:ℝ) * log 2 / 8) * F.card
  have upper (v : X → ℝ) :
      (∑ s ∈ F, ∏ x ∈ s, logistic v x (c s x)) ≤ B :=
    average_hits _ (logistic_sum v) (fun x b => by unfold logistic odds; positivity) F c hw.2.2.2
  have low : exp (-a) * F.card ≤ ∑ s ∈ F, exp (-(potential s (c s) (u s))) := by
    have hh : loss u ≤ a * F.card := by
      refine h.trans ?_
      unfold a
      rw [div_eq_mul_inv (r:ℝ),mul_comm (r:ℝ)]
      gcongr
      norm_num
    calc
      _ ≤ ∑ s ∈ F, exp (-a) * ((a - potential s (c s) (u s)) + 1) := by
        rw [← mul_sum,sum_add_distrib,sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
        unfold loss at hh
        linarith
      _ ≤ _ := sum_le_sum fun s _ => by
        refine (mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le).trans ?_
        rw [← exp_add]; exact exp_le_exp.mpr (by linarith)
  have z : exp (-a) * F.card ≤ (((2:ℝ)^b)^128) * B := by
    refine low.trans ?_
    calc
      _ ≤ ∑ s ∈ F, ∑ v ∈ G, ∏ x ∈ s, logistic v x (c s x) := by
        refine sum_le_sum fun s hs => (logistic_lower _ _ _).trans ?_
        exact single_le_sum (f := fun v => ∏ x ∈ s, logistic v x (c s x)) (fun _ _ => prod_nonneg fun _ _ => by unfold logistic odds; positivity)
          (mem_image_of_mem u hs)
      _ ≤ _ := by
        rw [sum_comm]
        refine (sum_le_sum (fun v (_ : v ∈ G) => upper v)).trans ?_
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by unfold B; positivity)
  unfold B at z
  rw [← mul_assoc] at z
  have l := log_le_log (exp_pos _) (le_of_mul_le_mul_right z (Nat.cast_pos.mpr (card_pos.mpr hw.2.1)))
  rw [log_mul (by positivity) (exp_pos _).ne',log_pow,log_pow,log_exp,log_exp] at l
  norm_num only [Nat.cast_ofNat] at l
  unfold a at l
  nlinarith [Real.log_two_gt_d9,Real.log_two_lt_d9,show (0:ℝ) ≤ b by positivity,
    show (0:ℝ) ≤ r by positivity]


omit [Fintype X] [DecidableEq X] in
theorem one_way_hall {C : Set (X → Bool)} {b : ℕ} (p : OneWay C b) :
    HallLE C (2048*b) := public_coin_hall (finite_seed_coin p)

omit [DecidableEq X] in
theorem finite_hall_communication [Nonempty X] {C : Set (X → Bool)}
    (ht : C.Nontrivial) {B : ℝ} (hb : HallLE C B) :
    ∃ b : ℕ, OneWay C b ∧ (b:ℝ) ≤ 386*B ∧ HallLE C (2048*b) := by
  classical
  let k := ⌊B⌋₊ + 5
  have b := hb.2.1 ht
  have hk : 6 ≤ k := Nat.add_le_add_right (Nat.le_floor (by simpa using b : ((1:ℕ):ℝ) ≤ B)) 5
  have ek : (k:ℝ) = ⌊B⌋₊ + (5:ℝ) := by unfold k; push_cast; rfl
  obtain ⟨K,hK,ν,hν⟩ := finite_hall_lists (C := C) k hk (by
    rintro ⟨F,c,h,_,_⟩
    have e := hb.2.2 _ F c h
    push_cast at e
    linarith [Nat.lt_floor_add_one B])
  have p := list_one_way (b := 64*k+2) hν (by rw [pow_add]; omega)
  exact ⟨_,p,by push_cast; linarith [Nat.floor_le hb.1],one_way_hall p⟩

theorem cube_two_communication :
    ∃ b : ℕ, OneWay (Set.univ : Set (Fin 2 → Bool)) b ∧ (b:ℝ) ≤ 772 ∧
      HallLE (Set.univ : Set (Fin 2 → Bool)) (2048*b) := by
  obtain ⟨_,h,_⟩ := cd_two_collapse (ε := 1) (by norm_num) le_rfl
  have ht : (Set.univ : Set (Fin 2 → Bool)).Nontrivial :=
    ⟨fun _ => false,trivial,fun _ => true,trivial,
      fun e => Bool.false_ne_true (congrFun e 0)⟩
  simpa only [show (386:ℝ)*2 = 772 by norm_num] using finite_hall_communication ht h


end Communication

section Saturation

/-- An unnormalized finite mixture of width-three tests, tracking both
total weight and the score of every possible total extension. -/
def Batch (C : Set (X → Bool)) (n : ℝ) (f : (X → Bool) → ℝ) : Prop :=
  ∃ (I : Type) (J : Finset I) (s : I → Finset X) (c : I → X → Bool) (w : I → ℝ),
    (∀ i ∈ J, (s i).Nonempty ∧ (s i).card ≤ 3 ∧ c i ∈ C ∧ 0 ≤ w i) ∧
    (∑ i ∈ J, w i) = n ∧
    ∀ h, (∑ i ∈ J, w i * if Fits (c i) h (s i) then 1 else 0) = f h

variable {C : Set (X → Bool)} {a b : ℝ} {f g : (X → Bool) → ℝ}

omit [DecidableEq X] [Fintype X] in
lemma Batch.add (u : Batch C a f) (v : Batch C b g) : Batch C (a+b) (fun h => f h + g h) := by
  obtain ⟨I,J,s,c,w,h,e,l⟩ := u
  obtain ⟨I',J',s',c',w',h',e',l'⟩ := v
  refine ⟨I ⊕ I',J.disjSum J',Sum.elim s s',Sum.elim c c',Sum.elim w w',?_,?_,?_⟩
  · rintro (i|i) hi
    · exact h i (by simpa using hi)
    · exact h' i (by simpa using hi)
  · simpa only [sum_disjSum,Sum.elim_inl,Sum.elim_inr] using congrArg₂ (· + ·) e e'
  · intro y
    rw [sum_disjSum]
    exact congrArg₂ (· + ·) (l y) (l' y)

omit [DecidableEq X] [Fintype X] in
lemma Batch.total {I : Type} [Fintype I] (v : I → (X → Bool) → ℝ)
    (u : ∀ i, Batch C a (v i)) :
    Batch C (Fintype.card I * a) (fun h => ∑ i, v i h) := by
  classical
  choose T J s c w ht he hl using u
  refine ⟨Σ i, T i, univ.sigma J,fun z => s z.1 z.2,fun z => c z.1 z.2,
    fun z => w z.1 z.2,fun z hz => ht z.1 _ (mem_sigma.mp hz).2,?_,?_⟩
  · rw [sum_sigma]; simp [he]
  · intro h
    rw [sum_sigma]
    exact sum_congr rfl fun i _ => hl i h

omit [Fintype X] in
lemma Batch.test (x y z : X) (c : X → Bool) (hc : c ∈ C) :
    Batch C 1 (fun h => if h x = c x ∧ h y = c y ∧ h z = c z then 1 else 0) := by
  refine ⟨Unit,univ,fun _ => {x,y,z},fun _ => c,fun _ => 1,
    fun _ _ => ⟨by simp,?_,hc,by norm_num⟩,by simp,?_⟩
  · exact (card_insert_le _ _).trans (by have := card_insert_le y ({z} : Finset X); simp at this; omega)
  · intro h; simp [Fits]

variable {K : Type} [Field K] [DecidableEq K] [Fintype K]

def shift (x t : K) (l : Triple K) : Triple K :=
  (l.1+t, l.2.1 - t*x, l.2.2 + l.1^2*x - (l.1+t)^2*x)

omit [DecidableEq K] [Fintype K] in
lemma shift_center (x t : K) (l : Triple K) : point (shift x t l) x = point l x := by
  simp [point,shift]; constructor <;> ring

omit [DecidableEq K] [Fintype K] in
lemma shift_inverse (x t : K) (l : Triple K) : shift x (-t) (shift x t l) = l := by
  simp [shift]

omit [Fintype K] in
lemma off_center (x y t u : K) (l : Triple K) (hxy : x ≠ y) (htu : t ≠ u) :
    line (shift x t l) (point (shift x u l) y) = false := by
  rw [line,decide_eq_false_iff_not]
  intro e
  have a := point_unique hxy ((shift_center x t l).trans (shift_center x u l).symm) e
  exact htu (add_left_cancel (show l.1+t = l.1+u from congrArg Prod.fst a))

def transition (h : Triple K → Bool) (x y : K) (l : Triple K) : ℝ :=
  if h (point l x) = true ∧ h (point l y) = false then 1 else 0

omit [Fintype K] in
lemma path_batch (x y t : K) (hxy : x ≠ y) (ht : t ≠ 0) (ht' : t ≠ 1) (l : Triple K) :
    Batch (Lines K) 4 (fun h => transition h x y l + transition h x y (shift x 1 l)) := by
  let a := point l x
  let b := point l y
  let d := point (shift x 1 l) y
  have test (u : K) := Batch.test a b d (line (shift x u l)) (C := Lines K) ⟨_,rfl⟩
  have h := ((test t).add (test t)).add ((test 0).add (test 1))
  have e (u : K) : line (shift x u l) a = true := by rw [line,decide_eq_true_eq]; exact shift_center x u l
  have z : shift x 0 l = l := by simp [shift]
  have f (u : K) (hu : u ≠ 0) : line (shift x u l) b = false := by
    simpa only [z] using off_center x y u 0 l hxy hu
  have g : line (shift x 0 l) b = true := by rw [z]; simp [b,line,point]
  have j : line (shift x 1 l) d = true := by simp [d,line,point]
  unfold d at h
  simp only [e,f t ht,f 1 one_ne_zero,g,show line (shift x 1 l) (point (shift x 1 l) y) = true from j,off_center x y t 1 l hxy ht',
    off_center x y 0 1 l hxy zero_ne_one] at h
  convert h using 1
  · norm_num
  · funext r
    unfold transition
    rw [shift_center]
    unfold a b
    cases r (point l x) <;> cases r (point l y) <;> cases r (point (shift x 1 l) y) <;> norm_num


lemma path_total (x y t : K) (hxy : x ≠ y) (ht : t ≠ 0) (ht' : t ≠ 1) :
    Batch (Lines K) (Fintype.card (Triple K) * 4)
      (fun h => 2 * ∑ l, transition h x y l) := by
  have b := Batch.total _ (fun l => path_batch x y t hxy ht ht' l)
  have e : Function.Bijective (shift x 1) := Function.bijective_iff_has_inverse.mpr
    ⟨shift x (-1),shift_inverse _ _,by intro l; simpa using shift_inverse x (-1) l⟩
  convert b using 1
  funext h
  rw [sum_add_distrib,two_mul]
  exact congrArg (_ + ·) (Equiv.sum_comp (Equiv.ofBijective _ e) (transition h x y)).symm

def monoScore (x y z : K) (l : Triple K) (h : Triple K → Bool) : ℝ :=
  (if h (point l x) = true ∧ h (point l y) = true ∧ h (point l z) = true then 1 else 0) +
  (if h (point l x) = false ∧ h (point l y) = false ∧ h (point l z) = false then 1 else 0)

omit [Fintype K] in
lemma mono_batch (x y z : K) (l : Triple K) : Batch (Lines K) 2 (monoScore x y z l) := by
  let m : Triple K := (l.1,l.2.1+1,l.2.2)
  have a (v) : line l (point l v) = true := by simp [line,point]
  have b (v) : line m (point l v) = false := by simp [line,point,m]
  have t (u : Triple K) := Batch.test (point l x) (point l y) (point l z)
    (line u) (C := Lines K) ⟨u,rfl⟩
  have r := (t l).add (t m)
  simp only [a,b,one_add_one_eq_two] at r
  exact r

/-- Two copies of each monochrome test and four tests at each of the
three directed edges. A nonconstant binary cycle has one true-to-false edge. -/
theorem moment_saturates_three (t : K) (ht : t ≠ 0) (ht' : t ≠ 1) :
    Saturates (Lines K) 3 := by
  refine ⟨by decide,fair_bound _ _ _ (Or.inl le_rfl),?_⟩
  intro q hq
  have a := Batch.total _ (mono_batch 0 1 t)
  have b := path_total 0 1 t zero_ne_one ht ht'
  have d := path_total 1 t t ht'.symm ht ht'
  have e := path_total t 0 t ht ht ht'
  obtain ⟨I,J,s,c,w,hj,hw,he⟩ := ((((a.add a).add b).add d).add e)
  obtain ⟨h,hh⟩ := hq I J s c w hj
  rw [hw,he] at hh
  have eq (l : Triple K) :
      monoScore 0 1 t l h + transition h 0 1 l + transition h 1 t l + transition h t 0 l = 1 := by
    unfold monoScore transition
    cases h (point l 0) <;> cases h (point l 1) <;> cases h (point l t) <;> norm_num
  have r := sum_congr (rfl : (univ : Finset (Triple K)) = univ) (fun l _ => eq l)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at r
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr Fintype.card_pos : (0:ℝ) < Fintype.card (Triple K))
  linarith

theorem prime_moment_saturation (q : ℕ) [Fact q.Prime] (hq : 3 ≤ q) :
    Saturates (Lines (ZMod q)) 3 := by
  have h : ∃ t : ZMod q, t ∉ ({0,1} : Finset (ZMod q)) := by
    by_contra! h
    have e := card_le_card (show (univ : Finset (ZMod q)) ⊆ {0,1} from fun i _ => h i)
    rw [card_univ,ZMod.card,card_pair zero_ne_one] at e
    omega
  obtain ⟨t,ht⟩ := h
  simp at ht
  exact moment_saturates_three t ht.1 ht.2


end Saturation

section Perturbation

/-- Linear combinations of product laws. The score is measured in units
of the fair cylinder mass. No sign restriction is imposed until the end. -/
def SignedLaw (f : Finset X → (X → Bool) → ℝ) : Prop :=
  ∃ w : (X → Bool) → ℝ, ∀ s c,
    (∑ h, w h * if Fits c h s then 1 else 0) = (1/2:ℝ)^s.card * f s c

variable {f g : Finset X → (X → Bool) → ℝ}

lemma SignedLaw.sub (a : SignedLaw f) (b : SignedLaw g) :
    SignedLaw (fun s c => f s c - g s c) := by
  obtain ⟨v,hv⟩ := a
  obtain ⟨w,hw⟩ := b
  exact ⟨fun h => v h - w h,by intro s c; simp only [sub_mul,sum_sub_distrib,hv,hw,mul_sub]⟩

lemma SignedLaw.scale (a : SignedLaw f) (r : ℝ) : SignedLaw (fun s c => r * f s c) := by
  obtain ⟨v,hv⟩ := a
  refine ⟨fun h => r * v h,fun s c => ?_⟩
  simp only [mul_assoc,← mul_sum,hv]
  ring

lemma SignedLaw.total {I : Type} (J : Finset I) (v : I → Finset X → (X → Bool) → ℝ)
    (a : ∀ i, SignedLaw (v i)) : SignedLaw (fun s c => ∑ i ∈ J, v i s c) := by
  choose w hw using a
  refine ⟨fun h => ∑ i ∈ J, w i h,fun s c => ?_⟩
  simp only [sum_mul]
  rw [sum_comm]
  simp only [hw,mul_sum]

lemma product_law (p : X → Bool → ℝ) (hp : ∀ x, p x true + p x false = 2) :
    SignedLaw (fun s c => ∏ x ∈ s, p x (c x)) := by
  let v := fun x b => 1/2 * p x b
  have e (x) : ∑ b, v x b = 1 := by simp [v]; linarith [hp x]
  refine ⟨fun h => ∏ x, v x (h x),fun s c => ?_⟩
  rw [cylinder v e]
  simp [v,prod_mul_distrib]

lemma flat_law : SignedLaw (X := X) (fun _ _ => 1) := by
  simpa using product_law (X := X) (fun _ _ => 1) (by intro; norm_num)

lemma strict_of_signed {C : Set (X → Bool)} {m : ℕ} (hm : m ≤ Fintype.card X)
    (hf : SignedLaw f) (hz : ∀ c, f ∅ c = 0)
    {d : ℝ} (hd : 0 < d) (hb : ∀ c ∈ C, ∀ s : Finset X, s.card = m → d ≤ f s c) :
    ¬ Saturates C m := by
  classical
  obtain ⟨v,hv⟩ := hf
  let p := fun (_ : X) (_ : Bool) => (1/2:ℝ)
  let a := fun h : X → Bool => ∏ x, p x (h x)
  obtain ⟨g,_,hg⟩ := univ.exists_max_image (fun h => -v h / a h) univ_nonempty
  have ha (h) : 0 < a h := prod_pos fun _ _ => by unfold p; norm_num
  let r := max 1 (-v g / a g)
  have hr : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let w := fun h => r * a h + v h
  have hw (h) : 0 ≤ w h := by
    have := (div_le_iff₀ (ha h)).mp ((hg h (mem_univ _)).trans (le_max_right 1 _))
    unfold w r; linarith
  have hit (s : Finset X) (c : X → Bool) :
      (∑ h, w h * if Fits c h s then 1 else 0) = (1/2:ℝ)^s.card * (r + f s c) := by
    unfold w a
    simp only [add_mul,sum_add_distrib,mul_assoc,← mul_sum,hv]
    rw [cylinder p (by intro; norm_num [p])]
    simp [p]; ring
  have he : ∑ h, w h = r := by simpa [Fits,hz] using hit ∅ (fun _ => false)
  intro hsat
  have q := hsat.2.2 ((1/2)^m * (r+d) / r)
  apply (show (1/2:ℝ)^m < (1/2)^m*(r+d)/r from
    (lt_div_iff₀ hr).mpr (mul_lt_mul_of_pos_left (by linarith) (by positivity))).not_ge
  apply q
  intro I J s c z ht
  let score := fun h => ∑ i ∈ J, z i * if Fits (c i) h (s i) then 1 else 0
  obtain ⟨h,_,hh⟩ := univ.exists_max_image score univ_nonempty
  refine ⟨h,?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ hr]
  calc
    _ ≤ ∑ i ∈ J, z i * ∑ g, w g * if Fits (c i) g (s i) then 1 else 0 := by
      rw [mul_sum]
      refine sum_le_sum fun i hi => ?_
      obtain ⟨u,hu,_,hu'⟩ := exists_subsuperset_card_eq (subset_univ (s i)) (ht i hi).2.1
        (by simpa using hm)
      rw [mul_comm]
      apply mul_le_mul_of_nonneg_left _ (ht i hi).2.2.2
      have e := hit u (c i)
      rw [hu'] at e
      refine (mul_le_mul_of_nonneg_left (add_le_add_right (hb _ (ht i hi).2.2.1 u hu') r)
        (by positivity : 0 ≤ (1/2:ℝ)^m)).trans ?_
      rw [← e]
      refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (hw y)
      have a : Fits (c i) y u → Fits (c i) y (s i) := fun t x hx => t x (hu hx)
      split_ifs <;> grind
    _ = ∑ g, w g * score g := by
      unfold score
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun g _ => sum_congr rfl fun i _ => mul_left_comm _ _ _
    _ ≤ ∑ g, w g * score h := sum_le_sum fun g hg =>
      mul_le_mul_of_nonneg_left (hh g hg) (hw g)
    _ = score h * r := by rw [← sum_mul,he,mul_comm]


def positivePart (s : Finset X) (c : X → Bool) := s.filter fun x => c x = true
def negativePart (s : Finset X) (c : X → Bool) := s.filter fun x => c x ≠ true

omit [Fintype X] [DecidableEq X] in
lemma split_size (s : Finset X) (c : X → Bool) :
    (positivePart s c).card + (negativePart s c).card = s.card :=
  card_filter_add_card_filter_not _

def lineGain (L s : Finset X) (c : X → Bool) : ℝ :=
  let p := (L ∩ positivePart s c).card
  let z := (L ∩ negativePart s c).card
  (if z = 0 then (2:ℝ)^p else 0) - 1 - (p:ℝ) + z

lemma forced_law (L : Finset X) :
    SignedLaw (fun s c => if (L ∩ negativePart s c).card = 0
      then (2:ℝ)^(L ∩ positivePart s c).card else 0) := by
  let p := fun x b => if x ∈ L then if b = true then (2:ℝ) else 0 else 1
  have a := product_law p (by intro x; by_cases h : x ∈ L <;> norm_num [p,h])
  convert a using 1
  funext s c
  rw [← prod_filter_mul_prod_filter_not (s := s) (fun x => c x = true)]
  have eq (S : Finset X) : (∏ x ∈ S, p x (c x)) = ∏ x ∈ L ∩ S, p x (c x) := by
    exact (prod_subset inter_subset_right fun x hx h => by
      have : x ∉ L := fun e => h (mem_inter.mpr ⟨e,hx⟩)
      simp [p,this]).symm
  change _ = (∏ x ∈ positivePart s c, p x (c x)) * ∏ x ∈ negativePart s c, p x (c x)
  rw [eq,eq (negativePart s c)]
  have b : (∏ x ∈ L ∩ positivePart s c, p x (c x)) = 2^(L ∩ positivePart s c).card := by
    exact (prod_congr rfl (g := fun _ => (2:ℝ)) fun x hx => by
      obtain ⟨h,h'⟩ := mem_inter.mp hx
      simp [p,h,(mem_filter.mp h').2]).trans (by simp)
  change _ = (∏ x ∈ L ∩ positivePart s c, p x (c x)) * _
  rw [b]
  split_ifs with h
  · rw [card_eq_zero.mp h,prod_empty,mul_one]
  · obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
    rw [prod_eq_zero hx (by
      obtain ⟨e,e'⟩ := mem_inter.mp hx
      simp [p,e,(mem_filter.mp e').2]),mul_zero]

lemma gain_law (L : Finset X) : SignedLaw (lineGain L) := by
  have a := (forced_law L).sub flat_law
  have b := SignedLaw.total L _ (fun x => (forced_law {x}).sub flat_law)
  convert a.sub b using 1
  funext s c
  have e (x : X) :
      (if (({x} : Finset X) ∩ negativePart s c).card = 0 then
        (2:ℝ)^(({x} : Finset X) ∩ positivePart s c).card else 0) - 1 =
        (if x ∈ positivePart s c then (1:ℝ) else 0) -
        (if x ∈ negativePart s c then (1:ℝ) else 0) := by
    by_cases h : x ∈ s <;> cases b : c x <;>
      norm_num [positivePart,negativePart,singleton_inter,h,b]
  simp only [e,sum_sub_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  unfold lineGain
  simp only [filter_mem_eq_inter]
  ring

lemma tilt_law : SignedLaw (X := X) (fun s c =>
    (2:ℝ)^(positivePart s c).card * (2/3:ℝ)^s.card) := by
  let p := fun (_ : X) b => (if b = true then 2 else 1) * (2/3:ℝ)
  have a := product_law p (by intro; norm_num [p])
  convert a using 1
  funext s c
  unfold p
  rw [prod_mul_distrib,prod_const,prod_ite]
  simp [positivePart]

def perturbation {I : Type} [Fintype I] (L : I → Finset X) (m : ℕ)
    (s : Finset X) (c : X → Bool) : ℝ :=
  (∑ i, lineGain (L i) s c) -
    (3/2)^m * (2^(positivePart s c).card * (2/3)^s.card - 1)

lemma perturbation_law {I : Type} [Fintype I] (L : I → Finset X) (m : ℕ) :
    SignedLaw (perturbation L m) :=
  (SignedLaw.total univ _ (fun i => gain_law (L i))).sub
    ((tilt_law.sub flat_law).scale _)


omit [Fintype X] in
lemma gain_bound (L s : Finset X) (c : X → Bool) (hp : (L ∩ positivePart s c).card ≤ 1) :
    (if (L ∩ positivePart s c).Nonempty ∧ (L ∩ negativePart s c).Nonempty
      then (-1:ℝ) else 0) ≤ lineGain L s c := by
  simp only [← card_pos,lineGain]
  generalize (L ∩ positivePart s c).card = a at *
  generalize (L ∩ negativePart s c).card = b
  have hb : 0 ≤ (b:ℝ) := by positivity
  interval_cases a <;> by_cases e : b = 0
  · norm_num [e]
  · have : (1:ℝ) ≤ b := by exact_mod_cast Nat.pos_of_ne_zero e
    norm_num [e]; omega
  · norm_num [e]
  · have : (1:ℝ) ≤ b := by exact_mod_cast Nat.pos_of_ne_zero e
    norm_num [e,Nat.pos_of_ne_zero e]; omega

omit [Fintype X] in
lemma perturbation_lower {I : Type} [Fintype I] (L : I → Finset X) (m : ℕ)
    (s : Finset X) (hs : s.card = m) (c : X → Bool) (l : I)
    (hl : ∀ x, x ∈ L l ↔ c x = true)
    (lin : ∀ i, i ≠ l → (L i ∩ positivePart s c).card ≤ 1)
    (unique : ∀ i j, (L i ∩ positivePart s c).Nonempty →
      (L j ∩ positivePart s c).Nonempty → ∀ x ∈ negativePart s c, x ∈ L i → x ∈ L j → i = j) :
    (3/2:ℝ)^m - 1 - m ≤ perturbation L m s c := by
  classical
  let P := positivePart s c
  let N := negativePart s c
  let R := univ.erase l
  let U := R.filter fun i => (L i ∩ P).Nonempty ∧ (L i ∩ N).Nonempty
  have u : U.card ≤ N.card := by
    have e (i) (hi : i ∈ U) : ∃ x, x ∈ L i ∧ x ∈ N := by
      obtain ⟨x,hx⟩ := (mem_filter.mp hi).2.2
      exact ⟨x,mem_inter.mp hx⟩
    choose g hg using e
    have inj : Function.Injective (fun i : ↥U => (⟨g i.val i.property,(hg _ i.property).2⟩ : ↥N)) := by
      intro i j eq
      have a : g i.val i.property = g j.val j.property := congrArg Subtype.val eq
      exact Subtype.ext (unique _ _ (mem_filter.mp i.property).2.1 (mem_filter.mp j.property).2.1
        _ (hg _ i.property).2 (hg _ i.property).1 (a.symm ▸ (hg _ j.property).1))
    simpa using Fintype.card_le_of_injective _ inj
  have others : -(N.card:ℝ) ≤ ∑ i ∈ R, lineGain (L i) s c := by
    have a := sum_le_sum (s := R) fun i hi => gain_bound (L i) s c (lin i (mem_erase.mp hi).1)
    rw [← sum_filter,sum_const,nsmul_eq_mul] at a
    change (U.card:ℝ) * -1 ≤ _ at a
    linarith [show (U.card:ℝ) ≤ N.card by exact_mod_cast u]
  have own : lineGain (L l) s c = 2^P.card - 1 - (P.card:ℝ) := by
    have a : L l ∩ P = P := inter_eq_right.mpr fun x hx => (hl _).mpr (mem_filter.mp hx).2
    have b : L l ∩ N = ∅ := by
      ext x
      simp [N,negativePart,hl]
      grind
    change (if (L l ∩ N).card = 0 then (2:ℝ)^(L l ∩ P).card else 0) - 1 -
      ((L l ∩ P).card:ℝ) + (L l ∩ N).card = _
    rw [a,b]; simp
  have split : (P.card:ℝ) + N.card = m := by exact_mod_cast (split_size s c).trans hs
  unfold perturbation
  rw [← add_sum_erase _ _ (mem_univ l),own,hs,mul_sub,mul_left_comm ((3/2:ℝ)^m),← mul_pow]
  rw [show (3/2:ℝ)*(2/3) = 1 by norm_num,one_pow]
  unfold P N R at *
  linarith


variable {K : Type} [Field K] [DecidableEq K] [Fintype K]

def supportLine (l : Triple K) := univ.filter fun p => line l p = true

lemma mem_supportLine (l p : Triple K) : p ∈ supportLine l ↔ point l p.1 = p := by
  simp [supportLine,line]

omit [Fintype K] [DecidableEq K] in
lemma meet_unique {l i : Triple K} (hne : i ≠ l) {x y : Triple K}
    (a : point l x.1 = x) (b : point i x.1 = x)
    (d : point l y.1 = y) (e : point i y.1 = y) : x = y := by
  by_cases h : x.1 = y.1
  · exact a.symm.trans ((congrArg (point l) h).trans d)
  · exact (hne (point_unique h (b.trans a.symm) (e.trans d.symm))).elim

lemma moment_perturbation (m : ℕ) (s : Finset (Triple K)) (hs : s.card = m) (l : Triple K) :
    (3/2:ℝ)^m - 1 - m ≤ perturbation supportLine m s (line l) := by
  have pos (i p) (h : p ∈ supportLine i ∩ positivePart s (line l)) :
      point l p.1 = p ∧ point i p.1 = p := by
    obtain ⟨a,b⟩ := mem_inter.mp h
    exact ⟨of_decide_eq_true (mem_filter.mp b).2,(mem_supportLine _ _).mp a⟩
  refine perturbation_lower _ m s hs _ l (by intro x; simp [supportLine]) ?_ ?_
  · intro i hi
    apply card_le_one.mpr
    intro x hx y hy
    exact meet_unique hi (pos i x hx).1 (pos i x hx).2 (pos i y hy).1 (pos i y hy).2
  · rintro i j ⟨y,hy⟩ ⟨z,hz⟩ x hx hi hj
    obtain ⟨ly,iy⟩ := pos _ _ hy
    obtain ⟨lz,jz⟩ := pos _ _ hz
    have ix := (mem_supportLine _ _).mp hi
    have jx := (mem_supportLine _ _).mp hj
    have lx : point l x.1 ≠ x := fun e => (mem_filter.mp hx).2 (decide_eq_true e)
    have hxy : x.1 ≠ z.1 := by
      intro e
      exact lx ((congrArg (point l) e).trans (lz.trans (jz.symm.trans ((congrArg (point j) e.symm).trans jx))))
    have hyx : y.1 ≠ x.1 := by
      intro e
      exact lx ((congrArg (point l) e.symm).trans (ly.trans (iy.symm.trans ((congrArg (point i) e).trans ix))))
    exact no_triangle i j l x.1 z.1 y.1 (ix.trans jx.symm) (jz.trans lz.symm)
      (ly.trans iy.symm) hxy hyx

theorem moment_strict (m : ℕ) (hm : 4 ≤ m) : ¬ Saturates (Lines K) m := by
  by_cases h : m ≤ Fintype.card (Triple K)
  · refine strict_of_signed h (perturbation_law supportLine m) ?_
      (d := (3/2:ℝ)^m - 1 - m) ?_ ?_
    · intro c; simp [perturbation,lineGain,positivePart,negativePart]
    · suffices ∀ n : ℕ, 4 ≤ n → 0 < (3/2:ℝ)^n - 1 - n from this m hm
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ n hn ih =>
        rw [pow_succ,Nat.cast_succ]
        linarith [show (4:ℝ) ≤ n by exact_mod_cast hn]
    · rintro _ ⟨l,rfl⟩ s hs
      exact moment_perturbation _ s hs l
  · intro a
    have b := a.2.2 _ (fair_bound _ _ (Fintype.card (Triple K)) (Or.inr le_rfl))
    exact (pow_lt_pow_right_of_lt_one₀ (by norm_num : (0:ℝ) < 1/2) (by norm_num)
      (lt_of_not_ge h)).not_ge b

theorem moment_cd_three (q : ℕ) [Fact q.Prime] (hq : 3 ≤ q) :
    CDexact (Lines (ZMod q)) 3 :=
  ⟨prime_moment_saturation q hq,fun m hm => moment_strict m hm⟩


end Perturbation
section Profile

open scoped BigOperators
variable {K : Type} [Field K] [DecidableEq K] [Fintype K]

def move (t x : K) (p : Triple K) : Triple K :=
  (p.1+x,p.2.1+t*x,p.2.2+t^2*x)

def project (t : K) (f : Triple K → ℝ) (p : Triple K) : ℝ :=
  𝔼 x, f (move t x p)

omit [Fintype K] [DecidableEq K] in
lemma move_add (t x y : K) (p : Triple K) :
    move t x (move t y p) = move t (x+y) p := by
  simp [move]; constructor <;> (try constructor) <;> ring

omit [Fintype K] [DecidableEq K] in
lemma move_comm (t u x y : K) (p : Triple K) :
    move t x (move u y p) = move u y (move t x p) := by
  simp [move]; constructor <;> (try constructor) <;> ring

omit [DecidableEq K] in
lemma project_comm (t u : K) (f : Triple K → ℝ) :
    project t (project u f) = project u (project t f) := by
  funext p
  unfold project
  rw [expect_comm]
  exact expect_congr rfl fun y _ => expect_congr rfl fun x _ => congrArg f (move_comm _ _ _ _ _)

omit [DecidableEq K] in
lemma project_fixed (t x : K) (f : Triple K → ℝ) (p : Triple K) :
    project t f (move t x p) = project t f p := by
  unfold project
  exact Fintype.expect_equiv (Equiv.addRight x) _ _ fun y => congrArg f (move_add _ _ _ _)

omit [DecidableEq K] in
omit [Fintype K] in
lemma move_equiv (t x : K) : Function.Bijective (move t x) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨move t (-x),?_,?_⟩ <;>
    intro p <;> rw [move_add] <;> simp [move]

omit [DecidableEq K] in
lemma project_inner (t : K) (f g : Triple K → ℝ) :
    (∑ p, project t f p * project t g p) = ∑ p, f p * project t g p := by
  have a (x : K) : (∑ p, f (move t x p) * project t g p) = ∑ p, f p * project t g p := by
    exact Fintype.sum_bijective _ (move_equiv t x) _ _ fun p => by simp [project_fixed]
  calc
    _ = ∑ p, 𝔼 x, f (move t x p) * project t g p := by
      exact sum_congr rfl fun p _ => expect_mul _ _ _
    _ = _ := by rw [← expect_sum_comm]; simp_rw [a]; simp

omit [DecidableEq K] in
lemma project_three (t u v : K) (htu : t ≠ u) (htv : t ≠ v) (huv : u ≠ v)
    (f : Triple K → ℝ) (p : Triple K) :
    project t (project u (project v f)) p = 𝔼 q, f q := by
  let a := fun z : Triple K => move v z.2.2 (move u z.2.1 (move t z.1 p))
  have inj : Function.Injective a := by
    rintro ⟨x,y,z⟩ ⟨i,j,k⟩ h
    simp only [a,move,Prod.mk.injEq] at h
    have e : (v-t)*(v-u)*(z-k) = 0 := by
      linear_combination h.2.2 - (t+u)*h.2.1 + t*u*h.1
    have ez := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left
      (mul_ne_zero (sub_ne_zero.mpr htv.symm) (sub_ne_zero.mpr huv.symm)))
    subst k
    have e' : (u-t)*(y-j) = 0 := by linear_combination h.2.1 - t*h.1
    have ey := sub_eq_zero.mp ((mul_eq_zero.mp e').resolve_left (sub_ne_zero.mpr htu.symm))
    subst j
    have ex : x = i := by linear_combination h.1
    rw [ex]
  have eq := Fintype.expect_bijective a (Finite.injective_iff_bijective.mp inj)
    (fun z => f (a z)) f (fun _ => rfl)
  rw [← eq]
  unfold project
  simp only [Triple,a,← univ_product_univ,expect_product]


omit [DecidableEq K] in
lemma cross_project (t u : K) (f : Triple K → ℝ) :
    (∑ p, project t f p * project u f p) =
      ∑ p, project u (project t f) p ^ 2 := by
  calc
    _ = ∑ p, project u (project t f) p * project u f p := (project_inner _ _ _).symm
    _ = ∑ p, f p * project t (project u f) p := by
      rw [project_comm]
      simp_rw [mul_comm (project t (project u f) _) (project u f _)]
      rw [project_comm t u,project_inner,project_comm u t]
    _ = ∑ p, project t f p * project t (project u f) p := (project_inner _ _ _).symm
    _ = _ := by
      rw [project_comm]
      simp only [sq,project_inner]

omit [DecidableEq K] in
lemma projection_bound (f : Triple K → ℝ) (J : Finset K) {d : ℝ} (hd : 0 < d)
    (h : ∀ t ∈ J, (∑ u ∈ J, ∑ p, project u (project t f) p ^ 2) ≤
      d * ∑ p, project t f p ^ 2) :
    (∑ t ∈ J, ∑ p, project t f p ^ 2) ≤ d * ∑ p, f p ^ 2 := by
  let v := fun p => ∑ t ∈ J, project t f p
  let B := ∑ t ∈ J, ∑ p, project t f p ^ 2
  have a : ∑ p, f p * v p = B := by
    unfold B v
    simp only [mul_sum,sq,project_inner]
    rw [sum_comm]
  have b : ∑ p, v p ^ 2 ≤ d*B := by
    unfold v
    simp only [sq (∑ t ∈ J, _),sum_mul_sum]
    rw [sum_comm]
    unfold B
    rw [mul_sum]
    refine sum_le_sum fun t ht => ?_
    rw [sum_comm]
    simp_rw [cross_project]
    exact h t ht
  have e : 0 ≤ ∑ p, (d^2 * f p ^ 2 - 2*d*(f p*v p) + v p^2) := by
    exact sum_nonneg fun p _ => by nlinarith [sq_nonneg (d*f p - v p)]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,a] at e
  apply le_of_mul_le_mul_left _ hd
  change d*B ≤ _
  linarith

lemma projection_energy (f : Triple K → ℝ) (hf : (𝔼 p, f p) = 0) :
    (∑ t, ∑ p, project t f p ^ 2) ≤ 2 * ∑ p, f p ^ 2 := by
  apply projection_bound f univ (by norm_num : (0:ℝ) < 2)
  intro t _
  have fixed (g : Triple K → ℝ) (u : K) : project u (project u g) = project u g := by
    funext p
    rw [project]
    simp_rw [project_fixed]
    simp
  have a := projection_bound (project t f) (univ.erase t) zero_lt_one (by
    intro u hu
    rw [one_mul,sum_eq_single_of_mem u hu]
    · rw [fixed]
    · intro v hv hne
      simp only [project_three v u t hne (mem_erase.mp hv).1 (mem_erase.mp hu).1,hf]
      simp)
  rw [← add_sum_erase _ _ (mem_univ t),fixed]
  linarith


abbrev Offset (K : Type) [Field K] [DecidableEq K] [Fintype K] :=
  ↥((univ : Finset (K × K)).erase 0)

def translate (p : Triple K) (z : K × K) : Triple K :=
  (p.1,p.2.1+z.1,p.2.2+z.2)

def through (t : K) (p : Triple K) : Triple K :=
  (t,p.2.1-t*p.1,p.2.2-t^2*p.1)

def probe (t : K) (p : Triple K) (i : Bool × Offset K × K) : Triple K :=
  move t i.2.2 (if i.1 then p else translate p i.2.1.val)

lemma probe_label (t : K) (p : Triple K) (i : Bool × Offset K × K) :
    line (through t p) (probe t p i) = i.1 := by
  rcases i with ⟨b,⟨⟨u,v⟩,h⟩,x⟩
  have ne := (mem_erase.mp h).1
  cases b
  · rw [line,decide_eq_false_iff_not]
    intro e
    simp only [probe,Bool.false_eq_true,↓reduceIte,move,translate,point,through,Prod.mk.injEq,true_and] at e
    exact ne (Prod.ext (by change u = 0; linear_combination -e.1)
      (by change v = 0; linear_combination -e.2))
  · rw [line,decide_eq_true_eq]
    simp [probe,point,through,move]; constructor <;> ring

lemma offset_average (f : Triple K → ℝ) (t : K) (p : Triple K)
    (hf : (𝔼 q, f q) = 0) :
    (Fintype.card (Offset K):ℝ) * (𝔼 z : Offset K, project t f (translate p z.val)) =
      -project t f p := by
  let a := fun i : Triple K => move t i.1 (translate p i.2)
  have inj : Function.Injective a := by
    rintro ⟨z,x,y⟩ ⟨k,i,j⟩ h
    simp [a,move,translate] at h
    obtain ⟨rfl,e⟩ := h
    simp at e
    simp [e]
  have e := Fintype.expect_bijective a (Finite.injective_iff_bijective.mp inj)
    (fun z => f (a z)) f (fun _ => rfl)
  rw [hf,← univ_product_univ,expect_product,expect_comm] at e
  have h : (𝔼 z : K × K, project t f (translate p z)) = 0 := e
  have s := Fintype.card_mul_expect (fun z => project t f (translate p z))
  rw [h,mul_zero,← add_sum_erase _ _ (mem_univ (0 : K × K))] at s
  rw [Fintype.card_mul_expect]
  unfold Offset
  rw [univ_eq_attach,sum_attach _ (fun z => project t f (translate p z))]
  rw [show translate p 0 = p by simp [translate]] at s
  linarith

def signal (h : Triple K → Bool) (x : Triple K) : ℝ := if h x then 1 else 0
def center (h : Triple K → Bool) (x : Triple K) : ℝ := signal h x - 𝔼 y, signal h y

omit [DecidableEq K] in
lemma center_mean (h : Triple K → Bool) : (𝔼 p, center h p) = 0 := by
  unfold center
  rw [expect_sub_distrib,Fintype.expect_const,sub_self]

omit [DecidableEq K] in
omit [Field K] in
lemma center_variance (h : Triple K → Bool) :
    (∑ p, center h p ^ 2) ≤ (Fintype.card (Triple K):ℝ)/4 := by
  let a := 𝔼 p, signal h p
  have e (p) : center h p ^ 2 = signal h p - 2*a*signal h p + a^2 := by
    change (signal h p - a)^2 = _
    unfold signal; split <;> ring
  simp_rw [e]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,
    ← Fintype.card_mul_expect]
  change _ ≤ _
  have t := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card (Triple K))) (sq_nonneg (a-1/2))
  unfold a at *
  linarith

def biasLine (h : Triple K → Bool) (t : K) (p : Triple K) : ℝ :=
  (1 + 1/(Fintype.card (Offset K):ℝ)) * project t (center h) p

lemma offset_card (hq : 3 ≤ Fintype.card K) : 8 ≤ Fintype.card (Offset K) := by
  rw [Fintype.card_coe,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_prod]
  have : 9 ≤ Fintype.card K * Fintype.card K := Nat.mul_le_mul hq hq
  omega

lemma probe_accuracy (hq : 3 ≤ Fintype.card K) (h : Triple K → Bool) (t : K) (p : Triple K) :
    (𝔼 i, if h (probe t p i) = line (through t p) (probe t p i) then (1:ℝ) else 0) =
      (1 + biasLine h t p) / 2 := by
  have hc := offset_card hq
  have : Nonempty (Offset K) := Fintype.card_pos_iff.mp (by omega)
  let a := 𝔼 y, signal h y
  have e (i : Bool × Offset K × K) :
      (if h (probe t p i) = line (through t p) (probe t p i) then (1:ℝ) else 0) =
        if i.1 then center h (probe t p i) + a else 1 - a - center h (probe t p i) := by
    rw [probe_label]
    unfold center a signal
    cases i.1 <;> cases h (probe t p i) <;> norm_num
  simp_rw [e]
  rw [← univ_product_univ,expect_product,Fintype.expect_eq_sum_div_card,Fintype.sum_bool,
    Fintype.card_bool]
  simp only [← univ_product_univ,expect_product,probe,↓reduceIte,Bool.false_eq_true,
    expect_add_distrib,expect_sub_distrib,Fintype.expect_const,Nat.cast_ofNat]
  have u := offset_average (center h) t p (center_mean h)
  have v : (0:ℝ) < Fintype.card (Offset K) := by positivity
  change (project t (center h) p + a + (1 - a - 𝔼 z : Offset K,
    project t (center h) (translate p z.val))) / 2 = _
  unfold biasLine
  field_simp
  linarith


lemma bias_mean (h : Triple K → Bool) : (𝔼 i : K × Triple K, biasLine h i.1 i.2) = 0 := by
  have e (t x : K) : (𝔼 p, center h (move t x p)) = 0 :=
    (Fintype.expect_bijective _ (move_equiv t x) _ (center h) (fun _ => rfl)).trans (center_mean h)
  rw [← univ_product_univ,expect_product]
  apply expect_eq_zero
  intro t _
  unfold biasLine project
  rw [← mul_expect,expect_comm]
  simp [e]

lemma bias_second (hq : 3 ≤ Fintype.card K) (h : Triple K → Bool) :
    (𝔼 i : K × Triple K, biasLine h i.1 i.2 ^ 2) ≤ 1 / Fintype.card K := by
  let d := 1 + 1/(Fintype.card (Offset K):ℝ)
  have hc := offset_card hq
  have ho : (8:ℝ) ≤ Fintype.card (Offset K) := by exact_mod_cast hc
  have hd : d^2 ≤ 2 := by
    have e : 1/(Fintype.card (Offset K):ℝ) ≤ 1/8 :=
      one_div_le_one_div_of_le (by norm_num) ho
    unfold d
    nlinarith [show 0 ≤ 1/(Fintype.card (Offset K):ℝ) by positivity]
  have hp := projection_energy _ (center_mean h)
  have hv := center_variance h
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_prod,Nat.cast_mul,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  rw [← univ_product_univ,sum_product]
  simp only [biasLine,mul_pow,← mul_sum]
  rw [mul_comm _ (Fintype.card K:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (mul_le_mul_of_nonneg_right hd (sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => sq_nonneg _)).trans (by linarith)

omit [Fintype X] [DecidableEq X] in
lemma power_remainder (m : ℕ) {z : ℝ} (hl : -1 ≤ z) (hu : z ≤ 1) :
    (1+z)^m ≤ 1 + m*z + ((2:ℝ)^m-1-m)*z^2 := by
  have nn (k : ℕ) : 0 ≤ (2:ℝ)^k-1-k := by
    induction k with
    | zero => norm_num
    | succ k ih => rw [pow_succ,Nat.cast_succ]; linarith [show (0:ℝ) ≤ k by positivity]
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ]
    have a := mul_le_mul_of_nonneg_right ih (show 0 ≤ 1+z by linarith)
    have b := mul_nonneg (mul_nonneg (nn m) (sq_nonneg z)) (sub_nonneg.mpr hu)
    linarith

omit [Fintype X] [DecidableEq X] in
lemma test_moment {I : Type} [Fintype I] [Nonempty I] (v : I → ℝ)
    (hv : ∀ i, -1 ≤ v i ∧ v i ≤ 1) (he : (𝔼 i, v i) = 0)
    {q : ℝ} (hs : (𝔼 i, v i ^ 2) ≤ 1 / q) (m : ℕ) :
    (𝔼 i, ((1+v i)/2)^m) ≤ (1 + (2^m-1-m)/q) / 2^m := by
  have nn : 0 ≤ (2:ℝ)^m-1-m := by
    induction m with
    | zero => norm_num
    | succ k ih => rw [pow_succ,Nat.cast_succ]; linarith [show (0:ℝ) ≤ k by positivity]
  simp only [div_pow,← expect_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have e := expect_le_expect (s := univ) (fun i _ => power_remainder m (hv i).1 (hv i).2)
  rw [expect_add_distrib,expect_add_distrib,← mul_expect,← mul_expect,Fintype.expect_const,he] at e
  linarith [mul_le_mul_of_nonneg_left hs nn,show (2^m-1-m:ℝ)*(1/q) = (2^m-1-m)/q by ring]


omit [Fintype X] in
lemma iid_tests {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    {C : Set (X → Bool)} (x : I → J → X) (c : I → X → Bool) (hc : ∀ i, c i ∈ C)
    {m : ℕ} (hm : 0 < m) {d : ℝ} (hd : Guarantee C m d) :
    ∃ h : X → Bool, d ≤ 𝔼 i, (𝔼 j, if h (x i j) = c i (x i j) then (1:ℝ) else 0)^m := by
  let s := fun z : I × (Fin m → J) => univ.image (x z.1 ∘ z.2)
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  obtain ⟨h,hh⟩ := hd (I × (Fin m → J)) univ s (fun z => c z.1) (fun _ => 1)
    (fun z _ => ⟨univ_nonempty.image _,card_image_le.trans (by simp),hc _,zero_le_one⟩)
  let a := fun z : I × (Fin m → J) => if Fits (c z.1) h (s z) then (1:ℝ) else 0
  have b : d ≤ 𝔼 z, a z := by
    rw [Fintype.expect_eq_sum_div_card,le_div_iff₀ (by positivity)]
    simpa [a] using hh
  refine ⟨h,b.trans_eq ?_⟩
  rw [← univ_product_univ,expect_product]
  refine expect_congr rfl fun i _ => ?_
  rw [expect_pow]
  have e : (Fintype.piFinset fun _ : Fin m => (univ : Finset J)) = univ := by ext; simp
  rw [e]
  refine expect_congr rfl fun f _ => ?_
  have eq : Fits (c i) h (s (i,f)) ↔ ∀ j, h (x i (f j)) = c i (x i (f j)) := by simp [Fits,s]
  unfold a
  dsimp only
  simp only [eq]
  split_ifs with a
  · simp [a]
  · push Not at a
    obtain ⟨j,hj⟩ := a
    exact (prod_eq_zero (mem_univ j) (by simp [hj])).symm

theorem moment_profile (hq : 3 ≤ Fintype.card K) (m : ℕ) (hm : 0 < m)
    {d : ℝ} (hd : Guarantee (Lines K) m d) :
    d ≤ (1 + (2^m-1-m)/(Fintype.card K:ℝ)) / 2^m := by
  have hc := offset_card hq
  have : Nonempty (Offset K) := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨h,hh⟩ := iid_tests (C := Lines K) (fun i : K × Triple K => probe i.1 i.2)
    (fun i => line (through i.1 i.2)) (fun _ => ⟨_,rfl⟩) hm hd
  simp_rw [probe_accuracy hq] at hh
  refine hh.trans (test_moment (fun i : K × Triple K => biasLine h i.1 i.2)
    ?_ (bias_mean h) (bias_second hq h) m)
  intro i
  have e := probe_accuracy hq h i.1 i.2
  let v := fun j => if h (probe i.1 i.2 j) = line (through i.1 i.2) (probe i.1 i.2 j)
    then (1:ℝ) else 0
  have a : (𝔼 _ : Bool × Offset K × K, (0:ℝ)) ≤ 𝔼 j, v j :=
    expect_le_expect fun j _ => by unfold v; split <;> norm_num
  have b : (𝔼 j, v j) ≤ 𝔼 _ : Bool × Offset K × K, (1:ℝ) :=
    expect_le_expect fun j _ => by unfold v; split <;> norm_num
  rw [Fintype.expect_const] at a b
  unfold v at *
  constructor <;> linarith


theorem prime_profile (q : ℕ) [Fact q.Prime] (hq : 3 ≤ q) (m : ℕ) (hm : 0 < m)
    {d : ℝ} (hd : Guarantee (Lines (ZMod q)) m d) :
    d ≤ (1 + (2^m-1-m)/(q:ℝ)) / 2^m := by
  simpa only [ZMod.card] using moment_profile (K := ZMod q) (by rwa [ZMod.card]) m hm hd

/-- At every width the best common lower guarantee is exactly fair guessing.
The failure can be forced beyond any prescribed prime threshold. -/
theorem cd_three_profile_sup (m : ℕ) (hm : 0 < m) {d : ℝ} (hd : (1/2:ℝ)^m < d)
    (N : ℕ) : ∃ q ≥ N, ∃ _ : Fact q.Prime, 3 ≤ q ∧
      CDexact (Lines (ZMod q)) 3 ∧ ¬ Guarantee (Lines (ZMod q)) m d := by
  rw [div_pow,one_pow,div_lt_iff₀ (by positivity)] at hd
  have pos : 0 < d*2^m-1 := by linarith
  obtain ⟨k,hk⟩ := exists_nat_gt ((2^m-1-(m:ℝ))/(d*2^m-1))
  obtain ⟨q,hq,hprime⟩ := Nat.exists_infinite_primes (max 3 (max N k))
  have h3 : 3 ≤ q := by omega
  have : Fact q.Prime := ⟨hprime⟩
  refine ⟨q,by omega,inferInstance,h3,moment_cd_three q h3,fun e => ?_⟩
  have a := (le_div_iff₀ (by positivity)).mp (prime_profile q h3 m hm e)
  have b : ((2:ℝ)^m-1-m)/(d*2^m-1) < q := hk.trans_le (by exact_mod_cast (show k ≤ q by omega))
  have l := (div_lt_iff₀ pos).mp b
  have qp : (0:ℝ) < q := by exact_mod_cast hprime.pos
  have r := (div_lt_iff₀ qp).mpr (show (2:ℝ)^m-1-m < (d*2^m-1)*q by linarith)
  linarith

open Filter in
theorem amsy_uniform_polynomial_false (A : ℝ) (ha : 0 < A) (k : ℕ) :
    ∃ (m : ℕ) (_ : 0 < m) (q : ℕ) (_ : Fact q.Prime),
      CDexact (Lines (ZMod q)) 3 ∧
        ¬ Guarantee (Lines (ZMod q)) m (1/(A * (m:ℝ)^k)) := by
  have lim := tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1:ℝ) < 2)
  obtain ⟨m,hm,hl⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (lim.eventually (gt_mem_nhds (one_div_pos.mpr ha)))).exists
  have h : (1/2:ℝ)^m < 1 / (A * (m:ℝ)^k) := by
    rw [div_pow,one_pow,div_lt_div_iff₀ (by positivity) (by positivity)]
    have a := (div_lt_div_iff₀ (by positivity) ha).mp hl
    linarith
  obtain ⟨q,_,hprime,_,hc,hg⟩ := cd_three_profile_sup m hm h 3
  exact ⟨m,hm,q,hprime,hc,hg⟩


/-- A capped witness at every dyadic scale below q. -/
theorem moment_hall_witness (q : ℕ) [Fact q.Prime] (k : ℕ) (hk : 2 ≤ k)
    (hq : 2^(4*k) ≤ q) :
    ∃ F c, HallWitness (Lines (ZMod q)) (8*k) F c ∧ F.biUnion id = univ ∧
      F.card = 4 * Fintype.card (Triple (ZMod q)) * 2^k := by
  have large : 64*k ≤ 2^(4*k) := by
    clear hq
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k h ih => rw [Nat.mul_succ 4,pow_add]; omega
  have h3 : 3 ≤ q := by omega
  have hn : 64*k ≤ Fintype.card (Triple (ZMod q)) := by
    simp only [Triple,Fintype.card_prod,ZMod.card]
    exact (large.trans hq).trans (Nat.le_mul_of_pos_right _ (by positivity))
  by_contra e
  have b := prime_profile q h3 (4*k) (by omega) (finite_weight_removal k (by omega) hn e)
  have qp : (0:ℝ) < q := by positivity
  have v : (2:ℝ)^(4*k) ≤ q := by exact_mod_cast hq
  have w : ((2:ℝ)^(4*k)-1-(↑(4*k:ℕ):ℝ))/q ≤ 1 :=
    (div_le_iff₀ qp).mpr (by linarith [show (0:ℝ) ≤ ↑(4*k:ℕ) by positivity])
  rw [le_div_iff₀ (by positivity),one_div,inv_pow,← one_div,div_div,
    div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at b
  have a : (2:ℝ)^k * 2^(3*k) = 2^(4*k) := by rw [← pow_add]; ring_nf
  have z : (16:ℝ) ≤ 2^(3*k) := by
    exact (show (16:ℝ) = 2^4 by norm_num).le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  linarith [mul_le_mul_of_nonneg_left z (show 0 ≤ (2:ℝ)^k by positivity),
    mul_le_mul_of_nonneg_right w (show 0 ≤ (2:ℝ)^k by positivity),
    show (0:ℝ) < 2^k by positivity]

theorem moment_explosion (q : ℕ) [Fact q.Prime] (k : ℕ) (hk : 2 ≤ k)
    (hq : 2^(4*k) ≤ q) [MeasurableSpace (ZMod q)] [DiscreteMeasurableSpace (ZMod q)]
    {ε : ℝ} (he : 0 < ε) (he1 : ε ≤ 1) :
    let C := Lines (ZMod q)
    CDexact C 3 ∧ ∃ (l : ListExists C Set.univ) (i : Learnable C Set.univ ε),
      (k:ℝ) ≤ 128 * PRDim l ∧ PRDim l ≤ 3 * log q / log 2 ∧
      (k:ℝ) ≤ 128 * (samples i * ε) ∧ samples i * ε ≤ 12 * log (4 * q^3) + 1 ∧
      ∀ b, OneWay C b → (k:ℝ) ≤ 256*b := by
  classical
  intro C
  have h3 : 3 ≤ q := (show 3 ≤ 2^(4*k) from
    (show 3 ≤ 2^2 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))).trans hq
  have ht : C.Nontrivial := by
    let l : Triple (ZMod q) := 0
    let m : Triple (ZMod q) := (0,1,0)
    refine ⟨line l,⟨l,rfl⟩,line m,⟨m,rfl⟩,fun e => ?_⟩
    have := congrFun e 0
    simp [l,m,line,point] at this
  obtain ⟨F,c,hw,_,_⟩ := moment_hall_witness q k hk hq
  have low {t : ℝ} (h : HallLE C t) : 8*(k:ℝ) ≤ t := by
    simpa using h.2.2 _ F c hw
  have l0 := enumeration (line (K := ZMod q)) (Set.subset_univ _)
  let l : ListExists C Set.univ := ⟨_,l0⟩
  let T := univ.image (line (K := ZMod q))
  have eq : (T : Set (Triple (ZMod q) → Bool)) = C := by simp [T,C,Lines]
  obtain ⟨n,A,ha,hu⟩ := finite_normalized_upper T (univ_nonempty.image _) he he1
  have a : ∃ A, Learns C C n ε A := by rw [← eq]; exact ⟨A,ha⟩
  let i : Learnable C Set.univ ε := ⟨n,allow_improper a.choose_spec⟩
  refine ⟨moment_cd_three q h3,l,i,?_,?_,?_,?_,?_⟩
  · linarith [low (hall_le_dimension l ht)]
  · have j : listSize l ≤ Fintype.card (Triple (ZMod q)) := Nat.find_min' l l0
    obtain ⟨_,hl⟩ := listSize_spec l
    have t : (listSize l:ℝ) ≤ (q:ℝ)^3 := by
      exact_mod_cast (show listSize l ≤ q^3 by simpa [Triple,ZMod.card,pow_succ,mul_assoc] using j)
    have b := log_le_log (Nat.cast_pos.mpr hl.1) t
    rw [log_pow] at b
    exact div_le_div_of_nonneg_right (by simpa using b) (log_nonneg (by norm_num))
  · linarith [low (hall_le_normalized i ht)]
  · have j : samples i ≤ n := Nat.find_min' i (allow_improper a.choose_spec)
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr j) he.le).trans (hu.trans ?_)
    have t : T.card ≤ q^3 := by
      unfold T
      refine card_image_le.trans ?_
      simp [Triple,ZMod.card,pow_succ,mul_assoc]
    have tp : 0 < T.card := card_pos.mpr (univ_nonempty.image _)
    gcongr
    exact_mod_cast t
  · intro b hb
    linarith [low (one_way_hall hb)]


end Profile

section Compactness
open Filter Topology
open scoped NNReal

lemma clopen_limit {I Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [m : MeasurableSpace Y] (hm : m ≤ borel Y) (U : Ultrafilter I)
    {Ω : I → Type} [∀ i, MeasurableSpace (Ω i)] [∀ i, Finite (Ω i)]
    [∀ i, MeasurableSingletonClass (Ω i)]
    (μ : ∀ i, Measure (Ω i)) (hp : ∀ i, IsProbabilityMeasure (μ i)) (f : ∀ i, Ω i → Y) :
    ∃ ν : Measure Y, IsProbabilityMeasure ν ∧ ∀ s : Set Y, MeasurableSet s → IsClopen s →
      Tendsto (fun i => μ i (f i ⁻¹' s)) U (𝓝 (ν s)) := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  let g : I → ProbabilityMeasure Y := fun i =>
    ⟨(μ i).map (f i),⟨by rw [Measure.map_apply (measurable_of_finite _) MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩⟩
  obtain ⟨v,_,hv⟩ := isCompact_univ.ultrafilter_le_nhds (U.map g) (by simp)
  have ht : Tendsto g U (𝓝 v) := by rwa [Ultrafilter.coe_map] at hv
  refine ⟨v.toMeasure.trim hm,⟨by rw [trim_measurableSet_eq hm MeasurableSet.univ,measure_univ]⟩,?_⟩
  intro s hs hc
  rw [trim_measurableSet_eq hm hs]
  have hs' : MeasurableSet s := hc.1.measurableSet
  let a : ContinuousMap Y ℝ≥0 := ⟨s.indicator 1,hc.continuous_indicator continuous_const⟩
  have b := (ProbabilityMeasure.continuous_lintegral_continuousMap a).tendsto v |>.comp ht
  have eq (z : ProbabilityMeasure Y) : (∫⁻ y, (a y : ℝ≥0∞) ∂z.toMeasure) = z.toMeasure s := by
    rw [← lintegral_indicator_one hs']
    refine lintegral_congr fun y => ?_
    by_cases h : y ∈ s <;> simp [a,h]
  change Tendsto (fun i => ∫⁻ y, (a y : ℝ≥0∞) ∂(g i).toMeasure) _ _ at b
  simp_rw [eq] at b
  have e (i) : (g i).toMeasure s = μ i (f i ⁻¹' s) :=
    Measure.map_apply (measurable_of_finite _) hs'
  simp_rw [e] at b
  exact b

omit [Fintype X] [DecidableEq X] in
lemma cylinder_domination (μ ν : Measure (X → Bool)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ s, MeasurableSet s → IsClopen s → μ s ≤ ν s) : μ ≤ ν := by
  classical
  let R := measurableCylinders (fun _ : X => Bool)
  have hr : IsSetRing R := ⟨empty_mem_measurableCylinders _,
    fun _ _ => union_mem_measurableCylinders,fun _ _ => sdiff_mem_measurableCylinders⟩
  have hu : Set.univ ∈ R := univ_mem_measurableCylinders _
  have hg : MeasurableSpace.pi = MeasurableSpace.generateFrom R :=
    generateFrom_measurableCylinders.symm
  apply Measure.le_iff.mpr
  intro s hs
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨t,ht,he⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := μ+ν) hr
    ⟨{Set.univ},Set.countable_singleton _,Set.singleton_subset_iff.mpr hu,by simp⟩ hg hs
    (ENNReal.coe_pos.mpr hε)
  have hm : MeasurableSet t := hg.symm ▸ MeasurableSpace.measurableSet_generateFrom ht
  have hc : IsClopen t := by
    obtain ⟨J,T,_,rfl⟩ := (mem_measurableCylinders _).mp ht
    exact (isClopen_discrete T).preimage J.continuous_restrict
  rw [add_apply] at he
  calc
    μ s ≤ μ t + μ (symmDiff t s) :=
      (measure_mono (show s ⊆ t ∪ symmDiff t s by intro x; simp [symmDiff]; tauto)).trans
        (measure_union_le _ _)
    _ ≤ (ν s + ν (symmDiff t s)) + μ (symmDiff t s) := by
      exact add_le_add_left ((h t hm hc).trans ((measure_mono
        (show t ⊆ s ∪ symmDiff t s by intro x; simp [symmDiff]; tauto)).trans
        (measure_union_le _ _))) _
    _ ≤ _ := by rw [add_assoc,add_comm (ν (symmDiff t s))]; gcongr


def CappedHallLE (C : Set (X → Bool)) (B : ℝ) : Prop :=
  0 ≤ B ∧ (C.Nontrivial → 1 ≤ B) ∧ ∀ r F c, HallWitness C r F c →
    F.card ≤ ⌈4 * ((F.biUnion id).card:ℝ) * exp (r*log 2/4)⌉₊ → (r:ℝ) ≤ B

omit [Fintype X] in
lemma lift_witness {C : Set (X → Bool)} (F : Finset X) {r : ℕ} {J c}
    (hw : HallWitness ((fun c : X → Bool => fun x : ↥F => c x.val) '' C) r J c) :
    ∃ G b, HallWitness C r G b ∧ G.card = J.card ∧
      (J.biUnion id = univ → G.biUnion id = F) := by
  classical
  let t := fun s : Finset ↥F => s.map (Function.Embedding.subtype (· ∈ F))
  have hi : Function.Injective t := Finset.map_injective _
  have ext (s) (hs : s ∈ J) : ∃ d ∈ C, ∀ x : ↥F, d x.val = c s x := by
    obtain ⟨d,h,e⟩ := (hw.2.2.1 s hs).2
    exact ⟨d,h,congrFun e⟩
  choose! d hd he using ext
  let b := d ∘ Function.invFun t
  have eq (s) : b (t s) = d s := congrArg d (Function.leftInverse_invFun hi s)
  refine ⟨J.image t,b,?_,card_image_of_injective _ hi,?_⟩
  case refine_2 =>
    intro h
    ext x
    constructor
    · intro hx
      obtain ⟨u,hu,hx⟩ := mem_biUnion.mp hx
      obtain ⟨s,_,rfl⟩ := mem_image.mp hu
      obtain ⟨y,_,rfl⟩ := mem_map.mp hx
      exact y.property
    · intro hx
      have hy : (⟨x,hx⟩ : ↥F) ∈ J.biUnion id := by rw [h]; simp
      obtain ⟨s,hs,hy⟩ := mem_biUnion.mp hy
      exact mem_biUnion.mpr ⟨t s,mem_image_of_mem t hs,mem_map.mpr ⟨_,hy,rfl⟩⟩
  refine ⟨hw.1,hw.2.1.image _,?_,?_⟩
  · intro s hs
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hs
    rw [eq]
    exact ⟨by simpa [t] using (hw.2.2.1 _ hu).1,hd _ hu⟩
  · intro h
    rw [hits,sum_image hi.injOn,card_image_of_injective _ hi]
    refine le_trans (sum_le_sum fun s hs => ?_) (hw.2.2.2 (fun x => h x.val))
    rw [eq]
    have a : Fits (d s) h (t s) → Fits (c s) (fun x => h x.val) s := fun g x hx =>
      (g _ (mem_map.mpr ⟨x,hx,rfl⟩)).trans (he s hs x)
    split_ifs <;> grind

omit [Fintype X] in
lemma hall_restrict {C : Set (X → Bool)} {B : ℝ} (hb : HallLE C B) (F : Finset X) :
    HallLE ((fun c : X → Bool => fun x : ↥F => c x.val) '' C) B := by
  classical
  refine ⟨hb.1,fun h => hb.2.1 ?_,?_⟩
  · obtain ⟨_,⟨c,hc,rfl⟩,_,⟨d,hd,rfl⟩,hne⟩ := h
    exact ⟨c,hc,d,hd,fun e => hne (by rw [e])⟩
  intro r J c hw
  obtain ⟨G,b,h,_,_⟩ := lift_witness F hw
  exact hb.2.2 _ G b h

omit [Fintype X] in
lemma CappedHallLE.forbids {C : Set (X → Bool)} {B : ℝ} (hb : CappedHallLE C B)
    (F : Finset X) (k : ℕ) (hk : B < 8*k) :
    ¬ ∃ G c, HallWitness ((fun c : X → Bool => fun x : ↥F => c x.val) '' C) (8*k) G c ∧
      G.biUnion id = univ ∧ G.card = 4 * Fintype.card ↥F * 2^k := by
  rintro ⟨G,c,hw,hu,hg⟩
  obtain ⟨J,b,hj,e,v⟩ := lift_witness F hw
  have a := hb.2.2 _ J b hj (by
    rw [e,hg,Fintype.card_coe,v hu]
    apply Nat.cast_le (α := ℝ) |>.mp
    refine le_trans ?_ (Nat.le_ceil _)
    push_cast
    rw [show (8:ℝ)*k*log 2/4 = ↑(2*k:ℕ)*log 2 by push_cast; ring,
      exp_natCast_mul,exp_log (by norm_num)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity))
  push_cast at a
  exact hk.not_ge a

omit [Fintype X] in
theorem capped_hall_bound {C : Set (X → Bool)} (ht : C.Nontrivial)
    {B : ℝ} (hb : CappedHallLE C B) : HallLE C (790528*B) := by
  classical
  have b := hb.2.1 ht
  let k := ⌊B⌋₊+5
  let bits := 64*k+2
  have hk : 6 ≤ k := Nat.add_le_add_right (Nat.le_floor (by simpa using b : ((1:ℕ):ℝ) ≤ B)) 5
  have ek : (k:ℝ) = ⌊B⌋₊ + (5:ℝ) := by unfold k; push_cast; rfl
  refine ⟨by linarith,fun _ => by linarith,?_⟩
  intro r G c hw
  let T := G.biUnion id
  have : Nonempty ↥T := by
    obtain ⟨s,hs⟩ := hw.2.1
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < s.card by rw [(hw.2.2.1 _ hs).1]; exact hw.1)
    exact ⟨⟨x,mem_biUnion.mpr ⟨s,hs,hx⟩⟩⟩
  obtain ⟨K,hK,ν,hν⟩ := finite_hall_lists k hk
    (hb.forbids T k (by linarith [Nat.lt_floor_add_one B]))
  obtain ⟨N,hN,E,D,e⟩ := list_one_way (b := bits) hν (by unfold bits; rw [pow_add]; omega)
  let row := fun c : ↥C => (⟨fun x : ↥T => c.val x.val,c.val,c.property,rfl⟩ :
    ↥((fun c : X → Bool => fun x : ↥T => c x.val) '' C))
  let C' : Set (X → Bool) := {g | ∃ d ∈ C, ∀ x, g x = if x ∈ T then d x else false}
  have p : OneWay C' bits := by
    have ext (g : ↥C') : ∃ d : ↥C, ∀ x, g.val x = if x ∈ T then d.val x else false := by
      obtain ⟨d,hd,h⟩ := g.property
      exact ⟨⟨d,hd⟩,h⟩
    choose d hd using ext
    refine ⟨N,hN,fun j g => E j (row (d g)),fun j i x =>
      if h : x ∈ T then D j i ⟨x,h⟩ else false,?_⟩
    intro g x
    by_cases h : x ∈ T
    · simp only [hd g x,ite_eq_left h,dite_eq_left h]
      exact e (row (d g)) ⟨x,h⟩
    · simp [hd g x,h]; positivity
  let d := fun s x => if x ∈ T then c s x else false
  have h : HallWitness C' r G d := by
    refine ⟨hw.1,hw.2.1,fun s hs => ⟨(hw.2.2.1 _ hs).1,c s,(hw.2.2.1 _ hs).2,fun _ => rfl⟩,?_⟩
    intro y
    refine le_trans (sum_le_sum fun s hs => ?_) (hw.2.2.2 y)
    have a : Fits (d s) y s → Fits (c s) y s := fun t x hx =>
      (t x hx).trans (ite_eq_left (show x ∈ T from mem_biUnion.mpr ⟨s,hs,hx⟩))
    split_ifs <;> grind
  have l := (one_way_hall p).2.2 _ G d h
  unfold bits at l
  push_cast at l
  linarith [Nat.floor_le hb.1]

omit [Fintype X] in
lemma law_restriction (D : FinDist X) (F : Finset X) (h : D.supp ⊆ F) :
    ∃ (R : FinDist ↥F) (e : ↥D.supp ≃ ↥R.supp),
      (∀ i, (e i).val.val = i.val) ∧ (∀ i, R.weight (e i).val = D.weight i.val) ∧
      ∀ (c : X → Bool) (g : ↥F → Bool) (b : X → Bool),
        (∀ x : ↥F, b x.val = g x) → trueErr R (fun x => c x.val) g = trueErr D c b := by
  classical
  let f : ↥D.supp → ↥F := fun x => ⟨x.val,h x.property⟩
  have hi : Function.Injective f := fun _ _ a => Subtype.ext (congrArg (fun y : ↥F => y.val) a)
  let S := univ.image f
  let R : FinDist ↥F := {
    supp := S
    weight := fun x => D.weight x.val
    weight_nonneg := fun _ => D.weight_nonneg _
    weight_eq_zero_of_notMem := fun x hx => D.weight_eq_zero_of_notMem _ (fun h' =>
      hx (mem_image.mpr ⟨⟨x.val,h'⟩,mem_univ _,rfl⟩))
    sum_weight := by
      unfold S
      rw [sum_image hi.injOn]
      simpa only [f,univ_eq_attach,sum_attach] using
        (show ∑ x : ↥D.supp, D.weight x.val = 1 by rw [univ_eq_attach,sum_attach,D.sum_weight]) }
  let e : ↥D.supp ≃ ↥R.supp := Equiv.ofBijective
    (fun x => ⟨f x,mem_image_of_mem f (mem_univ x)⟩) (by
      constructor
      · intro a b hab; exact hi (congrArg Subtype.val hab)
      · rintro ⟨y,hy⟩
        obtain ⟨x,_,rfl⟩ := mem_image.mp hy
        exact ⟨x,rfl⟩)
  refine ⟨R,e,fun _ => rfl,fun _ => rfl,?_⟩
  intro c g b hb
  unfold trueErr
  dsimp only [R,S]
  rw [sum_image hi.injOn]
  simp_rw [← hb]
  exact (D.supp.sum_subtype (fun _ => Iff.rfl) (fun x => D.weight x * if b x ≠ c x then (1:ℝ) else 0)).symm

omit [Fintype X] [DecidableEq X] in
lemma clopen_ball (D : FinDist X) (c : X → Bool) (α : ℝ) :
    IsClopen {g : X → Bool | trueErr D c g ≤ α} := by
  classical
  let T := {v : ↥D.supp → Bool | ∑ x : ↥D.supp,
    D.weight x.val * (if v x ≠ c x.val then (1:ℝ) else 0) ≤ α}
  have e : {g : X → Bool | trueErr D c g ≤ α} = D.supp.restrict ⁻¹' T := by
    ext g
    simp only [Set.mem_ofPred_eq,Set.mem_preimage,T,trueErr]
    rw [D.supp.sum_subtype (fun _ => Iff.rfl)]
    rfl
  rw [e]
  exact (isClopen_discrete T).preimage D.supp.continuous_restrict


omit [Fintype X] in
lemma accuracy_compact {α β : ℝ} [MeasurableSpace X] [DiscreteMeasurableSpace X]
    {C : Set (X → Bool)} {n : ℕ} {ε : ℝ} (he : 0 < ε)
    (J : Finset X → Finset X) (hj : ∀ F, F ⊆ J F) (hne : ∀ F, (J F).Nonempty)
    (ha : ∀ F, ∃ A, PACAt ((fun c : X → Bool => fun x : ↥(J F) => c x.val) '' C)
      Set.univ n ε α β A) :
    ∃ A, PACAt C Set.univ n ε α β A := by
  classical
  choose A hA using ha
  let Ω := fun F => ↥(Set.univ : Set (↥(J F) → Bool))
  let r := fun F x => if h : x ∈ J F then (⟨x,h⟩ : ↥(J F)) else (hne F).to_subtype.some
  have re (F) (x : ↥(J F)) : r F x.val = x := by simp [r,x.property]
  let R := fun F (S : Fin n → X × Bool) (i : Fin n) => (r F (S i).1,(S i).2)
  let ext := fun F (h : Ω F) (x : X) => h.val (r F x)
  let U := Ultrafilter.of (atTop : Filter (Finset X))
  have lift (S : Fin n → X × Bool) := clopen_limit (Y := X → Bool) pi_le_borel_pi U
    (Ω := Ω) (fun F => A F (R F S)) (fun F => (hA F).1.1 _) ext
  choose μ hp ht using lift
  have dp : PureDP μ HammingAdj ε := by
    intro S T adj
    have d : μ S ≤ ENNReal.ofReal (exp ε) • μ T := by
      have : IsFiniteMeasure (ENNReal.ofReal (exp ε) • μ T) := ⟨by
        rw [smul_apply,smul_eq_mul,measure_univ,mul_one]; exact ENNReal.ofReal_lt_top⟩
      apply cylinder_domination
      intro s hs hc
      rw [smul_apply,smul_eq_mul]
      refine le_of_tendsto_of_tendsto (ht S s hs hc)
        (ENNReal.Tendsto.const_mul (ht T s hs hc) (Or.inr ENNReal.ofReal_ne_top))
        (Eventually.of_forall fun F => ?_)
      have a : HammingAdj (R F S) (R F T) := by
        apply le_trans _ adj
        unfold HammingDist hammingDist
        apply card_le_card
        intro i hi
        refine mem_filter.mpr ⟨mem_univ _,fun e => (mem_filter.mp hi).2 ?_⟩
        simp [R,e]
      exact (hA F).1.2.2 _ _ a _ (measurable_of_finite (ext F) hs)
    intro s _
    exact d s
  let f : (X → Bool) → ↥(Set.univ : Set (X → Bool)) := fun h => ⟨h,trivial⟩
  have hf : Measurable f := measurable_id.subtype_mk
  refine ⟨fun S => (μ S).map f,⟨fun S => ⟨by
    rw [Measure.map_apply hf MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩,
    he.le,dp.postprocess_map hf⟩,?_⟩
  intro c hc D
  let E := errorBall Set.univ D c α
  have hm : MeasurableSet E := measurableSet_errorBall _ _ _ _
  let B := f ⁻¹' E
  let sample := fun (y : Fin n → ↥D.supp) (i : Fin n) => ((y i).val,c (y i).val)
  let w := fun (y : Fin n → ↥D.supp) => ENNReal.ofReal (∏ i, D.weight (y i).val)
  rw [lintegral_sampleMeasure_of_measurableSingleton]
  simp_rw [Measure.map_apply hf (measurableSet_errorBall _ _ _ _)]
  have t : Tendsto (fun F => ∑ y, w y * A F (R F (sample y)) (ext F ⁻¹' B))
      U (𝓝 (∑ y, w y * μ (sample y) B)) := by
    refine tendsto_finsetSum _ fun y _ => ENNReal.Tendsto.const_mul
      (ht _ _ (hf hm) (clopen_ball D c α)) (Or.inr ENNReal.ofReal_ne_top)
  apply ge_of_tendsto t
  apply Eventually.filter_mono (Ultrafilter.of_le _)
  filter_upwards [eventually_ge_atTop D.supp] with F hF
  obtain ⟨P,e,ex,ew,ee⟩ := law_restriction D (J F) (hF.trans (hj F))
  have h := (hA F).2 _ ⟨c,hc,rfl⟩ P
  rw [lintegral_sampleMeasure_of_measurableSingleton] at h
  refine le_trans h (le_of_eq (Eq.symm ?_))
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin n)) e) _ _ fun y => ?_
  have ball : ext F ⁻¹' B = errorBall Set.univ P (fun x => c x.val) α := by
    ext g
    change trueErr D c (ext F g) ≤ α ↔ trueErr P _ g.val ≤ α
    rw [ee c g.val (ext F g) (fun x => by simp [ext,re])]
  have eq (i : Fin n) : r F (y i).val = (e (y i)).val := by
    rw [← ex (y i),re]
  simp only [Equiv.arrowCongr_apply,Function.comp_apply,Equiv.refl_symm,Equiv.refl_apply,w,ew,ball,R,sample,ex,eq]


omit [Fintype X] in
lemma learner_compact [MeasurableSpace X] [DiscreteMeasurableSpace X]
    {C : Set (X → Bool)} {n : ℕ} {ε : ℝ} (he : 0 < ε)
    (J : Finset X → Finset X) (hj : ∀ F, F ⊆ J F) (hne : ∀ F, (J F).Nonempty)
    (ha : ∀ F, ∃ A, Learns ((fun c : X → Bool => fun x : ↥(J F) => c x.val) '' C)
      Set.univ n ε A) :
    ∃ A, Learns C Set.univ n ε A := by
  have eq : (1:ℝ)-1/4 = 3/4 := by norm_num
  simpa only [PACAt,Learns,eq] using accuracy_compact (α := 1/4) (β := 1/4)
    (C := C) (n := n) he J hj hne (by simpa only [PACAt,Learns,eq] using ha)

omit [Fintype X] in
theorem normalized_le_hall [MeasurableSpace X] [DiscreteMeasurableSpace X]
    {C : Set (X → Bool)} (ht : C.Nontrivial) {B ε : ℝ} (hb : HallLE C B)
    (he : 0 < ε) (he1 : ε ≤ 1) :
    ∃ l : Learnable C Set.univ ε, samples l * ε ≤ 12800 * B := by
  classical
  cases finite_or_infinite X with
  | inl h =>
    let := Fintype.ofFinite X
    exact finite_normalized_le_hall ht hb he he1
  | inr h =>
    let k := ⌊B⌋₊ + 15
    have b := hb.2.1 ht
    have hk : 16 ≤ k := Nat.add_le_add_right (Nat.le_floor (by simpa using b : ((1:ℕ):ℝ) ≤ B)) 15
    have ek : (k:ℝ) = ⌊B⌋₊ + (15:ℝ) := by unfold k; push_cast; rfl
    obtain ⟨T,hT⟩ := Infinite.exists_subset_card_eq X (64*k)
    let J := fun F => F ∪ T
    let n := ⌈64 * (k:ℝ) / ε⌉₊
    have ne (F) : (J F).Nonempty := (card_pos.mp (by omega : 0 < T.card)).mono subset_union_right
    have localA (F) :
        ∃ A, Learns ((fun c : X → Bool => fun x : ↥(J F) => c x.val) '' C)
          Set.univ n ε A ∧ (n:ℝ)*ε ≤ 800*k := by
      have u : 64*k ≤ Fintype.card ↥(J F) := by
        rw [Fintype.card_coe,← hT]; exact card_le_card subset_union_right
      refine fixed_hall_private k hk u ?_ he he1
      rintro ⟨G,c,hw,_,_⟩
      have e := (hall_restrict hb (J F)).2.2 _ G c hw
      push_cast at e
      linarith [Nat.lt_floor_add_one B]
    have a := learner_compact (C := C) (n := n) he J (fun _ => subset_union_left) ne
      (fun F => (localA F).imp (fun _ h => h.1))
    let l : Learnable C Set.univ ε := ⟨n,a⟩
    have hl : samples l ≤ n := Nat.find_min' l a
    refine ⟨l,(mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) he.le).trans ?_⟩
    linarith [(localA ∅).choose_spec.2,Nat.floor_le hb.1]

omit [Fintype X] in
theorem dimension_le_hall [MeasurableSpace X] [DiscreteMeasurableSpace X]
    {C : Set (X → Bool)} (ht : C.Nontrivial) {B : ℝ} (hb : HallLE C B) :
    ∃ k : ListExists C Set.univ, PRDim k ≤ 128000 * B := by
  obtain ⟨l,hl⟩ := normalized_le_hall ht hb (by norm_num : (0:ℝ) < 1) le_rfl
  have : Nonempty X := by
    obtain ⟨c,_,d,_,h⟩ := ht
    obtain ⟨x,_⟩ := Function.ne_iff.mp h
    exact ⟨x⟩
  obtain ⟨A,hA⟩ := samples_spec l
  let k : ListExists C Set.univ := ⟨_,private_list hA⟩
  exact ⟨k,(dimension_le_normalized l k ht).trans (by linarith)⟩


omit [Fintype X] in
lemma protocol_compact {C : Set (X → Bool)} (x₀ : X) (b : ℕ)
    (a : ∀ F : Finset X, OneWay ((fun c : X → Bool =>
      fun x : ↥(insert x₀ F) => c x.val) '' C) b) : PublicCoin C b := by
  classical
  let J := fun F : Finset X => insert x₀ F
  let cls := fun F => (fun c : X → Bool => fun x : ↥(J F) => c x.val) '' C
  change ∀ F, OneWay (cls F) b at a
  unfold OneWay at a
  choose N hn E D he using a
  let Y := (↥C → Fin (2^b)) × (Fin (2^b) → X → Bool)
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  let row := fun F (c : ↥C) => (⟨fun x => c.val x.val,c.val,c.property,rfl⟩ : ↥(cls F))
  let r := fun F x => if h : x ∈ J F then (⟨x,h⟩ : ↥(J F)) else ⟨x₀,mem_insert_self _ _⟩
  let g : ∀ F, Fin (N F) → Y := fun F j =>
    (fun c => E F j (row F c),fun i x => D F j i (r F x))
  let U := Ultrafilter.of (atTop : Filter (Finset X))
  obtain ⟨μ,hμ,hlim⟩ := clopen_limit (Y := Y) le_rfl U
    (fun F => uniformSeed (N F)) (fun F => seed_prob _ (hn F)) g
  refine ⟨Y,_,μ,hμ,Prod.fst,Prod.snd,?_⟩
  intro t x
  let S := {y : Y | y.2 (y.1 t) x ≠ t.val x}
  have cl : IsClopen S := by
    have e : S = ⋃ i : Fin (2^b), {y : Y | y.1 t = i} ∩ {y : Y | y.2 i x ≠ t.val x} := by
      ext; simp [S]
    rw [e]
    apply isClopen_iUnion_of_finite
    intro i
    exact ((isClopen_discrete {i}).preimage
      (show Continuous (fun y : Y => y.1 t) by unfold Y; fun_prop)).inter
        ((isClopen_discrete {v : Bool | v ≠ t.val x}).preimage
          (show Continuous (fun y : Y => y.2 i x) by unfold Y; fun_prop))
  have ms := cl.1.measurableSet
  refine ⟨ms,le_of_tendsto (hlim S ms cl) ?_⟩
  apply Eventually.filter_mono (Ultrafilter.of_le _)
  filter_upwards [eventually_ge_atTop ({x} : Finset X)] with F hF
  have ex : (r F x).val = x := by simp [r,show x ∈ J F from mem_insert_of_mem (hF (mem_singleton_self _))]
  have h := he F (row F t) (r F x)
  change (∑ j, if D F j (E F j (row F t)) (r F x) ≠ t.val (r F x).val then (1:ℝ) else 0) ≤ _ at h
  rw [ex] at h
  exact seed_bound (hn F) (fun j => D F j (E F j (row F t)) (r F x) ≠ t.val x) h


omit [Fintype X] in
theorem public_coin_le_hall {C : Set (X → Bool)} (ht : C.Nontrivial) {B : ℝ} (hb : HallLE C B) :
    ∃ b : ℕ, PublicCoin C b ∧ (b:ℝ) ≤ 386*B := by
  classical
  obtain ⟨c,hc,d,hd,hcd⟩ := ht
  obtain ⟨x₀,hx⟩ := Function.ne_iff.mp hcd
  have b1 := hb.2.1 ⟨c,hc,d,hd,hcd⟩
  let k := ⌊B⌋₊+5
  let b := 64*k+2
  have hk : 6 ≤ k := Nat.add_le_add_right (Nat.le_floor (by simpa using b1 : ((1:ℕ):ℝ) ≤ B)) 5
  have ek : (k:ℝ) = ⌊B⌋₊ + (5:ℝ) := by unfold k; push_cast; rfl
  let J := fun F : Finset X => insert x₀ F
  let cls := fun F => (fun c : X → Bool => fun x : ↥(J F) => c x.val) '' C
  have a (F) : OneWay (cls F) b := by
    have : Nonempty ↥(J F) := ⟨⟨x₀,mem_insert_self _ _⟩⟩
    obtain ⟨K,hK,ν,hν⟩ := finite_hall_lists (C := cls F) k hk (by
      rintro ⟨G,g,hw,_,_⟩
      have e := (hall_restrict hb (J F)).2.2 _ G g hw
      push_cast at e
      linarith [Nat.lt_floor_add_one B])
    exact list_one_way hν (by unfold b; rw [pow_add]; omega)
  exact ⟨b,protocol_compact x₀ b a,by unfold b; push_cast; linarith [Nat.floor_le hb.1]⟩

omit [Fintype X] in
lemma singleton_costs [MeasurableSpace X] (c : X → Bool) {ε : ℝ} (he : 0 < ε) :
    HallLE {c} 0 ∧ PublicCoin {c} 0 ∧
    ∃ (l : ListExists {c} Set.univ) (i : Learnable {c} Set.univ ε),
      PRDim l = 0 ∧ samples i = 0 := by
  classical
  have p : OneWay {c} 0 := by
    refine ⟨1,by decide,fun _ _ => ⟨0,by decide⟩,fun _ _ => c,?_⟩
    rintro ⟨d,hd⟩ x
    obtain rfl : d = c := hd
    norm_num
  have l0 := enumeration (fun _ : Unit => c) (Set.subset_univ _)
  rw [Set.range_const,Fintype.card_unit] at l0
  let l : ListExists {c} Set.univ := ⟨_,l0⟩
  let y : ↥(Set.univ : Set (X → Bool)) := ⟨c,trivial⟩
  have a : ∃ A, Learns {c} Set.univ 0 ε A := by
    refine ⟨fun _ => Measure.dirac y,⟨fun _ => inferInstance,he.le,?_⟩,?_⟩
    · intro _ _ _ s _
      exact le_mul_of_one_le_left' ((ENNReal.one_le_ofReal).mpr (one_le_exp he.le))
    · intro d hd D
      obtain rfl : d = c := hd
      have h : y ∈ errorBall Set.univ D d (1/4) := by
        change trueErr D d d ≤ 1/4
        rw [trueErr_self]; norm_num
      rw [lintegral_const,measure_univ,mul_one,Measure.dirac_apply' _ (measurableSet_errorBall _ _ _ _),
        Set.indicator_of_mem h]
      norm_num
  let i : Learnable {c} Set.univ ε := ⟨0,a⟩
  have hl : listSize l ≤ 1 := Nat.find_min' l l0
  obtain ⟨_,h⟩ := listSize_spec l
  have e : listSize l = 1 := le_antisymm hl h.1
  exact ⟨by simpa using one_way_hall p,finite_seed_coin p,l,i,by simp [PRDim,e],
    Nat.eq_zero_of_le_zero (Nat.find_min' i a)⟩

omit [Fintype X] in
theorem hall_equivalence [MeasurableSpace X] [DiscreteMeasurableSpace X]
    {C : Set (X → Bool)} (hc : C.Nonempty) {B ε : ℝ} (hb : HallLE C B)
    (he : 0 < ε) (he1 : ε ≤ 1) :
    (∃ (l : ListExists C Set.univ) (i : Learnable C Set.univ ε) (b : ℕ),
      PRDim l ≤ 128000 * B ∧ samples i * ε ≤ 12800 * B ∧ PublicCoin C b ∧ (b:ℝ) ≤ 386*B) ∧
    (∀ l : ListExists C Set.univ, HallLE C (1024 * PRDim l)) ∧
    (∀ i : Learnable C Set.univ ε, HallLE C (1024 * (samples i * ε))) ∧
    (∀ b, PublicCoin C b → HallLE C (2048*b)) := by
  by_cases ht : C.Nontrivial
  · obtain ⟨l,hl⟩ := dimension_le_hall ht hb
    obtain ⟨i,hi⟩ := normalized_le_hall ht hb he he1
    obtain ⟨b,p,hb'⟩ := public_coin_le_hall ht hb
    exact ⟨⟨l,i,b,hl,hi,p,hb'⟩,fun _ => hall_le_dimension _ ht,
      fun _ => hall_le_normalized _ ht,fun _ => public_coin_hall⟩
  · obtain ⟨c,hc⟩ := hc
    have eq : C = {c} := Set.eq_singleton_iff_unique_mem.mpr
      ⟨hc,fun d hd => Classical.byContradiction fun h => ht ⟨d,hd,c,hc,h⟩⟩
    subst C
    obtain ⟨h0,p,l,i,hl,hi⟩ := singleton_costs c he
    have hB := hb.1
    refine ⟨⟨l,i,0,by rw [hl]; positivity,by rw [hi]; simp; positivity,p,by simp; positivity⟩,
      ?_,?_,fun _ => public_coin_hall⟩
    · intro k; rw [show PRDim k = 0 from hl]; simpa using h0
    · intro j; rw [show samples j = 0 from hi]; simpa using h0


end Compactness

section Collapse

/-- A cyclic permutation with no cycles of length one or two. -/
lemma rotate_three {I : Type} [Fintype I] (h : 3 ≤ Fintype.card I) :
    ∃ p : Equiv.Perm I, (∀ i, p i ≠ i) ∧ (∀ i, p (p i) ≠ i) := by
  let e := Fintype.equivFin I
  let p := (e.trans (finRotate _)).trans e.symm
  have a (i) : e (p i) = finRotate _ (e i) := by simp [p]
  have z : NeZero (Fintype.card I) := ⟨by omega⟩
  have v (x : Fin (Fintype.card I)) : (finRotate _ x).val =
      if x.val + 1 < Fintype.card I then x.val + 1 else 0 := by
    rw [finRotate_apply,Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < Fintype.card I)]
    by_cases e : x.val + 1 < Fintype.card I
    · rw [ite_eq_left e,Nat.mod_eq_of_lt e]
    rw [show x.val + 1 = Fintype.card I by omega,Nat.mod_self]
    split_ifs <;> omega
  refine ⟨p,?_,?_⟩
  · intro i h'
    have b := congrArg Fin.val (a i)
    rw [h',v] at b
    split_ifs at b <;> omega
  · intro i h'
    have b := congrArg Fin.val (a (p i))
    rw [h',a,v,v] at b
    split_ifs at b <;> omega

variable {C : Set (X → Bool)}

omit [DecidableEq X] in
lemma no_eight (h : ¬ Saturates C 3) {n : ℝ} {f : (X → Bool) → ℝ}
    (b : Batch C n f) (hn : 0 < n) (hf : ∀ g, f g ≤ n/8) : False := by
  classical
  apply h
  refine ⟨by decide,fair_bound _ _ _ (Or.inl le_rfl),?_⟩
  intro q hq
  obtain ⟨I,J,s,c,w,ht,he,hu⟩ := b
  obtain ⟨g,hg⟩ := hq I J s c w ht
  rw [he,hu] at hg
  exact le_of_mul_le_mul_right (by linarith [hf g]) hn

def edgeScore (b h : X → Bool) (x y : X) : ℝ :=
  if h x = b x ∧ h y ≠ b y then 1 else 0

def sameScore (b h : X → Bool) (x y z : X) : ℝ :=
  (if h x = b x ∧ h y = b y ∧ h z = b z then 1 else 0) +
  (if h x ≠ b x ∧ h y ≠ b y ∧ h z ≠ b z then 1 else 0)

omit [Fintype X] in
lemma path_test (b : X → Bool) (x y z : X)
    {i j k : X → Bool} (hi : i ∈ C) (hj : j ∈ C) (hk : k ∈ C)
    (ix : i x = b x) (iy : i y = b y) (iz : i z ≠ b z)
    (jx : j x = b x) (jy : j y ≠ b y) (jz : j z = b z)
    (kx : k x = b x) (ky : k y ≠ b y) (kz : k z ≠ b z) :
    Batch C 4 (fun h => edgeScore b h x y + edgeScore b h x z) := by
  have a := Batch.test x y z k hk
  have d := (a.add a).add ((Batch.test x y z i hi).add (Batch.test x y z j hj))
  convert d using 1
  · norm_num
  · funext h
    have e {u v w : Bool} (a : v ≠ w) : u = v ↔ u ≠ w := by cases u <;> cases v <;> cases w <;> simp_all
    simp only [edgeScore,ix,iy,jx,jz,kx,e iz,e jy,e ky,e kz]
    split_ifs <;> grind

omit [Fintype X] in
lemma mono_test (b : X → Bool) (x y z : X)
    {i j : X → Bool} (hi : i ∈ C) (hj : j ∈ C)
    (ix : i x = b x) (iy : i y = b y) (iz : i z = b z)
    (jx : j x ≠ b x) (jy : j y ≠ b y) (jz : j z ≠ b z) :
    Batch C 2 (fun h => sameScore b h x y z) := by
  have e {u v w : Bool} (a : v ≠ w) : u = v ↔ u ≠ w := by cases u <;> cases v <;> cases w <;> simp_all
  have a := (Batch.test x y z i hi).add (Batch.test x y z j hj)
  simp only [ix,iy,iz,e jx,e jy,e jz,one_add_one_eq_two] at a
  exact a

omit [Fintype X] in
omit [DecidableEq X] in
lemma edge_cycle {I : Type} [Fintype I] (b : X → Bool) (x y : I → X) (p : Equiv.Perm I)
    (h : ∀ i, Batch C 4 (fun g => edgeScore b g (x i) (y i) + edgeScore b g (x i) (y (p i))))
    (e : ∀ i, x (p i) = x i) :
    Batch C (Fintype.card I * 4) (fun g => 2 * ∑ i, edgeScore b g (x i) (y i)) := by
  have a := Batch.total _ h
  convert a using 1
  funext g
  rw [sum_add_distrib,two_mul]
  have u := Equiv.sum_comp p (fun i => edgeScore b g (x i) (y i))
  simp_rw [e] at u
  rw [u]

omit [DecidableEq X] in
lemma dense_cycles {I : Type} [Fintype I] [Nonempty I] (h : ¬ Saturates C 3)
    (b : X → Bool) (x : I → X) (p q : Equiv.Perm I)
    (e : ∀ i, x (q i) = x i)
    (a : ∀ i, Batch C 2 (fun g => sameScore b g (x i) (x (p i)) (x (p (p i)))))
    (u : ∀ i, Batch C 4 (fun g => edgeScore b g (x i) (x (p i)) + edgeScore b g (x i) (x (p (q i)))))
    (v : ∀ i, Batch C 4 (fun g => edgeScore b g (x i) (x (p.symm (p.symm i))) +
      edgeScore b g (x i) (x (p.symm (p.symm (q i)))))) : False := by
  have m := Batch.total _ a
  have f := edge_cycle b x (fun i => x (p i)) q u e
  have r := edge_cycle b x (fun i => x (p.symm (p.symm i))) q v e
  refine no_eight h ((((m.add m).add f).add f).add r) (by positivity) ?_
  intro g
  have eq (i : I) : sameScore b g (x i) (x (p i)) (x (p (p i))) +
      edgeScore b g (x i) (x (p i)) + edgeScore b g (x (p i)) (x (p (p i))) +
      edgeScore b g (x (p (p i))) (x i) = 1 := by
    unfold edgeScore sameScore
    split_ifs <;> grind
  have s := sum_congr (rfl : (univ : Finset I) = univ) (fun i _ => eq i)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at s
  have y := Equiv.sum_comp p (fun i => edgeScore b g (x i) (x (p i)))
  have z := Equiv.sum_comp (p.trans p) (fun i => edgeScore b g (x i) (x (p.symm (p.symm i))))
  simp only [Equiv.trans_apply,Equiv.symm_apply_apply] at z
  linarith


lemma rotate_fibers {I A : Type} [Fintype I] [DecidableEq A] (f : I → A)
    (h : ∀ a, 3 ≤ Fintype.card {i // f i = a}) :
    ∃ p : Equiv.Perm I, (∀ i, f (p i) = f i) ∧ (∀ i, p i ≠ i) ∧ (∀ i, p (p i) ≠ i) := by
  choose r hr hs using fun a => rotate_three (h a)
  let e := Equiv.sigmaFiberEquiv f
  let p := (e.symm.trans (Equiv.sigmaCongrRight r)).trans e
  have eq (a : A) (i : {i // f i = a}) : p (e ⟨a,i⟩) = e ⟨a,r a i⟩ := by simp [p]
  refine ⟨p,?_,?_,?_⟩
  · intro j
    obtain ⟨⟨a,i⟩,rfl⟩ := e.surjective j
    rw [eq]
    exact (r a i).property.trans i.property.symm
  · intro j
    obtain ⟨⟨a,i⟩,rfl⟩ := e.surjective j
    rw [eq]
    exact fun h => hr a i (Subtype.ext h)
  · intro j
    obtain ⟨⟨a,i⟩,rfl⟩ := e.surjective j
    rw [eq,eq]
    exact fun h => hs a i (Subtype.ext h)

def LinearOn (R : Finset (X → Bool)) (T : Finset X) (b : X → Bool) : Prop :=
  ∀ c ∈ R, ∀ d ∈ R, ∀ x ∈ T, ∀ y ∈ T, c x = b x → c y = b y →
    d x = b x → d y = b y → x ≠ y → c = d

theorem no_core (h : ¬ Saturates C 3) (b : X → Bool)
    (R : Finset (X → Bool)) (T : Finset X) (hr : R.Nonempty) (hc : ∀ c ∈ R, c ∈ C)
    (lin : LinearOn R T b)
    (rows : ∀ c ∈ R, 3 ≤ (T.filter fun x => c x = b x).card)
    (cols : ∀ x ∈ T, 4 ≤ (R.filter fun c => c x = b x).card) : False := by
  classical
  let I := {p : ↥R × ↥T // p.1.val p.2.val = b p.2.val}
  let l := fun i : I => i.val.1
  let a := fun i : I => i.val.2
  let x := fun i : I => (a i).val
  let c := fun i : I => (l i).val
  have inc (i) : c i (x i) = b (x i) := i.property
  have rf (d : ↥R) : 3 ≤ Fintype.card {i // l i = d} := by
    let S := T.filter fun y => d.val y = b y
    let f : ↥S → {i // l i = d} := fun y =>
      ⟨⟨(d,⟨y.val,(mem_filter.mp y.property).1⟩),(mem_filter.mp y.property).2⟩,rfl⟩
    have e : Function.Injective f := fun _ _ he =>
      Subtype.ext (congrArg (fun z => x z.val) he)
    exact (rows _ d.property).trans (by simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f e)
  have cf (y : ↥T) : 3 ≤ Fintype.card {i // a i = y} := by
    let S := R.filter fun d => d y.val = b y.val
    let f : ↥S → {i // a i = y} := fun d =>
      ⟨⟨(⟨d.val,(mem_filter.mp d.property).1⟩,y),(mem_filter.mp d.property).2⟩,rfl⟩
    have e : Function.Injective f := fun _ _ he =>
      Subtype.ext (congrArg (fun z => c z.val) he)
    have hh := Fintype.card_le_of_injective f e
    rw [Fintype.card_coe] at hh
    exact (show 3 ≤ 4 by decide).trans ((cols _ y.property).trans hh)
  have : Nonempty I := by
    obtain ⟨d⟩ := hr.to_subtype
    exact (Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide : 0 < 3) (rf d))).map Subtype.val
  obtain ⟨p,pl,pn,pp⟩ := rotate_fibers l rf
  obtain ⟨q,qa,qn,_⟩ := rotate_fibers a cf
  have inj (i j) (h1 : c i = c j) (h2 : x i = x j) : i = j :=
    Subtype.ext (Prod.ext (Subtype.ext h1) (Subtype.ext h2))
  have cp (i) : c (p i) = c i := congrArg Subtype.val (pl i)
  have xq (i) : x (q i) = x i := congrArg Subtype.val (qa i)
  have qdiff (i) : c (q i) ≠ c i := fun e => qn i (inj _ _ e (xq i))
  have diff (i) : x (p i) ≠ x i := fun e => pn i (inj _ _ (cp i) e)
  have avoid (i) (d) (hd : d ∈ R) (hne : d ≠ c i) (hdx : d (x i) = b (x i))
      (y) (hy : y ∈ T) (hyx : y ≠ x i) (iy : c i y = b y) : d y ≠ b y :=
    fun dy => hne (lin _ hd _ (l i).property _ hy _ (a i).property dy hdx iy (inc i) hyx)
  have paths (f : I → I) (same : ∀ i, c (f i) = c i) (ne : ∀ i, x (f i) ≠ x i) (i : I) :
      Batch C 4 (fun g => edgeScore b g (x i) (x (f i)) + edgeScore b g (x i) (x (f (q i)))) := by
    have u (j) : c j (x (f j)) = b (x (f j)) := by rw [← same j]; exact inc _
    have v : c (q i) (x i) = b (x i) := by simpa only [xq] using inc (q i)
    obtain ⟨d,hd,hn⟩ := exists_mem_notMem_of_card_lt_card
      (lt_of_lt_of_le (show ({c i,c (q i)} : Finset _).card < 4 by
        have := card_insert_le (c i) ({c (q i)} : Finset _); simp at this; omega)
        (cols _ (a i).property))
    obtain ⟨dr,dx⟩ := mem_filter.mp hd
    simp only [mem_insert,mem_singleton,not_or] at hn
    refine path_test b _ _ _ (hc _ (l i).property) (hc _ (l (q i)).property) (hc _ dr)
      (inc i) (u i) ?_ v ?_ (u _) dx ?_ ?_
    · exact avoid (q i) _ (l i).property (qdiff i).symm (by rw [xq]; exact inc i)
        _ (a _).property (ne _) (u _)
    · exact avoid i _ (l (q i)).property (qdiff i) v _ (a _).property (ne _) (u _)
    · exact avoid i d dr hn.1 dx _ (a _).property (ne _) (u _)
    · exact avoid (q i) d dr hn.2 (by rw [xq]; exact dx) _ (a _).property (ne _) (u _)
  have back (i) : c (p.symm (p.symm i)) = c i := by
    have e (j) : c (p.symm j) = c j := by simpa using (cp (p.symm j)).symm
    rw [e,e]
  refine dense_cycles h b x p q xq ?_ (paths p cp diff) (paths _ back ?_)
  · intro i
    have iu : c i (x (p i)) = b (x (p i)) := by rw [← cp i]; exact inc _
    have iv : c i (x (p (p i))) = b (x (p (p i))) := by simpa only [cp] using inc (p (p i))
    let y := x (p (q i))
    have yne : y ≠ x i := by unfold y; rw [← xq i]; exact diff _
    have qi : c (q i) (x i) = b (x i) := by simpa only [xq] using inc (q i)
    have qy : c (q i) y = b y := by simpa only [cp] using inc (p (q i))
    have ny := avoid (q i) _ (l i).property (qdiff i).symm (by rw [xq]; exact inc i)
      y (a _).property (by rw [xq]; exact yne) qy
    let S := R.filter fun d => d y = b y
    let U := ({x i,x (p i),x (p (p i))} : Finset X)
    have existsD : ∃ d ∈ S, ∀ z ∈ U, d z ≠ b z := by
      by_contra! e
      have : Nonempty X := ⟨y⟩
      choose! z hz he using e
      have injZ : Set.InjOn z (S : Set (X → Bool)) := by
        intro d hd g hg eq
        obtain ⟨dr,dy⟩ := mem_filter.mp hd
        obtain ⟨gr,gy⟩ := mem_filter.mp hg
        have u := hz d hd
        simp only [U,mem_insert,mem_singleton] at u
        have v : z d ∈ T := by rcases u with h|h|h <;> rw [h] <;> exact (a _).property
        have w : c i (z d) = b (z d) := by rcases u with h|h|h <;> rw [h] <;> first | assumption | exact inc _
        exact lin d dr g gr y (a _).property _ v dy (he d hd) gy (by rw [eq]; exact he g hg)
          (by rintro h; exact ny (h.symm ▸ w))
      have sm := card_le_card_of_injOn z (fun _ hd => hz _ hd) injZ
      have lo : 4 ≤ S.card := cols _ (a _).property
      have up : U.card ≤ 3 := card_le_three
      omega
    obtain ⟨d,hd,hz⟩ := existsD
    exact mono_test b _ _ _ (hc _ (l i).property) (hc _ (mem_filter.mp hd).1)
      (inc i) iu iv (hz _ (by simp [U])) (hz _ (by simp [U])) (hz _ (by simp [U]))
  · intro i hi
    have e := congrArg (fun j => p (p j)) (inj _ _ (back i) hi)
    exact pp i (by simpa using e.symm)


lemma narrow_branch (h : ¬ Saturates C 3) (x : X) :
    ∃ b : Bool, ∀ y : X, ∃ d : Bool, Set.Subsingleton {c ∈ C | c x = b ∧ c y = d} := by
  classical
  by_contra! e
  have branch (b : Bool) : ∃ f, Batch C 4 f ∧ ∀ g, f g ≤ if g x = b then 1 else 0 := by
    obtain ⟨y,hy⟩ := e b
    have pair (d : Bool) : ∃ f, Batch C 2 f ∧
        ∀ g, f g ≤ if g x = b ∧ g y = d then 1 else 0 := by
      obtain ⟨i,⟨hi,ix,iy⟩,j,⟨hj,jx,jy⟩,hne⟩ := hy d
      obtain ⟨z,hz⟩ := Function.ne_iff.mp hne
      have a := (Batch.test x y z i hi).add (Batch.test x y z j hj)
      rw [one_add_one_eq_two] at a
      refine ⟨_,a,fun g => ?_⟩
      simp only [ix,iy,jx,jy]
      split_ifs <;> grind
    obtain ⟨f,hf,ef⟩ := pair true
    obtain ⟨g,hg,eg⟩ := pair false
    have a := hf.add hg
    rw [show (2:ℝ)+2=4 by norm_num] at a
    refine ⟨_,a,fun k => (add_le_add (ef k) (eg k)).trans ?_⟩
    split_ifs <;> grind
  obtain ⟨f,hf,ef⟩ := branch true
  obtain ⟨g,hg,eg⟩ := branch false
  refine no_eight h (hf.add hg) (by norm_num) fun k => (add_le_add (ef k) (eg k)).trans ?_
  cases k x <;> norm_num

lemma peel (hcore : ¬ Saturates C 3)
    (b : X → Bool) (R : Finset (X → Bool)) (T : Finset X)
    (hc : ∀ c ∈ R, c ∈ C) (lin : LinearOn R T b) :
    ∃ (u : (X → Bool) → Finset X) (v : X → Finset (X → Bool)),
      (∀ c, (u c).card ≤ 2 ∧ u c ⊆ T) ∧ (∀ x, (v x).card ≤ 3 ∧ v x ⊆ R) ∧
      ∀ c ∈ R, ∀ x ∈ T, c x = b x ↔ x ∈ u c ∨ c ∈ v x := by
  classical
  induction n : R.card + T.card using Nat.strong_induction_on generalizing R T with
  | ind n ih =>
    by_cases hr : R.Nonempty
    swap
    · exact ⟨fun _ => ∅,fun _ => ∅,by simp,by simp,by simp [not_nonempty_iff_eq_empty.mp hr]⟩
    by_cases e : ∀ c ∈ R, 3 ≤ (T.filter fun x => c x = b x).card
    · have a : ¬ ∀ x ∈ T, 4 ≤ (R.filter fun c => c x = b x).card := no_core hcore b R T hr hc lin e
      push Not at a
      obtain ⟨x,hx,low⟩ := a
      obtain ⟨u,v,hu,hv,he⟩ := ih (R.card+(T.erase x).card) (by
        have := card_erase_lt_of_mem hx; omega) R (T.erase x) hc
        (fun c h d g y hy z hz => lin c h d g y (mem_of_mem_erase hy) z (mem_of_mem_erase hz)) rfl
      refine ⟨u,Function.update v x (R.filter fun c => c x = b x),
        fun c => ⟨(hu c).1,(hu c).2.trans (erase_subset _ _)⟩,?_,?_⟩
      · intro y; by_cases h : y = x
        · subst y; rw [Function.update_self]; exact ⟨by omega,filter_subset _ _⟩
        · rw [Function.update_of_ne h]; exact hv y
      · intro c h y hy
        by_cases f : y = x
        · subst y
          have a : x ∉ u c := fun z => notMem_erase _ _ ((hu c).2 z)
          simp [a,h]
        · rw [Function.update_of_ne f]
          exact he c h y (mem_erase.mpr ⟨f,hy⟩)
    · push Not at e
      obtain ⟨c,hc',low⟩ := e
      obtain ⟨u,v,hu,hv,he⟩ := ih ((R.erase c).card+T.card) (by
        have := card_erase_lt_of_mem hc'; omega) (R.erase c) T
        (fun _ h => hc _ (mem_of_mem_erase h))
        (fun d hd g hg => lin d (mem_of_mem_erase hd) g (mem_of_mem_erase hg)) rfl
      refine ⟨Function.update u c (T.filter fun x => c x = b x),v,?_,
        fun x => ⟨(hv x).1,(hv x).2.trans (erase_subset _ _)⟩,?_⟩
      · intro d; by_cases h : d = c
        · subst d; rw [Function.update_self]; exact ⟨by omega,filter_subset _ _⟩
        · rw [Function.update_of_ne h]; exact hu d
      · intro d hd x hx
        by_cases f : d = c
        · subst d
          have a : c ∉ v x := fun z => notMem_erase _ _ ((hv x).2 z)
          simp [a,hx]
        · rw [Function.update_of_ne f]
          exact he d (mem_erase.mpr ⟨f,hd⟩) x hx


lemma compressed (h : ¬ Saturates C 3) :
    ∃ (b : X → Bool) (r : X → X) (u : (X → Bool) → Finset X)
      (v E : X → Finset (X → Bool)),
      (∀ c, (u c).card ≤ 2) ∧ (∀ x, (v x).card ≤ 3) ∧ (∀ x, (E x).card ≤ 2) ∧
      ∀ c ∈ C, ∀ x, c x = b x ↔ ((r x ∈ u c ∨ c ∈ v (r x)) ↔ c ∉ E x) := by
  classical
  choose b hb using narrow_branch h
  let R := C.toFinset
  have hc : ∀ c ∈ R, c ∈ C := by simp [R]
  let P := univ.filter fun T => LinearOn R T b
  have ne : P.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _,by simp [LinearOn]⟩⟩
  obtain ⟨T,ht,maximal⟩ := P.exists_max_image card ne
  have lin := (mem_filter.mp ht).2
  obtain ⟨u,v,hu,hv,he⟩ := peel h b R T hc lin
  let A := fun x => R.filter fun c => c x = b x
  have rep (x) : ∃ y ∈ T, x = y ∨ 1 < (A x ∩ A y).card := by
    by_cases hx : x ∈ T
    · exact ⟨x,hx,Or.inl rfl⟩
    by_contra! e
    have small (y) (hy : y ∈ T) (c) (cR : c ∈ R) (d) (dR : d ∈ R)
        (cx : c x = b x) (cy : c y = b y) (dx : d x = b x) (dy : d y = b y) : c = d :=
      card_le_one.mp (e y hy).2 c (by simp [A,cR,cx,cy]) d (by simp [A,dR,dx,dy])
    have a : insert x T ∈ P := by
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      intro c cR d dR y hy z hz cy cz dy dz yz
      rcases mem_insert.mp hy with rfl|u <;> rcases mem_insert.mp hz with rfl|w
      · contradiction
      · exact small _ w _ cR _ dR cy cz dy dz
      · exact small _ u _ cR _ dR cz cy dz dy
      · exact lin _ cR _ dR _ u _ w cy cz dy dz yz
    have := maximal _ a
    rw [card_insert_of_notMem hx] at this
    omega
  choose r hr ha using rep
  have diff (x y) (e : 1 < (A x ∩ A y).card) : (A x \ A y).card ≤ 1 := by
    obtain ⟨d,hd⟩ := hb x y
    have nd : d ≠ b y := by
      intro f
      obtain ⟨i,hi,j,hj,hne⟩ := one_lt_card.mp e
      simp only [A,mem_inter,mem_filter] at hi hj
      exact hne (hd ⟨hc _ hi.1.1,hi.1.2,f ▸ hi.2.2⟩ ⟨hc _ hj.1.1,hj.1.2,f ▸ hj.2.2⟩)
    have sub (i) (hi : i ∈ A x \ A y) : i ∈ {c ∈ C | c x = b x ∧ c y = d} := by
      simp only [A,mem_sdiff,mem_filter] at hi
      have u : i y ≠ b y := fun a => hi.2 ⟨hi.1.1,a⟩
      exact ⟨hc _ hi.1.1,hi.1.2,by cases e : i y <;> cases f : b y <;> cases g : d <;> simp_all only [ne_eq, not_true_eq_false, Bool.false_eq_true, Bool.true_eq_false, not_false_eq_true]⟩
    exact card_le_one.mpr fun i hi j hj => hd (sub i hi) (sub j hj)
  let E := fun x => (A x \ A (r x)) ∪ (A (r x) \ A x)
  refine ⟨b,r,u,v,E,fun c => (hu c).1,fun x => (hv x).1,?_,?_⟩
  · intro x
    rcases ha x with e|e
    · have a := congrArg A e
      simp [E,← a]
    · exact (card_union_le _ _).trans (Nat.add_le_add (diff _ _ e)
        (diff _ _ (by rw [inter_comm]; exact e)))
  · intro c cc x
    have cr : c ∈ R := by simpa [R] using cc
    rw [← he c cr _ (hr x)]
    simp only [E,A,mem_union,mem_sdiff,mem_filter,cr,true_and]
    tauto


lemma hash_collision (M : ℕ) [NeZero M] (a b : X) :
    (∑ g : X → Fin M, if a ≠ b ∧ g a = g b then (1:ℝ) else 0) ≤
      (Fintype.card (X → Fin M) : ℝ) / M := by
  classical
  by_cases e : a = b
  · simp [e]; positivity
  let S := univ.filter fun g : X → Fin M => a ≠ b ∧ g a = g b
  let f := fun t : ↥S × Fin M => Function.update t.1.val a t.2
  have inj : Function.Injective f := by
    rintro ⟨⟨g,hg⟩,i⟩ ⟨⟨h,hh⟩,j⟩ u
    change Function.update g a i = Function.update h a j at u
    have ij : i = j := by simpa using congrFun u a
    have k (x) (hx : x ≠ a) : g x = h x := by simpa [hx] using congrFun u x
    have gh : g = h := by
      funext x
      by_cases z : x = a
      · rw [z,(mem_filter.mp hg).2.2,(mem_filter.mp hh).2.2,k b (Ne.symm e)]
      exact k _ z
    subst g; subst j; rfl
  have u := Fintype.card_le_of_injective f inj
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin] at u
  have hm := NeZero.pos M
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,le_div_iff₀ (by positivity)]
  exact_mod_cast u

omit [Fintype X] in
lemma pair_of_small {s : Finset X} (h : s.card ≤ 2) :
    ∃ a b : Option X, ∀ x, x ∈ s ↔ some x = a ∨ some x = b := by
  interval_cases n : s.card
  · exact ⟨none,none,by simp [card_eq_zero.mp n]⟩
  · obtain ⟨a,rfl⟩ := card_eq_one.mp n
    exact ⟨some a,none,by simp⟩
  · obtain ⟨a,b,_,rfl⟩ := card_eq_two.mp n
    exact ⟨some a,some b,by simp⟩

abbrev TripleMsg (M : ℕ) := Fin M × Fin M × Fin M

set_option maxHeartbeats 600000 in
lemma hash_protocol (h : ¬ Saturates C 3) (M : ℕ) [NeZero M] :
    ∃ (G : Type) (_ : Fintype G) (_ : Nonempty G)
      (E : G → ↥C → TripleMsg M) (D : G → TripleMsg M → X → Bool),
      ∀ c : ↥C, ∀ x, (∑ j, if D j (E j c) x ≠ c.val x then (1:ℝ) else 0) ≤
        7 * ((Fintype.card G:ℝ) / M) := by
  classical
  obtain ⟨b,r,u,v,W,hu,hv,hw,he⟩ := compressed h
  choose a z ha using fun c => pair_of_small (hu c)
  let Y := (X → Bool) ⊕ Option X
  let G := Y → Fin M
  let R : (X → Bool) → Y := Sum.inl
  let T : Option X → Y := Sum.inr
  let P := fun (g : G) (d : Fin M) (s : Finset (X → Bool)) => ∃ j ∈ s, d = g (R j)
  let E := fun (g : G) (c : ↥C) => (g (R c.val),g (T (a c.val)),g (T (z c.val)))
  let D := fun (g : G) (t : TripleMsg M) x =>
    if ((g (T (some (r x))) = t.2.1 ∨ g (T (some (r x))) = t.2.2 ∨ P g t.1 (v (r x))) ↔
      ¬ P g t.1 (W x)) then b x else !(b x)
  refine ⟨G,inferInstance,inferInstance,E,D,?_⟩
  intro c x
  let y := T (some (r x))
  let S := ({(y,T (a c.val)),(y,T (z c.val))} : Finset (Y × Y)) ∪
    ((v (r x) ∪ W x).image fun j => (R c.val,R j))
  have small : S.card ≤ 7 := (card_union_le _ _).trans (Nat.add_le_add card_le_two
    (card_image_le.trans ((card_union_le _ _).trans (Nat.add_le_add (hv _) (hw _)))))
  let bad := fun (g : G) (p : Y × Y) => p.1 ≠ p.2 ∧ g p.1 = g p.2
  have ok (g : G) (good : ∀ p ∈ S, ¬ bad g p) : D g (E g c) x = c.val x := by
    have test (j k) (t : (j,k) ∈ S) : g j = g k ↔ j = k :=
      ⟨fun e => Classical.byContradiction fun n => good _ t ⟨n,e⟩,fun e => congrArg g e⟩
    have rows (s : Finset (X → Bool)) (hs : s ⊆ v (r x) ∪ W x) :
        P g (g (R c.val)) s ↔ c.val ∈ s := by
      constructor
      · rintro ⟨j,hj,e⟩
        have u := (test _ _ (mem_union_right _ (mem_image.mpr ⟨j,hs hj,rfl⟩))).mp e
        exact (Sum.inl.inj u).symm ▸ hj
      · intro t; exact ⟨_,t,rfl⟩
    have ea := test y (T (a c.val)) (by simp [S])
    have ez := test y (T (z c.val)) (by simp [S])
    have eq := he c.val c.property x
    rw [ha] at eq
    have ff (u v : Bool) (n : v ≠ u) : (!u) = v := by cases u <;> cases v <;> first | rfl | exact False.elim (n rfl)
    have ta : g (T (some (r x))) = g (T (a c.val)) ↔ some (r x) = a c.val :=
      ea.trans ⟨Sum.inr.inj,congrArg T⟩
    have tz : g (T (some (r x))) = g (T (z c.val)) ↔ some (r x) = z c.val :=
      ez.trans ⟨Sum.inr.inj,congrArg T⟩
    simp only [D,E,rows _ subset_union_left,rows _ subset_union_right,ta,tz]
    rw [or_assoc] at eq
    split_ifs with t
    · exact (eq.mpr t).symm
    · exact ff _ _ (mt eq.mp t)
  calc
    _ ≤ ∑ j : G, ∑ p ∈ S, if bad j p then (1:ℝ) else 0 := by
      refine sum_le_sum fun g _ => ?_
      split_ifs with e
      · have a := mt (ok g) e
        push Not at a
        obtain ⟨p,hp,u⟩ := a
        exact le_trans (by rw [ite_eq_left u]) (single_le_sum (f := fun p => if bad g p then (1:ℝ) else 0)
          (by intros; split <;> norm_num) hp)
      · exact sum_nonneg fun _ _ => by split <;> norm_num
    _ ≤ ∑ _p ∈ S, (Fintype.card G : ℝ)/M := by
      rw [sum_comm]
      exact sum_le_sum fun p _ => hash_collision M p.1 p.2
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast small) (by positivity)


omit [Fintype X] [DecidableEq X] in
lemma finite_messages {G D : Type} [Fintype G] [Nonempty G] [Fintype D] [Nonempty D]
    (e : G → ↥C → D) (d : G → D → X → Bool) {b : ℕ} (size : Fintype.card D ≤ 2^b)
    (a : ∀ c : ↥C, ∀ x, (∑ j, if d j (e j c) x ≠ c.val x then (1:ℝ) else 0) ≤
      (Fintype.card G:ℝ)/3) : OneWay C b := by
  classical
  let f := (Fintype.equivFin G).symm
  let u := (Fintype.equivFin D).toEmbedding.trans (Fin.castLEEmb size)
  refine ⟨_,Fintype.card_pos (α := G),fun j c => u (e (f j) c),
    fun j t => d (f j) (Function.invFun u t),?_⟩
  intro c x
  simp only [Function.leftInverse_invFun u.injective _]
  exact (f.sum_comp (fun j => if d j (e j c) x ≠ c.val x then (1:ℝ) else 0)).le.trans (a c x)

theorem finite_cd_two_protocol (h : ¬ Saturates C 3) : OneWay C 15 := by
  obtain ⟨G,fg,ng,E,D,he⟩ := hash_protocol h 21
  exact finite_messages E D (by norm_num [TripleMsg]) fun c x =>
    (he c x).trans (by push_cast; linarith)


set_option maxHeartbeats 600000 in
theorem finite_cd_two_profile (h : ¬ Saturates C 3) (m : ℕ) (hm : 0 < m) :
    Guarantee C m (1/(2*(14*m:ℝ)^3)) := by
  classical
  let M := 14*m
  have pm : 0 < M := by unfold M; positivity
  have nz : NeZero M := ⟨pm.ne'⟩
  obtain ⟨G,fg,ng,E,D,he⟩ := hash_protocol h M
  intro I J s c w ht
  let N := (Fintype.card G:ℝ)
  have pn : 0 < N := by unfold N; positivity
  let loss := fun (t : ↥C) (j : G) x => if D j (E j t) x ≠ t.val x then (1:ℝ) else 0
  let win := fun (i : I) (j : G) a => if Fits (c i) (D j a) (s i) then (1:ℝ) else 0
  have hw (i) (hi : i ∈ J) : N/2 ≤ ∑ j, ∑ a, win i j a := by
    let t : ↥C := ⟨c i,(ht i hi).2.2.1⟩
    have e : (∑ j, ∑ x ∈ s i, loss t j x) ≤ N/2 := by
      rw [sum_comm]
      calc
        _ ≤ ∑ _x ∈ s i, 7 * (N/M) := sum_le_sum fun x _ => he t x
        _ ≤ (m:ℝ) * (7 * (N/M)) := by
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast (ht i hi).2.1) (by positivity)
        _ = _ := by unfold M; push_cast; field_simp; ring
    have v (j : G) : 1 ≤ (∑ a, win i j a) + ∑ x ∈ s i, loss t j x := by
      have hw0 (a) : 0 ≤ win i j a := by unfold win; split <;> norm_num
      have hl0 (x) : 0 ≤ loss t j x := by unfold loss; split <;> norm_num
      by_cases good : Fits (c i) (D j (E j t)) (s i)
      · exact le_add_of_le_of_nonneg ((show 1 ≤ win i j (E j t) by simp [win,good]).trans
          (single_le_sum (fun a _ => hw0 a) (mem_univ _))) (sum_nonneg fun x _ => hl0 x)
      · unfold Fits at good
        push Not at good
        obtain ⟨x,hx,hne⟩ := good
        exact le_add_of_nonneg_of_le (sum_nonneg fun a _ => hw0 a)
          ((show 1 ≤ loss t j x by simp [loss,show D j (E j t) x ≠ t.val x from hne]).trans
            (single_le_sum (fun x _ => hl0 x) hx))
    have z := sum_le_sum (s := univ) (fun j _ => v j)
    rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at z
    change N ≤ _ at z
    linarith
  let score := fun y => ∑ i ∈ J, w i * if Fits (c i) y (s i) then (1:ℝ) else 0
  obtain ⟨y,_,best⟩ := univ.exists_max_image score univ_nonempty
  refine ⟨y,?_⟩
  have u : (∑ i ∈ J, w i) * (N/2) ≤ N * ((M:ℝ)^3 * score y) := by
    rw [sum_mul]
    calc
      _ ≤ ∑ i ∈ J, w i * ∑ j, ∑ a, win i j a :=
        sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hw _ hi) (ht _ hi).2.2.2
      _ = ∑ j, ∑ a, score (D j a) := by
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_comm
      _ ≤ ∑ _j : G, ∑ _a : TripleMsg M, score y :=
        sum_le_sum fun _ _ => sum_le_sum fun _ _ => best _ (mem_univ _)
      _ = _ := by simp [N,TripleMsg,pow_succ,mul_assoc]
  change _ ≤ score y
  have z : (M:ℝ) = 14*m := by unfold M; push_cast; rfl
  rw [z] at u
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ pn
  linarith


omit [Fintype X] [DecidableEq X] in
lemma guarantee_restrict {m : ℕ} {q : ℝ} (h : Guarantee C m q) (F : Finset X) :
    Guarantee ((fun c : X → Bool => fun x : ↥F => c x.val) '' C) m q := by
  classical
  intro I J s c w ht
  let t := fun i => (s i).map (Function.Embedding.subtype (· ∈ F))
  have ext (i) (hi : i ∈ J) : ∃ d ∈ C, ∀ x : ↥F, d x.val = c i x := by
    obtain ⟨d,h,e⟩ := (ht i hi).2.2.1
    exact ⟨d,h,congrFun e⟩
  choose! d hd he using ext
  obtain ⟨g,hg⟩ := h I J t d w (fun i hi => ⟨(ht i hi).1.map,
    by simpa [t] using (ht i hi).2.1,hd i hi,(ht i hi).2.2.2⟩)
  refine ⟨fun x => g x.val,hg.trans (sum_le_sum fun i hi => ?_)⟩
  have a : Fits (d i) g (t i) → Fits (c i) (fun x => g x.val) (s i) := fun u x hx =>
    (u _ (mem_map.mpr ⟨x,hx,rfl⟩)).trans (he i hi x)
  apply mul_le_mul_of_nonneg_left _ (ht i hi).2.2.2
  split_ifs <;> norm_num; grind

omit [Fintype X] in
lemma guarantee_local {m : ℕ} {q : ℝ} (h : ∀ F : Finset X,
    Guarantee ((fun c : X → Bool => fun x : ↥F => c x.val) '' C) m q) :
    Guarantee C m q := by
  classical
  intro I J s c w ht
  let F := J.biUnion s
  let t := fun i => (s i).subtype (· ∈ F)
  have incl (i) (hi : i ∈ J) (x) (hx : x ∈ s i) : x ∈ F := mem_biUnion.mpr ⟨i,hi,hx⟩
  obtain ⟨g,hg⟩ := h F I J t (fun i x => c i x.val) w (by
    intro i hi
    obtain ⟨⟨x,hx⟩,le,cc,hw⟩ := ht i hi
    refine ⟨⟨⟨x,incl i hi x hx⟩,by simp [t,hx]⟩,?_,⟨_,cc,rfl⟩,hw⟩
    refine le_trans (card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn) le
    intro x hx
    simpa [t] using hx)
  let d := fun x => if e : x ∈ F then g ⟨x,e⟩ else false
  refine ⟨d,hg.trans (sum_le_sum fun i hi => ?_)⟩
  have a : Fits (fun x : ↥F => c i x.val) g (t i) → Fits (c i) d (s i) := by
    intro u x hx
    simp only [d,dite_eq_left (incl i hi x hx)]
    exact u ⟨x,incl i hi x hx⟩ (by simp [t,hx])
  apply mul_le_mul_of_nonneg_left _ (ht i hi).2.2.2
  split_ifs <;> norm_num; grind

omit [Fintype X] in
lemma nonsaturation_restrict (h : ¬ Saturates C 3) (F : Finset X) :
    ¬ Saturates ((fun c : X → Bool => fun x : ↥F => c x.val) '' C) 3 := by
  intro t
  exact h ⟨by decide,guarantee_local fun _ => fair_bound _ _ _ (Or.inl le_rfl),
    fun _ e => t.2.2 _ (guarantee_restrict e F)⟩

omit [Fintype X] in
theorem cd_two_profile (h : ¬ Saturates C 3) (m : ℕ) (hm : 0 < m) :
    Guarantee C m (1/(2*(14*m:ℝ)^3)) :=
  guarantee_local fun F => finite_cd_two_profile (nonsaturation_restrict h F) m hm

omit [Fintype X] in
theorem cd_two_protocol (h : ¬ Saturates C 3) : PublicCoin C 15 := by
  classical
  cases isEmpty_or_nonempty X with
  | inl a =>
    exact finite_seed_coin ⟨1,by decide,fun _ _ => ⟨0,by decide⟩,fun _ _ _ => false,
      fun _ x => isEmptyElim x⟩
  | inr a =>
    exact protocol_compact (Classical.choice a) _ fun F =>
      finite_cd_two_protocol (nonsaturation_restrict h _)

omit [Fintype X] in
theorem universal_cd_two_collapse [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (hc : C.Nonempty) (h : ¬ Saturates C 3) {ε : ℝ} (he : 0 < ε) (he1 : ε ≤ 1) :
    (∀ m : ℕ, 0 < m → Guarantee C m (1/(2*(14*m:ℝ)^3))) ∧ PublicCoin C 15 ∧
    HallLE C 30720 ∧ ∃ (l : ListExists C Set.univ) (i : Learnable C Set.univ ε),
      PRDim l ≤ 3932160000 ∧ samples i * ε ≤ 393216000 := by
  have p := cd_two_protocol h
  have b : HallLE C 30720 := by convert public_coin_hall p using 1; norm_num
  obtain ⟨l,i,_,hl,hi,_⟩ := (hall_equivalence hc b he he1).1
  exact ⟨cd_two_profile h,p,b,l,i,by linarith,by linarith⟩

end Collapse

section SpecAuditWitnesses

theorem cube_two_full_audit :
    let C := (Set.univ : Set (Fin 2 → Bool))
    CDexact C 2 ∧ PublicCoin C 15 ∧ HallLE C 2 ∧
    (∀ m : ℕ, 0 < m → Guarantee C m (1/(2*(14*m:ℝ)^3))) ∧
    ∃ (l : ListExists C Set.univ) (i : Learnable C Set.univ 1),
      0 < PRDim l ∧ PRDim l ≤ 2 ∧ 0 < samples i ∧ samples i ≤ 49 ∧
      HallLE C (1024 * PRDim l) ∧ HallLE C (1024 * samples i) := by
  intro C
  have ht : C.Nontrivial := ⟨fun _ => false,trivial,fun _ => true,trivial,
    fun h => Bool.false_ne_true (congrFun h 0)⟩
  obtain ⟨hc,hb,l,i,hl,hi,hk,hn⟩ := cd_two_collapse (ε := 1) (by norm_num) le_rfl
  have e := hc.2 3 (by decide)
  rw [mul_one] at hi hn
  have h16 : log 16 ≤ 4 := by
    rw [show (16:ℝ) = 2^4 by norm_num,log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  refine ⟨hc,cd_two_protocol e,hb,cd_two_profile e,l,i,by linarith [hk.2.1 ht],hl,
    Nat.cast_pos (α := ℝ) |>.mp ?_,(Nat.cast_le (α := ℝ)).mp ?_,hk,hn⟩
  · linarith [hn.2.1 ht]
  · push_cast; linarith

local instance : Fact (Nat.Prime 257) := ⟨by decide +kernel⟩

theorem prime_257_audit :
    let C := Lines (ZMod 257)
    CDexact C 3 ∧ ¬ HallLE C 15 ∧ ¬ Guarantee C 4 (1/8) ∧
    ∃ (l : ListExists C Set.univ) (i : Learnable C Set.univ 1),
      1/64 ≤ PRDim l ∧ 1/64 ≤ (samples i:ℝ) ∧
      HallLE C (1024 * PRDim l) ∧ HallLE C (1024 * samples i) := by
  intro C
  obtain ⟨hc,l,i,hl,_,hi,_⟩ := moment_explosion 257 2 le_rfl (by norm_num)
    (ε := 1) (by norm_num) le_rfl
  obtain ⟨F,c,hw,_,_⟩ := moment_hall_witness 257 2 le_rfl (by norm_num)
  have he := (hall_equivalence (C := C) ⟨line 0,⟨_,rfl⟩⟩ (hall_PRDim l)
    (ε := 1) (by norm_num) le_rfl).2
  refine ⟨hc,fun h => ?_,fun h => ?_,l,i,?_,?_,he.1 l,by simpa using he.2.1 i⟩
  · have := h.2.2 _ F c hw
    norm_num at this
  · have := prime_profile 257 (by norm_num) 4 (by norm_num) h
    norm_num at this
  · norm_num at hl; linarith
  · norm_num at hi; linarith

end SpecAuditWitnesses

section Rounding

variable {I : Type} [Fintype I]

/-- A box-constrained finite minimax argument, proved by strict separation. -/
lemma box_game {J : Type} [Fintype J] (a : J → I → ℝ) (b : ℝ)
    (game : ∀ w : J → ℝ, (∀ j, 0 ≤ w j) →
      ∃ p : I → ℝ, (∀ i, p i ∈ Set.Icc (0:ℝ) 1) ∧
        ∑ j, w j * b ≤ ∑ j, w j * ∑ i, p i * a j i) :
    ∃ p : I → ℝ, (∀ i, p i ∈ Set.Icc (0:ℝ) 1) ∧ ∀ j, b ≤ ∑ i, p i * a j i := by
  classical
  let L : (I → ℝ) →ₗ[ℝ] (J → ℝ) := {
    toFun := fun p j => ∑ i, p i * a j i
    map_add' := by intros; ext; simp [add_mul,sum_add_distrib]
    map_smul' := by intros; ext; simp [mul_sum,mul_assoc] }
  let B : Set (I → ℝ) := Set.Icc 0 1
  let z := fun _ : J => b
  by_contra fail
  have dis : Disjoint (L '' B) (Set.Ici z) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨p,hp,rfl⟩ h
    exact fail ⟨p,fun i => ⟨hp.1 i,hp.2 i⟩,h⟩
  obtain ⟨f,u,v,lo,uv,hi⟩ := geometric_hahn_banach_compact_closed
    ((convex_Icc _ _).linear_image L)
    (isCompact_Icc.image L.continuous_of_finiteDimensional) (convex_Ici _) isClosed_Ici dis
  let e := fun j : J => (Pi.single j (1:ℝ) : J → ℝ)
  have nn (j) : 0 ≤ f (e j) := by
    by_contra! h
    have l := hi z Set.self_mem_Ici
    let r := (f z - v)/(-f (e j))
    have hr : 0 ≤ r := div_nonneg (by linarith) (by linarith)
    have h' := hi (z + r • e j) (Set.mem_Ici.mpr (le_add_of_nonneg_right (smul_nonneg hr
      (show 0 ≤ e j by intro k; simp [e,Pi.single_apply]; split <;> norm_num))))
    rw [map_add,map_smul,smul_eq_mul] at h'
    have m : r * (-f (e j)) = f z - v := div_mul_cancel₀ _ (by linarith)
    linarith
  have rep (y : J → ℝ) : ∑ j, f (e j) * y j = f y := by
    conv_rhs => rw [← univ_sum_single y,map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [show (Pi.single j (y j) : J → ℝ) = y j • e j by
      unfold e; rw [← Pi.single_smul]; simp,map_smul,smul_eq_mul,mul_comm]
  obtain ⟨p,hp,h⟩ := game _ nn
  have hl := lo _ ⟨p,⟨fun i => (hp i).1,fun i => (hp i).2⟩,rfl⟩
  change (∑ j, f (e j) * z j) ≤ ∑ j, f (e j) * L p j at h
  rw [rep,rep] at h
  linarith [hi z Set.self_mem_Ici]


/-- The expected exponential loss of each row falls by a uniform factor.
A sample row is given a vote of weight between zero and one. -/
def vote (b : Bool) : ℝ := if b then 1 else -1

def MarginCode (w : I → ℝ) (A : Finset (I → Bool)) (d : ℝ) : Prop :=
  ∃ V : I → I → ℝ, ∀ x ∈ A, ∀ i,
    ∑ j, w j * exp (-(vote (x i)) * V i j * vote (x j)) ≤ exp (-d)

lemma exp_vote {p t : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (ht : |t| ≤ 1) :
    exp (p*t) ≤ 1 + p*t + p*t^2 := by
  have a : |p*t| ≤ 1 := by rw [abs_mul,abs_of_nonneg hp.1]; nlinarith [hp.1,hp.2]
  have b := (abs_le.mp (Real.exp_bound a (n := 2) (by decide))).2
  rw [sq_abs] at b
  norm_num [sum_range_succ] at b
  nlinarith [mul_le_mul_of_nonneg_right (show p^2 ≤ p by nlinarith [hp.1,hp.2]) (sq_nonneg t),
    sq_nonneg (p*t)]

omit [Fintype X] in
lemma proper_votes {C : Set (X → Bool)} [Fintype ↥C]
    {μ : Measure ↥C} {α δ : ℝ} (ha : 0 ≤ α) (ha' : α < 1/2)
    (hc : IsFracCover C C α δ μ) (F : Finset X) :
    MarginCode (fun j => μ.real {j}) (F.image fun x => fun j : ↥C => j.val x)
      (δ * (1/2 - α)^2) := by
  classical
  have := hc.1
  have : MeasurableSingletonClass ↥C := measurableSingletonClass_of_countable (Set.toFinite C).countable
  let w := fun j : ↥C => μ.real {j}
  have hw (j) : 0 ≤ w j := measureReal_nonneg
  have mass (S : Set ↥C) : ∑ j, w j * (if j ∈ S then (1:ℝ) else 0) = μ.real S := by
    have m : MeasurableSet S := (Set.toFinite S).measurableSet
    rw [← integral_indicator_one m,integral_fintype (Integrable.of_finite)]
    simp [w,Set.indicator]
  have total : ∑ j, w j = 1 := by simpa using mass Set.univ
  let t := 1/2 - α
  have t0 : 0 < t := by unfold t; linarith
  have t1 : t ≤ 1 := by unfold t; linarith
  let u := fun (i : ↥C) (x : X) (j : ↥C) =>
    t * (1 - 2 * (if j.val x ≠ i.val x then (1:ℝ) else 0)) - t^2
  have game (i : ↥C) (b : ↥F → ℝ) (hb : ∀ x, 0 ≤ b x) :
      ∃ p : ↥C → ℝ, (∀ j, p j ∈ Set.Icc (0:ℝ) 1) ∧
        ∑ x, b x * (δ*t^2) ≤ ∑ x, b x * ∑ j, p j * (w j * u i x.val j) := by
    let B := ∑ x, b x
    by_cases h : 0 < B
    swap
    · have z : ∀ x, b x = 0 := fun x => le_antisymm
        ((single_le_sum (fun j _ => hb j) (mem_univ x)).trans (not_lt.mp h)) (hb x)
      exact ⟨fun _ => 0,by simp,by simp [z]⟩
    let D : FinDist X := {
      supp := F
      weight := fun x => if e : x ∈ F then b ⟨x,e⟩ / B else 0
      weight_nonneg := fun x => by split; exact div_nonneg (hb _) h.le; exact le_rfl
      weight_eq_zero_of_notMem := fun _ hx => dite_eq_right hx
      sum_weight := by
        rw [← sum_attach]
        simp only [dite_eq_left (Subtype.property _),← sum_div,← univ_eq_attach]
        exact div_self h.ne' }
    let S := errorBall C D i.val α
    let p := fun j => if j ∈ S then (1:ℝ) else 0
    have e : δ ≤ ∑ j, w j * p j := by
      rw [show (∑ j, w j * p j) = μ.real S from mass S]
      exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ S)).mp (hc.2 _ i.property D)
    refine ⟨p,fun j => by unfold p; split <;> norm_num,?_⟩
    rw [← sum_mul]
    calc
      _ ≤ B * ((∑ j, w j * p j) * t^2) := by gcongr
      _ = ∑ j, p j * w j * (B * t^2) := by
        rw [← sum_mul]; simp_rw [mul_comm (p _)]; ring
      _ ≤ _ := by
        simp only [mul_sum]
        rw [sum_comm (s := (univ : Finset ↥F))]
        refine sum_le_sum fun j _ => ?_
        by_cases hj : j ∈ S
        swap
        · simp [p,hj]
        have err : trueErr D i.val j.val ≤ α := hj
        unfold trueErr at err
        simp only [D] at err
        rw [← sum_attach,← univ_eq_attach] at err
        simp only [dite_eq_left (Subtype.property _),div_mul_eq_mul_div,← sum_div] at err
        have r := (div_le_iff₀ h).mp err
        have m : B * t^2 ≤ ∑ x : ↥F, b x * u i x.val j := by
          unfold u
          simp only [mul_sub,mul_one,mul_left_comm (b _) t,mul_left_comm (b _) (2:ℝ),
            sum_sub_distrib,← mul_sum,← sum_mul]
          unfold B t at *
          nlinarith [mul_le_mul_of_nonneg_left r t0.le]
        simp only [p,ite_eq_left hj,one_mul]
        simp_rw [mul_left_comm (b _) (w j)]
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left m (hw j)
  choose p hp he using fun i => box_game (fun x : ↥F => fun j => w j * u i x.val j)
    (δ*t^2) (game i)
  refine ⟨fun i j => p i j * t,?_⟩
  intro x hx i
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  refine le_trans ?_ (add_one_le_exp _)
  have a := he i ⟨y,hy⟩
  refine le_trans ?_ (show 1 - ∑ j, p i j * (w j * u i y j) ≤ -(δ*t^2)+1 by linarith)
  rw [← total,← sum_sub_distrib]
  refine sum_le_sum fun j _ => ?_
  have v := hp i j
  change w j * exp (-(vote (i.val y)) * (p i j * t) * vote (j.val y)) ≤ _
  have minus := exp_vote v (show |-t| ≤ 1 by rwa [abs_neg,abs_of_pos t0])
  rw [mul_neg] at minus
  unfold vote u
  cases e : i.val y <;> cases f : j.val y <;> norm_num <;>
    first | nlinarith [mul_le_mul_of_nonneg_left (exp_vote v (show |t| ≤ 1 by rwa [abs_of_pos t0])) (hw j)]
          | nlinarith [mul_le_mul_of_nonneg_left minus (hw j)]


def discrepancy (w : I → ℝ) (x z : I → Bool) : ℝ :=
  ∑ j, w j * if x j ≠ z j then 1 else 0

def iidWeight (w : I → ℝ) {n : ℕ} (s : Fin n → I) : ℝ := ∏ k, w (s k)

lemma iid_total {w : I → ℝ} (h : ∑ j, w j = 1) (n : ℕ) :
    ∑ s : Fin n → I, iidWeight w s = 1 := by
  unfold iidWeight
  rw [← Fintype.prod_sum (fun _ : Fin n => w)]
  simp [h]

lemma iid_sum {w : I → ℝ} (h : ∑ j, w j = 1) (n : ℕ) (f : I → ℝ) :
    ∑ s : Fin n → I, iidWeight w s * (∑ k, f (s k)) = n * ∑ j, w j * f j := by
  conv_lhs => simp only [mul_sum]
  rw [sum_comm]
  suffices ∀ k : Fin n, ∑ s : Fin n → I, iidWeight w s * f (s k) = ∑ j, w j * f j by
    simp [this]
  intro k
  let g := fun l j => w j * if l = k then f j else 1
  calc
    _ = ∑ s : Fin n → I, ∏ l, g l (s l) := by
      refine sum_congr rfl fun s _ => ?_
      unfold g iidWeight
      rw [prod_mul_distrib]; simp
    _ = _ := by
      rw [← Fintype.prod_sum g,prod_eq_single k]
      · simp [g]
      · intro l _ hl; simp [g,hl,h]
      · simp

def decode (V : I → I → ℝ) {n : ℕ} (s : Fin n → I) (y : Fin n → Bool) (i : I) :=
  decide (0 ≤ ∑ k, V i (s k) * vote (y k))

lemma decode_error {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (h : ∑ i, w i = 1)
    (V : I → I → ℝ) (x : I → Bool) {d : ℝ}
    (hv : ∀ i, ∑ j, w j * exp (-(vote (x i)) * V i j * vote (x j)) ≤ exp (-d))
    (n : ℕ) :
    ∑ s : Fin n → I, iidWeight w s * discrepancy w x (decode V s (x ∘ s)) ≤ exp (-(n*d)) := by
  unfold discrepancy
  simp only [mul_sum]
  rw [sum_comm]
  conv_rhs => rw [← one_mul (exp _),← h,sum_mul]
  refine sum_le_sum fun i _ => ?_
  let f := fun j => w j * exp (-(vote (x i)) * V i j * vote (x j))
  calc
    _ ≤ ∑ s : Fin n → I, w i * ∏ k, f (s k) := by
      refine sum_le_sum fun s _ => ?_
      unfold f
      rw [prod_mul_distrib,← Real.exp_sum,mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (hw _)
      unfold iidWeight
      apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun k _ => hw _)
      split_ifs with a
      · apply Real.one_le_exp
        simp_rw [mul_assoc,← mul_sum]
        simp only [decode,Function.comp_apply,ne_eq] at a
        unfold vote at *
        cases e : x i <;> simp [e] at a ⊢ <;> linarith
      · exact (exp_pos _).le
    _ ≤ _ := by
      rw [← mul_sum,← Fintype.prod_sum (fun _ : Fin n => f),prod_const,card_univ,
        Fintype.card_fin,← mul_neg,Real.exp_natCast_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (sum_nonneg fun j _ => mul_nonneg (hw _) (exp_pos _).le) (hv i) n) (hw _)

def wordCost {n : ℕ} (y z : Fin n → Bool) : ℝ :=
  ∑ k, if y k ≠ z k then (1:ℝ) else 0

lemma kraft_bound {n : ℕ} (z : Fin n → Bool) {b : ℝ} (hb : 0 < b) :
    (∑ y : Fin n → Bool, exp (-(wordCost y z / b))) ≤ exp (n*b) := by
  let p := fun k y => exp (-((if y ≠ z k then (1:ℝ) else 0)/b))
  have a : exp (-(1/b)) ≤ b := by
    rw [exp_neg,inv_le_comm₀ (exp_pos _) hb,← one_div]
    linarith [Real.add_one_le_exp (1/b)]
  calc
    _ = ∑ y : Fin n → Bool, ∏ k, p k (y k) := by
      refine sum_congr rfl fun y _ => ?_
      rw [wordCost,sum_div,← sum_neg_distrib,Real.exp_sum]
    _ ≤ ∏ _k : Fin n, exp b := by
      rw [← Fintype.prod_sum p]
      refine prod_le_prod₀ (fun k _ => sum_nonneg fun _ _ => (exp_pos _).le) ?_
      intro k _
      rw [one_div] at a
      cases e : z k <;> simp [p,e] <;> linarith [Real.add_one_le_exp b]
    _ = _ := by rw [Real.exp_natCast_mul]; simp


lemma weighted_success {J : Type} [Fintype J] (p L T : J → ℝ)
    (hp : ∀ j, 0 ≤ p j) (hs : ∑ j, p j = 1) (hl : ∀ j, 0 ≤ L j) (ht : ∀ j, 0 ≤ T j)
    {r b z : ℝ} (hr : 0 < r) (hb : 0 < b) (hb1 : b ≤ 1) (hz : b ≤ z)
    (hL : (∑ j, p j * L j) ≤ b/4*r) (hT : (∑ j, p j * T j) ≤ z) :
    exp (-(4*z)) ≤ ∑ j, p j * (if L j ≤ r then exp (-T j) else 0) := by
  have zp := hb.trans_le hz
  let c := (1+4*z)/r
  have cp : 0 < c := by unfold c; positivity
  have e : c * (b/4*r) ≤ 3*z := by
    unfold c
    rw [← mul_assoc,div_mul_eq_mul_div,div_mul_cancel₀ _ hr.ne']
    nlinarith
  calc
    _ ≤ exp (-(4*z)) * ((1+4*z) * (∑ j, p j) - ∑ j, p j * T j - c * ∑ j, p j * L j) := by
      rw [hs]
      exact le_mul_of_one_le_right (exp_pos _).le (by
        linarith [mul_le_mul_of_nonneg_left hL cp.le])
    _ ≤ _ := by
      rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib,mul_sum]
      refine sum_le_sum fun j _ => ?_
      rw [mul_comm (1+4*z),mul_left_comm c,← mul_sub,← mul_sub,mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (hp _)
      split_ifs with a
      · calc
          _ ≤ exp (-(4*z)) * exp (4*z - T j) := by
            exact mul_le_mul_of_nonneg_left
              (by linarith [add_one_le_exp (4*z - T j),mul_nonneg cp.le (hl j)]) (exp_pos _).le
          _ = _ := by rw [← exp_add]; congr 1; ring
      · have : c*r = 1+4*z := div_mul_cancel₀ _ hr.ne'
        exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
          (by linarith [ht j,mul_le_mul_of_nonneg_left (le_of_not_ge a) cp.le])


lemma narrow_columns {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (h : ∑ i, w i = 1)
    {A : Finset (I → Bool)} {d : ℝ} (code : MarginCode w A d)
    {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (z : I → Bool)
    (close : ∀ x ∈ A, discrepancy w x z ≤ b^2) (n : ℕ) (hn : 1 ≤ n)
    (rate : exp (-(n*d)) ≤ b/4*(b^2/4)) :
    ∃ B ⊆ A, ∃ y, (∀ x ∈ B, discrepancy w x y ≤ b^2/4) ∧
      (A.card:ℝ) ≤ exp (5*n*b)*B.card := by
  classical
  obtain ⟨V,hV⟩ := code
  let r := b^2/4
  let L := fun (x : I → Bool) (s : Fin n → I) => discrepancy w x (decode V s (x ∘ s))
  let T := fun (x : I → Bool) (s : Fin n → I) => wordCost (x ∘ s) (z ∘ s) / b
  let W := fun x s => if L x s ≤ r then exp (-T x s) else 0
  have pos (s : Fin n → I) : 0 ≤ iidWeight w s := prod_nonneg fun _ _ => hw _
  have low (x) (hx : x ∈ A) :
      exp (-(4*((n:ℝ)*b))) ≤ ∑ s : Fin n → I, iidWeight w s * W x s := by
    refine weighted_success _ (L x) (T x) pos (iid_total h n)
      (fun s => sum_nonneg fun j _ => mul_nonneg (hw j) (by split <;> norm_num))
      (fun s => div_nonneg (sum_nonneg fun j _ => by split <;> norm_num) hb.le)
      (by unfold r; positivity) hb hb1 (le_mul_of_one_le_left hb.le (by exact_mod_cast hn))
      ((decode_error hw h V x (hV x hx) n).trans rate) ?_
    unfold T wordCost
    simp only [Function.comp_apply,← mul_div_assoc,← sum_div]
    rw [iid_sum h n (fun j => if x j ≠ z j then 1 else 0),div_le_iff₀ hb]
    have a := mul_le_mul_of_nonneg_left (close x hx) (Nat.cast_nonneg (α := ℝ) n)
    unfold discrepancy at a
    linarith
  let U := fun y => A.filter fun x => discrepancy w x y ≤ r
  obtain ⟨y,_,best⟩ := univ.exists_max_image (fun y => (U y).card) univ_nonempty
  have up (s : Fin n → I) : (∑ x ∈ A, W x s) ≤ exp (n*b)*(U y).card := by
    calc
      _ ≤ ∑ x ∈ A, ∑ v : Fin n → Bool,
          if discrepancy w x (decode V s v) ≤ r then exp (-(wordCost v (z ∘ s)/b)) else 0 := by
        refine sum_le_sum fun x _ => ?_
        exact single_le_sum (f := fun v => if discrepancy w x (decode V s v) ≤ r
          then exp (-(wordCost v (z ∘ s)/b)) else 0) (by intros; split <;> positivity)
          (mem_univ (x ∘ s))
      _ ≤ (∑ v, exp (-(wordCost v (z ∘ s)/b))) * (U y).card := by
        rw [sum_comm,sum_mul]
        refine sum_le_sum fun v _ => ?_
        rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (best _ (mem_univ _))) (exp_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_right (kraft_bound _ hb) (Nat.cast_nonneg _)
  refine ⟨U y,filter_subset _ _,y,fun x hx => (mem_filter.mp hx).2,?_⟩
  have a : (A.card:ℝ) * exp (-(4*(n*b))) ≤ exp (n*b)*(U y).card := by
    have e := sum_le_sum low
    rw [sum_const,nsmul_eq_mul,sum_comm] at e
    refine e.trans ?_
    conv_rhs => rw [← one_mul (exp _ * _),← iid_total h n,sum_mul]
    exact sum_le_sum fun s _ => by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (up s) (pos s)
  apply le_of_mul_le_mul_right _ (exp_pos (-(4*(n*b))))
  refine a.trans (le_of_eq ?_)
  rw [mul_right_comm (exp (5*_*_)),← exp_add]
  congr 2
  ring


/-- The expected cost at stage t is charged against a telescoping reserve. -/
def reserve (d : ℝ) (t : ℕ) := 90 * ((t:ℝ)+2) * (1/2)^t / d

lemma rounding_schedule {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (t : ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ exp (-(n*d)) ≤ ((1/2)^t)/4 * (((1/2)^t)^2/4) ∧
      5 * n * (1/2)^t + reserve d (t+1) ≤ reserve d t := by
  let n := ⌈8*((t:ℝ)+1)/d⌉₊
  have a : 8*((t:ℝ)+1) ≤ n*d := (div_le_iff₀ hd).mp (Nat.le_ceil _)
  have hn : 1 ≤ n := by
    by_contra! h
    rw [show n = 0 by omega] at a
    norm_num at a
    linarith
  have b : (n:ℝ)*d ≤ 9*((t:ℝ)+1) := by
    have e : (n:ℝ) < 8*((t:ℝ)+1)/d+1 := Nat.ceil_lt_add_one (by positivity)
    have g := (lt_div_iff₀ hd).mp (show (n:ℝ)-1 < 8*((t:ℝ)+1)/d by linarith)
    linarith
  refine ⟨n,hn,?_,?_⟩
  · have l : exp (-1) ≤ 1/2 := by
      rw [exp_neg,inv_le_comm₀ (exp_pos _) (by norm_num)]
      norm_num
      linarith [add_one_le_exp (1:ℝ)]
    have r : exp (-((t:ℝ))) ≤ (1/2)^t := by
      simpa using (show exp (t*(-1:ℝ)) ≤ (1/2)^t by
        rw [Real.exp_natCast_mul]; exact pow_le_pow_left₀ (exp_pos _).le l t)
    calc
      _ ≤ exp (-((t:ℝ)))^3 * exp (-1)^4 := by
        rw [← Real.exp_natCast_mul,← Real.exp_natCast_mul,← exp_add]
        apply exp_le_exp.mpr
        push_cast; linarith
      _ ≤ ((1/2:ℝ)^t)^3 * (1/2)^4 := by gcongr
      _ = _ := by ring
  · unfold reserve
    push_cast
    rw [pow_succ]
    field_simp
    linarith [mul_le_mul_of_nonneg_right b (show 0 ≤ (1/2:ℝ)^t by positivity)]

lemma iterate_rounding {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (h : ∑ i, w i = 1)
    {A : Finset (I → Bool)} {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (code : MarginCode w A d) (t : ℕ) :
    ∃ B ⊆ A, ∃ z, (∀ x ∈ B, discrepancy w x z ≤ ((1/2)^t)^2) ∧
      (A.card:ℝ) * exp (reserve d t) ≤ exp (180/d) * B.card := by
  induction t with
  | zero =>
    refine ⟨A,Subset.rfl,fun _ => false,?_,by norm_num [reserve,mul_comm]⟩
    intro x _
    rw [pow_zero,one_pow,← h]
    exact sum_le_sum fun i _ => by split <;> simp [hw]
  | succ t ih =>
    obtain ⟨B,hB,z,hz,hcard⟩ := ih
    obtain ⟨n,hn,hr,hc⟩ := rounding_schedule hd hd1 t
    obtain ⟨V,hV⟩ := code
    obtain ⟨S,hs,y,hy,le⟩ := narrow_columns (A := B) hw h ⟨V,fun _ a => hV _ (hB a)⟩
      (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) z hz n hn hr
    refine ⟨S,hs.trans hB,y,fun x a => (hy x a).trans (by rw [pow_succ]; exact le_of_eq (by ring)),?_⟩
    apply le_of_mul_le_mul_left _ (exp_pos (5*n*(1/2)^t))
    calc
      _ = A.card * exp (5*n*(1/2)^t + reserve d (t+1)) := by rw [exp_add]; ring
      _ ≤ A.card * exp (reserve d t) := by gcongr
      _ ≤ _ := hcard.trans (by
        rw [mul_left_comm (exp (5*_*_))]; exact mul_le_mul_of_nonneg_left le (exp_pos _).le)

lemma rounding_count {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (h : ∑ i, w i = 1)
    {A : Finset (I → Bool)} {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (code : MarginCode w A d)
    (sep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → d ≤ discrepancy w x y) :
    (A.card:ℝ) ≤ exp (180/d) := by
  classical
  obtain ⟨t,ht⟩ := exists_pow_lt_of_lt_one (show 0 < d/2 by positivity)
    (show (1/2:ℝ) < 1 by norm_num)
  obtain ⟨B,hB,z,hz,le⟩ := iterate_rounding hw h hd hd1 code t
  have small : B.card ≤ 1 := by
    refine card_le_one.mpr fun x hx y hy => ?_
    by_contra e
    have a : discrepancy w x y ≤ discrepancy w x z + discrepancy w y z := by
      unfold discrepancy
      rw [← sum_add_distrib]
      refine sum_le_sum fun j _ => ?_
      split_ifs <;> first | linarith [hw j] | grind
    have sq : ((1/2:ℝ)^t)^2 ≤ (1/2)^t := by
      nlinarith [pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (n := t),
        show 0 ≤ (1/2:ℝ)^t by positivity]
    linarith [hz x hx,hz y hy,sep x (hB hx) y (hB hy) e]
  refine le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_exp
    (show 0 ≤ reserve d t by unfold reserve; positivity))) (le.trans ?_)
  exact mul_le_of_le_one_right (exp_pos _).le (by exact_mod_cast small)


omit [Fintype X] in
/-- Iterative discrete rounding of the proper embedding. Sampling a row
and sending its label relative to the preceding estimate replaces a Gaussian
shift. The Kraft sum is charged only on the current disagreement set. -/
theorem iterative_rounding {C : Set (X → Bool)} [Fintype ↥C]
    {μ : Measure ↥C} {α δ : ℝ} (ha : 0 ≤ α) (ha' : α < 1/2) (hd : 0 < δ)
    (hd1 : δ ≤ 1) (hc : IsFracCover C C α δ μ) (F : Finset X) :
    ((F.image fun x => fun j : ↥C => j.val x).card:ℝ) ≤
      exp (720 * (1/δ) / (1 - 2*α)^2) := by
  classical
  have := hc.1
  have : MeasurableSingletonClass ↥C := measurableSingletonClass_of_countable (Set.toFinite C).countable
  let w := fun j : ↥C => μ.real {j}
  have hw (j) : 0 ≤ w j := measureReal_nonneg
  have mass (S : Set ↥C) : ∑ j, w j * (if j ∈ S then (1:ℝ) else 0) = μ.real S := by
    have m : MeasurableSet S := (Set.toFinite S).measurableSet
    rw [← integral_indicator_one m,integral_fintype (Integrable.of_finite)]
    simp [w,Set.indicator]
  have total : ∑ j, w j = 1 := by simpa using mass Set.univ
  let d := δ * (1/2 - α)^2
  have h : 0 < d := mul_pos hd (sq_pos_of_pos (by linarith))
  have low : d ≤ δ := mul_le_of_le_one_right hd.le (by nlinarith)
  rw [show 720 * (1/δ) / (1 - 2*α)^2 = 180/d by
    unfold d; have e : 0 < 1-2*α := by linarith
    have u : 0 < 1/2-α := by linarith
    field_simp; ring]
  refine rounding_count hw total h (low.trans hd1) (proper_votes ha ha' hc F) ?_
  intro x hx y hy e
  obtain ⟨a,_,rfl⟩ := mem_image.mp hx
  obtain ⟨b,_,rfl⟩ := mem_image.mp hy
  obtain ⟨i,hi⟩ := Function.ne_iff.mp e
  let S := {j : ↥C | j.val a ≠ j.val b}
  have sep := pairwise_column_separation hc ha' (x₁ := a) (x₂ := b)
    ⟨i.val,i.property,hi⟩
  have u : δ ≤ μ.real S := (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ S)).mp sep
  refine low.trans (u.trans ?_)
  rw [← mass S]
  refine sum_le_sum fun j _ => ?_
  simp [S]


omit [Fintype X] in
/-- The effective-column count controls the class size. The representative
and shattering arguments follow the proof of Paper05.dual_vc_packing_bound_class. -/
theorem sharp_proper_packing (C : Finset (X → Bool)) (hcard : 1 < C.card)
    {α δ : ℝ} {μ : Measure ↥(C : Set (X → Bool))}
    (hcov : IsFracCover (C : Set (X → Bool)) (C : Set (X → Bool)) α δ μ)
    (hα0 : 0 < α) (hα : α < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    log C.card ≤ log (1/δ) / (log 2 - binEntNat α) * (720*(1/δ)/(1-2*α)^2 + 1) := by
  classical
  -- Step 1: Extract a finite set F of pairwise C-distinguishable representatives separating C.
  let sig : X → (↥C → Bool) := fun x c => c.1 x
  let sigRange : Finset (↥C → Bool) := (Set.range sig).toFinset
  let rep : (↥C → Bool) → X := fun s =>
    if h : ∃ x : X, sig x = s then Classical.choose h else
      Classical.choose (show ∃ x : X, True from by
        obtain ⟨c₁, _, c₂, _, hne⟩ := Finset.one_lt_card.mp hcard
        obtain ⟨x, _⟩ := Function.ne_iff.mp hne
        exact ⟨x, trivial⟩)
  have hrep_spec : ∀ s ∈ sigRange, sig (rep s) = s := by
    intro s hs
    have hex : ∃ x : X, sig x = s := Set.mem_toFinset.mp hs
    simp only [rep, hex, ↓reduceDIte]
    exact Classical.choose_spec hex
  let F : Finset X := sigRange.image rep
  have hF_dist : ∀ x₁ ∈ F, ∀ x₂ ∈ F, x₁ ≠ x₂ → ∃ c ∈ (C : Set (X → Bool)), c x₁ ≠ c x₂ := by
    intro x₁ hx₁ x₂ hx₂ hne
    obtain ⟨s₁, hs₁, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨s₂, hs₂, rfl⟩ := Finset.mem_image.mp hx₂
    have hsne : s₁ ≠ s₂ := fun h => hne (by rw [h])
    obtain ⟨c, hcne⟩ := Function.ne_iff.mp hsne
    refine ⟨c.1, c.2, ?_⟩
    have h1 : c.1 (rep s₁) = s₁ c := congrFun (hrep_spec s₁ hs₁) c
    have h2 : c.1 (rep s₂) = s₂ c := congrFun (hrep_spec s₂ hs₂) c
    rw [h1, h2]
    exact hcne
  -- Step 2: Embed C into Finset ↥F via c ↦ {x ∈ F | c x = true}.
  let restrict : (X → Bool) → Finset ↥F :=
    fun c => Finset.univ.filter fun x : ↥F => c x.1 = true
  have hrest_inj : Set.InjOn restrict (C : Set (X → Bool)) := by
    intro c₁ hc₁ c₂ hc₂ heq
    funext x
    let s : ↥C → Bool := sig x
    have hs : s ∈ sigRange := Set.mem_toFinset.mpr ⟨x, rfl⟩
    have hmemF : rep s ∈ F := Finset.mem_image.mpr ⟨s, hs, rfl⟩
    have h1 : c₁ (rep s) = c₁ x := congrFun (hrep_spec s hs) ⟨c₁, hc₁⟩
    have h2 : c₂ (rep s) = c₂ x := congrFun (hrep_spec s hs) ⟨c₂, hc₂⟩
    have hiff : (⟨rep s, hmemF⟩ : ↥F) ∈ restrict c₁ ↔ (⟨rep s, hmemF⟩ : ↥F) ∈ restrict c₂ := by
      rw [heq]
    simp only [restrict, Finset.mem_filter, Finset.mem_univ, true_and] at hiff
    rw [← h1, ← h2]
    cases ha : c₁ (rep s) <;> cases hb : c₂ (rep s) <;> simp_all
  let ℬ : Finset (Finset ↥F) := C.image restrict
  have hℬ_card : ℬ.card = C.card := Finset.card_image_of_injOn hrest_inj
  set d₀ : ℕ := ℬ.vcDim with hd₀_def
  have hℬ_ne : ℬ.Nonempty := Finset.card_pos.mp (by omega)
  have hshat_ne : ℬ.shatterer.Nonempty :=
    ⟨∅, Finset.mem_shatterer.mpr (Finset.shatters_empty.mpr hℬ_ne)⟩
  obtain ⟨S₀, hS₀_mem, hS₀_max⟩ := Finset.exists_mem_eq_sup' hshat_ne Finset.card
  have hS₀_card : S₀.card = d₀ := by
    rw [hd₀_def, Finset.vcDim]
    have hsup : ℬ.shatterer.sup Finset.card = ℬ.shatterer.sup' hshat_ne Finset.card :=
      (Finset.sup'_eq_sup hshat_ne Finset.card).symm
    rw [hsup, hS₀_max]
  have hd₀_ge1 : 1 ≤ d₀ := by
    by_contra hd0
    have hd_eq0 : d₀ = 0 := by omega
    have hle1 : C.card ≤ 1 := by
      calc
        C.card = ℬ.card := hℬ_card.symm
        _ ≤ ℬ.shatterer.card := Finset.card_le_card_shatterer ℬ
        _ ≤ ∑ j ∈ Finset.Iic ℬ.vcDim, (Fintype.card ↥F).choose j :=
            Finset.card_shatterer_le_sum_vcDim
        _ = ∑ j ∈ Finset.Iic 0, F.card.choose j := by rw [← hd₀_def, hd_eq0, Fintype.card_coe]
        _ = 1 := by simp
    omega
  have hd₀_le_F : d₀ ≤ F.card := by
    rw [← hS₀_card]
    calc
      S₀.card ≤ (Finset.univ : Finset ↥F).card := Finset.card_le_card (Finset.subset_univ _)
      _ = F.card := by simp
  have hS₀_primal : PrimalShatters (C : Set (X → Bool)) (S₀.image Subtype.val) := by
    have hS₀_shat : ℬ.Shatters S₀ := Finset.mem_shatterer.mp hS₀_mem
    intro f
    let T : Finset ↥F :=
      S₀.filter fun x => ∃ hx : x ∈ S₀, f ⟨x.1, Finset.mem_image_of_mem _ hx⟩ = true
    have hTS₀ : T ⊆ S₀ := Finset.filter_subset _ S₀
    obtain ⟨u, huℬ, huS⟩ := hS₀_shat hTS₀
    obtain ⟨c, hcC, rfl⟩ := Finset.mem_image.mp huℬ
    refine ⟨c, hcC, fun y => ?_⟩
    obtain ⟨x, hxS, hxy⟩ := Finset.mem_image.mp y.2
    have hy_eq : y = ⟨x.1, Finset.mem_image_of_mem _ hxS⟩ := Subtype.ext hxy.symm
    rw [hy_eq]
    have hiff1 : c x.1 = true ↔ x ∈ S₀ ∩ restrict c := by simp [restrict, hxS]
    have hiff2 : x ∈ T ↔ f ⟨x.1, Finset.mem_image_of_mem _ hxS⟩ = true := by simp [T, hxS]
    rw [huS] at hiff1
    have hiff := hiff1.trans hiff2
    cases h1 : c x.1 <;> cases h2 : f ⟨x.1, Finset.mem_image_of_mem _ hxS⟩ <;> simp_all
  have hd₀_le_d := primal_vc_bound hcov hα0 hα hδ0 hδ1 hS₀_primal
  rw [Finset.card_image_of_injective _ Subtype.val_injective, hS₀_card] at hd₀_le_d
  -- Apply Sauer–Shelah over the representative columns.
  have hC_sauer : (C.card : ℝ) ≤ (Real.exp 1 * (F.card : ℝ) / (d₀ : ℝ)) ^ d₀ := by
    have hnat : C.card ≤ ∑ j ∈ Finset.Iic d₀, F.card.choose j := by
      calc
        C.card = ℬ.card := hℬ_card.symm
        _ ≤ ℬ.shatterer.card := Finset.card_le_card_shatterer ℬ
        _ ≤ ∑ j ∈ Finset.Iic ℬ.vcDim, (Fintype.card ↥F).choose j :=
            Finset.card_shatterer_le_sum_vcDim
        _ = ∑ j ∈ Finset.Iic d₀, F.card.choose j := by rw [← hd₀_def, Fintype.card_coe]
    have hcast : (C.card : ℝ) ≤ ((∑ j ∈ Finset.Iic d₀, F.card.choose j : ℕ) : ℝ) := by
      exact_mod_cast hnat
    exact hcast.trans (sum_choose_le_exp_pow hd₀_ge1 hd₀_le_F)
  have hF_ge1 : 1 ≤ F.card := hd₀_ge1.trans hd₀_le_F
  have hF_pos : (0 : ℝ) < (F.card : ℝ) := by positivity
  have hd₀_pos : (0 : ℝ) < (d₀ : ℝ) := by positivity
  have hC_pos : (0 : ℝ) < (C.card : ℝ) := by positivity
  have hlogC_le_d₀ : Real.log (C.card : ℝ) ≤ (d₀ : ℝ) * (Real.log (F.card : ℝ) + 1) := by
    have hlog := Real.log_le_log hC_pos hC_sauer
    rw [Real.log_pow, Real.log_div (by positivity) hd₀_pos.ne',
      Real.log_mul (Real.exp_pos 1).ne' hF_pos.ne', Real.log_exp] at hlog
    have hlogd₀_nn : 0 ≤ Real.log (d₀ : ℝ) := Real.log_nonneg (by exact_mod_cast hd₀_ge1)
    nlinarith
  have hr := iterative_rounding hα0.le hα hδ0 hδ1 hcov F
  have inj : Set.InjOn (fun x => fun j : ↥(C : Set (X → Bool)) => j.val x) (F : Set X) := by
    intro x hx y hy e
    by_contra hn
    obtain ⟨c,hc,hne⟩ := hF_dist x hx y hy hn
    exact hne (congrFun e ⟨c,hc⟩)
  erw [card_image_of_injOn inj] at hr
  have hlog := Real.log_le_log hF_pos hr
  rw [Real.log_exp] at hlog
  have hF := Real.log_nonneg (show (1:ℝ) ≤ F.card by exact_mod_cast hF_ge1)
  exact hlogC_le_d₀.trans (mul_le_mul hd₀_le_d (by linarith) (by linarith)
    (hd₀_pos.le.trans hd₀_le_d))


def floorFactor (α : ℝ) := (720 / (1-2*α)^2 + 1) / (log 2 - binEntNat α)

omit [Fintype X] in
theorem sharpened_proper_floor (C : Finset (X → Bool)) (hcard : 1 < C.card)
    {α δ : ℝ} {μ : Measure ↥(C : Set (X → Bool))}
    (hc : IsFracCover (C : Set (X → Bool)) (C : Set (X → Bool)) α δ μ)
    (ha : 0 < α) (ha' : α < 1 / 2) (hd : 0 < δ) (hd1 : δ ≤ 1) :
    let M := 1/δ
    let L := log C.card
    L ≤ floorFactor α * M * log M ∧
      log L - log (1 + log L) - (2 + |log (floorFactor α)|) ≤ log M := by
  intro M L
  have hm : 1 ≤ M := (one_le_div hd).mpr hd1
  have mp : 0 < M := by linarith
  have ml := log_nonneg hm
  have lg : 0 < log 2 - binEntNat α := log_two_sub_binEntNat_pos ha ha'
  have k : 0 < floorFactor α := by
    unfold floorFactor
    exact div_pos (by positivity) lg
  have hh : L ≤ floorFactor α * M * log M := by
    refine (sharp_proper_packing C hcard hc ha ha' hd hd1).trans ?_
    calc
      _ ≤ log M / (log 2 - binEntNat α) * (720*M/(1-2*α)^2 + M) :=
        mul_le_mul_of_nonneg_left (add_le_add_right hm _) (div_nonneg ml lg.le)
      _ = _ := by unfold floorFactor; ring
  refine ⟨hh,?_⟩
  have l : 1/2 ≤ L := by
    have e : log 2 ≤ L := log_le_log (by norm_num) (by exact_mod_cast hcard)
    linarith [Real.log_two_gt_d9]
  have lp : 0 < L := by linarith
  have b : 1/4 ≤ 1 + log L := by
    have e := log_le_log (by norm_num : (0:ℝ) < 1/2) l
    rw [one_div,log_inv] at e
    linarith [Real.log_two_lt_d9]
  by_cases e : log M ≤ log L
  · have u := log_le_log lp (hh.trans
      (mul_le_mul_of_nonneg_left (show log M ≤ 1+log L by linarith) (mul_pos k mp).le))
    rw [log_mul (by positivity) (by linarith),log_mul k.ne' mp.ne'] at u
    linarith [le_abs_self (log (floorFactor α))]
  · have u := log_le_log (by norm_num : (0:ℝ) < 1/4) b
    rw [one_div,log_inv,show (4:ℝ) = 2^2 by norm_num,log_pow] at u
    push_cast at u
    linarith [Real.log_two_lt_d9,abs_nonneg (log (floorFactor α))]

end Rounding

section Realization

def EmpiricalNet (C : Set (X → Bool)) (H : Finset (X → Bool)) : Prop :=
  H.Nonempty ∧ (H : Set (X → Bool)) ⊆ C ∧
  ∀ c ∈ C, ∀ n : ℕ, ∀ x : Fin n → X, ∃ g ∈ H,
    (empErrCount (fun i => (x i,c (x i))) g : ℝ) ≤ n/16

omit [Fintype X] in
theorem net_private [MeasurableSpace X] [DiscreteMeasurableSpace X]
    {C : Set (X → Bool)} {H : Finset (X → Bool)} (net : EmpiricalNet C H)
    {ε : ℝ} (he : 0 < ε) (he1 : ε ≤ 1) :
    ∃ p : Learnable C C ε, samples p * ε ≤ 32 * log (4 * H.card) + 1 := by
  classical
  have : Nonempty ↥H := net.1.to_subtype
  let : MeasurableSpace ↥H := ⊤
  have : MeasurableSingletonClass ↥H := ⟨fun _ => trivial⟩
  let n := ⌈32 * log (4 * H.card) / ε⌉₊
  let r := ε/2
  have rp : 0 < r := by unfold r; positivity
  let δ := exp (-r * (n/16))
  have hp (c) (hc : c ∈ C) (x : Fin n → X) :
      δ ≤ ∑ j : ↥H, (1:ℝ) * exp (-r * empErrCount (fun i => (x i,c (x i))) j.val) := by
    obtain ⟨g,hg,a⟩ := net.2.2 c hc n x
    refine le_trans ?_ (single_le_sum (f := fun j : ↥H =>
      (1:ℝ) * exp (-r * empErrCount (fun i => (x i,c (x i))) j.val))
      (by intros; positivity) (mem_univ ⟨g,hg⟩))
    rw [one_mul]
    exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left a (by linarith))
  have hl : 32 * log (4 * H.card) ≤ n*ε := (div_le_iff₀ he).mp (Nat.le_ceil _)
  have hc : (1:ℝ) ≤ H.card := by exact_mod_cast card_pos.mpr net.1
  have tail : 1 - exp (-r) ≥ ε/4 := by
    have e := mul_le_mul_of_nonneg_right (add_one_le_exp r) (exp_pos (-r)).le
    rw [← exp_add,add_neg_cancel,exp_zero] at e
    unfold r at *
    nlinarith
  obtain ⟨A,hA⟩ := weighted_mechanism (ε := ε) (C := C) (H := C) (fun j : ↥H => j.val)
    (fun j => net.2.1 j.property) rp (exp_pos _) (by unfold r; linarith)
    (fun _ => 1) (by simp) hp (by
      simp only [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,mul_one]
      rw [div_eq_mul_inv,← exp_neg,mul_assoc,← exp_add,← le_div_iff₀' (by linarith : 0 < (H.card:ℝ)),
        show 1/4/(H.card:ℝ) = (4*H.card : ℝ)⁻¹ by ring,← exp_log (by linarith : 0 < 4*(H.card:ℝ)),
        ← exp_neg,exp_le_exp]
      have := mul_le_mul_of_nonneg_left tail (Nat.cast_nonneg (α := ℝ) n)
      unfold r at *; linarith)
  let p : Learnable C C ε := ⟨n,A,hA⟩
  have a : samples p ≤ n := Nat.find_min' p ⟨A,hA⟩
  refine ⟨p,(mul_le_mul_of_nonneg_right (Nat.cast_le.mpr a) he.le).trans ?_⟩
  have b : (n:ℝ) < 32 * log (4*H.card) / ε + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (by norm_num) (log_nonneg (by linarith))) he.le)
  linarith [(lt_div_iff₀ he).mp (show (n:ℝ)-1 < 32*log (4*H.card)/ε by linarith)]


/-- The expected exponential penalty of a distinct pair is at most two
per coordinate. Choose a table minimizing the sum of all pair penalties. -/
theorem agreement_code (q : ℝ) (hq : 1 ≤ q) (T M : ℕ) [NeZero M]
    (hm : exp (64*q) ≤ M) (hT : log (Fintype.card X) ≤ T*q) :
    ∃ f : Fin T → X → Fin M, ∀ x y, x ≠ y →
      ((univ.filter fun k => f k x = f k y).card : ℝ) ≤ T/16 := by
  classical
  by_cases ne : Nonempty X
  swap
  · exact ⟨fun _ _ => 0,fun x => (ne ⟨x⟩).elim⟩
  let G := X → Fin M
  let K := (Fintype.card G:ℝ)
  let N := (Fintype.card X:ℝ)
  have kp : 0 < K := by unfold K; positivity
  have np : 0 < N := by unfold N; positivity
  let p := fun x y (g : G) => exp (64*q*(if x ≠ y ∧ g x = g y then 1 else 0))
  have a (x y) : ∑ g, p x y g ≤ 2*K := by
    calc
      _ ≤ ∑ g : G, (1 + (M:ℝ)*(if x ≠ y ∧ g x = g y then 1 else 0)) := by
        refine sum_le_sum fun g _ => ?_
        unfold p
        split_ifs <;> norm_num; linarith
      _ ≤ _ := by
        rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,← mul_sum]
        have e := mul_le_mul_of_nonneg_left (hash_collision M x y) (Nat.cast_nonneg (α := ℝ) M)
        have mp : 0 < (M:ℝ) := (exp_pos _).trans_le hm
        rw [mul_div_cancel₀ _ mp.ne'] at e
        unfold K G; linarith
  let cost := fun f : Fin T → G => ∑ x, ∑ y, ∏ k, p x y (f k)
  obtain ⟨f,_,best⟩ := univ.exists_min_image cost univ_nonempty
  have u : cost f ≤ N^2 * 2^T := by
    apply le_of_mul_le_mul_left _ (pow_pos kp T)
    calc
      _ = ∑ _g : Fin T → G, cost f := by simp [K]
      _ ≤ ∑ g, cost g := sum_le_sum best
      _ = ∑ x, ∑ y, ∑ g : Fin T → G, ∏ k, p x y (g k) := by
        unfold cost
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_comm
      _ ≤ ∑ _x : X, ∑ _y : X, (2*K)^T := by
        refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
        rw [← Fintype.prod_sum (fun _ : Fin T => p x y),prod_const,card_univ,Fintype.card_fin]
        exact pow_le_pow_left₀ (sum_nonneg fun _ _ => (exp_pos _).le) (a x y) T
      _ = _ := by rw [mul_pow]; simp [N]; ring
  refine ⟨f,fun x y hxy => ?_⟩
  have le : ∏ k, p x y (f k) ≤ cost f :=
    (single_le_sum (f := fun z => ∏ k, p x z (f k))
      (fun _ _ => prod_nonneg fun _ _ => (exp_pos _).le) (mem_univ y)).trans
      (single_le_sum (f := fun z => ∑ j, ∏ k, p z j (f k))
        (fun _ _ => sum_nonneg fun _ _ => prod_nonneg fun _ _ => (exp_pos _).le) (mem_univ x))
  unfold p at le
  rw [← exp_sum,← mul_sum] at le
  simp only [hxy,ne_eq,not_false_eq_true,true_and,← sum_filter,sum_const,nsmul_eq_mul,mul_one] at le
  have h := (le_log_iff_exp_le (by positivity)).mpr (le.trans u)
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at h
  push_cast at h
  change log N ≤ _ at hT
  apply le_of_mul_le_mul_left _ (show 0 < q by linarith)
  nlinarith [mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) T)]


abbrev Blocks (b P N : ℕ) := Fin b ⊕ Fin P ⊕ Fin N

variable {b P N M T : ℕ}

def cubeRow (u : Fin b → Bool) : Blocks b P N → Bool :=
  Sum.elim u (fun _ => false)

def helperRow (f : Fin T → Fin N → Fin M) (a : Fin T × Fin M) : Blocks b P N → Bool :=
  Sum.elim (fun _ => false) (Sum.elim (fun _ => false) (fun x => decide (f a.1 x = a.2)))

def isolatedRow (j : Fin P) : Blocks b P N → Bool :=
  pointConcept (Sum.inr (Sum.inl j))

def padRow (j : Fin N) : Blocks b P N → Bool :=
  pointConcept (Sum.inr (Sum.inr j))

def baseNet (b P : ℕ) (f : Fin T → Fin N → Fin M) : Finset (Blocks b P N → Bool) :=
  univ.image cubeRow ∪ univ.image isolatedRow ∪ univ.image (helperRow f)

lemma base_size (f : Fin T → Fin N → Fin M) :
    (baseNet b P f).card ≤ 2^b + P + T*M := by
  refine (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
    (Nat.add_le_add (card_image_le.trans ?_) (card_image_le.trans ?_))) (card_image_le.trans ?_))
    <;> simp

lemma base_members (f : Fin T → Fin N → Fin M) (c : Blocks b P N → Bool) :
    c ∈ baseNet b P f ↔ (∃ u, cubeRow u = c) ∨ (∃ j, isolatedRow j = c) ∨
      ∃ a, helperRow f a = c := by simp [baseNet]

lemma fill_rows (f : Fin T → Fin N → Fin M) (size : 2^b + P + T*M ≤ N) :
    ∃ C : Finset (Blocks b P N → Bool), C.card = N ∧ baseNet b P f ⊆ C ∧
      ∀ c ∈ C, c ∈ baseNet b P f ∨ ∃ j, padRow j = c := by
  classical
  let S := (univ.image padRow : Finset (Blocks b P N → Bool))
  have h : S.card = N := by
    have inj : Function.Injective (padRow : Fin N → Blocks b P N → Bool) := by
      intro i j e
      have := congrFun e (Sum.inr (Sum.inr i))
      simpa [padRow,pointConcept] using this
    simp [S,card_image_of_injective _ inj]
  obtain ⟨C,hb,hc,hn⟩ := exists_subsuperset_card_eq
    (show baseNet b P f ⊆ baseNet b P f ∪ S from subset_union_left)
    ((base_size f).trans size) (h.ge.trans (card_le_card subset_union_right))
  exact ⟨C,hn,hb,fun c h => (mem_union.mp (hc h)).imp_right fun a => by simpa [S] using a⟩

lemma padded_net {f : Fin T → Fin N → Fin M} (pt : 0 < T)
    (agree : ∀ i j, i ≠ j → ((univ.filter fun k => f k i = f k j).card:ℝ) ≤ T/16)
    {C : Finset (Blocks b P N → Bool)} (lo : baseNet b P f ⊆ C)
    (up : ∀ c ∈ C, c ∈ baseNet b P f ∨ ∃ j, padRow j = c) :
    EmpiricalNet C (baseNet b P f) := by
  classical
  refine ⟨⟨cubeRow (fun _ => false),(base_members _ _).mpr (Or.inl ⟨_,rfl⟩)⟩,lo,?_⟩
  intro c hc n x
  rcases up c hc with h|⟨j,rfl⟩
  · exact ⟨c,h,by simp [empErrCount]; positivity⟩
  let v : Fin T → Blocks b P N → Bool := fun k => helperRow f (k,f k j)
  let a := fun k y => if v k y ≠ padRow j y then (1:ℝ) else 0
  have e (y) : ∑ k, a k y ≤ T/16 := by
    rcases y with i|i|i
    · simp [a,v,helperRow,padRow,pointConcept]; positivity
    · simp [a,v,helperRow,padRow,pointConcept]; positivity
    · by_cases ij : i = j
      · simp [a,v,helperRow,padRow,pointConcept,ij]; positivity
      · simpa [a,v,helperRow,padRow,pointConcept,ij,← sum_filter] using agree i j ij
  have : Nonempty (Fin T) := ⟨⟨0,pt⟩⟩
  obtain ⟨k,_,best⟩ := univ.exists_min_image (fun k => ∑ i, a k (x i)) univ_nonempty
  refine ⟨v k,(base_members _ _).mpr (Or.inr (Or.inr ⟨_,rfl⟩)),?_⟩
  have u := sum_le_sum best
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_comm] at u
  have t := u.trans (sum_le_sum (fun i _ => e (x i)))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at t
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr pt : (0:ℝ) < T)
  unfold empErrCount
  rw [card_eq_sum_ones,Nat.cast_sum,sum_filter]
  push_cast
  unfold a at t
  linarith


lemma padded_protocol {f : Fin T → Fin N → Fin M}
    {C : Finset (Blocks b P N → Bool)}
    (up : ∀ c ∈ C, c ∈ baseNet b P f ∨ ∃ j, padRow j = c)
    {k : ℕ} (size : 2^b + (3 + T*3) ≤ 2^k) : OneWay (C : Set (Blocks b P N → Bool)) k := by
  classical
  let Y := Blocks b P N ⊕ Fin M
  let G := Y → Fin 3
  let D := (Fin b → Bool) ⊕ Fin 3 ⊕ Fin T × Fin 3
  let decodeMsg := fun (g : G) (d : D) => Sum.elim (cubeRow (P := P) (N := N))
    (Sum.elim (fun t x => decide (g (Sum.inl x) = t))
      (fun a : Fin T × Fin 3 => Sum.elim (fun _ => false) (Sum.elim (fun _ => false)
        (fun i => decide (g (Sum.inr (f a.1 i)) = a.2))))) d
  let ok := fun (c : Blocks b P N → Bool) (e : G → D) => ∀ x,
    (∑ g, if decodeMsg g (e g) x ≠ c x then (1:ℝ) else 0) ≤ (Fintype.card G:ℝ)/3
  have coll (i j : Y) :
      (∑ g : G, if decide (g i = g j) ≠ decide (i = j) then (1:ℝ) else 0) ≤
        (Fintype.card G:ℝ)/3 := by
    refine le_trans (sum_le_sum fun g _ => ?_) (show
      (∑ g : G, if i ≠ j ∧ g i = g j then (1:ℝ) else 0) ≤ (Fintype.card G:ℝ)/3 by
        simpa [G] using hash_collision 3 i j)
    by_cases h : i = j <;> simp [h]
  have point (i : Blocks b P N) : ∃ e, ok (pointConcept i) e := by
    refine ⟨fun g => Sum.inr (Sum.inl (g (Sum.inl i))),fun x => ?_⟩
    simpa [G,Y,decodeMsg,pointConcept] using coll (Sum.inl x) (Sum.inl i)
  have ex (c : ↥C) : ∃ e, ok c.val e := by
    obtain ⟨c,hc⟩ := c
    rcases up _ hc with h|⟨j,rfl⟩
    swap
    · exact point _
    rcases (base_members _ _).mp h with ⟨u,rfl⟩|⟨j,rfl⟩|⟨⟨t,a⟩,rfl⟩
    · exact ⟨fun _ => Sum.inl u,by intro x; simp [decodeMsg]; positivity⟩
    · exact point _
    · refine ⟨fun g => Sum.inr (Sum.inr (t,g (Sum.inr a))),?_⟩
      rintro (i|i|i)
      · simp [decodeMsg,helperRow]; positivity
      · simp [decodeMsg,helperRow]; positivity
      · simpa [G,Y,decodeMsg,helperRow] using coll (Sum.inr (f t i)) (Sum.inr a)
  choose e he using ex
  exact finite_messages (fun g c => e c g) decodeMsg (by simpa [D] using size) he

lemma padded_shatters {f : Fin T → Fin N → Fin M}
    {C : Finset (Blocks b P N → Bool)} (lo : baseNet b P f ⊆ C) :
    ∃ S, PrimalShatters (C : Set (Blocks b P N → Bool)) S ∧ S.card = b := by
  let g : Fin b → Blocks b P N := Sum.inl
  let S := univ.image g
  refine ⟨S,?_,by simp [S,card_image_of_injective _ (show Function.Injective g from Sum.inl_injective)]⟩
  intro u
  let v := fun j => u ⟨g j,mem_image_of_mem g (mem_univ _)⟩
  refine ⟨cubeRow v,lo ((base_members _ _).mpr (Or.inl ⟨_,rfl⟩)),?_⟩
  rintro ⟨x,hx⟩
  obtain ⟨j,_,rfl⟩ := mem_image.mp hx
  rfl

lemma padded_floor {f : Fin T → Fin N → Fin M}
    {C : Finset (Blocks b P N → Bool)} (lo : baseNet b P f ⊆ C)
    (up : ∀ c ∈ C, c ∈ baseNet b P f ∨ ∃ j, padRow j = c)
    {δ : ℝ} {μ : Measure ↥(C : Set (Blocks b P N → Bool))}
    (hc : IsFracCover (C : Set (Blocks b P N → Bool)) (C : Set (Blocks b P N → Bool)) (1/4) δ μ) :
    δ * P ≤ 1 := by
  classical
  let U := (C : Set (Blocks b P N → Bool))
  let x := fun j : Fin P => (Sum.inr (Sum.inl j) : Blocks b P N)
  have := hc.1
  have : Nonempty ↥U := nonempty_of_isProbabilityMeasure μ
  obtain ⟨g,J,_,hj,hg⟩ := common_outcome μ (univ : Finset (Fin P))
    (fun j => errorBall U (FinDist.dirac (x j)) (isolatedRow j) (1/4))
    (fun j => measurableSet_errorBall _ _ _ _) (δ := δ)
    (fun j _ => hc.2 _ (lo ((base_members _ _).mpr (Or.inr (Or.inl ⟨j,rfl⟩)))) _)
  have e (j) (h : j ∈ J) : g.val (x j) = true := by
    have a : trueErr (FinDist.dirac (x j)) (isolatedRow j) g.val ≤ 1/4 := hg _ h
    rw [trueErr_dirac] at a
    by_contra n
    norm_num [isolatedRow,pointConcept,x] at a n
    simp [n] at a
    norm_num at a
  have small : J.card ≤ 1 := by
    refine card_le_one.mpr fun i hi j hj => ?_
    have a := e i hi
    have d := e j hj
    rcases up _ g.property with h|⟨k,kp⟩
    · rcases (base_members _ _).mp h with ⟨u,hu⟩|⟨v,hv⟩|⟨u,hu⟩
      · simp [← hu,x,cubeRow] at a
      · simp [← hv,x,isolatedRow,pointConcept] at a d
        exact a.trans d.symm
      · simp [← hu,x,helperRow] at a
    · simp [← kp,x,padRow,pointConcept] at a
  rw [card_univ,Fintype.card_fin] at hj
  exact hj.trans (by exact_mod_cast small)


/-- Sufficient combinatorial data for simultaneous list and sample bounds. -/
def Prepared (C : Set (X → Bool)) (i p v : ℝ) : Prop :=
  (∃ k : ℕ, OneWay C k ∧ (k:ℝ) ≤ 2048*(i+v)) ∧
  (∃ H, EmpiricalNet C H ∧ log H.card ≤ 2048*(p+v)) ∧
  (∀ δ μ, IsFracCover C Set.univ (1/4) δ μ → 0 < δ → δ ≤ 1 →
    i ≤ 2048*(1+log (1/δ)/(log 2 - binEntNat (1/4)))) ∧
  (∀ δ μ, IsFracCover C C (1/4) δ μ → 0 < δ → δ ≤ 1 →
    p ≤ 2048*(1+log (1/δ)))

lemma blocks_ready {q : ℝ} (hq : 1 ≤ q) (hm : exp (64*q) ≤ M) (hT : log N ≤ T*q)
    (pt : 0 < T) (size : 2^b + P + T*M ≤ N) {i p v : ℝ}
    (bi : i ≤ 1024*b) (pp : p ≤ 2048*log P) (ppos : 0 < P)
    (hs : log (2^b + (P:ℝ) + T*M) ≤ 2048*(p+v))
    {k : ℕ} (hk : (k:ℝ) ≤ 2048*(i+v)) (hk' : 2^b + (3+T*3) ≤ 2^k) :
    ∃ C : Finset (Blocks b P N → Bool), C.card = N ∧
      Prepared (C : Set (Blocks b P N → Bool)) i p v := by
  classical
  have nM : NeZero M := ⟨(Nat.cast_pos (α := ℝ) |>.mp ((exp_pos _).trans_le hm)).ne'⟩
  obtain ⟨f,agree⟩ := agreement_code (X := Fin N) q hq T M hm (by simpa using hT)
  obtain ⟨C,hN,lo,up⟩ := fill_rows f size
  have net := padded_net pt agree lo up
  refine ⟨C,hN,⟨k,padded_protocol up hk',hk⟩,⟨_,net,?_⟩,?_,?_⟩
  · exact (log_le_log (Nat.cast_pos.mpr (card_pos.mpr net.1))
      (by exact_mod_cast base_size (b := b) (P := P) f)).trans hs
  · intro δ μ hc hd hd1
    obtain ⟨S,hS,e⟩ := padded_shatters lo
    have a := primal_vc_bound hc (by norm_num) (by norm_num) hd hd1 hS
    rw [e] at a
    linarith [Nat.cast_nonneg (α := ℝ) b]
  · intro δ μ hc hd _
    have a := padded_floor lo up hc
    have u := log_le_log (Nat.cast_pos.mpr ppos) ((le_div_iff₀ hd).mpr (by linarith : P*δ ≤ 1))
    linarith

lemma exp_ten : (4096:ℝ) ≤ exp 10 := by
  rw [← log_le_iff_le_exp (by norm_num),show (4096:ℝ) = 2^12 by norm_num,log_pow]
  push_cast; linarith [Real.log_two_lt_d9]


lemma parameter_bounds {L i p v : ℝ} (hi : 1 ≤ i) (hip : i ≤ p)
    (hp : p ≤ L) (hv : v = log (L/p)) (e : log N = L * log 2)
    (large : 1024 ≤ L) :
    ∃ b P, ∃ C : Finset (Blocks b P N → Bool), C.card = N ∧
      Prepared (C : Set (Blocks b P N → Bool)) i p v := by
  have pp : 0 < p := by linarith
  have lp : 0 < L := by linarith
  have ip : 0 < i := by linarith
  have vn : 0 ≤ v := by rw [hv]; exact log_nonneg ((one_le_div pp).mpr hp)
  have ve : exp v = L/p := by rw [hv,exp_log (by positivity)]
  have l2 : 1/2 < log 2 := by linarith [Real.log_two_gt_d9]
  have u2 : log 2 < 1 := by linarith [Real.log_two_lt_d9]
  let q := 1+p/1024
  let b := ⌈i/1024⌉₊
  let c := ⌈p/1024⌉₊
  let M := ⌈exp (64*q)⌉₊
  let T := ⌈L/q⌉₊
  let k := ⌈2*(20+i+v)⌉₊
  have hq : 1 ≤ q := by unfold q; linarith
  have qp : 0 < q := by linarith
  have ht : L ≤ T*q := (div_le_iff₀ qp).mp (Nat.le_ceil _)
  have pt := Nat.ceil_pos.mpr (div_pos lp qp)
  have tl : (T:ℝ) ≤ 1025 * exp v := by
    have a : L/q ≤ 1024*exp v := by
      rw [ve,div_le_iff₀ qp]
      have r : L/p*p = L := div_mul_cancel₀ _ pp.ne'
      unfold q
      linarith [show 0 ≤ L/p by positivity]
    linarith [one_le_exp vn,show (T:ℝ) < L/q+1 from Nat.ceil_lt_add_one (by positivity)]
  have lim (x : ℝ) (hx : 0 ≤ x) : (2:ℝ)^⌈x/1024⌉₊ ≤ exp (1+x/1024) := by
    rw [← log_le_iff_le_exp (by positivity),log_pow]
    nlinarith [Nat.ceil_lt_add_one (show 0 ≤ x/1024 by positivity),
      Nat.cast_nonneg (α := ℝ) ⌈x/1024⌉₊]
  have bb : (2:ℝ)^b ≤ exp (1+i/1024) := lim _ ip.le
  have mm : (M:ℝ) ≤ 2*exp (64*q) := by
    linarith [show (M:ℝ) < exp (64*q)+1 from Nat.ceil_lt_add_one (by positivity),
      one_le_exp (show 0 ≤ 64*q by positivity)]
  let A := (2:ℝ)^b + 2^c + T*(M:ℝ)
  have bound : A ≤ exp (74 + p/16 + v) := by
    have a := bb.trans (exp_le_exp.mpr (show 1+i/1024 ≤ 64*q+v by unfold q; linarith))
    have r := (lim p pp.le).trans (exp_le_exp.mpr (show 1+p/1024 ≤ 64*q+v by unfold q; linarith))
    have m := mul_le_mul tl mm (Nat.cast_nonneg _) (by positivity)
    rw [show 74+p/16+v = 10+(64*q+v) by unfold q; ring,exp_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right exp_ten (exp_pos _).le)
    rw [exp_add] at a r ⊢
    unfold A
    linarith [mul_pos (exp_pos (64*q)) (exp_pos v)]
  have sz : 2^b + 2^c + T*M ≤ N := by
    have n : (0:ℝ) < N := by
      by_contra! h
      have z : (N:ℝ) = 0 := le_antisymm h (by positivity)
      rw [z,log_zero] at e
      nlinarith
    have vz : v ≤ L/8+3 := by
      have le := log_le_sub_one_of_pos (show 0 < L/8 by positivity)
      rw [log_div lp.ne' (by norm_num),show (8:ℝ) = 2^3 by norm_num,log_pow] at le
      rw [hv,log_div lp.ne' pp.ne']
      push_cast at le
      linarith [log_nonneg (show 1 ≤ p by linarith)]
    have a : A ≤ N := bound.trans ((le_log_iff_exp_le n).mp (by nlinarith))
    unfold A at a
    exact_mod_cast a
  have hs : log (2^b + (↑(2^c:ℕ):ℝ) + T*M) ≤ 2048*(p+v) := by
    push_cast
    apply (log_le_iff_le_exp (by positivity)).mpr
    exact bound.trans (exp_le_exp.mpr (by linarith))
  have hk : (k:ℝ) ≤ 2048*(i+v) := by
    linarith [show (k:ℝ) < 2*(20+i+v)+1 from Nat.ceil_lt_add_one (by positivity)]
  have hk' : 2^b + (3+T*3) ≤ 2^k := by
    have a : (2:ℝ)^b + (3+T*3) ≤ exp (10+i+v) := by
      have z := exp_le_exp.mpr (show v ≤ i+v by linarith)
      have t := mul_le_mul_of_nonneg_left z (show (0:ℝ) ≤ 1025 by norm_num)
      rw [show 10+i+v = 10+(i+v) by ring,exp_add]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right exp_ten (exp_pos _).le)
      have d := bb.trans (exp_le_exp.mpr (show 1+i/1024 ≤ i+v+log 2 by linarith))
      rw [exp_add,exp_log (by norm_num)] at d
      linarith [one_le_exp (show 0 ≤ i+v by linarith)]
    have l : 2*(20+i+v) ≤ (k:ℝ) := Nat.le_ceil _
    have w : (2:ℝ)^b + (3+T*3) ≤ (2:ℝ)^k := a.trans (by
      rw [← le_log_iff_exp_le (by positivity),log_pow]; nlinarith)
    exact_mod_cast w
  refine ⟨b,2^c,blocks_ready (N := N) (M := M) (T := T) hq (Nat.le_ceil _) (by nlinarith)
    pt sz ?_ ?_ (by positivity) hs hk hk'⟩
  · linarith [show i/1024 ≤ (b:ℝ) from Nat.le_ceil _]
  · push_cast
    rw [log_pow]
    nlinarith [show p/1024 ≤ (c:ℝ) from Nat.le_ceil _]


lemma prepared_class (N : ℕ) (hn : 2 ≤ N) (i p : ℝ) (hi : 1 ≤ i) (hip : i ≤ p)
    (hp : p ≤ log N / log 2) :
    let v := log ((log N / log 2)/p)
    ∃ b P, ∃ C : Finset (Blocks b P N → Bool), C.card = N ∧
      Prepared (C : Set (Blocks b P N → Bool)) i p v := by
  classical
  intro v
  let L := log N / log 2
  have lp : 0 < log 2 := log_pos (by norm_num)
  have e : log N = L * log 2 := (div_mul_cancel₀ _ lp.ne').symm
  by_cases large : 1024 ≤ L
  · exact parameter_bounds hi hip hp rfl e large
  let C := (univ.image padRow : Finset (Blocks 0 0 N → Bool))
  have card : C.card = N := by
    have inj : Function.Injective (padRow : Fin N → Blocks 0 0 N → Bool) := by
      intro i j h
      simpa [padRow,pointConcept] using congrFun h (Sum.inr (Sum.inr i))
    simp [C,card_image_of_injective _ inj]
  have hv : 0 ≤ v := log_nonneg ((one_le_div (by linarith : 0 < p)).mpr hp)
  have net : EmpiricalNet (C : Set (Blocks 0 0 N → Bool)) C := by
    refine ⟨card_pos.mp (by omega),Set.Subset.rfl,fun c hc n x => ⟨c,hc,?_⟩⟩
    simp [empErrCount]; positivity
  have pp : p ≤ L := hp
  refine ⟨0,0,C,card,⟨2,padded_protocol (f := fun _ : Fin 0 => fun _ : Fin N => (0 : Fin 1))
    (fun c hc => Or.inr (by simpa [C] using hc)) (by decide),by norm_num; linarith⟩,
    ⟨C,net,?_⟩,?_,?_⟩
  · rw [card,e]; nlinarith [Real.log_two_lt_d9]
  · intro δ _ _ hd hd1
    have l := log_nonneg ((one_le_div hd).mpr hd1)
    have g := log_two_sub_binEntNat_pos (by norm_num : (0:ℝ) < 1/4) (by norm_num)
    linarith [div_nonneg l g.le]
  · intro δ _ _ hd hd1
    linarith [log_nonneg ((one_le_div hd).mpr hd1)]


/-- A single universal factor, independent of all cardinalities, budgets,
and privacy levels. -/
def tradeoffFactor : ℝ := 10^14 * (1 + packingConstant)

def Tracks (target cost : ℝ) : Prop :=
  target ≤ tradeoffFactor * cost ∧ cost ≤ tradeoffFactor * target

lemma tradeoffFactor_large : (10:ℝ)^14 ≤ tradeoffFactor := by
  unfold tradeoffFactor
  linarith [packingConstant_pos]

lemma overhead_bound {l p v I P : ℝ} (hl : 0 < l) (pp : 1 ≤ p) (vp : 0 ≤ v)
    (e : v = log ((l / log 2)/p)) (pi : 1/4 ≤ I) (pp' : 0 < P)
    (up : P ≤ 1000000*(p+v))
    (pack : 1 + max 0 (log (l/P)) ≤ (8+8*packingConstant)*I) :
    v ≤ 100000000*(1+packingConstant)*I := by
  have p0 : 0 < p := by linarith
  have h2 : 1/2 < log 2 := by linarith [Real.log_two_gt_d9]
  have h2' : 0 < log 2 := by linarith
  have r : P/p ≤ 2000000 * ((1+v)/2) := by
    rw [div_le_iff₀ p0]
    nlinarith
  have a := log_le_log (div_pos pp' p0) r
  rw [log_mul (by norm_num) (by positivity)] at a
  have b := log_le_sub_one_of_pos (show (0:ℝ) < 2000000 by norm_num)
  have c := log_le_sub_one_of_pos (show 0 < (1+v)/2 by positivity)
  have d : v = log (l/P) + log (P/p) - log (log 2) := by
    rw [e,log_div (by positivity) p0.ne',log_div hl.ne' h2'.ne',
      log_div hl.ne' pp'.ne',log_div pp'.ne' p0.ne']
    ring
  have t := log_le_log (by norm_num : (0:ℝ) < 1/2) h2.le
  rw [one_div,log_inv] at t
  linarith [le_max_right (0:ℝ) (log (l/P)),Real.log_two_lt_d9,
    mul_nonneg packingConstant_pos.le (show 0 ≤ I by linarith)]

omit [Fintype X] in
lemma prepared_costs (C : Finset (X → Bool)) (ht : (C : Set (X → Bool)).Nontrivial)
    {i p v : ℝ} (hi : 1 ≤ i) (hip : i ≤ p) (vp : 0 ≤ v)
    (e : v = log ((log C.card/log 2)/p)) (data : Prepared (C : Set (X → Bool)) i p v)
    {I P δ η : ℝ} {μ : Measure ↥(Set.univ : Set (X → Bool))} {ν : Measure ↥(C : Set (X → Bool))}
    (ac : IsFracCover (C : Set (X → Bool)) Set.univ (1/4) δ μ)
    (bc : IsFracCover (C : Set (X → Bool)) (C : Set (X → Bool)) (1/4) η ν)
    (hd : 0 < δ) (he : 0 < η) (hI : log (1/δ) ≤ 2*I) (hP : log (1/η) ≤ 2*P)
    (iu : I ≤ 10^12 * (i+v)) (pu : P ≤ 1000000 * (p+v)) (ip : I ≤ P) :
    Tracks (i + v/log 2) I ∧ Tracks (p + v/log 2) P := by
  have d := cover_nontrivial ac ht
  have u := cover_nontrivial bc ht
  have m := data.2.2.1 δ μ ac hd (by linarith)
  have n := data.2.2.2 η ν bc he (by linarith)
  have a : log 2 ≤ log (1/δ) := log_le_log (by norm_num) ((le_div_iff₀ hd).mpr (by linarith))
  have pi : 1/4 ≤ I := by linarith [Real.log_two_gt_d9]
  have pp : 0 < P := by linarith
  have hn : 1 < C.card := by
    obtain ⟨x,hx,y,hy,ne⟩ := ht
    exact one_lt_card.mpr ⟨x,hx,y,hy,ne⟩
  have r := overhead_bound (log_pos (by exact_mod_cast hn : (1:ℝ) < C.card))
    (hi.trans hip) vp e pi pp pu (cost_packing C ht ac bc hd he hI hP)
  have g := log_two_sub_binEntNat_pos (by norm_num : (0:ℝ) < 1/4) (by norm_num)
  have gg : log (1/δ)/(log 2 - binEntNat (1/4)) ≤ 2*I * (packingConstant / 80) := by
    unfold packingConstant
    rw [show 80*(1 + 1/(log 2-binEntNat (1/4))) / 80 = 1+1/(log 2-binEntNat (1/4)) by ring,
      mul_add,mul_one,← mul_div_assoc,mul_one]
    linarith [div_le_div_of_nonneg_right hI g.le]
  have hi' : 0 ≤ I := by linarith
  have x := mul_nonneg packingConstant_pos.le hi'
  have vl : v ≤ v/log 2 := le_div_self vp (log_pos (by norm_num)) (by linarith [Real.log_two_lt_d9])
  have vu : v/log 2 ≤ 2*v := by
    rw [div_le_iff₀ (log_pos (by norm_num))]
    nlinarith [Real.log_two_gt_d9]
  have y := mul_le_mul_of_nonneg_left ip
    (show 0 ≤ tradeoffFactor by linarith [tradeoffFactor_large])
  have bound (z : ℝ) (hz : 1 ≤ z) : 10^12*(z+v) ≤ tradeoffFactor * (z+v/log 2) := by
    have := mul_le_mul_of_nonneg_right tradeoffFactor_large
      (show 0 ≤ z+v/log 2 by linarith)
    linarith
  refine ⟨⟨?_,iu.trans (bound _ hi)⟩,⟨?_,le_trans ?_ (bound _ (hi.trans hip))⟩⟩
  · unfold tradeoffFactor
    linarith
  · have z := mul_nonneg packingConstant_pos.le (sub_nonneg.mpr ip)
    unfold tradeoffFactor
    linarith
  · linarith


/-- One class of exactly N rows works simultaneously for the two notions
of cost and for every privacy parameter in the stated interval. -/
theorem matching_realization (N : ℕ) (hn : 2 ≤ N) (i p : ℝ)
    (hi : 1 ≤ i) (hip : i ≤ p) (hp : p ≤ log N / log 2) :
    let v := log ((log N / log 2)/p) / log 2
    ∃ b P, ∃ C : Finset (Blocks b P N → Bool), C.card = N ∧
      let U := (C : Set (Blocks b P N → Bool))
      (∃ (l : ListExists U Set.univ) (r : ListExists U U),
        Tracks (i+v) (PRDim l) ∧ Tracks (p+v) (PRDim r)) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∃ (l : Learnable U Set.univ ε) (r : Learnable U U ε),
          Tracks (i+v) (samples l * ε) ∧ Tracks (p+v) (samples r * ε) := by
  classical
  intro v
  obtain ⟨b,P,C,card,data⟩ := prepared_class N hn i p hi hip hp
  let U := (C : Set (Blocks b P N → Bool))
  have ht : U.Nontrivial := by
    obtain ⟨a,ha,c,hc,hne⟩ := one_lt_card.mp (show 1 < C.card by omega)
    exact ⟨a,ha,c,hc,hne⟩
  let t := log ((log N / log 2)/p)
  have tp : 0 ≤ t := log_nonneg ((one_le_div (by linarith : 0 < p)).mpr hp)
  have et : t = log ((log C.card / log 2)/p) := by rw [card]
  have ne : Nonempty (Blocks b P N) := ⟨Sum.inr (Sum.inr ⟨0,by omega⟩)⟩
  have : DiscreteMeasurableSpace (Blocks b P N) := by
    constructor
    intro S
    exact measurableSet_sum_iff.mpr ⟨MeasurableSet.of_discrete,
      measurableSet_sum_iff.mpr ⟨MeasurableSet.of_discrete,MeasurableSet.of_discrete⟩⟩
  have upper (ε : ℝ) (he : 0 < ε) (he1 : ε ≤ 1) :
      ∃ (l : Learnable U Set.univ ε) (r : Learnable U U ε),
      samples l * ε ≤ 10^11 * (i+t) ∧ samples r * ε ≤ 100000 * (p+t) := by
    obtain ⟨k,proto,hk⟩ := data.1
    obtain ⟨H,net,hs⟩ := data.2.1
    obtain ⟨l,hl⟩ := finite_normalized_le_hall ht (one_way_hall proto) he he1
    obtain ⟨r,hr⟩ := net_private net he he1
    rw [log_mul (by norm_num) (Nat.cast_pos.mpr (card_pos.mpr net.1)).ne'] at hr
    change (k:ℝ) ≤ 2048*(i+t) at hk
    change log H.card ≤ 2048*(p+t) at hs
    exact ⟨l,r,by linarith,by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]⟩
  refine ⟨b,P,C,card,?_,?_⟩
  · obtain ⟨l,r,hl,hr⟩ := upper 1 (by norm_num) le_rfl
    obtain ⟨_,hl'⟩ := samples_spec l
    obtain ⟨_,hr'⟩ := samples_spec r
    let a : ListExists U Set.univ := ⟨_,private_list hl'⟩
    let d : ListExists U U := ⟨_,private_list hr'⟩
    obtain ⟨_,_,ac,hd,hI⟩ := list_cost ht a
    obtain ⟨_,_,bc,he,hP⟩ := list_cost ht d
    exact ⟨a,d,prepared_costs C ht hi hip tp et data ac bc hd he hI hP
      (by linarith [dimension_le_normalized l a ht]) (by linarith [dimension_le_normalized r d ht])
      (necessary_list_tradeoff C ht a d).1⟩
  · intro ε he he1
    obtain ⟨l,r,hl,hr⟩ := upper ε he he1
    obtain ⟨_,_,ac,hd,hI⟩ := sample_cost ht l
    obtain ⟨_,_,bc,hη,hP⟩ := sample_cost ht r
    exact ⟨l,r,prepared_costs C ht hi hip tp et data ac bc hd hη hI hP
      (by linarith) (by linarith) (necessary_sample_tradeoff C ht he he1 l r).1⟩

end Realization

section CountableLaws
open Filter Topology

variable {C H : Set (X → Bool)} {w : X → ℝ}

def partialError (w : X → ℝ) (c h : X → Bool) (F : Finset X) : ℝ :=
  ∑ x ∈ F, w x * if h x ≠ c x then 1 else 0

def discreteError (w : X → ℝ) (c h : X → Bool) : ℝ :=
  ∑' x, w x * if h x ≠ c x then 1 else 0

omit [Fintype X] [DecidableEq X] in
lemma partial_mono (hw : ∀ x, 0 ≤ w x) (c h : X → Bool) : Monotone (partialError w c h) :=
  fun _ _ e => sum_le_sum_of_subset_of_nonneg e
    (fun x _ _ => mul_nonneg (hw _) (by split <;> norm_num))

omit [Fintype X] in
lemma dominated_law (hw : ∀ x, 0 ≤ w x) (hs : HasSum w 1) (F : Finset X) :
    ∃ D : FinDist X, F ⊆ D.supp ∧ (∀ x ∈ F, w x ≤ D.weight x) ∧
      ∀ c h, partialError w c h F ≤ trueErr D c h := by
  classical
  have ne : ∃ x, 0 < w x := by
    by_contra! h
    have e : w = fun _ => 0 := funext fun i => le_antisymm (h i) (hw i)
    have := hs.tsum_eq
    simp [e] at this
  obtain ⟨x,hx⟩ := ne
  let G := insert x F
  let z := ∑ x ∈ G, w x
  have hz : 0 < z := hx.trans_le (single_le_sum (f := w) (fun j _ => hw j) (mem_insert_self x F))
  have hz' : z ≤ 1 := (hs.summable.sum_le_tsum G (fun j _ => hw _)).trans hs.tsum_eq.le
  let D : FinDist X := {
    supp := G
    weight := fun j => if j ∈ G then w j/z else 0
    weight_nonneg := fun j => by split; exact div_nonneg (hw _) hz.le; exact le_rfl
    weight_eq_zero_of_notMem := fun _ h => ite_eq_right h
    sum_weight := by
      simp only [sum_ite_mem,inter_self,← sum_div]
      exact div_self hz.ne' }
  have le (j) (hj : j ∈ G) : w j ≤ D.weight j := by
    simp only [D,ite_eq_left hj]
    exact le_div_self (hw _) hz hz'
  refine ⟨D,subset_insert _ _,fun _ hj => le _ (mem_insert_of_mem hj),?_⟩
  intro c h
  exact (partial_mono hw c h (show F ⊆ G from subset_insert _ _)).trans
    (sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (le j hj) (by split <;> norm_num))

def failed (α : ℝ) (w : X → ℝ) (c : X → Bool) (H : Set (X → Bool)) :=
  {h : ↥H | α < discreteError w c h.val}

omit [Fintype X] in
lemma bad_iff {α : ℝ} (hw : ∀ x, 0 ≤ w x) (hs : HasSum w 1) (c h : X → Bool) :
    α < discreteError w c h ↔
      ∃ s : Finset ↥(Function.support w), α < partialError w c h (s.image Subtype.val) := by
  classical
  let a := fun x => w x * if h x ≠ c x then (1:ℝ) else 0
  have nn (x) : 0 ≤ a x := mul_nonneg (hw _) (by split <;> norm_num)
  have su : Summable a := Summable.of_nonneg_of_le nn
    (fun x => by unfold a; split <;> simp [hw]) hs.summable
  constructor
  · intro l
    obtain ⟨F,u⟩ := (su.hasSum.eventually (lt_mem_nhds l)).exists
    let s := F.subtype (· ∈ Function.support w)
    have e : (∑ x ∈ s.image Subtype.val, a x) = ∑ x ∈ F, a x := by
      apply sum_subset
      · intro x hx
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
        simpa [s] using hy
      · intro x hx hn
        have z : w x = 0 := by
          by_contra h'
          exact hn (mem_image.mpr ⟨⟨x,h'⟩,by simp [s,hx],rfl⟩)
        simp [a,z]
    exact ⟨s,lt_of_lt_of_eq u e.symm⟩
  · rintro ⟨s,l⟩
    exact l.trans_le (su.sum_le_tsum _ (fun x _ => nn x))

omit [Fintype X] in
lemma failure_limit {α : ℝ} (hw : ∀ x, 0 ≤ w x) (hs : HasSum w 1)
    {Y : Type} [MeasurableSpace Y] (μ : Measure Y) {K : ℕ} (f : Y → Fin K → X → Bool)
    (c : X → Bool) {r : ℝ≥0∞}
    (a : ∀ F, μ {y | ∀ i, α < partialError w c (f y i) F} ≤ r) :
    μ {y | ∀ i, α < discreteError w c (f y i)} ≤ r := by
  classical
  have : Countable ↥(Function.support w) := hs.summable.countable_support.to_subtype
  let B := fun s : Finset ↥(Function.support w) =>
    {y | ∀ i, α < partialError w c (f y i) (s.image Subtype.val)}
  have m : Monotone B := fun _ _ e _ h i =>
    (h i).trans_le (partial_mono hw _ _ (image_mono _ e))
  have eq : {y | ∀ i, α < discreteError w c (f y i)} = ⋃ s, B s := by
    ext y
    simp only [Set.mem_ofPred,Set.mem_iUnion,bad_iff (α := α) hw hs]
    constructor
    · intro u
      choose s h using u
      exact ⟨univ.biUnion s,fun i => (h i).trans_le (partial_mono hw _ _
        (image_mono _ (subset_biUnion_of_mem s (mem_univ i))))⟩
    · rintro ⟨s,h⟩ i
      exact ⟨s,h i⟩
  rw [eq]
  exact le_of_tendsto (tendsto_measure_iUnion_atTop m) (Eventually.of_forall fun _ => a _)


lemma failure_probability {β : ℝ} (hb : 0 ≤ β) (hb1 : β ≤ 1) {a b : ℝ≥0∞} (h : ENNReal.ofReal (1-β) ≤ a) (e : a + b = 1) :
    b ≤ ENNReal.ofReal β := by
  apply ENNReal.le_of_add_le_add_left (a := ENNReal.ofReal (1-β)) ENNReal.ofReal_ne_top
  rw [← ENNReal.ofReal_add (by linarith : 0 ≤ 1-β) hb,sub_add_cancel,
    ENNReal.ofReal_one,← e]
  exact add_le_add_left h _

omit [Fintype X] in
/-- The prior mass used in the proper optimum also works for every
countably supported law, with no change in accuracy or mass. -/
theorem countable_prior {α δ : ℝ} (hd : 0 ≤ δ) (hd1 : δ ≤ 1) {μ : Measure ↥H}
    (l : IsFracCover C H α δ μ) (hw : ∀ x, 0 ≤ w x) (hs : HasSum w 1)
    (c : X → Bool) (hc : c ∈ C) :
    ENNReal.ofReal δ ≤ μ {h | discreteError w c h.val ≤ α} := by
  have := l.1
  let S := {h : ↥H | discreteError w c h.val ≤ α}
  have miss : μ Sᶜ ≤ ENNReal.ofReal (1-δ) := by
    have e : Sᶜ = {h : ↥H | ∀ _i : Fin 1, α < discreteError w c h.val} := by
      ext h; simp [S]
    rw [e]
    apply failure_limit (α := α) hw hs μ (K := 1) (fun h _ => h.val) c
    intro F
    obtain ⟨D,_,_,le⟩ := dominated_law hw hs F
    have a := l.2 c hc D
    have b : μ (errorBall H D c α)ᶜ ≤ ENNReal.ofReal (1-δ) :=
      failure_probability (a := μ (errorBall H D c α)) (by linarith) (by linarith) (by simpa using a)
        ((measure_add_measure_compl (measurableSet_errorBall _ _ _ _)).trans measure_univ)
    refine (measure_mono ?_).trans b
    intro h hh u
    exact ((hh 0).trans_le (le _ _)).not_ge u
  apply ENNReal.le_of_add_le_add_right (a := ENNReal.ofReal (1-δ)) ENNReal.ofReal_ne_top
  rw [← ENNReal.ofReal_add hd (by linarith),add_sub_cancel,ENNReal.ofReal_one]
  calc
    (1:ℝ≥0∞) = μ (S ∪ Sᶜ) := by simp
    _ ≤ μ S + μ Sᶜ := measure_union_le _ _
    _ ≤ _ := add_le_add_right miss _

omit [Fintype X] in
theorem countable_list_at {α β : ℝ} (hb : 0 ≤ β) (hb1 : β ≤ 1)
    {K : ℕ} {ν : Measure (Fin K → ↥H)} (l : ListAt C H K α β ν)
    (hw : ∀ x, 0 ≤ w x) (hs : HasSum w 1) (c : X → Bool) (hc : c ∈ C) :
    ν {L | ∀ i, α < discreteError w c (L i).val} ≤ ENNReal.ofReal β := by
  have := l.2.1
  apply failure_limit (α := α) hw hs ν (fun L i => (L i).val) c
  intro F
  obtain ⟨D,_,_,le⟩ := dominated_law hw hs F
  let S := ⋃ i, (fun L : Fin K → ↥H => L i) ⁻¹' errorBall H D c α
  have m : MeasurableSet S := MeasurableSet.iUnion fun i =>
    (measurable_pi_apply i) (measurableSet_errorBall _ _ _ _)
  have b : ν Sᶜ ≤ ENNReal.ofReal β := failure_probability hb hb1 (l.2.2 c hc D)
    ((measure_add_measure_compl m).trans measure_univ)
  refine (measure_mono ?_).trans b
  intro L h a
  obtain ⟨i,u⟩ := Set.mem_iUnion.mp a
  exact ((h i).trans_le (le _ _)).not_ge u

omit [Fintype X] in
lemma learner_failure {α β : ℝ} (hb : 0 ≤ β) (hb1 : β ≤ 1)
    [MeasurableSpace X] [DiscreteMeasurableSpace X]
    {n : ℕ} {ε : ℝ} {A : (Fin n → X × Bool) → Measure ↥H} (l : PACAt C H n ε α β A)
    (c : X → Bool) (hc : c ∈ C) (D : FinDist X) :
    (∑ f : Fin n → D.supp, ENNReal.ofReal (∏ i, D.weight (f i).val) *
      A (fun i => ((f i).val,c (f i).val)) (errorBall H D c α)ᶜ) ≤ ENNReal.ofReal β := by
  let B := errorBall H D c α
  have a := l.2 _ hc D
  rw [lintegral_sampleMeasure_of_measurableSingleton] at a
  apply failure_probability hb hb1 a
  rw [← sum_add_distrib]
  calc
    _ = ∑ f : Fin n → D.supp, ENNReal.ofReal (∏ i, D.weight (f i).val) := by
      refine sum_congr rfl fun f _ => ?_
      have := l.1.1 (fun i => ((f i).val,c (f i).val))
      rw [← mul_add,measure_add_measure_compl (measurableSet_errorBall _ _ _ _),measure_univ,mul_one]
    _ = 1 := by rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => prod_weight_nonneg _ _),
      sum_prod_weight,ENNReal.ofReal_one]

omit [Fintype X] in
/-- Countable support, exact i.i.d. product weights, and the original
hypothesis law. Every finite partial sum of the failure probability is
dominated by one finite-support experiment. -/
theorem countable_learner_at {α β : ℝ} (hb : 0 ≤ β) (hb1 : β ≤ 1)
    [MeasurableSpace X] [DiscreteMeasurableSpace X]
    {n : ℕ} {ε : ℝ} {A : (Fin n → X × Bool) → Measure ↥H} (l : PACAt C H n ε α β A)
    (hw : ∀ x, 0 ≤ w x) (hs : HasSum w 1) (c : X → Bool) (hc : c ∈ C) :
    (∑' s : Fin n → ↥(Function.support w), ENNReal.ofReal (∏ i, w (s i).val) *
      A (fun i => ((s i).val,c (s i).val)) (failed α w c H)) ≤ ENNReal.ofReal β := by
  classical
  have : Countable ↥(Function.support w) := hs.summable.countable_support.to_subtype
  let J := Fin n → ↥(Function.support w)
  let μ : Measure ↥H := Measure.sum fun s : J => ENNReal.ofReal (∏ i, w (s i).val) •
    A (fun i => ((s i).val,c (s i).val))
  have eq (S) : μ S = ∑' s : J, ENNReal.ofReal (∏ i, w (s i).val) *
      A (fun i => ((s i).val,c (s i).val)) S := by
    unfold μ
    rw [Measure.sum_apply_of_countable]
    simp
  rw [← eq,show failed α w c H = {y : ↥H | ∀ _i : Fin 1, α < discreteError w c y.val} by
    ext; simp [failed]]
  apply failure_limit (α := α) hw hs μ (fun y _ => y.val) c
  intro F
  rw [eq,tsum_eq_iSup_sum]
  refine iSup_le fun S => ?_
  let T := F ∪ S.biUnion (fun s => univ.image fun i => (s i).val)
  obtain ⟨D,sub,le,ball⟩ := dominated_law hw hs T
  have inc (s) (a : s ∈ S) (i) : (s i).val ∈ T := mem_union_right _
    (mem_biUnion.mpr ⟨s,a,mem_image_of_mem _ (mem_univ i)⟩)
  let g : ↥S → Fin n → D.supp := fun s i => ⟨(s.val i).val,sub (inc _ s.property i)⟩
  have inj : Function.Injective g := fun _ _ e =>
    Subtype.ext (funext fun i => Subtype.ext (congrArg (fun r : ↥D.supp => r.val) (congrFun e i)))
  rw [← sum_attach]
  refine le_trans ?_ (learner_failure hb hb1 l c hc D)
  refine sum_le_sum_of_injOn g inj.injOn (subset_univ _) ?_ (by intros; exact zero_le)
  intro s _
  apply mul_le_mul' (ENNReal.ofReal_le_ofReal (prod_le_prod₀ (fun _ _ => hw _)
    (fun i _ => le _ (inc _ s.property i)))) (measure_mono ?_)
  intro y h
  exact ((h 0).trans_le ((partial_mono hw c y.val (show F ⊆ T from subset_union_left)).trans
    (ball c y.val))).not_ge


omit [Fintype X] in
theorem countable_list {K : ℕ} {ν : Measure (Fin K → ↥H)} (l : ListCover C H K ν)
    (hw : ∀ x, 0 ≤ w x) (hs : HasSum w 1) (c : X → Bool) (hc : c ∈ C) :
    ν {L | ∀ i, 1/4 < discreteError w c (L i).val} ≤ ENNReal.ofReal (1/4) :=
  countable_list_at (α := 1/4) (β := 1/4) (by norm_num) (by norm_num)
    (by simpa only [ListAt,ListCover,show (1:ℝ)-1/4 = 3/4 by norm_num] using l) hw hs c hc

omit [Fintype X] in
theorem countable_learner [MeasurableSpace X] [DiscreteMeasurableSpace X]
    {n : ℕ} {ε : ℝ} {A : (Fin n → X × Bool) → Measure ↥H} (l : Learns C H n ε A)
    (hw : ∀ x, 0 ≤ w x) (hs : HasSum w 1) (c : X → Bool) (hc : c ∈ C) :
    (∑' s : Fin n → ↥(Function.support w), ENNReal.ofReal (∏ i, w (s i).val) *
      A (fun i => ((s i).val,c (s i).val)) (failed (1/4) w c H)) ≤ ENNReal.ofReal (1/4) :=
  countable_learner_at (α := 1/4) (β := 1/4) (ε := ε) (by norm_num) (by norm_num)
    (by simpa only [PACAt,Learns,show (1:ℝ)-1/4 = 3/4 by norm_num] using l) hw hs c hc

omit [Fintype X] in
theorem restriction_weight_removal (C : Set (X → Bool)) (F : Finset X)
    (m : ℕ) (hm : 4 ≤ m) (hn : 16*m ≤ F.card)
    (bad : ¬ Guarantee ((fun c : X → Bool => fun x : ↥F => c x.val) '' C)
      m (exp (-(m:ℝ)*log 2/2))) :
    ∃ G c, HallWitness C (2*m) G c ∧ G.biUnion id = F ∧
      G.card = ⌈4*(F.card:ℝ)*exp (m*log 2/2)⌉₊ := by
  obtain ⟨J,c,hw,hu,hj⟩ := exact_weight_removal m hm (by simpa using hn) bad
  obtain ⟨G,d,hg,e,u⟩ := lift_witness F hw
  exact ⟨G,d,hg,u hu,by rw [e,hj,Fintype.card_coe]⟩

omit [Fintype X] in
theorem proper_cover_finite {α δ : ℝ} {μ : Measure ↥C}
    (hc : IsFracCover C C α δ μ) (ha : α < 1/2) (hd : 0 < δ) (hd1 : δ ≤ 1) :
    C.Finite := hc.finite ha hd hd1

omit [Fintype X] in
theorem capped_equivalence {B : ℝ} (hc : C.Nonempty) :
    (HallLE C B → CappedHallLE C B) ∧ (CappedHallLE C B → HallLE C (790528*B)) := by
  classical
  refine ⟨fun h => ⟨h.1,h.2.1,fun r F c hw _ => h.2.2 r F c hw⟩,fun h => ?_⟩
  by_cases ht : C.Nontrivial
  · exact capped_hall_bound ht h
  obtain ⟨c,hc⟩ := hc
  have eq : C = {c} := Set.eq_singleton_iff_unique_mem.mpr
    ⟨hc,fun d hd => Classical.byContradiction fun e => ht ⟨d,hd,c,hc,e⟩⟩
  subst C
  have p : OneWay {c} 0 := by
    refine ⟨1,by decide,fun _ _ => ⟨0,by decide⟩,fun _ _ => c,?_⟩
    rintro ⟨d,hd⟩ x
    obtain rfl : d = c := hd
    norm_num
  exact (one_way_hall p).mono (by push_cast; linarith [h.1])

theorem moment_rates (q : ℕ) [Fact q.Prime] (hq : 3 ≤ q)
    {ε : ℝ} (he : 0 < ε) (he1 : ε ≤ 1) :
    let U := Lines (ZMod q)
    CDexact U 3 ∧ HallLE U (6144 * log q) ∧
    (∀ B, HallLE U B → log q ≤ 8*B) ∧
    (∃ (l : ListExists U Set.univ) (i : Learnable U Set.univ ε) (b : ℕ),
      PRDim l ≤ 128000 * (6144 * log q) ∧ samples i * ε ≤ 12800 * (6144 * log q) ∧
      PublicCoin U b ∧ (b:ℝ) ≤ 386 * (6144 * log q)) ∧
    (∀ l : ListExists U Set.univ, log q ≤ 8192*PRDim l) ∧
    (∀ i : Learnable U Set.univ ε, log q ≤ 8192*(samples i * ε)) ∧
    (∀ b, PublicCoin U b → log q ≤ 16384*b) := by
  classical
  intro U
  have ht : U.Nontrivial := by
    let l : Triple (ZMod q) := 0
    let m : Triple (ZMod q) := (0,1,0)
    refine ⟨line l,⟨l,rfl⟩,line m,⟨m,rfl⟩,fun e => ?_⟩
    have := congrFun e 0
    simp [l,m,line,point] at this
  have lp : 0 < log 2 := log_pos (by norm_num)
  have qp : (1:ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have ql := log_pos qp
  have lower (B) (hb : HallLE U B) : log q ≤ 8*B := by
    let k := ⌊log q / (4 * log 2)⌋₊
    have a : log q < (k+1:ℝ)*(4*log 2) :=
      (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
    have b := hb.2.1 ht
    have u : log q ≤ 4*((k:ℝ)+1) := by nlinarith [Real.log_two_lt_d9,Nat.cast_nonneg (α := ℝ) k]
    by_cases hk : 2 ≤ k
    · have r : 2^(4*k) ≤ q := by
        have g : (k:ℝ) * (4*log 2) ≤ log q :=
          (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
        have a' : (2:ℝ)^(4*k) ≤ q := by
          rw [← log_le_log_iff (by positivity) (by linarith),log_pow]
          push_cast; linarith
        exact_mod_cast a'
      obtain ⟨F,c,hw,_⟩ := moment_hall_witness q k hk r
      have l := hb.2.2 _ F c hw
      push_cast at l; linarith
    · linarith [show (k:ℝ) ≤ 1 by exact_mod_cast (show k ≤ 1 by omega)]
  have l0 := enumeration (line (K := ZMod q)) (Set.subset_univ _)
  let l : ListExists U Set.univ := ⟨_,l0⟩
  have j : listSize l ≤ Fintype.card (Triple (ZMod q)) := Nat.find_min' l l0
  obtain ⟨_,hl⟩ := listSize_spec l
  have t : (listSize l:ℝ) ≤ (q:ℝ)^3 := by
    exact_mod_cast (show listSize l ≤ q^3 by simpa [Triple,ZMod.card,pow_succ,mul_assoc] using j)
  have a := log_le_log (Nat.cast_pos.mpr hl.1) t
  rw [log_pow] at a
  push_cast at a
  have pl : PRDim l ≤ 6*log q := by
    rw [PRDim,div_le_iff₀ lp]; nlinarith [Real.log_two_gt_d9]
  have upper := (hall_le_dimension l ht).mono (show 1024*PRDim l ≤ 6144 * log q by linarith)
  obtain ⟨ex,rl,ri,rb⟩ := hall_equivalence ht.nonempty upper he he1
  exact ⟨moment_cd_three q hq,upper,lower,ex,fun a => by linarith [lower _ (rl a)],
    fun a => by linarith [lower _ (ri a)],fun b h => by linarith [lower _ (rb b h)]⟩

end CountableLaws

section Accuracy
omit [Fintype X] [DecidableEq X] in
theorem list_prior_at {α β : ℝ} {C H : Set (X → Bool)} {K : ℕ} {ν : Measure (Fin K → ↥H)}
    (hl : ListAt C H K α β ν) :
    ∃ μ, IsFracCover C H α ((1-β)/K) μ := by
  have := hl.2.1
  have hk : (K : ℝ≥0∞) ≠ 0 := by exact_mod_cast hl.1.ne'
  let μ : Measure ↥H := Measure.sum fun i : Fin K => ν.map (fun L : Fin K → ↥H => L i)
  have he (E : Set ↥H) (hm : MeasurableSet E) :
      μ E = ∑ i : Fin K, ν ((fun L : Fin K → ↥H => L i) ⁻¹' E) := by
    unfold μ
    rw [Measure.sum_apply _ hm,tsum_fintype]
    exact sum_congr rfl fun i _ => Measure.map_apply (measurable_pi_apply i) hm
  refine ⟨(K:ℝ≥0∞)⁻¹ • μ,⟨?_⟩,fun c hc D => ?_⟩
  · rw [smul_apply,he _ MeasurableSet.univ]
    simp [ENNReal.inv_mul_cancel hk (ENNReal.natCast_ne_top K)]
  · rw [smul_apply,smul_eq_mul,he _ (measurableSet_errorBall _ _ _ _),
      ENNReal.ofReal_div_of_pos (by exact_mod_cast hl.1), ENNReal.ofReal_natCast,
      div_eq_mul_inv,mul_comm]
    apply mul_le_mul_right
    have hu := measure_iUnion_le (μ := ν) (fun i : Fin K => (fun L : Fin K → ↥H => L i) ⁻¹' errorBall H D c α)
    rw [tsum_fintype] at hu
    exact (hl.2.2 c hc D).trans hu


omit [Fintype X] [DecidableEq X] in
theorem prior_list_at {α β : ℝ} (hb : 0 < β) {C H : Set (X → Bool)} {δ : ℝ} {μ : Measure ↥H}
    (hc : IsFracCover C H α δ μ) {K : ℕ} (hk : 0 < K) (hn : -log β ≤ K * δ) :
    ListAt C H K α β (Measure.pi (fun _ : Fin K => μ)) := by
  have := hc.1
  let ν := Measure.pi (fun _ : Fin K => μ)
  refine ⟨hk,inferInstance,fun c h D => ?_⟩
  let E := errorBall H D c α
  have hm : MeasurableSet E := measurableSet_errorBall _ _ _ _
  let U := ⋃ i : Fin K, (fun L : Fin K → ↥H => L i) ⁻¹' E
  have hu : MeasurableSet U := MeasurableSet.iUnion fun i => (measurable_pi_apply i) hm
  have eq : ν Uᶜ = (μ Eᶜ)^K := by
    have e : Uᶜ = Set.pi Set.univ (fun _ : Fin K => Eᶜ) := by ext L; simp [U,Set.mem_pi]
    rw [e]
    simp [ν]
  have low : δ ≤ (μ E).toReal := (ENNReal.ofReal_le_iff_le_toReal
    (measure_ne_top μ E)).mp (hc.2 c h D)
  have step : (μ Eᶜ).toReal ≤ exp (-δ) := by
    rw [prob_compl_eq_one_sub hm,ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,ENNReal.toReal_one]
    linarith [Real.add_one_le_exp (-δ)]
  have miss : (ν Uᶜ).toReal ≤ β := by
    rw [eq, ENNReal.toReal_pow]
    refine (pow_le_pow_left₀ ENNReal.toReal_nonneg step K).trans ?_
    rw [← Real.exp_natCast_mul,show β = exp (log β) from (exp_log hb).symm]
    exact exp_le_exp.mpr (by linarith)
  rw [prob_compl_eq_one_sub hu,ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,ENNReal.toReal_one] at miss
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top ν U)).mpr (by linarith)

omit [Fintype X] in
lemma disagreement_at {α : ℝ} (ha : α < 1/2) {C H : Set (X → Bool)} {μ : Measure ↥H} {δ : ℝ}
    (hc : IsFracCover C H α δ μ) {c d : X → Bool} (h : c ∈ C) (k : d ∈ C)
    (x : X) (hx : c x ≠ d x) : δ ≤ 1/2 := by
  have := hc.1
  let E := fun g => errorBall H (FinDist.dirac x) g α
  have he (g) : g ∈ C → δ ≤ (μ (E g)).toReal := fun hg =>
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).mp (hc.2 g hg _)
  have hd : Disjoint (E c) (E d) := by
    rw [Set.disjoint_left]
    intro a ac ad
    simp only [E,errorBall,Set.mem_ofPred_eq,trueErr_dirac] at ac ad
    split_ifs at ac ad <;> grind
  have a : (μ (E c ∪ E d)).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := μ) (s := E c ∪ E d))
  rw [measure_union hd (measurableSet_errorBall _ _ _ _), ENNReal.toReal_add
    (measure_ne_top _ _) (measure_ne_top _ _)] at a
  linarith [he c h,he d k]


def voteUpdate (t : ℝ) (u : X → ℝ) (h : X → Bool) (x : X) := u x + t * vote (h x)

omit [Fintype X] in
lemma vote_improves {α : ℝ} (ha : 0 < α) (ha1 : α < 1/2)
    (s : Finset X) (c h : X → Bool) (u : X → ℝ) (hs : s.Nonempty)
    (acc : trueErr (tilt s c u hs) c h ≤ α) :
    potential s c (voteUpdate (1/2-α) u h) ≤ (1-(1/2-α)^2)*potential s c u := by
  let t := 1/2-α
  have p : 0 < potential s c u := sum_pos (fun _ _ => exp_pos _) hs
  have a := mul_le_mul_of_nonneg_left acc p.le
  unfold trueErr at a
  simp only [tilt,mul_sum] at a
  have e : (∑ x ∈ s, potential s c u * ((if x ∈ s then odds u x (c x) /
      potential s c u else 0) * if h x ≠ c x then 1 else 0)) =
      ∑ x ∈ s, odds u x (c x) * if h x ≠ c x then 1 else 0 := by
    refine sum_congr rfl fun x hx => ?_
    rw [ite_eq_left hx, ← mul_assoc, mul_div_cancel₀ _ p.ne']
  rw [e] at a
  have t0 : 0 ≤ t := by unfold t; linarith
  calc
    _ ≤ (1-t+t^2)*potential s c u + 2*t *
        ∑ x ∈ s, odds u x (c x) * if h x ≠ c x then 1 else 0 := by
      unfold potential
      rw [mul_sum,mul_sum,← sum_add_distrib]
      refine sum_le_sum fun x _ => ?_
      have z (y : ℝ) (hy : |y| ≤ 1) : exp y ≤ 1+y+y^2 := by
        simpa using exp_vote (p := 1) (by simp) hy
      have l := z t (by rw [abs_of_nonneg t0]; unfold t; linarith)
      have r := z (-t) (by rw [abs_neg,abs_of_nonneg t0]; unfold t; linarith)
      change odds (voteUpdate t u h) x (c x) ≤ _
      cases f : c x <;> cases g : h x <;>
        simp [voteUpdate,odds,vote,g,exp_add] <;>
        linarith [mul_le_mul_of_nonneg_left l (exp_pos (u x)).le,
          mul_le_mul_of_nonneg_left l (exp_pos (-u x)).le,
          mul_le_mul_of_nonneg_left r (exp_pos (u x)).le,
          mul_le_mul_of_nonneg_left r (exp_pos (-u x)).le]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left a t0
      unfold t at *
      linarith

omit [Fintype X] in
lemma boost_at {α : ℝ} (ha : 0 < α) (ha1 : α < 1/2) {C H : Set (X → Bool)} {μ : Measure ↥H} {δ : ℝ}
    (hc : IsFracCover C H α δ μ) (hd : 0 ≤ δ)
    {F : Finset (Finset X)} {c : Finset X → X → Bool} {r : ℕ}
    (hw : HallWitness C r F c) (k : ℕ) :
    ∃ (G : Finset (Finset X)) (u : X → ℝ), G ⊆ F ∧ δ^k * F.card ≤ (G.card : ℝ) ∧
      ∀ s ∈ G, potential s (c s) u ≤ (1-(1/2-α)^2)^k * r := by
  classical
  induction k with
  | zero =>
    refine ⟨F,fun _ => 0,Subset.rfl,by simp,fun s hs => ?_⟩
    simp [potential,odds,(hw.2.2.1 s hs).1]
  | succ k ih =>
    obtain ⟨G,u,hg,hsize,hpot⟩ := ih
    have := hc.1
    have : Nonempty ↥H := MeasureTheory.nonempty_of_isProbabilityMeasure μ
    let D (s : Finset X) := if e : s.Nonempty then tilt s (c s) u e
      else FinDist.dirac (Classical.choose (show ∃ x : X, True by
        obtain ⟨t,ht⟩ := hw.2.1
        obtain ⟨x,_⟩ := card_pos.mp ((hw.2.2.1 t ht).1.symm ▸ hw.1 : 0 < t.card)
        exact ⟨x,trivial⟩))
    obtain ⟨h,J,hj,hcard,hfit⟩ := common_outcome μ G
      (fun s => errorBall H (D s) (c s) α) (fun _ => measurableSet_errorBall _ _ _ _)
      (δ := δ) (fun s hs => hc.2 _ (hw.2.2.1 s (hg hs)).2 _)
    refine ⟨J, voteUpdate (1/2-α) u h.val, hj.trans hg, ?_, fun s hs => ?_⟩
    · rw [pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left hsize hd).trans hcard
    · have hne : s.Nonempty := card_pos.mp (by rw [(hw.2.2.1 s (hg (hj hs))).1]; exact hw.1)
      have a : trueErr (D s) (c s) h.val ≤ α := hfit s hs
      simp only [D,dite_eq_left hne] at a
      rw [pow_succ',mul_assoc]
      exact (vote_improves ha ha1 s _ _ _ hne a).trans (mul_le_mul_of_nonneg_left (hpot s (hj hs)) (by nlinarith))

omit [Fintype X] in
theorem hall_cover_at {α : ℝ} (ha : 0 < α) (ha1 : α < 1/2)
    {t : ℕ} (ht : (1-(1/2-α)^2)^t ≤ 1/64) {C H : Set (X → Bool)} {μ : Measure ↥H} {δ : ℝ}
    (hc : IsFracCover C H α δ μ) (hd : 0 < δ)
    {F : Finset (Finset X)} {c : Finset X → X → Bool} {r : ℕ}
    (hw : HallWitness C r F c) : (r:ℝ) ≤ 16 * t * (-log δ) := by
  obtain ⟨G,u,hg,hsize,hpot⟩ := boost_at ha ha1 hc hd.le hw t
  have hn : ∀ x b, 0 ≤ logistic u x b := fun x b => by unfold logistic odds; positivity
  have h : exp (-((1-(1/2-α)^2)^t * r)) * δ^t * F.card ≤ exp (-(r:ℝ) * log 2 / 8) * F.card := by
    rw [mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left hsize (exp_pos _).le) ?_
    have hb := average_hits (logistic u) (logistic_sum u) hn F c hw.2.2.2
    refine le_trans ?_ hb
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    exact (sum_le_sum (s := G) fun s hs =>
      (exp_le_exp.mpr (neg_le_neg (hpot s hs))).trans (logistic_lower u s (c s))).trans
      (sum_le_sum_of_subset_of_nonneg hg (fun s _ _ => prod_nonneg fun _ _ => hn _ _))
  have a := le_of_mul_le_mul_right h (Nat.cast_pos.mpr (card_pos.mpr hw.2.1))
  have b := Real.log_le_log (by positivity) a
  rw [log_mul (exp_pos _).ne' (by positivity),log_pow,log_exp,log_exp] at b
  linarith [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) r),
    mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) r)]


def majority {t : ℕ} (u : Fin t → Bool) : Bool := decide (0 ≤ ∑ j, vote (u j))

lemma majority_error {N : ℕ} (t : ℕ) (u : Fin N → Bool) (a : Bool)
    (h : (∑ j, if u j ≠ a then (1:ℝ) else 0) ≤ N/3) :
    (∑ s : Fin t → Fin N, if majority (u ∘ s) ≠ a then (1:ℝ) else 0) ≤
      (N:ℝ)^t * (17/18)^t := by
  let f := fun j => exp (-(vote a)*log (4/3)*vote (u j))
  have b : ∑ j, f j ≤ N*(17/18:ℝ) := by
    have d (j) : f j = 3/4 + 7/12 * if u j ≠ a then 1 else 0 := by
      cases a <;> cases e : u j <;> norm_num [f,vote,e,exp_neg,exp_log]
    simp_rw [d]
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum]
    linarith
  calc
    _ ≤ ∑ s : Fin t → Fin N, ∏ j, f (s j) := by
      refine sum_le_sum fun s _ => ?_
      unfold f
      rw [← exp_sum,← mul_sum]
      split_ifs with e
      · apply one_le_exp
        have l := log_pos (by norm_num : (1:ℝ) < 4/3)
        simp only [majority,Function.comp_apply,ne_eq] at e
        cases a <;> simp [vote] at e ⊢
        · exact mul_nonneg l.le (of_decide_eq_true e)
        · exact mul_nonpos_of_nonneg_of_nonpos l.le (le_of_not_ge (of_decide_eq_false e))
      · exact (exp_pos _).le
    _ ≤ _ := by
      rw [← Fintype.prod_sum (fun _ : Fin t => f),prod_const,card_univ,Fintype.card_fin,← mul_pow]
      exact pow_le_pow_left₀ (sum_nonneg fun _ _ => (exp_pos _).le) b t

omit [Fintype X] [DecidableEq X] in
lemma repeated_partition {C : Set (X → Bool)} {b N n t : ℕ}
    (E : Fin N → ↥C → Fin (2^b)) (D : Fin N → Fin (2^b) → X → Bool)
    (err : ∀ c : ↥C, ∀ x, (∑ j, if D j (E j c) x ≠ c.val x then (1:ℝ) else 0) ≤ N/3)
    {r α : ℝ} (hr : 0 < r) (ht : (17/18:ℝ)^t ≤ α/4)
    (c : ↥C) (x : Fin n → X) :
    (N:ℝ)^t * exp (-r*(n*α/4)) ≤
      ∑ z : (Fin t → Fin N) × (Fin t → Fin (2^b)), (1:ℝ) * exp (-r *
        empErrCount (fun i => (x i,c.val (x i)))
          (fun y => majority (fun j => D (z.1 j) (z.2 j) y))) := by
  classical
  let g := fun (s : Fin t → Fin N) (y : X) => majority (fun j => D (s j) (E (s j) c) y)
  let a := fun s => (empErrCount (fun i => (x i,c.val (x i))) (g s) : ℝ)
  let z := n*α/4
  have bnd : ∑ s, a s ≤ N^t*z := by
    have e (s) : a s = ∑ i, if g s (x i) ≠ c.val (x i) then (1:ℝ) else 0 := by
      unfold a empErrCount
      rw [card_eq_sum_ones,Nat.cast_sum,sum_filter]; simp
    simp_rw [e]
    rw [sum_comm]
    calc
      _ ≤ ∑ _i : Fin n, (N:ℝ)^t*(17/18)^t :=
        sum_le_sum fun i _ => majority_error t (fun j => D j (E j c) (x i)) _ (err c (x i))
      _ ≤ _ := by
        rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
        unfold z
        linarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ (n:ℝ)*N^t by positivity)]
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ s, exp (-r*z) * ((-r*a s + r*z)+1) := by
      rw [← mul_sum,sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,sum_const,
        card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
      simp only [nsmul_eq_mul,Nat.cast_pow,mul_one]
      rw [mul_comm ((N:ℝ)^t)]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (exp_pos _).le
    _ ≤ _ := by
      refine sum_le_sum fun s _ => ?_
      have e := mul_le_mul_of_nonneg_left (add_one_le_exp (-r*a s + r*z)) (exp_pos (-r*z)).le
      rw [← exp_add,show -r*z+(-r*a s+r*z) = -r*a s by ring] at e
      refine e.trans ?_
      simp only [one_mul]
      exact single_le_sum (f := fun m : Fin t → Fin (2^b) => exp (-r *
        empErrCount (fun i => (x i,c.val (x i))) (fun y => majority (fun j => D (s j) (m j) y))))
        (fun _ _ => (exp_pos _).le) (mem_univ fun j => E (s j) c)


omit [Fintype X] in
theorem protocol_private [MeasurableSpace X] [DiscreteMeasurableSpace X]
    {C : Set (X → Bool)} {b t n : ℕ} (proto : OneWay C b) {ε α β : ℝ}
    (he : 0 < ε) (he1 : ε ≤ 1) (ha : 0 < α) (hb : 0 < β)
    (ht : (17/18:ℝ)^t ≤ α/4)
    (hn : (t*b:ℝ)*log 2 - log β ≤ n*ε*α/8) :
    ∃ A, PACAt C Set.univ n ε α β A := by
  classical
  obtain ⟨N,hN,E,D,err⟩ := proto
  let Ω := (Fin t → Fin N) × (Fin t → Fin (2^b))
  have : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  let : MeasurableSpace Ω := ⊤
  have : MeasurableSingletonClass Ω := ⟨fun _ => trivial⟩
  let f := fun (z : Ω) (y : X) => majority (fun j => D (z.1 j) (z.2 j) y)
  let r := ε/2
  have hr : 0 < r := by unfold r; positivity
  let δ := (N:ℝ)^t * exp (-r*(n*α/4))
  have hd : 0 < δ := by unfold δ; positivity
  refine weighted_accuracy hb f (fun _ => trivial) hr hd (by unfold r; linarith)
    (fun _ => 1) (by simp) (fun c h x => repeated_partition E D err hr ht ⟨c,h⟩ x) ?_
  have decay : ε/4 ≤ 1-exp (-r) := by
    have e := mul_le_mul_of_nonneg_right (add_one_le_exp r) (exp_pos (-r)).le
    rw [← exp_add,add_neg_cancel,exp_zero] at e
    unfold r at *
    nlinarith
  have u : (∑ _ : Ω, (1:ℝ)) / δ = exp ((t*b:ℝ)*log 2 + r*(n*α/4)) := by
    rw [exp_add,mul_assoc,Real.exp_natCast_mul,Real.exp_natCast_mul,exp_log (by norm_num)]
    simp [Ω,δ,exp_neg]
    field_simp
  rw [u,← exp_add,← le_log_iff_exp_le hb]
  have z := mul_le_mul_of_nonneg_left decay (show 0 ≤ (n:ℝ)*α by positivity)
  unfold r at *
  linarith


omit [Fintype X] in
lemma pac_prior [MeasurableSpace X] {C H : Set (X → Bool)} {n : ℕ} {ε α β : ℝ}
    {A : (Fin n → X × Bool) → Measure ↥H} (a : PACAt C H n ε α β A) (x : X) :
    ∃ μ, IsFracCover C H α ((1-β)*exp (-(n*ε))) μ := by
  have b : IsPureDPPACLearner C H n ε α β A := ⟨a.1.1,a.1.2.2,a.2⟩
  exact ⟨_,b.to_fracCover (fun _ => (x,false))⟩

omit [Fintype X] in
lemma accuracy_upper [MeasurableSpace X] [DiscreteMeasurableSpace X]
    {C : Set (X → Bool)} (ht : C.Nontrivial) {B ε α β : ℝ} (hb : HallLE C B)
    (he : 0 < ε) (he1 : ε ≤ 1) (ha : 0 < α) (hβ : 0 < β) (hβ1 : β < 1/2)
    {t : ℕ} (h : (17/18:ℝ)^t ≤ α/4) :
    let U := 8 * (386*t*log 2 - log β)/α + 1
    let V := -log β / (1-β)
    (∃ n A, PACAt C Set.univ n ε α β A ∧ n*ε ≤ U*B) ∧
    ∃ K ν, ListAt C Set.univ K α β ν ∧ log K ≤ (U + log (V+1))*B := by
  classical
  intro U V
  have hB := hb.2.1 ht
  obtain ⟨c,hc,d,hd,hcd⟩ := ht
  obtain ⟨x₀,_⟩ := Function.ne_iff.mp hcd
  have lp : 0 < log 2 := log_pos (by norm_num)
  have bn : log β < 0 := log_neg hβ (by linarith)
  have bp : 0 < 1-β := by linarith
  have vp : 0 < V := div_pos (by linarith) bp
  let k := ⌊B⌋₊+5
  let b := 64*k+2
  have hk : 6 ≤ k := Nat.add_le_add_right (Nat.le_floor (by simpa using hB : ((1:ℕ):ℝ) ≤ B)) 5
  have ub : (b:ℝ) ≤ 386*B := by unfold b k; push_cast; linarith [Nat.floor_le hb.1]
  let J := fun F : Finset X => insert x₀ F
  let cls := fun F => (fun c : X → Bool => fun x : ↥(J F) => c x.val) '' C
  have a (F) : OneWay (cls F) b := by
    have : Nonempty ↥(J F) := ⟨⟨x₀,mem_insert_self _ _⟩⟩
    obtain ⟨K,hK,ν,hν⟩ := finite_hall_lists (C := cls F) k hk (by
      rintro ⟨G,g,hw,_,_⟩
      have e := (hall_restrict hb (J F)).2.2 _ G g hw
      unfold k at e
      push_cast at e
      linarith [Nat.lt_floor_add_one B])
    exact list_one_way hν (by unfold b; rw [pow_add]; omega)
  let r := (t*b:ℝ)*log 2 - log β
  let n := ⌈8*r/(ε*α)⌉₊
  have rp : 0 < r := sub_pos.mpr (bn.trans_le (by positivity))
  have u : 8*r ≤ n*(ε*α) := (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  have hn : (t*b:ℝ)*log 2 - log β ≤ n*ε*α/8 := by unfold r at u; linarith
  obtain ⟨A,hA⟩ := accuracy_compact (C := C) he J (fun F => subset_insert _ _)
    (fun F => insert_nonempty _ _) (fun F => protocol_private (a F) he he1 ha hβ h hn)
  have size : (n:ℝ)*ε ≤ U*B := by
    have v : (n:ℝ) < 8*r/(ε*α)+1 := Nat.ceil_lt_add_one (by positivity)
    have z := (lt_div_iff₀ (by positivity : 0 < ε*α)).mp
      (show (n:ℝ)-1 < 8*r/(ε*α) by linarith)
    have w := mul_le_mul_of_nonneg_left ub (show 0 ≤ t*log 2 by positivity)
    unfold U
    apply le_of_mul_le_mul_right _ ha
    rw [mul_right_comm _ B α,add_mul,div_mul_cancel₀ _ ha.ne']
    unfold r at z
    linarith [mul_le_mul_of_nonneg_right (he1.trans hB) ha.le,
      mul_le_mul_of_nonpos_right hB bn.le]
  obtain ⟨μ,hμ⟩ := pac_prior hA x₀
  let K := ⌈V*exp (n*ε)⌉₊
  have kp : 0 < K := Nat.ceil_pos.mpr (by positivity)
  have le : -log β ≤ (K:ℝ)*((1-β)*exp (-(n*ε))) := by
    have v : V*exp (n*ε) ≤ K := Nat.le_ceil _
    rw [exp_neg,← mul_assoc,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
    unfold V at v
    rw [div_mul_eq_mul_div,div_le_iff₀ bp] at v
    exact v
  refine ⟨⟨n,A,hA,size⟩,K,_,prior_list_at hβ hμ kp le,?_⟩
  have e : (K:ℝ) ≤ (V+1)*exp (n*ε) := by
    have z : (K:ℝ) < V*exp (n*ε)+1 := Nat.ceil_lt_add_one (by positivity)
    linarith [one_le_exp (show 0 ≤ n*ε by positivity)]
  have l := log_le_log (Nat.cast_pos.mpr kp) e
  rw [log_mul (by positivity) (exp_pos _).ne',log_exp] at l
  linarith [mul_le_mul_of_nonneg_left hB (log_nonneg (show 1 ≤ V+1 by linarith))]


omit [Fintype X] in
lemma accuracy_lower {C H : Set (X → Bool)} (ht : C.Nontrivial)
    {α β : ℝ} (ha : 0 < α) (ha1 : α < 1/2) (hb : 0 < β) (hb1 : β < 1/2)
    {t : ℕ} (h : (1-(1/2-α)^2)^t ≤ 1/64)
    {x : ℝ} {μ : Measure ↥H} (hc : IsFracCover C H α ((1-β)*exp (-x)) μ) :
    HallLE C ((16*(t+1)*(1+(-log (1-β))/log (2*(1-β))) +
      1/log (2*(1-β)))*x) := by
  obtain ⟨c,hc',d,hd,hcd⟩ := ht
  obtain ⟨y,hy⟩ := Function.ne_iff.mp hcd
  have a := disagreement_at ha1 hc hc' hd y hy
  have bp : 0 < 1-β := by linarith
  have lp : 0 < log (2*(1-β)) := log_pos (by linarith)
  have ep : log (2*(1-β)) ≤ x := by
    rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos x)] at a
    exact (log_le_iff_le_exp (by positivity)).mpr (by linarith)
  have xp := lp.trans_le ep
  have v := log_neg bp (show 1-β < 1 by linarith)
  have u : 1 ≤ 1/log (2*(1-β))*x := by
    rw [div_mul_eq_mul_div,one_mul]; exact (one_le_div lp).mpr ep
  have w : x - log (1-β) ≤ (1+(-log (1-β))/log (2*(1-β)))*x := by
    rw [add_mul,one_mul,div_mul_eq_mul_div]
    exact sub_le_iff_le_add.mpr (by
      linarith [(le_div_iff₀ lp).mpr (mul_le_mul_of_nonneg_left ep (neg_nonneg.mpr v.le))])
  rw [add_mul]
  have z := mul_nonneg (show (0:ℝ) ≤ 16*(t+1) by positivity)
    (show 0 ≤ (1+(-log (1-β))/log (2*(1-β)))*x by linarith)
  refine ⟨by linarith,fun _ => by linarith,?_⟩
  intro r F c hw
  have e := hall_cover_at ha ha1 h hc (by positivity) hw
  rw [log_mul bp.ne' (exp_pos _).ne',log_exp] at e
  linarith [mul_le_mul_of_nonneg_left w (show (0:ℝ) ≤ 16*t by positivity)]

omit [Fintype X] in
lemma singleton_accuracy [MeasurableSpace X] (c : X → Bool) {ε α β : ℝ}
    (he : 0 < ε) (ha : 0 < α) (hb : 0 < β) :
    (∃ A, PACAt {c} Set.univ 0 ε α β A) ∧ ∃ ν, ListAt {c} Set.univ 1 α β ν := by
  let y : ↥(Set.univ : Set (X → Bool)) := ⟨c,trivial⟩
  have mem (D : FinDist X) : y ∈ errorBall Set.univ D c α := by
    change trueErr D c c ≤ α
    rw [trueErr_self]; exact ha.le
  have l : ENNReal.ofReal (1-β) ≤ 1 := ENNReal.ofReal_le_one.mpr (by linarith)
  refine ⟨⟨fun _ => Measure.dirac y,⟨fun _ => inferInstance,he.le,?_⟩,?_⟩,
    ⟨Measure.dirac (fun _ => y),by decide,inferInstance,?_⟩⟩
  · intro _ _ _ s _
    exact le_mul_of_one_le_left' ((ENNReal.one_le_ofReal).mpr (one_le_exp he.le))
  · intro d hd D
    obtain rfl : d = c := hd
    rw [lintegral_const,measure_univ,mul_one,Measure.dirac_apply' _
      (measurableSet_errorBall _ _ _ _),Set.indicator_of_mem (mem D)]
    exact l
  · intro d hd D
    obtain rfl : d = c := hd
    rw [Measure.dirac_apply' _ (MeasurableSet.iUnion fun i =>
      (measurable_pi_apply i) (measurableSet_errorBall _ _ _ _)),
      Set.indicator_of_mem (Set.mem_iUnion.mpr ⟨0,mem D⟩)]
    exact l


/-- The constants are selected before the class and privacy parameter.
The two converse directions hold for every feasible list and every learner. -/
theorem fixed_accuracy_equivalence (α β : ℝ) (ha : 0 < α) (ha1 : α < 1/2)
    (hb : 0 < β) (hb1 : β < 1/2) :
    ∃ U V : ℝ, 0 < U ∧ 0 < V ∧
    ∀ (Y : Type) [DecidableEq Y] [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
      (C : Set (Y → Bool)), C.Nonempty → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      (∀ B, HallLE C B →
        (∃ n A, PACAt C Set.univ n ε α β A ∧ n*ε ≤ U*B) ∧
        ∃ K ν, ListAt C Set.univ K α β ν ∧ log K ≤ U*B) ∧
      (∀ n A, PACAt C Set.univ n ε α β A → HallLE C (V*(n*ε))) ∧
      (∀ K ν, ListAt C Set.univ K α β ν → HallLE C (V*log K)) := by
  obtain ⟨t,ht⟩ := exists_pow_lt_of_lt_one (show 0 < α/4 by positivity)
    (show (17/18:ℝ) < 1 by norm_num)
  obtain ⟨s,hs⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < 1/64 by norm_num)
    (show 1-(1/2-α)^2 < 1 by nlinarith [sq_pos_of_pos (show 0 < 1/2-α by linarith)])
  let U := 8 * (386*t*log 2 - log β)/α + 1
  let L := -log β / (1-β)
  let V := 16*(s+1)*(1+(-log (1-β))/log (2*(1-β))) + 1/log (2*(1-β))
  have bn : log β < 0 := log_neg hb (by linarith)
  have bp : 0 < 1-β := by linarith
  have lp : 0 < L := div_pos (by linarith) bp
  have ln := log_nonneg (show 1 ≤ L+1 by linarith)
  have up : 0 < U := by
    have e : 0 < 386*t*log 2 - log β := sub_pos.mpr (bn.trans_le (by positivity))
    unfold U; positivity
  have vp : 0 < V := by
    have b := log_pos (show 1 < 2*(1-β) by linarith)
    have m := neg_pos.mpr (log_neg bp (by linarith))
    unfold V; positivity
  refine ⟨U+log (L+1),V,by linarith,vp,?_⟩
  intro Y _ _ _ C hc ε he he1
  by_cases nt : C.Nontrivial
  · have ne : Nonempty Y := by
      obtain ⟨_,_,_,_,h⟩ := nt
      obtain ⟨x,_⟩ := Function.ne_iff.mp h
      exact ⟨x⟩
    refine ⟨?_,?_,?_⟩
    · intro B hB
      obtain ⟨⟨n,A,a,u⟩,l⟩ := accuracy_upper nt hB he he1 ha hb hb1 ht.le
      exact ⟨⟨n,A,a,u.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right ln) hB.1)⟩,l⟩
    · intro n A a
      obtain ⟨μ,hμ⟩ := pac_prior a (Classical.choice ne)
      exact accuracy_lower nt ha ha1 hb hb1 hs.le hμ
    · intro K ν l
      obtain ⟨μ,hμ⟩ := list_prior_at l
      apply accuracy_lower (H := Set.univ) nt ha ha1 hb hb1 hs.le (μ := μ)
      rw [exp_neg,exp_log (Nat.cast_pos.mpr l.1),← div_eq_mul_inv]
      exact hμ
  · obtain ⟨c,hc⟩ := hc
    have eq : C = {c} := Set.eq_singleton_iff_unique_mem.mpr
      ⟨hc,fun d hd => Classical.byContradiction fun h => nt ⟨d,hd,c,hc,h⟩⟩
    subst C
    obtain ⟨⟨A,a⟩,ν,hν⟩ := singleton_accuracy c he ha hb
    have zero := (singleton_costs c he).1
    refine ⟨fun B b => ?_,fun n _ _ => zero.mono (by positivity),fun K _ l =>
      zero.mono (mul_nonneg vp.le (log_nonneg (by exact_mod_cast l.1)))⟩
    have h := mul_nonneg (show 0 ≤ U+log (L+1) by linarith) b.1
    exact ⟨⟨0,A,a,by simpa using h⟩,1,ν,hν,by simpa using h⟩


open Filter Topology
omit [Fintype X] [DecidableEq X] in
/-- The proper fractional cover number is attained for finite classes.
We take a limit over the ordered feasible positive masses. -/
theorem proper_optimum (C : Set (X → Bool)) [Fintype ↥C] (hc : C.Nonempty)
    {α : ℝ} (ha : 0 ≤ α) :
    ∃ M : ℝ, IsLeast {r : ℝ | 1 ≤ r ∧ ∃ μ, IsFracCover C C α (1/r) μ} M := by
  classical
  have : Nonempty ↥C := hc.to_subtype
  have : MeasurableSingletonClass ↥C := measurableSingletonClass_of_countable (Set.toFinite C).countable
  let S := {δ : ℝ | 0 < δ ∧ δ ≤ 1 ∧ ∃ μ, IsFracCover C C α δ μ}
  have ne : S.Nonempty := by
    let N := Fintype.card ↥C
    have hn : 0 < N := Fintype.card_pos
    let e := (Fintype.equivFin ↥C).symm
    let μ := uniformSeed N
    have : IsProbabilityMeasure μ := seed_prob _ hn
    have me := measurable_of_finite e
    refine ⟨1/N,by positivity,(div_le_one (by positivity)).mpr (by exact_mod_cast hn),
      μ.map e,⟨?_⟩,?_⟩
    · rw [Measure.map_apply me MeasurableSet.univ,Set.preimage_univ,measure_univ]
    intro c h D
    let j := e.symm ⟨c,h⟩
    have z : e j ∈ errorBall C D c α := by
      unfold j; rw [Equiv.apply_symm_apply]
      change trueErr D c c ≤ α
      rwa [trueErr_self]
    rw [Measure.map_apply me (measurableSet_errorBall _ _ _ _)]
    refine le_trans ?_ (measure_mono (Set.singleton_subset_iff.mpr (show j ∈ e ⁻¹' _ from z)))
    unfold μ uniformSeed
    rw [Measure.sum_apply _ (measurableSet_singleton _),tsum_fintype]
    simp [Measure.dirac_apply' _ (measurableSet_singleton _),Set.indicator]
  have bd : BddAbove S := ⟨1,fun _ h => h.2.1⟩
  let δ := sSup S
  have hd : 0 < δ := ne.choose_spec.1.trans_le (le_csSup bd ne.choose_spec)
  have he : δ ≤ 1 := csSup_le ne (fun _ h => h.2.1)
  have : Nonempty ↥S := ne.to_subtype
  let U := Ultrafilter.of (atTop : Filter ↥S)
  choose μ hm using fun d : ↥S => d.property.2.2
  let : TopologicalSpace ↥C := ⊥
  have : DiscreteTopology ↥C := ⟨rfl⟩
  obtain ⟨ν,hν,lim⟩ := clopen_limit (Y := ↥C) (by rw [borel_eq_top_of_discrete]; exact le_top)
    U μ (fun d => (hm d).1) (fun _ => id)
  have a : IsFracCover C C α δ ν := by
    refine ⟨hν,fun c h D => ?_⟩
    let B := errorBall C D c α
    apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top ν B)).mpr
    refine csSup_le ne fun r hr => (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top ν B)).mp ?_
    apply ge_of_tendsto (lim B (measurableSet_errorBall _ _ _ _) (isClopen_discrete _))
    apply Eventually.filter_mono (Ultrafilter.of_le _)
    filter_upwards [eventually_ge_atTop (⟨r,hr⟩ : ↥S)] with d hrd
    exact (ENNReal.ofReal_le_ofReal (show r ≤ d.val from hrd)).trans ((hm d).2 c h D)
  refine ⟨1/δ,⟨(one_le_div hd).mpr he,ν,by simpa using a⟩,?_⟩
  rintro r ⟨hr,ρ,hρ⟩
  have rp : 0 < r := by linarith
  have b : 1/r ≤ δ := le_csSup bd ⟨one_div_pos.mpr rp,(div_le_one rp).mpr hr,ρ,hρ⟩
  rw [div_le_iff₀ hd]
  linarith [(div_le_iff₀ rp).mp b]


omit [Fintype X] in
theorem effective_columns {C : Set (X → Bool)} [Fintype ↥C]
    {μ : Measure ↥C} {α δ : ℝ} (ha : 0 ≤ α) (ha' : α < 1/2) (hd : 0 < δ)
    (hd1 : δ ≤ 1) (hc : IsFracCover C C α δ μ) :
    ((Set.range (fun x => fun j : ↥C => j.val x)).ncard:ℝ) ≤
      exp (720 * (1/δ) / (1 - 2*α)^2) := by
  classical
  let f := fun x => fun j : ↥C => j.val x
  choose r hr using fun y : ↥(Set.range f) => y.property
  let F := univ.image r
  have eq : Set.range f = (F.image f : Set (↥C → Bool)) := by
    ext y
    constructor
    · intro h
      exact mem_image.mpr ⟨_,mem_image_of_mem r (mem_univ ⟨y,h⟩),hr _⟩
    · intro h
      obtain ⟨x,_,e⟩ := mem_image.mp h
      exact ⟨x,e⟩
  change ((Set.range f).ncard:ℝ) ≤ _
  rw [eq,Set.ncard_coe_finset]
  exact iterative_rounding ha ha' hd hd1 hc F

omit [Fintype X] in
theorem optimal_proper_floor (C : Finset (X → Bool)) (hcard : 1 < C.card)
    {α : ℝ} (ha : 0 < α) (ha' : α < 1/2) :
    let U := (C : Set (X → Bool))
    let L := log C.card
    ∃ M : ℝ, IsLeast {r : ℝ | 1 ≤ r ∧ ∃ μ, IsFracCover U U α (1/r) μ} M ∧
      ((Set.range (fun x => fun j : ↥U => j.val x)).ncard:ℝ) ≤
        exp (720 * M / (1-2*α)^2) ∧
      L ≤ floorFactor α * M * log M ∧
      log L - log (1 + log L) - (2 + |log (floorFactor α)|) ≤ log M := by
  classical
  intro U L
  obtain ⟨M,hM⟩ := proper_optimum U (show C.Nonempty from card_pos.mp (by omega)) ha.le
  obtain ⟨hm,μ,hμ⟩ := hM.1
  have hd : 0 < 1/M := one_div_pos.mpr (by linarith)
  have he : 1/M ≤ 1 := (div_le_one (by linarith)).mpr hm
  refine ⟨M,hM,?_,?_⟩
  · simpa only [one_div,inv_inv] using effective_columns ha.le ha' hd he hμ
  · simpa only [one_div,inv_inv] using sharpened_proper_floor C hcard hμ ha ha' hd he


/-- Pointwise public-coin error at most q. -/
def CoinAt (C : Set (X → Bool)) (b : ℕ) (q : ℝ) : Prop :=
  ∃ (Y : Type) (_ : MeasurableSpace Y) (μ : Measure Y) (_ : IsProbabilityMeasure μ)
    (E : Y → ↥C → Fin (2^b)) (D : Y → Fin (2^b) → X → Bool),
    ∀ c : ↥C, ∀ x, MeasurableSet {y | D y (E y c) x ≠ c.val x} ∧
      μ {y | D y (E y c) x ≠ c.val x} ≤ ENNReal.ofReal q

def tripleVote (i j k : Bool) : Bool := if i = j then i else k

lemma triple_miss {Y : Type} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    (f : Y → Bool) (a : Bool) {u q : ℝ} (hu : 0 ≤ u) (uq : u ≤ q) (hq : q < 1/2)
    (m : MeasurableSet {y | f y ≠ a}) (l : μ {y | f y ≠ a} ≤ ENNReal.ofReal u) :
    let S := {y : Y × Y × Y | tripleVote (f y.1) (f y.2.1) (f y.2.2) ≠ a}
    MeasurableSet S ∧ (μ.prod (μ.prod μ)) S ≤ ENNReal.ofReal (u * (3*q-2*q^2)) := by
  intro S
  let A := {y | f y ≠ a}
  let ν := μ.prod (μ.prod μ)
  have e : S = (A ×ˢ A ×ˢ Set.univ) ∪ (A ×ˢ Aᶜ ×ˢ A) ∪ (Aᶜ ×ˢ A ×ˢ A) := by
    ext ⟨i,j,k⟩
    cases a <;> cases b : f i <;> cases c : f j <;> cases d : f k <;>
      simp [S,A,tripleVote,b,c,d]
  rw [e]
  refine ⟨((m.prod (m.prod MeasurableSet.univ)).union (m.prod (m.compl.prod m))).union
    (m.compl.prod (m.prod m)),?_⟩
  let p := (μ A).toReal
  have pn : 0 ≤ p := ENNReal.toReal_nonneg
  have pu : p ≤ u := (ENNReal.toReal_mono ENNReal.ofReal_ne_top l).trans (ENNReal.toReal_ofReal hu).le
  have up : 0 ≤ 3*q-2*q^2 := by nlinarith
  refine (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (mul_nonneg hu up)).mpr ?_
  have step (B D : Set (Y × Y × Y)) : (ν (B ∪ D)).toReal ≤ (ν B).toReal + (ν D).toReal := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,measure_ne_top _ _⟩)
      (measure_union_le _ _)
  refine (step _ _).trans ((add_le_add_left (step _ _) _).trans ?_)
  have ac : (μ Aᶜ).toReal = 1-p := by
    rw [prob_compl_eq_one_sub m,ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
      ENNReal.toReal_one]
  simp only [ν,Measure.prod_prod,measure_univ,ENNReal.toReal_mul,ENNReal.toReal_one,ac]
  have z : 3*p-2*p^2 ≤ 3*q-2*q^2 := by nlinarith
  exact le_trans (le_of_eq (show p*(p*1)+p*((1-p)*p)+(1-p)*(p*p) = p*(3*p-2*p^2) by ring))
    ((mul_le_mul_of_nonneg_left z pn).trans (mul_le_mul_of_nonneg_right pu up))

omit [Fintype X] [DecidableEq X] in
lemma amplify_coin {C : Set (X → Bool)} {b : ℕ} {q : ℝ} (hq : 0 < q) (hq1 : q < 1/2)
    (p : CoinAt C b q) (n : ℕ) : CoinAt C (b*3^n) (q*(3*q-2*q^2)^n) := by
  have lo : 0 ≤ 3*q-2*q^2 := by nlinarith
  have hi : 3*q-2*q^2 ≤ 1 := by nlinarith
  induction n with
  | zero => simpa using p
  | succ n ih =>
    obtain ⟨Y,m,μ,hμ,E,D,err⟩ := ih
    let B := Fin (2^(b*3^n))
    let g : (B × B × B) ≃ Fin (2^(b*3^(n+1))) := Fintype.equivFinOfCardEq (by
      simp only [B,Fintype.card_prod,Fintype.card_fin,← pow_add]
      congr 1; ring)
    let enc := fun (y : Y × Y × Y) c => g (E y.1 c,E y.2.1 c,E y.2.2 c)
    let dec := fun (y : Y × Y × Y) j x =>
      tripleVote (D y.1 (g.symm j).1 x) (D y.2.1 (g.symm j).2.1 x) (D y.2.2 (g.symm j).2.2 x)
    refine ⟨_,_,μ.prod (μ.prod μ),inferInstance,enc,dec,?_⟩
    intro c x
    have e := triple_miss μ (fun y => D y (E y c) x) (c.val x) (q := q)
      (u := q*(3*q-2*q^2)^n) (by positivity)
      (mul_le_of_le_one_right hq.le (pow_le_one₀ lo hi)) hq1 (err c x).1 (err c x).2
    simpa only [enc,dec,Equiv.symm_apply_apply,pow_succ,mul_assoc] using e


omit [Fintype X] [DecidableEq X] in
lemma coin_error_change {q r : ℝ} (hq : 0 < q) (hq1 : q < 1/2) (hr : 0 < r) :
    ∃ k : ℕ, 0 < k ∧ ∀ (Y : Type) (C : Set (Y → Bool)) (b : ℕ),
      CoinAt C b q → CoinAt C (b*k) r := by
  obtain ⟨n,h⟩ := exists_pow_lt_of_lt_one (div_pos hr hq)
    (show 3*q-2*q^2 < 1 by nlinarith)
  refine ⟨3^n,by positivity,?_⟩
  intro Y C b p
  obtain ⟨Z,m,μ,hμ,E,D,e⟩ := amplify_coin hq hq1 p n
  exact ⟨Z,m,μ,hμ,E,D,fun c x => ⟨(e c x).1,(e c x).2.trans
    (ENNReal.ofReal_le_ofReal (by linarith [(lt_div_iff₀ hq).mp h]))⟩⟩

theorem fixed_communication_equivalence (q : ℝ) (hq : 0 < q) (hq1 : q < 1/2) :
    ∃ U V : ℝ, 0 < U ∧ 0 < V ∧
    ∀ (Y : Type) [DecidableEq Y] (C : Set (Y → Bool)), C.Nonempty →
      (∀ B, HallLE C B → ∃ b, CoinAt C b q ∧ (b:ℝ) ≤ U*B) ∧
      ∀ b, CoinAt C b q → HallLE C (V*b) := by
  obtain ⟨u,hu,inc⟩ := coin_error_change (q := 1/3) (by norm_num) (by norm_num) hq
  obtain ⟨v,hv,dec⟩ := coin_error_change hq hq1 (by norm_num : (0:ℝ) < 1/3)
  refine ⟨386*u,2048*v,by positivity,by positivity,?_⟩
  intro Y _ C hc
  constructor
  · intro B hb
    by_cases h : C.Nontrivial
    · obtain ⟨b,p,e⟩ := public_coin_le_hall h hb
      have t := mul_le_mul_of_nonneg_right e (Nat.cast_nonneg (α := ℝ) u)
      exact ⟨_,inc Y C b p,by push_cast; linarith⟩
    obtain ⟨c,hc⟩ := hc
    have eq : C = {c} := Set.eq_singleton_iff_unique_mem.mpr
      ⟨hc,fun d hd => Classical.byContradiction fun e => h ⟨d,hd,c,hc,e⟩⟩
    subst C
    have p : OneWay {c} 0 := by
      refine ⟨1,by decide,fun _ _ => ⟨0,by decide⟩,fun _ _ => c,?_⟩
      rintro ⟨d,hd⟩ x
      obtain rfl : d = c := hd
      norm_num
    exact ⟨_,inc _ _ _ (finite_seed_coin p),by have := hb.1; simp; positivity⟩
  · intro b p
    have a := public_coin_hall (C := C) (b := b*v) (dec _ _ _ p)
    exact a.mono (by push_cast; exact le_of_eq (by ring))

/-- A single prime beats the requested bound for all privacy levels. -/
theorem cd_three_unbounded (B : ℝ) :
    ∃ q : ℕ, ∃ _ : Fact q.Prime, 3 ≤ q ∧
      let C := Lines (ZMod q)
      CDexact C 3 ∧ ¬ HallLE C B ∧
      (∃ l : ListExists C Set.univ, B < PRDim l) ∧
      (∀ b, PublicCoin C b → B < (b:ℝ)) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ i : Learnable C Set.univ ε, B < samples i * ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt (exp (16384 * max B 0))
  obtain ⟨q,hq,p⟩ := Nat.exists_infinite_primes (max 3 n)
  have hp : Fact q.Prime := ⟨p⟩
  have h3 : 3 ≤ q := by omega
  have l : 16384*max B 0 < log q := (lt_log_iff_exp_lt (Nat.cast_pos.mpr p.pos)).mpr
    (hn.trans_le (by exact_mod_cast (show n ≤ q by omega)))
  obtain ⟨cd,_,low,⟨k,_,_,_⟩,lk,_,lb⟩ := moment_rates q h3 (ε:=1) (by norm_num) le_rfl
  have x := le_max_left B 0
  have y := le_max_right B 0
  refine ⟨q,hp,h3,cd,fun h => by linarith [low _ h],⟨k,by linarith [lk k]⟩,
    fun b hb => by linarith [lb b hb],?_⟩
  intro ε he he1
  obtain ⟨_,_,_,⟨_,i,_,_⟩,_,li,_⟩ := moment_rates q h3 he he1
  exact ⟨i,by linarith [li i]⟩

omit [Fintype X] in
theorem proper_iff_finite_at [MeasurableSpace X] [DiscreteMeasurableSpace X]
    {C : Set (X → Bool)} (hc : C.Nonempty) {ε α β : ℝ} (he : 0 < ε)
    (ha : 0 < α) (ha' : α < 1/2) (hb : 0 < β) (hb' : β < 1) :
    (∃ n A, PACAt C C n ε α β A) ↔ C.Finite := by
  rw [← infinite_class_dichotomy C hc he ha ha' hb hb']
  apply exists_congr
  intro n
  apply exists_congr
  intro A
  unfold PACAt ProbPureDP IsProperPureDPPACLearner IsPureDPPACLearner
  simp only [he.le,true_and,and_assoc]

section SpecAuditWitnesses

/-- Hash line names into buckets. Each hypothesis accepts the union of
the lines in one bucket. Only collisions at negative points cost error. -/
theorem moment_hash_list (q : ℕ) [Fact q.Prime] :
    ∃ ν, ListCover (Lines (ZMod q)) Set.univ (16*q) ν := by
  classical
  let K := ZMod q
  let M := 16*q
  have qp : 0 < q := (Fact.out : q.Prime).pos
  have mp : 0 < M := by unfold M; positivity
  have : NeZero M := ⟨mp.ne'⟩
  let G := Triple K → Fin M
  let N := (Fintype.card G:ℝ)
  have np : 0 < N := by unfold N G; positivity
  let H := (Set.univ : Set (Triple K → Bool))
  let L : G → Fin M → ↥H := fun g j =>
    ⟨fun x => decide (∃ t : K, g (through t x) = j),trivial⟩
  let ν : Measure (Fin M → ↥H) := Measure.sum fun g : G =>
    ENNReal.ofReal (1/N) • Measure.dirac (L g)
  refine ⟨ν,mp,⟨?_⟩,?_⟩
  · unfold ν
    rw [Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
    simp only [smul_apply,measure_univ,smul_eq_mul,mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (by intros; positivity),sum_const,card_univ,
      nsmul_eq_mul,show (Fintype.card G:ℝ) = N from rfl,mul_one_div,div_self np.ne',
      ENNReal.ofReal_one]
  rintro _ ⟨l,rfl⟩ D
  have pointwise (x : Triple K) :
      (∑ g : G, if (L g (g l)).val x ≠ line l x then (1:ℝ) else 0) ≤ N/16 := by
    have eq (t : K) : line (through t x) x = true := by
      simp [line,through,point]
    calc
      _ ≤ ∑ g : G, ∑ t : K,
          if through t x ≠ l ∧ g (through t x) = g l then (1:ℝ) else 0 := by
        refine sum_le_sum fun g _ => ?_
        have nn (t : K) (_ : t ∈ univ) :
            0 ≤ if through t x ≠ l ∧ g (through t x) = g l then (1:ℝ) else 0 := by
          split <;> norm_num
        split
        next bad =>
          have a : line l x = false := by
            by_contra! h
            have u : point l x.1 = x := of_decide_eq_true (Bool.eq_true_of_not_eq_false h)
            have e : through l.1 x = l := by
              conv_lhs => rhs; rw [← u]
              simp [through,point]
            apply bad
            simp only [L,line,decide_eq_true u,decide_eq_true_eq]
            exact ⟨l.1,by rw [e]⟩
          rw [a] at bad
          obtain ⟨t,ht⟩ := of_decide_eq_true (Bool.eq_true_of_not_eq_false bad)
          have ne : through t x ≠ l := fun e => by rw [← e,eq] at a; contradiction
          exact le_trans (le_of_eq (ite_eq_left (And.intro ne ht)).symm) (single_le_sum nn (mem_univ t))
        exact sum_nonneg nn
      _ ≤ ∑ _t : K, N / M := by
        rw [sum_comm]
        exact sum_le_sum fun t _ => hash_collision M (through t x) l
      _ = _ := by
        rw [sum_const,card_univ,nsmul_eq_mul,ZMod.card]
        unfold M
        push_cast
        field_simp
  let err := fun g : G => trueErr D (line l) (L g (g l)).val
  have mean : ∑ g, err g ≤ N/16 := by
    unfold err trueErr
    rw [sum_comm]
    calc
      _ ≤ ∑ x ∈ D.supp, D.weight x * (N/16) := by
        refine sum_le_sum fun x _ => ?_
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (pointwise x) (D.weight_nonneg x)
      _ = _ := by rw [← sum_mul,D.sum_weight,one_mul]
  let U := ⋃ i : Fin M, (fun L : Fin M → ↥H => L i) ⁻¹' errorBall H D (line l) (1/4)
  have hu : MeasurableSet U := MeasurableSet.iUnion fun i =>
    (measurable_pi_apply i) (measurableSet_errorBall _ _ _ _)
  have bound : 3/4 ≤ (∑ g : G, if L g ∈ U then (1:ℝ) else 0) / N := by
    rw [le_div_iff₀ np]
    calc
      _ ≤ ∑ g, (1 - 4*err g) := by
        rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum]
        change _ ≤ N*1 - _
        linarith
      _ ≤ _ := by
        refine sum_le_sum fun g _ => ?_
        split
        · have e : 0 ≤ err g := trueErr_nonneg _ _ _
          linarith
        · have e : ¬ err g ≤ 1/4 := fun h => by
            have a : L g ∈ U := Set.mem_iUnion.mpr ⟨g l,h⟩
            contradiction
          linarith
  change _ ≤ ν U
  unfold ν
  rw [Measure.sum_apply _ hu,tsum_fintype]
  refine (ENNReal.ofReal_le_ofReal bound).trans ?_
  rw [sum_div,ENNReal.ofReal_sum_of_nonneg (by intro g _; split <;> positivity)]
  exact sum_le_sum fun g _ => by
    by_cases h : L g ∈ U <;> simp [Measure.dirac_apply' _ hu,h]

theorem moment_list_separation (q : ℕ) [Fact q.Prime] (hq : 5 ≤ q) :
    let C := Lines (ZMod q)
    ∃ (i : ListExists C Set.univ) (p : ListExists C C),
      listSize i ≤ 16*q ∧ 3/4 * (q:ℝ)^3 ≤ listSize p ∧ PRDim i < PRDim p := by
  classical
  intro C
  have a := moment_hash_list q
  let i : ListExists C Set.univ := ⟨_,a⟩
  let p : ListExists C C := ⟨_,enumeration (line (K := ZMod q)) (Set.Subset.refl _)⟩
  have u : listSize i ≤ 16*q := Nat.find_min' i a
  obtain ⟨_,hp⟩ := listSize_spec p
  have v := moment_proper_list q hp
  refine ⟨i,p,u,v,div_lt_div_of_pos_right (log_lt_log
    (Nat.cast_pos.mpr (listSize_spec i).choose_spec.1) ?_) (log_pos (by norm_num))⟩
  have l : (5:ℝ) ≤ q := by exact_mod_cast hq
  have w : 25 ≤ (q:ℝ)^2 := by nlinarith
  have j : (listSize i:ℝ) ≤ 16*q := by exact_mod_cast u
  nlinarith [mul_le_mul_of_nonneg_right w (Nat.cast_nonneg (α := ℝ) q)]

local instance primeAudit : Fact (Nat.Prime 257) := ⟨by decide +kernel⟩

theorem prime_257_list_separation :
    let C := Lines (ZMod 257)
    CDexact C 3 ∧ ¬ HallLE C 15 ∧ ¬ Guarantee C 4 (1/8) ∧
    ∃ (i : ListExists C Set.univ) (p : ListExists C C),
      listSize i ≤ 4112 ∧ 12730945 ≤ listSize p ∧ PRDim i < PRDim p := by
  obtain ⟨cd,h,g,_⟩ := prime_257_audit
  obtain ⟨i,p,u,v,t⟩ := moment_list_separation 257 (by decide)
  refine ⟨cd,h,g,i,p,u,?_,t⟩
  norm_num at v
  by_contra! h
  have a : (listSize p:ℝ) ≤ 12730944 := by exact_mod_cast (show listSize p ≤ 12730944 by omega)
  linarith

end SpecAuditWitnesses

omit [Fintype X] in
/-- Both directions, including classes for which none of the costs is finite. -/
theorem hall_characterization [MeasurableSpace X] [DiscreteMeasurableSpace X]
    {C : Set (X → Bool)} (hc : C.Nonempty) {ε : ℝ} (he : 0 < ε) (he1 : ε ≤ 1) :
    (∀ B, HallLE C B →
      ∃ (l : ListExists C Set.univ) (i : Learnable C Set.univ ε) (b : ℕ),
        PRDim l ≤ 128000*B ∧ samples i * ε ≤ 12800*B ∧ PublicCoin C b ∧ (b:ℝ) ≤ 386*B) ∧
    (∀ l : ListExists C Set.univ, HallLE C (1024 * PRDim l)) ∧
    (∀ i : Learnable C Set.univ ε, HallLE C (1024 * (samples i * ε))) ∧
    (∀ b, PublicCoin C b → HallLE C (2048*b)) :=
  ⟨fun _ h => (hall_equivalence hc h he he1).1,
   fun l => (hall_equivalence hc (hall_PRDim l) he he1).2.1 l,
   fun i => (hall_equivalence hc (hall_samples i) he he1).2.2.1 i,
   fun _ p => public_coin_hall p⟩

/-- At every width the best common guarantee over all domains and
all classes of fractional clique dimension at most three is fair guessing. -/
theorem sharp_profile (m : ℕ) (hm : 0 < m) :
    IsGreatest {d : ℝ | ∀ (Y : Type) (C : Set (Y → Bool)),
      (∀ j, 3 < j → ¬ Saturates C j) → Guarantee C m d} ((1/2)^m) := by
  classical
  constructor
  · intro Y C _
    exact guarantee_local fun _ => fair_bound _ _ _ (Or.inl le_rfl)
  · intro d hd
    by_contra! h
    obtain ⟨q,_,p,_,hc,hg⟩ := cd_three_profile_sup m hm h 3
    exact hg (hd _ _ hc.2)

omit [Fintype X] in
/-- The necessary bounds include existence of the four minima. -/
theorem necessary_tradeoff [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (C : Finset (X → Bool)) (h : 2 ≤ C.card) {ε : ℝ} (he : 0 < ε) (he1 : ε ≤ 1) :
    let U := (C : Set (X → Bool))
    ∃ (l : ListExists U Set.univ) (r : ListExists U U)
      (i : Learnable U Set.univ ε) (p : Learnable U U ε),
      (PRDim l ≤ PRDim r ∧ PRDim r ≤ log C.card / log 2 ∧
        1 + max 0 (log (log C.card / PRDim r)) ≤ (8 + 8*packingConstant)*PRDim l) ∧
      (samples i * ε ≤ samples p * ε ∧ samples p * ε ≤ 12 * log (4 * C.card) + 1 ∧
        1 + max 0 (log (log C.card / (samples p * ε))) ≤
          (8 + 8*packingConstant)*(samples i * ε)) := by
  classical
  intro U
  obtain ⟨a,ha,b,hb,e⟩ := one_lt_card.mp h
  have ht : U.Nontrivial := ⟨a,ha,b,hb,e⟩
  obtain ⟨x,_⟩ := Function.ne_iff.mp e
  have ne : Nonempty X := ⟨x⟩
  obtain ⟨A,hA⟩ := proper_upper C ⟨a,ha⟩ he
  let p : Learnable U U ε := ⟨_,A,hA⟩
  let i : Learnable U Set.univ ε := ⟨_,allow_improper hA⟩
  let r : ListExists U U := ⟨_,private_list hA⟩
  obtain ⟨_,hr⟩ := listSize_spec r
  let l : ListExists U Set.univ := ⟨_,allow_improper_list hr⟩
  exact ⟨l,r,i,p,necessary_list_tradeoff C ht l r,necessary_sample_tradeoff C ht he he1 i p⟩

end Accuracy
end DPTheory.HallRatio
#print axioms DPTheory.HallRatio.countable_prior
#print axioms DPTheory.HallRatio.hall_characterization
#print axioms DPTheory.HallRatio.sharp_profile
#print axioms DPTheory.HallRatio.necessary_tradeoff
#print axioms DPTheory.HallRatio.proper_iff_finite_at
#print axioms DPTheory.HallRatio.moment_hash_list
#print axioms DPTheory.HallRatio.moment_list_separation
#print axioms DPTheory.HallRatio.prime_257_list_separation
#print axioms DPTheory.HallRatio.cd_three_unbounded
#print axioms DPTheory.HallRatio.proper_optimum
#print axioms DPTheory.HallRatio.effective_columns
#print axioms DPTheory.HallRatio.optimal_proper_floor
#print axioms DPTheory.HallRatio.fixed_communication_equivalence
#print axioms DPTheory.HallRatio.countable_list_at
#print axioms DPTheory.HallRatio.countable_learner_at
#print axioms DPTheory.HallRatio.fixed_accuracy_equivalence
#print axioms DPTheory.HallRatio.weighted_accuracy
#print axioms DPTheory.HallRatio.list_prior_at
#print axioms DPTheory.HallRatio.prior_list_at
#print axioms DPTheory.HallRatio.hall_cover_at
#print axioms DPTheory.HallRatio.protocol_private
#print axioms DPTheory.HallRatio.exact_weight_removal
#print axioms DPTheory.HallRatio.restriction_weight_removal
#print axioms DPTheory.HallRatio.proper_cover_finite
#print axioms DPTheory.HallRatio.capped_equivalence
#print axioms DPTheory.HallRatio.moment_rates
#print axioms DPTheory.HallRatio.countable_list
#print axioms DPTheory.HallRatio.countable_learner
#print axioms DPTheory.HallRatio.matching_realization
#print axioms DPTheory.HallRatio.weighted_mechanism
#print axioms DPTheory.HallRatio.net_private
#print axioms DPTheory.HallRatio.agreement_code
#print axioms DPTheory.HallRatio.iterative_rounding
#print axioms DPTheory.HallRatio.sharp_proper_packing
#print axioms DPTheory.HallRatio.sharpened_proper_floor
#print axioms DPTheory.HallRatio.prime_257_audit
#print axioms DPTheory.HallRatio.cube_two_full_audit
#print axioms DPTheory.HallRatio.fixed_hall_private
#print axioms DPTheory.HallRatio.public_coin_hall
#print axioms DPTheory.HallRatio.capped_hall_bound
#print axioms DPTheory.HallRatio.normalized_le_hall
#print axioms DPTheory.HallRatio.dimension_le_hall
#print axioms DPTheory.HallRatio.public_coin_le_hall
#print axioms DPTheory.HallRatio.hall_equivalence
#print axioms DPTheory.HallRatio.no_core
#print axioms DPTheory.HallRatio.finite_cd_two_protocol
#print axioms DPTheory.HallRatio.finite_cd_two_profile
#print axioms DPTheory.HallRatio.cd_two_profile
#print axioms DPTheory.HallRatio.cd_two_protocol
#print axioms DPTheory.HallRatio.universal_cd_two_collapse
#print axioms DPTheory.HallRatio.project_three
#print axioms DPTheory.HallRatio.projection_energy
#print axioms DPTheory.HallRatio.bias_second
#print axioms DPTheory.HallRatio.moment_profile
#print axioms DPTheory.HallRatio.prime_profile
#print axioms DPTheory.HallRatio.cd_three_profile_sup
#print axioms DPTheory.HallRatio.amsy_uniform_polynomial_false
#print axioms DPTheory.HallRatio.moment_hall_witness
#print axioms DPTheory.HallRatio.moment_explosion
#print axioms DPTheory.HallRatio.moment_cd_three
#print axioms DPTheory.HallRatio.moment_strict
#print axioms DPTheory.HallRatio.moment_perturbation
#print axioms DPTheory.HallRatio.strict_of_signed
#print axioms DPTheory.HallRatio.moment_saturates_three
#print axioms DPTheory.HallRatio.prime_moment_saturation
#print axioms DPTheory.HallRatio.finite_hall_prior
#print axioms DPTheory.HallRatio.finite_weight_removal
#print axioms DPTheory.HallRatio.finite_hall_cover
#print axioms DPTheory.HallRatio.finite_hall_lists
#print axioms DPTheory.HallRatio.finite_dimension_le_hall
#print axioms DPTheory.HallRatio.mixed_packing
#print axioms DPTheory.HallRatio.necessary_sample_tradeoff
#print axioms DPTheory.HallRatio.allow_improper_list
#print axioms DPTheory.HallRatio.necessary_list_tradeoff
#print axioms DPTheory.HallRatio.island_strict
#print axioms DPTheory.HallRatio.island_cd_three
#print axioms DPTheory.HallRatio.sparse_hall
#print axioms DPTheory.HallRatio.island_proper_floor
#print axioms DPTheory.HallRatio.cd_three_separation
#print axioms DPTheory.HallRatio.gibbs_learner
#print axioms DPTheory.HallRatio.finite_hall_private
#print axioms DPTheory.HallRatio.finite_normalized_le_hall
#print axioms DPTheory.HallRatio.finite_hall_equivalence
#print axioms DPTheory.HallRatio.cd_two_collapse
#print axioms DPTheory.HallRatio.cd_three_sample_separation
#print axioms DPTheory.HallRatio.list_one_way
#print axioms DPTheory.HallRatio.one_way_hall
#print axioms DPTheory.HallRatio.finite_hall_communication
#print axioms DPTheory.HallRatio.cube_two_communication
#print axioms DPTheory.HallRatio.gibbs_partition
#print axioms DPTheory.HallRatio.tagged_costs
#print axioms DPTheory.HallRatio.learns_iff
#print axioms DPTheory.HallRatio.proper_iff_finite
#print axioms DPTheory.HallRatio.proper_upper
#print axioms DPTheory.HallRatio.compatible_iff
#print axioms DPTheory.HallRatio.boost
#print axioms DPTheory.HallRatio.hall_cover_lower
#print axioms DPTheory.HallRatio.hall_private_lower
#print axioms DPTheory.HallRatio.list_prior
#print axioms DPTheory.HallRatio.prior_list
#print axioms DPTheory.HallRatio.hall_list_lower
#print axioms DPTheory.HallRatio.private_list
#print axioms DPTheory.HallRatio.fair_bound
#print axioms DPTheory.HallRatio.cube_CD
#print axioms DPTheory.HallRatio.cd_two
#print axioms DPTheory.HallRatio.cd_three
#print axioms DPTheory.HallRatio.point_separation
#print axioms DPTheory.HallRatio.zero_rejected
#print axioms DPTheory.HallRatio.deterministic_rejected
#print axioms DPTheory.HallRatio.independent_rejected
#print axioms DPTheory.HallRatio.tagged_witness
#print axioms DPTheory.HallRatio.tagged_private_lower
#print axioms DPTheory.HallRatio.tagged_list_lower
#print axioms DPTheory.HallRatio.allow_improper
#print axioms DPTheory.HallRatio.proper_dominates
#print axioms DPTheory.HallRatio.hall_PRDim
#print axioms DPTheory.HallRatio.hall_samples
#print axioms DPTheory.HallRatio.PRDim_samples
#print axioms DPTheory.HallRatio.no_triangle
#print axioms DPTheory.HallRatio.lines_cover_lower
#print axioms DPTheory.HallRatio.moment_proper_list
#print axioms DPTheory.HallRatio.moment_proper_samples
#print axioms DPTheory.HallRatio.enumeration
#print axioms DPTheory.HallRatio.finite_normalized_upper
#print axioms DPTheory.HallRatio.moment_three_lists
#print axioms DPTheory.HallRatio.tagged_list_exists
#print axioms DPTheory.HallRatio.tagged_learner_exists
#print axioms DPTheory.HallRatio.padded_witness
#print axioms DPTheory.HallRatio.infinite_weight_removal
#print axioms DPTheory.HallRatio.hall_le_normalized
#print axioms DPTheory.HallRatio.hall_le_dimension
#print axioms DPTheory.HallRatio.dimension_le_normalized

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
  logInfo m!"HallRatioPureDP automated axiom gate PASSED: {checked} declarations axiom-checked ({unsafeExempted} compiler-generated ctorIdx._impl unsafe {unsafeNoun} and {partialExempted} compiler-generated _unsafe_rec partial {partialNoun} verified and still axiom-checked); 0 custom axioms, 0 opaque declarations, 0 user partial definitions, 0 user unsafe/extern/implemented_by; all axioms ⊆ \{propext, Classical.choice, Quot.sound}."
