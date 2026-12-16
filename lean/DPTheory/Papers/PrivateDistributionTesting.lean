module

public import DPTheory
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Probability.Distributions.Poisson.Basic
meta import Lean.Util.CollectAxioms

/-!
# Private distribution testing

Partial formalization of *Tight Sample Complexity and Linear-Time Algorithms for Private
Distribution Testing*. The finite-alphabet central bounds match up to universal
constants in a small-ε regime. They do not prove the full minimax formulas.

* Finite alphabets. `distanceTest` randomizes the empirical total variation of two
  projections of the same sample. `distance_mse` uses the sum of cell variances.
  For m ≥ n, `finite_closeness_upper` uses n samples from each block. Sufficient
  conditions are nα² ≥ 96k and nαε ≥ 16. `finite_independence_upper` uses 2n
  observations and replaces k by the table size. It compares a joint draw with
  the first coordinate of that draw paired with an independent second coordinate.
  Accuracy covers all null laws and all alternatives far from every product.
* `finite_closeness_lower` and `finite_independence_lower` transport the binary
  obstructions by retraction. `paninski_hybrid` pairs signs to bound the change
  in rejection probability under replacement of one draw by a uniform draw.
  The dimension lower bounds give k ≤ 9n²α²(2ε+δ) for uniformity and closeness,
  and k₁k₂ ≤ 243n²α²(2ε+δ) for independence (α ≤ 1/6) via checkerboards.
  These privacy bounds use ε ≤ 1. The mixture second moment in `paninski_sampling`
  gives k ≤ 1296n²α⁴ and k₁k₂ ≤ 314928n²α⁴ with no privacy hypothesis.
  `closeness_private_regime` and `independence_private_regime`
  give matching order 1/(αε) when 6ε times the domain size is at most α and
  δ ≤ ε/20. The four-symbol and four-by-four witnesses give explicit budgets.
* `finite_pan_uniformity_upper` and `finite_pan_closeness_upper` use local
  randomized response with attenuation ρ = (exp(e)-1)/(exp(e)+k-1).
  They require n(ρα)² ≥ 12k, with budgets e and 2e respectively.
  `finiteView_private` covers arbitrary subsets including prefixes.
  `finiteShuffle_private` covers tagged counts for every honest subset.
  For the direct 2n-user reduction, `shuffle_capacity` counts available slots,
  `shuffle_cut_private` protects a fixed split of independent honest transcripts,
  and `shuffle_reduction_utility` bounds errors after capping participation.
  The latter accounts for overflow separately from the uncapped mixture law.
  These results do not construct the full randomized streaming simulator or
  identify its output law with the capped risk.

* Preliminaries. `Law`, `iid`, `risk`, and `pairRisk` use normalized real weights on a
  finite alphabet. `iid_sum` identifies the recursion with the product distribution.
  The mechanism outputs are measures, with probability and privacy certificates.
  A true decision rejects. `finite_energy_identity` proves the finite-support CDF
  identity in pair-distance form. `ψ_lipschitz`, `ψ_size` and `mlr_partition_nonneg`
  give kernel bounds and the signed partition polynomial inequality. Only the algebra
  of the MLR argument is covered. `poisson_factorial_decoupling` proves both inequalities
  of the fourth foundational lemma for Mathlib's Poisson measure, including zero rate.
  Missing are the general binomial and Poisson quantitative energy bounds, Poisson
  CDF identity, permutation counting and weighted moments, and Wasserstein coupling.
* Equal and unequal closeness. `energy_sensitivity`, `energyTester_private` and
  `energyTester_error` cover an integer discrete-Laplace version of the four-histogram
  test, with a conditional noise tail given a deterministic score margin.
  `unequal_closeness_upper` instead uses a clipped randomized mean test for any two
  binary laws. It pairs the first n observations of the longer block with the shorter
  block of length n. It includes equal lengths. `unequal_closeness_lower` and
  `unequal_statistical_lower` give the binary privacy and sampling obstructions for
  every length of the other block.
* Independence. `paired_independence_upper` tests any two-by-two law using n independent
  pairs of draws with replacement adjacency on rows. `independence_lower` and
  `independence_statistical_lower` count individual observations and require separation
  from every product law. The decision statistic estimates the table determinant.
* Posterior lemma. `approximate_posterior_correlation` proves the two-term bound for
  arbitrary measurable output spaces, k = 2m or 2m+1, and the paper's smallness
  condition. `IsPosterior` specifies a bounded version by the defining conditional
  expectation identity. The theorem applies to every such version and does not
  construct a regular conditional distribution. `paninski_tv` computes the separation.
  `posterior_predictive_bound` controls the advantage of a bounded decision rule
  given a private summary and one additional draw from the hidden law.
  `iid_private_transfer` replaces the hybrid tail estimate by induction on the sample.
* Pan-privacy and shuffle. `local_uniformity_upper` and `pan_closeness_upper` give
  binary randomized-response protocols at sample size proportional to 1/(α² ε²).
  `panView_private` and `closeView_private` protect each joint prefix state and decision.
  The state is a running sum of sanitized bits. `intrusion_step` and the row-state
  identities verify the updates. `robust_shuffle_private` and `closeShuffle_private`
  protect the bit counts for all honest subsets, using public source tags for
  closeness. `shuffle_final` and `closeShuffle_final` recover the same decisions.
  `summary_uniformity_lower` and `summary_closeness_lower` transfer the binary
  central obstructions to measurable decisions from a private transcript.
* `SpecAuditWitnesses` checks concrete unequal, independence and single-intrusion
  regimes and rules out zero measures, deterministic identity and constant laws.

Open here are the sharp rates outside the stated regime, unequal-sample flattening,
the high-confidence refinements, general identity testing, and time and space bounds.
The posterior lemma has not been combined with an information argument to give the
pan-private lower bound. The transcript lower bounds use central privacy only.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal BigOperators
namespace DPTheory.PrivateDistributionTesting
noncomputable section

variable {A : Type*} [Fintype A] {n : ℕ}

def Law (p : A → ℝ) : Prop := (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

def avg (p f : A → ℝ) := ∑ a, p a * f a

def iid (p : A → ℝ) : (r : ℕ) → ((Fin r → A) → ℝ) → ℝ
  | 0, f => f Fin.elim0
  | r+1, f => avg p fun a => iid p r fun x => f (Fin.cons a x)

lemma avg_le {p f g : A → ℝ} (hp : Law p) (h : ∀ a, f a ≤ g a) :
    avg p f ≤ avg p g :=
  sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (hp.1 a)

lemma avg_affine {p : A → ℝ} (hp : Law p) (f : A → ℝ) (c d : ℝ) :
    avg p (fun a => c * f a + d) = c * avg p f + d := by
  unfold avg
  simp only [mul_add, sum_add_distrib, ← sum_mul, hp.2, one_mul, mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

lemma iid_le {p : A → ℝ} (hp : Law p) {f g : (Fin n → A) → ℝ} (h : ∀ x, f x ≤ g x) :
    iid p n f ≤ iid p n g := by
  induction n with
  | zero => exact h _
  | succ n ih => exact avg_le hp fun a => ih fun x => h (Fin.cons a x)

lemma iid_affine {p : A → ℝ} (hp : Law p) (f : (Fin n → A) → ℝ) (c d : ℝ) :
    iid p n (fun x => c * f x + d) = c * iid p n f + d := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [iid, ih]
    exact avg_affine hp _ _ _

lemma iid_const {p : A → ℝ} (hp : Law p) (c : ℝ) :
    iid p n (fun _ => c) = c := by
  simpa using iid_affine (n := n) hp (fun _ => 0) 0 c

lemma iid_sub (p : A → ℝ) (f g : (Fin n → A) → ℝ) :
    iid p n (fun x => f x - g x) = iid p n f - iid p n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iid, ih, avg, mul_sub, sum_sub_distrib]

lemma exp_budget {ε : ℝ} (he : 0 ≤ ε) (he' : ε ≤ 1) : Real.exp ε - 1 ≤ 2 * ε := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (sub_nonneg.mpr he') he (by ring : (1 - ε) + ε = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at h
  nlinarith [Real.exp_one_lt_three]

variable [DecidableEq A]

omit [Fintype A] in
lemma cons_adj (a : A) {x y : Fin n → A} (h : HammingAdj x y) :
    HammingAdj (Fin.cons a x) (Fin.cons a y) := by
  unfold HammingAdj HammingDist hammingDist at *
  simp only [card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    ne_eq, not_true_eq_false, ↓reduceIte, zero_add] at *
  exact h

omit [Fintype A] in
lemma head_adj (a b : A) (x : Fin n → A) :
    HammingAdj (Fin.cons a x) (Fin.cons b x) := by
  unfold HammingAdj HammingDist hammingDist
  simp [card_filter, Fin.sum_univ_succ]
  split <;> simp


/-- Oscillation formulation of the single-draw total variation bound. -/
def Shift (p q : A → ℝ) (d : ℝ) : Prop :=
  ∀ (f : A → ℝ) (c : ℝ), (∀ a b, f a - f b ≤ c) → avg p f - avg q f ≤ d * c

omit [DecidableEq A] in
lemma Shift.symm {p q : A → ℝ} {d : ℝ} (h : Shift p q d) : Shift q p d := by
  intro f c hc
  have t := h (fun a => -f a) c (fun a b => by linarith [hc b a])
  simp only [avg, mul_neg, sum_neg_distrib] at t ⊢
  linarith

omit [DecidableEq A] in
lemma one_step {p q f : A → ℝ} {d ε δ : ℝ} (hq : Law q) (hs : Shift p q d)
    (_hd : 0 ≤ d) (he : 0 ≤ ε) (he' : ε ≤ 1) (hl : 0 ≤ δ)
    (hf : ∀ a, 0 ≤ f a) (h : ∀ a b, f a ≤ Real.exp ε * f b + δ) :
    avg p f ≤ (1 + 6*d*ε) * avg q f + 3*d*δ := by
  have bound : ∀ a b, f a - f b ≤ 6*ε*avg q f + 3*δ := by
    intro a b
    have hb : f b ≤ 3 * avg q f + δ := by
      rw [← avg_affine hq f 3 δ]
      have hc : avg q (fun _ => f b) = f b := by simp [avg, ← sum_mul, hq.2]
      exact hc.ge.trans (avg_le hq fun i => (h b i).trans
        (by nlinarith [exp_budget he he', hf i]))
    have h₁ := mul_le_mul_of_nonneg_right (exp_budget he he') (hf b)
    have h₂ := mul_le_mul_of_nonneg_left hb he
    linarith [h a b, mul_le_mul_of_nonneg_right he' hl]
  linarith [hs f _ bound]

set_option maxHeartbeats 800000 in
theorem iid_private_transfer {p q : A → ℝ} {d ε δ : ℝ} (hp : Law p) (hq : Law q)
    (hs : Shift p q d) (hd : 0 ≤ d) (he : 0 ≤ ε) (he' : ε ≤ 1) (hl : 0 ≤ δ)
    (small : 20*n*d*ε ≤ 1) {f : (Fin n → A) → ℝ} (hf : ∀ x, 0 ≤ f x)
    (h : ∀ x y, HammingAdj x y → f x ≤ Real.exp ε * f y + δ) :
    iid p n f ≤ (1 + 12*n*d*ε) * iid q n f + 6*n*d*δ := by
  induction n with
  | zero => simp [iid]
  | succ n ih =>
    push_cast at small ⊢
    have sm : 20*n*d*ε ≤ 1 := by nlinarith [mul_nonneg hd he]
    let F (a : A) := iid q n (fun x => f (Fin.cons a x))
    have hF (a : A) : 0 ≤ F a :=
      (iid_const (n := n) hq 0).ge.trans (iid_le hq fun x => hf (Fin.cons a x))
    have hdp (a b : A) : F a ≤ Real.exp ε * F b + δ := by
      unfold F
      rw [← iid_affine hq]
      exact iid_le hq fun x => h _ _ (head_adj a b x)
    have hqF : 0 ≤ avg q F := sum_nonneg fun a _ => mul_nonneg (hq.1 a) (hF a)
    have hc : 0 ≤ 1 + 12*(n:ℝ)*d*ε := by positivity
    have hsmall : 1 + 12*(n:ℝ)*d*ε ≤ 2 := by linarith
    calc
      _ ≤ avg p (fun a => (1 + 12*n*d*ε) * F a + 6*n*d*δ) :=
        avg_le hp fun a => ih sm (fun x => hf (Fin.cons a x))
          (fun _ _ hxy => h _ _ (cons_adj a hxy))
      _ = _ := avg_affine hp F _ _
      _ ≤ (1 + 12*n*d*ε) * ((1 + 6*d*ε) * avg q F + 3*d*δ) + 6*n*d*δ :=
        add_le_add_left (mul_le_mul_of_nonneg_left
          (one_step hq hs hd he he' hl hF hdp) hc) _
      _ ≤ (1 + 12*((n:ℝ)+1)*d*ε) * avg q F + 6*((n:ℝ)+1)*d*δ := by
        linarith [mul_le_mul_of_nonneg_right hsmall
          (show 0 ≤ 6*d*ε*avg q F + 3*d*δ by positivity)]


section Posterior

variable {S : Type*} [MeasurableSpace S] {ε δ d : ℝ} {M : (Fin n → A) → Measure S}

def observe (p : A → ℝ) (M : (Fin n → A) → Measure S) (g : S → ℝ) :=
  iid p n fun x => ∫ s, g s ∂M x

omit [DecidableEq A] in
lemma observe_sub {p : A → ℝ} (hM : ∀ x, IsProbabilityMeasure (M x))
    {u v : S → ℝ} (hu : Measurable u) (hv : Measurable v)
    (hu' : ∀ s, |u s| ≤ 1) (hv' : ∀ s, |v s| ≤ 1) :
    observe p M (fun s => u s - v s) = observe p M u - observe p M v := by
  unfold observe
  rw [← iid_sub]
  congr 1
  funext x
  have := hM x
  exact integral_sub (Integrable.of_bound hu.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun s => by simpa using hu' s))
    (Integrable.of_bound hv.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun s => by simpa using hv' s))

/-- Young's inequality applied before averaging over the hidden signs. -/
lemma observe_transfer (priv : ProbApproxDP M HammingAdj ε δ) (he : ε ≤ 1)
    {p q : A → ℝ} (hp : Law p) (hq : Law q) (hs : Shift p q d)
    (hd : 0 ≤ d) (small : 20*n*d*ε ≤ 1)
    {g : S → ℝ} (hg : Measurable g) (hb : ∀ s, |g s| ≤ 1) :
    observe p M (fun s => max (g s) 0) - observe q M (fun s => max (g s) 0) ≤
      1/2 * observe q M (fun s => g s ^ 2) + (12*n*d*ε)^2/2 + 6*n*d*δ := by
  let u := fun s => max (g s) 0
  let B := 12*n*d*ε
  have hu : Measurable u := hg.max measurable_const
  have hu0 (s) : 0 ≤ u s := le_max_right _ _
  have hu1 (s) : u s ≤ 1 := max_le (le_trans (le_abs_self _) (hb s)) zero_le_one
  have tr : observe p M u ≤ (1+B) * observe q M u + 6*n*d*δ := by
    refine iid_private_transfer hp hq hs hd priv.2.1 he priv.2.2.1 small
      (fun x => integral_nonneg hu0) ?_
    intro x y hxy
    have := priv.1 x
    have := priv.1 y
    exact integral_le_of_approxDP_pair priv.2.2.1 (priv.2.2.2 x y hxy) hu hu0 hu1
  have young : B * observe q M u ≤ 1/2 * observe q M (fun s => g s ^ 2) + B^2/2 := by
    unfold observe
    rw [← add_zero (B * _), ← iid_affine hq, ← iid_affine hq]
    apply iid_le hq
    intro x
    have := priv.1 x
    have iu : Integrable u (M x) := Integrable.of_bound hu.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun s => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hu0 s)]; exact hu1 s)
    have ig : Integrable (fun s => g s ^ 2) (M x) :=
      Integrable.of_bound (hg.pow_const 2).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun s => by
          rw [Real.norm_eq_abs, abs_pow]; nlinarith [hb s, abs_nonneg (g s)])
    have hi := integral_mono (iu.const_mul B) ((ig.const_mul (1/2 : ℝ)).add
      (integrable_const (B^2/2))) (fun s => by
        change B * max (g s) 0 ≤ 1/2 * g s ^ 2 + B^2/2
        rcases le_total (g s) 0 with h|h
        · rw [max_eq_right h]; nlinarith [sq_nonneg B, sq_nonneg (g s)]
        · rw [max_eq_left h]; nlinarith [sq_nonneg (B - g s)])
    simp only [Pi.add_apply] at hi
    rw [integral_add (ig.const_mul _) (integrable_const _),
      integral_const_mul, integral_const_mul, integral_const] at hi
    simpa using hi
  change observe p M u - observe q M u ≤ _ + B^2/2 + _
  linarith

variable {m t : ℕ}
abbrev Signs (m : ℕ) := Fin m → Bool
abbrev Alphabet (m t : ℕ) := (Fin m × Bool) ⊕ Fin t

def flipAt (j : Fin m) : Equiv.Perm (Signs m) :=
  Function.Involutive.toPerm (fun z => Function.update z j (!(z j))) (by
    intro z
    funext i
    by_cases h : i = j <;> simp [h])

lemma flipAt_apply (j : Fin m) (z : Signs m) (i : Fin m) :
    flipAt j z i = if i = j then !(z j) else z i := by
  change Function.update z j (!(z j)) i = _
  by_cases h : i = j <;> simp [h]

def paninski (t : ℕ) (α : ℝ) (z : Signs m) : Alphabet m t → ℝ
  | .inl (i,b) => 1/(2*(m:ℝ)+t) + (if b = z i then α/m else -(α/m))
  | .inr _ => 1/(2*(m:ℝ)+t)

lemma paninski_law (hm : 0 < m) {α : ℝ} (ha : 0 ≤ α)
    (hb : α/m ≤ 1/(2*(m:ℝ)+t)) (z : Signs m) : Law (paninski t α z) := by
  constructor
  · rintro (⟨i,b⟩|i)
    · simp only [paninski]; split <;> linarith [show 0 ≤ α/m by positivity]
    · simp only [paninski]; positivity
  · rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    have pair (i : Fin m) : ∑ b, paninski t α z (.inl (i,b)) = 2/(2*(m:ℝ)+t) := by
      cases h : z i <;> simp [paninski, h] <;> ring
    simp only [pair]
    simp only [paninski, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp

lemma paninski_shift (t : ℕ) {α : ℝ} (ha : 0 ≤ α) (j : Fin m) (z : Signs m) :
    Shift (paninski t α z) (paninski t α (flipAt j z)) (2*α/m) := by
  intro f c hc
  unfold avg
  rw [← sum_sub_distrib, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [paninski, flipAt_apply, sub_self, sum_const_zero, add_zero]
  rw [sum_eq_single j]
  · have h := mul_le_mul_of_nonneg_left (hc (.inl (j,z j)) (.inl (j,!(z j))))
      (show 0 ≤ 2*α/m by positivity)
    cases hz : z j <;> simp [hz, div_eq_mul_inv] at h ⊢ <;> linarith
  · intro i _ hi; simp [hi]
  · simp


def signed (b : Bool) (x : ℝ) : ℝ := if b then x else -x

/-- Conditional expectation characterized by testing against bounded functions of the summary.
The common prior factor cancels on the two sides. -/
def IsPosterior (p : Signs m → A → ℝ) (M : (Fin n → A) → Measure S)
    (j : Fin m) (g : S → ℝ) : Prop :=
  Measurable g ∧ (∀ s, |g s| ≤ 1) ∧
  ∀ u : S → ℝ, Measurable u → (∀ s, |u s| ≤ 1) →
    ∑ z, observe (p z) M (fun s => g s * u s) =
      ∑ z, observe (p z) M (fun s => signed (z j) (u s))

def secondMoment (p : Signs m → A → ℝ) (M : (Fin n → A) → Measure S) (g : S → ℝ) :=
  (∑ z, observe (p z) M (fun s => g s ^ 2)) / Fintype.card (Signs m)

set_option maxHeartbeats 800000 in
lemma posterior_coordinate (priv : ProbApproxDP M HammingAdj ε δ) (he : ε ≤ 1)
    (hd : 0 ≤ d) (small : 20*n*d*ε ≤ 1)
    {p : Signs m → A → ℝ} (hp : ∀ z, Law (p z)) (j : Fin m)
    (hs : ∀ z, Shift (p z) (p (flipAt j z)) d)
    {g : S → ℝ} (hg : IsPosterior p M j g) :
    secondMoment p M g ≤ (12*n*d*ε)^2 + 12*n*d*δ := by
  let u (z : Signs m) (s : S) := max (signed (z j) (g s)) 0
  let U (z : Signs m) := observe (p z) M (u z)
  let V (z : Signs m) := observe (p z) M (fun s => g s ^ 2)
  let W (z : Signs m) := observe (p z) M (fun s => signed (z j) (g s))
  have tower : ∑ z, V z = ∑ z, W z := by
    simpa only [V, W, pow_two] using hg.2.2 g hg.1 hg.2.1
  have um (z : Signs m) : Measurable (u z) := by
    unfold u signed
    split <;> exact Measurable.max (by first | exact hg.1 | exact hg.1.neg) measurable_const
  have ub (z : Signs m) (s : S) : |u z s| ≤ 1 := by
    rw [abs_of_nonneg (show 0 ≤ u z s from le_max_right _ _)]
    apply max_le _ zero_le_one
    unfold signed
    split <;> linarith [(abs_le.mp (hg.2.1 s)).1, (abs_le.mp (hg.2.1 s)).2]
  have step (z : Signs m) :
      U z - (U (flipAt j z) - W (flipAt j z)) ≤
      1/2 * V (flipAt j z) + (12*n*d*ε)^2/2 + 6*n*d*δ := by
    have eq : W (flipAt j z) = U (flipAt j z) - observe (p (flipAt j z)) M (u z) := by
      unfold W U
      rw [← observe_sub priv.1 (um _) (um z) (ub _) (ub z)]
      congr 1
      funext s
      simp only [u, flipAt_apply, ↓reduceIte, signed]
      cases z j <;> simp [max_def] <;> split_ifs <;> linarith
    -- The signed score at the flipped sign is the opposite score.
    have tr := observe_transfer priv he (hp z) (hp (flipAt j z)) (hs z) hd small
      (g := fun s => signed (z j) (g s))
      (by unfold signed; split <;> first | exact hg.1 | exact hg.1.neg)
      (fun s => by unfold signed; split <;> simpa using hg.2.1 s)
    have sq (s : S) : signed (z j) (g s) ^ 2 = g s ^ 2 := by
      unfold signed; split <;> simp
    simp only [sq] at tr
    change U z - observe (p (flipAt j z)) M (u z) ≤ 1/2 * V (flipAt j z) + _ + _ at tr
    rw [eq]
    linarith
  have total := sum_le_sum (s := univ) (fun z _ => step z)
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, Equiv.sum_comp, sum_const,
    card_univ, nsmul_eq_mul] at total
  unfold secondMoment
  rw [div_le_iff₀ (by positivity)]
  change ∑ z, V z ≤ _
  linarith

end Posterior


/-- Posterior-correlation lemma for k = 2m+t, t ∈ {0,1}. The smallness
condition uses α_eff/k = α/(2m). The two terms have constants 1728 and 24. -/
theorem approximate_posterior_correlation {m t : ℕ} (hm : 0 < m) (ht : t ≤ 1)
    {α ε δ : ℝ} (ha : 0 ≤ α) (ha' : α ≤ 1/4)
    {S : Type*} [MeasurableSpace S] {M : (Fin n → Alphabet m t) → Measure S}
    (priv : ProbApproxDP M HammingAdj ε δ) (he : ε ≤ 1)
    (small : n*α*ε/(2*m) ≤ 1/80)
    (g : Fin m → S → ℝ)
    (hg : ∀ j, IsPosterior (paninski t α) M j (g j)) :
    ∑ j, secondMoment (paninski t α) M (g j) ≤
      1728 * (n:ℝ)^2 * α^2 * ε^2 / (2*m+t) + 24*n*α*δ := by
  have htm : (t : ℝ) ≤ m := by exact_mod_cast ht.trans hm
  have hb : α/m ≤ 1/(2*(m:ℝ)+t) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have sm : 20*n*(2*α/m)*ε ≤ 1 := by
    rw [div_le_iff₀ (by positivity)] at small
    field_simp
    linarith
  have h := sum_le_sum (s := univ) (fun j _ =>
    posterior_coordinate priv he (by positivity) sm (paninski_law hm ha hb)
      j (paninski_shift t ha j) (hg j))
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  refine h.trans ?_
  calc
    _ = 576 * (n:ℝ)^2 * α^2 * ε^2 / m + 24*n*α*δ := by field_simp; ring
    _ ≤ _ := by
      apply add_le_add_left
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [mul_le_mul_of_nonneg_right htm
        (show 0 ≤ (n:ℝ)^2 * α^2 * ε^2 by positivity)]


section Poisson
open scoped NNReal

def mass (r : ℝ≥0) (i : ℕ) := Real.exp (-(r:ℝ)) * (r:ℝ)^i / i.factorial

lemma mass_sum (r : ℝ≥0) : HasSum (mass r) 1 := hasSum_one_poissonMeasure r

lemma mass_mean (r : ℝ≥0) : HasSum (fun i => mass r i * i) (r:ℝ) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [sum_range_one, Nat.cast_zero, mul_zero, sub_zero]
  convert (mass_sum r).mul_left (r:ℝ) using 1
  · funext i
    simp only [mass, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp
  · ring

lemma recip_sum (r : ℝ≥0) {v γ : ℝ} (hv : 1 ≤ v) (hg : 0 < γ) (k : ℕ) :
    HasSum (fun i => mass r i * (1 / (v+γ*i)^k))
      (∫ i, 1 / (v+γ*(i:ℕ))^k ∂poissonMeasure r) := by
  apply hasSum_integral_poissonMeasure
  refine Integrable.of_bound (Measurable.of_discrete.aestronglyMeasurable) 1 ?_
  apply Filter.Eventually.of_forall
  intro i
  have h : 1 ≤ v + γ*i := hv.trans (le_add_of_nonneg_right (by positivity))
  rw [Real.norm_eq_abs, abs_of_nonneg (by have := zero_lt_one.trans_le h; positivity)]
  exact div_le_self zero_le_one (one_le_pow₀ h)

lemma mass_shift_three (r : ℝ≥0) (i : ℕ) :
    (r:ℝ)^3 * mass r i =
      mass r (i+3) * ((i:ℝ)+1) * (i+2) * (i+3) := by
  simp only [mass, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_add]
  push_cast
  field_simp
  ring

set_option maxHeartbeats 800000 in
lemma poisson_cubic (r : ℝ≥0) {v γ : ℝ} (hv : 1 ≤ v) (hg : 0 < γ) (hg' : γ ≤ 1) :
    (γ*r)^3 * (∫ i, 1 / (v+γ*(i:ℕ))^3 ∂poissonMeasure r) ≤ 6 := by
  have h₁ := (recip_sum r hv hg 3).mul_left ((γ*r)^3)
  have h₂ := (mass_sum r).mul_left 6
  rw [← h₁.tsum_eq, ← mul_one (6:ℝ), ← h₂.tsum_eq]
  refine Summable.tsum_le_tsum_of_inj (fun i => i+3) (by intro i j h; exact Nat.add_right_cancel h)
    (fun i _ => by unfold mass; positivity) (fun i => ?_) h₁.summable h₂.summable
  have hv0 : 0 < v := by linarith
  have h : ((i:ℝ)+1)* (i+2)* (i+3) ≤ 6*((i:ℝ)+1)^3 := by
    linarith [show 0 ≤ (i:ℝ)^3 by positivity, sq_nonneg (i:ℝ), Nat.cast_nonneg (α := ℝ) i]
  have hpow : (γ*((i:ℝ)+1))^3 ≤ (v+γ*i)^3 := by gcongr; linarith
  have hi : γ^3 * (((i:ℝ)+1)* (i+2)* (i+3)) ≤ 6*(v+γ*i)^3 := by
    rw [mul_pow] at hpow
    linarith [mul_le_mul_of_nonneg_left h (pow_nonneg hg.le 3)]
  rw [mul_pow, ← mul_assoc, mul_assoc (γ^3), mass_shift_three]
  have hnn : 0 ≤ mass r (i+3) := by unfold mass; positivity
  field_simp
  linarith [mul_le_mul_of_nonneg_right hi hnn]

lemma poisson_recip_lower (r : ℝ≥0) {v γ : ℝ} (hv : 1 ≤ v) (hg : 0 < γ) :
    1/(v+γ*r) ≤ ∫ i, 1 / (v+γ*(i:ℕ)) ∂poissonMeasure r := by
  have hv0 : 0 < v := by linarith
  let a := v + γ*r
  have ha : 0 < a := by unfold a; positivity
  have h₁ := ((mass_sum r).mul_left ((2*a-v)/a^2)).sub
    ((mass_mean r).mul_left (γ/a^2))
  have h₂ := recip_sum r hv hg 1
  simp only [pow_one] at h₂
  have heq : (2*a-v)/a^2 * 1 - γ/a^2 * r = 1/(v+γ*r) := by
    unfold a; field_simp; ring
  rw [← heq, ← h₁.tsum_eq, ← h₂.tsum_eq]
  refine Summable.tsum_le_tsum (fun i => ?_) h₁.summable h₂.summable
  have hi : (2*a-v)/a^2 - γ/a^2 * i ≤ 1/(v+γ*i) := by
    field_simp
    linarith [sq_nonneg (a - (v+γ*i))]
  linarith [mul_le_mul_of_nonneg_right hi (show 0 ≤ mass r i by unfold mass; positivity)]

theorem poisson_factorial_decoupling (r : ℝ≥0) {v γ : ℝ}
    (hv : 1 ≤ v) (hg : 0 < γ) (hg' : γ ≤ 1) :
    γ*r * (∫ i, 1 / (v+γ*(i:ℕ))^3 ∂poissonMeasure r) ≤ 12/(v+γ*r) ∧
    12/(v+γ*r) ≤ 12 * (∫ i, 1 / (v+γ*(i:ℕ)) ∂poissonMeasure r) := by
  have hv0 : 0 < v := by linarith
  refine ⟨?_, by rw [show (12:ℝ)/(v+γ*r) = 12 * (1/(v+γ*r)) by ring]; exact mul_le_mul_of_nonneg_left (poisson_recip_lower r hv hg) (by norm_num)⟩
  let I := ∫ i, 1 / (v+γ*(i:ℕ))^3 ∂poissonMeasure r
  let x := γ*(r:ℝ)
  have hx : 0 ≤ x := by unfold x; positivity
  have hi : 0 ≤ I := integral_nonneg (fun _ => by positivity)
  change x * I ≤ 12/(v+x)
  rw [le_div_iff₀ (by positivity)]
  rcases le_total v x with h|h
  · have hb : x^3 * I ≤ 6 := poisson_cubic r hv hg hg'
    have h' : x*(v+x) ≤ 2*x^3 := by
      nlinarith [mul_le_mul_of_nonneg_left (hv.trans h) (sq_nonneg x)]
    linarith [mul_le_mul_of_nonneg_right h' hi]
  · have hb : v^3 * I ≤ 1 := by
      have h₁ := (recip_sum r hv hg 3).mul_left (v^3)
      change v^3 * (∫ i, 1 / (v+γ*(i:ℕ))^3 ∂poissonMeasure r) ≤ 1
      rw [← h₁.tsum_eq]
      refine le_trans ?_ (mass_sum r).tsum_eq.le
      refine Summable.tsum_le_tsum (fun i => ?_) h₁.summable (mass_sum r).summable
      have hn : 0 ≤ mass r i := by unfold mass; positivity
      have hp : v^3 ≤ (v+γ*i)^3 := by gcongr; exact le_add_of_nonneg_right (by positivity)
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left hp hn]
    have h' : x*(v+x) ≤ 2*v^3 := by
      nlinarith [mul_le_mul_of_nonneg_left hv (sq_nonneg v)]
    linarith [mul_le_mul_of_nonneg_right h' hi]

end Poisson


section Energy
def ψ (x y u v : ℤ) := |x-u| + |y-v| - |x-y| - |u-v|

theorem ψ_lipschitz (x y u v a b c d : ℤ) :
    |ψ x y u v - ψ a b c d| ≤ 2*(|x-a|+|y-b|+|u-c|+|v-d|) := by
  have aux (i j k l : ℤ) : abs (|i-j| - |k-l|) ≤ |i-k| + |j-l| := by
    refine (abs_abs_sub_abs_le _ _).trans ?_
    rw [show i-j-(k-l) = (i-k) - (j-l) by ring]
    exact abs_sub _ _
  unfold ψ
  have h₁ := abs_le.mp (aux x u a c)
  have h₂ := abs_le.mp (aux y v b d)
  have h₃ := abs_le.mp (aux x y a b)
  have h₄ := abs_le.mp (aux u v c d)
  apply abs_le.mpr
  constructor <;> linarith

theorem ψ_size (x y u v : ℤ) : |ψ x y u v| ≤ 2*(|x|+|y|+|u|+|v|) := by
  simpa [ψ] using ψ_lipschitz x y u v 0 0 0 0

/-- The signed mass difference multiplied by the tie multiplicity, in
the six-partition calculation of the MLR lemma. -/
theorem mlr_partition_nonneg (p q : ℤ → ℝ)
    (mlr : ∀ a b, a ≤ b → p b * q a ≤ q b * p a)
    {a b c d : ℤ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    0 ≤ 4*(p a*p b*q c*q d + q a*q b*p c*p d) -
      2*(p a*q b + q a*p b)*(p c*q d + q c*p d) := by
  linarith [mul_nonneg (sub_nonneg.mpr (mlr a c (hab.trans hbc)))
      (sub_nonneg.mpr (mlr b d (hbc.trans hcd))),
    mul_nonneg (sub_nonneg.mpr (mlr b c hbc))
      (sub_nonneg.mpr (mlr a d (hab.trans (hbc.trans hcd))))]

def hist (tag : Fin n → Fin 4) (x : Fin n → A) (s : Finset (Fin n)) (a : A) (b : Fin 4) : ℤ :=
  ∑ i ∈ s, if x i = a ∧ tag i = b then 1 else 0

def energyOn (tag : Fin n → Fin 4) (x : Fin n → A) (s : Finset (Fin n)) : ℤ :=
  ∑ a, ψ (hist tag x s a 0) (hist tag x s a 1) (hist tag x s a 2) (hist tag x s a 3)

lemma energy_insert (tag : Fin n → Fin 4) (x : Fin n → A) (s : Finset (Fin n))
    (i : Fin n) (hi : i ∉ s) :
    |energyOn tag x (insert i s) - energyOn tag x s| ≤ 2 := by
  unfold energyOn
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have eq : (∑ a : A, if x i = a then (2:ℤ) else 0) = 2 := by simp
  refine le_trans ?_ eq.le
  apply sum_le_sum
  intro a _
  refine (ψ_lipschitz _ _ _ _ _ _ _ _).trans ?_
  simp only [hist, sum_insert hi, add_sub_cancel_right]
  by_cases ha : x i = a
  · generalize tag i = b
    fin_cases b <;> norm_num [ha]
  · simp [ha]

omit [Fintype A] in
lemma adjacent_except {x y : Fin n → A} (h : HammingAdj x y) (hne : x ≠ y) :
    ∃ i, ∀ j, j ≠ i → x j = y j := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  refine ⟨i, fun j hj => ?_⟩
  by_contra hn
  unfold HammingAdj HammingDist hammingDist at h
  exact hj (Finset.card_le_one.mp h j (by simp [hn]) i (by simp [hi]))

theorem energy_sensitivity (tag : Fin n → Fin 4) (x y : Fin n → A) (h : HammingAdj x y) :
    |energyOn tag x univ - energyOn tag y univ| ≤ 4 := by
  by_cases he : x = y
  · simp [he]
  obtain ⟨i,hi⟩ := adjacent_except h he
  let s := univ.erase i
  have hs : i ∉ s := notMem_erase _ _
  have hx := energy_insert tag x s i hs
  have hy := energy_insert tag y s i hs
  have heq : energyOn tag x s = energyOn tag y s := by
    have hh (a : A) (b : Fin 4) : hist tag x s a b = hist tag y s a b := by
      exact sum_congr rfl fun j hj => by rw [hi j (mem_erase.mp hj).1]
    simp only [energyOn, hh]
  rw [show insert i s = univ from insert_erase (mem_univ i)] at hx hy
  rw [heq] at hx
  apply abs_le.mpr
  constructor <;> linarith [(abs_le.mp hx).1, (abs_le.mp hx).2, (abs_le.mp hy).1, (abs_le.mp hy).2]

def threshold (τ z : ℤ) := decide (τ ≤ z)

def energyTester (tag : Fin n → Fin 4) (τ : ℤ) {ε : ℝ} (he : 0 < ε)
    (x : Fin n → A) : Measure Bool :=
  (discLapMech (fun y => energyOn tag y univ) 4 (by decide) ε he x).toMeasure.map (threshold τ)

theorem energyTester_private (tag : Fin n → Fin 4) (τ : ℤ) {ε : ℝ} (he : 0 < ε) :
    ProbPureDP (energyTester (A := A) tag τ he) HammingAdj ε := by
  refine ⟨fun x => by unfold energyTester; rw [PMF.toMeasure_map _ _ Measurable.of_discrete]; infer_instance, he.le, ?_⟩
  exact (discLapMech_pureDP (Δ := 4) (by decide) he
    (energy_sensitivity (A := A) tag)).postprocess_map Measurable.of_discrete


theorem energyTester_error (tag : Fin n → Fin 4) (τ : ℤ) {ε : ℝ} (he : 0 < ε)
    (x : Fin n → A) (b : Bool) (t : ℕ)
    (margin : ∀ z : ℤ, |z| ≤ t → threshold τ (energyOn tag x univ + z) = b) :
    (energyTester tag τ he x).real {(!b)} ≤ Real.exp (-(ε/4)*t) := by
  have hp := discLapPMF_tail_le (show 0 < ε/(↑(4:ℕ) : ℝ) by positivity) t
  unfold energyTester discLapMech
  rw [Measure.real_def, Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
    ← PMF.toMeasure_map _ _ Measurable.of_discrete,
    Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
  have sub : (fun z => energyOn tag x univ + z) ⁻¹' (threshold τ ⁻¹' {(!b)}) ⊆
      {z : ℤ | (t:ℤ) < |z|} := by
    intro z hz
    change threshold τ (energyOn tag x univ + z) = (!b) at hz
    exact lt_of_not_ge fun h => by rw [margin z h] at hz; cases b <;> simp at hz
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono sub).trans hp)
  rw [ENNReal.toReal_ofReal (by positivity)] at ht
  simpa using ht

end Energy

section LowerBounds

/-- Type I and type II errors are the probabilities of true and false respectively. -/
def risk (p : A → ℝ) (M : (Fin n → A) → Measure Bool) (b : Bool) :=
  iid p n fun x => (M x).real {b}

omit [DecidableEq A] in
lemma risk_sum {p : A → ℝ} (hp : Law p) {M : (Fin n → A) → Measure Bool}
    (hM : ∀ x, IsProbabilityMeasure (M x)) :
    risk p M true + risk p M false = 1 := by
  have hb (x) : (M x).real {false} = -1 * (M x).real {true} + 1 := by
    have := hM x
    rw [show ({false} : Set Bool) = {true}ᶜ by ext b; cases b <;> simp,
      probReal_compl_eq_one_sub (measurableSet_singleton _)]
    ring
  unfold risk
  simp only [hb, iid_affine hp]
  ring

lemma iid_oscillation {p q : A → ℝ} (hp : Law p) (hq : Law q)
    {d c : ℝ} (hs : Shift p q d) {f : (Fin n → A) → ℝ}
    (h : ∀ x y, HammingAdj x y → f x - f y ≤ c) :
    iid p n f - iid q n f ≤ n*d*c := by
  induction n with
  | zero => simp [iid]
  | succ n ih =>
    let F (a : A) := iid q n (fun x => f (Fin.cons a x))
    have step := hs F c (fun a b => by
      unfold F
      rw [← iid_sub]
      exact (iid_le hq fun x => h _ _ (head_adj a b x)).trans (iid_const hq c).le)
    have h₁ : iid p (n+1) f ≤ avg p (fun a => 1 * F a + n*d*c) := by
      apply avg_le hp
      intro a
      rw [one_mul, add_comm (F a), ← sub_le_iff_le_add]
      exact ih fun _ _ hxy => h _ _ (cons_adj a hxy)
    rw [avg_affine hp] at h₁
    change iid p (n+1) f - avg q F ≤ _
    push_cast
    linarith

theorem private_testing_lower {p q : A → ℝ} (hp : Law p) (hq : Law q)
    {d ε δ : ℝ} (hs : Shift p q d) (he : ε ≤ 1)
    {M : (Fin n → A) → Measure Bool} (priv : ProbApproxDP M HammingAdj ε δ) :
    1 - n*d*(2*ε+δ) ≤ risk q M true + risk p M false := by
  have diff (x y) (h : HammingAdj x y) :
      (M x).real {true} - (M y).real {true} ≤ 2*ε+δ := by
    have := priv.1 y
    have hdp := priv.2.2.2 x y h {true} (measurableSet_singleton _)
    have r := ENNReal.toReal_mono (by finiteness) hdp
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal priv.2.2.1] at r
    have hy : (M y).real {true} ≤ 1 := measureReal_le_one
    have hy' : 0 ≤ (M y).real {true} := measureReal_nonneg
    change (M x).real {true} ≤ Real.exp ε * (M y).real {true} + δ at r
    nlinarith [exp_budget priv.2.1 he, priv.2.1]
  have hi : risk p M true - risk q M true ≤ n*d*(2*ε+δ) :=
    iid_oscillation hp hq hs diff
  linarith [risk_sum hp priv.1]


def tv (p q : A → ℝ) := (∑ a, |p a - q a|) / 2

def coin (a : ℝ) (b : Bool) := if b then a else 1-a

lemma coin_law {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) : Law (coin a) := by
  constructor
  · intro b; unfold coin; split <;> linarith
  · simp [coin]

lemma coin_tv (a b : ℝ) : tv (coin a) (coin b) = |a-b| := by
  simp only [tv, Fintype.sum_bool, coin, ↓reduceIte, Bool.false_eq_true, show 1-a-(1-b) = -(a-b) by ring, abs_neg]
  ring

lemma coin_shift {a b : ℝ} (hab : b ≤ a) : Shift (coin a) (coin b) (a-b) := by
  intro f c hc
  simp [avg, coin]
  linarith [mul_le_mul_of_nonneg_left (hc true false) (sub_nonneg.mpr hab)]

theorem uniformity_lower {α ε δ : ℝ} (ha : 0 ≤ α) (ha' : α ≤ 1/4) (he : ε ≤ 1)
    {M : (Fin n → Bool) → Measure Bool} (priv : ProbApproxDP M HammingAdj ε δ)
    (h₀ : risk (coin (1/2)) M true ≤ 1/3)
    (h₁ : ∀ p, Law p → α ≤ tv p (coin (1/2)) → risk p M false ≤ 1/3) :
    1/3 ≤ n*α*(2*ε+δ) := by
  have hp := coin_law (a := 1/2+α) (by linarith) (by linarith)
  have h := private_testing_lower hp (coin_law (a := 1/2) (by norm_num) (by norm_num))
    (coin_shift (by linarith)) he priv
  have hx := h₁ _ hp (by rw [coin_tv, add_sub_cancel_left, abs_of_nonneg ha])
  linarith

/- Adding an arbitrary fixed first sample block preserves replacement adjacency. -/
omit [Fintype A] in
lemma append_adj {r : ℕ} (u : Fin r → A) {x y : Fin n → A} (h : HammingAdj x y) :
    HammingAdj (Fin.append u x) (Fin.append u y) := by
  unfold HammingAdj HammingDist hammingDist at *
  simp only [card_filter, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
    ne_eq, not_true_eq_false, ↓reduceIte, sum_const_zero, zero_add] at *
  exact h

def pairRisk {r : ℕ} (p q : A → ℝ) (M : (Fin (r+n) → A) → Measure Bool) (b : Bool) :=
  iid p r fun u => risk q (fun x => M (Fin.append u x)) b

theorem unequal_closeness_lower {r : ℕ} {α ε δ : ℝ}
    (ha : 0 ≤ α) (ha' : α ≤ 1/4) (he : ε ≤ 1)
    {M : (Fin (r+n) → Bool) → Measure Bool} (priv : ProbApproxDP M HammingAdj ε δ)
    (h₀ : ∀ p, Law p → pairRisk (r := r) (n := n) p p M true ≤ 1/3)
    (h₁ : ∀ p q, Law p → Law q → α ≤ tv p q →
      pairRisk (r := r) (n := n) p q M false ≤ 1/3) :
    1/3 ≤ n*α*(2*ε+δ) := by
  have hp := coin_law (a := 0) le_rfl zero_le_one
  have hq := coin_law ha (by linarith)
  have hf := h₀ _ hp
  have hg := h₁ _ _ hp hq (by rw [coin_tv, zero_sub, abs_neg, abs_of_nonneg ha])
  let F (u : Fin r → Bool) := risk (n := n) (coin 0) (fun x => M (Fin.append u x)) true
  let G (u : Fin r → Bool) := risk (n := n) (coin α) (fun x => M (Fin.append u x)) false
  have aux (u : Fin r → Bool) : 1 - n*α*(2*ε+δ) ≤ F u - (-1 * G u + 0) := by
    have pr : ProbApproxDP (fun x : Fin n → Bool => M (Fin.append u x)) HammingAdj ε δ :=
      ⟨fun _ => priv.1 _, priv.2.1, priv.2.2.1, fun _ _ h => priv.2.2.2 _ _ (append_adj u h)⟩
    simpa [F, G] using private_testing_lower hq hp (coin_shift ha) he pr
  have h := iid_le hp aux
  rw [iid_const hp, iid_sub, iid_affine hp] at h
  change iid _ _ F ≤ _ at hf
  change iid _ _ G ≤ _ at hg
  linarith

def diagonal (a : ℝ) (x : Bool × Bool) := if x.1 = x.2 then coin a x.1 else 0
def product (p q : Bool → ℝ) (x : Bool × Bool) := p x.1 * q x.2

lemma diagonal_law {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) : Law (diagonal a) := by
  constructor
  · intro x; unfold diagonal; split
    · exact (coin_law ha ha').1 _
    · exact le_rfl
  · simp [Fintype.sum_prod_type, diagonal, coin]

lemma diagonal_far {α : ℝ} (ha : 0 ≤ α) (ha' : α ≤ 1/4)
    {p q : Bool → ℝ} (hp : Law p) (hq : Law q) :
    α ≤ tv (diagonal (2*α)) (product p q) := by
  have sp := hp.2
  have sq := hq.2
  simp at sp sq
  have unit : p true*q true + p true*q false + p false*q true + p false*q false = 1 := by
    nlinarith [congrArg (fun x => x * (q true + q false)) sp]
  simp [tv, Fintype.sum_prod_type, diagonal, coin, product]
  have u := mul_nonneg (hp.1 true) (hq.1 false)
  have v := mul_nonneg (hp.1 false) (hq.1 true)
  have h₁ := le_abs_self (2*α - p true*q true)
  have h₂ := le_abs_self (1-2*α - p false*q false)
  have h₃ := neg_le_abs (2*α - p true*q true)
  have h₄ := neg_le_abs (1-2*α - p false*q false)
  rw [abs_of_nonneg (hp.1 true), abs_of_nonneg (hp.1 false), abs_of_nonneg (hq.1 true), abs_of_nonneg (hq.1 false)]
  by_contra! h
  have a : α < p true*q true := by linarith
  have b : α < p false*q false := by linarith
  have c : p true*q false + p false*q true < α := by linarith
  have hd := mul_lt_mul_of_pos_left a (ha.trans_lt b)
  nlinarith [sq_nonneg (p true*q false - p false*q true),
    mul_le_mul_of_nonneg_right b.le ha,
    mul_self_le_mul_self (add_nonneg u v) c.le]

theorem independence_lower {α ε δ : ℝ} (ha : 0 ≤ α) (ha' : α ≤ 1/4) (he : ε ≤ 1)
    {M : (Fin n → Bool × Bool) → Measure Bool} (priv : ProbApproxDP M HammingAdj ε δ)
    (h₀ : ∀ p q, Law p → Law q → risk (product p q) M true ≤ 1/3)
    (h₁ : ∀ P, Law P → (∀ p q, Law p → Law q → α ≤ tv P (product p q)) →
      risk P M false ≤ 1/3) : 1/3 ≤ n*(2*α)*(2*ε+δ) := by
  have hp := coin_law (a := 0) le_rfl zero_le_one
  have hf := h₀ _ _ hp hp
  rw [show product (coin 0) (coin 0) = diagonal 0 by
    funext ⟨x,y⟩; cases x <;> cases y <;> simp [product, diagonal, coin]] at hf
  have hq := diagonal_law (a := 2*α) (by linarith) (by linarith)
  have hg := h₁ _ hq (fun _ _ => diagonal_far ha ha')
  have hs : Shift (diagonal (2*α)) (diagonal 0) (2*α) := by
    intro f c hc
    simp [avg, Fintype.sum_prod_type, diagonal, coin]
    linarith [mul_le_mul_of_nonneg_left (hc (true,true) (false,false)) ha]
  linarith [private_testing_lower hq (diagonal_law le_rfl zero_le_one) hs he priv]

end LowerBounds


section MeanTest

def score (f : A → ℝ) (x : Fin n → A) := ∑ i, f (x i)

omit [Fintype A] [DecidableEq A] in
lemma score_cons (f : A → ℝ) (a : A) (x : Fin n → A) :
    score f (Fin.cons a x) = f a + score f x := by simp [score, Fin.sum_univ_succ]

omit [DecidableEq A] in
lemma centered_moments {p f : A → ℝ} (hp : Law p) (hz : avg p f = 0)
    (hf : ∀ a, |f a| ≤ 2) (n : ℕ) :
    iid p n (score f) = 0 ∧ iid p n (fun x => score f x ^ 2) ≤ 4*n := by
  induction n with
  | zero => simp [iid, score]
  | succ n ih =>
    constructor
    · simp only [iid, score_cons]
      have h (a : A) : iid p n (fun x => f a + score f x) = f a := by
        simpa [ih.1, add_comm] using iid_affine (n := n) hp (score f) 1 (f a)
      simpa only [h] using (show avg p (fun a => f a) = 0 from hz)
    · have h (a : A) : iid p n (fun x => (f a + score f x)^2) ≤ 4*((n:ℝ)+1) := by
        have eq : (fun x : Fin n → A => (f a + score f x)^2) =
            fun x => score f x ^ 2 - ((-2*f a)*score f x + -(f a ^ 2)) := by
          funext x; ring
        rw [eq, iid_sub, iid_affine hp, ih.1]
        nlinarith [ih.2, hf a, abs_nonneg (f a), sq_abs (f a)]
      simp only [iid, score_cons, Nat.cast_add, Nat.cast_one]
      refine (avg_le hp h).trans ?_
      simp [avg, ← sum_mul, hp.2]

omit [DecidableEq A] in
theorem score_mse {p f : A → ℝ} (hp : Law p) (hf : ∀ a, |f a| ≤ 1) (n : ℕ) :
    iid p n (fun x => (score f x - n*avg p f)^2) ≤ 4*n := by
  have hm : |avg p f| ≤ 1 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (sum_le_sum (g := p) (fun a _ => ?_)) hp.2.le
    rw [abs_mul, abs_of_nonneg (hp.1 _)]
    exact mul_le_of_le_one_right (hp.1 a) (hf a)
  let g (a : A) := f a - avg p f
  have hg : avg p g = 0 := by
    simpa [g, sub_eq_add_neg] using avg_affine hp f 1 (-avg p f)
  have he (x : Fin n → A) : score g x = score f x - n*avg p f := by
    simp [score, g, sum_sub_distrib]
  simp only [← he]
  exact (centered_moments hp hg (fun a => (abs_sub _ _).trans (by linarith [hf a])) n).2

omit [Fintype A] in
lemma score_sensitivity {f : A → ℝ} (hf : ∀ a, |f a| ≤ 1)
    {x y : Fin n → A} (h : HammingAdj x y) : |score f x - score f y| ≤ 2 := by
  by_cases he : x = y
  · simp [he]
  obtain ⟨i,hi⟩ := adjacent_except h he
  unfold score
  rw [← sum_sub_distrib, sum_eq_single i]
  · exact (abs_sub _ _).trans (by linarith [hf (x i), hf (y i)])
  · intro j _ hj; rw [hi j hj, sub_self]
  · simp

def rejectProb (B s : ℝ) := 1/6 + 2/3 * min 1 (2*|s|/B)

lemma reject_bounds {B : ℝ} (hb : 0 < B) (s : ℝ) :
    1/6 ≤ rejectProb B s ∧ rejectProb B s ≤ 5/6 := by
  unfold rejectProb
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · linarith [min_le_left (1:ℝ) (2*|s|/B)]

def meanPMF (f : A → ℝ) {B : ℝ} (hb : 0 < B) (x : Fin n → A) : PMF Bool :=
  PMF.ofFintype (fun b => ENNReal.ofReal (coin (rejectProb B (score f x)) b)) (by
    obtain ⟨h,h'⟩ := reject_bounds hb (score f x)
    have law := coin_law (a := rejectProb B (score f x)) (by linarith) (by linarith)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ => law.1 b), law.2, ENNReal.ofReal_one])

def meanTest (f : A → ℝ) {B : ℝ} (hb : 0 < B) (x : Fin n → A) :=
  (meanPMF f hb x).toMeasure

omit [Fintype A] [DecidableEq A] in
lemma meanPMF_real (f : A → ℝ) {B : ℝ} (hb : 0 < B) (x : Fin n → A) (b : Bool) :
    (meanPMF f hb x b).toReal = coin (rejectProb B (score f x)) b := by
  obtain ⟨h,h'⟩ := reject_bounds hb (score f x)
  exact ENNReal.toReal_ofReal
    ((coin_law (a := rejectProb B (score f x)) (by linarith) (by linarith)).1 b)

lemma reject_diff {B ε x y : ℝ} (hb : 0 < B) (he : 0 ≤ ε) (hs : 16 ≤ B*ε)
    (h : |x-y| ≤ 2) : rejectProb B x - rejectProb B y ≤ ε/6 := by
  have hi : 2*|x|/B ≤ 2*|y|/B + ε/4 := by
    have ha := (abs_abs_sub_abs_le x y).trans h
    field_simp
    linarith [(abs_le.mp ha).2]
  have hm : min 1 (2*|x|/B) ≤ min 1 (2*|y|/B) + ε/4 := by
    rw [← min_add_add_right]
    exact le_min ((min_le_left _ _).trans (by linarith)) ((min_le_right _ _).trans hi)
  unfold rejectProb
  linarith

omit [Fintype A] in
theorem meanTest_private {f : A → ℝ} (hf : ∀ a, |f a| ≤ 1)
    {B ε : ℝ} (hb : 0 < B) (he : 0 ≤ ε) (hs : 16 ≤ B*ε) :
    ProbPureDP (meanTest (n := n) f hb) HammingAdj ε := by
  refine ⟨fun _ => by unfold meanTest; infer_instance, he, pureDP_pmf_of_real ?_⟩
  intro x y h b
  rw [meanPMF_real, meanPMF_real]
  have hl : 1/6 ≤ coin (rejectProb B (score f y)) b := by
    obtain ⟨h₁,h₂⟩ := reject_bounds hb (score f y)
    cases b <;> simp [coin] <;> linarith
  have hh : coin (rejectProb B (score f x)) b - coin (rejectProb B (score f y)) b ≤ ε/6 := by
    cases b
    · simp [coin]
      linarith [reject_diff hb he hs (score_sensitivity hf (hammingAdj_symm h))]
    · exact reject_diff hb he hs (score_sensitivity hf h)
  nlinarith [mul_le_mul_of_nonneg_left hl he,
    mul_le_mul_of_nonneg_right (Real.add_one_le_exp ε) (show 0 ≤ coin
      (rejectProb B (score f y)) b by linarith)]


lemma quadratic_envelope {B : ℝ} (hb : 0 < B) (s μ : ℝ) (b : Bool)
    (h : if b then μ = 0 else B ≤ |μ|) :
    coin (rejectProb B s) b ≤ 8/B^2 * (s-μ)^2 + 1/4 := by
  cases b
  · change B ≤ |μ| at h
    change 1 - rejectProb B s ≤ _
    rcases le_total B (2*|s|) with h₁|h₁
    · unfold rejectProb
      rw [min_eq_left ((one_le_div hb).mpr h₁)]
      linarith [show 0 ≤ 8/B^2 * (s-μ)^2 by positivity]
    · have h₂ : B ≤ 2*|s-μ| := by
        linarith [(abs_le.mp (abs_abs_sub_abs_le s μ)).1]
      have h₃ := (reject_bounds hb s).1
      have h₄ := pow_le_pow_left₀ hb.le h₂ 2
      rw [mul_pow, sq_abs] at h₄
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right h₃ (sq_nonneg B)]
  · change μ = 0 at h
    subst μ
    change rejectProb B s ≤ _
    refine le_trans (b := 1/6 + 2/3*(2*|s|/B)) ?_ ?_
    · unfold rejectProb; linarith [min_le_right (1:ℝ) (2*|s|/B)]
    · field_simp
      nlinarith [sq_nonneg (B - 8*|s|), sq_abs s, sq_nonneg s]

omit [DecidableEq A] in
theorem meanTest_error {p f : A → ℝ} (hp : Law p) (hf : ∀ a, |f a| ≤ 1)
    {B : ℝ} (hb : 0 < B) (hs : 384*(n:ℝ) ≤ B^2) (b : Bool)
    (h : if b then n*avg p f = 0 else B ≤ |n*avg p f|) :
    risk (n := n) p (meanTest f hb) b ≤ 1/3 := by
  calc
    _ ≤ iid p n (fun x => 8/B^2 * (score f x - n*avg p f)^2 + 1/4) := by
      apply iid_le hp
      intro x
      rw [meanTest, Measure.real_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        meanPMF_real]
      exact quadratic_envelope hb _ _ b h
    _ = _ := iid_affine hp (fun x => (score f x - n*avg p f)^2) _ _
    _ ≤ 8/B^2 * (4*n) + 1/4 := by gcongr; exact score_mse hp hf n
    _ ≤ 1/3 := by field_simp; linarith

def bias (b : Bool) : ℝ := if b then 1/2 else -1/2

theorem uniformity_upper {α ε : ℝ} (ha : 0 < α) (he : 0 ≤ ε)
    (hs : 384 ≤ n*α^2) (hd : 16 ≤ n*α*ε) :
    ∃ M : (Fin n → Bool) → Measure Bool, ProbPureDP M HammingAdj ε ∧
      risk (coin (1/2)) M true ≤ 1/3 ∧
      ∀ p, Law p → α ≤ tv p (coin (1/2)) → risk p M false ≤ 1/3 := by
  have hn : 0 < (n:ℝ) := by by_contra! h; nlinarith [mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg α)]
  have hb : 0 < n*α := by positivity
  have ht : 384*(n:ℝ) ≤ (n*α)^2 := by nlinarith [mul_le_mul_of_nonneg_left hs hn.le]
  have hf : ∀ b, |bias b| ≤ 1 := by intro b; cases b <;> norm_num [bias]
  refine ⟨meanTest bias hb, meanTest_private hf hb he hd,
    meanTest_error (coin_law (by norm_num) (by norm_num)) hf hb ht true ?_, ?_⟩
  · norm_num [avg, coin, bias]
  intro p hp h
  apply meanTest_error hp hf hb ht false
  have hsum := hp.2
  simp at hsum
  have eq : p = coin (p true) := by
    funext b; cases b <;> simp [coin]; linarith
  have htv : α ≤ |p true - 1/2| := by simpa only [coin_tv] using
    (show α ≤ tv (coin (p true)) (coin (1/2)) from eq ▸ h)
  have heq : avg p bias = p true - 1/2 := by simp [avg, bias]; linarith
  change n*α ≤ |n*avg p bias|
  rw [heq, abs_mul, abs_of_pos hn]
  exact mul_le_mul_of_nonneg_left htv hn.le

end MeanTest


section Paired

def independentPair (p q : A → ℝ) (x : A × A) := p x.1 * q x.2

omit [DecidableEq A] in
lemma independentPair_law {p q : A → ℝ} (hp : Law p) (hq : Law q) :
    Law (independentPair p q) := by
  refine ⟨fun x => mul_nonneg (hp.1 _) (hq.1 _), ?_⟩
  simp [independentPair, Fintype.sum_prod_type, ← mul_sum, hq.2, hp.2]

def contrast (x : Bool × Bool) := bias x.1 - bias x.2

lemma contrast_mean {p q : Bool → ℝ} (hp : Law p) (hq : Law q) :
    |avg (independentPair p q) contrast| = tv p q := by
  have sp := hp.2
  have sq := hq.2
  simp at sp sq
  have e : avg (independentPair p q) contrast = p true - q true := by
    simp [avg, independentPair, Fintype.sum_prod_type, contrast, bias]
    nlinarith [congrArg (fun x => x*q true) sp, congrArg (fun x => p true*x) sq]
  rw [e]
  have h : p false - q false = -(p true - q true) := by linarith
  simp only [tv, Fintype.sum_bool, h, abs_neg]
  ring

/-- Each row contains an independent draw from each source. -/
theorem paired_closeness_upper {α ε : ℝ} (ha : 0 < α) (he : 0 ≤ ε)
    (hs : 384 ≤ n*α^2) (hd : 16 ≤ n*α*ε) :
    ∃ M : (Fin n → Bool × Bool) → Measure Bool, ProbPureDP M HammingAdj ε ∧
      (∀ p, Law p → risk (independentPair p p) M true ≤ 1/3) ∧
      ∀ p q, Law p → Law q → α ≤ tv p q → risk (independentPair p q) M false ≤ 1/3 := by
  have hn : 0 < (n:ℝ) := by by_contra! h; nlinarith [mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg α)]
  have hb : 0 < n*α := by positivity
  have ht : 384*(n:ℝ) ≤ (n*α)^2 := by nlinarith [mul_le_mul_of_nonneg_left hs hn.le]
  have hf : ∀ b, |contrast b| ≤ 1 := by
    rintro ⟨a,b⟩; cases a <;> cases b <;> norm_num [contrast, bias]
  refine ⟨meanTest contrast hb, meanTest_private hf hb he hd, ?_, ?_⟩
  · intro p hp
    apply meanTest_error (independentPair_law hp hp) hf hb ht true
    have hz := contrast_mean hp hp
    simp [tv] at hz
    simp [hz]
  · intro p q hp hq h
    apply meanTest_error (independentPair_law hp hq) hf hb ht false
    simp only [Bool.false_eq_true, ↓reduceIte, abs_mul, abs_of_pos hn, contrast_mean hp hq]
    exact mul_le_mul_of_nonneg_left h hn.le

abbrev Cell := Bool × Bool

def covarianceScore (x : Cell × Cell) : ℝ :=
  (if x.1.1 && x.1.2 then 1 else 0) - (if x.1.1 && x.2.2 then 1 else 0)

def det (p : Cell → ℝ) := p (true,true)*p (false,false) - p (true,false)*p (false,true)

lemma covariance_mean (p : Cell → ℝ) :
    avg (independentPair p p) covarianceScore = det p := by
  simp [avg, Fintype.sum_prod_type, independentPair, covarianceScore, det]
  ring

lemma far_det {p : Cell → ℝ} (hp : Law p) {α : ℝ}
    (h : ∀ u v, Law u → Law v → α ≤ tv p (product u v)) :
    α ≤ 2*|det p| := by
  let u := fun a => p (a,true) + p (a,false)
  let v := fun b => p (true,b) + p (false,b)
  have sp := hp.2
  simp [Fintype.sum_prod_type] at sp
  have hu : Law u := ⟨fun _ => add_nonneg (hp.1 _) (hp.1 _), by simp [u]; linarith⟩
  have hv : Law v := ⟨fun _ => add_nonneg (hp.1 _) (hp.1 _), by simp [v]; linarith⟩
  have eq (a b : Bool) : p (a,b) - product u v (a,b) =
      if a = b then det p else -det p := by
    have aux := congrArg (fun z => p (a,b)*z) sp
    cases a <;> cases b <;> simp [product, u, v, det] at aux ⊢ <;> linarith
  refine (h u v hu hv).trans ?_
  simp [tv, Fintype.sum_prod_type, eq]
  linarith

theorem paired_independence_upper {α ε : ℝ} (ha : 0 < α) (he : 0 ≤ ε)
    (hs : 1536 ≤ n*α^2) (hd : 32 ≤ n*α*ε) :
    ∃ M : (Fin n → Cell × Cell) → Measure Bool, ProbPureDP M HammingAdj ε ∧
      (∀ u v, Law u → Law v →
        risk (independentPair (product u v) (product u v)) M true ≤ 1/3) ∧
      ∀ p, Law p → (∀ u v, Law u → Law v → α ≤ tv p (product u v)) →
        risk (independentPair p p) M false ≤ 1/3 := by
  have hn : 0 < (n:ℝ) := by by_contra! h; nlinarith [mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg α)]
  have hb : 0 < n*α/2 := by positivity
  have ht : 384*(n:ℝ) ≤ (n*α/2)^2 := by nlinarith [mul_le_mul_of_nonneg_left hs hn.le]
  have hf : ∀ b, |covarianceScore b| ≤ 1 := by
    intro b; unfold covarianceScore; split_ifs <;> norm_num
  refine ⟨meanTest covarianceScore hb, meanTest_private hf hb he (by linarith), ?_, ?_⟩
  · intro u v hu hv
    have hp : Law (product u v) := independentPair_law hu hv
    apply meanTest_error (independentPair_law hp hp) hf hb ht true
    change (n:ℝ) * avg _ _ = 0
    rw [covariance_mean]
    unfold det product
    ring
  · intro p hp h
    apply meanTest_error (independentPair_law hp hp) hf hb ht false
    simp only [Bool.false_eq_true, ↓reduceIte, abs_mul, abs_of_pos hn, covariance_mean]
    linarith [mul_le_mul_of_nonneg_left (far_det hp h) hn.le]

end Paired


section Unequal

omit [DecidableEq A] in
lemma iid_avg (p q : A → ℝ) (F : (Fin n → A) → A → ℝ) :
    iid p n (fun x => avg q (F x)) = avg q (fun b => iid p n (fun x => F x b)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [iid, ih]
    unfold avg
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [DecidableEq A] in
lemma iid_zip {r : ℕ} (hr : n ≤ r) {p : A → ℝ} (hp : Law p) (q : A → ℝ)
    (F : (Fin n → A × A) → ℝ) :
    iid p r (fun x => iid q n (fun y => F (fun i => (x (Fin.castLE hr i), y i)))) =
      iid (independentPair p q) n F := by
  induction n generalizing r with
  | zero =>
    simp only [iid]
    have eq (x : Fin r → A) : (fun i : Fin 0 => (x (Fin.castLE hr i), Fin.elim0 i)) =
        (Fin.elim0 : Fin 0 → A × A) := by funext i; exact Fin.elim0 i
    simp only [eq, iid_const hp]
  | succ n ih =>
    cases r with
    | zero => omega
    | succ r =>
      let h := Nat.le_of_succ_le_succ hr
      have eq (a b : A) (x : Fin r → A) (y : Fin n → A) :
          (fun i => ((Fin.cons a x : Fin (r+1) → A) (Fin.castLE hr i), (Fin.cons b y : Fin (n+1) → A) i)) =
          (Fin.cons (a,b) (fun i => (x (Fin.castLE h i), y i)) : Fin (n+1) → A × A) := by
        funext i
        cases i using Fin.cases <;> simp [Fin.castLE_succ]
      simp only [iid, eq]
      unfold avg at *
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun a _ => ?_
      dsimp only
      rw [show (fun x : Fin r → A => ∑ b, q b * iid q n (fun y =>
          F (Fin.cons (a,b) (fun i => (x (Fin.castLE h i), y i))))) =
          (fun x => avg q (fun b => iid q n (fun y =>
          F (Fin.cons (a,b) (fun i => (x (Fin.castLE h i), y i)))))) from rfl, iid_avg]
      unfold avg
      rw [mul_sum]
      apply sum_congr rfl
      intro b _
      dsimp only
      rw [ih h (fun u => F (Fin.cons (a,b) u))]
      simp [independentPair, mul_assoc]

def zipBlocks {r : ℕ} (hr : n ≤ r) (x : Fin (r+n) → A) (i : Fin n) : A × A :=
  (x (Fin.castAdd n (Fin.castLE hr i)), x (Fin.natAdd r i))

omit [Fintype A] in
lemma zipBlocks_adj {r : ℕ} (hr : n ≤ r) {x y : Fin (r+n) → A} (h : HammingAdj x y) :
    HammingAdj (zipBlocks hr x) (zipBlocks hr y) := by
  unfold HammingAdj HammingDist hammingDist at *
  have he (i j) (hi : x i ≠ y i) (hj : x j ≠ y j) : i.val = j.val :=
    congrArg Fin.val (card_le_one.mp h i (by simp [hi]) j (by simp [hj]))
  rw [card_le_one]
  intro i hi j hj
  simp only [mem_filter, mem_univ, true_and, zipBlocks, ne_eq, Prod.mk.injEq, not_and_or] at hi hj
  rcases hi with hi|hi <;> rcases hj with hj|hj <;>
    have H := he _ _ hi hj <;> simp at H <;> omega

omit [DecidableEq A] in
lemma pairRisk_zip {r : ℕ} (hr : n ≤ r) {p : A → ℝ} (hp : Law p) (q : A → ℝ)
    (M : (Fin n → A × A) → Measure Bool) (b : Bool) :
    pairRisk (r := r) (n := n) p q (fun x => M (zipBlocks hr x)) b =
      risk (independentPair p q) M b := by
  unfold pairRisk risk
  unfold zipBlocks
  simp only [Fin.append_left, Fin.append_right]
  exact iid_zip hr hp q (fun u => (M u).real {b})

theorem unequal_closeness_upper {r : ℕ} (hr : n ≤ r) {α ε : ℝ} (ha : 0 < α) (he : 0 ≤ ε)
    (hs : 384 ≤ n*α^2) (hd : 16 ≤ n*α*ε) :
    ∃ M : (Fin (r+n) → Bool) → Measure Bool, ProbPureDP M HammingAdj ε ∧
      (∀ p, Law p → pairRisk (r := r) (n := n) p p M true ≤ 1/3) ∧
      ∀ p q, Law p → Law q → α ≤ tv p q →
        pairRisk (r := r) (n := n) p q M false ≤ 1/3 := by
  obtain ⟨M,pr,h₀,h₁⟩ := paired_closeness_upper ha he hs hd
  refine ⟨fun x => M (zipBlocks hr x), ⟨fun _ => pr.1 _, he,
    fun _ _ h => pr.2.2 _ _ (zipBlocks_adj hr h)⟩, ?_, ?_⟩
  · intro p hp; rw [pairRisk_zip hr hp]; exact h₀ p hp
  · intro p q hp hq h; rw [pairRisk_zip hr hp]; exact h₁ p q hp hq h

end Unequal


section Local

omit [DecidableEq A] in
lemma iid_sum (p : A → ℝ) (F : (Fin n → A) → ℝ) :
    iid p n F = ∑ x, (∏ i, p (x i)) * F x := by
  induction n with
  | zero =>
    rw [Fintype.sum_unique]
    simp [iid, Subsingleton.elim (default : Fin 0 → A) Fin.elim0]
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => A)), Fintype.sum_prod_type]
    simp only [iid, avg, ih, mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun x _ => ?_
    change p a * ((∏ i, p (x i)) * F (Fin.cons a x)) =
      (∏ i, p ((Fin.cons a x : Fin (n+1) → A) i)) * F (Fin.cons a x)
    simp [Fin.prod_univ_succ, mul_assoc]

def reports (ε : ℝ) (x : Fin n → Bool) : Measure (Fin n → Bool) :=
  Measure.pi fun i => (rrBoolPMF ε (x i)).toMeasure

set_option maxHeartbeats 800000 in
theorem reports_private {ε : ℝ} (he : 0 ≤ ε) :
    ProbPureDP (reports (n := n) ε) HammingAdj ε := by
  refine ⟨fun _ => by unfold reports; infer_instance, he, ?_⟩
  refine PureDP.parallel_pi (α := Fin n → Bool) (Adj := HammingAdj) (B := fun _ : Fin n => Bool) (β := fun _ => Bool)
    (AdjB := fun _ _ _ => True) (fun j x => x j) ?_
    (fun _ b => (rrBoolPMF ε b).toMeasure) he (fun _ => rrBoolPMF_pureDP he)
  intro x y h
  by_cases hx : x = y
  · exact Or.inl (fun _ => by rw [hx])
  obtain ⟨i,hi⟩ := adjacent_except h hx
  exact Or.inr ⟨i,trivial,hi⟩

def intrusion (τ : ℕ) (y : Fin n → Bool) : ℝ :=
  ∑ i, if i.val < τ then bias (y i) else 0

def verdict (B : ℝ) (y : Fin n → Bool) := decide (B ≤ |score bias y|)

def panView (ε B : ℝ) (τ : ℕ) (x : Fin n → Bool) : Measure (ℝ × Bool) :=
  (reports ε x).map (fun y => (intrusion τ y, verdict B y))

def localTest (ε B : ℝ) (x : Fin n → Bool) : Measure Bool :=
  (reports ε x).map (verdict B)

def shuffleCount (ε : ℝ) (H : Finset (Fin n)) (x : Fin n → Bool) : Measure ℕ :=
  (reports ε x).map fun y => (H.filter (fun i => y i)).card

lemma reports_map_private {ε : ℝ} (he : 0 ≤ ε) {Y : Type*} [MeasurableSpace Y]
    (f : (Fin n → Bool) → Y) :
    ProbPureDP (fun x => (reports ε x).map f) HammingAdj ε := by
  exact ⟨fun x => (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr
    ((reports_private he).1 x), he, (reports_private he).2.2.postprocess_map Measurable.of_discrete⟩

theorem panView_private {ε : ℝ} (he : 0 ≤ ε) (B : ℝ) (τ : ℕ) :
    ProbPureDP (panView (n := n) ε B τ) HammingAdj ε :=
  reports_map_private he _

/-- A shuffled multiset of bits of known size is specified by its number of ones. -/
theorem robust_shuffle_private {ε : ℝ} (he : 0 ≤ ε) (H : Finset (Fin n)) :
    ProbPureDP (shuffleCount ε H) HammingAdj ε := reports_map_private he _

lemma pan_final (ε B : ℝ) (τ : ℕ) (x : Fin n → Bool) :
    (panView ε B τ x).map Prod.snd = localTest ε B x := by
  rw [panView, Measure.map_map measurable_snd Measurable.of_discrete]
  rfl

lemma shuffle_final (ε B : ℝ) (x : Fin n → Bool) :
    (shuffleCount ε univ x).map (fun c : ℕ => decide (B ≤ |(c:ℝ) - n/2|)) =
      localTest ε B x := by
  rw [shuffleCount, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  unfold localTest
  congr 1
  funext y
  have eq : score bias y = ((univ.filter (fun i => y i)).card:ℝ) - n/2 := by
    have e (b : Bool) : bias b = (if b then 1 else 0) - 1/2 := by
      cases b <;> norm_num [bias]
    simp only [score, e, sum_sub_distrib, sum_boole, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  simp [verdict, eq]

def channel (ε : ℝ) (p : Bool → ℝ) (b : Bool) :=
  ∑ a, p a * (rrBoolPMF ε a b).toReal

lemma local_risk (ε B : ℝ) (p : Bool → ℝ) (b : Bool) :
    risk (n := n) p (localTest ε B) b =
      iid (channel ε p) n (fun y => if verdict B y = b then 1 else 0) := by
  have point (x : Fin n → Bool) :
      (localTest ε B x).real {b} =
      ∑ y : Fin n → Bool, (∏ i, (rrBoolPMF ε (x i) (y i)).toReal) *
        (if verdict B y = b then 1 else 0) := by
    have := (show IsProbabilityMeasure (reports ε x) by unfold reports; infer_instance)
    rw [Measure.real_def, localTest, Measure.map_apply Measurable.of_discrete
      (measurableSet_singleton _)]
    rw [show (verdict B (n := n)) ⁻¹' {b} =
      (↑(univ.filter (fun y : Fin n → Bool => verdict B y = b)) : Set (Fin n → Bool)) by ext; simp,
      ← sum_measure_singleton, ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _), sum_filter]
    refine sum_congr rfl fun y _ => ?_
    rw [reports, Measure.pi_singleton, ENNReal.toReal_prod]
    simp [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rw [risk, iid_sum, iid_sum]
  simp only [point, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  unfold channel
  rw [Fintype.prod_sum, sum_mul]
  apply sum_congr rfl
  intro x _
  rw [prod_mul_distrib, mul_assoc]


lemma channel_stats (ε : ℝ) {p : Bool → ℝ} (hp : Law p) :
    Law (channel ε p) ∧ avg (channel ε p) bias =
      (Real.exp ε - 1)/(Real.exp ε + 1) * (p true - 1/2) := by
  have sp := hp.2
  simp at sp
  have e (b : Bool) : channel ε p b =
      (p true * (if b then Real.exp ε else 1) +
        p false * (if b then 1 else Real.exp ε))/(Real.exp ε + 1) := by
    cases b <;> simp [channel, rrBoolPMF_apply, ENNReal.toReal_ofReal (by positivity :
      0 ≤ Real.exp ε / (Real.exp ε + 1)), ENNReal.toReal_ofReal (by positivity :
      0 ≤ (Real.exp ε + 1)⁻¹)] <;> ring
  refine ⟨⟨fun b => sum_nonneg (fun a _ => mul_nonneg (hp.1 a) ENNReal.toReal_nonneg), ?_⟩, ?_⟩
  · simp [e]
    field_simp
    nlinarith [congrArg (fun z => z * Real.exp ε) sp]
  · simp [avg, e, bias]
    field_simp
    nlinarith [congrArg (fun z => z * Real.exp ε) sp]

lemma local_error {p : Bool → ℝ} (hp : Law p) {ε B : ℝ} (hb : 0 < B)
    (hs : 12*(n:ℝ) ≤ B^2) (b : Bool)
    (h : if b then n * avg (channel ε p) bias = 0 else
        2*B ≤ |n * avg (channel ε p) bias|) :
    risk (n := n) p (localTest ε B) b ≤ 1/3 := by
  have hq := (channel_stats ε hp).1
  let μ := n * avg (channel ε p) bias
  have e (y : Fin n → Bool) : (if verdict B y = b then (1:ℝ) else 0) ≤
      (1/B^2) * (score bias y - μ)^2 + 0 := by
    split
    next hy =>
      have hh : B ≤ |score bias y - μ| := by
        cases b
        · change 2*B ≤ |μ| at h
          simp [verdict] at hy
          linarith [(abs_le.mp (abs_abs_sub_abs_le (score bias y) μ)).1]
        · change μ = 0 at h
          rw [h, sub_zero]
          simpa [verdict] using hy
      have hh' := pow_le_pow_left₀ hb.le hh 2
      rw [sq_abs] at hh'
      field_simp
      linarith
    next => positivity
  rw [local_risk]
  refine (iid_le hq e).trans ?_
  rw [iid_affine hq, add_zero]
  have hm := score_mse hq (f := bias) (by intro a; cases a <;> norm_num [bias]) n
  refine (mul_le_mul_of_nonneg_left hm (show 0 ≤ 1/B^2 by positivity)).trans ?_
  field_simp
  linarith

/-- Binary uniformity via one randomized response per record. The same
decision is recovered from the joint view and the shuffled count. -/
theorem local_uniformity_upper {α ε : ℝ} (ha : 0 < α) (he : 0 < ε) (he' : ε ≤ 1)
    (hs : 768 ≤ n*α^2*ε^2) :
    let B := n*α*ε/8
    (∀ τ, ProbPureDP (panView (n := n) ε B τ) HammingAdj ε) ∧
    (∀ H : Finset (Fin n), ProbPureDP (shuffleCount ε H) HammingAdj ε) ∧
    risk (n := n) (coin (1/2)) (localTest ε B) true ≤ 1/3 ∧
    ∀ p, Law p → α ≤ tv p (coin (1/2)) → risk (n := n) p (localTest ε B) false ≤ 1/3 := by
  intro B
  have hn : 0 < (n:ℝ) := by
    by_contra! h
    linarith [mul_nonpos_of_nonpos_of_nonneg h (show 0 ≤ α^2*ε^2 by positivity)]
  have hb : 0 < B := by unfold B; positivity
  have ht : 12*(n:ℝ) ≤ B^2 := by unfold B; linarith [mul_le_mul_of_nonneg_left hs hn.le]
  have hu := coin_law (a := 1/2) (by norm_num) (by norm_num)
  refine ⟨panView_private he.le B, robust_shuffle_private he.le,
    local_error hu hb ht true ?_, ?_⟩
  · change (n:ℝ) * avg (channel ε (coin (1/2))) bias = 0
    rw [(channel_stats ε hu).2]; simp [coin]
  intro p hp h
  apply local_error hp hb ht false
  have sp := hp.2
  simp at sp
  have eq : p = coin (p true) := by
    funext b; cases b <;> simp [coin]; linarith
  have htv : α ≤ |p true - 1/2| := by
    rw [eq, coin_tv] at h; exact h
  have hc : ε/4 ≤ (Real.exp ε - 1)/(Real.exp ε + 1) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [Real.add_one_le_exp ε, exp_budget he.le he']
  change 2*B ≤ |(n:ℝ)*avg (channel ε p) bias|
  rw [(channel_stats ε hp).2, abs_mul, abs_mul, abs_of_pos hn,
    abs_of_nonneg ((by positivity : 0 ≤ ε/4).trans hc)]
  unfold B
  linarith [mul_le_mul_of_nonneg_left
    (mul_le_mul hc htv ha.le ((by positivity : 0 ≤ ε/4).trans hc)) hn.le]

end Local


section Statistical

lemma likelihood_moment (α : ℝ) (n : ℕ) :
    iid (coin (1/2)) n (fun x => (∏ i, 2 * coin (1/2+α) (x i))^2) =
      (1+4*α^2)^n := by
  rw [iid_sum]
  have h : ∑ b, coin (1/2) b * (2 * coin (1/2+α) b)^2 = 1+4*α^2 := by
    simp [coin]; ring
  calc
    _ = ∏ _i : Fin n, ∑ b, coin (1/2) b * (2 * coin (1/2+α) b)^2 := by
      rw [Fintype.prod_sum]
      exact sum_congr rfl fun x _ => by rw [← prod_pow, ← prod_mul_distrib]
    _ = _ := by simp only [h, prod_const, card_univ, Fintype.card_fin]

lemma likelihood_change (α : ℝ) (F : (Fin n → Bool) → ℝ) :
    iid (coin (1/2)) n (fun x => (∏ i, 2 * coin (1/2+α) (x i)) * F x) =
      iid (coin (1/2+α)) n F := by
  rw [iid_sum, iid_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_assoc, ← prod_mul_distrib]
  congr 1
  apply prod_congr rfl
  intro i _
  cases x i <;> simp [coin]; ring

lemma statistical_gap {α : ℝ} (ha : 0 ≤ α) (ha' : α ≤ 1/4)
    {F : (Fin n → Bool) → ℝ} (hf : ∀ x, 0 ≤ F x ∧ F x ≤ 1) :
    iid (coin (1/2+α)) n F - iid (coin (1/2)) n F ≤ (1+4*α^2)^n - 3/4 := by
  let L (x : Fin n → Bool) := ∏ i, 2 * coin (1/2+α) (x i)
  have hu := coin_law (a := 1/2) (by norm_num) (by norm_num)
  have hp := coin_law (a := 1/2+α) (by linarith) (by linarith)
  have hL : iid (coin (1/2)) n L = 1 := by
    simpa only [mul_one, L, iid_const hp] using likelihood_change α (n := n) (fun _ => 1)
  have h (x) : L x * F x - F x ≤ (L x)^2 - (2 * L x + -(5/4)) := by
    nlinarith [sq_nonneg (L x - 1 - F x / 2), (hf x).1, (hf x).2]
  have th := iid_le hu h
  rw [iid_sub, iid_sub, iid_affine hu, hL] at th
  unfold L at th
  rw [likelihood_moment, likelihood_change] at th
  linarith

lemma sample_necessity {α : ℝ} (h : 1/3 ≤ (1+4*α^2)^n - 3/4) :
    1/96 ≤ n*α^2 := by
  by_contra! hsmall
  have aux (r : ℕ) (hr : (r:ℝ)*α^2 < 1/96) : (1+4*α^2)^r ≤ 1+8*r*α^2 := by
    induction r with
    | zero => simp
    | succ r ih =>
      push_cast at hr ⊢
      have hh : (r:ℝ)*α^2 < 1/96 := by nlinarith [sq_nonneg α]
      rw [pow_succ]
      refine (mul_le_mul_of_nonneg_right (ih hh) (by positivity : 0 ≤ 1+4*α^2)).trans ?_
      linarith [mul_le_mul_of_nonneg_right hh.le (sq_nonneg α), sq_nonneg α]
  linarith [aux n hsmall]

theorem uniformity_statistical_lower {α : ℝ} (ha : 0 ≤ α) (ha' : α ≤ 1/4)
    {M : (Fin n → Bool) → Measure Bool} (hM : ∀ x, IsProbabilityMeasure (M x))
    (h₀ : risk (coin (1/2)) M true ≤ 1/3)
    (h₁ : ∀ p, Law p → α ≤ tv p (coin (1/2)) → risk p M false ≤ 1/3) :
    1/96 ≤ n*α^2 := by
  have hp := coin_law (a := 1/2+α) (by linarith) (by linarith)
  have h := statistical_gap ha ha' (F := fun x => (M x).real {true})
    (fun x => by have := hM x; exact ⟨measureReal_nonneg, measureReal_le_one⟩)
  have hg := h₁ _ hp (by rw [coin_tv, add_sub_cancel_left, abs_of_nonneg ha])
  apply sample_necessity
  change risk _ M true - risk _ M true ≤ _ at h
  linarith [risk_sum hp hM]

theorem unequal_statistical_lower {r : ℕ} {α : ℝ} (ha : 0 ≤ α) (ha' : α ≤ 1/4)
    {M : (Fin (r+n) → Bool) → Measure Bool} (hM : ∀ x, IsProbabilityMeasure (M x))
    (h₀ : ∀ p, Law p → pairRisk (r := r) (n := n) p p M true ≤ 1/3)
    (h₁ : ∀ p q, Law p → Law q → α ≤ tv p q →
      pairRisk (r := r) (n := n) p q M false ≤ 1/3) :
    1/96 ≤ n*α^2 := by
  have hp := coin_law (a := 1/2) (by norm_num) (by norm_num)
  have hq := coin_law (a := 1/2+α) (by linarith) (by linarith)
  have hf := h₀ _ hp
  have hg := h₁ _ _ hp hq (by rw [coin_tv, show (1:ℝ)/2-(1/2+α) = -α by ring, abs_neg, abs_of_nonneg ha])
  let F (u : Fin r → Bool) := risk (n := n) (coin (1/2)) (fun x => M (Fin.append u x)) true
  let G (u : Fin r → Bool) := risk (n := n) (coin (1/2+α)) (fun x => M (Fin.append u x)) false
  have aux (u : Fin r → Bool) : 1 - ((1+4*α^2)^n - 3/4) ≤ F u - (-1 * G u + 0) := by
    let N := fun x : Fin n → Bool => M (Fin.append u x)
    have hN (x) : IsProbabilityMeasure (N x) := hM _
    have h := statistical_gap ha ha' (F := fun x => (N x).real {true})
      (fun x => by have := hN x; exact ⟨measureReal_nonneg, measureReal_le_one⟩)
    change risk _ N true - F u ≤ _ at h
    change _ ≤ _ - (-1 * risk _ N false + 0)
    linarith [risk_sum hq hN]
  have h := iid_le hp aux
  rw [iid_const hp, iid_sub, iid_affine hp] at h
  change iid _ _ F ≤ _ at hf
  change iid _ _ G ≤ _ at hg
  apply sample_necessity
  linarith

end Statistical


section SummaryLower

/-- Applies to a projection of any intrusion view, or to a deterministic
analyzer of the full honest transcript. -/
theorem summary_uniformity_lower {S : Type*} [MeasurableSpace S]
    {M : (Fin n → Bool) → Measure S} {α ε δ : ℝ} (ha : 0 ≤ α) (ha' : α ≤ 1/4)
    (he : ε ≤ 1) (priv : ProbApproxDP M HammingAdj ε δ)
    {f : S → Bool} (hf : Measurable f)
    (h₀ : risk (coin (1/2)) (fun x => (M x).map f) true ≤ 1/3)
    (h₁ : ∀ p, Law p → α ≤ tv p (coin (1/2)) →
      risk p (fun x => (M x).map f) false ≤ 1/3) :
    1/3 ≤ n*α*(2*ε+δ) ∧ 1/96 ≤ n*α^2 := by
  have pr : ProbApproxDP (fun x => (M x).map f) HammingAdj ε δ :=
    ⟨fun x => (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr (priv.1 x),
      priv.2.1, priv.2.2.1, priv.2.2.2.postprocess_map hf⟩
  exact ⟨uniformity_lower ha ha' he pr h₀ h₁, uniformity_statistical_lower ha ha' pr.1 h₀ h₁⟩

theorem summary_closeness_lower {r : ℕ} {S : Type*} [MeasurableSpace S]
    {M : (Fin (r+n) → Bool) → Measure S} {α ε δ : ℝ} (ha : 0 ≤ α) (ha' : α ≤ 1/4)
    (he : ε ≤ 1) (priv : ProbApproxDP M HammingAdj ε δ)
    {f : S → Bool} (hf : Measurable f)
    (h₀ : ∀ p, Law p → pairRisk (r := r) (n := n) p p (fun x => (M x).map f) true ≤ 1/3)
    (h₁ : ∀ p q, Law p → Law q → α ≤ tv p q →
      pairRisk (r := r) (n := n) p q (fun x => (M x).map f) false ≤ 1/3) :
    1/3 ≤ n*α*(2*ε+δ) ∧ 1/96 ≤ n*α^2 := by
  have pr : ProbApproxDP (fun x => (M x).map f) HammingAdj ε δ :=
    ⟨fun x => (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr (priv.1 x),
      priv.2.1, priv.2.2.1, priv.2.2.2.postprocess_map hf⟩
  exact ⟨unequal_closeness_lower ha ha' he pr h₀ h₁, unequal_statistical_lower ha ha' pr.1 h₀ h₁⟩

end SummaryLower

section SpecAuditWitnesses

theorem zero_rejected (ε δ : ℝ) :
    ¬ ProbApproxDP (fun _ : Fin 1 → Bool => (0 : Measure Bool)) HammingAdj ε δ := by
  intro h
  have := h.1 (fun _ => false)
  have he : (0 : Measure Bool) Set.univ = 1 := measure_univ
  simp at he

theorem identity_rejected (ε : ℝ) {δ : ℝ} (hd : δ < 1) :
    ¬ ProbApproxDP (fun x : Fin 1 → Bool => Measure.dirac x) HammingAdj ε δ := by
  let x : Fin 1 → Bool := fun _ => false
  let y := Function.update x 0 true
  have ne : x ≠ y := by intro h; have := congrFun h 0; simp [x,y] at this
  intro h
  exact deterministic_not_approxDP (f := id) (hammingAdj_update x 0 true) ne ε hd h.2.2.2

omit [DecidableEq A] in
theorem independent_rejected {p q : A → ℝ} (hp : Law p) (hq : Law q)
    {M : (Fin n → A) → Measure Bool} (hM : ∀ x, IsProbabilityMeasure (M x))
    (hind : ∀ x y, M x = M y) :
    ¬ risk p M true + risk q M false < 1 := by
  have hne : Nonempty A := by
    by_contra! h
    have := hp.2
    simp at this
  obtain ⟨a⟩ := hne
  let x₀ : Fin n → A := fun _ => a
  have eq : risk q M false = risk p M false := by
    unfold risk
    rw [show M = fun _ => M x₀ from funext fun x => hind x x₀, iid_const hp, iid_const hq]
  rw [eq, risk_sum hp hM]
  exact lt_irrefl _

theorem unequal_witness :
    ∃ M : (Fin (12288+6144) → Bool) → Measure Bool, ProbPureDP M HammingAdj (1/2) ∧
      (∀ p, Law p → pairRisk (r := 12288) (n := 6144) p p M true ≤ 1/3) ∧
      ∀ p q, Law p → Law q → 1/4 ≤ tv p q →
        pairRisk (r := 12288) (n := 6144) p q M false ≤ 1/3 :=
  unequal_closeness_upper (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem unequal_impossible (r : ℕ) {M : (Fin (r+8) → Bool) → Measure Bool}
    (pr : ProbApproxDP M HammingAdj (1/32) (1/640))
    (h₀ : ∀ p, Law p → pairRisk (r := r) (n := 8) p p M true ≤ 1/3) :
    ¬ ∀ p q, Law p → Law q → 1/4 ≤ tv p q →
        pairRisk (r := r) (n := 8) p q M false ≤ 1/3 := by
  intro h₁
  have := unequal_closeness_lower (by norm_num) (by norm_num) (by norm_num) pr h₀ h₁
  norm_num at this

theorem independence_witness :
    ∃ M : (Fin 24576 → Cell × Cell) → Measure Bool, ProbPureDP M HammingAdj (1/2) ∧
      (∀ u v, Law u → Law v →
        risk (independentPair (product u v) (product u v)) M true ≤ 1/3) ∧
      risk (independentPair (diagonal (1/2)) (diagonal (1/2))) M false ≤ 1/3 := by
  obtain ⟨M,pr,h₀,h₁⟩ := paired_independence_upper (n := 24576) (α := 1/4) (ε := 1/2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨M,pr,h₀,h₁ _ (diagonal_law (by norm_num) (by norm_num)) ?_⟩
  intro p q hp hq
  simpa only [show (2:ℝ)*(1/4) = 1/2 by norm_num] using diagonal_far (α := 1/4) (by norm_num) (by norm_num) hp hq

theorem pan_shuffle_witness :
    (∀ τ, ProbPureDP (panView (n := 49152) (1/2) 768 τ) HammingAdj (1/2)) ∧
    (∀ H : Finset (Fin 49152), ProbPureDP (shuffleCount (1/2) H) HammingAdj (1/2)) ∧
    risk (n := 49152) (coin (1/2)) (localTest (1/2) 768) true ≤ 1/3 ∧
    ∀ p, Law p → 1/4 ≤ tv p (coin (1/2)) →
      risk (n := 49152) p (localTest (1/2) 768) false ≤ 1/3 := by
  have h := local_uniformity_upper (α := 1/4) (ε := 1/2) (n := 49152)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  change (let B : ℝ := (49152:ℕ)*(1/4:ℝ)*(1/2)/8; _) at h
  norm_num only [Nat.cast_ofNat, show (49152:ℝ)*(1/4)*(1/2)/8 = 768 by norm_num] at h
  exact h

end SpecAuditWitnesses


section PanCloseness

def rowLaw (e : ℝ) (x : Cell) :=
  (rrBoolPMF e x.1).toMeasure.prod (rrBoolPMF e x.2).toMeasure

def rowReports (e : ℝ) (x : Fin n → Cell) := Measure.pi fun i => rowLaw e (x i)

set_option maxHeartbeats 800000 in
lemma rowReports_private {e : ℝ} (he : 0 ≤ e) :
    ProbPureDP (rowReports (n := n) e) HammingAdj (e+e) := by
  have law (x : Cell) : IsProbabilityMeasure (rowLaw e x) := by unfold rowLaw; infer_instance
  have pr (f : Cell → Bool) : PureDP (fun x => (rrBoolPMF e (f x)).toMeasure)
      (fun _ _ => True) e :=
    fun x y _ => rrBoolPMF_pureDP (Adj := fun _ _ => True) he (f x) (f y) trivial
  have pr' : PureDP (rowLaw e) (fun _ _ => True) (e+e) :=
    (pr Prod.fst).prod_comp (pr Prod.snd)
  refine ⟨fun _ => by unfold rowReports; infer_instance, add_nonneg he he, ?_⟩
  refine PureDP.parallel_pi (α := Fin n → Cell) (Adj := HammingAdj)
    (B := fun _ : Fin n => Cell) (β := fun _ => Cell)
    (AdjB := fun _ _ _ => True) (fun j x => x j) ?_
    (fun _ => rowLaw e) (add_nonneg he he) (fun _ => pr')
  intro x y h
  by_cases hx : x = y
  · exact Or.inl (fun _ => by rw [hx])
  obtain ⟨i,hi⟩ := adjacent_except h hx
  exact Or.inr ⟨i,trivial,hi⟩

def rowDecision (B : ℝ) (y : Fin n → Cell) := decide (B ≤ |score contrast y|)

def rowTest (e B : ℝ) (x : Fin n → Cell) := (rowReports e x).map (rowDecision B)

def rowState (τ : ℕ) (y : Fin n → Cell) :=
  intrusion τ (fun i => (y i).1) - intrusion (τ-n) (fun i => (y i).2)

def closeView (n : ℕ) (e B : ℝ) (τ : ℕ) (x : Fin (n+n) → Bool) :=
  (rowReports e (zipBlocks (n := n) le_rfl x)).map fun y => (rowState τ y, rowDecision B y)

def closeOutput (n : ℕ) (e B : ℝ) (x : Fin (n+n) → Bool) :=
  rowTest e B (zipBlocks (n := n) le_rfl x)

lemma close_final (e B : ℝ) (τ : ℕ) (x : Fin (n+n) → Bool) :
    (closeView n e B τ x).map Prod.snd = closeOutput n e B x := by
  rw [closeView, Measure.map_map measurable_snd Measurable.of_discrete]
  rfl

theorem closeView_private {e : ℝ} (he : 0 ≤ e) (B : ℝ) (τ : ℕ) :
    ProbPureDP (closeView n e B τ) HammingAdj (e+e) := by
  have h := rowReports_private (n := n) he
  refine ⟨fun x => (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr
    (h.1 _), h.2.1, ?_⟩
  exact fun _ _ hxy => (h.2.2.postprocess_map (f := fun y => (rowState τ y, rowDecision B y))
    Measurable.of_discrete) _ _ (zipBlocks_adj le_rfl hxy)

lemma row_probability (e : ℝ) (p q : Bool → ℝ) (y : Cell) :
    ∑ a, independentPair p q a * (rowLaw e a).real {y} =
      independentPair (channel e p) (channel e q) y := by
  obtain ⟨u,v⟩ := y
  rw [Fintype.sum_prod_type, independentPair, channel, channel, sum_mul]
  apply sum_congr rfl
  intro a _
  rw [mul_sum]
  apply sum_congr rfl
  intro b _
  rw [Measure.real_def, rowLaw, ← Set.singleton_prod_singleton, Measure.prod_prod,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), ENNReal.toReal_mul]
  unfold independentPair
  ring

lemma row_risk (e B : ℝ) (p q : Bool → ℝ) (b : Bool) :
    risk (n := n) (independentPair p q) (rowTest e B) b =
      iid (independentPair (channel e p) (channel e q)) n
        (fun y => if rowDecision B y = b then 1 else 0) := by
  have point (x : Fin n → Cell) :
      (rowTest e B x).real {b} =
      ∑ y : Fin n → Cell, (∏ i, (rowLaw e (x i)).real {y i}) *
        (if rowDecision B y = b then 1 else 0) := by
    have law (a : Cell) : IsProbabilityMeasure (rowLaw e a) := by unfold rowLaw; infer_instance
    have := (show IsProbabilityMeasure (rowReports e x) by unfold rowReports; infer_instance)
    rw [Measure.real_def, rowTest, Measure.map_apply Measurable.of_discrete
      (measurableSet_singleton _)]
    rw [show (rowDecision B (n := n)) ⁻¹' {b} =
      (↑(univ.filter (fun y : Fin n → Cell => rowDecision B y = b)) : Set (Fin n → Cell))
        by ext; simp, ← sum_measure_singleton,
        ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _), sum_filter]
    refine sum_congr rfl fun y _ => ?_
    rw [rowReports, Measure.pi_singleton, ENNReal.toReal_prod]
    simp [Measure.real_def]
  rw [risk, iid_sum, iid_sum]
  simp only [point, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  simp only [← row_probability e p q]
  rw [Fintype.prod_sum, sum_mul]
  exact sum_congr rfl fun x _ => by rw [prod_mul_distrib, mul_assoc]


lemma row_error {p q : Bool → ℝ} (hp : Law p) (hq : Law q) {e B : ℝ} (hb : 0 < B)
    (hs : 12*(n:ℝ) ≤ B^2) (b : Bool)
    (h : if b then p = q else 2*B ≤ n*((Real.exp e - 1)/(Real.exp e + 1))*tv p q) :
    pairRisk (r := n) (n := n) p q (closeOutput n e B) b ≤ 1/3 := by
  let P := independentPair (channel e p) (channel e q)
  have hl : Law P := independentPair_law (channel_stats e hp).1 (channel_stats e hq).1
  let μ := n * avg P contrast
  have hm : avg P contrast = (Real.exp e - 1)/(Real.exp e + 1) * (p true - q true) := by
    have hu := (channel_stats e hp).1.2
    have hv := (channel_stats e hq).1.2
    simp at hu hv
    have hu' := (channel_stats e hp).2
    have hv' := (channel_stats e hq).2
    have eq : avg P contrast = avg (channel e p) bias - avg (channel e q) bias := by
      simp [avg, P, independentPair, Fintype.sum_prod_type, contrast, bias]
      nlinarith [congrArg (fun z => z * channel e q true) hu,
        congrArg (fun z => channel e p true * z) hv]
    rw [eq,hu',hv']; ring
  have hh : if b then μ = 0 else 2*B ≤ |μ| := by
    unfold μ
    rw [hm]
    cases b
    · change 2*B ≤ _ at h
      have sp := hp.2
      have sq := hq.2
      simp at sp sq
      have ht : tv p q = |p true - q true| := by
        simp only [tv, Fintype.sum_bool, show p false-q false = -(p true-q true) by linarith,
          abs_neg]
        ring
      rw [ht] at h
      simp only [Bool.false_eq_true, ↓reduceIte, ← mul_assoc, abs_mul]
      rw [← abs_mul]
      exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _))
    · change p = q at h
      simp [h]
  have aux (y : Fin n → Cell) : (if rowDecision B y = b then (1:ℝ) else 0) ≤
      (1/B^2) * (score contrast y - μ)^2 + 0 := by
    split
    next hy =>
      have hi : B ≤ |score contrast y - μ| := by
        cases b
        · change 2*B ≤ |μ| at hh
          simp [rowDecision] at hy
          linarith [(abs_le.mp (abs_abs_sub_abs_le (score contrast y) μ)).1]
        · change μ = 0 at hh
          rw [hh, sub_zero]
          simpa [rowDecision] using hy
      have hh' := pow_le_pow_left₀ hb.le hi 2
      rw [sq_abs] at hh'
      field_simp
      linarith
    next => positivity
  unfold closeOutput
  rw [pairRisk_zip le_rfl hp, row_risk]
  refine (iid_le hl aux).trans ?_
  rw [iid_affine hl, add_zero]
  have hf : ∀ a, |contrast a| ≤ 1 := by
    rintro ⟨a,c⟩; cases a <;> cases c <;> norm_num [contrast,bias]
  refine (mul_le_mul_of_nonneg_left (score_mse hl hf n) (show 0 ≤ 1/B^2 by positivity)).trans ?_
  field_simp
  linarith

theorem pan_closeness_upper {α ε : ℝ} (ha : 0 < α) (he : 0 < ε) (he' : ε ≤ 1)
    (hs : 3072 ≤ n*α^2*ε^2) :
    let B := n*α*ε/16
    (∀ τ, ProbPureDP (closeView n (ε/2) B τ) HammingAdj ε) ∧
    (∀ p, Law p → pairRisk (r := n) (n := n) p p (closeOutput n (ε/2) B) true ≤ 1/3) ∧
    ∀ p q, Law p → Law q → α ≤ tv p q →
      pairRisk (r := n) (n := n) p q (closeOutput n (ε/2) B) false ≤ 1/3 := by
  intro B
  have hn : 0 < (n:ℝ) := by
    by_contra! h
    linarith [mul_nonpos_of_nonpos_of_nonneg h (show 0 ≤ α^2*ε^2 by positivity)]
  have hb : 0 < B := by unfold B; positivity
  have ht : 12*(n:ℝ) ≤ B^2 := by unfold B; linarith [mul_le_mul_of_nonneg_left hs hn.le]
  refine ⟨fun τ => ?_, fun _ hp => row_error hp hp hb ht true rfl, ?_⟩
  · simpa only [add_halves] using closeView_private (n := n) (e := ε/2) (by positivity) B τ
  intro p q hp hq h
  apply row_error hp hq hb ht false
  have hc : ε/8 ≤ (Real.exp (ε/2) - 1)/(Real.exp (ε/2) + 1) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [Real.add_one_le_exp (ε/2), exp_budget (ε := ε/2) (by positivity) (by linarith)]
  simp only [Bool.false_eq_true, ↓reduceIte, B]
  linarith [mul_le_mul_of_nonneg_left
    (mul_le_mul hc h ha.le ((by positivity : 0 ≤ ε/8).trans hc)) hn.le]

end PanCloseness


section FiniteEnergy

def cut (t x : ℕ) : ℝ := if t < x then 1 else 0

lemma cut_sum {x : ℕ} (h : x ≤ n) : ∑ t ∈ range n, cut t x = x := by
  have he : (range n).filter (fun t => t < x) = range x := by
    ext t; simp; omega
  simp only [cut, sum_boole, he, card_range]

lemma cut_distance {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) :
    |(x:ℝ)-y| = ∑ t ∈ range n, (cut t x + cut t y - 2*cut t x*cut t y) := by
  have eq (t) : 2*cut t x*cut t y = 2*cut t (min x y) := by
    unfold cut; simp only [lt_min_iff]; split_ifs <;> first | norm_num; done | tauto
  simp only [eq, sum_sub_distrib, sum_add_distrib, ← mul_sum, cut_sum hx, cut_sum hy,
    cut_sum ((min_le_left x y).trans hx)]
  rcases le_total x y with h|h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]; ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]; ring

def pairDistance (p q : Fin (n+1) → ℝ) :=
  avg p fun x => avg q fun y => |(x.val:ℝ)-y.val|

def tailProb (p : Fin (n+1) → ℝ) (t : ℕ) := avg p fun x => cut t x.val

omit [DecidableEq A] in
lemma avg_sum (p : A → ℝ) (f : A → ℕ → ℝ) :
    avg p (fun x => ∑ i ∈ range n, f x i) = ∑ i ∈ range n, avg p (fun x => f x i) := by
  simp only [avg, mul_sum]
  rw [sum_comm]

lemma pairDistance_sum {p q : Fin (n+1) → ℝ} (hp : Law p) (hq : Law q) :
    pairDistance p q = ∑ t ∈ range n,
      (tailProb p t + tailProb q t - 2*tailProb p t*tailProb q t) := by
  have e (x y : Fin (n+1)) := cut_distance (n := n) (x := x.val) (y := y.val)
    (by omega) (by omega)
  simp only [pairDistance, e, avg_sum]
  apply sum_congr rfl
  intro t _
  have h (x : Fin (n+1)) :
      avg q (fun y => cut t x.val + cut t y.val - 2*cut t x.val*cut t y.val) =
        (1 - 2*tailProb q t) * cut t x.val + tailProb q t := by
    have eq (y : Fin (n+1)) : cut t x.val + cut t y.val - 2*cut t x.val*cut t y.val =
        (1-2*cut t x.val) * cut t y.val + cut t x.val := by ring
    simp only [eq, avg_affine hq, tailProb]
    ring
  simp only [h, avg_affine hp, tailProb]
  ring

/-- Expected energy written as two cross distances minus the within-law distances.
Tail differences and CDF differences agree up to sign. -/
theorem finite_energy_identity {p q : Fin (n+1) → ℝ} (hp : Law p) (hq : Law q) :
    2*pairDistance p q - pairDistance p p - pairDistance q q =
      2 * ∑ t ∈ range n, (tailProb p t - tailProb q t)^2 := by
  rw [pairDistance_sum hp hq, pairDistance_sum hp hp, pairDistance_sum hq hq,
    mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem paninski_tv {m : ℕ} (hm : 0 < m) (t : ℕ) {α : ℝ} (ha : 0 ≤ α) (z : Signs m) :
    tv (paninski t α z) (fun _ => 1/(2*(m:ℝ)+t)) = α := by
  have h (i : Fin m) (b : Bool) :
      |paninski t α z (.inl (i,b)) - 1/(2*(m:ℝ)+t)| = α/m := by
    simp only [paninski, add_sub_cancel_left]
    split <;> simp [abs_of_nonneg (show 0 ≤ α/m by positivity)]
  rw [tv, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [h]
  simp [paninski]
  field_simp

end FiniteEnergy

section StreamImplementation

theorem intrusion_step (y : Fin n → Bool) (i : Fin n) :
    intrusion (i.val+1) y = intrusion i.val y + bias (y i) := by
  apply sub_eq_iff_eq_add'.mp
  unfold intrusion
  rw [← sum_sub_distrib, sum_eq_single i]
  · simp
  · intro j _ hj
    have ne : j.val ≠ i.val := by omega
    split_ifs <;> first | ring1 | omega
  · simp

lemma intrusion_full (y : Fin n → Bool) {τ : ℕ} (ht : n ≤ τ) :
    intrusion τ y = score bias y := by
  exact sum_congr rfl fun i _ => ite_eq_left (i.isLt.trans_le ht)

theorem rowState_step_first (y : Fin n → Cell) (i : Fin n) :
    rowState (i.val+1) y = rowState i.val y + bias (y i).1 := by
  unfold rowState
  rw [intrusion_step, show i.val+1-n = i.val-n by omega]
  ring

theorem rowState_step_second (y : Fin n → Cell) (i : Fin n) :
    rowState (n+i.val+1) y = rowState (n+i.val) y - bias (y i).2 := by
  unfold rowState
  rw [intrusion_full _ (by omega), intrusion_full (τ := n+i.val) _ (by omega),
    show n+i.val+1-n = i.val+1 by omega, show n+i.val-n = i.val by omega, intrusion_step]
  ring

theorem rowState_final (y : Fin n → Cell) : rowState (n+n) y = score contrast y := by
  unfold rowState
  rw [intrusion_full _ (by omega), show n+n-n = n by omega, intrusion_full _ le_rfl]
  simp [score, contrast, sum_sub_distrib]

/-- Multiset of source-tagged bits, encoded by two one-counts given
the two public honest source sizes. -/
def closeShuffle (e : ℝ) (H K : Finset (Fin n)) (x : Fin (n+n) → Bool) :=
  (rowReports e (zipBlocks (n := n) le_rfl x)).map fun y =>
    ((H.filter (fun i => (y i).1)).card, (K.filter (fun i => (y i).2)).card)

theorem closeShuffle_private {e : ℝ} (he : 0 ≤ e) (H K : Finset (Fin n)) :
    ProbPureDP (closeShuffle e H K) HammingAdj (e+e) := by
  have h := rowReports_private (n := n) he
  refine ⟨fun x => (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr
    (h.1 _), h.2.1, ?_⟩
  let f (y : Fin n → Cell) :=
    ((H.filter (fun i => (y i).1)).card, (K.filter (fun i => (y i).2)).card)
  exact fun _ _ hxy => (h.2.2.postprocess_map (f := f) Measurable.of_discrete)
    _ _ (zipBlocks_adj le_rfl hxy)

lemma score_count (y : Fin n → Bool) :
    score bias y = ((univ.filter (fun i => y i)).card:ℝ) - n/2 := by
  have e (b : Bool) : bias b = (if b then 1 else 0) - 1/2 := by
    cases b <;> norm_num [bias]
  simp only [score, e, sum_sub_distrib, sum_boole, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

theorem closeShuffle_final (e B : ℝ) (x : Fin (n+n) → Bool) :
    (closeShuffle e (univ : Finset (Fin n)) univ x).map
      (fun z : ℕ × ℕ => decide (B ≤ |(z.1:ℝ) - z.2|)) = closeOutput n e B x := by
  rw [closeShuffle, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  unfold closeOutput rowTest
  congr 1
  funext y
  have eq : score contrast y = score bias (fun i => (y i).1) - score bias (fun i => (y i).2) := by
    simp [score, contrast, sum_sub_distrib]
  rw [score_count, score_count, sub_sub_sub_cancel_right] at eq
  simp [rowDecision, eq]

end StreamImplementation

section IndependenceStatistics

omit [DecidableEq A] in
lemma iid_likelihood_bound {p q L : A → ℝ} (hp : Law p) (hq : Law q)
    (hL : ∀ a, p a * L a = q a)
    {F : (Fin n → A) → ℝ} (hf : ∀ x, 0 ≤ F x ∧ F x ≤ 1) :
    iid q n F - iid p n F ≤ (∑ a, p a * L a^2)^n - 3/4 := by
  let R (x : Fin n → A) := ∏ i, L (x i)
  have changeLaw (f : (Fin n → A) → ℝ) :
      iid p n (fun x => R x * f x) = iid q n f := by
    rw [iid_sum, iid_sum]
    exact sum_congr rfl fun x _ => by
      unfold R; rw [← mul_assoc, ← prod_mul_distrib]; simp only [hL]
  have moment : iid p n (fun x => R x ^ 2) = (∑ a, p a * L a^2)^n := by
    rw [iid_sum]
    calc
      _ = ∏ _i : Fin n, ∑ a, p a * L a^2 := by
        rw [Fintype.prod_sum]
        exact sum_congr rfl fun x _ => by unfold R; rw [← prod_pow, ← prod_mul_distrib]
      _ = _ := by simp
  have hR : iid p n R = 1 := by
    simpa only [mul_one, iid_const hq] using changeLaw (fun _ => 1)
  have h (x) : R x * F x - F x ≤ (R x)^2 - (2 * R x + -(5/4)) := by
    nlinarith [sq_nonneg (R x - 1 - F x / 2), (hf x).1, (hf x).2]
  have th := iid_le hp h
  rw [iid_sub, iid_sub, iid_affine hp, hR, moment, changeLaw] at th
  linarith

lemma singleton_tv {p q : A → ℝ} (hp : Law p) (hq : Law q) (a : A) :
    p a - q a ≤ tv p q := by
  have h (b : A) : (if b = a then 2*(p b-q b) else 0) - (p b-q b) ≤ |p b-q b| := by
    split <;> linarith [le_abs_self (p b-q b), neg_le_abs (p b-q b)]
  have he := sum_le_sum (s := univ) (fun b _ => h b)
  rw [sum_sub_distrib, sum_sub_distrib, hp.2, hq.2] at he
  simp only [sum_ite_eq', mem_univ, ↓reduceIte] at he
  unfold tv
  linarith

def corr (α : ℝ) (x : Cell) := if x.1 = x.2 then 1/4+α else 1/4-α

lemma corr_law {α : ℝ} (ha : 0 ≤ α) (ha' : α ≤ 1/4) : Law (corr α) := by
  constructor
  · intro x; unfold corr; split <;> linarith
  · norm_num [Fintype.sum_prod_type, corr]

lemma corr_far {α : ℝ} (ha : 0 ≤ α) (ha' : α ≤ 1/4)
    {p q : Bool → ℝ} (hp : Law p) (hq : Law q) :
    α ≤ tv (corr α) (product p q) := by
  have hc := corr_law ha ha'
  have hu : Law (product p q) := independentPair_law hp hq
  have eq : tv (product p q) (corr α) = tv (corr α) (product p q) :=
    congrArg (fun z : ℝ => z/2) (sum_congr rfl fun _ _ => abs_sub_comm _ _)
  by_contra! h
  have a := (singleton_tv hc hu (true,true)).trans_lt h
  have b := (singleton_tv hc hu (false,false)).trans_lt h
  have c := (singleton_tv hu hc (true,false)).trans_lt (eq.trans_lt h)
  have d := (singleton_tv hu hc (false,true)).trans_lt (eq.trans_lt h)
  simp [product,corr] at a b c d
  have h₁ : 1/4 < p true*q true := by linarith
  have h₂ : 1/4 < p false*q false := by linarith
  have h₃ : p true*q false < 1/4 := by linarith
  have h₄ : p false*q true < 1/4 := by linarith
  linarith [mul_lt_mul_of_pos_left h₁ (show 0 < p false*q false by linarith),
    mul_le_mul_of_nonneg_left h₃.le (mul_nonneg (hp.1 false) (hq.1 true))]

theorem independence_statistical_lower {α : ℝ} (ha : 0 ≤ α) (ha' : α ≤ 1/4)
    {M : (Fin n → Cell) → Measure Bool} (hM : ∀ x, IsProbabilityMeasure (M x))
    (h₀ : ∀ p q, Law p → Law q → risk (product p q) M true ≤ 1/3)
    (h₁ : ∀ P, Law P → (∀ p q, Law p → Law q → α ≤ tv P (product p q)) →
      risk P M false ≤ 1/3) : 1/384 ≤ n*α^2 := by
  have hu := coin_law (a := 1/2) (by norm_num) (by norm_num)
  let u := product (coin (1/2)) (coin (1/2))
  have hl : Law u := independentPair_law hu hu
  have hc := corr_law ha ha'
  have he (a : Cell) : u a * (4*corr α a) = corr α a := by
    obtain ⟨i,j⟩ := a
    cases i <;> cases j <;> norm_num [u, product, coin] <;> ring
  have hm : ∑ a, u a * (4*corr α a)^2 = 1 + 4*(2*α)^2 := by
    norm_num [u,product,coin,corr,Fintype.sum_prod_type]; ring
  have h := iid_likelihood_bound hl hc (L := fun a => 4*corr α a) he
    (F := fun x => (M x).real {true}) (fun x => by
      have := hM x; exact ⟨measureReal_nonneg, measureReal_le_one⟩)
  rw [hm] at h
  change risk _ M true - risk u M true ≤ _ at h
  have hf : risk u M true ≤ 1/3 := h₀ _ _ hu hu
  have hg := h₁ _ hc (fun _ _ => corr_far ha ha')
  have hs : 1/3 ≤ (1+4*(2*α)^2)^n - 3/4 := by linarith [risk_sum hc hM]
  linarith [sample_necessity hs]

end IndependenceStatistics

section SpecAuditWitnesses

theorem independence_impossible {M : (Fin 8 → Cell) → Measure Bool}
    (pr : ProbApproxDP M HammingAdj (1/32) (1/640))
    (h₀ : ∀ p q, Law p → Law q → risk (product p q) M true ≤ 1/3) :
    ¬ ∀ P, Law P → (∀ p q, Law p → Law q → 1/4 ≤ tv P (product p q)) →
      risk P M false ≤ 1/3 := by
  intro h₁
  have := independence_lower (by norm_num) (by norm_num) (by norm_num) pr h₀ h₁
  norm_num at this

theorem intrusion_impossible {S : Type*} [MeasurableSpace S]
    {M : (Fin 8 → Bool) → Measure (S × Bool)}
    (pr : ProbApproxDP M HammingAdj (1/32) (1/640))
    (h₀ : risk (coin (1/2)) (fun x => (M x).map Prod.snd) true ≤ 1/3) :
    ¬ ∀ p, Law p → 1/4 ≤ tv p (coin (1/2)) →
      risk p (fun x => (M x).map Prod.snd) false ≤ 1/3 := by
  intro h₁
  have h := (summary_uniformity_lower (by norm_num) (by norm_num) (by norm_num)
    pr measurable_snd h₀ h₁).1
  norm_num at h

theorem posterior_witness {S : Type*} [MeasurableSpace S]
    {M : (Fin 10 → Alphabet 50 1) → Measure S}
    (priv : ProbApproxDP M HammingAdj (1/100) (1/1000))
    (g : Fin 50 → S → ℝ)
    (hg : ∀ j, IsPosterior (paninski 1 (1/4)) M j (g j)) :
    ∑ j, secondMoment (paninski 1 (1/4)) M (g j) < 1/10 := by
  refine lt_of_le_of_lt (approximate_posterior_correlation (by decide) (by decide)
    (by norm_num) (by norm_num) priv (by norm_num) (by norm_num) g hg) ?_
  norm_num

end SpecAuditWitnesses

section FiniteAlphabet

variable {B C D : Type*} [Fintype B] [Fintype C] [Fintype D]
  [DecidableEq B] [DecidableEq C] [DecidableEq D]

def tensor (p : A → ℝ) (q : B → ℝ) (x : A × B) := p x.1 * q x.2

omit [DecidableEq A] [DecidableEq B] in
lemma tensor_law {p : A → ℝ} {q : B → ℝ} (hp : Law p) (hq : Law q) :
    Law (tensor p q) := by
  refine ⟨fun x => mul_nonneg (hp.1 _) (hq.1 _), ?_⟩
  simp [tensor, Fintype.sum_prod_type, ← mul_sum, hq.2, hp.2]

def pushLaw (u : A → B) (p : A → ℝ) (b : B) :=
  ∑ a, if u a = b then p a else 0

omit [DecidableEq A] in
lemma push_avg (u : A → B) (p : A → ℝ) (f : B → ℝ) :
    avg (pushLaw u p) f = avg p (fun a => f (u a)) := by
  unfold avg pushLaw
  simp only [sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

omit [DecidableEq A] in
lemma push_law (u : A → B) {p : A → ℝ} (hp : Law p) : Law (pushLaw u p) := by
  refine ⟨fun _ => sum_nonneg fun a _ => by split <;> simp [hp.1], ?_⟩
  simpa [avg, hp.2] using push_avg u p (fun _ => 1)

omit [DecidableEq A] in
lemma push_iid (u : A → B) (p : A → ℝ) (f : (Fin n → B) → ℝ) :
    iid (pushLaw u p) n f = iid p n (fun x => f (u ∘ x)) := by
  induction n with
  | zero => simp [iid, Subsingleton.elim (u ∘ (Fin.elim0 : Fin 0 → A)) Fin.elim0]
  | succ n ih =>
    simp only [iid, push_avg, ih]
    have eq (a : A) (x : Fin n → A) : Fin.cons (u a) (u ∘ x) = u ∘ Fin.cons a x := by
      funext i; cases i using Fin.cases <;> simp
    simp only [eq]

omit [DecidableEq A] in
lemma push_tv (u : A → B) (p q : A → ℝ) :
    tv (pushLaw u p) (pushLaw u q) ≤ tv p q := by
  unfold tv pushLaw
  apply div_le_div_of_nonneg_right _ (by norm_num)
  simp only [← sum_sub_distrib]
  refine (sum_le_sum (fun b _ => abs_sum_le_sum_abs _ _)).trans ?_
  rw [sum_comm]
  apply le_of_eq
  apply sum_congr rfl
  intro a _
  have e (b : B) : |(if u a = b then p a else 0) - (if u a = b then q a else 0)| =
      if u a = b then |p a - q a| else 0 := by split <;> simp
  simp only [e, sum_ite_eq, mem_univ, ↓reduceIte]

omit [Fintype B] [Fintype D] [DecidableEq A] [DecidableEq C] in
lemma push_tensor (u : A → B) (v : C → D) (p : A → ℝ) (q : C → ℝ) :
    pushLaw (Prod.map u v) (tensor p q) = tensor (pushLaw u p) (pushLaw v q) := by
  funext ⟨a,b⟩
  simp only [pushLaw, tensor, Fintype.sum_prod_type, Prod.map_apply, Prod.mk.injEq, sum_mul]
  simp only [mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    by_cases h : u i = a <;> by_cases g : v j = b <;> simp [h,g]

omit [DecidableEq A] in
lemma push_ext (p q : A → ℝ) (h : ∀ f, avg p f = avg q f) : p = q := by
  classical
  funext a
  simpa [avg] using h (fun x => if x = a then 1 else 0)

lemma push_cancel {u : A → B} {v : B → A} (h : Function.LeftInverse v u) (p : A → ℝ) :
    pushLaw v (pushLaw u p) = p := by
  apply push_ext
  intro f
  simp only [push_avg, h _]

omit [Fintype A] [Fintype B] in
lemma recode_private (u : A → B) {M : (Fin n → B) → Measure Bool} {ε δ : ℝ}
    (pr : ProbApproxDP M HammingAdj ε δ) :
    ProbApproxDP (fun x => M (u ∘ x)) HammingAdj ε δ := by
  refine ⟨fun _ => pr.1 _, pr.2.1, pr.2.2.1, fun x y h => pr.2.2.2 _ _ ?_⟩
  unfold HammingAdj HammingDist hammingDist at *
  refine le_trans (card_le_card ?_) h
  intro i hi
  simp only [mem_filter, mem_univ, true_and, Function.comp_apply] at *
  exact fun eq => hi (congrArg u eq)

def CloseAcc (r n : ℕ) (α : ℝ) (M : (Fin (r+n) → A) → Measure Bool) :=
  (∀ p, Law p → pairRisk (r := r) (n := n) p p M true ≤ 1/3) ∧
  ∀ p q, Law p → Law q → α ≤ tv p q → pairRisk (r := r) (n := n) p q M false ≤ 1/3

def IndepAcc (α : ℝ) (M : (Fin n → A × B) → Measure Bool) :=
  (∀ p q, Law p → Law q → risk (tensor p q) M true ≤ 1/3) ∧
  ∀ P, Law P → (∀ p q, Law p → Law q → α ≤ tv P (tensor p q)) → risk P M false ≤ 1/3

def bitCode {k : ℕ} (hk : 2 ≤ k) (b : Bool) : Fin k :=
  if b then ⟨1, hk⟩ else ⟨0, by omega⟩

def bitRead {k : ℕ} (i : Fin k) := decide (i.val = 1)

lemma bit_inverse {k : ℕ} (hk : 2 ≤ k) : Function.LeftInverse bitRead (bitCode hk) := by
  intro b; cases b <;> simp [bitRead, bitCode]

theorem finite_closeness_lower {k r : ℕ} (hk : 2 ≤ k) {α ε δ : ℝ}
    (ha : 0 ≤ α) (ha' : α ≤ 1/4) (he : ε ≤ 1)
    {M : (Fin (r+n) → Fin k) → Measure Bool} (pr : ProbApproxDP M HammingAdj ε δ)
    (acc : CloseAcc r n α M) : 1/3 ≤ n*α*(2*ε+δ) ∧ 1/96 ≤ n*α^2 := by
  let u := bitCode hk
  let N := fun x => M (u ∘ x)
  have eq (p q : Bool → ℝ) (b : Bool) :
      pairRisk (r := r) (n := n) (pushLaw u p) (pushLaw u q) M b =
      pairRisk (r := r) (n := n) p q N b := by
    have e (x : Fin r → Bool) (y : Fin n → Bool) :
        Fin.append (u ∘ x) (u ∘ y) = u ∘ Fin.append x y := by
      funext i; cases i using Fin.addCases <;> simp
    simp only [pairRisk, risk, push_iid, e, N]
  have h : CloseAcc r n α N := by
    constructor
    · intro p hp; rw [← eq]; exact acc.1 _ (push_law _ hp)
    · intro p q hp hq hf
      rw [← eq]
      apply acc.2 _ _ (push_law _ hp) (push_law _ hq)
      have t := push_tv bitRead (pushLaw u p) (pushLaw u q)
      rw [push_cancel (bit_inverse hk), push_cancel (bit_inverse hk)] at t
      exact hf.trans t
  have d := recode_private u pr
  exact ⟨unequal_closeness_lower ha ha' he d h.1 h.2, unequal_statistical_lower ha ha' d.1 h.1 h.2⟩

theorem finite_independence_lower {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l) {α ε δ : ℝ}
    (ha : 0 ≤ α) (ha' : α ≤ 1/4) (he : ε ≤ 1)
    {M : (Fin n → Fin k × Fin l) → Measure Bool} (pr : ProbApproxDP M HammingAdj ε δ)
    (acc : IndepAcc α M) : 1/3 ≤ n*(2*α)*(2*ε+δ) ∧ 1/384 ≤ n*α^2 := by
  let u := Prod.map (bitCode hk) (bitCode hl)
  let v : Fin k × Fin l → Cell := Prod.map bitRead bitRead
  have inv : Function.LeftInverse v u := fun x =>
    Prod.ext (bit_inverse hk x.1) (bit_inverse hl x.2)
  let N := fun x => M (u ∘ x)
  have eq (p : Cell → ℝ) (b : Bool) : risk (pushLaw u p) M b = risk p N b :=
    push_iid u p _
  have h : IndepAcc α N := by
    constructor
    · intro p q hp hq
      rw [← eq, push_tensor]
      exact acc.1 _ _ (push_law _ hp) (push_law _ hq)
    · intro p hp hf
      rw [← eq]
      apply acc.2 _ (push_law _ hp)
      intro a b ha hb
      have t := push_tv v (pushLaw u p) (tensor a b)
      rw [push_cancel inv, push_tensor] at t
      exact (hf _ _ (push_law _ ha) (push_law _ hb)).trans t
  have d := recode_private u pr
  exact ⟨independence_lower ha ha' he d h.1 h.2, independence_statistical_lower ha ha' d.1 h.1 h.2⟩



omit [DecidableEq A] in
lemma iid_variance {p : A → ℝ} (hp : Law p) (f : A → ℝ) (n : ℕ) :
    iid p n (fun x => (score f x - n*avg p f)^2) ≤ n * avg p (fun a => f a ^ 2) := by
  let g (a : A) := f a - avg p f
  have hz : avg p g = 0 := by
    simpa [g, sub_eq_add_neg] using avg_affine hp f 1 (-avg p f)
  have he (x : Fin n → A) : score g x = score f x - n*avg p f := by
    simp [score, g, sum_sub_distrib]
  simp only [← he]
  have eq (m : ℕ) : iid p m (score g) = 0 ∧
      iid p m (fun x => score g x ^ 2) = m * avg p (fun a => g a ^ 2) := by
    induction m with
    | zero => simp [iid, score]
    | succ m ih =>
      have h (a : A) : iid p m (fun x => g a + score g x) = g a := by
        simpa [ih.1, add_comm] using iid_affine (n := m) hp (score g) 1 (g a)
      have h' (a : A) : iid p m (fun x => (g a + score g x)^2) =
          1 * g a ^ 2 + m * avg p (fun a => g a ^ 2) := by
        rw [show (fun x : Fin m → A => (g a + score g x)^2) =
            fun x => score g x ^ 2 - ((-2*g a)*score g x + -(g a ^ 2)) by funext x; ring,
          iid_sub, iid_affine hp, ih.1, ih.2]
        ring
      simp only [iid, score_cons, h, h', hz, true_and, Nat.cast_succ]
      rw [avg_affine hp (fun a => g a ^ 2)]
      ring
  rw [(eq n).2]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hh : avg p (fun a => g a ^ 2) =
      avg p (fun a => f a ^ 2) - (avg p f)^2 := by
    have e (a : A) : g a ^ 2 = f a ^ 2 - (2*avg p f*f a + -(avg p f)^2) := by
      unfold g; ring
    simp only [e]
    have h := avg_affine hp f (2*avg p f) (-(avg p f)^2)
    unfold avg at *
    simp only [mul_sub, sum_sub_distrib]
    rw [h]
    ring
  rw [hh]
  exact sub_le_self _ (sq_nonneg _)

def atom (u : A → B) (i : B) (a : A) : ℝ := if u a = i then 1 else 0

def gap (u v : A → B) (i : B) (a : A) := atom u i a - atom v i a

def distanceScore (u v : A → B) (x : Fin n → A) :=
  (∑ i, |score (gap u v i) x|) / 2

omit [Fintype B] [DecidableEq A] in
lemma gap_avg (p : A → ℝ) (u v : A → B) (i : B) :
    avg p (gap u v i) = pushLaw u p i - pushLaw v p i := by
  simp [avg, gap, atom, mul_sub, sum_sub_distrib, pushLaw]

omit [Fintype A] [DecidableEq A] in
lemma gap_mass (u v : A → B) (a : A) : ∑ i, |gap u v i a| ≤ 2 := by
  refine (sum_le_sum (fun i _ => abs_sub (atom u i a) (atom v i a))).trans ?_
  simp [sum_add_distrib, atom, apply_ite abs]
  norm_num


omit [Fintype A] in
lemma distance_sensitivity (u v : A → B) {x y : Fin n → A} (h : HammingAdj x y) :
    |distanceScore u v x - distanceScore u v y| ≤ 2 := by
  by_cases e : x = y
  · simp [e]
  obtain ⟨j,hj⟩ := adjacent_except h e
  unfold distanceScore
  rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2), div_le_iff₀ (by norm_num),
    ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun i =>
    |gap u v i (x j)| + |gap u v i (y j)|) fun i _ => ?_).trans ?_)
  · refine (abs_abs_sub_abs_le _ _).trans ?_
    unfold score
    rw [← sum_sub_distrib, sum_eq_single j]
    · exact abs_sub _ _
    · intro k _ hk; rw [hj k hk, sub_self]
    · simp
  · rw [sum_add_distrib]
    linarith [gap_mass u v (x j), gap_mass u v (y j)]

omit [DecidableEq A] in
theorem distance_mse {p : A → ℝ} (hp : Law p) (u v : A → B) (n : ℕ) :
    iid p n (fun x => (distanceScore u v x - n * tv (pushLaw u p) (pushLaw v p))^2) ≤
      Fintype.card B * (n:ℝ) := by
  let d (i : B) (x : Fin n → A) := score (gap u v i) x - n * avg p (gap u v i)
  have bd (x : Fin n → A) :
      (distanceScore u v x - n * tv (pushLaw u p) (pushLaw v p))^2 ≤
        (Fintype.card B : ℝ)/4 * (∑ i, d i x ^ 2) + 0 := by
    unfold distanceScore tv
    rw [← mul_div_assoc, mul_sum, ← sub_div, ← sum_sub_distrib, div_pow]
    have h := abs_sum_le_sum_abs (s := univ) (fun i =>
      |score (gap u v i) x| - n * |pushLaw u p i - pushLaw v p i|)
    have g := h.trans (sum_le_sum (g := fun i => |d i x|) fun i _ => by
      simpa only [d, gap_avg, abs_mul, Nat.abs_cast] using
        abs_abs_sub_abs_le (score (gap u v i) x) ((n:ℝ) * (pushLaw u p i - pushLaw v p i)))
    have cs := sum_mul_sq_le_sq_mul_sq univ (fun _ : B => (1:ℝ)) (fun i => |d i x|)
    simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one, sq_abs] at cs
    have hh := (pow_le_pow_left₀ (abs_nonneg _) g 2).trans cs
    rw [sq_abs] at hh
    linarith
  have mass : (∑ i, avg p (fun a => gap u v i a ^ 2)) ≤ 2 := by
    unfold avg
    rw [sum_comm]
    refine le_trans (sum_le_sum (g := fun a => p a * 2) fun a _ => ?_) ?_
    · rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (hp.1 _)
      refine le_trans (sum_le_sum (g := fun i => |gap u v i a|) fun i _ => ?_) (gap_mass u v a)
      unfold gap atom
      by_cases h : u a = i <;> by_cases g : v a = i <;> norm_num [h,g]
    · rw [← sum_mul, hp.2, one_mul]
  have var : iid p n (fun x => ∑ i, d i x ^ 2) ≤ (n:ℝ)*2 := by
    have e : iid p n (fun x => ∑ i, d i x ^ 2) = ∑ i, iid p n (fun x => d i x ^ 2) := by
      simp only [iid_sum, mul_sum]
      rw [sum_comm]
    rw [e]
    refine (sum_le_sum (fun i _ => iid_variance hp (gap u v i) n)).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left mass (Nat.cast_nonneg _)
  refine (iid_le hp bd).trans ?_
  rw [iid_affine hp]
  nlinarith [mul_le_mul_of_nonneg_left var (Nat.cast_nonneg (α := ℝ) (Fintype.card B)),
    show 0 ≤ (Fintype.card B : ℝ) * n by positivity]

def distancePMF {T : ℝ} (hT : 0 < T) (s : ℝ) :=
  meanPMF (fun _ : Unit => s) hT (fun _ : Fin 1 => ())

lemma distancePMF_real {T : ℝ} (hT : 0 < T) (s : ℝ) (b : Bool) :
    (distancePMF hT s b).toReal = coin (rejectProb T s) b := by
  simp [distancePMF, meanPMF_real, score]

def distanceTest (u v : A → B) {T : ℝ} (hT : 0 < T) (x : Fin n → A) :=
  (distancePMF hT (distanceScore u v x)).toMeasure

omit [Fintype A] in
theorem distanceTest_private (u v : A → B) {T ε : ℝ} (hT : 0 < T) (he : 0 ≤ ε)
    (hs : 16 ≤ T*ε) : ProbPureDP (distanceTest (n := n) u v hT) HammingAdj ε := by
  refine ⟨fun _ => by unfold distanceTest; infer_instance, he, pureDP_pmf_of_real ?_⟩
  intro x y h b
  rw [distancePMF_real, distancePMF_real]
  have hl : 1/6 ≤ coin (rejectProb T (distanceScore u v y)) b := by
    obtain ⟨h₁,h₂⟩ := reject_bounds hT (distanceScore u v y)
    cases b <;> simp [coin] <;> linarith
  have hh : coin (rejectProb T (distanceScore u v x)) b -
      coin (rejectProb T (distanceScore u v y)) b ≤ ε/6 := by
    cases b
    · simp [coin]
      linarith [reject_diff hT he hs (distance_sensitivity u v (hammingAdj_symm h))]
    · exact reject_diff hT he hs (distance_sensitivity u v h)
  nlinarith [mul_le_mul_of_nonneg_left hl he,
    mul_le_mul_of_nonneg_right (Real.add_one_le_exp ε) (show 0 ≤ coin
      (rejectProb T (distanceScore u v y)) b by linarith)]

omit [DecidableEq A] in
theorem distanceTest_error {p : A → ℝ} (hp : Law p) (u v : A → B)
    {α : ℝ} (ht : 0 < n*α) (hs : 96 * (Fintype.card B : ℝ) ≤ n*α^2) (b : Bool)
    (h : if b then pushLaw u p = pushLaw v p else α ≤ tv (pushLaw u p) (pushLaw v p)) :
    risk (n := n) p (distanceTest u v ht) b ≤ 1/3 := by
  let μ := (n:ℝ) * tv (pushLaw u p) (pushLaw v p)
  have hc : if b then μ = 0 else n*α ≤ |μ| := by
    cases b
    · exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans (le_abs_self _)
    · change pushLaw u p = pushLaw v p at h
      simp [μ, h, tv]
  have hsq : 96 * (Fintype.card B : ℝ) * n ≤ (n*α)^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg n)]
  calc
    _ ≤ iid p n (fun x => 8/(n*α)^2 * (distanceScore u v x - μ)^2 + 1/4) := by
      apply iid_le hp
      intro x
      rw [distanceTest, Measure.real_def, PMF.toMeasure_apply_singleton _ _
        (measurableSet_singleton _), distancePMF_real]
      exact quadratic_envelope ht _ _ b hc
    _ = _ := iid_affine hp (fun x => (distanceScore u v x - μ)^2) _ _
    _ ≤ 8/(n*α)^2 * (Fintype.card B * (n:ℝ)) + 1/4 := by
      gcongr; exact distance_mse hp u v n
    _ ≤ 1/3 := by
      generalize n * α = t at ht hsq ⊢
      field_simp
      linarith



omit [DecidableEq B] in
lemma tensor_left {p : A → ℝ} {q : B → ℝ} (hq : Law q) :
    pushLaw Prod.fst (tensor p q) = p := by
  apply push_ext
  intro f
  rw [push_avg]
  simp [avg, tensor, Fintype.sum_prod_type, ← sum_mul, ← mul_sum, hq.2]

omit [DecidableEq A] in
lemma tensor_right {p : A → ℝ} {q : B → ℝ} (hp : Law p) :
    pushLaw Prod.snd (tensor p q) = q := by
  apply push_ext
  intro f
  rw [push_avg]
  simp [avg, tensor, Fintype.sum_prod_type, mul_assoc, ← mul_sum, ← sum_mul, hp.2]

omit [DecidableEq A] in
lemma iid_append (p : A → ℝ) (r : ℕ) (f : (Fin (r+n) → A) → ℝ) :
    iid p (r+n) f = iid p r (fun x => iid p n (fun y => f (Fin.append x y))) := by
  simp only [iid_sum, mul_sum]
  let e : ((Fin r → A) × (Fin n → A)) ≃ (Fin (r+n) → A) :=
    ⟨fun x => Fin.append x.1 x.2, fun z => (fun i => z (Fin.castAdd n i), fun i => z (Fin.natAdd r i)),
      by intro x; simp, by intro x; funext i; cases i using Fin.addCases <;> simp⟩
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp [e, Fin.prod_univ_add, mul_assoc]

theorem finite_closeness_upper {k r : ℕ} (hr : n ≤ r) {α ε : ℝ} (ha : 0 < α)
    (he : 0 ≤ ε) (hs : 96 * (k:ℝ) ≤ n*α^2) (hd : 16 ≤ n*α*ε) :
    ∃ M : (Fin (r+n) → Fin k) → Measure Bool, ProbPureDP M HammingAdj ε ∧
      CloseAcc r n α M := by
  have hn : 0 < (n:ℝ) := by
    by_contra! h
    have := le_antisymm h (Nat.cast_nonneg n)
    rw [this] at hd; norm_num at hd
  have ht := mul_pos hn ha
  let M := distanceTest (n := n) (Prod.fst : Fin k × Fin k → _) Prod.snd ht
  have pr : ProbPureDP M HammingAdj ε := distanceTest_private _ _ ht he hd
  refine ⟨fun x => M (zipBlocks hr x), ⟨fun _ => pr.1 _, he,
    fun _ _ h => pr.2.2 _ _ (zipBlocks_adj hr h)⟩, ?_, ?_⟩
  · intro p hp
    rw [pairRisk_zip hr hp]
    apply distanceTest_error (tensor_law hp hp) _ _ ht (by simpa using hs)
    simp only [↓reduceIte, tensor_left hp, tensor_right hp]
  · intro p q hp hq h
    rw [pairRisk_zip hr hp]
    apply distanceTest_error (tensor_law hp hq) _ _ ht (by simpa using hs)
    simpa only [Bool.false_eq_true, ↓reduceIte, tensor_left hq, tensor_right hp] using h

theorem finite_independence_upper {k l : ℕ} {α ε : ℝ} (ha : 0 < α)
    (he : 0 ≤ ε) (hs : 96 * ((k:ℝ)*l) ≤ n*α^2) (hd : 16 ≤ n*α*ε) :
    ∃ M : (Fin (n+n) → Fin k × Fin l) → Measure Bool, ProbPureDP M HammingAdj ε ∧
      IndepAcc α M := by
  have hn : 0 < (n:ℝ) := by
    by_contra! h
    have := le_antisymm h (Nat.cast_nonneg n)
    rw [this] at hd; norm_num at hd
  have ht := mul_pos hn ha
  let u := Prod.fst (α := Fin k × Fin l) (β := Fin k × Fin l)
  let v := Prod.map (Prod.fst : Fin k × Fin l → _) (Prod.snd : Fin k × Fin l → _)
  let M := distanceTest (n := n) u v ht
  have pr : ProbPureDP M HammingAdj ε := distanceTest_private _ _ ht he hd
  have h (p : Fin k × Fin l → ℝ) (hp : Law p) (b : Bool)
      (hb : if b then p = tensor (pushLaw Prod.fst p) (pushLaw Prod.snd p)
        else α ≤ tv p (tensor (pushLaw Prod.fst p) (pushLaw Prod.snd p))) :
      risk p (fun x => M (zipBlocks (le_refl n) x)) b ≤ 1/3 := by
    rw [risk, iid_append p n]
    change pairRisk (r := n) (n := n) p p (fun x => M (zipBlocks (le_refl n) x)) b ≤ _
    rw [pairRisk_zip (le_refl n) hp]
    apply distanceTest_error (tensor_law hp hp) u v ht (by simpa using hs)
    simpa only [u, v, tensor_left hp, push_tensor] using hb
  refine ⟨fun x => M (zipBlocks (le_refl n) x), ⟨fun _ => pr.1 _, he,
    fun _ _ e => pr.2.2 _ _ (zipBlocks_adj _ e)⟩, ?_, ?_⟩
  · intro p q hp hq
    apply h _ (tensor_law hp hq)
    simp only [↓reduceIte, tensor_left hq, tensor_right hp]
  · intro p hp hf
    exact h p hp false (hf _ _ (push_law _ hp) (push_law _ hp))


section FiniteLocal

variable {k : ℕ} [NeZero k]

abbrev ReportsPair (k : ℕ) := Fin k × Fin k

def localRow (u v : A → Fin k) (e d : ℝ) (x : A) :=
  (rrFinPMF e (u x)).toMeasure.prod (rrFinPMF d (v x)).toMeasure

def localRows (u v : A → Fin k) (e d : ℝ) (x : Fin n → A) :=
  Measure.pi fun i => localRow u v e d (x i)

omit [Fintype A] in
lemma localRows_private (u v : A → Fin k) {e d : ℝ} (he : 0 ≤ e) (hd : 0 ≤ d) :
    ProbPureDP (localRows (n := n) u v e d) HammingAdj (e+d) := by
  have law (x : A) : IsProbabilityMeasure (localRow u v e d x) := by
    unfold localRow; infer_instance
  have pr (f : A → Fin k) {t : ℝ} (ht : 0 ≤ t) :
      PureDP (fun x => (rrFinPMF t (f x)).toMeasure) (fun _ _ => True) t :=
    fun x y _ => rrFinPMF_pureDP (Adj := fun _ _ => True) ht (f x) (f y) trivial
  have pr' : PureDP (localRow u v e d) (fun _ _ => True) (e+d) :=
    (pr u he).prod_comp (pr v hd)
  refine ⟨fun _ => by unfold localRows; infer_instance, add_nonneg he hd, ?_⟩
  refine PureDP.parallel_pi (α := Fin n → A) (Adj := HammingAdj)
    (B := fun _ : Fin n => A) (β := fun _ => ReportsPair k)
    (AdjB := fun _ _ _ => True) (fun j x => x j) ?_
    (fun _ => localRow u v e d) (add_nonneg he hd) (fun _ => pr')
  intro x y h
  by_cases hx : x = y
  · exact Or.inl (fun _ => by rw [hx])
  obtain ⟨i,hi⟩ := adjacent_except h hx
  exact Or.inr ⟨i,trivial,hi⟩

omit [Fintype A] in
lemma localRows_map (u v : A → Fin k) {e d : ℝ} (he : 0 ≤ e) (hd : 0 ≤ d)
    {Y : Type*} [MeasurableSpace Y] (f : (Fin n → ReportsPair k) → Y) :
    ProbPureDP (fun x => (localRows u v e d x).map f) HammingAdj (e+d) := by
  have h := localRows_private (n := n) u v he hd
  exact ⟨fun _ => (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr
    (h.1 _), h.2.1, h.2.2.postprocess_map Measurable.of_discrete⟩

def rowMix (p : A → ℝ) (u v : A → Fin k) (e d : ℝ) (y : ReportsPair k) :=
  ∑ a, p a * (localRow u v e d a).real {y}

def decideDistance (T : ℝ) (y : Fin n → ReportsPair k) :=
  decide (T/2 ≤ distanceScore Prod.fst Prod.snd y)

def sanitizedTest (u v : A → Fin k) (e d T : ℝ) (x : Fin n → A) :=
  (localRows u v e d x).map (decideDistance T)

omit [DecidableEq A] in
lemma sanitized_risk (p : A → ℝ) (u v : A → Fin k) (e d T : ℝ) (b : Bool) :
    risk (n := n) p (sanitizedTest u v e d T) b =
      iid (rowMix p u v e d) n (fun y => if decideDistance T y = b then 1 else 0) := by
  have point (x : Fin n → A) :
      (sanitizedTest u v e d T x).real {b} =
      ∑ y : Fin n → ReportsPair k, (∏ i, (localRow u v e d (x i)).real {y i}) *
        (if decideDistance T y = b then 1 else 0) := by
    have law (a : A) : IsProbabilityMeasure (localRow u v e d a) := by
      unfold localRow; infer_instance
    have := (show IsProbabilityMeasure (localRows u v e d x) by unfold localRows; infer_instance)
    rw [Measure.real_def, sanitizedTest, Measure.map_apply Measurable.of_discrete
      (measurableSet_singleton _)]
    rw [show (decideDistance (n := n) (k := k) T) ⁻¹' {b} =
      (↑(univ.filter (fun y : Fin n → ReportsPair k => decideDistance T y = b)) :
        Set (Fin n → ReportsPair k)) by ext; simp, ← sum_measure_singleton,
        ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _), sum_filter]
    refine sum_congr rfl fun y _ => ?_
    rw [localRows, Measure.pi_singleton, ENNReal.toReal_prod]
    simp [Measure.real_def]
  rw [risk, iid_sum, iid_sum]
  simp only [point, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  unfold rowMix
  rw [Fintype.prod_sum, sum_mul]
  exact sum_congr rfl fun x _ => by rw [prod_mul_distrib, mul_assoc]

def rrWeight (e : ℝ) (a i : Fin k) := (rrFinPMF e a i).toReal

lemma rrWeight_law (e : ℝ) (a : Fin k) : Law (rrWeight e a) := by
  refine ⟨fun _ => ENNReal.toReal_nonneg, ?_⟩
  unfold rrWeight
  rw [← ENNReal.toReal_sum (fun i _ => PMF.apply_ne_top _ _),
    show ∑ i, rrFinPMF e a i = 1 by simpa only [tsum_fintype] using (rrFinPMF e a).tsum_coe, ENNReal.toReal_one]

def attenuation (k : ℕ) (e : ℝ) := (Real.exp e - 1) / (Real.exp e + k - 1)

omit [DecidableEq A] in
lemma rr_marginal {p : A → ℝ} (hp : Law p) (u : A → Fin k) (e : ℝ) (i : Fin k) :
    (∑ a, p a * rrWeight e (u a) i) =
      1 / (Real.exp e + k - 1) + attenuation k e * pushLaw u p i := by
  have hk : (1:ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
  have ht : 0 < Real.exp e + k - 1 := by linarith [Real.exp_pos e]
  have h (a : A) : p a * rrWeight e (u a) i =
      p a * (1 / (Real.exp e + k - 1)) + attenuation k e * (if u a = i then p a else 0) := by
    unfold rrWeight attenuation
    rw [rrFinPMF_apply, ENNReal.toReal_ofReal (by split <;> positivity)]
    by_cases h : u a = i
    · rw [ite_eq_left h, ite_eq_left h.symm]; ring
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]; ring
  simp only [h, sum_add_distrib, ← sum_mul, ← mul_sum, hp.2, one_mul, pushLaw]

omit [DecidableEq A] in
lemma rowMix_stats {p : A → ℝ} (hp : Law p) (u v : A → Fin k) (e d : ℝ) :
    Law (rowMix p u v e d) ∧
    (∀ i, pushLaw Prod.fst (rowMix p u v e d) i =
      1 / (Real.exp e + k - 1) + attenuation k e * pushLaw u p i) ∧
    ∀ i, pushLaw Prod.snd (rowMix p u v e d) i =
      1 / (Real.exp d + k - 1) + attenuation k d * pushLaw v p i := by
  let w (a : A) := tensor (rrWeight e (u a)) (rrWeight d (v a))
  have eq (y : ReportsPair k) : rowMix p u v e d y = ∑ a, p a * w a y := by
    obtain ⟨i,j⟩ := y
    unfold rowMix
    refine sum_congr rfl fun a _ => ?_
    rw [Measure.real_def, localRow, ← Set.singleton_prod_singleton, Measure.prod_prod,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), ENNReal.toReal_mul]
    rfl
  have hw (a : A) : Law (w a) := tensor_law (rrWeight_law _ _) (rrWeight_law _ _)
  have aux (f : ReportsPair k → Fin k) (i : Fin k) :
      pushLaw f (rowMix p u v e d) i = ∑ a, p a * pushLaw f (w a) i := by
    simp only [pushLaw, eq, mul_sum, mul_ite, mul_zero]
    rw [sum_comm (f := fun a y => if f y = i then p a * w a y else 0)]
    exact sum_congr rfl fun y _ => by split <;> simp
  refine ⟨⟨fun y => by rw [eq]; exact sum_nonneg fun a _ => mul_nonneg (hp.1 _) ((hw a).1 _),
    ?_⟩, fun i => ?_, fun i => ?_⟩
  · simp only [eq]
    rw [sum_comm]
    simp only [← mul_sum, (hw _).2, mul_one, hp.2]
  · simp only [aux, w, tensor_left (rrWeight_law _ _), rr_marginal hp]
  · simp only [aux, w, tensor_right (rrWeight_law _ _), rr_marginal hp]


omit [NeZero k] in
lemma sanitized_error {p : ReportsPair k → ℝ} (hp : Law p)
    {α : ℝ} (ht : 0 < (n:ℝ)*α) (hs : 12 * (k:ℝ) ≤ n*α^2) (b : Bool)
    (h : if b then tv (pushLaw Prod.fst p) (pushLaw Prod.snd p) = 0 else
      α ≤ tv (pushLaw Prod.fst p) (pushLaw Prod.snd p)) :
    iid p n (fun y => if decideDistance (n*α) y = b then 1 else 0) ≤ 1/3 := by
  let μ := (n:ℝ)*tv (pushLaw Prod.fst p) (pushLaw Prod.snd p)
  have hsq : 12 * (k:ℝ) * n ≤ (n*α)^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg n)]
  have bd (y : Fin n → ReportsPair k) :
      (if decideDistance (n*α) y = b then (1:ℝ) else 0) ≤
        4/(n*α)^2 * (distanceScore Prod.fst Prod.snd y - μ)^2 + 0 := by
    split
    · rename_i e
      have hh : n*α ≤ 2*|distanceScore Prod.fst Prod.snd y - μ| := by
        cases b
        · simp only [decideDistance, decide_eq_false_iff_not, not_le] at e
          have hm : n*α ≤ μ := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
          linarith [neg_le_abs (distanceScore Prod.fst Prod.snd y - μ)]
        · simp only [decideDistance, decide_eq_true_eq] at e
          have hm : μ = 0 := by simp [μ, show tv (pushLaw Prod.fst p) (pushLaw Prod.snd p) = 0 from h]
          linarith [le_abs_self (distanceScore Prod.fst Prod.snd y - μ)]
      have hs' := pow_le_pow_left₀ ht.le hh 2
      rw [mul_pow (2:ℝ), sq_abs] at hs'
      rw [add_zero, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    · positivity
  refine (iid_le hp bd).trans ?_
  rw [iid_affine hp, add_zero]
  have v := distance_mse hp Prod.fst Prod.snd n
  rw [Fintype.card_fin] at v
  refine (mul_le_mul_of_nonneg_left v (show 0 ≤ 4/(n*α)^2 by positivity)).trans ?_
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

omit [NeZero k] in
lemma attenuation_pos {e : ℝ} (he : 0 < e) : 0 < attenuation k e := by
  have h := Real.one_lt_exp_iff.mpr he
  exact div_pos (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) k])

omit [DecidableEq A] in
lemma sanitized_tv {p : A → ℝ} (hp : Law p) (u v : A → Fin k) {e : ℝ} (he : 0 < e) :
    tv (pushLaw Prod.fst (rowMix p u v e e)) (pushLaw Prod.snd (rowMix p u v e e)) =
      attenuation k e * tv (pushLaw u p) (pushLaw v p) := by
  obtain ⟨_,l,r⟩ := rowMix_stats hp u v e e
  unfold tv
  simp only [l, r, add_sub_add_left_eq_sub, ← mul_sub, abs_mul,
    abs_of_pos (attenuation_pos he), ← mul_sum, mul_div_assoc]

def flat (k : ℕ) (_ : Fin k) : ℝ := 1/k

omit [DecidableEq A] in
lemma sanitized_uniform_tv {p : A → ℝ} (hp : Law p) (u v : A → Fin k) {e : ℝ} (he : 0 < e) :
    tv (pushLaw Prod.fst (rowMix p u v e 0)) (pushLaw Prod.snd (rowMix p u v e 0)) =
      attenuation k e * tv (pushLaw u p) (flat k) := by
  obtain ⟨_,l,r⟩ := rowMix_stats hp u v e 0
  have hk : (1:ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
  have ht : 0 < Real.exp e + k - 1 := by linarith [Real.exp_pos e]
  have h (i : Fin k) : pushLaw Prod.fst (rowMix p u v e 0) i -
      pushLaw Prod.snd (rowMix p u v e 0) i = attenuation k e * (pushLaw u p i - flat k i) := by
    rw [l,r]
    simp only [attenuation, Real.exp_zero, sub_self, zero_div, zero_mul, add_zero,
      show 1+(k:ℝ)-1 = k by ring, flat]
    field_simp
    ring
  unfold tv
  simp only [h, abs_mul, abs_of_pos (attenuation_pos he), ← mul_sum, mul_div_assoc]


def reportCounts (H K : Finset (Fin n)) (y : Fin n → ReportsPair k) (i : Fin k) :=
  (∑ j ∈ H, atom Prod.fst i (y j)) - ∑ j ∈ K, atom Prod.snd i (y j)

def reportView (H K : Finset (Fin n)) (T : ℝ) (y : Fin n → ReportsPair k) :=
  (reportCounts H K y, decideDistance T y)

omit [NeZero k] in
lemma counts_final (T : ℝ) (y : Fin n → ReportsPair k) :
    decideDistance T y = decide (T/2 ≤ (∑ i, |reportCounts univ univ y i|)/2) := by
  simp [decideDistance, distanceScore, score, gap, sum_sub_distrib, reportCounts]
  rfl

def finiteClose (n : ℕ) (e T : ℝ) (x : Fin (n+n) → Fin k) :=
  sanitizedTest Prod.fst Prod.snd e e T (zipBlocks (le_refl n) x)

def finiteView (e T : ℝ) (H K : Finset (Fin n)) (x : Fin (n+n) → Fin k) :=
  (localRows Prod.fst Prod.snd e e (zipBlocks (le_refl n) x)).map (reportView H K T)

theorem finiteView_private {e : ℝ} (he : 0 ≤ e) (T : ℝ) (H K : Finset (Fin n)) :
    ProbPureDP (finiteView (k := k) e T H K) HammingAdj (e+e) := by
  have pr := localRows_map (Prod.fst : ReportsPair k → _) Prod.snd he he (reportView H K T)
  exact ⟨fun _ => pr.1 _, pr.2.1, fun _ _ h => pr.2.2 _ _ (zipBlocks_adj _ h)⟩

lemma finiteView_final (e T : ℝ) (H K : Finset (Fin n)) (x : Fin (n+n) → Fin k) :
    (finiteView e T H K x).map Prod.snd = finiteClose n e T x := by
  rw [finiteView, Measure.map_map measurable_snd Measurable.of_discrete]
  rfl

def finiteShuffle (e : ℝ) (H K : Finset (Fin n)) (x : Fin (n+n) → Fin k) :=
  (localRows Prod.fst Prod.snd e e (zipBlocks (le_refl n) x)).map fun y =>
    (reportCounts H ∅ y, reportCounts ∅ K y)

theorem finiteShuffle_private {e : ℝ} (he : 0 ≤ e) (H K : Finset (Fin n)) :
    ProbPureDP (finiteShuffle (k := k) e H K) HammingAdj (e+e) := by
  have pr := localRows_map (Prod.fst : ReportsPair k → _) Prod.snd he he
    (fun y => (reportCounts H ∅ y, reportCounts ∅ K y))
  exact ⟨fun _ => pr.1 _, pr.2.1, fun _ _ h => pr.2.2 _ _ (zipBlocks_adj _ h)⟩

theorem finite_pan_closeness_upper {α e : ℝ} (ha : 0 < α) (he : 0 < e)
    (hs : 12 * (k:ℝ) ≤ n*(attenuation k e * α)^2) :
    CloseAcc n n α (finiteClose (k := k) n e (n*(attenuation k e * α))) := by
  have hn : 0 < (n:ℝ) := by
    by_contra! h
    rw [le_antisymm h (Nat.cast_nonneg _)] at hs
    have hk : (0:ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
    linarith
  have ht := mul_pos hn (mul_pos (attenuation_pos (k := k) he) ha)
  have aux (p q : Fin k → ℝ) (hp : Law p) (hq : Law q) (b : Bool)
      (h : if b then p = q else α ≤ tv p q) :
      pairRisk (r := n) (n := n) p q (finiteClose n e (n*(attenuation k e * α))) b ≤ 1/3 := by
    unfold finiteClose
    rw [pairRisk_zip (le_refl n) hp, sanitized_risk]
    have hl := tensor_law hp hq
    apply sanitized_error (rowMix_stats hl Prod.fst Prod.snd e e).1 ht hs
    rw [sanitized_tv hl _ _ he, tensor_left hq, tensor_right hp]
    cases b
    · exact mul_le_mul_of_nonneg_left h (attenuation_pos he).le
    · change p = q at h
      simp [h, tv]
  exact ⟨fun p hp => aux p p hp hp true rfl, fun p q hp hq h => aux p q hp hq false h⟩

theorem finite_pan_uniformity_upper {α e : ℝ} (ha : 0 < α) (he : 0 < e)
    (hs : 12 * (k:ℝ) ≤ n*(attenuation k e * α)^2) :
    let T := (n:ℝ)*(attenuation k e * α)
    (∀ H : Finset (Fin n), ProbPureDP (fun x : Fin n → Fin k =>
      (localRows id id e 0 x).map (reportView H H T)) HammingAdj e) ∧
    ∀ p : Fin k → ℝ, Law p → ∀ b : Bool, (if b then p = flat k else α ≤ tv p (flat k)) →
      risk (n := n) p (sanitizedTest id id e 0 T) b ≤ 1/3 := by
  intro T
  refine ⟨?_, ?_⟩
  · intro H
    simpa only [add_zero] using localRows_map (id : Fin k → _) id he.le (le_refl 0) (reportView H H T)
  intro p hp b h
  have hn : 0 < (n:ℝ) := by
    by_contra! h
    rw [le_antisymm h (Nat.cast_nonneg _)] at hs
    have hk : (0:ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
    linarith
  have ht := mul_pos hn (mul_pos (attenuation_pos (k := k) he) ha)
  rw [sanitized_risk]
  apply sanitized_error (rowMix_stats hp id id e 0).1 ht hs
  have eq : pushLaw id p = p := push_ext _ _ fun f => push_avg id p f
  rw [sanitized_uniform_tv hp _ _ he, eq]
  cases b
  · exact mul_le_mul_of_nonneg_left h (attenuation_pos he).le
  · change p = flat k at h
    simp [h, tv]

end FiniteLocal

theorem four_closeness_witness :
    ∃ M : (Fin (8192+6144) → Fin 4) → Measure Bool, ProbPureDP M HammingAdj (1/64) ∧
      CloseAcc 8192 6144 (1/4) M :=
  finite_closeness_upper (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem four_closeness_impossible (r : ℕ)
    {M : (Fin (r+32) → Fin 4) → Measure Bool} (pr : ProbApproxDP M HammingAdj (1/64) (1/1280)) :
    ¬ CloseAcc r 32 (1/4) M := by
  intro h
  have t := (finite_closeness_lower (by decide) (by norm_num) le_rfl (by norm_num) pr h).1
  norm_num at t

theorem four_independence_witness :
    ∃ M : (Fin (24576+24576) → Fin 4 × Fin 4) → Measure Bool, ProbPureDP M HammingAdj (1/64) ∧
      IndepAcc (1/4) M :=
  finite_independence_upper (n := 24576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem four_independence_impossible
    {M : (Fin 16 → Fin 4 × Fin 4) → Measure Bool} (pr : ProbApproxDP M HammingAdj (1/64) (1/1280)) :
    ¬ IndepAcc (1/4) M := by
  intro h
  have t := (finite_independence_lower (by decide) (by decide) (by norm_num) le_rfl
    (by norm_num) pr h).1
  norm_num at t


section TwoBlockShuffle

def maskUsers (H : Finset (Fin n)) (d x : Fin n → A) (i : Fin n) :=
  if i ∈ H then x i else d i

omit [Fintype A] in
lemma mask_adj (H : Finset (Fin n)) (d : Fin n → A) {x y : Fin n → A}
    (h : HammingAdj x y) : HammingAdj (maskUsers H d x) (maskUsers H d y) := by
  unfold HammingAdj HammingDist hammingDist at *
  refine le_trans (card_le_card ?_) h
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _, fun eq => (mem_filter.mp hi).2 ?_⟩
  simp [maskUsers, eq]

/- The order places the dummy users at the ends. Each half of a cut is
an honest set. The two independent transcripts are combined by the analyzer. -/
omit [Fintype A] in
theorem shuffle_cut_private {S : Type*} [MeasurableSpace S]
    (R : Finset (Fin (2*n)) → (Fin (2*n) → A) → Measure S)
    {ε δ γ : ℝ} (robust : ∀ H : Finset (Fin (2*n)), ⌈2*γ*n⌉₊ ≤ H.card → ProbApproxDP (R H) HammingAdj ε δ)
    (d : Fin (2*n) → A) (H : Finset (Fin (2*n)))
    (hH : ⌈2*γ*n⌉₊ ≤ H.card) (hK : ⌈2*γ*n⌉₊ ≤ Hᶜ.card)
    (f : S × S → Bool) (hf : Measurable f) :
    ProbApproxDP (fun x =>
      ((R H (maskUsers H d x)).prod (R Hᶜ (maskUsers Hᶜ d x))).map
        (fun z => (z.1, f z))) HammingAdj ε δ := by
  have p := robust H hH
  have q := robust Hᶜ hK
  have := p.1
  have := q.1
  have hm : Measurable (fun z : S × S => (z.1, f z)) := measurable_fst.prodMk hf
  refine ⟨fun _ => (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr
    (by infer_instance), p.2.1, p.2.2.1, ?_⟩
  apply ApproxDP.postprocess_map _ hm
  refine ApproxDP.parallel_prod (maskUsers H d) (maskUsers Hᶜ d) ?_ p.2.2.2 q.2.2.2
  intro x y h
  by_cases e : x = y
  · exact Or.inl ⟨mask_adj H d h, by rw [e]⟩
  obtain ⟨i,hi⟩ := adjacent_except h e
  by_cases g : i ∈ H
  · left
    refine ⟨mask_adj H d h, ?_⟩
    funext j
    by_cases hj : j = i
    · simp [hj, maskUsers, g]
    · simp [maskUsers, hi j hj]
  · right
    refine ⟨?_, mask_adj Hᶜ d h⟩
    funext j
    by_cases hj : j = i
    · simp [hj, maskUsers, g]
    · simp [maskUsers, hi j hj]

def streamSlots (n : ℕ) (γ : ℝ) := min n (2*n - 2*⌈2*γ*n⌉₊)

theorem shuffle_capacity {γ : ℝ} (hg : 0 ≤ γ) (hn : 2 ≤ (1-2*γ)*n) :
    (1-2*γ)*n ≤ (streamSlots n γ : ℝ) ∧
    ∀ τ ≤ streamSlots n γ, ∃ H : Finset (Fin (2*n)),
      H.card = ⌈2*γ*n⌉₊ + τ ∧ ⌈2*γ*n⌉₊ ≤ Hᶜ.card := by
  have h := Nat.ceil_lt_add_one (show 0 ≤ 2*γ*n by positivity)
  have hc : ⌈2*γ*n⌉₊ ≤ n := by
    exact_mod_cast (show (⌈2*γ*n⌉₊:ℝ) ≤ n by linarith)
  constructor
  · unfold streamSlots
    rw [Nat.cast_min, Nat.cast_sub (by omega)]
    push_cast
    exact le_min (by nlinarith [show 0 ≤ γ*n by positivity]) (by linarith)
  · intro τ hτ
    unfold streamSlots at hτ
    obtain ⟨H,_,hH⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (2*n))))
      (n := ⌈2*γ*n⌉₊ + τ) (by simp; omega)
    exact ⟨H, hH, by rw [card_compl, Fintype.card_fin]; omega⟩

end TwoBlockShuffle

section MixtureLower

variable {m t : ℕ}

def baseline (m t : ℕ) (_ : Alphabet m t) : ℝ := 1/(2*(m:ℝ)+t)

lemma baseline_law (hm : 0 < m) (t : ℕ) : Law (baseline m t) := by
  refine ⟨fun _ => by unfold baseline; positivity, ?_⟩
  simp [baseline]
  field_simp

lemma paninski_expansion (t : ℕ) (α : ℝ) (z : Signs m) (f : Alphabet m t → ℝ) :
    avg (paninski t α z) f - avg (baseline m t) f =
      ∑ i, α/m * (f (.inl (i,z i)) - f (.inl (i,!(z i)))) := by
  unfold avg
  rw [← sum_sub_distrib, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [paninski, baseline, sub_self, sum_const_zero, add_zero]
  apply sum_congr rfl
  intro i _
  cases h : z i <;> simp <;> ring

lemma paninski_hybrid_step (hm : 0 < m) {α c : ℝ} (ha : 0 ≤ α)
    (hl : ∀ z : Signs m, Law (paninski t α z))
    (f : (Fin (n+1) → Alphabet m t) → ℝ)
    (hf : ∀ x y, HammingAdj x y → f x - f y ≤ c) :
    (∑ z : Signs m, (iid (paninski t α z) (n+1) f -
      iid (paninski t α z) n (fun x => avg (baseline m t) (fun a => f (Fin.cons a x))))) ≤
      Fintype.card (Signs m) * (2*n*α^2*c/m) := by
  let F (z : Signs m) (a : Alphabet m t) := iid (paninski t α z) n (fun x => f (Fin.cons a x))
  let D (i : Fin m) (z : Signs m) := F z (.inl (i,z i)) - F z (.inl (i,!(z i)))
  have eq (z : Signs m) : iid (paninski t α z) (n+1) f -
      iid (paninski t α z) n (fun x => avg (baseline m t) (fun a => f (Fin.cons a x))) =
      ∑ i, α/m * D i z := by
    rw [iid_avg _ _ (fun x a => f (Fin.cons a x))]
    exact paninski_expansion t α z (F z)
  have bd (i : Fin m) (z : Signs m) :
      D i z + D i (flipAt i z) ≤ 2*(n*(2*α/m)*c) := by
    have H (a : Alphabet m t) (u v : Signs m)
        (s : Shift (paninski t α u) (paninski t α v) (2*α/m)) :
        F u a - F v a ≤ n*(2*α/m)*c :=
      iid_oscillation (hl u) (hl v) s (fun _ _ h => hf _ _ (cons_adj a h))
    have s := paninski_shift t ha i z
    unfold D
    simp only [flipAt_apply, ↓reduceIte, Bool.not_not]
    linarith [H (.inl (i,z i)) _ _ s, H (.inl (i,!(z i))) _ _ s.symm]
  have coord (i : Fin m) : (∑ z, D i z) ≤ Fintype.card (Signs m) * (n*(2*α/m)*c) := by
    have h := sum_le_sum (s := univ) (fun z _ => bd i z)
    rw [sum_add_distrib, Equiv.sum_comp (flipAt i) (D i), sum_const, card_univ,
      nsmul_eq_mul] at h
    linarith
  simp only [eq]
  rw [sum_comm]
  simp only [← mul_sum]
  rw [mul_sum]
  refine (sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (coord i) (show 0 ≤ α/m by positivity)).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  apply le_of_eq
  field_simp

theorem paninski_hybrid (hm : 0 < m) {α c : ℝ} (ha : 0 ≤ α) (hc : 0 ≤ c)
    (hl : ∀ z : Signs m, Law (paninski t α z))
    (f : (Fin n → Alphabet m t) → ℝ)
    (hf : ∀ x y, HammingAdj x y → f x - f y ≤ c) :
    (∑ z : Signs m, (iid (paninski t α z) n f - iid (baseline m t) n f)) ≤
      Fintype.card (Signs m) * ((n:ℝ)^2*α^2*c/m) := by
  induction n with
  | zero => simp [iid]
  | succ n ih =>
    let g (x : Fin n → Alphabet m t) := avg (baseline m t) (fun a => f (Fin.cons a x))
    have hg (x y) (h : HammingAdj x y) : g x - g y ≤ c := by
      unfold g avg
      rw [← sum_sub_distrib]
      refine (sum_le_sum (g := fun a => baseline m t a * c) fun a _ => ?_).trans ?_
      · rw [← mul_sub]
        exact mul_le_mul_of_nonneg_left (hf _ _ (cons_adj a h)) ((baseline_law hm t).1 _)
      · rw [← sum_mul, (baseline_law hm t).2, one_mul]
    have eq : iid (baseline m t) (n+1) f = iid (baseline m t) n g :=
      (iid_avg _ _ (fun x a => f (Fin.cons a x))).symm
    rw [eq]
    have h := paninski_hybrid_step hm ha hl f hf
    have h' := ih g hg
    simp only [sum_sub_distrib, g] at h h' ⊢
    push_cast
    have hpos : 0 ≤ (Fintype.card (Signs m) : ℝ) * (α^2*c/m) := by positivity
    simp only [div_eq_mul_inv] at h h' hpos ⊢
    linarith

end MixtureLower

omit [Fintype A] in
lemma rejection_oscillation {M : (Fin n → A) → Measure Bool} {ε δ : ℝ}
    (priv : ProbApproxDP M HammingAdj ε δ) (he : ε ≤ 1) (x y) (h : HammingAdj x y) :
    (M x).real {true} - (M y).real {true} ≤ 2*ε+δ := by
  have := priv.1 y
  have hdp := priv.2.2.2 x y h {true} (measurableSet_singleton _)
  have r := ENNReal.toReal_mono (by finiteness) hdp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal priv.2.2.1] at r
  have hy : (M y).real {true} ≤ 1 := measureReal_le_one
  have hy' : 0 ≤ (M y).real {true} := measureReal_nonneg
  change (M x).real {true} ≤ Real.exp ε * (M y).real {true} + δ at r
  nlinarith [exp_budget priv.2.1 he, priv.2.1]

section SamplingMixture

variable {m t : ℕ}

omit [DecidableEq A] [DecidableEq B] in
lemma iid_sum_family (p : A → ℝ) (f : B → (Fin n → A) → ℝ) :
    iid p n (fun x => ∑ z, f z x) = ∑ z, iid p n (f z) := by
  simp only [iid_sum, mul_sum]
  rw [sum_comm]

omit [DecidableEq A] [DecidableEq B] in
lemma mixture_second_lower {p : A → ℝ} (hp : Law p) (q : B → A → ℝ)
    (hq : ∀ z, Law (q z)) (L : B → A → ℝ) (hL : ∀ z a, p a * L z a = q z a)
    {F : (Fin n → A) → ℝ} (hf : ∀ x, 0 ≤ F x ∧ F x ≤ 1)
    (step : ∀ z, 1/3 ≤ iid (q z) n F - iid p n F) :
    13/12 * (Fintype.card B : ℝ)^2 ≤
      ∑ z, ∑ w, (∑ a, p a * (L z a * L w a))^n := by
  let R (z : B) (x : Fin n → A) := ∏ i, L z (x i)
  let T (x : Fin n → A) := ∑ z, R z x
  let C := (Fintype.card B : ℝ)
  have changeLaw (f : (Fin n → A) → ℝ) :
      iid p n (fun x => T x * f x) = ∑ z, iid (q z) n f := by
    simp only [T, sum_mul]
    rw [iid_sum_family p (fun z x => R z x * f x)]
    refine sum_congr rfl fun z _ => ?_
    rw [iid_sum, iid_sum]
    exact sum_congr rfl fun x _ => by
      unfold R; rw [← mul_assoc, ← prod_mul_distrib]; simp only [hL]
  have first : iid p n T = C := by
    simpa only [C, mul_one, iid_const (hq _), sum_const, card_univ, nsmul_eq_mul] using
      changeLaw (fun _ => 1)
  have second : iid p n (fun x => T x ^ 2) =
      ∑ z, ∑ w, (∑ a, p a * (L z a * L w a))^n := by
    have e (x : Fin n → A) : T x ^ 2 = ∑ z, ∑ w, R z x * R w x := by
      unfold T; rw [sq, sum_mul]; simp only [mul_sum]
    simp only [e]
    rw [iid_sum_family p (fun z x => ∑ w, R z x * R w x)]
    refine sum_congr rfl fun z _ => ?_
    rw [iid_sum_family p (fun w x => R z x * R w x)]
    refine sum_congr rfl fun w _ => ?_
    rw [iid_sum]
    calc
      _ = ∏ _i : Fin n, ∑ a, p a * (L z a * L w a) := by
        rw [Fintype.prod_sum]
        exact sum_congr rfl fun x _ => by simp only [R, prod_mul_distrib]
      _ = _ := by simp
  have b (x) : C * (T x * F x - (C * F x + 0)) + 0 ≤ T x ^ 2 - (2*C*T x + -(5/4)*C^2) := by
    have t : F x ^ 2 ≤ 1 := by nlinarith [(hf x).1, (hf x).2]
    nlinarith [sq_nonneg (T x - C - C*F x/2), mul_le_mul_of_nonneg_left t (sq_nonneg C)]
  have g := iid_le hp b
  rw [iid_affine hp, iid_sub, iid_affine hp, changeLaw, iid_sub, second, iid_affine hp, first] at g
  have d := sum_le_sum (s := univ) (fun z _ => step z)
  simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul] at d
  unfold C at g
  linarith [mul_le_mul_of_nonneg_left d (Nat.cast_nonneg (α := ℝ) (Fintype.card B))]

def signMatch (u v : Bool) : ℝ := if u = v then 1 else -1

lemma sign_mgf (z : Signs m) (x : ℝ) :
    (∑ w : Signs m, Real.exp (x * ∑ i, signMatch (z i) (w i))) ≤
      Fintype.card (Signs m) * Real.exp (m * (x^2/2)) := by
  have bd (i : Fin m) : (∑ b, Real.exp (x * signMatch (z i) b)) ≤ 2 * Real.exp (x^2/2) := by
    have h := Real.cosh_le_exp_half_sq x
    rw [Real.cosh_eq] at h
    cases e : z i <;> simp [signMatch] <;> linarith
  simp only [mul_sum, Real.exp_sum]
  rw [← Fintype.prod_sum (fun i b => Real.exp (x * signMatch (z i) b))]
  refine (prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => (Real.exp_pos _).le) (fun i _ => bd i)).trans ?_
  simp [Signs, mul_pow, Real.exp_natCast_mul]

def ratio (t : ℕ) (α : ℝ) (z : Signs m) (a : Alphabet m t) :=
  (2*m+(t:ℝ)) * paninski t α z a

lemma ratio_cross (hm : 0 < m) (t : ℕ) (α : ℝ) (z w : Signs m) :
    (∑ a, baseline m t a * (ratio t α z a * ratio t α w a)) =
      1 + (2*(2*m+(t:ℝ))*(α/m)^2) * ∑ i, signMatch (z i) (w i) := by
  rw [← sub_eq_iff_eq_add', ← (baseline_law hm t).2, ← sum_sub_distrib,
    Fintype.sum_sum_type, Fintype.sum_prod_type, mul_sum]
  have tail (i : Fin t) : baseline m t (.inr i) *
      (ratio t α z (.inr i) * ratio t α w (.inr i)) - baseline m t (.inr i) = 0 := by
    unfold baseline ratio
    simp only [paninski]
    field_simp
    ring
  simp only [tail, sum_const_zero, add_zero]
  apply sum_congr rfl
  intro i _
  cases hz : z i <;> cases hw : w i <;>
    simp [baseline, ratio, paninski, hz, hw, signMatch] <;> field_simp <;> ring


theorem paninski_sampling (hm : 0 < m) (ht : t ≤ 1) {α : ℝ}
    (hl : ∀ z : Signs m, Law (paninski t α z))
    {F : (Fin n → Alphabet m t) → ℝ} (hf : ∀ x, 0 ≤ F x ∧ F x ≤ 1)
    (step : ∀ z, 1/3 ≤ iid (paninski t α z) n F - iid (baseline m t) n F) :
    (m:ℝ) ≤ 432 * (n:ℝ)^2 * α^4 := by
  let d := 2*(2*m+(t:ℝ))*(α/m)^2
  let x := (n:ℝ)*d
  let v := (m:ℝ)*(x^2/2)
  have he (z : Signs m) (a : Alphabet m t) :
      baseline m t a * ratio t α z a = paninski t α z a := by
    unfold baseline ratio
    field_simp
  have b := mixture_second_lower (baseline_law hm t) _ hl (ratio t α) he hf step
  have bound (z : Signs m) : (∑ w, (∑ a, baseline m t a * (ratio t α z a * ratio t α w a))^n)
      ≤ Fintype.card (Signs m) * Real.exp v := by
    refine le_trans (sum_le_sum fun w _ => ?_) (sign_mgf z x)
    unfold x
    rw [mul_assoc, Real.exp_natCast_mul]
    apply pow_le_pow_left₀
    · exact sum_nonneg fun a _ => mul_nonneg ((baseline_law hm t).1 _)
        (mul_nonneg (mul_nonneg (by positivity) ((hl z).1 _))
          (mul_nonneg (by positivity) ((hl w).1 _)))
    rw [ratio_cross hm]
    unfold d
    rw [add_comm]
    exact Real.add_one_le_exp _
  have g := b.trans (sum_le_sum (s := univ) (fun z _ => bound z))
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, ← sq, mul_comm _ (Real.exp v)] at g
  have h := le_of_mul_le_mul_right g (by positivity : 0 < (Fintype.card (Signs m) : ℝ)^2)
  have hv : 1/24 ≤ v := by
    by_contra! hsmall
    have hn : 0 ≤ v := by unfold v; positivity
    linarith [exp_budget hn (by linarith)]
  have heq : v * (m:ℝ)^3 = 2 * (n:ℝ)^2 * (2*(m:ℝ)+t)^2 * α^4 := by
    unfold v x d
    field_simp
  have hk : 2*(m:ℝ)+t ≤ 3*m := by exact_mod_cast (show 2*m+t ≤ 3*m by omega)
  have hsq := pow_le_pow_left₀ (by positivity) hk 2
  apply le_of_mul_le_mul_right _ (show 0 < (m:ℝ)^2 by positivity)
  linarith [mul_le_mul_of_nonneg_right hv (show 0 ≤ (m:ℝ)^3 by positivity),
    mul_le_mul_of_nonneg_left hsq (show 0 ≤ (n:ℝ)^2 * α^4 by positivity)]

end SamplingMixture

omit [DecidableEq A] in
lemma iid_probability {p : A → ℝ} (hp : Law p) {f : (Fin n → A) → ℝ}
    (h : ∀ x, 0 ≤ f x ∧ f x ≤ 1) : 0 ≤ iid p n f ∧ iid p n f ≤ 1 :=
  ⟨(iid_const hp 0).ge.trans (iid_le hp (fun x => (h x).1)),
    (iid_le hp (fun x => (h x).2)).trans (iid_const hp 1).le⟩

lemma finite_mixture_gap {k : ℕ} (hk : 2 ≤ k) {α c : ℝ} (ha : 0 ≤ α) (ha' : α ≤ 1/4)
    (hc : 0 ≤ c) (f : (Fin n → Fin k) → ℝ)
    (hf : ∀ x y, HammingAdj x y → f x - f y ≤ c)
    (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (h₀ : iid (flat k) n f ≤ 1/3)
    (h₁ : ∀ p, Law p → α ≤ tv p (flat k) → 2/3 ≤ iid p n f) :
    (k:ℝ) ≤ 9 * (n:ℝ)^2 * α^2 * c ∧ (k:ℝ) ≤ 1296 * (n:ℝ)^2 * α^4 := by
  let m := k / 2
  let t := k % 2
  have hm : 0 < m := by unfold m; omega
  have ht : t ≤ 1 := by unfold t; omega
  have hkt : 2*m+t = k := by unfold m t; omega
  have hkr : 2*(m:ℝ)+t = k := by exact_mod_cast hkt
  have hkm : (k:ℝ) ≤ 3*m := by exact_mod_cast (show k ≤ 3*m by omega)
  let e : Alphabet m t ≃ Fin k := Fintype.equivOfCardEq (by
    simp [Alphabet]; omega)
  let g (x : Fin n → Alphabet m t) := f (e ∘ x)
  have hg (x y) (h : HammingAdj x y) : g x - g y ≤ c := by
    apply hf
    unfold HammingAdj HammingDist hammingDist at *
    simpa [Function.comp_def, e.injective.eq_iff] using h
  have eq : pushLaw e (baseline m t) = flat k := by
    funext i
    unfold pushLaw baseline flat
    simp [← Equiv.eq_symm_apply, hkr]
  have hl := paninski_law (t := t) hm ha (show α/m ≤ 1/(2*(m:ℝ)+t) by
    rw [hkr, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith)
  have step (z : Signs m) : 1/3 ≤ iid (paninski t α z) n g - iid (baseline m t) n g := by
    have tvh := push_tv e.symm (pushLaw e (paninski t α z)) (pushLaw e (baseline m t))
    rw [push_cancel (u := ⇑e) (v := ⇑e.symm) e.left_inv, push_cancel (u := ⇑e) (v := ⇑e.symm) e.left_inv, eq] at tvh
    change tv (paninski t α z) (fun _ => 1/(2*(m:ℝ)+t)) ≤ _ at tvh
    rw [paninski_tv hm t ha] at tvh
    have h := h₁ _ (push_law e (hl z)) tvh
    rw [push_iid] at h
    rw [← eq, push_iid] at h₀
    unfold g
    linarith
  have b := (sum_le_sum (s := univ) (fun z _ => step z)).trans (paninski_hybrid hm ha hc hl g hg)
  rw [sum_const, card_univ, nsmul_eq_mul] at b
  have b' := le_of_mul_le_mul_left b (by positivity : 0 < (Fintype.card (Signs m) : ℝ))
  rw [le_div_iff₀ (by positivity)] at b'
  have sampling := paninski_sampling hm ht hl (F := g) (fun x => hb _) step
  constructor <;> linarith

theorem finite_uniformity_dimension_lower {k : ℕ} (hk : 2 ≤ k) {α ε δ : ℝ}
    (ha : 0 ≤ α) (ha' : α ≤ 1/4) (he : ε ≤ 1)
    {M : (Fin n → Fin k) → Measure Bool} (pr : ProbApproxDP M HammingAdj ε δ)
    (h₀ : risk (flat k) M true ≤ 1/3)
    (h₁ : ∀ p, Law p → α ≤ tv p (flat k) → risk p M false ≤ 1/3) :
    (k:ℝ) ≤ 9 * (n:ℝ)^2 * α^2 * (2*ε+δ) ∧
    (k:ℝ) ≤ 1296 * (n:ℝ)^2 * α^4 := by
  apply finite_mixture_gap hk ha ha' (by linarith [pr.2.1, pr.2.2.1] : 0 ≤ 2*ε+δ)
    (fun x => (M x).real {true}) (rejection_oscillation pr he)
    (fun x => by have := pr.1 x; exact ⟨measureReal_nonneg, measureReal_le_one⟩) h₀
  intro p hp h
  change 2/3 ≤ risk p M true
  linarith [risk_sum hp pr.1, h₁ _ hp h]


lemma flat_law {k : ℕ} (hk : 0 < k) : Law (flat k) := by
  refine ⟨fun _ => by unfold flat; positivity, ?_⟩
  simp [flat, Nat.ne_of_gt hk]

omit [DecidableEq A] in
lemma iid_swap {r : ℕ} (p q : A → ℝ) (F : (Fin r → A) → (Fin n → A) → ℝ) :
    iid p r (fun x => iid q n (F x)) =
      iid q n (fun y => iid p r (fun x => F x y)) := by
  simp only [iid_sum, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem finite_closeness_dimension_lower {k r : ℕ} (hk : 2 ≤ k) {α ε δ : ℝ}
    (ha : 0 ≤ α) (ha' : α ≤ 1/4) (he : ε ≤ 1)
    {M : (Fin (r+n) → Fin k) → Measure Bool} (pr : ProbApproxDP M HammingAdj ε δ)
    (acc : CloseAcc r n α M) : (k:ℝ) ≤ 9 * (n:ℝ)^2 * α^2 * (2*ε+δ) ∧
    (k:ℝ) ≤ 1296 * (n:ℝ)^2 * α^4 := by
  let f (y : Fin n → Fin k) := iid (flat k) r (fun x => (M (Fin.append x y)).real {true})
  have hp := flat_law (k := k) (by omega)
  have eq (q : Fin k → ℝ) : iid q n f = pairRisk (r := r) (n := n) (flat k) q M true :=
    (iid_swap (flat k) q (fun x y => (M (Fin.append x y)).real {true})).symm
  apply finite_mixture_gap hk ha ha' (by linarith [pr.2.1, pr.2.2.1] : 0 ≤ 2*ε+δ) f
  · intro x y h
    unfold f
    rw [← iid_sub]
    exact (iid_le hp (fun u => rejection_oscillation pr he _ _ (append_adj u h))).trans
      (iid_const hp _).le
  · intro y
    apply iid_probability hp
    intro x
    have := pr.1 (Fin.append x y)
    exact ⟨measureReal_nonneg, measureReal_le_one⟩
  · rw [eq]; exact acc.1 _ hp
  · intro q hq h
    rw [eq]
    have ht : α ≤ tv (flat k) q := by
      simpa only [tv, abs_sub_comm] using h
    have err := acc.2 _ _ hp hq ht
    let F (u : Fin r → Fin k) := risk q (fun x : Fin n → Fin k => M (Fin.append u x)) false
    have eq' (u : Fin r → Fin k) :
        risk q (fun x : Fin n → Fin k => M (Fin.append u x)) true = -1 * F u + 1 := by
      unfold F
      linarith [risk_sum hq (M := fun x : Fin n → Fin k => M (Fin.append u x)) (fun _ => pr.1 _)]
    unfold pairRisk
    simp only [eq', iid_affine hp]
    change iid _ _ F ≤ _ at err
    linarith

theorem finite_summary_lower {S : Type*} [MeasurableSpace S] {k r : ℕ}
    (hk : 2 ≤ k) {α ε δ : ℝ} (ha : 0 ≤ α) (ha' : α ≤ 1/4) (he : ε ≤ 1)
    {M : (Fin (r+n) → Fin k) → Measure S} (priv : ProbApproxDP M HammingAdj ε δ)
    {f : S → Bool} (hf : Measurable f) (acc : CloseAcc r n α (fun x => (M x).map f)) :
    ((k:ℝ) ≤ 9 * (n:ℝ)^2 * α^2 * (2*ε+δ) ∧ (k:ℝ) ≤ 1296 * (n:ℝ)^2 * α^4) ∧
    1/3 ≤ n*α*(2*ε+δ) ∧ 1/96 ≤ n*α^2 := by
  have pr : ProbApproxDP (fun x => (M x).map f) HammingAdj ε δ :=
    ⟨fun x => (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr (priv.1 x),
      priv.2.1, priv.2.2.1, priv.2.2.2.postprocess_map hf⟩
  exact ⟨finite_closeness_dimension_lower hk ha ha' he pr acc,
    finite_closeness_lower hk ha ha' he pr acc⟩


section ShuffleUtility

def blend (θ : ℝ) (p q : A → ℝ) (a : A) := θ*p a + (1-θ)*q a

omit [DecidableEq A] in
lemma blend_law {p q : A → ℝ} (hp : Law p) (hq : Law q) {θ : ℝ} (hθ : 0 ≤ θ)
    (hθ' : θ ≤ 1) : Law (blend θ p q) := by
  refine ⟨fun a => add_nonneg (mul_nonneg hθ (hp.1 _))
    (mul_nonneg (sub_nonneg.mpr hθ') (hq.1 _)), ?_⟩
  simp [blend, sum_add_distrib, ← mul_sum, hp.2, hq.2]

omit [DecidableEq A] in
lemma blend_tv (p q : A → ℝ) {θ : ℝ} (hθ : 0 ≤ θ) :
    tv (blend θ p q) q = θ * tv p q := by
  have e (i : A) : blend θ p q i - q i = θ * (p i - q i) := by unfold blend; ring
  simp only [tv, e, abs_mul, abs_of_nonneg hθ, ← mul_sum, mul_div_assoc]

/-- Conditional expectation for fixed public participation bits. Only true bits
consume a stream sample. False bits draw fresh independent reference samples. -/
def maskedAvg (p q : A → ℝ) : (r : ℕ) → (Fin r → Bool) → ((Fin r → A) → ℝ) → ℝ
  | 0, _, f => f Fin.elim0
  | r+1, z, f => avg (if z 0 then p else q) fun a =>
      maskedAvg p q r (Fin.tail z) (fun x => f (Fin.cons a x))

omit [DecidableEq A] in
lemma uncap_expectation (p q : A → ℝ) (θ : ℝ) (f : (Fin n → A) → ℝ) :
    iid (coin θ) n (fun z => maskedAvg p q n z f) = iid (blend θ p q) n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have step (b : Bool) :
        iid (coin θ) n (fun z => maskedAvg p q (n+1) (Fin.cons b z) f) =
        avg (if b then p else q) (fun a =>
          iid (blend θ p q) n (fun x => f (Fin.cons a x))) := by
      simp only [maskedAvg, Fin.cons_zero, Fin.tail_cons]
      simp only [iid_sum (coin θ), avg, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      have h := ih (fun x => f (Fin.cons a x))
      rw [iid_sum] at h
      rw [← h, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [iid, iid]
    simp only [step]
    simp [avg, coin, blend, add_mul, sum_add_distrib, mul_assoc, mul_sum]

def usedBit (b : Bool) : ℝ := if b then 1 else 0

def cappedRisk (p q : A → ℝ) (θ : ℝ) (m : ℕ)
    (M : (Fin (n+n) → A) → Measure Bool) (b : Bool) :=
  iid (coin θ) n fun z => if score usedBit z ≤ m then
    maskedAvg p q n z (fun x => risk q (fun y : Fin n → A => M (Fin.append x y)) b)
    else if b then 0 else 1

omit [DecidableEq A] in
lemma masked_nonneg {p q : A → ℝ} (hp : Law p) (hq : Law q)
    (z : Fin n → Bool) {f : (Fin n → A) → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ maskedAvg p q n z f := by
  induction n with
  | zero => exact hf _
  | succ n ih =>
    rw [maskedAvg]
    exact sum_nonneg fun a _ => mul_nonneg
      ((show Law (if z 0 then p else q) by split <;> assumption).1 a)
      (ih _ (fun x => hf (Fin.cons a x)))

omit [DecidableEq A] in
theorem shuffle_capped_error {p q : A → ℝ} (hp : Law p) (hq : Law q)
    {θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 1/2) (hn : 10 ≤ n*θ^2)
    {m : ℕ} (hm : 2*θ*n ≤ m)
    (M : (Fin (n+n) → A) → Measure Bool) (b : Bool) :
    cappedRisk p q θ m M b - pairRisk (r := n) (n := n) (blend θ p q) q M b ≤
      if b then 0 else 1/12 := by
  have hl := coin_law hθ.le (show θ ≤ 1 by linarith)
  have hn' : 0 < (n:ℝ) := by
    by_contra! h
    rw [le_antisymm h (Nat.cast_nonneg _)] at hn
    norm_num at hn
  unfold cappedRisk pairRisk
  rw [← uncap_expectation, ← iid_sub]
  cases b
  · have var := iid_variance hl usedBit n
    simp only [show avg (coin θ) usedBit = θ by simp [avg, coin, usedBit],
      show avg (coin θ) (fun a => usedBit a ^ 2) = θ by simp [avg, coin, usedBit]] at var
    refine le_trans (iid_le hl (g := fun z =>
      (1 / (n*θ)^2) * (score usedBit z - n*θ)^2 + 0) ?_) ?_
    · intro z
      split
      · simp; positivity
      · rename_i h
        have hsq := pow_le_pow_left₀ (show 0 ≤ n*θ by positivity)
          (show n*θ ≤ score usedBit z - n*θ by linarith) 2
        have ht := masked_nonneg hp hq z (f := fun x =>
          risk q (fun y : Fin n → A => M (Fin.append x y)) false)
          (fun x => (iid_const (n := n) hq 0).ge.trans (iid_le hq fun _ => measureReal_nonneg))
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero, div_mul_eq_mul_div, one_mul]
        exact (sub_le_self _ ht).trans ((one_le_div (by positivity)).mpr hsq)
    · rw [iid_affine hl, add_zero]
      refine (mul_le_mul_of_nonneg_left var (by positivity)).trans ?_
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [mul_le_mul_of_nonneg_left hn hn'.le, mul_le_mul_of_nonneg_left hθ' hn'.le]
  · refine (iid_le hl (g := fun _ => 0) ?_).trans (iid_const hl _).le
    intro z
    split
    · exact sub_nonpos.mpr le_rfl
    · exact sub_nonpos.mpr (masked_nonneg hp hq z (fun _ =>
        (iid_const (n := n) hq 0).ge.trans (iid_le hq fun _ => measureReal_nonneg)))

end ShuffleUtility

lemma private_regime_size {d α ε : ℝ} (hd : 0 ≤ d) (he : 0 < ε)
    (hsmall : 6*d*ε ≤ α) (h : 16 ≤ n*α*ε) : 96*d ≤ n*α^2 := by
  apply le_of_mul_le_mul_right _ he
  nlinarith [mul_le_mul_of_nonneg_left h hd,
    mul_le_mul_of_nonneg_left hsmall (mul_nonneg (Nat.cast_nonneg n)
      (le_trans (by positivity) hsmall))]

theorem closeness_private_regime {k r : ℕ} (hk : 2 ≤ k) (hr : n ≤ r)
    {α ε δ : ℝ} (ha : 0 < α) (ha' : α ≤ 1/4) (he : 0 < ε)
    (hsmall : 6*k*ε ≤ α) (hd : δ ≤ ε/20) :
    (16 ≤ n*α*ε → ∃ M : (Fin (r+n) → Fin k) → Measure Bool,
      ProbPureDP M HammingAdj ε ∧ CloseAcc r n α M) ∧
    ∀ M : (Fin (r+n) → Fin k) → Measure Bool, ProbApproxDP M HammingAdj ε δ →
      CloseAcc r n α M → 1/7 ≤ n*α*ε := by
  refine ⟨fun h => finite_closeness_upper hr ha he.le
    (private_regime_size (Nat.cast_nonneg _) he hsmall h) h, ?_⟩
  intro M pr acc
  have he' : ε ≤ 1 := by nlinarith [show (2:ℝ) ≤ k by exact_mod_cast hk]
  have h := (finite_closeness_lower hk ha.le ha' he' pr acc).1
  nlinarith [mul_le_mul_of_nonneg_left hd (show 0 ≤ (n:ℝ)*α by positivity)]

theorem independence_private_regime {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l)
    {α ε δ : ℝ} (ha : 0 < α) (ha' : α ≤ 1/4) (he : 0 < ε)
    (hsmall : 6*((k:ℝ)*l)*ε ≤ α) (hd : δ ≤ ε/20) :
    (16 ≤ n*α*ε → ∃ M : (Fin (n+n) → Fin k × Fin l) → Measure Bool,
      ProbPureDP M HammingAdj ε ∧ IndepAcc α M) ∧
    ∀ M : (Fin n → Fin k × Fin l) → Measure Bool, ProbApproxDP M HammingAdj ε δ →
      IndepAcc α M → 1/14 ≤ n*α*ε := by
  refine ⟨fun h => finite_independence_upper (n := n) ha he.le
    (private_regime_size (by positivity) he hsmall h) h, ?_⟩
  intro M pr acc
  have hkl : (4:ℝ) ≤ (k:ℝ)*l := by exact_mod_cast (show 4 ≤ k*l by nlinarith)
  have he' : ε ≤ 1 := by nlinarith
  have h := (finite_independence_lower hk hl ha.le ha' he' pr acc).1
  nlinarith [mul_le_mul_of_nonneg_left hd (show 0 ≤ (n:ℝ)*α by positivity)]

omit [DecidableEq A] in
theorem shuffle_reduction_utility {γ α : ℝ} (hg : 0 ≤ γ) (hg' : γ < 1/2)
    (hn : 10 ≤ n*((1-2*γ)/2)^2)
    {M : (Fin (n+n) → A) → Measure Bool} (acc : CloseAcc n n α M)
    {p q : A → ℝ} (hp : Law p) (hq : Law q)
    (hfar : α ≤ (1-2*γ)/2 * tv p q) :
    cappedRisk q q ((1-2*γ)/2) (streamSlots n γ) M true ≤ 1/3 ∧
    cappedRisk p q ((1-2*γ)/2) (streamSlots n γ) M false ≤ 5/12 := by
  let θ := (1-2*γ)/2
  have ht : 0 < θ := by unfold θ; linarith
  have ht' : θ ≤ 1/2 := by unfold θ; linarith
  have hn' : 10 ≤ n*θ^2 := hn
  have hcap : 2 ≤ (1-2*γ)*n := by
    have h : θ^2 ≤ θ := by nlinarith
    have hl := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)
    unfold θ at hl hn'
    linarith
  have hm : 2*θ*n ≤ (streamSlots n γ : ℝ) := by
    unfold θ
    linarith [(shuffle_capacity hg hcap).1]
  have h₀ := shuffle_capped_error hq hq ht ht' hn hm M true
  have h₁ := shuffle_capped_error hp hq ht ht' hn hm M false
  rw [show blend θ q q = q by funext a; unfold blend; ring] at h₀
  simp only [↓reduceIte, Bool.false_eq_true] at h₀ h₁
  have h := acc.2 _ _ (blend_law hp hq ht.le (by linarith)) hq
    (by rw [blend_tv _ _ ht.le]; exact hfar)
  change cappedRisk q q θ _ M true ≤ _ ∧ cappedRisk p q θ _ M false ≤ _
  constructor
  · linarith [acc.1 _ hq]
  · linarith

def shuffleDecision {k : ℕ} (T : ℝ) (s : (Fin k → ℝ) × (Fin k → ℝ)) :=
  if T/2 ≤ (∑ i, |s.1 i + s.2 i|)/2 then true else false

theorem finiteShuffle_final {k : ℕ} [NeZero k] (e T : ℝ) (x : Fin (n+n) → Fin k) :
    (finiteShuffle e (univ : Finset (Fin n)) univ x).map (shuffleDecision T) =
      finiteClose n e T x := by
  have hm : Measurable (shuffleDecision (k := k) T) := by
    unfold shuffleDecision
    exact Measurable.ite (measurableSet_le measurable_const (by fun_prop))
      measurable_const measurable_const
  rw [finiteShuffle, Measure.map_map hm Measurable.of_discrete]
  unfold finiteClose sanitizedTest
  congr 1
  funext y
  rw [counts_final]
  simp [shuffleDecision, reportCounts, sub_eq_add_neg]


section Checkerboard

variable {a b m : ℕ}

abbrev Side (a : ℕ) := Fin a × Bool
abbrev Board (a b : ℕ) := Side a × Side b

def squareCode (e : Fin a × Fin b ≃ Fin m) : Board a b ≃ Alphabet m 0 × Bool where
  toFun x := (.inl (e (x.1.1,x.2.1), x.1.2 ^^ x.2.2), x.1.2)
  invFun
    | (.inl (i,s),r) => (((e.symm i).1,r), ((e.symm i).2,r ^^ s))
    | (.inr i,_) => Fin.elim0 i
  left_inv := by
    rintro ⟨⟨i,r⟩,j,s⟩
    cases r <;> cases s <;> simp
  right_inv := by
    rintro ⟨(⟨i,s⟩|i),r⟩
    · cases r <;> cases s <;> simp
    · exact Fin.elim0 i

def boardLaw (e : Fin a × Fin b ≃ Fin m) (p : Alphabet m 0 → ℝ) :=
  pushLaw (squareCode e).symm (tensor p (coin (1/2)))

lemma board_apply (e : Fin a × Fin b ≃ Fin m) (p : Alphabet m 0 → ℝ)
    (i : Fin a) (r : Bool) (j : Fin b) (s : Bool) :
    boardLaw e p ((i,r),(j,s)) = p (.inl (e (i,j), r ^^ s)) * (1/2) := by
  unfold boardLaw pushLaw
  simp only [Equiv.symm_apply_eq, sum_ite_eq', mem_univ, ↓reduceIte]
  cases r <;> norm_num [tensor, squareCode, coin]

def sideFlat (a : ℕ) (_ : Side a) : ℝ := 1/(2*(a:ℝ))

lemma sideFlat_law (ha : 0 < a) : Law (sideFlat a) := by
  refine ⟨fun _ => by unfold sideFlat; positivity, ?_⟩
  simp [sideFlat]
  field_simp

lemma board_null (e : Fin a × Fin b ≃ Fin m) :
    boardLaw e (baseline m 0) = tensor (sideFlat a) (sideFlat b) := by
  have he : a*b = m := by simpa using Fintype.card_congr e
  subst m
  funext ⟨⟨i,r⟩,j,s⟩
  rw [board_apply]
  simp [baseline, tensor, sideFlat, div_eq_mul_inv, mul_inv_rev]
  ring

lemma board_marginals (e : Fin a × Fin b ≃ Fin m) (z : Signs m) (α : ℝ) :
    pushLaw Prod.fst (boardLaw e (paninski 0 α z)) =
      pushLaw Prod.fst (boardLaw e (baseline m 0)) ∧
    pushLaw Prod.snd (boardLaw e (paninski 0 α z)) =
      pushLaw Prod.snd (boardLaw e (baseline m 0)) := by
  have row (i : Fin a) (j : Fin b) (r : Bool) :
      ∑ s, boardLaw e (paninski 0 α z) ((i,r),(j,s)) =
      ∑ s, boardLaw e (baseline m 0) ((i,r),(j,s)) := by
    cases r <;> cases h : z (e (i,j)) <;>
      simp [board_apply, paninski, baseline, h] <;> ring
  have col (i : Fin a) (j : Fin b) (s : Bool) :
      ∑ r, boardLaw e (paninski 0 α z) ((i,r),(j,s)) =
      ∑ r, boardLaw e (baseline m 0) ((i,r),(j,s)) := by
    cases s <;> cases h : z (e (i,j)) <;>
      simp [board_apply, paninski, baseline, h] <;> ring
  constructor
  · apply push_ext
    intro f
    rw [push_avg, push_avg]
    simp only [avg, Fintype.sum_prod_type, ← sum_mul, row]
  · apply push_ext
    intro f
    rw [push_avg, push_avg]
    unfold avg
    conv_lhs => rw [Fintype.sum_prod_type, sum_comm]
    conv_rhs => rw [Fintype.sum_prod_type, sum_comm]
    simp only [Fintype.sum_prod_type, ← sum_mul, col]

omit [DecidableEq A] in
lemma tv_tri (p q r : A → ℝ) : tv p r ≤ tv p q + tv q r := by
  unfold tv
  rw [← add_div, ← sum_add_distrib]
  exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => abs_sub_le _ _ _) (by norm_num)

omit [DecidableEq A] [DecidableEq B] in
lemma tensor_tv {p u : A → ℝ} {q v : B → ℝ} (hu : Law u) (hq : Law q) :
    tv (tensor p q) (tensor u v) ≤ tv p u + tv q v := by
  refine (tv_tri _ (tensor u q) _).trans ?_
  have h (x : A) (y : B) : |p x*q y - u x*q y| = |p x-u x| * q y := by
    rw [← sub_mul, abs_mul, abs_of_nonneg (hq.1 y)]
  have g (x : A) (y : B) : |u x*q y - u x*v y| = u x * |q y-v y| := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (hu.1 x)]
  simp only [tv, tensor, Fintype.sum_prod_type, h, g, ← mul_sum, hq.2, mul_one,
    ← sum_mul, hu.2, one_mul, le_refl]

lemma board_far (ha : 0 < a) (hb : 0 < b) (hm : 0 < m)
    (e : Fin a × Fin b ≃ Fin m) (z : Signs m) {α : ℝ} (hα : 0 ≤ α)
    {p : Side a → ℝ} {q : Side b → ℝ} (hp : Law p) (_hq : Law q) :
    α ≤ tv (boardLaw e (paninski 0 (3*α) z)) (tensor p q) := by
  let P := boardLaw e (paninski 0 (3*α) z)
  let Q := boardLaw e (baseline m 0)
  have fair := coin_law (a := 1/2) (by norm_num) (by norm_num)
  have back (w : Alphabet m 0 → ℝ) :
      pushLaw (squareCode e) (boardLaw e w) = tensor w (coin (1/2)) :=
    push_cancel (u := ⇑(squareCode e).symm) (v := ⇑(squareCode e))
      (squareCode e).right_inv _
  have far : 3*α ≤ tv P Q := by
    have h := push_tv (squareCode e) P Q
    unfold P Q at h
    rw [back, back] at h
    have g := (push_tv Prod.fst _ _).trans h
    rw [tensor_left fair, tensor_left fair] at g
    exact (paninski_tv hm 0 (show 0 ≤ 3*α by positivity) z).ge.trans g
  obtain ⟨l,r⟩ := board_marginals e z (3*α)
  have hl := push_tv Prod.fst P (tensor p q)
  have hr := push_tv Prod.snd P (tensor p q)
  unfold P at hl hr
  rw [l, board_null, tensor_left (sideFlat_law hb), tensor_left _hq] at hl
  rw [r, board_null, tensor_right (sideFlat_law ha), tensor_right hp] at hr
  have t := tensor_tv (p := sideFlat a) (v := q) hp (sideFlat_law hb)
  have s := tv_tri Q (tensor p q) P
  have sym (x y : Board a b → ℝ) : tv x y = tv y x := by simp only [tv, abs_sub_comm]
  rw [sym Q P, sym (tensor p q) P] at s
  unfold P Q at far s
  rw [board_null] at far s
  linarith


omit [DecidableEq A] [DecidableEq B] in
lemma iid_tensor (p : A → ℝ) (q : B → ℝ) (f : (Fin n → A × B) → ℝ) :
    iid (tensor p q) n f = iid p n (fun x => iid q n (fun y => f (fun i => (x i,y i)))) := by
  simp only [iid_sum, mul_sum]
  let e := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => A) (fun _ => B)
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  change (∏ i, p (x i) * q (y i)) * f (fun i => (x i,y i)) = _
  rw [prod_mul_distrib, mul_assoc]

lemma board_lower (ha : 0 < a) (hb : 0 < b) (hm : 0 < m)
    (e : Fin a × Fin b ≃ Fin m) {α ε δ : ℝ} (hα : 0 ≤ α) (hα' : α ≤ 1/6) (he : ε ≤ 1)
    {M : (Fin n → Board a b) → Measure Bool} (pr : ProbApproxDP M HammingAdj ε δ)
    (acc : IndepAcc α M) : (m:ℝ) ≤ 27 * (n:ℝ)^2 * α^2 * (2*ε+δ) ∧
    (m:ℝ) ≤ 34992 * (n:ℝ)^2 * α^4 := by
  let f (x : Fin n → Alphabet m 0) := iid (coin (1/2)) n (fun y =>
    (M (fun i => (squareCode e).symm (x i,y i))).real {true})
  have fair := coin_law (a := 1/2) (by norm_num) (by norm_num)
  have eq (w : Alphabet m 0 → ℝ) :
      iid w n f = risk (boardLaw e w) M true := by
    rw [risk, boardLaw, push_iid, iid_tensor]
    rfl
  have hf (x y) (h : HammingAdj x y) : f x - f y ≤ 2*ε+δ := by
    unfold f
    rw [← iid_sub]
    refine le_trans (iid_le fair (g := fun _ => 2*ε+δ) ?_) (iid_const fair _).le
    intro z
    apply rejection_oscillation pr he
    unfold HammingAdj HammingDist hammingDist at *
    refine le_trans (card_le_card ?_) h
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _, fun hxy => (mem_filter.mp hi).2 ?_⟩
    simp [hxy]
  have hl := paninski_law (t := 0) hm (show 0 ≤ 3*α by positivity)
    (by push_cast; rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith)
  have hz : iid (baseline m 0) n f ≤ 1/3 := by
    rw [eq, board_null]
    exact acc.1 _ _ (sideFlat_law ha) (sideFlat_law hb)
  have step (z : Signs m) : 1/3 ≤ iid (paninski 0 (3*α) z) n f - iid (baseline m 0) n f := by
    have hw : Law (boardLaw e (paninski 0 (3*α) z)) := push_law _ (tensor_law (hl z) fair)
    have h := acc.2 _ hw (fun _ _ => board_far ha hb hm e z hα)
    rw [eq]
    linarith [risk_sum hw pr.1]
  have h := (sum_le_sum (s := univ) (fun z _ => step z)).trans
    (paninski_hybrid hm (show 0 ≤ 3*α by positivity) (by linarith [pr.2.1, pr.2.2.1]) hl f hf)
  rw [sum_const, card_univ, nsmul_eq_mul] at h
  have h' := le_of_mul_le_mul_left h (by positivity : 0 < (Fintype.card (Signs m) : ℝ))
  rw [le_div_iff₀ (by positivity)] at h'
  have sampling := paninski_sampling hm (by decide : 0 ≤ 1) hl (F := f) (by
    intro x
    apply iid_probability fair
    intro y
    have := pr.1 (fun i => (squareCode e).symm (x i,y i))
    exact ⟨measureReal_nonneg, measureReal_le_one⟩) step
  constructor <;> linarith

lemma side_embedding {k : ℕ} (hk : 2 ≤ k) :
    ∃ (u : Side (k/2) → Fin k) (v : Fin k → Side (k/2)), Function.LeftInverse v u := by
  have : Nonempty (Fin (k/2)) := ⟨⟨0, by omega⟩⟩
  let u := (Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Side (k/2)) ≤ Fintype.card (Fin k) by simp [Side]; omega)).some
  exact ⟨u, Function.invFun u, Function.leftInverse_invFun u.injective⟩

theorem finite_independence_dimension_lower {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l)
    {α ε δ : ℝ} (ha : 0 ≤ α) (ha' : α ≤ 1/6) (he : ε ≤ 1)
    {M : (Fin n → Fin k × Fin l) → Measure Bool} (pr : ProbApproxDP M HammingAdj ε δ)
    (acc : IndepAcc α M) : (k:ℝ)*l ≤ 243 * (n:ℝ)^2 * α^2 * (2*ε+δ) ∧
    (k:ℝ)*l ≤ 314928 * (n:ℝ)^2 * α^4 := by
  obtain ⟨u,v,hu⟩ := side_embedding hk
  obtain ⟨s,t,hs⟩ := side_embedding hl
  have inv : Function.LeftInverse (Prod.map v t) (Prod.map u s) :=
    fun x => Prod.ext (hu x.1) (hs x.2)
  let N := fun x => M (Prod.map u s ∘ x)
  have eq (p : Board (k/2) (l/2) → ℝ) (b : Bool) :
      risk (pushLaw (Prod.map u s) p) M b = risk p N b := push_iid _ _ _
  have h : IndepAcc α N := by
    constructor
    · intro p q hp hq
      rw [← eq, push_tensor]
      exact acc.1 _ _ (push_law _ hp) (push_law _ hq)
    · intro p hp hf
      rw [← eq]
      apply acc.2 _ (push_law _ hp)
      intro a b ha hb
      have g := push_tv (Prod.map v t) (pushLaw (Prod.map u s) p) (tensor a b)
      rw [push_cancel inv, push_tensor] at g
      exact (hf _ _ (push_law _ ha) (push_law _ hb)).trans g
  have h₁ : 0 < k/2 := by omega
  have h₂ : 0 < l/2 := by omega
  have b := board_lower h₁ h₂ (Nat.mul_pos h₁ h₂) (Fintype.equivOfCardEq (by simp))
    ha ha' he (recode_private (Prod.map u s) pr) h
  have d := Nat.mul_le_mul (show k ≤ 3*(k/2) by omega) (show l ≤ 3*(l/2) by omega)
  have d' : (k:ℝ)*l ≤ (3*((k/2:ℕ):ℝ))*(3*((l/2:ℕ):ℝ)) := by exact_mod_cast d
  rw [Nat.cast_mul] at b
  constructor <;> linarith [b.1, b.2]
end Checkerboard

omit [Fintype A] in
lemma probability_trivial_budget {M : (Fin n → A) → Measure Bool}
    (hM : ∀ x, IsProbabilityMeasure (M x)) : ProbApproxDP M HammingAdj 0 1 := by
  refine ⟨hM, le_rfl, zero_le_one, ?_⟩
  intro x y _ s _
  rw [ENNReal.ofReal_one]
  exact (prob_le_one : M x s ≤ 1).trans (le_add_of_nonneg_left zero_le)

theorem finite_closeness_sampling_lower {k r : ℕ} (hk : 2 ≤ k) {α : ℝ}
    (ha : 0 ≤ α) (ha' : α ≤ 1/4)
    {M : (Fin (r+n) → Fin k) → Measure Bool} (hM : ∀ x, IsProbabilityMeasure (M x))
    (acc : CloseAcc r n α M) : (k:ℝ) ≤ 1296 * (n:ℝ)^2 * α^4 :=
  (finite_closeness_dimension_lower hk ha ha' zero_le_one (probability_trivial_budget hM) acc).2

theorem finite_independence_sampling_lower {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l)
    {α : ℝ} (ha : 0 ≤ α) (ha' : α ≤ 1/6)
    {M : (Fin n → Fin k × Fin l) → Measure Bool} (hM : ∀ x, IsProbabilityMeasure (M x))
    (acc : IndepAcc α M) : (k:ℝ)*l ≤ 314928 * (n:ℝ)^2 * α^4 :=
  (finite_independence_dimension_lower hk hl ha ha' zero_le_one
    (probability_trivial_budget hM) acc).2

section Predictive

variable {m t : ℕ} {S : Type*} [MeasurableSpace S]

omit [DecidableEq A] in
lemma posterior_young {p : A → ℝ} (hp : Law p)
    {M : (Fin n → A) → Measure S} (hM : ∀ x, IsProbabilityMeasure (M x))
    {g u : S → ℝ} (hg : Measurable g) (hu : Measurable u)
    (bg : ∀ s, |g s| ≤ 1) (bu : ∀ s, |u s| ≤ 1) (τ : ℝ) :
    2*τ * observe p M (fun s => g s * u s) ≤ observe p M (fun s => g s ^ 2) + τ^2 := by
  unfold observe
  rw [← add_zero (2*τ * _), ← iid_affine hp, ← one_mul (iid p n (fun x =>
    ∫ s, g s ^ 2 ∂M x)), ← iid_affine hp]
  apply iid_le hp
  intro x
  have := hM x
  have iu : Integrable (fun s => g s * u s) (M x) :=
    Integrable.of_bound (hg.mul hu).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun s => by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (bu s)).trans (bg s))
  have ig : Integrable (fun s => g s ^ 2) (M x) :=
    Integrable.of_bound (hg.pow_const 2).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun s => by
        rw [Real.norm_eq_abs, abs_pow]; nlinarith [bg s, abs_nonneg (g s)])
  have h := integral_mono (iu.const_mul (2*τ)) (ig.add (integrable_const (τ^2))) (fun s => by
    change 2*τ*(g s*u s) ≤ g s ^ 2 + τ^2
    have hh : u s ^ 2 ≤ 1 := by nlinarith [bu s, abs_nonneg (u s), sq_abs (u s)]
    nlinarith [sq_nonneg (g s - τ*u s), mul_le_mul_of_nonneg_left hh (sq_nonneg τ)])
  simp only [Pi.add_apply] at h
  rw [integral_add ig (integrable_const _), integral_const_mul, integral_const] at h
  simpa using h

/-- Average improvement from supplying the decision rule with one more draw
from the same hidden law instead of an independent uniform draw. -/
def predictiveGap (α : ℝ) (M : (Fin n → Alphabet m t) → Measure S)
    (F : Alphabet m t → S → ℝ) :=
  (∑ z : Signs m, (avg (paninski t α z) (fun a => observe (paninski t α z) M (F a)) -
    avg (baseline m t) (fun a => observe (paninski t α z) M (F a)))) /
    (Fintype.card (Signs m) : ℝ)

theorem posterior_predictive_bound (hm : 0 < m) (ht : t ≤ 1)
    {α ε δ : ℝ} (ha : 0 ≤ α) (ha' : α ≤ 1/4)
    {M : (Fin n → Alphabet m t) → Measure S} (pr : ProbApproxDP M HammingAdj ε δ)
    (he : ε ≤ 1) (small : n*α*ε/(2*m) ≤ 1/80)
    (g : Fin m → S → ℝ) (hg : ∀ j, IsPosterior (paninski t α) M j (g j))
    (F : Alphabet m t → S → ℝ) (hF : ∀ a, Measurable (F a)) (hb : ∀ a s, F a s ∈ Set.Icc (0:ℝ) 1)
    (τ : ℝ) :
    2*τ * predictiveGap α M F ≤ α/m * (1728 * (n:ℝ)^2 * α^2 * ε^2 / (2*m+t) +
      24*n*α*δ + m*τ^2) := by
  let u (j : Fin m) (s : S) := F (.inl (j,true)) s - F (.inl (j,false)) s
  have hu (j : Fin m) : Measurable (u j) := (hF _).sub (hF _)
  have bu (j : Fin m) (s : S) : |u j s| ≤ 1 := by
    unfold u
    exact abs_le.mpr ⟨by linarith [(hb (.inl (j,true)) s).1, (hb (.inl (j,false)) s).2],
      by linarith [(hb (.inl (j,true)) s).2, (hb (.inl (j,false)) s).1]⟩
  have bF (a s) : |F a s| ≤ 1 := by rw [abs_of_nonneg (hb a s).1]; exact (hb a s).2
  let D (j : Fin m) (z : Signs m) :=
    observe (paninski t α z) M (F (.inl (j,z j))) -
    observe (paninski t α z) M (F (.inl (j,!(z j))))
  have e (j : Fin m) (z : Signs m) :
      D j z = observe (paninski t α z) M (fun s => signed (z j) (u j s)) := by
    unfold D
    rw [← observe_sub pr.1 (hF _) (hF _) (bF _) (bF _)]
    congr 1
    funext s
    cases z j <;> simp [signed, u]
  have hl := paninski_law (t := t) hm ha (show α/m ≤ 1/(2*(m:ℝ)+t) by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [show (t:ℝ) ≤ m by exact_mod_cast ht.trans hm])
  have pair (j : Fin m) : 2*τ * (∑ z, D j z) / Fintype.card (Signs m) ≤
      secondMoment (paninski t α) M (g j) + τ^2 := by
    simp only [e]
    rw [← (hg j).2.2 _ (hu j) (bu j)]
    have h := sum_le_sum (s := univ) (fun z _ =>
      posterior_young (hl z) pr.1 (hg j).1 (hu j) (hg j).2.1 (bu j) τ)
    rw [← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at h
    unfold secondMoment
    rw [div_le_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
    linarith
  have h := sum_le_sum (s := univ) fun j _ => pair j
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← sum_div, ← mul_sum] at h
  have bound := approximate_posterior_correlation hm ht ha ha' pr he small g hg
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (h.trans (add_le_add_left bound _)) (show 0 ≤ α/m by positivity))
  apply le_of_eq
  unfold predictiveGap
  simp only [paninski_expansion]
  rw [sum_comm]
  simp only [← mul_sum, D]
  ring

end Predictive
end FiniteAlphabet
end
end DPTheory.PrivateDistributionTesting

#print axioms DPTheory.PrivateDistributionTesting.iid_private_transfer
#print axioms DPTheory.PrivateDistributionTesting.approximate_posterior_correlation
#print axioms DPTheory.PrivateDistributionTesting.poisson_factorial_decoupling
#print axioms DPTheory.PrivateDistributionTesting.ψ_lipschitz
#print axioms DPTheory.PrivateDistributionTesting.ψ_size
#print axioms DPTheory.PrivateDistributionTesting.mlr_partition_nonneg
#print axioms DPTheory.PrivateDistributionTesting.energy_sensitivity
#print axioms DPTheory.PrivateDistributionTesting.energyTester_private
#print axioms DPTheory.PrivateDistributionTesting.energyTester_error
#print axioms DPTheory.PrivateDistributionTesting.private_testing_lower
#print axioms DPTheory.PrivateDistributionTesting.uniformity_lower
#print axioms DPTheory.PrivateDistributionTesting.unequal_closeness_lower
#print axioms DPTheory.PrivateDistributionTesting.independence_lower
#print axioms DPTheory.PrivateDistributionTesting.score_mse
#print axioms DPTheory.PrivateDistributionTesting.meanTest_private
#print axioms DPTheory.PrivateDistributionTesting.meanTest_error
#print axioms DPTheory.PrivateDistributionTesting.uniformity_upper
#print axioms DPTheory.PrivateDistributionTesting.paired_closeness_upper
#print axioms DPTheory.PrivateDistributionTesting.paired_independence_upper
#print axioms DPTheory.PrivateDistributionTesting.unequal_closeness_upper
#print axioms DPTheory.PrivateDistributionTesting.reports_private
#print axioms DPTheory.PrivateDistributionTesting.panView_private
#print axioms DPTheory.PrivateDistributionTesting.robust_shuffle_private
#print axioms DPTheory.PrivateDistributionTesting.local_uniformity_upper
#print axioms DPTheory.PrivateDistributionTesting.uniformity_statistical_lower
#print axioms DPTheory.PrivateDistributionTesting.unequal_statistical_lower
#print axioms DPTheory.PrivateDistributionTesting.summary_uniformity_lower
#print axioms DPTheory.PrivateDistributionTesting.summary_closeness_lower
#print axioms DPTheory.PrivateDistributionTesting.zero_rejected
#print axioms DPTheory.PrivateDistributionTesting.identity_rejected
#print axioms DPTheory.PrivateDistributionTesting.independent_rejected
#print axioms DPTheory.PrivateDistributionTesting.unequal_witness
#print axioms DPTheory.PrivateDistributionTesting.unequal_impossible
#print axioms DPTheory.PrivateDistributionTesting.independence_witness
#print axioms DPTheory.PrivateDistributionTesting.pan_shuffle_witness
#print axioms DPTheory.PrivateDistributionTesting.closeView_private
#print axioms DPTheory.PrivateDistributionTesting.pan_closeness_upper
#print axioms DPTheory.PrivateDistributionTesting.finite_energy_identity
#print axioms DPTheory.PrivateDistributionTesting.paninski_tv
#print axioms DPTheory.PrivateDistributionTesting.intrusion_step
#print axioms DPTheory.PrivateDistributionTesting.rowState_step_first
#print axioms DPTheory.PrivateDistributionTesting.rowState_step_second
#print axioms DPTheory.PrivateDistributionTesting.rowState_final
#print axioms DPTheory.PrivateDistributionTesting.closeShuffle_private
#print axioms DPTheory.PrivateDistributionTesting.closeShuffle_final
#print axioms DPTheory.PrivateDistributionTesting.independence_statistical_lower
#print axioms DPTheory.PrivateDistributionTesting.independence_impossible
#print axioms DPTheory.PrivateDistributionTesting.intrusion_impossible
#print axioms DPTheory.PrivateDistributionTesting.posterior_witness

#print axioms DPTheory.PrivateDistributionTesting.finite_closeness_lower
#print axioms DPTheory.PrivateDistributionTesting.finite_independence_lower
#print axioms DPTheory.PrivateDistributionTesting.distance_mse
#print axioms DPTheory.PrivateDistributionTesting.distanceTest_private
#print axioms DPTheory.PrivateDistributionTesting.distanceTest_error
#print axioms DPTheory.PrivateDistributionTesting.finite_closeness_upper
#print axioms DPTheory.PrivateDistributionTesting.finite_independence_upper
#print axioms DPTheory.PrivateDistributionTesting.finiteView_private
#print axioms DPTheory.PrivateDistributionTesting.finiteShuffle_private
#print axioms DPTheory.PrivateDistributionTesting.finite_pan_closeness_upper
#print axioms DPTheory.PrivateDistributionTesting.finite_pan_uniformity_upper
#print axioms DPTheory.PrivateDistributionTesting.four_closeness_witness
#print axioms DPTheory.PrivateDistributionTesting.four_closeness_impossible
#print axioms DPTheory.PrivateDistributionTesting.four_independence_witness
#print axioms DPTheory.PrivateDistributionTesting.four_independence_impossible
#print axioms DPTheory.PrivateDistributionTesting.shuffle_cut_private
#print axioms DPTheory.PrivateDistributionTesting.shuffle_capacity
#print axioms DPTheory.PrivateDistributionTesting.paninski_hybrid
#print axioms DPTheory.PrivateDistributionTesting.finite_uniformity_dimension_lower
#print axioms DPTheory.PrivateDistributionTesting.finite_closeness_dimension_lower
#print axioms DPTheory.PrivateDistributionTesting.finite_summary_lower
#print axioms DPTheory.PrivateDistributionTesting.shuffle_capped_error
#print axioms DPTheory.PrivateDistributionTesting.closeness_private_regime
#print axioms DPTheory.PrivateDistributionTesting.independence_private_regime
#print axioms DPTheory.PrivateDistributionTesting.shuffle_reduction_utility
#print axioms DPTheory.PrivateDistributionTesting.finiteShuffle_final
#print axioms DPTheory.PrivateDistributionTesting.finite_independence_dimension_lower
#print axioms DPTheory.PrivateDistributionTesting.finiteView_final
#print axioms DPTheory.PrivateDistributionTesting.counts_final
#print axioms DPTheory.PrivateDistributionTesting.paninski_sampling
#print axioms DPTheory.PrivateDistributionTesting.mixture_second_lower
#print axioms DPTheory.PrivateDistributionTesting.board_far
#print axioms DPTheory.PrivateDistributionTesting.uncap_expectation
#print axioms DPTheory.PrivateDistributionTesting.localRows_private

#print axioms DPTheory.PrivateDistributionTesting.finite_closeness_sampling_lower
#print axioms DPTheory.PrivateDistributionTesting.finite_independence_sampling_lower
#print axioms DPTheory.PrivateDistributionTesting.posterior_predictive_bound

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
  logInfo m!"PrivateDistributionTesting automated axiom gate PASSED: {checked} declarations axiom-checked ({unsafeExempted} compiler-generated ctorIdx._impl unsafe {unsafeNoun} and {partialExempted} compiler-generated _unsafe_rec partial {partialNoun} verified and still axiom-checked); 0 sorry, 0 custom axioms, 0 opaque declarations, 0 user partial definitions, 0 user unsafe/extern/implemented_by; all axioms ⊆ \{propext, Classical.choice, Quot.sound}."
