module

public import DPTheory
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Analysis.Complex.ExponentialBounds
meta import Lean.Util.CollectAxioms

/-!
# Three structural barriers for private k-way marginals

Machine-checked results for restricted access and completion rules. This is a
partial formalization of the manuscript. The unrestricted polynomial-time
exponent for Vadhan 7.9 remains open.

* Sparse extension. Scopes are finite sets of Boolean coordinates. The
  quadratic-form definition `Feasible` tests all degree-l multilinear polynomials.
  `sparse_extension` constructs a continuous-label pseudoexpectation by XOR
  classes and a tensor product proof. `bad_support_count` counts uniform
  fixed-size families. `ordered_moment`, `ordered_bad_count` and
  `ordered_reach_count` count ordered draws with replacement. The incidence
  argument counts distinct subfamilies after deduplication. `moment_scaled`
  and `geometric_moment` give the squared, denominator-cleared d and k
  exponents with an integer calibration. `reach_expectation` gives the
  d^(k/2)/3 reach bound.
* Barrier I. `rules_imply_sparse` and `ridge_accuracy` use aggregated weights
  and observations. `rejection_failure` proves the pathwise induction.
  `boosted_probability` bounds the probability of simultaneous parity
  success on a finite probability space with uniform ordered proposals,
  fair uncorrelated half-key indicators and the rejection acceptance rule.
  The decoder may be any coordinatewise value between observations.
  `fourier_failure` proves error transfer by Walsh inversion.
  `calibrated_sample` translates a strict sample threshold under the numerical check.
* Barrier II. `exact_projection` proves agreement on every positive-weight
  observed coordinate. `positive_weight_risk` proves the 1/32 risk bound
  on a deterministic negative-mass and off-support event. `postclip_sample`
  derives the stated sample inequality for finite sign releases under
  Hamming adjacency. It only needs pairwise uncorrelated indicators and
  correct sign probabilities at means outside the tolerance interval.
  `conditional_batch` uses the all-ones history, Gibbs membership probabilities
  and uncorrelated draws. Both use a two-sided truncated test of the count.
* Barrier III. `private_parity_queries` treats finite transcript PMFs with
  a product of path-dependent single-sum private channels. `adaptive_parity`
  proves the underlying likelihood bound for total contrast at most 1/2.
  `short_squared_budget` applies for T b ≤ 1/4. The pathwise likelihood
  argument does not cover arbitrary horizons under only a squared budget.

Missing manuscript results include the full continuous rejection-sampling
law and asymptotic failure calculation, privacy composition and Gaussian
calibration, the Gaussian width and approximate-risk probability calculation,
the unrestricted-horizon martingale excess and transcript TV bounds, the
Gaussian and arbitrary-feature extensions, padding and the Petersen and
Kikuchi calculations. The strict version of the scalar clipping inequality
is false as shown by `clipping_equality_control`. Its weak version suffices.
-/

open Finset MeasureTheory
open scoped symmDiff
noncomputable section
namespace DPTheory.MarginalReleaseBarriers
public section

abbrev Scope (d : ℕ) := Finset (Fin d)
abbrev Family (d : ℕ) := Finset (Scope d)

variable {d L l : ℕ} {F : Family d}

def boundary (A : Family d) : Scope d := A.fold symmDiff ∅ id

theorem boundary_xor (A B : Family d) :
    boundary (A ∆ B) = boundary A ∆ boundary B := by
  have h : boundary (A ∪ B) ∆ boundary (A ∩ B) = boundary A ∆ boundary B :=
    fold_union_inter
  rw [← h, ← show (A ∪ B) \ (A ∩ B) = A ∆ B by
    ext; simp only [mem_sdiff, mem_union, mem_inter, mem_symmDiff]; tauto]
  have hu : (A ∪ B) \ (A ∩ B) ∪ A ∩ B = A ∪ B := by
    ext; simp only [mem_sdiff, mem_union, mem_inter]; tauto
  have hd : ((A ∪ B) \ (A ∩ B)) ∩ (A ∩ B) = ∅ := by
    ext; simp only [mem_sdiff, mem_inter, notMem_empty]; tauto
  have e : boundary ((A ∪ B) \ (A ∩ B) ∪ A ∩ B) ∆
      boundary (((A ∪ B) \ (A ∩ B)) ∩ (A ∩ B)) =
      boundary ((A ∪ B) \ (A ∩ B)) ∆ boundary (A ∩ B) := fold_union_inter
  rw [hu, hd, show boundary (∅ : Family d) = ⊥ by simp [boundary], symmDiff_bot] at e
  rw [e, symmDiff_assoc, symmDiff_self, symmDiff_bot]

def Good (F : Family d) (L l : ℕ) : Prop :=
  ∀ A ⊆ F, A.card ≤ 2*L →
    (boundary A = ∅ → A = ∅) ∧ ((boundary A).card ≤ 2*l → A.card ≤ L)

def Reach (F : Family d) (L : ℕ) (u : Scope d) : Prop :=
  ∃ A ⊆ F, A.card ≤ L ∧ boundary A = u

theorem Good.mono {G : Family d} (h : Good F L l) (hg : G ⊆ F) : Good G L l :=
  fun A ha => h A (ha.trans hg)

theorem Reach.mono {G : Family d} {u : Scope d} (h : Reach G L u) (hg : G ⊆ F) :
    Reach F L u := by
  obtain ⟨A, ha, hc, he⟩ := h
  exact ⟨A, ha.trans hg, hc, he⟩

theorem xor_size {α : Type} [DecidableEq α] (A B : Finset α) :
    (A ∆ B).card ≤ A.card + B.card :=
  (card_le_card symmDiff_subset_union).trans (card_union_le _ _)

theorem Good.unique (h : Good F L l) {A B : Family d}
    (ha : A ⊆ F) (hb : B ⊆ F) (ca : A.card ≤ L) (cb : B.card ≤ L)
    (e : boundary A = boundary B) : A = B := by
  apply symmDiff_eq_empty.mp
  apply (h _ (symmDiff_subset_union.trans (union_subset ha hb))
    ((xor_size A B).trans (by omega))).1
  rw [boundary_xor, e]; simp

abbrev Idx (d l : ℕ) := {u : Scope d // u.card ≤ l}

/-- Positivity on squares of every multilinear polynomial of degree at most l.
The full moment table also records the box constraints. -/
def Feasible (l : ℕ) (y : Scope d → ℝ) : Prop :=
  y ∅ = 1 ∧ (∀ u, |y u| ≤ 1) ∧
  ∀ c : Idx d l → ℝ, 0 ≤ ∑ i, ∑ j, c i * c j * y (i.val ∆ j.val)

def moment (F : Family d) (L : ℕ) (z : Scope d → ℝ) (u : Scope d) : ℝ := by
  classical
  exact if h : Reach F L u then ∏ e ∈ h.choose, z e else 0

theorem Good.eval (h : Good F L l) (z : Scope d → ℝ) {A : Family d}
    (ha : A ⊆ F) (hc : A.card ≤ L) : moment F L z (boundary A) = ∏ e ∈ A, z e := by
  have r : Reach F L (boundary A) := ⟨A, ha, hc, rfl⟩
  unfold moment
  rw [dite_eq_left r, h.unique r.choose_spec.1 ha r.choose_spec.2.1 hc r.choose_spec.2.2]

theorem Good.join (h : Good F L l) {i j k : Idx d l}
    {A B : Family d} (ha : A ⊆ F) (ca : A.card ≤ L) (ea : boundary A = i.val ∆ j.val)
    (hb : B ⊆ F) (cb : B.card ≤ L) (eb : boundary B = j.val ∆ k.val) :
    A ∆ B ⊆ F ∧ (A ∆ B).card ≤ L ∧ boundary (A ∆ B) = i.val ∆ k.val := by
  have he : boundary (A ∆ B) = i.val ∆ k.val := by
    rw [boundary_xor, ea, eb, symmDiff_assoc, ← symmDiff_assoc j.val j.val,
      symmDiff_self, bot_symmDiff]
  have hs := symmDiff_subset_union.trans (union_subset ha hb)
  refine ⟨hs, (h _ hs ((xor_size A B).trans (by omega))).2 ?_, he⟩
  rw [he]
  exact (xor_size _ _).trans (by have := i.property; have := k.property; omega)

theorem Good.trans (h : Good F L l) {i j k : Idx d l}
    (a : Reach F L (i.val ∆ j.val)) (b : Reach F L (j.val ∆ k.val)) :
    Reach F L (i.val ∆ k.val) := by
  obtain ⟨A, ha, ca, ea⟩ := a
  obtain ⟨B, hb, cb, eb⟩ := b
  exact ⟨_, h.join (i := i) (j := j) (k := k) ha ca ea hb cb eb⟩

/-- A direct tensor-product argument for continuous labels, avoiding a sign mixture. -/
theorem tensor_psd {ι : Type} [Fintype ι] [DecidableEq ι]
    (r : ι → ι) (A : ι → Family d) (z : Scope d → ℝ)
    (hz : ∀ e ∈ F, |z e| ≤ 1) (c : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j * ((if r i = r j then (1:ℝ) else 0) *
      ∏ e ∈ F, if e ∈ A i ∆ A j then z e else 1) := by
  induction F using Finset.induction_on generalizing c with
  | empty =>
    simp only [prod_empty, mul_one]
    have he (i j : ι) : (if r i = r j then (1:ℝ) else 0) =
        ∑ k : ι, (if r i = k then (1:ℝ) else 0) * (if r j = k then 1 else 0) := by
      simp [eq_comm]
    simp_rw [he, mul_sum]
    rw [sum_comm]
    -- Move the representative sum to the outside.
    simp_rw [show ∀ j : ι, (∑ i, ∑ k : ι, c i * c j *
      ((if r i = k then (1:ℝ) else 0) * (if r j = k then 1 else 0))) =
      ∑ k : ι, ∑ i, c i * c j * ((if r i = k then (1:ℝ) else 0) *
        (if r j = k then 1 else 0)) from fun _ => sum_comm]
    rw [sum_comm]
    apply sum_nonneg
    intro k _
    convert sq_nonneg (∑ i, c i * (if r i = k then (1:ℝ) else 0)) using 1
    rw [sq, sum_mul]
    apply sum_congr rfl
    intro j _
    rw [mul_sum]
    apply sum_congr rfl
    intros; ring
  | @insert e s he ih =>
    have h := abs_le.mp (hz e (mem_insert_self _ _))
    have hs : ∀ a ∈ s, |z a| ≤ 1 := fun a ha => hz a (mem_insert_of_mem ha)
    let t (i : ι) : ℝ := if e ∈ A i then 1 else -1
    have H := add_nonneg (mul_nonneg (show 0 ≤ (1+z e)/2 by linarith) (ih hs c))
      (mul_nonneg (show 0 ≤ (1-z e)/2 by linarith) (ih hs (fun i => c i * t i)))
    simp only [mul_sum, ← sum_add_distrib] at H
    refine H.trans_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
    rw [prod_insert he]
    by_cases hi : e ∈ A i <;> by_cases hj : e ∈ A j <;>
      simp only [t, mem_symmDiff, hi, hj, not_true_eq_false, not_false_eq_true,
        and_true, and_false, or_false, false_or, ite_true, ite_false] <;> ring

theorem sparse_extension (h : Good F L l) (hL : 1 ≤ L) (z : Scope d → ℝ)
    (hz : ∀ e ∈ F, |z e| ≤ 1) :
    Feasible l (moment F L z) ∧ (∀ e ∈ F, moment F L z e = z e) ∧
    ∀ u, ¬ Reach F L u → moment F L z u = 0 := by
  classical
  have off : ∀ u, ¬ Reach F L u → moment F L z u = 0 := by
    intro u hu; simp [moment, hu]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, off⟩
  · simpa [show boundary (∅ : Family d) = ∅ by simp [boundary]] using
      h.eval z (empty_subset F) (by simp)
  · intro u
    by_cases hr : Reach F L u
    · obtain ⟨A, ha, hc, rfl⟩ := hr
      rw [h.eval z ha hc, abs_prod]
      clear hc; induction A using Finset.induction_on with
      | empty => simp
      | @insert e s he ih =>
        rw [prod_insert he]
        obtain ⟨heF, hs⟩ := insert_subset_iff.mp ha
        simpa using mul_le_mul (hz e heF) (ih hs) (prod_nonneg fun _ _ => abs_nonneg _) zero_le_one
    · simp [off u hr]
  · intro c
    let R (i j : Idx d l) := Reach F L (i.val ∆ j.val)
    have refl (i : Idx d l) : ∃ j, R i j :=
      ⟨i, ∅, empty_subset _, by simp, by simp [boundary]⟩
    have sym {i j : Idx d l} : R i j → R j i := by
      unfold R; rw [symmDiff_comm]; exact id
    have tr {i j k : Idx d l} : R i j → R j k → R i k :=
      h.trans (i := i) (j := j) (k := k)
    let r (i : Idx d l) := Classical.choose (refl i)
    have rr (i : Idx d l) : R i (r i) := Classical.choose_spec (refl i)
    have same {i j : Idx d l} (hij : R i j) : r i = r j := by
      have e : R i = R j := funext fun _ => propext ⟨tr (sym hij), tr hij⟩
      unfold r
      congr
    choose A ha hc he using
      (show ∀ i : Idx d l, Reach F L (i.val ∆ (r i).val) from rr)
    refine (tensor_psd r A z hz c).trans_eq
      (sum_congr rfl fun i _ => sum_congr rfl fun j _ => congrArg (c i * c j * ·) ?_)
    by_cases e : r i = r j
    · have ej := he j
      rw [← e, symmDiff_comm] at ej
      obtain ⟨hs, hn, hb⟩ := h.join (i := i) (j := r i) (k := j)
        (ha i) (hc i) (he i) (ha j) (hc j) ej
      rw [ite_eq_left e] -- simplify the diagonal factor
      rw [one_mul, ← prod_filter, show F.filter (· ∈ A i ∆ A j) = A i ∆ A j by
        ext a; simp only [mem_filter]; exact and_iff_right_of_imp (fun ha' => hs ha'),
        ← hb, h.eval z hs hn]
    · have hn : ¬ R i j := fun a => e (same a)
      simp [e, off _ hn]
  · intro e he
    simpa [show boundary ({e} : Family d) = e by simp [boundary]] using
      h.eval z (singleton_subset_iff.mpr he) (by simpa using hL)

def clip (x : ℝ) := max (-1) (min 1 x)

theorem clip_box (x : ℝ) : |clip x| ≤ 1 := by
  unfold clip
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem clip_gap {x : ℝ} (hx : |x| ≤ 1) (b : ℝ) :
    (clip b - b)^2 + (x - clip b)^2 ≤ (x - b)^2 := by
  obtain ⟨h1,h2⟩ := abs_le.mp hx
  unfold clip
  rcases le_total b (-1) with hb | hb
  · rw [max_eq_left ((min_le_right _ _).trans hb)]
    nlinarith
  rcases le_total b 1 with hb' | hb'
  · rw [min_eq_right hb', max_eq_right hb]; simp
  rw [min_eq_left hb', max_eq_right (by norm_num : (-1:ℝ) ≤ 1)]
  nlinarith

def loss (F : Family d) (w b y : Scope d → ℝ) :=
  ∑ e ∈ F, w e * (y e - b e)^2

def energy (Q : Family d) (y : Scope d → ℝ) := ∑ e ∈ Q, (y e)^2

open Classical in
def reachable (Q F : Family d) (L : ℕ) := Q.filter (Reach F L)

variable {Q : Family d} {y w b : Scope d → ℝ}

theorem energy_le (hy : Feasible l y) (Q : Family d) : energy Q y ≤ Q.card := by
  have he (u : Scope d) : y u ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) (hy.2.1 u) 2
  simpa [energy] using sum_le_sum (s := Q) (fun u _ => he u)

theorem projection_comparator (h : Good F L l) (hL : 1 ≤ L)
    (hw : ∀ u ∈ F, 0 ≤ w u) (b : Scope d → ℝ) (Q : Family d) :
    ∃ z, Feasible l z ∧ (∀ u ∈ F, z u = clip (b u)) ∧
      energy Q z ≤ (reachable Q F L).card ∧
      ∀ y, Feasible l y → loss F w b z + loss F w z y ≤ loss F w b y := by
  classical
  obtain ⟨hf, hm, ho⟩ := sparse_extension h hL (fun u => clip (b u)) (fun _ _ => clip_box _)
  let z := moment F L (fun u => clip (b u))
  refine ⟨z, hf, hm, ?_, ?_⟩
  · refine le_trans (le_of_eq ?_) (energy_le hf (reachable Q F L))
    symm
    apply sum_subset (filter_subset _ _)
    intro u hu hn
    have e : ¬ Reach F L u := fun a => hn (mem_filter.mpr ⟨hu,a⟩)
    simp [ho u e]
  · intro y hy
    unfold loss
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro u hu
    rw [← mul_add, show z u = clip (b u) from hm u hu]
    exact mul_le_mul_of_nonneg_left (clip_gap (hy.2.1 u) _) (hw u hu)

theorem loss_nonneg (hw : ∀ u ∈ F, 0 ≤ w u) (b y : Scope d → ℝ) : 0 ≤ loss F w b y :=
  sum_nonneg fun u hu => mul_nonneg (hw u hu) (sq_nonneg _)

theorem exact_projection (h : Good F L l) (hL : 1 ≤ L)
    (hw : ∀ u ∈ F, 0 < w u) (hy : Feasible l y)
    (opt : ∀ v, Feasible l v → loss F w b y ≤ loss F w b v) :
    ∀ u ∈ F, y u = clip (b u) := by
  obtain ⟨z,hz,he,_,hg⟩ := projection_comparator h hL (fun u hu => (hw u hu).le) b F
  have eq : loss F w z y = 0 := le_antisymm (by linarith [opt z hz, hg y hy])
    (loss_nonneg (fun u hu => (hw u hu).le) _ _)
  intro u hu
  have h0 := (sum_eq_zero_iff_of_nonneg (s := F) (f := fun i => w i * (y i-z i)^2)
    (fun i hi => mul_nonneg (hw i hi).le (sq_nonneg _))).mp eq u hu
  rw [← he u hu]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_left (hw u hu).ne'))

def Completion (l : ℕ) (Q F : Family d) (w b y : Scope d → ℝ) : Prop :=
  Feasible l y ∧
  (((∀ v, Feasible l v → loss F w b y ≤ loss F w b v) ∧
    ∀ v, Feasible l v → loss F w b v ≤ loss F w b y → energy Q y ≤ energy Q v) ∨
   (∃ r : ℝ, 0 < r ∧ ∀ v, Feasible l v →
     loss F w b y + r * energy Q y ≤ loss F w b v + r * energy Q v + r))

theorem rules_imply_sparse (h : Good F L l) (hL : 1 ≤ L)
    (hw : ∀ u ∈ F, 0 ≤ w u) (hc : Completion l Q F w b y) :
    energy Q y ≤ (reachable Q F L).card + (1:ℝ) := by
  obtain ⟨z,hz,_,he,hg⟩ := projection_comparator h hL hw b Q
  have hv : loss F w b z ≤ loss F w b y := by
    linarith [hg y hc.1, loss_nonneg hw z y]
  rcases hc.2 with ⟨_,ho⟩ | ⟨r, hr, ho⟩
  · linarith [ho z hz hv]
  · apply le_of_mul_le_mul_left _ hr
    linarith [ho z hz, mul_le_mul_of_nonneg_left he hr.le]

theorem ridge_accuracy (hq : 1 ≤ Q.card) (a : ℝ)
    (opt : ∀ v, Feasible l v → loss F w b y + a^2/(400*Q.card) * energy Q y ≤
      loss F w b v + a^2/(400*Q.card) * energy Q v + a^2/(400*Q.card))
    (v : Scope d → ℝ) (hv : Feasible l v) :
    loss F w b y - loss F w b v ≤ a^2/200 := by
  have hq' : (1:ℝ) ≤ Q.card := by exact_mod_cast hq
  have hn : 0 ≤ energy Q y := sum_nonneg fun _ _ => sq_nonneg _
  have hp : 0 ≤ a^2/(400*Q.card) := by positivity
  have he : a^2/(400*Q.card) * (2*Q.card) = a^2/200 := by
    have : (0:ℝ) < Q.card := by linarith
    field_simp
    ring
  linarith [opt v hv, mul_nonneg hp hn, mul_le_mul_of_nonneg_left (energy_le hv Q) hp,
    mul_le_mul_of_nonneg_left hq' hp]

/-- Deterministic part of the positive-weight obstruction. The off-support loss
may improve by at most 0.01, and the negative observations have mass at least 1/6. -/
theorem approximate_projection (h : Good F L l) (hL : 1 ≤ L)
    (hf : F ⊆ Q) (hw : ∀ u ∈ Q, 0 < w u) (hy : Feasible l y)
    (opt : ∀ v, Feasible l v → loss Q w b y ≤ loss Q w b v + 1/100)
    (hoff : ∀ v, Feasible l v → loss (Q \ F) w b v ≤ loss (Q \ F) w b y + 1/100)
    (hneg : (1:ℝ)/6 ≤ ∑ u ∈ F with b u ≤ 0, w u) :
    1/32 ≤ loss Q w (fun _ => 1) y := by
  have hw' : ∀ u ∈ F, 0 ≤ w u := fun u hu => (hw u (hf hu)).le
  obtain ⟨z,hz,he,_,hg⟩ := projection_comparator h hL hw' b Q
  have splitLoss (v : Scope d → ℝ) : loss (Q \ F) w b v + loss F w b v = loss Q w b v :=
    sum_sdiff hf
  have hdist : loss F w z y ≤ 2/100 := by
    linarith [splitLoss y, splitLoss z, opt z hz, hoff z hz, hg y hy]
  have low : 1/6 ≤ loss F w (fun _ => 1) z := by
    refine hneg.trans ?_
    rw [sum_filter]
    apply sum_le_sum
    intro u hu
    by_cases hn : b u ≤ 0
    · have hzu : z u ≤ 0 := by
        rw [he u hu]; exact max_le (by norm_num) ((min_le_right _ _).trans hn)
      rw [ite_eq_left hn]
      exact le_mul_of_one_le_right (hw' u hu) (by nlinarith)
    · rw [ite_eq_right hn]; exact mul_nonneg (hw' u hu) (sq_nonneg _)
  have tri : loss F w (fun _ => 1) z ≤ 2*(loss F w z y + loss F w (fun _ => 1) y) := by
    unfold loss
    rw [← sum_add_distrib, mul_sum]
    apply sum_le_sum
    intro u hu
    rw [← mul_add, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (2*y u - z u - 1)]) (hw' u hu)
  have inc : loss F w (fun _ => 1) y ≤ loss Q w (fun _ => 1) y :=
    sum_le_sum_of_subset_of_nonneg hf (fun u hu _ => mul_nonneg (hw u hu).le (sq_nonneg _))
  linarith

/-- Uniform off-support control from the observed perturbation, without
quantifying over competing projections. -/
theorem off_loss (Q : Family d) (hw : ∀ u ∈ Q, 0 ≤ w u)
    (hy : Feasible l y) {v : Scope d → ℝ} (hv : Feasible l v) (b : Scope d → ℝ) :
    loss Q w b v - loss Q w b y ≤ ∑ u ∈ Q, 4*w u*(1+|b u-1|) := by
  unfold loss
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro u hu
  rw [← mul_sub,mul_comm 4,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (hw u hu)
  obtain ⟨hl,hr⟩ := abs_le.mp (hy.2.1 u)
  obtain ⟨hl',hr'⟩ := abs_le.mp (hv.2.1 u)
  have he : |(y u-v u)*(b u-1)| ≤ 2*|b u-1| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_nonneg _)
  nlinarith [(le_abs_self _).trans he, sq_nonneg (y u-1)]

theorem positive_weight_risk (h : Good F L l) (hL : 1 ≤ L)
    (hf : F ⊆ Q) (hw : ∀ u ∈ Q, 0 < w u) (hy : Feasible l y)
    (opt : ∀ v, Feasible l v → loss Q w b y ≤ loss Q w b v + 1/100)
    {γ : ℝ} (hγ : γ ≤ 1/6) (hM : 0 < F.card)
    (hunif : ∀ u ∈ F, w u = (1-γ)/F.card)
    (hoff : (∑ u ∈ Q \ F, 4*w u*(1+|b u-1|)) ≤ 1/100)
    (hneg : F.card ≤ 5*(F.filter (fun u => b u ≤ 0)).card) :
    1/32 ≤ loss Q w (fun _ => 1) y := by
  refine approximate_projection h hL hf hw hy opt (fun v hv => ?_) ?_
  · have he := off_loss (Q \ F) (fun u hu => (hw u (mem_sdiff.mp hu).1).le) hy hv b
    linarith
  · have eq := sum_congr (s₁ := F.filter (fun u => b u ≤ 0)) rfl
      (fun u hu => hunif u (mem_filter.mp hu).1)
    rw [eq,sum_const,nsmul_eq_mul,← mul_div_assoc,le_div_iff₀ (by positivity)]
    have hn : (F.card:ℝ) ≤ 5*(F.filter (fun u => b u ≤ 0)).card := by exact_mod_cast hneg
    nlinarith [Nat.cast_nonneg (α := ℝ) (F.filter (fun u => b u ≤ 0)).card]

/-- The fitted vectors may depend on the complete past and on arbitrary noise. -/
theorem small_coordinate {T : ℕ} (H Q : Family d) (hs : H ⊆ Q)
    (y : Fin T → Scope d → ℝ)
    (h : 4 * (∑ t, energy Q (y t)) < H.card) :
    ∃ u ∈ H, ∀ t, |y t u| < 1/2 := by
  by_contra! hbad
  have he : ∑ _u ∈ H, (1:ℝ) ≤ ∑ u ∈ H, ∑ t, 4 * (y t u)^2 := by
    apply sum_le_sum
    intro u hu
    obtain ⟨t, ht⟩ := hbad u hu
    refine le_trans ?_ (single_le_sum (f := fun t => 4 * (y t u)^2)
      (fun _ _ => by positivity) (mem_univ t))
    nlinarith [sq_abs (y t u)]
  rw [sum_comm] at he
  simp only [sum_const, nsmul_eq_mul, mul_one, ← mul_sum] at he
  have hi : ∑ t, ∑ u ∈ H, (y t u)^2 ≤ ∑ t, energy Q (y t) :=
    sum_le_sum fun t _ => sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)
  linarith

/-- A median (including any interpolation between middle order statistics)
lies between two observations. -/
def WithinRange {T : ℕ} (y : Fin T → Scope d → ℝ) (out : Scope d → ℝ) :=
  ∀ u, ∃ i j, y i u ≤ out u ∧ out u ≤ y j u

theorem energy_failure {T : ℕ} (H Q : Family d) (hs : H ⊆ Q)
    (hc : Q.card < 8 * H.card)
    (y : Fin T → Scope d → ℝ) (out μ : Scope d → ℝ)
    (hμ : ∀ u ∈ H, |μ u| = 1) (hm : WithinRange y out)
    (e : ∀ t, 32*(T:ℝ)*energy Q (y t) ≤ Q.card) :
    ∃ u ∈ H, 1/2 < |out u - μ u| := by
  have es := sum_le_sum (s := univ) (fun t _ => e t)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum] at es
  have hT : (0:ℝ) < T := by
    obtain ⟨i, _⟩ := hm ∅
    exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have hc' : (Q.card:ℝ) < 8 * H.card := by exact_mod_cast hc
  obtain ⟨u,hu,ht⟩ := small_coordinate H Q hs y (by
    apply lt_of_mul_lt_mul_left _ hT.le
    linarith [mul_lt_mul_of_pos_left hc' hT])
  obtain ⟨i,j,hi,hj⟩ := hm u
  have ha : |out u| < 1/2 := abs_lt.mpr
    ⟨(abs_lt.mp (ht i)).1.trans_le hi, hj.trans_lt (abs_lt.mp (ht j)).2⟩
  refine ⟨u,hu,?_⟩
  linarith [abs_sub_abs_le_abs_sub (μ u) (out u), hμ u hu, abs_sub_comm (μ u) (out u)]

theorem boosted_failure {T : ℕ} (H Q : Family d) (hs : H ⊆ Q)
    (hc : Q.card < 8 * H.card) (F : Fin T → Family d)
    (y : Fin T → Scope d → ℝ) (out μ : Scope d → ℝ)
    (hμ : ∀ u ∈ H, |μ u| = 1) (hm : WithinRange y out)
    (hL : 1 ≤ L) (hg : ∀ t, Good (F t) L l)
    (hr : ∀ t, 32*T*((reachable Q (F t) L).card + 1) ≤ Q.card)
    (ho : ∀ t, ∃ w b, (∀ u ∈ F t, 0 < w u) ∧ Completion l Q (F t) w b (y t)) :
    ∃ u ∈ H, 1/2 < |out u - μ u| := by
  have e (t : Fin T) : 32*(T:ℝ)*energy Q (y t) ≤ Q.card := by
    obtain ⟨w,b,hw,hb⟩ := ho t
    refine (mul_le_mul_of_nonneg_left (rules_imply_sparse (hg t) hL
      (fun u hu => (hw u hu).le) hb) (by positivity : 0 ≤ 32*(T:ℝ))).trans ?_
    exact_mod_cast hr t
  exact energy_failure H Q hs hc y out μ hμ hm e

theorem pattern_failure {k : ℕ} (p p' : (Fin k → Bool) → ℝ)
    (s : (Fin k → Bool) → ℝ) (hs : ∀ b, |s b| = 1)
    (h : 1/2 < |∑ b, s b * (p b - p' b)|) :
    ∃ b, 1 / (2 * (2:ℝ)^k) < |p b - p' b| := by
  by_contra! ha
  have he := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := univ)
    (fun b _ => show |s b * (p b - p' b)| ≤ 1 / (2 * (2:ℝ)^k) by
      rw [abs_mul, hs, one_mul]; exact ha b))
  simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at he
  exact (not_lt_of_ge he) (by convert h using 1; field_simp)

section PrivateCounts
variable {Ω : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Finite Ω]

theorem positive_part {P R : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    {ε δ σ t D : ℝ} (hd : 0 ≤ δ) (hs : 0 < σ) (ht : 0 < t) (hD : 0 < D)
    (hp : EpsDeltaClose P R ε δ) (f : Ω → ℝ) (a b : ℝ)
    (ha : a+t ≤ D) (hb : b ≤ 0)
    (vp : (∫ x, (f x - a)^2 ∂P) ≤ σ^2) (vr : (∫ x, (f x - b)^2 ∂R) ≤ σ^2)
    (he : 1 ≤ Real.exp ε) :
    (∫ x, max 0 (f x) ∂P) ≤ (∫ x, max 0 (f x) ∂R) + (Real.exp ε - 1)*σ +
      δ*D + σ^2/(4*t) := by
  let g (x : Ω) := min D (max 0 (f x))
  have hg := integral_le_of_approxDP_pair hd hp (φ := fun x => g x / D)
    (measurable_of_finite _) (fun x => div_nonneg (le_min hD.le (le_max_left _ _)) hD.le)
    (fun x => (div_le_one hD).mpr (min_le_left _ _))
  rw [integral_div D, integral_div D, ← mul_div_assoc, div_add' _ _ _ hD.ne',
    div_le_div_iff_of_pos_right hD] at hg
  have hl : (∫ x, max 0 (f x) ∂P) ≤ (∫ x, g x ∂P) + σ^2/(4*t) := by
    refine le_trans (integral_mono (g := fun x => g x + (f x-a)^2/(4*t))
      Integrable.of_finite Integrable.of_finite (fun x => ?_)) ?_
    · rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
      unfold g
      rcases le_total (max 0 (f x)) D with h|h
      · rw [min_eq_right h, sub_self, zero_mul]; positivity
      rw [min_eq_left h, max_eq_right (by
        rcases le_max_iff.mp h with h|h <;> linarith : 0 ≤ f x)]
      nlinarith [sq_nonneg (f x-a-2*t)]
    · rw [integral_add Integrable.of_finite Integrable.of_finite, integral_div (4*t)]
      exact add_le_add le_rfl (div_le_div_of_nonneg_right vp (by positivity))
  have hu : (∫ x, g x ∂R) ≤ σ := by
    refine le_trans (integral_mono (g := fun x => (f x-b)^2/(2*σ)+σ/2)
      Integrable.of_finite Integrable.of_finite (fun x => ?_)) ?_
    · refine (min_le_right _ _).trans (max_le (by positivity) ?_)
      rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (f x-b-σ)]
    · rw [integral_add Integrable.of_finite Integrable.of_finite, integral_div (2*σ)]
      simp only [integral_const, probReal_univ, one_smul]
      rw [← le_sub_iff_add_le, div_le_iff₀ (by positivity)]
      linarith
  have hi : (∫ x, g x ∂R) ≤ ∫ x, max 0 (f x) ∂R :=
    integral_mono Integrable.of_finite Integrable.of_finite (fun _ => min_le_right _ _)
  linarith [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr he)]

/-- Comparison by a winsorized statistic. Only second moments are needed. -/
theorem private_step {P R : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    {ε δ σ : ℝ} (he : 0 < ε) (he' : ε ≤ 1) (hd : 0 ≤ δ) (hd' : δ ≤ 1/8)
    (hs : 0 < σ) (hp : EpsDeltaClose P R ε δ)
    (hq : EpsDeltaClose R P ε δ) (f : Ω → ℝ)
    (vp : (∫ x, (f x - ∫ y, f y ∂P)^2 ∂P) ≤ σ^2)
    (vr : (∫ x, (f x - ∫ y, f y ∂R)^2 ∂R) ≤ σ^2) :
    (∫ x, f x ∂P) - (∫ x, f x ∂R) ≤ 8*σ*Real.sqrt (ε^2+δ) := by
  let a := ∫ x, f x ∂P
  let b := ∫ x, f x ∂R
  let r := Real.sqrt (ε^2+δ)
  have hr : 0 < r := by unfold r; positivity
  change a - b ≤ 8*σ*r
  by_cases hab : a ≤ b
  · exact (sub_nonpos.mpr hab).trans (by positivity)
  let t := σ/r
  have ht : 0 < t := by unfold t; positivity
  have hx : Real.exp ε ≤ 1 + 2*ε := by
    have H := Real.exp_bound (show |ε| ≤ 1 by rwa [abs_of_pos he]) (n := 2) (by norm_num)
    norm_num [sum_range_succ] at H
    nlinarith [(le_abs_self _).trans H]
  have er : ε ≤ r := by
    have hh : r^2 = ε^2+δ := Real.sq_sqrt (by positivity)
    nlinarith
  have eq : σ^2/(4*t) = σ*r/4 := by unfold t; field_simp
  have ed : δ*t ≤ σ*r := by
    unfold t
    rw [← mul_div_assoc, div_le_iff₀ hr]
    nlinarith [mul_le_mul_of_nonneg_left
      (show δ ≤ r^2 by rw [Real.sq_sqrt (by positivity : 0 ≤ ε^2+δ)]; nlinarith) hs.le]
  let D := a-b+t
  have hD : 0 < D := by unfold D; linarith
  have exp1 := Real.one_le_exp_iff.mpr he.le
  have p := positive_part hd hs ht hD hp (fun x => f x-b) (a-b) 0
    (by unfold D; linarith) le_rfl (by simpa [a] using vp) (by simpa [b] using vr) exp1
  have q := positive_part hd hs ht ht hq (fun x => b-f x) 0 (b-a)
    (by simp) (by linarith)
    (by simp only [sub_zero, ← neg_sub (f _) b, neg_sq]; exact vr)
    (by simp only [sub_sub_sub_cancel_left, ← neg_sub (f _) a, neg_sq]; exact vp) exp1
  have idn (M : Measure Ω) [IsProbabilityMeasure M] :
      (∫ x, max 0 (f x-b) ∂M) - (∫ x, max 0 (b-f x) ∂M) = (∫ x, f x ∂M) - b := by
    rw [← integral_sub Integrable.of_finite Integrable.of_finite,
      show (fun x => max 0 (f x-b) - max 0 (b-f x)) = (fun x => f x-b) by
        funext x; rcases le_total b (f x) with h|h <;>
          simp [sub_nonneg.mpr h, sub_nonpos.mpr h],
      integral_sub Integrable.of_finite Integrable.of_finite]
    simp
  have iP : _ = a-b := idn P
  have iR : _ = b-b := idn R
  have ee := mul_le_mul_of_nonneg_right (show Real.exp ε - 1 ≤ 2*r by linarith) hs.le
  have dd := mul_le_mul_of_nonneg_right hd' (by linarith : 0 ≤ a-b)
  unfold D at p
  linarith only [iP,iR,p,q,ee,dd,ed,eq,mul_pos hs hr]

variable {m : ℕ}

def count (X : Fin m → Ω → ℝ) (x : Ω) : ℝ := ∑ i, X i x

def Uncorrelated (P : Measure Ω) (X : Fin m → Ω → ℝ) : Prop :=
  ∀ i j, i ≠ j → (∫ x, (X i x - ∫ y, X i y ∂P) * (X j x - ∫ y, X j y ∂P) ∂P) = 0

theorem count_variance (P : Measure Ω) [IsProbabilityMeasure P] (X : Fin m → Ω → ℝ)
    (hi : Uncorrelated P X) (hx : ∀ i x, X i x ^ 2 = X i x) :
    (∫ x, (count X x - ∫ y, count X y ∂P)^2 ∂P) ≤ (Real.sqrt m / 2)^2 := by
  let p (i : Fin m) := ∫ y, X i y ∂P
  let Z (i : Fin m) (x : Ω) := X i x - p i
  have eq (x : Ω) : (count X x - ∫ y, count X y ∂P)^2 =
      ∑ i, ∑ j, Z i x * Z j x := by
    unfold count Z p
    rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite), ← sum_sub_distrib,
      sq, sum_mul]
    simp_rw [mul_sum]
  have diag (i : Fin m) : (∫ x, Z i x * Z i x ∂P) ≤ 1/4 := by
    have e (x : Ω) : Z i x * Z i x = X i x - 2*p i*X i x + (p i)^2 := by
      unfold Z; nlinarith [hx i x]
    simp_rw [e]
    rw [integral_add Integrable.of_finite Integrable.of_finite,
      integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul]
    simp only [integral_const, probReal_univ, one_smul]
    unfold p
    nlinarith [sq_nonneg ((∫ y, X i y ∂P)-1/2)]
  simp_rw [eq]
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  refine le_trans (b := ∑ _ : Fin m, (1:ℝ)/4) (sum_le_sum fun i _ => ?_) ?_
  · rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite),
      sum_eq_single i (fun j _ hj => hi i j hj.symm) (by simp)]
    exact diag i
  · simp [div_pow, Real.sq_sqrt]; norm_num [div_eq_mul_inv]

theorem private_count_path {α : Type} {Adj : α → α → Prop} {M : α → Measure Ω}
    {ε δ : ℝ} (hdp : ProbApproxDP M Adj ε δ) (he : 0 < ε) (he' : ε ≤ 1)
    (hd : δ ≤ 1/8) (hm : 0 < m) (X : Fin m → Ω → ℝ)
    (hx : ∀ i x, X i x ^ 2 = X i x) (hi : ∀ a, Uncorrelated (M a) X)
    (D : ℕ → α) (n : ℕ) (hadj : ∀ i < n, Adj (D i) (D (i+1)) ∧ Adj (D (i+1)) (D i))
    {u v : ℝ} (h0 : ∀ i, u ≤ ∫ x, X i x ∂M (D 0))
    (hn : ∀ i, (∫ x, X i x ∂M (D n)) ≤ v) :
    (u-v) * Real.sqrt m / (4 * Real.sqrt (ε^2 + δ)) ≤ n := by
  let : ∀ a, IsProbabilityMeasure (M a) := hdp.1
  have hδ := hdp.2.2.1
  let E (i : ℕ) := ∫ x, count X x ∂M (D i)
  have step (i : ℕ) (h : i < n) :
      E i - E (i+1) ≤ 8*(Real.sqrt m / 2)*Real.sqrt (ε^2+δ) :=
    private_step he he' hδ hd (by positivity)
      (hdp.2.2.2 _ _ (hadj i h).1) (hdp.2.2.2 _ _ (hadj i h).2) _
      (count_variance _ X (hi _) hx) (count_variance _ X (hi _) hx)
  have hs := sum_le_sum (s := range n) fun i hi' => step i (mem_range.mp hi')
  rw [sum_range_sub', sum_const, card_range, nsmul_eq_mul] at hs
  have ev (i : ℕ) : E i = ∑ j, ∫ x, X j x ∂M (D i) :=
    integral_finsetSum _ (fun _ _ => Integrable.of_finite)
  rw [ev, ev] at hs
  have h₀ := sum_le_sum (s := univ) (fun i _ => h0 i)
  have hₙ := sum_le_sum (s := univ) (fun i _ => hn i)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h₀ hₙ
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr (by positivity : 0 < (m:ℝ)))
  rw [mul_left_comm, ← sq, Real.sq_sqrt (Nat.cast_nonneg _)]
  linarith only [hs,h₀,hₙ]

/-- Any path of adjacent inputs on which the released signs switch from mostly
positive to mostly negative must have length at least sqrt(m)/(8 sqrt(ε²+δ)). -/
theorem postclip_path {α : Type} {Adj : α → α → Prop} {M : α → Measure Ω}
    {ε δ : ℝ} (hdp : ProbApproxDP M Adj ε δ) (he : 0 < ε) (he' : ε ≤ 1)
    (hd : δ ≤ 1/8) (hm : 0 < m) (X : Fin m → Ω → ℝ)
    (hx : ∀ i x, X i x ^ 2 = X i x) (hi : ∀ a, Uncorrelated (M a) X)
    (D : ℕ → α) (n : ℕ) (hadj : ∀ i < n, Adj (D i) (D (i+1)) ∧ Adj (D (i+1)) (D i))
    (h0 : ∀ i, 3/4 ≤ ∫ x, X i x ∂M (D 0))
    (hn : ∀ i, (∫ x, X i x ∂M (D n)) ≤ 1/4) :
    Real.sqrt m / (8 * Real.sqrt (ε^2 + δ)) ≤ n := by
  convert private_count_path hdp he he' hd hm X hx hi D n hadj h0 hn using 1
  ring

end PrivateCounts

section Walsh
abbrev Row (d : ℕ) := Fin d → Bool
def chi (u : Scope d) (x : Row d) : ℝ := ∏ i ∈ u, if x i then (-1:ℝ) else 1

theorem chi_abs (u : Scope d) (x : Row d) : |chi u x| = 1 := by
  rw [chi,abs_prod]
  apply prod_eq_one
  intro i _
  split <;> norm_num

theorem character_product {d : ℕ} {y : Fin d → ℝ} (hy : ∀ i, y i ^ 2 = 1)
    (I J : Finset (Fin d)) :
    (∏ i ∈ I, y i) * (∏ j ∈ J, y j) = ∏ i ∈ symmDiff I J, y i := by
  have hI : I = (I \ J) ∪ (I ∩ J) := (Finset.sdiff_union_inter I J).symm
  have hJ : J = (J \ I) ∪ (I ∩ J) := by
    rw [Finset.inter_comm]; exact (Finset.sdiff_union_inter J I).symm
  have hdI : Disjoint (I \ J) (I ∩ J) := Finset.disjoint_sdiff_inter I J
  have hdJ : Disjoint (J \ I) (I ∩ J) := by
    rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter J I
  have hdIJ : Disjoint (I \ J) (J \ I) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hx2).1
  have hpI : ∏ i ∈ I, y i = (∏ i ∈ I \ J, y i) * (∏ i ∈ I ∩ J, y i) := by
    conv_lhs => rw [hI]
    exact Finset.prod_union hdI
  have hpJ : ∏ j ∈ J, y j = (∏ j ∈ J \ I, y j) * (∏ j ∈ I ∩ J, y j) := by
    conv_lhs => rw [hJ]
    exact Finset.prod_union hdJ
  rw [hpI, hpJ]
  have hsq : (∏ i ∈ I ∩ J, y i) * (∏ i ∈ I ∩ J, y i) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => ?_
    simpa [sq] using hy i
  calc
    (∏ i ∈ I \ J, y i) * (∏ i ∈ I ∩ J, y i) * ((∏ i ∈ J \ I, y i) * (∏ i ∈ I ∩ J, y i))
      = ((∏ i ∈ I \ J, y i) * (∏ i ∈ J \ I, y i)) * ((∏ i ∈ I ∩ J, y i) * (∏ i ∈ I ∩ J, y i)) := by ring
    _ = (∏ i ∈ I \ J, y i) * (∏ i ∈ J \ I, y i) := by rw [hsq, mul_one]
    _ = ∏ i ∈ (I \ J) ∪ (J \ I), y i := (Finset.prod_union hdIJ).symm
    _ = ∏ i ∈ symmDiff I J, y i := by rw [Finset.symmDiff_def]

theorem chi_mul (u v : Scope d) (x : Row d) : chi u x * chi v x = chi (u ∆ v) x := by
  apply character_product
  intro i; split <;> norm_num

theorem chi_sum (u : Scope d) :
    ∑ x : Row d, chi u x = if u = ∅ then (Fintype.card (Row d) : ℝ) else 0 := by
  by_cases hu : u = ∅
  · simp [hu,chi]
  rw [ite_eq_right hu]
  obtain ⟨i,hi⟩ := ne_empty_iff_nonempty.mp hu
  let flip (x : Row d) : Row d := fun j => if i = j then !(x j) else x j
  have inv (x : Row d) : flip (flip x) = x := by
    funext j; by_cases e : i = j <;> simp [flip,e]
  let e : Row d ≃ Row d := ⟨flip,flip,inv,inv⟩
  have neg (x : Row d) : chi u (e x) = -chi u x := by
    change chi u (flip x) = _
    unfold chi
    rw [← mul_prod_erase _ _ hi, ← mul_prod_erase _ (fun j => if x j then (-1:ℝ) else 1) hi]
    have eq : ∏ j ∈ u.erase i, (if flip x j then (-1:ℝ) else 1) =
        ∏ j ∈ u.erase i, (if x j then (-1:ℝ) else 1) := by
      exact prod_congr rfl fun j hj => by simp [flip, (mem_erase.mp hj).1.symm]
    rw [eq]; cases h : x i <;> simp [flip,h]
  have h := e.sum_comp (chi u)
  simp_rw [neg, sum_neg_distrib] at h
  linarith

variable {T : ℕ}
def likelihood (U : Fin T → Scope d) (ξ : Fin T → ℝ) (s : Finset (Fin T)) (x : Row d) :=
  ∏ i ∈ s, (1 + ξ i * chi (U i) x)

def walsh (U : Fin T → Scope d) (ξ : Fin T → ℝ) (s : Finset (Fin T)) (h : Scope d) :=
  ∑ x : Row d, chi h x * likelihood U ξ s x

def envelope (U : Fin T → Scope d) (g : Fin T → ℝ) (s : Finset (Fin T)) (h : Scope d) :=
  ∑ a ∈ s.powerset, if a.fold symmDiff (∅ : Scope d) U = h then ∏ i ∈ a, g i else 0

theorem envelope_mass (U : Fin T → Scope d) (g : Fin T → ℝ) (s : Finset (Fin T)) :
    ∑ h, envelope U g s h = ∏ i ∈ s, (1 + g i) := by
  unfold envelope
  rw [sum_comm,prod_one_add]
  simp

theorem envelope_nonneg {g : Fin T → ℝ} (hg : ∀ i, 0 ≤ g i)
    (U : Fin T → Scope d) (s : Finset (Fin T)) (h : Scope d) :
    0 ≤ envelope U g s h := by
  apply sum_nonneg
  intro a _
  split
  · exact prod_nonneg fun i _ => hg i
  · exact le_rfl

theorem envelope_empty {g : Fin T → ℝ} (hg : ∀ i, 0 ≤ g i)
    (U : Fin T → Scope d) (s : Finset (Fin T)) : 1 ≤ envelope U g s ∅ := by
  unfold envelope
  refine le_trans ?_ (single_le_sum (fun a _ => ?_) (show ∅ ∈ s.powerset by simp))
  · simp
  · split
    · exact prod_nonneg fun i _ => hg i
    · exact le_rfl

theorem walsh_bound (U : Fin T → Scope d) {ξ g : Fin T → ℝ}
    (hg : ∀ i, |ξ i| ≤ g i) (s : Finset (Fin T)) (h : Scope d) :
    |walsh U ξ s h| ≤ envelope U g s h * (Fintype.card (Row d) : ℝ) := by
  have eq (a : Finset (Fin T)) (x : Row d) :
      ∏ i ∈ a, (ξ i * chi (U i) x) =
        (∏ i ∈ a, ξ i) * chi (a.fold symmDiff (∅ : Scope d) U) x := by
    rw [prod_mul_distrib]
    congr 1
    induction a using Finset.induction_on with
    | empty => simp [chi]
    | @insert i a hi ih =>
      rw [prod_insert hi, fold_insert hi, ih, chi_mul]
  unfold walsh likelihood envelope
  simp_rw [prod_one_add, eq, mul_sum]
  rw [sum_comm, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
  let v := a.fold symmDiff (∅ : Scope d) U
  have e (x : Row d) : chi h x * ((∏ i ∈ a, ξ i) * chi v x) =
      (∏ i ∈ a, ξ i) * chi (h ∆ v) x := by rw [← chi_mul]; ring
  unfold v at e
  simp_rw [e, ← mul_sum, chi_sum, symmDiff_eq_empty]
  by_cases hv : h = v
  · rw [ite_eq_left hv, ite_eq_left hv.symm, abs_mul, abs_prod, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_right
      (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hg i)) (by positivity)
  · rw [ite_eq_right hv, ite_eq_right (Ne.symm hv)]; simp

theorem likelihood_lower (U : Fin T → Scope d) {ξ g : Fin T → ℝ}
    (hg : ∀ i, |ξ i| ≤ g i) (s : Finset (Fin T)) (hs : ∑ i ∈ s, g i ≤ 1/2)
    (x : Row d) : 1 - ∑ i ∈ s, g i ≤ likelihood U ξ s x := by
  have hn (i) := (abs_nonneg _).trans (hg i)
  induction s using Finset.induction_on with
  | empty => simp [likelihood]
  | @insert i s hi ih =>
    rw [sum_insert hi] at hs ⊢
    have h0 := sum_nonneg (s := s) (fun j _ => hn j)
    have h1 := hn i
    have h2 := ih (by linarith)
    have h3 : 1 - g i ≤ 1 + ξ i * chi (U i) x := by
      have ha : |ξ i * chi (U i) x| ≤ g i := by rw [abs_mul, chi_abs, mul_one]; exact hg i
      linarith [(abs_le.mp ha).1]
    unfold likelihood at *
    rw [prod_insert hi]
    refine le_trans ?_ (mul_le_mul h3 h2 (by linarith) (by linarith))
    nlinarith

variable {n : ℕ}
abbrev DB (d n : ℕ) := Fin n → Row d
abbrev Rest (d n : ℕ) (i : Fin n) := {j : Fin n // j ≠ i} → Row d

def fill (i : Fin n) (a : Rest d n i) (x : Row d) : DB d n :=
  (Equiv.piSplitAt i (fun _ => Row d)).symm (x,a)

theorem split_sum (i : Fin n) (f : DB d n → ℝ) :
    ∑ D, f D = ∑ a : Rest d n i, ∑ x, f (fill i a x) := by
  rw [← (Equiv.piSplitAt i (fun _ => Row d)).symm.sum_comp f,
    Fintype.sum_prod_type, sum_comm]
  rfl

/-- On a fixed transcript the queried scopes are fixed. The likelihood as a
function of one row factors into a scale and affine functions of the individual
queried signs. The scale and signed contrasts may depend on all other rows. -/
def Factored (p : DB d n → ℝ) (U : Fin T → Scope d) (g : Fin T → ℝ) :=
  ∀ (i : Fin n) (a : Rest d n i), ∃ (c : ℝ) (ξ : Fin T → ℝ), 0 ≤ c ∧
    (∀ t, |ξ t| ≤ g t) ∧ ∀ x, p (fill i a x) = c * likelihood U ξ univ x

def tilt (h : Scope d) (s : ℝ) (A : Finset (Fin n)) (D : DB d n) :=
  ∏ i ∈ A, (1 + s * chi h (D i))

theorem tilt_nonneg {s : ℝ} (hs : |s| = 1) (h : Scope d) (A : Finset (Fin n))
    (D : DB d n) : 0 ≤ tilt h s A D := by
  apply prod_nonneg
  intro i _
  have e : |s * chi h (D i)| ≤ 1 := by rw [abs_mul, hs, chi_abs, one_mul]
  linarith [(abs_le.mp e).1]

theorem tilt_mass {h : Scope d} (hh : h ≠ ∅) (s : ℝ) (n : ℕ) :
    ∑ D : DB d n, tilt h s univ D = (Fintype.card (DB d n) : ℝ) := by
  unfold tilt
  rw [← Fintype.prod_sum (fun (_ : Fin n) (x : Row d) => 1 + s * chi h x)]
  simp [sum_add_distrib, ← mul_sum, chi_sum, hh, DB]

theorem tilt_step {p : DB d n → ℝ} {U : Fin T → Scope d} {g : Fin T → ℝ}
    (hf : Factored p U g) (hg : ∑ i, g i ≤ 1/2) (hn : ∀ i, 0 ≤ g i)
    (h : Scope d) {s : ℝ} (hs : |s| = 1) {A : Finset (Fin n)} {i : Fin n} (hi : i ∉ A) :
    (1-2*envelope U g univ h) * (∑ D, tilt h s A D * p D) ≤
      ∑ D, tilt h s (insert i A) D * p D := by
  rw [split_sum i, split_sum i, mul_sum]
  apply sum_le_sum
  intro a _
  obtain ⟨c,ξ,hc,hξ,hp⟩ := hf i a
  let z := tilt h s A (fill i a (fun _ => false))
  have hz : 0 ≤ z := tilt_nonneg hs _ _ _
  have eq (x : Row d) : tilt h s A (fill i a x) = z := by
    unfold z tilt
    apply prod_congr rfl
    intro j hj
    have ne : j ≠ i := fun e => hi (e ▸ hj)
    simp [fill, Equiv.piSplitAt_symm_apply, ne]
  have ei (x : Row d) : tilt h s (insert i A) (fill i a x) =
      (1+s*chi h x)*z := by
    rw [tilt, prod_insert hi, ← show tilt h s A (fill i a x) =
      ∏ j ∈ A, (1 + s * chi h (fill i a x j)) from rfl, eq]
    simp [fill, Equiv.piSplitAt_symm_apply]
  let r := likelihood U ξ univ
  have hm : (Fintype.card (Row d):ℝ) ≤ 2 * ∑ x, r x := by
    have e := sum_le_sum (s := univ) (fun x _ => show (1:ℝ)/2 ≤ r x by
      exact le_trans (by linarith) (likelihood_lower U hξ univ hg x))
    rw [sum_const,card_univ,nsmul_eq_mul] at e
    linarith
  have hb : |s * walsh U ξ univ h| ≤ envelope U g univ h * (2 * ∑ x, r x) := by
    rw [abs_mul,hs,one_mul]
    exact (walsh_bound U hξ _ _).trans (mul_le_mul_of_nonneg_left hm
      (envelope_nonneg hn _ _ _))
  have e (x : Row d) : (1+s*chi h x)*z*(c*r x) =
      z*c*(r x + s*(chi h x*r x)) := by ring
  simp_rw [ei,eq,hp]
  unfold r at e
  simp_rw [e, ← mul_assoc z c, ← mul_sum, sum_add_distrib, ← mul_sum]
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hz hc)
  unfold walsh at hb
  unfold r at hb
  linarith [(abs_le.mp hb).1]

theorem transcript_lower {p : DB d n → ℝ} {U : Fin T → Scope d} {g : Fin T → ℝ}
    (hp : ∀ D, 0 ≤ p D) (hf : Factored p U g) (hg : ∑ i, g i ≤ 1/2)
    (hn : ∀ i, 0 ≤ g i) (h : Scope d) {s : ℝ} (hs : |s| = 1) (A : Finset (Fin n)) :
    (1-2*A.card*envelope U g univ h) * (∑ D, p D) ≤ ∑ D, tilt h s A D * p D := by
  induction A using Finset.induction_on with
  | empty => simp [tilt]
  | @insert i A hi ih =>
    rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    by_cases he : 0 ≤ 1-2*envelope U g univ h
    · refine le_trans ?_ (tilt_step hf hg hn h hs hi)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left ih he)
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun D _ => hp D)
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) A.card)
        (sq_nonneg (envelope U g univ h))]
    · refine le_trans (mul_nonpos_of_nonpos_of_nonneg ?_ (sum_nonneg fun D _ => hp D))
        (sum_nonneg fun D _ => mul_nonneg (tilt_nonneg hs _ _ _) (hp D))
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) A.card) (envelope_nonneg hn U univ h)]

variable {Ω : Type} [Fintype Ω]

def mass (P : PMF Ω) (o : Ω) : ℝ := (P o).toReal

theorem mass_sum (P : PMF Ω) : ∑ o, mass P o = 1 := by
  unfold mass
  rw [← ENNReal.toReal_sum (fun o _ => P.apply_ne_top o), show (∑ o, P o) = 1 by simpa only [tsum_fintype] using P.tsum_coe]
  simp

/-- Only the sign test on databases with constant target parity is required. -/
def SignAccurate (M : DB d n → PMF Ω) (out : Ω → Scope d → Bool) (h : Scope d) :=
  ∀ (D : DB d n) (b : Bool), (∀ i, chi h (D i) = if b then 1 else -1) →
    (∑ o, if out o h = b then 0 else mass (M D) o) ≤ 1/4

def sign (b : Bool) : ℝ := if b then 1 else -1

theorem weighted_failure {M : DB d n → PMF Ω} {out : Ω → Scope d → Bool}
    {h : Scope d} (hh : h ≠ ∅) (ha : SignAccurate M out h) (b : Bool) :
    (∑ o, if out o h = b then 0 else
      ∑ D, tilt h (sign b) univ D * mass (M D) o) ≤ (Fintype.card (DB d n):ℝ)/4 := by
  have eq (o : Ω) : (if out o h = b then 0 else
      ∑ D, tilt h (sign b) univ D * mass (M D) o) = ∑ D,
        if out o h = b then 0 else tilt h (sign b) univ D * mass (M D) o := by
    by_cases e : out o h = b <;> simp [e]
  simp_rw [eq]
  rw [sum_comm]
  have hmass := tilt_mass hh (sign b) n
  rw [← hmass, sum_div]
  apply sum_le_sum
  intro D _
  have hs : |sign b| = 1 := by cases b <;> norm_num [sign]
  by_cases hall : ∀ i, chi h (D i) = if b then 1 else -1
  · have H := mul_le_mul_of_nonneg_left (ha D b hall) (tilt_nonneg hs h univ D)
    rw [mul_sum] at H
    simpa [mul_ite, div_eq_mul_inv] using H
  · push Not at hall
    obtain ⟨i,hi⟩ := hall
    have e : tilt h (sign b) univ D = 0 := by
      apply prod_eq_zero (mem_univ i)
      rcases eq_or_eq_neg_of_abs_eq (show |chi h (D i)| = |(1:ℝ)| by
        rw [chi_abs,abs_one]) with e | e <;> cases b <;> simp_all [sign]
    simp [e]

theorem sign_cost {M : DB d n → PMF Ω} {out : Ω → Scope d → Bool}
    {U : Ω → Fin T → Scope d} {g : Ω → Fin T → ℝ}
    (hf : ∀ o, Factored (fun D => mass (M D) o) (U o) (g o))
    (hg : ∀ o, ∑ i, g o i ≤ 1/2) (hn : ∀ o i, 0 ≤ g o i)
    {h : Scope d} (hh : h ≠ ∅) (ha : SignAccurate M out h) :
    (∑ o, (1-2*n*envelope (U o) (g o) univ h) * ∑ D, mass (M D) o) ≤
      (Fintype.card (DB d n):ℝ)/2 := by
  have p := add_le_add (weighted_failure hh ha true) (weighted_failure hh ha false)
  rw [← sum_add_distrib] at p
  refine le_trans (sum_le_sum fun o _ => ?_) (p.trans (by linarith))
  have H (b : Bool) := transcript_lower (fun D => ENNReal.toReal_nonneg)
    (hf o) (hg o) (hn o) h (show |sign b| = 1 by cases b <;> norm_num [sign]) univ
  cases e : out o h
  · simpa [e,mass] using H true
  · simpa [e,mass] using H false

theorem envelope_targets {H : Family d} (hh : ∅ ∉ H) (U : Fin T → Scope d)
    {g : Fin T → ℝ} (hn : ∀ i, 0 ≤ g i) {B : ℝ} (hb : ∑ i, g i ≤ B) :
    (∑ h ∈ H, envelope U g univ h) ≤ Real.exp B - 1 := by
  have h1 := sum_le_sum_of_subset_of_nonneg (subset_univ (insert ∅ H))
    (fun u _ _ => envelope_nonneg hn U univ u)
  rw [sum_insert hh, envelope_mass] at h1
  have h2 : ∏ i, (1+g i) ≤ Real.exp B := by
    refine le_trans ?_ (Real.exp_le_exp.mpr hb)
    rw [Real.exp_sum]
    exact prod_le_prod₀ (fun i _ => by linarith [hn i])
      (fun i _ => by linarith [Real.add_one_le_exp (g i)])
  linarith [envelope_empty hn U univ]

/-- Finite transcript parity obstruction with a total contrast budget. The
contrast bound g may vary with the entire path, independently of the target. -/
theorem adaptive_parity {M : DB d n → PMF Ω} {out : Ω → Scope d → Bool}
    {U : Ω → Fin T → Scope d} {g : Ω → Fin T → ℝ} {B : ℝ}
    (hf : ∀ o, Factored (fun D => mass (M D) o) (U o) (g o))
    (hg : ∀ o, ∑ i, g o i ≤ B) (hb : B ≤ 1/2) (hn : ∀ o i, 0 ≤ g o i)
    {H : Family d} (hh : ∅ ∉ H) (ha : ∀ h ∈ H, SignAccurate M out h) :
    (H.card : ℝ) ≤ 4*n*(Real.exp B - 1) := by
  have hu := sum_le_sum (s := H) fun h he =>
    sign_cost hf (fun o => (hg o).trans hb) hn (show h ≠ ∅ by rintro rfl; contradiction) (ha h he)
  rw [sum_comm, sum_const, nsmul_eq_mul] at hu
  let N := (Fintype.card (DB d n):ℝ)
  have he : ∑ o, ∑ D, mass (M D) o = N := by rw [sum_comm]; simp [mass_sum,N]
  have hl : ((H.card:ℝ)-2*n*(Real.exp B-1))*N ≤ (H.card:ℝ)*(N/2) := by
    refine le_trans ?_ hu
    rw [← he, mul_sum]
    apply sum_le_sum
    intro o _
    rw [← sum_mul, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, ← mul_sum]
    exact mul_le_mul_of_nonneg_right
      (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left
        (envelope_targets hh (U o) (hn o) (hg o)) (by positivity)))
      (sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
  have hN : 0 < N := by unfold N; positivity
  apply le_of_mul_le_mul_right _ hN
  linarith

end Walsh

section Channels

variable {Ω : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {T n : ℕ}

def SumAdj (a b : ℝ) := |a-b| = 2

def contrast (ε : ℝ) := (Real.exp ε - 1)/(Real.exp ε + 1)

theorem pure_ratio {K : ℝ → PMF Ω} {ε : ℝ}
    (h : ProbPureDP (fun x => (K x).toMeasure) SumAdj ε)
    {a b : ℝ} (hab : SumAdj a b) (o : Ω) :
    mass (K a) o ≤ Real.exp ε * mass (K b) o := by
  have he := h.2.2 a b hab {o} (measurableSet_singleton o)
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton o),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton o)] at he
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ((K b).apply_ne_top o)) he
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos ε).le, mass] using ht

theorem affine_response {K : ℝ → PMF Ω} {ε : ℝ}
    (h : ProbPureDP (fun x => (K x).toMeasure) SumAdj ε) (a : ℝ) (o : Ω) :
    ∃ c ξ : ℝ, 0 ≤ c ∧ |ξ| ≤ contrast ε ∧
      ∀ x : ℝ, |x| = 1 → mass (K (a+x)) o = c * (1+ξ*x) := by
  let p := mass (K (a+1)) o
  let q := mass (K (a+ -1)) o
  have hp : 0 ≤ p := ENNReal.toReal_nonneg
  have hq : 0 ≤ q := ENNReal.toReal_nonneg
  have h1 : p ≤ Real.exp ε * q := pure_ratio h (by unfold SumAdj; ring_nf; norm_num) _
  have h2 : q ≤ Real.exp ε * p := pure_ratio h (by unfold SumAdj; ring_nf; norm_num) _
  have he : 1 ≤ Real.exp ε := Real.one_le_exp_iff.mpr h.2.1
  by_cases hz : 0 < p+q
  · refine ⟨(p+q)/2,(p-q)/(p+q),by positivity,?_,?_⟩
    · rw [abs_div, abs_of_pos hz, contrast, div_le_div_iff₀ hz (by positivity),
        ← abs_of_pos (by positivity : 0 < Real.exp ε+1), ← abs_mul, abs_le]
      constructor <;> linarith
    · intro x hx
      rcases eq_or_eq_neg_of_abs_eq hx with rfl|rfl
      · change p = _; field_simp; ring
      · change q = _; field_simp; ring
  · refine ⟨0,0,le_rfl,by rw [abs_zero]; exact div_nonneg (by linarith) (by positivity),?_⟩
    intro x hx
    rw [zero_mul]
    rcases eq_or_eq_neg_of_abs_eq hx with rfl|rfl
    · change p = 0; linarith
    · change q = 0; linarith

def paritySum (u : Scope d) (D : DB d n) := ∑ i, chi u (D i)

theorem sum_factorization (U : Fin T → Scope d) (K : Fin T → ℝ → PMF Ω)
    (ε : Fin T → ℝ) (o : Fin T → Ω)
    (hk : ∀ t, ProbPureDP (fun a => (K t a).toMeasure) SumAdj (ε t)) :
    Factored (n := n) (fun D => ∏ t, mass (K t (paritySum (U t) D)) (o t)) U
      (fun t => contrast (ε t)) := by
  intro i a
  let r (t : Fin T) := ∑ j ∈ univ.erase i, chi (U t) (fill i a (fun _ => false) j)
  have he (t : Fin T) (x : Row d) : paritySum (U t) (fill i a x) = r t + chi (U t) x := by
    unfold paritySum
    rw [← sum_erase_add _ _ (mem_univ i)]
    congr 1
    · apply sum_congr rfl
      intro j hj
      simp [fill, Equiv.piSplitAt_symm_apply,(mem_erase.mp hj).1]
    · simp [fill, Equiv.piSplitAt_symm_apply]
  choose c ξ hc hg hv using fun t => affine_response (hk t) (r t) (o t)
  refine ⟨∏ t, c t, ξ, prod_nonneg (fun t _ => hc t), hg, fun x => ?_⟩
  rw [likelihood, ← prod_mul_distrib]
  exact prod_congr rfl fun t _ => by rw [he, hv t _ (chi_abs _ _)]

/-- Kernels and queries may be selected separately on each path. The factorization
of the transcript PMF is the chain rule for a sequential analyst. -/
theorem private_parity_queries [Fintype Ω] (M : DB d n → PMF (Fin T → Ω))
    (U : (Fin T → Ω) → Fin T → Scope d)
    (K : (Fin T → Ω) → Fin T → ℝ → PMF Ω) (ε : (Fin T → Ω) → Fin T → ℝ)
    (hk : ∀ o t, ProbPureDP (fun a => (K o t a).toMeasure) SumAdj (ε o t))
    (chain : ∀ D o, mass (M D) o =
      ∏ t, mass (K o t (paritySum (U o t) D)) (o t))
    {B : ℝ} (hB : B ≤ 1/2) (budget : ∀ o, ∑ t, contrast (ε o t) ≤ B)
    {H : Family d} (hh : ∅ ∉ H) (out : (Fin T → Ω) → Scope d → Bool)
    (ha : ∀ h ∈ H, SignAccurate M out h) : (H.card:ℝ) ≤ 4*n*(Real.exp B-1) := by
  refine adaptive_parity (U := U) (g := fun o t => contrast (ε o t)) ?_ budget hB ?_ hh ha
  · intro o
    simp_rw [chain]
    exact sum_factorization _ _ _ _ (hk o)
  · intro o t
    unfold contrast
    exact div_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (hk o t).2.1)) (by positivity)

end Channels

theorem reachable_card (Q F : Family d) (L : ℕ) :
    (reachable Q F L).card ≤ 2^F.card := by
  classical
  have hs : reachable Q F L ⊆ F.powerset.image boundary := by
    intro u hu
    obtain ⟨A,ha,_,he⟩ := (mem_filter.mp hu).2
    exact mem_image.mpr ⟨A,mem_powerset.mpr ha,he⟩
  exact (card_le_card hs).trans (card_image_le.trans (card_powerset F).le)

theorem two_good (u v : Scope d) (hu : u ≠ ∅) (hv : v ≠ ∅) (l : ℕ) :
    Good {u,v} 2 l := by
  intro A ha _
  have sub : A.card ≤ 2 := (card_le_card ha).trans card_le_two
  refine ⟨?_,fun _ => sub⟩
  by_cases e : u = v
  · subst v
    have h : A = ∅ ∨ A = {u} := by
      by_cases h : u ∈ A
      · right; exact Subset.antisymm (by simpa using ha) (singleton_subset_iff.mpr h)
      left; ext i; have hh : i ∈ A → i = u := by simpa using @ha i
      simp only [notMem_empty, iff_false]; exact fun a => h (hh a ▸ a)
    rcases h with rfl|rfl <;> simp [boundary,hu]
  have h : A = ∅ ∨ A = {u} ∨ A = {v} ∨ A = {u,v} := by
    have he (i) : i ∈ A → i = u ∨ i = v := fun hi => by simpa using ha hi
    by_cases h1 : u ∈ A <;> by_cases h2 : v ∈ A
    · exact Or.inr (Or.inr (Or.inr (Subset.antisymm ha (insert_subset_iff.mpr ⟨h1,singleton_subset_iff.mpr h2⟩))))
    · right; left; ext i; simp only [mem_singleton]; specialize he i; grind
    · right; right; left; ext i; simp only [mem_singleton]; specialize he i; grind
    · left; ext i; simp only [notMem_empty]; specialize he i; grind
  rcases h with rfl|rfl|rfl|rfl <;> simp [boundary,hu,hv,e,show v ∆ ∅ = v from symmDiff_bot _]

def layer (d k : ℕ) : Family d := powersetCard k univ

theorem layer_card (d k : ℕ) : (layer d k).card = d.choose k := by
  simp [layer]

theorem layer_nonempty_scope {k : ℕ} (hk : k ≠ 0) : ∅ ∉ layer d k := by
  simp [layer, Ne.symm hk]

/-- Squared budget corollary for short finite transcripts. The extra constraint
T b ≤ 1/4 is essential for this application of Cauchy-Schwarz. -/
theorem short_squared_budget {Ω : Type} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {T n : ℕ} (M : DB d n → PMF (Fin T → Ω))
    (U : (Fin T → Ω) → Fin T → Scope d)
    (K : (Fin T → Ω) → Fin T → ℝ → PMF Ω) (ε : (Fin T → Ω) → Fin T → ℝ)
    (hk : ∀ o t, ProbPureDP (fun a => (K o t a).toMeasure) SumAdj (ε o t))
    (chain : ∀ D o, mass (M D) o =
      ∏ t, mass (K o t (paritySum (U o t) D)) (o t))
    {b : ℝ} (hb : 0 ≤ b) (ht : T*b ≤ 1/4)
    (budget : ∀ o, ∑ t, contrast (ε o t)^2 ≤ b)
    {H : Family d} (hh : ∅ ∉ H) (out : (Fin T → Ω) → Scope d → Bool)
    (ha : ∀ h ∈ H, SignAccurate M out h) : (H.card:ℝ) ≤ 8*n*Real.sqrt (T*b) := by
  let B := Real.sqrt (T*b)
  have he : B^2 = T*b := Real.sq_sqrt (by positivity)
  have h0 : 0 ≤ B := Real.sqrt_nonneg _
  have h1 : B ≤ 1/2 := by nlinarith
  have hc (o) : ∑ t, contrast (ε o t) ≤ B := by
    have H := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin T => (1:ℝ))
      (fun t => contrast (ε o t))
    simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at H
    nlinarith [mul_le_mul_of_nonneg_left (budget o) (Nat.cast_nonneg (α := ℝ) T)]
  have he' : Real.exp B-1 ≤ 2*B := by
    have h := Real.exp_bound_div_one_sub_of_interval h0 (by linarith)
    have h' : (1:ℝ)/(1-B) ≤ 1+2*B := by rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  refine (private_parity_queries M U K ε hk chain h1 hc hh out ha).trans ?_
  change _ ≤ 8*(n:ℝ)*B
  linarith [mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg (α := ℝ) n)]

/-- Inverse Walsh transform of all the moments on one k-coordinate restriction. -/
def pattern (y : Scope d → ℝ) (x : Row d) :=
  (∑ u, chi u x * y u) / (Fintype.card (Row d):ℝ)

theorem recover_parity (y : Scope d → ℝ) (u : Scope d) :
    ∑ x, chi u x * pattern y x = y u := by
  unfold pattern
  simp_rw [← mul_div_assoc, mul_sum, ← mul_assoc, chi_mul]
  rw [← sum_div,sum_comm]
  simp_rw [← sum_mul,chi_sum,symmDiff_eq_empty]
  have h : (0:ℝ) < Fintype.card (Row d) := by positivity
  rw [sum_eq_single u,ite_eq_left rfl,mul_comm,mul_div_cancel_right₀ _ h.ne']
  · intro v _ hv
    rw [ite_eq_right (Ne.symm hv),zero_mul]
  · simp

theorem fourier_failure (y z : Scope d → ℝ) (u : Scope d)
    (h : 1/2 < |y u-z u|) :
    ∃ x, 1/(2*(2:ℝ)^d) < |pattern y x - pattern z x| := by
  apply pattern_failure (pattern y) (pattern z) (chi u) (chi_abs u)
  simp_rw [mul_sub,sum_sub_distrib,recover_parity]
  exact h

section PostClipping

theorem flip_half (F : Family d) (hf : ∅ ∉ F) :
    ∃ (x : Row d) (J : Family d), J ⊆ F ∧ F.card ≤ 2*J.card ∧ ∀ u ∈ J, chi u x = -1 := by
  have e : ∑ x : Row d, ∑ u ∈ F, chi u x = 0 := by
    rw [sum_comm]
    exact sum_eq_zero fun u hu => by rw [chi_sum,ite_eq_right (show u ≠ ∅ by rintro rfl; contradiction)]
  have he : ∃ x : Row d, ∑ u ∈ F, chi u x ≤ 0 := by
    by_contra! h
    exact (sum_pos (fun x _ => h x) univ_nonempty).ne' e
  obtain ⟨x,hx⟩ := he
  refine ⟨x,F.filter (fun u => chi u x = -1),filter_subset _ _,?_,
    fun _ hu => (mem_filter.mp hu).2⟩
  have eq (u : Scope d) : chi u x = 1 - 2*(if chi u x = -1 then (1:ℝ) else 0) := by
    rcases eq_or_eq_neg_of_abs_eq (chi_abs u x) with h|h <;> norm_num [h]
  have hsum := sum_congr (s₁ := F) rfl (fun u _ => eq u)
  rw [sum_sub_distrib, ← mul_sum, ← sum_filter] at hsum
  simp only [sum_const,nsmul_eq_mul,mul_one] at hsum
  exact_mod_cast (show (F.card:ℝ) ≤ 2*(F.filter (fun u => chi u x = -1)).card by linarith)

variable {n : ℕ}
def rows (x : Row d) (c : ℕ) : DB d n := fun i => if i.val < c then x else fun _ => false

theorem rows_update (x : Row d) {c : ℕ} (hc : c < n) :
    rows x (c+1) = Function.update (rows (n := n) x c) ⟨c,hc⟩ x := by
  funext j
  by_cases e : j = ⟨c,hc⟩
  · subst j; simp [rows]
  rw [Function.update_of_ne e]
  have ne : j.val ≠ c := fun h => e (Fin.ext h)
  simp [rows,show j.val < c+1 ↔ j.val < c by omega]

theorem rows_sum {x : Row d} {u : Scope d} (hu : chi u x = -1)
    {c : ℕ} (hc : c ≤ n) : paritySum u (rows (n := n) x c) = (n:ℝ)-2*c := by
  induction c with
  | zero => simp [rows,paritySum,chi]
  | succ c ih =>
    have h : c < n := hc
    let i : Fin n := ⟨c,h⟩
    have e : paritySum u (rows (n := n) x (c+1)) + 2 = paritySum u (rows (n := n) x c) := by
      unfold paritySum
      rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _ (fun j => chi u
        (rows (n := n) x c j)) (mem_univ i)]
      have eq : ∑ j ∈ univ.erase i, chi u (rows (n := n) x (c+1) j) =
          ∑ j ∈ univ.erase i, chi u (rows (n := n) x c j) := by
        apply sum_congr rfl
        intro j hj
        rw [rows_update x h,Function.update_of_ne (mem_erase.mp hj).1]
      rw [eq,show rows x (c+1) i = x by simp [rows,i],hu,
        show rows x c i = (fun _ => false) by simp [rows,i],
        show chi u (fun _ => false) = 1 by simp [chi]]
      ring
    rw [Nat.cast_add,Nat.cast_one]
    linarith [ih h.le]

variable {Ω : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Finite Ω]

/-- It suffices to classify signs when the empirical mean lies outside [-a,a].
The hypotheses concern only the distribution of observable signs. -/
theorem postclip_sample (hn : 0 < n) (hf : ∅ ∉ F) (hm : 0 < F.card)
    (M : DB d n → Measure Ω) {ε δ a : ℝ} (hdp : ProbApproxDP M HammingAdj ε δ)
    (he : 0 < ε) (he' : ε ≤ 1) (hd : δ ≤ 1/8) (ha : 0 < a) (ha' : a ≤ 1/4)
    (X : Scope d → Ω → ℝ) (hx : ∀ u ∈ F, ∀ o, X u o ^ 2 = X u o)
    (hi : ∀ D, ∀ u ∈ F, ∀ v ∈ F, u ≠ v →
      (∫ x, (X u x - ∫ y, X u y ∂M D) * (X v x - ∫ y, X v y ∂M D) ∂M D) = 0)
    (hpos : ∀ D, ∀ u ∈ F, a*n < paritySum u D → 3/4 ≤ ∫ o, X u o ∂M D)
    (hneg : ∀ D, ∀ u ∈ F, paritySum u D < -(a*n) → (∫ o, X u o ∂M D) ≤ 1/4) :
    Real.sqrt (F.card/2) / (8*Real.sqrt (ε^2+δ)) ≤ 2*a*n+2 := by
  obtain ⟨x,J,hj,hc,hflip⟩ := flip_half F hf
  let c := ⌊(n:ℝ)*(1-2*a)/2⌋₊
  let r := n-2*c
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have h₀ : (c:ℝ) ≤ (n:ℝ)*(1-2*a)/2 := Nat.floor_le
    (div_nonneg (mul_nonneg hn'.le (by linarith)) (by norm_num))
  have h₁ : (n:ℝ)*(1-2*a)/2 < c+1 := Nat.lt_floor_add_one _
  have h₂ : 2*c ≤ n := by exact_mod_cast
    (show 2*(c:ℝ) ≤ n by nlinarith)
  have hr : r + 2*c = n := Nat.sub_add_cancel h₂
  have hr' : (r:ℝ) + 2*c = n := by exact_mod_cast hr
  let e : Fin J.card ≃ ↥J := (Fintype.equivFinOfCardEq (Fintype.card_coe J)).symm
  let D (i : ℕ) := rows (n := n) x (c+i)
  have hadj (i : ℕ) (h : i < r) : HammingAdj (D i) (D (i+1)) := by
    have hci : c+i < n := by omega
    unfold D
    rw [← Nat.add_assoc, rows_update x hci]
    exact hammingAdj_update _ _ _
  have hJ : 0 < J.card := by omega
  have hδ := hdp.2.2.1
  refine le_trans ?_ ((postclip_path hdp he he' hd hJ (fun i => X (e i))
    (fun i => hx _ (hj (e i).property)) ?_ D r
    (fun i h => ⟨hadj i h,hammingAdj_symm (hadj i h)⟩) ?_ ?_).trans ?_)
  · apply div_le_div_of_nonneg_right _ (by positivity)
    exact Real.sqrt_le_sqrt (by rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm]; exact_mod_cast hc)
  · intro a i j hij
    exact hi a _ (hj (e i).property) _ (hj (e j).property)
      (fun heq => hij (e.injective (Subtype.ext heq)))
  · intro i
    apply hpos _ _ (hj (e i).property)
    unfold D
    rw [rows_sum (hflip _ (e i).property) (by omega : c+0 ≤ n)]
    push_cast
    nlinarith
  · intro i
    apply hneg _ _ (hj (e i).property)
    unfold D
    rw [rows_sum (hflip _ (e i).property) (by omega : c+r ≤ n)]
    push_cast
    nlinarith
  · linarith

theorem balanced_row (Q : Family d) (hq : 9 < Q.card) :
    ∃ x : Row d, let j := ((Q.filter (fun u => chi u x = -1)).card : ℝ)
                 (Q.card:ℝ)/3 ≤ j ∧ j ≤ 2*Q.card/3 := by
  let z (x : Row d) := ∑ u ∈ Q, chi u x
  let N := (Fintype.card (Row d):ℝ)
  have he (u : Scope d) (hu : u ∈ Q) :
      ∑ x : Row d, chi u x * z x = N := by
    unfold z
    simp_rw [mul_sum,chi_mul]
    rw [sum_comm]
    simp [chi_sum,hu,N]
  have h2 : ∑ x : Row d, z x ^ 2 = Q.card * N := by
    have e (x : Row d) : z x ^ 2 = ∑ u ∈ Q, chi u x * z x := by
      rw [← sum_mul, sq]
    simp_rw [e]
    rw [sum_comm, sum_congr rfl he, sum_const,nsmul_eq_mul]
  have hw : ∃ x : Row d, z x ^ 2 ≤ Q.card := by
    by_contra! h
    have H := sum_lt_sum_of_nonempty univ_nonempty (fun x _ => h x)
    rw [sum_const,card_univ,nsmul_eq_mul,h2,mul_comm] at H
    exact (lt_irrefl _ H)
  obtain ⟨x,hx⟩ := hw
  have eq (u : Scope d) : chi u x = 1 - 2*(if chi u x = -1 then (1:ℝ) else 0) := by
    rcases eq_or_eq_neg_of_abs_eq (chi_abs u x) with h|h <;> norm_num [h]
  have hs := sum_congr (s₁ := Q) rfl (fun u _ => eq u)
  rw [sum_sub_distrib, ← mul_sum, ← sum_filter] at hs
  simp only [sum_const,nsmul_eq_mul,mul_one] at hs
  have hq' : 9 < (Q.card:ℝ) := by exact_mod_cast hq
  have hsq : z x ^ 2 < ((Q.card:ℝ)/3)^2 := by nlinarith
  have hh := abs_lt_of_sq_lt_sq' hsq (by positivity)
  unfold z at hh
  exact ⟨x,by dsimp; constructor <;> linarith⟩

def ramp (a t : ℝ) := max 0 (min 1 ((t-a/2)/(a/4)))

def boostWeight (a : ℝ) (D : DB d n) (u : Scope d) :=
  Real.exp (ramp a |paritySum u D / n - 1| / 2)

def hit {m : ℕ} (J : Family d) (i : Fin m) (o : Fin m → Scope d) : ℝ :=
  if o i ∈ J then 1 else 0

theorem batch_gap {j q : ℝ} (hq : 0 < q) (hl : q/3 ≤ j) (hu : j ≤ 2*q/3) :
    2/9*(1-Real.exp (-(1/2))) ≤
      j*Real.exp (1/2)/(q-j+j*Real.exp (1/2)) - j/q := by
  let E := Real.exp (1/2)
  have he : 1 ≤ E := Real.one_le_exp_iff.mpr (by norm_num)
  have he' : 0 < E := by linarith
  have hj : 0 < j := by linarith
  have hd : 0 < q-j+j*E := by nlinarith
  have hden : q-j+j*E ≤ q*E := by nlinarith
  rw [Real.exp_neg]
  change 2/9*(1-E⁻¹) ≤ j*E/(q-j+j*E)-j/q
  have eq : j*E/(q-j+j*E)-j/q = (j*(q-j)*(E-1))/((q-j+j*E)*q) := by
    field_simp; ring
  rw [eq, le_div_iff₀ (by positivity)]
  have hx : 0 ≤ 1-E⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ he)
  calc
    _ ≤ 2/9*(1-E⁻¹)*(q*E*q) := by gcongr
    _ = (2/9*q^2)*(E-1) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)

theorem conditional_batch {m : ℕ} (hm : 0 < m) (hn : 0 < n) (hq : 9 < Q.card)
    (M : DB d n → Measure (Fin m → Scope d)) {ε δ a : ℝ}
    (hdp : ProbApproxDP M HammingAdj ε δ)
    (he : 0 < ε) (he' : ε ≤ 1) (hd : δ ≤ 1/8) (ha : 0 < a) (ha' : a ≤ 1/16)
    (hmarg : ∀ D, ∀ J ⊆ Q, ∀ i, (∫ o, hit J i o ∂M D) =
      (∑ u ∈ J, boostWeight a D u) / (∑ u ∈ Q, boostWeight a D u))
    (hind : ∀ D, ∀ J ⊆ Q, Uncorrelated (M D) (hit J)) :
    2/9*(1-Real.exp (-(1/2)))*Real.sqrt m / (4*Real.sqrt (ε^2+δ)) ≤ a*n/2+1 := by
  obtain ⟨x,hx⟩ := balanced_row Q hq
  let J := Q.filter (fun u => chi u x = -1)
  have hj : J ⊆ Q := filter_subset _ _
  let r := ⌈a*n/2⌉₊
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hr : r ≤ n := Nat.ceil_le.mpr (by nlinarith)
  have hceil : a*n/2 ≤ r := Nat.le_ceil _
  have ramp0 : ramp a 0 = 0 := by
    have e : (0-a/2)/(a/4) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    exact max_eq_left ((min_le_right _ _).trans e)
  have base (u : Scope d) : boostWeight a (rows (n := n) x 0) u = 1 := by
    simp [boostWeight,paritySum,rows,chi,div_self hn'.ne',ramp0]
  have wj (u) (hu : u ∈ J) : boostWeight a (rows (n := n) x r) u = Real.exp (1/2) := by
    unfold boostWeight
    rw [rows_sum (mem_filter.mp hu).2 hr]
    have h : a ≤ |((n:ℝ)-2*r)/n-1| := by
      apply le_trans _ (neg_le_abs _)
      rw [neg_sub,le_sub_comm,div_le_iff₀ hn']
      linarith
    have h1 : 1 ≤ (|((n:ℝ)-2*r)/n-1|-a/2)/(a/4) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    rw [ramp,min_eq_left h1,max_eq_right zero_le_one]
  have wo (u) (hu : u ∈ Q \ J) : boostWeight a (rows (n := n) x r) u = 1 := by
    have e : chi u x = 1 := (eq_or_eq_neg_of_abs_eq (chi_abs u x)).resolve_right
      (fun h => (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨(mem_sdiff.mp hu).1,h⟩))
    have ev (i : Fin n) : chi u (rows x r i) = 1 := by
      unfold rows; split; exact e; simp [chi]
    simp [boostWeight,paritySum,ev,div_self hn'.ne',ramp0]
  have q' : (0:ℝ) < Q.card := by exact_mod_cast (show 0 < Q.card by omega)
  let D (i : ℕ) := rows (n := n) x (r-i)
  have adj (i : ℕ) (hi : i < r) : HammingAdj (D (i+1)) (D i) := by
    have e : r-i = r-(i+1)+1 := by omega
    unfold D
    rw [e,rows_update x (by omega : r-(i+1) < n)]
    exact hammingAdj_update _ _ _
  have hδ := hdp.2.2.1
  refine le_trans ?_ ((private_count_path hdp he he' hd hm (hit J)
    (fun i o => by unfold hit; split <;> norm_num) (fun D => hind D J hj) D r
    (fun i hi => ⟨hammingAdj_symm (adj i hi),adj i hi⟩)
    (u := J.card*Real.exp (1/2)/(Q.card-J.card+J.card*Real.exp (1/2)))
    (v := (J.card:ℝ)/Q.card) ?_ ?_).trans (Nat.ceil_lt_add_one (by positivity)).le)
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (batch_gap q' hx.1 hx.2) (by positivity)) (by positivity)
  · intro i
    rw [hmarg _ J hj]
    change _ ≤ (∑ u ∈ J, boostWeight a (rows (n := n) x r) u) / _
    have hjw := sum_congr (s₁ := J) rfl wj
    have how := sum_congr (s₁ := Q \ J) rfl wo
    unfold D
    rw [Nat.sub_zero, ← sum_sdiff hj, hjw,how]
    simp [card_sdiff_of_subset hj,Nat.cast_sub (card_le_card hj)]
  · intro i
    rw [hmarg _ J hj]
    simp [D,base]

end PostClipping

section Rejection

variable {T m S : ℕ}

def score (a : ℝ) (μ : Scope d → ℝ) (y : Fin T → Scope d → ℝ)
    (t : Fin T) (u : Scope d) :=
  ∑ r ∈ Iio t, ramp a |y r u-μ u|

def highRank (Q : Family d) (f : Scope d → ℝ) (u : Scope d) : Prop :=
  Q.card < 8 * (Q.filter (fun v => f v ≤ f u)).card

theorem maximal_score {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/16)
    (μ : Scope d → ℝ) (hμ : ∀ u ∈ Q, |μ u| = 1) (y : Fin T → Scope d → ℝ)
    (t : Fin T) (ih : ∀ r < t, 32*(T:ℝ)*energy Q (y r) ≤ Q.card)
    (u : Scope d) (hr : highRank Q (score a μ y t) u) :
    score a μ y t u = (Iio t).card := by
  let H := Q.filter (fun v => score a μ y t v ≤ score a μ y t u)
  let z (r : Fin T) (v : Scope d) := if r < t then y r v else 0
  have he (r : Fin T) : 32*(T:ℝ)*energy Q (z r) ≤ Q.card := by
    by_cases h : r < t
    · simpa [z,h,energy] using ih r h
    · simp [z,h,energy]
  have es := sum_le_sum (s := univ) (fun r _ => he r)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum] at es
  have ht : (0:ℝ) < T := by exact_mod_cast Nat.zero_lt_of_lt t.isLt
  have hc : (Q.card:ℝ) < 8*H.card := by exact_mod_cast (show Q.card < 8*H.card from hr)
  obtain ⟨v,hv,hl⟩ := small_coordinate H Q (filter_subset _ _) z (by
    apply lt_of_mul_lt_mul_left _ ht.le
    linarith [mul_lt_mul_of_pos_left hc ht])
  obtain ⟨hQ,hvu⟩ := mem_filter.mp hv
  have e (r : Fin T) (h : r ∈ Iio t) : ramp a |y r v-μ v| = 1 := by
    have low : |y r v| < 1/2 := by simpa [z,mem_Iio.mp h] using hl r
    have hi : 1 ≤ (|y r v-μ v|-a/2)/(a/4) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [abs_sub_abs_le_abs_sub (μ v) (y r v),abs_sub_comm (μ v) (y r v),hμ v hQ]
    rw [ramp,min_eq_left hi,max_eq_right zero_le_one]
  have full : score a μ y t v = (Iio t).card := by
    rw [score,sum_congr rfl e]; simp
  refine le_antisymm ?_ (full.ge.trans hvu)
  have he' : score a μ y t u ≤ ∑ _r ∈ Iio t, (1:ℝ) :=
    sum_le_sum fun _ _ => max_le zero_le_one (min_le_left _ _)
  simpa using he'

open Classical in
/-- Pathwise rejection coupling. P contains the first m proposals. If at least S
are accepted then the first S acceptances lie in their image. The rank event
is stated using scores, allowing ties. No independence of the fits is used. -/
theorem rejection_failure (H Q : Family d) (hs : H ⊆ Q)
    (hc : Q.card < 8*H.card) {a η C : ℝ} (ha : 0 < a) (ha' : a ≤ 1/16)
    (hC : 1 ≤ C) (μ : Scope d → ℝ) (hμ : ∀ u ∈ Q, |μ u| = 1)
    (y : Fin T → Scope d → ℝ) (out : Scope d → ℝ) (hm : WithinRange y out)
    (P : Fin T → Fin m → Scope d) (coin : Fin T → Fin m → ℝ)
    (hc1 : ∀ t j, coin t j ≤ 1) (F : Fin T → Family d)
    (accept : ∀ t, S ≤ (univ.filter (fun j => coin t j ≤
      Real.exp (η*(score a μ y t (P t j) - (Iio t).card)))).card →
      F t ⊆ univ.image (P t))
    (hrank : ∀ t, S ≤ (univ.filter (fun j => highRank Q (score a μ y t) (P t j))).card)
    (good : ∀ t, Good (univ.image (P t)) L l)
    (small : ∀ t, 32*(T:ℝ)*(C*((reachable Q (univ.image (P t)) L).card+1)) ≤ Q.card)
    (rule : ∀ t, Good (F t) L l → energy Q (y t) ≤ C*((reachable Q (F t) L).card+1)) :
    ∃ u ∈ H, 1/2 < |out u - μ u| := by
  apply energy_failure H Q hs hc y out μ (fun u hu => hμ u (hs hu)) hm
  intro t
  induction t using WellFoundedLT.induction with
  | ind t ih =>
    have inc : F t ⊆ univ.image (P t) := by
      apply accept
      refine (hrank t).trans (card_le_card ?_)
      intro j hj
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rw [maximal_score ha ha' μ hμ y t ih _ (mem_filter.mp hj).2,sub_self,mul_zero,Real.exp_zero]
      exact hc1 _ _
    have hr : reachable Q (F t) L ⊆ reachable Q (univ.image (P t)) L := by
      intro u hu
      obtain ⟨h1,h2⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨h1,h2.mono inc⟩
    have hC' : 0 ≤ C := by linarith
    refine le_trans ?_ (small t)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (rule t ((good t).mono inc)).trans ?_
    gcongr

end Rejection

section SupportCounting

def vertices (A : Family d) := A.biUnion id

theorem incidence_bound {k : ℕ} (hk : ∀ u ∈ F, u.card ≤ k) :
    boundary F ⊆ vertices F ∧ 2*(vertices F).card ≤ k*F.card + (boundary F).card := by
  induction F using Finset.induction_on with
  | empty => simp [boundary,vertices]
  | @insert u A h ih =>
    obtain ⟨hb,hc⟩ := ih (fun v hv => hk _ (mem_insert_of_mem hv))
    have hu := hk u (mem_insert_self _ _)
    have hv : vertices (insert u A) = u ∪ vertices A := by simp [vertices]
    have he : boundary (insert u A) = u ∆ boundary A := fold_insert h
    rw [hv,he,card_insert_of_notMem h,mul_add,mul_one]
    refine ⟨symmDiff_subset_union.trans (union_subset_union (Subset.refl _) hb),?_⟩
    have hi := card_le_card (inter_subset_inter (Subset.refl u) hb)
    have hd : Disjoint (u \ boundary A) (boundary A \ u) := by
      exact disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp h1).2 (mem_sdiff.mp h2).1
    rw [Finset.symmDiff_def,card_union_of_disjoint hd]
    have h1 := card_sdiff_add_card_inter u (boundary A)
    have h2 := card_sdiff_add_card_inter (boundary A) u
    rw [inter_comm] at h2
    have h3 := card_union_add_card_inter u (vertices A)
    omega

/-- Count candidate subfamilies by first covering their incident vertices.
A boundary of size r or less needs at most floor((ks+r)/2) vertices. -/
def coverSize (d k s r : ℕ) := min d ((k*s+r)/2)

def candidates (d k s r : ℕ) : Finset (Family d) :=
  (layer d (coverSize d k s r)).biUnion fun V => powersetCard s (powersetCard k V)

theorem candidate_count (d k s r : ℕ) : (candidates d k s r).card ≤
    d.choose (coverSize d k s r) * ((coverSize d k s r).choose k).choose s := by
  unfold candidates
  rw [← layer_card d (coverSize d k s r)]
  apply card_biUnion_le_card_mul
  intro V hV
  rw [card_powersetCard,card_powersetCard,(mem_powersetCard.mp hV).2]

theorem candidate_mem {k s r : ℕ} (hf : F ⊆ layer d k) (hc : F.card = s)
    (hr : (boundary F).card ≤ r) : F ∈ candidates d k s r := by
  have he (u) (hu : u ∈ F) := (mem_powersetCard.mp (hf hu)).2
  have h := (incidence_bound (fun u hu => (he u hu).le)).2
  rw [hc] at h
  have hv : (vertices F).card ≤ coverSize d k s r :=
    le_min (by simpa using card_le_univ (vertices F)) (by omega)
  obtain ⟨V,hV,hU,hs⟩ := exists_subsuperset_card_eq (subset_univ (vertices F)) hv
    (by simp [coverSize])
  refine mem_biUnion.mpr ⟨V,mem_powersetCard.mpr ⟨hU,hs⟩,mem_powersetCard.mpr ⟨?_,hc⟩⟩
  intro u hu
  exact mem_powersetCard.mpr ⟨fun i hi => hV (mem_biUnion.mpr ⟨u,hu,hi⟩),he u hu⟩

def supersets (Q A : Family d) (m : ℕ) :=
  (powersetCard (m-A.card) (Q \ A)).image (fun B => A ∪ B)

theorem supersets_mem {A : Family d} (hf : F ⊆ Q) (ha : A ⊆ F) :
    F ∈ supersets Q A F.card := by
  refine mem_image.mpr ⟨F \ A,mem_powersetCard.mpr ⟨?_,card_sdiff_of_subset ha⟩,?_⟩
  · exact sdiff_subset_sdiff hf (Subset.refl _)
  · exact union_sdiff_of_subset ha

def radius (s L l : ℕ) := if s ≤ L then 0 else 2*l

def covers (d k m s L l : ℕ) :=
  (candidates d k s (radius s L l)).biUnion fun A => supersets (layer d k) A m

def coverBound (d k m s L l : ℕ) :=
  let t := coverSize d k s (radius s L l)
  d.choose t * (t.choose k).choose s * (d.choose k - s).choose (m-s)

theorem covers_count (d k m s L l : ℕ) : (covers d k m s L l).card ≤ coverBound d k m s L l := by
  refine le_trans ?_ (Nat.mul_le_mul_right ((d.choose k - s).choose (m-s))
    (candidate_count d k s (radius s L l)))
  apply card_biUnion_le_card_mul
  intro A hA
  obtain ⟨V,hV,h⟩ := mem_biUnion.mp hA
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp h
  have sub : A ⊆ layer d k := fun u hu =>
    mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp (hs hu)).2⟩
  refine card_image_le.trans ?_
  rw [card_powersetCard,card_sdiff_of_subset sub,layer_card,hc]

open Classical in
theorem bad_support_count (d k m L l : ℕ) :
    ((powersetCard m (layer d k)).filter (fun F => ¬ Good F L l)).card ≤
      ∑ s ∈ Icc 1 (2*L), coverBound d k m s L l := by
  refine le_trans (b := ((Icc 1 (2*L)).biUnion fun s => covers d k m s L l).card)
    (card_le_card ?_) (card_biUnion_le.trans (sum_le_sum fun s _ => covers_count d k m s L l))
  intro F hF
  obtain ⟨hF,hbad⟩ := mem_filter.mp hF
  obtain ⟨hf,hc⟩ := mem_powersetCard.mp hF
  unfold Good at hbad
  push Not at hbad
  obtain ⟨A,ha,hs,h⟩ := hbad
  have hb : 1 ≤ A.card ∧ (boundary A).card ≤ radius A.card L l := by
    by_cases hn : A = ∅
    · subst A; simp at h
    have hp := card_pos.mpr (ne_empty_iff_nonempty.mp hn)
    refine ⟨hp,?_⟩
    unfold radius
    split <;> by_cases he : boundary A = ∅ <;> simp_all; omega
  refine mem_biUnion.mpr ⟨A.card,mem_Icc.mpr ⟨hb.1,hs⟩,mem_biUnion.mpr
    ⟨A,candidate_mem (ha.trans hf) rfl hb.2,?_⟩⟩
  rw [← hc]; exact supersets_mem hf ha

theorem exists_good_support (d k m L l : ℕ)
    (h : (∑ s ∈ Icc 1 (2*L), coverBound d k m s L l) < (d.choose k).choose m) :
    ∃ F : Family d, F ⊆ layer d k ∧ F.card = m ∧ Good F L l := by
  classical
  by_contra! hbad
  have e : (powersetCard m (layer d k)).filter (fun F => ¬ Good F L l) =
      powersetCard m (layer d k) := by
    apply filter_true_of_mem
    intro F hF
    exact hbad F (mem_powersetCard.mp hF).1 (mem_powersetCard.mp hF).2
  have hh := bad_support_count d k m L l
  rw [e,card_powersetCard,layer_card] at hh
  exact h.not_ge hh

section OrderedProposals

variable {m k r s : ℕ}

def draws (Q : Family d) (m : ℕ) := Fintype.piFinset (fun _ : Fin m => Q)

theorem draws_card (Q : Family d) (m : ℕ) : (draws Q m).card = Q.card^m := by
  simp [draws]

def restricted (Q : Family d) (V : Scope d) := Q.filter (· ⊆ V)

def localCount (Q : Family d) (t : ℕ) :=
  (layer d t).sup fun V => (restricted Q V).card

theorem layer_local_count (d k t : ℕ) : localCount (layer d k) t ≤ t.choose k := by
  apply Finset.sup_le
  intro V hV
  have he : restricted (layer d k) V = powersetCard k V := by
    ext u
    simp [restricted,layer,and_comm]
  rw [he,card_powersetCard,(mem_powersetCard.mp hV).2]

def confined (Q : Family d) (I : Finset (Fin m)) (V : Scope d) :=
  Fintype.piFinset (fun i => if i ∈ I then restricted Q V else Q)

theorem confined_card (Q : Family d) (I : Finset (Fin m)) (V : Scope d) :
    (confined Q I V).card = (restricted Q V).card^I.card * Q.card^(m-I.card) := by
  rw [confined,Fintype.card_piFinset,← prod_sdiff (subset_univ I)]
  have he (i : Fin m) (hi : i ∈ univ \ I) :
      (if i ∈ I then restricted Q V else Q).card = Q.card := by
    rw [ite_eq_right (mem_sdiff.mp hi).2]
  have hi (i : Fin m) (h : i ∈ I) :
      (if i ∈ I then restricted Q V else Q).card = (restricted Q V).card := by
    rw [ite_eq_left h]
  rw [prod_congr rfl he,prod_congr rfl hi,prod_const,prod_const,card_sdiff_of_subset
    (subset_univ _),card_univ,Fintype.card_fin,mul_comm]

def rare (P : Fin m → Scope d) (s r : ℕ) :=
  (powersetCard s (univ.image P)).filter fun A => (boundary A).card ≤ r

def momentCount (Q : Family d) (k m s r : ℕ) :=
  let t := coverSize d k s r
  m.choose s * (d.choose t * (localCount Q t ^ s * Q.card ^ (m-s)))

theorem choose_positions {P : Fin m → Scope d} {A : Family d} (ha : A ⊆ univ.image P) :
    ∃ I : Finset (Fin m), I.card = A.card ∧ I.image P = A := by
  classical
  have he (u : ↥A) : ∃ i, P i = u.val := by
    obtain ⟨i,_,hi⟩ := mem_image.mp (ha u.property)
    exact ⟨i,hi⟩
  choose f hf using he
  have hinj : Function.Injective f := by
    intro u v e
    exact Subtype.ext ((hf u).symm.trans ((congrArg P e).trans (hf v)))
  refine ⟨univ.image f,by rw [card_image_of_injective _ hinj,card_univ,Fintype.card_coe],?_⟩
  rw [image_image]
  ext u
  simp only [mem_image,mem_univ,true_and,Function.comp_apply,hf]
  exact ⟨fun ⟨a,h⟩ => h ▸ a.property,fun h => ⟨⟨u,h⟩,rfl⟩⟩

theorem rare_cover (hk : ∀ u ∈ Q, u.card ≤ k) {P : Fin m → Scope d}
    (hp : P ∈ draws Q m) (s r : ℕ) :
    (rare P s r).card ≤ ∑ I ∈ powersetCard s (univ : Finset (Fin m)),
      ∑ V ∈ layer d (coverSize d k s r), if P ∈ confined Q I V then 1 else 0 := by
  let W := (powersetCard s (univ : Finset (Fin m))).filter fun I =>
    ∃ V ∈ layer d (coverSize d k s r), P ∈ confined Q I V
  have hsub : rare P s r ⊆ W.image (fun I => I.image P) := by
    intro A hA
    obtain ⟨hA,hb⟩ := mem_filter.mp hA
    obtain ⟨ha,hc⟩ := mem_powersetCard.mp hA
    obtain ⟨I,hi,he⟩ := choose_positions ha
    have hq : A ⊆ Q := ha.trans (image_subset_iff.mpr fun i _ => Fintype.mem_piFinset.mp hp i)
    have hv := (incidence_bound (fun u hu => hk u (hq hu))).2
    rw [hc] at hv
    have hl : (vertices A).card ≤ coverSize d k s r :=
      le_min (by simpa using card_le_univ (vertices A)) (by omega)
    obtain ⟨V,hV,hU,hs⟩ := exists_subsuperset_card_eq (subset_univ (vertices A)) hl
      (by simp [coverSize])
    refine mem_image.mpr ⟨I,mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨subset_univ _,hi.trans hc⟩,V,mem_powersetCard.mpr ⟨hU,hs⟩,?_⟩,he⟩
    apply Fintype.mem_piFinset.mpr
    intro i
    have hpi := Fintype.mem_piFinset.mp hp i
    split
    · rename_i h
      have hm : P i ∈ A := he ▸ mem_image_of_mem P h
      exact mem_filter.mpr ⟨hpi,fun _ hj => hV (mem_biUnion.mpr ⟨_,hm,hj⟩)⟩
    · exact hpi
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  rw [← sum_const_nat (s := W) (m := 1) (f := fun _ => 1) (fun _ _ => rfl) |>.trans
    (Nat.mul_one _)]
  unfold W
  rw [sum_filter]
  apply sum_le_sum
  intro I _
  split
  · rename_i h
    obtain ⟨V,hV,hp'⟩ := h
    refine le_trans ?_ (single_le_sum (f := fun V => if P ∈ confined Q I V then 1 else 0)
      (fun _ _ => Nat.zero_le _) hV)
    simp [hp']
  · exact Nat.zero_le _

/-- An unnormalized first moment for iid uniform draws with replacement.
Divide by (draws Q m).card to obtain the expectation. -/
theorem ordered_moment (hk : ∀ u ∈ Q, u.card ≤ k) (m s r : ℕ) :
    ∑ P ∈ draws Q m, (rare P s r).card ≤ momentCount Q k m s r := by
  let t := coverSize d k s r
  refine le_trans (sum_le_sum (fun P hp => rare_cover hk hp s r)) ?_
  rw [sum_comm]
  change _ ≤ m.choose s * (d.choose t * (localCount Q t ^ s * Q.card ^ (m-s)))
  have cmul {α : Type} (A : Finset α) (c : ℕ) : A.card * c = ∑ _ ∈ A, c := by simp
  rw [← show (powersetCard s (univ : Finset (Fin m))).card = m.choose s by simp, cmul]
  apply sum_le_sum
  intro I hI
  rw [sum_comm, ← layer_card d t, cmul]
  apply sum_le_sum
  intro V hV
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have hc : ((draws Q m).filter (· ∈ confined Q I V)) ⊆ confined Q I V :=
    fun _ h => (mem_filter.mp h).2
  refine (card_le_card hc).trans ?_
  rw [confined_card,(mem_powersetCard.mp hI).2]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Finset.le_sup
    (f := fun v => (restricted Q v).card) hV) _)

open Classical in
theorem ordered_bad_count (hk : ∀ u ∈ Q, u.card ≤ k) (m L l : ℕ) :
    ((draws Q m).filter fun P => ¬ Good (univ.image P) L l).card ≤
    ∑ s ∈ Icc 1 (2*L), momentCount Q k m s (radius s L l) := by
  refine le_trans ?_ (sum_le_sum (s := Icc 1 (2*L))
    (fun s _ => ordered_moment hk m s (radius s L l)))
  rw [sum_comm]
  let B := (draws Q m).filter fun P => ¬ Good (univ.image P) L l
  have eq : B.card = ∑ _ ∈ B, (1:ℕ) := by simp
  rw [show ((draws Q m).filter fun P => ¬ Good (univ.image P) L l).card = _ from eq]
  unfold B
  rw [sum_filter]
  apply sum_le_sum
  intro P _
  split
  · rename_i hbad
    unfold Good at hbad
    push Not at hbad
    obtain ⟨A,ha,hs,h⟩ := hbad
    have hb : 1 ≤ A.card ∧ (boundary A).card ≤ radius A.card L l := by
      by_cases hn : A = ∅
      · subst A; simp at h
      have hp := card_pos.mpr (ne_empty_iff_nonempty.mp hn)
      refine ⟨hp,?_⟩
      unfold radius
      split <;> by_cases he : boundary A = ∅ <;> simp_all; omega
    refine le_trans ?_ (single_le_sum (f := fun s => (rare P s (radius s L l)).card)
      (fun _ _ => Nat.zero_le _) (mem_Icc.mpr ⟨hb.1,hs⟩))
    exact card_pos.mpr ⟨A,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨ha,rfl⟩,hb.2⟩⟩
  · exact Nat.zero_le _

theorem ordered_reach_count (hk : ∀ u ∈ Q, u.card ≤ k) (he : ∅ ∉ Q) (m L : ℕ) :
    ∑ P ∈ draws Q m, (reachable Q (univ.image P) L).card ≤
    ∑ s ∈ Icc 1 L, momentCount Q k m s k := by
  classical
  refine le_trans ?_ (sum_le_sum (s := Icc 1 L) (fun s _ => ordered_moment hk m s k))
  rw [sum_comm]
  apply sum_le_sum
  intro P _
  refine le_trans (b := ((Icc 1 L).biUnion fun s => (rare P s k).image boundary).card)
    (card_le_card ?_) (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le))
  intro u hu
  obtain ⟨hu,A,ha,hc,rfl⟩ := mem_filter.mp hu
  have hn : A ≠ ∅ := by rintro rfl; apply he; simpa [boundary] using hu
  exact mem_biUnion.mpr ⟨A.card,mem_Icc.mpr ⟨card_pos.mpr (ne_empty_iff_nonempty.mp hn),hc⟩,
    mem_image.mpr ⟨A,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨ha,rfl⟩,hk _ hu⟩,rfl⟩⟩

end OrderedProposals

end SupportCounting

section Exponents

/-- Count by images of words of length k. A nonempty scope can be padded by
repeating one of its members. -/
theorem local_pow {k : ℕ} (hk : ∀ u ∈ Q, u.card ≤ k) (he : ∅ ∉ Q) (t : ℕ) :
    localCount Q t ≤ t^k := by
  classical
  apply Finset.sup_le
  intro V hV
  let W := Fintype.piFinset (fun _ : Fin k => V)
  have hc : W.card = t^k := by simp [W,(mem_powersetCard.mp hV).2]
  rw [← hc]
  refine le_trans (b := (W.image (fun f => univ.image f)).card) (card_le_card ?_) card_image_le
  intro u hu
  obtain ⟨hu,hs⟩ := mem_filter.mp hu
  have hn : u ≠ ∅ := by rintro rfl; contradiction
  obtain ⟨a,ha⟩ := ne_empty_iff_nonempty.mp hn
  let : Nonempty ↥u := ⟨⟨a,ha⟩⟩
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥u ≤ Fintype.card (Fin k) by simpa using hk u hu)
  let f (i : Fin k) := (Function.invFun e i).val
  refine mem_image.mpr ⟨f,Fintype.mem_piFinset.mpr (fun i => hs (Function.invFun e i).property),?_⟩
  ext i
  constructor
  · intro h
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact (Function.invFun e j).property
  · intro h
    exact mem_image.mpr ⟨e ⟨i,h⟩,mem_univ _,by simp [f,Function.leftInverse_invFun e.injective _]⟩

theorem layer_lower {k : ℕ} (hk : k ≤ d) : d^k ≤ d.choose k * k^k := by
  let boxes (V : Scope d) := Fintype.piFinset (fun _ : Fin k => V)
  have h : (univ : Finset (Fin k → Fin d)) ⊆ (layer d k).biUnion boxes := by
    intro f _
    obtain ⟨V,hV,hU,hc⟩ := exists_subsuperset_card_eq (subset_univ (univ.image f))
      (card_image_le.trans (by simp : (univ : Finset (Fin k)).card ≤ k)) (by simpa using hk)
    exact mem_biUnion.mpr ⟨V,mem_powersetCard.mpr ⟨hU,hc⟩,Fintype.mem_piFinset.mpr
      fun i => hV (mem_image_of_mem f (mem_univ _))⟩
  have he : ((layer d k).biUnion boxes).card ≤ (layer d k).card * k^k :=
    card_biUnion_le_card_mul _ _ _ (fun V hV => by simp [boxes,(mem_powersetCard.mp hV).2])
  simpa [layer_card] using (card_le_card h).trans he

theorem choose_scaled (s m : ℕ) : m.choose s * s^s ≤ (3*m)^s := by
  rcases s.eq_zero_or_pos with rfl|hs
  · simp
  by_cases h : s ≤ m
  · have e := Real.sum_choose_le_exp_pow h
    have e' := (single_le_sum (f := fun i => (m.choose i:ℝ))
      (fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_self s))).trans e
    have hs' : (0:ℝ) < s := by exact_mod_cast hs
    have h3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have g : (m.choose s:ℝ) * (s:ℝ)^s ≤ (3*(m:ℝ))^s := by
      refine (mul_le_mul_of_nonneg_right e' (by positivity : 0 ≤ (s:ℝ)^s)).trans ?_
      rw [← mul_pow,show Real.exp 1 / s * m * s = Real.exp 1 * m by field_simp]
      gcongr
    exact_mod_cast g
  · rw [Nat.choose_eq_zero_of_lt (by omega),zero_mul]; exact Nat.zero_le _

theorem cover_power {K t r : ℕ} (hd : 1 ≤ d) (ht : t ≤ d) (hu : t ≤ K)
    (hr : 2*t ≤ K+r) :
    (d.choose t * t^K)^2 ≤ (3^K)^2 * (d^(K+r) * K^K) := by
  have h1 : d.choose t * t^K ≤ 3^K * (d^t * t^(K-t)) := by
    calc
      _ = (d.choose t * t^t) * t^(K-t) := by rw [mul_assoc, ← pow_add,Nat.add_sub_of_le hu]
      _ ≤ (3*d)^t * t^(K-t) := Nat.mul_le_mul_right _ (choose_scaled t d)
      _ ≤ _ := by rw [mul_pow,mul_assoc]; gcongr
  have h2 : (d^t*t^(K-t))^2 ≤ d^(K+r)*K^K := by
    rw [mul_pow,← pow_mul,← pow_mul]
    by_cases h : 2*t ≤ K
    · have hsmall : t^((K-t)*2) ≤ d^(K-2*t)*K^K := by
        rw [show (K-t)*2 = K-2*t+K by omega,pow_add]; gcongr
      calc
        _ ≤ d^(t*2) * (d^(K-2*t)*K^K) := Nat.mul_le_mul_left _ hsmall
        _ = d^K * K^K := by rw [← mul_assoc, ← pow_add,show t*2+(K-2*t) = K by omega]
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hd (by omega))
    · have hd : 1 ≤ d := by omega
      have hk : 1 ≤ K := by omega
      exact Nat.mul_le_mul (Nat.pow_le_pow_right hd (by omega))
        ((Nat.pow_le_pow_left hu _).trans (Nat.pow_le_pow_right hk (by omega)))
  exact (Nat.pow_le_pow_left h1 2).trans (by rw [mul_pow]; exact Nat.mul_le_mul_left _ h2)

/-- Squared denominator-cleared moment estimate. K = ks. Dividing by
q^(2m) s^(2s) d^K yields the factor d^r times
(9 m² 9^k k^(3k) s^(k-2) / d^k)^s. -/
theorem moment_exponents {k s m r : ℕ} (hd : 1 ≤ d) (hk : k ≤ d)
    (hu : ∀ u ∈ Q, u.card ≤ k) (he : ∅ ∉ Q) (hl : layer d k ⊆ Q)
    (hs : s ≤ m) (hr : r ≤ k*s) :
    (momentCount Q k m s r * s^s)^2 * d^(k*s) ≤
      (Q.card^m)^2 * d^r * ((3*m)^s * 3^(k*s) * k^(k*s))^2 * (k*s)^(k*s) := by
  let K := k*s
  let t := coverSize d k s r
  have ht : t ≤ d := min_le_left _ _
  have ht' : 2*t ≤ K+r := by unfold t coverSize K; omega
  have ht'' : t ≤ K := by unfold K at *; omega
  have q : d^K ≤ Q.card^s*k^K := by
    have e : d^k ≤ Q.card*k^k :=
      (layer_lower hk).trans (Nat.mul_le_mul_right _ (by rw [← layer_card]; exact card_le_card hl))
    simpa only [K,pow_mul,mul_pow] using Nat.pow_le_pow_left e s
  have h1 : momentCount Q k m s r * s^s ≤ (3*m)^s * (d.choose t * t^K) * Q.card^(m-s) := by
    have h2 : localCount Q t ^ s ≤ t^K := by
      rw [show K = k*s from rfl,pow_mul]; exact Nat.pow_le_pow_left (local_pow hu he _) _
    calc
      _ = (m.choose s*s^s) * (d.choose t * localCount Q t ^ s) * Q.card^(m-s) := by
        unfold momentCount; dsimp only [t]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul (choose_scaled s m) (Nat.mul_le_mul_left _ h2))
  have h3 := cover_power hd ht ht'' ht'
  change _ ≤ (Q.card^m)^2 * d^r * ((3*m)^s * 3^K * k^K)^2 * K^K
  calc
    _ ≤ ((3*m)^s * (d.choose t * t^K) * Q.card^(m-s))^2 * d^K :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h1 _)
    _ = ((3*m)^s * Q.card^(m-s))^2 * (d.choose t * t^K)^2 * d^K := by ring
    _ ≤ ((3*m)^s * Q.card^(m-s))^2 * ((3^K)^2 * (d^(K+r)*K^K)) * d^K :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h3)
    _ = ((3*m)^s * Q.card^(m-s) * 3^K)^2 * d^r * K^K * (d^K)^2 := by rw [pow_add]; ring
    _ ≤ ((3*m)^s * Q.card^(m-s) * 3^K)^2 * d^r * K^K * (Q.card^s*k^K)^2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left q 2)
    _ = _ := by
      rw [show Q.card^m = Q.card^(m-s)*Q.card^s by rw [← pow_add,Nat.sub_add_cancel hs]]
      ring

theorem moment_scaled {k s m r : ℕ} (hd : 1 ≤ d) (hk : k ≤ d) (hk' : 2 ≤ k)
    (hu : ∀ u ∈ Q, u.card ≤ k) (he : ∅ ∉ Q) (hl : layer d k ⊆ Q)
    (hs : s ≤ m) (hs' : 0 < s) (hr : r ≤ k*s) :
    (momentCount Q k m s r)^2 * (d^k)^s ≤
      (Q.card^m)^2 * d^r * (9*9^k*k^(3*k)*m^2*s^(k-2))^s := by
  have H := moment_exponents hd hk hu he hl hs hr
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (s^s)^2 by positivity)
  have e : (s^(k-2))^s * (s^s)^2 = (s^k)^s := by
    rw [← pow_mul,← pow_mul,← pow_add,← pow_mul]
    congr 1
    nlinarith [congrArg (· * s) (Nat.sub_add_cancel hk')]
  calc
    _ = (momentCount Q k m s r * s^s)^2 * d^(k*s) := by rw [pow_mul d]; ring
    _ ≤ _ := H
    _ = _ := by
      rw [mul_pow (9*9^k*k^(3*k)*m^2),mul_assoc, mul_assoc]
      simp only [mul_assoc]
      rw [e]
      rw [show (9:ℕ) = 3^2 by decide]
      simp only [mul_pow,pow_mul]
      simp only [← pow_mul]
      ring

/-- Finite geometric decay under an explicit integer budget, with k/2 in d
and k/2 - 1 in the logarithmic cutoff L after taking square roots. -/
theorem geometric_moment {k s m r : ℕ} (hd : 1 ≤ d) (hk : k ≤ d) (hk' : 2 ≤ k)
    (hu : ∀ u ∈ Q, u.card ≤ k) (he : ∅ ∉ Q) (hl : layer d k ⊆ Q)
    (hs : s ≤ m) (hs' : 0 < s) (hr : r ≤ k*s) (hsL : s ≤ 2*L)
    (budget : 16*(9*9^k*k^(3*k)*m^2*(2*L)^(k-2)) ≤ d^k) :
    (4^s * momentCount Q k m s r)^2 ≤ (Q.card^m)^2 * d^r := by
  have h := moment_scaled hd hk hk' hu he hl hs hs' hr
  have b : 16*(9*9^k*k^(3*k)*m^2*s^(k-2)) ≤ d^k := by
    refine le_trans ?_ budget; gcongr
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (d^k)^s by positivity)
  calc
    _ = ((momentCount Q k m s r)^2 * (d^k)^s) * 16^s := by
      rw [mul_pow,← pow_mul,mul_comm s 2,pow_mul]; norm_num; ring
    _ ≤ _ := Nat.mul_le_mul_right _ h
    _ = (Q.card^m)^2 * d^r * (16*(9*9^k*k^(3*k)*m^2*s^(k-2)))^s := by
      rw [mul_pow 16]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b s)

theorem normalized_moment {k s m r : ℕ} (hd : 1 ≤ d) (hk : k ≤ d) (hk' : 2 ≤ k)
    (hu : ∀ u ∈ Q, u.card ≤ k) (he : ∅ ∉ Q) (hl : layer d k ⊆ Q)
    (hs : s ≤ m) (hs' : 0 < s) (hr : r ≤ k*s) (hsL : s ≤ 2*L)
    (budget : 16*(9*9^k*k^(3*k)*m^2*(2*L)^(k-2)) ≤ d^k) :
    (momentCount Q k m s r : ℝ)/(Q.card:ℝ)^m ≤ Real.sqrt ((d:ℝ)^r) / 4^s := by
  have hq : 0 < Q.card := lt_of_lt_of_le
    (by rw [layer_card]; exact Nat.choose_pos hk : 0 < (layer d k).card) (card_le_card hl)
  have hh : ((4:ℝ)^s * momentCount Q k m s r)^2 ≤ ((Q.card:ℝ)^m)^2 * (d:ℝ)^r := by
    exact_mod_cast geometric_moment hd hk hk' hu he hl hs hs' hr hsL budget
  rw [div_le_div_iff₀ (by positivity) (by positivity), mul_comm _ ((4:ℝ)^s)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow (Real.sqrt _),Real.sq_sqrt (by positivity), mul_comm ((d:ℝ)^r)]
  exact hh

theorem reach_expectation {k m : ℕ} (hd : 1 ≤ d) (hk : k ≤ d) (hk' : 2 ≤ k)
    (hu : ∀ u ∈ Q, u.card ≤ k) (he : ∅ ∉ Q) (hl : layer d k ⊆ Q)
    (hm : L ≤ m) (budget : 16*(9*9^k*k^(3*k)*m^2*(2*L)^(k-2)) ≤ d^k) :
    (∑ P ∈ draws Q m, ((reachable Q (univ.image P) L).card:ℝ)) / (Q.card:ℝ)^m ≤
      Real.sqrt ((d:ℝ)^k)/3 := by
  let R := Real.sqrt ((d:ℝ)^k)
  have h (s) (hs : s ∈ Icc 1 L) :
      (momentCount Q k m s k : ℝ)/(Q.card:ℝ)^m ≤
        (R/4^(s-1) - R/4^s)/3 := by
    obtain ⟨hs1,hsl⟩ := mem_Icc.mp hs
    have e : k ≤ k*s := Nat.le_mul_of_pos_right _ hs1
    refine (normalized_moment hd hk hk' hu he hl (hsl.trans hm) hs1 e (by omega) budget).trans ?_
    change R/4^s ≤ _
    have eq : (4:ℝ)^s = 4^(s-1)*4 := by rw [← pow_succ,Nat.sub_add_cancel hs1]
    rw [eq]; field_simp; linarith
  have H := sum_le_sum (s := Icc 1 L) h
  rw [← sum_div, ← sum_div] at H
  have eq : (∑ s ∈ Icc 1 L, (R/4^(s-1) - R/4^s)) = R-R/4^L := by
    rw [show Icc 1 L = (range L).image Nat.succ by
      ext s; simp only [mem_Icc,mem_image,mem_range]; constructor
      · intro h; exact ⟨s-1,by omega,by omega⟩
      · rintro ⟨i,hi,rfl⟩; omega,
      sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
    simpa using sum_range_sub' (fun s => R/4^s) L
  rw [eq] at H
  refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity : 0 ≤ (Q.card:ℝ)^m))
    (H.trans (div_le_div_of_nonneg_right (sub_le_self _ (by unfold R; positivity)) (by norm_num)))
  exact_mod_cast ordered_reach_count hu he m L

theorem calibrated_sample {m S : ℕ} {n a ε t : ℝ} (hs : m < 4*S)
    (ha : 0 < a) (he : 0 < ε) (ht : 0 < t)
    (cal : 32*Real.sqrt S*t/(ε*a) ≤ n) : 16*Real.sqrt m*t/(ε*a) < n := by
  have hm : (m:ℝ) < 4*S := by exact_mod_cast hs
  have h : Real.sqrt m < 2 * Real.sqrt S := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) m),
      Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) S),Real.sqrt_nonneg (S:ℝ)]
  apply lt_of_lt_of_le _ cal
  rw [div_lt_div_iff_of_pos_right (by positivity)]
  linarith [mul_lt_mul_of_pos_right h ht]

end Exponents

section Probability

open Classical

variable {Ω : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Finite Ω]
variable {m T k S : ℕ}

def trouble (L l : ℕ) (Q : Family d) (C : ℝ) (T : ℕ) (P : Fin m → Scope d) :=
  (if Good (univ.image P) L l then (0:ℝ) else 1) +
    32*T*(C*((reachable Q (univ.image P) L).card + 1))/Q.card

def roundBound (Q : Family d) (k m L l T : ℕ) (C : ℝ) : ℝ :=
  ((∑ s ∈ Icc 1 (2*L), momentCount Q k m s (radius s L l) : ℕ) : ℝ) / (Q.card:ℝ)^m +
  32*T*(C*(((∑ s ∈ Icc 1 L, momentCount Q k m s k : ℕ) : ℝ)/(Q.card:ℝ)^m+1))/Q.card

/-- Uniform ordered proposals. The identity only specifies their marginal law
within each round. It imposes no independence between rounds. -/
def UniformDraws (p : Measure Ω) (Q : Family d) (P : Ω → Fin m → Scope d) :=
  ∀ f : (Fin m → Scope d) → ℝ,
    (∫ x, f (P x) ∂p) = (∑ z ∈ draws Q m, f z)/(Q.card:ℝ)^m

theorem mean_trouble (p : Measure Ω) [IsProbabilityMeasure p] (P : Ω → Fin m → Scope d)
    (hu : UniformDraws p Q P) (hk : ∀ u ∈ Q, u.card ≤ k) (he : ∅ ∉ Q)
    (T L l : ℕ) {C : ℝ} (hc : 1 ≤ C) :
    (∫ x, trouble L l Q C T (P x) ∂p) ≤ roundBound Q k m L l T C := by
  let f (z : Fin m → Scope d) : ℝ := if Good (univ.image z) L l then 0 else 1
  let g (z : Fin m → Scope d) : ℝ := (reachable Q (univ.image z) L).card
  have hf : ∑ z ∈ draws Q m, f z =
      (((draws Q m).filter fun z => ¬ Good (univ.image z) L l).card:ℝ) := by
    have e (z) : f z = if ¬ Good (univ.image z) L l then 1 else 0 := by simp [f]
    simp_rw [e, ← sum_filter]
    simp
  change (∫ x, f (P x) + 32*T*(C*(g (P x)+1))/Q.card ∂p) ≤ _
  rw [integral_add Integrable.of_finite Integrable.of_finite,hu f,hf,
    integral_div (Q.card:ℝ), integral_const_mul, integral_const_mul,
    integral_add Integrable.of_finite Integrable.of_finite,hu g]
  simp only [integral_const,probReal_univ,one_smul,roundBound]
  have hc' : 0 ≤ C := by linarith
  apply add_le_add
  · exact div_le_div_of_nonneg_right (by exact_mod_cast ordered_bad_count hk m L l) (by positivity)
  · have hg : (∑ z ∈ draws Q m, g z) ≤
        ((∑ s ∈ Icc 1 L, momentCount Q k m s k : ℕ) : ℝ) := by
      unfold g; exact_mod_cast ordered_reach_count hk he m L
    gcongr

def penalty (X : Fin m → Ω → ℝ) (x : Ω) :=
  16*(count X x - (m:ℝ)/2)^2/(m:ℝ)^2

theorem mean_penalty (p : Measure Ω) [IsProbabilityMeasure p] (hm : 0 < m)
    (X : Fin m → Ω → ℝ) (hx : ∀ i x, X i x^2 = X i x) (hi : Uncorrelated p X)
    (hfair : ∀ i, (∫ x, X i x ∂p) = 1/2) :
    (∫ x, penalty X x ∂p) ≤ 4/(m:ℝ) := by
  have h := count_variance p X hi hx
  have e : (∫ x, count X x ∂p) = (m:ℝ)/2 := by
    unfold count
    rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
    simp [hfair,div_eq_mul_inv]
  rw [e, div_pow, Real.sq_sqrt (by positivity)] at h
  unfold penalty
  rw [integral_div ((m:ℝ)^2), integral_const_mul, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) m)]

/-- Finite success bound for the rejection implementation. X records whether
the proposal key belongs to the lower half. Such keys have high score rank.
The only distributional inputs are uniform proposals and fair uncorrelated bits. -/
theorem boosted_probability (p : Measure Ω) [IsProbabilityMeasure p]
    (H Q : Family d) (hs : H ⊆ Q) (hc : Q.card < 8*H.card)
    (he : ∅ ∉ Q) (hk : ∀ u ∈ Q, u.card ≤ k) (hm : 0 < m) (hS : 4*S ≤ m)
    {a η C : ℝ} (ha : 0 < a) (ha' : a ≤ 1/16) (hC : 1 ≤ C)
    (μ : Scope d → ℝ) (hμ : ∀ u ∈ Q, |μ u| = 1)
    (y : Ω → Fin T → Scope d → ℝ) (out : Ω → Scope d → ℝ)
    (hmed : ∀ x, WithinRange (y x) (out x))
    (P : Fin T → Ω → Fin m → Scope d) (hu : ∀ t, UniformDraws p Q (P t))
    (X : Fin T → Fin m → Ω → ℝ) (hx : ∀ t i x, (X t i x)^2 = X t i x)
    (hi : ∀ t, Uncorrelated p (X t)) (hf : ∀ t i, (∫ x, X t i x ∂p) = 1/2)
    (hr : ∀ t i x, X t i x = 1 → highRank Q (score a μ (y x) t) (P t x i))
    (coin : Ω → Fin T → Fin m → ℝ) (hc1 : ∀ x t i, coin x t i ≤ 1)
    (F : Ω → Fin T → Family d)
    (accept : ∀ x t, S ≤ (univ.filter (fun i => coin x t i ≤
      Real.exp (η*(score a μ (y x) t (P t x i) - (Iio t).card)))).card →
      F x t ⊆ univ.image (P t x))
    (rule : ∀ x t, Good (F x t) L l →
      energy Q (y x t) ≤ C*((reachable Q (F x t) L).card+1)) :
    p.real {x | ∀ u ∈ H, |out x u - μ u| ≤ 1/2} ≤
      T*(roundBound Q k m L l T C + 4/m) := by
  let E := {x | ∀ u ∈ H, |out x u - μ u| ≤ 1/2}
  let cost (t : Fin T) (x : Ω) := trouble L l Q C T (P t x) + penalty (X t) x
  have hC' : 0 ≤ C := by linarith
  have hq : (0:ℝ) < Q.card := by
    have := card_le_card hs
    exact_mod_cast (show 0 < Q.card by omega)
  have nonneg (t x) : 0 ≤ cost t x := by unfold cost trouble penalty; split <;> positivity
  have point (x : Ω) : E.indicator (1 : Ω → ℝ) x ≤ ∑ t, cost t x := by
    by_cases h : x ∈ E
    · rw [Set.indicator_of_mem h]
      by_contra! hsmall
      have low (t : Fin T) : cost t x < 1 :=
        (single_le_sum (fun t _ => nonneg t x) (mem_univ t)).trans_lt hsmall
      have good (t : Fin T) : Good (univ.image (P t x)) L l := by
        by_contra hn
        have ht := low t
        unfold cost trouble at ht
        rw [ite_eq_right hn] at ht
        exact (not_lt_of_ge ((le_add_of_nonneg_right (by positivity)).trans
          (le_add_of_nonneg_right (show 0 ≤ penalty (X t) x by unfold penalty; positivity)))) ht
      have both (t : Fin T) :
          32*T*(C*((reachable Q (univ.image (P t x)) L).card+1)) ≤ Q.card ∧
          (m:ℝ)/4 ≤ count (X t) x := by
        have ht := low t
        unfold cost trouble penalty at ht
        rw [ite_eq_left (good t),zero_add] at ht
        have e := lt_of_add_lt_of_nonneg_left ht (by positivity)
        rw [div_lt_iff₀ hq,one_mul] at e
        refine ⟨e.le,?_⟩
        have h1 := lt_of_add_lt_of_nonneg_right ht (by positivity)
        rw [div_lt_iff₀ (by positivity)] at h1
        by_contra! h2
        nlinarith [Nat.cast_nonneg (α := ℝ) m]
      have rank (t : Fin T) :
          S ≤ (univ.filter (fun j => highRank Q (score a μ (y x) t) (P t x j))).card := by
        let R (i : Fin m) := highRank Q (score a μ (y x) t) (P t x i)
        have hsum : count (X t) x ≤ ∑ i, if R i then (1:ℝ) else 0 := by
          apply sum_le_sum
          intro i _
          have hz : X t i x = 0 ∨ X t i x = 1 := by
            apply (mul_eq_zero.mp (show X t i x * (X t i x-1) = 0 by nlinarith [hx t i x])).imp
            · exact id
            · exact sub_eq_zero.mp
          rcases hz with hz|hz
          · rw [hz]; split <;> norm_num
          · rw [ite_eq_left (show R i from hr t i x hz),hz]
        rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at hsum
        have hS' : 4*(S:ℝ) ≤ m := by exact_mod_cast hS
        exact_mod_cast (show (S:ℝ) ≤ (univ.filter R).card by linarith [(both t).2])
      obtain ⟨u,hu',herr⟩ := rejection_failure H Q hs hc ha ha' hC μ hμ (y x) (out x)
        (hmed x) (fun t => P t x) (coin x) (hc1 x) (F x) (accept x) rank good
        (fun t => (both t).1) (rule x)
      exact herr.not_ge (h u hu')
    · rw [Set.indicator_of_notMem h]
      exact sum_nonneg fun t _ => nonneg t x
  have h := integral_mono (μ := p) Integrable.of_finite Integrable.of_finite point
  rw [integral_indicator_one (Set.Finite.measurableSet (Set.toFinite E)),
    integral_finsetSum _ (fun _ _ => Integrable.of_finite)] at h
  refine h.trans ?_
  have hcost (t : Fin T) : (∫ x, cost t x ∂p) ≤ roundBound Q k m L l T C + 4/m := by
    unfold cost
    rw [integral_add Integrable.of_finite Integrable.of_finite]
    exact add_le_add (mean_trouble p (P t) (hu t) hk he T L l hC)
      (mean_penalty p hm _ (hx t) (hi t) (hf t))
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun t _ => hcost t)

end Probability

section SpecAuditWitnesses

def leftTriple : Scope 64 := {0,1,2}
def rightTriple : Scope 64 := {3,4,5}
def pair : Family 64 := {leftTriple,rightTriple}

theorem pair_good : Good pair 2 2 := two_good _ _ (by decide) (by decide) _

theorem triple_count : (layer 64 3).card = 41664 := by rw [layer_card]; decide

/-- Two sampled triples, degree four and three rounds. The conclusion holds for
all fits of either kind even when the observations are exact. -/
theorem boosted_instance (y : Fin 3 → Scope 64 → ℝ) (out : Scope 64 → ℝ)
    (hm : WithinRange y out)
    (ho : ∀ t, Completion 2 (layer 64 3) pair (fun _ => 1) (fun _ => 1) (y t)) :
    ∃ u ∈ layer 64 3, 1/2 < |out u - 1| := by
  refine boosted_failure (layer 64 3) (layer 64 3) (Subset.refl _) (by rw [triple_count]; decide)
    (fun _ => pair) y out (fun _ => 1) (fun _ _ => abs_one) hm (by decide : 1 ≤ 2)
    (fun _ => pair_good) (fun _ => ?_) (fun t => ⟨_,_,fun _ _ => zero_lt_one,ho t⟩)
  have hc := reachable_card (layer 64 3) pair 2
  rw [show pair.card = 2 by decide] at hc
  rw [triple_count]; omega

theorem pair_projection :
    ∃ y : Scope 64 → ℝ, Feasible 2 y ∧
      (∀ v, Feasible 2 v → loss pair (fun _ => 1) (fun _ => -2) y ≤
        loss pair (fun _ => 1) (fun _ => -2) v) ∧
      (∀ u ∈ pair, y u = -1) ∧ loss pair (fun _ => 1/2) (fun _ => 1) y = 4 := by
  obtain ⟨y,hy,he,_,hg⟩ := projection_comparator pair_good (by decide)
    (w := fun _ => 1) (fun _ _ => zero_le_one) (fun _ => -2) pair
  have e (u) (hu : u ∈ pair) : y u = -1 := by rw [he u hu]; norm_num [clip]
  refine ⟨y,hy,fun v hv => ?_,e,?_⟩
  · linarith [hg v hv,loss_nonneg (F := pair) (w := fun _ => 1) (fun _ _ => zero_le_one) y v]
  · have ne : leftTriple ≠ rightTriple := by decide
    rw [loss,pair,sum_insert (by simpa using ne : leftTriple ∉ ({rightTriple} : Family 64)),
      sum_singleton,e _ (by simp [pair]), e _ (by simp [pair])]
    norm_num

theorem dense_escape :
    Feasible 2 (fun _ : Scope 64 => (1:ℝ)) ∧
    loss pair (fun _ => 1) (fun _ => 1) (fun _ => 1) = 0 ∧
    (reachable (layer 64 3) pair 2).card + (1:ℝ) <
      energy (layer 64 3) (fun _ => 1) := by
  refine ⟨⟨rfl,fun _ => abs_one.le,?_⟩,by simp [loss],?_⟩
  · intro c
    rw [sum_comm]
    simpa only [sq,sum_mul,mul_sum,mul_one] using sq_nonneg (∑ i, c i)
  · have hc := reachable_card (layer 64 3) pair 2
    rw [show pair.card = 2 by decide] at hc
    simp only [energy,one_pow,sum_const,triple_count,nsmul_eq_mul,mul_one]
    exact_mod_cast (show (reachable (layer 64 3) pair 2).card + 1 < 41664 by omega)

theorem private_query_instance {Ω : Type} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (M : DB 64 64 → PMF (Fin 10 → Ω))
    (U : (Fin 10 → Ω) → Fin 10 → Scope 64)
    (K : (Fin 10 → Ω) → Fin 10 → ℝ → PMF Ω) (ε : (Fin 10 → Ω) → Fin 10 → ℝ)
    (hk : ∀ o t, ProbPureDP (fun a => (K o t a).toMeasure) SumAdj (ε o t))
    (chain : ∀ D o, mass (M D) o =
      ∏ t, mass (K o t (paritySum (U o t) D)) (o t))
    (budget : ∀ o, ∑ t, contrast (ε o t) ≤ 1/2) (out : (Fin 10 → Ω) → Scope 64 → Bool) :
    ¬ ∀ h ∈ layer 64 3, SignAccurate M out h := by
  intro ha
  have he := private_parity_queries M U K ε hk chain (by norm_num) budget
    (layer_nonempty_scope (by decide : 3 ≠ 0)) out ha
  rw [triple_count] at he
  norm_num at he
  linarith [Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)]

theorem zero_rejected (ε δ : ℝ) :
    ¬ ProbApproxDP (fun _ : ℝ => (0 : Measure ℝ)) SumAdj ε δ := by
  intro h
  have h1 := (h.1 0).measure_univ
  simp at h1

theorem exact_rejected (ε : ℝ) {δ : ℝ} (hd : δ < 1) :
    ¬ ProbApproxDP (fun x : ℝ => Measure.dirac x) SumAdj ε δ :=
  fun h => deterministic_not_approxDP (f := id) (Adj := SumAdj)
    (x := 1) (y := -1) (by norm_num [SumAdj]) (by norm_num) ε hd h.2.2.2

theorem exact_escape (h : Scope 64) :
    SignAccurate (fun D : DB 64 1 => PMF.pure (D 0))
      (fun x u => decide (0 < chi u x)) h := by
  intro D b hb
  have e : decide (0 < chi h (D 0)) = b := by rw [hb]; cases b <;> norm_num
  have he : (∑ x : Row 64, if decide (0 < chi h x) = b then (0:ℝ) else
      mass (PMF.pure (D 0)) x) = 0 := by
    apply sum_eq_zero
    intro x _
    by_cases hx : x = D 0
    · rw [hx,ite_eq_left e]
    simp [mass, PMF.pure_apply, hx]
  exact he.le.trans (by norm_num)

theorem clipping_equality_control :
    clip 0 ≠ 1 ∧ ((1:ℝ)-0)^2 = (clip 0-0)^2 + (1-clip 0)^2 := by norm_num [clip]

theorem pair_only (u : Scope 64) (hu : u ∈ layer 64 3)
    (hr : Reach pair 2 u) : u ∈ pair := by
  obtain ⟨A,ha,_,rfl⟩ := hr
  have he : A ∈ ({∅,{leftTriple},{rightTriple},pair} : Finset (Family 64)) := by
    have e : pair.powerset = ({∅,{leftTriple},{rightTriple},pair} : Finset (Family 64)) := by
      unfold pair
      rw [powerset_insert, show ({rightTriple} : Family 64) = insert rightTriple ∅ by simp,
        powerset_insert]
      ext; simp; tauto
    rw [← e]; exact mem_powerset.mpr ha
  have hcard := (mem_powersetCard.mp hu).2
  simp only [mem_insert,mem_singleton] at he
  rcases he with rfl|rfl|rfl|rfl
  · simp [boundary] at hcard
  · rw [show boundary ({leftTriple} : Family 64) = leftTriple from by
      simp [boundary]]
    simp [pair]
  · rw [show boundary ({rightTriple} : Family 64) = rightTriple from by
      simp [boundary]]
    simp [pair]
  · have hb : (boundary pair).card = 6 := by
      unfold pair boundary
      rw [fold_insert (by decide : leftTriple ∉ ({rightTriple} : Family 64)),fold_singleton]
      change (leftTriple ∆ (rightTriple ∆ ∅)).card = 6
      rw [show rightTriple ∆ ∅ = rightTriple from symmDiff_bot _]
      decide
    omega

/-- A concrete noiseless fit attaining the minimum released norm. -/
theorem fitted_witness :
    ∃ z, Completion 2 (layer 64 3) pair (fun _ => 1) (fun _ => 1) z ∧
      (∀ u ∈ pair, z u = 1) ∧ (∃ u ∈ layer 64 3, 1/2 < |z u - 1|) := by
  obtain ⟨hz,he,ho⟩ := sparse_extension pair_good (by decide) (fun _ => 1)
    (fun _ _ => abs_one.le)
  let z := moment pair 2 (fun _ => 1)
  have he' : ∀ u ∈ pair, z u = 1 := he
  have hc : Completion 2 (layer 64 3) pair (fun _ => 1) (fun _ => 1) z := by
    have zero : loss pair (fun _ => 1) (fun _ => 1) z = 0 :=
      sum_eq_zero fun u hu => by simp [he' u hu]
    refine ⟨hz,Or.inl ⟨fun v _ => zero.le.trans (loss_nonneg (fun _ _ => zero_le_one) _ _),
      fun v hv hopt => ?_⟩⟩
    have ev := exact_projection pair_good (by decide) (w := fun _ => 1)
      (b := fun _ => 1) (fun _ _ => zero_lt_one) hv
      (fun x _ => hopt.trans (zero.le.trans (loss_nonneg (fun _ _ => zero_le_one) _ x)))
    apply sum_le_sum
    intro u hu
    by_cases h : u ∈ pair
    · rw [he' u h, ev u h]; norm_num [clip]
    · have h0 : z u = 0 := ho _ (fun hr => h (pair_only u hu hr))
      rw [h0]; simpa using sq_nonneg (v u)
  exact ⟨z,hc,he',boosted_instance (fun _ => z) z (fun _ => ⟨0,0,le_rfl,le_rfl⟩)
    (fun _ => hc)⟩

theorem postclip_instance {Ω : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [Finite Ω] (M : DB 64 16 → Measure Ω) (hdp : ProbApproxDP M HammingAdj 1 0)
    (X : Scope 64 → Ω → ℝ) (hx : ∀ u ∈ layer 64 3, ∀ o, X u o ^ 2 = X u o)
    (hi : ∀ D, ∀ u ∈ layer 64 3, ∀ v ∈ layer 64 3, u ≠ v →
      (∫ x, (X u x - ∫ y, X u y ∂M D) * (X v x - ∫ y, X v y ∂M D) ∂M D) = 0)
    (hpos : ∀ D, ∀ u ∈ layer 64 3, 4 < paritySum u D → 3/4 ≤ ∫ o, X u o ∂M D)
    (hneg : ∀ D, ∀ u ∈ layer 64 3, paritySum u D < -4 → (∫ o, X u o ∂M D) ≤ 1/4) :
    False := by
  have h := postclip_sample (by decide : 0 < 16) (layer_nonempty_scope (by decide : 3 ≠ 0))
    (by rw [triple_count]; decide) M hdp zero_lt_one le_rfl (by norm_num)
    (by norm_num : (0:ℝ) < 1/4) le_rfl X hx hi (by norm_num; exact hpos) (by norm_num; exact hneg)
  rw [triple_count] at h
  norm_num at h
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 20832),
    Real.sqrt_nonneg (20832:ℝ)]

def randomizedSign (s : ℝ) : PMF Bool :=
  rrBoolPMF (Real.log 2) (decide (0 ≤ s))

theorem randomizedSign_private :
    ProbPureDP (fun s => (randomizedSign s).toMeasure) SumAdj (Real.log 2) := by
  have he : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  exact ⟨fun _ => inferInstance,he,fun a b _ =>
    rrBoolPMF_pureDP (Adj := fun _ _ => True) he (decide (0 ≤ a)) (decide (0 ≤ b)) trivial⟩

theorem randomizedSign_failure (out : Bool → Scope 64 → Bool) :
    ¬ ∀ h ∈ layer 64 3, SignAccurate
      (fun D : DB 64 64 => randomizedSign (paritySum leftTriple D)) out h := by
  intro ha
  have hc : contrast (Real.log 2) = 1/3 := by
    unfold contrast
    rw [Real.exp_log (by norm_num : (0:ℝ) < 2)]; norm_num
  have hf (o : Bool) : Factored (fun D : DB 64 64 =>
      mass (randomizedSign (paritySum leftTriple D)) o)
      (fun _ : Fin 1 => leftTriple) (fun _ => contrast (Real.log 2)) := by
    simpa using sum_factorization (n := 64) (fun _ : Fin 1 => leftTriple)
      (fun _ => randomizedSign) (fun _ => Real.log 2) (fun _ => o)
      (fun _ => randomizedSign_private)
  have he := adaptive_parity hf (B := 1/2) (fun _ => by simp [hc]; norm_num)
    le_rfl (fun _ _ => by rw [hc]; norm_num) (layer_nonempty_scope (by decide : 3 ≠ 0)) ha
  rw [triple_count] at he
  norm_num at he
  linarith [Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)]

/-- Concrete integer slack at d = 10^24, m = 10^28, L = 640.
The square-root sample scale is strictly between sqrt(d) and d. -/
theorem triple_scale :
    16*(9*9^3*3^(3*3)*(10^28)^2*(2*640)^(3-2)) ≤ ((10:ℕ)^24)^3 ∧
    (10:ℕ)^24 < (10^14)^2 ∧ (10:ℕ)^14 < 10^24 ∧ (10:ℕ)^28 = (10^14)^2 ∧
    ((10:ℕ)^12)^2 = 10^24 ∧ ((10:ℕ)^18)^4 = (10^24)^3 ∧ (10:ℕ)^12 < 10^14 := by
  norm_num

end SpecAuditWitnesses

end
end DPTheory.MarginalReleaseBarriers
end

#print axioms DPTheory.MarginalReleaseBarriers.boundary_xor
#print axioms DPTheory.MarginalReleaseBarriers.Good.mono
#print axioms DPTheory.MarginalReleaseBarriers.Reach.mono
#print axioms DPTheory.MarginalReleaseBarriers.xor_size
#print axioms DPTheory.MarginalReleaseBarriers.Good.unique
#print axioms DPTheory.MarginalReleaseBarriers.Good.eval
#print axioms DPTheory.MarginalReleaseBarriers.Good.join
#print axioms DPTheory.MarginalReleaseBarriers.Good.trans
#print axioms DPTheory.MarginalReleaseBarriers.tensor_psd
#print axioms DPTheory.MarginalReleaseBarriers.sparse_extension
#print axioms DPTheory.MarginalReleaseBarriers.clip_box
#print axioms DPTheory.MarginalReleaseBarriers.clip_gap
#print axioms DPTheory.MarginalReleaseBarriers.energy_le
#print axioms DPTheory.MarginalReleaseBarriers.projection_comparator
#print axioms DPTheory.MarginalReleaseBarriers.loss_nonneg
#print axioms DPTheory.MarginalReleaseBarriers.exact_projection
#print axioms DPTheory.MarginalReleaseBarriers.rules_imply_sparse
#print axioms DPTheory.MarginalReleaseBarriers.ridge_accuracy
#print axioms DPTheory.MarginalReleaseBarriers.approximate_projection
#print axioms DPTheory.MarginalReleaseBarriers.off_loss
#print axioms DPTheory.MarginalReleaseBarriers.positive_weight_risk
#print axioms DPTheory.MarginalReleaseBarriers.small_coordinate
#print axioms DPTheory.MarginalReleaseBarriers.energy_failure
#print axioms DPTheory.MarginalReleaseBarriers.boosted_failure
#print axioms DPTheory.MarginalReleaseBarriers.pattern_failure
#print axioms DPTheory.MarginalReleaseBarriers.positive_part
#print axioms DPTheory.MarginalReleaseBarriers.private_step
#print axioms DPTheory.MarginalReleaseBarriers.count_variance
#print axioms DPTheory.MarginalReleaseBarriers.private_count_path
#print axioms DPTheory.MarginalReleaseBarriers.postclip_path
#print axioms DPTheory.MarginalReleaseBarriers.chi_abs
#print axioms DPTheory.MarginalReleaseBarriers.character_product
#print axioms DPTheory.MarginalReleaseBarriers.chi_mul
#print axioms DPTheory.MarginalReleaseBarriers.chi_sum
#print axioms DPTheory.MarginalReleaseBarriers.envelope_mass
#print axioms DPTheory.MarginalReleaseBarriers.envelope_nonneg
#print axioms DPTheory.MarginalReleaseBarriers.envelope_empty
#print axioms DPTheory.MarginalReleaseBarriers.walsh_bound
#print axioms DPTheory.MarginalReleaseBarriers.likelihood_lower
#print axioms DPTheory.MarginalReleaseBarriers.split_sum
#print axioms DPTheory.MarginalReleaseBarriers.tilt_nonneg
#print axioms DPTheory.MarginalReleaseBarriers.tilt_mass
#print axioms DPTheory.MarginalReleaseBarriers.tilt_step
#print axioms DPTheory.MarginalReleaseBarriers.transcript_lower
#print axioms DPTheory.MarginalReleaseBarriers.mass_sum
#print axioms DPTheory.MarginalReleaseBarriers.weighted_failure
#print axioms DPTheory.MarginalReleaseBarriers.sign_cost
#print axioms DPTheory.MarginalReleaseBarriers.envelope_targets
#print axioms DPTheory.MarginalReleaseBarriers.adaptive_parity
#print axioms DPTheory.MarginalReleaseBarriers.pure_ratio
#print axioms DPTheory.MarginalReleaseBarriers.affine_response
#print axioms DPTheory.MarginalReleaseBarriers.sum_factorization
#print axioms DPTheory.MarginalReleaseBarriers.private_parity_queries
#print axioms DPTheory.MarginalReleaseBarriers.reachable_card
#print axioms DPTheory.MarginalReleaseBarriers.two_good
#print axioms DPTheory.MarginalReleaseBarriers.layer_card
#print axioms DPTheory.MarginalReleaseBarriers.layer_nonempty_scope
#print axioms DPTheory.MarginalReleaseBarriers.short_squared_budget
#print axioms DPTheory.MarginalReleaseBarriers.recover_parity
#print axioms DPTheory.MarginalReleaseBarriers.fourier_failure
#print axioms DPTheory.MarginalReleaseBarriers.flip_half
#print axioms DPTheory.MarginalReleaseBarriers.rows_update
#print axioms DPTheory.MarginalReleaseBarriers.rows_sum
#print axioms DPTheory.MarginalReleaseBarriers.postclip_sample
#print axioms DPTheory.MarginalReleaseBarriers.balanced_row
#print axioms DPTheory.MarginalReleaseBarriers.batch_gap
#print axioms DPTheory.MarginalReleaseBarriers.conditional_batch
#print axioms DPTheory.MarginalReleaseBarriers.maximal_score
#print axioms DPTheory.MarginalReleaseBarriers.rejection_failure
#print axioms DPTheory.MarginalReleaseBarriers.incidence_bound
#print axioms DPTheory.MarginalReleaseBarriers.candidate_count
#print axioms DPTheory.MarginalReleaseBarriers.candidate_mem
#print axioms DPTheory.MarginalReleaseBarriers.supersets_mem
#print axioms DPTheory.MarginalReleaseBarriers.covers_count
#print axioms DPTheory.MarginalReleaseBarriers.bad_support_count
#print axioms DPTheory.MarginalReleaseBarriers.exists_good_support
#print axioms DPTheory.MarginalReleaseBarriers.draws_card
#print axioms DPTheory.MarginalReleaseBarriers.layer_local_count
#print axioms DPTheory.MarginalReleaseBarriers.confined_card
#print axioms DPTheory.MarginalReleaseBarriers.choose_positions
#print axioms DPTheory.MarginalReleaseBarriers.rare_cover
#print axioms DPTheory.MarginalReleaseBarriers.ordered_moment
#print axioms DPTheory.MarginalReleaseBarriers.ordered_bad_count
#print axioms DPTheory.MarginalReleaseBarriers.ordered_reach_count
#print axioms DPTheory.MarginalReleaseBarriers.local_pow
#print axioms DPTheory.MarginalReleaseBarriers.layer_lower
#print axioms DPTheory.MarginalReleaseBarriers.choose_scaled
#print axioms DPTheory.MarginalReleaseBarriers.cover_power
#print axioms DPTheory.MarginalReleaseBarriers.moment_exponents
#print axioms DPTheory.MarginalReleaseBarriers.moment_scaled
#print axioms DPTheory.MarginalReleaseBarriers.geometric_moment
#print axioms DPTheory.MarginalReleaseBarriers.normalized_moment
#print axioms DPTheory.MarginalReleaseBarriers.reach_expectation
#print axioms DPTheory.MarginalReleaseBarriers.calibrated_sample
#print axioms DPTheory.MarginalReleaseBarriers.mean_trouble
#print axioms DPTheory.MarginalReleaseBarriers.mean_penalty
#print axioms DPTheory.MarginalReleaseBarriers.boosted_probability
#print axioms DPTheory.MarginalReleaseBarriers.pair_good
#print axioms DPTheory.MarginalReleaseBarriers.triple_count
#print axioms DPTheory.MarginalReleaseBarriers.boosted_instance
#print axioms DPTheory.MarginalReleaseBarriers.pair_projection
#print axioms DPTheory.MarginalReleaseBarriers.dense_escape
#print axioms DPTheory.MarginalReleaseBarriers.private_query_instance
#print axioms DPTheory.MarginalReleaseBarriers.zero_rejected
#print axioms DPTheory.MarginalReleaseBarriers.exact_rejected
#print axioms DPTheory.MarginalReleaseBarriers.exact_escape
#print axioms DPTheory.MarginalReleaseBarriers.clipping_equality_control
#print axioms DPTheory.MarginalReleaseBarriers.pair_only
#print axioms DPTheory.MarginalReleaseBarriers.fitted_witness
#print axioms DPTheory.MarginalReleaseBarriers.postclip_instance
#print axioms DPTheory.MarginalReleaseBarriers.randomizedSign_private
#print axioms DPTheory.MarginalReleaseBarriers.randomizedSign_failure
#print axioms DPTheory.MarginalReleaseBarriers.triple_scale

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
  logInfo m!"MarginalReleaseBarriers automated axiom gate PASSED: {checked} declarations axiom-checked ({unsafeExempted} compiler-generated ctorIdx._impl unsafe {unsafeNoun} and {partialExempted} compiler-generated _unsafe_rec partial {partialNoun} verified and still axiom-checked); 0 custom axioms, 0 opaque declarations, 0 user partial definitions, 0 user unsafe/extern/implemented_by; all axioms ⊆ \{propext, Classical.choice, Quot.sound}."
