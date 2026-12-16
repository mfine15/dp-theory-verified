module

public import DPTheory
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
meta import Lean.Util.CollectAxioms

/-!
# Heavy-user consensus

Partial formalization of *Exact Two-Regime Transitions and PTR-Free Common-Layer
Activation for Heavy-User Consensus*. The paper concerns bounded consensus and
the limiting two-tier statistical model. This file proves consensus and statistical results.

* `Replace` changes one entire dependent row. `Accurate` requires integrability
  and a common upper bound on the actual expected norm loss for all unanimous
  inputs. The domain of the privacy predicate includes every bounded report.
* `path_product` and `replacement_path` prove the crossing case of the two-sided
  path lemma. `average_ball` and `multi_ball` use Haar volume and Fubini.
* For Theorem 3.1(a), `two_regime_lower` proves the lower bound in dimension
  at least two. `one_dimensional_lower` includes the square root via a finite
  geometric sum in `multiradius_lower`. Both allow any smaller delta, including
  zero. `regime_one` and `regime_two` expand the exponents.
* `activate_measurable` and `activate_private` verify an alternative discrete, radius-zero common-layer
  construction. Each class gets a capped exponential layer. Only a strict
  majority can get extra mass. A common saturated layer pays the excess in
  `weight_step`. The remaining atom obeys `rest_step`. We raise the layer
  threshold for large cohorts instead of dropping users. `profile_private`
  composes this with selecting the first report of each nonempty row.
* `short_upper` proves the matching upper bound when L ≤ 10d in the finite-H
  model. `fine_only_bound` bounds the fallback probability through T ≤ 2H.
  `transition_window` covers the additive window.
  `exact_recovery` and `profile_exact` prove Theorem 3.1(b) for unanimous inputs.
* `minimax_lower`, `minimax_short_upper` and `minimax_exact` take the infimum
  over measurable private estimators with a uniform finite risk bound.
* `first_witness`, `second_witness` and `pure_witness` give concrete examples.
  The pure example is a separate binary randomized-response estimator.
  `zero_rejected`, `deterministic_rejected` and `independent_rejected` check
  normalization, deterministic disagreement on an edge, and constant-law risk.

* `net_private`, `net_measurable` and `net_robust` implement an exponential
  mechanism on a volumetric net. `robust_pure_upper` gives expected distance
  at most 2r + 6 exp(-T/(2(d+1))) on all coherent inputs. In particular
  `robust_radius_upper` gives 8r when r ≥ exp(-T/(2(d+1))).
* `blanket_pure` absorbs additive privacy error on finite alphabets.
  `quantized_pure` applies this to activation after measurable rounding.
  `pure_consensus_upper` gives exp(16-T/(d+2)) for every T. For d ≥ 2 and
  T ≤ min(H,(d+1)(d+2)), `long_first_regime_upper` gives exp(17) times
  the paper's rate, including part of the interval L > 10d.
* `seedWeight_bounds` and `affine_sampler` verify the bounded importance
  weight and exact event identity for a dominated proposal and affine
  residual mixture. The proposal space can include a layer tag.
* `weighted_sensitivity`, `weighted_anchor_private`, `ordinary_anchor_private`
  and `weighted_anchor_tail` treat a discretized anchor with product geometric
  noise. `anchor_parallel` proves disjoint-block privacy without splitting
  the budget and `anchored_private` uses the anchor as activation's fallback.
  `weighted_sample_mgf` and `weighted_population_tail` give the coordinate
  variance proxy ∑ wᵢ²/mᵢ and a population tail bound for the decoded anchor.
  `weighted_anchor_moments` bounds all natural coordinate moments.
  `weighted_norm_moments` and `ordinary_norm_moments` control Euclidean
  moments of every real order p ≥ 1 for the unprojected anchor, with the
  uncapped scales. In the ordinary case the normalization is
  √d (2/√n + 4d/(εn)).
* `StatAccurate` uses iterated expected loss under independent product laws.
  `full_prefix_lower` and `statistical_lower` cover K = n. The extension
  `small_tail_prefix_lower` requires (n-K)ε ≤ 1 and nε ≤ 2H-10.
  `statistical_discard` transfers estimators to larger multiplicities.
  `multiplicity_limit` gives convergence and a full-cohort lower bound for
  monotone profiles below that threshold. `sign_statistical_upper` gives
  risk ≤ 5/6 in one dimension at ε = 1 whenever a sample is available.
* `long_pure_witness`, `positive_radius_witness` and `two_tier_limit_witness`
  check a long first-regime interval, coherent inputs and a positive limiting
  risk strictly below one with one heavy and one ordinary user.

Still open here are the sharp upper rate on the remaining long intervals
(including unrestricted pure privacy), sharp robustness at smaller radii,
the continuous two-layer construction, its proposal domination and runtime,
the unrestricted all-prefix lower bound, the radial decoder, the general
two-tier floor and finite-sample remainder, the post-threshold statistical
rate and the weighted-profile risk transfer.
-/

@[expose] public section
open MeasureTheory Real
open scoped ENNReal
noncomputable section
namespace DPTheory.HeavyUserConsensus

set_option maxHeartbeats 800000
variable {α : Type} {n : ℕ} {ε H : ℝ}

abbrev Reports (m : Fin n → ℕ) (α : Type) := (i : Fin n) → Fin (m i) → α

def Replace {ι : Type} {β : ι → Type} (D D' : (i : ι) → β i) : Prop :=
  ∃ i, ∀ j, j ≠ i → D j = D' j

theorem Replace.symm {ι : Type} {β : ι → Type} {D D' : (i : ι) → β i}
    (h : Replace D D') : Replace D' D := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i, fun j hj => (hi j hj).symm⟩

def budget (ε H : ℝ) := (exp ε - 1) * exp (-H)

def layer (h s : ℝ) := (min 1 (exp (s - h)) - exp (-h)) / 256

lemma layer_nonneg {h s : ℝ} (hh : 0 ≤ h) (hs : 0 ≤ s) : 0 ≤ layer h s := by
  unfold layer
  exact div_nonneg (sub_nonneg.mpr (le_min (exp_le_one_iff.mpr (by linarith))
    (exp_le_exp.mpr (by linarith)))) (by norm_num)

lemma layer_mass {h s : ℝ} (hh : 0 < h) (hs : 0 ≤ s) :
    layer h s ≤ s / h / 256 := by
  unfold layer
  apply div_le_div_of_nonneg_right _ (by norm_num)
  by_cases he : s ≤ h
  · have ht := (div_le_one hh).mpr he
    have hc := convexOn_exp.2 (Set.mem_univ (-h)) (Set.mem_univ (0 : ℝ))
      (sub_nonneg.mpr ht) (div_nonneg hs hh.le) (by ring)
    rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, exp_zero,
      show (1 - s / h) * -h + s / h * 0 = s - h by field_simp; ring] at hc
    nlinarith [min_le_right (1 : ℝ) (exp (s-h)), mul_nonneg (div_nonneg hs hh.le) (exp_pos (-h)).le]
  · linarith [min_le_left (1 : ℝ) (exp (s-h)), exp_pos (-h), (one_le_div hh).mpr (by linarith : h ≤ s)]

lemma layer_step {h s t : ℝ} (he : 0 ≤ ε) (hst : s ≤ t + ε) :
    layer h s ≤ exp ε * layer h t + budget ε h / 256 ∧
    layer h s ≤ layer h t + (exp ε - 1) / 256 := by
  have ha := one_le_exp_iff.mpr he
  have hb : min 1 (exp (s-h)) ≤ exp ε * min 1 (exp (t-h)) := by
    rw [mul_min_of_nonneg _ _ (exp_pos ε).le, mul_one, ← exp_add]
    exact le_min ((min_le_left _ _).trans ha)
      ((min_le_right _ _).trans (exp_le_exp.mpr (by linarith)))
  unfold layer budget
  constructor
  · linarith
  · nlinarith [mul_nonneg (sub_nonneg.mpr ha)
      (sub_nonneg.mpr (min_le_left (1 : ℝ) (exp (t-h))))]

open scoped Classical in
def score (ε : ℝ) (D : Fin n → α) (v : α) : ℝ :=
  ε * (Finset.univ.filter fun i => D i = v).card

open scoped Classical in
def support (D : Fin n → α) := Finset.univ.image D

variable {D D' : Fin n → α}

lemma score_nonneg (he : 0 ≤ ε) (D : Fin n → α) (v : α) : 0 ≤ score ε D v := by
  unfold score
  positivity

open scoped Classical
lemma score_step (he : 0 ≤ ε) {i : Fin n} (hi : ∀ j, j ≠ i → D j = D' j) (v : α) :
    score ε D v ≤ score ε D' v + if v = D i then ε else 0 := by
  classical
  unfold score
  split_ifs with hv
  · rw [← mul_add_one]
    apply mul_le_mul_of_nonneg_left _ he
    norm_cast
    refine le_trans (Finset.card_le_card ?_) (Finset.card_insert_le i _)
    intro j hj
    by_cases h : j = i
    · simp [h]
    · simp_all only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact Or.inr ((hi j h).symm.trans hj)
  · rw [add_zero]
    apply mul_le_mul_of_nonneg_left _ he
    norm_cast
    apply Finset.card_le_card
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *
    exact (hi j (by rintro rfl; exact hv hj.symm)).symm.trans hj

lemma score_close (he : 0 ≤ ε) (h : Replace D D') (v : α) :
    score ε D v ≤ score ε D' v + ε := by
  obtain ⟨i, hi⟩ := h
  apply (score_step he hi v).trans
  split <;> linarith

lemma score_sum (he : 0 ≤ ε) (D : Fin n → α) (S : Finset α) :
    ∑ v ∈ S, score ε D v ≤ n * ε := by
  classical
  unfold score
  rw [← Finset.mul_sum, ← Nat.cast_sum, Finset.sum_card_fiberwise_eq_card_filter Finset.univ S D, mul_comm]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast
    (Finset.card_filter_le Finset.univ (fun i => D i ∈ S)).trans_eq (Finset.card_fin n)) he

def mass (ε h : ℝ) (D : Fin n → α) := ∑ v ∈ support D, layer h (score ε D v)

lemma mass_bounds {h : ℝ} (he : 0 ≤ ε) (hh : 0 < h) (ht : n * ε ≤ 6 * h)
    (D : Fin n → α) : 0 ≤ mass ε h D ∧ mass ε h D ≤ 1/32 := by
  unfold mass
  constructor
  · exact Finset.sum_nonneg fun v _ => layer_nonneg hh.le (score_nonneg he D v)
  · refine (Finset.sum_le_sum fun v _ => layer_mass hh (score_nonneg he D v)).trans ?_
    rw [← Finset.sum_div, ← Finset.sum_div]
    have := (div_le_iff₀ hh).mpr ((score_sum he D (support D)).trans ht)
    linarith

def ramp (x : ℝ) := max 0 ((exp (x/2) - 1) / 256)
def tail (h x : ℝ) := min (2/5) (max 0 (exp (12-x) - exp (-h)/4))
def fine (h z x : ℝ) := min (ramp x) (1 - z - tail h x)
def atom (h z x : ℝ) := 1 - z - fine h z x

lemma tail_bounds (h x : ℝ) : 0 ≤ tail h x ∧ tail h x ≤ 2/5 :=
  ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩

lemma fine_bounds {z : ℝ} (hz : z ≤ 1/32) (h x : ℝ) :
    0 ≤ fine h z x ∧ 0 ≤ atom h z x := by
  have ht := tail_bounds h x
  unfold atom fine ramp
  exact ⟨le_min (le_max_left _ _) (by linarith), by linarith [min_le_right (max 0 ((exp (x/2) - 1) / 256)) (1 - z - tail h x)]⟩

lemma fine_off {z x : ℝ} (hz : z ≤ 1/32) (hx : x ≤ 0) (h : ℝ) : fine h z x = 0 := by
  have := exp_le_one_iff.mpr (by linarith : x/2 ≤ 0)
  exact le_antisymm ((min_le_left _ _).trans (max_le le_rfl (by linarith)))
    (fine_bounds hz h x).1

lemma small_exp {h : ℝ} (hh : 10 ≤ h) : exp (-h) ≤ 1/100 := by
  rw [exp_neg, inv_eq_one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  have he : (2 : ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
  have hw := pow_le_pow_left₀ (by norm_num) he 10
  rw [← exp_natCast_mul] at hw
  exact le_trans (by norm_num : (100 : ℝ) ≤ 2^10)
    (hw.trans (exp_le_exp.mpr (by norm_num; linarith)))

lemma tail_step {h x y : ℝ} (he : 0 ≤ ε) (hy : y ≤ x + ε) :
    tail h x ≤ exp ε * tail h y + budget ε h / 4 := by
  have ha := one_le_exp_iff.mpr he
  have hb : 0 ≤ budget ε h := mul_nonneg (sub_nonneg.mpr ha) (exp_pos _).le
  have hc : exp (12-x) ≤ exp ε * exp (12-y) := by
    rw [← exp_add]
    exact exp_le_exp.mpr (by linarith)
  unfold tail
  rw [mul_min_of_nonneg _ _ (exp_pos ε).le, ← min_add_add_right]
  refine le_min (by linarith [min_le_left (2/5 : ℝ) (max 0 (exp (12-x) - exp (-h)/4))])
    ((min_le_right _ _).trans (max_le ?_ ?_))
  · exact add_nonneg (mul_nonneg (exp_pos _).le (le_max_left _ _)) (by linarith)
  · unfold budget
    linarith [mul_le_mul_of_nonneg_left (le_max_right (0 : ℝ) (exp (12-y)-exp (-h)/4)) (exp_pos ε).le]

lemma ramp_step {x y : ℝ} (he : 0 ≤ ε) (hx : x ≤ y + ε) :
    ramp x ≤ ramp y + (exp ε - 1) * (ramp y + 1/256) / 2 := by
  have ha := one_le_exp_iff.mpr he
  have hb : exp (ε/2) * exp (ε/2) = exp ε := by rw [← exp_add]; ring_nf
  have hc : exp (ε/2) ≤ (exp ε + 1)/2 := by nlinarith [sq_nonneg (exp (ε/2)-1)]
  have hd : exp (x/2) ≤ exp (ε/2) * exp (y/2) := by
    rw [← exp_add]
    exact exp_le_exp.mpr (by linarith)
  have hr : 0 ≤ ramp y := le_max_left _ _
  have hs : exp (y/2) ≤ 256 * ramp y + 1 := by
    unfold ramp
    linarith [le_max_right (0 : ℝ) ((exp (y/2)-1)/256)]
  apply max_le
  · exact add_nonneg hr (by have := sub_nonneg.mpr ha; positivity)
  · linarith [hd.trans (mul_le_mul hc hs (exp_pos _).le (by positivity))]

lemma fine_step {h x y z w : ℝ} (hh : 10 ≤ h) (he : 0 ≤ ε) (hx : x ≤ y + ε)
    (hw : w ≤ 1/32) (hz : w ≤ z + (exp ε - 1)/256) :
    fine h z x ≤ exp ε * fine h w y + (exp ε - 1)/512 := by
  have ha := one_le_exp_iff.mpr he
  have hb := tail_bounds h y
  have hc := tail_step (h := h) he hx
  have hd := mul_le_mul_of_nonneg_left (small_exp hh) (sub_nonneg.mpr ha)
  unfold budget at hc
  unfold fine
  rw [mul_min_of_nonneg _ _ (exp_pos ε).le, ← min_add_add_right]
  apply le_min
  · apply (min_le_left _ _).trans
    nlinarith [ramp_step he hx, mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ ramp y from le_max_left _ _)]
  · apply (min_le_right _ _).trans
    have hdiff : tail h y - tail h x ≤ (exp ε - 1) * tail h y + (exp ε - 1)/400 := by
      rcases le_total (tail h x) (tail h y) with hl | hl
      · linarith [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr ha)]
      · linarith [mul_nonneg (sub_nonneg.mpr ha) hb.1]
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ 1-w-2*tail h y-1/10 by linarith)]

lemma ramp_large {x : ℝ} (hx : 11 ≤ x) : 3/5 ≤ ramp x := by
  have ha := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7)
    (by linarith [exp_one_gt_d9] : (2.7 : ℝ) ≤ exp 1) 5
  rw [← exp_natCast_mul] at ha
  have hb : (2.7 : ℝ)^5 * (1/2+1) ≤ exp (x/2) := by
    apply (mul_le_mul ha (add_one_le_exp (1/2)) (by norm_num) (exp_pos _).le).trans
    rw [← exp_add]
    exact exp_le_exp.mpr (by norm_num; linarith)
  exact le_trans (by linarith : (3/5 : ℝ) ≤ (exp (x/2)-1)/256) (le_max_right _ _)

lemma atom_step {h x y z w : ℝ} (hh : 10 ≤ h) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hy : y ≤ x + ε) (hz : 0 ≤ z) (hw : w ≤ z + (exp ε - 1)/256) :
    atom h z x ≤ exp ε * atom h w y + budget ε h / 4 := by
  have ha := one_le_exp_iff.mpr he
  have hb : 0 ≤ budget ε h := mul_nonneg (sub_nonneg.mpr ha) (exp_pos _).le
  have ht : tail h y ≤ atom h w y := by
    unfold atom fine
    linarith [min_le_right (ramp y) (1-w-tail h y)]
  by_cases hc : 1-z-ramp x ≤ tail h x
  · have : atom h z x = tail h x := by
      unfold atom fine
      rw [min_eq_right (by linarith : 1-z-tail h x ≤ ramp x)]
      ring
    rw [this]
    exact (tail_step he hy).trans (by gcongr)
  have hx : x < 11 ∨ 12 < x := by
    by_contra! h'
    have h1 := one_le_exp_iff.mpr (by linarith : 0 ≤ 12-x)
    have h2 : (2/5 : ℝ) ≤ tail h x :=
      le_min le_rfl ((show (2/5 : ℝ) ≤ exp (12-x)-exp (-h)/4 by
        linarith [small_exp hh]).trans (le_max_right _ _))
    linarith [ramp_large h'.1]
  have hx' : x < 11 := by
    rcases hx with hx | hx
    · exact hx
    have hq : 1 ≤ ramp x := by
      have ha' := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7)
        (by linarith [exp_one_gt_d9] : (2.7 : ℝ) ≤ exp 1) 6
      rw [← exp_natCast_mul] at ha'
      have hl := ha'.trans (exp_le_exp.mpr (show (↑(6 : ℕ) : ℝ)*1 ≤ x/2 by norm_num; linarith))
      exact le_trans (by linarith : (1 : ℝ) ≤ (exp (x/2)-1)/256) (le_max_right _ _)
    linarith [(tail_bounds h x).1]
  have cap (t : ℝ) (ht' : t ≤ 12) : 2/5 ≤ tail h t :=
    le_min le_rfl ((show (2/5 : ℝ) ≤ exp (12-t)-exp (-h)/4 by
      linarith [small_exp hh, one_le_exp_iff.mpr (show 0 ≤ 12-t by linarith)]).trans (le_max_right _ _))
  have hr : ramp x ≤ 3/5 := by linarith [cap x (by linarith)]
  have hs : 2/5 ≤ atom h w y := (cap y (by linarith)).trans ht
  have hd : 1-w-ramp y ≤ atom h w y := by
    unfold atom fine
    linarith [min_le_left (ramp y) (1-w-tail h y)]
  have hf : atom h z x = 1-z-ramp x := by
    unfold atom fine
    rw [min_eq_left (by linarith : ramp x ≤ 1-z-tail h x)]
  rw [hf]
  linarith [ramp_step he hy, mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr ha),
    mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr ha)]

def threshold (ε H : ℝ) (n : ℕ) := max H (n*ε/2 - 15)
def clock (ε H : ℝ) (D : Fin n → α) (v : α) :=
  score ε D v - max H (n*ε/2) - 1
def gain (ε H : ℝ) (D : Fin n → α) (v : α) :=
  fine (threshold ε H n) (mass ε (threshold ε H n) D) (clock ε H D v)

def weight (ε H : ℝ) (D : Fin n → α) (v : α) :=
  layer (threshold ε H n) (score ε D v) + gain ε H D v

def rest (ε H : ℝ) (D : Fin n → α) :=
  1 - mass ε (threshold ε H n) D - ∑ v ∈ support D, gain ε H D v

lemma threshold_bounds (ε : ℝ) (hh : 10 ≤ H) (n : ℕ) :
    10 ≤ threshold ε H n ∧ n * ε ≤ 6 * threshold ε H n := by
  unfold threshold
  constructor <;> linarith [le_max_left H (n*ε/2-15), le_max_right H (n*ε/2-15)]

lemma total_bounds (he : 0 ≤ ε) (hh : 10 ≤ H) (D : Fin n → α) :
    0 ≤ mass ε (threshold ε H n) D ∧ mass ε (threshold ε H n) D ≤ 1/32 :=
  mass_bounds he (by linarith [(threshold_bounds ε hh n).1]) (threshold_bounds ε hh n).2 D

lemma gain_nonneg (he : 0 ≤ ε) (hh : 10 ≤ H) (D : Fin n → α) (v : α) :
    0 ≤ gain ε H D v := (fine_bounds (total_bounds he hh D).2 _ _).1

lemma gain_zero (he : 0 ≤ ε) (hh : 10 ≤ H) {v : α} (hv : clock ε H D v ≤ 0) :
    gain ε H D v = 0 := fine_off (total_bounds he hh D).2 hv _

lemma missing {v : α} (hv : v ∉ support D) (ε : ℝ) : score ε D v = 0 := by
  simp [support] at hv
  simp [score, hv]

lemma layer_missing {v : α} (hv : v ∉ support D) {h : ℝ} (hh : 0 ≤ h) :
    layer h (score ε D v) = 0 := by
  rw [missing hv]
  simp [layer, min_eq_right (exp_le_one_iff.mpr (neg_nonpos.mpr hh))]

lemma weight_missing (he : 0 ≤ ε) (hh : 10 ≤ H) {v : α} (hv : v ∉ support D) :
    weight ε H D v = 0 := by
  have ht := (threshold_bounds ε hh n).1
  unfold weight
  rw [layer_missing hv (by linarith : 0 ≤ threshold ε H n), gain_zero he hh, add_zero]
  unfold clock
  rw [missing hv]
  linarith [le_max_left H (n*ε/2)]

lemma single_increment {f g : α → ℝ} {a b : ℝ} (S : Finset α) (u : α)
    (hb : 0 ≤ b) (h : ∀ v, f v ≤ a * g v + if v = u then b else 0) :
    ∑ v ∈ S, f v ≤ a * ∑ v ∈ S, g v + b := by
  refine (Finset.sum_le_sum fun v (_ : v ∈ S) => h v).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq']
  split <;> linarith

lemma mass_step {h : ℝ} (he : 0 ≤ ε) (hh : 0 ≤ h) (had : Replace D D') :
    mass ε h D ≤ mass ε h D' + (exp ε - 1)/256 := by
  obtain ⟨i, hi⟩ := had
  let S := support D ∪ support D'
  have ext (A : Fin n → α) (hs : support A ⊆ S) :
      mass ε h A = ∑ v ∈ S, layer h (score ε A v) :=
    Finset.sum_subset hs fun _ _ hv => layer_missing hv hh
  rw [ext D Finset.subset_union_left, ext D' Finset.subset_union_right]
  rw [← one_mul (∑ v ∈ S, layer h (score ε D' v))]
  apply single_increment S (D i) (by linarith [one_le_exp_iff.mpr he])
  intro v
  have hv := score_step he hi v
  rw [one_mul]
  split_ifs at hv ⊢
  · exact (layer_step he hv).2
  · simpa using (layer_step (ε := 0) (h := h) le_rfl hv).2

lemma clock_close (he : 0 ≤ ε) (had : Replace D D') (v : α) :
    clock ε H D v ≤ clock ε H D' v + ε := by
  unfold clock
  linarith [score_close he had v]

lemma clock_unique (he : 0 ≤ ε) {u v : α} (hu : 0 < clock ε H D u)
    (hv : -1 < clock ε H D v) : u = v := by
  by_contra hne
  have hs := score_sum he D {u,v}
  rw [Finset.sum_pair hne] at hs
  unfold clock at hu hv
  linarith [le_max_right H (n*ε/2)]

lemma rest_eq (he : 0 ≤ ε) (hh : 10 ≤ H) (v : α)
    (hv : ∀ u, 0 < clock ε H D u → u = v) :
    rest ε H D = atom (threshold ε H n) (mass ε (threshold ε H n) D) (clock ε H D v) := by
  have hs : ∑ u ∈ support D, gain ε H D u = gain ε H D v := by
    apply Finset.sum_eq_single
    · intro u _ hne
      exact gain_zero he hh (le_of_not_gt (fun h => hne (hv u h)))
    · intro h
      apply gain_zero he hh
      unfold clock
      rw [missing h]
      linarith [le_max_left H (n*ε/2)]
  unfold rest
  rw [hs]
  rfl

lemma rest_nonneg (he : 0 ≤ ε) (hh : 10 ≤ H) (D : Fin n → α) (v₀ : α) :
    0 ≤ rest ε H D := by
  obtain ⟨v,hv⟩ : ∃ v, ∀ u, 0 < clock ε H D u → u = v := by
    by_cases h : ∃ v, 0 < clock ε H D v
    · obtain ⟨v,hv⟩ := h
      exact ⟨v, fun _ hu => clock_unique he hu (by linarith)⟩
    · exact ⟨v₀, fun u hu => (h ⟨u,hu⟩).elim⟩
  rw [rest_eq he hh v hv]
  exact (fine_bounds (total_bounds he hh D).2 _ _).2

lemma rest_step (he : 0 ≤ ε) (he' : ε ≤ 1) (hh : 10 ≤ H) (had : Replace D D') :
    rest ε H D ≤ exp ε * rest ε H D' + budget ε (threshold ε H n)/4 := by
  obtain ⟨v,hv,hv'⟩ : ∃ v, (∀ u, 0 < clock ε H D u → u = v) ∧
      (∀ u, 0 < clock ε H D' u → u = v) := by
    by_cases h : ∃ v, 0 < clock ε H D v
    · obtain ⟨v,hv⟩ := h
      exact ⟨v, fun _ hu => clock_unique he hu (by linarith),
        fun _ hu => clock_unique he hu (by linarith [clock_close (H := H) he had v])⟩
    push Not at h
    by_cases k : ∃ v, 0 < clock ε H D' v
    · obtain ⟨v,hv⟩ := k
      exact ⟨v, fun u hu => (not_lt.mpr (h u) hu).elim,
        fun _ hu => clock_unique he hu (by linarith)⟩
    obtain ⟨i,_⟩ := had
    exact ⟨D i, fun u hu => (not_lt.mpr (h u) hu).elim, fun u hu => (k ⟨u,hu⟩).elim⟩
  rw [rest_eq he hh v hv, rest_eq he hh v hv']
  have ht := (threshold_bounds ε hh n).1
  exact atom_step ht he he' (clock_close he had.symm v) (total_bounds he hh D).1
    (mass_step he (by linarith) had.symm)

lemma weight_step (he : 0 ≤ ε) (he' : ε ≤ 1) (hh : 10 ≤ H)
    {i : Fin n} (hi : ∀ j, j ≠ i → D j = D' j) (v : α) :
    weight ε H D v ≤ exp ε * weight ε H D' v +
      if v = D i then budget ε (threshold ε H n)/256 else 0 := by
  let h := threshold ε H n
  have ht : 10 ≤ h := (threshold_bounds ε hh n).1
  have ha := one_le_exp_iff.mpr he
  have had : Replace D D' := ⟨i,hi⟩
  have hb : 0 ≤ budget ε h := mul_nonneg (sub_nonneg.mpr ha) (exp_pos _).le
  unfold weight
  by_cases hv : clock ε H D v ≤ 0
  · rw [gain_zero he hh hv, add_zero, mul_add]
    have hn := mul_nonneg (exp_pos ε).le (gain_nonneg he hh D' v)
    have hs := score_step he hi v
    split_ifs at hs ⊢
    · linarith [(layer_step (h := threshold ε H n) he hs).1]
    · have hl := (layer_step (ε := 0) (h := threshold ε H n) le_rfl hs).2
      simp at hl
      linarith [mul_le_mul_of_nonneg_right ha (layer_nonneg
        (show 0 ≤ threshold ε H n by exact le_trans (by norm_num) ht) (score_nonneg he D' v))]
  have hf : gain ε H D v ≤ exp ε * gain ε H D' v + (exp ε - 1)/512 :=
    fine_step ht he (clock_close he had v) (total_bounds he hh D').2
      (mass_step he (by linarith) had.symm)
  have hc : h ≤ score ε D' v := by
    unfold clock at hv
    unfold h threshold
    apply max_le <;> linarith [score_close he had v, le_max_left H (n*ε/2), le_max_right H (n*ε/2)]
  have heq (s : ℝ) (hs : h ≤ s) : layer h s = (1-exp (-h))/256 := by
    simp [layer, min_eq_left (one_le_exp_iff.mpr (sub_nonneg.mpr hs))]
  have hp : h ≤ score ε D v := by
    unfold clock at hv
    unfold h threshold
    apply max_le <;> linarith [le_max_left H (n*ε/2), le_max_right H (n*ε/2)]
  rw [heq _ hc, heq _ hp]
  change _ ≤ _ + if v = D i then budget ε h / 256 else 0
  split <;> linarith [mul_le_mul_of_nonneg_left (small_exp ht) (sub_nonneg.mpr ha)]

variable [MeasurableSpace α]

def point (p : ℝ) (v : α) : Measure α := ENNReal.ofReal p • Measure.dirac v

def activate (ε H : ℝ) (o : α) (D : Fin n → α) : Measure α :=
  point (rest ε H D) o + ∑ v ∈ support D, point (weight ε H D v) v

omit [MeasurableSpace α] in
lemma weight_nonneg (he : 0 ≤ ε) (hh : 10 ≤ H) (D : Fin n → α) (v : α) :
    0 ≤ weight ε H D v :=
  add_nonneg (layer_nonneg (by linarith [(threshold_bounds ε hh n).1]) (score_nonneg he D v))
    (gain_nonneg he hh D v)

lemma activate_apply (he : 0 ≤ ε) (hh : 10 ≤ H) (o : α) {S : Finset α}
    (hs : support D ⊆ S) {A : Set α} (ha : MeasurableSet A) :
    activate ε H o D A = ENNReal.ofReal ((if o ∈ A then rest ε H D else 0) +
      ∑ v ∈ S, if v ∈ A then weight ε H D v else 0) := by
  have hw (v : α) : 0 ≤ if v ∈ A then weight ε H D v else 0 := by
    split
    · exact weight_nonneg he hh D v
    · exact le_rfl
  have hr : 0 ≤ if o ∈ A then rest ε H D else 0 := by
    split
    · exact rest_nonneg he hh D o
    · exact le_rfl
  rw [← Finset.sum_subset hs (f := fun v => if v ∈ A then weight ε H D v else 0)
    (fun v _ hv => by simp [weight_missing he hh hv])]
  rw [activate, add_apply, sum_apply, ENNReal.ofReal_add hr
    (Finset.sum_nonneg fun v _ => hw v), ENNReal.ofReal_sum_of_nonneg (fun v _ => hw v)]
  congr 1
  · by_cases h : o ∈ A <;> simp [point, Measure.dirac_apply' _ ha, h]
  · apply Finset.sum_congr rfl
    intro v _
    by_cases h : v ∈ A <;> simp [point, Measure.dirac_apply' _ ha, h]

theorem activate_probability (he : 0 ≤ ε) (hh : 10 ≤ H) (o : α) (D : Fin n → α) :
    IsProbabilityMeasure (activate ε H o D) := by
  constructor
  rw [activate_apply he hh o (Finset.Subset.refl _) MeasurableSet.univ]
  simp only [Set.mem_univ, ↓reduceIte, rest, weight, Finset.sum_add_distrib, mass]
  ring_nf
  simp

theorem activate_private (he : 0 ≤ ε) (he' : ε ≤ 1) (hh : 10 ≤ H) (o : α) :
    ProbApproxDP (activate ε H o : (Fin n → α) → Measure α) Replace ε (budget ε H) := by
  have ha := one_le_exp_iff.mpr he
  refine ⟨activate_probability he hh o, he, mul_nonneg (sub_nonneg.mpr ha) (exp_pos _).le, ?_⟩
  intro D D' had A hA
  let S := support D ∪ support D'
  let h := threshold ε H n
  have hb : 0 ≤ budget ε h := mul_nonneg (sub_nonneg.mpr ha) (exp_pos _).le
  have hc : budget ε h ≤ budget ε H :=
    mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg (le_max_left _ _))) (sub_nonneg.mpr ha)
  have hr : (if o ∈ A then rest ε H D else 0) ≤
      exp ε * (if o ∈ A then rest ε H D' else 0) + budget ε h / 4 := by
    split
    · exact rest_step he he' hh had
    · linarith
  obtain ⟨i,hi⟩ := had
  have hw : (∑ v ∈ S, if v ∈ A then weight ε H D v else 0) ≤
      exp ε * (∑ v ∈ S, if v ∈ A then weight ε H D' v else 0) + budget ε h/256 := by
    apply single_increment S (D i) (by linarith)
    intro v
    by_cases hv : v ∈ A
    · simp only [hv, ↓reduceIte]
      exact weight_step he he' hh hi v
    · simp only [hv, ↓reduceIte]
      split <;> linarith
  rw [activate_apply he hh o (show support D ⊆ S from Finset.subset_union_left) hA,
    activate_apply he hh o (show support D' ⊆ S from Finset.subset_union_right) hA,
    ← ENNReal.ofReal_mul (exp_pos _).le]
  apply le_trans _ ENNReal.ofReal_add_le
  apply ENNReal.ofReal_le_ofReal
  linarith

lemma unanimous_law (ε H : ℝ) (o v : α) (hn : 0 < n) :
    activate ε H o (fun _ : Fin n => v) =
      point (rest ε H (fun _ : Fin n => v)) o +
      point (weight ε H (fun _ : Fin n => v) v) v := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simp [activate, support, Finset.image_const Finset.univ_nonempty]

omit [MeasurableSpace α] in
lemma unanimous_rest (ε H : ℝ) (v : α) (hn : 0 < n) :
    rest ε H (fun _ : Fin n => v) =
      atom (threshold ε H n) (layer (threshold ε H n) (n * ε))
        (n*ε - max H (n*ε/2) - 1) := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simp [rest, mass, gain, support, Finset.image_const Finset.univ_nonempty, clock, score, atom, mul_comm ε]

lemma unanimous_error [MeasurableSingletonClass α] [MetricSpace α]
    (he : 0 ≤ ε) (hh : 10 ≤ H) (o v : α) (hn : 0 < n) :
    (∫ y, dist y v ∂activate ε H o (fun _ : Fin n => v)) =
    rest ε H (fun _ : Fin n => v) * dist o v := by
  rw [unanimous_law ε H o v hn, integral_add_measure]
  · simp [point, integral_smul_measure, ENNReal.toReal_ofReal (rest_nonneg he hh _ o)]
  all_goals
    apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
    exact integrable_dirac (by simp)

lemma ramp_full {x : ℝ} (hx : 12 ≤ x) : 1 ≤ ramp x := by
  have ha := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7)
    (by linarith [exp_one_gt_d9] : (2.7 : ℝ) ≤ exp 1) 6
  rw [← exp_natCast_mul] at ha
  have hl := ha.trans (exp_le_exp.mpr (show (↑(6 : ℕ) : ℝ)*1 ≤ x/2 by norm_num; linarith))
  exact le_trans (by linarith : (1 : ℝ) ≤ (exp (x/2)-1)/256) (le_max_right _ _)

lemma atom_tail {x z : ℝ} (hz : 0 ≤ z) (hx : 12 ≤ x) (h : ℝ) :
    atom h z x = tail h x := by
  unfold atom fine
  rw [min_eq_right (by linarith [ramp_full hx, (tail_bounds h x).1] :
    1-z-tail h x ≤ ramp x)]
  ring

omit [MeasurableSpace α] in
theorem fine_only_bound (he : 0 ≤ ε) (hh : 10 ≤ H) (hn : 0 < n)
    (ht : n*ε ≤ 2*H) (v : α) :
    rest ε H (fun _ : Fin n => v) ≤ exp (13 + H - n*ε) := by
  rw [unanimous_rest ε H v hn, max_eq_left (show n*ε/2 ≤ H by linarith)]
  have hz := layer_nonneg (show 0 ≤ threshold ε H n by linarith [(threshold_bounds ε hh n).1])
    (show 0 ≤ (n:ℝ)*ε by positivity)
  by_cases hx : 12 ≤ n*ε-H-1
  · rw [atom_tail hz hx]
    apply (min_le_right _ _).trans
    apply max_le (exp_pos _).le
    rw [show 12-(n*ε-H-1) = 13+H-n*ε by ring]
    linarith [exp_pos (-(threshold ε H n))]
  · have h1 := one_le_exp_iff.mpr (show 0 ≤ 13+H-n*ε by linarith)
    unfold atom fine
    have := tail_bounds (threshold ε H n) (n*ε-H-1)
    have h2 : 0 ≤ ramp (n*ε-H-1) := le_max_left _ _
    rcases min_choice (ramp (n*ε-H-1))
      (1-layer (threshold ε H n) (n*ε)-tail (threshold ε H n) (n*ε-H-1)) with h | h <;>
      rw [h] <;> linarith

omit [MeasurableSpace α] in
theorem exact_rest (he : 0 ≤ ε) (hh : 10 ≤ H) (ht : 2*H+31 ≤ n*ε) (v : α) :
    rest ε H (fun _ : Fin n => v) = 0 := by
  have hn : 0 < n := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at ht; linarith
  have hz := layer_nonneg (show 0 ≤ threshold ε H n by linarith [(threshold_bounds ε hh n).1])
    (show 0 ≤ (n:ℝ)*ε by positivity)
  rw [unanimous_rest ε H v hn, max_eq_right (show H ≤ n*ε/2 by linarith),
    atom_tail hz (by linarith)]
  have hs : exp (12-(n*ε-n*ε/2-1)) ≤ exp (-(threshold ε H n))/4 := by
    have h1 : (4 : ℝ) ≤ exp 2 := by
      rw [show (2 : ℝ) = 1+1 by norm_num, exp_add]
      nlinarith [exp_one_gt_d9]
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
    apply (mul_le_mul_of_nonneg_left h1 (exp_pos _).le).trans
    rw [← exp_add, exp_le_exp, threshold, max_eq_right (by linarith : H ≤ n*ε/2-15)]
    linarith
  rw [tail, max_eq_left (sub_nonpos.mpr hs), min_eq_right (by norm_num : (0:ℝ) ≤ 2/5)]

theorem exact_recovery (he : 0 ≤ ε) (he' : ε ≤ 1) (hh : 10 ≤ H)
    (ht : 2*H+31 ≤ n*ε) (o : α) :
    ProbApproxDP (activate ε H o : (Fin n → α) → Measure α) Replace ε (budget ε H) ∧
    ∀ v : α, activate ε H o (fun _ : Fin n => v) = Measure.dirac v := by
  refine ⟨activate_private he he' hh o, fun v => ?_⟩
  have hn : 0 < n := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at ht; linarith
  have hr := exact_rest he hh ht v
  have hw : weight ε H (fun _ : Fin n => v) v = 1 := by
    let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    simp [rest, mass, support, Finset.image_const Finset.univ_nonempty] at hr
    unfold weight
    linarith
  rw [unanimous_law ε H o v hn, hr, hw]
  simp [point]

section Paths
variable {β : Type} {R : β → β → Prop} {M : β → Measure α} {δ : ℝ}

lemma event_step (hp : ProbApproxDP M R ε δ) {a b : β} (hab : R a b)
    {A : Set α} (ha : MeasurableSet A) :
    (M a).real A ≤ exp ε * (M b).real A + δ := by
  let : IsProbabilityMeasure (M b) := hp.1 b
  have h := ENNReal.toReal_mono (by finiteness) (hp.2.2.2 a b hab A ha)
  rw [ENNReal.toReal_add (by finiteness) ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (exp_pos ε).le, ENNReal.toReal_ofReal hp.2.2.1] at h
  exact h

theorem path_product {p : ℕ → ℝ} {Δ : ℝ} (hd : 0 ≤ Δ) (he : ε ≤ 1)
    (hs : ∀ i < n, p (i+1) + Δ ≤ exp ε * (p i + Δ) ∧
      1 - p i + Δ ≤ exp ε * (1 - p (i+1) + Δ))
    (h0 : p 0 ≤ 1/2) (hn : 1/2 < p n) :
    1/4 ≤ exp (n*ε+1) * (p 0+Δ) * (1-p n+Δ) := by
  have hf (i : ℕ) (hi : i ≤ n) : p i + Δ ≤ exp (i*ε) * (p 0+Δ) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ, add_mul, one_mul, exp_add, mul_comm (exp (i*ε)), mul_assoc]
      exact (hs i hi).1.trans (mul_le_mul_of_nonneg_left (ih (by omega)) (exp_pos _).le)
  have aux (i : ℕ) (hi : i ≤ n) (hp : 1/2 < p i) :
      1/4 ≤ exp (i*ε+1) * (p 0+Δ) * (1-p i+Δ) := by
    induction i with
    | zero => linarith
    | succ i ih =>
      have hi' : i < n := hi
      have hv := hf (i+1) hi
      have hw : 0 < p 0 + Δ := pos_of_mul_pos_right (by linarith :
        0 < exp (↑(i+1)*ε) * (p 0+Δ)) (exp_pos _).le
      have ht := (hs i hi').2
      by_cases hk : 1/2 < p i
      · have hb := mul_le_mul_of_nonneg_left ht (show 0 ≤ exp (i*ε+1)*(p 0+Δ) by positivity)
        rw [show (↑(i+1) : ℝ)*ε+1 = i*ε+1+ε by push_cast; ring, exp_add]
        linarith [ih hi'.le hk]
      · have hq : 1/2 ≤ exp ε * (1-p (i+1)+Δ) := by linarith
        have hr : 0 < 1-p (i+1)+Δ := pos_of_mul_pos_right (by linarith :
          0 < exp ε * (1-p (i+1)+Δ)) (exp_pos _).le
        have hu := mul_le_mul (show 1/2 ≤ exp (↑(i+1)*ε)*(p 0+Δ) by linarith)
          (hq.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr he) hr.le))
          (by norm_num) (by positivity)
        rw [exp_add]
        linarith
  exact aux n le_rfl hn

def splice {m : Fin n → ℕ} (a b : Reports m β) (k : ℕ) : Reports m β :=
  fun i => if i.val < k then b i else a i

lemma splice_adj {m : Fin n → ℕ} (a b : Reports m β) {i : ℕ} (hi : i < n) :
    Replace (splice a b i) (splice a b (i+1)) := by
  refine ⟨⟨i,hi⟩, fun j hj => ?_⟩
  have hne : j.val ≠ i := fun h => hj (Fin.ext h)
  simp only [splice, show j.val < i+1 ↔ j.val < i by omega]

theorem replacement_path {m : Fin n → ℕ} {Q : Reports m β → Measure α}
    (hp : ProbApproxDP Q Replace ε δ) (he : ε ≤ 1)
    {Δ : ℝ} (hd : 0 ≤ Δ) (hb : δ ≤ (exp ε - 1)*Δ)
    (a b : Reports m β) {A : Set α} (ha : MeasurableSet A)
    (h0 : (Q a).real A ≤ 1/2) (hn : 1/2 < (Q b).real A) :
    1/4 ≤ exp (n*ε+1) * ((Q a).real A+Δ) * (1-(Q b).real A+Δ) := by
  let p := fun i => (Q (splice a b i)).real A
  have hpa : p 0 = (Q a).real A := by unfold p; rw [show splice a b 0 = a by funext j; simp [splice]]
  have hpb : p n = (Q b).real A := by unfold p; rw [show splice a b n = b by funext j; simp [splice]]
  rw [← hpa, ← hpb]
  apply path_product hd he _ (hpa.trans_le h0) (hn.trans_eq hpb.symm)
  intro i hi
  have ha' := splice_adj a b hi
  let : IsProbabilityMeasure (Q (splice a b i)) := hp.1 _
  let : IsProbabilityMeasure (Q (splice a b (i+1))) := hp.1 _
  have hf := event_step hp ha'.symm ha
  have hg := event_step hp ha' ha.compl
  rw [probReal_compl_eq_one_sub ha, probReal_compl_eq_one_sub ha] at hg
  unfold p
  constructor <;> linarith
end Paths

section Geometry
open Metric Module
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [Nontrivial V]

omit [Nontrivial V] in
lemma average_ball (μ : Measure V) [IsProbabilityMeasure μ] {r : ℝ}
    (hr : 0 < r) (hr' : r ≤ 1) (hi : Integrable (fun y => dist y (0:V)) μ)
    (w : V) (hw : ‖w‖ = 3/4) (ν : Measure V) [ν.IsAddHaarMeasure] :
    IntegrableOn (fun v => μ.real (ball v (r/4))) (ball w (1/4)) ν ∧
    (∫ v in ball w (1/4), μ.real (ball v (r/4)) ∂ν) ≤
      ν.real (ball w (1/4)) * r ^ finrank ℝ V * 4 * (∫ y, dist y (0:V) ∂μ) := by
  let B := ball w (1/4)
  let : IsFiniteMeasure (ν.restrict B) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  let f := fun v y : V => if dist y v < r/4 then (1:ℝ) else 0
  have hf : Integrable (Function.uncurry f) ((ν.restrict B).prod μ) := by
    have hm : MeasurableSet {p : V × V | dist p.2 p.1 < r/4} :=
      measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const
    exact (integrable_const (1:ℝ)).indicator hm
  have heq (v : V) : (∫ y, f v y ∂μ) = μ.real (ball v (r/4)) := by
    change (∫ y, (ball v (r/4)).indicator (fun _ => (1:ℝ)) y ∂μ) = _
    rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_one]
  have hub (y : V) : (∫ v in B, f v y ∂ν) ≤
      (ν.real B * r ^ finrank ℝ V * 4) * dist y 0 := by
    have hfy : (fun v => f v y) = (ball y (r/4)).indicator (fun _ => (1:ℝ)) := by
      funext v
      simp only [f, Set.indicator, mem_ball, dist_comm v y]
    simp_rw [show ∀ v, f v y = (ball y (r/4)).indicator (fun _ => (1:ℝ)) v from
      fun v => congrFun hfy v]
    rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_restrict_apply measurableSet_ball]
    by_cases h : 1/4 ≤ dist y 0
    · have hvol : ν.real (ball y (r/4)) = ν.real B * r ^ finrank ℝ V := by
        unfold B
        rw [Measure.addHaar_real_ball_center ν w, measureReal_def, measureReal_def,
          show r/4 = r*(1/4) by ring, Measure.addHaar_ball_mul_of_pos ν y hr,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), mul_comm]
      apply (measureReal_mono Set.inter_subset_left measure_ball_lt_top.ne).trans
      rw [hvol]
      nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ ν.real B*r^finrank ℝ V by positivity)]
    · have hempty : ball y (r/4) ∩ B = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        rintro v ⟨hv,hv'⟩
        change dist v y < r/4 at hv
        change dist v w < 1/4 at hv'
        linarith [dist_triangle w v (0:V), dist_triangle v y (0:V), dist_comm w v, dist_zero_right w]
      rw [hempty, measureReal_empty]
      positivity
  have hhi := integral_mono hf.integral_prod_right (hi.const_mul
    (ν.real B*r^finrank ℝ V*4)) hub
  rw [integral_const_mul] at hhi
  simp only [Function.uncurry] at hhi
  simp_rw [← heq]
  refine ⟨hf.integral_prod_left, ?_⟩
  rw [integral_integral_swap hf]
  exact hhi

lemma multi_ball (μ : Measure V) [IsProbabilityMeasure μ] {c : ℝ}
    (hi : Integrable (fun y => dist y (0:V)) μ)
    (N : ℕ) (r : ℕ → ℝ) (hr : ∀ i, 0 < r i) (hr' : ∀ i, r i ≤ 1)
    (hc : N * 4 * (∫ y, dist y (0:V) ∂μ) < c) :
    ∃ v : V, ‖v‖ ≤ 1 ∧
      ∑ i ∈ Finset.range N, μ.real (ball v (r i/4)) / (r i)^finrank ℝ V ≤ c := by
  obtain ⟨w, hw⟩ := exists_norm_eq V (show (0:ℝ) ≤ 3/4 by norm_num)
  let ν : Measure V := Measure.addHaar
  let B := ball w (1/4)
  have hB : MeasurableSet B := measurableSet_ball
  let : IsFiniteMeasure (ν.restrict B) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  have hpos : 0 < ν.real B := ENNReal.toReal_pos (measure_ball_pos ν w
    (by norm_num : (0:ℝ) < 1/4)).ne' measure_ball_lt_top.ne
  let g := fun i v => μ.real (ball v (r i/4)) / (r i)^finrank ℝ V
  have hg (i : ℕ) (_ : i ∈ Finset.range N) : Integrable (g i) (ν.restrict B) :=
    (average_ball μ (hr i) (hr' i) hi w hw ν).1.div_const _
  by_contra! h
  have hlo : (∫ _ in B, c ∂ν) ≤ ∫ v in B, ∑ i ∈ Finset.range N, g i v ∂ν := by
    apply setIntegral_mono_on (integrable_const c) (integrable_finsetSum _ hg) hB
    intro v hv
    apply (h v _).le
    change dist v w < 1/4 at hv
    linarith [dist_triangle v w (0:V), dist_zero_right w, dist_zero_right v]
  rw [setIntegral_const, smul_eq_mul, integral_finsetSum _ hg] at hlo
  have hb (i : ℕ) : (∫ v in B, g i v ∂ν) ≤ ν.real B * 4 * (∫ y, dist y (0:V) ∂μ) := by
    unfold g
    rw [integral_div, div_le_iff₀ (pow_pos (hr i) _)]
    exact (average_ball μ (hr i) (hr' i) hi w hw ν).2.trans_eq (by unfold B; ring)
  have hhi := hlo.trans (Finset.sum_le_sum fun i _ => hb i)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hhi
  linarith [mul_lt_mul_of_pos_left hc hpos]

lemma small_ball (μ : Measure V) [IsProbabilityMeasure μ] {r c : ℝ}
    (hr : 0 < r) (hr' : r ≤ 1) (hi : Integrable (fun y => dist y (0:V)) μ)
    (hc : 4 * (∫ y, dist y (0:V) ∂μ) * r ^ finrank ℝ V < c) :
    ∃ v : V, ‖v‖ ≤ 1 ∧ μ.real (ball v (r/4)) ≤ c := by
  obtain ⟨v,hv,hp⟩ := multi_ball μ hi 1 (fun _ => r) (fun _ => hr) (fun _ => hr')
    (c := c/r^finrank ℝ V) (by rw [lt_div_iff₀ (pow_pos hr _)]; simpa using hc)
  simp only [Finset.sum_range_one] at hp
  exact ⟨v,hv,(div_le_div_iff_of_pos_right (pow_pos hr _)).mp hp⟩

end Geometry

def L (T H : ℝ) := min T H - T/2
def F (T H : ℝ) := T - min T H
def scale (d : ℕ) (T H : ℝ) := exp (-2 * L T H / (d+1))
def rate (d : ℕ) (T H : ℝ) :=
  if d = 1 then exp (-T/2) * √(1+L T H) else exp (-F T H) * scale d T H

theorem regime_one {d : ℕ} (hd : 2 ≤ d) {T : ℝ} (ht : T ≤ H) :
    rate d T H = exp (-T/(d+1)) := by
  rw [rate, ite_eq_right (by omega : d ≠ 1), scale, ← exp_add]
  unfold F L
  rw [min_eq_left ht]
  congr 1
  ring

theorem regime_two {d : ℕ} (hd : 2 ≤ d) {T : ℝ} (ht : H ≤ T) :
    rate d T H = exp (-(d*T-(d-1)*H)/(d+1)) := by
  rw [rate, ite_eq_right (by omega : d ≠ 1), scale, ← exp_add]
  unfold F L
  rw [min_eq_right ht]
  congr 1
  field_simp
  ring

lemma scale_identity (d : ℕ) (T H : ℝ) :
    exp (-F T H) * scale d T H * scale d T H ^ d = exp (-min T H) := by
  unfold scale F L
  rw [← exp_natCast_mul, ← exp_add, ← exp_add]
  congr 1
  field_simp
  ring

lemma path_risk {T p q : ℝ} (hh : 10 ≤ H) (ht : T ≤ 2*H-10)
    (hp : p ≤ exp (-min T H)/4) (hq : q ≤ 1)
    (hb : 1/4 ≤ exp (T+1)*(p+exp (-H))*(1-q+exp (-H))) :
    exp (-F T H)/32 ≤ 1-q := by
  have ha : exp (-H) ≤ exp (-F T H)/100 := by
    have hu : 10 ≤ H-F T H := by unfold F; cases min_choice T H <;> grind
    have hw := mul_le_mul_of_nonneg_left (small_exp hu) (exp_pos (-F T H)).le
    rw [← exp_add, show -F T H + -(H-F T H) = -H by ring] at hw
    linarith
  have hc : exp (-H) ≤ exp (-min T H) := exp_le_exp.mpr (neg_le_neg (min_le_right _ _))
  have hd : exp (T+1) * exp (-min T H) * exp (-F T H) = exp 1 := by
    rw [← exp_add, ← exp_add]; unfold F; ring_nf
  by_contra! h
  have hp' : p+exp (-H) ≤ 2 * exp (-min T H) := by linarith [exp_pos (-min T H)]
  have hq' : 1-q+exp (-H) ≤ exp (-F T H)/24 := by linarith [exp_pos (-F T H)]
  have hnn : 0 ≤ 1-q+exp (-H) := by linarith [exp_pos (-H)]
  have hh' := mul_le_mul hp' hq' hnn (by positivity)
  linarith [mul_le_mul_of_nonneg_left hh' (exp_pos (T+1)).le, exp_one_lt_d9]

section Consensus
open Metric Module
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V]

abbrev UnitBall (V : Type) [NormedAddCommGroup V] := {v : V // ‖v‖ ≤ 1}

def constantData (m : Fin n → ℕ) (v : UnitBall V) : Reports m (UnitBall V) :=
  fun _ _ => v

def Accurate {m : Fin n → ℕ} (M : Reports m (UnitBall V) → Measure V) (a : ℝ) : Prop :=
  ∀ v : UnitBall V, Integrable (fun y => dist y v.val) (M (constantData m v)) ∧
    (∫ y, dist y v.val ∂M (constantData m v)) ≤ a

omit [NormedSpace ℝ V] in
lemma error_tail (μ : Measure V) [IsProbabilityMeasure μ] {v : V}
    (hi : Integrable (fun y => dist y v) μ) (r : ℝ) :
    (1-μ.real (ball v r))*r ≤ ∫ y, dist y v ∂μ := by
  rw [← probReal_compl_eq_one_sub measurableSet_ball, ← smul_eq_mul, ← setIntegral_const,
    ← integral_indicator measurableSet_ball.compl]
  apply integral_mono ((integrable_const r).indicator measurableSet_ball.compl) hi
  intro y
  by_cases h : y ∈ ball v r
  · simp [h, dist_nonneg]
  · rw [Set.indicator_of_mem (Set.mem_compl h)]
    exact le_of_not_gt h

variable [FiniteDimensional ℝ V] [Nontrivial V]

theorem consensus_lower {m : Fin n → ℕ} {M : Reports m (UnitBall V) → Measure V}
    {a δ : ℝ} (hp : ProbApproxDP M Replace ε δ) (he : ε ≤ 1) (hh : 10 ≤ H)
    (hb : δ ≤ budget ε H) (ht : n*ε ≤ 2*H-10) (hu : Accurate M a) :
    exp (-F (n*ε) H) * scale (finrank ℝ V) (n*ε) H / 128 ≤ a := by
  let T := (n : ℝ)*ε
  let d := finrank ℝ V
  let r := scale d T H
  have ht0 : 0 ≤ T := mul_nonneg (Nat.cast_nonneg _) hp.2.1
  have ht' : T ≤ 2*H-10 := ht
  have hl : 0 ≤ L T H := sub_nonneg.mpr (le_min (by linarith) (by linarith))
  have hr : 0 < r := exp_pos _
  have hr' : r ≤ 1 := exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (by linarith : -2 * L T H ≤ 0) (by positivity))
  let o : UnitBall V := ⟨0, by simp⟩
  let μ := M (constantData m o)
  let : IsProbabilityMeasure μ := hp.1 _
  have ho : Integrable (fun y => dist y (0:V)) μ ∧ (∫ y, dist y (0:V) ∂μ) ≤ a := hu o
  change exp (-F T H)*r/128 ≤ a
  by_contra! h
  have hc : 4 * (∫ y, dist y (0:V) ∂μ) * r ^ d < exp (-min T H)/4 := by
    have hs : exp (-F T H)*r*r^d = exp (-min T H) := scale_identity d T H
    linarith [mul_lt_mul_of_pos_right (ho.2.trans_lt h) (pow_pos hr d), exp_pos (-min T H)]
  obtain ⟨v,hv,hp0⟩ := small_ball μ hr hr' ho.1 hc
  let w : UnitBall V := ⟨v,hv⟩
  let ν := M (constantData m w)
  let : IsProbabilityMeasure ν := hp.1 _
  have hq : exp (-F T H)/32 ≤ 1 - ν.real (ball v (r/4)) := by
    by_cases hq : 1/2 < ν.real (ball v (r/4))
    · have h0 : μ.real (ball v (r/4)) ≤ 1/2 := by
        linarith [exp_le_one_iff.mpr (show -min T H ≤ 0 by
          exact neg_nonpos.mpr (le_min ht0 (by linarith)))]
      exact path_risk hh ht' hp0 (by rw [← probReal_univ (μ := ν)]; exact measureReal_mono (Set.subset_univ _)) (replacement_path hp he (exp_pos (-H)).le hb (constantData m o) (constantData m w) measurableSet_ball h0 hq)
    · have h1 := exp_le_one_iff.mpr (show -F T H ≤ 0 from neg_nonpos.mpr
        (sub_nonneg.mpr (min_le_left _ _)))
      linarith
  have htail : (1-ν.real (ball v (r/4)))*(r/4) ≤ a :=
    (error_tail ν (hu w).1 _).trans (hu w).2
  linarith [mul_le_mul_of_nonneg_right hq hr.le]

theorem two_regime_lower {m : Fin n → ℕ} {M : Reports m (UnitBall V) → Measure V}
    {a δ : ℝ} (hd : 2 ≤ finrank ℝ V) (hp : ProbApproxDP M Replace ε δ)
    (he : ε ≤ 1) (hh : 10 ≤ H) (hb : δ ≤ budget ε H)
    (ht : n*ε ≤ 2*H-10) (hu : Accurate M a) :
    rate (finrank ℝ V) (n*ε) H / 128 ≤ a := by
  rw [rate, ite_eq_right (by omega : finrank ℝ V ≠ 1)]
  exact consensus_lower hp he hh hb ht hu

end Consensus

def radius (i : ℕ) := exp (-(i:ℝ))

lemma radius_pos (i : ℕ) : 0 < radius i := exp_pos _
lemma radius_le (i : ℕ) : radius i ≤ 1 := exp_le_one_iff.mpr (by simp)

lemma geometric_tail (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∑ i ∈ Finset.range N, (if radius i/4 ≤ t then radius i/4 else 0) ≤ 2*t := by
  suffices ∑ i ∈ Finset.range N, (if radius i/4 ≤ t then radius i/4 else 0) ≤
      2 * max 0 (t - radius N/4) by
    exact this.trans (by linarith [max_le ht (show t - radius N/4 ≤ t by linarith [radius_pos N])])
  induction N with
  | zero => simp
  | succ N ih =>
    have h : 2*radius (N+1) ≤ radius N := by
      unfold radius
      push_cast
      have hw := mul_le_mul_of_nonneg_right (show 2 ≤ exp 1 by linarith [exp_one_gt_d9])
        (exp_pos (-(↑N+1))).le
      rw [← exp_add, show 1 + -(↑N+1 : ℝ) = -↑N by ring] at hw
      exact hw
    rw [Finset.sum_range_succ]
    split_ifs with hc
    · rw [max_eq_right (sub_nonneg.mpr hc)] at ih
      linarith [le_max_right (0:ℝ) (t-radius (N+1)/4)]
    · rw [max_eq_left (by linarith : t-radius N/4 ≤ 0)] at ih
      linarith [le_max_left (0:ℝ) (t-radius (N+1)/4)]

lemma multi_tail {V : Type} [MetricSpace V] [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [IsProbabilityMeasure μ] {v : V}
    (hi : Integrable (fun y => dist y v) μ) (N : ℕ) :
    ∑ i ∈ Finset.range N, (1-μ.real (Metric.ball v (radius i/4))) * (radius i/4) ≤
      2 * ∫ y, dist y v ∂μ := by
  let g := fun i => (Metric.ball v (radius i/4))ᶜ.indicator (fun _ => radius i/4)
  have hg (i : ℕ) (_ : i ∈ Finset.range N) : Integrable (g i) μ :=
    (integrable_const _).indicator measurableSet_ball.compl
  have heq (i : ℕ) : (1-μ.real (Metric.ball v (radius i/4))) * (radius i/4) =
      ∫ y, g i y ∂μ := by
    unfold g
    rw [integral_indicator measurableSet_ball.compl, setIntegral_const, smul_eq_mul,
      probReal_compl_eq_one_sub measurableSet_ball]
  simp_rw [heq]
  rw [← integral_finsetSum _ hg, ← integral_const_mul]
  apply integral_mono (integrable_finsetSum _ hg) (hi.const_mul 2)
  intro y
  simpa only [g, Set.indicator, Set.mem_compl_iff, Metric.mem_ball, not_lt] using
    geometric_tail N (dist_nonneg (x := y) (y := v))

lemma radius_cost {p q r u b Δ : ℝ} (N : ℕ)
    (hu : 0 < u) (hr : 0 < r) (hr' : r ≤ 1) (hur : u ≤ r)
    (hu' : u ≤ b) (hb : b ≤ 1/2) (hb' : b^2 = N*u^2)
    (hd0 : 0 ≤ Δ) (hd : Δ ≤ u*r) (hd' : b*Δ ≤ u^2/100)
    (hp : 0 ≤ p) (hq : q ≤ 1)
    (hpath : p ≤ 1/2 → 1/2 < q → u^2/12 ≤ (p+Δ)*(1-q+Δ)) :
    b/128 ≤ p/r + N*((1-q)*(r/4)) := by
  have hn : 0 < b := hu.trans_le hu'
  have hf : 0 ≤ 1-q := by linarith
  by_cases h : b*r ≤ p
  · have := (le_div_iff₀ hr).mpr h
    linarith [show 0 ≤ (N:ℝ)*((1-q)*(r/4)) by positivity]
  have hw : u^2/32 ≤ b*r*(1-q) := by
    by_cases hq' : 1/2 < q
    · have h1 := hpath (by nlinarith) hq'
      have h2 : p+Δ ≤ 2*b*r := by nlinarith
      linarith [mul_le_mul_of_nonneg_right h2 (add_nonneg hf hd0),
        mul_le_mul_of_nonneg_left hr' (mul_nonneg hn.le hd0), sq_nonneg u]
    · have hl := mul_le_mul hu' hur hu.le hn.le
      linarith [mul_le_mul_of_nonneg_left (show 1/2 ≤ 1-q by linarith) (mul_pos hn hr).le,
        sq_nonneg u]
  apply le_of_mul_le_mul_left _ hn
  linarith [mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α := ℝ) N),
    mul_nonneg hn.le (div_nonneg hp hr.le)]

lemma sqrt_scales {T : ℝ} (hl : 20 ≤ L T H) (hN : (n : ℝ) ≤ L T H/2) :
    exp (-T/2)*√(n:ℝ) ≤ 1/2 ∧
    exp (-T/2)*√(n:ℝ)*exp (-H) ≤ exp (-T/2)^2/100 := by
  have ht : L T H ≤ T/2 := by unfold L; linarith [min_le_left T H]
  have hh : L T H ≤ H-T/2 := by unfold L; linarith [min_le_right T H]
  have hs : √(n:ℝ) ≤ exp (L T H/2) := by
    have := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
    nlinarith [add_one_le_exp (L T H/2), sq_nonneg (√(n:ℝ)-1)]
  have he := small_exp (show 10 ≤ L T H/2 by linarith)
  have hc := mul_le_mul_of_nonneg_left hs (exp_pos (-T/2)).le
  rw [← exp_add] at hc
  constructor
  · linarith [hc.trans (exp_le_exp.mpr (show -T/2+L T H/2 ≤ -(L T H/2) by linarith))]
  · have hw := mul_le_mul_of_nonneg_right hc (exp_pos (-H)).le
    rw [← exp_add] at hw
    have hu := mul_le_mul_of_nonneg_left he (exp_pos (-T)).le
    rw [← exp_add] at hu
    rw [sq, ← exp_add, show -T/2+-T/2 = -T by ring]
    linarith [hw.trans (exp_le_exp.mpr (show -T/2+L T H/2+-H ≤ -T+-(L T H/2) by linarith))]

lemma path_unscale {T x : ℝ} (h : 1/4 ≤ exp (T+1)*x) : exp (-T/2)^2/12 ≤ x := by
  have hx : 0 ≤ x := by
    by_contra! h'
    linarith [mul_neg_of_pos_of_neg (exp_pos (T+1)) h']
  have hh := mul_le_mul_of_nonneg_left h (exp_pos (-T)).le
  rw [← mul_assoc (exp (-T)), ← exp_add, show -T+(T+1) = 1 by ring] at hh
  rw [sq, ← exp_add, show -T/2+-T/2 = -T by ring]
  linarith [mul_le_mul_of_nonneg_right exp_one_lt_d9.le hx]

section OneDimension
open Metric Module
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] [Nontrivial V]

theorem multiradius_lower {m : Fin n → ℕ} {M : Reports m (UnitBall V) → Measure V}
    {a δ : ℝ} (hd : finrank ℝ V = 1) (hp : ProbApproxDP M Replace ε δ)
    (he : ε ≤ 1) (hb : δ ≤ budget ε H) (hl : 20 ≤ L (n*ε) H) (hu : Accurate M a) :
    rate 1 (n*ε) H / 4096 ≤ a := by
  let T := (n : ℝ)*ε
  let N := ⌊L T H/2⌋₊
  let u := exp (-T/2)
  let b := u * √(N:ℝ)
  change 20 ≤ L T H at hl
  have hN : (N:ℝ) ≤ L T H/2 := Nat.floor_le (by linarith)
  have hN' : L T H/2 < (N:ℝ)+1 := Nat.lt_floor_add_one _
  have hn : 1 ≤ (N:ℝ) := by linarith
  have hu0 : 0 < u := exp_pos _
  have hub : u ≤ b := le_mul_of_one_le_right hu0.le (Real.one_le_sqrt.mpr hn)
  have hb2 : b^2 = N*u^2 := by unfold b; rw [mul_pow, Real.sq_sqrt (by positivity), mul_comm]
  have hsc := sqrt_scales hl hN
  have ht : L T H ≤ T/2 := by unfold L; linarith [min_le_left T H]
  have hh : L T H ≤ H-T/2 := by unfold L; linarith [min_le_right T H]
  let o : UnitBall V := ⟨0, by simp⟩
  let μ := M (constantData m o)
  let : IsProbabilityMeasure μ := hp.1 _
  have ho : Integrable (fun y => dist y (0:V)) μ ∧ (∫ y, dist y (0:V) ∂μ) ≤ a := hu o
  have hrate : rate 1 T H ≤ 2*b := by
    have hs : √(1+L T H) ≤ 2*√(N:ℝ) := by
      nlinarith [Real.sq_sqrt (show 0 ≤ 1+L T H by linarith),
        Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) N), Real.sqrt_nonneg (N:ℝ)]
    simp only [rate, ↓reduceIte]
    change u*_ ≤ 2*(u*_ )
    linarith [mul_le_mul_of_nonneg_left hs hu0.le]
  by_contra! h
  change a < rate 1 T H/4096 at h
  have ha : a < b/2048 := by linarith
  obtain ⟨v,hv,hp0⟩ := multi_ball μ ho.1 N radius radius_pos radius_le
    (c := N*b/512) (by linarith [mul_lt_mul_of_pos_left (ho.2.trans_lt ha) (show 0 < (N:ℝ) by linarith)])
  simp only [hd, pow_one] at hp0
  let w : UnitBall V := ⟨v,hv⟩
  let ν := M (constantData m w)
  let : IsProbabilityMeasure ν := hp.1 _
  have hf (i : ℕ) (hi : i ∈ Finset.range N) :
      b/128 ≤ μ.real (ball v (radius i/4))/radius i +
        N*((1-ν.real (ball v (radius i/4)))*(radius i/4)) := by
    have hi' : (i:ℝ) < N := by exact_mod_cast Finset.mem_range.mp hi
    have hur : u ≤ radius i := exp_le_exp.mpr (by linarith)
    have hΔ : exp (-H) ≤ u * radius i := by
      unfold u radius
      rw [← exp_add, exp_le_exp]
      linarith
    apply radius_cost N hu0 (radius_pos i) (radius_le i) hur hub hsc.1 hb2
      (exp_pos (-H)).le hΔ hsc.2 measureReal_nonneg
      (by rw [← probReal_univ (μ := ν)]; exact measureReal_mono (Set.subset_univ _))
    intro hp' hq'
    apply path_unscale
    rw [← mul_assoc]
    exact replacement_path hp he (exp_pos (-H)).le hb (constantData m o) (constantData m w)
      measurableSet_ball hp' hq'
  have hs := Finset.sum_le_sum hf
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum] at hs
  have htail := (multi_tail ν (hu w).1 N).trans (mul_le_mul_of_nonneg_left (hu w).2
    (by norm_num : (0:ℝ) ≤ 2))
  linarith [mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg (α := ℝ) N),
    mul_lt_mul_of_pos_left ha (show 0 < (N:ℝ) by linarith), mul_pos
      (show 0 < (N:ℝ) by linarith) (hu0.trans_le hub)]

theorem one_dimensional_lower {m : Fin n → ℕ} {M : Reports m (UnitBall V) → Measure V}
    {a δ : ℝ} (hd : finrank ℝ V = 1) (hp : ProbApproxDP M Replace ε δ)
    (he : ε ≤ 1) (hh : 10 ≤ H) (hb : δ ≤ budget ε H)
    (ht : n*ε ≤ 2*H-10) (hu : Accurate M a) :
    rate 1 (n*ε) H / 4096 ≤ a := by
  by_cases hl : 20 ≤ L (n*ε) H
  · exact multiradius_lower hd hp he hb hl hu
  have hc := consensus_lower hp he hh hb ht hu
  rw [hd, scale, ← exp_add, show -F (n*ε) H + -2*L (n*ε) H/((↑(1:ℕ):ℝ)+1) =
    -(n*ε)/2 by unfold F L; push_cast; ring] at hc
  have hs : √(1+L (n*ε) H) ≤ 32 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  simp only [rate, ↓reduceIte]
  linarith [mul_le_mul_of_nonneg_left hs (exp_pos (-(n*ε)/2)).le]

end OneDimension

section Profile
variable {V : Type} [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]
  {m : Fin n → ℕ}

def firstReport (hm : ∀ i, 0 < m i) (D : Reports m (UnitBall V)) (i : Fin n) : V :=
  (D i ⟨0,hm i⟩).val

def profileLaw (ε H : ℝ) (hm : ∀ i, 0 < m i) (D : Reports m (UnitBall V)) :=
  activate ε H (0:V) (firstReport hm D)

omit [MeasurableSpace V] [BorelSpace V] in
lemma firstReport_adj (hm : ∀ i, 0 < m i) {D D' : Reports m (UnitBall V)}
    (had : Replace D D') : Replace (firstReport hm D) (firstReport hm D') := by
  obtain ⟨i,hi⟩ := had
  exact ⟨i, fun j hj => by unfold firstReport; rw [hi j hj]⟩

omit [BorelSpace V] in
theorem profile_private (he : 0 ≤ ε) (he' : ε ≤ 1) (hh : 10 ≤ H) (hm : ∀ i, 0 < m i) :
    ProbApproxDP (profileLaw ε H hm : Reports m (UnitBall V) → Measure V)
      Replace ε (budget ε H) := by
  have hp := activate_private (n := n) he he' hh (0:V)
  exact ⟨fun _ => hp.1 _, hp.2.1, hp.2.2.1, fun _ _ had =>
    hp.2.2.2 _ _ (firstReport_adj hm had)⟩

theorem profile_utility (he : 0 ≤ ε) (hh : 10 ≤ H) (hn : 0 < n) (hm : ∀ i, 0 < m i)
    {a : ℝ} (ha : ∀ v : UnitBall V, rest ε H (fun _ : Fin n => v.val) ≤ a) :
    Accurate (profileLaw ε H hm : Reports m (UnitBall V) → Measure V) a := by
  intro v
  change Integrable _ (activate ε H (0:V) (fun _ : Fin n => v.val)) ∧
    (∫ y, dist y v.val ∂activate ε H (0:V) (fun _ : Fin n => v.val)) ≤ a
  constructor
  · rw [unanimous_law ε H _ _ hn]
    apply Integrable.add_measure
    all_goals
      apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
      exact integrable_dirac (by simp)
  · rw [unanimous_error he hh _ _ hn, dist_zero_left]
    exact (mul_le_of_le_one_right (rest_nonneg he hh _ (0:V)) v.property).trans (ha v)

theorem profile_exact (he : 0 ≤ ε) (he' : ε ≤ 1) (hh : 10 ≤ H)
    (ht : 2*H+31 ≤ n*ε) (hm : ∀ i, 0 < m i) :
    ProbApproxDP (profileLaw ε H hm : Reports m (UnitBall V) → Measure V)
      Replace ε (budget ε H) ∧ Accurate (profileLaw ε H hm : Reports m (UnitBall V) → Measure V) 0 :=
  ⟨profile_private he he' hh hm, profile_utility he hh
    (by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at ht; linarith)
    hm (fun v => (exact_rest he hh ht v.val).le)⟩

omit [MeasurableSpace α] in
lemma rest_le_one (he : 0 ≤ ε) (hh : 10 ≤ H) (D : Fin n → α) : rest ε H D ≤ 1 := by
  unfold rest
  linarith [(total_bounds he hh D).1, Finset.sum_nonneg
    (s := support D) (fun v _ => gain_nonneg he hh D v)]

theorem short_upper {d : ℕ} (he : 0 ≤ ε) (hh : 10 ≤ H) (hn : 0 < n)
    (hm : ∀ i, 0 < m i) (ht : n*ε ≤ 2*H) (hl : L (n*ε) H ≤ 10*d) :
    Accurate (profileLaw ε H hm : Reports m (UnitBall V) → Measure V)
      (exp 33 * rate d (n*ε) H) := by
  apply profile_utility he hh hn hm
  intro v
  have hw : rest ε H (fun _ : Fin n => v.val) ≤ exp (13-F (n*ε) H) := by
    rcases le_total (n*ε) H with h | h
    · unfold F
      rw [min_eq_left h, sub_self, sub_zero]
      exact (rest_le_one he hh _).trans (one_le_exp_iff.mpr (by norm_num))
    · unfold F
      rw [min_eq_right h, show 13-(n*ε-H) = 13+H-n*ε by ring]
      exact fine_only_bound he hh hn ht _
  apply hw.trans
  unfold rate
  split_ifs with hd
  · subst d
    have h0 : 0 ≤ L (n*ε) H := sub_nonneg.mpr (le_min
      (by linarith [show 0 ≤ (n:ℝ)*ε by positivity]) (by linarith))
    rw [← mul_assoc, ← exp_add]
    refine le_trans (exp_le_exp.mpr ?_) (le_mul_of_one_le_right (exp_pos _).le
      (Real.one_le_sqrt.mpr (by linarith)))
    unfold L at hl
    unfold F
    norm_num only [Nat.cast_one, mul_one] at hl
    linarith
  · rw [scale, ← exp_add, ← exp_add, exp_le_exp]
    have h : -20 ≤ -2 * L (n*ε) H / (d+1) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    linarith

theorem transition_window (he : 0 ≤ ε) (hh : 10 ≤ H) (hm : ∀ i, 0 < m i)
    (ht : 2*H-10 ≤ n*ε) :
    Accurate (profileLaw ε H hm : Reports m (UnitBall V) → Measure V) (exp 23 * exp (-H)) := by
  have hn : 0 < n := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at ht; linarith
  apply profile_utility he hh hn hm
  intro v
  rw [← exp_add]
  rcases le_total (n*ε) (2*H) with hs | hs
  · exact (fine_only_bound he hh hn hs v.val).trans (exp_le_exp.mpr (by linarith))
  by_cases hx : 12 ≤ n*ε - n*ε/2 - 1
  · rw [unanimous_rest ε H _ hn, max_eq_right (by linarith : H ≤ n*ε/2),
      atom_tail (layer_nonneg (by linarith [(threshold_bounds ε hh n).1]) (by positivity)) hx]
    apply (min_le_right _ _).trans
    apply max_le (exp_pos _).le
    exact (sub_le_self _ (by positivity)).trans (exp_le_exp.mpr (by linarith))
  · exact (rest_le_one he hh _).trans (one_le_exp_iff.mpr (by linarith))

end Profile

section SpecAuditWitnesses

abbrev Plane := EuclideanSpace ℝ (Fin 2)
def exampleProfile (i : Fin 20) := i.val + 1
def exampleProfile' (i : Fin 60) := i.val + 1

theorem first_witness :
    ProbApproxDP (profileLaw 1 21 (m := exampleProfile) (by intro i; unfold exampleProfile; omega) :
      Reports exampleProfile (UnitBall Plane) → Measure Plane) Replace 1 (budget 1 21) ∧
    Accurate (profileLaw 1 21 (m := exampleProfile) (by intro i; unfold exampleProfile; omega) :
      Reports exampleProfile (UnitBall Plane) → Measure Plane) (2047/2048) ∧
    rate 2 20 21 = exp (-20/3) ∧ (2047/2048 : ℝ) < 1 := by
  refine ⟨profile_private (by norm_num) le_rfl (by norm_num) _, ?_, ?_, by norm_num⟩
  · apply profile_utility (by norm_num) (by norm_num) (by decide)
    intro v
    rw [unanimous_rest _ _ _ (by decide)]
    have hz : 1/2048 ≤ layer (threshold 1 21 20) (↑(20:ℕ)*1) ∧
        layer (threshold 1 21 20) (↑(20:ℕ)*1) ≤ 1/32 := by
      norm_num [threshold, layer, min_eq_right (exp_le_one_iff.mpr (by norm_num : (-1:ℝ) ≤ 0))]
      have h := small_exp (show (10:ℝ) ≤ 21 by norm_num)
      have hd : 1/3 ≤ exp (-1) := by
        rw [exp_neg]
        exact one_div_le_one_div_of_le (exp_pos _) (by linarith [exp_one_lt_d9]) |>.trans_eq
          (one_div _)
      constructor <;> linarith [exp_pos (-21), exp_le_one_iff.mpr (by norm_num : (-1:ℝ) ≤ 0)]
    unfold atom
    linarith [(fine_bounds hz.2 (threshold 1 21 20)
      (↑(20:ℕ)*1-max 21 ((↑(20:ℕ):ℝ)*1/2)-1)).1]
  · norm_num [regime_one (d := 2) (by decide) (show (20:ℝ) ≤ 21 by norm_num)]

theorem second_witness :
    ProbApproxDP (profileLaw 1 35 (m := exampleProfile') (fun _ => Nat.succ_pos _) :
      Reports exampleProfile' (UnitBall Plane) → Measure Plane) Replace 1 (budget 1 35) ∧
    Accurate (profileLaw 1 35 (m := exampleProfile') (fun _ => Nat.succ_pos _) :
      Reports exampleProfile' (UnitBall Plane) → Measure Plane) (exp (-12)) ∧
    rate 2 60 35 = exp (-85/3) ∧ exp (-12) < 1 := by
  refine ⟨profile_private (by norm_num) le_rfl (by norm_num) _, ?_, ?_,
    exp_lt_one_iff.mpr (by norm_num)⟩
  · apply profile_utility (by norm_num) (by norm_num) (by decide)
    intro v
    convert fine_only_bound (n := 60) (ε := 1) (H := 35) (by norm_num)
      (by norm_num) (by decide) (by norm_num) v.val using 1; norm_num
  · norm_num [regime_two (d := 2) (by decide) (show (35:ℝ) ≤ 60 by norm_num)]

theorem zero_rejected {β : Type} (x : β) (R : β → β → Prop) (δ : ℝ) :
    ¬ ProbApproxDP (fun _ : β => (0 : Measure α)) R ε δ := by
  intro hp
  have := (hp.1 x).measure_univ
  simp at this

theorem deterministic_rejected {β : Type} [MeasurableSingletonClass α] {R : β → β → Prop}
    {f : β → α} {x y : β} (had : R x y) (hne : f x ≠ f y) {δ : ℝ} (hd : δ < 1) :
    ¬ ProbApproxDP (fun z => Measure.dirac (f z)) R ε δ := by
  intro hp
  have hs := event_step hp had (measurableSet_singleton (f x))
  simp [measureReal_def, Measure.dirac_apply', hne.symm] at hs
  linarith

theorem independent_rejected {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Nontrivial V] [MeasurableSpace V] {m : Fin n → ℕ} (μ : Measure V)
    [IsProbabilityMeasure μ] {a : ℝ} (ha : a < 1) :
    ¬ Accurate (V := V) (m := m) (fun _ => μ) a := by
  intro hu
  obtain ⟨v,hv⟩ := exists_norm_eq V (show (0:ℝ) ≤ 1 by norm_num)
  have hi : Integrable (fun y => dist y v) μ ∧ (∫ y, dist y v ∂μ) ≤ a := hu ⟨v,hv.le⟩
  have hj : Integrable (fun y => dist y (-v)) μ ∧ (∫ y, dist y (-v) ∂μ) ≤ a :=
    hu ⟨-v, by rw [norm_neg]; exact hv.le⟩
  have hd : dist v (-v) = 2 := by
    rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ v, norm_smul, hv]
    norm_num
  have h : (∫ _ : V, (2:ℝ) ∂μ) ≤ ∫ y, dist y v + dist y (-v) ∂μ := by
    apply integral_mono (integrable_const _) (hi.1.add hj.1)
    intro y
    have := dist_triangle v y (-v)
    rw [dist_comm v y, hd] at this
    exact this
  rw [integral_add hi.1 hj.1, integral_const, probReal_univ, one_smul] at h
  linarith [hi.2,hj.2]

end SpecAuditWitnesses

section PureExample

def signLaw (x : ℝ) : Measure ℝ :=
  if 0 ≤ x then point (2/3) (1/2) + point (1/3) (-1/2)
  else point (1/3) (1/2) + point (2/3) (-1/2)

lemma signLaw_probability (x : ℝ) : IsProbabilityMeasure (signLaw x) := by
  constructor
  unfold signLaw
  split <;> simp only [point, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one] <;> rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)] <;> norm_num

lemma signLaw_pure {β : Type} (f : β → ℝ) (R : β → β → Prop) :
    ProbPureDP (fun x => signLaw (f x)) R 1 := by
  refine ⟨fun _ => signLaw_probability _, by norm_num, ?_⟩
  intro x y _ A _
  change signLaw (f x) A ≤ ENNReal.ofReal (exp 1) * signLaw (f y) A
  have aux {a b : ℝ} (ha : a ≤ 2/3) (hb : 1/3 ≤ b) (v : ℝ) :
      point a v A ≤ ENNReal.ofReal (exp 1) * point b v A := by
    simp only [point, smul_apply, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (exp_pos _).le]
    apply mul_le_mul_left
    exact ENNReal.ofReal_le_ofReal (by nlinarith [exp_one_gt_d9])
  unfold signLaw
  split_ifs <;> simp only [add_apply, mul_add] <;>
    exact add_le_add (aux (by norm_num) (by norm_num) _) (aux (by norm_num) (by norm_num) _)

theorem pure_witness :
    ∃ M : Reports (fun _ : Fin 1 => 2) (UnitBall ℝ) → Measure ℝ,
      ProbPureDP M Replace 1 ∧ Accurate M (5/6) ∧ (5/6:ℝ) < 1 := by
  let f := fun D : Reports (fun _ : Fin 1 => 2) (UnitBall ℝ) => (D 0 0).val
  refine ⟨_, signLaw_pure f Replace, ?_, by norm_num⟩
  intro v
  have hv := abs_le.mp (show |v.val| ≤ 1 from v.property)
  change Integrable (fun y => dist y v.val) (signLaw v.val) ∧
    (∫ y, dist y v.val ∂signLaw v.val) ≤ 5/6
  have hi (p x : ℝ) : Integrable (fun y => dist y v.val) (point p x) :=
    Integrable.smul_measure (integrable_dirac (by simp)) ENNReal.ofReal_ne_top
  unfold signLaw
  split <;> refine ⟨(hi _ _).add_measure (hi _ _), ?_⟩ <;>
    rw [integral_add_measure (hi _ _) (hi _ _)] <;>
    simp [point, integral_smul_measure, Real.dist_eq,
      ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 2/3)] <;>
    rw [abs_eq_max_neg, abs_eq_max_neg, max_def, max_def] <;> split_ifs <;> linarith

end PureExample

section Measurability
variable [MeasurableEq α]

lemma support_measurable (g : (Fin n → α) → α → ℝ)
    (hg : ∀ i, Measurable fun D => g D (D i)) :
    Measurable fun D => ∑ v ∈ support D, g D v := by
  suffices ∀ S : Finset (Fin n), Measurable fun D => ∑ v ∈ S.image D, g D v from
    this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S _ ih =>
    have hm : MeasurableSet {D : Fin n → α | D i ∈ S.image D} := by
      simp only [Finset.mem_image, Set.ofPred_exists]
      exact MeasurableSet.iUnion fun j => (MeasurableSet.const (j ∈ S)).inter
        (measurableSet_eq_fun (measurable_pi_apply j) (measurable_pi_apply i))
    have heq : (fun D : Fin n → α => ∑ v ∈ (insert i S).image D, g D v) =
        fun D => if D i ∈ S.image D then ∑ v ∈ S.image D, g D v
        else g D (D i) + ∑ v ∈ S.image D, g D v := by
      funext D
      rw [Finset.image_insert]
      split_ifs with h
      · rw [Finset.insert_eq_of_mem h]
      · rw [Finset.sum_insert h]
    rw [heq]
    exact Measurable.ite hm ih ((hg i).add ih)

lemma score_measurable (ε : ℝ) (i : Fin n) :
    Measurable fun D : Fin n → α => score ε D (D i) := by
  simp only [score, ← Finset.sum_boole]
  apply Measurable.const_mul
  apply Finset.measurable_fun_sum
  intro j _
  exact Measurable.ite (measurableSet_eq_fun (measurable_pi_apply j) (measurable_pi_apply i))
    measurable_const measurable_const

theorem activate_measurable (he : 0 ≤ ε) (hh : 10 ≤ H) (o : α) :
    Measurable (activate ε H o : (Fin n → α) → Measure α) := by
  let h := threshold ε H n
  have hl (i : Fin n) : Measurable fun D : Fin n → α => layer h (score ε D (D i)) := by
    unfold layer
    exact ((measurable_const.min ((score_measurable ε i).sub_const h).exp).sub_const _).div_const _
  have hm : Measurable (mass ε h : (Fin n → α) → ℝ) :=
    support_measurable (fun D v => layer h (score ε D v)) hl
  have hg (i : Fin n) : Measurable fun D : Fin n → α => gain ε H D (D i) := by
    have hc : Measurable fun D : Fin n → α => clock ε H D (D i) :=
      ((score_measurable ε i).sub_const _).sub_const _
    exact (measurable_const.max ((((hc.div_const 2).exp).sub_const 1).div_const 256)).min
      ((measurable_const.sub hm).sub (measurable_const.min
        (measurable_const.max ((measurable_const.sub hc).exp.sub_const _))))
  have hr : Measurable (rest ε H : (Fin n → α) → ℝ) :=
    (measurable_const.sub hm).sub (support_measurable (gain ε H) hg)
  apply Measure.measurable_of_measurable_coe
  intro A hA
  simp_rw [fun D : Fin n → α => activate_apply he hh o (Finset.Subset.refl (support D)) hA]
  apply Measurable.ennreal_ofReal
  apply Measurable.add
  · by_cases ho : o ∈ A
    · simpa only [ho, ↓reduceIte] using hr
    · simp [ho]
  · apply support_measurable (fun D v => if v ∈ A then weight ε H D v else 0)
    intro i
    exact Measurable.ite ((measurable_pi_apply i) hA) ((hl i).add (hg i)) measurable_const

end Measurability

section Minimax
open Module
variable {V : Type} [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]
  {m : Fin n → ℕ} {δ : ℝ}

omit [BorelSpace V] in
theorem profile_measurable [MeasurableEq V] (he : 0 ≤ ε) (hh : 10 ≤ H) (hm : ∀ i, 0 < m i) :
    Measurable (profileLaw ε H hm : Reports m (UnitBall V) → Measure V) := by
  apply (activate_measurable he hh (0:V)).comp (f := firstReport hm)
  unfold firstReport
  fun_prop

def attainable (V : Type) [NormedAddCommGroup V] [MeasurableSpace V]
    (m : Fin n → ℕ) (ε δ : ℝ) : Set ℝ :=
  {a | ∃ M : Reports m (UnitBall V) → Measure V,
    Measurable M ∧ ProbApproxDP M Replace ε δ ∧ Accurate M a}

def minimax (V : Type) [NormedAddCommGroup V] [MeasurableSpace V]
    (m : Fin n → ℕ) (ε δ : ℝ) : ℝ := sInf (attainable V m ε δ)

omit [BorelSpace V] in
lemma attainable_nonneg {a : ℝ} (ha : a ∈ attainable V m ε δ) : 0 ≤ a := by
  obtain ⟨M,_,_,hu⟩ := ha
  exact (integral_nonneg (fun _ => dist_nonneg)).trans (hu ⟨0, by simp⟩).2

lemma constant_upper (he : 0 ≤ ε) (hd : 0 ≤ δ) : 1 ∈ attainable V m ε δ := by
  refine ⟨fun _ => Measure.dirac (0:V), measurable_const,
    ⟨fun _ => inferInstance, he, hd, ?_⟩, ?_⟩
  · intro _ _ _ A _
    have h : (1:ℝ≥0∞) ≤ ENNReal.ofReal (exp ε) := by
      simpa using ENNReal.ofReal_le_ofReal (one_le_exp_iff.mpr he)
    exact le_add_right (le_mul_of_one_le_left zero_le h)
  · intro v
    exact ⟨integrable_dirac (by simp), by simpa using v.property⟩

omit [BorelSpace V] in
lemma minimax_le {a : ℝ} (ha : a ∈ attainable V m ε δ) : minimax V m ε δ ≤ a :=
  csInf_le ⟨0, fun _ h => attainable_nonneg h⟩ ha

theorem minimax_exact [MeasurableEq V] (he : 0 ≤ ε) (he' : ε ≤ 1) (hh : 10 ≤ H)
    (ht : 2*H+31 ≤ n*ε) (hm : ∀ i, 0 < m i) :
    minimax V m ε (budget ε H) = 0 := by
  have ha : 0 ∈ attainable V m ε (budget ε H) :=
    ⟨_, profile_measurable he hh hm, profile_exact he he' hh ht hm⟩
  exact le_antisymm (minimax_le ha) (le_csInf ⟨0, ha⟩ (fun _ h => attainable_nonneg h))

variable [NormedSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]

theorem minimax_lower (he : 0 ≤ ε) (he' : ε ≤ 1) (hh : 10 ≤ H)
    (hd : 0 ≤ δ) (hb : δ ≤ budget ε H) (ht : n*ε ≤ 2*H-10) :
    rate (finrank ℝ V) (n*ε) H / 4096 ≤ minimax V m ε δ := by
  apply le_csInf ⟨1, constant_upper he hd⟩
  rintro a ⟨M,_,hp,hu⟩
  have hpos : 0 < finrank ℝ V := Module.finrank_pos
  by_cases h : finrank ℝ V = 1
  · rw [h]
    exact one_dimensional_lower h hp he' hh hb ht hu
  · have hl := two_regime_lower (by omega : 2 ≤ finrank ℝ V) hp he' hh hb ht hu
    have ha := (integral_nonneg (fun _ => dist_nonneg)).trans (hu ⟨0, by simp⟩).2
    linarith

omit [Nontrivial V] in
theorem minimax_short_upper (he : 0 ≤ ε) (he' : ε ≤ 1) (hh : 10 ≤ H)
    (hm : ∀ i, 0 < m i) (ht : n*ε ≤ 2*H) (hl : L (n*ε) H ≤ 10*finrank ℝ V) :
    minimax V m ε (budget ε H) ≤ exp 33 * rate (finrank ℝ V) (n*ε) H := by
  by_cases hn : 0 < n
  · exact minimax_le ⟨_, profile_measurable he hh hm, profile_private he he' hh hm,
      short_upper he hh hn hm ht hl⟩
  have hz : n = 0 := by omega
  apply le_trans (minimax_le (constant_upper he (show 0 ≤ budget ε H from
    mul_nonneg (sub_nonneg.mpr (one_le_exp_iff.mpr he)) (exp_pos _).le)))
  have ht0 : (n:ℝ)*ε = 0 := by simp [hz]
  rw [ht0]
  have h0 := min_eq_left (show 0 ≤ H by linarith)
  simp [rate, scale, F, L, h0, one_le_exp_iff]

end Minimax

section Net
open Module
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Volume packing argument adapted from Paper11.exists_euclidean_net, retaining
the constraint on all the centers and allowing arbitrary real norms. -/
theorem bounded_net (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [Nontrivial V] [MeasurableSpace V] [BorelSpace V]
    {R γ : ℝ} (hR : 0 ≤ R) (hγ : 0 < γ) :
    ∃ U : Finset V, U.Nonempty ∧ (∀ c ∈ U, ‖c‖ ≤ R) ∧
      (∀ w : V, ‖w‖ ≤ R → ∃ c ∈ U, ‖w - c‖ ≤ γ) ∧
      (U.card : ℝ) ≤ (1 + 2 * R / γ) ^ finrank ℝ V := by
  classical
  let d := finrank ℝ V
  have hfinrank : finrank ℝ V = d := rfl
  let ν : Measure V := Measure.addHaar
  have hvol1_pos : 0 < (ν : Measure V) (Metric.ball 0 1) :=
    Metric.measure_ball_pos ν 0 zero_lt_one
  have hvol1_ne_top : (ν : Measure V) (Metric.ball 0 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hcancel_vol : ∀ a b : ℝ≥0∞,
      a * (ν : Measure V) (Metric.ball 0 1) ≤
        b * (ν : Measure V) (Metric.ball 0 1) → a ≤ b := by
    intro a b h
    have h1 := mul_le_mul_right h (((ν : Measure V) (Metric.ball 0 1))⁻¹)
    rwa [mul_left_comm, mul_left_comm _ b, ENNReal.inv_mul_cancel hvol1_pos.ne' hvol1_ne_top,
         mul_one, mul_one] at h1
  set r₀ : ℝ := γ / 2
  have hr₀ : 0 < r₀ := by dsimp only [r₀]; positivity
  let IsPack : Finset V → Prop := fun U =>
    (∀ c ∈ U, ‖c‖ ≤ R) ∧ (∀ c ∈ U, ∀ c' ∈ U, c ≠ c' → γ ≤ ‖c - c'‖)
  set B_max : ℕ := Nat.ceil ((1 + 2 * R / γ) ^ d)
  have hcard_real : ∀ U : Finset V, IsPack U → (U.card : ℝ) ≤ (1 + 2 * R / γ) ^ d := by
    intro U ⟨hU_ball, hU_sep⟩
    have hdisj : Set.PairwiseDisjoint (U : Set V) (fun c => Metric.ball c r₀) := by
      intro c hc c' hc' hne
      rw [Function.onFun, Set.disjoint_left]
      intro x hx hx'
      rw [Metric.mem_ball, dist_eq_norm] at hx hx'
      have hsep := hU_sep c hc c' hc' hne
      have htri : ‖c - c'‖ ≤ ‖x - c‖ + ‖x - c'‖ := by
        calc ‖c - c'‖ = ‖-(x - c) + (x - c')‖ := by congr 1; abel
          _ ≤ ‖-(x - c)‖ + ‖x - c'‖ := norm_add_le _ _
          _ = ‖x - c‖ + ‖x - c'‖ := by rw [norm_neg]
      have h2r : 2 * r₀ = γ := by dsimp only [r₀]; ring
      linarith
    have hsub : (⋃ c ∈ (U : Set V), Metric.ball c r₀) ⊆ Metric.closedBall (0 : V) (R + r₀) := by
      intro x hx
      simp only [Set.mem_iUnion] at hx
      obtain ⟨c, hc, hx_ball⟩ := hx
      rw [Metric.mem_closedBall, dist_zero_right]
      rw [Metric.mem_ball, dist_eq_norm] at hx_ball
      calc ‖x‖ = ‖(x - c) + c‖ := by abel_nf
        _ ≤ ‖x - c‖ + ‖c‖ := norm_add_le _ _
        _ ≤ r₀ + R := add_le_add hx_ball.le (hU_ball c hc)
        _ = R + r₀ := add_comm _ _
    have hvol_union : (ν : Measure V) (⋃ c ∈ (U : Set V), Metric.ball c r₀) =
        ∑ c ∈ U, ν (Metric.ball c r₀) :=
      measure_biUnion_finset hdisj fun _ _ => measurableSet_ball
    have hvol_le := measure_mono (μ := (ν : Measure V)) hsub
    rw [hvol_union] at hvol_le
    simp_rw [Measure.addHaar_ball ν _ hr₀.le, hfinrank] at hvol_le
    rw [Measure.addHaar_closedBall ν (0 : V) (by linarith), hfinrank,
        Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at hvol_le
    have hcoeff_le : (U.card : ℝ≥0∞) * ENNReal.ofReal (r₀ ^ d) ≤ ENNReal.ofReal ((R + r₀) ^ d) :=
      hcancel_vol _ _ hvol_le
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hcoeff_le
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcoeff_le
    have hrat : (R + r₀) / r₀ = 1 + 2 * R / γ := by
      dsimp only [r₀]; field_simp [hγ.ne']; ring
    rw [← hrat, div_pow, le_div_iff₀ (by positivity)]
    exact hreal
  have hB1 : 1 ≤ B_max := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have h1 : (1 : ℝ) ≤ (1 + 2 * R / γ) ^ d := one_le_pow₀ (by linarith [show 0 ≤ 2 * R / γ by positivity])
    have hceil : (1 + 2 * R / γ) ^ d ≤ (B_max : ℝ) := Nat.le_ceil _
    rw [h0, Nat.cast_zero] at hceil; linarith)
  have hS_ne : (Finset.filter (fun k => ∃ U : Finset V, IsPack U ∧ U.card = k)
      (Finset.range (B_max + 1))).Nonempty := by
    refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨{0}, ⟨?_, ?_⟩, rfl⟩⟩⟩
    · intro c hc; simp only [Finset.mem_singleton] at hc; subst hc; simpa using hR
    · intro c hc c' hc' hne; simp only [Finset.mem_singleton] at hc hc'; exact absurd (hc.trans hc'.symm) hne
  let M : ℕ := (Finset.filter (fun k => ∃ U : Finset V, IsPack U ∧ U.card = k)
      (Finset.range (B_max + 1))).max' hS_ne
  obtain ⟨U, hU_pack, hU_card⟩ := (Finset.mem_filter.mp (Finset.max'_mem _ hS_ne)).2
  have hM_pos : 0 < M := by
    have h1_mem : 1 ∈ Finset.filter (fun k => ∃ U : Finset V, IsPack U ∧ U.card = k)
        (Finset.range (B_max + 1)) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨{0}, ⟨?_, ?_⟩, rfl⟩⟩
      · intro c hc; simp only [Finset.mem_singleton] at hc; subst hc; simpa using hR
      · intro c hc c' hc' hne; simp only [Finset.mem_singleton] at hc hc'; exact absurd (hc.trans hc'.symm) hne
    have h1_le := Finset.le_max' _ 1 h1_mem
    omega
  refine ⟨U, Finset.card_pos.mp (hU_card.symm ▸ hM_pos), hU_pack.1, ?_, hcard_real U hU_pack⟩
  intro w hw
  by_contra hnot
  push Not at hnot
  have hw_not_U : w ∉ U := by
    intro hwU; have := hnot w hwU; rw [sub_self, norm_zero] at this; linarith
  let U' : Finset V := insert w U
  have hU'_pack : IsPack U' := by
    refine ⟨fun c hc => ?_, fun c hc c' hc' hne => ?_⟩
    · rcases Finset.mem_insert.mp hc with rfl | hcU
      · exact hw
      · exact hU_pack.1 c hcU
    · rcases Finset.mem_insert.mp hc with rfl | hcU <;> rcases Finset.mem_insert.mp hc' with rfl | hc'U
      · exact absurd rfl hne
      · exact (hnot c' hc'U).le
      · rw [norm_sub_rev]; exact (hnot c hcU).le
      · exact hU_pack.2 c hcU c' hc'U hne
  have hU'_card : U'.card = M + 1 := by rw [Finset.card_insert_of_notMem hw_not_U, hU_card]
  have hU'_le_B : M + 1 ≤ B_max := by
    have hle := (hcard_real U' hU'_pack).trans (Nat.le_ceil _)
    rw [hU'_card] at hle
    exact_mod_cast hle
  have hmem' : M + 1 ∈ Finset.filter (fun k => ∃ U : Finset V, IsPack U ∧ U.card = k)
      (Finset.range (B_max + 1)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨U', hU'_pack, hU'_card⟩⟩
  have hle_M := Finset.le_max' _ (M + 1) hmem'
  omega

variable {r γ : ℝ} {U : Finset V}

def Robust (M : (Fin n → V) → Measure V) (r a : ℝ) : Prop :=
  ∀ (D : Fin n → V) (v : UnitBall V), (∀ i, dist (D i) v.val ≤ r) →
    Integrable (fun y => dist y v.val) (M D) ∧ (∫ y, dist y v.val ∂M D) ≤ a

def votes (U : Finset V) (b : ℝ) (D : Fin n → V) (y : U) : ℝ :=
  ∑ i, if dist (D i) y.val ≤ b then (1:ℝ) else 0

def netLaw (U : Finset V) [Nonempty U] (b ε : ℝ) (D : Fin n → V) : Measure V :=
  (expMechPMF (votes U b) 1 ε D).toMeasure.map Subtype.val

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
theorem net_private [Nonempty U] (he : 0 ≤ ε) (b : ℝ) :
    ProbPureDP (netLaw U b ε : (Fin n → V) → Measure V) Replace ε := by
  refine ⟨fun _ => (Measure.isProbabilityMeasure_map_iff
    measurable_subtypeVal.aemeasurable).mpr inferInstance, he, ?_⟩
  apply PureDP.postprocess_map _ measurable_subtypeVal
  apply expMechPMF_pureDP zero_lt_one he
  rintro D D' ⟨i,hi⟩ y
  unfold votes
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · split_ifs <;> norm_num
  · intro j _ hj
    rw [hi j hj, sub_self]
  · simp

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
theorem net_measurable [Nonempty U] (b ε : ℝ) :
    Measurable (netLaw U b ε : (Fin n → V) → Measure V) := by
  let table (D : Fin n → V) (i : Fin n) (y : U) := if dist (D i) y.val ≤ b then true else false
  have ht : Measurable table := by
    refine Measurable.of_eval fun i => Measurable.of_eval fun y => ?_
    have h : MeasurableSet {D : Fin n → V | dist (D i) y.val ≤ b} :=
      measurableSet_le ((continuous_id.dist (continuous_const (y := y.val))).measurable.comp (measurable_pi_apply i)) measurable_const
    exact
      (Measurable.ite h (measurable_const (a := true)) (measurable_const (a := false)))
  let f (t : Fin n → U → Bool) (y : U) : ℝ := ∑ i, if t i y then 1 else 0
  let g (t : Fin n → U → Bool) := (expMechPMF f 1 ε t).toMeasure.map Subtype.val
  have heq : netLaw U b ε = g ∘ table := by
    funext D
    unfold netLaw g
    simp only [Function.comp_apply]
    congr 2
    ext y
    simp [expMechPMF, boltzmannPMF_apply, expPartition, f, table, votes]
  rw [heq]
  exact Measurable.of_discrete.comp ht

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
theorem net_robust [Nonempty U] (hr : 0 ≤ r) (hg : 0 ≤ γ)
    (hu : ∀ c ∈ U, ‖c‖ ≤ 1) (hc : ∀ w : V, ‖w‖ ≤ 1 → ∃ c ∈ U, ‖w - c‖ ≤ γ) :
    Robust (netLaw U (r+γ) ε : (Fin n → V) → Measure V) r
      (2*r + γ + U.card * (2 * exp (-(n*ε)/2))) := by
  intro D v h
  let P := expMechPMF (votes U (r+γ)) 1 ε D
  have hm : Measurable (fun y : V => dist y v.val) := by fun_prop
  change Integrable _ (P.toMeasure.map Subtype.val) ∧
    (∫ y, dist y v.val ∂P.toMeasure.map Subtype.val) ≤ _
  refine ⟨(integrable_map_measure hm.aestronglyMeasurable
    measurable_subtypeVal.aemeasurable).mpr Integrable.of_finite, ?_⟩
  rw [integral_map measurable_subtypeVal.aemeasurable hm.aestronglyMeasurable,
    P.integral_eq_sum]
  obtain ⟨c,hc',hv⟩ := hc _ v.property
  have hfull : votes U (r+γ) D ⟨c,hc'⟩ = n := by
    have hh (i : Fin n) : dist (D i) c ≤ r+γ :=
      (dist_triangle _ v.val _).trans (add_le_add (h i) (by rwa [dist_eq_norm]))
    simp [votes, hh]
  have hz : exp (n*ε/2) ≤ expPartition (ε/(2*1)) (votes U (r+γ)) D := by
    apply le_trans _ (Finset.single_le_sum (f := fun y => exp (ε/(2*1)*votes U (r+γ) D y))
      (fun _ _ => (exp_pos _).le) (Finset.mem_univ (⟨c,hc'⟩ : U)))
    rw [hfull, exp_le_exp]
    linarith
  have hsum : ∑ y, (P y).toReal = 1 := by
    simpa using (P.integral_eq_sum (fun _ => (1:ℝ))).symm
  have hb (y : U) : (P y).toReal • dist y.val v.val ≤
      (P y).toReal * (2*r+γ) + 2 * exp (-(n*ε)/2) := by
    rw [smul_eq_mul]
    by_cases hy : dist y.val v.val ≤ 2*r+γ
    · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left hy ENNReal.toReal_nonneg)
        (by positivity)
    have hzero : votes U (r+γ) D y = 0 := by
      have hh (i : Fin n) : ¬ dist (D i) y.val ≤ r+γ := by
        intro hh
        linarith [dist_triangle y.val (D i) v.val, dist_comm (D i) y.val, h i]
      simp [votes, hh]
    have hp : (P y).toReal ≤ exp (-(n*ε)/2) := by
      unfold P expMechPMF
      rw [boltzmannPMF_apply, hzero, mul_zero, exp_zero, ENNReal.toReal_ofReal
        (div_nonneg zero_le_one (expPartition_pos _ _ _).le), neg_div, exp_neg, one_div]
      exact inv_anti₀ (exp_pos _) hz
    have hd : dist y.val v.val ≤ 2 := by
      rw [dist_eq_norm]
      linarith [norm_sub_le y.val v.val, hu y.val y.property, v.property]
    apply le_add_of_nonneg_of_le (by positivity)
    rw [mul_comm (2:ℝ)]
    exact mul_le_mul hp hd dist_nonneg (exp_pos _).le
  apply (Finset.sum_le_sum fun y _ => hb y).trans
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul, Finset.sum_const,
    nsmul_eq_mul, Finset.card_univ, Fintype.card_coe]

variable [Nontrivial V]

theorem exponential_cover (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [Nontrivial V] [MeasurableSpace V] [BorelSpace V]
    {x : ℝ} (hx : 1 ≤ x) :
    ∃ U : Finset V, U.Nonempty ∧ (∀ c ∈ U, ‖c‖ ≤ 1) ∧
      (∀ w : V, ‖w‖ ≤ 1 → ∃ c ∈ U, ‖w - c‖ ≤ 4 * exp (-x)) ∧
      (U.card : ℝ) ≤ exp (finrank ℝ V * x) := by
  obtain ⟨U,hu,hb,hc,hn⟩ := bounded_net V zero_le_one
    (show 0 < 4 * exp (-x) by positivity)
  refine ⟨U,hu,hb,hc,hn.trans ?_⟩
  rw [exp_natCast_mul, exp_neg]
  apply pow_le_pow_left₀ (by positivity)
  have he : 2 ≤ exp x := by linarith [add_one_le_exp x]
  field_simp
  linarith

/-- A pure private estimator for all radii, with no restriction on the input
outside the utility event. The exponent is weaker than Theorem 3.1(a). -/
theorem robust_pure_upper (he : 0 ≤ ε) (hr : 0 ≤ r) :
    ∃ M : (Fin n → V) → Measure V, Measurable M ∧ ProbPureDP M Replace ε ∧
      Robust M r (2*r + 6 * exp (-(n*ε)/(2*(finrank ℝ V + 1)))) := by
  let d : ℝ := finrank ℝ V
  let x := n*ε/(2*(d+1))
  have hd : 0 ≤ d := Nat.cast_nonneg _
  rw [neg_div]
  by_cases hx : 1 ≤ x
  · obtain ⟨U,hu,hb,hc,hn⟩ := exponential_cover V hx
    let : Nonempty U := hu.to_subtype
    refine ⟨netLaw U (r+4*exp (-x)) ε, net_measurable _ _, net_private he (r+4*exp (-x)), ?_⟩
    intro D v h
    obtain ⟨hi,hl⟩ := net_robust (γ := 4 * exp (-x)) hr (by positivity) hb hc (ε := ε) D v h
    refine ⟨hi,hl.trans ?_⟩
    have hx' : d*x + -(n*ε)/2 = -x := by
      unfold x
      field_simp
      ring
    have ht : (U.card : ℝ) * exp (-(n*ε)/2) ≤ exp (-x) := by
      apply (mul_le_mul_of_nonneg_right hn (exp_pos _).le).trans
      rw [← exp_add, hx']
    change _ ≤ 2*r + 6 * exp (-x)
    linarith
  · refine ⟨fun _ => Measure.dirac (0:V), measurable_const,
      ⟨fun _ => inferInstance, he, ?_⟩, ?_⟩
    · intro _ _ _ A _
      apply le_mul_of_one_le_left zero_le
      simpa using ENNReal.ofReal_le_ofReal (one_le_exp_iff.mpr he)
    · intro D v _
      refine ⟨integrable_dirac (by simp), ?_⟩
      rw [integral_dirac, dist_zero_left]
      have h : 1 ≤ 6 * exp (-x) := by
        rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
        linarith [exp_le_exp.mpr (le_of_not_ge hx), exp_one_lt_d9]
      change _ ≤ 2*r + 6 * exp (-x)
      linarith [v.property]

theorem robust_radius_upper (he : 0 ≤ ε)
    (hr : exp (-(n*ε)/(2*(finrank ℝ V + 1))) ≤ r) :
    ∃ M : (Fin n → V) → Measure V, Measurable M ∧ ProbPureDP M Replace ε ∧
      Robust M r (8*r) := by
  obtain ⟨M,hm,hp,hu⟩ := robust_pure_upper (n := n) (V := V) he ((exp_pos _).le.trans hr)
  refine ⟨M,hm,hp,fun D v h => ⟨(hu D v h).1,(hu D v h).2.trans ?_⟩⟩
  linarith

end Net

section Blanket
variable [Fintype α] [MeasurableSingletonClass α]

def blanket (H : ℝ) (μ : Measure α) : Measure α :=
  ENNReal.ofReal ((1 + exp (-H) * Fintype.card α)⁻¹) •
    (μ + ENNReal.ofReal (exp (-H)) • Measure.count)

omit [MeasurableSingletonClass α] in
lemma blanket_probability (H : ℝ) (μ : Measure α) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (blanket H μ) := by
  constructor
  have hc : (Measure.count : Measure α) Set.univ = Fintype.card α := by
    simp
  rw [blanket, smul_apply, smul_eq_mul, add_apply, smul_apply, smul_eq_mul,
    measure_univ, hc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (exp_pos _).le,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity),
    ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]

/-- On a finite alphabet the extra mass of one atom absorbs the full additive
privacy budget on every nonempty event. -/
theorem blanket_pure {β : Type} {M : β → Measure α} {R : β → β → Prop}
    (hp : ProbApproxDP M R ε (budget ε H)) :
    ProbPureDP (fun D => blanket H (M D)) R ε := by
  have := hp.1
  refine ⟨fun _ => blanket_probability _ _, hp.2.1, ?_⟩
  intro D D' h A ha
  rcases A.eq_empty_or_nonempty with h0 | ⟨a,ha'⟩
  · simp [h0]
  have hc : 1 ≤ (Measure.count : Measure α) A := by
    simpa using (measure_mono (μ := Measure.count) (Set.singleton_subset_iff.mpr ha'))
  have hb : ENNReal.ofReal (budget ε H) + ENNReal.ofReal (exp (-H)) * Measure.count A ≤
      ENNReal.ofReal (exp ε) * (ENNReal.ofReal (exp (-H)) * Measure.count A) := by
    have he := sub_nonneg.mpr (one_le_exp_iff.mpr hp.2.1)
    have h1 : ENNReal.ofReal (exp ε) = ENNReal.ofReal (exp ε - 1) + 1 := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add he zero_le_one, sub_add_cancel]
    rw [budget, ENNReal.ofReal_mul he, h1, add_mul, one_mul]
    exact add_le_add_left (mul_le_mul_right (le_mul_of_one_le_right zero_le hc) _) _
  simp only [blanket, smul_apply, smul_eq_mul, add_apply]
  rw [mul_left_comm (ENNReal.ofReal (exp ε))]
  apply mul_le_mul_right
  rw [mul_add]
  exact (add_le_add_left (hp.2.2.2 D D' h A ha) _).trans (by
    rw [add_assoc]
    exact add_le_add_right hb _)

omit [MeasurableSingletonClass α] in
lemma blanket_measurable (H : ℝ) : Measurable (blanket H : Measure α → Measure α) := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  simp only [blanket, smul_apply, smul_eq_mul, add_apply]
  exact measurable_const.mul ((Measure.measurable_coe hA).add measurable_const)

lemma blanket_loss (μ : Measure α) [IsProbabilityMeasure μ] (f : α → ℝ)
    (hf : ∀ a, 0 ≤ f a) (hb : ∀ a, f a ≤ 2) :
    (∫ a, f a ∂blanket H μ) ≤ (∫ a, f a ∂μ) + exp (-H) * (Fintype.card α * 2) := by
  have hcount : (∫ a, f a ∂Measure.count) ≤ (Fintype.card α : ℝ) * 2 := by
    rw [integral_fintype Integrable.of_finite]
    simpa using (Finset.sum_le_sum (s := Finset.univ) fun a _ => hb a)
  rw [blanket, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul, integral_add_measure Integrable.of_finite
      (Integrable.of_finite.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (exp_pos _).le]
  have h0 := integral_nonneg (f := f) (μ := μ) hf
  have h1 := integral_nonneg (f := f) (μ := Measure.count) hf
  exact (mul_le_of_le_one_left (by positivity)
    (inv_le_one_of_one_le₀ (by simp [mul_nonneg (exp_pos _).le (Nat.cast_nonneg _)]))).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left hcount (exp_pos _).le) _)

end Blanket

section Quantized
open Module
variable {V : Type} [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]
  {U : Finset V} {γ : ℝ} {m : Fin n → ℕ}

lemma measurable_rounding (hc : ∀ w : V, ‖w‖ ≤ 1 → ∃ c ∈ U, ‖w - c‖ ≤ γ) :
    ∃ q : UnitBall V → U, Measurable q ∧ ∀ v, dist v.val (q v).val ≤ γ := by
  classical
  let t (v : UnitBall V) (y : U) := if dist v.val y.val ≤ γ then true else false
  have ht : Measurable t := by
    refine Measurable.of_eval fun y => ?_
    have h : MeasurableSet {v : UnitBall V | dist v.val y.val ≤ γ} :=
      measurableSet_le ((continuous_id.dist (continuous_const (y := y.val))).measurable.comp
        measurable_subtypeVal) measurable_const
    exact Measurable.ite h measurable_const measurable_const
  have hex (v : UnitBall V) : ∃ y, t v y = true := by
    obtain ⟨c,hc',hv⟩ := hc v.val v.property
    exact ⟨⟨c,hc'⟩, by simp [t, dist_eq_norm, hv]⟩
  let pick (b : U → Bool) := if h : ∃ y, b y = true then h.choose
    else (hex ⟨0,by simp⟩).choose
  refine ⟨pick ∘ t, Measurable.of_discrete.comp ht, fun v => ?_⟩
  have h : t v (pick (t v)) = true := by
    rw [show pick (t v) = (hex v).choose from dite_eq_left (hex v)]
    exact (hex v).choose_spec
  simpa only [Function.comp_apply, t, ite_eq_left_iff, Bool.false_eq_true, imp_false, not_not] using h

/-- Purification after quantization. The three terms pay respectively for
rounding, the fallback atom and the added counting measure. -/
theorem quantized_pure (he : 0 ≤ ε) (he' : ε ≤ 1) (hh : 10 ≤ H)
    (ht : n*ε ≤ 2*H) (hn : 0 < n) (hm : ∀ i, 0 < m i)
    (hu : ∀ c ∈ U, ‖c‖ ≤ 1) (hc : ∀ w : V, ‖w‖ ≤ 1 → ∃ c ∈ U, ‖w - c‖ ≤ γ) :
    ∃ M : Reports m (UnitBall V) → Measure V, Measurable M ∧ ProbPureDP M Replace ε ∧
      Accurate M (γ + 2 * exp (13+H-n*ε) + exp (-H) * (U.card * 2)) := by
  obtain ⟨q,hq,hq'⟩ := measurable_rounding hc
  let o := q ⟨0,by simp⟩
  let Q (D : Reports m (UnitBall V)) (i : Fin n) := q (D i ⟨0,hm i⟩)
  have hQ : Measurable Q := Measurable.of_eval fun i =>
    hq.comp ((measurable_pi_apply _).comp (measurable_pi_apply i))
  have hp := blanket_pure (activate_private (n := n) he he' hh o)
  let B := fun D => blanket H (activate ε H o (Q D))
  have hB : Measurable B := (blanket_measurable H).comp
    ((activate_measurable he hh o).comp hQ)
  have hprob : ∀ D, IsProbabilityMeasure (B D) := fun D => hp.1 (Q D)
  refine ⟨fun D => (B D).map Subtype.val, (Measure.measurable_map _ measurable_subtypeVal).comp hB,
    ⟨fun D => (Measure.isProbabilityMeasure_map_iff measurable_subtypeVal.aemeasurable).mpr
      (hprob D), he, PureDP.postprocess_map ?_ measurable_subtypeVal⟩, ?_⟩
  · rintro D D' ⟨i,hi⟩
    apply hp.2.2 (Q D) (Q D')
    exact ⟨i, fun j hj => by unfold Q; rw [hi j hj]⟩
  intro v
  have hm' : Measurable (fun y => dist y v.val) := by fun_prop
  refine ⟨(integrable_map_measure hm'.aestronglyMeasurable
    measurable_subtypeVal.aemeasurable).mpr Integrable.of_finite, ?_⟩
  rw [integral_map measurable_subtypeVal.aemeasurable hm'.aestronglyMeasurable]
  let D := fun _ : Fin n => q v
  let μ := activate ε H o D
  have hμ : IsProbabilityMeasure μ := activate_probability he hh o D
  have hd (a : U) : dist a.val v.val ≤ 2 := by
    rw [dist_eq_norm]
    linarith [norm_sub_le a.val v.val, hu _ a.property, v.property]
  apply (blanket_loss (H := H) μ (fun a => dist a.val v.val) (fun _ => dist_nonneg) hd).trans
  rw [Fintype.card_coe]
  apply add_le_add_left
  have hi : (∫ a, dist a.val v.val ∂μ) ≤ ∫ a, γ + dist a (q v) ∂μ := by
    apply integral_mono Integrable.of_finite Integrable.of_finite
    intro a
    change dist a.val v.val ≤ γ + dist a.val (q v).val
    linarith [dist_triangle a.val (q v).val v.val, dist_comm v.val (q v).val, hq' v]
  apply hi.trans
  rw [integral_add (integrable_const _) Integrable.of_finite, integral_const,
    probReal_univ, one_smul, unanimous_error he hh _ _ hn]
  have ho : dist o (q v) ≤ 2 := by
    change dist o.val (q v).val ≤ 2
    rw [dist_eq_norm]
    linarith [norm_sub_le o.val (q v).val, hu _ o.property, hu _ (q v).property]
  rw [mul_comm (2:ℝ)]
  exact add_le_add_right (mul_le_mul (fine_only_bound he hh hn ht _) ho
    dist_nonneg (exp_pos _).le) _

variable [NormedSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]

theorem pure_consensus_upper (he : 0 ≤ ε) (he' : ε ≤ 1) (hm : ∀ i, 0 < m i) :
    ∃ M : Reports m (UnitBall V) → Measure V, Measurable M ∧ ProbPureDP M Replace ε ∧
      Accurate M (exp (16 - n*ε/(finrank ℝ V + 2))) := by
  let d : ℝ := finrank ℝ V
  let x := n*ε/(d+2)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hx : (d+2)*x = n*ε := by unfold x; field_simp
  by_cases h : 10 ≤ x
  · have hn : 0 < n := by
      by_contra! h0
      rw [Nat.eq_zero_of_le_zero h0, Nat.cast_zero, zero_mul] at hx
      nlinarith
    obtain ⟨U,_,hu,hc,hcard⟩ := exponential_cover V (show 1 ≤ x by linarith)
    have hh : 10 ≤ (d+1)*x := by nlinarith
    have ht : n*ε ≤ 2*((d+1)*x) := by nlinarith
    obtain ⟨M,hM,hp,ha⟩ := quantized_pure he he' hh ht hn hm hu hc
    refine ⟨M,hM,hp,fun v => ⟨(ha v).1,(ha v).2.trans ?_⟩⟩
    have hb : exp (-((d+1)*x)) * U.card ≤ exp (-x) := by
      apply (mul_le_mul_of_nonneg_left hcard (exp_pos _).le).trans
      rw [← exp_add]
      apply exp_le_exp.mpr
      change -((d+1)*x) + d*x ≤ -x
      linarith
    have h1 : exp (-x) ≤ exp (13+(d+1)*x-n*ε) := exp_le_exp.mpr (by linarith)
    have h2 : 8 * exp (13+(d+1)*x-n*ε) ≤ exp (16-x) := by
      have h3 : 8 ≤ exp 3 := by
        rw [show (3:ℝ) = ↑(3:ℕ)*1 by norm_num, exp_natCast_mul]
        exact le_trans (by norm_num : (8:ℝ) ≤ 2^3)
          (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _)
      apply (mul_le_mul_of_nonneg_right h3 (exp_pos _).le).trans
      rw [← exp_add, exp_le_exp]
      linarith
    change _ ≤ exp (16-x)
    linarith
  · refine ⟨fun _ => Measure.dirac (0:V), measurable_const,
      ⟨fun _ => inferInstance, he, ?_⟩, ?_⟩
    · intro _ _ _ A _
      apply le_mul_of_one_le_left zero_le
      simpa using ENNReal.ofReal_le_ofReal (one_le_exp_iff.mpr he)
    · intro v
      refine ⟨integrable_dirac (by simp), ?_⟩
      rw [integral_dirac, dist_zero_left]
      exact v.property.trans (one_le_exp_iff.mpr (show 0 ≤ 16-x by linarith))

/-- Dimension-free comparison with the first-regime rate through a quadratic
interval in dimension. This includes L > 10d in sufficiently high dimension. -/
theorem long_first_regime_upper (he : 0 ≤ ε) (he' : ε ≤ 1) (hm : ∀ i, 0 < m i)
    (ht : n*ε ≤ H) (hd : 2 ≤ finrank ℝ V)
    (hl : n*ε ≤ (finrank ℝ V + 1 : ℝ)*(finrank ℝ V + 2)) :
    ∃ M : Reports m (UnitBall V) → Measure V, Measurable M ∧ ProbPureDP M Replace ε ∧
      Accurate M (exp 17 * rate (finrank ℝ V) (n*ε) H) := by
  obtain ⟨M,hM,hp,hu⟩ := pure_consensus_upper (V := V) he he' hm
  refine ⟨M,hM,hp,fun v => ⟨(hu v).1,(hu v).2.trans ?_⟩⟩
  rw [regime_one hd ht, ← exp_add, exp_le_exp]
  field_simp
  linarith

end Quantized

section Sampler

/-- The proposal space can include a layer tag, a location and a height.
Here Q is the integral of the unnormalized proposal density q. -/
def seedWeight (Q p q : ℝ) := Q * p / q

lemma seedWeight_bounds {Q p q : ℝ} (hQ : 0 ≤ Q) (hp : 0 ≤ p) (hpq : p ≤ q) :
    0 ≤ seedWeight Q p q ∧ seedWeight Q p q ≤ Q := by
  unfold seedWeight
  rcases (hp.trans hpq).eq_or_lt with h | h
  · simp [← h, hQ]
  exact ⟨by positivity, (div_le_iff₀ h).mpr (mul_le_mul_of_nonneg_left hpq hQ)⟩

/-- Exact event probabilities for the importance sampler. The seed event
can be any measurable set, including the inverse image of an output event.
The affine term aggregates the three remaining branches of the mixture. -/
theorem affine_sampler (ν : Measure α) {p q : α → ℝ}
    (hi : Integrable q ν) (hp : Measurable p) (h0 : ∀ a, 0 ≤ p a)
    (hle : ∀ a, p a ≤ q a) (hq : 0 < ∫ a, q a ∂ν)
    {A : Set α} (ha : MeasurableSet A) (b c : ℝ) :
    let Q := ∫ a, q a ∂ν
    (∫ a, (q a / Q) * (A.indicator (fun x => seedWeight Q (p x) (q x)) a +
      (b + c * seedWeight Q (p a) (q a))) ∂ν) =
      (∫ a in A, p a ∂ν) + (b + c * ∫ a, p a ∂ν) := by
  intro Q
  have hQ : Q ≠ 0 := hq.ne'
  have hip : Integrable p ν := hi.mono hp.aestronglyMeasurable (ae_of_all _ fun a => by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (h0 a),
      abs_of_nonneg ((h0 a).trans (hle a))]
    exact hle a)
  have he (a : α) : q a / Q * seedWeight Q (p a) (q a) = p a := by
    by_cases h : q a = 0
    · have h' : p a = 0 := by linarith [hle a, h0 a]
      simp [h,h']
    unfold seedWeight
    field_simp
  have heq (a : α) : q a / Q * (A.indicator (fun x => seedWeight Q (p x) (q x)) a +
      (b + c * seedWeight Q (p a) (q a))) =
      A.indicator p a + (b * (q a / Q) + c * p a) := by
    rw [mul_add, mul_add, mul_comm _ b, mul_left_comm _ c, he]
    by_cases h : a ∈ A <;> simp [h, he]
  simp_rw [heq]
  have hbc : Integrable (fun a => b * (q a / Q) + c * p a) ν :=
    ((hi.div_const Q).const_mul b).add (hip.const_mul c)
  rw [integral_add (hip.indicator ha) hbc,
    integral_indicator ha, integral_add ((hi.div_const _).const_mul _) (hip.const_mul _),
    integral_const_mul, integral_div, integral_const_mul, div_self hq.ne', mul_one]

end Sampler

section Anchor
variable {X Y Z : Type} [MeasurableSpace Z] {δ : ℝ}

/-- Parallel privacy for an anchor followed by a conditional heavy-user
estimator. The second stage may depend measurably on the realized anchor. -/
theorem anchor_parallel {R : X → X → Prop} {S : Y → Y → Prop}
    {A : X → Measure α} {B : Y → α → Measure Z} (hd : 0 ≤ δ)
    (ha : ProbPureDP A R ε) (hm : ∀ y, Measurable (B y))
    (hb : ∀ a, ProbApproxDP (fun y => B y a) S ε δ) :
    ProbApproxDP (fun p : X × Y => (A p.1).bind (B p.2))
      (fun p q => (R p.1 q.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ S p.2 q.2)) ε δ := by
  have := ha.1
  refine ⟨?_, ha.2.1, hd, ?_⟩
  · intro p
    constructor
    have hu (a : α) : B p.2 a Set.univ = 1 := ((hb a).1 p.2).measure_univ
    rw [Measure.bind_apply MeasurableSet.univ (hm p.2).aemeasurable]
    simp [hu]
  rintro ⟨x,y⟩ ⟨x',y'⟩ h T ht
  change (R x x' ∧ y = y') ∨ (x = x' ∧ S y y') at h
  rcases h with ⟨hr,rfl⟩ | ⟨rfl,hs⟩
  · exact le_add_right (ha.2.2.postprocess_bind (hm y) x x' hr T ht)
  · change (A x).bind (B y) T ≤ _ * (A x).bind (B y') T + _
    rw [Measure.bind_apply ht (hm y).aemeasurable, Measure.bind_apply ht (hm y').aemeasurable]
    apply (lintegral_mono fun a => (hb a).2.2.2 y y' hs T ht).trans
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_const_mul _ (show Measurable (fun a => B y' a T) from
        (Measure.measurable_coe ht).comp (hm y'))]

end Anchor

section WeightedAnchor
variable {d : ℕ} {m : Fin n → ℕ} {w : Fin n → ℝ} {a : ℝ}

abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

def rowCoord {k : ℕ} (X : Fin k → UnitBall (Euc d)) (j : Fin d) : ℝ :=
  (∑ l, (X l).val j) / k

def weightedCoord (w : Fin n → ℝ) (D : Reports m (UnitBall (Euc d))) (j : Fin d) :=
  ∑ i, w i * rowCoord (D i) j

lemma rowCoord_bound {k : ℕ} (X : Fin k → UnitBall (Euc d)) (j : Fin d) :
    |rowCoord X j| ≤ 1 := by
  by_cases hk : k = 0
  · simp [rowCoord,hk]
  rw [rowCoord, abs_div, abs_of_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k), div_le_iff₀ (by positivity)]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have h (l : Fin k) : |(X l).val j| ≤ 1 :=
    (PiLp.norm_apply_le (X l).val j).trans (X l).property
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun l _ => h l)

theorem weighted_sensitivity (hw : ∀ i, |w i| ≤ a)
    {D D' : Reports m (UnitBall (Euc d))} (h : Replace D D') (j : Fin d) :
    |weightedCoord w D j - weightedCoord w D' j| ≤ 2*a := by
  obtain ⟨i,hi⟩ := h
  rw [weightedCoord, weightedCoord, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · rw [← mul_sub, abs_mul, mul_comm (2:ℝ)]
    exact mul_le_mul (hw i) ((abs_sub _ _).trans (by
      linarith [rowCoord_bound (D i) j, rowCoord_bound (D' i) j]))
      (abs_nonneg _) ((abs_nonneg _).trans (hw i))
  · intro l _ hl
    rw [hi l hl, sub_self]
  · simp

def anchorIndex (w : Fin n → ℝ) (a : ℝ) (j : Fin d) (D : Reports m (UnitBall (Euc d))) :=
  ⌊weightedCoord w D j / (2*a)⌋

def weightedAnchor (w : Fin n → ℝ) (a : ℝ) (hd : 0 < d) (he : 0 < ε)
    (D : Reports m (UnitBall (Euc d))) : Measure (Fin d → ℤ) :=
  Measure.pi fun j => (discLapMech (anchorIndex w a j) 1 Nat.zero_lt_one (ε/d)
    (div_pos he (Nat.cast_pos.mpr hd)) D).toMeasure

/-- The anchor is encoded in integer units of 2a. A user can move each
coordinate by at most one unit, regardless of the multiplicity profile. -/
theorem weighted_anchor_private (ha : 0 < a) (hw : ∀ i, |w i| ≤ a)
    (hd : 0 < d) (he : 0 < ε) :
    ProbPureDP (weightedAnchor w a hd he : Reports m (UnitBall (Euc d)) →
      Measure (Fin d → ℤ)) Replace ε := by
  have hs (j : Fin d) (D D' : Reports m (UnitBall (Euc d))) (h : Replace D D') :
      |anchorIndex w a j D - anchorIndex w a j D'| ≤ ((1:ℕ):ℤ) := by
    let x := weightedCoord w D j / (2*a)
    let y := weightedCoord w D' j / (2*a)
    have hxy : |x-y| ≤ 1 := by
      unfold x y
      rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < 2*a)]
      exact (div_le_one (by positivity)).mpr (weighted_sensitivity hw h j)
    have hx : (⌊x⌋ : ℝ) < (⌊y⌋ : ℝ) + 2 := by
      linarith [Int.floor_le x, Int.lt_floor_add_one y, (abs_le.mp hxy).2]
    have hy : (⌊y⌋ : ℝ) < (⌊x⌋ : ℝ) + 2 := by
      linarith [Int.floor_le y, Int.lt_floor_add_one x, (abs_le.mp hxy).1]
    have hx' : ⌊x⌋ < ⌊y⌋ + 2 := by exact_mod_cast hx
    have hy' : ⌊y⌋ < ⌊x⌋ + 2 := by exact_mod_cast hy
    change |⌊x⌋ - ⌊y⌋| ≤ 1
    rw [abs_le]
    omega
  refine ⟨fun _ => by unfold weightedAnchor; infer_instance, he.le, ?_⟩
  have hsum : (∑ _ : Fin d, ε / d) = ε := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  unfold weightedAnchor
  simpa only [hsum] using (PureDP.pi_comp (β := fun _ : Fin d => ℤ)
    (ε := fun _ => ε/d) (M := fun j D => (discLapMech (anchorIndex w a j)
      1 Nat.zero_lt_one (ε/d) (div_pos he (Nat.cast_pos.mpr hd)) D).toMeasure)
    (fun j => discLapMech_pureDP Nat.zero_lt_one (div_pos he (Nat.cast_pos.mpr hd)) (hs j)))

theorem ordinary_anchor_private (hn : 0 < n) (hd : 0 < d) (he : 0 < ε) :
    ProbPureDP (weightedAnchor (fun _ : Fin n => 1/(n:ℝ)) (1/n) hd he :
      Reports (fun _ => 1) (UnitBall (Euc d)) → Measure (Fin d → ℤ)) Replace ε :=
  weighted_anchor_private (by positivity) (fun _ => (abs_of_pos (by positivity)).le) hd he

/-- Coordinate tails for the decoded anchor relative to the empirical target,
including the discretization error. -/
theorem weighted_anchor_tail (ha : 0 < a) (hd : 0 < d) (he : 0 < ε)
    (D : Reports m (UnitBall (Euc d))) (j : Fin d) (t : ℕ) :
    weightedAnchor w a hd he D {z | 2*a*(t+1) <
      |2*a*(z j : ℝ) - weightedCoord w D j|} ≤ ENNReal.ofReal (exp (-(ε/d)*t)) := by
  let b := ε / d
  have hb : 0 < b := div_pos he (Nat.cast_pos.mpr hd)
  let μ := fun k : Fin d => (discLapMech (anchorIndex w a k) 1 Nat.zero_lt_one b hb D).toMeasure
  let S := {l : ℤ | 2*a*(t+1) < |2*a*(l : ℝ) - weightedCoord w D j|}
  have hs : MeasurableSet S := Set.to_countable S |>.measurableSet
  change Measure.pi μ (Function.eval j ⁻¹' S) ≤ _
  rw [← Measure.map_apply (measurable_pi_apply j) hs, (measurePreserving_eval μ j).map_eq]
  unfold μ discLapMech
  rw [PMF.toMeasure_map_apply _ _ _ Measurable.of_discrete hs]
  apply le_trans _ (show (discLapPMF (b/↑(1:ℕ)) (by positivity)).toMeasure
      {k : ℤ | (t : ℤ) < |k|} ≤ ENNReal.ofReal (exp (-(ε/d)*t)) by
    simpa [b] using discLapPMF_tail_le hb t)
  apply measure_mono
  intro k hk
  change 2*a*(t+1) < |2*a*((anchorIndex w a j D + k : ℤ) : ℝ) - weightedCoord w D j| at hk
  change (t : ℤ) < |k|
  by_contra! h
  have hk' : |(k:ℝ)| ≤ t := by exact_mod_cast h
  have hlo : (anchorIndex w a j D : ℝ) * (2*a) ≤ weightedCoord w D j :=
    (le_div_iff₀ (by positivity)).mp (Int.floor_le _)
  have hhi : weightedCoord w D j < ((anchorIndex w a j D : ℝ)+1) * (2*a) :=
    (div_lt_iff₀ (by positivity)).mp (Int.lt_floor_add_one _)
  push_cast at hk
  apply not_le.mpr hk
  rw [abs_le]
  constructor <;> nlinarith [(abs_le.mp hk').1, (abs_le.mp hk').2]

/-- Concrete disjoint-block estimator with weighted ordinary-user anchoring.
The anchor determines the fallback point of the heavy activation. -/
def anchoredLaw {k : ℕ} (w : Fin n → ℝ) (a : ℝ) (hd : 0 < d)
    (he : 0 < ε) (H : ℝ) (D : Reports m (UnitBall (Euc d)) × (Fin k → Euc d)) :=
  (weightedAnchor w a hd he D.1).bind fun z =>
    activate ε H (WithLp.toLp 2 (fun j => 2*a*(z j : ℝ)) : Euc d) D.2

theorem anchored_private {k : ℕ} (ha : 0 < a) (hw : ∀ i, |w i| ≤ a)
    (hd : 0 < d) (he : 0 < ε) (he' : ε ≤ 1) (hh : 10 ≤ H) :
    ProbApproxDP (anchoredLaw (m := m) (k := k) w a hd he H)
      (fun p q => (Replace p.1 q.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ Replace p.2 q.2))
      ε (budget ε H) := by
  let B (D : Fin k → Euc d) (z : Fin d → ℤ) :=
    activate ε H (WithLp.toLp 2 (fun j => 2*a*(z j : ℝ)) : Euc d) D
  exact anchor_parallel (B := B) (mul_nonneg (sub_nonneg.mpr (one_le_exp_iff.mpr he.le))
    (exp_pos _).le) (weighted_anchor_private ha hw hd he)
    (fun _ => Measurable.of_discrete) (fun _ => activate_private he.le he' hh _)

end WeightedAnchor

section Statistics
open Module
variable {V : Type} [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]
  {m : Fin n → ℕ} {a δ : ℝ}

def iidData (m : Fin n → ℕ) (P : Measure α) : Measure (Reports m α) :=
  Measure.pi fun i => Measure.pi fun _ : Fin (m i) => P

def StatAccurate [NormedSpace ℝ V] (M : Reports m (UnitBall V) → Measure V) (a : ℝ) : Prop :=
  ∀ P : Measure (UnitBall V), IsProbabilityMeasure P →
    let μ := ∫ x, x.val ∂P
    let loss := fun D => ∫ y, dist y μ ∂M D
    (∀ᵐ D ∂iidData m P, Integrable (fun y => dist y μ) (M D)) ∧
      Integrable loss (iidData m P) ∧ (∫ D, loss D ∂iidData m P) ≤ a

lemma pi_point {ι : Type} [Fintype ι] {β : ι → Type} [∀ i, MeasurableSpace (β i)]
    (x : ∀ i, β i) :
    (Measure.pi fun i => Measure.dirac (x i)) = Measure.dirac x := by
  classical
  apply Measure.pi_eq
  intro s hs
  rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
  by_cases h : ∀ i, x i ∈ s i
  · rw [Set.indicator_of_mem (Set.mem_univ_pi.mpr h)]
    exact (Finset.prod_eq_one (fun i _ => by simp [Measure.dirac_apply' _ (hs i), h i])).symm
  · rw [Set.indicator_of_notMem (mt Set.mem_univ_pi.mp h)]
    push Not at h
    obtain ⟨i,hi⟩ := h
    exact (Finset.prod_eq_zero (Finset.mem_univ i)
      (by simp [Measure.dirac_apply' _ (hs i),hi])).symm

omit [BorelSpace V] in
lemma iid_point (m : Fin n → ℕ) (v : UnitBall V) :
    iidData m (Measure.dirac v) = Measure.dirac (constantData m v) := by
  unfold iidData
  simp_rw [pi_point]
  rfl

variable [NormedSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]

/-- The full-prefix statistical lower bound, uniform in every multiplicity,
including sequences tending to infinity. -/
theorem full_prefix_lower {M : Reports m (UnitBall V) → Measure V}
    (hm : Measurable M) (hp : ProbApproxDP M Replace ε δ) (he : ε ≤ 1) (hh : 10 ≤ H)
    (hb : δ ≤ budget ε H) (ht : n*ε ≤ 2*H-10) (hu : StatAccurate M a) :
    rate (finrank ℝ V) (n*ε) H / 4096 ≤ a := by
  apply (minimax_lower (V := V) (m := m) hp.2.1 he hh hp.2.2.1 hb ht).trans
  refine minimax_le ⟨M,hm,hp,fun v => ?_⟩
  have h := hu (Measure.dirac v) inferInstance
  simp only [iid_point, integral_dirac, ae_dirac_eq, Filter.eventually_pure] at h
  exact ⟨h.1,h.2.2⟩

end Statistics

section Concentration
open ProbabilityTheory
open scoped NNReal

lemma independent_mgf {ι : Type} [Fintype ι] {β : ι → Type} [∀ i, MeasurableSpace (β i)]
    (P : ∀ i, Measure (β i)) [∀ i, IsProbabilityMeasure (P i)]
    (X : ∀ i, β i → ℝ) (c : ι → ℝ≥0)
    (h : ∀ i, HasSubgaussianMGF (X i) (c i) (P i)) :
    HasSubgaussianMGF (fun D => ∑ i, X i (D i)) (∑ i, c i) (Measure.pi P) := by
  apply HasSubgaussianMGF.sum_of_iIndepFun (iIndepFun_pi (μ := P) (X := X)
    (fun i => (h i).aemeasurable))
  intro i _
  have he := measurePreserving_eval P i
  have ha := (h i).aemeasurable
  refine (h i).congr_identDistrib ⟨ha, ha.comp_quasiMeasurePreserving
    he.quasiMeasurePreserving, ?_⟩
  have h' : AEMeasurable (X i) ((Measure.pi P).map (Function.eval i)) :=
    he.map_eq.symm ▸ ha
  exact (congrArg (Measure.map (X i)) he.map_eq.symm).trans
    (AEMeasurable.map_map_of_aemeasurable h' he.measurable.aemeasurable)

lemma row_mgf (P : Measure α) [IsProbabilityMeasure P] {k : ℕ} (hk : 0 < k)
    (X : α → ℝ) (hx : Measurable X) (hb : ∀ x, |X x| ≤ 1) :
    HasSubgaussianMGF (fun D : Fin k → α => (∑ i, X (D i)) / k - ∫ x, X x ∂P)
      (1 / (k:ℝ≥0)) (Measure.pi fun _ => P) := by
  have h := hasSubgaussianMGF_of_mem_Icc (μ := P) hx.aemeasurable
    (ae_of_all _ fun x => abs_le.mp (hb x))
  have hc : (‖(1:ℝ) - -1‖₊ / 2)^2 = (1:ℝ≥0) := by
    ext
    simp
    norm_num
  rw [hc] at h
  have hh := (independent_mgf (fun _ : Fin k => P) _ (fun _ => 1)
    (fun _ => h)).const_mul (1/(k:ℝ))
  have he : NNReal.mk ((1/(k:ℝ))^2) (sq_nonneg _) * (∑ _ : Fin k, (1:ℝ≥0)) = 1/k := by
    ext
    simp
    field_simp
  erw [he] at hh
  apply hh.congr
  filter_upwards with D
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp

variable {d : ℕ} {m : Fin n → ℕ}

/-- Exact variance proxy for the sampling error in each weighted coordinate.
The weights may be unequal and the samples are iid within and across rows. -/
theorem weighted_sample_mgf (P : Measure (UnitBall (Euc d))) [IsProbabilityMeasure P]
    (hm : ∀ i, 0 < m i) (w : Fin n → ℝ) (hw : ∑ i, w i = 1) (j : Fin d) :
    HasSubgaussianMGF (fun D => weightedCoord w D j - ∫ x, x.val j ∂P)
      (∑ i, NNReal.mk (w i ^ 2) (sq_nonneg _) / m i) (iidData m P) := by
  let X := fun x : UnitBall (Euc d) => x.val j
  have hx : Measurable X :=
    (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j).measurable.comp measurable_subtypeVal
  have hb (x : UnitBall (Euc d)) : |X x| ≤ 1 :=
    (PiLp.norm_apply_le x.val j).trans x.property
  let μ := ∫ x, X x ∂P
  let Y := fun i (D : Fin (m i) → UnitBall (Euc d)) => w i * (rowCoord D j - μ)
  have hy (i) : HasSubgaussianMGF (Y i) (NNReal.mk (w i ^ 2) (sq_nonneg _) / m i)
      (Measure.pi fun _ : Fin (m i) => P) := by
    rw [← mul_one_div]
    exact (row_mgf P (hm i) X hx hb).const_mul (w i)
  apply (independent_mgf (fun i => Measure.pi fun _ : Fin (m i) => P) Y _ hy).congr
  filter_upwards with D
  unfold Y weightedCoord
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul]

lemma anchor_measurable (w : Fin n → ℝ) (a : ℝ) (hd : 0 < d) (he : 0 < ε) :
    Measurable (weightedAnchor w a hd he : Reports m (UnitBall (Euc d)) → Measure (Fin d → ℤ)) := by
  let I := fun D : Reports m (UnitBall (Euc d)) => fun j => anchorIndex w a j D
  have hi : Measurable I := by
    refine Measurable.of_eval fun j => ?_
    unfold I anchorIndex weightedCoord rowCoord
    apply Measurable.floor
    fun_prop
  let G := fun u : Fin d → ℤ => Measure.pi fun j =>
    (discLapMech id 1 Nat.zero_lt_one (ε/d) (div_pos he (Nat.cast_pos.mpr hd)) (u j)).toMeasure
  exact (show Measurable G from Measurable.of_discrete).comp hi

/-- Two-sided tail around the population mean, with separate sampling and
privacy terms. The outer law is the actual iid data law bound to the anchor. -/
theorem weighted_population_tail (P : Measure (UnitBall (Euc d))) [IsProbabilityMeasure P]
    (hm : ∀ i, 0 < m i) (w : Fin n → ℝ) (hw : ∑ i, w i = 1) (j : Fin d)
    {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) (hd : 0 < d) (he : 0 < ε) (t : ℕ) :
    ((iidData m P).bind (weightedAnchor w a hd he))
      {z | s + 2*a*(t+1) < |2*a*(z j : ℝ) - ∫ x, x.val j ∂P|} ≤
      ENNReal.ofReal (2 * exp (-s^2/(2 * ∑ i, w i ^ 2 / m i))) +
        ENNReal.ofReal (exp (-(ε/d)*t)) := by
  let ν := iidData m P
  have : IsProbabilityMeasure ν := by unfold ν iidData; infer_instance
  let μ := ∫ x, x.val j ∂P
  let X := fun D : Reports m (UnitBall (Euc d)) => weightedCoord w D j - μ
  let c := ∑ i, NNReal.mk (w i ^ 2) (sq_nonneg _) / m i
  have h : HasSubgaussianMGF X c ν := weighted_sample_mgf P hm w hw j
  have hc : (c:ℝ) = ∑ i, w i ^ 2 / m i := by simp [c]
  let A := {D | s ≤ |X D|}
  have hA : MeasurableSet A := by
    unfold A X weightedCoord rowCoord
    apply measurableSet_le measurable_const
    fun_prop
  have hprob : ν A ≤ ENNReal.ofReal (2 * exp (-s^2/(2 * (c:ℝ)))) := by
    have hneg : HasSubgaussianMGF (fun D => -X D) c ν := by
      have h1 := h.const_mul (-1)
      have hc1 : NNReal.mk ((-1 : ℝ)^2) (sq_nonneg _) * c = c := by ext; simp
      erw [hc1] at h1
      simpa using h1
    have hsub : A ⊆ {D | s ≤ X D} ∪ {D | s ≤ -X D} := by
      intro D hD
      change s ≤ |X D| at hD
      rw [abs_eq_max_neg, le_max_iff] at hD
      exact hD
    rw [two_mul, ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le]
    apply (measure_mono hsub).trans
    apply (measure_union_le _ _).trans
    apply add_le_add
    · simpa [measureReal_def] using ENNReal.ofReal_le_ofReal (h.measure_ge_le hs)
    · simpa [measureReal_def] using ENNReal.ofReal_le_ofReal (hneg.measure_ge_le hs)
  rw [← hc, Measure.bind_apply (Set.to_countable _).measurableSet
    (anchor_measurable w a hd he).aemeasurable]
  let b := ENNReal.ofReal (exp (-(ε/d)*t))
  have hi : (∫⁻ D, A.indicator (fun _ => (1:ℝ≥0∞)) D + b ∂ν) ≤
      ENNReal.ofReal (2 * exp (-s^2/(2 * (c:ℝ)))) + b := by
    rw [lintegral_add_right _ measurable_const, lintegral_indicator hA,
      lintegral_const, Measure.restrict_apply_univ, one_mul, lintegral_const, measure_univ, mul_one]
    exact add_le_add hprob le_rfl
  apply le_trans _ hi
  apply lintegral_mono
  intro D
  dsimp only
  by_cases hD : D ∈ A
  · rw [Set.indicator_of_mem hD]
    have hν : IsProbabilityMeasure (weightedAnchor w a hd he D) := by
      unfold weightedAnchor
      infer_instance
    exact le_add_right prob_le_one
  rw [Set.indicator_of_notMem hD, zero_add]
  apply le_trans _ (weighted_anchor_tail (w := w) ha hd he D j t)
  apply measure_mono
  intro z hz
  change ¬s ≤ |weightedCoord w D j - μ| at hD
  change s + 2*a*(t+1) < |2*a*(z j:ℝ) - μ| at hz
  change 2*a*(t+1) < |2*a*(z j:ℝ) - weightedCoord w D j|
  linarith [abs_sub_le (2*a*(z j:ℝ)) (weightedCoord w D j) μ]

def momentConstant (p : ℕ) := ∑' k : ℕ, (3 * exp 3) * ((k:ℝ)^p * exp (-1 * k))

lemma moments_of_tail (ν : Measure α) [IsProbabilityMeasure ν] (X : α → ℝ)
    (hx : Measurable X) (h0 : ∀ x, 0 ≤ X x)
    (ht : ∀ k : ℕ, ν {x | (k:ℝ)+1 < X x} ≤ ENNReal.ofReal (3 * exp (-(k:ℝ)))) (p : ℕ) :
    Integrable (fun x => X x ^ p) ν ∧ (∫ x, X x ^ p ∂ν) ≤ momentConstant p := by
  let A (k : ℕ) := {x | (k:ℝ)-2 < X x}
  have ha (k : ℕ) : MeasurableSet (A k) := measurableSet_lt measurable_const hx
  have hb (k : ℕ) : ν (A k) ≤ ENNReal.ofReal (3 * exp (3-k)) := by
    by_cases h : 3 ≤ k
    · simpa only [A, Nat.cast_sub h, Nat.cast_ofNat, show (k:ℝ)-3+1 = k-2 by ring,
        neg_sub] using ht (k-3)
    have h' : (k:ℝ) ≤ 3 := by exact_mod_cast (show k ≤ 3 by omega)
    apply prob_le_one.trans
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith [one_le_exp_iff.mpr (sub_nonneg.mpr h')])
  let g (k : ℕ) := (A k).indicator (fun _ => ENNReal.ofReal ((k:ℝ)^p))
  have hg (k : ℕ) : Measurable (g k) := measurable_const.indicator (ha k)
  have he : (∫⁻ x, ENNReal.ofReal (X x ^ p) ∂ν) ≤ ENNReal.ofReal (momentConstant p) := by
    have hle (x : α) : ENNReal.ofReal (X x ^ p) ≤ ∑' k, g k x := by
      apply le_trans _ (le_tsum (fun k => g k x) (⌊X x⌋₊+1))
      have hmem : x ∈ A (⌊X x⌋₊+1) := by
        change (↑(⌊X x⌋₊+1) : ℝ)-2 < X x
        push_cast
        linarith [Nat.floor_le (h0 x)]
      unfold g
      rw [Set.indicator_of_mem hmem, Nat.cast_add, Nat.cast_one]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (h0 x) (Nat.lt_floor_add_one _).le _)
    apply (lintegral_mono hle).trans
    unfold momentConstant
    rw [lintegral_tsum (fun k => (hg k).aemeasurable),
      ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
        ((summable_pow_mul_exp_neg_nat_mul p zero_lt_one).mul_left _)]
    apply tsum_le_tsum
    intro k
    dsimp only
    unfold g
    rw [lintegral_indicator (ha k), lintegral_const, Measure.restrict_apply_univ]
    apply (mul_le_mul_right (hb k) _).trans
    rw [← ENNReal.ofReal_mul (by positivity), sub_eq_add_neg, exp_add, neg_one_mul]
    exact le_of_eq (congrArg ENNReal.ofReal (by ring))
  have hn : 0 ≤ᵐ[ν] fun x => X x ^ p := ae_of_all _ fun x => pow_nonneg (h0 x) _
  have hi : Integrable (fun x => X x ^ p) ν :=
    ⟨(hx.pow_const p).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hn).mpr (he.trans_lt ENNReal.ofReal_lt_top)⟩
  have hc : 0 ≤ momentConstant p := tsum_nonneg fun _ => by positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn] at he
  exact ⟨hi,(ENNReal.ofReal_le_ofReal_iff hc).mp he⟩

/-- Uniform moments of each decoded coordinate around its population mean.
The scale uses the actual public weights and includes both noise sources. -/
theorem weighted_anchor_moments (P : Measure (UnitBall (Euc d))) [IsProbabilityMeasure P]
    (hm : ∀ i, 0 < m i) (w : Fin n → ℝ) (hw : ∑ i, w i = 1) (j : Fin d)
    {a : ℝ} (ha : 0 < a) (hd : 0 < d) (he : 0 < ε) (he' : ε ≤ 1) (p : ℕ) :
    let S := 2 * √(∑ i, w i ^ 2 / m i) + 4*a*(d/ε)
    let X := fun z : Fin d → ℤ => |2*a*(z j:ℝ) - ∫ x, x.val j ∂P| / S
    let ν := (iidData m P).bind (weightedAnchor w a hd he)
    Integrable (fun z => X z ^ p) ν ∧ (∫ z, X z ^ p ∂ν) ≤ momentConstant p := by
  intro S X ν
  let V := ∑ i, w i ^ 2 / m i
  have hv : 0 < V := by
    obtain ⟨i,hi⟩ : ∃ i, w i ≠ 0 := by
      by_contra! h
      simp [h] at hw
    exact lt_of_lt_of_le (div_pos (sq_pos_of_ne_zero hi) (Nat.cast_pos.mpr (hm i)))
      (Finset.single_le_sum (f := fun l => w l ^ 2 / m l)
        (fun _ _ => by positivity) (Finset.mem_univ _))
  have hs : 0 < S := by unfold S; positivity
  have hν : IsProbabilityMeasure ν := by
    have : IsProbabilityMeasure (iidData m P) := by unfold iidData; infer_instance
    have hu (D : Reports m (UnitBall (Euc d))) :
        weightedAnchor w a hd he D Set.univ = 1 := by unfold weightedAnchor; exact measure_univ
    constructor
    unfold ν
    rw [Measure.bind_apply MeasurableSet.univ (anchor_measurable w a hd he).aemeasurable]
    simp [hu]
  apply moments_of_tail ν X Measurable.of_discrete (fun _ => div_nonneg (abs_nonneg _) hs.le)
  intro k
  let s := 2 * √V * (k+1)
  let t := ⌈(k:ℝ)*(d/ε)⌉₊
  have hd' : 1 ≤ (d:ℝ)/ε := (one_le_div he).mpr
    (he'.trans (by exact_mod_cast hd))
  have ht : (t:ℝ) + 1 ≤ 2 * (d/ε) * (k+1) := by
    have hceil : (t:ℝ) < (k:ℝ)*(d/ε)+1 := Nat.ceil_lt_add_one (by positivity)
    nlinarith [mul_nonneg (Nat.cast_nonneg k) (show 0 ≤ (d:ℝ)/ε by positivity)]
  have he1 : -(ε/d)*(t:ℝ) ≤ -(k:ℝ) := by
    have h := mul_le_mul_of_nonneg_left (Nat.le_ceil ((k:ℝ)*(d/ε)))
      (show 0 ≤ ε/d by positivity)
    rw [show ε/d * (k * (d/ε)) = k by field_simp] at h
    unfold t
    linarith
  have he2 : -(s^2)/(2*V) ≤ -(k:ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    unfold s
    rw [mul_pow, mul_pow, Real.sq_sqrt hv.le]
    nlinarith [mul_nonneg hv.le (sq_nonneg (k:ℝ)), mul_nonneg hv.le (Nat.cast_nonneg k)]
  apply le_trans _ ((weighted_population_tail P hm w hw j ha
    (show 0 ≤ s by unfold s; positivity) hd he t).trans (show _ ≤
      ENNReal.ofReal (3 * exp (-(k:ℝ))) from by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        change 2 * exp (-(s^2)/(2*V)) + _ ≤ _
        linarith [exp_le_exp.mpr he1,exp_le_exp.mpr he2]))
  apply measure_mono
  intro z hz
  have hscale : s + 2*a*(t+1) ≤ (k+1)*S := by
    change 2 * √V * (k+1) + _ ≤ (k+1)*(2 * √V + 4*a*(d/ε))
    linarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ 2*a by positivity)]
  exact hscale.trans_lt ((lt_div_iff₀ hs).mp hz)

/-- Decoded error in Euclidean norm. All real orders p ≥ 1 are covered by
rounding the exponent up on the part of the integral above one. -/
theorem weighted_norm_moments (P : Measure (UnitBall (Euc d))) [IsProbabilityMeasure P]
    (hm : ∀ i, 0 < m i) (w : Fin n → ℝ) (hw : ∑ i, w i = 1)
    {a p : ℝ} (ha : 0 < a) (hd : 0 < d) (he : 0 < ε) (he' : ε ≤ 1) (hp : 1 ≤ p) :
    let S := 2 * √(∑ i, w i ^ 2 / m i) + 4*a*(d/ε)
    let Y := fun z : Fin d → ℤ => (WithLp.toLp 2 (fun j =>
      2*a*(z j:ℝ) - ∫ x, x.val j ∂P) : Euc d)
    let ν := (iidData m P).bind (weightedAnchor w a hd he)
    Integrable (fun z => (‖Y z‖ / (√d * S)) ^ p) ν ∧
      (∫ z, (‖Y z‖ / (√d * S)) ^ p ∂ν) ≤ 1 + d * momentConstant ⌈p⌉₊ := by
  intro S Y ν
  have hs : 0 < S := by unfold S; positivity
  have hν : IsProbabilityMeasure ν := by
    have : IsProbabilityMeasure (iidData m P) := by unfold iidData; infer_instance
    have hu (D : Reports m (UnitBall (Euc d))) :
        weightedAnchor w a hd he D Set.univ = 1 := by unfold weightedAnchor; exact measure_univ
    constructor
    unfold ν
    rw [Measure.bind_apply MeasurableSet.univ (anchor_measurable w a hd he).aemeasurable]
    simp [hu]
  let X := fun j (z : Fin d → ℤ) => (|(Y z) j| / S) ^ ⌈p⌉₊
  let f := fun z => (‖Y z‖ / (√d * S)) ^ p
  have hX (j : Fin d) : Integrable (X j) ν ∧ (∫ z, X j z ∂ν) ≤ momentConstant ⌈p⌉₊ :=
    weighted_anchor_moments P hm w hw j ha hd he he' _
  have hsum : Integrable (fun z => ∑ j, X j z) ν :=
    integrable_finsetSum _ fun i _ => (hX i).1
  have hle (z) : f z ≤ 1 + ∑ j, X j z := by
    let : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
    obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image Finset.univ
      (fun i => |(Y z) i|) Finset.univ_nonempty
    have hb : ‖Y z‖ ≤ √d * |(Y z) j| := by
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq,
        mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
      simpa only [Real.norm_eq_abs, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.univ) fun i hi =>
          pow_le_pow_left₀ (abs_nonneg _) (hmax i hi) 2
    have hj' : X j z ≤ ∑ i, X i z :=
      Finset.single_le_sum (f := fun i => X i z) (fun i _ => by unfold X; positivity) hj
    have hr : ‖Y z‖ / (√d * S) ≤ |(Y z) j| / S := by
      rw [div_le_div_iff₀ (by positivity) hs]
      nlinarith [mul_le_mul_of_nonneg_right hb hs.le]
    unfold f
    rcases le_total (‖Y z‖ / (√d * S)) 1 with h | h
    · exact (Real.rpow_le_one (by positivity) h (by linarith : 0 ≤ p)).trans
        (le_add_of_nonneg_right ((show 0 ≤ X j z by unfold X; positivity).trans hj'))
    have hu := Real.rpow_le_rpow_of_exponent_le h (Nat.le_ceil p)
    rw [Real.rpow_natCast] at hu
    exact hu.trans ((pow_le_pow_left₀ (by positivity) hr _).trans
      (hj'.trans (le_add_of_nonneg_left zero_le_one)))
  have hi : Integrable (fun z => 1 + ∑ j, X j z) ν := (integrable_const _).add hsum
  have hf : Integrable f ν := hi.mono Measurable.of_discrete.aestronglyMeasurable
    (ae_of_all _ fun z => by
      have h0 : 0 ≤ f z := by unfold f; positivity
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      exact (hle z).trans (le_abs_self _))
  refine ⟨hf,(integral_mono hf hi hle).trans ?_⟩
  rw [integral_add (integrable_const _) hsum, integral_const, probReal_univ, one_smul,
    integral_finsetSum _ (fun j _ => (hX j).1)]
  apply add_le_add_right
  simpa using Finset.sum_le_sum (s := Finset.univ) fun j _ => (hX j).2

theorem ordinary_norm_moments (P : Measure (UnitBall (Euc d))) [IsProbabilityMeasure P]
    (hn : 0 < n) (hd : 0 < d) (he : 0 < ε) (he' : ε ≤ 1) {p : ℝ} (hp : 1 ≤ p) :
    let S := 2 * √(1/(n:ℝ)) + 4*d/(ε*n)
    let Y := fun z : Fin d → ℤ => (WithLp.toLp 2 (fun j =>
      2*(1/(n:ℝ))*(z j:ℝ) - ∫ x, x.val j ∂P) : Euc d)
    let ν := (iidData (fun _ : Fin n => 1) P).bind
      (weightedAnchor (fun _ => 1/(n:ℝ)) (1/n) hd he)
    Integrable (fun z => (‖Y z‖ / (√d * S)) ^ p) ν ∧
      (∫ z, (‖Y z‖ / (√d * S)) ^ p ∂ν) ≤ 1 + d * momentConstant ⌈p⌉₊ := by
  let w := fun _ : Fin n => 1/(n:ℝ)
  have hw : ∑ i, w i = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hc : (∑ i, w i ^ 2 / ((1:ℕ):ℝ)) = 1/n := by
    simp only [w, Nat.cast_one, div_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have ht := weighted_norm_moments (m := fun _ : Fin n => 1) P
    (fun _ => Nat.zero_lt_one) w hw (a := 1/n) (by positivity) hd he he' hp
  rw [hc, show 4*(1/(n:ℝ))*(d/ε) = 4*d/(ε*n) by ring] at ht
  exact ht

end Concentration

section StatisticalWitness
variable {m : Fin n → ℕ}

def signEstimate (i : Fin n) (j : Fin (m i)) (D : Reports m (UnitBall ℝ)) :=
  signLaw (D i j).val

lemma sign_expected (x μ : ℝ) :
    Integrable (fun y => dist y μ) (signLaw x) ∧
    (∫ y, dist y μ ∂signLaw x) = if 0 ≤ x then
      2/3 * |1/2 - μ| + 1/3 * |-1/2 - μ|
    else 1/3 * |1/2 - μ| + 2/3 * |-1/2 - μ| := by
  have hi (p z : ℝ) : Integrable (fun y => dist y μ) (point p z) :=
    Integrable.smul_measure (integrable_dirac (by simp)) ENNReal.ofReal_ne_top
  unfold signLaw
  split_ifs <;> refine ⟨(hi _ _).add_measure (hi _ _), ?_⟩ <;>
    rw [integral_add_measure (hi _ _) (hi _ _)] <;>
    simp [point, integral_smul_measure, Real.dist_eq,
      ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 2/3)]

theorem sign_statistical_upper (i : Fin n) (j : Fin (m i)) :
    Measurable (signEstimate i j) ∧ ProbPureDP (signEstimate i j) Replace 1 ∧
      StatAccurate (signEstimate i j) (5/6) := by
  let X := fun D : Reports m (UnitBall ℝ) => (D i j).val
  have hx : Measurable X := by unfold X; fun_prop
  refine ⟨Measurable.ite (measurableSet_le measurable_const hx) measurable_const measurable_const,
    signLaw_pure X Replace, ?_⟩
  intro P hP
  let μ := ∫ x : UnitBall ℝ, x.val ∂P
  let ν := iidData m P
  have hν : IsProbabilityMeasure ν := by unfold ν iidData; infer_instance
  let f := fun D => ∫ y, dist y μ ∂signEstimate i j D
  have hmp : MeasurePreserving (fun D : Reports m (UnitBall ℝ) => D i j) ν P :=
    (measurePreserving_eval (fun _ : Fin (m i) => P) j).comp
      (measurePreserving_eval (fun k => Measure.pi (fun _ : Fin (m k) => P)) i)
  have hsub : Measurable (fun x : UnitBall ℝ => x.val) := measurable_subtypeVal
  have hmean : (∫ D, X D ∂ν) = μ := by
    rw [show μ = ∫ x, x.val ∂P from rfl, ← hmp.map_eq,
      integral_map hmp.measurable.aemeasurable hsub.aestronglyMeasurable]
  have hb (D) : |X D| ≤ 1 := (D i j).property
  have hi : Integrable X ν := (integrable_const (1:ℝ)).mono hx.aestronglyMeasurable
    (ae_of_all _ fun D => by simpa using hb D)
  have hμ : |μ| ≤ 1 := by
    rw [← hmean, ← Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    exact (integral_mono hi.norm (integrable_const 1) (fun D => hb D)).trans_eq (by simp)
  have hf (D) : f D = if 0 ≤ X D then
      2/3 * |1/2 - μ| + 1/3 * |-1/2 - μ|
    else 1/3 * |1/2 - μ| + 2/3 * |-1/2 - μ| := (sign_expected _ _).2
  have hfi : Integrable f ν := by
    rw [funext hf]
    exact Integrable.piecewise (s := {D | 0 ≤ X D})
      (measurableSet_le measurable_const hx).nullMeasurableSet
      (integrable_const _).integrableOn (integrable_const _).integrableOn
  refine ⟨ae_of_all _ fun D => (sign_expected (X D) μ).1, hfi, ?_⟩
  change (∫ D, f D ∂ν) ≤ 5/6
  have hbμ := abs_le.mp hμ
  rcases le_total 0 μ with h | h
  · have hle (D) : f D ≤ 5/6 + μ/3 - X D/3 := by
      rw [hf, abs_eq_max_neg, abs_eq_max_neg, max_def, max_def]
      have := abs_le.mp (hb D)
      split_ifs <;> linarith
    apply (integral_mono hfi ((integrable_const _).sub (hi.div_const 3)) hle).trans
    simp only [Pi.sub_apply]
    rw [integral_sub (integrable_const _) (hi.div_const _), integral_const, probReal_univ,
      one_smul, integral_div, hmean]
    linarith
  · have hle (D) : f D ≤ 5/6 - μ/3 + X D/3 := by
      rw [hf, abs_eq_max_neg, abs_eq_max_neg, max_def, max_def]
      have := abs_le.mp (hb D)
      split_ifs <;> linarith
    apply (integral_mono hfi ((integrable_const _).add (hi.div_const 3)) hle).trans
    simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) (hi.div_const _), integral_const, probReal_univ,
      one_smul, integral_div, hmean]
    linarith

end StatisticalWitness

section Limit
open Module Filter Topology
variable {V : Type} [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]
  [NormedSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
  {m m' : Fin n → ℕ} {a δ : ℝ}

def statisticalBounds (V : Type) [NormedAddCommGroup V] [MeasurableSpace V] [NormedSpace ℝ V]
    (m : Fin n → ℕ) (ε δ : ℝ) : Set ℝ :=
  {a | ∃ M : Reports m (UnitBall V) → Measure V,
    Measurable M ∧ ProbApproxDP M Replace ε δ ∧ StatAccurate M a}

def statRisk (V : Type) [NormedAddCommGroup V] [MeasurableSpace V] [NormedSpace ℝ V]
    (m : Fin n → ℕ) (ε δ : ℝ) := sInf (statisticalBounds V m ε δ)

lemma discard_row {k l : ℕ} (h : k ≤ l) :
    ∃ f : (Fin l → α) → Fin k → α, Measurable f ∧
      ∀ P : Measure α, IsProbabilityMeasure P →
        MeasurePreserving f (Measure.pi fun _ => P) (Measure.pi fun _ => P) := by
  induction h with
  | refl => exact ⟨id,measurable_id,fun _ _ => MeasurePreserving.id _⟩
  | @step l _ ih =>
    obtain ⟨f,hf,hp⟩ := ih
    let g := Prod.snd ∘ MeasurableEquiv.piFinSuccAbove (fun _ : Fin (l+1) => α) 0
    have hg : Measurable g := measurable_snd.comp (MeasurableEquiv.measurable _)
    refine ⟨f ∘ g,hf.comp hg,fun P hP => (hp P hP).comp ?_⟩
    exact measurePreserving_snd.comp
      (measurePreserving_piFinSuccAbove (fun _ : Fin (l+1) => P) 0)

omit [BorelSpace V] [FiniteDimensional ℝ V] [Nontrivial V] in
theorem statistical_discard (h : m ≤ m') :
    statisticalBounds V m ε δ ⊆ statisticalBounds V m' ε δ := by
  rintro a ⟨M,hm,hp,hu⟩
  choose f hf hf' using fun i => discard_row (α := UnitBall V) (h i)
  let F : Reports m' (UnitBall V) → Reports m (UnitBall V) := fun D i => f i (D i)
  have hF : Measurable F := Measurable.of_eval fun i => (hf i).comp (measurable_pi_apply i)
  refine ⟨M ∘ F,hm.comp hF,⟨fun _ => hp.1 _,hp.2.1,hp.2.2.1,?_⟩,?_⟩
  · rintro D D' ⟨i,hi⟩
    exact hp.2.2.2 _ _ ⟨i,fun j hj => by unfold F; rw [hi j hj]⟩
  intro P hP
  have he : MeasurePreserving F (iidData m' P) (iidData m P) :=
    measurePreserving_pi _ _ (f := f) (fun i => hf' i P hP)
  obtain ⟨h0,h1,h2⟩ := hu P hP
  refine ⟨he.quasiMeasurePreserving.ae h0, he.integrable_comp_of_integrable h1, ?_⟩
  rw [← he.map_eq] at h1 h2
  rw [integral_map he.measurable.aemeasurable h1.aestronglyMeasurable] at h2
  exact h2

omit [Nontrivial V] in
lemma stat_constant (he : 0 ≤ ε) (hd : 0 ≤ δ) : 1 ∈ statisticalBounds V m ε δ := by
  refine ⟨fun _ => Measure.dirac (0:V), measurable_const,
    ⟨fun _ => inferInstance, he, hd, ?_⟩, ?_⟩
  · intro _ _ _ A _
    have h : (1:ℝ≥0∞) ≤ ENNReal.ofReal (exp ε) := by
      simpa using ENNReal.ofReal_le_ofReal (one_le_exp_iff.mpr he)
    exact le_add_right (le_mul_of_one_le_left zero_le h)
  intro P hP
  have : IsProbabilityMeasure (iidData m P) := by unfold iidData; infer_instance
  refine ⟨ae_of_all _ fun _ => integrable_dirac (by simp),integrable_const _,?_⟩
  simp only [integral_dirac, integral_const, probReal_univ, one_smul, dist_zero_left]
  exact norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun x => x.property)
    |>.trans_eq (by simp)

theorem statistical_lower (he : 0 ≤ ε) (he' : ε ≤ 1) (hh : 10 ≤ H)
    (hd : 0 ≤ δ) (hb : δ ≤ budget ε H) (ht : n*ε ≤ 2*H-10) :
    rate (finrank ℝ V) (n*ε) H / 4096 ≤ statRisk V m ε δ := by
  apply le_csInf ⟨1,stat_constant he hd⟩
  rintro a ⟨M,hm,hp,hu⟩
  exact full_prefix_lower hm hp he' hh hb ht hu

/-- Monotone multiplicities have a genuine limiting minimax risk. The lower
bound uses the entire cohort and thus requires the entire cohort below the
transition. -/
theorem multiplicity_limit (profiles : ℕ → Fin n → ℕ) (hmono : Monotone profiles)
    (he : 0 ≤ ε) (he' : ε ≤ 1) (hh : 10 ≤ H) (hd : 0 ≤ δ) (hb : δ ≤ budget ε H)
    (ht : n*ε ≤ 2*H-10) :
    Tendsto (fun k => statRisk V (profiles k) ε δ) atTop
      (𝓝 (⨅ k, statRisk V (profiles k) ε δ)) ∧
    rate (finrank ℝ V) (n*ε) H / 4096 ≤ ⨅ k, statRisk V (profiles k) ε δ := by
  have hlo (k : ℕ) : rate (finrank ℝ V) (n*ε) H / 4096 ≤ statRisk V (profiles k) ε δ :=
    statistical_lower he he' hh hd hb ht
  refine ⟨tendsto_atTop_ciInf ?_ ⟨_,Set.forall_mem_range.mpr hlo⟩,le_ciInf hlo⟩
  intro k l hkl
  apply csInf_le_csInf _ ⟨1,stat_constant he hd⟩ (statistical_discard (hmono hkl))
  refine ⟨rate (finrank ℝ V) (n*ε) H / 4096, ?_⟩
  rintro a ⟨M,hm,hp,hu⟩
  exact full_prefix_lower hm hp he' hh hb ht hu

/-- Removing at most one unit of total privacy expenditure changes either
branch of the rate by at most a constant factor. -/
lemma rate_prefix_comparison {d : ℕ} (hd : 0 < d) {t u : ℝ} (ht : 0 ≤ t)
    (hu : t ≤ u) (hs : u ≤ t+1) (hh : u ≤ 2*H) :
    rate d t H ≤ 6 * rate d u H := by
  have hm := min_le_min hu (le_refl H)
  have hm' : min u H ≤ min t H + 1 := by
    rcases min_choice t H with h | h <;> rw [h] <;>
      linarith [min_le_left u H, min_le_right u H]
  have hl : 0 ≤ L u H := by
    unfold L
    exact sub_nonneg.mpr (le_min (by linarith) (by linarith))
  have hl' : 0 ≤ L t H := by
    unfold L
    exact sub_nonneg.mpr (le_min (by linarith) (by linarith))
  rw [rate, rate]
  split_ifs with h
  · have h1 : exp (-t/2) ≤ 3 * exp (-u/2) := by
      apply le_trans _ (mul_le_mul_of_nonneg_right (show exp 1 ≤ 3 by linarith [exp_one_lt_d9])
        (exp_pos _).le)
      rw [← exp_add, exp_le_exp]
      linarith
    have h2 : √(1+L t H) ≤ 2 * √(1+L u H) := by
      have hb : L t H ≤ L u H + 1 := by unfold L; linarith
      nlinarith [Real.sq_sqrt (show 0 ≤ 1+L t H by linarith),
        Real.sq_sqrt (show 0 ≤ 1+L u H by linarith),Real.sqrt_nonneg (1+L u H)]
    exact (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq (by ring)
  · rw [scale, scale, ← exp_add, ← exp_add]
    apply le_trans _ (mul_le_mul_of_nonneg_right (show exp 1 ≤ 6 by linarith [exp_one_lt_d9])
      (exp_pos _).le)
    rw [← exp_add, exp_le_exp]
    unfold F L
    have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hd') (sub_nonneg.mpr hm),
      mul_nonneg (show 0 ≤ (d:ℝ) by positivity) (show 0 ≤ t + 1 - u by linarith)]

/-- Prefix bound with unrestricted multiplicities when the tail has at most
one unit of total privacy expenditure and the full cohort is subcritical. -/
theorem small_tail_prefix_lower {k : ℕ} (hk : k ≤ n)
    (he : 0 ≤ ε) (he' : ε ≤ 1) (hh : 10 ≤ H)
    (hd : 0 ≤ δ) (hb : δ ≤ budget ε H) (ht : n*ε ≤ 2*H-10)
    (hs : n*ε ≤ k*ε + 1) :
    rate (finrank ℝ V) (k*ε) H / 24576 ≤ statRisk V m ε δ := by
  have h := rate_prefix_comparison (d := finrank ℝ V) finrank_pos
    (show 0 ≤ (k:ℝ)*ε by positivity)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) he) hs (show n*ε ≤ 2*H by linarith)
  exact le_trans (by linarith) (statistical_lower he he' hh hd hb ht)

end Limit

section SpecAuditWitnesses

abbrev LargeBall := EuclideanSpace ℝ (Fin 32)

theorem long_pure_witness :
    10*32 < L 1024 1024 ∧ exp 17 * rate 32 1024 1024 < 1 ∧
    ∃ M : Reports (fun _ : Fin 1024 => 1) (UnitBall LargeBall) → Measure LargeBall,
      Measurable M ∧ ProbPureDP M Replace 1 ∧ Accurate M (exp 17 * rate 32 1024 1024) := by
  refine ⟨by norm_num [L], ?_, ?_⟩
  · rw [regime_one (by decide) le_rfl, ← exp_add, exp_lt_one_iff]
    norm_num
  · have hd : Module.finrank ℝ LargeBall = 32 := finrank_euclideanSpace_fin
    simpa only [hd, Nat.cast_ofNat, mul_one] using long_first_regime_upper (V := LargeBall)
      (ε := 1) (H := 1024) (m := fun _ : Fin 1024 => 1) zero_le_one le_rfl
      (fun _ => Nat.zero_lt_one) (by norm_num) (by rw [hd]; decide) (by rw [hd]; norm_num)

theorem positive_radius_witness :
    ∃ M : (Fin 60 → ℝ) → Measure ℝ, Measurable M ∧ ProbPureDP M Replace 1 ∧
      ProbApproxDP M Replace 1 (budget 1 10) ∧ Robust M (1/100) (8/100) ∧ (8/100 : ℝ) < 1 := by
  have hr : exp (-(↑(60:ℕ)*1)/(2*(Module.finrank ℝ ℝ + 1))) ≤ 1/100 := by
    convert small_exp (show (10:ℝ) ≤ 15 by norm_num) using 2
    norm_num
  obtain ⟨M,hm,hp,hu⟩ := robust_radius_upper zero_le_one hr
  refine ⟨M,hm,hp,hp.toProbApproxDP ?_,by convert hu using 1; norm_num,by norm_num⟩
  exact mul_nonneg (sub_nonneg.mpr (one_le_exp_iff.mpr zero_le_one)) (exp_pos _).le

open Filter Topology in
/-- One heavy and one ordinary user. The lower bound is uniform even as
the first row tends to infinite multiplicity. -/
theorem two_tier_limit_witness :
    ∃ c : ℝ, Tendsto (fun k : ℕ => statRisk ℝ (fun i : Fin 2 => if i = 0 then k+1 else 1)
      1 0) atTop (𝓝 c) ∧ 0 < c ∧ c ≤ 5/6 ∧ (5/6:ℝ) < 1 := by
  let p := fun (k : ℕ) (i : Fin 2) => if i = 0 then k+1 else 1
  have hm : Monotone p := by
    intro k l h i
    by_cases hi : i = 0 <;> simp [p,hi,h]
  have hb : 0 ≤ budget 1 10 :=
    mul_nonneg (sub_nonneg.mpr (one_le_exp_iff.mpr zero_le_one)) (exp_pos _).le
  obtain ⟨hl,ha⟩ := multiplicity_limit (V := ℝ) p hm zero_le_one le_rfl le_rfl
    le_rfl hb (by norm_num)
  have hlo (k : ℕ) : rate (Module.finrank ℝ ℝ) (↑(2:ℕ)*1) 10 / 4096 ≤
      statRisk ℝ (p k) 1 0 := statistical_lower zero_le_one le_rfl le_rfl le_rfl hb (by norm_num)
  refine ⟨_,hl,lt_of_lt_of_le ?_ ha,?_,by norm_num⟩
  · norm_num [rate,L]
    positivity
  apply (ciInf_le (f := fun k => statRisk ℝ (p k) 1 0)
    ⟨_,Set.forall_mem_range.mpr hlo⟩ 0).trans
  obtain ⟨hM,hp,hu⟩ := sign_statistical_upper (m := p 0) 0 ⟨0,by simp [p]⟩
  refine csInf_le (s := statisticalBounds ℝ (p 0) 1 0) ?_ ⟨_,hM,hp.toProbApproxDP le_rfl,hu⟩
  refine ⟨rate (Module.finrank ℝ ℝ) (↑(2:ℕ)*1) 10 / 4096, ?_⟩
  rintro a ⟨M,hM,hp,hu⟩
  exact full_prefix_lower hM hp le_rfl le_rfl hb (by norm_num) hu

end SpecAuditWitnesses

#print axioms weighted_anchor_moments
#print axioms weighted_norm_moments
#print axioms ordinary_norm_moments
#print axioms moments_of_tail
#print axioms seedWeight_bounds
#print axioms exponential_cover
#print axioms weighted_sample_mgf
#print axioms anchor_measurable
#print axioms weighted_population_tail
#print axioms rate_prefix_comparison
#print axioms small_tail_prefix_lower
#print axioms anchored_private
#print axioms weighted_sensitivity
#print axioms weighted_anchor_private
#print axioms ordinary_anchor_private
#print axioms weighted_anchor_tail
#print axioms full_prefix_lower
#print axioms statistical_lower
#print axioms sign_statistical_upper
#print axioms statistical_discard
#print axioms multiplicity_limit
#print axioms two_tier_limit_witness
#print axioms bounded_net
#print axioms net_measurable
#print axioms net_private
#print axioms net_robust
#print axioms robust_pure_upper
#print axioms robust_radius_upper
#print axioms blanket_pure
#print axioms quantized_pure
#print axioms pure_consensus_upper
#print axioms long_first_regime_upper
#print axioms affine_sampler
#print axioms anchor_parallel
#print axioms long_pure_witness
#print axioms positive_radius_witness

#print axioms profile_measurable
#print axioms minimax_lower
#print axioms minimax_short_upper
#print axioms minimax_exact
#print axioms activate_measurable
#print axioms path_product
#print axioms replacement_path
#print axioms regime_one
#print axioms regime_two
#print axioms two_regime_lower
#print axioms multiradius_lower
#print axioms one_dimensional_lower
#print axioms activate_probability
#print axioms activate_private
#print axioms unanimous_error
#print axioms fine_only_bound
#print axioms exact_recovery
#print axioms profile_private
#print axioms profile_exact
#print axioms short_upper
#print axioms transition_window
#print axioms first_witness
#print axioms second_witness
#print axioms pure_witness
#print axioms zero_rejected
#print axioms deterministic_rejected
#print axioms independent_rejected

end DPTheory.HeavyUserConsensus
end
end

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  for (c, ci) in env.constants.map₂.toList do
    if ci.isUnsafe || ci.isPartial || Lean.isExtern env c ||
        (Lean.Compiler.getImplementedBy? env c).isSome then
      throwError "Unexpected implementation attribute on {c}"
    match ci with
    | .axiomInfo _ | .opaqueInfo _ => throwError "Unexpected axiom or opaque declaration {c}"
    | _ => pure ()
    for ax in ← liftCoreM (Lean.collectAxioms c) do
      unless allowed.contains ax do
        throwError "{c} depends on disallowed axiom {ax}"
    checked := checked + 1
  if checked == 0 then throwError "No local declarations checked"
  logInfo m!"HeavyUserConsensus automated axiom gate PASSED: {checked} declarations axiom-checked; 0 sorry, 0 custom axioms, 0 opaque, 0 unsafe/partial/extern/implemented_by; all axioms ⊆ \{propext, Classical.choice, Quot.sound}."
