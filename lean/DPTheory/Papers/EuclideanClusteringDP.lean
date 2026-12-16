/-
Copyright (c) 2026 DPTheory Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DPTheory
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Analysis.Complex.ExponentialBounds
meta import Lean.Util.CollectAxioms

/-!
# Euclidean clustering with private center release

This is a partial formalization of *Explicit Small Constants for Polynomial-Time
Differentially Private High-Dimensional Euclidean Clustering*.

* Preliminaries. `assignment_cost` and `attained` use the actual minimum over
  k-tuples in the closed Euclidean unit ball. Repetition is allowed. The data
  are indexed, so collocated points and empty datasets are included.
* Information-theoretic baseline. `exists_grid`, `finite_tail`, `net_clustering`
  and `capacity_clustering` prove a full-dimensional variant. The mechanism
  samples an ordered tuple with exponential weights. Hamming privacy uses
  public n. Add/remove privacy uses a fixed public grid for every dataset
  and utility uses an upper bound N on n. `report_private` includes the
  nearest index for a public query. Training assignments are internal.
* Main theorem comparison. `private_kmedian` and `private_kmeans` specialize
  a factor-one bound to 2w+1+η and 4w+1+η. The additive penalty is
  (4 + 2^(p+1) (k d log(1+2(n+1)ε) + log(1/β))) / ε.
  This search is exponential in general and the net uses classical choice.
  These results do not prove Theorem 1.1.
* Stage 3. `pythagoras`, `weighted_identity`, `snapping`, `median_transport`
  and `stage_three` prove the geometric inequalities for exact summaries,
  with the actual bicriteria excess displayed. Compactness supplies an exact
  optimizer. No efficiency or noisy weighted solver guarantee is claimed.
* Parallel lifting, means part, R = 1. `Gaussian.lift_insert_private` and
  `Gaussian.lift_replace_private` prove both guarded privacy notions for the
  projected noisy count/sum mechanism. `Gaussian.lift_log_tail` proves
  excess over the given partition variance at most m (4τ + 9L), with
  L = √(4v(d+1+log(1/β))) for noise variance v and any public τ > 0.
  `Gaussian.lift_accuracy` gives a separate second-moment proof.
  `Gaussian.budget_sandwich` checks the privacy calibration bounds.
  `Gaussian.one_mean` gives the one-center means guarantee against OPT.
* `SpecAuditWitnesses` tests both objectives, including separated groups,
  and rejects zero measures, deterministic exact centroid release and
  data-independent laws for the stated accuracy target.

Unverified claims include the private count and JL clipping analysis, lattice
enumeration, adaptive hazard argument, private Mettu–Plaxton and ring-net
stages, private median PGD, noisy solver and four-stage composition,
runtime bounds, Gaussian fingerprinting lower bound (Theorem 1.2)
and the general sharpness construction. The net proof and Gaussian accounting
adapt local DPTheory.Paper11 proofs. The adjacency lemma follows Paper06.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal BigOperators Classical
namespace DPTheory.EuclideanClustering

abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

-- Adapted from DPTheory.Paper11.exists_euclidean_net, retaining the inside-ball property.
theorem exists_euclidean_net {d : ℕ} (hd : 0 < d) {R γ : ℝ} (hR : 0 ≤ R) (hγ : 0 < γ) :
    ∃ (N : Finset (Vec d)), N.Nonempty ∧ (∀ c ∈ N, ‖c‖ ≤ R) ∧
      (∀ w : Vec d, ‖w‖ ≤ R → ∃ w' ∈ N, ‖w - w'‖ ≤ γ) ∧
      (N.card : ℝ) ≤ (1 + 2 * R / γ) ^ d := by
  classical
  have : Nontrivial (Vec d) := by
    refine ⟨⟨0, EuclideanSpace.single ⟨0, hd⟩ 1, fun h => ?_⟩⟩
    have h0 := congrArg (fun v : Vec d => v.ofLp ⟨0, hd⟩) h
    simp [EuclideanSpace.single] at h0
  have hfinrank : Module.finrank ℝ (Vec d) = d := finrank_euclideanSpace_fin
  have hvol1_pos : 0 < (volume : Measure (Vec d)) (Metric.ball 0 1) :=
    Metric.measure_ball_pos volume 0 zero_lt_one
  have hvol1_ne_top : (volume : Measure (Vec d)) (Metric.ball 0 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hcancel_vol : ∀ a b : ℝ≥0∞,
      a * (volume : Measure (Vec d)) (Metric.ball 0 1) ≤
        b * (volume : Measure (Vec d)) (Metric.ball 0 1) → a ≤ b := by
    intro a b h
    have h1 := mul_le_mul_right h (((volume : Measure (Vec d)) (Metric.ball 0 1))⁻¹)
    rwa [mul_left_comm, mul_left_comm _ b, ENNReal.inv_mul_cancel hvol1_pos.ne' hvol1_ne_top,
         mul_one, mul_one] at h1
  set r₀ : ℝ := γ / 2
  have hr₀ : 0 < r₀ := by dsimp only [r₀]; positivity
  let IsPack : Finset (Vec d) → Prop := fun U =>
    (∀ c ∈ U, ‖c‖ ≤ R) ∧ (∀ c ∈ U, ∀ c' ∈ U, c ≠ c' → γ ≤ ‖c - c'‖)
  set B_max : ℕ := Nat.ceil ((1 + 2 * R / γ) ^ d)
  have hcard_real : ∀ U : Finset (Vec d), IsPack U → (U.card : ℝ) ≤ (1 + 2 * R / γ) ^ d := by
    intro U ⟨hU_ball, hU_sep⟩
    have hdisj : Set.PairwiseDisjoint (U : Set (Vec d)) (fun c => Metric.ball c r₀) := by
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
    have hsub : (⋃ c ∈ (U : Set (Vec d)), Metric.ball c r₀) ⊆ Metric.closedBall (0 : Vec d) (R + r₀) := by
      intro x hx
      simp only [Set.mem_iUnion] at hx
      obtain ⟨c, hc, hx_ball⟩ := hx
      rw [Metric.mem_closedBall, dist_zero_right]
      rw [Metric.mem_ball, dist_eq_norm] at hx_ball
      calc ‖x‖ = ‖(x - c) + c‖ := by abel_nf
        _ ≤ ‖x - c‖ + ‖c‖ := norm_add_le _ _
        _ ≤ r₀ + R := add_le_add hx_ball.le (hU_ball c hc)
        _ = R + r₀ := add_comm _ _
    have hvol_union : (volume : Measure (Vec d)) (⋃ c ∈ (U : Set (Vec d)), Metric.ball c r₀) =
        ∑ c ∈ U, volume (Metric.ball c r₀) :=
      measure_biUnion_finset hdisj fun _ _ => measurableSet_ball
    have hvol_le := measure_mono (μ := (volume : Measure (Vec d))) hsub
    rw [hvol_union] at hvol_le
    simp_rw [Measure.addHaar_ball volume _ hr₀.le, hfinrank] at hvol_le
    rw [Measure.addHaar_closedBall volume (0 : Vec d) (by linarith), hfinrank,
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
  have hS_ne : (Finset.filter (fun k => ∃ U : Finset (Vec d), IsPack U ∧ U.card = k)
      (Finset.range (B_max + 1))).Nonempty := by
    refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨{0}, ⟨?_, ?_⟩, rfl⟩⟩⟩
    · intro c hc; simp only [Finset.mem_singleton] at hc; subst hc; simpa using hR
    · intro c hc c' hc' hne; simp only [Finset.mem_singleton] at hc hc'; exact absurd (hc.trans hc'.symm) hne
  let M : ℕ := (Finset.filter (fun k => ∃ U : Finset (Vec d), IsPack U ∧ U.card = k)
      (Finset.range (B_max + 1))).max' hS_ne
  obtain ⟨U, hU_pack, hU_card⟩ := (Finset.mem_filter.mp (Finset.max'_mem _ hS_ne)).2
  have hM_pos : 0 < M := by
    have h1_mem : 1 ∈ Finset.filter (fun k => ∃ U : Finset (Vec d), IsPack U ∧ U.card = k)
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
  let U' : Finset (Vec d) := insert w U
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
  have hmem' : M + 1 ∈ Finset.filter (fun k => ∃ U : Finset (Vec d), IsPack U ∧ U.card = k)
      (Finset.range (B_max + 1)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨U', hU'_pack, hU'_card⟩⟩
  have hle_M := Finset.le_max' _ (M + 1) hmem'
  omega
lemma hammingAdj_exists_diff {n : ℕ} {X : Type*} [DecidableEq X]
    {S S' : Fin n → X} (h : HammingAdj S S') :
    S = S' ∨ ∃ i₀ : Fin n, ∀ j : Fin n, j ≠ i₀ → S j = S' j := by
  unfold HammingAdj HammingDist hammingDist at h
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h0 | h1
  · left
    funext j
    by_contra hne
    have hmem : j ∈ Finset.univ.filter (fun i => S i ≠ S' i) := by simp [hne]
    have hpos : 0 < (Finset.univ.filter (fun i => S i ≠ S' i)).card :=
      Finset.card_pos.mpr ⟨j, hmem⟩
    omega
  · right
    obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h1
    refine ⟨i₀, fun j hj => ?_⟩
    by_contra hne
    have hmem : j ∈ Finset.univ.filter (fun i => S i ≠ S' i) := by simp [hne]
    rw [hi₀, Finset.mem_singleton] at hmem
    exact hj hmem

/-- A direct likelihood-ratio proof. The conservative zCDP budget here is ε. -/
theorem zcdp_of_pure {A B : Type*} [MeasurableSpace B] {M : A → Measure B}
    {adj : A → A → Prop} {ε : ℝ} (h : ProbPureDP M adj ε) : ProbZCDP M adj ε := by
  obtain ⟨hp, he, hd⟩ := h
  let : ∀ a, IsProbabilityMeasure (M a) := hp
  refine ⟨hp, he, ?_⟩
  intro x y hxy r hr
  have hac := hd.absolutelyContinuous hxy
  have hr1 : 0 < r - 1 := by linarith
  have hi : ∫⁻ z, ((M x).rnDeriv (M y) z) ^ r ∂(M y) ≤
      ENNReal.ofReal (exp ((r - 1) * ε)) := by
    calc
      _ ≤ ∫⁻ z, ENNReal.ofReal (exp ((r - 1) * ε)) * (M x).rnDeriv (M y) z ∂(M y) := by
        apply lintegral_mono_ae
        filter_upwards [hd.rnDeriv_le hxy] with z hz
        rw [show (r - 1) * ε = ε * (r - 1) by ring, Real.exp_mul,
          ← ENNReal.ofReal_rpow_of_pos (exp_pos _)]
        have hh := ENNReal.rpow_add_of_nonneg (x := (M x).rnDeriv (M y) z)
          (r - 1) 1 hr1.le zero_le_one
        rw [sub_add_cancel, ENNReal.rpow_one] at hh
        rw [hh]
        exact mul_le_mul_left (ENNReal.rpow_le_rpow hz hr1.le) _
      _ = _ := by
        rw [lintegral_const_mul _ (Measure.measurable_rnDeriv _ _),
          Measure.lintegral_rnDeriv hac, measure_univ, mul_one]
  have ht := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hi
  rw [renyiDiv_of_ac hr hac ht]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans (b := ε) ?_ (le_mul_of_one_le_left he hr.le)
  by_cases hz : ∫⁻ z, ((M x).rnDeriv (M y) z) ^ r ∂(M y) = 0
  · simpa [hz] using he
  rw [inv_mul_le_iff₀ hr1]
  have ht' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hi
  rw [ENNReal.toReal_ofReal (exp_nonneg _)] at ht'
  simpa using Real.log_le_log (ENNReal.toReal_pos hz ht) ht'

abbrev Point (d : ℕ) := {v : Vec d // ‖v‖ ≤ 1}
abbrev Centers (d k : ℕ) := Fin k → Point d

variable {d n k : ℕ} [NeZero k] {p : ℕ}

def origin (d : ℕ) : Point d := ⟨0, by simp⟩

def radius (x : Point d) (C : Centers d k) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun j => dist x (C j)

lemma radius_le (x : Point d) (C : Centers d k) (j : Fin k) :
    radius x C ≤ dist x (C j) :=
  Finset.inf'_le (fun j => dist x (C j)) (Finset.mem_univ _)

lemma nearest_exists (x : Point d) (C : Centers d k) :
    ∃ j, radius x C = dist x (C j) := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j => dist x (C j))
  exact ⟨j, hj⟩

def assign (C : Centers d k) (x : Point d) : Fin k := (nearest_exists x C).choose

lemma radius_nn (x : Point d) (C : Centers d k) : 0 ≤ radius x C :=
  Finset.le_inf' _ _ (fun _ _ => dist_nonneg)

lemma diameter (x y : Point d) : dist x y ≤ 2 := by
  change dist x.val y.val ≤ 2
  rw [dist_eq_norm]
  exact (norm_sub_le _ _).trans (by linarith [x.property, y.property])

lemma radius_two (x : Point d) (C : Centers d k) : radius x C ≤ 2 :=
  (radius_le x C 0).trans (diameter _ _)

def cost (p : ℕ) (X : Fin n → Point d) (C : Centers d k) : ℝ :=
  ∑ i, radius (X i) C ^ p

theorem assignment_cost (p : ℕ) (X : Fin n → Point d) (C : Centers d k) :
    cost p X C = ∑ i, dist (X i) (C (assign C (X i))) ^ p :=
  Finset.sum_congr rfl fun i _ => congrArg (· ^ p) (nearest_exists (X i) C).choose_spec

lemma cost_nn (X : Fin n → Point d) (C : Centers d k) : 0 ≤ cost p X C :=
  Finset.sum_nonneg fun _ _ => pow_nonneg (radius_nn _ _) _

def optimum (k p : ℕ) [NeZero k] (X : Fin n → Point d) : ℝ :=
  ⨅ C : Centers d k, cost p X C

lemma opt_le (X : Fin n → Point d) (C : Centers d k) : optimum k p X ≤ cost p X C :=
  ciInf_le ⟨0, by rintro _ ⟨D,rfl⟩; exact cost_nn X D⟩ C

lemma opt_nn (X : Fin n → Point d) : 0 ≤ optimum k p X := by
  let : Nonempty (Point d) := ⟨origin d⟩
  exact le_ciInf fun _ => cost_nn _ _

lemma continuous_cost (p : ℕ) (X : Fin n → Point d) :
    Continuous (cost p X : Centers d k → ℝ) := by
  apply continuous_finsetSum
  intro i _
  apply Continuous.pow
  let f : Fin k → C(Centers d k, ℝ) :=
    fun j => ⟨fun C => dist (X i) (C j), continuous_const.dist (continuous_apply _)⟩
  have h := (Finset.univ.inf' Finset.univ_nonempty f).continuous
  change Continuous (fun C : Centers d k => radius (X i) C)
  simpa only [ContinuousMap.inf'_apply, f, ContinuousMap.coe_mk, radius] using
    (show Continuous (fun C => (Finset.univ.inf' Finset.univ_nonempty f) C) from h)

lemma cost_sensitivity (X Y : Fin n → Point d) (h : HammingAdj X Y)
    (C : Centers d k) : |cost p X C - cost p Y C| ≤ 2 ^ p := by
  rcases hammingAdj_exists_diff h with rfl | ⟨i, hi⟩
  · simp
  unfold cost
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · have aux (x : Point d) : radius x C ^ p ≤ 2 ^ p :=
      pow_le_pow_left₀ (radius_nn _ _) (radius_two _ _) _
    exact abs_sub_le_iff.mpr ⟨sub_le_self _ (pow_nonneg (radius_nn _ _) _) |>.trans (aux _),
      sub_le_self _ (pow_nonneg (radius_nn _ _) _) |>.trans (aux _)⟩
  · intro j _ hj
    rw [hi j hj, sub_self]
  · simp

variable {m : ℕ} [NeZero m] {ε δ β : ℝ}

def decode (G : Fin m → Point d) (a : Fin k → Fin m) : Centers d k := G ∘ a

def score (p : ℕ) (G : Fin m → Point d) (X : Fin n → Point d) (a : Fin k → Fin m) :=
  -cost p X (decode G a)

/-- Sample a tuple with replacement. Output the actual points in the closed ball. -/
def release (k p : ℕ) [NeZero k] (G : Fin m → Point d) (ε : ℝ) (X : Fin n → Point d) :
    Measure (Centers d k) :=
  (expMechPMF (score (k := k) p G) (2 ^ p) ε X).toMeasure.map (decode G)

theorem release_pure (k p n : ℕ) [NeZero k] (G : Fin m → Point d) (he : 0 ≤ ε) :
    ProbPureDP (release (n := n) k p G ε) HammingAdj ε := by
  have hm : Measurable (decode (k := k) G) := measurable_of_countable _
  refine ⟨fun X => ⟨by unfold release; rw [Measure.map_apply hm MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩, he, ?_⟩
  apply PureDP.postprocess_map _ hm
  apply expMechPMF_pureDP (by positivity) he
  intro X Y h a
  simpa only [score, neg_sub_neg, abs_sub_comm] using
    cost_sensitivity (p := p) X Y h (decode G a)

theorem release_private (k p n : ℕ) [NeZero k] (G : Fin m → Point d) (he : 0 ≤ ε)
    (hd : 0 ≤ δ) :
    ProbApproxDP (release (n := n) k p G ε) HammingAdj ε δ ∧
    ProbZCDP (release (n := n) k p G ε) HammingAdj ε :=
  ⟨(release_pure k p n G he).toProbApproxDP hd, zcdp_of_pure (release_pure k p n G he)⟩

/-- Assignments are for public queries only. -/
def report (k p : ℕ) [NeZero k] (G : Fin m → Point d) (ε : ℝ)
    (q : Point d) (X : Fin n → Point d) : Measure (Centers d k × Fin k) :=
  (expMechPMF (score (k := k) p G) (2 ^ p) ε X).toMeasure.map
    (fun a => (decode G a, assign (decode G a) q))

theorem report_private (k p n : ℕ) [NeZero k] (G : Fin m → Point d) (q : Point d)
    (he : 0 ≤ ε) (hd : 0 ≤ δ) :
    ProbApproxDP (report (n := n) k p G ε q) HammingAdj ε δ ∧
    ProbZCDP (report (n := n) k p G ε q) HammingAdj ε := by
  suffices hh : ProbPureDP (report (n := n) k p G ε q) HammingAdj ε from
    ⟨hh.toProbApproxDP hd, zcdp_of_pure hh⟩
  have hm : Measurable (fun a : Fin k → Fin m => (decode G a, assign (decode G a) q)) :=
    measurable_of_countable _
  refine ⟨fun X => ⟨by unfold report; rw [Measure.map_apply hm MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩, he, ?_⟩
  apply PureDP.postprocess_map _ hm
  apply expMechPMF_pureDP (by positivity) he
  intro X Y h a
  simpa only [score, neg_sub_neg, abs_sub_comm] using
    cost_sensitivity (p := p) X Y h (decode G a)

def penalty (k p : ℕ) (L ε β : ℝ) : ℝ :=
  2 * 2 ^ p * (k * L - log β) / ε

theorem finite_tail (p : ℕ) (G : Fin m → Point d) (he : 0 < ε) (hb : 0 < β)
    (X : Fin n → Point d) (a : Fin k → Fin m) :
    release k p G ε X {C | cost p X (decode G a) + penalty k p (log m) ε β < cost p X C}
      ≤ ENNReal.ofReal β := by
  let t := penalty k p (log m) ε β
  have hm : Measurable (decode (k := k) G) := measurable_of_countable _
  unfold release
  rw [Measure.map_apply hm (measurableSet_lt measurable_const (continuous_cost p X).measurable)]
  have h := expMechPMF_utility_tail (score (k := k) p G)
    (show (0:ℝ) < 2 ^ p by positivity) he.le X t
  refine le_trans (measure_mono ?_) (h.trans ?_)
  · intro b hb'
    change cost p X (decode G a) + t < cost p X (decode G b) at hb'
    have ho : score p G X a ≤ optScore (score p G) X :=
      Finset.le_sup' _ (Finset.mem_univ _)
    change score p G X b ≤ optScore (score p G) X - t
    unfold score at *
    linarith
  · apply ENNReal.ofReal_le_ofReal
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
    have harg : -(ε * t / (2 * 2 ^ p)) = log β - log ((m : ℝ) ^ k) := by
      unfold t penalty
      rw [Real.log_pow]
      field_simp
      ring
    have hmpos : 0 < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
    rw [harg, Real.exp_sub, Real.exp_log hb, Real.exp_log (by positivity)]
    exact le_of_eq (mul_div_cancel₀ _ (by positivity))

theorem exists_grid (hd : 0 < d) {r : ℝ} (hr : 0 < r) :
    ∃ (m : ℕ) (G : Fin m → Point d), 0 < m ∧
      log m ≤ d * log (1 + 2 / r) ∧ ∀ x : Point d, ∃ j, dist x (G j) ≤ r := by
  obtain ⟨N, hn, hin, hc, hsize⟩ := exists_euclidean_net hd zero_le_one hr
  let e := N.equivFin.symm
  refine ⟨N.card, fun j => ⟨(e j).val, hin _ (e j).property⟩, Finset.card_pos.mpr hn, ?_, ?_⟩
  · simpa only [mul_one, Real.log_pow] using
      Real.log_le_log (Nat.cast_pos.mpr (Finset.card_pos.mpr hn)) hsize
  · intro x
    obtain ⟨y, hy, hxy⟩ := hc x.val x.property
    refine ⟨e.symm ⟨y,hy⟩, ?_⟩
    change dist x.val (e (e.symm ⟨y,hy⟩)).val ≤ r
    rw [e.apply_symm_apply, dist_eq_norm]
    exact hxy

lemma snap_cost (hp : p = 1 ∨ p = 2) {r : ℝ} (hr : 0 ≤ r)
    (X : Fin n → Point d) (C D : Centers d k) (hc : ∀ j, dist (C j) (D j) ≤ r) :
    cost p X D ≤ cost p X C + n * (4 * r) := by
  unfold cost
  calc
    _ ≤ ∑ i, (radius (X i) C ^ p + 4 * r) := by
      apply Finset.sum_le_sum
      intro i _
      obtain ⟨j,hj⟩ := nearest_exists (X i) C
      have hh : radius (X i) D ≤ radius (X i) C + r := by
        rw [hj]
        exact (radius_le _ _ j).trans ((dist_triangle _ (C j) _).trans
          (add_le_add le_rfl (hc j)))
      rcases hp with rfl | rfl
      · simp only [pow_one]; linarith
      · have hb := add_le_add (radius_two (X i) D) (radius_two (X i) C)
        nlinarith [mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.mpr hh)
          (add_nonneg (radius_nn (X i) D) (radius_nn (X i) C)),
          mul_le_mul_of_nonneg_left hb hr]
    _ = _ := by simp [Finset.sum_add_distrib]

lemma grid_competitor (hp : p = 1 ∨ p = 2) {r : ℝ} (hr : 0 ≤ r)
    (G : Fin m → Point d) (hg : ∀ x, ∃ j, dist x (G j) ≤ r) (X : Fin n → Point d) :
    ∃ a : Fin k → Fin m, cost p X (decode G a) ≤ optimum k p X + n * (4 * r) := by
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun a : Fin k → Fin m => cost p X (decode G a))
  refine ⟨a, sub_le_iff_le_add.mp ?_⟩
  let : Nonempty (Point d) := ⟨origin d⟩
  apply le_ciInf
  intro C
  choose b hb using fun j => hg (C j)
  rw [← ha]
  exact sub_le_iff_le_add.mpr ((Finset.inf'_le _ (Finset.mem_univ b)).trans
    (snap_cost hp hr X C (decode G b) hb))

def additive (d n k p : ℕ) (ε β : ℝ) :=
  4 / ε + penalty k p (d * log (1 + 2 * ((n : ℝ) + 1) * ε)) ε β

/-- Both losses use the same public net. The error is affine in k. -/
theorem net_clustering (k n : ℕ) [NeZero k] (hd : 0 < d) (he : 0 < ε)
    (hδ : 0 ≤ δ) (hb : 0 < β) :
    ∃ (m : ℕ) (_ : NeZero m) (G : Fin m → Point d), ∀ p : ℕ, p = 1 ∨ p = 2 →
      ProbApproxDP (release (n := n) k p G ε) HammingAdj ε δ ∧
      ProbZCDP (release (n := n) k p G ε) HammingAdj ε ∧
      ∀ X : Fin n → Point d,
        release k p G ε X {C | optimum k p X + additive d n k p ε β < cost p X C}
          ≤ ENNReal.ofReal β := by
  let r : ℝ := 1 / (((n : ℝ) + 1) * ε)
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨m,G,hm,hl,hg⟩ := exists_grid hd hr
  let hne : NeZero m := ⟨hm.ne'⟩
  refine ⟨m, hne, G, ?_⟩
  intro p hp
  obtain ⟨ha,hz⟩ := release_private k p n G he.le hδ
  refine ⟨ha,hz,fun X => ?_⟩
  obtain ⟨a,ha'⟩ := grid_competitor (k := k) hp hr.le G hg X
  refine le_trans (measure_mono ?_) (finite_tail p G he hb X a)
  intro C hc
  change optimum k p X + additive d n k p ε β < cost p X C at hc
  have hr' : (n : ℝ) * (4 * r) ≤ 4 / ε := by
    unfold r
    field_simp
    linarith
  have ht : penalty k p (log m) ε β ≤ penalty k p
      (d * log (1 + 2 * ((n : ℝ) + 1) * ε)) ε β := by
    rw [show 2 / r = 2 * ((n : ℝ) + 1) * ε by unfold r; field_simp] at hl
    unfold penalty
    gcongr
  unfold additive at hc
  change cost p X (decode G a) + penalty k p (log m) ε β < cost p X C
  linarith

/-- Tail specification for the unprojected mechanism, with public n. -/
def Guarantee (d n k p : ℕ) [NeZero k] (ε δ β γ : ℝ)
    (M : (Fin n → Point d) → Measure (Centers d k)) : Prop :=
  ProbApproxDP M HammingAdj ε δ ∧ ProbZCDP M HammingAdj ε ∧
  ∀ X, M X {C | γ * optimum k p X + additive d n k p ε β < cost p X C}
    ≤ ENNReal.ofReal β

theorem private_clustering (k n : ℕ) [NeZero k] (hd : 0 < d) (hp : p = 1 ∨ p = 2)
    (he : 0 < ε) (hδ : 0 ≤ δ) (hb : 0 < β) {γ : ℝ} (hγ : 1 ≤ γ) :
    ∃ M, Guarantee d n k p ε δ β γ M := by
  obtain ⟨m, hm, G, h⟩ := net_clustering k n hd he hδ hb
  obtain ⟨ha,hz,hu⟩ := h p hp
  refine ⟨release k p G ε, ha,hz,fun X => le_trans (measure_mono ?_) (hu X)⟩
  intro C hc
  exact lt_of_le_of_lt (add_le_add (le_mul_of_one_le_left (opt_nn X) hγ) le_rfl) hc

/-- Paper's median coefficient with the full-dimensional net penalty. -/
theorem private_kmedian (k n : ℕ) [NeZero k] (hd : 0 < d)
    (he : 0 < ε) (hδ : 0 ≤ δ) (hb : 0 < β) {w η : ℝ} (hw : 1 ≤ w) (hη : 0 ≤ η) :
    ∃ M, Guarantee d n k 1 ε δ β (2 * w + 1 + η) M :=
  private_clustering k n hd (Or.inl rfl) he hδ hb (by linarith)

/-- Paper's means coefficient with the full-dimensional net penalty. -/
theorem private_kmeans (k n : ℕ) [NeZero k] (hd : 0 < d)
    (he : 0 < ε) (hδ : 0 ≤ δ) (hb : 0 < β) {w η : ℝ} (hw : 1 ≤ w) (hη : 0 ≤ η) :
    ∃ M, Guarantee d n k 2 ε δ β (4 * w + 1 + η) M :=
  private_clustering k n hd (Or.inr rfl) he hδ hb (by linarith)

section StageThree

/-- The arithmetic mean, including the convention μ = 0 for an empty cell. -/
def meanVec (X : Fin n → Point d) (s : Finset (Fin n)) : Vec d :=
  (s.card : ℝ)⁻¹ • ∑ i ∈ s, (X i).val

def mean (X : Fin n → Point d) (s : Finset (Fin n)) : Point d :=
  ⟨meanVec X s, by
    unfold meanVec
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc
      _ ≤ (s.card : ℝ)⁻¹ * ∑ _i ∈ s, (1:ℝ) :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
          (Finset.sum_le_sum fun i _ => (X i).property)) (by positivity)
      _ ≤ 1 := by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        by_cases h : s.card = 0
        · simp [h]
        · rw [inv_mul_cancel₀ (by exact_mod_cast h)]⟩

lemma centered_sum (X : Fin n → Point d) (s : Finset (Fin n)) :
    ∑ i ∈ s, ((X i).val - (mean X s).val) = 0 := by
  by_cases h : s.card = 0
  · simp [Finset.card_eq_zero.mp h]
  rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
  unfold mean meanVec
  simp only [smul_smul, mul_inv_cancel₀ (show (s.card : ℝ) ≠ 0 by exact_mod_cast h),
    one_smul, sub_self]

open scoped RealInnerProductSpace in
theorem pythagoras (X : Fin n → Point d) (s : Finset (Fin n)) (c : Point d) :
    ∑ i ∈ s, dist (X i) c ^ 2 =
      ∑ i ∈ s, dist (X i) (mean X s) ^ 2 + s.card * dist (mean X s) c ^ 2 := by
  let μ := mean X s
  have he (i : Fin n) : dist (X i) c ^ 2 = dist (X i) μ ^ 2 -
      2 * ⟪(X i).val - μ.val, c.val - μ.val⟫ + dist μ c ^ 2 := by
    change dist (X i).val c.val ^ 2 = dist (X i).val μ.val ^ 2 - _ + dist μ.val c.val ^ 2
    rw [dist_comm μ.val c.val, dist_eq_norm, dist_eq_norm, dist_eq_norm,
      ← norm_sub_sq_real, sub_sub_sub_cancel_right]
  simp_rw [he]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← sum_inner, centered_sum X s, inner_zero_left]
  simp [μ]

def scatter (X : Fin n → Point d) (s : Finset (Fin n)) :=
  ∑ i ∈ s, dist (X i) (mean X s) ^ 2

theorem cell_bounds (X : Fin n → Point d) (s : Finset (Fin n)) (C : Centers d k) :
    (∑ i ∈ s, radius (X i) C ^ 2) ≤ scatter X s + s.card * radius (mean X s) C ^ 2 ∧
    s.card * radius (mean X s) C ^ 2 ≤ 2 * scatter X s + 2 * ∑ i ∈ s, radius (X i) C ^ 2 := by
  constructor
  · obtain ⟨j,hj⟩ := nearest_exists (mean X s) C
    unfold scatter
    rw [hj, ← pythagoras]
    exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (radius_nn _ _) (radius_le _ _ j) _
  · unfold scatter
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro i _
    obtain ⟨j,hj⟩ := nearest_exists (X i) C
    have hh := (radius_le (mean X s) C j).trans (dist_triangle _ (X i) _)
    rw [dist_comm (mean X s), ← hj] at hh
    nlinarith [sq_nonneg (dist (X i) (mean X s) - radius (X i) C), radius_nn (mean X s) C]

def cell (a : Fin n → Fin m) (j : Fin m) := Finset.univ.filter fun i => a i = j

def representatives (X : Fin n → Point d) (a : Fin n → Fin m) (i : Fin n) :=
  mean X (cell a (a i))

def variance (X : Fin n → Point d) (a : Fin n → Fin m) :=
  ∑ j, scatter X (cell a j)

omit [NeZero m] in
/-- The repeated mean representation equals the count-weighted summary. -/
theorem weighted_identity (X : Fin n → Point d) (a : Fin n → Fin m) (C : Centers d k) :
    cost p (representatives X a) C =
      ∑ j, ((cell a j).card : ℝ) * radius (mean X (cell a j)) C ^ p := by
  unfold cost
  rw [← Finset.sum_fiberwise Finset.univ a]
  apply Finset.sum_congr rfl
  intro j _
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [representatives, (Finset.mem_filter.mp hi).2]

omit [NeZero m] in
theorem snapping (X : Fin n → Point d) (a : Fin n → Fin m) (C : Centers d k) :
    cost 2 X C ≤ variance X a + cost 2 (representatives X a) C ∧
    cost 2 (representatives X a) C ≤ 2 * variance X a + 2 * cost 2 X C := by
  rw [weighted_identity]
  have h : cost 2 X C = ∑ j, ∑ i ∈ cell a j, radius (X i) C ^ 2 :=
    (Finset.sum_fiberwise Finset.univ a _).symm
  rw [h]
  unfold variance
  constructor
  · rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => (cell_bounds X (cell a j) C).1
  · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => (cell_bounds X (cell a j) C).2

def labels (X : Fin n → Point d) (B : Centers d m) (i : Fin n) := assign B (X i)

theorem variance_bound (X : Fin n → Point d) (B : Centers d m) :
    variance X (labels X B) ≤ cost 2 X B := by
  rw [assignment_cost, ← Finset.sum_fiberwise Finset.univ (labels X B)]
  apply Finset.sum_le_sum
  intro j _
  calc
    _ ≤ ∑ i ∈ cell (labels X B) j, dist (X i) (B j) ^ 2 := by
      rw [pythagoras]
      exact le_add_of_nonneg_right (by positivity)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      have hh : assign B (X i) = j := (Finset.mem_filter.mp hi).2
      rw [hh]

theorem median_transport (X Y : Fin n → Point d) (C : Centers d k) :
    cost 1 X C ≤ cost 1 Y C + ∑ i, dist (X i) (Y i) := by
  unfold cost
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨j,hj⟩ := nearest_exists (Y i) C
  rw [pow_one, pow_one, hj, add_comm]
  exact (radius_le _ _ j).trans (dist_triangle _ _ _)

def summary (p : ℕ) (X : Fin n → Point d) (B : Centers d m) : Fin n → Point d :=
  if p = 1 then B ∘ labels X B else representatives X (labels X B)

/-- Exact summaries, before the count and center noise of Stage 3. -/
theorem summary_bounds (hp : p = 1 ∨ p = 2) (X : Fin n → Point d)
    (B : Centers d m) (C : Centers d k) :
    cost p X C ≤ cost p X B + cost p (summary p X B) C ∧
    cost p (summary p X B) C ≤ (p:ℝ) * (cost p X B + cost p X C) := by
  rcases hp with rfl | rfl
  · have hb : (∑ i, dist (X i) (summary 1 X B i)) = cost 1 X B := by
      rw [assignment_cost]; simp [summary, labels]
    have h1 := median_transport X (summary 1 X B) C
    have h2 := median_transport (summary 1 X B) X C
    simp_rw [dist_comm (summary 1 X B _) _] at h2
    rw [hb] at h1 h2
    push_cast
    constructor <;> linarith
  · obtain ⟨h1,h2⟩ := snapping X (labels X B) C
    have h3 := variance_bound X B
    norm_num [summary]
    constructor <;> linarith

theorem attained (k p : ℕ) [NeZero k] (X : Fin n → Point d) :
    ∃ C : Centers d k, cost p X C = optimum k p X := by
  have hc : IsCompact {x : Vec d | ‖x‖ ≤ 1} := by
    simpa [Metric.closedBall, dist_zero_right] using isCompact_closedBall (0 : Vec d) 1
  let : CompactSpace (Point d) := isCompact_iff_compactSpace.mp hc
  obtain ⟨C, -, h⟩ := isCompact_univ.exists_isMinOn
    ⟨fun _ => origin d, Set.mem_univ _⟩ (continuous_cost (k := k) p X).continuousOn
  let : Nonempty (Point d) := ⟨origin d⟩
  exact ⟨C, le_antisymm (le_ciInf fun D => h (Set.mem_univ D)) (opt_le X C)⟩

/-- Exact minimization is witnessed by compactness, with no solver oracle.
The residual on the right is the actual excess of the given bicriteria solution. -/
theorem stage_three (k : ℕ) [NeZero k] (hp : p = 1 ∨ p = 2)
    (X : Fin n → Point d) (B : Centers d m) :
    ∃ C : Centers d k, cost p (summary p X B) C = optimum k p (summary p X B) ∧
      ∀ w : ℝ, 1 ≤ w →
      cost p X C ≤ (2 * p * w + 1) * optimum k p X +
        (p * w + 1) * (cost p X B - optimum k p X) := by
  obtain ⟨C,hC⟩ := attained k p (summary p X B)
  obtain ⟨D,hD⟩ := attained k p X
  refine ⟨C,hC,fun w hw => ?_⟩
  have h1 := (summary_bounds hp X B C).1
  have h2 := (summary_bounds hp X B D).2
  rw [hD] at h2
  have h3 := (opt_le (p := p) (summary p X B) D).trans h2
  have h4 := (le_mul_of_one_le_left (opt_nn (k := k) (p := p) (summary p X B)) hw).trans
    (mul_le_mul_of_nonneg_left h3 (by linarith))
  rw [hC] at h1
  linarith

end StageThree

section SpecAuditWitnesses

def line (x : ℝ) (h : |x| ≤ 1) : Point 1 :=
  ⟨PiLp.single 2 (0 : Fin 1) x, by rw [PiLp.norm_single, Real.norm_eq_abs]; exact h⟩

@[simp] lemma line_dist (x y : ℝ) (hx hy) :
    dist (line x hx) (line y hy) = |x - y| := by
  exact PiLp.dist_single_same 2 (fun _ : Fin 1 => ℝ) 0 x y

def tip (b : Bool) : Point 1 :=
  if b then line 1 (by norm_num) else line (-1) (by norm_num)

def inset (b : Bool) : Point 1 :=
  if b then line (9/10) (by norm_num) else line (-9/10) (by norm_num)

def sample (b : Bool) : Fin 2 → Point 1 := ![tip b, inset b]

lemma tip_gap (b : Bool) : dist (tip b) (inset b) = 1/10 := by
  cases b <;> norm_num [tip, inset]

lemma tip_opposite : dist (tip true) (tip false) = 2 := by norm_num [tip]

lemma radius_one (x : Point d) (C : Centers d 1) : radius x C = dist x (C 0) := by
  obtain ⟨j,h⟩ := nearest_exists x C
  rwa [Subsingleton.elim j 0] at h

lemma sample_cost (b : Bool) (C : Centers 1 1) :
    cost p (sample b) C = dist (tip b) (C 0) ^ p + dist (inset b) (C 0) ^ p := by
  simp [cost, Fin.sum_univ_two, sample, radius_one]

lemma sample_optimum (hp : p = 1 ∨ p = 2) (b : Bool) :
    0 < optimum 1 p (sample b) ∧ optimum 1 p (sample b) ≤ (1/10:ℝ) ^ p := by
  constructor
  · obtain ⟨C,h⟩ := attained 1 p (sample b)
    rw [← h, sample_cost]
    have ht := dist_triangle (tip b) (C 0) (inset b)
    rw [tip_gap, dist_comm (C 0)] at ht
    rcases hp with rfl | rfl
    · simp only [pow_one]; linarith
    · nlinarith [sq_nonneg (dist (tip b) (C 0) - dist (inset b) (C 0))]
  · refine (opt_le _ (fun _ : Fin 1 => tip b)).trans ?_
    rw [sample_cost, dist_self, dist_comm, tip_gap]
    rcases hp with rfl | rfl <;> norm_num

lemma sample_additive (hp : p = 1 ∨ p = 2) : additive 1 2 1 p 1024 (1/4) < 1/8 := by
  have hh : log 6145 ≤ log ((2:ℝ)^13) := Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at hh
  have hq : log (1/4) = -(2 * log 2) := by
    rw [one_div, Real.log_inv, show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  unfold additive penalty
  rw [hq]
  rcases hp with rfl | rfl <;> norm_num at hh ⊢ <;> linarith [Real.log_two_lt_d9]

def witnessBound (p : ℕ) (b : Bool) :=
  (2 * (p:ℝ) + 1 + 1/8) * optimum 1 p (sample b) + additive 1 2 1 p 1024 (1/4)

lemma strict_improvement (hp : p = 1 ∨ p = 2) (b : Bool) :
    witnessBound p b < 1/2 ∧ 1/2 < cost p (sample b) (fun _ : Fin 1 => origin 1) := by
  constructor
  · have hh := (sample_optimum hp b).2
    have ha := sample_additive hp
    unfold witnessBound
    rcases hp with rfl | rfl <;> norm_num at hh ⊢ <;> linarith
  · rw [sample_cost]
    have ht : dist (tip b) (origin 1) = 1 := by
      change dist (tip b).val (0 : Vec 1) = 1
      rw [dist_zero_right]
      cases b <;> norm_num [tip, line, PiLp.norm_single]
    rw [ht, one_pow]
    linarith [pow_nonneg (dist_nonneg (x := inset b) (y := origin 1)) p]

lemma incompatible (C : Centers 1 1) :
    1/2 < cost p (sample true) C ∨ 1/2 < cost p (sample false) C := by
  rw [sample_cost, sample_cost]
  have h := dist_triangle (tip true) (C 0) (tip false)
  rw [tip_opposite, dist_comm (C 0)] at h
  have aux (b : Bool) (hb : 1 ≤ dist (tip b) (C 0)) :
      1/2 < dist (tip b) (C 0) ^ p + dist (inset b) (C 0) ^ p := by
    linarith [one_le_pow₀ (n := p) hb, pow_nonneg (show 0 ≤ dist (inset b) (C 0) from dist_nonneg) p]
  by_cases hh : 1 ≤ dist (tip true) (C 0)
  · exact Or.inl (aux true hh)
  · exact Or.inr (aux false (by linarith))

theorem input_independent_fails (μ : Measure (Centers 1 1))
    [IsProbabilityMeasure μ] :
    ¬ ∀ b, μ {C | (1:ℝ)/2 < cost p (sample b) C} ≤ ENNReal.ofReal (1/4) := by
  intro h
  let S (b : Bool) := {C : Centers 1 1 | (1:ℝ)/2 < cost p (sample b) C}
  have hu : Set.univ ⊆ S true ∪ S false := fun C _ => incompatible (p := p) C
  have hh := (measure_mono (μ := μ) hu).trans ((measure_union_le _ _).trans
    (add_le_add (h true) (h false)))
  rw [measure_univ, ← ENNReal.ofReal_add (by norm_num) (by norm_num)] at hh
  norm_num at hh

def Witness (p : ℕ) : Prop :=
  ∃ M, Guarantee 1 2 1 p 1024 0 (1/4) (2 * (p:ℝ) + 1 + 1/8) M ∧
    M (sample true) ≠ M (sample false) ∧
    ∀ b, 0 < optimum 1 p (sample b) ∧
      witnessBound p b < cost p (sample b) (fun _ : Fin 1 => origin 1) ∧
      M (sample b) {C | witnessBound p b < cost p (sample b) C} ≤ ENNReal.ofReal (1/4)

theorem sample_witness (hp : p = 1 ∨ p = 2) : Witness p := by
  obtain ⟨M,hM⟩ := private_clustering 1 2 (by decide : 0 < 1) hp
    (by norm_num : (0:ℝ) < 1024) (le_refl 0) (by norm_num : (0:ℝ) < 1/4)
    (show (1:ℝ) ≤ 2 * p + 1 + 1/8 by linarith [Nat.cast_nonneg (α := ℝ) p])
  refine ⟨M,hM,?_,fun b => ⟨(sample_optimum hp b).1,
    lt_trans (strict_improvement hp b).1 (strict_improvement hp b).2,hM.2.2 _⟩⟩
  intro heq
  let : IsProbabilityMeasure (M (sample true)) := hM.1.1 _
  apply input_independent_fails (p := p) (M (sample true))
  intro b
  have hh : M (sample true) = M (sample b) := by cases b <;> simp [heq]
  rw [hh]
  exact (measure_mono fun _ hc => lt_trans (strict_improvement hp b).1 hc).trans (hM.2.2 _)

theorem median_witness : Witness 1 := sample_witness (Or.inl rfl)
theorem means_witness : Witness 2 := sample_witness (Or.inr rfl)

theorem zero_rejected (ε δ : ℝ) :
    ¬ ProbApproxDP (fun _ : Fin 2 → Point 1 => (0 : Measure (Centers 1 1))) HammingAdj ε δ := by
  intro h
  have hh := (h.1 (sample true)).measure_univ
  simp at hh

theorem centroid_rejected (ε : ℝ) (hd : δ < 1) :
    ¬ ProbApproxDP (fun X : Fin 1 → Point 1 => Measure.dirac (mean X Finset.univ))
      HammingAdj ε δ := by
  let X : Fin 1 → Point 1 := fun _ => tip true
  let Y := Function.update X 0 (tip false)
  have hn : mean X Finset.univ ≠ mean Y Finset.univ := by
    intro he
    have he' := congrArg Subtype.val he
    simp [mean, meanVec, X, Y] at he'
    have h := tip_opposite
    rw [Subtype.ext he', dist_self] at h
    norm_num at h
  exact fun h => deterministic_not_approxDP (f := fun Z => mean Z Finset.univ)
    (hammingAdj_update X 0 (tip false)) hn ε hd h.2.2.2

/-- Two well-separated groups on the line. -/
def groups : Fin 4 → Point 1 := ![tip true, inset true, tip false, inset false]

lemma groups_cost (C : Centers 1 2) :
    cost p groups C = radius (tip true) C ^ p + radius (inset true) C ^ p +
      (radius (tip false) C ^ p + radius (inset false) C ^ p) := by
  simp [cost, groups, Fin.sum_univ_succ, add_assoc]

lemma groups_opt (hp : p = 1 ∨ p = 2) :
    optimum 2 p groups ≤ 2 * (1/10:ℝ) ^ p := by
  let C : Centers 1 2 := ![tip true, tip false]
  refine (opt_le groups C).trans ?_
  have h (b : Bool) : radius (tip b) C ^ p + radius (inset b) C ^ p ≤ (1/10:ℝ) ^ p := by
    obtain ⟨j,hj⟩ : ∃ j, C j = tip b := by
      cases b
      · exact ⟨1,rfl⟩
      · exact ⟨0,rfl⟩
    have h1 := radius_le (tip b) C j
    have h2 := radius_le (inset b) C j
    rw [hj, dist_self] at h1
    rw [hj, dist_comm, tip_gap] at h2
    rw [le_antisymm h1 (radius_nn _ _), zero_pow (show p ≠ 0 by omega), zero_add]
    exact pow_le_pow_left₀ (radius_nn _ _) h2 _
  rw [groups_cost, two_mul]
  exact add_le_add (h true) (h false)

/-- Every duplicated arbitrary center, including zero, loses to the
certified cost threshold for the two-center mechanism. -/
theorem two_center_witness (hp : p = 1 ∨ p = 2) :
    ∃ M, Guarantee 1 4 2 p 1024 0 (1/4) (2 * (p:ℝ) + 1 + 1/8) M ∧
      M groups {C | (1:ℝ) < cost p groups C} ≤ ENNReal.ofReal (1/4) ∧
      ∀ c : Point 1, 1 < cost p groups (fun _ : Fin 2 => c) := by
  obtain ⟨M,hM⟩ := private_clustering 2 4 (by decide : 0 < 1) hp
    (by norm_num : (0:ℝ) < 1024) (le_refl 0) (by norm_num : (0:ℝ) < 1/4)
    (show (1:ℝ) ≤ 2 * p + 1 + 1/8 by linarith [Nat.cast_nonneg (α := ℝ) p])
  refine ⟨M,hM,?_,?_⟩
  · have hh : log 10241 ≤ log ((2:ℝ)^14) := Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at hh
    have hq : log (1/4) = -(2 * log 2) := by
      rw [one_div, Real.log_inv, show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have hopt := groups_opt hp
    have hlt : (2 * (p:ℝ) + 1 + 1/8) * optimum 2 p groups + additive 1 4 2 p 1024 (1/4) < 1 := by
      unfold additive penalty
      rw [hq]
      rcases hp with rfl | rfl <;> norm_num at hh hopt ⊢ <;> linarith [Real.log_two_lt_d9]
    exact (measure_mono fun _ h => lt_trans hlt h).trans (hM.2.2 groups)
  · intro c
    let C : Centers 1 2 := fun _ => c
    have hr (x : Point 1) : radius x C = dist x c := (nearest_exists x C).choose_spec
    change 1 < cost p groups C
    rw [groups_cost, hr, hr, hr, hr]
    have h := dist_triangle (tip true) c (tip false)
    rw [tip_opposite, dist_comm c] at h
    have hn (b : Bool) := pow_nonneg (show 0 ≤ dist (inset b) c from dist_nonneg) p
    have h1 := hn true
    have h2 := hn false
    rcases hp with rfl | rfl
    · simp only [pow_one] at *; linarith
    · nlinarith [sq_nonneg (dist (tip true) c - dist (tip false) c)]

end SpecAuditWitnesses

section VariableSize

def bagScore (p : ℕ) (G : Fin m → Point d) (X : Multiset (Point d)) (a : Fin k → Fin m) :=
  -(X.map fun x => radius x (decode G a) ^ p).sum

def bagRelease (k p : ℕ) [NeZero k] (G : Fin m → Point d) (ε : ℝ)
    (X : Multiset (Point d)) : Measure (Centers d k) :=
  (expMechPMF (bagScore (k := k) p G) (2 ^ p) ε X).toMeasure.map (decode G)

theorem bag_private (k p : ℕ) [NeZero k] (G : Fin m → Point d) (he : 0 ≤ ε) (hδ : 0 ≤ δ) :
    ProbApproxDP (bagRelease k p G ε) AddRemoveAdj ε δ ∧
    ProbZCDP (bagRelease k p G ε) AddRemoveAdj ε := by
  suffices hh : ProbPureDP (bagRelease k p G ε) AddRemoveAdj ε from
    ⟨hh.toProbApproxDP hδ, zcdp_of_pure hh⟩
  have hm : Measurable (decode (k := k) G) := measurable_of_countable _
  refine ⟨fun X => ⟨by unfold bagRelease; rw [Measure.map_apply hm MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩, he, ?_⟩
  apply PureDP.postprocess_map _ hm
  apply expMechPMF_pureDP (by positivity) he
  intro X Y h a
  have aux (Z : Multiset (Point d)) (x : Point d) :
      |bagScore p G (x ::ₘ Z) a - bagScore p G Z a| ≤ 2 ^ p := by
    unfold bagScore
    rw [Multiset.map_cons, Multiset.sum_cons, neg_sub_neg, sub_add_eq_sub_sub,
      sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_nonneg (pow_nonneg (radius_nn _ _) _)]
    exact pow_le_pow_left₀ (radius_nn _ _) (radius_two _ _) _
  rcases h with rfl | ⟨x,rfl⟩ | ⟨x,rfl⟩
  · simp
  · exact aux _ _
  · rw [abs_sub_comm]; exact aux _ _

def bag (X : Fin n → Point d) := Finset.univ.val.map X

theorem bag_agrees (k p : ℕ) [NeZero k] (G : Fin m → Point d) (ε : ℝ)
    (X : Fin n → Point d) : bagRelease k p G ε (bag X) = release k p G ε X := by
  have hs : (bagScore (k := k) p G (bag X)) = score p G X := by
    funext a
    unfold bagScore bag score cost
    rw [Multiset.map_map]
    rfl
  unfold bagRelease release
  congr 2
  ext a
  rw [expMechPMF, expMechPMF, boltzmannPMF_apply, boltzmannPMF_apply]
  unfold expPartition
  rw [hs]

/-- The grid depends on a public capacity N, fixed across all input sizes.
The privacy proof has no capacity restriction. -/
theorem capacity_clustering (k N : ℕ) [NeZero k] (hd : 0 < d) (hp : p = 1 ∨ p = 2)
    (he : 0 < ε) (hδ : 0 ≤ δ) (hb : 0 < β) :
    ∃ M : Multiset (Point d) → Measure (Centers d k),
      ProbApproxDP M AddRemoveAdj ε δ ∧ ProbZCDP M AddRemoveAdj ε ∧
      ∀ n ≤ N, ∀ X : Fin n → Point d,
        M (bag X) {C | optimum k p X + additive d N k p ε β < cost p X C}
          ≤ ENNReal.ofReal β := by
  let r : ℝ := 1 / (((N : ℝ) + 1) * ε)
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨m,G,hm,hl,hg⟩ := exists_grid hd hr
  let hne : NeZero m := ⟨hm.ne'⟩
  obtain ⟨ha,hz⟩ := bag_private k p G he.le hδ
  refine ⟨bagRelease k p G ε,ha,hz,fun n hn X => ?_⟩
  rw [bag_agrees]
  obtain ⟨a,ha'⟩ := grid_competitor (k := k) hp hr.le G hg X
  refine le_trans (measure_mono ?_) (finite_tail p G he hb X a)
  intro C hc
  change optimum k p X + additive d N k p ε β < cost p X C at hc
  have hr' : (n : ℝ) * (4 * r) ≤ 4 / ε := by
    unfold r
    field_simp
    linarith [Nat.cast_le (α := ℝ) |>.mpr hn]
  have ht : penalty k p (log m) ε β ≤ penalty k p
      (d * log (1 + 2 * ((N : ℝ) + 1) * ε)) ε β := by
    rw [show 2 / r = 2 * ((N : ℝ) + 1) * ε by unfold r; field_simp] at hl
    unfold penalty
    gcongr
  unfold additive at hc
  change cost p X (decode G a) + penalty k p (log m) ε β < cost p X C
  linarith

end VariableSize

-- Product-measure accounting adapted from DPTheory.Paper11 (same library, Apache 2.0).
namespace Gaussian
section DPAccounting

variable {α β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]

/-- **Pairwise RDP-to-`(ε, δ)`-indistinguishability conversion (Mironov 2017, Proposition 3)**:
for probability measures `μ, ν`, order `r > 1`, divergence bound `D_r(μ ‖ ν) ≤ c` (`0 ≤ c`),
and `δ > 0`, we have `EpsDeltaClose μ ν (c + log(1 / δ) / (r - 1)) δ`. -/
theorem epsDeltaClose_of_renyiDiv_le
    {μ ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {r c δ : ℝ} (hr : 1 < r) (hc : 0 ≤ c) (hδ0 : 0 < δ)
    (hD : renyiDiv r μ ν ≤ ENNReal.ofReal c) :
    EpsDeltaClose μ ν (c + Real.log (1 / δ) / (r - 1)) δ := by
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  have hD_lt_top : renyiDiv r μ ν ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hD
  have hac : μ ≪ ν := by
    by_contra hnot
    rw [renyiDiv_of_not_ac hr hnot] at hD_lt_top
    exact hD_lt_top rfl
  set I : ℝ≥0∞ := ∫⁻ x, (μ.rnDeriv ν x) ^ r ∂ν with hI_def
  have hI_ne_top : I ≠ ⊤ := by
    intro htop
    have : renyiDiv r μ ν = ⊤ := by
      unfold renyiDiv
      simp [hr, hac, ← hI_def, htop]
    exact hD_lt_top this
  have hrenyi : renyiDiv r μ ν = ENNReal.ofReal ((r - 1)⁻¹ * Real.log I.toReal) :=
    renyiDiv_of_ac hr hac hI_ne_top
  have hI_pos : 0 < I.toReal := by
    by_contra hle
    push Not at hle
    have hI0 : I.toReal = 0 := le_antisymm hle ENNReal.toReal_nonneg
    have hI_eq0 : I = 0 := (ENNReal.toReal_eq_zero_iff I).mp hI0 |>.resolve_right hI_ne_top
    have hae0 : (fun x => (μ.rnDeriv ν x) ^ r) =ᵐ[ν] 0 :=
      (lintegral_eq_zero_iff ((Measure.measurable_rnDeriv μ ν).pow_const r)).mp hI_eq0
    have hrn0 : μ.rnDeriv ν =ᵐ[ν] fun _ => 0 := by
      filter_upwards [hae0] with x hx
      by_contra hne
      have hpos : (0 : ℝ≥0∞) < μ.rnDeriv ν x := pos_iff_ne_zero.mpr hne
      have : (0 : ℝ≥0∞) < (μ.rnDeriv ν x) ^ r := ENNReal.rpow_pos hpos (by
        intro htop_x
        have htop_r : (μ.rnDeriv ν x) ^ r = ⊤ := by
          rw [htop_x, ENNReal.top_rpow_of_pos (by linarith)]
        exact ENNReal.top_ne_zero (htop_r.symm.trans hx))
      exact this.ne' hx
    have hμ0 : μ univ = 0 := by
      have hwd := Measure.withDensity_rnDeriv_eq μ ν hac
      rw [← hwd, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      rw [lintegral_congr_ae hrn0, lintegral_zero]
    simp at hμ0
  have hI_le : I ≤ ENNReal.ofReal (Real.exp ((r - 1) * c)) := by
    rw [hrenyi] at hD
    have hlog_le : (r - 1)⁻¹ * Real.log I.toReal ≤ c :=
      (ENNReal.ofReal_le_ofReal_iff hc).mp hD
    have hlogI : Real.log I.toReal ≤ (r - 1) * c := by
      have := mul_le_mul_of_nonneg_left hlog_le hr1.le
      rwa [mul_inv_cancel_left₀ hr1.ne'] at this
    rw [← ENNReal.ofReal_toReal hI_ne_top]
    exact ENNReal.ofReal_le_ofReal (by
      calc I.toReal = Real.exp (Real.log I.toReal) := (Real.exp_log hI_pos).symm
        _ ≤ Real.exp ((r - 1) * c) := Real.exp_le_exp.mpr hlogI)
  set ε : ℝ := c + Real.log (1 / δ) / (r - 1) with hε_def
  intro s hs
  let f : β → ℝ≥0∞ := μ.rnDeriv ν
  have hf : Measurable f := Measure.measurable_rnDeriv μ ν
  let E : Set β := {x | ENNReal.ofReal (Real.exp ε) < f x}
  have hE : MeasurableSet E := measurableSet_lt measurable_const hf
  have hsplit : μ s = μ (s ∩ Eᶜ) + μ (s ∩ E) := by
    have hdisj : Disjoint (s ∩ Eᶜ) (s ∩ E) :=
      Set.disjoint_left.mpr fun _ h1 h2 => h1.2 h2.2
    rw [← measure_union hdisj (hs.inter hE)]
    congr 1
    ext x
    by_cases hx : x ∈ E <;> simp [hx]
  rw [hsplit]
  have hwd := Measure.withDensity_rnDeriv_eq μ ν hac
  have hgood : μ (s ∩ Eᶜ) ≤ ENNReal.ofReal (Real.exp ε) * ν s := by
    calc μ (s ∩ Eᶜ) = ∫⁻ x in s ∩ Eᶜ, f x ∂ν := by
            rw [← hwd, withDensity_apply _ (hs.inter hE.compl)]
      _ ≤ ∫⁻ _x in s ∩ Eᶜ, ENNReal.ofReal (Real.exp ε) ∂ν := by
            refine setLIntegral_mono' (hs.inter hE.compl) fun x hx => ?_
            exact not_lt.mp hx.2
      _ = ENNReal.ofReal (Real.exp ε) * ν (s ∩ Eᶜ) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (Real.exp ε) * ν s := by gcongr; exact Set.inter_subset_left
  have hbad : μ (s ∩ E) ≤ ENNReal.ofReal δ := by
    calc μ (s ∩ E) ≤ μ E := measure_mono Set.inter_subset_right
      _ = ∫⁻ x in E, f x ∂ν := by rw [← hwd, withDensity_apply _ hE]
      _ ≤ ∫⁻ x in E, f x * (f x / ENNReal.ofReal (Real.exp ε)) ^ (r - 1) ∂ν := by
            refine setLIntegral_mono' hE fun x hx => ?_
            have hge1 : (1 : ℝ≥0∞) ≤ f x / ENNReal.ofReal (Real.exp ε) := by
              rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr (Real.exp_pos ε)).ne')
                    (Or.inl ENNReal.ofReal_ne_top), one_mul]
              exact le_of_lt hx
            have hpow1 : (1 : ℝ≥0∞) ≤ (f x / ENNReal.ofReal (Real.exp ε)) ^ (r - 1) := by
              simpa using ENNReal.rpow_le_rpow hge1 hr1.le
            calc f x = f x * 1 := (mul_one _).symm
              _ ≤ f x * (f x / ENNReal.ofReal (Real.exp ε)) ^ (r - 1) := by gcongr
      _ = ENNReal.ofReal (Real.exp (-(r - 1) * ε)) * ∫⁻ x in E, (f x) ^ r ∂ν := by
            rw [← lintegral_const_mul _ (hf.pow_const r)]
            refine setLIntegral_congr_fun hE fun x _ => ?_
            have hinv : ((ENNReal.ofReal (Real.exp ε)) ^ (r - 1))⁻¹ =
                ENNReal.ofReal (Real.exp (-(r - 1) * ε)) := by
              rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos ε), ← Real.exp_mul,
                  ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg]
              congr 2; ring
            rw [ENNReal.div_rpow_of_nonneg _ _ hr1.le, div_eq_mul_inv, hinv]
            have hpow_add : f x * (f x) ^ (r - 1) = (f x) ^ r := by
              have h1 := ENNReal.rpow_add_of_nonneg (x := f x) (y := 1) (z := r - 1) zero_le_one hr1.le
              simpa [ENNReal.rpow_one, add_sub_cancel] using h1.symm
            calc f x * ((f x) ^ (r - 1) * ENNReal.ofReal (Real.exp (-(r - 1) * ε)))
                = ENNReal.ofReal (Real.exp (-(r - 1) * ε)) * (f x * (f x) ^ (r - 1)) := by ring
              _ = ENNReal.ofReal (Real.exp (-(r - 1) * ε)) * (f x) ^ r := by rw [hpow_add]
      _ ≤ ENNReal.ofReal (Real.exp (-(r - 1) * ε)) * I := by
            gcongr; exact setLIntegral_le_lintegral E _
      _ ≤ ENNReal.ofReal (Real.exp (-(r - 1) * ε)) * ENNReal.ofReal (Real.exp ((r - 1) * c)) := by
            gcongr
      _ = ENNReal.ofReal δ := by
            rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
            congr 1
            have hexp : -(r - 1) * ε + (r - 1) * c = -Real.log (1 / δ) := by
              rw [hε_def]
              field_simp [hr1.ne']
              ring
            rw [hexp, Real.exp_neg, Real.exp_log (one_div_pos.mpr hδ0), one_div, inv_inv]
  exact add_le_add hgood hbad

/-- **Probability-guarded Bun–Steinke (2016, Prop. 1.3) `ProbZCDP` → `ProbApproxDP`**:
for `ρ > 0` and `δ ∈ (0, 1)`, `ρ`-`ProbZCDP` implies `(ρ + 2√(ρ ln(1/δ)), δ)`-`ProbApproxDP`. -/
theorem probZCDP_to_probApproxDP {M : α → Measure β} {Adj : α → α → Prop}
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hM : ProbZCDP M Adj ρ) :
    ProbApproxDP M Adj (ρ + 2 * Real.sqrt (ρ * Real.log (1 / δ))) δ := by
  have : ∀ x, IsProbabilityMeasure (M x) := hM.1
  have hlog : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ0 hδ1)
  set r : ℝ := 1 + Real.sqrt (Real.log (1 / δ) / ρ) with hr_def
  have hr1 : 0 < r - 1 := by
    rw [hr_def]; simp only [add_sub_cancel_left]; positivity
  have hr : 1 < r := by linarith
  have heq : r * ρ + Real.log (1 / δ) / (r - 1) = ρ + 2 * Real.sqrt (ρ * Real.log (1 / δ)) := by
    have hsq : Real.sqrt (Real.log (1 / δ) / ρ) * ρ = Real.sqrt (ρ * Real.log (1 / δ)) := by
      have h1 : Real.sqrt (Real.log (1 / δ) / ρ) * ρ =
          Real.sqrt (Real.log (1 / δ)) / Real.sqrt ρ * (Real.sqrt ρ * Real.sqrt ρ) := by
        rw [Real.sqrt_div hlog.le, Real.mul_self_sqrt hρ.le]
      rw [h1, div_mul_eq_mul_div, ← mul_assoc,
          mul_div_cancel_right₀ _ (Real.sqrt_ne_zero'.mpr hρ),
          ← Real.sqrt_mul hlog.le, mul_comm]
    have hdiv : Real.log (1 / δ) / Real.sqrt (Real.log (1 / δ) / ρ) =
        Real.sqrt (ρ * Real.log (1 / δ)) := by
      have h1 : Real.log (1 / δ) / Real.sqrt (Real.log (1 / δ) / ρ) =
          (Real.sqrt (Real.log (1 / δ)) * Real.sqrt (Real.log (1 / δ))) /
            (Real.sqrt (Real.log (1 / δ)) / Real.sqrt ρ) := by
        rw [Real.sqrt_div hlog.le, Real.mul_self_sqrt hlog.le]
      rw [h1, div_div_eq_mul_div, mul_right_comm,
          mul_div_cancel_right₀ _ (Real.sqrt_ne_zero'.mpr hlog),
          ← Real.sqrt_mul hlog.le, mul_comm]
    rw [hr_def]
    simp only [add_sub_cancel_left]
    linarith [show (1 + Real.sqrt (Real.log (1 / δ) / ρ)) * ρ =
      ρ + Real.sqrt (Real.log (1 / δ) / ρ) * ρ by ring]
  refine ⟨hM.1, by positivity, hδ0.le, fun x y hxy => ?_⟩
  have hconv := epsDeltaClose_of_renyiDiv_le hr (mul_nonneg (by linarith) hρ.le) hδ0
    (hM.2.2 x y hxy r hr)
  rwa [heq] at hconv

/-- Product `rpow` distribution on `Finset.prod` in `ℝ≥0∞` for nonnegative exponents. -/
private lemma ennreal_finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞)
    {r : ℝ} (hr : 0 ≤ r) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ENNReal.mul_rpow_of_nonneg _ _ hr, ih]

/-- Product `lintegral` factorization on `Measure.pi` over `Fin d`. -/
private lemma lintegral_pi_fin_prod {d : ℕ} {β : Fin d → Type*} [∀ i, MeasurableSpace (β i)]
    (μ : ∀ i : Fin d, Measure (β i)) [∀ i, IsProbabilityMeasure (μ i)]
    (f : ∀ i : Fin d, β i → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : ∀ i : Fin d, β i, (∏ i : Fin d, f i (x i)) ∂(Measure.pi μ) =
      ∏ i : Fin d, ∫⁻ y, f i y ∂(μ i) := by
  induction d with
  | zero =>
    simp
  | succ d ih =>
    have hmp := measurePreserving_piFinSuccAbove μ 0
    have hm0 : Measurable (fun p : β 0 × (∀ j : Fin d, β (Fin.succAbove 0 j)) =>
        f 0 p.1 * ∏ j : Fin d, f (Fin.succAbove 0 j) (p.2 j)) :=
      ((hf 0).comp measurable_fst).mul
        (Finset.measurable_prod Finset.univ fun j _ =>
          (hf (Fin.succAbove 0 j)).comp ((measurable_pi_apply j).comp measurable_snd))
    have h1 :
        ∫⁻ x : ∀ i : Fin (d + 1), β i, (∏ i : Fin (d + 1), f i (x i)) ∂(Measure.pi μ) =
          ∫⁻ p : β 0 × (∀ j : Fin d, β (Fin.succAbove 0 j)),
            (f 0 p.1 * ∏ j : Fin d, f (Fin.succAbove 0 j) (p.2 j))
            ∂((μ 0).prod (Measure.pi fun j : Fin d => μ (Fin.succAbove 0 j))) := by
      rw [← hmp.map_eq, lintegral_map hm0 (MeasurableEquiv.piFinSuccAbove β 0).measurable]
      refine lintegral_congr fun x => ?_
      rw [Fin.prod_univ_succ]
      rfl
    rw [h1, lintegral_prod _ hm0.aemeasurable]
    have h2 :
        ∀ a : β 0,
          ∫⁻ b : ∀ j : Fin d, β (Fin.succAbove 0 j),
            (f 0 a * ∏ j : Fin d, f (Fin.succAbove 0 j) (b j))
            ∂(Measure.pi fun j : Fin d => μ (Fin.succAbove 0 j)) =
          f 0 a * ∏ j : Fin d, ∫⁻ y, f (Fin.succAbove 0 j) y ∂(μ (Fin.succAbove 0 j)) := by
      intro a
      have hmb : Measurable (fun b : ∀ j : Fin d, β (Fin.succAbove 0 j) =>
          ∏ j : Fin d, f (Fin.succAbove 0 j) (b j)) :=
        Finset.measurable_prod Finset.univ fun j _ =>
          (hf (Fin.succAbove 0 j)).comp (measurable_pi_apply j)
      rw [lintegral_const_mul (f 0 a) hmb,
        ih (fun j => μ (Fin.succAbove 0 j)) (fun j => f (Fin.succAbove 0 j))
          (fun j => hf (Fin.succAbove 0 j))]
    simp_rw [h2]
    rw [lintegral_mul_const _ (hf 0), Fin.prod_univ_succ]
    rfl

/-- **Exact Rényi divergence tensorization on `Measure.pi`** (for `r > 1` and mutually
absolutely continuous coordinate probability measures with finite coordinate Rényi integrals). -/
theorem renyiDiv_pi_le_sum {d : ℕ} {β : Fin d → Type*} [∀ i, MeasurableSpace (β i)]
    {μ ν : ∀ i : Fin d, Measure (β i)}
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    {r : ℝ} (hr : 1 < r) {c : Fin d → ℝ} (hc : ∀ i, 0 ≤ c i)
    (hcoord : ∀ i, renyiDiv r (μ i) (ν i) ≤ ENNReal.ofReal (c i)) :
    renyiDiv r (Measure.pi μ) (Measure.pi ν) ≤ ENNReal.ofReal (∑ i : Fin d, c i) := by
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  have hac : ∀ i, μ i ≪ ν i := by
    intro i
    by_contra hnot
    have htop := renyiDiv_of_not_ac hr hnot
    have hle := hcoord i
    rw [htop] at hle
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hle)
  have hI_le : ∀ i, ∫⁻ x, ((μ i).rnDeriv (ν i) x) ^ r ∂(ν i) ≤
      ENNReal.ofReal (Real.exp ((r - 1) * c i)) := by
    intro i
    have hle := hcoord i
    have hD_ne_top : renyiDiv r (μ i) (ν i) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
    set Ii : ℝ≥0∞ := ∫⁻ x, ((μ i).rnDeriv (ν i) x) ^ r ∂(ν i) with hIi_def
    have hIi_ne_top : Ii ≠ ⊤ := by
      intro htop
      have : renyiDiv r (μ i) (ν i) = ⊤ := by
        unfold renyiDiv
        simp [hr, hac i, ← hIi_def, htop]
      exact hD_ne_top this
    rw [renyiDiv_of_ac hr (hac i) hIi_ne_top] at hle
    by_cases hIi0 : Ii = 0
    · rw [hIi0]; exact bot_le
    · have hIi_pos : 0 < Ii.toReal := ENNReal.toReal_pos hIi0 hIi_ne_top
      have hlog_le : (r - 1)⁻¹ * Real.log Ii.toReal ≤ c i :=
        (ENNReal.ofReal_le_ofReal_iff (hc i)).mp hle
      have hlogI : Real.log Ii.toReal ≤ (r - 1) * c i := by
        have := mul_le_mul_of_nonneg_left hlog_le hr1.le
        rwa [mul_inv_cancel_left₀ hr1.ne'] at this
      rw [← ENNReal.ofReal_toReal hIi_ne_top]
      exact ENNReal.ofReal_le_ofReal (by
        calc Ii.toReal = Real.exp (Real.log Ii.toReal) := (Real.exp_log hIi_pos).symm
          _ ≤ Real.exp ((r - 1) * c i) := Real.exp_le_exp.mpr hlogI)
  -- Express Measure.pi μ as withDensity of the product of coordinate Radon-Nikodym derivatives
  let f : (∀ i : Fin d, β i) → ℝ≥0∞ := fun x => ∏ i : Fin d, (μ i).rnDeriv (ν i) (x i)
  have hf_meas : Measurable f :=
    Finset.measurable_prod Finset.univ fun i _ =>
      (Measure.measurable_rnDeriv (μ i) (ν i)).comp (measurable_pi_apply i)
  have hwd_pi : Measure.pi μ = (Measure.pi ν).withDensity f := by
    refine Measure.pi_eq fun s hs => ?_
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
    have hfun : (Set.univ.pi s).indicator f =
        fun x => ∏ i : Fin d, (s i).indicator ((μ i).rnDeriv (ν i)) (x i) := by
      funext x
      by_cases hx : x ∈ Set.univ.pi s
      · rw [Set.indicator_of_mem hx]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Set.indicator_of_mem (hx i (Set.mem_univ i))]
      · rw [Set.indicator_of_notMem hx]
        simp only [Set.mem_univ_pi, not_forall] at hx
        obtain ⟨i, hi⟩ := hx
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)
    rw [← lintegral_indicator (MeasurableSet.univ_pi hs), hfun]
    rw [lintegral_pi_fin_prod ν (fun i x => (s i).indicator ((μ i).rnDeriv (ν i)) x)
      (fun i => (Measure.measurable_rnDeriv (μ i) (ν i)).indicator (hs i))]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [lintegral_indicator (hs i), Measure.setLIntegral_rnDeriv (hac i) (s i)]
  have hac_pi : Measure.pi μ ≪ Measure.pi ν := by
    rw [hwd_pi]
    exact withDensity_absolutelyContinuous _ _
  have hrn_pi : (Measure.pi μ).rnDeriv (Measure.pi ν) =ᵐ[Measure.pi ν] f := by
    rw [hwd_pi]
    exact Measure.rnDeriv_withDensity (Measure.pi ν) hf_meas
  have hI_pi : ∫⁻ x, ((Measure.pi μ).rnDeriv (Measure.pi ν) x) ^ r ∂(Measure.pi ν) =
      ∏ i : Fin d, ∫⁻ x, ((μ i).rnDeriv (ν i) x) ^ r ∂(ν i) := by
    calc ∫⁻ x, ((Measure.pi μ).rnDeriv (Measure.pi ν) x) ^ r ∂(Measure.pi ν)
        = ∫⁻ x, (f x) ^ r ∂(Measure.pi ν) :=
          lintegral_congr_ae (hrn_pi.mono fun x hx => by simp [hx])
      _ = ∫⁻ x, ∏ i : Fin d, ((μ i).rnDeriv (ν i) (x i)) ^ r ∂(Measure.pi ν) := by
          refine lintegral_congr fun x => ?_
          dsimp only [f]
          exact ennreal_finset_prod_rpow Finset.univ _ (by linarith)
      _ = ∏ i : Fin d, ∫⁻ x, ((μ i).rnDeriv (ν i) x) ^ r ∂(ν i) :=
          lintegral_pi_fin_prod ν (fun i x => ((μ i).rnDeriv (ν i) x) ^ r)
            (fun i => (Measure.measurable_rnDeriv (μ i) (ν i)).pow_const r)
  have hI_pi_le : ∫⁻ x, ((Measure.pi μ).rnDeriv (Measure.pi ν) x) ^ r ∂(Measure.pi ν) ≤
      ENNReal.ofReal (Real.exp ((r - 1) * ∑ i : Fin d, c i)) := by
    rw [hI_pi]
    calc ∏ i : Fin d, ∫⁻ x, ((μ i).rnDeriv (ν i) x) ^ r ∂(ν i)
        ≤ ∏ i : Fin d, ENNReal.ofReal (Real.exp ((r - 1) * c i)) :=
          Finset.prod_le_prod fun i _ => hI_le i
      _ = ENNReal.ofReal (∏ i : Fin d, Real.exp ((r - 1) * c i)) :=
          (ENNReal.ofReal_prod_of_nonneg fun i _ => Real.exp_nonneg _).symm
      _ = ENNReal.ofReal (Real.exp ((r - 1) * ∑ i : Fin d, c i)) := by
          rw [← Real.exp_sum, Finset.mul_sum]
  have hI_pi_ne_top : ∫⁻ x, ((Measure.pi μ).rnDeriv (Measure.pi ν) x) ^ r ∂(Measure.pi ν) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hI_pi_le
  rw [renyiDiv_of_ac hr hac_pi hI_pi_ne_top]
  refine ENNReal.ofReal_le_ofReal ?_
  by_cases hI0 : (∫⁻ x, ((Measure.pi μ).rnDeriv (Measure.pi ν) x) ^ r ∂(Measure.pi ν)) = 0
  · rw [hI0, ENNReal.toReal_zero, Real.log_zero, mul_zero]
    exact Finset.sum_nonneg fun i _ => hc i
  · have hI_pos : 0 < (∫⁻ x, ((Measure.pi μ).rnDeriv (Measure.pi ν) x) ^ r ∂(Measure.pi ν)).toReal :=
      ENNReal.toReal_pos hI0 hI_pi_ne_top
    have htoReal_le : (∫⁻ x, ((Measure.pi μ).rnDeriv (Measure.pi ν) x) ^ r ∂(Measure.pi ν)).toReal ≤
        Real.exp ((r - 1) * ∑ i : Fin d, c i) := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hI_pi_le
      rwa [ENNReal.toReal_ofReal (Real.exp_nonneg _)] at this
    have hlog := Real.log_le_log hI_pos htoReal_le
    rw [Real.log_exp] at hlog
    rw [inv_mul_le_iff₀ hr1]
    exact hlog

/-- **Multivariate isotropic Gaussian Mechanism** on `Fin d → ℝ`:
for a vector query `q : α → (Fin d → ℝ)` and per-coordinate variance `v : ℝ≥0`, outputs the
product Gaussian `N(q(x), v I_d) = ∏_{i : Fin d} N(q(x)_i, v)`. -/
noncomputable def gaussianVecMech {d : ℕ} (q : α → Fin d → ℝ) (v : ℝ≥0) (x : α) :
    Measure (Fin d → ℝ) :=
  Measure.pi (fun i : Fin d => gaussianReal (q x i) v)

instance instIsProbabilityMeasureGaussianVecMech {d : ℕ} (q : α → Fin d → ℝ) (v : ℝ≥0) (x : α) :
    IsProbabilityMeasure (gaussianVecMech q v x) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun i : Fin d => gaussianReal (q x i) v)))

/-- **Exact `ProbZCDP` of the Multivariate Isotropic Gaussian Mechanism**:
for an `ℓ₂`-sensitivity `Δ₂ ≥ 0` query `q : α → (Fin d → ℝ)` (`∑ i, (q x i - q y i)² ≤ Δ₂²`),
privacy budget `ρ > 0`, and variance `v ≠ 0` with `Δ₂² / (2 ρ) ≤ v`,
`gaussianVecMech q v` satisfies `ProbZCDP` with parameter `ρ`! -/
theorem gaussianVecMech_probZCDP {d : ℕ} {Adj : α → α → Prop} {q : α → Fin d → ℝ}
    {Δ₂ ρ : ℝ} (_hΔ : 0 ≤ Δ₂) (hρ : 0 < ρ)
    (hsens : ∀ x y, Adj x y → ∑ i : Fin d, (q x i - q y i) ^ 2 ≤ Δ₂ ^ 2)
    {v : ℝ≥0} (hv : v ≠ 0) (hvar : Δ₂ ^ 2 / (2 * ρ) ≤ (v : ℝ)) :
    ProbZCDP (gaussianVecMech q v) Adj ρ := by
  refine ⟨fun x => inferInstance, hρ.le, fun x y hxy r hr => ?_⟩
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hr_pos : 0 < r := by linarith
  have hpi := renyiDiv_pi_le_sum (μ := fun i => gaussianReal (q x i) v)
    (ν := fun i => gaussianReal (q y i) v) hr
    (c := fun i => r * (q x i - q y i) ^ 2 / (2 * (v : ℝ)))
    (fun i => by positivity)
    (fun i => by rw [renyiDiv_gaussianReal hr (q x i) (q y i) hv])
  refine hpi.trans (ENNReal.ofReal_le_ofReal ?_)
  have hsum_eq : ∑ i : Fin d, r * (q x i - q y i) ^ 2 / (2 * (v : ℝ)) =
      r * (∑ i : Fin d, (q x i - q y i) ^ 2) / (2 * (v : ℝ)) := by
    rw [← Finset.sum_div, ← Finset.mul_sum]
  rw [hsum_eq, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (v : ℝ))]
  have h2ρv : Δ₂ ^ 2 ≤ 2 * ρ * (v : ℝ) := by
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ρ)).mp hvar
    linarith
  have hsq := hsens x y hxy
  nlinarith

end DPAccounting

def budget (ε δ : ℝ) := (√(log (1 / δ) + ε) - √(log (1 / δ))) ^ 2

theorem calibration (he : 0 < ε) (hd : 0 < δ) (hd' : δ < 1) :
    0 < budget ε δ ∧ budget ε δ + 2 * √(budget ε δ * log (1 / δ)) = ε := by
  have hl := Real.log_pos (one_lt_one_div hd hd')
  have hs := Real.sqrt_lt_sqrt hl.le (lt_add_of_pos_right (log (1 / δ)) he)
  unfold budget
  constructor
  · exact sq_pos_of_pos (sub_pos.mpr hs)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sub_nonneg.mpr hs.le)]
  nlinarith [Real.sq_sqrt hl.le, Real.sq_sqrt (show 0 ≤ log (1 / δ) + ε by positivity)]

/-- One record contributes a count and its coordinates to just one cell. -/
def row (f : Point d → Fin m) (x : Point d) (a : Fin m × Fin (d+1)) : ℝ :=
  if f x = a.1 then Fin.cons (α := fun _ => ℝ) 1 x.val.ofLp a.2 else 0

def flat (f : Point d → Fin m) (x : Point d) (i : Fin (m*(d+1))) :=
  row f x (finProdFinEquiv.symm i)

omit [NeZero m] in
lemma row_energy (f : Point d → Fin m) (x : Point d) :
    ∑ i, flat f x i ^ 2 ≤ 2 := by
  unfold flat
  rw [Equiv.sum_comp finProdFinEquiv.symm (fun a => row f x a ^ 2), Fintype.sum_prod_type,
    Finset.sum_eq_single (f x)]
  · simp only [row, ite_true, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have hx := pow_le_pow_left₀ (norm_nonneg _) x.property 2
    rw [EuclideanSpace.real_norm_sq_eq] at hx
    linarith
  · intro j _ hj
    simp [row, Ne.symm hj]
  · simp

def query (f : Point d → Fin m) (X : Multiset (Point d)) (i : Fin (m*(d+1))) :=
  (X.map fun x => flat f x i).sum

omit [NeZero m] in
theorem insert_sensitivity (f : Point d → Fin m) (X Y : Multiset (Point d))
    (h : AddRemoveAdj X Y) : ∑ i, (query f X i - query f Y i) ^ 2 ≤ 2 := by
  rcases h with rfl | ⟨x,rfl⟩ | ⟨x,rfl⟩
  · simp
  · simpa [query] using row_energy f x
  · simp only [query, Multiset.map_cons, Multiset.sum_cons, sub_add_cancel_right,
      neg_sq]
    exact row_energy f x

omit [NeZero m] in
theorem replace_sensitivity (f : Point d → Fin m) (X Y : Fin n → Point d)
    (h : HammingAdj X Y) :
    ∑ i, (query f (bag X) i - query f (bag Y) i) ^ 2 ≤ 8 := by
  rcases hammingAdj_exists_diff h with rfl | ⟨j,hj⟩
  · simp
  have he (i) : query f (bag X) i - query f (bag Y) i = flat f (X j) i - flat f (Y j) i := by
    unfold query bag
    rw [Multiset.map_map, Multiset.map_map]
    change (∑ l, flat f (X l) i) - (∑ l, flat f (Y l) i) = _
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
    · intro l _ hl; rw [hj l hl, sub_self]
    · simp
  simp_rw [he]
  calc
    _ ≤ ∑ i, (2 * flat f (X j) i ^ 2 + 2 * flat f (Y j) i ^ 2) := by
      apply Finset.sum_le_sum
      intro i _
      nlinarith [sq_nonneg (flat f (X j) i + flat f (Y j) i)]
    _ ≤ 8 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      linarith [row_energy f (X j), row_energy f (Y j)]

section Processing
variable {α β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
-- Deterministic data processing, adapted from DPTheory.Paper11.
/-- **Data-Processing Inequality for Measure-Theoretic Rényi Divergence (`1 < r`)**:
for probability measures `μ, ν` and any measurable map `f : β → γ`,
`renyiDiv r (μ.map f) (ν.map f) ≤ renyiDiv r μ ν`. -/
theorem renyiDiv_map_le {r : ℝ} (hr : 1 < r) (μ ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : β → γ} (hf : Measurable f) :
    renyiDiv r (μ.map f) (ν.map f) ≤ renyiDiv r μ ν := by
  by_cases hac : μ ≪ ν
  · have hac_map : μ.map f ≪ ν.map f := hac.map hf
    by_cases hI_top : ∫⁻ x, (μ.rnDeriv ν x) ^ r ∂ν = ⊤
    · simp [renyiDiv, hr, hac, hI_top]
    · let g : γ → ℝ≥0∞ := (μ.map f).rnDeriv (ν.map f)
      let h : β → ℝ≥0∞ := μ.rnDeriv ν
      have hg_meas : Measurable g := Measure.measurable_rnDeriv _ _
      have hh_meas : Measurable h := Measure.measurable_rnDeriv _ _
      have : IsProbabilityMeasure (μ.map f) :=
        ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
      have : IsProbabilityMeasure (ν.map f) :=
        ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
      have hr0 : 0 < r := by linarith
      have hr1 : 0 < r - 1 := by linarith
      have hconj : r.HolderConjugate (r / (r - 1)) := by
        refine Real.holderConjugate_iff.mpr ⟨hr, ?_⟩
        field_simp [hr0.ne', hr1.ne']; ring
      have htrunc_le : ∀ n : ℕ,
          ∫⁻ y, (min (g y) (n : ℝ≥0∞)) ^ r ∂(ν.map f) ≤ ∫⁻ x, (h x) ^ r ∂ν := by
        intro n
        let gn : γ → ℝ≥0∞ := fun y => min (g y) (n : ℝ≥0∞)
        have hgn_meas : Measurable gn := hg_meas.min measurable_const
        let In : ℝ≥0∞ := ∫⁻ y, (gn y) ^ r ∂(ν.map f)
        have hIn_ne_top : In ≠ ⊤ := by
          have hle : In ≤ ∫⁻ _y, ((n : ℝ≥0∞) ^ r) ∂(ν.map f) :=
            lintegral_mono fun y => ENNReal.rpow_le_rpow (min_le_right _ _) hr0.le
          rw [lintegral_const, measure_univ, mul_one] at hle
          exact ne_top_of_le_ne_top (ENNReal.rpow_ne_top_of_nonneg hr0.le (ENNReal.natCast_ne_top n)) hle
        have hstep1 : In ≤ ∫⁻ x, (gn (f x)) ^ (r - 1) * h x ∂ν := by
          have hle1 : In ≤ ∫⁻ y, (gn y) ^ (r - 1) * g y ∂(ν.map f) := by
            refine lintegral_mono fun y => ?_
            calc
              (gn y) ^ r = (gn y) ^ ((r - 1) + 1) := by ring_nf
              _ = (gn y) ^ (r - 1) * (gn y) ^ (1 : ℝ) :=
                  ENNReal.rpow_add_of_nonneg (x := gn y) (r - 1) 1 hr1.le zero_le_one
              _ = (gn y) ^ (r - 1) * gn y := by rw [ENNReal.rpow_one]
              _ ≤ (gn y) ^ (r - 1) * g y := mul_le_mul' le_rfl (min_le_left _ _)
          have heq1 : ∫⁻ y, (gn y) ^ (r - 1) * g y ∂(ν.map f) = ∫⁻ y, (gn y) ^ (r - 1) ∂(μ.map f) := by
            have hwd : (ν.map f).withDensity g = μ.map f := Measure.withDensity_rnDeriv_eq _ _ hac_map
            conv_rhs => rw [← hwd]
            rw [lintegral_withDensity_eq_lintegral_mul _ hg_meas (hgn_meas.pow_const (r - 1))]
            exact lintegral_congr fun y => mul_comm _ _
          have heq2 : ∫⁻ y, (gn y) ^ (r - 1) ∂(μ.map f) = ∫⁻ x, (gn (f x)) ^ (r - 1) ∂μ :=
            lintegral_map (hgn_meas.pow_const (r - 1)) hf
          have heq3 : ∫⁻ x, (gn (f x)) ^ (r - 1) ∂μ = ∫⁻ x, (gn (f x)) ^ (r - 1) * h x ∂ν := by
            have hwd : ν.withDensity h = μ := Measure.withDensity_rnDeriv_eq _ _ hac
            have hmeas_comp : Measurable (fun x : β => (gn (f x)) ^ (r - 1)) :=
              (hgn_meas.comp hf).pow_const (r - 1)
            conv_lhs => rw [← hwd]
            rw [lintegral_withDensity_eq_lintegral_mul _ hh_meas hmeas_comp]
            exact lintegral_congr fun x => mul_comm _ _
          rw [heq1, heq2, heq3] at hle1
          exact hle1
        have hholder :
            ∫⁻ x, (gn (f x)) ^ (r - 1) * h x ∂ν ≤
            (∫⁻ x, (h x) ^ r ∂ν) ^ (1 / r) * In ^ ((r - 1) / r) := by
          have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hconj hh_meas.aemeasurable
            ((hgn_meas.comp hf).pow_const (r - 1)).aemeasurable
          have hcomm : (∫⁻ x, (gn (f x)) ^ (r - 1) * h x ∂ν) =
              ∫⁻ x, (h * fun x => (gn (f x)) ^ (r - 1)) x ∂ν :=
            lintegral_congr fun x => mul_comm _ _
          rw [hcomm]
          refine h1.trans_eq ?_
          congr 1
          have hexp1 : 1 / (r / (r - 1)) = (r - 1) / r := by field_simp [hr0.ne', hr1.ne']
          rw [hexp1]
          congr 1
          have hpow_eq : ∀ x, (((gn ∘ f) x) ^ (r - 1)) ^ (r / (r - 1)) = (gn (f x)) ^ r := by
            intro x
            change ((gn (f x)) ^ (r - 1)) ^ (r / (r - 1)) = (gn (f x)) ^ r
            rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hr1.ne']
          exact (lintegral_congr hpow_eq).trans (lintegral_map (hgn_meas.pow_const r) hf).symm
        have hcomb : In ≤ (∫⁻ x, (h x) ^ r ∂ν) ^ (1 / r) * In ^ ((r - 1) / r) := hstep1.trans hholder
        change In ≤ ∫⁻ x, (h x) ^ r ∂ν
        by_cases hIn0 : In = 0
        · rw [hIn0]; exact bot_le
        · have hsplit : In = In ^ (1 / r) * In ^ ((r - 1) / r) := by
            rw [← ENNReal.rpow_add_of_nonneg (x := In) (1 / r) ((r - 1) / r) (by positivity) (by positivity)]
            have : 1 / r + (r - 1) / r = 1 := by field_simp [hr0.ne']; ring
            rw [this, ENNReal.rpow_one]
          have hpos_pow : In ^ ((r - 1) / r) ≠ 0 := by
            intro h0
            exact (ENNReal.rpow_eq_zero_iff.mp h0).elim (fun a => hIn0 a.1) (fun a => hIn_ne_top a.1)
          have htop_pow : In ^ ((r - 1) / r) ≠ ⊤ :=
            ENNReal.rpow_ne_top_of_nonneg (by positivity) hIn_ne_top
          conv_lhs at hcomb => rw [hsplit]
          have h1r : In ^ (1 / r) ≤ (∫⁻ x, (h x) ^ r ∂ν) ^ (1 / r) := by
            have hA_ne : In ^ (1 / r) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hIn_ne_top
            have hB_ne : (∫⁻ x, (h x) ^ r ∂ν) ^ (1 / r) ≠ ⊤ :=
              ENNReal.rpow_ne_top_of_nonneg (by positivity) hI_top
            have hC_pos : 0 < (In ^ ((r - 1) / r)).toReal := ENNReal.toReal_pos hpos_pow htop_pow
            have hreal : (In ^ (1 / r)).toReal * (In ^ ((r - 1) / r)).toReal ≤
                ((∫⁻ x, (h x) ^ r ∂ν) ^ (1 / r)).toReal * (In ^ ((r - 1) / r)).toReal := by
              rw [← ENNReal.toReal_mul, ← ENNReal.toReal_mul]
              exact ENNReal.toReal_mono (ENNReal.mul_ne_top hB_ne htop_pow) hcomb
            exact (ENNReal.toReal_le_toReal hA_ne hB_ne).mp (le_of_mul_le_mul_right hreal hC_pos)
          have hpow := ENNReal.rpow_le_rpow h1r hr0.le
          rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne',
              ENNReal.rpow_one, ENNReal.rpow_one] at hpow
      have hsup : ∫⁻ y, (g y) ^ r ∂(ν.map f) ≤ ∫⁻ x, (h x) ^ r ∂ν := by
        have hmono : Monotone (fun (n : ℕ) (y : γ) => (min (g y) (n : ℝ≥0∞)) ^ r) := fun a b hab y =>
          ENNReal.rpow_le_rpow (min_le_min_left _ (Nat.cast_le.mpr hab)) hr0.le
        have hpt_sup : ∀ y : γ, (⨆ n : ℕ, (min (g y) (n : ℝ≥0∞)) ^ r) = (g y) ^ r := by
          intro y
          apply le_antisymm
          · exact iSup_le fun n => ENNReal.rpow_le_rpow (min_le_left _ _) hr0.le
          · by_cases hgy : g y = ⊤
            · rw [hgy, ENNReal.top_rpow_of_pos hr0]
              refine le_iSup_iff.mpr fun b hb => ?_
              by_contra hlt
              have hb_ne : b ≠ ⊤ := ne_top_of_lt (lt_of_not_ge hlt)
              obtain ⟨n, hn⟩ := exists_nat_gt (b.toReal ^ (1 / r))
              have hbn := hb n
              simp only [min_top_left] at hbn
              have h1 : ((n : ℝ) ^ r) ≤ b.toReal := by
                have h2 := ENNReal.toReal_mono hb_ne hbn
                rwa [← ENNReal.toReal_rpow, ENNReal.toReal_natCast] at h2
              have h3 : (n : ℝ) ≤ b.toReal ^ (1 / r) := by
                have h4 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ 1 / r)
                rwa [← Real.rpow_mul (Nat.cast_nonneg n), mul_one_div_cancel hr0.ne', Real.rpow_one] at h4
              linarith
            · obtain ⟨n, hn⟩ := exists_nat_gt (g y).toReal
              have hle_n : g y ≤ (n : ℝ≥0∞) := by
                rw [← ENNReal.ofReal_toReal hgy, ← ENNReal.ofReal_natCast]
                exact ENNReal.ofReal_le_ofReal hn.le
              calc
                (g y) ^ r = (min (g y) (n : ℝ≥0∞)) ^ r := by rw [min_eq_left hle_n]
                _ ≤ ⨆ m : ℕ, (min (g y) (m : ℝ≥0∞)) ^ r :=
                    le_iSup (fun m : ℕ => (min (g y) (m : ℝ≥0∞)) ^ r) n
        have hlint_sup : ∫⁻ y, (g y) ^ r ∂(ν.map f) =
            ⨆ n : ℕ, ∫⁻ y, (min (g y) (n : ℝ≥0∞)) ^ r ∂(ν.map f) := by
          rw [← lintegral_iSup (fun n => (hg_meas.min measurable_const).pow_const r) hmono]
          exact lintegral_congr fun y => (hpt_sup y).symm
        rw [hlint_sup]
        exact iSup_le htrunc_le
      have hI_map_ne_top : ∫⁻ y, (g y) ^ r ∂(ν.map f) ≠ ⊤ := ne_top_of_le_ne_top hI_top hsup
      rw [renyiDiv_of_ac hr hac_map hI_map_ne_top, renyiDiv_of_ac hr hac hI_top]
      refine ENNReal.ofReal_le_ofReal ?_
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hr1.le)
      have hI_ge1 : (1 : ℝ≥0∞) ≤ ∫⁻ y, (g y) ^ r ∂(ν.map f) := by
        have h1 : (1 : ℝ≥0∞) = ∫⁻ y, g y ∂(ν.map f) := by
          have hwd : (ν.map f).withDensity g = μ.map f := Measure.withDensity_rnDeriv_eq _ _ hac_map
          rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, hwd, measure_univ]
        have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq (ν.map f) hconj hg_meas.aemeasurable
          (measurable_const (a := (1 : ℝ≥0∞))).aemeasurable
        simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ, ← h1] at hhold
        have hpow := ENNReal.rpow_le_rpow hhold hr0.le
        rwa [ENNReal.one_rpow, ← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one] at hpow
      have hpos_map : 0 < (∫⁻ y, (g y) ^ r ∂(ν.map f)).toReal :=
        ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le zero_lt_one hI_ge1)) hI_map_ne_top
      exact Real.log_le_log hpos_map (ENNReal.toReal_mono hI_top hsup)
  · simp [renyiDiv, hr, hac]

/-- **Deterministic post-processing for `ProbZCDP`**. -/
theorem probZCDP_postprocess_map {M : α → Measure β} {Adj : α → α → Prop} {ρ : ℝ}
    (hM : ProbZCDP M Adj ρ) {f : β → γ} (hf : Measurable f) :
    ProbZCDP (fun x => (M x).map f) Adj ρ := by
  have : ∀ x, IsProbabilityMeasure (M x) := hM.1
  refine ⟨fun x => ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩,
    hM.2.1, fun x y hxy r hr => (renyiDiv_map_le hr (M x) (M y) hf).trans (hM.2.2 x y hxy r hr)⟩

end Processing

def project (v : Vec d) : Point d :=
  ⟨(max 1 ‖v‖)⁻¹ • v, by
    have h : 0 < max 1 ‖v‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h), inv_mul_le_iff₀ h, mul_one]
    exact le_max_right _ _⟩

theorem project_continuous : Continuous (project (d := d)) := by
  apply Continuous.subtype_mk
  exact ((continuous_const.max continuous_norm).inv₀ (fun v =>
    (lt_of_lt_of_le zero_lt_one (le_max_left _ ‖v‖)).ne')).smul continuous_id

abbrev Readout (d m : ℕ) := Fin (m*(d+1)) → ℝ

def noisyCount (y : Readout d m) (j : Fin m) : ℝ := y (finProdFinEquiv (j,0))

def noisySum (y : Readout d m) (j : Fin m) : Vec d :=
  WithLp.toLp 2 fun i : Fin d => y (finProdFinEquiv (j,i.succ))

def reconstruct (τ : ℝ) (y : Readout d m) (j : Fin m) : Point d :=
  if τ ≤ noisyCount y j then project ((noisyCount y j)⁻¹ • noisySum y j) else origin d

omit [NeZero m] in
lemma reconstruct_measurable (τ : ℝ) :
    Measurable (reconstruct (m := m) (d := d) τ) := by
  apply Measurable.of_eval
  intro j
  have hc : Measurable (fun y : Readout d m => noisyCount y j) :=
    measurable_pi_apply _
  have hs : Continuous (fun y : Readout d m => noisySum y j) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp
      (continuous_pi fun i => continuous_apply _)
  exact Measurable.ite (measurableSet_le measurable_const hc)
    (project_continuous.measurable.comp (hc.inv.smul hs.measurable)) measurable_const

def noiseVar (a ε δ : ℝ) : ℝ≥0 := (a / (2 * budget ε δ)).toNNReal

/-- Public assignment rule, isotropic independent count and coordinate noise.
Use a = 2 for insertion/deletion and a = 8 for substitution. -/
def lift (f : Point d → Fin m) (a ε δ τ : ℝ) (X : Multiset (Point d)) :
    Measure (Centers d m) :=
  (gaussianVecMech (query f) (noiseVar a ε δ) X).map (reconstruct τ)

omit [NeZero m] in
lemma lift_accounting {A : Type*} {adj : A → A → Prop} (toBag : A → Multiset (Point d))
    (f : Point d → Fin m) (τ : ℝ) {a : ℝ} (ha : 0 < a) (he : 0 < ε)
    (hd : 0 < δ) (hd' : δ < 1)
    (hs : ∀ X Y, adj X Y →
      ∑ i, (query f (toBag X) i - query f (toBag Y) i)^2 ≤ a) :
    ProbApproxDP (lift f a ε δ τ ∘ toBag) adj ε δ ∧
    ProbZCDP (lift f a ε δ τ ∘ toBag) adj (budget ε δ) := by
  obtain ⟨hρ,hcal⟩ := calibration he hd hd'
  have hv : (noiseVar a ε δ : ℝ) = a / (2 * budget ε δ) :=
    Real.coe_toNNReal _ (by positivity)
  have hn : noiseVar a ε δ ≠ 0 := by
    intro h
    rw [h, NNReal.coe_zero] at hv
    exact (by positivity : 0 < a / (2 * budget ε δ)).ne hv
  have hraw : ProbZCDP (gaussianVecMech (query f ∘ toBag) (noiseVar a ε δ)) adj (budget ε δ) := by
    apply gaussianVecMech_probZCDP (Real.sqrt_nonneg a) hρ _ hn
    · rw [Real.sq_sqrt ha.le,hv]
    · rw [Real.sq_sqrt ha.le]; exact hs
  have hz : ProbZCDP (lift f a ε δ τ ∘ toBag) adj (budget ε δ) :=
    probZCDP_postprocess_map hraw (reconstruct_measurable τ)
  have hdp := probZCDP_to_probApproxDP hρ hd hd' hz
  rw [hcal] at hdp
  exact ⟨hdp,hz⟩

omit [NeZero m] in
theorem lift_insert_private (f : Point d → Fin m) (τ : ℝ) (he : 0 < ε)
    (hd : 0 < δ) (hd' : δ < 1) :
    ProbApproxDP (lift f 2 ε δ τ) AddRemoveAdj ε δ ∧
    ProbZCDP (lift f 2 ε δ τ) AddRemoveAdj (budget ε δ) :=
  lift_accounting id f τ (by norm_num : (0:ℝ) < 2) he hd hd' (insert_sensitivity f)

omit [NeZero m] in
theorem lift_replace_private (f : Point d → Fin m) (τ : ℝ) (he : 0 < ε)
    (hd : 0 < δ) (hd' : δ < 1) :
    ProbApproxDP (lift f 8 ε δ τ ∘ bag (n := n)) HammingAdj ε δ ∧
    ProbZCDP (lift f 8 ε δ τ ∘ bag (n := n)) HammingAdj (budget ε δ) :=
  lift_accounting bag f τ (by norm_num : (0:ℝ) < 8) he hd hd' (replace_sensitivity f)


lemma project_dist (v : Vec d) (x : Point d) :
    dist (project v) x ≤ 2 * ‖v - x.val‖ := by
  let t := max 1 ‖v‖
  have ht : 1 ≤ t := le_max_left _ _
  have ht' : 0 < t := by linarith
  have hmul : t • (project v).val = v := smul_inv_smul₀ ht'.ne' _
  have hdiff : dist v (project v).val ≤ ‖v - x.val‖ := by
    rw [dist_eq_norm, show v - (project v).val = (t - 1) • (project v).val by
      rw [sub_smul, one_smul, hmul], norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht)]
    refine (mul_le_of_le_one_right (sub_nonneg.mpr ht) (project v).property).trans ?_
    have h := norm_sub_norm_le v x.val
    exact sub_le_iff_le_add.mpr (max_le (by simp) (by linarith [x.property]))
  change dist (project v).val x.val ≤ _
  have h := dist_triangle (project v).val v x.val
  rw [dist_comm (project v).val v, dist_eq_norm v x.val] at h
  linarith

lemma cell_loss (x : Point d) {N τ L : ℝ} (hN : 0 ≤ N) (ht : 0 < τ) (hl : 0 < L)
    (a : ℝ) (s : Vec d) :
    let c := if τ ≤ a then project (a⁻¹ • s) else origin d
    L * (N * dist x c ^ 2) ≤ 4 * L * τ + 5 * L ^ 2 +
      4 * (‖s - N • x.val‖ ^ 2 + (a - N)^2) := by
  intro c
  have hd := diameter x c
  have hs : N * dist x c ≤ 2 * τ + 2 * ‖s - N • x.val‖ + 4 * |a - N| := by
    by_cases h : τ ≤ a
    · have ha : 0 < a := ht.trans_le h
      have hh := mul_le_mul_of_nonneg_left (project_dist (a⁻¹ • s) x) ha.le
      have he : a * ‖a⁻¹ • s - x.val‖ = ‖s - a • x.val‖ := by
        have hnorm := norm_smul a (a⁻¹ • s - x.val)
        rw [Real.norm_of_nonneg ha.le, smul_sub, smul_inv_smul₀ ha.ne'] at hnorm
        exact hnorm.symm
      rw [mul_left_comm a, he] at hh
      have hc : c = project (a⁻¹ • s) := ite_eq_left h
      rw [← hc, dist_comm c x] at hh
      have htri := norm_sub_le_norm_sub_add_norm_sub s (N • x.val) (a • x.val)
      rw [← sub_smul, norm_smul, Real.norm_eq_abs, abs_sub_comm N] at htri
      have hm := mul_le_of_le_one_right (abs_nonneg (a - N)) x.property
      nlinarith [mul_le_mul_of_nonneg_right (neg_le_abs (a-N)) (dist_nonneg (x := x) (y := c)),
        mul_le_mul_of_nonneg_left hd (abs_nonneg (a-N))]
    · nlinarith [mul_le_mul_of_nonneg_left hd hN, neg_le_abs (a-N),
        norm_nonneg (s - N • x.val), abs_nonneg (a-N)]
  have hs' : N * dist x c ^ 2 ≤ 2 * (2 * τ + 2 * ‖s - N • x.val‖ + 4 * |a - N|) := by
    nlinarith [mul_le_mul_of_nonneg_left hd (mul_nonneg hN (dist_nonneg (x := x) (y := c)))]
  have hmul := mul_le_mul_of_nonneg_left hs' hl.le
  nlinarith [sq_nonneg (L - 2 * ‖s - N • x.val‖), sq_nonneg (2 * L - 2 * |a - N|),
    sq_abs (a - N)]

def energy {l : ℕ} (u y : Fin l → ℝ) := ∑ i, (y i - u i) ^ 2

lemma gaussian_energy {l : ℕ} (u : Fin l → ℝ) (v : ℝ≥0) :
    let μ := Measure.pi fun i => gaussianReal (u i) v
    Integrable (energy u) μ ∧ ∫ y, energy u y ∂μ = (l : ℝ) * v := by
  intro μ
  have hint (i : Fin l) : Integrable (fun y => (y i - u i)^2) μ := by
    have hm := measurePreserving_eval (fun j => gaussianReal (u j) v) i
    have hi : MemLp (fun x : ℝ => x - u i) 2 (gaussianReal (u i) v) :=
      (memLp_id_gaussianReal (μ := u i) (v := v) 2).sub (memLp_const (u i))
    exact hm.integrable_comp_of_integrable hi.integrable_sq
  have he (i : Fin l) : ∫ y, (y i - u i)^2 ∂μ = v := by
    have hm := measurePreserving_eval (fun j => gaussianReal (u j) v) i
    have hv := variance_id_gaussianReal (μ := u i) (v := v)
    rw [variance_eq_integral aemeasurable_id] at hv
    simp only [id_eq, integral_id_gaussianReal] at hv
    rw [← hm.map_eq] at hv
    exact (integral_map hm.measurable.aemeasurable
      (show Measurable (fun x : ℝ => (x - u i)^2) by fun_prop).aestronglyMeasurable).symm.trans hv
  unfold energy
  refine ⟨integrable_finsetSum _ (fun i _ => hint i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hint i)]
  simp [he]

omit [NeZero m] in
lemma exact_readout (f : Point d → Fin m) (X : Fin n → Point d) (j : Fin m) :
    let s := cell (f ∘ X) j
    let u := query f (bag X)
    noisyCount u j = s.card ∧ noisySum u j = (s.card : ℝ) • (mean X s).val := by
  intro s u
  have he (i) : u i = ∑ l, flat f (X l) i := by
    unfold u query bag
    rw [Multiset.map_map]
    rfl
  have hm : (s.card : ℝ) • (mean X s).val = ∑ i ∈ s, (X i).val := by
    have hh := centered_sum X s
    rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ] at hh
    exact (sub_eq_zero.mp hh).symm
  constructor
  · have hh : (∑ _i ∈ s, (1:ℝ)) = s.card := by simp
    rw [← hh]
    unfold noisyCount
    rw [he]
    simp [s, cell, flat, row]
  · rw [hm]
    ext i
    change u (finProdFinEquiv (j,i.succ)) = _
    rw [he, WithLp.ofLp_sum, Finset.sum_apply]
    simp [s, cell, Finset.sum_filter, flat, row]

omit [NeZero m] in
lemma energy_split (u y : Readout d m) :
    energy u y = ∑ j : Fin m,
      (‖noisySum y j - noisySum u j‖ ^ 2 + (noisyCount y j - noisyCount u j)^2) := by
  unfold energy
  rw [← Equiv.sum_comp finProdFinEquiv (fun i => (y i - u i)^2), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fin.sum_univ_succ, add_comm, EuclideanSpace.real_norm_sq_eq]
  rfl

theorem deterministic_lift (f : Point d → Fin m) (X : Fin n → Point d) (y : Readout d m)
    {τ L : ℝ} (ht : 0 < τ) (hl : 0 < L)
    (hy : energy (query f (bag X)) y ≤ m * L ^ 2) :
    cost 2 X (reconstruct τ y) ≤ variance X (f ∘ X) + m * (4 * τ + 9 * L) := by
  let a := f ∘ X
  let C := reconstruct τ y
  let u := query f (bag X)
  refine (snapping X a C).1.trans (add_le_add le_rfl ?_)
  rw [weighted_identity]
  apply le_of_mul_le_mul_left _ hl
  rw [Finset.mul_sum]
  let e (j : Fin m) :=
    ‖noisySum y j - noisySum u j‖ ^ 2 + (noisyCount y j - noisyCount u j)^2
  calc
    _ ≤ ∑ j : Fin m, (4 * L * τ + 5 * L ^ 2 + 4 * e j) := by
      apply Finset.sum_le_sum
      intro j _
      have hr := radius_le (mean X (cell a j)) C j
      refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (radius_nn _ _) hr 2) (Nat.cast_nonneg _)) hl.le) ?_
      obtain ⟨hc,hs⟩ := exact_readout f X j
      unfold e u
      rw [hc,hs]
      exact cell_loss _ (Nat.cast_nonneg _) ht hl _ _
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
        Fintype.card_fin, ← Finset.mul_sum]
      have hsum : ∑ j, e j ≤ m * L ^ 2 := (energy_split u y).symm.le.trans hy
      linarith

/-- A second-moment tail, giving linear dependence on m and square-root
dependence on d. This pays β^(-1/2), not the logarithmic tail in the paper. -/
theorem lift_accuracy (f : Point d → Fin m) (X : Fin n → Point d)
    {τ a : ℝ} (ht : 0 < τ) (ha : 0 < a) (he : 0 < ε)
    (hd : 0 < δ) (hd' : δ < 1) (hb : 0 < β) :
    let L := √(((d:ℝ) + 1) * (a / (2 * budget ε δ)) / β)
    lift f a ε δ τ (bag X)
      {C | variance X (f ∘ X) + m * (4 * τ + 9 * L) < cost 2 X C} ≤ ENNReal.ofReal β := by
  intro L
  let v := noiseVar a ε δ
  let u := query f (bag X)
  let μ := Measure.pi fun i => gaussianReal (u i) v
  have hρ := (calibration he hd hd').1
  have hv : (v : ℝ) = a / (2 * budget ε δ) := Real.coe_toNNReal _ (by positivity)
  have hl : 0 < L := by unfold L; positivity
  have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hL : 0 < (m : ℝ) * L ^ 2 := by positivity
  unfold lift
  rw [Measure.map_apply (reconstruct_measurable τ)
    (measurableSet_lt measurable_const (continuous_cost 2 X).measurable)]
  refine le_trans (b := μ {y | m * L ^ 2 ≤ energy u y}) (measure_mono ?_) ?_
  · intro y hy
    exact le_of_not_gt fun hh => (not_lt_of_ge (deterministic_lift f X y ht hl hh.le)) hy
  obtain ⟨hint,hint'⟩ := gaussian_energy u v
  have hpos : 0 ≤ᵐ[μ] energy u :=
    Filter.Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hmark := mul_meas_ge_le_integral_of_nonneg hpos hint (m * L ^ 2)
  rw [hint', Nat.cast_mul, Nat.cast_add, Nat.cast_one, hv] at hmark
  have hh : μ.real {y | m * L ^ 2 ≤ energy u y} ≤ β := by
    refine le_of_mul_le_mul_left (hmark.trans ?_) hL
    unfold L
    rw [Real.sq_sqrt (by positivity)]
    field_simp
    exact le_rfl
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
  exact ENNReal.ofReal_le_ofReal hh

/-- Exponential moment of a squared Gaussian deviation by doubling its variance. -/
lemma square_moment (u : ℝ) {v : ℝ≥0} (hv : 0 < (v : ℝ)) :
    ∫⁻ y, ENNReal.ofReal (exp ((y-u)^2 / (4 * v))) ∂gaussianReal u v =
      ENNReal.ofReal (√2) := by
  have hn : v ≠ 0 := (NNReal.coe_pos.mp hv).ne'
  have hm : Measurable (fun y : ℝ => ENNReal.ofReal (exp ((y-u)^2 / (4 * v)))) := by fun_prop
  rw [gaussianReal_of_var_ne_zero u hn,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF u v) hm]
  have he (y : ℝ) : gaussianPDF u v y * ENNReal.ofReal (exp ((y-u)^2 / (4 * v))) =
      ENNReal.ofReal (√2) * ENNReal.ofReal (gaussianPDFReal u (2*v) y) := by
    rw [gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    congr 1
    unfold gaussianPDFReal
    push_cast
    rw [mul_assoc, ← Real.exp_add, show 2 * π * (2 * (v:ℝ)) = 2 * (2 * π * v) by ring,
      Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    have he' : -(y-u)^2 / (2 * (v:ℝ)) + (y-u)^2 / (4 * v) = -(y-u)^2 / (2 * (2 * v)) := by
      field_simp
      ring
    rw [he']
    field_simp
  simp_rw [Pi.mul_apply, he]
  rw [lintegral_const_mul _ (measurable_gaussianPDFReal _ _).ennreal_ofReal,
    lintegral_gaussianPDFReal_eq_one _ (mul_ne_zero (by norm_num) hn), mul_one]

lemma energy_moment {l : ℕ} (u : Fin l → ℝ) {v : ℝ≥0} (hv : 0 < (v : ℝ)) :
    ∫⁻ y, ENNReal.ofReal (exp (energy u y / (4 * v)))
      ∂Measure.pi (fun i => gaussianReal (u i) v) = ENNReal.ofReal ((√2)^l) := by
  let F (i : Fin l) (y : ℝ) := ENNReal.ofReal (exp ((y-u i)^2 / (4 * v)))
  have he (y : Fin l → ℝ) : ENNReal.ofReal (exp (energy u y / (4 * v))) = ∏ i, F i (y i) := by
    unfold F energy
    rw [Finset.sum_div, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ => exp_nonneg _)]
  simp_rw [he]
  rw [lintegral_pi_fin_prod _ F (by intro i; unfold F; fun_prop)]
  unfold F
  simp_rw [square_moment _ hv]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow (by positivity)]

lemma energy_tail {l : ℕ} (u : Fin l → ℝ) {v : ℝ≥0} (hv : 0 < (v : ℝ)) (hb : 0 < β) :
    (Measure.pi fun i => gaussianReal (u i) v)
      {y | 4 * (v:ℝ) * (l + log (1/β)) ≤ energy u y} ≤ ENNReal.ofReal β := by
  let μ := Measure.pi fun i => gaussianReal (u i) v
  let F (y : Fin l → ℝ) := ENNReal.ofReal (exp (energy u y / (4 * v)))
  let t := ENNReal.ofReal (exp (l + log (1/β)))
  have hm : Measurable F := by unfold F energy; fun_prop
  have ht : t ≠ 0 := (ENNReal.ofReal_pos.mpr (exp_pos _)).ne'
  apply (ENNReal.mul_le_mul_iff_right ht ENNReal.ofReal_ne_top).mp
  calc
    _ ≤ t * μ {y | t ≤ F y} := by
      apply mul_le_mul_right
      apply measure_mono
      intro y hy
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        ((le_div_iff₀ (by positivity : 0 < 4 * (v:ℝ))).mpr
          (by rw [mul_comm]; exact hy)))
    _ ≤ _ := by
      have hh := mul_meas_ge_le_lintegral (μ := μ) hm t
      refine hh.trans ?_
      unfold F t
      rw [energy_moment u hv, ← ENNReal.ofReal_mul (exp_nonneg _), Real.exp_add,
        Real.exp_log (by positivity), mul_assoc, one_div, inv_mul_cancel₀ hb.ne', mul_one,
        show exp (l:ℝ) = exp 1 ^ l by simp]
      apply ENNReal.ofReal_le_ofReal
      exact pow_le_pow_left₀ (by positivity)
        ((show √2 ≤ (2:ℝ) by rw [Real.sqrt_le_iff]; norm_num).trans (by linarith [Real.add_one_le_exp (1:ℝ)])) _

/-- Parallel means lift on the unit ball with logarithmic failure dependence. -/
theorem lift_log_tail (f : Point d → Fin m) (X : Fin n → Point d)
    {τ a : ℝ} (ht : 0 < τ) (ha : 0 < a) (he : 0 < ε)
    (hd : 0 < δ) (hd' : δ < 1) (hb : 0 < β) (hb' : β < 1) :
    let L := √(4 * (a / (2 * budget ε δ)) * ((d:ℝ) + 1 + log (1/β)))
    lift f a ε δ τ (bag X)
      {C | variance X (f ∘ X) + m * (4 * τ + 9 * L) < cost 2 X C} ≤ ENNReal.ofReal β := by
  intro L
  let v := noiseVar a ε δ
  let u := query f (bag X)
  have hρ := (calibration he hd hd').1
  have hv : (v : ℝ) = a / (2 * budget ε δ) := Real.coe_toNNReal _ (by positivity)
  have hv' : 0 < (v : ℝ) := hv.symm ▸ (by positivity : 0 < a / (2 * budget ε δ))
  have hlog := Real.log_pos (one_lt_one_div hb hb')
  have hl : 0 < L := by unfold L; positivity
  have hm : 1 ≤ (m : ℝ) := by exact_mod_cast (NeZero.pos m)
  unfold lift
  rw [Measure.map_apply (reconstruct_measurable τ)
    (measurableSet_lt measurable_const (continuous_cost 2 X).measurable)]
  refine le_trans (measure_mono ?_) (energy_tail u hv' hb)
  intro y hy
  change 4 * (v : ℝ) * (↑(m * (d+1)) + log (1/β)) ≤ energy u y
  have hh : (m:ℝ) * L ^ 2 ≤ energy u y := by
    exact le_of_not_gt fun h => (not_lt_of_ge (deterministic_lift f X y ht hl h.le)) hy
  refine le_trans ?_ hh
  unfold L
  rw [Real.sq_sqrt (by positivity), hv, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have h := le_mul_of_one_le_left hlog.le hm
  linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ 4 * (a / (2 * budget ε δ)) by positivity)]

theorem budget_sandwich (he : 0 < ε) (hd : 0 < δ) (hd' : δ < 1)
    (hu : ε ≤ log (1 / δ)) :
    ε^2 / ((1 + √2)^2 * log (1 / δ)) ≤ budget ε δ ∧
    budget ε δ ≤ ε^2 / (4 * log (1 / δ)) := by
  let t := log (1 / δ)
  have ht : 0 < t := Real.log_pos (one_lt_one_div hd hd')
  have hs : √t ≤ √(t+ε) := Real.sqrt_le_sqrt (by linarith)
  have hu' : √(t+ε) ≤ √2 * √t := by
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by unfold t; linarith)
  have heq : budget ε δ * (√(t+ε) + √t)^2 = ε^2 := by
    unfold budget
    change (√(t+ε) - √t)^2 * _ = _
    rw [← mul_pow, mul_comm (√(t+ε) - √t), ← sq_sub_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt ht.le]
    ring
  have hn := (calibration he hd hd').1.le
  change ε^2 / ((1+√2)^2 * t) ≤ budget ε δ ∧ budget ε δ ≤ ε^2 / (4*t)
  rw [div_le_iff₀ (by positivity), le_div_iff₀ (by positivity), ← heq]
  constructor
  · apply mul_le_mul_of_nonneg_left _ hn
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ √(t+ε) + √t)
      (show √(t+ε) + √t ≤ (1+√2) * √t by linarith) 2
    rwa [mul_pow, Real.sq_sqrt ht.le] at hh
  · apply mul_le_mul_of_nonneg_left _ hn
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * √t)
      (show 2 * √t ≤ √(t+ε) + √t by linarith) 2
    rw [mul_pow, Real.sq_sqrt ht.le] at hh
    linarith

/-- A one-center theorem against unrestricted OPT on every input, including
the empty sample. No public partition quality assumption is needed. -/
theorem one_mean (d n : ℕ) (he : 0 < ε) (hd : 0 < δ) (hd' : δ < 1)
    (hb : 0 < β) (hb' : β < 1) :
    let L := √(4 * (8 / (2 * budget ε δ)) * ((d:ℝ) + 1 + log (1/β)))
    let M := lift (fun _ : Point d => (0 : Fin 1)) 8 ε δ L ∘ bag (n := n)
    ProbApproxDP M HammingAdj ε δ ∧ ProbZCDP M HammingAdj (budget ε δ) ∧
      ∀ X, M X {C | optimum 1 2 X + 13 * L < cost 2 X C} ≤ ENNReal.ofReal β := by
  intro L M
  let f := fun _ : Point d => (0 : Fin 1)
  have hρ := (calibration he hd hd').1
  have hlog := Real.log_pos (one_lt_one_div hb hb')
  have hl : 0 < L := by unfold L; positivity
  obtain ⟨ha,hz⟩ := lift_replace_private (n := n) f L he hd hd'
  refine ⟨ha,hz,fun X => ?_⟩
  obtain ⟨B,hB⟩ := attained 1 2 X
  have hV : variance X (f ∘ X) ≤ optimum 1 2 X := by
    rw [← hB, show f ∘ X = labels X B from Subsingleton.elim _ _]
    exact variance_bound _ _
  refine le_trans (measure_mono ?_) (lift_log_tail f X hl (by norm_num : (0:ℝ) < 8)
    he hd hd' hb hb')
  intro C hc
  change optimum 1 2 X + 13 * L < cost 2 X C at hc
  change variance X (f ∘ X) + ((1:ℕ):ℝ) * (4 * L + 9 * L) < cost 2 X C
  push_cast
  linarith

end Gaussian


#print axioms exists_euclidean_net
#print axioms zcdp_of_pure
#print axioms assignment_cost
#print axioms release_pure
#print axioms release_private
#print axioms report_private
#print axioms finite_tail
#print axioms exists_grid
#print axioms net_clustering
#print axioms private_clustering
#print axioms private_kmedian
#print axioms private_kmeans
#print axioms pythagoras
#print axioms cell_bounds
#print axioms weighted_identity
#print axioms snapping
#print axioms variance_bound
#print axioms median_transport
#print axioms summary_bounds
#print axioms attained
#print axioms stage_three
#print axioms input_independent_fails
#print axioms sample_witness
#print axioms median_witness
#print axioms means_witness
#print axioms zero_rejected
#print axioms centroid_rejected
#print axioms two_center_witness
#print axioms bag_private
#print axioms bag_agrees
#print axioms capacity_clustering
#print axioms Gaussian.epsDeltaClose_of_renyiDiv_le
#print axioms Gaussian.probZCDP_to_probApproxDP
#print axioms Gaussian.renyiDiv_pi_le_sum
#print axioms Gaussian.gaussianVecMech_probZCDP
#print axioms Gaussian.calibration
#print axioms Gaussian.insert_sensitivity
#print axioms Gaussian.replace_sensitivity
#print axioms Gaussian.renyiDiv_map_le
#print axioms Gaussian.probZCDP_postprocess_map
#print axioms Gaussian.project_continuous
#print axioms Gaussian.lift_insert_private
#print axioms Gaussian.lift_replace_private
#print axioms Gaussian.deterministic_lift
#print axioms Gaussian.lift_accuracy
#print axioms Gaussian.energy_tail
#print axioms Gaussian.lift_log_tail
#print axioms Gaussian.budget_sandwich
#print axioms Gaussian.one_mean

end DPTheory.EuclideanClustering

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  for (c, ci) in env.constants.map₂.toList do
    if ci.isUnsafe then throwError "Unsafe declaration {c}"
    if ci.isPartial then throwError "Partial declaration {c}"
    match ci with
    | .axiomInfo _ => throwError "Custom axiom {c}"
    | .opaqueInfo _ => throwError "Opaque declaration {c}"
    | _ => pure ()
    if Lean.isExtern env c then throwError "Extern declaration {c}"
    if let some impl := Lean.Compiler.getImplementedBy? env c then
      throwError "implemented_by on {c} -> {impl}"
    let axioms ← liftCoreM <| Lean.collectAxioms c
    for ax in axioms do
      if !allowed.contains ax then
        throwError "{c} depends on disallowed axiom {ax}"
    checked := checked + 1
  if checked == 0 then throwError "No declarations checked"
  logInfo m!"EuclideanClusteringDP automated axiom gate PASSED: {checked} declarations axiom-checked; 0 sorry, 0 custom axioms, 0 opaque, 0 partial, 0 unsafe/extern/implemented_by; all axioms ⊆ \{propext, Classical.choice, Quot.sound}."
