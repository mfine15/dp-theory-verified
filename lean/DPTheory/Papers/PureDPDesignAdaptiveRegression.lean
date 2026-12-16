module

public import DPTheory
public import DPTheory.Papers.HG06_NonlinearGLM
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
meta import Lean.Util.CollectAxioms

/-!
# Pure-DP Design-Adaptive Linear Regression, Canonical GLMs, and Spectrum-Adaptive Risk

This is a partial formalization of problem 32. The following map separates the
verified conclusions from the statistical arguments still needed for the paper.

* Theorem 4.2. `regression_private`, `shell_measurable` and `two_stage_private`
  give the continuous shell and the two-stage scalar mechanism under row replacement.
  The empirical tests use all directions, with homogeneous right sides and an
  existential positive lower bound on the empirical quadratic form. Compact
  exhaustion proves Borel measurability even after minimization over edits.
  `empirical_shell_accuracy` proves a single-radius bound for data passing stricter
  empirical tests. `sign_design_accuracy` verifies a noiseless example.
  For finite-support isotropic features of norm at most K and bounded noise
  orthogonal to the features, `iid_design_good_high_prob` proves those tests
  and uniform covariance control. `pure_dp_regression_end_to_end` gives pure
  privacy and population squared prediction error at most α² with probability
  at least 1 − β above `regressionSamples`. The bound uses a quarter-net
  Bernstein argument and a conservative estimate of the deletion cost.
  `witness_pure_dp_regression` specializes it to independent design and noise
  signs and strictly improves on the zero predictor with high probability.
  `localization_tail` bounds variance localization failure on resilient samples.
  `scalar_lower` gives the log of the number of powers-of-four scales.
  `multidimensional_lower` uses a shear covariance in dimension d+1, κ = 4R²,
  σ = 1 and a volume integral over the d-ball. The bound holds for arbitrary
  probability laws satisfying the stated accuracy criterion. Missing steps include
  unbounded sub-Gaussian designs with general covariance, summing the inner
  shells for the sharp upper rate, and the nonprivate and local-privacy lower bounds.
* Lemma 5.1. `gated_regression_private` uses three equal splits, integrating out
  the Laplace noise exactly. `far_gate`, `lapGate_errors` and `gate_conversion`
  establish separation, decision probabilities and a joint expected-error bound.
  The high-probability estimates needed to specialize it remain open here.
* Theorem 5.2. `unbounded_scale_lower` and `unbounded_signal_lower` give the
  logarithmic approximate-DP obstruction for positive δ. `risk_lower` proves
  constant and exponential lower scales for the shear family. The singular
  Euclidean-ball result, exponential upper and fine-regime rates remain outside
  these proofs.
* Lemma 6.1 and Theorem 6.2. `global_coercivity`, `anti_concentration` and
  `population_excess` give scalar coercivity, a small-ball probability and a
  population Bregman lower bound from normalized projection moments. The proof
  uses a pointwise exponential majorant. `glm_private` proves privacy.
  `logistic_design_lower` transfers the geometric lower bound under explicit
  projection and integrability conditions. No Gaussian instantiation, likelihood
  identification or uniform GLM concentration and sample bound is claimed.
  The paper's logistic scale 1/2 is too small for its ψ₂ convention. At predictor
  zero either binary response gives exponential moment e > 2, as proved in
  `logistic_scale_counterexample`. Positive scale is also needed for a positive
  volume shell in positive dimension.
* Theorem 7.1. `bandEstimator_private` covers whitening, projection, dyadic
  blocks, fallback, independent refinement, sample splitting and reconstruction.
  The inverse square-root spectrum, maximum, band count and tuning parameters
  are public inputs. `spectral_trace`, `dyadic_cost`, `cosine_stein_lower` and
  `signed_transfer` give harmonic aggregation, budget algebra, the scalar
  cosine-prior inequality for smooth bias and bounded signed score transfer.
  The Gaussian score identity, truncation tails, full fingerprinting and
  spectrum-adaptive minimax risk bounds are outstanding.
* Appendix A's agnostic PAC exposition credits prior work and is outside this module.
  The paper leaves linear-in-d approximate-DP GLMs open. The subsequent
  development is in HG06_NonlinearGLM.lean with its own scope statement.

The audit at the end checks every local declaration, including generated ones.
-/

open MeasureTheory Set Real
open scoped ENNReal
@[expose] public section
noncomputable section
namespace DPTheory.DesignAdaptive

variable {n d : ℕ} {X Y : Type*} [DecidableEq X] {ε : ℝ}

section Distance
open scoped Classical

def edits (P : (Fin n → X) → Prop) (s : Fin n → X) : ℕ :=
  Nat.find (show ∃ k : ℕ, k = n ∨ ∃ t, P t ∧ HammingDist s t = k from ⟨n, Or.inl rfl⟩)

theorem edits_le (P : (Fin n → X) → Prop) (s : Fin n → X) : edits P s ≤ n :=
  Nat.find_min' _ (.inl rfl)

theorem edits_le_dist {P : (Fin n → X) → Prop} {s t : Fin n → X} (ht : P t) :
    edits P s ≤ HammingDist s t :=
  Nat.find_min' _ (.inr ⟨t, ht, rfl⟩)

theorem edits_spec (P : (Fin n → X) → Prop) (s : Fin n → X) :
    edits P s = n ∨ ∃ t, P t ∧ HammingDist s t = edits P s :=
  Nat.find_spec (show ∃ k : ℕ, k = n ∨ ∃ t, P t ∧ HammingDist s t = k from ⟨n, Or.inl rfl⟩)

theorem edits_zero {P : (Fin n → X) → Prop} {s : Fin n → X} (h : P s) :
    edits P s = 0 := Nat.eq_zero_of_le_zero (by simpa using edits_le_dist (s := s) h)

theorem edits_lipschitz (P : (Fin n → X) → Prop) {s t : Fin n → X} (h : HammingAdj s t) :
    edits P s ≤ edits P t + 1 := by
  rcases edits_spec P t with he | ⟨u, hu, he⟩
  · exact (edits_le P s).trans (by omega)
  · have := HammingDist_triangle s t u
    unfold HammingAdj at h
    exact (edits_le_dist hu).trans (by omega)
end Distance

section Shell
variable [MeasurableSpace Y] (μ : Measure Y) (P : Y → (Fin n → X) → Prop)

def weight (ε : ℝ) (s : Fin n → X) (θ : Y) : ℝ≥0∞ :=
  ENNReal.ofReal (exp (-(ε / 2) * edits (P θ) s))

def raw (ε : ℝ) (s : Fin n → X) : Measure Y := μ.withDensity (weight P ε s)

def shell (ε : ℝ) (s : Fin n → X) : Measure Y :=
  (raw μ P ε s univ)⁻¹ • raw μ P ε s

theorem raw_sandwich (hε : 0 ≤ ε) (s : Fin n → X) :
    ENNReal.ofReal (exp (-(ε / 2) * n)) • μ ≤ raw μ P ε s ∧ raw μ P ε s ≤ μ := by
  constructor
  · rw [← withDensity_const]
    apply withDensity_mono
    filter_upwards with θ
    exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (by exact_mod_cast edits_le (P θ) s) (by linarith)))
  · calc
      _ ≤ μ.withDensity (fun _ => 1) := by
        apply withDensity_mono
        filter_upwards with θ
        exact ENNReal.ofReal_le_one.mpr (exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)))
      _ = μ := by rw [withDensity_const, one_smul]

theorem partition_valid (hμ : 0 < μ univ) (hf : μ univ < ∞) (hε : 0 ≤ ε) (s : Fin n → X) :
    raw μ P ε s univ ≠ 0 ∧ raw μ P ε s univ ≠ ∞ := by
  obtain ⟨hl, hu⟩ := raw_sandwich μ P hε s
  refine ⟨ne_of_gt (lt_of_lt_of_le ?_ (hl univ)), (lt_of_le_of_lt (hu univ) hf).ne⟩
  rw [smul_apply, smul_eq_mul]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (exp_pos _)).ne' hμ.ne'

theorem raw_change (hε : 0 ≤ ε) {s t : Fin n → X} (h : HammingAdj s t) :
    raw μ P ε s ≤ ENNReal.ofReal (exp (ε / 2)) • raw μ P ε t := by
  unfold raw
  rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  apply withDensity_mono
  filter_upwards with θ
  simp only [Pi.smul_apply, smul_eq_mul, weight, ← ENNReal.ofReal_mul (exp_nonneg _), ← exp_add]
  apply ENNReal.ofReal_le_ofReal
  rw [exp_le_exp]
  have hle : (edits (P θ) t : ℝ) ≤ edits (P θ) s + 1 := by
    exact_mod_cast edits_lipschitz (P θ) (hammingAdj_symm h)
  nlinarith

theorem shell_private (hμ : 0 < μ univ) (hf : μ univ < ∞) (hε : 0 ≤ ε) :
    ProbPureDP (shell μ P ε) HammingAdj ε := by
  refine ⟨fun s => ⟨?_⟩, hε, ?_⟩
  · simp only [shell, smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (partition_valid μ P hμ hf hε s).1
      (partition_valid μ P hμ hf hε s).2
  intro s t h E _
  let a := ENNReal.ofReal (exp (ε / 2))
  have hs : raw μ P ε s E ≤ a * raw μ P ε t E := raw_change μ P hε h E
  have ht : raw μ P ε t univ ≤ a * raw μ P ε s univ :=
    raw_change μ P hε (hammingAdj_symm h) univ
  have he : ENNReal.ofReal (exp ε) = a * a := by
    unfold a
    rw [← ENNReal.ofReal_mul (exp_nonneg _), ← exp_add, add_halves]
  obtain ⟨s0, sf⟩ := partition_valid μ P hμ hf hε s
  obtain ⟨t0, tf⟩ := partition_valid μ P hμ hf hε t
  simp only [shell, smul_apply, smul_eq_mul, he]
  rw [ENNReal.inv_mul_le_iff s0 sf]
  calc
    _ ≤ a * raw μ P ε t E := hs
    _ = a * (raw μ P ε t univ * ((raw μ P ε t univ)⁻¹ * raw μ P ε t E)) := by
      rw [← mul_assoc (raw μ P ε t univ), ENNReal.mul_inv_cancel t0 tf, one_mul]
    _ ≤ a * ((a * raw μ P ε s univ) * ((raw μ P ε t univ)⁻¹ * raw μ P ε t E)) :=
      mul_le_mul_right (mul_le_mul_left ht _) _
    _ = _ := by ac_rfl

theorem shell_tail (hε : 0 ≤ ε) (s : Fin n → X) {G B : Set Y}
    (hg : MeasurableSet G) (hb : MeasurableSet B)
    (complete : ∀ θ ∈ G, P θ s) {k : ℕ} (sound : ∀ θ ∈ B, k ≤ edits (P θ) s) :
    shell μ P ε s B ≤ (μ G)⁻¹ * (ENNReal.ofReal (exp (-(ε / 2) * k)) * μ B) := by
  have hl : μ G ≤ raw μ P ε s G := by
    rw [raw, withDensity_apply _ hg]
    calc
      _ = ∫⁻ _ in G, (1 : ℝ≥0∞) ∂μ := by simp
      _ ≤ _ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hg] with θ hθ
        simp [weight, edits_zero (complete θ hθ)]
  have hu : raw μ P ε s B ≤ ENNReal.ofReal (exp (-(ε / 2) * k)) * μ B := by
    rw [raw, withDensity_apply _ hb]
    apply le_trans _ (show (∫⁻ _ in B, ENNReal.ofReal (exp (-(ε / 2) * k)) ∂μ) ≤ _ by simp)
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hb] with θ hθ
    exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (by exact_mod_cast sound θ hθ) (by linarith)))
  exact mul_le_mul' (ENNReal.inv_le_inv.mpr (hl.trans (measure_mono (subset_univ G)))) hu
end Shell


abbrev V (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Row (d : ℕ) := V d × ℝ
open scoped RealInnerProductSpace

def energy (s : Fin n → Row d) (v : V d) (T : Finset (Fin n)) : ℝ :=
  (∑ i ∈ T, ⟪(s i).1, v⟫ ^ 2) / n

def crossTerm (g : ℝ → ℝ) (s : Fin n → Row d) (θ v : V d) (T : Finset (Fin n)) : ℝ :=
  (∑ i ∈ T, ((s i).2 - g ⟪(s i).1, θ⟫) * ⟪(s i).1, v⟫) / n

def resilient (η : ℝ) (s : Fin n → Row d) (v : V d) : Prop :=
  ∀ T : Finset (Fin n), (T.card : ℝ) ≤ η * n → energy s v T ≤ energy s v .univ / 4

/-- Homogeneous form of the empirical tests. A positive lower eigenvalue
is witnessed by the reciprocal of a positive integer. This closed-level
description permits projection over the possible edited datasets. -/
def goodLevel (g : ℝ → ℝ) (η C σ τ slack : ℝ) (m : ℕ) (θ : V d) (s : Fin n → Row d) : Prop :=
  ∀ v, ‖v‖^2 / (m + 1 : ℝ) ≤ energy s v .univ ∧
    |crossTerm g s θ v .univ| ≤ τ * √(energy s v .univ) ∧ resilient η s v ∧
    ∀ T : Finset (Fin n), 0 < T.card → (T.card : ℝ) ≤ η * n →
    |crossTerm g s θ v T| ≤
      C * (σ * (T.card / (n : ℝ)) * log (exp 1 * n / T.card) + slack) * √(energy s v .univ)

def good (g : ℝ → ℝ) (η C σ τ slack : ℝ) (θ : V d) (s : Fin n → Row d) : Prop :=
  ∃ m, goodLevel g η C σ τ slack m θ s

def ballShell (R : ℝ) (P : V d → (Fin n → Row d) → Prop) (ε : ℝ) :=
  shell (volume.restrict (Metric.closedBall 0 R)) P ε

theorem ballShell_private {R : ℝ} (hR : 0 < R) (P : V d → (Fin n → Row d) → Prop)
    (hε : 0 ≤ ε) : ProbPureDP (ballShell R P ε) HammingAdj ε :=
  shell_private _ _ (by rw [Measure.restrict_apply_univ]; exact Metric.measure_closedBall_pos _ _ hR)
    (by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall _ _).measure_lt_top) hε

theorem regression_private {Γ κ σ : ℝ} (hΓ : 1 ≤ Γ) (hκ : 1 ≤ κ) (hσ : 0 < σ)
    (α η C : ℝ) (hε : 0 ≤ ε) :
    ProbPureDP (ballShell (n := n) (d := d) (2 * ((Γ + 1) * √κ * σ))
      (good id η C σ (α * σ / 2) (α * σ)) ε) HammingAdj ε :=
  ballShell_private (by positivity) _ hε

theorem glm_private {Γ κ : ℝ} (hΓ : 1 ≤ Γ) (hκ : 1 ≤ κ)
    (ψ : ℝ → ℝ) (η C σ τ : ℝ) (hε : 0 ≤ ε) :
    ProbPureDP (ballShell (n := n) (d := d) (2 * ((Γ + 1) * √κ))
      (good (deriv ψ) η C σ τ τ) ε) HammingAdj ε :=
  ballShell_private (by positivity) _ hε

def varianceGood (η : ℝ) (s : ℝ) (x : Fin n → ℝ × ℝ) : Prop :=
  let v := (∑ i, (x i).1 ^ 2) / (n : ℝ)
  s / 4 ≤ v ∧ v ≤ 4 * s ∧ ∀ T : Finset (Fin n), (T.card : ℝ) ≤ η * n →
    (∑ i ∈ T, (x i).1 ^ 2) / (n : ℝ) ≤ v / 4

def gridScore (J : ℕ) (η : ℝ) (x : Fin n → ℝ × ℝ) (j : Fin (J+1)) : ℝ :=
  -(edits (varianceGood η ((2 : ℝ)⁻¹ ^ j.val)) x : ℝ)

theorem localization_private (J : ℕ) (η : ℝ) (hε : 0 ≤ ε) :
    ProbPureDP (fun x : Fin n → ℝ × ℝ => (expMechPMF (gridScore J η) 1 ε x).toMeasure)
      HammingAdj ε := by
  refine ⟨fun _ => inferInstance, hε, expMechPMF_pureDP one_pos hε ?_⟩
  intro s t h j
  unfold gridScore
  have ha := edits_lipschitz (varianceGood η ((2 : ℝ)⁻¹ ^ j.val)) h
  have hb := edits_lipschitz (varianceGood η ((2 : ℝ)⁻¹ ^ j.val)) (hammingAdj_symm h)
  rw [abs_le]
  have cast (a b : ℕ) (h : a ≤ b + 1) : (a : ℝ) ≤ b + 1 := by exact_mod_cast h
  constructor <;> linarith [cast _ _ ha, cast _ _ hb]

def close (η σ : ℝ) (a b : V d) (s : Fin n → Row d) : Prop :=
  energy s (b - a) .univ ≤ σ ^ 2 ∧ resilient η s (b - a)

section Scalar
variable [MeasurableSpace X] {δ : ℝ} {M : (Fin n → X) → Measure ℝ}

/-- Prediction error at most σ/4 at variance 4⁻ʲ and signal σ·2ʲ, in units σ = 1. -/
def interval (j : ℕ) := Icc ((3/4 : ℝ) * 2^j) ((5/4 : ℝ) * 2^j)

theorem separated {i j : ℕ} (h : i < j) : Disjoint (interval i) (interval j) := by
  have hp : (2 : ℝ) ^ (i+1) ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) h
  rw [pow_succ] at hp
  rw [Set.disjoint_left]
  intro x hx hy
  linarith [hx.2, hy.1, show (0 : ℝ) < 2 ^ i by positivity]

theorem scale_packing (h : ProbApproxDP M HammingAdj ε δ)
    (x₀ : Fin n → X) (J : ℕ) (ρ : Fin J → Measure (Fin n → X))
    [∀ j, IsProbabilityMeasure (ρ j)]
    (acc : ∀ j, ENNReal.ofReal (3/4) ≤ ∫⁻ s, M s (interval j.val) ∂ρ j) :
    (J : ℝ) * (3/4 - (∑ i ∈ Finset.range n, exp (i * ε)) * δ) ≤ exp (n * ε) := by
  have := h.1 x₀
  let E := fun j : Fin J => interval j.val
  have hdis : Pairwise (Function.onFun Disjoint E) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact separated hlt
    · exact (separated hlt).symm
  have sum_le : ∑ j, (M x₀).real (E j) ≤ 1 := by
    rw [← measureReal_iUnion_fintype hdis (fun _ => measurableSet_Icc)]
    exact measureReal_le_one
  let D := (∑ i ∈ Finset.range n, exp (i * ε)) * δ
  have hd : 0 ≤ D := mul_nonneg (Finset.sum_nonneg fun _ _ => exp_nonneg _) h.2.2.1
  have hpoint (j : Fin J) : 3/4 - D ≤ exp (n * ε) * (M x₀).real (E j) := by
    have hu := (acc j).trans (h.2.2.2.event_lower_bound_avg h.2.2.1 (ρ j) x₀ measurableSet_Icc)
    change _ ≤ _ * M x₀ (E j) + ENNReal.ofReal D at hu
    have hr := ENNReal.toReal_mono (by finiteness) hu
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal hd,
      ENNReal.toReal_ofReal (exp_nonneg _)] at hr
    exact sub_le_iff_le_add.mpr hr
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hpoint j)
  rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] at hs
  exact hs.trans (by simpa using mul_le_mul_of_nonneg_left sum_le (exp_nonneg (n * ε)))

theorem scalar_lower (h : ProbPureDP M HammingAdj ε) (hε : 0 < ε)
    (x₀ : Fin n → X) (J : ℕ) (ρ : Fin (J+1) → Measure (Fin n → X))
    [∀ j, IsProbabilityMeasure (ρ j)]
    (acc : ∀ j, ENNReal.ofReal (3/4) ≤ ∫⁻ s, M s (interval j.val) ∂ρ j) :
    log (((J : ℝ) + 1) * (3/4)) / ε ≤ n := by
  rw [div_le_iff₀ hε, log_le_iff_le_exp (by positivity)]
  simpa using scale_packing (h.toProbApproxDP (δ := 0) le_rfl) x₀ (J+1) ρ acc

theorem unbounded_scale_lower (h : ProbApproxDP M HammingAdj ε δ)
    (hε : 0 < ε) (hδ : 0 < δ) (x₀ : Fin n → X) (ρ : ℕ → Measure (Fin n → X))
    [∀ j, IsProbabilityMeasure (ρ j)]
    (acc : ∀ j, ENNReal.ofReal (3/4) ≤ ∫⁻ s, M s (interval j) ∂ρ j) :
    log (1 + 3 * ε / (4 * δ)) / ε ≤ n := by
  have hd : 3/4 ≤ (∑ i ∈ Finset.range n, exp (i * ε)) * δ := by
    by_contra! hlt
    obtain ⟨J, hJ⟩ := exists_nat_gt (exp (n * ε) / (3/4 - (∑ i ∈ Finset.range n, exp (i * ε)) * δ))
    exact (not_lt_of_ge (scale_packing h x₀ J (fun j => ρ j.val) (fun j => acc j.val)))
      ((div_lt_iff₀ (sub_pos.mpr hlt)).mp hJ)
  rw [group_privacy_delta_closed_form hε.ne', div_mul_eq_mul_div,
    le_div_iff₀ (by linarith [add_one_le_exp ε] : 0 < exp ε - 1)] at hd
  rw [div_le_iff₀ hε, log_le_iff_le_exp (by positivity), add_comm, ← le_sub_iff_add_le,
    div_le_iff₀ (by positivity)]
  nlinarith [add_one_le_exp ε]
end Scalar


section Volume
variable [MeasurableSpace X] [MeasurableSpace Y]

/-- Integrate all centers against Lebesgue measure instead of extracting a finite packing. -/
theorem volume_lower {M : (Fin n → X) → Measure Y} (h : ProbPureDP M HammingAdj ε)
    (x₀ : Fin n → X) (f : Y → V d) (hf : Measurable f) {r : ℝ} (hr : 0 < r)
    (ρ : V d → Measure (Fin n → X)) [∀ u, IsProbabilityMeasure (ρ u)]
    (acc : ∀ u ∈ Metric.closedBall (0 : V d) 1,
      ENNReal.ofReal (3/4) ≤ ∫⁻ s, M s (f ⁻¹' Metric.closedBall u r) ∂ρ u) :
    3/4 ≤ exp (n * ε) * r ^ d := by
  have := h.1 x₀
  let B := Metric.closedBall (0 : V d) 1
  let μ : Measure (V d) := volume.restrict B
  let S : Set (V d × Y) := {p | dist (f p.2) p.1 ≤ r}
  have hm : MeasurableSet S :=
    measurableSet_le ((hf.comp measurable_snd).dist measurable_fst) measurable_const
  have hB : 0 < volume B := Metric.measure_closedBall_pos _ _ one_pos
  have fin : volume B ≠ ∞ := (isCompact_closedBall _ _).measure_lt_top.ne
  have : IsFiniteMeasure μ := ⟨by rw [show μ = _ from rfl, Measure.restrict_apply_univ]; exact fin.lt_top⟩
  let a := ENNReal.ofReal (exp (n * ε))
  have hl : ENNReal.ofReal (3/4) * volume B ≤ a * μ.prod (M x₀) S := by
    rw [Measure.prod_apply hm, ← lintegral_const_mul' _ _ (show a ≠ ∞ from ENNReal.ofReal_ne_top)]
    have he : μ univ = volume B := Measure.restrict_apply_univ B
    rw [← he, ← lintegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) (show MeasurableSet B from measurableSet_closedBall)]
      with u hu
    exact (acc u hu).trans (h.2.2.event_lower_bound_avg (ρ u) x₀ (hf measurableSet_closedBall))
  have hu : μ.prod (M x₀) S ≤ ENNReal.ofReal (r ^ d) * volume B := by
    rw [Measure.prod_apply_symm hm]
    calc
      _ ≤ ∫⁻ _ : Y, ENNReal.ofReal (r ^ d) * volume B ∂M x₀ := by
        apply lintegral_mono
        intro y
        have he : (fun x => (x,y)) ⁻¹' S = Metric.closedBall (f y) r := by
          ext x
          simp [S, Metric.mem_closedBall, dist_comm]
        dsimp only
        rw [he]
        apply (Measure.restrict_le_self (μ := volume) (s := B) _).trans
        simp [Measure.addHaar_closedBall' volume (f y) hr.le, B, V]
      _ = _ := by simp
  have hw := hl.trans (mul_le_mul_right hu a)
  rw [← mul_assoc, ENNReal.mul_le_mul_iff_left hB.ne' fin] at hw
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ exp (n * ε) * r ^ d),
    ENNReal.ofReal_mul (exp_nonneg _)]
  exact hw

/-- A shear family of covariance forms in dimension d+1, κ = 4R². -/
def shear (R : ℝ) (u : V d) (a : ℝ) (b : V d) := (a / R)^2 + ‖b - a • u‖^2 / 4

theorem shear_bounds {R : ℝ} (hR : 2 ≤ R) {u : V d} (hu : ‖u‖ ≤ 1) (a : ℝ) (b : V d) :
    (a^2 + ‖b‖^2) / (4 * R^2) ≤ shear R u a b ∧ shear R u a b ≤ a^2 + ‖b‖^2 := by
  have hp : 0 < R := by linarith
  have hn : ‖a • u‖ ≤ |a| := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) hu
  have hn2 : ‖a • u‖ ^ 2 ≤ a ^ 2 := by simpa using pow_le_pow_left₀ (norm_nonneg _) hn 2
  have hsq (x y : V d) : ‖x - y‖^2 ≤ 2 * ‖x‖^2 + 2 * ‖y‖^2 := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x y) 2, sq_nonneg (‖x‖ - ‖y‖)]
  have hb := hsq (b - a • u) (-(a • u))
  rw [norm_neg, sub_neg_eq_add, sub_add_cancel] at hb
  have h4 : 4 ≤ R^2 := by nlinarith
  unfold shear
  rw [div_pow]
  constructor
  · field_simp
    nlinarith [mul_le_mul_of_nonneg_right h4 (sq_nonneg ‖b - a • u‖)]
  · have ha : a^2 / R^2 ≤ a^2 / 4 := div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) h4
    nlinarith [hsq b (a • u), sq_nonneg a, sq_nonneg ‖b‖]

theorem shear_snr (Γ : ℝ) {R : ℝ} (hR : 0 < R) (u : V d) :
    shear R u (Γ * R) ((Γ * R) • u) = Γ ^ 2 := by
  simp [shear, hR.ne']

theorem angular_error {Γ R α : ℝ} (hΓ : 0 < Γ) (hR : 0 < R)
    (hα : 0 < α) (ha : α ≤ Γ / 4) {u : V d} {a : ℝ} {b : V d}
    (h : shear R u (a - Γ * R) (b - (Γ * R) • u) ≤ α ^ 2) :
    dist (a⁻¹ • b) u ≤ 4 * α / (Γ * R) := by
  unfold shear at h
  rw [sub_smul, sub_sub_sub_cancel_right] at h
  have ht : -α ≤ (a - Γ * R) / R := by nlinarith [sq_nonneg ‖b - a • u‖]
  have hw : ‖b - a • u‖ ≤ 2 * α := by nlinarith [sq_nonneg ((a - Γ * R) / R)]
  have hl : Γ * R ≤ 2 * a := by
    nlinarith [(le_div_iff₀ hR).mp ht, mul_le_mul_of_nonneg_right ha hR.le]
  have hp : 0 < a := by nlinarith
  rw [dist_eq_norm, show a⁻¹ • b - u = a⁻¹ • (b - a • u) by
    rw [smul_sub, inv_smul_smul₀ hp.ne'], norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
    ← div_eq_inv_mul, div_le_div_iff₀ hp (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hw (mul_pos hΓ hR).le]

theorem multidimensional_lower {M : (Fin n → X) → Measure (ℝ × V d)}
    (h : ProbPureDP M HammingAdj ε) (x₀ : Fin n → X) {Γ R α : ℝ} (hΓ : 0 < Γ) (hR : 0 < R)
    (hα : 0 < α) (ha : α ≤ Γ / 4)
    (ρ : V d → Measure (Fin n → X)) [∀ u, IsProbabilityMeasure (ρ u)]
    (acc : ∀ u ∈ Metric.closedBall (0 : V d) 1,
      ENNReal.ofReal (3/4) ≤ ∫⁻ s, M s {p | shear R u (p.1 - Γ * R)
        (p.2 - (Γ * R) • u) ≤ α ^ 2} ∂ρ u) :
    log (3/4) + d * log (Γ * R / (4 * α)) ≤ n * ε := by
  have hv := volume_lower h x₀ (fun p => p.1⁻¹ • p.2) (by fun_prop)
    (show 0 < 4 * α / (Γ * R) by positivity) ρ (fun u hu =>
      (acc u hu).trans (lintegral_mono fun _ => measure_mono fun _ hp => angular_error hΓ hR hα ha hp))
  have hw := Real.log_le_log (by norm_num) hv
  rw [log_mul (by positivity) (by positivity), log_exp, log_pow,
    log_div (x := 4 * α) (by positivity) (by positivity)] at hw
  rw [log_div (by positivity) (by positivity) (x := Γ * R)]
  linarith
end Volume

section GLM

/-- Apply the local derivative bound on a clipped segment and monotonicity on the remainder. -/
theorem global_coercivity {g : ℝ → ℝ} (hg : Monotone g) (hd : Differentiable ℝ g)
    {B μ t : ℝ} (ht : |t| ≤ B) (hμ : 0 ≤ μ)
    (curv : ∀ x, |x| ≤ B + 1 → μ ≤ deriv g x) (s : ℝ) :
    μ * min (s ^ 2) |s| ≤ (g (t + s) - g t) * s := by
  have seg := (convex_Icc (-(B+1)) (B+1)).mul_sub_le_image_sub_of_le_deriv
    hd.continuous.continuousOn hd.differentiableOn
    (C := μ) (fun x hx => curv x (abs_le.mpr (interior_subset hx)))
  rw [abs_le] at ht
  rcases le_total 0 s with hp | hn
  · rw [abs_of_nonneg hp]
    rcases le_total s 1 with hs | hs
    · have h := seg t (by constructor <;> linarith) (t+s)
        (by constructor <;> linarith) (by linarith)
      exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hμ).trans
        (by nlinarith [mul_le_mul_of_nonneg_right h hp])
    · have h := seg t (by constructor <;> linarith) (t+1)
        (by constructor <;> linarith) (by linarith)
      exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hμ).trans
        (mul_le_mul_of_nonneg_right (by linarith [hg (show t+1 ≤ t+s by linarith)]) hp)
  · rw [abs_of_nonpos hn]
    rcases le_total (-1) s with hs | hs
    · have h := seg (t+s) (by constructor <;> linarith) t
        (by constructor <;> linarith) (by linarith)
      exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hμ).trans
        (by nlinarith [mul_le_mul_of_nonpos_right h hn])
    · have h := seg (t-1) (by constructor <;> linarith) t
        (by constructor <;> linarith) (by linarith)
      have h' : g (t+s) - g t ≤ -μ := by linarith [hg (show t+s ≤ t-1 by linarith)]
      exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hμ).trans
        (by nlinarith [mul_le_mul_of_nonpos_right h' hn])

theorem exp_moment_envelope {K : ℝ} (hK : 0 < K) (z : ℝ) :
    z^2 ≤ 1/2 + (1/8) * exp (z^2 / K^2) +
      (if 1/2 ≤ z^2 then 16 * K^4 else 0) := by
  split
  · have h : z^2 / K^2 / 2 ≤ exp (z^2 / K^2 / 2) := by
      linarith [add_one_le_exp (z^2 / K^2 / 2)]
    have h2 := pow_le_pow_left₀ (by positivity) h 2
    rw [sq (exp _), ← exp_add, add_halves] at h2
    have hh : z^2 ≤ 1/8 * (z^2 / K^2 / 2)^2 + 16 * K^4 := by
      field_simp
      nlinarith [sq_nonneg (z^2 - 16 * K^4), show 0 ≤ K^8 by positivity]
    linarith
  · linarith [exp_pos (z^2 / K^2)]

variable [MeasurableSpace Y]
theorem anti_concentration (ν : Measure Y) [IsProbabilityMeasure ν] {K : ℝ} (hK : 0 < K)
    (z : Y → ℝ) (hz : Measurable z)
    (iso : ∫ y, z y ^ 2 ∂ν = 1)
    (hint : Integrable (fun y => exp (z y ^ 2 / K ^ 2)) ν)
    (subg : ∫ y, exp (z y ^ 2 / K ^ 2) ∂ν ≤ 2)
    (bad : Set Y) (ht : ν.real bad ≤ 1 / (256 * K^4)) :
    3 / (256 * K^4) ≤ ν.real ({y | (1:ℝ)/2 ≤ z y ^ 2} \ bad) := by
  let A := {y | (1:ℝ)/2 ≤ z y ^ 2}
  have hm : MeasurableSet A := measurableSet_le measurable_const (hz.pow_const 2)
  have hi : Integrable (fun y => z y ^ 2) ν := by
    by_contra h
    rw [integral_undef h] at iso
    norm_num at iso
  have he := integral_mono hi (((integrable_const ((1:ℝ)/2)).add
    (hint.const_mul (1/8))).add ((integrable_const (16 * K^4)).indicator hm))
    (show (fun y => z y ^ 2) ≤ _ from fun y => by
      simpa [Set.indicator, A] using exp_moment_envelope hK (z y))
  simp only [iso] at he
  rw [integral_add' ((integrable_const ((1:ℝ)/2)).add (hint.const_mul (1/8)))
    ((integrable_const (16 * K^4)).indicator hm),
    integral_add' (integrable_const ((1:ℝ)/2)) (hint.const_mul (1/8)), integral_const,
    integral_const_mul, integral_indicator_const _ hm, probReal_univ, one_smul, smul_eq_mul] at he
  have hp : 0 < 256 * K^4 := by positivity
  have hsub : ν.real A ≤ ν.real (A \ bad) + ν.real bad :=
    (measureReal_mono (show A ⊆ (A \ bad) ∪ bad by grind)).trans (measureReal_union_le _ _)
  rw [div_le_iff₀ hp]
  rw [le_div_iff₀ hp] at ht
  nlinarith [mul_le_mul_of_nonneg_right hsub hp.le]

theorem logistic_scale_counterexample (y : ℝ) (hy : y = 0 ∨ y = 1) :
    2 < exp ((y - 1/2)^2 / (1/2)^2) := by
  rcases hy with rfl | rfl <;> norm_num <;> linarith [Real.exp_one_gt_d9]
end GLM

section Split
variable {m : ℕ} {Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]

theorem one_edit {s t : Fin n → X} :
    HammingAdj s t ↔ ∀ i j, s i ≠ t i → s j ≠ t j → i = j := by
  simp [HammingAdj, HammingDist, hammingDist, Finset.card_le_one]
  grind

/-- Adaptive parallel composition, with the original replacement adjacency on the concatenation. -/
theorem split_private (A : (Fin n → X) → Measure Y) (B : Y → (Fin m → X) → Measure Z)
    (hA : ProbPureDP A HammingAdj ε) (hB : ∀ y, ProbPureDP (B y) HammingAdj ε)
    (hm : ∀ s, Measurable (fun y => B y s)) :
    ProbPureDP (fun s : Fin (n+m) → X =>
      (A (fun i => s (Fin.castAdd m i))).bind (fun y => B y (fun i => s (Fin.natAdd n i))))
      HammingAdj ε := by
  have hp := hA.1
  have hq : ∀ y x, IsProbabilityMeasure (B y x) := fun y => (hB y).1
  refine ⟨fun s => ⟨?_⟩, hA.2.1, ?_⟩
  · rw [Measure.bind_apply MeasurableSet.univ (hm _).aemeasurable]
    simp
  intro s t h E he
  dsimp only
  rw [one_edit] at h
  by_cases ha : (fun i : Fin n => s (Fin.castAdd m i)) = fun i => t (Fin.castAdd m i)
  · have hb : HammingAdj (fun i : Fin m => s (Fin.natAdd n i)) (fun i => t (Fin.natAdd n i)) := by
      rw [one_edit]
      intro i j hi hj
      have := congrArg Fin.val (h _ _ hi hj)
      change n + i.val = n + j.val at this
      omega
    rw [ha, Measure.bind_apply he (hm _).aemeasurable, Measure.bind_apply he (hm _).aemeasurable,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun y => (hB y).2.2 _ _ hb E he
  · have hb : (fun i : Fin m => s (Fin.natAdd n i)) = fun i => t (Fin.natAdd n i) := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
      funext j
      by_contra hj
      have := congrArg Fin.val (h _ _ hi hj)
      change i.val = n + j.val at this
      omega
    have hl : HammingAdj (fun i : Fin n => s (Fin.castAdd m i)) (fun i => t (Fin.castAdd m i)) := by
      rw [one_edit]
      intro i j hi hj
      have := congrArg Fin.val (h _ _ hi hj)
      change i.val = j.val at this
      omega
    rw [hb]
    exact (hA.2.2.postprocess_bind (hm _)) _ _ hl E he

theorem rowwise_private {W : Type*} [DecidableEq W] (f : X → W)
    {A : (Fin n → W) → Measure Y} (h : ProbPureDP A HammingAdj ε) :
    ProbPureDP (fun s : Fin n → X => A (fun i => f (s i))) HammingAdj ε :=
  ⟨fun _ => h.1 _, h.2.1, fun _ _ hst => h.2.2 _ _ ((hammingDist_comp_le_hammingDist
    (fun _ => f)).trans hst)⟩
end Split

def embedScalar (r : ℝ × ℝ) : Row 1 := (WithLp.toLp 2 (fun _ => r.1), r.2)

def localized (J : ℕ) (Γ σ η α C ε : ℝ) (j : Fin (J+1)) (s : Fin n → ℝ × ℝ) :=
  ballShell (8 * (Γ + 1) * σ / √((2 : ℝ)⁻¹ ^ j.val))
    (good id η C σ (α * σ / 2) (α * σ)) ε (fun i => embedScalar (s i))

theorem two_stage_private {m : ℕ} (J : ℕ) {Γ σ : ℝ} (hΓ : 1 ≤ Γ) (hσ : 0 < σ)
    (η α C : ℝ) (hε : 0 ≤ ε) :
    ProbPureDP (fun s : Fin (n+m) → ℝ × ℝ =>
      (expMechPMF (gridScore J η) 1 ε (fun i : Fin n => s (Fin.castAdd m i))).toMeasure.bind
        (fun j => localized J Γ σ η α C ε j (fun i : Fin m => s (Fin.natAdd n i)))) HammingAdj ε := by
  apply split_private (fun s : Fin n → ℝ × ℝ => (expMechPMF (gridScore J η) 1 ε s).toMeasure)
    (localized (n := m) J Γ σ η α C ε) (localization_private J η hε)
  · intro j
    unfold localized
    exact rowwise_private embedScalar (ballShell_private (by positivity) _ hε)
  · exact fun _ => measurable_of_countable _


section Spectrum

/-- Inverse square-root eigenvalues are ordered largest first. The proof only needs
the pointwise envelope, so monotonicity of the input is unnecessary. -/
theorem spectral_trace (a : ℕ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i < d, (i + 1 : ℝ) * a i ≤ M) :
    ∑ i ∈ Finset.range d, a i ≤ M * (1 + log d) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log d) hM)
  simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_add, Rat.cast_one, Rat.cast_natCast, Nat.cast_add, Nat.cast_one,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  exact h i (Finset.mem_range.mp hi)

variable {L : ℕ}

def blockMass (k : Fin L → ℕ) (j : Fin L) : ℝ := k j * (2 : ℝ)⁻¹ ^ j.val

def budget (k : Fin L → ℕ) (ε : ℝ) (j : Fin L) :=
  ε / 2 * blockMass k j / (∑ i, blockMass k i)

theorem budget_nonneg (k : Fin L → ℕ) (hε : 0 ≤ ε) (j : Fin L) : 0 ≤ budget k ε j := by
  unfold budget blockMass
  positivity

theorem budget_sum (k : Fin L → ℕ) (hε : 0 ≤ ε) : (∑ j, budget k ε j) ≤ ε / 2 := by
  unfold budget
  rw [← Finset.sum_div, ← Finset.mul_sum]
  by_cases h : ∑ i, blockMass k i = 0
  · rw [h, mul_zero, zero_div]
    positivity
  · rw [mul_div_cancel_right₀ _ h]

/-- Row transformation on the refinement split for a fixed first-stage estimate. -/
def residualRow {k : ℕ} (a : Fin d → ℝ) (θ : V d) (idx : Fin k → Fin d) (x : Row d) :
    Row k := (WithLp.toLp 2 (fun i => a (idx i) * x.1 (idx i)), x.2 - ⟪x.1, θ⟫)

def refinement {k : ℕ} (a : Fin d → ℝ) (θ : V d) (idx : Fin k → Fin d)
    (ε η C σ α threshold : ℝ) (s : Fin n → Row d) : Measure (V k) :=
  if k = 0 ∨ (n : ℝ) < threshold * (k + k / ε) ∨ 1/8 ≤ α then Measure.dirac 0
  else ballShell (4 * σ) (good id η C σ (α * σ / 2) (α * σ)) ε
    (fun i => residualRow a θ idx (s i))

theorem refinement_private {k : ℕ} (a : Fin d → ℝ) (θ : V d) (idx : Fin k → Fin d)
    (hε : 0 ≤ ε) (η C : ℝ) {σ : ℝ} (hσ : 0 < σ) (α threshold : ℝ) :
    ProbPureDP (refinement (n := n) a θ idx ε η C σ α threshold) HammingAdj ε := by
  unfold refinement
  split
  · refine ⟨fun _ => inferInstance, hε, fun _ _ _ _ _ => ?_⟩
    exact le_mul_of_one_le_left' (by simpa using hε)
  · exact rowwise_private _ (ballShell_private (by positivity) _ hε)

theorem dyadic_private (k : Fin L → ℕ) (a : Fin d → ℝ) (θ : V d)
    (idx : ∀ j, Fin (k j) → Fin d) (hε : 0 ≤ ε) (η C : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (α : Fin L → ℝ) (threshold : ℝ) :
    ProbPureDP (fun s : Fin n → Row d => Measure.pi (fun j =>
      refinement a θ (idx j) (budget k ε j) η C σ (α j) threshold s)) HammingAdj (ε / 2) := by
  let M := fun j => refinement (n := n) a θ (idx j) (budget k ε j) η C σ (α j) threshold
  have hp (j : Fin L) : ProbPureDP (M j) HammingAdj (budget k ε j) :=
    refinement_private a θ (idx j) (budget_nonneg k hε j) η C hσ (α j) threshold
  have hi : ∀ j s, IsProbabilityMeasure (M j s) := fun j => (hp j).1
  change ProbPureDP (fun s => Measure.pi (fun j => M j s)) HammingAdj (ε / 2)
  exact ⟨fun _ => inferInstance, by positivity,
    (PureDP.pi_comp (M := M) (ε := budget k ε) (fun j => (hp j).2.2)).mono (budget_sum k hε)⟩

theorem dyadic_cost (k : Fin L → ℕ) (hε : 0 < ε) (j : Fin L) (hj : 0 < k j) :
    blockMass k j / budget k ε j = 2 * (∑ i, blockMass k i) / ε := by
  have hp : 0 < blockMass k j := by unfold blockMass; positivity
  have hs : 0 < ∑ i, blockMass k i :=
    hp.trans_le (Finset.single_le_sum (f := blockMass k)
      (fun i _ => by unfold blockMass; positivity) (Finset.mem_univ _))
  unfold budget
  field_simp
end Spectrum


section Excess
def excess (ψ : ℝ → ℝ) (t s : ℝ) := ψ (t + s) - ψ t - deriv ψ t * s

theorem excess_lower {ψ : ℝ → ℝ} (hd : Differentiable ℝ ψ)
    (hg : Monotone (deriv ψ)) (hd' : Differentiable ℝ (deriv ψ))
    {B μ t : ℝ} (ht : |t| ≤ B) (hμ : 0 ≤ μ)
    (curv : ∀ x, |x| ≤ B + 1 → μ ≤ deriv (deriv ψ) x) (s : ℝ) :
    μ / 2 * min (s ^ 2) |s| ≤ excess ψ t s := by
  let c := μ / 2 * min (s ^ 2) |s|
  let F := fun r => ψ (t + r * s) - ψ t - deriv ψ t * (r * s) - c * r ^ 2
  have der (r : ℝ) : HasDerivAt F
      ((deriv ψ (t+r*s) - deriv ψ t) * s - 2*c*r) r := by
    have hl := (hasDerivAt_id' r).mul_const s
    have hu := ((hd (t+r*s)).hasDerivAt.comp r (hl.const_add t)).sub_const (ψ t)
    convert (hu.sub (hl.const_mul (deriv ψ t))).sub
      (((hasDerivAt_id' r).pow 2).const_mul c) using 1
    · rfl
    · norm_num
      ring
  have hdf : Differentiable ℝ F := fun r => (der r).differentiableAt
  have hnon : ∀ r ∈ interior (Icc (0:ℝ) 1), 0 ≤ deriv F r := by
    intro r hr
    rw [interior_Icc] at hr
    obtain ⟨hr, hr1⟩ := hr
    rw [(der r).deriv]
    apply nonneg_of_mul_nonneg_right _ hr
    have h := global_coercivity hg hd' ht hμ curv (r*s)
    rw [abs_mul, abs_of_pos hr] at h
    have hh : r^2 * min (s^2) |s| ≤ min ((r*s)^2) (r * |s|) := by
      rw [mul_pow]
      exact le_min (mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg _))
        ((mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _)))
    unfold c
    nlinarith only [h, mul_le_mul_of_nonneg_left hh hμ]
  have h := (convex_Icc 0 1).mul_sub_le_image_sub_of_le_deriv hdf.continuous.continuousOn
    hdf.differentiableOn hnon 0 (by simp) 1 (by simp) zero_le_one
  simpa [F, c, excess, sub_nonneg] using h

theorem logistic_coercivity {B t : ℝ} (ht : |t| ≤ B) (s : ℝ) :
    sigmoid (-(B+1)) ^ 2 * min (s^2) |s| ≤ (sigmoid (t+s) - sigmoid t) * s := by
  apply global_coercivity sigmoid_monotone differentiable_sigmoid ht (sq_nonneg _)
  intro x hx
  rw [deriv_sigmoid]
  dsimp only
  rw [← sigmoid_neg, sq]
  rw [abs_le] at hx
  exact mul_le_mul (sigmoid_le hx.1) (sigmoid_le (by linarith)) (sigmoid_nonneg _)
    (sigmoid_nonneg _)

theorem population_excess [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    {ψ : ℝ → ℝ} (hd : Differentiable ℝ ψ) (hg : Monotone (deriv ψ))
    (hd' : Differentiable ℝ (deriv ψ)) {B μ K r : ℝ} (hμ : 0 ≤ μ) (hr : 0 ≤ r)
    (curv : ∀ x, |x| ≤ B + 1 → μ ≤ deriv (deriv ψ) x)
    (z t : Y → ℝ) (hz : Measurable z) (ht : Measurable t) (hK : 0 < K)
    (iso : ∫ y, z y ^ 2 ∂ν = 1)
    (hint : Integrable (fun y => exp (z y ^ 2 / K ^ 2)) ν)
    (subg : ∫ y, exp (z y ^ 2 / K ^ 2) ∂ν ≤ 2)
    (tail : ν.real {y | B < |t y|} ≤ 1 / (256 * K^4))
    (hi : Integrable (fun y => excess ψ (t y) (r * z y)) ν) :
    μ / (512 * K^4) * min (r^2) r ≤ ∫ y, excess ψ (t y) (r * z y) ∂ν := by
  let A := {y | (1:ℝ)/2 ≤ z y ^ 2} \ {y | B < |t y|}
  have hm : MeasurableSet A := (measurableSet_le measurable_const (hz.pow_const 2)).diff
    (measurableSet_lt measurable_const (continuous_abs.measurable.comp ht))
  let c := μ / 4 * min (r^2) r
  have hc : 0 ≤ c := by unfold c; positivity
  have hprob := anti_concentration ν hK z hz iso hint subg _ tail
  calc
    _ ≤ 3 / (256 * K^4) * c := by
      have hmin : 0 ≤ min (r^2) r := le_min (sq_nonneg _) hr
      unfold c
      field_simp
      nlinarith
    _ ≤ ν.real A * c := mul_le_mul_of_nonneg_right hprob hc
    _ = ∫ y, A.indicator (fun _ => c) y ∂ν := (integral_indicator_const c hm).symm
    _ ≤ _ := by
      apply integral_mono ((integrable_const c).indicator hm) hi
      intro y
      by_cases hy : y ∈ A
      · rw [indicator_of_mem hy]
        have h1 : 1/2 ≤ z y ^ 2 := hy.1
        have h2 : |t y| ≤ B := le_of_not_gt hy.2
        have h3 : 1/2 ≤ |z y| := by nlinarith [sq_abs (z y), abs_nonneg (z y)]
        apply le_trans _ (excess_lower hd hg hd' h2 hμ curv (r * z y))
        have hm' : min (r^2) r / 2 ≤ min ((r * z y)^2) |r * z y| := by
          rw [mul_pow, abs_mul, abs_of_nonneg hr]
          exact le_min (by nlinarith [min_le_left (r^2) r,
            mul_le_mul_of_nonneg_left h1 (sq_nonneg r)]) (by nlinarith [min_le_right (r^2) r])
        unfold c
        nlinarith only [mul_le_mul_of_nonneg_left hm' hμ]
      · rw [indicator_of_notMem hy]
        have hn : ∀ x : ℝ, |x| ≤ |t y| + 1 → 0 ≤ deriv (deriv ψ) x :=
          fun x _ => hg.deriv_nonneg
        simpa using excess_lower hd hg hd' (le_refl |t y|) le_rfl hn (r * z y)
end Excess

section LaplaceGate
/-- CDF of the unit-scale Laplace distribution. -/
def lapCDF (x : ℝ) := if x ≤ 0 then exp x / 2 else 1 - exp (-x) / 2

theorem lapCDF_pos (x : ℝ) : 0 < lapCDF x := by
  unfold lapCDF
  split
  · positivity
  · linarith [exp_le_one_iff.mpr (show -x ≤ 0 by linarith)]

theorem lapCDF_symm (x : ℝ) : lapCDF x + lapCDF (-x) = 1 := by
  unfold lapCDF
  simp only [neg_neg]
  split_ifs
  · have : x = 0 := by linarith
    norm_num [this]
  · ring
  · ring
  · linarith

theorem lapCDF_mono : Monotone lapCDF := by
  intro x y h
  unfold lapCDF
  split_ifs with hx hy
  · linarith [exp_le_exp.mpr h]
  · linarith [exp_le_one_iff.mpr hx, exp_le_one_iff.mpr (show -y ≤ 0 by linarith)]
  · linarith
  · linarith [exp_le_exp.mpr (neg_le_neg h)]

theorem lapCDF_shift {x y : ℝ} (hε : 0 ≤ ε) (h : x - y ≤ ε) :
    lapCDF x ≤ exp ε * lapCDF y := by
  rcases le_total x y with hxy | hyx
  · exact (lapCDF_mono hxy).trans
      (le_mul_of_one_le_left (lapCDF_pos y).le (one_le_exp_iff.mpr hε))
  have aux (z : ℝ) : lapCDF z * exp (-z) =
      1/2 - (1 - min 1 (exp (-z)))^2 / 2 := by
    unfold lapCDF
    split
    next hz =>
      rw [min_eq_left (one_le_exp_iff.mpr (neg_nonneg.mpr hz))]
      have he : exp z * exp (-z) = 1 := by rw [← exp_add]; simp
      linarith
    next hz =>
      rw [min_eq_right (exp_le_one_iff.mpr (by linarith))]
      ring
  have ha : lapCDF x * exp (-x) ≤ lapCDF y * exp (-y) := by
    rw [aux, aux]
    have hn : min 1 (exp (-x)) ≤ min 1 (exp (-y)) :=
      min_le_min le_rfl (exp_le_exp.mpr (neg_le_neg hyx))
    nlinarith [min_le_left (1:ℝ) (exp (-y))]
  apply le_trans _ (mul_le_mul_of_nonneg_right (exp_le_exp.mpr h) (lapCDF_pos y).le)
  apply le_of_mul_le_mul_right _ (exp_pos (-x))
  rw [mul_right_comm, ← exp_add, show x - y + -x = -y by ring, mul_comm (exp (-y))]
  exact ha

def margin (η σ ε : ℝ) (a b : V d) (s : Fin n → Row d) :=
  ε * (η * n / 2 - edits (close η σ a b) s)

def lapGate (η σ ε : ℝ) (a b : V d) (s : Fin n → Row d) : Measure (V d) :=
  ENNReal.ofReal (lapCDF (margin η σ ε a b s)) • Measure.dirac b +
  ENNReal.ofReal (lapCDF (-margin η σ ε a b s)) • Measure.dirac a

theorem lapGate_private (η σ : ℝ) (a b : V d) (hε : 0 ≤ ε) :
    ProbPureDP (lapGate (n := n) η σ ε a b) HammingAdj ε := by
  refine ⟨fun s => ⟨?_⟩, hε, ?_⟩
  · simp only [lapGate, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (lapCDF_pos _).le (lapCDF_pos _).le, lapCDF_symm, ENNReal.ofReal_one]
  intro s t h E _
  have bound {x y : Fin n → Row d} (hxy : HammingAdj x y) :
      margin η σ ε a b x - margin η σ ε a b y ≤ ε := by
    have hu : (edits (close η σ a b) y : ℝ) ≤ edits (close η σ a b) x + 1 := by
      exact_mod_cast edits_lipschitz (close η σ a b) (hammingAdj_symm hxy)
    unfold margin
    nlinarith
  have comp (x y : ℝ) (hx : x - y ≤ ε) (v : ℝ≥0∞) :
      ENNReal.ofReal (lapCDF x) * v ≤
        ENNReal.ofReal (exp ε) * (ENNReal.ofReal (lapCDF y) * v) := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (exp_nonneg _)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (lapCDF_shift hε hx)) _
  simp only [lapGate, add_apply, smul_apply, smul_eq_mul, mul_add]
  exact add_le_add (comp _ _ (bound h) _) (comp _ _ (by linarith [bound (hammingAdj_symm h)]) _)

theorem lapGate_errors (η σ : ℝ) (a b : V d) (hε : 0 ≤ ε) (s : Fin n → Row d) :
    (close η σ a b s → lapCDF (-margin η σ ε a b s) ≤ exp (-ε * (η * n / 2)) / 2) ∧
    (η * n ≤ edits (close η σ a b) s →
      lapCDF (margin η σ ε a b s) ≤ exp (-ε * (η * n / 2)) / 2) := by
  have hu (x : ℝ) : lapCDF x ≤ exp x / 2 := by
    unfold lapCDF
    split
    · exact le_rfl
    · linarith [add_one_le_exp x, add_one_le_exp (-x)]
  constructor
  · intro hc
    unfold margin
    rw [edits_zero hc, Nat.cast_zero, sub_zero, neg_mul]
    exact hu _
  · intro h
    apply le_trans (lapCDF_mono _) (hu _)
    unfold margin
    nlinarith
end LaplaceGate

section GateProtocol

theorem closed_forall {ι U : Type*} [TopologicalSpace U] {P : U → ι → Prop}
    (h : ∀ i, IsClosed {u | P u i}) : IsClosed {u | ∀ i, P u i} := by
  rw [show {u | ∀ i, P u i} = ⋂ i, {u | P u i} by ext; simp]
  exact isClosed_iInter h

theorem projected_closed {U W : Type*} [NormedAddCommGroup U] [NormedAddCommGroup W]
    [ProperSpace U] [ProperSpace W] [MeasurableSpace U] [BorelSpace U]
    {S : Set (U × W)} (h : IsClosed S) : MeasurableSet (Prod.fst '' S) := by
  have he : S = ⋃ i : ℕ, S ∩ Metric.closedBall 0 (i : ℝ) := by
    rw [← inter_iUnion, Metric.iUnion_closedBall_nat, inter_univ]
  rw [he, image_iUnion]
  exact MeasurableSet.iUnion fun i =>
    (((isCompact_closedBall _ _).inter_left h).image continuous_fst).isClosed.measurableSet

theorem distance_measurable {U W : Type*} [NormedAddCommGroup U] [NormedAddCommGroup W]
    [ProperSpace U] [ProperSpace W] [MeasurableSpace U] [BorelSpace U] [DecidableEq W]
    (P : U → (Fin n → W) → Prop) (hP : IsClosed {p : U × (Fin n → W) | P p.1 p.2})
    (s : U → Fin n → W) (hs : Continuous s) : Measurable (fun u => edits (P u) (s u)) := by
  apply measurable_of_Iic
  intro k
  by_cases hk : n ≤ k
  · have he : (fun u => edits (P u) (s u)) ⁻¹' Iic k = univ :=
      eq_univ_of_forall (fun u => (edits_le (P u) (s u)).trans hk)
    rw [he]
    exact .univ
  let S := fun T : Finset (Fin n) => {p : U × (Fin n → W) |
    P p.1 p.2 ∧ ∀ i : Fin n, i ∉ T → s p.1 i = p.2 i}
  have hc (T : Finset (Fin n)) : IsClosed (S T) := by
    unfold S
    rw [ofPred_and]
    refine hP.inter ?_
    apply closed_forall
    intro i
    by_cases hi : i ∈ T
    · simp [hi]
    · simp only [hi, not_false_eq_true, true_implies]
      exact isClosed_eq (by fun_prop) (by fun_prop)
  have he : (fun u => edits (P u) (s u)) ⁻¹' Iic k =
      ⋃ T : Finset (Fin n), ⋃ (_ : T.card ≤ k), Prod.fst '' S T := by
    ext u
    simp only [mem_preimage, mem_Iic, mem_iUnion]
    constructor
    · intro hu
      rcases edits_spec (P u) (s u) with hn | ⟨t, ht, hd⟩
      · omega
      refine ⟨Finset.univ.filter (fun i => s u i ≠ t i), hd.le.trans hu, (u,t), ⟨ht, ?_⟩, rfl⟩
      simp
    · rintro ⟨T, ht, ⟨v,t⟩, ⟨hp, heq⟩, rfl⟩
      apply (edits_le_dist hp).trans
      apply le_trans _ ht
      unfold HammingDist hammingDist
      apply Finset.card_le_card
      intro i hi
      by_contra hn
      exact (Finset.mem_filter.mp hi).2 (heq i hn)
  rw [he]
  exact MeasurableSet.iUnion fun T => MeasurableSet.iUnion fun _ => projected_closed (hc T)

theorem close_closed (η σ : ℝ) :
    IsClosed {p : (V d × V d) × (Fin n → Row d) | close η σ p.1.1 p.1.2 p.2} := by
  have hc (T : Finset (Fin n)) : Continuous (fun p : (V d × V d) × (Fin n → Row d) =>
      energy p.2 (p.1.2 - p.1.1) T) := by unfold energy; fun_prop
  unfold close resilient
  rw [ofPred_and]
  refine (isClosed_le (hc .univ) (continuous_const (y := σ^2))).inter ?_
  apply closed_forall
  intro T
  by_cases h : (T.card : ℝ) ≤ η * n
  · simp only [h, true_implies]
    exact isClosed_le (hc T) ((hc .univ).div_const _)
  · simp [h]

theorem gate_measurable (η σ ε : ℝ) (s : Fin n → Row d) :
    Measurable (fun p : V d × V d => lapGate η σ ε p.1 p.2 s) := by
  have hd := distance_measurable (fun p : V d × V d => close η σ p.1 p.2)
    (close_closed η σ) (fun _ => s) continuous_const
  have hm : Measurable (fun p : V d × V d => margin η σ ε p.1 p.2 s) :=
    measurable_const.mul (measurable_const.sub ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp hd))
  have hc : Measurable lapCDF := by
    unfold lapCDF
    apply Measurable.ite (measurableSet_le measurable_id measurable_const) <;> fun_prop
  apply Measure.measurable_of_measurable_coe
  intro E he
  simp only [lapGate, add_apply, smul_apply, smul_eq_mul]
  have hdir := (Measure.measurable_coe he).comp Measure.measurable_dirac
  exact ((hc.comp hm).ennreal_ofReal.mul (hdir.comp measurable_snd)).add
    ((hc.comp hm.neg).ennreal_ofReal.mul (hdir.comp measurable_fst))

theorem pair_private {m : ℕ} [MeasurableSpace Y]
    (A : (Fin n → X) → Measure Y) (B : (Fin m → X) → Measure Y)
    (hA : ProbPureDP A HammingAdj ε) (hB : ProbPureDP B HammingAdj ε) :
    ProbPureDP (fun s : Fin (n+m) → X => (A (fun i => s (Fin.castAdd m i))).bind
      (fun a => (B (fun i => s (Fin.natAdd n i))).map (Prod.mk a))) HammingAdj ε := by
  have hp := hB.1
  apply split_private A (fun a s => (B s).map (Prod.mk a)) hA
  · intro a
    have hm : Measurable (Prod.mk a : Y → Y × Y) := measurable_const.prodMk measurable_id
    exact ⟨fun _ => ⟨by simp [Measure.map_apply hm]⟩, hB.2.1, hB.2.2.postprocess_map hm⟩
  · intro s
    apply Measure.measurable_of_measurable_coe
    intro E he
    have hm (a : Y) : Measurable (Prod.mk a : Y → Y × Y) := measurable_const.prodMk measurable_id
    simp only [Measure.map_apply (hm _) he]
    exact measurable_measure_prodMk_left he

def gatedEstimator (A B : (Fin n → Row d) → Measure (V d)) (η σ ε : ℝ)
    (s : Fin (n+n+n) → Row d) :=
  let ab := fun t : Fin (n+n) → Row d => (A (fun i => t (Fin.castAdd n i))).bind
    (fun a => (B (fun i => t (Fin.natAdd n i))).map (Prod.mk a))
  (ab (fun i => s (Fin.castAdd n i))).bind (fun p =>
    lapGate η σ ε p.1 p.2 (fun i => s (Fin.natAdd (n+n) i)))

theorem gated_private (A B : (Fin n → Row d) → Measure (V d)) (η σ : ℝ)
    (hA : ProbPureDP A HammingAdj ε) (hB : ProbPureDP B HammingAdj ε) :
    ProbPureDP (gatedEstimator A B η σ ε) HammingAdj ε :=
  split_private _ (fun p : V d × V d => lapGate (n := n) η σ ε p.1 p.2)
    (pair_private A B hA hB) (fun _ => lapGate_private _ _ _ _ hA.2.1) (gate_measurable η σ ε)
end GateProtocol


section Risk
variable [MeasurableSpace X] [MeasurableSpace Y]

theorem success_of_mean (ν : Measure Y) [IsProbabilityMeasure ν] {f : Y → ℝ}
    (hf : Measurable f) (hn : ∀ y, 0 ≤ f y) (hi : Integrable f ν)
    {r : ℝ} (hr : 0 < r) (h : ∫ y, f y ∂ν ≤ r / 4) :
    ENNReal.ofReal (3/4) ≤ ν {y | f y ≤ r} := by
  let A := {y | f y ≤ r}
  have hm : MeasurableSet A := measurableSet_le hf measurable_const
  have he : ν.real Aᶜ * r ≤ r / 4 := by
    rw [← smul_eq_mul, ← integral_indicator_const r hm.compl]
    apply le_trans _ h
    apply integral_mono ((integrable_const r).indicator hm.compl) hi
    intro y
    by_cases hy : y ∈ Aᶜ
    · rw [indicator_of_mem hy]
      exact le_of_not_ge hy
    · rw [indicator_of_notMem hy]
      exact hn y
  rw [measureReal_compl hm, probReal_univ] at he
  have hu : 3/4 ≤ ν.real A := by nlinarith
  exact (ENNReal.ofReal_le_ofReal hu).trans_eq (ENNReal.ofReal_toReal (measure_ne_top ν A))

def shearLoss (R Γ : ℝ) (u : V d) (p : ℝ × V d) :=
  shear R u (p.1 - Γ * R) (p.2 - (Γ * R) • u)

/-- Expected-risk obstruction, simultaneously covering the constant and exponential scales. -/
theorem risk_lower {M : (Fin n → X) → Measure (ℝ × V d)} (hM : Measurable M)
    (h : ProbPureDP M HammingAdj ε) (x₀ : Fin n → X) {Γ R : ℝ} (hΓ : 0 < Γ) (hR : 0 < R)
    (hd : 1 ≤ d) (ρ : V d → Measure (Fin n → X)) [∀ u, IsProbabilityMeasure (ρ u)]
    (hi : ∀ u, Integrable (shearLoss R Γ u) ((ρ u).bind M)) :
    ∃ u ∈ Metric.closedBall (0 : V d) 1,
      (min (Γ/4) (Γ * R / 8 * exp (-(n * ε / d))))^2 / 4 <
        ∫ p, shearLoss R Γ u p ∂(ρ u).bind M := by
  let α := min (Γ/4) (Γ * R / 8 * exp (-(n * ε / d)))
  have ha : 0 < α := by unfold α; positivity
  have hm := h.1
  by_contra! hsmall
  have hl := multidimensional_lower h x₀ hΓ hR ha (min_le_left _ _) ρ (by
    intro u hu
    have hc : Measurable (shearLoss R Γ u) := by unfold shearLoss shear; fun_prop
    have : IsProbabilityMeasure ((ρ u).bind M) := ⟨by
      rw [Measure.bind_apply MeasurableSet.univ hM.aemeasurable]; simp⟩
    have hp := success_of_mean ((ρ u).bind M) hc (fun p => by unfold shearLoss shear; positivity)
      (hi u) (sq_pos_of_pos ha) (hsmall u hu)
    rw [Measure.bind_apply (measurableSet_le hc measurable_const) hM.aemeasurable] at hp
    exact hp)
  have he : 2 * exp (n * ε / d) ≤ Γ * R / (4 * α) := by
    rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ 2 * exp (n * ε / d) * (4 * (Γ * R / 8 * exp (-(n * ε / d)))) := by
        gcongr
        exact min_le_right _ _
      _ = Γ * R := by rw [exp_neg]; field_simp; ring
  have hl' := Real.log_le_log (by positivity) he
  rw [log_mul (by norm_num) (by positivity), log_exp] at hl'
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hm' := mul_le_mul_of_nonneg_left hl' (show (0:ℝ) ≤ d by positivity)
  rw [mul_add, mul_div_cancel₀ _ (show (d : ℝ) ≠ 0 by positivity)] at hm'
  have hx : 0 < log (3/4) + log 2 := by
    rw [← log_mul (by norm_num) (by norm_num)]
    exact log_pos (by norm_num)
  nlinarith [log_pos (show (1:ℝ) < 2 by norm_num)]

open scoped Classical in
/-- Conversion on the joint probability space. Bad gate decisions need only be
controlled for close and far pairs. The intermediate band needs no tail estimate. -/
theorem gate_conversion (ν : Measure Y) [IsProbabilityMeasure ν]
    (a b gap : Y → ℝ) (accept : Set Y) (α D : ℝ)
    (ha : ∀ y, 0 ≤ a y ∧ a y ≤ D) (hb : ∀ y, 0 ≤ b y ∧ b y ≤ D)
    (triangle : ∀ y, gap y ≤ a y + b y ∧ b y ≤ a y + gap y)
    (hα : α ≤ 1/8) (hma : Measurable a) (hmb : Measurable b)
    (hmg : Measurable gap) (hm : MeasurableSet accept)
    (hi : Integrable (fun y => (if y ∈ accept then b y else a y)^2) ν) :
    ∫ y, (if y ∈ accept then b y else a y)^2 ∂ν ≤
      α^2 + D^2 * ν.real {y | 1/16 < a y} + 9 * ν.real {y | α < b y} +
      D^2 * ν.real ({y | gap y ≤ 1/2} ∩ acceptᶜ ∪ {y | 2 < gap y} ∩ accept) := by
  let A := {y | 1/16 < a y}
  let B := {y | α < b y}
  let E := {y | gap y ≤ 1/2} ∩ acceptᶜ ∪ {y | 2 < gap y} ∩ accept
  have mA : MeasurableSet A := measurableSet_lt measurable_const hma
  have mB : MeasurableSet B := measurableSet_lt measurable_const hmb
  have mE : MeasurableSet E := ((measurableSet_le hmg measurable_const).inter hm.compl).union
    ((measurableSet_lt measurable_const hmg).inter hm)
  have hA := (integrable_const (μ := ν) (D^2)).indicator mA
  have hB := (integrable_const (μ := ν) (9:ℝ)).indicator mB
  have hE := (integrable_const (μ := ν) (D^2)).indicator mE
  have h0 := integrable_const (μ := ν) (α^2)
  apply le_trans (integral_mono hi (((h0.add hA).add hB).add hE) ?_)
  · rw [integral_add' ((h0.add hA).add hB) hE, integral_add' (h0.add hA) hB,
      integral_add' h0 hA, integral_const, probReal_univ, one_smul,
      integral_indicator_const _ mA, integral_indicator_const _ mB, integral_indicator_const _ mE]
    simp only [smul_eq_mul, A, B, E]
    exact le_of_eq (by ring)
  intro y
  obtain ⟨an, ad⟩ := ha y
  obtain ⟨bn, bd⟩ := hb y
  obtain ⟨g1, g2⟩ := triangle y
  have ah := pow_le_pow_left₀ an ad 2
  have bh := pow_le_pow_left₀ bn bd 2
  simp only [Pi.add_apply]
  have nnA : 0 ≤ A.indicator (fun _ => D^2) y := indicator_nonneg (fun _ _ => sq_nonneg _) _
  have nnB : 0 ≤ B.indicator (fun _ => (9:ℝ)) y := indicator_nonneg (fun _ _ => by norm_num) _
  have nnE : 0 ≤ E.indicator (fun _ => D^2) y := indicator_nonneg (fun _ _ => sq_nonneg _) _
  have worst : (if y ∈ accept then b y else a y)^2 ≤ D^2 := by split <;> assumption
  by_cases ya : y ∈ A
  · rw [indicator_of_mem ya]
    linarith [sq_nonneg α]
  by_cases ye : y ∈ E
  · rw [indicator_of_mem ye]
    linarith [sq_nonneg α]
  have al : a y ≤ 1/16 := le_of_not_gt ya
  by_cases yb : y ∈ B
  · rw [indicator_of_mem yb]
    split
    next hy =>
      have : gap y ≤ 2 := le_of_not_gt fun h => ye (.inr ⟨h, hy⟩)
      nlinarith [sq_nonneg α]
    next => nlinarith [sq_nonneg α]
  · have bl : b y ≤ α := le_of_not_gt yb
    have hy : y ∈ accept := by
      by_contra hn
      exact ye (.inl ⟨show gap y ≤ 1/2 by linarith, hn⟩)
    rw [ite_eq_left hy]
    linarith [pow_le_pow_left₀ bn bl 2]
end Risk

section SpecAuditWitnesses

theorem zero_rejected (ε δ : ℝ) :
    ¬ ProbApproxDP (fun _ : Fin 1 → ℝ × ℝ => (0 : Measure ℝ)) HammingAdj ε δ := by
  intro h
  have he := (h.1 (fun _ => (1,1))).measure_univ
  simp at he

def ols (s : Fin n → ℝ × ℝ) := (∑ i, (s i).1 * (s i).2) / (∑ i, (s i).1 ^ 2)

theorem ols_rejected (ε : ℝ) {δ : ℝ} (hδ : δ < 1) :
    ¬ ProbApproxDP (fun s : Fin 2 → ℝ × ℝ => Measure.dirac (ols s)) HammingAdj ε δ := by
  let s : Fin 2 → ℝ × ℝ := fun _ => (1,1)
  let t := Function.update s 0 (1,3)
  have h : ols s ≠ ols t := by norm_num [ols, Fin.sum_univ_two, t, s, Function.update]
  exact fun hp => deterministic_not_approxDP (hammingAdj_update s 0 (1,3)) h ε hδ hp.2.2.2

theorem independent_rejected (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    ¬ (3/4 ≤ ν.real (interval 0) ∧ 3/4 ≤ ν.real (interval 1)) := by
  rintro ⟨h₀,h₁⟩
  have hu : ν.real (interval 0 ∪ interval 1) ≤ 1 := measureReal_le_one
  rw [measureReal_union (separated (by decide)) measurableSet_Icc] at hu
  linarith

theorem regression_gate_witness :
    ProbPureDP (gatedEstimator (n := 128) (d := 2)
      (ballShell 16 (good id (1/100) 4 1 (1/32) (1/16)) 1)
      (ballShell 16 (good id (1/100) 4 1 (1/64) (1/32)) 1) (1/100) 1 1)
      HammingAdj 1 := by
  apply gated_private <;> exact ballShell_private (by norm_num) _ zero_le_one

theorem logistic_witness :
    ProbPureDP (ballShell (n := 256) (d := 3) 16
      (good (deriv (fun t => log (1 + exp t))) (1/1024) 4 2 (1/128) (1/128)) (1/2))
      HammingAdj (1/2) ∧
    0 < sigmoid (-5)^2 * min ((1/8:ℝ)^2) |1/8| ∧
    sigmoid (-5)^2 * min ((1/8:ℝ)^2) |1/8| ≤ (sigmoid (1+1/8) - sigmoid 1) * (1/8) := by
  refine ⟨ballShell_private (by norm_num) _ (by norm_num), ?_, ?_⟩
  · have := sigmoid_pos (-5)
    norm_num
    positivity
  · convert logistic_coercivity (B := 4) (t := 1) (by norm_num) (1/8) using 1
    norm_num

theorem spectrum_witness :
    ProbPureDP (fun s : Fin 512 → Row 2 => Measure.pi (fun j : Fin 2 =>
      refinement ![1, 1/2] 0 (fun _ : Fin 1 => j) (budget (fun _ : Fin 2 => 1) 1 j)
        (1/100) 4 1 (1/16) 4 s)) HammingAdj (1/2) ∧
    budget (fun _ : Fin 2 => 1) 1 0 = 1/3 ∧ budget (fun _ : Fin 2 => 1) 1 1 = 1/6 := by
  refine ⟨dyadic_private (fun _ => 1) _ _ (fun j _ => j) zero_le_one _ _ one_pos
    (fun _ => 1/16) _, ?_⟩
  norm_num [budget, blockMass, Fin.sum_univ_two]

theorem scalar_witness :
    ProbPureDP (fun s : Fin (64+64) → ℝ × ℝ =>
      (expMechPMF (gridScore 12 (1/100)) 1 1 (fun i : Fin 64 => s (Fin.castAdd 64 i))).toMeasure.bind
        (fun j => localized 12 1 1 (1/100) (1/16) 4 1 j
          (fun i : Fin 64 => s (Fin.natAdd 64 i)))) HammingAdj 1 :=
  two_stage_private (n := 64) (m := 64) 12 le_rfl one_pos _ _ _ zero_le_one
end SpecAuditWitnesses

section ShellKernel

theorem level_closed {g : ℝ → ℝ} (hg : Continuous g) (η C σ τ slack : ℝ) (m : ℕ) :
    IsClosed {p : V d × (Fin n → Row d) | goodLevel g η C σ τ slack m p.1 p.2} := by
  unfold goodLevel
  apply closed_forall
  intro v
  have he (T : Finset (Fin n)) :
      Continuous (fun p : V d × (Fin n → Row d) => energy p.2 v T) := by
    unfold energy
    fun_prop
  have hc (T : Finset (Fin n)) :
      Continuous (fun p : V d × (Fin n → Row d) => |crossTerm g p.2 p.1 v T|) := by
    unfold crossTerm
    fun_prop
  simp only [ofPred_and]
  refine (isClosed_le continuous_const (he .univ)).inter
    ((isClosed_le (hc .univ) (continuous_const.mul (he .univ).sqrt)).inter (IsClosed.inter ?_ ?_))
  · unfold resilient
    apply closed_forall
    intro T
    by_cases h : (T.card : ℝ) ≤ η * n
    · simp only [h, true_implies]
      exact isClosed_le (he T) ((he .univ).div_const _)
    · simp [h]
  · apply closed_forall
    intro T
    by_cases h : (T.card : ℝ) ≤ η * n
    · by_cases ht : 0 < T.card
      · simp only [h, ht, true_implies]
        exact isClosed_le (hc T) (continuous_const.mul (he .univ).sqrt)
      · simp [ht]
    · simp [h]

theorem edits_exists_measurable [MeasurableSpace Y]
    (P : ℕ → Y → (Fin n → X) → Prop) (s : Y → Fin n → X)
    (h : ∀ i, Measurable (fun y => edits (P i y) (s y))) :
    Measurable (fun y => edits (fun t => ∃ i, P i y t) (s y)) := by
  apply measurable_of_Iic
  intro k
  have he : (fun y => edits (fun t => ∃ i, P i y t) (s y)) ⁻¹' Iic k =
      ⋃ i, (fun y => edits (P i y) (s y)) ⁻¹' Iic k := by
    ext y
    simp only [mem_preimage, mem_Iic, mem_iUnion]
    constructor
    · intro hy
      rcases edits_spec (fun t => ∃ i, P i y t) (s y) with hn | ⟨t, ⟨i, hi⟩, ht⟩
      · exact ⟨0, (edits_le _ _).trans (hn ▸ hy)⟩
      · exact ⟨i, (edits_le_dist hi).trans (ht.le.trans hy)⟩
    · rintro ⟨i, hi⟩
      rcases edits_spec (P i y) (s y) with hn | ⟨t, ht, he⟩
      · exact (edits_le _ _).trans (hn ▸ hi)
      · exact (edits_le_dist (P := fun t => ∃ i, P i y t) ⟨i, ht⟩).trans (he.le.trans hi)
  rw [he]
  exact MeasurableSet.iUnion fun i => h i measurableSet_Iic

theorem score_measurable {g : ℝ → ℝ} (hg : Continuous g) (η C σ τ slack ε : ℝ) :
    Measurable (Function.uncurry (weight (n := n) (good (d := d) g η C σ τ slack) ε)) := by
  have hm := edits_exists_measurable
    (fun m (p : (Fin n → Row d) × V d) => goodLevel g η C σ τ slack m p.2)
    Prod.fst (fun m => distance_measurable _ ((level_closed hg η C σ τ slack m).preimage
      (show Continuous (fun p : ((Fin n → Row d) × V d) × (Fin n → Row d) => (p.1.2, p.2))
        by fun_prop)) _ continuous_fst)
  exact (measurable_const.mul ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp hm)).exp.ennreal_ofReal

theorem shell_measurable {g : ℝ → ℝ} (hg : Continuous g) (η C σ τ slack ε R : ℝ) :
    Measurable (ballShell (d := d) (n := n) R (good g η C σ τ slack) ε) := by
  let μ : Measure (V d) := volume.restrict (Metric.closedBall 0 R)
  have : IsFiniteMeasure μ := ⟨by
    unfold μ
    rw [Measure.restrict_apply_univ]
    exact (isCompact_closedBall _ _).measure_lt_top⟩
  let P := good (n := n) (d := d) g η C σ τ slack
  have hm (E : Set (V d)) (he : MeasurableSet E) :
      Measurable (fun s => raw μ P ε s E) := by
    simp only [raw, withDensity_apply _ he]
    exact (score_measurable hg η C σ τ slack ε).lintegral_prod_right
  apply Measure.measurable_of_measurable_coe
  intro E he
  exact (hm univ .univ).inv.mul (hm E he)
end ShellKernel

section SpectralProtocol
open ProbabilityTheory

theorem measurable_independent {L : ℕ} {W : Fin L → Type*} [∀ j, MeasurableSpace (W j)]
    [MeasurableSpace Y] (M : ∀ j, Y → Measure (W j))
    (hm : ∀ j, Measurable (M j)) (hp : ∀ j y, IsProbabilityMeasure (M j y)) :
    Measurable (fun y => Measure.pi (fun j => M j y)) := by
  apply Measure.measurable_of_measurable_coe
  refine MeasurableSpace.induction_on_inter (C := fun E _ =>
    Measurable (fun y => Measure.pi (fun j => M j y) E)) generateFrom_pi.symm isPiSystem_pi ?_ ?_ ?_ ?_
  · simp
  · rintro _ ⟨E, hE, rfl⟩
    rw [mem_univ_pi] at hE
    simp only [Measure.pi_pi]
    exact Finset.measurable_prod _ fun j _ => (Measure.measurable_coe (hE j)).comp (hm j)
  · intro E he ih
    simp only [measure_compl he (measure_ne_top _ _), measure_univ]
    exact measurable_const.sub ih
  · intro f hd hf ih
    simp only [measure_iUnion hd hf]
    exact Measurable.tsum ih

theorem refinement_measurable {k : ℕ} (a : Fin d → ℝ) (idx : Fin k → Fin d)
    (ε η C σ α threshold : ℝ) (s : Fin n → Row d) :
    Measurable (fun θ => refinement a θ idx ε η C σ α threshold s) := by
  unfold refinement
  split
  · exact measurable_const
  · apply (shell_measurable continuous_id _ _ _ _ _ _ _).comp
    apply Measurable.of_eval
    intro i
    unfold residualRow
    fun_prop

variable {L : ℕ}

def jointRefinement (k : Fin L → ℕ) (a : Fin d → ℝ) (idx : ∀ j, Fin (k j) → Fin d)
    (e α threshold : Fin L → ℝ) (η C σ : ℝ) (θ : V d) (s : Fin n → Row d) :=
  (Measure.dirac θ).prod (Measure.pi (fun j =>
    refinement a θ (idx j) (e j) η C σ (α j) (threshold j) s))

theorem jointRefinement_private (k : Fin L → ℕ) (a : Fin d → ℝ)
    (idx : ∀ j, Fin (k j) → Fin d) (e α threshold : Fin L → ℝ) (η C : ℝ)
    {σ : ℝ} (hσ : 0 < σ) (he : ∀ j, 0 ≤ e j) (hs : ∑ j, e j ≤ ε) (θ : V d) :
    ProbPureDP (jointRefinement (n := n) k a idx e α threshold η C σ θ) HammingAdj ε := by
  let M := fun j => refinement (n := n) a θ (idx j) (e j) η C σ (α j) (threshold j)
  have hp (j : Fin L) : ProbPureDP (M j) HammingAdj (e j) :=
    refinement_private a θ (idx j) (he j) η C hσ (α j) (threshold j)
  have hi : ∀ j s, IsProbabilityMeasure (M j s) := fun j => (hp j).1
  have hz : PureDP (fun _ : Fin n → Row d => Measure.dirac θ) HammingAdj 0 := by
    intro _ _ _ _ _
    simp
  have hpi := PureDP.pi_comp (M := M) (ε := e) (fun j => (hp j).2.2)
  change ProbPureDP (fun s => (Measure.dirac θ).prod (Measure.pi (fun j => M j s))) _ _
  exact ⟨fun _ => inferInstance, (Finset.sum_nonneg fun j _ => he j).trans hs,
    (hz.prod_comp hpi).mono (by simpa using hs)⟩

theorem jointRefinement_measurable (k : Fin L → ℕ) (a : Fin d → ℝ)
    (idx : ∀ j, Fin (k j) → Fin d) (e α threshold : Fin L → ℝ) (η C : ℝ)
    {σ : ℝ} (hσ : 0 < σ) (he : ∀ j, 0 ≤ e j) (s : Fin n → Row d) :
    Measurable (fun θ => jointRefinement k a idx e α threshold η C σ θ s) := by
  let M := fun j θ => refinement a θ (idx j) (e j) η C σ (α j) (threshold j) s
  have hp (j : Fin L) (θ : V d) : IsProbabilityMeasure (M j θ) :=
    (refinement_private a θ (idx j) (he j) η C hσ (α j) (threshold j)).1 s
  let K : Kernel (V d) (∀ j, V (k j)) :=
    ⟨fun θ => Measure.pi (fun j => M j θ),
      measurable_independent M (fun j => refinement_measurable _ _ _ _ _ _ _ _ s) hp⟩
  have : IsMarkovKernel K := ⟨fun θ => by
    change IsProbabilityMeasure (Measure.pi (fun j => M j θ))
    infer_instance⟩
  have hm := ((Kernel.deterministic id measurable_id).prod K).measurable
  convert hm using 1
  funext θ
  rw [Kernel.prod_apply, Kernel.deterministic_apply]
  rfl

def whiten (a : Fin d → ℝ) (x : Row d) : Row d :=
  (WithLp.toLp 2 (fun i => a i * x.1 i), x.2)

def projectBack (a : Fin d → ℝ) (R : ℝ) (v : V d) : V d :=
  WithLp.toLp 2 (fun i => a i * (R / max R ‖v‖) * v i)

def coarse (a : Fin d → ℝ) (Γ σ η C ε : ℝ) (s : Fin n → Row d) :=
  (ballShell (2 * ((Γ + 1) * σ)) (good id η C σ (σ / 32) (σ / 16)) ε
    (fun i => whiten a (s i))).map (projectBack a (Γ * σ))

theorem coarse_private (a : Fin d → ℝ) {Γ σ : ℝ} (hΓ : 1 ≤ Γ) (hσ : 0 < σ)
    (η C : ℝ) (hε : 0 ≤ ε) : ProbPureDP (coarse (n := n) a Γ σ η C ε) HammingAdj ε := by
  have hm : Measurable (projectBack a (Γ * σ)) := by
    unfold projectBack
    fun_prop
  have hp := rowwise_private (whiten a) (ballShell_private (n := n)
    (show 0 < 2 * ((Γ + 1) * σ) by positivity) (good id η C σ (σ / 32) (σ / 16)) hε)
  have hi := hp.1
  exact ⟨fun s => ⟨by simp [coarse, Measure.map_apply hm]⟩, hε, hp.2.2.postprocess_map hm⟩

/-- Release the projected coarse estimate jointly with every refinement. Any
measurable reconstruction of the parameter inherits the same budget. -/
theorem spectral_split_private {m : ℕ} (k : Fin L → ℕ) (a : Fin d → ℝ)
    (idx : ∀ j, Fin (k j) → Fin d) (e α threshold : Fin L → ℝ) (η C : ℝ)
    {Γ σ : ℝ} (hΓ : 1 ≤ Γ) (hσ : 0 < σ) (he : ∀ j, 0 ≤ e j) (hs : ∑ j, e j ≤ ε) :
    ProbPureDP (fun s : Fin (n+m) → Row d =>
      (coarse a Γ σ η C ε (fun i : Fin n => s (Fin.castAdd m i))).bind
        (fun θ => jointRefinement k a idx e α threshold η C (√2 * σ) θ
          (fun i : Fin m => s (Fin.natAdd n i)))) HammingAdj ε :=
  split_private _ _ (coarse_private a hΓ hσ η C ((Finset.sum_nonneg fun j _ => he j).trans hs))
    (jointRefinement_private k a idx e α threshold η C (by positivity) he hs)
    (jointRefinement_measurable k a idx e α threshold η C (by positivity) he)

theorem tail_budget (k : Fin L → ℕ) (hε : 0 ≤ ε) :
    ∑ j : Fin (L+1), Fin.cons (ε / 2) (budget k ε) j ≤ ε := by
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  linarith [budget_sum k hε]
end SpectralProtocol

section Stability

def removed (s t : Fin n → Row d) := Finset.univ.filter (fun i => s i ≠ t i)

theorem agree_kept (s t : Fin n → Row d) (i : Fin n) (hi : i ∈ (removed s t)ᶜ) : s i = t i := by
  simpa [removed] using hi

theorem energy_kept {s t : Fin n → Row d} (v : V d) :
    energy s v (removed s t)ᶜ = energy t v (removed s t)ᶜ := by
  unfold energy
  congr 1
  exact Finset.sum_congr rfl fun i hi => by rw [agree_kept s t i hi]

theorem energy_nonneg (s : Fin n → Row d) (v : V d) (T : Finset (Fin n)) :
    0 ≤ energy s v T := by unfold energy; positivity

theorem retained {s : Fin n → Row d} {v : V d} {T : Finset (Fin n)} {η : ℝ}
    (h : resilient η s v) (ht : (T.card : ℝ) ≤ η * n) :
    3/4 * energy s v .univ ≤ energy s v Tᶜ ∧ energy s v Tᶜ ≤ energy s v .univ := by
  have he : energy s v T + energy s v Tᶜ = energy s v .univ := by
    unfold energy
    rw [← add_div, Finset.sum_add_sum_compl]
  constructor <;> linarith [h T ht, energy_nonneg s v T]

theorem covariance_stability {s t : Fin n → Row d} {v : V d} {η : ℝ}
    (hs : resilient η s v) (ht : resilient η t v) (hd : (HammingDist s t : ℝ) ≤ η * n) :
    3/4 * energy s v .univ ≤ energy t v .univ ∧ energy t v .univ ≤ 4/3 * energy s v .univ := by
  have h₁ := retained (T := removed s t) hs hd
  have h₂ := retained (T := removed s t) ht hd
  rw [energy_kept] at h₁
  constructor <;> linarith

theorem far_gate {s : Fin n → Row d} {a b : V d} {η σ : ℝ} (hη : η ≤ 1)
    (hs : resilient η s (b-a)) (hfar : 4/3 * σ^2 < energy s (b-a) .univ) :
    η * n ≤ edits (close η σ a b) s := by
  rcases edits_spec (close η σ a b) s with hn | ⟨t, ⟨ht, hr⟩, he⟩
  · rw [hn]
    exact mul_le_of_le_one_left (by positivity) hη
  · rw [← he]
    by_contra! h
    linarith [(covariance_stability hs hr h.le).1]

def deletionCost (C σ τ slack : ℝ) (n k : ℕ) :=
  τ + C * (σ * (k / (n:ℝ)) * log (exp 1 * n / k) + slack)

theorem cross_kept {s : Fin n → Row d} {θ : V d} {η C σ τ slack : ℝ}
    {g : ℝ → ℝ} (hs : good g η C σ τ slack θ s) (hC : 0 ≤ C) (hl : 0 ≤ slack)
    (v : V d) {T : Finset (Fin n)} (ht : (T.card : ℝ) ≤ η * n) :
    |crossTerm g s θ v Tᶜ| ≤ deletionCost C σ τ slack n T.card * √(energy s v .univ) := by
  obtain ⟨m, hm⟩ := hs
  obtain ⟨_, h1, _, h2⟩ := hm v
  have he : crossTerm g s θ v Tᶜ = crossTerm g s θ v .univ - crossTerm g s θ v T := by
    unfold crossTerm
    rw [← sub_div, ← Finset.sum_add_sum_compl T, add_sub_cancel_left]
  rw [he, deletionCost, add_mul]
  refine (abs_sub _ _).trans (add_le_add h1 ?_)
  rcases T.eq_empty_or_nonempty with h | h
  · subst T
    simp [crossTerm]
    positivity
  · exact h2 T (Finset.card_pos.mpr h) ht

theorem cross_identity (s t : Fin n → Row d) (θ φ : V d) :
    crossTerm id t φ (θ-φ) (removed s t)ᶜ =
      crossTerm id s θ (θ-φ) (removed s t)ᶜ + energy s (θ-φ) (removed s t)ᶜ := by
  unfold crossTerm energy
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [agree_kept s t i hi, inner_sub_right]
  simp only [id_eq]
  ring

/-- Two accepted fits on nearby samples are close in the original empirical design. -/
theorem linear_soundness {s t : Fin n → Row d} {θ φ : V d} {η C σ τ slack : ℝ}
    (hs : good id η C σ τ slack θ s) (ht : good id η C σ τ slack φ t)
    (hC : 0 ≤ C) (hl : 0 ≤ slack) (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) (hη : η ≤ 1)
    (hd : (HammingDist s t : ℝ) ≤ η * n) :
    √(energy s (θ-φ) .univ) ≤ 4 * deletionCost C σ τ slack n (HammingDist s t) := by
  let k := HammingDist s t
  let c := deletionCost C σ τ slack n k
  let x := √(energy s (θ-φ) .univ)
  let y := √(energy t (θ-φ) .univ)
  have hc : 0 ≤ c := by
    unfold c deletionCost
    have hk : (k : ℝ) ≤ n := hd.trans (mul_le_of_le_one_left (by positivity) hη)
    by_cases hz : k = 0
    · simp [hz]
      positivity
    have hp : (0:ℝ) < k := by positivity
    have he : 1 ≤ exp 1 * n / k := by
      rw [le_div_iff₀ hp, one_mul]
      exact hk.trans (le_mul_of_one_le_left (by positivity) (one_le_exp_iff.mpr zero_le_one))
    have := Real.log_nonneg he
    positivity
  have ha := (abs_le.mp (cross_kept hs hC hl (θ-φ) (T := removed s t) hd)).1
  have hb := (abs_le.mp (cross_kept ht hC hl (θ-φ) (T := removed s t) hd)).2
  rw [cross_identity] at hb
  obtain ⟨_,sh⟩ := hs
  obtain ⟨_,th⟩ := ht
  have hsr := (sh (θ-φ)).2.2.1
  have htr := (th (θ-φ)).2.2.1
  have hs2 : x^2 = energy s (θ-φ) .univ := Real.sq_sqrt (energy_nonneg _ _ _)
  have ht2 : y^2 = energy t (θ-φ) .univ := Real.sq_sqrt (energy_nonneg _ _ _)
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hy : y ≤ 2*x := by nlinarith [(covariance_stability hsr htr hd).2, sq_nonneg x]
  have hw : 3/4 * x^2 ≤ c*x + c*y := by
    rw [hs2]
    apply (retained (T := removed s t) hsr hd).1.trans
    change -(c*x) ≤ _ at ha
    change _ ≤ c*y at hb
    linarith only [ha,hb]
  change x ≤ 4*c
  nlinarith [mul_le_mul_of_nonneg_left hy hc]
end Stability

section Localization

def variance (x : Fin n → ℝ × ℝ) (T : Finset (Fin n)) := (∑ i ∈ T, (x i).1 ^ 2) / (n:ℝ)

theorem variance_lower {s t : Fin n → ℝ × ℝ} {η : ℝ}
    (hs : ∀ T : Finset (Fin n), (T.card : ℝ) ≤ η * n → variance s T ≤ variance s .univ / 4)
    (hd : (HammingDist s t : ℝ) ≤ η * n) :
    3/4 * variance s .univ ≤ variance t .univ := by
  let T := Finset.univ.filter (fun i => s i ≠ t i)
  have he (x : Fin n → ℝ × ℝ) : variance x T + variance x Tᶜ = variance x .univ := by
    unfold variance
    rw [← add_div, Finset.sum_add_sum_compl]
  have hst : variance s Tᶜ = variance t Tᶜ := by
    unfold variance
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [show s i = t i by simpa [T] using hi]
  have hn : 0 ≤ variance t T := by unfold variance; positivity
  linarith [hs T hd, he s, he t]

theorem grid_exists {J : ℕ} {v : ℝ} (hl : (2:ℝ)⁻¹ ^ J ≤ v) (hu : v ≤ 1) :
    ∃ j : Fin (J+1), v ≤ (2:ℝ)⁻¹ ^ j.val ∧ (2:ℝ)⁻¹ ^ j.val ≤ 2*v := by
  have hex : ∃ k : ℕ, (2:ℝ)⁻¹ ^ k ≤ v := ⟨J,hl⟩
  have hm := Nat.find_min' hex hl
  have hs := Nat.find_spec hex
  cases h : Nat.find hex with
  | zero =>
    rw [h, pow_zero] at hs
    exact ⟨0, by simpa using hu, by simp; linarith⟩
  | succ k =>
    have hp := Nat.find_min hex (m := k) (by omega)
    rw [h, pow_succ] at hs
    exact ⟨⟨k,by omega⟩, le_of_not_ge hp, by dsimp; linarith⟩

theorem localization_tail {J : ℕ} {v η : ℝ} (hε : 0 ≤ ε) (hη : η ≤ 1)
    (hl : (2:ℝ)⁻¹ ^ J ≤ v) (hu : v ≤ 1) (s : Fin n → ℝ × ℝ)
    (hv : v/2 ≤ variance s .univ ∧ variance s .univ ≤ 3*v/2)
    (hr : ∀ T : Finset (Fin n), (T.card : ℝ) ≤ η * n → variance s T ≤ variance s .univ / 4) :
    (expMechPMF (gridScore J η) 1 ε s).toMeasure
      {j | (2:ℝ)⁻¹ ^ j.val ∉ Icc (v/16) (8*v)} ≤
      ENNReal.ofReal (((J:ℝ)+1) * exp (-(ε * (η * n) / 2))) := by
  obtain ⟨j,hj,hj'⟩ := grid_exists hl hu
  have vp : 0 < v := lt_of_lt_of_le (by positivity) hl
  have hg : varianceGood η ((2:ℝ)⁻¹ ^ j.val) s :=
    ⟨show _ ≤ variance s .univ by linarith, show variance s .univ ≤ _ by linarith, hr⟩
  have ho : 0 ≤ optScore (gridScore (n := n) J η) s := by
    have := Finset.le_sup' (gridScore J η s) (Finset.mem_univ j)
    simpa only [optScore, gridScore, edits_zero hg, Nat.cast_zero, neg_zero] using this
  have ht := expMechPMF_utility_tail (gridScore J η) one_pos hε s (η * n)
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one, mul_one] at ht
  apply le_trans _ ht
  apply measure_mono
  intro i hi
  change gridScore J η s i ≤ _ - η * n
  unfold gridScore at ho ⊢
  rcases edits_spec (varianceGood η ((2:ℝ)⁻¹ ^ i.val)) s with hn | ⟨t, hgt, he⟩
  · rw [hn]
    linarith [mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) n) hη]
  rw [← he]
  by_contra! h
  have hd : (HammingDist s t : ℝ) ≤ η * n := by linarith
  have h1 := variance_lower hr hd
  have h2 := variance_lower (s := t) (t := s) (η := η) hgt.2.2 (by rw [HammingDist_comm]; exact hd)
  have h3 : (2:ℝ)⁻¹ ^ i.val / 4 ≤ variance t .univ := hgt.1
  have h4 : variance t .univ ≤ 4 * (2:ℝ)⁻¹ ^ i.val := hgt.2.1
  exact hi ⟨by linarith, by linarith⟩
end Localization

section SpecAuditWitnesses
/-- κ = 4096 = 4^6. At ε = 1, seven scalar scale hypotheses rule out n = 1. -/
theorem scalar_scale_witness [MeasurableSpace X] {M : (Fin 1 → X) → Measure ℝ}
    (h : ProbPureDP M HammingAdj 1) (x₀ : Fin 1 → X) (ρ : Fin 7 → Measure (Fin 1 → X))
    [∀ j, IsProbabilityMeasure (ρ j)] :
    ∃ j, (∫⁻ s, M s (interval j.val) ∂ρ j) < ENNReal.ofReal (3/4) := by
  by_contra! ha
  have hl := scalar_lower h one_pos x₀ 6 ρ ha
  rw [div_one, Nat.cast_one, log_le_iff_le_exp (by positivity)] at hl
  norm_num at hl
  linarith [exp_one_lt_d9]

/-- At the same κ, the two-dimensional shear family already rules out n = 4. -/
theorem plane_scale_witness [MeasurableSpace X] {M : (Fin 4 → X) → Measure (ℝ × V 1)}
    (h : ProbPureDP M HammingAdj 1) (x₀ : Fin 4 → X) (ρ : V 1 → Measure (Fin 4 → X))
    [∀ u, IsProbabilityMeasure (ρ u)] :
    ∃ u ∈ Metric.closedBall (0 : V 1) 1,
      (∫⁻ s, M s {p | shear 32 u (p.1 - 1 * 32) (p.2 - ((1:ℝ) * 32) • u)
        ≤ (1/16:ℝ)^2} ∂ρ u) < ENNReal.ofReal (3/4) := by
  by_contra! ha
  have hl := multidimensional_lower h x₀ one_pos (R := 32) (α := 1/16)
    (by norm_num) (by norm_num) (by norm_num) ρ ha
  rw [Nat.cast_one, one_mul, ← log_mul (by norm_num) (by norm_num),
    log_le_iff_le_exp (by norm_num), exp_natCast_mul] at hl
  have hu := pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 4
  norm_num at hl hu
  linarith
end SpecAuditWitnesses

section Stein
open intervalIntegral

def cosinePrior (r x : ℝ) := cos (π * x / (2*r)) ^ 2 / r
def cosineSlope (r x : ℝ) := -(π / r^2) * sin (π*x/(2*r)) * cos (π*x/(2*r))

theorem cosine_derivative {r : ℝ} (hr : 0 < r) (x : ℝ) :
    HasDerivAt (cosinePrior r) (cosineSlope r x) x := by
  have h := (((((hasDerivAt_id' x).const_mul π).div_const (2*r)).cos).pow 2).div_const r
  convert h using 1
  · rfl
  · unfold cosineSlope
    norm_num
    field_simp

theorem cosine_normalized {r : ℝ} (hr : 0 < r) :
    ∫ x in -r..r, cosinePrior r x = 1 := by
  let F := fun x => x / (2*r) + sin (π*x/r) / (2*π)
  have h (x : ℝ) : HasDerivAt F (cosinePrior r x) x := by
    have hu := ((hasDerivAt_id' x).div_const (2*r)).add
      ((((hasDerivAt_id' x).const_mul π).div_const r).sin.div_const (2*π))
    convert hu using 1
    · unfold cosinePrior
      rw [cos_sq, show 2 * (π * x / (2*r)) = π*x/r by ring]
      have := Real.pi_pos
      field_simp
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => h x)
    ((show Continuous (cosinePrior r) by unfold cosinePrior; fun_prop).intervalIntegrable _ _)]
  unfold F
  rw [mul_div_cancel_right₀ _ hr.ne', mul_neg, neg_div r (π*r), mul_div_cancel_right₀ _ hr.ne',
    sin_neg, sin_pi]
  field_simp; ring

theorem cosine_endpoints {r : ℝ} (hr : 0 < r) : cosinePrior r r = 0 ∧ cosinePrior r (-r) = 0 := by
  unfold cosinePrior
  rw [show π*r/(2*r) = π/2 by field_simp, mul_neg, neg_div,
    show π*r/(2*r) = π/2 by field_simp, cos_neg, cos_pi_div_two]
  simp

/-- Scalar integration by parts for the prior. Here g is the mean estimation bias. -/
theorem cosine_stein {r : ℝ} (hr : 0 < r) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) :
    (∫ x in -r..r, cosinePrior r x * (1 + deriv g x)) =
      1 - ∫ x in -r..r, cosineSlope r x * g x := by
  have hw : Continuous (cosinePrior r) := by unfold cosinePrior; fun_prop
  have hd : Continuous (cosineSlope r) := by unfold cosineSlope; fun_prop
  have hg' := hg.continuous_deriv le_rfl
  have he := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := -r) (b := r) hw.continuousOn hg.continuous.continuousOn
    (fun x _ => cosine_derivative hr x) (fun x _ => (hg.differentiable one_ne_zero x).hasDerivAt)
    (hd.intervalIntegrable _ _) (hg'.intervalIntegrable _ _)
  simp only [mul_add, mul_one]
  rw [integral_add (hw.intervalIntegrable _ _) ((hw.fun_mul hg').intervalIntegrable _ _),
    cosine_normalized hr, he, (cosine_endpoints hr).1, (cosine_endpoints hr).2]
  ring

theorem cosine_score_bound {r c : ℝ} (hr : 0 < r) (hc : 0 < c) (x b : ℝ) :
    cosineSlope r x * b ≤ c * (cosinePrior r x * b^2) +
      (π^2 / (4*c*r^2)) * (1/r - cosinePrior r x) := by
  unfold cosineSlope cosinePrior
  rw [show 1/r - cos (π*x/(2*r))^2 / r = sin (π*x/(2*r))^2 / r by
    rw [← sub_div, ← eq_sub_iff_add_eq.mpr (sin_sq_add_cos_sq _)]]
  field_simp
  nlinarith only [sq_nonneg (2*c*r*b*cos (π*x/(r*2)) + π*sin (π*x/(r*2)))]

theorem cosine_stein_lower {r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) :
    1 - c * (∫ x in -r..r, cosinePrior r x * g x ^ 2) - π^2 / (4*c*r^2) ≤
      ∫ x in -r..r, cosinePrior r x * (1 + deriv g x) := by
  have hw : Continuous (cosinePrior r) := by unfold cosinePrior; fun_prop
  have hd : Continuous (cosineSlope r) := by unfold cosineSlope; fun_prop
  have h1 := (continuous_const (y := c)).fun_mul (hw.fun_mul (hg.continuous.pow 2))
  have h2 := (continuous_const (y := π^2 / (4*c*r^2))).fun_mul
    ((continuous_const (y := 1/r)).fun_sub hw)
  have he := integral_mono_on (μ := volume) (show -r ≤ r by linarith)
    ((hd.fun_mul hg.continuous).intervalIntegrable _ _)
    ((h1.fun_add h2).intervalIntegrable _ _) (fun x _ => cosine_score_bound hr hc x (g x))
  rw [integral_add (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul (π^2 / (4*c*r^2)),
    integral_sub (intervalIntegrable_const) (hw.intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul, cosine_normalized hr,
    show (r - -r) * (1/r) = 2 by field_simp; ring] at he
  simp only [Pi.pow_apply] at he
  rw [cosine_stein hr hg]
  linarith
end Stein

section Tracing
variable [MeasurableSpace Y] {δ : ℝ} {M : (Fin n → X) → Measure Y}

theorem bounded_transfer (h : ProbApproxDP M HammingAdj ε δ) {s t : Fin n → X}
    (hst : HammingAdj s t) {T : ℝ} (hT : 0 < T) (f : Y → ℝ)
    (hf : Measurable f) (hn : ∀ y, 0 ≤ f y) (hu : ∀ y, f y ≤ T) :
    ∫ y, f y ∂M s ≤ exp ε * (∫ y, f y ∂M t) + δ*T := by
  have hp := h.1
  have he := integral_le_of_approxDP_pair h.2.2.1 (h.2.2.2 s t hst)
    (hf.div_const T) (fun y => div_nonneg (hn y) hT.le)
    (fun y => (div_le_one hT).mpr (hu y))
  rw [integral_div, integral_div, ← mul_div_assoc, div_le_iff₀ hT, add_mul,
    div_mul_cancel₀ _ hT.ne'] at he
  exact he

/-- Two-sided privacy transfer for a signed, bounded score, applied conditionally
on the original row and its replacement. -/
theorem signed_transfer (h : ProbApproxDP M HammingAdj ε δ) {s t : Fin n → X}
    (hst : HammingAdj s t) {T : ℝ} (hT : 0 < T) (f : Y → ℝ)
    (hf : Measurable f) (hu : ∀ y, |f y| ≤ T) :
    ∫ y, f y ∂M s ≤ (∫ y, f y ∂M t) +
      (exp ε - 1) * (∫ y, |f y| ∂M t) + 2*δ*T := by
  have hp := h.1
  let p := fun y => max (f y) 0
  let q := fun y => max (-f y) 0
  have pm : Measurable p := hf.max measurable_const
  have qm : Measurable q := hf.neg.max measurable_const
  have pn (y) : 0 ≤ p y := le_max_right _ _
  have qn (y) : 0 ≤ q y := le_max_right _ _
  have pu (y) : p y ≤ T := max_le ((le_abs_self _).trans (hu y)) hT.le
  have qu (y) : q y ≤ T := max_le ((neg_le_abs _).trans (hu y)) hT.le
  have ip (x) : Integrable p (M x) := Integrable.of_bound pm.aestronglyMeasurable T
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (pn y)]; exact pu y)
  have iq (x) : Integrable q (M x) := Integrable.of_bound qm.aestronglyMeasurable T
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (qn y)]; exact qu y)
  have ed (x) : ∫ y, f y ∂M x = (∫ y, p y ∂M x) - ∫ y, q y ∂M x := by
    rw [← integral_sub (ip x) (iq x)]
    apply integral_congr_ae
    filter_upwards with y
    unfold p q
    grind
  have ea : ∫ y, |f y| ∂M t = (∫ y, p y ∂M t) + ∫ y, q y ∂M t := by
    rw [← integral_add (ip t) (iq t)]
    apply integral_congr_ae
    filter_upwards with y
    unfold p q
    rw [abs_eq_max_neg]
    grind
  have h1 := bounded_transfer h hst hT p pm pn pu
  have h2 := bounded_transfer h (hammingAdj_symm hst) hT q qm qn qu
  have he := one_le_exp_iff.mpr h.2.1
  have hn : 0 ≤ ∫ y, q y ∂M t := integral_nonneg qn
  have hd := mul_nonneg h.2.2.1 hT.le
  rw [ed s, ed t, ea]
  rcases le_total (∫ y, q y ∂M s) (∫ y, q y ∂M t) with hq | hq
  · nlinarith
  · nlinarith

def diagonalScore (θ x : Fin d → ℝ) (residual σ : ℝ) (out : Fin d → ℝ) :=
  ∑ j, (out j - θ j) * (residual * x j / σ^2)

theorem score_second_moment_bound (a eigen : Fin d → ℝ) {upper : ℝ}
    (h : ∀ j, eigen j ≤ upper) :
    ∑ j, eigen j * a j ^ 2 ≤ upper * ∑ j, a j ^ 2 := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)
end Tracing

section Utility

theorem energy_subset (s : Fin n → Row d) (v : V d) (T : Finset (Fin n)) :
    energy s v T ≤ energy s v .univ :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
    (fun _ _ _ => sq_nonneg _)) (Nat.cast_nonneg _)

theorem cross_change (s : Fin n → Row d) (θ φ v : V d) (T : Finset (Fin n)) :
    |crossTerm id s φ v T - crossTerm id s θ v T| ≤
      √(energy s (θ-φ) .univ) * √(energy s v .univ) := by
  have he : crossTerm id s φ v T - crossTerm id s θ v T =
      (∑ i ∈ T, ⟪(s i).1, θ-φ⟫ * ⟪(s i).1, v⟫) / (n:ℝ) := by
    unfold crossTerm
    rw [← sub_div, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [id_eq, inner_sub_right]
    ring
  rw [he, ← Real.sqrt_mul (energy_nonneg _ _ _), ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  apply le_trans _ (mul_le_mul (energy_subset s (θ-φ) T) (energy_subset s v T)
    (energy_nonneg _ _ _) (energy_nonneg _ _ _))
  unfold energy
  rw [div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right
    (Finset.sum_mul_sq_le_sq_mul_sq T (fun i => ⟪(s i).1, θ-φ⟫) (fun i => ⟪(s i).1, v⟫))
    (sq_nonneg _)

theorem linear_complete {s : Fin n → Row d} {θ φ : V d} {η C σ τ : ℝ} (hC : 1 ≤ C)
    (hτ : 0 ≤ τ) (hs : good id η C σ (τ/2) τ θ s)
    (hφ : √(energy s (θ-φ) .univ) ≤ τ/2) : good id η C σ τ (2*τ) φ s := by
  obtain ⟨m, hm⟩ := hs
  refine ⟨m, fun v => ?_⟩
  obtain ⟨h1,h2,h3,h4⟩ := hm v
  have h (T) : |crossTerm id s φ v T| ≤
      τ/2 * √(energy s v .univ) + |crossTerm id s θ v T| :=
    by
      have hx := abs_sub_le (crossTerm id s φ v T) (crossTerm id s θ v T) 0
      simp only [sub_zero] at hx
      exact hx.trans (add_le_add_left ((cross_change s θ φ v T).trans
        (mul_le_mul_of_nonneg_right hφ (Real.sqrt_nonneg _))) _)
  refine ⟨h1, (h .univ).trans ?_, h3, fun T hp ht => (h T).trans ?_⟩
  · linarith
  · have hh := mul_le_mul_of_nonneg_right (show τ/2 ≤ C*τ by nlinarith)
      (Real.sqrt_nonneg (energy s v .univ))
    linarith only [hh, h4 T hp ht]

theorem cost_mono {j k n : ℕ} (hj : j ≤ k) (hk : k ≤ n) {C σ : ℝ} (hC : 0 ≤ C)
    (hσ : 0 ≤ σ) (τ slack : ℝ) :
    deletionCost C σ τ slack n j ≤ deletionCost C σ τ slack n k := by
  unfold deletionCost
  have h1 : (j:ℝ) ≤ k := by exact_mod_cast hj
  have h2 : (k:ℝ) ≤ n := by exact_mod_cast hk
  by_cases hz : k = 0
  · rw [show j = k by omega]
  have kp : (0:ℝ) < k := by positivity
  have np := kp.trans_le h2
  have hl := Real.log_nonneg ((one_le_div kp).mpr h2)
  have he : (j:ℝ) * log (exp 1 * n / j) ≤ k * log (exp 1 * n / k) := by
    rw [mul_div_assoc (exp 1) (n:ℝ) (k:ℝ), log_mul (exp_pos _).ne' (by positivity), log_exp]
    by_cases hzj : j = 0
    · simp [hzj]
      positivity
    have jp : (0:ℝ) < j := by positivity
    have ht := Real.log_le_sub_one_of_pos (div_pos kp jp)
    rw [log_div kp.ne' jp.ne'] at ht
    have ht' := mul_le_mul_of_nonneg_left ht jp.le
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ jp.ne', mul_one] at ht'
    rw [mul_div_assoc, log_mul (exp_pos _).ne' (by positivity), log_exp,
      log_div np.ne' jp.ne', log_div np.ne' kp.ne']
    rw [log_div np.ne' kp.ne'] at hl
    nlinarith
  have hu := mul_le_mul_of_nonneg_left he (div_nonneg hσ np.le)
  rw [show σ / n * (j * log (exp 1 * n / j)) =
        σ * (j / (n:ℝ)) * log (exp 1 * n / j) by ring,
      show σ / n * (k * log (exp 1 * n / k)) =
        σ * (k / (n:ℝ)) * log (exp 1 * n / k) by ring] at hu
  gcongr

theorem empirical_shell_accuracy {s : Fin n → Row d} {θ : V d} {η C σ τ R r : ℝ}
    (hC : 1 ≤ C) (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) (hη : η ≤ 1) (hε : 0 ≤ ε)
    (hs : good id η C σ (τ/2) τ θ s) {k : ℕ} (hk : (k:ℝ) ≤ η * n)
    (hr : 0 < r) (hR : ‖θ‖ + r ≤ R)
    (hg : ∀ φ ∈ Metric.closedBall θ r, √(energy s (θ-φ) .univ) ≤ τ/2) :
    ballShell R (good id η C σ τ (2*τ)) ε s
      {φ | 4 * deletionCost C σ τ (2*τ) n k < √(energy s (θ-φ) .univ)} ≤
      ENNReal.ofReal ((R / r)^d * exp (-(ε / 2) * k)) := by
  let G := Metric.closedBall θ r
  let U := Metric.closedBall (0 : V d) R
  let B := {φ | 4 * deletionCost C σ τ (2*τ) n k < √(energy s (θ-φ) .univ)}
  have hm : MeasurableSet B := by
    apply measurableSet_lt measurable_const
    unfold energy
    fun_prop
  have hG : G ⊆ U := by
    intro φ hφ
    rw [Metric.mem_closedBall, dist_zero_right]
    have := Metric.mem_closedBall.mp hφ
    rw [dist_eq_norm] at this
    linarith [norm_sub_norm_le φ θ]
  have hpos : 0 < R := by linarith [norm_nonneg θ]
  have hn : k ≤ n := by exact_mod_cast hk.trans (mul_le_of_le_one_left (by positivity) hη)
  have complete := fun φ (hφ : φ ∈ G) => linear_complete hC hτ hs (hg φ hφ)
  have sound (φ) (hφ : φ ∈ B) : k ≤ edits (good id η C σ τ (2*τ) φ) s := by
    rcases edits_spec (good id η C σ τ (2*τ) φ) s with h | ⟨t,ht,he⟩
    · exact hn.trans h.ge
    rw [← he]
    by_contra! h
    have hd : (HammingDist s t : ℝ) ≤ η * n := (Nat.cast_le.mpr h.le).trans hk
    have hu := linear_soundness (complete θ (Metric.mem_closedBall_self hr.le)) ht
      (by linarith) (by positivity) hτ hσ hη hd
    exact (not_lt_of_ge (hu.trans (mul_le_mul_of_nonneg_left
      (cost_mono h.le hn (by linarith) hσ τ (2*τ)) (by norm_num)))) hφ
  apply (shell_tail (volume.restrict U) (good id η C σ τ (2*τ)) hε s
    measurableSet_closedBall hm complete sound).trans
  rw [Measure.restrict_eq_self _ hG]
  apply le_trans (mul_le_mul_right (mul_le_mul_right (measure_mono (subset_univ B)) _) _)
  rw [Measure.restrict_apply_univ]
  have hp : volume G ≠ 0 := (Metric.measure_closedBall_pos _ _ hr).ne'
  have hf : volume G ≠ ∞ := (isCompact_closedBall _ _).measure_lt_top.ne
  rw [ENNReal.inv_mul_le_iff hp hf]
  have hv : volume U = volume G * ENNReal.ofReal ((R/r)^d) := by
    unfold U G
    rw [Measure.addHaar_closedBall' volume _ hpos.le, Measure.addHaar_closedBall' volume _ hr.le]
    simp only [V, finrank_euclideanSpace_fin]
    rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity), ← mul_pow,
      mul_div_cancel₀ _ hr.ne']
  rw [hv, ENNReal.ofReal_mul (by positivity : 0 ≤ (R/r)^d)]
  exact le_of_eq (by ac_rfl)
end Utility

section SpecAuditWitnesses

theorem scalar_energy (s : Fin n → Row 1) (hx : ∀ i, (s i).1 0 ^ 2 = 1)
    (v : V 1) (T : Finset (Fin n)) :
    energy s v T = (T.card : ℝ) * ‖v‖^2 / n := by
  have he (i : Fin n) : ⟪(s i).1, v⟫ ^ 2 = ‖v‖^2 := by
    simp [PiLp.inner_apply, EuclideanSpace.norm_eq, mul_pow, hx]
    rw [Real.sq_sqrt (sq_nonneg _)]
  simp [energy, he]

theorem exact_fit_good {s : Fin n → Row 1} (hn : 0 < n) (hx : ∀ i, (s i).1 0 ^ 2 = 1)
    (θ : V 1) (hy : ∀ i, (s i).2 = ⟪(s i).1, θ⟫) :
    good id (1/100) 1 1 (1/512/2) (1/512) θ s := by
  refine ⟨0,fun v => ?_⟩
  have hp : (0:ℝ) < n := by positivity
  have he : energy s v .univ = ‖v‖^2 := by
    rw [scalar_energy s hx, Finset.card_univ, Fintype.card_fin, mul_comm, mul_div_cancel_right₀ _ hp.ne']
  have hc (T) : crossTerm id s θ v T = 0 := by simp [crossTerm, hy]
  refine ⟨by simp [he], by rw [hc, abs_zero]; positivity, ?_, ?_⟩
  · intro T ht
    rw [he, scalar_energy s hx, div_le_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_right ht (sq_nonneg ‖v‖),
      mul_nonneg hp.le (sq_nonneg ‖v‖)]
  · intro T ht hT
    have hl : 0 ≤ log (exp 1 * n / T.card) := by
      apply log_nonneg
      rw [one_le_div (by positivity)]
      exact (show (T.card : ℝ) ≤ n by linarith).trans
        (le_mul_of_one_le_left hp.le (one_le_exp_iff.mpr zero_le_one))
    rw [hc, abs_zero]
    positivity

/-- All sign sequences, both signs of the signal, general real-valued output.
The assumption on responses is exact fit, so this is a noiseless example. -/
theorem sign_design_accuracy {s : Fin 65536 → Row 1} (hx : ∀ i, (s i).1 0 ^ 2 = 1)
    (θ : V 1) (hθ : ‖θ‖ ≤ 1) (hy : ∀ i, (s i).2 = ⟪(s i).1, θ⟫) :
    ballShell 4 (good id (1/100) 1 1 (1/512) (2 * (1/512))) 1 s
      {φ | 1/16 < ‖θ - φ‖} ≤ ENNReal.ofReal (1/16) := by
  have he (v : V 1) : √(energy s v .univ) = ‖v‖ := by
    rw [scalar_energy s hx, Finset.card_univ, Fintype.card_fin, mul_comm,
      mul_div_cancel_right₀ _ (by norm_num), Real.sqrt_sq (norm_nonneg _)]
  have ha := empirical_shell_accuracy (k := 32) (R := 4) (r := 1/1024)
    le_rfl zero_le_one (by norm_num) (by norm_num) zero_le_one
    (exact_fit_good (by decide) hx θ hy) (by norm_num) (by norm_num) (by linarith)
    (fun φ hφ => by
      rw [he]
      rw [Metric.mem_closedBall, dist_comm, dist_eq_norm] at hφ
      linarith)
  have hc : 4 * deletionCost 1 1 (1/512) (2*(1/512)) 65536 32 ≤ 1/16 := by
    unfold deletionCost
    rw [show exp 1 * (65536:ℕ) / (32:ℕ) = exp 1 * 2^11 by norm_num; ring,
      log_mul (exp_pos _).ne' (by norm_num), log_exp, log_pow]
    have hl : log 2 ≤ 1 := (log_le_iff_le_exp (by norm_num)).mpr (by linarith [exp_one_gt_d9])
    norm_num
    linarith
  refine (measure_mono ?_).trans (ha.trans (ENNReal.ofReal_le_ofReal ?_))
  · intro φ hφ
    exact lt_of_le_of_lt hc (by rw [he]; exact hφ)
  · have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (show 2 ≤ exp 1 by linarith [exp_one_gt_d9]) 16
    rw [← exp_natCast_mul] at hh
    norm_num at hh ⊢
    rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
    linarith
end SpecAuditWitnesses

section Logistic

def softplus (t : ℝ) := log (1 + exp t)

theorem softplus_derivative (t : ℝ) : HasDerivAt softplus (sigmoid t) t := by
  have he := ((Real.hasDerivAt_exp t).const_add 1).log (by positivity)
  convert he using 1
  · rfl
  rw [sigmoid_def, exp_neg]
  have := exp_pos t
  field_simp
  ring

theorem softplus_gradient : deriv softplus = sigmoid :=
  funext fun t => (softplus_derivative t).deriv

theorem logistic_curvature {x B : ℝ} (hx : |x| ≤ B + 1) :
    sigmoid (-(B+1)) ^ 2 ≤ deriv (deriv softplus) x := by
  rw [softplus_gradient, deriv_sigmoid]
  dsimp only
  rw [← sigmoid_neg, sq]
  rw [abs_le] at hx
  exact mul_le_mul (sigmoid_le hx.1) (sigmoid_le (by linarith)) (sigmoid_nonneg _)
    (sigmoid_nonneg _)

variable [MeasurableSpace X] [MeasurableSpace Y]

/-- The probability assumptions here concern the population design alone.
The sample laws ρ may include any response channel. The normalized projection
z is needed only for a nonzero displacement. -/
theorem logistic_design_lower {M : (Fin n → X) → Measure (ℝ × V d)}
    (h : ProbPureDP M HammingAdj ε) (x₀ : Fin n → X) {R α K B : ℝ}
    (hR : 0 < R) (hα : 0 < α) (ha : α ≤ 1 / 4) (hK : 0 < K)
    (ρ : V d → Measure (Fin n → X)) [∀ u, IsProbabilityMeasure (ρ u)]
    (ν : V d → Measure Y) [∀ u, IsProbabilityMeasure (ν u)]
    (t : V d → Y → ℝ) (z : V d → ℝ × V d → Y → ℝ)
    (ht : ∀ u, Measurable (t u)) (hz : ∀ u p, Measurable (z u p))
    (htail : ∀ u ∈ Metric.closedBall (0 : V d) 1,
      (ν u).real {y | B < |t u y|} ≤ 1 / (256 * K^4))
    (design : ∀ u ∈ Metric.closedBall (0 : V d) 1, ∀ p, 0 < shearLoss R 1 u p →
      (∫ y, z u p y ^ 2 ∂ν u) = 1 ∧
      Integrable (fun y => exp (z u p y ^ 2 / K ^ 2)) (ν u) ∧
      (∫ y, exp (z u p y ^ 2 / K ^ 2) ∂ν u) ≤ 2 ∧
      Integrable (fun y => excess softplus (t u y) (√(shearLoss R 1 u p) * z u p y)) (ν u))
    (acc : ∀ u ∈ Metric.closedBall (0 : V d) 1, ENNReal.ofReal (3/4) ≤
      ∫⁻ s, M s {p | (∫ y, excess softplus (t u y) (√(shearLoss R 1 u p) * z u p y) ∂ν u)
        ≤ sigmoid (-(B+1))^2 / (512*K^4) * α^2} ∂ρ u) :
    log (3/4) + d * log (1 * R / (4 * α)) ≤ n * ε := by
  apply multidimensional_lower h x₀ one_pos hR hα ha ρ
  intro u hu
  apply (acc u hu).trans
  apply lintegral_mono
  intro s
  apply measure_mono
  intro p hp
  change shearLoss R 1 u p ≤ α^2
  by_contra! hbad
  have pos := (sq_pos_of_pos hα).trans hbad
  obtain ⟨iso, hi, hsg, hi'⟩ := design u hu p pos
  have hψ : Differentiable ℝ softplus := fun x => (softplus_derivative x).differentiableAt
  have hl := population_excess (ν u) hψ (by rw [softplus_gradient]; exact sigmoid_monotone)
    (by rw [softplus_gradient]; exact differentiable_sigmoid) (sq_nonneg (sigmoid (-(B+1))))
    (Real.sqrt_nonneg (shearLoss R 1 u p)) (fun _ hx => logistic_curvature hx)
    (z u p) (t u) (hz u p) (ht u) hK iso hi hsg (htail u hu) hi'
  have cp : 0 < sigmoid (-(B+1)) ^ 2 / (512*K^4) := by
    have := sigmoid_pos (-(B+1))
    positivity
  have hw := le_of_mul_le_mul_left (hl.trans hp) cp
  rw [Real.sq_sqrt pos.le] at hw
  have hs : α < √(shearLoss R 1 u p) := by
    nlinarith [Real.sq_sqrt pos.le, Real.sqrt_nonneg (shearLoss R 1 u p)]
  exact (not_lt_of_ge hw) (lt_min hbad (by nlinarith))
end Logistic

section Reconstruction
variable {L m : ℕ}

def reassemble (a : Fin d → ℝ) (k : Fin L → ℕ) (idx : ∀ j, Fin (k j) → Fin d)
    (out : V d × (∀ j, V (k j))) : V d :=
  out.1 + ∑ j, ∑ i : Fin (k j),
    (a (idx j i) * out.2 j i) • (PiLp.single 2 (idx j i) (1:ℝ) : V d)

theorem reassemble_measurable (a : Fin d → ℝ) (k : Fin L → ℕ) (idx : ∀ j, Fin (k j) → Fin d) :
    Measurable (reassemble a k idx) := by
  unfold reassemble
  apply Measurable.add measurable_fst
  apply Finset.measurable_sum
  intro j _
  apply Finset.measurable_sum
  intro i _
  fun_prop

def spectralEstimator (n m : ℕ) (k : Fin L → ℕ) (a : Fin d → ℝ)
    (idx : ∀ j, Fin (k j) → Fin d) (e α threshold : Fin L → ℝ) (η C Γ σ ε : ℝ)
    (s : Fin (n+m) → Row d) :=
  ((coarse a Γ σ η C ε (fun i : Fin n => s (Fin.castAdd m i))).bind
    (fun θ => jointRefinement k a idx e α threshold η C (√2 * σ) θ
      (fun i : Fin m => s (Fin.natAdd n i)))).map (reassemble a k idx)

theorem spectralEstimator_private (n m : ℕ) (k : Fin L → ℕ) (a : Fin d → ℝ)
    (idx : ∀ j, Fin (k j) → Fin d) (e α threshold : Fin L → ℝ) (η C : ℝ)
    {Γ σ : ℝ} (hΓ : 1 ≤ Γ) (hσ : 0 < σ) (he : ∀ j, 0 ≤ e j) (hs : ∑ j, e j ≤ ε) :
    ProbPureDP (spectralEstimator n m k a idx e α threshold η C Γ σ ε) HammingAdj ε := by
  have hp := spectral_split_private (n := n) (m := m) k a idx e α threshold η C hΓ hσ he hs
  have hi := hp.1
  have hm := reassemble_measurable a k idx
  exact ⟨fun s => ⟨by
    unfold spectralEstimator
    rw [Measure.map_apply hm .univ, preimage_univ]
    exact (hi s).measure_univ⟩, hp.2.1, hp.2.2.postprocess_map hm⟩

/-- Block zero is the tail. The other coordinates are the dyadic bands in order. -/
def bands (L : ℕ) (a : Fin d → ℝ) (A : ℝ) : Fin (L+1) → Finset (Fin d) :=
  Fin.cons (Finset.univ.filter fun i => a i ≤ (2:ℝ)⁻¹ ^ L * A)
    (fun j => Finset.univ.filter fun i =>
      (2:ℝ)⁻¹ ^ (j.val+1) * A < a i ∧ a i ≤ (2:ℝ)⁻¹ ^ j.val * A)

def bandEstimator (n m L : ℕ) (a : Fin d → ℝ) (A : ℝ) (α : Fin (L+1) → ℝ)
    (threshold η C Γ σ ε : ℝ) :=
  let B := bands L a A
  let k := fun j => (B j).card
  spectralEstimator n m k a (fun j => (B j).orderEmbOfFin rfl)
    (Fin.cons (ε/2) (budget (fun j : Fin L => k j.succ) ε))
    α (Fin.cons 0 (fun _ => threshold)) η C Γ σ ε

theorem bandEstimator_private (n m L : ℕ) (a : Fin d → ℝ) (A : ℝ)
    (α : Fin (L+1) → ℝ) (threshold η C : ℝ) {Γ σ : ℝ}
    (hΓ : 1 ≤ Γ) (hσ : 0 < σ) (hε : 0 ≤ ε) :
    ProbPureDP (bandEstimator n m L a A α threshold η C Γ σ ε) HammingAdj ε := by
  unfold bandEstimator
  apply spectralEstimator_private _ _ _ _ _ _ _ _ _ _ hΓ hσ _ (tail_budget _ hε)
  intro j
  cases j using Fin.cases with
  | zero => rw [Fin.cons_zero]; positivity
  | succ i => rw [Fin.cons_succ]; exact budget_nonneg _ hε i
end Reconstruction

section SpecAuditWitnesses
theorem split_spectrum_witness :
    ProbPureDP (bandEstimator 512 512 3 ![1,1/2,1/16] 1
      (fun _ => 1/16) 4 (1/100) 4 1 1 1) HammingAdj 1 :=
  bandEstimator_private _ _ _ _ _ _ _ _ _ le_rfl one_pos zero_le_one
end SpecAuditWitnesses

theorem unbounded_signal_lower {δ : ℝ} [MeasurableSpace X] {M : (Fin n → X) → Measure ℝ}
    (h : ProbApproxDP M HammingAdj ε δ) (hε : 0 < ε) (hδ : 0 < δ)
    (x₀ : Fin n → X) (ρ : ℕ → Measure (Fin n → X)) [∀ j, IsProbabilityMeasure (ρ j)]
    (acc : ∀ j, ENNReal.ofReal (3/4) ≤ ∫⁻ s, M s {w | |w - 2^j| ≤ 1/4} ∂ρ j) :
    log (1 + 3 * ε / (4 * δ)) / ε ≤ n := by
  apply unbounded_scale_lower h hε hδ x₀ ρ
  intro j
  apply (acc j).trans
  apply lintegral_mono
  intro s
  apply measure_mono
  intro w hw
  have hp := one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := j)
  change |w - (2:ℝ)^j| ≤ 1/4 at hw
  constructor <;> linarith [abs_le.mp hw]

theorem gated_regression_private {Γ κ σ : ℝ} (hΓ : 1 ≤ Γ) (hκ : 1 ≤ κ) (hσ : 0 < σ)
    (η C α : ℝ) (hε : 0 ≤ ε) :
    ProbPureDP (gatedEstimator (n := n) (d := d)
      (ballShell (2 * ((Γ + 1) * √κ * σ)) (good id η C σ (1/16 * σ / 2) (1/16 * σ)) ε)
      (ballShell (2 * ((Γ + 1) * √κ * σ)) (good id η C σ (α * σ / 2) (α * σ)) ε)
      η σ ε) HammingAdj ε :=
  gated_private _ _ _ _ (regression_private hΓ hκ hσ _ _ _ hε)
    (regression_private hΓ hκ hσ _ _ _ hε)


section BoundedRegression
open DPTheory.HG06

variable {Ω : Type} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {ν : Measure Ω} [IsProbabilityMeasure ν] {K σ τ α β R : ℝ}

/-- The statistical sample threshold for tolerance τ. -/
def designSamples (d : ℕ) (K σ τ β : ℝ) : ℕ :=
  ⌈max 1 (max (16384*K^4*pubV d β) ((16*σ/τ)^2*pubV d β))⌉₊

/- Two simultaneous net tests, for the Gram matrix and the normalized score. -/
set_option maxHeartbeats 1000000 in
private theorem regression_net {row : Ω → GLMRow d} {z : Ω → ℝ}
    (iso : ∀ u v, ∫ w, dotProduct u (row w).1 * dotProduct v (row w).1 ∂ν =
      dotProduct u v)
    (center : ∀ u, ∫ w, z w * dotProduct u (row w).1 ∂ν = 0)
    (bound : ∀ w, eucNorm (row w).1 ≤ K) (noise : ∀ w, |z w| ≤ 1)
    (hK : 1 ≤ K) (hb : 0 < β) (hb' : β ≤ 1)
    (hn' : 1 ≤ n) (hnV : 16384*K^4*pubV d β ≤ n) :
    iidRows ν n {w | (∀ v, eucNorm ((gramError (row ∘ w)).mulVec v) ≤ 1/4 * eucNorm v) ∧
      eucNorm ((n:ℝ)⁻¹ • ∑ i, z (w i) • (row (w i)).1) ≤ 4 * √(pubV d β / n)}ᶜ ≤
      ENNReal.ofReal (β/16) := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr hn'
  have hH : 0 < pubH β := by
    unfold pubH
    exact Nat.cast_pos.mpr (Nat.ceil_pos.mpr (div_pos
      (log_pos ((one_lt_div hb).mpr (by linarith))) (by linarith [log_two_gt_d9])))
  have hExp : exp (-pubH β) ≤ β/64 := by
    have hl : log (64/β) ≤ pubH β * log 2 :=
      (div_le_iff₀ (by linarith [log_two_gt_d9] : 0 < log 2)).mp (Nat.le_ceil _)
    have hh : 64/β ≤ exp (pubH β) := (log_le_iff_le_exp (by positivity)).mp
      (hl.trans (mul_le_of_le_one_right hH.le (by linarith [log_two_lt_d9])))
    rw [exp_neg]
    simpa only [inv_div] using inv_anti₀ (by positivity) hh
  have hV : 0 < pubV d β := by unfold pubV; positivity
  let t := Real.sqrt (pubV d β / n)
  have ht : 0 < t := by unfold t; positivity
  have ht2 : (n:ℝ)*t^2 = pubV d β := by
    rw [show t^2 = _ from Real.sq_sqrt (by positivity : 0 ≤ pubV d β / n), mul_div_cancel₀ _ hn.ne']
  have hsmall : t*K^2 ≤ 1/128 := by
    have hh : (128*(t*K^2))^2 ≤ 1 := by
      apply le_of_mul_le_mul_left _ hn
      rw [mul_one]
      calc
        _ = 16384*K^4*((n:ℝ)*t^2) := by ring
        _ ≤ _ := by rwa [ht2]
    nlinarith
  obtain ⟨N,hc,hu,cover⟩ := exists_quarter_net d
  have hproj (u) (h : u ∈ N) (w) : |dotProduct u (row w).1| ≤ K := by
    apply (dotProduct_abs_le_eucNorm _ _).trans
    rw [hu u h, one_mul]
    exact bound w
  let g := fun (u : Fin d → ℝ) (w : Ω) => z w * dotProduct u (row w).1
  let q := fun (p : (Fin d → ℝ) × (Fin d → ℝ)) (w : Ω) =>
    (dotProduct p.1 (row w).1 * dotProduct p.2 (row w).1 - dotProduct p.1 p.2) / (2*K^2)
  have hg := iid_bernstein_net (ν := ν) N g ht hn' ht2 hExp hH.le
    (hc.trans (Nat.pow_le_pow_right (by norm_num) (by omega : d ≤ 2*d)))
  have hg' : (iidRows ν n).real {w | ∃ i ∈ N, 3*t < |(n:ℝ)⁻¹ * ∑ j, g i (w j)|} ≤ β/32 := by
    refine hg ?_ (fun u _ => center u) ?_
    · intro u h w
      dsimp [g]
      rw [abs_mul, abs_mul, abs_of_pos ht]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul (noise w) (hproj u h w)
        (abs_nonneg _) zero_le_one) ht.le).trans ?_
      nlinarith [mul_le_mul_of_nonneg_left (show K ≤ K^2 by nlinarith) ht.le]
    · intro u h
      have hh := iso u u
      rw [← show sqNorm u = dotProduct u u from rfl, ← eucNorm_sq, hu u h, one_pow] at hh
      refine le_trans (integral_mono Integrable.of_finite Integrable.of_finite ?_) hh.le
      intro w
      dsimp [g]
      rw [mul_pow, ← sq (dotProduct u _)]
      exact mul_le_of_le_one_left (sq_nonneg _) (by
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (noise w))
  have hqabs (p) (hp : p ∈ N ×ˢ N) (w) : |q p w| ≤ 1 := by
    obtain ⟨hu', hv'⟩ := Finset.mem_product.mp hp
    unfold q
    rw [abs_div, abs_of_pos (by positivity : 0 < 2*K^2), div_le_iff₀ (by positivity)]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have h1 := mul_le_mul (hproj _ hu' w) (hproj _ hv' w) (abs_nonneg _) (by linarith)
    have h2 := dotProduct_abs_le_eucNorm p.1 p.2
    rw [hu _ hu', hu _ hv'] at h2
    nlinarith
  have hc' : (N ×ˢ N).card ≤ 9 ^ (2*d) := by
    rw [Finset.card_product, two_mul, pow_add]
    exact Nat.mul_le_mul hc hc
  have hq : (iidRows ν n).real {w | ∃ i ∈ N ×ˢ N, 3*t < |(n:ℝ)⁻¹ * ∑ j, q i (w j)|} ≤ β/32 := by
    refine iid_bernstein_net _ _ ht hn' ht2 hExp hH.le hc' ?_ ?_ ?_
    · intro p hp w
      rw [abs_mul, abs_of_pos ht]
      exact (mul_le_of_le_one_right ht.le (hqabs p hp w)).trans
        (by nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ hK (n := 2)) ht.le])
    · intro p _
      unfold q
      rw [integral_div, integral_sub Integrable.of_finite Integrable.of_finite,
        iso, integral_const, probReal_univ, one_smul, sub_self, zero_div]
    · intro p hp
      have hh := integral_mono (μ := ν) (f := fun w => q p w ^ 2)
        (g := fun _ => (1:ℝ)) Integrable.of_finite Integrable.of_finite
        (fun w => by dsimp; rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hqabs p hp w))
      simpa only [integral_const, probReal_univ, one_smul] using hh
  rw [← ENNReal.ofReal_toReal (measure_ne_top (iidRows ν n) _)]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) ((measureReal_union_le _ _).trans
    ((add_le_add hg' hq).trans (by linarith)))
  intro w hw
  by_contra he
  apply hw
  simp only [Set.mem_union, Set.mem_ofPred_eq] at he
  push Not at he
  constructor
  · apply matrix_bound_of_net cover
    · exact (isHermitian_smul _ (gramSet_isHermitian _ _)).sub Matrix.isHermitian_one
    intro x hxy y hy
    have hh := he.2 (x,y) (Finset.mem_product.mpr ⟨hxy,hy⟩)
    have heq : dotProduct x ((gramError (row ∘ w)).mulVec y) =
        ((n:ℝ)⁻¹ * ∑ j, q (x,y) (w j)) * (2*K^2) := by
      simp only [gramError, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, gramSet, Matrix.sum_mulVec,
        outerProd_mulVec, dotProduct_sum, Function.comp_apply, q, ← Finset.sum_div,
        Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
      simp_rw [dotProduct_comm (row _).1 y, mul_comm (dotProduct y (row _).1) (dotProduct x (row _).1)]
      field_simp
    rw [heq, abs_mul, abs_of_pos (by positivity : 0 < 2*K^2)]
    exact (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ 2*K^2)).trans (by linarith)
  · refine (eucNorm_of_net cover (show 0 ≤ 3*t by positivity) ?_).trans
      (show 4/3*(3*t) ≤ 4*t by linarith)
    intro x hx
    simp only [dotProduct_smul, smul_eq_mul, dotProduct_sum]
    exact he.1 x hx

/-- Population assumptions on one draw. Orthogonality of the noise to the
features suffices, including for conditionally centered bounded noise. -/
structure IsotropicRegression (ν : Measure Ω) (row : Ω → Row d) (θ : V d)
    (K σ : ℝ) : Prop where
  iso : ∀ u v : V d, ∫ w, ⟪(row w).1, u⟫ * ⟪(row w).1, v⟫ ∂ν = ⟪v, u⟫
  centered : ∀ v : V d, ∫ w, ((row w).2 - ⟪(row w).1, θ⟫) * ⟪(row w).1, v⟫ ∂ν = 0
  bounded : ∀ w, ‖(row w).1‖ ≤ K
  noise : ∀ w, |(row w).2 - ⟪(row w).1, θ⟫| ≤ σ

def covarianceControl (s : Fin n → Row d) : Prop :=
  ∀ v, ‖v‖^2 / 2 ≤ energy s v .univ ∧ energy s v .univ ≤ 2 * ‖v‖^2

private lemma norm_transfer {s : Fin n → Row d} (hc : covarianceControl s) (v : V d) :
    ‖v‖ ≤ 2 * √(energy s v .univ) := by
  nlinarith [(hc v).1, sq_sqrt (energy_nonneg s v .univ), sqrt_nonneg (energy s v .univ)]

private lemma subset_tests {s : Fin n → Row d} {θ : V d}
    (hn : 0 < (n:ℝ)) (hK : 1 ≤ K) (hσ : 0 < σ) (ht : 0 < τ)
    (hx : ∀ i, ‖(s i).1‖ ≤ K) (hy : ∀ i, |(s i).2 - ⟪(s i).1, θ⟫| ≤ σ)
    (hc : covarianceControl s)
    (hs : ∀ v, |crossTerm id s θ v .univ| ≤ τ/4 * ‖v‖) :
    good id (1/(8*K^2)) 1 (2*K*σ) (τ/2) τ θ s := by
  have hk : 0 < K := by linarith
  refine ⟨1, fun v => ⟨by norm_num; exact (hc v).1, (hs v).trans ?_, ?_, ?_⟩⟩
  · linarith [mul_le_mul_of_nonneg_left (norm_transfer hc v) ht.le]
  · intro T hT
    have hc' : (T.card:ℝ) * (8*K^2) ≤ n := by
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)] at hT
      exact hT
    have hsum : ∑ i ∈ T, ⟪(s i).1, v⟫ ^ 2 ≤ ∑ _i ∈ T, (K * ‖v‖)^2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hx i) (norm_nonneg _))) _
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    refine le_trans (b := ‖v‖^2 / 8) ?_ (by linarith [(hc v).1])
    rw [energy, div_le_iff₀ hn]
    linarith [mul_le_mul_of_nonneg_right hc' (sq_nonneg ‖v‖)]
  · intro T hT _
    have hl : 1 ≤ log (exp 1 * n / T.card) := by
      apply (le_log_iff_exp_le (by positivity)).mpr
      rw [le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (by simpa using T.card_le_univ) (exp_pos _).le
    have hsum : |∑ i ∈ T, ((s i).2 - ⟪(s i).1, θ⟫) * ⟪(s i).1, v⟫| ≤
        ∑ _i ∈ T, σ * (K * ‖v‖) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul]
      exact mul_le_mul (hy i) ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hx i) (norm_nonneg _))) (abs_nonneg _) hσ.le
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    rw [crossTerm, abs_div, abs_of_pos hn, one_mul]
    refine (div_le_div_of_nonneg_right hsum hn.le).trans ?_
    calc
      _ = (K*σ*(T.card/(n:ℝ))) * ‖v‖ := by ring
      _ ≤ (K*σ*(T.card/(n:ℝ))) * (2 * √(energy s v .univ)) :=
        mul_le_mul_of_nonneg_left (norm_transfer hc v) (by positivity)
      _ = (2*K*σ*(T.card/(n:ℝ))) * √(energy s v .univ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((le_mul_of_one_le_right (by positivity) hl).trans (le_add_of_nonneg_right ht.le))
        (sqrt_nonneg _)

private lemma coord_inner (x y : V d) : ⟪x,y⟫ = dotProduct y.ofLp x.ofLp := by
  simp [PiLp.inner_apply, dotProduct]

private lemma coord_norm (x : V d) : eucNorm x.ofLp = ‖x‖ := by
  rw [eucNorm, sqNorm, ← coord_inner, real_inner_self_eq_norm_sq, sqrt_sq (norm_nonneg _)]

variable {row : Ω → Row d} {θ : V d}

def designEvent (n : ℕ) (row : Ω → Row d) (θ : V d) (K σ τ : ℝ) : Set (Fin n → Ω) :=
  {w | good id (1/(8*K^2)) 1 (2*K*σ) (τ/2) τ θ (row ∘ w) ∧ covarianceControl (row ∘ w)}

set_option maxHeartbeats 800000 in
/-- Uniform empirical tests and a two-sided comparison with the identity
population second moment, for independent draws from a finite population. -/
theorem iid_design_good_high_prob (model : IsotropicRegression ν row θ K σ)
    (hK : 1 ≤ K) (hσ : 0 < σ) (ht : 0 < τ) (hb : 0 < β) (hb' : β ≤ 1)
    (hn : designSamples d K σ τ β ≤ n) :
    iidRows ν n (designEvent n row θ K σ τ)ᶜ ≤ ENNReal.ofReal (β/2) ∧
    1 - ENNReal.ofReal (β/2) ≤ iidRows ν n (designEvent n row θ K σ τ) := by
  obtain ⟨hn1, hnV, hnS⟩ := (max_le_iff.mp (Nat.ceil_le.mp hn)).imp_right max_le_iff.mp
  have hn0 : 0 < (n:ℝ) := by linarith
  let X : Ω → GLMRow d := fun w => ((row w).1.ofLp, (row w).2)
  let z := fun w => ((row w).2 - ⟪(row w).1, θ⟫) / σ
  have hi (u v) : ∫ w, dotProduct u (X w).1 * dotProduct v (X w).1 ∂ν =
      dotProduct u v := by
    simpa only [X, coord_inner, WithLp.ofLp_toLp] using model.iso (WithLp.toLp 2 u) (WithLp.toLp 2 v)
  have hz (u) : ∫ w, z w * dotProduct u (X w).1 ∂ν = 0 := by
    have hh := model.centered (WithLp.toLp 2 u)
    simp only [coord_inner] at hh
    simp only [z, X, coord_inner, div_mul_eq_mul_div, integral_div, hh, zero_div]
  have hnet := regression_net hi hz (fun w => by
    change eucNorm (row w).1.ofLp ≤ K
    rw [coord_norm]; exact model.bounded w) (fun w => by
      unfold z
      rw [abs_div, abs_of_pos hσ, div_le_iff₀ hσ, one_mul]
      exact model.noise w) hK hb hb' (by exact_mod_cast hn1 : 1 ≤ n) hnV
  have hbad : iidRows ν n (designEvent n row θ K σ τ)ᶜ ≤ ENNReal.ofReal (β/2) := by
    refine le_trans (measure_mono (compl_subset_compl.mpr ?_))
      (hnet.trans (ENNReal.ofReal_le_ofReal (by linarith)))
    rintro w ⟨hg, hs⟩
    have hc : covarianceControl (row ∘ w) := by
      intro v
      have hh := (dotProduct_abs_le_eucNorm v.ofLp _).trans
        (mul_le_mul_of_nonneg_left (hg v.ofLp) (eucNorm_nonneg _))
      change |quadForm (gramError (X ∘ w)) v.ofLp| ≤ _ at hh
      rw [gramError, quadForm_sub, quadForm_one, quadForm_smul, gramSet, quadForm_sum,
        ← eucNorm_sq, coord_norm] at hh
      simp only [quadForm_outerProd, Function.comp_apply, X] at hh
      simp_rw [dotProduct_comm (row _).1.ofLp v.ofLp, ← coord_inner] at hh
      simp only [energy, Function.comp_apply, div_eq_inv_mul]
      constructor <;> linarith [(abs_le.mp hh).1, (abs_le.mp hh).2, sq_nonneg ‖v‖]
    refine ⟨subset_tests hn0 hK hσ ht (fun i => model.bounded _) (fun i => model.noise _) hc ?_, hc⟩
    intro v
    have hsmall : σ * (4 * √(pubV d β / n)) ≤ τ/4 := by
      have hv : 0 ≤ pubV d β := by unfold pubV pubH; positivity
      have hsq : (16*σ*√(pubV d β / n))^2 ≤ τ^2 := by
        rw [mul_pow, sq_sqrt (by positivity)]
        field_simp at hnS ⊢
        nlinarith
      nlinarith
    have hh := (dotProduct_abs_le_eucNorm v.ofLp _).trans
      (mul_le_mul_of_nonneg_left hs (eucNorm_nonneg _))
    rw [coord_norm] at hh
    have he : crossTerm id (row ∘ w) θ v .univ =
        σ * dotProduct v.ofLp ((n:ℝ)⁻¹ • ∑ i, z (w i) • (X (w i)).1) := by
      simp only [crossTerm, id, Function.comp_apply, dotProduct_smul, dotProduct_sum,
        smul_eq_mul, X, coord_inner, z, div_mul_eq_mul_div, ← Finset.sum_div]
      field_simp
    rw [he, abs_mul, abs_of_pos hσ]
    exact (mul_le_mul_of_nonneg_left hh hσ.le).trans (by
      linarith [mul_le_mul_of_nonneg_right hsmall (norm_nonneg v)])
  refine ⟨hbad, ?_⟩
  have he := prob_compl_eq_one_sub (μ := iidRows ν n)
    (s := (designEvent n row θ K σ τ)ᶜ) (Set.toFinite _).measurableSet
  rw [compl_compl] at he
  rw [he]
  exact tsub_le_tsub_left hbad _

/-- The edit distance needed to absorb the volume ratio and confidence cost. -/
def shellEdits (d : ℕ) (R τ ε β : ℝ) : ℕ :=
  ⌈log ((R / (τ/4))^d / (β/4)) / (ε/2)⌉₊

/-- Sufficient sample size for population root mean squared prediction error α.
The second term uses the elementary bound log(e x) ≤ 2 √x for x positive. -/
def regressionSamples (d : ℕ) (R K σ ε α β : ℝ) : ℕ :=
  let τ := α/32
  max (designSamples d K σ τ β)
    ⌈(shellEdits d R τ ε β : ℝ) * (max (4*K) (4*K*σ/τ))^2⌉₊

private lemma shell_budget (hR : 0 < R) (ht : 0 < τ) (he : 0 < ε) (hb : 0 < β) :
    (R / (τ/4))^d * exp (-(ε/2) * shellEdits d R τ ε β) ≤ β/4 := by
  let k := shellEdits d R τ ε β
  have hh : log ((R / (τ/4))^d / (β/4)) ≤ (k:ℝ) * (ε/2) :=
    (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  rw [neg_mul, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), mul_comm (β/4),
    ← div_le_iff₀ (by positivity : 0 < β/4), mul_comm (ε/2)]
  exact (log_le_iff_le_exp (by positivity)).mp hh

private lemma edit_cost_bound {k : ℕ} (hn : 0 < (n:ℝ)) (hK : 1 ≤ K) (hσ : 0 < σ)
    (ht : 0 < τ) (hk : (k:ℝ) * (max (4*K) (4*K*σ/τ))^2 ≤ n) :
    (k:ℝ) ≤ 1/(8*K^2) * n ∧ 4 * deletionCost 1 (2*K*σ) τ (2*τ) n k ≤ 16*τ := by
  have hp : 0 < K := by linarith
  constructor
  · rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg k)) hk
    nlinarith [le_max_left (4*K) (4*K*σ/τ)]
  by_cases h : k = 0
  · simp [deletionCost, h]
    linarith
  have hk0 : 0 < (k:ℝ) := by positivity
  have hl : log (exp 1 * n / k) ≤ 2 * √((n:ℝ)/k) := by
    rw [mul_div_assoc, log_mul (exp_pos _).ne' (by positivity), log_exp]
    have hh := log_le_sub_one_of_pos (by positivity : 0 < √((n:ℝ)/k))
    rw [log_sqrt (by positivity)] at hh
    linarith
  have hm : 4*K*σ/τ ≤ √((n:ℝ)/k) := by
    refine le_trans (le_max_right (4*K) _) ?_
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ hk0, mul_comm]
    exact hk
  have hu : 2*K*σ*(k/(n:ℝ)) * log (exp 1 * n / k) ≤ τ := by
    refine (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2*K*σ*(k/(n:ℝ)))).trans ?_
    calc
      _ = (4*K*σ) * (√((n:ℝ)/k) * (k/n : ℝ)) := by ring
      _ ≤ (√((n:ℝ)/k) * τ) * (√((n:ℝ)/k) * (k/n : ℝ)) :=
        mul_le_mul_of_nonneg_right ((div_le_iff₀ ht).mp hm) (by positivity)
      _ = τ := by
        rw [mul_mul_mul_comm, ← sq, sq_sqrt (by positivity)]
        field_simp
  unfold deletionCost
  linarith

/-- Population squared prediction error relative to the true linear predictor. -/
def predictionRisk (ν : Measure Ω) (row : Ω → Row d) (θ φ : V d) :=
  ∫ w, ⟪(row w).1, θ - φ⟫ ^ 2 ∂ν

omit [Finite Ω] [MeasurableSingletonClass Ω] [IsProbabilityMeasure ν] in
theorem predictionRisk_eq (model : IsotropicRegression ν row θ K σ) (φ : V d) :
    predictionRisk ν row θ φ = ‖θ - φ‖^2 := by
  simpa only [predictionRisk, sq, real_inner_self_eq_norm_sq] using model.iso (θ-φ) (θ-φ)

/-- Public tuning depends on the bounds, never on the population or signal. -/
def regressionShell (R K σ ε α : ℝ) : (Fin n → Row d) → Measure (V d) :=
  ballShell R (good id (1/(8*K^2)) 1 (2*K*σ) (α/32) (2*(α/32))) ε

set_option maxHeartbeats 600000 in
/-- Worst-case row-replacement privacy and population accuracy under the
joint randomness of the sample and the very same continuous shell. -/
theorem pure_dp_regression_end_to_end (model : IsotropicRegression ν row θ K σ)
    (hK : 1 ≤ K) (hσ : 0 < σ) (he : 0 < ε) (ha : 0 < α) (hb : 0 < β) (hb' : β ≤ 1)
    (hR : ‖θ‖ + α/32/4 ≤ R) (hn : regressionSamples d R K σ ε α β ≤ n) :
    let M := regressionShell (n := n) (d := d) R K σ ε α
    let law := (iidRows ν n).bind (fun w => M (row ∘ w))
    ProbPureDP M HammingAdj ε ∧ Measurable M ∧ IsProbabilityMeasure law ∧
      law {φ | α^2 < predictionRisk ν row θ φ} ≤ ENNReal.ofReal β ∧
      1 - ENNReal.ofReal β ≤ law {φ | predictionRisk ν row θ φ ≤ α^2} := by
  let τ := α/32
  have ht : 0 < τ := by unfold τ; positivity
  have hr : 0 < R := by linarith [norm_nonneg θ]
  have hp : 0 < K := by linarith
  obtain ⟨hnD, hnE⟩ := max_le_iff.mp hn
  have hn0 : 0 < (n:ℝ) := by linarith [(max_le_iff.mp (Nat.ceil_le.mp hnD)).1]
  have hu := (iid_design_good_high_prob model hK hσ ht hb hb' hnD).1
  let M := regressionShell (n := n) (d := d) R K σ ε α
  have hd : ProbPureDP M HammingAdj ε := ballShell_private hr _ he.le
  let E := {φ | α^2 < predictionRisk ν row θ φ}
  have hm : MeasurableSet E := by
    simp only [E, predictionRisk_eq model]
    exact measurableSet_lt measurable_const (by fun_prop)
  have hk := edit_cost_bound hn0 hK hσ ht (Nat.ceil_le.mp hnE)
  have hη : 1/(8*K^2) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; nlinarith
  have hcond (w) (hw : w ∈ designEvent n row θ K σ τ) :
      M (row ∘ w) E ≤ ENNReal.ofReal (β/4) := by
    obtain ⟨hg,hc⟩ := hw
    have hball (φ) (hφ : φ ∈ Metric.closedBall θ (τ/4)) :
        √(energy (row ∘ w) (θ-φ) .univ) ≤ τ/2 := by
      rw [Metric.mem_closedBall, dist_comm, dist_eq_norm] at hφ
      apply sqrt_le_iff.mpr
      exact ⟨by positivity, (hc _).2.trans (by
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) hφ 2])⟩
    have hh := empirical_shell_accuracy le_rfl (by positivity) ht.le hη he.le hg
      hk.1 (by positivity) hR hball
    refine (measure_mono ?_).trans (hh.trans (ENNReal.ofReal_le_ofReal (shell_budget hr ht he hb)))
    intro φ hφ
    change α^2 < predictionRisk ν row θ φ at hφ
    rw [predictionRisk_eq model] at hφ
    have hdist : α < ‖θ-φ‖ := by nlinarith [norm_nonneg (θ-φ)]
    exact lt_of_le_of_lt hk.2 (by
      unfold τ
      linarith [norm_transfer hc (θ-φ)])
  obtain ⟨hl, hf, hs⟩ := bind_failure_bound (K := fun w => M (row ∘ w))
    (measurable_of_finite _).aemeasurable (fun _ => hd.1 _) (Set.toFinite _).measurableSet
    hm hb.le (hu.trans (ENNReal.ofReal_le_ofReal (by linarith))) hcond
  refine ⟨hd, shell_measurable continuous_id _ _ _ _ _ _ _, hl, hf, ?_⟩
  simpa only [E, Set.compl_ofPred, not_lt] using hs

/-- A random sign feature and independent random sign noise, with unit slope. -/
def signNoiseRow (w : Bool × Bool) : Row 1 :=
  (WithLp.toLp 2 (fun _ => designSign w.1), designSign w.1 + designSign w.2)

def unitSlope : V 1 := WithLp.toLp 2 (fun _ => 1)

private lemma signNoise_model :
    IsotropicRegression (signLaw.prod signLaw) signNoiseRow unitSlope 1 1 := by
  have hx (w) (v : V 1) : ⟪(signNoiseRow w).1, v⟫ = v 0 * designSign w.1 := by
    simp [signNoiseRow, coord_inner, dotProduct]
  have hy (w) : (signNoiseRow w).2 - ⟪(signNoiseRow w).1, unitSlope⟫ = designSign w.2 := by
    rw [hx]
    simp [signNoiseRow, unitSlope]
  constructor
  · intro u v
    have hh (w) : ⟪(signNoiseRow w).1, u⟫ * ⟪(signNoiseRow w).1, v⟫ = ⟪v,u⟫ := by
      rw [hx, hx, mul_mul_mul_comm, ← sq, binary_design_isotropic.2]
      simp [coord_inner, dotProduct]
    simp_rw [hh]
    simp
  · intro v
    simp_rw [hy, hx]
    rw [integral_prod _ Integrable.of_finite]
    simp only [integral_mul_const, binary_design_isotropic.1, zero_mul, integral_zero]
  · intro w
    have hh := real_inner_self_eq_norm_sq (signNoiseRow w).1
    rw [hx] at hh
    change designSign w.1 * designSign w.1 = _ at hh
    nlinarith [binary_design_isotropic.2 w.1]
  · intro w
    rw [hy]
    nlinarith [sq_abs (designSign w.2), binary_design_isotropic.2 w.2]

private lemma signNoise_samples :
    regressionSamples 1 2 1 1 1 (1/2) (1/4) ≤ 16777216 := by
  have hh : pubH (1/4) ≤ 8 := by
    unfold pubH
    rw [show (64:ℝ)/(1/4) = 2^8 by norm_num, log_pow, mul_div_cancel_right₀ _
      (by linarith [log_two_gt_d9] : log 2 ≠ 0)]
    norm_num
  have hv : pubV 1 (1/4) ≤ 11 := by unfold pubV; norm_num; linarith
  have hk : shellEdits 1 2 (1/2/32) 1 (1/4) ≤ 26 := by
    rw [shellEdits, Nat.ceil_le, show ((2:ℝ) / (1/2/32/4))^1 / (1/4/4) = 2^13 by norm_num,
      log_pow]
    norm_num
    linarith [log_two_lt_d9]
  have hk' : (shellEdits 1 2 (1/2/32) 1 (1/4) : ℝ) ≤ 26 := by exact_mod_cast hk
  unfold regressionSamples designSamples
  simp only [max_le_iff, Nat.ceil_le]
  norm_num
  constructor
  · constructor <;> linarith
  · linarith

/-- With ε = 1, the population prediction risk is at most 1/4 with
probability at least 3/4. The zero predictor has prediction risk one. -/
theorem witness_pure_dp_regression :
    let ν := signLaw.prod signLaw
    let M := regressionShell (n := 16777216) (d := 1) 2 1 1 1 (1/2)
    let law := (iidRows ν 16777216).bind (fun w => M (signNoiseRow ∘ w))
    ProbPureDP M HammingAdj 1 ∧ IsProbabilityMeasure law ∧
      predictionRisk ν signNoiseRow unitSlope 0 = 1 ∧
      1 - ENNReal.ofReal (1/4) ≤ law {φ |
        predictionRisk ν signNoiseRow unitSlope φ ≤ 1/4 ∧
        predictionRisk ν signNoiseRow unitSlope φ < predictionRisk ν signNoiseRow unitSlope 0} := by
  have ht : ‖unitSlope‖ = 1 := by
    rw [← coord_norm]
    norm_num [unitSlope, eucNorm, sqNorm, dotProduct]
  have hzero := predictionRisk_eq signNoise_model 0
  rw [sub_zero, ht, one_pow] at hzero
  obtain ⟨hd, _, hp, _, hs⟩ := pure_dp_regression_end_to_end signNoise_model
    le_rfl zero_lt_one zero_lt_one (by norm_num) (by norm_num) (by norm_num)
    (by rw [ht]; norm_num) signNoise_samples
  refine ⟨hd, hp, hzero, hs.trans (measure_mono ?_)⟩
  intro φ hφ
  simp only [Set.mem_ofPred_eq, hzero] at hφ ⊢
  constructor <;> linarith

end BoundedRegression

end DPTheory.DesignAdaptive
end
end

#print axioms DPTheory.DesignAdaptive.shell_private
#print axioms DPTheory.DesignAdaptive.shell_measurable
#print axioms DPTheory.DesignAdaptive.shell_tail
#print axioms DPTheory.DesignAdaptive.regression_private
#print axioms DPTheory.DesignAdaptive.linear_complete
#print axioms DPTheory.DesignAdaptive.linear_soundness
#print axioms DPTheory.DesignAdaptive.empirical_shell_accuracy
#print axioms DPTheory.DesignAdaptive.localization_tail
#print axioms DPTheory.DesignAdaptive.two_stage_private
#print axioms DPTheory.DesignAdaptive.scalar_lower
#print axioms DPTheory.DesignAdaptive.shear_bounds
#print axioms DPTheory.DesignAdaptive.multidimensional_lower
#print axioms DPTheory.DesignAdaptive.unbounded_scale_lower
#print axioms DPTheory.DesignAdaptive.unbounded_signal_lower
#print axioms DPTheory.DesignAdaptive.risk_lower
#print axioms DPTheory.DesignAdaptive.gated_regression_private
#print axioms DPTheory.DesignAdaptive.lapGate_errors
#print axioms DPTheory.DesignAdaptive.far_gate
#print axioms DPTheory.DesignAdaptive.gate_conversion
#print axioms DPTheory.DesignAdaptive.global_coercivity
#print axioms DPTheory.DesignAdaptive.anti_concentration
#print axioms DPTheory.DesignAdaptive.population_excess
#print axioms DPTheory.DesignAdaptive.glm_private
#print axioms DPTheory.DesignAdaptive.logistic_design_lower
#print axioms DPTheory.DesignAdaptive.logistic_scale_counterexample
#print axioms DPTheory.DesignAdaptive.spectral_trace
#print axioms DPTheory.DesignAdaptive.dyadic_cost
#print axioms DPTheory.DesignAdaptive.spectral_split_private
#print axioms DPTheory.DesignAdaptive.bandEstimator_private
#print axioms DPTheory.DesignAdaptive.cosine_stein_lower
#print axioms DPTheory.DesignAdaptive.signed_transfer
#print axioms DPTheory.DesignAdaptive.zero_rejected
#print axioms DPTheory.DesignAdaptive.ols_rejected
#print axioms DPTheory.DesignAdaptive.independent_rejected
#print axioms DPTheory.DesignAdaptive.regression_gate_witness
#print axioms DPTheory.DesignAdaptive.logistic_witness
#print axioms DPTheory.DesignAdaptive.scalar_witness
#print axioms DPTheory.DesignAdaptive.scalar_scale_witness
#print axioms DPTheory.DesignAdaptive.plane_scale_witness
#print axioms DPTheory.DesignAdaptive.sign_design_accuracy
#print axioms DPTheory.DesignAdaptive.spectrum_witness
#print axioms DPTheory.DesignAdaptive.split_spectrum_witness

#print axioms DPTheory.DesignAdaptive.iid_design_good_high_prob
#print axioms DPTheory.DesignAdaptive.predictionRisk_eq
#print axioms DPTheory.DesignAdaptive.pure_dp_regression_end_to_end
#print axioms DPTheory.DesignAdaptive.witness_pure_dp_regression

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  for (c, ci) in env.constants.map₂.toList do
    match ci with
    | .axiomInfo _ => throwError "Custom axiom {c}"
    | .opaqueInfo _ => throwError "Opaque declaration {c}"
    | _ => pure ()
    if ci.isUnsafe || ci.isPartial || Lean.isExtern env c then
      throwError "Unsafe, partial or extern declaration {c}"
    if let some impl := Lean.Compiler.getImplementedBy? env c then
      throwError "Unexpected implemented_by on {c} -> {impl}"
    let axioms ← liftCoreM <| Lean.collectAxioms c
    for ax in axioms do
      if !allowed.contains ax then
        throwError "{c} depends on disallowed axiom {ax}"
    checked := checked + 1
  if checked == 0 then
    throwError "No declarations checked"
  logInfo m!"PureDPDesignAdaptiveRegression automated axiom gate PASSED. {checked} declarations checked. 0 sorry, 0 custom axioms, 0 opaque, 0 unsafe/partial/extern/implemented_by. All axioms ⊆ \{propext, Classical.choice, Quot.sound}."
