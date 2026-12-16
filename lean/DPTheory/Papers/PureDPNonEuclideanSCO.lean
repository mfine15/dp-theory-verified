/-
Copyright (c) 2026 DPTheory Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DPTheory
public import Mathlib.LinearAlgebra.Lagrange
public import DPTheory.Papers.HG08_LpSchattenSCO
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
meta import Lean.Util.CollectAxioms

/-!
# Tight minimax rates for non-Euclidean differentially private stochastic convex optimization

This file formalizes parts of the paper in the unit normalization L = R = 1.
The paper resolves the pure privacy rates for all its geometries. The exact extent
of the machine-checked results here is as follows.

* Geometry and mirror descent. `orthogonal_diagonal_pinching` gives the finite
  sign average, norm identity, contraction and loss pairing. `infinity_pinching`
  gives the endpoint contraction. `vector_power_midpoint`, `schatten_power_midpoint`,
  `bregman_lower`, `minimizer_stability` and `mirror_regret` give the curvature,
  perturbation and variational regret inequalities. `PrivateMirror.private_mirror_descent`
  postprocesses an exponential draw on finite gradient transcripts by constrained
  minimization. `Descent.maximize` constructs a supporting form by dual
  rescaling. `Descent.constrained_mirror_regret` proves existence, optimality
  and regret for all comparators without a variational premise.
  `Descent.private_trajectory` combines Hamming privacy for the full trajectory
  with regret on the privatized gradient sequence. It provides no accuracy
  guarantee for the gradient codebook relative to a population gradient.
* Pure upper bound. `BodyGibbs.contract`, `utility`, `concentration`, `stability` and
  `regularized_sco` treat a positive-volume compact convex body in the coordinate
  cube with zero feasible, bounded losses, and a calibrated midpoint deficit.
  The stability conclusion controls expectations of Lipschitz tests. The proof
  adapts the Gibbs argument of HG08 and uses its proved Prékopa–Leindler theorem.
  `EntropicSimplex.entropy_midpoint` and `simplex_pure_upper` give the constant
  4√2 on d+1 vertices in d affine coordinates, with absolute loss bounded by one.
  `simplex_unrestricted_upper` removes the absolute bound by centering at the
  maximum vertex loss minus one. `simplex_linear_upper` separately proves
  a finite exponential mechanism bound.
* `Spectral.vector` and `Spectral.rectangular` instantiate `Spectral.sharp_upper`
  for real p ≥ 2, `one_upper` for p = 1 and `infinity_upper` for the endpoint
  (encoded by zero within Spectral). These use centered losses, any ε > 0 and
  privacy term 4D/(nε). `SmallPower.vector_small_upper` allows 1 ≤ p ≤ r ≤ 2
  with r > 1. `SmallPower.schatten_ball_midpoint` proves dimension-free curvature
  by symmetric dilation, interpolation on finite spectra and a weighted dual
  inequality. `SmallPower.schatten_small_upper` gives the same choice of r for
  rectangular matrices. Taking r = p removes the dimension factor for p > 1.
  `conjugate_even_upper` improves the constant for even dual exponents.
  `vector_kappa_upper` and `schatten_kappa_upper` optimize the exponent to
  obtain 16e times the square root of κ/n, versus 4e in the paper.
  `Spectral.vector_all_upper` and `Spectral.schatten_all_upper` assemble all
  exponents for arbitrary real-valued losses in the class, integrating loss
  differences so no integrability of an additive offset is needed.
* Lower bounds. `norm_ball_pure_lower` gives the rare-observation distance-loss
  bound in any positive finite dimension by Haar averaging. `Spectral.privacy_lower`
  instantiates it for both coordinate models at every exponent and every ε > 0. `simplex_pure_lower`
  uses signed coordinate pairs. `Signs.sign_lower` and its three statistical
  specializations give biased-sign witnesses with at least two active coordinates.
  `Signs.statistical_calibration` optimizes their number for 1 ≤ p ≤ 2.
  `vector_pure_lower` and `schatten_pure_lower` give combined linear lower bounds
  for finite p ≥ 2 and 0 < ε ≤ 1 by saturating the HG08 lower cutoff. The matching
  named Gibbs algorithms are in `vector_pure_upper` and `schatten_pure_upper`.
  The `Minimax` theorems below combine the two components for every ε > 0.
  They bound the maximum risk on a distance loss and a statistical linear
  loss even when the algorithms are selected separately for those losses.
  They use separate theorems for the exponent ranges and the singleton case. `Endpoint.vector_infinity_lower` and
  `Endpoint.schatten_infinity_lower` transfer the statistical lower bounds
  to the endpoint by shrinking the outputs before applying finite-p Le Cam.
  `vector_singleton_lower` and `schatten_singleton_lower` handle one singular
  value or one coordinate. `Minimax.simplex_lower` uses 2m+r vertices
  with r = 0 or 1. Its statistical experiment uses ordinary simplex coordinates,
  and its distance experiment labels the vertices by pairs and an optional tail.
* Linear approximate privacy for finite p > 2. `vector_linear_private` and
  `schatten_linear_private` specialize the proved HG08 clipped optimizers at δ/2
  for 0 < ε ≤ 1 and 0 < δ < 1/2. `linear_rate_comparison` compares the privacy
  rate to the paper's two branches. `vector_linear_lower` and
  `schatten_linear_lower` give those branches for δ ≤ 1/(400n) using HG08.
  `Threshold.vector_soft_threshold` and `Threshold.schatten_soft_threshold`
  prove the paper's deterministic proximal error inequality with constant 4.
  The paper leaves general convex approximate privacy gaps open. HG08 resolves
  the finite p ≥ 2 rates for polynomially small δ in its stated range, with
  a possible logarithmic gap near 1/(400n). This file does not reconstruct the
  paper's dyadic estimator, hybrid or spectral Huber arguments.
* `SpecAuditWitnesses` tests dimension four, 4 by 5 matrices (both p = 4),
  and the binary simplex at n = 400, ε = 1. It includes three negative controls.
  `boundary_subgradients_unbounded` exhibits a caveat
  in the preliminaries. A Lipschitz function on a closed set can have unbounded
  relative subgradients at the boundary, even for the constant zero loss.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Matrix

namespace DPTheory.PureDPNonEuclideanSCO
open DPTheory.HG08

noncomputable section

/-- Pinching by averaging orthogonal sign actions. One independent bit for the
entire tail of columns suffices, since only the first moments are needed. -/
theorem orthogonal_diagonal_pinching {m b : ℕ} (hmb : m ≤ b) {p : ℝ} (hp : 1 ≤ p)
    (X : Matrix (Fin m) (Fin b) ℝ) :
    ((1 : ℝ) / 2 ^ (m + 1)) •
      ∑ st : (Fin m → Bool) × Bool,
        Matrix.diagonal (fun r : Fin m => matSgnVal (st.1 r)) * X *
        Matrix.diagonal (fun c : Fin b => if hc : c.val < m then matSgnVal (st.1 ⟨c.val, hc⟩)
          else matSgnVal st.2) = diagMat hmb (matDiag hmb X) ∧
    schattenNorm p (diagMat hmb (matDiag hmb X)) = lpNorm p (matDiag hmb X) ∧
    lpNorm p (matDiag hmb X) ≤ schattenNorm p X ∧
    ∀ g, matLinLoss (diagMat hmb g) X = linLoss g (matDiag hmb X) := by
  refine ⟨avg_signFlip_eq_diagMat hmb X, schattenNorm_diagMat hmb (by linarith) _,
    lpNorm_matDiag_le_schattenNorm hmb hp X, fun g => ?_⟩
  rw [matLinLoss, linLoss, matIP_diagMat_left]

/-- At the endpoint of a segment the zero function has arbitrarily large
relative subgradients, even though its Lipschitz constant is zero. -/
theorem boundary_subgradients_unbounded (B : ℝ) :
    ∃ g : ℝ, B < |g| ∧ ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 + g * (x - 1) ≤ 0 := by
  refine ⟨|B| + 1, by linarith [le_abs_self B, le_abs_self (|B| + 1)], fun x hx => ?_⟩
  rw [zero_add]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hx.2)

/-- A dataset-independent fallback maintains probability-guarded pure privacy. -/
lemma fixed_private {Z E : Type*} [DecidableEq Z] [MeasurableSpace E]
    {n : ℕ} {ε : ℝ} (he : 0 ≤ ε) (x : E) :
    ProbPureDP (fun _ : Fin n → Z => Measure.dirac x) HammingAdj ε := by
  refine ⟨fun _ => inferInstance, he, fun _ _ _ A _ => ?_⟩
  exact le_mul_of_one_le_left' (by simpa using
    (ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr he)))

def scoRisk {Z E : Type*} [MeasurableSpace Z] [MeasurableSpace E] {n : ℕ}
    (loss : Z → E → ℝ) (M : (Fin n → Z) → Measure E) (D : Measure Z) (u : E) : ℝ :=
  ∫ S, ((∫ z, (∫ x, loss z x ∂M S) ∂D) - ∫ z, loss z u ∂D)
    ∂(Measure.pi fun _ : Fin n => D)

lemma fixed_risk {Z E : Type*} [MeasurableSpace Z] [MeasurableSpace E]
    [MeasurableSingletonClass E] [Zero E] {n : ℕ}
    (loss : Z → E → ℝ) (hz : ∀ z, loss z 0 = 0)
    (D : Measure Z) [IsProbabilityMeasure D] (u : E) (hu : ∀ z, |loss z u| ≤ 1) :
    scoRisk loss (fun _ : Fin n → Z => Measure.dirac 0) D u ≤ 1 := by
  have h := norm_integral_le_of_norm_le_const (μ := D) (f := fun z => loss z u)
    (C := 1) (ae_of_all _ fun z => by simpa using hu z)
  simp [scoRisk, hz] at h ⊢
  linarith [neg_le_abs (∫ z, loss z u ∂D)]

/-- Public choice between the two powers in the regularizer. -/
def regPower (p : ℝ) (m n : ℕ) := if m ≤ n then 2 else p

def pureBound (p m D n ε : ℝ) := 4 * D / (n * ε) + 5 * statRate p m n

open scoped Classical in
def vectorGibbs {Z : Type*} {m n : ℕ} (p ε : ℝ) (loss : Z → (Fin m → ℝ) → ℝ)
    (S : Fin n → Z) : Measure (Fin m → ℝ) :=
  let l := regPower p m n
  let R := (m : ℝ) ^ (1 / l - 1 / p)
  let N := R * (n : ℝ) ^ (-(1 / l))
  let V := fun x => if x ∈ lpUnitBall m p then
    (∑ i, loss (S i) x) / (n : ℝ) + N * lpNormPow l x / R ^ l else 0
  gibbsMeasure (lpBallMeasure m p) ((n : ℝ) * ε / 4) V

def vectorPure {Z : Type*} {m n : ℕ} (p ε : ℝ) (loss : Z → (Fin m → ℝ) → ℝ)
    (S : Fin n → Z) : Measure (Fin m → ℝ) :=
  if pureBound p m (m : ℝ) n ε ≤ 1 then vectorGibbs p ε loss S else Measure.dirac 0

theorem vector_pure_upper {Z : Type*} [MeasurableSpace Z] [DecidableEq Z]
    {m n : ℕ} {p ε : ℝ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hp : 2 ≤ p) (he : 0 < ε)
    (loss : Z → (Fin m → ℝ) → ℝ) (hme : Measurable (Function.uncurry loss))
    (hlip : ∀ z x y, lpNorm p x ≤ 1 → lpNorm p y ≤ 1 →
      |loss z x - loss z y| ≤ lpNorm p (x - y))
    (hc : ∀ z, ConvexOn ℝ (lpUnitBall m p) (loss z))
    (hz : ∀ z, loss z 0 = 0) :
    let M := vectorPure (n := n) p ε loss
    ProbPureDP M HammingAdj ε ∧
    (∀ S, ∀ᵐ x ∂M S, lpNorm p x ≤ 1) ∧
    ∀ D : Measure Z, IsProbabilityMeasure D → ∀ u, lpNorm p u ≤ 1 →
      scoRisk loss M D u ≤ min 1 (pureBound p m (m : ℝ) n ε) := by
  intro M
  by_cases h : pureBound p m (m : ℝ) n ε ≤ 1
  · have hl : 2 ≤ regPower p m n ∧ regPower p m n ≤ p := by
      unfold regPower
      split <;> constructor <;> linarith
    have eq : M = vectorGibbs (n := n) p ε loss := by
      funext S
      exact ite_eq_left h
    rw [eq, min_eq_right h]
    obtain ⟨hdp, _, hs, _, hr⟩ :=
      gibbsPureDP_sco_privacy_and_risk hm hn hp hl.1 hl.2 he loss hme hlip hc hz
    refine ⟨hdp, hs, fun D hD u hu => ?_⟩
    rw [pureBound, statRate_eq_Rl_pow hm hn hp]
    exact hr D u hu
  · have eq : M = fun _ => Measure.dirac 0 := by
      funext S
      exact ite_eq_right h
    rw [eq, min_eq_left (le_of_not_ge h)]
    have h0 : lpNorm p (0 : Fin m → ℝ) ≤ 1 := by
      rw [lpNorm_zero (by linarith)]
      exact zero_le_one
    refine ⟨fixed_private he.le 0, fun S => ?_, fun D hD u hu => ?_⟩
    · simp [h0]
    · apply fixed_risk loss hz D u
      intro z
      have hh := hlip z u 0 hu h0
      rw [hz, sub_zero, sub_zero] at hh
      exact hh.trans hu

open scoped Classical in
def schattenGibbs {Z : Type*} {m b n : ℕ} (p ε : ℝ) (loss : Z → (Matrix (Fin m) (Fin b) ℝ) → ℝ)
    (S : Fin n → Z) : Measure (Matrix (Fin m) (Fin b) ℝ) :=
  let l := regPower p m n
  let R := (m : ℝ) ^ (1 / l - 1 / p)
  let N := R * (n : ℝ) ^ (-(1 / l))
  let V := fun x => if x ∈ matUnitBallVec m b p then
    (∑ i, loss (S i) (vecToMat x)) / (n : ℝ) + N * schattenNormPow l (vecToMat x) / R ^ l else 0
  matGibbsMeasure m b p ((n : ℝ) * ε / 4) V

def schattenPure {Z : Type*} {m b n : ℕ} (p ε : ℝ) (loss : Z → (Matrix (Fin m) (Fin b) ℝ) → ℝ)
    (S : Fin n → Z) : Measure (Matrix (Fin m) (Fin b) ℝ) :=
  if pureBound p m ((m * b : ℕ) : ℝ) n ε ≤ 1 then schattenGibbs p ε loss S else Measure.dirac 0

theorem schatten_pure_upper {Z : Type*} [MeasurableSpace Z] [DecidableEq Z]
    {m b n : ℕ} {p ε : ℝ} (hm : 1 ≤ m) (hmb : m ≤ b) (hn : 1 ≤ n) (hp : 2 ≤ p) (he : 0 < ε)
    (loss : Z → (Matrix (Fin m) (Fin b) ℝ) → ℝ) (hme : Measurable (Function.uncurry loss))
    (hlip : ∀ z x y, schattenNorm p x ≤ 1 → schattenNorm p y ≤ 1 →
      |loss z x - loss z y| ≤ schattenNorm p (x - y))
    (hc : ∀ z, ConvexOn ℝ (matUnitBall m b p) (loss z))
    (hz : ∀ z, loss z 0 = 0) :
    let M := schattenPure (n := n) p ε loss
    ProbPureDP M HammingAdj ε ∧
    (∀ S, ∀ᵐ x ∂M S, schattenNorm p x ≤ 1) ∧
    ∀ D : Measure Z, IsProbabilityMeasure D → ∀ u, schattenNorm p u ≤ 1 →
      scoRisk loss M D u ≤ min 1 (pureBound p m ((m * b : ℕ) : ℝ) n ε) := by
  intro M
  by_cases h : pureBound p m ((m * b : ℕ) : ℝ) n ε ≤ 1
  · have hl : 2 ≤ regPower p m n ∧ regPower p m n ≤ p := by
      unfold regPower
      split <;> constructor <;> linarith
    have eq : M = schattenGibbs (n := n) p ε loss := by
      funext S
      exact ite_eq_left h
    rw [eq, min_eq_right h]
    obtain ⟨hdp, _, hs, _, hr⟩ :=
      matGibbsPureDP_erm_and_sco hm (hm.trans hmb) hn hp hl.1 hl.2 he loss hme hlip hc hz true
    refine ⟨hdp, hs, fun D hD u hu => ?_⟩
    rw [pureBound, statRate_eq_Rl_pow hm hn hp]
    exact hr rfl D u hu
  · have eq : M = fun _ => Measure.dirac 0 := by
      funext S
      exact ite_eq_right h
    rw [eq, min_eq_left (le_of_not_ge h)]
    have h0 : schattenNorm p (0 : Matrix (Fin m) (Fin b) ℝ) ≤ 1 := by
      rw [schattenNorm_zero_mat (by linarith)]
      exact zero_le_one
    refine ⟨fixed_private he.le 0, fun S => ?_, fun D hD u hu => ?_⟩
    · simp [h0]
    · apply fixed_risk loss hz D u
      intro z
      have hh := hlip z u 0 hu h0
      rw [hz, sub_zero, sub_zero] at hh
      exact hh.trans hu

/-- Sending the approximate lower bound into its saturation regime does
not cost a logarithm. This auxiliary delta is never spent by a pure mechanism. -/
lemma saturation_delta {D n : ℝ} (hD : 0 ≤ D) (hn : 0 < n) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / (400 * n) ∧ HMinus D n δ = D := by
  refine ⟨1 / (Real.exp (D + 400) * n), by positivity, ?_, ?_⟩
  · exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (D + 400)]) hn.le)
  · have eq : 1 / (n * (1 / (Real.exp (D + 400) * n))) = Real.exp (D + 400) := by
      field_simp
    rw [HMinus, eq, Real.log_exp, min_eq_left (by linarith)]

lemma saturated_rate {m b p E : ℝ} (hm : 1 ≤ m) (hb : 1 ≤ b) (hp : 2 ≤ p) (hE : 0 < E) :
    minimaxPrivRate p m b E (m * b) = min 1 (m * b / E) :=
  (matrix_rate_breakpoints_all hp hm hb hE (one_le_mul_of_one_le_of_one_le hm hb)
    le_rfl).2.2.2.2 rfl

def pureRate (p m D n ε : ℝ) :=
  min 1 (statRate p m n + min 1 (D / (n * ε)))

theorem vector_pure_lower {m n : ℕ} {p ε : ℝ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hp : 2 ≤ p) (he : 0 < ε) (he1 : ε ≤ 1)
    (M : (Fin n → (Fin m → ℝ)) → Measure (Fin m → ℝ))
    (hdp : ProbPureDP M HammingAdj ε)
    (hf : ∀ S, ∀ᵐ x ∂M S, lpNorm p x ≤ 1) :
    ∃ (D : Measure (Fin m → ℝ)) (_ : IsProbabilityMeasure D) (u : Fin m → ℝ),
      (∀ᵐ z ∂D, lpNorm (dualExp p) z ≤ 1) ∧ lpNorm p u ≤ 1 ∧
      (10 : ℝ) ^ (-74 : ℤ) / 2 * pureRate p m (m : ℝ) n ε ≤
        ∫ S, (∫ x, (∫ z, (linLoss z x - linLoss z u) ∂D) ∂M S)
          ∂(Measure.pi fun _ : Fin n => D) := by
  obtain ⟨δ, hd, hd', hsat⟩ := saturation_delta (D := (m : ℝ)) (n := n)
    (by positivity) (by positivity)
  have h := vector_sco_dp_minimax_lower_bound hm hn hp he he1 hd hd' M
    (hdp.toProbApproxDP hd.le) hf
  have hr := saturated_rate (m := m) (b := 1) (E := (n : ℝ) * ε)
    (by exact_mod_cast hm) (by norm_num) hp (by positivity)
  simp only [mul_one] at hr
  rw [hsat, hr] at h
  exact h

/-- Linear specialization of the blockwise clipped private optimizer.
The feature map and mechanism are fixed before the population is chosen. -/
theorem vector_linear_private {Z : Type*} [MeasurableSpace Z] [DecidableEq Z]
    {m n : ℕ} {p ε δ : ℝ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hp : 2 < p) (he : 0 < ε) (he1 : ε ≤ 1) (hd : 0 < δ) (hd1 : δ < 1 / 2)
    (g : Z → (Fin m → ℝ)) (hg : Measurable g)
    (hb : ∀ z, lpNorm (dualExp p) (g z) ≤ 1) :
    ∃ M : (Fin n → Z) → Measure (Fin m → ℝ),
      ProbApproxDP M HammingAdj ε δ ∧
      (∀ S, ∀ᵐ x ∂M S, lpNorm p x ≤ 1) ∧
      ∀ D : Measure Z, IsProbabilityMeasure D → ∀ u, lpNorm p u ≤ 1 →
        ∫ S, (∫ x, (∫ z, linLoss (g z) x ∂D) ∂M S - ∫ z, linLoss (g z) u ∂D)
          ∂(Measure.pi fun _ : Fin n => D) ≤
          min 1 (810000000000 * (statRate p m n +
            p ^ 2 * minimaxPrivRate p m 1 ((n : ℝ) * ε)
              (min (m : ℝ) (Real.log (1 / (δ / 2)))))) := by
  have hlog : 1 ≤ Real.log (1 / (δ / 2)) := by
    rw [← Real.exp_le_exp, Real.exp_log (by positivity), le_div_iff₀ (by positivity)]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  let f := fun z => linLoss (g z)
  let G := fun (z : Z) (_ : Fin m → ℝ) => -g z
  have hf : Measurable (Function.uncurry f) :=
    linLoss_measurable.comp ((hg.comp measurable_fst).prodMk measurable_snd)
  have hG : Measurable (Function.uncurry G) := (hg.comp measurable_fst).neg
  have hGb : ∀ z x, lpNorm (dualExp p) (G z x) ≤ 1 := by
    intro z x
    dsimp [G]
    rw [lpNorm_neg]
    exact hb z
  have hsub : ∀ z x y, lpNorm p x ≤ 1 → lpNorm p y ≤ 1 →
      f z x - f z y ≤ vecIP (G z x) (x - y) := by
    intro z x y _ _
    exact linLoss_subgrad _ _ _
  obtain ⟨hpriv, hs, hr⟩ := vector_sco_dp_minimax_upper_bound hm hn hp.le he he1
    (half_pos hd) hlog f hf (B := 0) (by intro z; simp [f, linLoss, vecIP]) G hG hGb hsub
  exact ⟨_, ⟨hpriv.1, he.le, hd.le, hpriv.2.2.2.mono le_rfl (half_le_self hd.le)⟩,
    hs, fun D hD u hu => hr D u hu⟩

theorem schatten_pure_lower {m b n : ℕ} {p ε : ℝ}
    (hm : 1 ≤ m) (hmb : m ≤ b) (hn : 1 ≤ n) (hp : 2 ≤ p) (he : 0 < ε) (he1 : ε ≤ 1)
    (M : (Fin n → (Matrix (Fin m) (Fin b) ℝ)) → Measure (Matrix (Fin m) (Fin b) ℝ))
    (hdp : ProbPureDP M HammingAdj ε)
    (hf : ∀ S, ∀ᵐ x ∂M S, schattenNorm p x ≤ 1) :
    ∃ (D : Measure (Matrix (Fin m) (Fin b) ℝ)) (_ : IsProbabilityMeasure D) (u : Matrix (Fin m) (Fin b) ℝ),
      (∀ᵐ z ∂D, schattenNorm (dualExp p) z ≤ 1) ∧ schattenNorm p u ≤ 1 ∧
      (10 : ℝ) ^ (-122 : ℤ) / 2 * pureRate p m ((m : ℝ) * b) n ε ≤
        ∫ S, (∫ x, (∫ z, (matLinLoss z x - matLinLoss z u) ∂D) ∂M S)
          ∂(Measure.pi fun _ : Fin n => D) := by
  obtain ⟨δ, hd, hd', hsat⟩ := saturation_delta (D := ((m : ℝ) * b)) (n := n)
    (by positivity) (by positivity)
  have h := matrix_sco_dp_minimax_lower_bound hm hmb hn hp he he1 hd hd' M
    (hdp.toProbApproxDP hd.le) hf
  have hr := saturated_rate (m := m) (b := b) (E := (n : ℝ) * ε)
    (by exact_mod_cast hm) (by exact_mod_cast hm.trans hmb) hp (by positivity)
  rw [hsat, hr] at h
  exact h

/-- Linear specialization of the blockwise clipped private optimizer.
The feature map and mechanism are fixed before the population is chosen. -/
theorem schatten_linear_private {Z : Type*} [MeasurableSpace Z] [DecidableEq Z]
    {m b n : ℕ} {p ε δ : ℝ} (hm : 1 ≤ m) (hmb : m ≤ b) (hn : 1 ≤ n)
    (hp : 2 < p) (he : 0 < ε) (he1 : ε ≤ 1) (hd : 0 < δ) (hd1 : δ < 1 / 2)
    (g : Z → (Matrix (Fin m) (Fin b) ℝ)) (hg : Measurable g)
    (hb : ∀ z, schattenNorm (dualExp p) (g z) ≤ 1) :
    ∃ M : (Fin n → Z) → Measure (Matrix (Fin m) (Fin b) ℝ),
      ProbApproxDP M HammingAdj ε δ ∧
      (∀ S, ∀ᵐ x ∂M S, schattenNorm p x ≤ 1) ∧
      ∀ D : Measure Z, IsProbabilityMeasure D → ∀ u, schattenNorm p u ≤ 1 →
        ∫ S, (∫ x, (∫ z, matLinLoss (g z) x ∂D) ∂M S - ∫ z, matLinLoss (g z) u ∂D)
          ∂(Measure.pi fun _ : Fin n => D) ≤
          min 1 (1620000000000 * (statRate p m n +
            p ^ 2 * minimaxPrivRate p m b ((n : ℝ) * ε)
              (min ((m * b : ℕ) : ℝ) (Real.log (1 / (δ / 2)))))) := by
  have hlog : 1 ≤ Real.log (1 / (δ / 2)) := by
    rw [← Real.exp_le_exp, Real.exp_log (by positivity), le_div_iff₀ (by positivity)]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  let f := fun z => matLinLoss (g z)
  let G := fun (z : Z) (_ : Matrix (Fin m) (Fin b) ℝ) => -g z
  have hf : Measurable (Function.uncurry f) :=
    matLinLoss_measurable.comp ((hg.comp measurable_fst).prodMk measurable_snd)
  have hG : Measurable (Function.uncurry G) := (hg.comp measurable_fst).neg
  have hGb : ∀ z x, schattenNorm (dualExp p) (G z x) ≤ 1 := by
    intro z x
    dsimp [G]
    rw [schattenNorm_neg_mat (dualExp_pos (by linarith))]
    exact hb z
  have hsub : ∀ z x y, schattenNorm p x ≤ 1 → schattenNorm p y ≤ 1 →
      f z x - f z y ≤ matIP (G z x) (x - y) := by
    intro z x y _ _
    dsimp [f, G, matLinLoss]
    rw [matIP_sub_right]
    simp [matIP, neg_mul, Finset.sum_neg_distrib]
  obtain ⟨hpriv, hs, hr⟩ := matrix_sco_dp_minimax_upper_bound hm hmb hn hp.le he he1
    (half_pos hd) hlog f hf (B := 0) (by intro z; simp [f, matLinLoss, matIP]) G hG hGb hsub
  exact ⟨_, ⟨hpriv.1, he.le, hd.le, hpriv.2.2.2.mono le_rfl (half_le_self hd.le)⟩,
    hs, fun D hD u hu => hr D u hu⟩

section MirrorDescent

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- We store a supporting affine functional by its values. Additive constants
cancel in the Bregman divergence and the variational inequality. -/
def divergence (φ a : E → ℝ) (x y : E) := φ x - φ y - (a x - a y)

def PowerMidpoint (p : ℝ) (ρ φ : E → ℝ) : Prop :=
  ∀ x y, φ ((1 / 2 : ℝ) • (x + y)) ≤
    (φ x + φ y) / 2 - (ρ (x - y) / 2) ^ p / p

theorem vector_power_midpoint {m : ℕ} {p : ℝ} (hp : 2 ≤ p) :
    PowerMidpoint p (lpNorm (d := m) p) (fun x => lpNormPow p x / p) := by
  intro x y
  have hp0 : 0 < p := by linarith
  rw [Real.div_rpow (lpNorm_nonneg _ _) (by norm_num)]
  have h := div_le_div_of_nonneg_right (lpNormPow_midpoint_deficit hp x y) hp0.le
  convert h using 1; ring

theorem schatten_power_midpoint {m b : ℕ} {p : ℝ} (hp : 2 ≤ p) :
    PowerMidpoint p (schattenNorm (m := m) (b := b) p)
      (fun x => schattenNormPow p x / p) := by
  intro x y
  rw [Real.div_rpow (schattenNorm_nonneg _ _) (by norm_num)]
  have h := div_le_div_of_nonneg_right (schattenNormPow_midpoint_deficit hp x y)
    (show 0 ≤ p by linarith)
  convert h using 1; ring

theorem bregman_lower {p : ℝ} {ρ φ a : E → ℝ} {x y : E}
    (hmid : PowerMidpoint p ρ φ)
    (ha : φ y + (a x - a y) / 2 ≤ φ ((1 / 2 : ℝ) • (x + y))) :
    2 * ((ρ (x - y) / 2) ^ p / p) ≤ divergence φ a x y := by
  unfold divergence
  linarith [hmid x y]

/-- Two minimizers of a common uniformly convex objective with different
perturbations. No differentiability or uniqueness is required. -/
theorem minimizer_stability {p c L : ℝ} {ρ φ f g : E → ℝ} {x y : E}
    (hp : 1 < p) (hc : 0 < c) (hL : 0 ≤ L) (hρ : 0 ≤ ρ (x - y))
    (hf : φ x + f x ≤ φ ((1 / 2 : ℝ) • (x + y)) + f ((1 / 2 : ℝ) • (x + y)))
    (hg : φ y + g y ≤ φ ((1 / 2 : ℝ) • (x + y)) + g ((1 / 2 : ℝ) • (x + y)))
    (hm : φ ((1 / 2 : ℝ) • (x + y)) ≤ (φ x + φ y) / 2 - c * ρ (x - y) ^ p)
    (hfc : f ((1 / 2 : ℝ) • (x + y)) ≤ (f x + f y) / 2)
    (hgc : g ((1 / 2 : ℝ) • (x + y)) ≤ (g x + g y) / 2)
    (hl : (f y - g y) - (f x - g x) ≤ L * ρ (x - y)) :
    ρ (x - y) ≤ (L / (4 * c)) ^ (1 / (p - 1)) := by
  rcases hρ.eq_or_lt with h|h
  · rw [← h]
    exact Real.rpow_nonneg (by positivity) _
  · have hb : ρ (x - y) ^ (p - 1) ≤ L / (4 * c) := by
      rw [le_div_iff₀ (by positivity), Real.rpow_sub_one h.ne', div_mul_eq_mul_div,
        div_le_iff₀ h]
      linarith
    have hh := Real.rpow_le_rpow (Real.rpow_nonneg h.le _) hb
      (show 0 ≤ 1 / (p - 1) by positivity)
    rwa [← Real.rpow_mul h.le, mul_one_div_cancel (by linarith : p - 1 ≠ 0),
      Real.rpow_one] at hh

/-- Mirror descent with affine gradient costs, stated in variational form.
The last hypothesis is the first-order condition for minimizing the step
objective on the feasible set, tested at the comparator. -/
theorem mirror_regret {T : ℕ} {p η L : ℝ} (hp : 2 ≤ p) (hη : 0 ≤ η) (hL : 0 ≤ L)
    {ρ φ : E → ℝ} (hm : PowerMidpoint p ρ φ) (hρ : ∀ x, 0 ≤ ρ x)
    (x : ℕ → E) (a g : ℕ → E → ℝ) (u : E)
    (hs : ∀ t y, φ (x t) + (a t y - a t (x t)) / 2 ≤
      φ ((1 / 2 : ℝ) • (y + x t)))
    (hl : ∀ t < T, g t (x t) - g t (x (t+1)) ≤ L * ρ (x (t+1) - x t))
    (hopt : ∀ t < T, η * (g t (x (t+1)) - g t u) ≤
      (a (t+1) u - a (t+1) (x (t+1))) - (a t u - a t (x (t+1)))) :
    η * ∑ t ∈ Finset.range T, (g t (x t) - g t u) ≤
      divergence φ (a 0) u (x 0) + T * (2 * ((η * L) ^ (dualExp p) / dualExp p)) := by
  have hp1 : 1 < p := by linarith
  have hq : p.HolderConjugate (dualExp p) :=
    ⟨by simpa [one_div] using inv_add_inv_dualExp hp1, by linarith, dualExp_pos hp1⟩
  let D := fun t => divergence φ (a t) u (x t)
  let C := 2 * ((η * L) ^ (dualExp p) / dualExp p)
  have step : ∀ t ∈ Finset.range T, η * (g t (x t) - g t u) ≤ D t - D (t+1) + C := by
    intro t ht
    have ht' := Finset.mem_range.mp ht
    have hy := Real.young_inequality_of_nonneg
      (div_nonneg (hρ (x (t+1) - x t)) (by norm_num : (0 : ℝ) ≤ 2)) (mul_nonneg hη hL) hq
    have hb := bregman_lower hm (hs t (x (t+1)))
    dsimp [D, C, divergence] at hb ⊢
    linarith [mul_le_mul_of_nonneg_left (hl t ht') hη, hopt t ht']
  have ht := Finset.sum_le_sum step
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_range_sub',
    Finset.sum_const, Finset.card_range, nsmul_eq_mul] at ht
  have hn : 0 ≤ D T := le_trans (by positivity [hρ (u - x T)]) (bregman_lower hm (hs T u))
  exact ht.trans (add_le_add_left (sub_le_self _ hn) _)

end MirrorDescent

section Simplex

variable {Z : Type*} {d n : ℕ} [NeZero d]

/-- Linear losses on the simplex are specified by their vertex values.
An index represents the corresponding standard basis vector. -/
def vertexScore (f : Fin d → Z → ℝ) (S : Fin n → Z) (j : Fin d) :=
  -∑ i, f j (S i)

def vertexGibbs (ε : ℝ) (f : Fin d → Z → ℝ) (S : Fin n → Z) :=
  (expMechPMF (vertexScore f) 2 ε S).toMeasure

theorem vertex_privacy [DecidableEq Z] {ε : ℝ} (he : 0 ≤ ε)
    (f : Fin d → Z → ℝ) (hb : ∀ j z, |f j z| ≤ 1) :
    ProbPureDP (vertexGibbs (n := n) ε f) HammingAdj ε := by
  refine ⟨fun _ => by unfold vertexGibbs; infer_instance, he,
    expMechPMF_pureDP (by norm_num) he ?_⟩
  intro S T h j
  rw [vertexScore, vertexScore, neg_sub_neg, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, |f j (T i) - f j (S i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, if S i ≠ T i then (2 : ℝ) else 0 := by
      apply Finset.sum_le_sum
      intro i _
      split
      · exact (abs_sub _ _).trans (by linarith [hb j (S i), hb j (T i)])
      · next h' => simp [not_ne_iff.mp h']
    _ ≤ 2 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have h' : (Finset.univ.filter fun i => S i ≠ T i).card ≤ 1 := h
      have hh : ((Finset.univ.filter fun i => S i ≠ T i).card : ℝ) ≤ 1 := by exact_mod_cast h'
      linarith

lemma vertex_empirical {ε : ℝ} (he : 0 < ε) (f : Fin d → Z → ℝ) (S : Fin n → Z)
    (u : Fin d) :
    ∫ j, (vertexScore f S u - vertexScore f S j) ∂vertexGibbs ε f S ≤
      4 * Real.log d / ε := by
  let c := ε / (2 * 2)
  let a := vertexScore f S
  let P := vertexGibbs ε f S
  have : IsProbabilityMeasure P := by unfold P vertexGibbs; infer_instance
  have hd : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
  let r := fun j => c * (a u - a j) - Real.log d
  have hex : ∫ j, Real.exp (r j) ∂P ≤ 1 := by
    unfold P vertexGibbs
    rw [PMF.integral_eq_sum]
    calc
      _ ≤ ∑ _j : Fin d, (1 : ℝ) / d := by
        apply Finset.sum_le_sum
        intro j _
        rw [smul_eq_mul, expMechPMF, boltzmannPMF_apply,
          ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le (expPartition_pos _ _ _).le)]
        change Real.exp (c * a j) / expPartition c (vertexScore f) S * Real.exp (r j) ≤ _
        rw [div_mul_eq_mul_div, ← Real.exp_add, show c * a j + r j = c * a u - Real.log d by
          unfold r; ring, Real.exp_sub, Real.exp_log hd]
        have hle : Real.exp (c * a u) ≤ expPartition c (vertexScore f) S :=
          Finset.single_le_sum (f := fun i => Real.exp (c * a i))
            (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ u)
        rw [div_le_div_iff₀ (expPartition_pos _ _ _) hd, div_mul_cancel₀ _ hd.ne', one_mul]
        exact hle
      _ = 1 := by simp [hd.ne']
  have hi : Integrable r P := .of_finite
  have hr := integral_mono (hi.add (integrable_const 1))
    (show Integrable (fun j => Real.exp (r j)) P from .of_finite)
    (fun j => Real.add_one_le_exp (r j))
  simp only [Pi.add_apply] at hr
  rw [integral_add hi (integrable_const 1), integral_const, probReal_univ, one_smul] at hr
  have hr0 : ∫ j, r j ∂P ≤ 0 := by linarith
  unfold r at hr0
  rw [integral_sub (.of_finite) (integrable_const _), integral_const_mul, integral_const,
    probReal_univ, one_smul] at hr0
  rw [le_div_iff₀ he]
  dsimp only [c, a, P] at hr0
  linarith

variable [MeasurableSpace Z]

/-- Exponential envelope for one centered sum of paired losses. -/
lemma paired_mgf (D : Measure Z) [IsProbabilityMeasure D] (g : Z → ℝ)
    (hg : Measurable g) (hb : ∀ z, |g z| ≤ 2) (t : ℝ) :
    let F := fun S : Fin n → Z => Real.exp (t * (n * (∫ z, g z ∂D) - ∑ i, g (S i)))
    let P := Measure.pi fun _ : Fin n => D
    Integrable F P ∧ ∫ S, F S ∂P ≤ Real.exp (n * (2 * t ^ 2)) := by
  intro F P
  have h := hasSubgaussianMGF_of_mem_Icc (μ := D) (a := -2) (b := 2)
    hg.aemeasurable (ae_of_all _ fun z => abs_le.mp (hb z))
  let w := fun z => Real.exp (-t * (g z - ∫ x, g x ∂D))
  have heq : F = fun S => ∏ i, w (S i) := by
    funext S
    unfold F w
    rw [← Real.exp_sum, ← Finset.mul_sum, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring_nf
  rw [heq]
  refine ⟨Integrable.fintype_prod (f := fun _ => w) (fun _ => h.integrable_exp_mul (-t)), ?_⟩
  unfold P
  rw [integral_fintype_prod_eq_pow, Fintype.card_fin, Real.exp_natCast_mul]
  apply pow_le_pow_left₀ (integral_nonneg (fun _ => (Real.exp_pos _).le))
  have hh := h.mgf_le (-t)
  norm_num [mgf, Real.norm_eq_abs] at hh
  rw [show 4 * t ^ 2 / 2 = 2 * t ^ 2 by ring] at hh
  simpa only [w, neg_mul] using hh

def vertexRisk (ε : ℝ) (f : Fin d → Z → ℝ) (D : Measure Z) (u : Fin d) (n : ℕ) :=
  ∫ S, (∫ j, (∫ z, (f j z - f u z) ∂D) ∂vertexGibbs ε f S)
    ∂(Measure.pi fun _ : Fin n => D)

lemma vertex_integrable {ε : ℝ} (f : Fin d → Z → ℝ)
    (hf : ∀ j, Measurable (f j)) (D : Measure Z) [IsProbabilityMeasure D] (u : Fin d)
    (hb : ∀ j z, |f j z| ≤ 1) :
    let a := fun j => ∫ z, (f j z - f u z) ∂D
    let R := fun S : Fin n → Z => ∫ j, a j ∂vertexGibbs ε f S
    Integrable R (Measure.pi fun _ : Fin n => D) ∧ ∀ S, |R S| ≤ 2 := by
  intro a R
  have hR : Measurable R := by
    have hm : ∀ j, Measurable (fun S : Fin n → Z => vertexScore f S j) := by
      intro j
      exact (Finset.measurable_sum _ fun i _ => (hf j).comp (measurable_pi_apply i)).neg
    unfold R vertexGibbs expMechPMF
    simp_rw [PMF.integral_eq_sum, boltzmannPMF_apply, smul_eq_mul]
    unfold expPartition
    fun_prop
  have ha : ∀ j, ‖a j‖ ≤ 2 := by
    intro j
    have h : ∀ z, ‖f j z - f u z‖ ≤ 2 := fun z => by
      rw [Real.norm_eq_abs]
      exact (abs_sub _ _).trans (by linarith [hb j z, hb u z])
    simpa [a] using norm_integral_le_of_norm_le_const (μ := D)
      (f := fun z => f j z - f u z) (ae_of_all _ h)
  have hr : ∀ S, ‖R S‖ ≤ 2 := by
    intro S
    have : IsProbabilityMeasure (vertexGibbs ε f S) := by unfold vertexGibbs; infer_instance
    simpa [R] using norm_integral_le_of_norm_le_const (μ := vertexGibbs ε f S)
      (f := a) (ae_of_all _ ha)
  exact ⟨Integrable.of_bound hR.aestronglyMeasurable 2 (ae_of_all _ hr),
    fun S => by simpa using hr S⟩

set_option maxHeartbeats 800000 in
theorem vertex_population {ε : ℝ} (he : 0 < ε) (hd : 2 ≤ d) (hn : 1 ≤ n)
    (f : Fin d → Z → ℝ) (hf : ∀ j, Measurable (f j)) (hb : ∀ j z, |f j z| ≤ 1)
    (D : Measure Z) [IsProbabilityMeasure D] (u : Fin d) :
    vertexRisk ε f D u n ≤ 3 * Real.sqrt (Real.log d / n) + 4 * Real.log d / (n * ε) := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hd1 : (1 : ℝ) < d := by exact_mod_cast hd
  have hlog := Real.log_pos hd1
  let t := Real.sqrt (Real.log d / n)
  have ht : 0 < t := by unfold t; positivity
  have ht2 : n * t ^ 2 = Real.log d := by
    unfold t
    rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ hn0.ne']
  let g := fun j z => f j z - f u z
  let a := fun j => ∫ z, g j z ∂D
  let P := Measure.pi fun _ : Fin n => D
  have : IsProbabilityMeasure P := by unfold P; infer_instance
  let e := fun (S : Fin n → Z) j => vertexScore f S u - vertexScore f S j
  let W := fun j (S : Fin n → Z) => Real.exp (t * (n * a j - e S j)) /
    Real.exp (3 * Real.log d)
  have hw : ∀ j, Integrable (W j) P ∧ ∫ S, W j S ∂P ≤ 1 / d := by
    intro j
    have hg : ∀ z, |g j z| ≤ 2 := fun z =>
      (abs_sub _ _).trans (by linarith [hb j z, hb u z])
    have hm := paired_mgf (n := n) D (g j) ((hf j).sub (hf u)) hg t
    have eq : ∀ S : Fin n → Z, e S j = ∑ i, g j (S i) := by
      intro S
      simp only [e, vertexScore, g, Finset.sum_sub_distrib, neg_sub_neg]
    unfold W
    simp_rw [eq]
    refine ⟨hm.1.div_const _, ?_⟩
    rw [integral_div]
    refine (div_le_div_of_nonneg_right hm.2 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_sub, show (n : ℝ) * (2 * t ^ 2) - 3 * Real.log d = -Real.log d by
      linarith, Real.exp_neg, Real.exp_log (by linarith : 0 < (d : ℝ)), one_div]
  let B := fun S => ∑ j, W j S
  have hi : Integrable B P := integrable_finsetSum _ fun j _ => (hw j).1
  have hB : ∫ S, B S ∂P ≤ 1 := by
    unfold B
    rw [integral_finsetSum _ fun j _ => (hw j).1]
    exact (Finset.sum_le_sum (s := Finset.univ) fun j _ => (hw j).2).trans
      (by simp [show (d : ℝ) ≠ 0 by linarith])
  let R := fun S : Fin n → Z => ∫ j, a j ∂vertexGibbs ε f S
  let C := 3 * t + 4 * Real.log d / (n * ε)
  have hpoint : ∀ S, (t * n) * R S - (t * n) * C + 1 ≤ B S := by
    intro S
    let M := vertexGibbs ε f S
    have : IsProbabilityMeasure M := by unfold M vertexGibbs; infer_instance
    have hpt : ∀ j, t * n * a j - t * e S j - 3 * Real.log d + 1 ≤ B S := by
      intro j
      refine le_trans ?_ (Finset.single_le_sum (f := fun i => W i S)
        (fun i _ => by unfold W; positivity) (Finset.mem_univ j))
      unfold W
      rw [← Real.exp_sub, mul_assoc t (n : ℝ), ← mul_sub]
      exact Real.add_one_le_exp _
    have h := integral_mono (μ := M) (f := fun j => t * n * a j - t * e S j - 3 * Real.log d + 1)
      (.of_finite) (integrable_const (B S)) hpt
    rw [integral_add (.of_finite) (.of_finite), integral_sub (.of_finite) (.of_finite),
      integral_sub (.of_finite) (.of_finite), integral_const_mul, integral_const_mul] at h
    simp only [integral_const, probReal_univ, one_smul] at h
    have he' : ∫ j, e S j ∂M ≤ 4 * Real.log d / ε := vertex_empirical he f S u
    have hC : t * n * C = 3 * Real.log d + t * (4 * Real.log d / ε) := by
      unfold C
      rw [mul_add, show t * n * (3 * t) = 3 * Real.log d by linarith]
      congr 1
      field_simp
    rw [hC]
    change t * n * (∫ j, a j ∂M) - _ + 1 ≤ _
    linarith [mul_le_mul_of_nonneg_left he' ht.le]
  change ∫ S, R S ∂P ≤ C
  have hR : Integrable R P := (vertex_integrable f hf D u hb).1
  have hii : Integrable (fun S => t * n * R S - t * n * C) P :=
    (hR.const_mul _).sub (integrable_const _)
  have hi' : Integrable (fun S => t * n * R S - t * n * C + 1) P :=
      ((hR.const_mul _).sub (integrable_const _)).add (integrable_const _)
  have h := (integral_mono hi' hi hpoint).trans hB
  rw [integral_add hii (integrable_const _),
    integral_sub (hR.const_mul _) (integrable_const _), integral_const_mul] at h
  simp only [integral_const, probReal_univ, one_smul] at h
  exact le_of_mul_le_mul_left (by linarith : t * n * (∫ S, R S ∂P) ≤ t * n * C)
    (by positivity)

/-- The simplex rate for linear objectives, against every vertex (hence
against any population-optimal vertex). The estimate before weakening is
3 sqrt(log d / n) + 4 log d / (n ε). -/
theorem simplex_linear_upper [DecidableEq Z] {ε : ℝ} (he : 0 < ε) (hd : 2 ≤ d) (hn : 1 ≤ n)
    (f : Fin d → Z → ℝ) (hf : ∀ j, Measurable (f j)) (hb : ∀ j z, |f j z| ≤ 1) :
    ProbPureDP (vertexGibbs (n := n) ε f) HammingAdj ε ∧
    ∀ D : Measure Z, IsProbabilityMeasure D → ∀ u : Fin d,
      vertexRisk ε f D u n ≤ min 2 (4 * Real.sqrt 2 * Real.sqrt (Real.log d / n) +
        4 * (d - 1 : ℝ) / (n * ε)) := by
  refine ⟨vertex_privacy he.le f hb, fun D hD u => le_min ?_ ?_⟩
  · have h := (vertex_integrable (n := n) (ε := ε) f hf D u hb).2
    have hh := norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : Fin n => D)
      (f := fun S => ∫ j, (∫ z, (f j z - f u z) ∂D) ∂vertexGibbs ε f S)
      (C := 2) (ae_of_all _ fun S => by rw [Real.norm_eq_abs]; exact h S)
    exact (le_abs_self _).trans (by simpa [vertexRisk] using hh)
  · refine (vertex_population he hd hn f hf hb D u).trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_right
        (by linarith [Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 2)]) (Real.sqrt_nonneg _)
    · have hlog := Real.log_le_sub_one_of_pos (show (0 : ℝ) < d by positivity)
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)

end Simplex

section SpecAuditWitnesses

theorem zero_measure_rejected (ε δ : ℝ) :
    ¬ ProbApproxDP (fun _ : Fin 1 → Bool => (0 : Measure ℝ)) HammingAdj ε δ := by
  intro h
  have hh := (h.1 (fun _ => true)).measure_univ
  simp at hh

def endpoint (b : Bool) : ℝ := if b then 1 else -1

/-- For the loss -s x on [-1,1], the sample sign is a feasible empirical
minimizer. Changing the only record changes this output. -/
theorem deterministic_erm_rejected (ε : ℝ) {δ : ℝ} (hd : δ < 1) :
    (∀ b, |endpoint b| ≤ 1 ∧ ∀ x : ℝ, |x| ≤ 1 →
      -endpoint b * endpoint b ≤ -endpoint b * x) ∧
    ¬ ProbApproxDP (fun S : Fin 1 → Bool => Measure.dirac (endpoint (S 0)))
      HammingAdj ε δ := by
  constructor
  · intro b
    cases b <;> norm_num [endpoint, abs_le]
    intros
    linarith
  · intro h
    let x := fun _ : Fin 1 => true
    let y := fun _ : Fin 1 => false
    have hxy : HammingAdj x y := by unfold HammingAdj HammingDist; decide
    exact deterministic_not_approxDP (x := x) (y := y) (Adj := HammingAdj)
      (f := fun S : Fin 1 → Bool => endpoint (S 0)) hxy
      (show (1 : ℝ) ≠ -1 by norm_num) ε hd h.2.2.2

/-- The two antipodal point populations defeat every data-independent law.
Their optimal risks are both -1 and zero output incurs excess one. -/
theorem input_independent_fails (μ : Measure (Fin 4 → ℝ)) [IsProbabilityMeasure μ]
    (hs : ∀ᵐ x ∂μ, lpNorm 4 x ≤ 1) :
    1 ≤ ∫ x, (1 - x 0) ∂μ ∨ 1 ≤ ∫ x, (1 + x 0) ∂μ := by
  have hi : Integrable (fun x : Fin 4 → ℝ => x 0) μ := by
    refine Integrable.of_bound (measurable_pi_apply _).aestronglyMeasurable 1 ?_
    filter_upwards [hs] with x hx
    rw [Real.norm_eq_abs]
    exact (abs_le_linfNorm x 0).trans ((linfNorm_le_lpNorm (by norm_num : (0 : ℝ) < 4) x).trans hx)
  rw [integral_sub (integrable_const _) hi, integral_add (integrable_const _) hi,
    integral_const, probReal_univ, one_smul]
  rcases le_total (∫ x, x 0 ∂μ) 0 with h|h
  · left; linarith
  · right; linarith

def signFeature (b : Bool) : Fin 4 → ℝ := endpoint b • stdBasisVec 4 0
def signLoss (b : Bool) := linLoss (signFeature b)

lemma witness_bound : pureBound 4 4 4 400 1 < 1 := by
  have h : (4 : ℝ) ^ ((1 : ℝ) / 2 - 1 / 4) ≤ 2 := by
    calc
      _ ≤ (4 : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := by rw [← Real.sqrt_eq_rpow, Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]; norm_num
  have ht := min_le_left ((4 : ℝ) ^ ((1 : ℝ) / 2 - 1 / 4) / Real.sqrt 400)
    ((400 : ℝ) ^ (-(1 / (4 : ℝ))))
  rw [show Real.sqrt 400 = 20 by rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]; norm_num] at ht
  unfold pureBound statRate
  rw [show Real.sqrt 400 = 20 by rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]; norm_num]
  linarith

theorem strict_upper_witness :
    let M := vectorPure (n := 400) 4 1 signLoss
    ProbPureDP M HammingAdj 1 ∧
    (∀ S, ∀ᵐ x ∂M S, lpNorm 4 x ≤ 1) ∧
    ∀ D : Measure Bool, IsProbabilityMeasure D → ∀ u, lpNorm 4 u ≤ 1 →
      scoRisk signLoss M D u < 1 := by
  have hme : Measurable (Function.uncurry signLoss) :=
    linLoss_measurable.comp (((measurable_of_finite signFeature).comp measurable_fst).prodMk
      measurable_snd)
  have hg : ∀ z (_ : Fin 4 → ℝ), lpNorm (dualExp 4) (-signFeature z) ≤ 1 := by
    intro z _
    have hq := dualExp_pos (by norm_num : (1 : ℝ) < 4)
    rw [lpNorm_neg, signFeature, lpNorm_smul hq, lpNorm_stdBasisVec hq]
    cases z <;> norm_num [endpoint]
  obtain ⟨hl, hc⟩ := lip_and_convex_of_subgrad (by norm_num : (1 : ℝ) < 4)
    signLoss (fun z _ => -signFeature z) hg (fun _ _ _ _ _ => linLoss_subgrad _ _ _)
  obtain ⟨hdp, hs, hr⟩ := vector_pure_upper (m := 4) (n := 400) (p := 4) (ε := 1)
    (by decide) (by decide) (by norm_num) (by norm_num) signLoss hme hl hc
    (by simp [signLoss, linLoss, vecIP_zero_right])
  exact ⟨hdp, hs, fun D hD u hu =>
    (hr D hD u hu).trans_lt ((min_le_right _ _).trans_lt witness_bound)⟩

theorem strict_lower_witness
    (M : (Fin 400 → Fin 4 → ℝ) → Measure (Fin 4 → ℝ))
    (hdp : ProbPureDP M HammingAdj 1)
    (hf : ∀ S, ∀ᵐ x ∂M S, lpNorm 4 x ≤ 1) :
    ∃ (D : Measure (Fin 4 → ℝ)) (_ : IsProbabilityMeasure D) (u : Fin 4 → ℝ),
      (∀ᵐ z ∂D, lpNorm (dualExp 4) z ≤ 1) ∧ lpNorm 4 u ≤ 1 ∧
      0 < (10 : ℝ) ^ (-74 : ℤ) / 2 * pureRate 4 4 4 400 1 ∧
      (10 : ℝ) ^ (-74 : ℤ) / 2 * pureRate 4 4 4 400 1 ≤
        ∫ S, (∫ x, (∫ z, (linLoss z x - linLoss z u) ∂D) ∂M S)
          ∂(Measure.pi fun _ : Fin 400 => D) := by
  obtain ⟨D, hD, u, hz, hu, hr⟩ := vector_pure_lower (by decide) (by decide)
    (by norm_num : (2 : ℝ) ≤ 4) (by norm_num) le_rfl M hdp hf
  refine ⟨D, hD, u, hz, hu, ?_, hr⟩
  unfold pureRate statRate
  positivity

end SpecAuditWitnesses

section VolumeLower

open Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- Fubini replaces the discrete packing. Average the mass of a small ball
over centers in the unit ball with respect to Haar volume. -/
lemma small_ball_center (μ : Measure E) [IsProbabilityMeasure μ] :
    ∃ v ∈ closedBall (0 : E) 1, μ.real (closedBall v (1 / 16)) ≤
      2 * (1 / 16 : ℝ) ^ Module.finrank ℝ E := by
  let := FiniteDimensional.proper ℝ E
  let V : Measure E := Measure.addHaar
  let K := closedBall (0 : E) 1
  let W := V.restrict K
  have hK : V K < ⊤ := (isCompact_closedBall _ _).measure_lt_top
  have : IsFiniteMeasure W := by
    constructor
    simpa [W] using hK
  have hpos : 0 < V.real K :=
    ENNReal.toReal_pos (measure_closedBall_pos V 0 (by norm_num : (0 : ℝ) < 1)).ne' hK.ne
  let F := fun v : E => (closedBall v (1 / 16)).indicator (fun _ : E => (1 : ℝ))
  have hi : Integrable (Function.uncurry F) (W.prod μ) := by
    have hm : Measurable (Function.uncurry F) :=
      measurable_const.indicator (measurableSet_le (measurable_snd.dist measurable_fst)
        measurable_const)
    apply Integrable.of_bound hm.aestronglyMeasurable 1
    exact ae_of_all _ fun x => by
      simp only [Function.uncurry, F, Set.indicator]
      split <;> norm_num
  let a := (1 / 16 : ℝ) ^ Module.finrank ℝ E
  have hu : ∀ x, ∫ v, F v x ∂W ≤ a * V.real K := by
    intro x
    have eq : (fun v => F v x) = (closedBall x (1 / 16)).indicator (1 : E → ℝ) := by
      ext v
      simp [F, Set.indicator, mem_closedBall, dist_comm x v]
    rw [eq, integral_indicator_one measurableSet_closedBall]
    refine le_trans ?_ (Measure.addHaar_real_closedBall' V x (by norm_num :
      (0 : ℝ) ≤ 1 / 16)).le
    exact (ENNReal.toReal_mono (isCompact_closedBall _ _).measure_lt_top.ne
      (Measure.restrict_le_self _))
  have hupper : ∫ v, (∫ x, F v x ∂μ) ∂W ≤ a * V.real K := by
    rw [integral_integral_swap hi]
    simpa only [integral_const, probReal_univ, one_smul, Function.uncurry_apply_pair] using
      integral_mono hi.integral_prod_right (integrable_const (a * V.real K)) hu
  by_contra! h
  have hl : ∀ᵐ v ∂W, 2 * a ≤ ∫ x, F v x ∂μ := by
    filter_upwards [ae_restrict_mem (μ := V) (s := K) measurableSet_closedBall] with v hv
    exact (h v hv).le.trans (integral_indicator_one measurableSet_closedBall).ge
  have hh := (integral_mono_ae (integrable_const _) hi.integral_prod_left hl).trans hupper
  change (∫ _ in K, 2 * a ∂V) ≤ _ at hh
  rw [setIntegral_const, smul_eq_mul] at hh
  have ha : 0 < a := by unfold a; positivity
  nlinarith [mul_pos ha hpos]

def activeCount {n : ℕ} (S : Fin n → Bool) : ℝ :=
  ∑ i, if S i then (1 : ℝ) else 0

def activation (γ : Set.Icc (0 : ℝ) 1) (n : ℕ) :=
  Measure.pi fun _ : Fin n => bernoulliMeasure true false γ

lemma expected_active (γ : Set.Icc (0 : ℝ) 1) (n : ℕ) :
    ∫ S, activeCount S ∂activation γ n = n * (γ : ℝ) := by
  let f := fun b : Bool => if b then (1 : ℝ) else 0
  let D := bernoulliMeasure true false γ
  have h : ∀ i : Fin n, ∫ S, f (S i) ∂activation γ n = (γ : ℝ) := by
    intro i
    have hmp : MeasurePreserving (fun S : Fin n → Bool => S i) (activation γ n) D :=
      measurePreserving_eval (fun _ : Fin n => D) i
    calc
      _ = ∫ z, f z ∂D := by
        rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
          (measurable_of_finite f).aestronglyMeasurable]
      _ = _ := by simp [D, integral_bernoulliMeasure, f]
  have : IsProbabilityMeasure (activation γ n) := by unfold activation; infer_instance
  change ∫ S, ∑ i, f (S i) ∂activation γ n = _
  rw [integral_finsetSum _ (fun _ _ => .of_finite)]
  simp [h]

def activeData {n : ℕ} (v : E) (S : Fin n → Bool) : Fin n → Option E :=
  fun i => if S i then some v else none

lemma active_distance {E : Type*} [DecidableEq E] {n : ℕ} (v : E) (S : Fin n → Bool) :
    (HammingDist (activeData v S) (fun _ => none) : ℝ) = activeCount S := by
  unfold HammingDist hammingDist activeCount
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 2
  ext i
  cases h : S i <;> simp [activeData, h]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma active_success [DecidableEq E] {n : ℕ} {ε : ℝ}
    (M : (Fin n → Option E) → Measure E) (hdp : ProbPureDP M HammingAdj ε)
    (v : E) {D : ℕ} (hd : 1 ≤ D)
    (hv : (M (fun _ => none)).real (closedBall v (1 / 16)) ≤ 2 * (1 / 16 : ℝ) ^ D)
    (S : Fin n → Bool) :
    (M (activeData v S)).real (closedBall v (1 / 16)) ≤
      1 / 2 + activeCount S * ε / D := by
  have hd0 : (0 : ℝ) < D := by positivity
  have := hdp.1
  let k := HammingDist (activeData v S) (fun _ => none)
  rw [← active_distance v S]
  by_cases hk : (k : ℝ) * ε ≤ D
  · have hpriv := hdp.2.2.group_privacy_hamming k (activeData v S) (fun _ => none)
      le_rfl (closedBall v (1 / 16)) measurableSet_closedBall
    have h := ENNReal.toReal_mono (by finiteness) hpriv
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at h
    refine h.trans ?_
    have hpow : Real.exp (D : ℝ) * (2 * (1 / 16 : ℝ) ^ D) ≤ 1 / 2 := by
      rw [← mul_one (D : ℝ), Real.exp_natCast_mul, mul_left_comm, ← mul_pow]
      have h1 : Real.exp 1 * (1 / 16) ≤ 1 / 4 := by linarith [Real.exp_one_lt_d9]
      have h2 := pow_le_pow_of_le_one (by positivity : 0 ≤ Real.exp 1 * (1 / 16))
        (by linarith : Real.exp 1 * (1 / 16) ≤ 1) hd
      rw [pow_one] at h2
      linarith
    have he := hdp.2.1
    exact (mul_le_mul (Real.exp_le_exp.mpr hk) hv ENNReal.toReal_nonneg
      (Real.exp_pos _).le).trans (hpow.trans (le_add_of_nonneg_right (by positivity)))
  · have h : 1 ≤ (k : ℝ) * ε / D := (le_div_iff₀ hd0).mpr (by linarith)
    have h1 : (M (activeData v S)).real (closedBall v (1 / 16)) ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans (by simp)
    exact h1.trans (h.trans (le_add_of_nonneg_left (by norm_num)))

/-- The expected excess on the distribution with an active atom v of
mass γ and a dummy of mass 1-γ. The sample is generated by iid coin flips.
The active loss is distance to v and the dummy loss is identically zero. -/
def rareRisk {n : ℕ} (M : (Fin n → Option E) → Measure E) (γ : Set.Icc (0 : ℝ) 1) (v : E) :=
  ∫ S, (∫ x, (γ : ℝ) * dist x v ∂M (activeData v S)) ∂activation γ n

set_option maxHeartbeats 800000 in
theorem norm_ball_pure_lower [DecidableEq E] {n : ℕ} {ε : ℝ}
    (hn : 1 ≤ n) (he : 0 < ε) (hd : 1 ≤ Module.finrank ℝ E)
    (M : (Fin n → Option E) → Measure E) (hdp : ProbPureDP M HammingAdj ε)
    (hf : ∀ S, ∀ᵐ x ∂M S, ‖x‖ ≤ 1) :
    ∃ (v : E) (γ : Set.Icc (0 : ℝ) 1), ‖v‖ ≤ 1 ∧
      min 1 ((Module.finrank ℝ E : ℝ) / (n * ε)) / 256 ≤ rareRisk M γ v := by
  let D : ℝ := Module.finrank ℝ E
  have hd0 : 0 < D := by unfold D; positivity
  have hn0 : (0 : ℝ) < n := by positivity
  let r := min 1 (D / (n * ε))
  have hr : 0 ≤ r := by unfold r; positivity
  have hr1 : r ≤ 1 := min_le_left _ _
  let γ : Set.Icc (0 : ℝ) 1 := ⟨r / 4, by constructor <;> linarith⟩
  have hg : 0 ≤ (γ : ℝ) := γ.property.1
  have := hdp.1
  obtain ⟨v, hv, hsmall⟩ := small_ball_center (M (fun _ => none))
  rw [mem_closedBall, dist_zero_right] at hv
  refine ⟨v, γ, hv, ?_⟩
  let P := activation γ n
  have : IsProbabilityMeasure P := by unfold P activation; infer_instance
  let A := closedBall v (1 / 16)
  have hpoint : ∀ S : Fin n → Bool,
      (γ : ℝ) / 16 * (1 / 2 - activeCount S * ε / D) ≤
        ∫ x, (γ : ℝ) * dist x v ∂M (activeData v S) := by
    intro S
    let μ := M (activeData v S)
    have hi : Integrable (fun x => (γ : ℝ) * dist x v) μ := by
      apply Integrable.const_mul
      apply Integrable.of_bound (measurable_id.dist measurable_const).aestronglyMeasurable 2
      filter_upwards [hf (activeData v S)] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
      exact (dist_le_norm_add_norm x v).trans (by linarith)
    have ha : MeasurableSet A := measurableSet_closedBall
    have hle : ∀ x : E, (γ : ℝ) / 16 * (1 - A.indicator (1 : E → ℝ) x) ≤
        (γ : ℝ) * dist x v := by
      intro x
      by_cases hx : x ∈ A
      · rw [Set.indicator_of_mem hx, Pi.one_apply, sub_self, mul_zero]; positivity
      · rw [Set.indicator_of_notMem hx, sub_zero, mul_one]
        have hdist : 1 / 16 ≤ dist x v := le_of_not_ge hx
        linarith [mul_le_mul_of_nonneg_left hdist hg]
    have hiA : Integrable (A.indicator (1 : E → ℝ)) μ := (integrable_const 1).indicator ha
    have hi' : Integrable (fun x => (γ : ℝ) / 16 * (1 - A.indicator (1 : E → ℝ) x)) μ :=
      ((integrable_const 1).sub hiA).const_mul _
    have h := integral_mono hi' hi hle
    rw [integral_const_mul, integral_sub (integrable_const _) hiA, integral_const, probReal_univ,
      one_smul, integral_indicator_one ha] at h
    have hs : μ.real A ≤ 1 / 2 + activeCount S * ε / D :=
      active_success M hdp v hd hsmall S
    exact (mul_le_mul_of_nonneg_left (by linarith : 1 / 2 - activeCount S * ε / D ≤
      1 - μ.real A) (by positivity)).trans h
  unfold rareRisk
  refine le_trans ?_ (integral_mono (μ := P) (f := fun S =>
    (γ : ℝ) / 16 * (1 / 2 - activeCount S * ε / D)) .of_finite .of_finite hpoint)
  rw [integral_const_mul, integral_sub .of_finite .of_finite, integral_const, probReal_univ,
    one_smul, integral_div, integral_mul_const, show ∫ S, activeCount S ∂P = n * (γ : ℝ) from
      expected_active γ n]
  have hrD : r * (n * ε) ≤ D := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hle : n * (γ : ℝ) * ε / D ≤ 1 / 4 := by
    rw [div_le_iff₀ hd0]
    change n * (r / 4) * ε ≤ _
    linarith
  change r / 256 ≤ _
  have h := mul_le_mul_of_nonneg_left (show 1 / 4 ≤ 1 / 2 - n * (γ : ℝ) * ε / D by
    linarith) (show 0 ≤ (γ : ℝ) / 16 by positivity)
  exact le_trans (by change r / 256 ≤ r / 4 / 16 * (1 / 4); linarith) h

end VolumeLower

section SimplexLower

open WithLp

abbrev Taxicab (m : ℕ) := PiLp 1 (fun _ : Fin m => ℝ)
abbrev Faces (m r : ℕ) := Fin m ⊕ Fin m ⊕ Fin r

variable {m r n : ℕ}

def simplex (m r : ℕ) : Set (Faces m r → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

def signedProjection (x : Faces m r → ℝ) : Taxicab m :=
  toLp 1 (fun i => x (.inl i) - x (.inr (.inl i)))

lemma projection_measurable : Measurable (@signedProjection m r) := by
  apply Continuous.measurable
  exact (PiLp.continuous_toLp 1 _).comp (continuous_pi fun i =>
    (continuous_apply _).sub (continuous_apply _))

lemma projection_contracts (x : Faces m r → ℝ) :
    ‖signedProjection x‖ ≤ ∑ i, |x i| := by
  rw [PiLp.norm_eq_of_L1, Fintype.sum_sum_type, Fintype.sum_sum_type, ← add_assoc,
    ← Finset.sum_add_distrib]
  refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun i _ => ?_) (by positivity)
  rw [Real.norm_eq_abs]
  exact abs_sub _ _

lemma projection_feasible {x : Faces m r → ℝ} (hx : x ∈ simplex m r) :
    ‖signedProjection x‖ ≤ 1 := by
  refine (projection_contracts x).trans ?_
  simp_rw [abs_of_nonneg (hx.1 _)]
  exact hx.2.le

lemma projection_onto (hm : 1 ≤ m) {v : Taxicab m} (hv : ‖v‖ ≤ 1) :
    ∃ x ∈ simplex m r, signedProjection x = v := by
  let c := (1 - ‖v‖) / (2 * m)
  have hc : 0 ≤ c := div_nonneg (sub_nonneg.mpr hv) (by positivity)
  let x : Faces m r → ℝ := Sum.elim (fun i => (|v i| + v i) / 2 + c)
    (Sum.elim (fun i => (|v i| - v i) / 2 + c) (fun _ => 0))
  refine ⟨x, ⟨?_, ?_⟩, ?_⟩
  · rintro (i | i | i)
    · dsimp [x]; linarith [neg_le_abs (v i)]
    · dsimp [x]; linarith [le_abs_self (v i)]
    · exact le_rfl
  · rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [x, Sum.elim_inl, Sum.elim_inr, Finset.sum_const_zero, add_zero,
      ← Finset.sum_add_distrib]
    have eq : ∀ i, (|v i| + v i) / 2 + c + ((|v i| - v i) / 2 + c) = |v i| + 2*c :=
      fun i => by ring
    simp_rw [eq, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      Fintype.card_fin]
    have heq : ∑ i, |v i| = ‖v‖ := by simp [PiLp.norm_eq_of_L1]
    rw [heq]
    have hm0 : (0 : ℝ) < m := by positivity
    unfold c
    field_simp
    ring
  · ext i
    simp [signedProjection, x]
    ring

def projectedLoss (v : Taxicab m) (x : Faces m r → ℝ) := dist (signedProjection x) v

lemma projected_loss_lipschitz (v : Taxicab m) (x y : Faces m r → ℝ) :
    |projectedLoss v x - projectedLoss v y| ≤ ∑ i, |x i - y i| := by
  refine (abs_dist_sub_le _ _ _).trans ?_
  have eq : signedProjection x - signedProjection y = signedProjection (x - y) := by
    ext i
    simp [signedProjection]
    ring
  rw [dist_eq_norm, eq]
  exact projection_contracts _

lemma projected_loss_convex (v : Taxicab m) :
    ConvexOn ℝ Set.univ (projectedLoss (r := r) v) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have eq : signedProjection (a • x + b • y) - v =
      a • (signedProjection x - v) + b • (signedProjection y - v) := by
    ext i
    simp [signedProjection]
    linarith [congrArg (fun t : ℝ => t * v i) hab]
  simp only [projectedLoss, dist_eq_norm, eq, smul_eq_mul]
  exact (norm_add_le _ _).trans (by rw [norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb])

/-- For d = 2m+r (take r=0 or r=1), signed projection onto the m-dimensional
one-ball transfers the full-dimensional privacy obstruction to the simplex. -/
theorem simplex_pure_lower [DecidableEq (Taxicab m)] {ε : ℝ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (he : 0 < ε)
    (M : (Fin n → Option (Taxicab m)) → Measure (Faces m r → ℝ))
    (hdp : ProbPureDP M HammingAdj ε)
    (hf : ∀ S, ∀ᵐ x ∂M S, x ∈ simplex m r) :
    ∃ (v : Taxicab m) (γ : Set.Icc (0 : ℝ) 1) (u : Faces m r → ℝ),
      ‖v‖ ≤ 1 ∧ u ∈ simplex m r ∧ projectedLoss v u = 0 ∧
      min 1 ((m : ℝ) / (n * ε)) / 256 ≤
        ∫ S, (∫ x, (γ : ℝ) * projectedLoss v x ∂M (activeData v S)) ∂activation γ n := by
  let N := fun S => (M S).map signedProjection
  have hd : Module.finrank ℝ (Taxicab m) = m := by
    rw [(WithLp.linearEquiv 1 ℝ (Fin m → ℝ)).finrank_eq, Module.finrank_pi, Fintype.card_fin]
  have hN : ProbPureDP N HammingAdj ε := by
    refine ⟨fun S => ⟨?_⟩, he.le, hdp.2.2.postprocess_map projection_measurable⟩
    have := hdp.1 S
    simp [N, Measure.map_apply projection_measurable]
  have hF : ∀ S, ∀ᵐ x ∂N S, ‖x‖ ≤ 1 := by
    intro S
    unfold N
    rw [ae_map_iff projection_measurable.aemeasurable
      (isClosed_le continuous_norm continuous_const).measurableSet]
    exact (hf S).mono fun _ hx => projection_feasible hx
  obtain ⟨v, γ, hv, hl⟩ := norm_ball_pure_lower hn he (by rwa [hd]) N hN hF
  obtain ⟨u, hu, heq⟩ := projection_onto (r := r) hm hv
  refine ⟨v, γ, u, hv, hu, by simp [projectedLoss, heq], ?_⟩
  rw [hd] at hl
  refine hl.trans (le_of_eq (integral_congr_ae (ae_of_all _ fun S => ?_)))
  exact integral_map projection_measurable.aemeasurable
    (show AEStronglyMeasurable (fun x => (γ : ℝ) * dist x v) (N (activeData v S)) from
      (measurable_const.mul (measurable_id.dist measurable_const)).aestronglyMeasurable)

end SimplexLower

namespace BodyGibbs

open scoped Classical Pointwise NNReal
open Set Finset

/-- Coordinates are chosen in the affine hull. No norm axioms are required
of the gauge, only the stated bounds on the body. -/
structure Body (d : ℕ) where
  K : Set (Fin d → ℝ)
  compact : IsCompact K
  convex : Convex ℝ K
  zero : 0 ∈ K
  vol : volume K ≠ 0
  box : ∀ x ∈ K, ∀ i, |x i| ≤ 1
  ρ : (Fin d → ℝ) → ℝ
  nn : ∀ x, 0 ≤ ρ x
  radius : ∀ x ∈ K, ρ x ≤ 2

def base {d : ℕ} (body : Body d) : Measure (Fin d → ℝ) := volume.restrict body.K

lemma finite {d : ℕ} (body : Body d) : IsFiniteMeasure (base body) :=
  ⟨by rw [base, Measure.restrict_apply_univ]; exact body.compact.measure_lt_top⟩

lemma positive {d : ℕ} (body : Body d) : base body Set.univ ≠ 0 := by
  rw [base, Measure.restrict_apply_univ]; exact body.vol

/- The following proofs adapt HG08's unit-ball arguments to arbitrary
bodies, regularizers and gauges. The symmetric KL step retains both
directions of the transportation inequality. -/
lemma supported {d : ℕ} (body : Body d) {k : ℝ} (V : (Fin d → ℝ) → ℝ) :
    ∀ᵐ x ∂(gibbsMeasure (base body) k V), x ∈ body.K := by
  have hmeas : MeasurableSet (body.K) := body.compact.isClosed.measurableSet
  change gibbsMeasure (base body) k V (body.K)ᶜ = 0
  unfold gibbsMeasure base
  rw [smul_apply, smul_eq_mul, withDensity_apply _ hmeas.compl,
      Measure.restrict_restrict hmeas.compl, Set.compl_inter_self, Measure.restrict_empty,
      lintegral_zero_measure, mul_zero]

set_option maxHeartbeats 1500000 in
theorem contract {d : ℕ} (body : Body d) {k : ℝ}
    (hk : 0 < k)
    {V : (Fin d → ℝ) → ℝ} (hV_m : Measurable V) {B : ℝ} (hV_bdd : ∀ x, |V x| ≤ B)
    (hV_conv : ConvexOn ℝ (body.K) V)
    {x₀ : Fin d → ℝ} (hx₀ : x₀ ∈ body.K) (hVx₀ : V x₀ = 0)
    (_hV_nn : ∀ x ∈ body.K, 0 ≤ V x) :
    ∀ t : ℝ, 0 < t → t < 1 →
      t ^ (d : ℝ) * gibbsPartition (base body) (k * t) V ≤
        gibbsPartition (base body) k V := by
  intro t ht0 ht1
  have hK_m : MeasurableSet (body.K) := (body.compact.isClosed).measurableSet
  have : IsFiniteMeasure (base body) := finite body
  let T : (Fin d → ℝ) → (Fin d → ℝ) := fun x => (1 - t) • x₀ + t • x
  have hT_mem : ∀ x ∈ body.K, T x ∈ body.K := fun x hx =>
    body.convex hx₀ hx (by linarith) ht0.le (by ring)
  have hV_T : ∀ x ∈ body.K, V (T x) ≤ t * V x := fun x hx => by
    have h1 := hV_conv.2 hx₀ hx (by linarith : 0 ≤ 1 - t) ht0.le (by ring)
    simp only [smul_eq_mul, hVx₀, mul_zero, zero_add] at h1
    exact h1
  let F : (Fin d → ℝ) → ℝ := Set.indicator (body.K) (fun y => Real.exp (-k * V y))
  have hF_nn : ∀ y, 0 ≤ F y := fun y => Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) y
  have hF_int_on : IntegrableOn (fun y => Real.exp (-k * V y)) (body.K) volume := by
    have hfin : IsFiniteMeasure (volume.restrict (body.K)) := finite body
    exact Integrable.of_bound (Real.measurable_exp.comp (measurable_const.mul hV_m)).aestronglyMeasurable
      (Real.exp (|k| * B)) (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans (by
          rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_left (hV_bdd y) (abs_nonneg _))))
  have hF_int : Integrable F volume := (integrable_indicator_iff hK_m).mpr hF_int_on
  have hZ_eq : gibbsPartition (base body) k V = ∫ y, F y ∂volume := by
    unfold gibbsPartition base
    exact (integral_indicator hK_m).symm
  have hcov : ∫ x, F (T x) ∂volume = (t ^ d)⁻¹ * ∫ y, F y ∂volume := by
    have h1 : ∫ x, F ((1 - t) • x₀ + t • x) ∂volume =
        (t ^ Module.finrank ℝ (Fin d → ℝ))⁻¹ • ∫ x, F ((1 - t) • x₀ + x) ∂volume := by
      exact Measure.integral_comp_smul_of_nonneg volume (fun u => F ((1 - t) • x₀ + u)) t (hR := ht0.le)
    have h2 : ∫ x, F ((1 - t) • x₀ + x) ∂volume = ∫ y, F y ∂volume := by
      have hmp := MeasureTheory.measurePreserving_add_left (volume : Measure (Fin d → ℝ)) ((1 - t) • x₀)
      rw [← integral_map hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hF_int.aestronglyMeasurable),
          hmp.map_eq]
    have hfr : Module.finrank ℝ (Fin d → ℝ) = d := by simp
    rw [h1, h2, hfr, smul_eq_mul]
  let G : (Fin d → ℝ) → ℝ := Set.indicator (body.K) (fun x => Real.exp (-(k * t) * V x))
  have hG_int_on : IntegrableOn (fun x => Real.exp (-(k * t) * V x)) (body.K) volume := by
    have hfin : IsFiniteMeasure (volume.restrict (body.K)) := finite body
    exact Integrable.of_bound (Real.measurable_exp.comp (measurable_const.mul hV_m)).aestronglyMeasurable
      (Real.exp (|k * t| * B)) (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans (by
          rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_left (hV_bdd x) (abs_nonneg _))))
  have hG_int : Integrable G volume := (integrable_indicator_iff hK_m).mpr hG_int_on
  have hFT_int : Integrable (fun x => F (T x)) volume := by
    have hT_c : Continuous T := continuous_const.add (continuous_const_smul t)
    have hT_m : Measurable T := hT_c.measurable
    have hF_m : Measurable F := (Real.measurable_exp.comp (measurable_const.mul hV_m)).indicator hK_m
    have hpre_fin : volume (T ⁻¹' body.K) < ⊤ := by
      have hpre_eq : T ⁻¹' body.K =
          (t⁻¹) • ((-(1 - t) • x₀) +ᵥ body.K) := by
        ext x
        simp only [Set.mem_preimage, Set.mem_smul_set, Set.mem_vadd_set, vadd_eq_add, T]
        constructor
        · intro hx
          refine ⟨t • x, ⟨(1 - t) • x₀ + t • x, hx, ?_⟩, ?_⟩
          · ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          · rw [smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]
        · rintro ⟨u, ⟨y, hy, rfl⟩, rfl⟩
          have heq : (1 - t) • x₀ + t • (t⁻¹ • (-(1 - t) • x₀ + y)) = y := by
            rw [smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]
            ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          rwa [heq]
      rw [hpre_eq, Measure.addHaar_smul, measure_vadd]
      have hK_fin : volume (body.K) < ⊤ := by
        have := (finite body).measure_univ_lt_top
        rwa [base, Measure.restrict_apply_univ] at this
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK_fin
    have hFT_on : IntegrableOn (fun x => F (T x)) (T ⁻¹' body.K) volume := by
      have hfin : IsFiniteMeasure (volume.restrict (T ⁻¹' body.K)) := ⟨by rwa [Measure.restrict_apply_univ]⟩
      refine Integrable.of_bound (hF_m.comp hT_m).aestronglyMeasurable (Real.exp (|k| * B)) (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hF_nn (T x))]
      dsimp only [F]
      by_cases hx : T x ∈ body.K
      · rw [Set.indicator_of_mem hx]
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans (by
          rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_left (hV_bdd (T x)) (abs_nonneg _)))
      · rw [Set.indicator_of_notMem hx]; exact (Real.exp_pos _).le
    have hFT_ind : (fun x => F (T x)) = Set.indicator (T ⁻¹' body.K) (fun x => F (T x)) := by
      funext x
      by_cases hx : T x ∈ body.K
      · exact (Set.indicator_of_mem (show x ∈ T ⁻¹' body.K from hx) (fun x => F (T x))).symm
      · rw [Set.indicator_of_notMem (show x ∉ T ⁻¹' body.K from hx)]
        exact Set.indicator_of_notMem hx _
    rw [hFT_ind]
    exact (integrable_indicator_iff (hT_m hK_m)).mpr hFT_on
  have hle_pt : ∀ x, G x ≤ F (T x) := fun x => by
    dsimp only [G, F]
    by_cases hx : x ∈ body.K
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hT_mem x hx)]
      exact Real.exp_le_exp.mpr (by nlinarith [hV_T x hx, hk])
    · rw [Set.indicator_of_notMem hx]; exact hF_nn (T x)
  have hint_le : ∫ x, G x ∂volume ≤ ∫ x, F (T x) ∂volume :=
    integral_mono hG_int hFT_int hle_pt
  have hZkt_eq : gibbsPartition (base body) (k * t) V = ∫ x, G x ∂volume := by
    unfold gibbsPartition base
    exact (integral_indicator hK_m).symm
  rw [hZkt_eq, hZ_eq, Real.rpow_natCast]
  have htd_pos : 0 < t ^ d := pow_pos ht0 d
  calc t ^ d * ∫ x, G x ∂volume
      ≤ t ^ d * ∫ x, F (T x) ∂volume := mul_le_mul_of_nonneg_left hint_le htd_pos.le
    _ = t ^ d * ((t ^ d)⁻¹ * ∫ y, F y ∂volume) := by rw [hcov]
    _ = ∫ y, F y ∂volume := by rw [← mul_assoc, mul_inv_cancel₀ htd_pos.ne', one_mul]

set_option maxHeartbeats 1500000 in
theorem utility {d : ℕ} (body : Body d) {k : ℝ}
    (hk : 0 < k)
    {V : (Fin d → ℝ) → ℝ} (hV_m : Measurable V) (hV_contOn : ContinuousOn V (body.K))
    (hV_conv : ConvexOn ℝ (body.K) V)
    {xstar : Fin d → ℝ} (hxstar : xstar ∈ body.K) :
    let π := gibbsMeasure (base body) k V
    Integrable (fun x => V x - V xstar) π ∧
    ∫ x, (V x - V xstar) ∂π ≤ (d : ℝ) / k := by
  intro π
  have : IsFiniteMeasure (base body) := finite body
  have hν_pos : base body Set.univ ≠ 0 := positive body
  have hK_comp : IsCompact (body.K) := body.compact
  have hK_ne : (body.K).Nonempty := ⟨0, body.zero⟩
  obtain ⟨x₀, hx₀, hx₀_min⟩ := hK_comp.exists_isMinOn hK_ne hV_contOn
  obtain ⟨MV, hMV⟩ := hK_comp.exists_bound_of_continuousOn hV_contOn
  let Vc : (Fin d → ℝ) → ℝ := fun x => if x ∈ body.K then V x else V x₀
  have hK_m : MeasurableSet (body.K) := (body.compact.isClosed).measurableSet
  have hVc_m : Measurable Vc := hV_m.ite hK_m measurable_const
  have hVc_bdd : ∀ x, |Vc x| ≤ MV := fun x => by
    dsimp only [Vc]; split_ifs with hx
    · simpa [Real.norm_eq_abs] using hMV x hx
    · simpa [Real.norm_eq_abs] using hMV x₀ hx₀
  have hVc_eq_ae : ∀ᵐ x ∂(base body), Vc x = V x := by
    unfold base
    rw [ae_restrict_iff' hK_m]
    exact ae_of_all _ fun x hx => by dsimp only [Vc]; simp only [hx, ↓reduceIte]
  have hπ_eq : π = gibbsMeasure (base body) k Vc := by
    unfold π gibbsMeasure gibbsPartition
    have hZ : ∫ x, Real.exp (-k * V x) ∂(base body) =
        ∫ x, Real.exp (-k * Vc x) ∂(base body) :=
      integral_congr_ae (hVc_eq_ae.mono fun x hx => by dsimp only; rw [hx])
    have hwd : (base body).withDensity (fun x => ENNReal.ofReal (Real.exp (-k * V x))) =
        (base body).withDensity (fun x => ENNReal.ofReal (Real.exp (-k * Vc x))) :=
      withDensity_congr_ae (hVc_eq_ae.mono fun x hx => by dsimp only; rw [hx])
    rw [hZ, hwd]
  have : IsProbabilityMeasure π := by
    rw [hπ_eq]; exact gibbsMeasure_isProbabilityMeasure hν_pos k hVc_m hVc_bdd
  let Vt : (Fin d → ℝ) → ℝ := fun x => Vc x - V x₀
  have hVt_m : Measurable Vt := hVc_m.sub measurable_const
  have hVt_bdd : ∀ x, |Vt x| ≤ 2 * MV := fun x => by
    have hVx0 : |V x₀| ≤ MV := by simpa [Real.norm_eq_abs] using hMV x₀ hx₀
    have hVx : |Vc x| ≤ MV := hVc_bdd x
    exact (abs_sub _ _).trans (by linarith)
  have hVt_conv : ConvexOn ℝ (body.K) Vt := by
    refine ⟨body.convex, fun x hx y hy a b ha hb hab => ?_⟩
    have hm : a • x + b • y ∈ body.K := body.convex hx hy ha hb hab
    dsimp only [Vt, Vc]
    simp only [hx, hy, hm, ↓reduceIte, smul_eq_mul]
    have h1 := hV_conv.2 hx hy ha hb hab
    simp only [smul_eq_mul] at h1
    have h0 : V x₀ = a * V x₀ + b * V x₀ := by rw [← add_mul, hab, one_mul]
    linarith
  have hVt_x₀ : Vt x₀ = 0 := by dsimp only [Vt, Vc]; simp only [hx₀, ↓reduceIte, sub_self]
  have hVt_nn : ∀ x ∈ body.K, 0 ≤ Vt x := fun x hx => by
    dsimp only [Vt, Vc]; simp only [hx, ↓reduceIte]; exact sub_nonneg.mpr (hx₀_min hx)
  have hπ_shift : π = gibbsMeasure (base body) k Vt := by
    rw [hπ_eq]; exact (gibbsMeasure_sub_const hν_pos k (V x₀) hVc_m hVc_bdd).symm
  obtain ⟨hZk_pos, _⟩ := gibbsPartition_pos_and_integrable hν_pos k hVt_m hVt_bdd
  have hderiv := hasDerivAt_gibbsPartition hν_pos k hVt_m hVt_bdd
  have hcontract := contract body hk hVt_m hVt_bdd hVt_conv hx₀ hVt_x₀ hVt_nn
  have hkE_le : k * ∫ x, Vt x ∂(gibbsMeasure (base body) k Vt) ≤ (d : ℝ) :=
    gibbs_scaling_utility_bound hk hZk_pos hderiv hcontract
  rw [← hπ_shift] at hkE_le
  have hπ_ae : ∀ᵐ x ∂π, x ∈ body.K := supported body V
  have hint_V : Integrable (fun x => V x - V xstar) π := by
    refine Integrable.of_bound (hV_m.sub measurable_const).aestronglyMeasurable (2 * MV) ?_
    filter_upwards [hπ_ae] with x hx
    rw [Real.norm_eq_abs]
    have h1 : |V x| ≤ MV := by simpa [Real.norm_eq_abs] using hMV x hx
    have h2 : |V xstar| ≤ MV := by simpa [Real.norm_eq_abs] using hMV xstar hxstar
    exact (abs_sub _ _).trans (by linarith)
  have hint_Vt : Integrable Vt π :=
    Integrable.of_bound hVt_m.aestronglyMeasurable (2 * MV)
      (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hVt_bdd x)
  refine ⟨hint_V, ?_⟩
  have hle_ae : ∀ᵐ x ∂π, V x - V xstar ≤ Vt x := by
    filter_upwards [hπ_ae] with x hx
    dsimp only [Vt, Vc]; simp only [hx, ↓reduceIte]
    have hmin : V x₀ ≤ V xstar := hx₀_min hxstar
    linarith
  calc ∫ x, (V x - V xstar) ∂π
      ≤ ∫ x, Vt x ∂π := integral_mono_ae hint_V hint_Vt hle_ae
    _ ≤ (d : ℝ) / k := (le_div_iff₀ hk).mpr (by linarith)

def moment {d : ℕ} (body : Body d) (k s κ : ℝ) (V : (Fin d → ℝ) → ℝ) : Prop :=
  let π := gibbsMeasure (base body) k V
  ∀ (g : (Fin d → ℝ) → ℝ), Measurable g →
    (∀ x y, x ∈ body.K → y ∈ body.K → |g x - g y| ≤ body.ρ (x - y)) →
    ∀ t : ℝ,
      Real.log (∫ x, Real.exp (t * (g x - ∫ y, g y ∂π)) ∂π) ≤
        |t| ^ dualExp s / (dualExp s * (2 * s * κ) ^ (dualExp s - 1))

set_option maxHeartbeats 3000000 in
theorem concentration {d : ℕ} (body : Body d) {k s κ : ℝ}
    (hs : 1 < s) (hk : 0 < k) (hκ : 0 < κ)
    {V : (Fin d → ℝ) → ℝ} (hV_m : Measurable V) {BV : ℝ} (hV_bdd : ∀ x, |V x| ≤ BV)
    (hdef : ∀ x y, x ∈ body.K → y ∈ body.K →
      k * V ((1 / 2 : ℝ) • (x + y)) ≤ (k * V x + k * V y) / 2 - κ * (body.ρ (x - y)) ^ s) :
    moment body k s κ V := by
  intro g hg_m hg_lip t
  let ν := base body
  have : IsFiniteMeasure ν := finite body
  have hν_pos : ν Set.univ ≠ 0 := positive body
  let π := gibbsMeasure ν k V
  have : IsProbabilityMeasure π := gibbsMeasure_isProbabilityMeasure hν_pos k hV_m hV_bdd
  obtain ⟨hZ_pos, hint_Z⟩ := gibbsPartition_pos_and_integrable hν_pos k hV_m hV_bdd
  have hK_m : MeasurableSet (body.K) := (body.compact.isClosed).measurableSet
  have h0_mem : (0 : Fin d → ℝ) ∈ body.K := body.zero

  let Rs : ℝ := 2
  have hRs : 0 < Rs := by norm_num [Rs]
  let g0 : (Fin d → ℝ) → ℝ := fun x => if x ∈ body.K then g x - g 0 else 0
  have hg0_m : Measurable g0 := (hg_m.sub measurable_const).ite hK_m measurable_const
  have hg0_bdd : ∀ x, |g0 x| ≤ Rs := fun x => by
    dsimp [g0]; split_ifs with hx
    · have h1 := hg_lip x 0 hx h0_mem
      rw [sub_zero] at h1
      exact h1.trans (body.radius x hx)
    · rw [abs_zero]; exact hRs.le
  have hπ_ae : ∀ᵐ x ∂π, x ∈ body.K := supported body V
  have hmean_eq : ∫ y, g y ∂π = ∫ y, g0 y ∂π + g 0 := by
    have hint_g0 : Integrable g0 π :=
      Integrable.of_bound hg0_m.aestronglyMeasurable Rs
        (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hg0_bdd x)
    have hshift : ∀ᵐ y ∂π, g y = g0 y + g 0 := hπ_ae.mono fun y hy => by
      dsimp [g0]; simp only [hy, ↓reduceIte]; ring
    rw [integral_congr_ae hshift, integral_add hint_g0 (integrable_const _),
        integral_const, probReal_univ, one_smul]
  have hcenter_ae : ∀ᵐ x ∂π, t * (g x - ∫ y, g y ∂π) = t * (g0 x - ∫ y, g0 y ∂π) :=
    hπ_ae.mono fun x hx => by
      rw [hmean_eq]; dsimp [g0]; simp only [hx, ↓reduceIte]; ring
  rw [integral_congr_ae (hcenter_ae.mono fun x hx => congrArg Real.exp hx)]
  let cost : ℝ := |t| ^ dualExp s / (dualExp s * (2 * s * κ) ^ (dualExp s - 1))
  let f_pl : (Fin d → ℝ) → ℝ := fun x =>
    if x ∈ body.K then Real.exp (-k * V x + t * g0 x - cost / 2) else 0
  let g_pl : (Fin d → ℝ) → ℝ := fun y =>
    if y ∈ body.K then Real.exp (-k * V y - t * g0 y - cost / 2) else 0
  let h_pl : (Fin d → ℝ) → ℝ := fun z =>
    if z ∈ body.K then Real.exp (-k * V z) else 0
  have hf_m : Measurable f_pl :=
    (Real.measurable_exp.comp (((measurable_const.mul hV_m).add (measurable_const.mul hg0_m)).sub measurable_const)).ite
      hK_m measurable_const
  have hg_pl_m : Measurable g_pl :=
    (Real.measurable_exp.comp (((measurable_const.mul hV_m).sub (measurable_const.mul hg0_m)).sub measurable_const)).ite
      hK_m measurable_const
  have hh_m : Measurable h_pl :=
    (Real.measurable_exp.comp (measurable_const.mul hV_m)).ite hK_m measurable_const
  have hf_nn : ∀ x, 0 ≤ f_pl x := fun x => by dsimp [f_pl]; split_ifs <;> positivity
  have hg_pl_nn : ∀ y, 0 ≤ g_pl y := fun y => by dsimp [g_pl]; split_ifs <;> positivity
  have hh_nn : ∀ z, 0 ≤ h_pl z := fun z => by dsimp [h_pl]; split_ifs <;> positivity
  have hMf : ∀ x, f_pl x ≤ Real.exp (k * BV + |t| * Rs - cost / 2) := fun x => by
    dsimp [f_pl]; split_ifs
    · refine Real.exp_le_exp.mpr ?_
      have h1 : -k * V x ≤ k * BV := by nlinarith [neg_abs_le (V x), hV_bdd x]
      have h2 : t * g0 x ≤ |t| * Rs :=
        (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hg0_bdd x) (abs_nonneg t))
      linarith
    · positivity
  have hMg : ∀ y, g_pl y ≤ Real.exp (k * BV + |t| * Rs - cost / 2) := fun y => by
    dsimp [g_pl]; split_ifs
    · refine Real.exp_le_exp.mpr ?_
      have h1 : -k * V y ≤ k * BV := by nlinarith [neg_abs_le (V y), hV_bdd y]
      have h2 : -(t * g0 y) ≤ |t| * Rs :=
        (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hg0_bdd y) (abs_nonneg t))
      linarith
    · positivity
  have hsupp_ball : ∀ x : Fin d → ℝ, (∃ i : Fin d, x i ∉ Set.Icc (-1 : ℝ) 1) → x ∉ body.K := by
    intro x ⟨i, hi⟩ hx
    apply hi
    exact abs_le.mp (body.box x hx i)
  have hf_supp : ∀ x, (∃ i : Fin d, x i ∉ Set.Icc (-1 : ℝ) 1) → f_pl x = 0 := fun x hx => by
    dsimp [f_pl]; simp [hsupp_ball x hx]
  have hg_supp' : ∀ y, (∃ i : Fin d, y i ∉ Set.Icc (-1 : ℝ) 1) → g_pl y = 0 := fun y hy => by
    dsimp [g_pl]; simp [hsupp_ball y hy]
  have hmid : ∀ x y, Real.sqrt (f_pl x * g_pl y) ≤ h_pl ((1 / 2 : ℝ) • (x + y)) := fun x y => by
    dsimp [f_pl, g_pl, h_pl]
    by_cases hx : x ∈ body.K
    · by_cases hy : y ∈ body.K
      · have hm : (1 / 2 : ℝ) • (x + y) ∈ body.K := by
          have := body.convex hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
          simpa [smul_add] using this
        simp only [hx, hy, hm, ↓reduceIte]
        rw [← Real.exp_add, Real.sqrt_eq_rpow, ← Real.exp_mul]
        refine Real.exp_le_exp.mpr ?_
        have hdiff_g : t * (g0 x - g0 y) ≤ |t| * body.ρ (x - y) := by
          have h1 : |g0 x - g0 y| ≤ body.ρ (x - y) := by
            dsimp [g0]; simp only [hx, hy, ↓reduceIte]
            have : (g x - g 0) - (g y - g 0) = g x - g y := by ring
            rw [this]; exact hg_lip x y hx hy
          calc t * (g0 x - g0 y) ≤ |t * (g0 x - g0 y)| := le_abs_self _
            _ = |t| * |g0 x - g0 y| := abs_mul _ _
            _ ≤ |t| * body.ρ (x - y) := mul_le_mul_of_nonneg_left h1 (abs_nonneg t)
        have hfenchel := fenchel_power_sup_le hs hκ (body.nn (x - y)) (t := t)
        have hdef_xy := hdef x y hx hy
        dsimp [cost] at *
        linarith
      · simp [hy]; positivity
    · simp [hx]; positivity
  have hPL := prekopa_leindler_pi d (R := 1) (by norm_num) hf_m hg_pl_m hh_m
    hf_nn hg_pl_nn hh_nn hMf hMg hf_supp hg_supp' hmid
  have hIh_eq : ∫⁻ z, ENNReal.ofReal (h_pl z) = ENNReal.ofReal (gibbsPartition ν k V) := by
    have h1 : ∫⁻ z, ENNReal.ofReal (h_pl z) = ∫⁻ z, ENNReal.ofReal (Real.exp (-k * V z)) ∂ν := by
      unfold ν base
      rw [← lintegral_indicator hK_m]
      refine lintegral_congr fun z => ?_
      dsimp [h_pl]; by_cases hz : z ∈ body.K <;> simp [hz]
    rw [h1, ← ofReal_integral_eq_lintegral_ofReal hint_Z (ae_of_all _ fun z => (Real.exp_pos _).le)]
    rfl
  have hIf_eq : ∫ x, f_pl x = Real.exp (-cost / 2) * gibbsPartition ν k V * ∫ x, Real.exp (t * g0 x) ∂π := by
    have h1 : ∫ x, f_pl x = ∫ x, Real.exp (-cost / 2) * (Real.exp (t * g0 x) * Real.exp (-k * V x)) ∂ν := by
      unfold ν base
      rw [← integral_indicator hK_m]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp [f_pl]; by_cases hx : x ∈ body.K
      · simp only [hx, ↓reduceIte, Set.indicator_of_mem]
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      · simp [hx]
    have hint_eg0 : Integrable (fun x => Real.exp (t * g0 x)) π :=
      Integrable.of_bound (Real.measurable_exp.comp (measurable_const.mul hg0_m)).aestronglyMeasurable
        (Real.exp (|t| * Rs)) (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_exp.mpr ((le_abs_self _).trans (by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hg0_bdd x) (abs_nonneg t))))
    have hdens_m : Measurable (fun x : Fin d → ℝ => ENNReal.ofReal (Real.exp (-k * V x))) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul hV_m))
    have hpi_int : ∫ x, Real.exp (t * g0 x) ∂π =
        (gibbsPartition ν k V)⁻¹ * ∫ x, Real.exp (t * g0 x) * Real.exp (-k * V x) ∂ν := by
      unfold π gibbsMeasure
      rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hZ_pos.le, smul_eq_mul]
      congr 1
      rw [integral_withDensity_eq_integral_toReal_smul hdens_m (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm]
    rw [h1, integral_const_mul, hpi_int]
    field_simp [hZ_pos.ne']
  have hIg_eq : ∫ y, g_pl y = Real.exp (-cost / 2) * gibbsPartition ν k V * ∫ y, Real.exp (-t * g0 y) ∂π := by
    have h1 : ∫ y, g_pl y = ∫ y, Real.exp (-cost / 2) * (Real.exp (-t * g0 y) * Real.exp (-k * V y)) ∂ν := by
      unfold ν base
      rw [← integral_indicator hK_m]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp [g_pl]; by_cases hy : y ∈ body.K
      · simp only [hy, ↓reduceIte, Set.indicator_of_mem]
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      · simp [hy]
    have hdens_m : Measurable (fun x : Fin d → ℝ => ENNReal.ofReal (Real.exp (-k * V x))) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul hV_m))
    have hpi_int : ∫ y, Real.exp (-t * g0 y) ∂π =
        (gibbsPartition ν k V)⁻¹ * ∫ y, Real.exp (-t * g0 y) * Real.exp (-k * V y) ∂ν := by
      unfold π gibbsMeasure
      rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hZ_pos.le, smul_eq_mul]
      congr 1
      rw [integral_withDensity_eq_integral_toReal_smul hdens_m (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm]
    rw [h1, integral_const_mul, hpi_int]
    field_simp [hZ_pos.ne']
  rw [hIh_eq] at hPL
  have hPL_real : Real.sqrt ((∫ x, f_pl x) * (∫ y, g_pl y)) ≤ gibbsPartition ν k V :=
    (ENNReal.ofReal_le_ofReal_iff hZ_pos.le).mp hPL
  have hprod_le : (∫ x, Real.exp (t * g0 x) ∂π) * (∫ y, Real.exp (-t * g0 y) ∂π) ≤ Real.exp cost := by
    have hsq : (∫ x, f_pl x) * (∫ y, g_pl y) ≤ (gibbsPartition ν k V) ^ 2 := by
      have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hPL_real 2
      rwa [Real.sq_sqrt (mul_nonneg (integral_nonneg hf_nn) (integral_nonneg hg_pl_nn))] at h1
    rw [hIf_eq, hIg_eq] at hsq
    have hrew : Real.exp (-cost / 2) * gibbsPartition ν k V * (∫ x, Real.exp (t * g0 x) ∂π) *
        (Real.exp (-cost / 2) * gibbsPartition ν k V * (∫ y, Real.exp (-t * g0 y) ∂π)) =
        (gibbsPartition ν k V) ^ 2 * Real.exp (-cost) *
          ((∫ x, Real.exp (t * g0 x) ∂π) * (∫ y, Real.exp (-t * g0 y) ∂π)) := by
      have hexp : Real.exp (-cost / 2) * Real.exp (-cost / 2) = Real.exp (-cost) := by
        rw [← Real.exp_add]; congr 1; ring
      calc _ = (gibbsPartition ν k V) ^ 2 * (Real.exp (-cost / 2) * Real.exp (-cost / 2)) *
              ((∫ x, Real.exp (t * g0 x) ∂π) * (∫ y, Real.exp (-t * g0 y) ∂π)) := by ring
        _ = _ := by rw [hexp]
    rw [hrew] at hsq
    have hdiv : Real.exp (-cost) * ((∫ x, Real.exp (t * g0 x) ∂π) * (∫ y, Real.exp (-t * g0 y) ∂π)) ≤ 1 := by
      have hZ2 : 0 < (gibbsPartition ν k V) ^ 2 := sq_pos_of_pos hZ_pos
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hdiv (Real.exp_pos cost).le
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_one] at hmul
    exact hmul
  have hint_g0 : Integrable g0 π :=
    Integrable.of_bound hg0_m.aestronglyMeasurable Rs
      (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hg0_bdd x)
  have hint_neg_eg0 : Integrable (fun y => Real.exp (-t * g0 y)) π :=
    Integrable.of_bound (Real.measurable_exp.comp (measurable_const.mul hg0_m)).aestronglyMeasurable
      (Real.exp (|t| * Rs)) (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans (by
          rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_left (hg0_bdd y) (abs_nonneg t))))
  have hjensen : Real.exp (-t * ∫ y, g0 y ∂π) ≤ ∫ y, Real.exp (-t * g0 y) ∂π := by
    have hj := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (ae_of_all _ fun _ => Set.mem_univ _) (hint_g0.const_mul (-t)) hint_neg_eg0
    rwa [integral_const_mul] at hj
  have hmgf_pos : 0 < ∫ x, Real.exp (t * (g0 x - ∫ y, g0 y ∂π)) ∂π := by
    have hlow : ∀ x, Real.exp (-|t| * (2 * Rs)) ≤ Real.exp (t * (g0 x - ∫ y, g0 y ∂π)) := fun x => by
      refine Real.exp_le_exp.mpr ?_
      have hmean_le : |∫ y, g0 y ∂π| ≤ Rs :=
        (abs_integral_le_integral_abs).trans ((integral_mono hint_g0.norm (integrable_const Rs)
          (fun y => by simpa [Real.norm_eq_abs] using hg0_bdd y)).trans (by simp))
      have hdiff : |g0 x - ∫ y, g0 y ∂π| ≤ 2 * Rs :=
        (abs_sub _ _).trans (by linarith [hg0_bdd x, hmean_le])
      have h1 : -(t * (g0 x - ∫ y, g0 y ∂π)) ≤ |t| * (2 * Rs) :=
        (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdiff (abs_nonneg t))
      linarith
    have hint_lhs : Integrable (fun x => Real.exp (t * (g0 x - ∫ y, g0 y ∂π))) π :=
      Integrable.of_bound (Real.measurable_exp.comp (measurable_const.mul (hg0_m.sub measurable_const))).aestronglyMeasurable
        (Real.exp (|t| * (2 * Rs))) (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          refine Real.exp_le_exp.mpr ?_
          have hmean_le : |∫ y, g0 y ∂π| ≤ Rs :=
            (abs_integral_le_integral_abs).trans ((integral_mono hint_g0.norm (integrable_const Rs)
              (fun y => by simpa [Real.norm_eq_abs] using hg0_bdd y)).trans (by simp))
          have hdiff : |g0 x - ∫ y, g0 y ∂π| ≤ 2 * Rs :=
            (abs_sub _ _).trans (by linarith [hg0_bdd x, hmean_le])
          exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdiff (abs_nonneg t)))
    have hge := integral_mono (integrable_const (Real.exp (-|t| * (2 * Rs)))) hint_lhs hlow
    rw [integral_const, probReal_univ, one_smul] at hge
    exact lt_of_lt_of_le (Real.exp_pos _) hge
  have hmgf_le : ∫ x, Real.exp (t * (g0 x - ∫ y, g0 y ∂π)) ∂π ≤ Real.exp cost := by
    have hfac : ∫ x, Real.exp (t * (g0 x - ∫ y, g0 y ∂π)) ∂π =
        (∫ x, Real.exp (t * g0 x) ∂π) * Real.exp (-t * ∫ y, g0 y ∂π) := by
      have heq : (fun x => Real.exp (t * (g0 x - ∫ y, g0 y ∂π))) =
          fun x => Real.exp (t * g0 x) * Real.exp (-t * ∫ y, g0 y ∂π) := funext fun x => by
        rw [← Real.exp_add]; congr 1; ring
      rw [heq, integral_mul_const]
    rw [hfac]
    exact (mul_le_mul_of_nonneg_left hjensen (integral_nonneg fun _ => (Real.exp_pos _).le)).trans hprod_le
  exact (Real.log_le_iff_le_exp hmgf_pos).mpr hmgf_le

set_option maxHeartbeats 3000000 in
theorem stability {d : ℕ} (body : Body d) {l n k N : ℝ}
    (hl1 : 1 < l) (hn : 0 < n) (hk : 0 < k) (hN : 0 < N)
    {V V' : (Fin d → ℝ) → ℝ} (hV_m : Measurable V) (hV'_m : Measurable V')
    {BV BV' : ℝ} (hV_bdd : ∀ x, |V x| ≤ BV) (hV'_bdd : ∀ x, |V' x| ≤ BV')
    (hdiff_lip : ∀ x y, x ∈ body.K → y ∈ body.K →
      |(n / 2) * (V' x - V x) - (n / 2) * (V' y - V y)| ≤ body.ρ (x - y)) :
    let κ := k / (n * N ^ (l - 1))
    moment body k l κ V →
    moment body k l κ V' →
    ∀ (f : (Fin d → ℝ) → ℝ), Measurable f →
      (∀ x y, x ∈ body.K → y ∈ body.K → |f x - f y| ≤ body.ρ (x - y)) →
      |∫ x, f x ∂(gibbsMeasure (base body) k V) -
        ∫ x, f x ∂(gibbsMeasure (base body) k V')| ≤ N := by

  intro κ hEq8_V hEq8_V'
  let Rl : ℝ := 2
  have hRl : 0 < Rl := by norm_num [Rl]
  have hl0 : 0 < l := by linarith
  have hκ : 0 < κ := by positivity
  let ν := base body
  have : IsFiniteMeasure ν := finite body
  have hν_pos : ν Set.univ ≠ 0 := positive body
  let π := gibbsMeasure ν k V
  let π' := gibbsMeasure ν k V'
  have : IsProbabilityMeasure π := gibbsMeasure_isProbabilityMeasure hν_pos k hV_m hV_bdd
  have : IsProbabilityMeasure π' := gibbsMeasure_isProbabilityMeasure hν_pos k hV'_m hV'_bdd
  have hlp_le_Rl := body.radius
  let LipTests : Set ((Fin d → ℝ) → ℝ) :=
    {f | Measurable f ∧ ∀ x y, x ∈ body.K → y ∈ body.K → |f x - f y| ≤ body.ρ (x - y)}
  let DiffSet : Set ℝ := (fun f => ∫ x, f x ∂π - ∫ x, f x ∂π') '' LipTests
  have h0_in : (0 : ℝ) ∈ DiffSet :=
    ⟨fun _ => 0, ⟨measurable_const, fun _ _ _ _ => by simp [body.nn]⟩, by simp⟩
  have hbdd_above : BddAbove DiffSet := by
    refine ⟨2 * Rl, ?_⟩
    rintro _ ⟨f, ⟨hf_m, hf_lip⟩, rfl⟩
    have h0_mem : (0 : Fin d → ℝ) ∈ body.K := body.zero
    have hπ_ae : ∀ᵐ x ∂π, x ∈ body.K := supported body V
    have hπ'_ae : ∀ᵐ x ∂π', x ∈ body.K := supported body V'
    have hshift : ∫ x, f x ∂π - ∫ x, f x ∂π' =
        ∫ x, (f x - f 0) ∂π - ∫ x, (f x - f 0) ∂π' := by
      have hint1 : Integrable (fun x => f x - f 0) π := by
        refine Integrable.of_bound (hf_m.sub measurable_const).aestronglyMeasurable Rl ?_
        filter_upwards [hπ_ae] with x hx
        rw [Real.norm_eq_abs]; exact (hf_lip x 0 hx h0_mem).trans (by rw [sub_zero]; exact hlp_le_Rl x hx)
      have hint2 : Integrable (fun x => f x - f 0) π' := by
        refine Integrable.of_bound (hf_m.sub measurable_const).aestronglyMeasurable Rl ?_
        filter_upwards [hπ'_ae] with x hx
        rw [Real.norm_eq_abs]; exact (hf_lip x 0 hx h0_mem).trans (by rw [sub_zero]; exact hlp_le_Rl x hx)
      have h1 : Integrable f π := by
        have : f = fun x => (f x - f 0) + f 0 := funext fun x => by ring
        rw [this]; exact hint1.add (integrable_const _)
      have h2 : Integrable f π' := by
        have : f = fun x => (f x - f 0) + f 0 := funext fun x => by ring
        rw [this]; exact hint2.add (integrable_const _)
      rw [integral_sub h1 (integrable_const (f 0)), integral_sub h2 (integrable_const (f 0)),
          integral_const, integral_const, probReal_univ, probReal_univ, one_smul]
      ring
    dsimp only; rw [hshift]
    have hb1 : |∫ x, (f x - f 0) ∂π| ≤ Rl := by
      calc |∫ x, (f x - f 0) ∂π|
          ≤ ∫ x, |f x - f 0| ∂π := abs_integral_le_integral_abs
        _ ≤ ∫ _x, Rl ∂π := by
            have hint_a : Integrable (fun x => |f x - f 0|) π := by
              refine Integrable.of_bound ((hf_m.sub measurable_const).norm).aestronglyMeasurable Rl ?_
              filter_upwards [hπ_ae] with x hx
              rw [Real.norm_eq_abs, abs_abs]
              exact (hf_lip x 0 hx h0_mem).trans (by rw [sub_zero]; exact hlp_le_Rl x hx)
            refine integral_mono_ae hint_a (integrable_const Rl) ?_
            filter_upwards [hπ_ae] with x hx
            exact (hf_lip x 0 hx h0_mem).trans (by rw [sub_zero]; exact hlp_le_Rl x hx)
        _ = Rl := by simp
    have hb2 : |∫ x, (f x - f 0) ∂π'| ≤ Rl := by
      calc |∫ x, (f x - f 0) ∂π'|
          ≤ ∫ x, |f x - f 0| ∂π' := abs_integral_le_integral_abs
        _ ≤ ∫ _x, Rl ∂π' := by
            have hint_a : Integrable (fun x => |f x - f 0|) π' := by
              refine Integrable.of_bound ((hf_m.sub measurable_const).norm).aestronglyMeasurable Rl ?_
              filter_upwards [hπ'_ae] with x hx
              rw [Real.norm_eq_abs, abs_abs]
              exact (hf_lip x 0 hx h0_mem).trans (by rw [sub_zero]; exact hlp_le_Rl x hx)
            refine integral_mono_ae hint_a (integrable_const Rl) ?_
            filter_upwards [hπ'_ae] with x hx
            exact (hf_lip x 0 hx h0_mem).trans (by rw [sub_zero]; exact hlp_le_Rl x hx)
        _ = Rl := by simp
    linarith [le_abs_self (∫ x, (f x - f 0) ∂π), neg_abs_le (∫ x, (f x - f 0) ∂π')]
  let W : ℝ := sSup DiffSet
  have hW_nn : 0 ≤ W := le_csSup hbdd_above h0_in
  obtain ⟨hkl1_ne, hkl2_ne, hsym_eq⟩ := gibbs_symmetric_kl_eq hν_pos k hV_m hV'_m hV_bdd hV'_bdd
  have hkl_lower : ∀ (μ μ' : Measure (Fin d → ℝ)) (U U' : (Fin d → ℝ) → ℝ),
      μ = gibbsMeasure ν k U → μ' = gibbsMeasure ν k U' →
      IsProbabilityMeasure μ → IsProbabilityMeasure μ' →
      InformationTheory.klDiv μ μ' ≠ ⊤ →
      moment body k l κ U' →
      (∀ f ∈ LipTests, ∫ x, f x ∂μ - ∫ x, f x ∂μ' ≤ W) →
      (∀ η > 0, ∃ f ∈ LipTests, W - η ≤ ∫ x, f x ∂μ - ∫ x, f x ∂μ') →
      2 * κ * W ^ l ≤ (InformationTheory.klDiv μ μ').toReal := by
    intro μ μ' U U' hμ_eq hμ'_eq _ _ hkl_ne hEq8_U' _ happrox
    rcases eq_or_lt_of_le hW_nn with hW0 | hW_pos
    · rw [← hW0, Real.zero_rpow hl0.ne', mul_zero]; exact ENNReal.toReal_nonneg
    · -- For every `0 < η < W`, `2 κ (W - η)^l ≤ klDiv μ μ'`!
      have hfor_eta : ∀ η : ℝ, 0 < η → η < W →
          2 * κ * (W - η) ^ l ≤ (InformationTheory.klDiv μ μ').toReal := by
        intro η hη0 hηW
        obtain ⟨f, ⟨hf_m, hf_lip⟩, hgap⟩ := happrox η hη0
        have hK_m : MeasurableSet (body.K) := (body.compact.isClosed).measurableSet
        let g : (Fin d → ℝ) → ℝ := fun x => if x ∈ body.K then f x - f 0 else 0
        have hg_m : Measurable g := (hf_m.sub measurable_const).ite hK_m measurable_const
        have h0_mem : (0 : Fin d → ℝ) ∈ body.K := body.zero
        have hg_bdd : ∀ x, |g x| ≤ Rl := fun x => by
          dsimp only [g]; split_ifs with hx
          · exact (hf_lip x 0 hx h0_mem).trans (by rw [sub_zero]; exact hlp_le_Rl x hx)
          · rw [abs_zero]; exact hRl.le
        have hg_lip : ∀ x y, x ∈ body.K → y ∈ body.K → |g x - g y| ≤ body.ρ (x - y) := by
          intro x y hx hy
          dsimp only [g]; simp only [show x ∈ body.K from hx,
            show y ∈ body.K from hy, ↓reduceIte]
          have : (f x - f 0) - (f y - f 0) = f x - f y := by ring
          rw [this]; exact hf_lip x y hx hy
        have hμ_ae : ∀ᵐ x ∂μ, x ∈ body.K := by rw [hμ_eq]; exact supported body U
        have hμ'_ae : ∀ᵐ x ∂μ', x ∈ body.K := by rw [hμ'_eq]; exact supported body U'
        have hgap_g : W - η ≤ ∫ x, g x ∂μ - ∫ x, g x ∂μ' := by
          have hg1 : ∫ x, g x ∂μ = ∫ x, (f x - f 0) ∂μ :=
            integral_congr_ae (hμ_ae.mono fun x hx => by dsimp only [g]; simp only [hx, ↓reduceIte])
          have hg2 : ∫ x, g x ∂μ' = ∫ x, (f x - f 0) ∂μ' :=
            integral_congr_ae (hμ'_ae.mono fun x hx => by dsimp only [g]; simp only [hx, ↓reduceIte])
          have hint_g1 : Integrable (fun x => f x - f 0) μ :=
            (Integrable.of_bound hg_m.aestronglyMeasurable Rl
              (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hg_bdd x)).congr
              (hμ_ae.mono fun x hx => by dsimp only [g]; simp only [hx, ↓reduceIte])
          have hint_g2 : Integrable (fun x => f x - f 0) μ' :=
            (Integrable.of_bound hg_m.aestronglyMeasurable Rl
              (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hg_bdd x)).congr
              (hμ'_ae.mono fun x hx => by dsimp only [g]; simp only [hx, ↓reduceIte])
          have hint_f1 : Integrable f μ := by
            have : f = fun x => (f x - f 0) + f 0 := funext fun x => by ring
            rw [this]; exact hint_g1.add (integrable_const _)
          have hint_f2 : Integrable f μ' := by
            have : f = fun x => (f x - f 0) + f 0 := funext fun x => by ring
            rw [this]; exact hint_g2.add (integrable_const _)
          rw [hg1, hg2, integral_sub hint_f1 (integrable_const _),
              integral_sub hint_f2 (integrable_const _)]
          simp only [integral_const, probReal_univ, one_smul]
          linarith
        have hmgf : ∀ t : ℝ, 0 < t →
            Real.log (∫ x, Real.exp (t * (g x - ∫ y, g y ∂μ')) ∂μ') ≤
              t ^ (dualExp l) / (dualExp l * (2 * l * κ) ^ (dualExp l - 1)) := by
          intro t ht
          rw [hμ'_eq]
          have h := hEq8_U' g hg_m hg_lip t
          rwa [abs_of_pos ht] at h
        exact kl_ge_two_kappa_pow hkl_ne hl1 hκ (by linarith) hg_m hg_bdd hgap_g hmgf
      have hcont : Continuous (fun η : ℝ => 2 * κ * (W - η) ^ l) :=
        continuous_const.mul ((continuous_const.sub continuous_id).rpow_const fun _ => Or.inr hl0.le)
      have htend : Filter.Tendsto (fun η : ℝ => 2 * κ * (W - η) ^ l)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * κ * W ^ l)) := by
        have h0 : 2 * κ * (W - (0 : ℝ)) ^ l = 2 * κ * W ^ l := by rw [sub_zero]
        rw [← h0]
        exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hev : ∀ᶠ η in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          2 * κ * (W - η) ^ l ≤ (InformationTheory.klDiv μ μ').toReal := by
        filter_upwards [Ioo_mem_nhdsGT hW_pos] with η hη
        exact hfor_eta η hη.1 hη.2
      exact le_of_tendsto htend hev
  have hneg_mem : ∀ f ∈ LipTests, (fun x => -f x) ∈ LipTests := fun f ⟨hf_m, hf_lip⟩ =>
    ⟨hf_m.neg, fun x y hx hy => by
      have : |-f x - -f y| = |f x - f y| := by rw [show -f x - -f y = -(f x - f y) by ring, abs_neg]
      rw [this]; exact hf_lip x y hx hy⟩
  have happrox1 : ∀ η > 0, ∃ f ∈ LipTests, W - η ≤ ∫ x, f x ∂π - ∫ x, f x ∂π' := by
    intro η hη
    obtain ⟨y, ⟨f, hf, rfl⟩, hy⟩ := exists_lt_of_lt_csSup ⟨0, h0_in⟩ (show W - η < W by linarith)
    exact ⟨f, hf, hy.le⟩
  have happrox2 : ∀ η > 0, ∃ f ∈ LipTests, W - η ≤ ∫ x, f x ∂π' - ∫ x, f x ∂π := by
    intro η hη
    obtain ⟨f, hf, hgap⟩ := happrox1 η hη
    refine ⟨fun x => -f x, hneg_mem f hf, ?_⟩
    rw [integral_neg, integral_neg]; linarith
  have hkl1_le : 2 * κ * W ^ l ≤ (InformationTheory.klDiv π π').toReal :=
    hkl_lower π π' V V' rfl rfl inferInstance inferInstance hkl1_ne hEq8_V'
      (fun f hf => le_csSup hbdd_above ⟨f, hf, rfl⟩) happrox1
  have hkl2_le : 2 * κ * W ^ l ≤ (InformationTheory.klDiv π' π).toReal :=
    hkl_lower π' π V' V rfl rfl inferInstance inferInstance hkl2_ne hEq8_V
      (fun f hf => by
        have h := le_csSup hbdd_above ⟨fun x => -f x, hneg_mem f hf, rfl⟩
        dsimp only at h
        rw [integral_neg, integral_neg] at h; linarith) happrox2
  have hsym_le : (InformationTheory.klDiv π π').toReal + (InformationTheory.klDiv π' π).toReal ≤
      2 * k * W / n := by
    rw [hsym_eq]
    let g_diff : (Fin d → ℝ) → ℝ := fun x => (n / 2) * (V' x - V x)
    have hg_diff_mem : g_diff ∈ LipTests := ⟨measurable_const.mul (hV'_m.sub hV_m), hdiff_lip⟩
    have hg_le_W : ∫ x, g_diff x ∂π - ∫ x, g_diff x ∂π' ≤ W :=
      le_csSup hbdd_above ⟨g_diff, hg_diff_mem, rfl⟩
    have heq_diff : ∫ x, g_diff x ∂π - ∫ x, g_diff x ∂π' =
        (n / 2) * (∫ x, (V' x - V x) ∂π - ∫ x, (V' x - V x) ∂π') := by
      dsimp only [g_diff]; rw [integral_const_mul, integral_const_mul]; ring
    rw [heq_diff] at hg_le_W
    have hmul : (2 * k / n) * ((n / 2) * (∫ x, (V' x - V x) ∂π - ∫ x, (V' x - V x) ∂π')) ≤
        (2 * k / n) * W := mul_le_mul_of_nonneg_left hg_le_W (by positivity)
    have hL : (2 * k / n) * ((n / 2) * (∫ x, (V' x - V x) ∂π - ∫ x, (V' x - V x) ∂π')) =
        k * (∫ x, (V' x - V x) ∂π - ∫ x, (V' x - V x) ∂π') := by field_simp [hn.ne']
    have hR : (2 * k / n) * W = 2 * k * W / n := by ring
    linarith

  have hW_4N : W ≤ N := by
    rcases hW_nn.eq_or_lt with h|h
    · exact h.symm.le.trans hN.le
    have H : 2 * κ * W ^ l ≤ 2 * k * W / n := by
      linarith [show 0 ≤ 2 * κ * W ^ l by positivity]
    have hpow : W ^ (l - 1) ≤ N ^ (l - 1) := by
      rw [Real.rpow_sub_one h.ne', div_le_iff₀ h]
      unfold κ at H
      field_simp at H
      exact H
    exact (Real.rpow_le_rpow_iff h.le hN.le (by linarith : 0 < l - 1)).mp hpow
  intro f hf_m hf_lip
  rw [abs_le]
  have h1 : ∫ x, f x ∂π - ∫ x, f x ∂π' ≤ W := le_csSup hbdd_above ⟨f, ⟨hf_m, hf_lip⟩, rfl⟩
  have h2 : -(∫ x, f x ∂π - ∫ x, f x ∂π') ≤ W := by
    have h := le_csSup hbdd_above ⟨fun x => -f x, hneg_mem f ⟨hf_m, hf_lip⟩, rfl⟩
    dsimp only at h
    rw [integral_neg, integral_neg] at h; linarith
  constructor <;> linarith

/- Universal regularized Gibbs bound in affine coordinates. The regularizer
already includes its weight. N simultaneously bounds the regularizer and
the stability cost. -/
set_option maxHeartbeats 5000000 in
theorem regularized_sco
    {Z : Type*} [MeasurableSpace Z] [DecidableEq Z] {d n : ℕ}

    (body : Body d) {l ε Nreg : ℝ} (hn : 1 ≤ n) (hl1 : 1 < l) (hε0 : 0 < ε)
    (hNreg : 0 < Nreg)
    (r : (Fin d → ℝ) → ℝ) (hr : Continuous r) (hrc : ConvexOn ℝ body.K r)
    (hrb : ∀ x ∈ body.K, 0 ≤ r x ∧ r x ≤ Nreg)
    (hrm : ∀ x ∈ body.K, ∀ y ∈ body.K, r ((1/2 : ℝ) • (x+y)) ≤
      (r x + r y) / 2 - (1 / (n * Nreg ^ (l - 1))) * body.ρ (x - y) ^ l)
    (loss : Z → (Fin d → ℝ) → ℝ)
    (hloss_m : Measurable (Function.uncurry loss))
    (hloss_lip : ∀ z x y, x ∈ body.K → y ∈ body.K → |loss z x - loss z y| ≤ body.ρ (x - y))
    (hloss_conv : ∀ z, ConvexOn ℝ (body.K) (loss z))
    (hloss_cont : ∀ z, ContinuousOn (loss z) body.K)
    (hloss_bdd_ball : ∀ z x, x ∈ body.K → |loss z x| ≤ 1) :
    let k := (n : ℝ) * ε / 4
    let V : (Fin n → Z) → (Fin d → ℝ) → ℝ := fun S x =>
      if x ∈ body.K then
        (∑ i : Fin n, loss (S i) x) / (n : ℝ) + r x
      else 0
    let M : (Fin n → Z) → Measure (Fin d → ℝ) := fun S => gibbsMeasure (base body) k (V S)
    DPTheory.ProbPureDP M DPTheory.HammingAdj ε ∧
    (∀ δ : ℝ, 0 ≤ δ → DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ) ∧
    (∀ S, ∀ᵐ x ∂(M S), x ∈ body.K) ∧
    (∀ (S : Fin n → Z) (xstar : Fin d → ℝ), xstar ∈ body.K →
      Integrable (fun x => (∑ i : Fin n, loss (S i) x) / (n : ℝ) -
        (∑ i : Fin n, loss (S i) xstar) / (n : ℝ)) (M S) ∧
      ∫ x, ((∑ i : Fin n, loss (S i) x) / (n : ℝ) -
        (∑ i : Fin n, loss (S i) xstar) / (n : ℝ)) ∂(M S) ≤ 4 * (d : ℝ) / ((n : ℝ) * ε) + Nreg) ∧
    (∀ (D : Measure Z) [IsProbabilityMeasure D] (xstar : Fin d → ℝ), xstar ∈ body.K →
      let Pn := Measure.pi (fun _ : Fin n => D)
      ∫ S, ((∫ z, (∫ x, loss z x ∂(M S)) ∂D) - ∫ z, loss z xstar ∂D) ∂Pn ≤
        4 * (d : ℝ) / ((n : ℝ) * ε) + 2 * Nreg) := by
  intro k V M
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hk0 : 0 < k := by positivity
  let ν := base body
  have : IsFiniteMeasure ν := finite body
  have hν_pos : ν Set.univ ≠ 0 := positive body
  have hK_m : MeasurableSet (body.K) := (body.compact.isClosed).measurableSet
  have hV_joint_m : Measurable (Function.uncurry V) := by
    have hK_prod : MeasurableSet {q : (Fin n → Z) × (Fin d → ℝ) | q.2 ∈ body.K} := measurable_snd hK_m
    have hsum_m : Measurable (fun q : (Fin n → Z) × (Fin d → ℝ) => (∑ i : Fin n, loss (q.1 i) q.2) / (n : ℝ)) := by
      refine (Finset.measurable_sum Finset.univ fun i _ => ?_).div_const _
      have harg : Measurable (fun q : (Fin n → Z) × (Fin d → ℝ) => (q.1 i, q.2)) :=
        ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd
      exact hloss_m.comp harg
    have hreg_m : Measurable (fun q : (Fin n → Z) × (Fin d → ℝ) => r q.2) :=
      hr.measurable.comp measurable_snd
    have hfn : Function.uncurry V = fun q => if q.2 ∈ body.K then
        (∑ i : Fin n, loss (q.1 i) q.2) / (n : ℝ) + r q.2 else 0 := funext fun _ => rfl
    rw [hfn]; exact (hsum_m.add hreg_m).ite hK_prod measurable_const
  have hV_m : ∀ S, Measurable (V S) := fun S => by
    have hfn : (Function.uncurry V ∘ fun x : Fin d → ℝ => (S, x)) = V S := funext fun _ => rfl
    rw [← hfn]; exact hV_joint_m.comp (measurable_const.prodMk measurable_id)
  have hV_bdd : ∀ S, ∃ B, ∀ x, |V S x| ≤ B := fun S => ⟨1 + Nreg, fun x => by
    dsimp only [V]; split_ifs with hx
    · have h1 : |(∑ i : Fin n, loss (S i) x) / (n : ℝ)| ≤ 1 := by
        rw [abs_div, abs_of_pos hn0, div_le_one hn0]
        calc |∑ i : Fin n, loss (S i) x| ≤ ∑ i : Fin n, |loss (S i) x| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => hloss_bdd_ball (S i) x hx
          _ = (n : ℝ) := by simp
      have h2 : |r x| ≤ Nreg := by
        rw [abs_of_nonneg (hrb x hx).1]; exact (hrb x hx).2
      exact (abs_add_le _ _).trans (by linarith)
    · rw [abs_zero]; positivity⟩
  have hdiff_single : ∀ (S S' : Fin n → Z), DPTheory.HammingAdj S S' →
      S = S' ∨ ∃ i₀ : Fin n, ∀ i : Fin n, i ≠ i₀ → S i = S' i := fun S S' hadj => by
    by_cases h0 : DPTheory.HammingDist S S' = 0
    · left; exact hammingDist_eq_zero.mp h0
    · right
      have hcard : (Finset.univ.filter (fun r : Fin n => S r ≠ S' r)).card = 1 := by
        have hle : (Finset.univ.filter (fun r : Fin n => S r ≠ S' r)).card ≤ 1 := hadj
        have hpos : 0 < (Finset.univ.filter (fun r : Fin n => S r ≠ S' r)).card := Nat.pos_of_ne_zero h0
        omega
      obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcard
      refine ⟨i₀, fun i hi => ?_⟩
      by_contra hne
      have hmem : i ∈ Finset.univ.filter (fun r : Fin n => S r ≠ S' r) := by simp [hne]
      rw [hi₀, Finset.mem_singleton] at hmem; exact hi hmem
  have hsens : ∀ S S', DPTheory.HammingAdj S S' → ∀ x, |V S x - V S' x| ≤ 2 / (n : ℝ) := by
    intro S S' hadj x
    dsimp only [V]; split_ifs with hx
    · rcases hdiff_single S S' hadj with rfl | ⟨i₀, hi₀⟩
      · rw [sub_self, abs_zero]; positivity
      · have hrew : ((∑ i : Fin n, loss (S i) x) / (n : ℝ) + r x) -
            ((∑ i : Fin n, loss (S' i) x) / (n : ℝ) + r x) =
            (loss (S i₀) x - loss (S' i₀) x) / (n : ℝ) := by
          have hsum_sub : (∑ i : Fin n, loss (S i) x) - (∑ i : Fin n, loss (S' i) x) =
              loss (S i₀) x - loss (S' i₀) x := by
            rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i₀]
            · intro i _ hne; rw [hi₀ i hne, sub_self]
            · intro h; exact absurd (Finset.mem_univ i₀) h
          rw [add_sub_add_right_eq_sub, ← sub_div, hsum_sub]
        rw [hrew, abs_div, abs_of_pos hn0]
        refine div_le_div_of_nonneg_right ?_ hn0.le
        exact (abs_sub _ _).trans (by linarith [hloss_bdd_ball (S i₀) x hx, hloss_bdd_ball (S' i₀) x hx])
    · rw [sub_self, abs_zero]; positivity
  have hdp := pureDP_gibbs_saturation hν_pos hn0 hε0.le V hV_m hV_bdd hsens
  have herm : ∀ (S : Fin n → Z) (xstar : Fin d → ℝ), xstar ∈ body.K →
      Integrable (fun x => (∑ i : Fin n, loss (S i) x) / (n : ℝ) -
        (∑ i : Fin n, loss (S i) xstar) / (n : ℝ)) (M S) ∧
      ∫ x, ((∑ i : Fin n, loss (S i) x) / (n : ℝ) -
        (∑ i : Fin n, loss (S i) xstar) / (n : ℝ)) ∂(M S) ≤ 4 * (d : ℝ) / ((n : ℝ) * ε) + Nreg := by
    intro S xstar hxstar
    obtain ⟨BV, hBV⟩ := hV_bdd S
    have : IsProbabilityMeasure (M S) := gibbsMeasure_isProbabilityMeasure hν_pos k (hV_m S) hBV
    have hV_contOn : ContinuousOn (V S) (body.K) := by
      have hemp_c : ContinuousOn (fun x => (∑ i : Fin n, loss (S i) x) / (n : ℝ)) (body.K) := by
        exact (continuousOn_finsetSum _ fun i _ => hloss_cont (S i)).div_const _
      have hreg_c : ContinuousOn r body.K := hr.continuousOn
      exact (hemp_c.add hreg_c).congr fun x hx => by dsimp [V]; simp [hx]
    have hV_conv : ConvexOn ℝ (body.K) (V S) := by
      refine ⟨body.convex, fun x hx y hy a b ha hb hab => ?_⟩
      have hm := body.convex hx hy ha hb hab
      dsimp only [V]; simp only [hx, hy, hm, ↓reduceIte, smul_eq_mul]
      have h1 : (∑ i : Fin n, loss (S i) (a • x + b • y)) / (n : ℝ) ≤
          a * ((∑ i : Fin n, loss (S i) x) / (n : ℝ)) + b * ((∑ i : Fin n, loss (S i) y) / (n : ℝ)) := by
        rw [mul_div_assoc', mul_div_assoc', ← add_div]
        refine div_le_div_of_nonneg_right ?_ hn0.le
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ => by simpa [smul_eq_mul] using (hloss_conv (S i)).2 hx hy ha hb hab
      have h2 := hrc.2 hx hy ha hb hab
      simp only [smul_eq_mul] at h2
      linarith
    have hex := utility body hk0 (hV_m S) hV_contOn hV_conv hxstar
    have hπ_ae : ∀ᵐ x ∂(M S), x ∈ body.K := supported body (V S)
    have hemp_m : Measurable (fun x => (∑ i : Fin n, loss (S i) x) / (n : ℝ) -
        (∑ i : Fin n, loss (S i) xstar) / (n : ℝ)) := by
      have hm1 : Measurable (fun x => (∑ i : Fin n, loss (S i) x) / (n : ℝ)) :=
        (Finset.measurable_sum Finset.univ fun i _ =>
          hloss_m.comp (measurable_const.prodMk measurable_id)).div_const _
      exact hm1.sub measurable_const
    have hint_emp : Integrable (fun x => (∑ i : Fin n, loss (S i) x) / (n : ℝ) -
        (∑ i : Fin n, loss (S i) xstar) / (n : ℝ)) (M S) := by
      refine Integrable.of_bound hemp_m.aestronglyMeasurable 2 ?_
      filter_upwards [hπ_ae] with x hx
      rw [Real.norm_eq_abs]
      have h1 : |(∑ i : Fin n, loss (S i) x) / (n : ℝ)| ≤ 1 := by
        rw [abs_div, abs_of_pos hn0, div_le_one hn0]
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum fun i _ => hloss_bdd_ball (S i) x hx).trans (by simp))
      have h2 : |(∑ i : Fin n, loss (S i) xstar) / (n : ℝ)| ≤ 1 := by
        rw [abs_div, abs_of_pos hn0, div_le_one hn0]
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum fun i _ => hloss_bdd_ball (S i) xstar hxstar).trans (by simp))
      exact (abs_sub _ _).trans (by linarith)
    refine ⟨hint_emp, ?_⟩
    have hle_ae : ∀ᵐ x ∂(M S),
        (∑ i : Fin n, loss (S i) x) / (n : ℝ) - (∑ i : Fin n, loss (S i) xstar) / (n : ℝ) ≤
        (V S x - V S xstar) + Nreg := by
      filter_upwards [hπ_ae] with x hx
      dsimp only [V]; simp only [hx, show xstar ∈ body.K from hxstar, ↓reduceIte]
      have hnn := (hrb x hx).1
      have hstar_le := (hrb xstar hxstar).2
      linarith
    have hint_rhs : Integrable (fun x => (V S x - V S xstar) + Nreg) (M S) := hex.1.add (integrable_const Nreg)
    calc ∫ x, ((∑ i : Fin n, loss (S i) x) / (n : ℝ) - (∑ i : Fin n, loss (S i) xstar) / (n : ℝ)) ∂(M S)
        ≤ ∫ x, ((V S x - V S xstar) + Nreg) ∂(M S) := integral_mono_ae hint_emp hint_rhs hle_ae
      _ = (∫ x, (V S x - V S xstar) ∂(M S)) + Nreg := by
          rw [integral_add hex.1 (integrable_const Nreg), integral_const, probReal_univ, one_smul]
      _ ≤ (d : ℝ) / k + Nreg := by linarith [hex.2]
      _ = 4 * (d : ℝ) / ((n : ℝ) * ε) + Nreg := by rw [hdp.2.2 (d : ℝ) hε0]
  refine ⟨hdp.1, hdp.2.1, fun S => supported body (V S), herm, ?_⟩
  intro D _ xstar hxstar Pn
  have : IsProbabilityMeasure Pn := by unfold Pn; infer_instance
  let κl := k / (n * Nreg ^ (l - 1))
  have hEq8_l : ∀ S, moment body k l κl (V S) := fun S => by
    obtain ⟨BV, hBV⟩ := hV_bdd S
    refine concentration body hl1 hk0 (by positivity) (hV_m S) hBV fun x y hx hy => ?_
    have hm : (1 / 2 : ℝ) • (x + y) ∈ body.K := by
      have := body.convex hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simpa [smul_add] using this
    dsimp only [V]; simp only [show x ∈ body.K from hx, show y ∈ body.K from hy, hm, ↓reduceIte]
    have hl_mid : (∑ i : Fin n, loss (S i) ((1 / 2 : ℝ) • (x + y))) / (n : ℝ) ≤
        ((∑ i : Fin n, loss (S i) x) / (n : ℝ) + (∑ i : Fin n, loss (S i) y) / (n : ℝ)) / 2 := by
      have h1 : ∀ i : Fin n, loss (S i) ((1 / 2 : ℝ) • (x + y)) ≤ (loss (S i) x + loss (S i) y) / 2 := fun i => by
        have hc := (hloss_conv (S i)).2 hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        simp only [smul_eq_mul, smul_add] at hc ⊢; linarith
      calc (∑ i : Fin n, loss (S i) ((1 / 2 : ℝ) • (x + y))) / (n : ℝ)
          ≤ (∑ i : Fin n, (loss (S i) x + loss (S i) y) / 2) / (n : ℝ) :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h1 i) hn0.le
        _ = _ := by rw [← Finset.sum_div, Finset.sum_add_distrib]; ring
    have hsum := add_le_add hl_mid (hrm x hx y hy)
    have hmul := mul_le_mul_of_nonneg_left hsum hk0.le
    dsimp [κl]
    convert hmul using 1; ring
  have hdiff_l : ∀ S S', DPTheory.HammingAdj S S' →
      ∀ x y, x ∈ body.K → y ∈ body.K →
        |((n : ℝ) / 2) * (V S' x - V S x) - ((n : ℝ) / 2) * (V S' y - V S y)| ≤ body.ρ (x - y) := by
    intro S S' hadj x y hx hy
    rcases hdiff_single S S' hadj with rfl | ⟨i₀, hi₀⟩
    · simp [body.nn]
    · have hVx : V S' x - V S x = (loss (S' i₀) x - loss (S i₀) x) / (n : ℝ) := by
        dsimp only [V]; simp only [show x ∈ body.K from hx, ↓reduceIte]
        have hsum_sub : (∑ i : Fin n, loss (S' i) x) - (∑ i : Fin n, loss (S i) x) = loss (S' i₀) x - loss (S i₀) x := by
          rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i₀]
          · intro i _ hne; rw [hi₀ i hne, sub_self]
          · intro h; exact absurd (Finset.mem_univ i₀) h
        rw [add_sub_add_right_eq_sub, ← sub_div, hsum_sub]
      have hVy : V S' y - V S y = (loss (S' i₀) y - loss (S i₀) y) / (n : ℝ) := by
        dsimp only [V]; simp only [show y ∈ body.K from hy, ↓reduceIte]
        have hsum_sub : (∑ i : Fin n, loss (S' i) y) - (∑ i : Fin n, loss (S i) y) = loss (S' i₀) y - loss (S i₀) y := by
          rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i₀]
          · intro i _ hne; rw [hi₀ i hne, sub_self]
          · intro h; exact absurd (Finset.mem_univ i₀) h
        rw [add_sub_add_right_eq_sub, ← sub_div, hsum_sub]
      rw [hVx, hVy]
      have hrew : ((n : ℝ) / 2) * ((loss (S' i₀) x - loss (S i₀) x) / (n : ℝ)) -
          ((n : ℝ) / 2) * ((loss (S' i₀) y - loss (S i₀) y) / (n : ℝ)) =
          ((loss (S' i₀) x - loss (S' i₀) y) - (loss (S i₀) x - loss (S i₀) y)) / 2 := by
        field_simp [hn0.ne']; ring
      rw [hrew, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_iff₀ (by norm_num)]
      exact (abs_sub _ _).trans (by linarith [hloss_lip (S' i₀) x y hx hy, hloss_lip (S i₀) x y hx hy])
  let lossC : Z → (Fin d → ℝ) → ℝ := fun z x => if x ∈ body.K then loss z x else 0
  have hlossC_m : Measurable (Function.uncurry lossC) := hloss_m.ite (measurable_snd hK_m) measurable_const
  have hlossC_bdd : ∀ z x, |lossC z x| ≤ 1 := fun z x => by
    dsimp [lossC]; split_ifs with hx
    · exact hloss_bdd_ball z x hx
    · norm_num
  have hlossC_eq : ∀ S z, ∫ x, loss z x ∂(M S) = ∫ x, lossC z x ∂(M S) := fun S z =>
    integral_congr_ae ((supported body (V S)).mono fun x hx => by
      dsimp [lossC]; simp only [show x ∈ body.K from hx, ↓reduceIte])
  let κG : Kernel (Fin n → Z) (Fin d → ℝ) := gibbsKernel hν_pos k V hV_joint_m hV_bdd
  have : IsMarkovKernel κG := gibbsKernel_isMarkov hν_pos k V hV_joint_m hV_bdd
  have hstab : ∀ S S', DPTheory.HammingAdj S S' → ∀ z,
      |∫ x, lossC z x ∂(κG S) - ∫ x, lossC z x ∂(κG S')| ≤ Nreg := by
    intro S S' hadj z
    rw [gibbsKernel_apply, gibbsKernel_apply]
    obtain ⟨BV, hBV⟩ := hV_bdd S
    obtain ⟨BV', hBV'⟩ := hV_bdd S'
    have hlossC_lip : ∀ x y, x ∈ body.K → y ∈ body.K → |lossC z x - lossC z y| ≤ body.ρ (x - y) := by
      intro x y hx hy; dsimp [lossC]
      simp only [show x ∈ body.K from hx, show y ∈ body.K from hy, ↓reduceIte]
      exact (hloss_lip z x y hx hy)
    have hf_m : Measurable (lossC z) :=
      (hloss_m.comp (measurable_const.prodMk measurable_id)).ite hK_m measurable_const
    exact stability body hl1 hn0 hk0 hNreg
      (hV_m S) (hV_m S') hBV hBV' (hdiff_l S S' hadj) (hEq8_l S) (hEq8_l S')
      (lossC z) hf_m hlossC_lip
  have hrep := iid_replacement_generalization_kernel hn D κG lossC hlossC_m hlossC_bdd hstab
  let popR : (Fin n → Z) → ℝ := fun S => ∫ z, (∫ x, lossC z x ∂(κG S)) ∂D
  let empR : (Fin n → Z) → ℝ := fun S => (∑ i : Fin n, ∫ x, lossC (S i) x ∂(κG S)) / (n : ℝ)
  let empStar : (Fin n → Z) → ℝ := fun S => (∑ i : Fin n, loss (S i) xstar) / (n : ℝ)
  have hpop_eq : ∀ S, ∫ z, (∫ x, loss z x ∂(M S)) ∂D = popR S := fun S => by
    dsimp [popR, κG]; simp_rw [gibbsKernel_apply]
    exact integral_congr_ae (ae_of_all _ fun z => hlossC_eq S z)
  have hemp_eq : ∀ S, empR S - empStar S =
      ∫ x, ((∑ i : Fin n, loss (S i) x) / (n : ℝ) - (∑ i : Fin n, loss (S i) xstar) / (n : ℝ)) ∂(M S) := fun S => by
    obtain ⟨BV, hBV⟩ := hV_bdd S
    have : IsProbabilityMeasure (M S) := gibbsMeasure_isProbabilityMeasure hν_pos k (hV_m S) hBV
    have hint_i : ∀ i : Fin n, Integrable (fun x => lossC (S i) x) (M S) := fun i =>
      Integrable.of_bound ((hloss_m.comp (measurable_const.prodMk measurable_id)).ite hK_m measurable_const).aestronglyMeasurable
        1 (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hlossC_bdd (S i) x)
    have hsum_eq : empR S = ∫ x, ((∑ i : Fin n, lossC (S i) x) / (n : ℝ)) ∂(M S) := by
      dsimp [empR, κG]; simp_rw [gibbsKernel_apply]
      rw [integral_div, integral_finsetSum Finset.univ (fun i _ => hint_i i)]
    have hae : ∀ᵐ x ∂(M S), (∑ i : Fin n, lossC (S i) x) / (n : ℝ) = (∑ i : Fin n, loss (S i) x) / (n : ℝ) :=
      (supported body (V S)).mono fun x hx => by
        congr 1; refine Finset.sum_congr rfl fun i _ => by dsimp [lossC]; simp [show x ∈ body.K from hx]
    have hint_all : Integrable (fun x => (∑ i : Fin n, loss (S i) x) / (n : ℝ)) (M S) :=
      ((integrable_finsetSum Finset.univ (fun i _ => hint_i i)).div_const _).congr hae
    rw [hsum_eq, integral_congr_ae hae, integral_sub hint_all (integrable_const _),
        integral_const, probReal_univ, one_smul]
  have hstar_m : Measurable (fun z => loss z xstar) := hloss_m.comp (measurable_id.prodMk measurable_const)
  have hstar_int : Integrable (fun z => loss z xstar) D :=
    Integrable.of_bound hstar_m.aestronglyMeasurable 1
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hloss_bdd_ball z xstar hxstar)
  have hempStar_int : Integrable empStar Pn := by
    refine Integrable.of_bound ((Finset.measurable_sum Finset.univ fun i _ =>
      hstar_m.comp (measurable_pi_apply i)).div_const _).aestronglyMeasurable 1 (ae_of_all _ fun S => ?_)
    rw [Real.norm_eq_abs]; dsimp [empStar]; rw [abs_div, abs_of_pos hn0, div_le_one hn0]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i _ => hloss_bdd_ball (S i) xstar hxstar).trans (by simp))
  have hempStar_eq : ∫ S, empStar S ∂Pn = ∫ z, loss z xstar ∂D := by
    unfold empStar
    have hint_coord : ∀ i : Fin n, Integrable (fun S : Fin n → Z => loss (S i) xstar) Pn := fun i =>
      Integrable.of_bound (hstar_m.comp (measurable_pi_apply i)).aestronglyMeasurable 1
        (ae_of_all _ fun S => by rw [Real.norm_eq_abs]; exact hloss_bdd_ball (S i) xstar hxstar)
    rw [integral_div, integral_finsetSum Finset.univ (fun i _ => hint_coord i)]
    have hcoord : ∀ i : Fin n, ∫ S, loss (S i) xstar ∂Pn = ∫ z, loss z xstar ∂D := fun i => by
      have hmp : MeasurePreserving (fun S : Fin n → Z => S i) Pn D :=
        MeasureTheory.measurePreserving_eval (fun _ : Fin n => D) i
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
        (by rw [hmp.map_eq]; exact hstar_int.aestronglyMeasurable)]
    simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel_left₀ _ hn0.ne']
  have hempR_int : Integrable empR Pn := by
    have hm : Measurable empR := by
      unfold empR
      refine (Finset.measurable_sum Finset.univ fun i _ => ?_).div_const _
      let κ' : Kernel ((Fin n → Z) × Z) (Fin d → ℝ) := κG.comap Prod.fst measurable_fst
      have hcomp : Measurable (Function.uncurry (fun (p : (Fin n → Z) × Z) (x : Fin d → ℝ) => lossC p.2 x)) := by
        have hproj : Measurable (fun q : ((Fin n → Z) × Z) × (Fin d → ℝ) => (q.1.2, q.2)) :=
          (measurable_snd.comp measurable_fst).prodMk measurable_snd
        have hcomp_eq : Function.uncurry (fun (p : (Fin n → Z) × Z) (x : Fin d → ℝ) => lossC p.2 x) =
            Function.uncurry lossC ∘ (fun q : ((Fin n → Z) × Z) × (Fin d → ℝ) => (q.1.2, q.2)) := rfl
        rw [hcomp_eq]; exact hlossC_m.comp hproj
      have hki_m : Measurable (fun p : (Fin n → Z) × Z => ∫ x, lossC p.2 x ∂(κ' p)) :=
        (hcomp.stronglyMeasurable.integral_kernel_prod_right (κ := κ')).measurable
      have hfn : (fun S : Fin n → Z => ∫ x, lossC (S i) x ∂(κG S)) =
          (fun p : (Fin n → Z) × Z => ∫ x, lossC p.2 x ∂(κ' p)) ∘ (fun S => (S, S i)) :=
        funext fun S => by dsimp [Function.comp_def, κ']
      rw [hfn]; exact hki_m.comp (measurable_id.prodMk (measurable_pi_apply i))
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun S => ?_)
    rw [Real.norm_eq_abs]; dsimp [empR]; rw [abs_div, abs_of_pos hn0, div_le_one hn0]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ : Fin n => (1 : ℝ)) fun i _ => ?_).trans
      (le_of_eq (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one])))
    have hf_m : Measurable (lossC (S i)) :=
      (hloss_m.comp (measurable_const.prodMk measurable_id)).ite hK_m measurable_const
    calc |∫ x, lossC (S i) x ∂(κG S)| ≤ ∫ x, |lossC (S i) x| ∂(κG S) := abs_integral_le_integral_abs
      _ ≤ ∫ _x, (1 : ℝ) ∂(κG S) :=
          integral_mono (Integrable.of_bound hf_m.norm.aestronglyMeasurable 1
            (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_abs]; exact hlossC_bdd (S i) x))
            (integrable_const 1) (fun x => hlossC_bdd (S i) x)
      _ = 1 := by simp
  have hdecomp : ∀ S, (∫ z, (∫ x, loss z x ∂(M S)) ∂D) - ∫ z, loss z xstar ∂D =
      (popR S - empR S) + (empR S - empStar S) + (empStar S - ∫ z, loss z xstar ∂D) := fun S => by
    rw [hpop_eq S]; ring
  simp_rw [hdecomp]
  have hadd1 := integral_add (hrep.1.add (hempR_int.sub hempStar_int))
    (hempStar_int.sub (integrable_const (∫ z, loss z xstar ∂D)))
  have hadd2 := integral_add hrep.1 (hempR_int.sub hempStar_int)
  have hsub3 := integral_sub hempStar_int (integrable_const (∫ z, loss z xstar ∂D))
  dsimp only [Pi.add_apply, Pi.sub_apply] at hadd1 hadd2 hsub3
  have hrew : ∫ S, ((popR S - empR S) + (empR S - empStar S) + (empStar S - ∫ z, loss z xstar ∂D)) ∂Pn =
      (∫ S, (popR S - empR S) ∂Pn) + ∫ S, (empR S - empStar S) ∂Pn := by
    rw [hadd1, hadd2, hsub3, hempStar_eq, integral_const, probReal_univ, one_smul, sub_self, add_zero]
  rw [hrew]
  have herm_avg : ∫ S, (empR S - empStar S) ∂Pn ≤ 4 * (d : ℝ) / ((n : ℝ) * ε) + Nreg := by
    calc ∫ S, (empR S - empStar S) ∂Pn
        ≤ ∫ _S, (4 * (d : ℝ) / ((n : ℝ) * ε) + Nreg) ∂Pn :=
          integral_mono (hempR_int.sub hempStar_int) (integrable_const _) fun S => by
            rw [hemp_eq S]; exact (herm S xstar hxstar).2
      _ = 4 * (d : ℝ) / ((n : ℝ) * ε) + Nreg := by simp
  linarith [hrep.2, herm_avg]

end BodyGibbs
namespace EntropicSimplex

open Real

lemma entropy_tangent {a m : ℝ} (ha : 0 ≤ a) (hm : 0 < m) (t : ℝ) :
    a * (log m + 1 + t) - m * exp t ≤ a * log a := by
  rcases ha.eq_or_lt with h|h
  · rw [← h, zero_mul, zero_mul]
    exact sub_nonpos.mpr (by positivity)
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (log m + t - log a)) h.le
  rw [exp_sub, exp_add, exp_log hm, exp_log h, mul_div_cancel₀ _ h.ne'] at he
  linarith

lemma entropy_pair {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (t : ℝ) :
    let m := (x + y) / 2
    2 * (m * log m) + t * |x - y| - (x + y) * (t ^ 2 / 2) ≤
      x * log x + y * log y := by
  intro m
  rcases (show 0 ≤ m by unfold m; positivity).eq_or_lt with hm|hm
  · unfold m at hm
    have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    simp [m, hx0, hy0]
  have h : ∀ s : ℝ, 2 * (m * log m) + s * (x - y) - (x + y) * (s ^ 2 / 2) ≤
      x * log x + y * log y := by
    intro s
    have hc : exp (s - s ^ 2 / 2) + exp (-s - s ^ 2 / 2) ≤ 2 := by
      rw [exp_sub, exp_sub, ← add_div, div_le_iff₀ (exp_pos _)]
      have hh := Real.cosh_le_exp_half_sq s
      rw [Real.cosh_eq] at hh
      linarith
    have he := mul_le_mul_of_nonneg_left hc hm.le
    have h1 := entropy_tangent hx hm (s - s ^ 2 / 2)
    have h2 := entropy_tangent hy hm (-s - s ^ 2 / 2)
    unfold m at *
    linarith
  rcases le_total 0 (x - y) with hxy|hxy
  · rw [abs_of_nonneg hxy]; exact h t
  · rw [abs_of_nonpos hxy]; linarith [h (-t)]

variable {d : ℕ}

def entropy (x : Fin d → ℝ) := log d + ∑ i, x i * log (x i)

theorem entropy_midpoint (x y : Fin d → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hs : ∑ i, x i = 1) (ht : ∑ i, y i = 1) :
    entropy (fun i => (x i + y i) / 2) ≤
      (entropy x + entropy y) / 2 - (∑ i, |x i - y i|) ^ 2 / 8 := by
  let t := (∑ i, |x i - y i|) / 2
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => entropy_pair (hx i) (hy i) t
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.sum_mul, Finset.sum_add_distrib, hs, ht, Finset.sum_add_distrib] at h
  unfold entropy
  unfold t at h
  linarith

lemma entropy_range [NeZero d] (x : Fin d → ℝ) (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 1) :
    0 ≤ entropy x ∧ entropy x ≤ log d := by
  have hd : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
  unfold entropy
  constructor
  · have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      entropy_tangent (hx i) (show (0 : ℝ) < 1 / d by positivity) 0
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hs, Finset.sum_const,
      nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, exp_zero, mul_one, log_div
        one_ne_zero hd.ne', log_one, mul_one_div_cancel hd.ne'] at h
    linarith
  · refine add_le_of_nonpos_right (Finset.sum_nonpos fun i _ => ?_)
    have hi : x i ≤ 1 := (Finset.single_le_sum (fun j _ => hx j) (Finset.mem_univ i)).trans hs.le
    exact mul_nonpos_of_nonneg_of_nonpos (hx i) (log_nonpos (hx i) hi)

def chart (d : ℕ) := {x : Fin d → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}

def complete (x : Fin d → ℝ) : Fin (d+1) → ℝ := Fin.cons (1 - ∑ i, x i) x

lemma complete_nonneg {x : Fin d → ℝ} (hx : x ∈ chart d) (i : Fin (d+1)) :
    0 ≤ complete x i := by
  cases i using Fin.cases with
  | zero => simpa [complete] using sub_nonneg.mpr hx.2
  | succ i => simpa [complete] using hx.1 i

lemma complete_sum (x : Fin d → ℝ) : ∑ i, complete x i = 1 := by
  simp [Fin.sum_univ_succ, complete]

def gauge (x : Fin d → ℝ) := |∑ i, x i| + ∑ i, |x i|

lemma chart_distance (x y : Fin d → ℝ) :
    ∑ i, |complete x i - complete y i| = gauge (x - y) := by
  simp [complete, gauge, Fin.sum_univ_succ, Finset.sum_sub_distrib, abs_sub_comm]

lemma chart_coord {x : Fin d → ℝ} (hx : x ∈ chart d) (i : Fin d) : |x i| ≤ 1 := by
  rw [abs_of_nonneg (hx.1 i)]
  exact (Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)).trans hx.2

lemma chart_convex (d : ℕ) : Convex ℝ (chart d) := by
  intro x hx y hy a b ha hb hab
  constructor
  · intro i
    exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    exact (add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
      (mul_le_mul_of_nonneg_left hy.2 hb)).trans (by simpa using hab.le)

lemma chart_compact (d : ℕ) : IsCompact (chart d) := by
  have hcl : IsClosed (chart d) := by
    unfold chart
    simp only [Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_le (by fun_prop) continuous_const)
  apply (isCompact_Icc (a := fun _ : Fin d => (0 : ℝ)) (b := fun _ => 1)).of_isClosed_subset hcl
  exact fun _ hx => ⟨hx.1, fun i => (le_abs_self _).trans (chart_coord hx i)⟩

lemma chart_positive (d : ℕ) : volume (chart d) ≠ 0 := by
  let U := {x : Fin d → ℝ | (∀ i, 0 < x i) ∧ ∑ i, x i < 1}
  have ho : IsOpen U := by
    unfold U
    simp only [Set.ofPred_and, Set.ofPred_forall]
    exact (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)).inter
      (isOpen_lt (by fun_prop) continuous_const)
  have hu : U.Nonempty := by
    refine ⟨fun _ => 1 / ((d : ℝ) + 1), fun _ => by positivity, ?_⟩
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    linarith
  exact ne_of_gt ((ho.measure_pos volume hu).trans_le
    (measure_mono fun _ hx => ⟨fun i => (hx.1 i).le, hx.2.le⟩))

def simplexBody (d : ℕ) : BodyGibbs.Body d where
  K := chart d
  compact := chart_compact d
  convex := chart_convex d
  zero := by simp [chart]
  vol := chart_positive d
  box := fun _ hx i => chart_coord hx i
  ρ := gauge
  nn := fun x => by unfold gauge; positivity
  radius := by
    intro x hx
    unfold gauge
    have hn : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ => hx.1 i
    simp_rw [abs_of_nonneg hn, abs_of_nonneg (hx.1 _)]
    linarith [hx.2]

lemma complete_affine (x y : Fin d → ℝ) {a b : ℝ} (hab : a + b = 1) (i : Fin (d+1)) :
    complete (a • x + b • y) i = a * complete x i + b * complete y i := by
  cases i using Fin.cases with
  | zero =>
    simp [complete, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  | succ i => simp [complete]

lemma entropy_convex (d : ℕ) : ConvexOn ℝ (chart d) (fun x => entropy (complete x)) := by
  refine ⟨chart_convex d, fun x hx y hy a b ha hb hab => ?_⟩
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i =>
    fun _ => Real.convexOn_mul_log.2
      (show complete x i ∈ Set.Ici 0 from complete_nonneg hx i)
      (show complete y i ∈ Set.Ici 0 from complete_nonneg hy i) ha hb hab
  simp only [smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at hh
  simp only [entropy, smul_eq_mul, complete_affine x y hab]
  linarith [congrArg (fun t => t * Real.log (d+1 : ℕ)) hab]

lemma entropy_cont (d : ℕ) : Continuous (fun x : Fin d → ℝ => entropy (complete x)) := by
  have hc : ∀ i, Continuous (fun x : Fin d → ℝ => complete x i) := by
    intro i
    cases i using Fin.cases with
    | zero => simp only [complete, Fin.cons_zero]; fun_prop
    | succ i => simpa [complete] using (continuous_apply i : Continuous (fun x : Fin d → ℝ => x i))
  exact continuous_const.add (continuous_finsetSum _ fun i _ =>
    Real.continuous_mul_log.comp (hc i))

def budget (d n : ℕ) := 2 * √2 * √(log (d+1 : ℕ) / n)

def penalty (d n : ℕ) (x : Fin d → ℝ) :=
  budget d n / log (d+1 : ℕ) * entropy (complete x)

lemma penalty_spec {n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    0 < budget d n ∧ Continuous (penalty d n) ∧ ConvexOn ℝ (chart d) (penalty d n) ∧
    (∀ x ∈ chart d, 0 ≤ penalty d n x ∧ penalty d n x ≤ budget d n) ∧
    ∀ x ∈ chart d, ∀ y ∈ chart d, penalty d n ((1/2 : ℝ) • (x+y)) ≤
      (penalty d n x + penalty d n y) / 2 -
      (1 / (n * budget d n ^ ((2 : ℝ) - 1))) * gauge (x - y) ^ (2 : ℝ) := by
  have hL := log_pos (show (1 : ℝ) < (d+1 : ℕ) by exact_mod_cast Nat.lt_succ_of_le hd)
  have hN : 0 < budget d n := by unfold budget; positivity
  have hn0 : (0 : ℝ) < n := by positivity
  have ha := (div_pos hN hL).le
  refine ⟨hN, continuous_const.mul (entropy_cont d), (entropy_convex d).smul ha, ?_, ?_⟩
  · intro x hx
    obtain ⟨hl, hu⟩ := entropy_range _ (complete_nonneg hx) (complete_sum x)
    refine ⟨mul_nonneg ha hl, (mul_le_mul_of_nonneg_left hu ha).trans ?_⟩
    rw [div_mul_cancel₀ _ hL.ne']
  · intro x hx y hy
    have hh := entropy_midpoint _ _ (complete_nonneg hx) (complete_nonneg hy)
      (complete_sum x) (complete_sum y)
    have heq : complete ((1/2 : ℝ) • (x + y)) =
        fun i => (complete x i + complete y i) / 2 := by
      ext i
      rw [smul_add, complete_affine x y (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)]
      ring
    rw [chart_distance] at hh
    have hs : budget d n ^ 2 * n = 8 * log (d+1 : ℕ) := by
      unfold budget
      rw [mul_pow, mul_pow, sq_sqrt (by norm_num), sq_sqrt (by positivity)]
      field_simp
      ring
    have hc : 1 / (n * budget d n) = budget d n / log (d+1 : ℕ) / 8 := by
      field_simp
      linarith
    unfold penalty
    rw [heq, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, hc, Real.rpow_two]
    linarith [mul_le_mul_of_nonneg_left hh ha]

open scoped Classical in
def entropyGibbs {Z : Type*} {n : ℕ} (ε : ℝ) (loss : Z → (Fin d → ℝ) → ℝ)
    (S : Fin n → Z) : Measure (Fin d → ℝ) :=
  if 4 * (d : ℝ) / (n * ε) + 2 * budget d n ≤ 2 then
    gibbsMeasure (BodyGibbs.base (simplexBody d)) (n * ε / 4)
      (fun x => if x ∈ (simplexBody d).K then
        (∑ i, loss (S i) x) / (n : ℝ) + penalty d n x else 0)
  else Measure.dirac 0

/- The simplex has d+1 vertices and affine dimension d. The last coordinate
is implicit in storage (placed first by complete). The data-independent
centering convention is unit absolute loss on the simplex. -/
open scoped Classical in
theorem simplex_pure_upper {Z : Type*} [MeasurableSpace Z] [DecidableEq Z] {n : ℕ} {ε : ℝ}
    (hd : 1 ≤ d) (hn : 1 ≤ n) (he : 0 < ε)
    (loss : Z → (Fin d → ℝ) → ℝ) (hm : Measurable (Function.uncurry loss))
    (hl : ∀ z x y, x ∈ chart d → y ∈ chart d →
      |loss z x - loss z y| ≤ ∑ i, |complete x i - complete y i|)
    (hc : ∀ z, ConvexOn ℝ (chart d) (loss z))
    (hb : ∀ z x, x ∈ chart d → |loss z x| ≤ 1) :
    let M := entropyGibbs (n := n) ε loss
    ProbPureDP M HammingAdj ε ∧
    (∀ S, ∀ᵐ x ∂M S, x ∈ chart d) ∧
    ∀ D : Measure Z, IsProbabilityMeasure D → ∀ u ∈ chart d,
      scoRisk loss M D u ≤ min 2 (4 * √2 * √(log (d+1 : ℕ) / n) + 4 * d / (n * ε)) := by
  intro M
  have hli : ∀ z x y, x ∈ chart d → y ∈ chart d →
      |loss z x - loss z y| ≤ gauge (x-y) := by
    simpa only [chart_distance] using hl
  have hcont : ∀ z, ContinuousOn (loss z) (chart d) := by
    intro z x hx
    have h : Continuous (fun y => gauge (y - x)) := by unfold gauge; fun_prop
    have ht : Filter.Tendsto (fun y => gauge (y - x)) (nhds x) (nhds 0) := by
      simpa [gauge] using h.continuousAt (x := x) |>.tendsto
    rw [Metric.continuousWithinAt_iff]
    intro r hr
    obtain ⟨s, hs, hδ⟩ := Metric.tendsto_nhds_nhds.mp ht r hr
    refine ⟨s, hs, fun y hy hyx => ?_⟩
    have hh := hδ hyx
    rw [Real.dist_eq, sub_zero] at hh
    rw [Real.dist_eq]
    exact (hli z y x hy hx).trans_lt ((le_abs_self _).trans_lt hh)
  have eq : 4 * √2 * √(log (d+1 : ℕ) / n) + 4 * d / (n * ε) =
      4 * (d : ℝ) / (n * ε) + 2 * budget d n := by unfold budget; ring
  by_cases h : 4 * (d : ℝ) / (n * ε) + 2 * budget d n ≤ 2
  · obtain ⟨hN, hr, hrc, hrb, hrm⟩ := penalty_spec hd hn
    obtain ⟨hdp, _, hs, _, hR⟩ := BodyGibbs.regularized_sco (simplexBody d)
      hn (by norm_num : (1 : ℝ) < 2) he hN (penalty d n) hr hrc hrb hrm loss hm hli hc hcont hb
    have hM : M = fun S => gibbsMeasure (BodyGibbs.base (simplexBody d)) (n * ε / 4)
        (fun x => if x ∈ (simplexBody d).K then
          (∑ i, loss (S i) x) / (n : ℝ) + penalty d n x else 0) := by
      funext S
      exact ite_eq_left h
    rw [hM, eq, min_eq_right h]
    exact ⟨hdp, hs, fun D hD u hu => hR D u hu⟩
  · have hM : M = fun _ => Measure.dirac 0 := by
      funext S
      exact ite_eq_right h
    rw [hM]
    have h0 : (0 : Fin d → ℝ) ∈ chart d := (simplexBody d).zero
    refine ⟨fixed_private he.le 0, fun S => by simp [h0], fun D hD u hu => ?_⟩
    rw [eq, min_eq_left (le_of_not_ge h)]
    have hb' : ∀ x ∈ chart d, |∫ z, loss z x ∂D| ≤ 1 := by
      intro x hx
      simpa using norm_integral_le_of_norm_le_const (μ := D) (f := fun z => loss z x)
        (C := 1) (ae_of_all _ fun z => by simpa using hb z x hx)
    simp [scoRisk]
    linarith [(abs_le.mp (hb' 0 h0)).2, (abs_le.mp (hb' u hu)).1]

end EntropicSimplex

namespace Spectral

open BodyGibbs

/-- Zero encodes the endpoint infinity here, so Lean's totalized 1/0
also has the desired value. -/
def gauge {m : ℕ} (p : ℝ) (x : Fin m → ℝ) :=
  if p = 0 then linfNorm x else lpNorm p x

def Valid (p : ℝ) := p = 0 ∨ 1 ≤ p

@[simp] lemma infinite_gauge {m : ℕ} (x : Fin m → ℝ) : gauge 0 x = linfNorm x := by simp [gauge]

lemma finite_gauge {m : ℕ} {p : ℝ} (hp : 0 < p) (x : Fin m → ℝ) :
    gauge p x = lpNorm p x := by simp [gauge, hp.ne']

def inflation (m : ℕ) (p r : ℝ) := (m : ℝ) ^ max (1 / p - 1 / r) 0

lemma gauge_compare {m : ℕ} {p r : ℝ} (hp : Valid p) (hr : Valid r)
    (x : Fin m → ℝ) :
    gauge p x ≤ inflation m p r * gauge r x := by
  unfold inflation
  rcases hp with rfl|hp
  · have h : 0 ≤ r := by rcases hr with h|h <;> linarith
    simp only [infinite_gauge, one_div, inv_zero, zero_sub, max_eq_right (neg_nonpos.mpr (inv_nonneg.mpr h)),
      Real.rpow_zero, one_mul]
    rcases hr with rfl|hr
    · simp
    · rw [finite_gauge (by linarith : 0 < r)]
      exact linfNorm_le_lpNorm (by linarith) x
  have hp0 : 0 < p := by linarith
  rw [finite_gauge hp0]
  rcases hr with rfl|hr
  · rw [div_zero, sub_zero, max_eq_left (by positivity)]
    have hsum : lpNormPow p x ≤ m * (linfNorm x) ^ p := by
      unfold lpNormPow
      exact (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
        Real.rpow_le_rpow (abs_nonneg _) (abs_le_linfNorm x i) hp0.le).trans (by simp)
    have h := Real.rpow_le_rpow (lpNormPow_nonneg _ _) hsum
      (show 0 ≤ 1 / p by positivity)
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (linfNorm_nonneg x) _),
      ← Real.rpow_mul (linfNorm_nonneg x), mul_one_div_cancel hp0.ne', Real.rpow_one] at h
    rw [infinite_gauge]
    exact h
  have hr0 : 0 < r := by linarith
  rw [finite_gauge hr0]
  rcases le_total p r with h|h
  · rw [max_eq_left (sub_nonneg.mpr (one_div_le_one_div_of_le hp0 h))]
    exact lpNorm_le_dim_rpow_mul hp0 h x
  · rw [max_eq_right (sub_nonpos.mpr (one_div_le_one_div_of_le hr0 h)), Real.rpow_zero, one_mul]
    exact lpNorm_le_of_le hr0 h x

/-- The two instantiations below use the coordinates themselves, or the
singular values of the matrix decoded from a vector of entries. -/
structure Geometry (d m : ℕ) where
  σ : (Fin d → ℝ) → (Fin m → ℝ)
  cont : ∀ p, Valid p → Continuous (fun x => gauge p (σ x))
  zero : ∀ p, Valid p → gauge p (σ 0) = 0
  coord : ∀ x i, |x i| ≤ linfNorm (σ x)
  add : ∀ p, Valid p → ∀ x y, gauge p (σ (x+y)) ≤ gauge p (σ x) + gauge p (σ y)
  scale : ∀ p, Valid p → ∀ (a : ℝ) x, gauge p (σ (a • x)) = |a| * gauge p (σ x)
  power : ∀ p : ℝ, 2 ≤ p → ∀ x y,
    let h := fun z => gauge p (σ z) ^ p
    h ((1/2 : ℝ) • (x+y)) ≤ (h x + h y) / 2 - (1 / (2 : ℝ) ^ p) * h (x-y)
  mid : ∀ v : ℕ, Even v → 2 ≤ v → ∀ x y,
    let h := fun z => lpNorm (dualExp v) (σ z) ^ 2
    h ((1/2 : ℝ) • (x+y)) + (1 / (4 * ((v : ℝ) - 1))) * h (x-y) ≤ (h x + h y) / 2

def vector (m : ℕ) : Geometry m m where
  σ := id
  cont := by
    rintro p (rfl|hp)
    · simp only [infinite_gauge]; exact continuous_linfNorm
    · simp only [id, finite_gauge (show 0 < p by linarith)]
      exact continuous_lpNorm (by linarith)
  zero := by
    rintro p (rfl|hp)
    · rw [infinite_gauge]
      exact le_antisymm ((linfNorm_le_iff _).mpr (by simp)) (linfNorm_nonneg _)
    · simp [finite_gauge (show 0 < p by linarith), lpNorm_zero (show 0 < p by linarith)]
  coord := abs_le_linfNorm
  add := by
    rintro p (rfl|hp) x y
    · simp only [infinite_gauge]; exact linfNorm_add_le x y
    · simp only [id, finite_gauge (show 0 < p by linarith)]
      exact lpNorm_add_le hp _ _
  scale := by
    rintro p (rfl|hp) a x
    · simp only [infinite_gauge]; exact linfNorm_smul a x
    · simp only [id, finite_gauge (show 0 < p by linarith)]
      exact lpNorm_smul (by linarith) _ _
  power := by
    intro p hp x y h
    have hp0 : 0 < p := by linarith
    simp only [h, id, finite_gauge hp0, lpNorm_rpow hp0]
    simpa only [lpNorm_rpow hp0] using lpNormPow_midpoint_deficit hp x y
  mid := by
    intro v hv h2 x y h
    dsimp only [h, id]
    have hh := half_lpNorm_sq_midpoint hv h2 x y
    have hpos : (0 : ℝ) < v - 1 := by linarith [show (2 : ℝ) ≤ v by exact_mod_cast h2]
    field_simp at hh ⊢
    linarith

theorem even_schatten_midpoint {m b v : ℕ} (hv_even : Even v) (hv4 : 2 ≤ v)
    (X Y : Matrix (Fin m) (Fin b) ℝ) :
    (schattenNorm (dualExp v) ((1 / 2 : ℝ) • (X + Y))) ^ 2 +
      (1 / (4 * ((v : ℝ) - 1))) * (schattenNorm (dualExp v) (X - Y)) ^ 2 ≤
      ((schattenNorm (dualExp v) X) ^ 2 + (schattenNorm (dualExp v) Y) ^ 2) / 2 := by
  obtain ⟨k, hk_eq⟩ := hv_even
  have hk1 : 1 ≤ k := by omega
  have hv_2k : v = 2 * k := by omega
  have hr1 : 1 < dualExp v := one_lt_dualExp (by exact_mod_cast (show 1 < v by omega))
  have hr0 : 0 < dualExp v := by linarith
  have hv1 : (1 : ℝ) < (v : ℝ) := by exact_mod_cast (by omega : 1 < v)
  have hdual_r : dualExp (dualExp v) = (v : ℝ) := dualExp_dualExp hv1
  have hL : (0 : ℝ) < (v : ℝ) - 1 := by linarith
  refine fenchel_midpoint_strongConvex_of_smooth matIP
    (fun A B C => by unfold matIP; simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib])
    (fun A B C => by unfold matIP; simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib])
    (fun A B C => by unfold matIP; simp only [Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib])
    (fun A B C => by unfold matIP; simp only [Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib])
    (schattenNorm (dualExp v)) (schattenNorm (v : ℝ))
    (schattenNorm_nonneg _) (schattenNorm_nonneg _)
    (fun c A hc => by rw [schattenNorm_smul hr0, abs_of_nonneg hc])
    (fun A B => (le_abs_self _).trans (by
      have h := abs_matIP_le_schattenNorm_mul hr1 A B
      rwa [hdual_r] at h))
    (fun A c hc => by
      obtain ⟨Z, hZn, hZip⟩ := exists_schatten_dual_achiever hr1 A hc
      rw [hdual_r] at hZn
      exact ⟨Z, hZn, hZip⟩)
    hL (fun Z H => by rw [hv_2k]; exact half_schattenNorm_sq_midpoint_smooth hk1 Z H) X Y
def rectangular (m b : ℕ) : Geometry (m*b) m where
  σ := fun x => singularVal (vecToMat x)
  cont := by
    rintro p (rfl|hp)
    · simp only [infinite_gauge]; exact continuous_schattenInfNorm.comp continuous_vecToMat
    · simp only [finite_gauge (show 0 < p by linarith)]
      exact (continuous_schattenNorm hp).comp continuous_vecToMat
  zero := by
    intro p hp
    rw [vecToMat_zero]
    rcases hp with rfl|hp
    · rw [infinite_gauge]
      exact le_antisymm ((schattenInfNorm_le_schattenNorm (by norm_num : (0 : ℝ) < 2) _).trans
        (schattenNorm_zero_mat (by norm_num)).le) (schattenInfNorm_nonneg _)
    · rw [finite_gauge (by linarith : 0 < p)]
      exact schattenNorm_zero_mat (by linarith)
  coord := by
    intro x i
    let rc := finProdFinEquiv.symm i
    have h : vecToMat x rc.1 rc.2 = x i := by
      unfold vecToMat; dsimp only [rc]; rw [Prod.mk.eta, Equiv.apply_symm_apply]
    rw [← h]
    exact abs_entry_le_schattenInfNorm _ _ _
  add := by
    intro p hp x y
    rw [vecToMat_add]
    rcases hp with rfl|hp
    · simp only [infinite_gauge]; exact schattenInfNorm_add_le _ _
    · simp only [finite_gauge (show 0 < p by linarith)]
      exact schattenNorm_add_le hp _ _
  scale := by
    intro p hp a x
    rw [vecToMat_smul]
    rcases hp with rfl|hp
    · simp only [infinite_gauge]; exact schattenInfNorm_smul _ _
    · simp only [finite_gauge (show 0 < p by linarith)]
      exact schattenNorm_smul (by linarith) _ _
  power := by
    intro p hp x y h
    have hp0 : 0 < p := by linarith
    simp only [h, finite_gauge hp0, vecToMat_smul, vecToMat_add, vecToMat_sub]
    exact schattenNormPow_midpoint_deficit hp _ _
  mid := by
    intro v hv h2 x y h
    dsimp only [h]
    rw [vecToMat_smul, vecToMat_add, vecToMat_sub]
    exact even_schatten_midpoint hv h2 _ _

variable {d m : ℕ}

lemma gauge_nn (p : ℝ) (x : Fin m → ℝ) : 0 ≤ gauge p x := by
  unfold gauge
  split
  · exact linfNorm_nonneg _
  · exact lpNorm_nonneg _ _

lemma gauge_convex (G : Geometry d m) {p : ℝ} (hp : Valid p) (x y : Fin d → ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    gauge p (G.σ (a • x + b • y)) ≤ a * gauge p (G.σ x) + b * gauge p (G.σ y) := by
  exact (G.add p hp _ _).trans (by rw [G.scale p hp, G.scale p hp,
    abs_of_nonneg ha, abs_of_nonneg hb])

def ball (G : Geometry d m) {p : ℝ} (hp : Valid p) : Body d where
  K := {x | gauge p (G.σ x) ≤ 1}
  zero := by simp [G.zero p hp]
  convex := by
    intro x hx y hy a b ha hb hab
    exact (gauge_convex G hp x y ha hb).trans ((add_le_add
      (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)).trans (by linarith))
  box := by
    intro x hx i
    refine (G.coord x i).trans (le_trans ?_ hx)
    rcases hp with rfl|hp
    · simp
    · rw [finite_gauge (by linarith : 0 < p)]
      exact linfNorm_le_lpNorm (by linarith) _
  vol := by
    have ho : IsOpen {x | gauge p (G.σ x) < 1} := isOpen_lt (G.cont p hp) continuous_const
    have hn : {x | gauge p (G.σ x) < 1}.Nonempty := ⟨0, by simp [G.zero p hp]⟩
    exact ne_of_gt ((ho.measure_pos volume hn).trans_le (measure_mono fun x hx => (show gauge p (G.σ x) < 1 from hx).le))
  compact := by
    apply (isCompact_Icc (a := fun _ : Fin d => (-1 : ℝ)) (b := fun _ => 1)).of_isClosed_subset
      (isClosed_le (G.cont p hp) continuous_const)
    intro x hx
    have h : ∀ i, |x i| ≤ 1 := by
      intro i
      refine (G.coord x i).trans (le_trans ?_ hx)
      rcases hp with rfl|hp
      · simp
      · rw [finite_gauge (by linarith : 0 < p)]
        exact linfNorm_le_lpNorm (by linarith) _
    exact ⟨fun i => (abs_le.mp (h i)).1, fun i => (abs_le.mp (h i)).2⟩
  ρ := fun x => gauge p (G.σ x)
  nn := fun _ => gauge_nn _ _
  radius := fun _ hx => le_trans hx (by norm_num)

def quadCost (m n v : ℕ) (p : ℝ) :=
  2 * inflation m p (dualExp v) * inflation m (dualExp v) p *
    Real.sqrt (((v : ℝ) - 1) / n)

def quadratic (G : Geometry d m) (n v : ℕ) (p : ℝ) (x : Fin d → ℝ) :=
  quadCost m n v p / inflation m (dualExp v) p ^ 2 * lpNorm (dualExp v) (G.σ x) ^ 2

set_option maxHeartbeats 1000000 in
lemma quadratic_spec (G : Geometry d m) {n v : ℕ} {p : ℝ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hp : Valid p) (hv : Even v) (hv2 : 2 ≤ v) :
    let B := ball G hp
    let N := quadCost m n v p
    let r := quadratic G n v p
    0 < N ∧ Continuous r ∧ ConvexOn ℝ B.K r ∧
    (∀ x ∈ B.K, 0 ≤ r x ∧ r x ≤ N) ∧
    ∀ x ∈ B.K, ∀ y ∈ B.K, r ((1/2 : ℝ) • (x+y)) ≤
      (r x + r y) / 2 - (1 / (n * N ^ ((2 : ℝ) - 1))) * B.ρ (x - y) ^ (2 : ℝ) := by
  intro B N r
  let A := inflation m p (dualExp v)
  let R := inflation m (dualExp v) p
  let q := dualExp (v : ℝ)
  let f := fun x => lpNorm q (G.σ x)
  have hv1 : (1 : ℝ) < v := by exact_mod_cast (show 1 < v by omega)
  have hq : Valid q := Or.inr (one_lt_dualExp hv1).le
  have hq0 : 0 < q := dualExp_pos hv1
  have hA : 0 < A := by unfold A inflation; positivity
  have hR : 0 < R := by unfold R inflation; positivity
  have hn0 : (0 : ℝ) < n := by positivity
  have hv0 : (0 : ℝ) < v - 1 := by linarith
  have hN : 0 < N := by
    change 0 < 2 * A * R * Real.sqrt (((v : ℝ) - 1) / n)
    positivity
  have hc : Continuous f := by
    simpa only [finite_gauge hq0] using G.cont q hq
  have hcoef : 0 < N / R ^ 2 := by positivity
  refine ⟨hN, continuous_const.mul (hc.pow 2), ⟨B.convex, ?_⟩, ?_, ?_⟩
  · intro x _ y _ a b ha hb hab
    have h : f (a • x + b • y) ≤ a * f x + b * f y := by
      simpa only [finite_gauge hq0] using gauge_convex G hq x y ha hb
    have hsq := pow_le_pow_left₀ (show 0 ≤ f (a • x + b • y) from lpNorm_nonneg _ _) h 2
    have hcv := (convexOn_pow 2).2 (show f x ∈ Set.Ici 0 from lpNorm_nonneg _ _)
      (show f y ∈ Set.Ici 0 from lpNorm_nonneg _ _) ha hb hab
    have ht := mul_le_mul_of_nonneg_left (hsq.trans hcv) hcoef.le
    change N / R ^ 2 * f (a • x + b • y) ^ 2 ≤
      a * (N / R ^ 2 * f x ^ 2) + b * (N / R ^ 2 * f y ^ 2)
    simp only [smul_eq_mul] at ht
    linarith
  · intro x hx
    have hf : f x ≤ R := by
      have h := gauge_compare hq hp (G.σ x)
      rw [finite_gauge hq0] at h
      exact h.trans ((mul_le_mul_of_nonneg_left hx hR.le).trans (mul_one R).le)
    change 0 ≤ N / R ^ 2 * f x ^ 2 ∧ N / R ^ 2 * f x ^ 2 ≤ N
    exact ⟨by positivity, (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (lpNorm_nonneg _ _) hf 2) hcoef.le).trans
        (div_mul_cancel₀ _ (by positivity : R ^ 2 ≠ 0)).le⟩
  · intro x _ y _
    have hs : N ^ 2 * n = 4 * A ^ 2 * R ^ 2 * (v - 1 : ℝ) := by
      change (2 * A * R * Real.sqrt (((v : ℝ) - 1) / n)) ^ 2 * n = _
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      field_simp
      ring
    have heq : 1 / (n * N) * A ^ 2 = N / R ^ 2 * (1 / (4 * ((v : ℝ) - 1))) := by
      field_simp
      linarith
    have hdist : B.ρ (x-y) ≤ A * f (x-y) := by
      simpa only [B, ball, A, f, q, finite_gauge (dualExp_pos hv1)] using gauge_compare hp hq (G.σ (x-y))
    have hdiff := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (B.nn _) hdist 2)
      (show 0 ≤ 1 / (n * N) by positivity)
    rw [mul_pow, ← mul_assoc, heq] at hdiff
    have hmid := mul_le_mul_of_nonneg_left (G.mid v hv hv2 x y) hcoef.le
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two]
    change N / R ^ 2 * f _ ^ 2 ≤ (N / R ^ 2 * f x ^ 2 + N / R ^ 2 * f y ^ 2) / 2 - _
    unfold f q at *
    linarith


def powerCost (n : ℕ) (p : ℝ) := 2 * (n : ℝ) ^ (-(1 / p))

set_option maxHeartbeats 800000 in
lemma power_spec (G : Geometry d m) {n : ℕ} {p : ℝ} (hn : 1 ≤ n) (hp : 2 ≤ p) :
    let B := ball G (p := p) (Or.inr (by linarith))
    let N := powerCost n p
    let r := fun x => N * B.ρ x ^ p
    0 < N ∧ Continuous r ∧ ConvexOn ℝ B.K r ∧
    (∀ x ∈ B.K, 0 ≤ r x ∧ r x ≤ N) ∧
    ∀ x ∈ B.K, ∀ y ∈ B.K, r ((1/2 : ℝ) • (x+y)) ≤
      (r x + r y) / 2 - (1 / (n * N ^ (p - 1))) * B.ρ (x - y) ^ p := by
  intro B N r
  have hp0 : 0 < p := by linarith
  have hv : Valid p := Or.inr (by linarith)
  have hn0 : (0 : ℝ) < n := by positivity
  have hN : 0 < N := by unfold N powerCost; positivity
  have hcont : Continuous B.ρ := G.cont p hv
  refine ⟨hN, continuous_const.mul (hcont.rpow_const (fun _ => Or.inr hp0.le)),
    ⟨B.convex, ?_⟩, ?_, ?_⟩
  · intro x _ y _ a b ha hb hab
    have hc := (convexOn_rpow (by linarith : 1 ≤ p)).2 (B.nn x) (B.nn y) ha hb hab
    simp only [smul_eq_mul] at hc
    have h := mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow (B.nn _) (gauge_convex G hv x y ha hb) hp0.le).trans hc) hN.le
    simp only [r, smul_eq_mul]
    linarith
  · intro x hx
    have h : B.ρ x ≤ 1 := hx
    exact ⟨mul_nonneg hN.le (Real.rpow_nonneg (B.nn x) _),
      mul_le_of_le_one_right hN.le (Real.rpow_le_one (B.nn x) h hp0.le)⟩
  · intro x _ y _
    have hs : N ^ p = (2 : ℝ) ^ p * (n : ℝ)⁻¹ := by
      unfold N powerCost
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hn0.le,
        neg_mul, one_div_mul_cancel hp0.ne', Real.rpow_neg_one]
    have heq : 1 / (n * N ^ (p - 1)) = N / (2 : ℝ) ^ p := by
      rw [Real.rpow_sub_one hN.ne', hs]
      field_simp
    have hmid : B.ρ ((1/2 : ℝ) • (x+y)) ^ p ≤
        (B.ρ x ^ p + B.ρ y ^ p) / 2 - (1 / (2 : ℝ) ^ p) * B.ρ (x-y) ^ p :=
      G.power p hp x y
    rw [heq]
    unfold r
    convert mul_le_mul_of_nonneg_left hmid hN.le using 1
    ring

variable {Z : Type*} [MeasurableSpace Z] [DecidableEq Z] {n : ℕ}

def Guarantee (B : Body d) (n : ℕ) (ε cost : ℝ) (loss : Z → (Fin d → ℝ) → ℝ) :=
  ∃ M : (Fin n → Z) → Measure (Fin d → ℝ),
    ProbPureDP M HammingAdj ε ∧ (∀ S, ∀ᵐ x ∂M S, x ∈ B.K) ∧
    ∀ D : Measure Z, IsProbabilityMeasure D → ∀ u ∈ B.K,
      scoRisk loss M D u ≤ min 1 (4 * d / (n * ε) + 2 * cost)

def Admissible (B : Body d) (loss : Z → (Fin d → ℝ) → ℝ) :=
  Measurable (Function.uncurry loss) ∧ (∀ z, loss z 0 = 0) ∧
  (∀ z, ConvexOn ℝ B.K (loss z)) ∧
  ∀ z x y, x ∈ B.K → y ∈ B.K → |loss z x - loss z y| ≤ B.ρ (x-y)

lemma capped {G : Geometry d m} {p ε : ℝ} {hp : Valid p} (hn : 1 ≤ n) (he : 0 < ε)
    {loss : Z → (Fin d → ℝ) → ℝ} (ha : Admissible (ball G hp) loss)
    {l N : ℝ} (hl : 1 < l) {r : (Fin d → ℝ) → ℝ}
    (hs : 0 < N ∧ Continuous r ∧ ConvexOn ℝ (ball G hp).K r ∧
      (∀ x ∈ (ball G hp).K, 0 ≤ r x ∧ r x ≤ N) ∧
      ∀ x ∈ (ball G hp).K, ∀ y ∈ (ball G hp).K, r ((1/2 : ℝ) • (x+y)) ≤
        (r x + r y) / 2 - (1 / (n * N ^ (l - 1))) * (ball G hp).ρ (x - y) ^ l) :
    Guarantee (ball G hp) n ε N loss := by
  let B := ball G hp
  obtain ⟨hm, hz, hc, hli⟩ := ha
  have hb : ∀ z x, x ∈ B.K → |loss z x| ≤ 1 := by
    intro z x hx
    have h := hli z x 0 hx B.zero
    rw [hz, sub_zero, sub_zero] at h
    exact h.trans hx
  by_cases h : 4 * (d : ℝ) / (n * ε) + 2 * N ≤ 1
  · have hcont : ∀ z, ContinuousOn (loss z) B.K := by
      intro z x hx
      have hρ : Continuous B.ρ := G.cont p hp
      have ht : Filter.Tendsto (fun y => B.ρ (y - x)) (nhds x) (nhds 0) := by
        have h0 : B.ρ (x-x) = 0 := by rw [sub_self]; exact G.zero p hp
        rw [← h0]
        exact (hρ.comp (continuous_id.sub continuous_const)).continuousAt
      rw [Metric.continuousWithinAt_iff]
      intro t ht0
      obtain ⟨s, hs', hδ⟩ := Metric.tendsto_nhds_nhds.mp ht t ht0
      refine ⟨s, hs', fun y hy hyx => ?_⟩
      have hh := hδ hyx
      rw [Real.dist_eq, sub_zero] at hh
      rw [Real.dist_eq]
      exact (hli z y x hy hx).trans_lt ((le_abs_self _).trans_lt hh)
    obtain ⟨hN, hr, hrc, hrb, hrm⟩ := hs
    obtain ⟨hdp, _, hf, _, hu⟩ := regularized_sco B hn hl he hN r hr hrc hrb hrm
      loss hm hli hc hcont hb
    exact ⟨_, hdp, hf, fun D hD u hx => (hu D u hx).trans (min_eq_right h).ge⟩
  · refine ⟨fun _ => Measure.dirac 0, fixed_private he.le _, ?_, ?_⟩
    · intro S
      simp [(ball G hp).zero]
    · intro D hD u hu
      rw [min_eq_left (le_of_not_ge h)]
      exact fixed_risk loss hz D u (fun z => hb z u hu)

theorem quadratic_upper (G : Geometry d m) {p ε : ℝ} (hp : Valid p) (hm : 1 ≤ m)
    (hn : 1 ≤ n) (he : 0 < ε) {v : ℕ} (hv : Even v) (hv2 : 2 ≤ v)
    {loss : Z → (Fin d → ℝ) → ℝ} (ha : Admissible (ball G hp) loss) :
    Guarantee (ball G hp) n ε (quadCost m n v p) loss :=
  capped hn he ha (by norm_num : (1 : ℝ) < 2) (quadratic_spec G hm hn hp hv hv2)

theorem sharp_upper (G : Geometry d m) {p ε : ℝ} (hp : 2 ≤ p) (hm : 1 ≤ m)
    (hn : 1 ≤ n) (he : 0 < ε) {loss : Z → (Fin d → ℝ) → ℝ}
    (ha : Admissible (ball G (p := p) (Or.inr (by linarith))) loss) :
    Guarantee (ball G (p := p) (Or.inr (by linarith))) n ε (2 * statRate p m n) loss := by
  have hq := quadratic_upper G (p := p) (Or.inr (by linarith)) hm hn he
    (v := 2) (by decide) le_rfl ha
  have hpow := capped hn he ha (by linarith : 1 < p) (power_spec G hn hp)
  have hp0 : 0 < p := by linarith
  have hle := one_div_le_one_div_of_le (by norm_num) hp
  have eq : quadCost m n 2 p = 2 * ((m : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) / Real.sqrt n) := by
    unfold quadCost inflation
    rw [Nat.cast_ofNat, show dualExp 2 = 2 by norm_num [dualExp],
      max_eq_right (sub_nonpos.mpr hle), max_eq_left (sub_nonneg.mpr hle),
      Real.rpow_zero, show (2 : ℝ) - 1 = 1 by norm_num, Real.sqrt_div (by norm_num), Real.sqrt_one]
    ring
  rw [eq] at hq
  unfold statRate
  rcases le_total ((m : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) / Real.sqrt n) ((n : ℝ) ^ (-(1 / p))) with h|h
  · rw [min_eq_left h]; exact hq
  · rw [min_eq_right h]; exact hpow

theorem infinity_upper (G : Geometry d m) {ε : ℝ} (hm : 1 ≤ m)
    (hn : 1 ≤ n) (he : 0 < ε) {loss : Z → (Fin d → ℝ) → ℝ}
    (ha : Admissible (ball G (p := 0) (Or.inl rfl)) loss) :
    Guarantee (ball G (p := 0) (Or.inl rfl)) n ε (2 * (Real.sqrt m / Real.sqrt n)) loss := by
  have hq := quadratic_upper G (p := 0) (Or.inl rfl) hm hn he
    (v := 2) (by decide) le_rfl ha
  have eq : quadCost m n 2 0 = 2 * (Real.sqrt m / Real.sqrt n) := by
    unfold quadCost inflation
    rw [Nat.cast_ofNat, show dualExp 2 = 2 by norm_num [dualExp], div_zero, sub_zero,
      max_eq_right (by norm_num : (0 : ℝ) - 1 / 2 ≤ 0), max_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2),
      Real.rpow_zero, show (2 : ℝ) - 1 = 1 by norm_num, Real.sqrt_div (by norm_num), Real.sqrt_one,
      ← Real.sqrt_eq_rpow]
    ring
  rwa [eq] at hq

end Spectral

namespace Signs

variable {m n : ℕ}

def fair : Set.Icc (0 : ℝ) 1 := ⟨1/2, by constructor <;> norm_num⟩

def coin (p : Set.Icc (0 : ℝ) 1) := bernoulliMeasure true false p

instance (p : Set.Icc (0 : ℝ) 1) : IsProbabilityMeasure (coin p) := by unfold coin; infer_instance

abbrev Row (m : ℕ) := Fin m → Bool

def bias (m n : ℕ) := min (1/2 : ℝ) (Real.sqrt (Real.log m / (2 * n)))

lemma bias_nn (m n : ℕ) : 0 ≤ bias m n := by unfold bias; positivity

def coins (n : ℕ) (j i : Fin m) : Set.Icc (0 : ℝ) 1 :=
  if i = j then ⟨(1 + bias m n) / 2, by
    constructor <;> linarith [bias_nn m n, show bias m n ≤ 1/2 from min_le_left _ _]⟩
  else fair

def pop (n : ℕ) (j : Fin m) : Measure (Row m) := Measure.pi fun i => coin (coins n j i)

def nullPop (m : ℕ) : Measure (Row m) := Measure.pi fun _ => coin fair

instance (n : ℕ) (j : Fin m) : IsProbabilityMeasure (pop n j) := by unfold pop; infer_instance
instance (m : ℕ) : IsProbabilityMeasure (nullPop m) := by unfold nullPop; infer_instance

lemma eval_integral (p : Fin m → Set.Icc (0 : ℝ) 1) (j : Fin m) (f : Bool → ℝ) :
    ∫ z : Row m, f (z j) ∂(Measure.pi fun i => coin (p i)) =
      (p j : ℝ) * f true + (1 - (p j : ℝ)) * f false := by
  have h := measurePreserving_eval (fun i => coin (p i)) j
  have he : ∫ z : Row m, f (z j) ∂(Measure.pi fun i => coin (p i)) =
      ∫ b, f b ∂coin (p j) := by
    rw [← h.map_eq, integral_map h.measurable.aemeasurable (measurable_of_finite f).aestronglyMeasurable]
  rw [he, coin, integral_bernoulliMeasure]
  rfl

lemma biased_mean (n : ℕ) (j i : Fin m) :
    ∫ z, endpoint (z i) ∂pop n j = if i = j then bias m n else 0 := by
  unfold pop
  rw [eval_integral (coins n j) i endpoint]
  by_cases h : i = j <;> simp [coins, h, endpoint, fair] <;> ring

def ratio (n : ℕ) (j : Fin m) (z : Row m) := 1 + bias m n * endpoint (z j)

lemma ratio_sq (n : ℕ) (j : Fin m) :
    ∫ z, ratio n j z ^ 2 ∂nullPop m = 1 + bias m n ^ 2 := by
  unfold nullPop ratio
  rw [eval_integral (fun _ => fair) j (fun b => (1 + bias m n * endpoint b) ^ 2)]
  simp [fair, endpoint]
  ring

lemma coin_mass (p : Set.Icc (0 : ℝ) 1) (b : Bool) :
    (coin p).real {b} = if b then (p : ℝ) else 1 - (p : ℝ) := by
  rw [coin, bernoulliMeasure_real_apply _ (measurableSet_singleton _)]
  cases b <;> simp [unitInterval.toNNReal] <;> rfl

lemma pop_mass (n : ℕ) (j : Fin m) (z : Row m) :
    (pop n j).real {z} = (nullPop m).real {z} * ratio n j z := by
  have h : ∀ i, (coin (coins n j i)).real {z i} =
      (coin fair).real {z i} * (if i = j then ratio n j z else 1) := by
    intro i
    by_cases h : i = j
    · subst i
      rw [coin_mass, coin_mass]
      cases he : z j <;> simp [coins, ratio, endpoint, fair, he] <;> ring
    · simp [coins, h]
  simp only [pop, nullPop, Measure.real, Measure.pi_singleton, ENNReal.toReal_prod]
  simp only [← Measure.real_def, h, Finset.prod_mul_distrib, Finset.prod_ite_eq',
    Finset.mem_univ, ↓reduceIte]

def likelihood (j : Fin m) (S : Fin n → Row m) := ∏ i, ratio n j (S i)

def iid (n : ℕ) (D : Measure (Row m)) := Measure.pi fun _ : Fin n => D
instance (D : Measure (Row m)) [IsProbabilityMeasure D] : IsProbabilityMeasure (iid n D) :=
  by unfold iid; infer_instance

lemma change_law (j : Fin m) (f : (Fin n → Row m) → ℝ) :
    ∫ S, f S ∂iid n (pop n j) = ∫ S, likelihood j S * f S ∂iid n (nullPop m) := by
  rw [integral_fintype .of_finite, integral_fintype .of_finite]
  apply Finset.sum_congr rfl
  intro S _
  simp only [iid, Measure.real, Measure.pi_singleton, ENNReal.toReal_prod, smul_eq_mul]
  simp only [← Measure.real_def, pop_mass, Finset.prod_mul_distrib, likelihood, mul_assoc]

lemma likelihood_moment (hm : 2 ≤ m) (hn : 1 ≤ n) (j : Fin m) :
    ∫ S, likelihood j S ^ 2 ∂iid n (nullPop m) ≤ 3 * m / 4 := by
  have hm1 : (1 : ℝ) < m := by exact_mod_cast hm
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hn0 : (0 : ℝ) < n := by positivity
  have hlog := Real.log_pos hm1
  have hsq : bias m n ^ 2 ≤ Real.log m / (2 * n) :=
    (pow_le_pow_left₀ (bias_nn _ _) (min_le_right _ _) 2).trans (Real.sq_sqrt (by positivity)).le
  unfold iid likelihood
  simp_rw [← Finset.prod_pow]
  rw [integral_fintype_prod_eq_pow (fun z => ratio n j z ^ 2), Fintype.card_fin, ratio_sq]
  calc
    _ ≤ Real.exp (bias m n ^ 2) ^ n := pow_le_pow_left₀ (by positivity)
      (by linarith [Real.add_one_le_exp (bias m n ^ 2)]) _
    _ ≤ Real.exp (Real.log m / 2) := by
      rw [← Real.exp_natCast_mul, Real.exp_le_exp]
      rw [le_div_iff₀ (by positivity)] at hsq
      linarith
    _ = Real.sqrt m := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by linarith : 0 < (m : ℝ))]
      congr 1; ring
    _ ≤ 3 * m / 4 := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩

variable {E : Type*} [MeasurableSpace E]

def score (π : E → Fin m → ℝ) (z : Row m) (x : E) := -∑ i, endpoint (z i) * π x i

omit [MeasurableSpace E] in
lemma score_mean (π : E → Fin m → ℝ) (x : E) (j : Fin m) (n : ℕ) :
    ∫ z, score π z x ∂pop n j = -(bias m n * π x j) := by
  unfold score
  rw [integral_neg, integral_finsetSum _ (fun _ _ => .of_finite)]
  simp_rw [integral_mul_const, biased_mean, ite_mul, zero_mul]
  simp

/- A second-moment proof for arbitrary randomized estimators. There is a
biased coordinate whose baseline squared estimate is at most 1/m. -/
set_option maxHeartbeats 1000000 in
theorem sign_lower (hm : 2 ≤ m) (hn : 1 ≤ n) (π : E → Fin m → ℝ) (hπ : Measurable π)
    (u : Fin m → E) (hu : ∀ i, π (u i) i = 1)
    (M : (Fin n → Row m) → Measure E) (hp : ∀ S, IsProbabilityMeasure (M S))
    (hf : ∀ S, ∀ᵐ x ∂M S, ∑ i, π x i ^ 2 ≤ 1) :
    ∃ j : Fin m, bias m n / 8 ≤
      ∫ S, (∫ x, (∫ z, (score π z x - score π z (u j)) ∂pop n j) ∂M S)
        ∂iid n (pop n j) := by
  have hm0 : (0 : ℝ) < m := by positivity
  have : NeZero m := ⟨by omega⟩
  let P := iid n (nullPop m)
  have : IsProbabilityMeasure P := by unfold P; infer_instance
  let v := fun j S => ∫ x, π x j ^ 2 ∂M S
  have hsq : ∀ j S, ∀ᵐ x ∂M S, π x j ^ 2 ≤ 1 := fun j S =>
    (hf S).mono fun x hx => (Finset.single_le_sum (f := fun i => π x i ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans hx
  have hi : ∀ j S, Integrable (fun x => π x j ^ 2) (M S) := by
    intro j S
    refine Integrable.of_bound (((measurable_pi_apply j).comp hπ).pow_const 2).aestronglyMeasurable 1 ?_
    filter_upwards [hsq j S] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (π x j))]
    exact hx
  have hL : ∀ j S, Integrable (fun x => π x j) (M S) := by
    intro j S
    refine Integrable.of_bound ((measurable_pi_apply j).comp hπ).aestronglyMeasurable 1 ?_
    filter_upwards [hsq j S] with x hx
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hv : ∀ S, ∑ i, v i S ≤ 1 := by
    intro S
    unfold v
    rw [← integral_finsetSum _ (fun j _ => hi j S)]
    have hh := integral_mono_ae (integrable_finsetSum _ (fun j _ => hi j S))
      (integrable_const 1) (hf S)
    simpa using hh
  have hsum : ∑ i, (∫ S, v i S ∂P) ≤ ∑ _ : Fin m, (1 : ℝ) / m := by
    rw [← integral_finsetSum _ (fun _ _ => .of_finite)]
    simpa [hm0.ne'] using integral_mono (μ := P) (f := fun S => ∑ i, v i S)
      .of_finite (integrable_const 1) hv
  obtain ⟨j, _, hj⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  let g := fun S => ∫ x, π x j ∂M S
  have hpt : ∀ S : Fin n → Row m, likelihood j S * g S ≤
      likelihood j S ^ 2 / (2 * m) + (m : ℝ) / 2 * v j S := by
    intro S
    have hh : ∀ x, likelihood j S * π x j ≤
        likelihood j S ^ 2 / (2 * m) + (m : ℝ) / 2 * π x j ^ 2 := by
      intro x
      rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (likelihood j S - m * π x j)]
    have hh' := integral_mono (μ := M S) (f := fun x => likelihood j S * π x j)
      (g := fun x => likelihood j S ^ 2 / (2 * m) + (m : ℝ) / 2 * π x j ^ 2)
      ((hL j S).const_mul _) ((integrable_const _).add ((hi j S).const_mul _)) hh
    rw [integral_const_mul, integral_add (integrable_const _) ((hi j S).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul] at hh'
    exact hh'
  have hg : ∫ S, g S ∂iid n (pop n j) ≤ 7 / 8 := by
    rw [change_law]
    have hh := integral_mono (μ := P) (f := fun S => likelihood j S * g S)
      (g := fun S => likelihood j S ^ 2 / (2 * m) + (m : ℝ) / 2 * v j S)
      .of_finite .of_finite hpt
    rw [integral_add .of_finite .of_finite, integral_div, integral_const_mul] at hh
    refine hh.trans ?_
    refine (add_le_add (div_le_div_of_nonneg_right (likelihood_moment hm hn j) (by positivity))
      (mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ (m : ℝ) / 2))).trans ?_
    field_simp
    norm_num
  refine ⟨j, ?_⟩
  have heq : ∀ S : Fin n → Row m,
      (∫ x, (∫ z, (score π z x - score π z (u j)) ∂pop n j) ∂M S) =
      bias m n - bias m n * g S := by
    intro S
    simp_rw [integral_sub (μ := pop n j) .of_finite .of_finite, score_mean, hu, mul_one, neg_sub_neg]
    rw [integral_sub (integrable_const _) ((hL j S).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul]
  simp_rw [heq]
  rw [integral_sub .of_finite .of_finite, integral_const, probReal_univ, one_smul, integral_const_mul]
  linarith [mul_le_mul_of_nonneg_left hg (bias_nn m n)]

theorem simplex_statistical_lower (hm : 2 ≤ m) (hn : 1 ≤ n)
    (M : (Fin n → Row m) → Measure (Fin m → ℝ)) (hp : ∀ S, IsProbabilityMeasure (M S))
    (hf : ∀ S, ∀ᵐ x ∂M S, (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1) :
    ∃ j : Fin m, bias m n / 8 ≤
      ∫ S, (∫ x, (∫ z, (score id z x - score id z (stdBasisVec m j)) ∂pop n j) ∂M S)
        ∂iid n (pop n j) := by
  refine sign_lower hm hn id measurable_id (stdBasisVec m)
    (by simp [stdBasisVec]) M hp fun S => ?_
  filter_upwards [hf S] with x hx
  refine (Finset.sum_le_sum fun i _ => ?_).trans hx.2.le
  have h := (Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)).trans hx.2.le
  simp only [id]
  nlinarith [hx.1 i]

end Signs

namespace Signs

variable {m d n b : ℕ} {p : ℝ}

def restrictCoords (e : Fin m ↪ Fin d) (x : Fin d → ℝ) (i : Fin m) := x (e i)

lemma restrict_contracts (e : Fin m ↪ Fin d) (hp : 0 < p) (x : Fin d → ℝ) :
    lpNorm p (restrictCoords e x) ≤ lpNorm p x := by
  apply Real.rpow_le_rpow (lpNormPow_nonneg _ _) _ (by positivity : 0 ≤ 1 / p)
  unfold lpNormPow restrictCoords
  rw [← Finset.sum_map Finset.univ e (fun j => |x j| ^ p)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity

def factor (m : ℕ) (p : ℝ) := ((m : ℝ) ^ (1 - 1 / p))⁻¹

def scaledScore {E : Type*} (p : ℝ) (π : E → Fin m → ℝ) (z : Row m) (x : E) :=
  factor m p * score π z x

lemma sign_lipschitz (hm : 2 ≤ m) (hp : 1 ≤ p) (e : Fin m ↪ Fin d) (z : Row m)
    (x y : Fin d → ℝ) :
    |scaledScore p (restrictCoords e) z x - scaledScore p (restrictCoords e) z y| ≤
      lpNorm p (x - y) := by
  have hm0 : (0 : ℝ) < m := by positivity
  have hp0 : 0 < p := by linarith
  unfold scaledScore factor score
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < ((m : ℝ) ^ (1 - 1 / p))⁻¹),
    inv_mul_le_iff₀ (by positivity), neg_sub_neg, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, |endpoint (z i) * restrictCoords e y i - endpoint (z i) * restrictCoords e x i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = lpNorm 1 (restrictCoords e (x-y)) := by
      rw [lpNorm_one_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_sub, abs_mul, show |endpoint (z i)| = 1 by cases z i <;> norm_num [endpoint],
        one_mul, abs_sub_comm]
      rfl
    _ ≤ (m : ℝ) ^ (1 - 1 / p) * lpNorm p (restrictCoords e (x-y)) := by
      simpa using lpNorm_le_dim_rpow_mul (by norm_num : (0 : ℝ) < 1) hp (restrictCoords e (x-y))
    _ ≤ _ := mul_le_mul_of_nonneg_left (restrict_contracts e hp0 _) (by positivity)

lemma scaled_lower {E : Type*} [MeasurableSpace E] (hm : 2 ≤ m) (hn : 1 ≤ n)
    (π : E → Fin m → ℝ) (hπ : Measurable π) (u : Fin m → E) (hu : ∀ i, π (u i) i = 1)
    (M : (Fin n → Row m) → Measure E) (hp : ∀ S, IsProbabilityMeasure (M S))
    (hf : ∀ S, ∀ᵐ x ∂M S, ∑ i, π x i ^ 2 ≤ 1) (p : ℝ) :
    ∃ j : Fin m, factor m p * (bias m n / 8) ≤
      ∫ S, (∫ x, (∫ z, (scaledScore p π z x - scaledScore p π z (u j)) ∂pop n j) ∂M S)
        ∂iid n (pop n j) := by
  obtain ⟨j, hj⟩ := sign_lower hm hn π hπ u hu M hp hf
  refine ⟨j, ?_⟩
  simp_rw [scaledScore, ← mul_sub, integral_const_mul]
  exact mul_le_mul_of_nonneg_left hj (by unfold factor; positivity)

lemma restricted_sq (e : Fin m ↪ Fin d) (hp : 1 ≤ p) (hp2 : p ≤ 2)
    {x : Fin d → ℝ} (hx : lpNorm p x ≤ 1) :
    ∑ i, restrictCoords e x i ^ 2 ≤ 1 := by
  have h := (restrict_contracts e (by norm_num : (0 : ℝ) < 2) x).trans
    ((lpNorm_le_of_le (by linarith) hp2 x).trans hx)
  rw [← lpNorm_two_sq]
  simpa using pow_le_pow_left₀ (lpNorm_nonneg _ _) h 2

theorem vector_statistical_lower (hm : 2 ≤ m) (hn : 1 ≤ n) (hp : 1 ≤ p) (hp2 : p ≤ 2)
    (e : Fin m ↪ Fin d) (M : (Fin n → Row m) → Measure (Fin d → ℝ))
    (hprob : ∀ S, IsProbabilityMeasure (M S)) (hf : ∀ S, ∀ᵐ x ∂M S, lpNorm p x ≤ 1) :
    ∃ j : Fin m, lpNorm p (stdBasisVec d (e j)) ≤ 1 ∧
      factor m p * (bias m n / 8) ≤
        ∫ S, (∫ x, (∫ z, (scaledScore p (restrictCoords e) z x -
          scaledScore p (restrictCoords e) z (stdBasisVec d (e j))) ∂pop n j) ∂M S)
          ∂iid n (pop n j) := by
  obtain ⟨j, hj⟩ := scaled_lower hm hn (restrictCoords e)
    (Measurable.of_eval fun i => measurable_pi_apply (e i))
    (fun j => stdBasisVec d (e j)) (by simp [restrictCoords, stdBasisVec]) M hprob
    (fun S => (hf S).mono fun _ hx => restricted_sq e hp hp2 hx) p
  exact ⟨j, (lpNorm_stdBasisVec (by linarith) _).le, hj⟩

theorem schatten_statistical_lower (hm : 2 ≤ m) (hn : 1 ≤ n) (hp : 1 ≤ p) (hp2 : p ≤ 2)
    (hdb : d ≤ b) (e : Fin m ↪ Fin d) (M : (Fin n → Row m) → Measure (Matrix (Fin d) (Fin b) ℝ))
    (hprob : ∀ S, IsProbabilityMeasure (M S)) (hf : ∀ S, ∀ᵐ x ∂M S, schattenNorm p x ≤ 1) :
    let π := restrictCoords e ∘ matDiag hdb
    ∃ j : Fin m, schattenNorm p (diagMat hdb (stdBasisVec d (e j))) ≤ 1 ∧
      factor m p * (bias m n / 8) ≤
        ∫ S, (∫ x, (∫ z, (scaledScore p π z x -
          scaledScore p π z (diagMat hdb (stdBasisVec d (e j)))) ∂pop n j) ∂M S)
          ∂iid n (pop n j) := by
  intro π
  have hπ : Measurable π := (Measurable.of_eval fun i =>
    measurable_pi_apply (e i)).comp (continuous_matDiag hdb).measurable
  obtain ⟨j, hj⟩ := scaled_lower hm hn π hπ (fun j => diagMat hdb (stdBasisVec d (e j)))
    (by simp [π, restrictCoords, matDiag_diagMat, stdBasisVec]) M hprob
    (fun S => (hf S).mono fun X hX =>
      restricted_sq e hp hp2 ((lpNorm_matDiag_le_schattenNorm hdb hp X).trans hX)) p
  have hp0 : 0 < p := by linarith
  exact ⟨j, by rw [schattenNorm_diagMat hdb hp0, lpNorm_stdBasisVec hp0], hj⟩

end Signs

namespace SmallPower

open Real Spectral

variable {p : ℝ} {d : ℕ}

lemma scalar_curvature (hp : 1 < p) (hp2 : p ≤ 2) {M : ℝ} (hM : 0 < M) :
    let c := p * (p-1) / 2 * M ^ (p-2)
    let f := fun t : ℝ => t ^ p - c * t ^ 2
    ConvexOn ℝ (Set.Icc 0 M) f ∧ MonotoneOn f (Set.Icc 0 M) := by
  intro c f
  let g := fun t : ℝ => p * t ^ (p-1) - c * (2*t)
  have hd : ∀ t, HasDerivAt f (g t) t := by
    intro t
    have hh := (Real.hasDerivAt_rpow_const (x := t) (Or.inr hp.le)).sub
      (((hasDerivAt_id' t).pow 2).const_mul c)
    simpa [f, g] using! hh
  have he : deriv f = g := funext fun t => (hd t).deriv
  have hg : MonotoneOn g (Set.Icc 0 M) := by
    have hc : Continuous g := (continuous_const.mul
      (continuous_id.rpow_const (fun _ => Or.inr (by linarith : 0 ≤ p-1)))).sub
        (continuous_const.mul (continuous_const.mul continuous_id))
    have hg' : ∀ t : ℝ, 0 < t → HasDerivAt g
        (p * ((p-1) * t ^ (p-2)) - c * 2) t := by
      intro t ht
      have hh := ((Real.hasDerivAt_rpow_const (x := t) (p := p-1)
        (Or.inl ht.ne')).const_mul p).sub
          (((hasDerivAt_id' t).const_mul 2).const_mul c)
      simpa only [g, show p-1-1 = p-2 by ring, mul_one] using! hh
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 M) hc.continuousOn
    · rw [interior_Icc]
      exact fun t ht => (hg' t ht.1).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hg' t ht.1).deriv]
      unfold c
      linarith [mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ht.1 ht.2.le
        (by linarith : p-2 ≤ 0)) (show 0 ≤ p * (p-1) by positivity)]
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hdf : Differentiable ℝ f := fun x => (hd x).differentiableAt
  refine ⟨MonotoneOn.convexOn_of_deriv (convex_Icc 0 M) hc.continuousOn hdf.differentiableOn
    (by rw [he]; exact hg.mono interior_subset), ?_⟩
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 M) hc.continuousOn hdf.differentiableOn
  intro x hx
  have hx' := interior_subset hx
  rw [he]
  have hg0 : g 0 = 0 := by simp [g, zero_rpow (by linarith : p-1 ≠ 0)]
  exact hg0.ge.trans (hg (Set.left_mem_Icc.mpr hM.le) hx' hx'.1)

lemma scalar_deficit (hp : 1 < p) (hp2 : p ≤ 2) (x y : ℝ) :
    |(x+y)/2| ^ p + p * (p-1) / 8 * ((x-y)^2 * (max |x| |y|) ^ (p-2)) ≤
      (|x| ^ p + |y| ^ p) / 2 := by
  let M := max |x| |y|
  have hx : |x| ∈ Set.Icc 0 M := ⟨abs_nonneg _, le_max_left _ _⟩
  have hy : |y| ∈ Set.Icc 0 M := ⟨abs_nonneg _, le_max_right _ _⟩
  rcases (hx.1.trans hx.2).eq_or_lt with hM|hM
  · have hx0 := abs_eq_zero.mp (le_antisymm (hx.2.trans hM.ge) hx.1)
    have hy0 := abs_eq_zero.mp (le_antisymm (hy.2.trans hM.ge) hy.1)
    simp [hx0, hy0]
  obtain ⟨hc, hm⟩ := scalar_curvature hp hp2 hM
  have h := hc.2 hx hy (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num)
  simp only [smul_eq_mul] at h
  have hle : |(x+y)/2| ≤ 1/2 * |x| + 1/2 * |y| := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_add_le x y]
  have hb : 1/2 * |x| + 1/2 * |y| ≤ M := by linarith [hx.2, hy.2]
  have h' := (hm ⟨abs_nonneg _, hle.trans hb⟩ ⟨by positivity, hb⟩ hle).trans h
  simp only [sq_abs] at h'
  unfold M at h'
  linarith

lemma weighted_term (hp : 1 < p) (hp2 : p ≤ 2) (a M : ℝ) (ha : 0 ≤ a)
    (hM : 0 ≤ M) (hz : M = 0 → a = 0) :
    a ^ p ≤ p/2 * (a^2 * M^(p-2)) + (1-p/2) * M^p := by
  have hp0 : 0 < p := by linarith
  rcases hM.eq_or_lt with h|h
  · rw [hz h.symm, ← h, Real.zero_rpow hp0.ne']
    simp
  have hh := Real.geom_mean_le_arith_mean2_weighted (show 0 ≤ p/2 by positivity)
    (show 0 ≤ 1-p/2 by linarith) (show 0 ≤ a^2 * M^(p-2) by positivity)
    (Real.rpow_nonneg h.le p) (by ring)
  rw [Real.mul_rpow (sq_nonneg _) (by positivity), ← Real.rpow_natCast_mul ha,
    ← Real.rpow_mul h.le, ← Real.rpow_mul h.le, mul_assoc, ← Real.rpow_add h,
    show (p-2) * (p/2) + p * (1-p/2) = 0 by ring, Real.rpow_zero, mul_one,
    show ((2 : ℕ) : ℝ) * (p/2) = p by push_cast; ring] at hh
  exact hh

set_option maxHeartbeats 800000 in
lemma weighted_sum (hp : 1 < p) (hp2 : p ≤ 2) (x y : Fin d → ℝ)
    (hx : lpNorm p x ≤ 1) (hy : lpNorm p y ≤ 1) :
    lpNorm p (x-y) ^ 2 / 2 ≤
      ∑ i, (x i - y i)^2 * (max |x i| |y i|) ^ (p-2) := by
  let M := fun i => max |x i| |y i|
  have hp0 : 0 < p := by linarith
  have hM : ∀ i, 0 ≤ M i := fun i => (abs_nonneg _).trans (le_max_left _ _)
  have hsum : ∑ i, M i ^ p ≤ 2 := by
    calc
      _ ≤ ∑ i, (|x i| ^ p + |y i| ^ p) := by
        refine Finset.sum_le_sum fun i _ => ?_
        unfold M
        rcases le_total |x i| |y i| with h|h
        · rw [max_eq_right h]; exact le_add_of_nonneg_left (by positivity)
        · rw [max_eq_left h]; exact le_add_of_nonneg_right (by positivity)
      _ = lpNorm p x ^ p + lpNorm p y ^ p := by
        rw [lpNorm_rpow hp0, lpNorm_rpow hp0, Finset.sum_add_distrib]; rfl
      _ ≤ 2 := by linarith [Real.rpow_le_one (lpNorm_nonneg _ _) hx hp0.le,
        Real.rpow_le_one (lpNorm_nonneg _ _) hy hp0.le]
  rcases (lpNorm_nonneg p (x-y)).eq_or_lt with h|h
  · rw [← h, zero_pow (by decide : 2 ≠ 0), zero_div]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hM i) _)
  let t := lpNorm p (x-y) / 2
  have ht : 0 < t := by unfold t; positivity
  have hw : ∀ i, (|x i - y i| / t) ^ p ≤
      p/2 * (((x i - y i)^2 * M i ^ (p-2)) / t^2) + (1-p/2) * M i ^ p := by
    intro i
    have hh := weighted_term hp hp2 (|x i - y i| / t) (M i) (by positivity) (hM i)
      (by
        intro hz
        have hx0 := abs_eq_zero.mp (le_antisymm ((le_max_left |x i| |y i|).trans hz.le) (abs_nonneg _))
        have hy0 := abs_eq_zero.mp (le_antisymm ((le_max_right |x i| |y i|).trans hz.le) (abs_nonneg _))
        simp [hx0, hy0])
    rwa [div_pow, sq_abs, div_mul_eq_mul_div _ (t^2)] at hh
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => hw i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_div] at hh
  have hleft : ∑ i, (|x i - y i| / t) ^ p = (2 : ℝ) ^ p := by
    simp_rw [Real.div_rpow (abs_nonneg _) ht.le]
    rw [← Finset.sum_div]
    change lpNormPow p (x-y) / t ^ p = _
    rw [← lpNorm_rpow hp0, ← Real.div_rpow h.le ht.le, show lpNorm p (x-y) / t = 2 by
      unfold t; field_simp]
  rw [hleft] at hh
  have htwo : 2 ≤ (2 : ℝ) ^ p := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hp.le
  let W := ∑ i, (x i - y i)^2 * M i ^ (p-2)
  have hW : 2 ≤ W / t^2 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < p/2)
    unfold W
    linarith [mul_le_mul_of_nonneg_left hsum (by linarith : 0 ≤ 1-p/2)]
  rw [le_div_iff₀ (by positivity)] at hW
  change lpNorm p (x-y) ^ 2 / 2 ≤ W
  unfold t at hW
  linarith

lemma ball_midpoint (hp : 1 < p) (hp2 : p ≤ 2) (x y : Fin d → ℝ)
    (hx : lpNorm p x ≤ 1) (hy : lpNorm p y ≤ 1) :
    lpNormPow p ((1/2 : ℝ) • (x+y)) ≤
      (lpNormPow p x + lpNormPow p y) / 2 - p * (p-1) / 16 * lpNorm p (x-y) ^ 2 := by
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => scalar_deficit hp hp2 (x i) (y i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib] at hh
  have hw := mul_le_mul_of_nonneg_left (weighted_sum hp hp2 x y hx hy)
    (show 0 ≤ p * (p-1) / 8 by positivity)
  have eq : lpNormPow p ((1/2 : ℝ) • (x+y)) = ∑ i, |(x i+y i)/2| ^ p := by
    simp [lpNormPow, div_eq_mul_inv, mul_comm]
  rw [eq]
  unfold lpNormPow
  linarith

def cost (d n : ℕ) (p r : ℝ) :=
  4 * (d : ℝ) ^ (1 / p - 1 / r) / Real.sqrt (n * r * (r-1))

set_option maxHeartbeats 1000000 in
theorem vector_small_upper {Z : Type*} [MeasurableSpace Z] [DecidableEq Z]
    {n : ℕ} {r ε : ℝ} (hd : 1 ≤ d) (hn : 1 ≤ n) (hp : 1 ≤ p) (hpr : p ≤ r)
    (hr : 1 < r) (hr2 : r ≤ 2) (he : 0 < ε) {loss : Z → (Fin d → ℝ) → ℝ}
    (ha : Admissible (ball (vector d) (p := p) (Or.inr hp)) loss) :
    Guarantee (ball (vector d) (p := p) (Or.inr hp)) n ε (cost d n p r) loss := by
  let B := ball (vector d) (p := p) (Or.inr hp)
  let A := (d : ℝ) ^ (1 / p - 1 / r)
  let N := cost d n p r
  have hp0 : 0 < p := by linarith
  have hr0 : 0 < r := by linarith
  have hn0 : (0 : ℝ) < n := by positivity
  have hA : 0 < A := by unfold A; positivity
  have hN : 0 < N := by unfold N cost; positivity
  have hρ : ∀ x, B.ρ x = lpNorm p x := fun x => finite_gauge hp0 x
  have hnorm : ∀ x ∈ B.K, lpNorm r x ≤ 1 := by
    intro x hx
    apply (lpNorm_le_of_le hp0 hpr x).trans
    rw [← hρ]
    exact hx
  let R := fun x : Fin d → ℝ => N * lpNormPow r x
  refine capped hn he ha (by norm_num : (1 : ℝ) < 2) (r := R)
    ⟨hN, continuous_const.mul (continuous_lpNormPow hr0.le), ⟨B.convex, ?_⟩, ?_, ?_⟩
  · intro x _ y _ a b h1 h2 h3
    have hcv := (convexOn_rpow hr.le).2 (lpNorm_nonneg r x) (lpNorm_nonneg r y) h1 h2 h3
    simp only [smul_eq_mul] at hcv
    have htri : lpNorm r (a • x + b • y) ≤ a * lpNorm r x + b * lpNorm r y := by
      exact (lpNorm_add_le hr.le _ _).trans (by rw [lpNorm_smul hr0, lpNorm_smul hr0,
        abs_of_nonneg h1, abs_of_nonneg h2])
    have hh := mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow (lpNorm_nonneg _ _) htri hr0.le).trans hcv) hN.le
    simp only [R, smul_eq_mul, ← lpNorm_rpow hr0]
    linarith
  · intro x hx
    refine ⟨mul_nonneg hN.le (lpNormPow_nonneg _ _), mul_le_of_le_one_right hN.le ?_⟩
    rw [← lpNorm_rpow hr0]
    exact Real.rpow_le_one (lpNorm_nonneg _ _) (hnorm x hx) hr0.le
  · intro x hx y hy
    have hs : N^2 * (n * r * (r-1)) = 16 * A^2 := by
      change (4 * A / Real.sqrt (n * r * (r-1)))^2 * _ = _
      rw [div_pow, Real.sq_sqrt (by positivity), div_mul_cancel₀ _ (by positivity)]
      ring
    have heq : 1 / (n * N) * A^2 = N * (r * (r-1) / 16) := by
      field_simp
      linarith
    have hdist := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (lpNorm_nonneg p (x-y))
      (lpNorm_le_dim_rpow_mul hp0 hpr _) 2) (show 0 ≤ 1 / (n * N) by positivity)
    rw [mul_pow, ← mul_assoc, heq] at hdist
    change R _ ≤ (R x + R y) / 2 - 1 / (n * N ^ ((2 : ℝ)-1)) * B.ρ (x-y) ^ (2 : ℝ)
    rw [hρ, Real.rpow_two, show (2 : ℝ)-1 = 1 by norm_num, Real.rpow_one]
    unfold R
    linarith [mul_le_mul_of_nonneg_left (ball_midpoint hr hr2 x y (hnorm x hx) (hnorm y hy)) hN.le]

end SmallPower

namespace PrivateMirror

open Classical

variable {Z E : Type*} {n k : ℕ} [NeZero k]

/-- A finite gradient codebook. Each record scores all candidate gradients.
The exponential mechanism samples the whole list with sensitivity two. -/
def transcriptScore (s : Z → Fin k → ℝ) (S : Fin n → Z) (I : Fin n → Fin k) :=
  ∑ i, s (S i) (I i)

def transcript (ε : ℝ) (s : Z → Fin k → ℝ) (S : Fin n → Z) :=
  (expMechPMF (transcriptScore s) 2 ε S).toMeasure

theorem transcript_private [DecidableEq Z] {ε : ℝ} (he : 0 ≤ ε)
    (s : Z → Fin k → ℝ) (hb : ∀ z i, |s z i| ≤ 1) :
    ProbPureDP (transcript (n := n) ε s) HammingAdj ε := by
  refine ⟨fun _ => by unfold transcript; infer_instance, he,
    expMechPMF_pureDP (by norm_num) he ?_⟩
  intro S T h I
  rw [transcriptScore, transcriptScore, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, |s (S i) (I i) - s (T i) (I i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, if S i ≠ T i then (2 : ℝ) else 0 := by
      apply Finset.sum_le_sum
      intro i _
      split
      · exact (abs_sub _ _).trans (by linarith [hb (S i) (I i), hb (T i) (I i)])
      · next h' => simp [not_ne_iff.mp h']
    _ ≤ 2 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have h' : (Finset.univ.filter fun i => S i ≠ T i).card ≤ 1 := h
      have hh : ((Finset.univ.filter fun i => S i ≠ T i).card : ℝ) ≤ 1 := by exact_mod_cast h'
      linarith

variable [TopologicalSpace E]

def stepObjective (η : ℝ) (φ : E → ℝ) (a : E → E → ℝ) (g : Fin k → E → ℝ)
    (x : E) (i : Fin k) (y : E) :=
  η * g i y + divergence φ (a x) y x

/-- This selects an actual constrained minimizer for each privatized
gradient and each state. Compactness supplies existence. -/
def step (K : Set E) (hc : IsCompact K) (hne : K.Nonempty)
    (η : ℝ) (φ : E → ℝ) (a : E → E → ℝ) (g : Fin k → E → ℝ)
    (hφ : Continuous φ) (ha : ∀ x, Continuous (a x)) (hg : ∀ i, Continuous (g i))
    (x : E) (i : Fin k) : E :=
  (hc.exists_isMinOn hne (show ContinuousOn (stepObjective η φ a g x i) K from
    ((continuous_const.mul (hg i)).add ((hφ.sub continuous_const).sub
      ((ha x).sub continuous_const))).continuousOn)).choose

omit [NeZero k] in
lemma step_spec (K : Set E) (hc : IsCompact K) (hne : K.Nonempty)
    (η : ℝ) (φ : E → ℝ) (a : E → E → ℝ) (g : Fin k → E → ℝ)
    (hφ : Continuous φ) (ha : ∀ x, Continuous (a x)) (hg : ∀ i, Continuous (g i))
    (x : E) (i : Fin k) :
    let y := step K hc hne η φ a g hφ ha hg x i
    y ∈ K ∧ IsMinOn (stepObjective η φ a g x i) K y :=
  (hc.exists_isMinOn hne (show ContinuousOn (stepObjective η φ a g x i) K from
    ((continuous_const.mul (hg i)).add ((hφ.sub continuous_const).sub
      ((ha x).sub continuous_const))).continuousOn)).choose_spec

variable [MeasurableSpace E] [BorelSpace E] [T2Space E]

def release (ε : ℝ) (s : Z → Fin k → ℝ) (update : E → Fin k → E) (x : E)
    (S : Fin n → Z) : Measure E :=
  (transcript ε s S).map (fun I => (List.ofFn I).foldl update x)

theorem private_mirror_descent [DecidableEq Z] {ε : ℝ} (he : 0 ≤ ε)
    (s : Z → Fin k → ℝ) (hb : ∀ z i, |s z i| ≤ 1)
    (K : Set E) (hc : IsCompact K) (x : E) (hx : x ∈ K)
    (η : ℝ) (φ : E → ℝ) (a : E → E → ℝ) (g : Fin k → E → ℝ)
    (hφ : Continuous φ) (ha : ∀ y, Continuous (a y)) (hg : ∀ i, Continuous (g i)) :
    let update := step K hc ⟨x, hx⟩ η φ a g hφ ha hg
    let M := release (n := n) ε s update x
    ProbPureDP M HammingAdj ε ∧ ∀ S, ∀ᵐ y ∂M S, y ∈ K := by
  intro update M
  have ht := transcript_private (n := n) he s hb
  let f := fun I : Fin n → Fin k => (List.ofFn I).foldl update x
  have hm : Measurable f := measurable_of_finite _
  have hf : ∀ l : List (Fin k), ∀ y ∈ K, l.foldl update y ∈ K := by
    intro l
    induction l with
    | nil => exact fun _ h => h
    | cons i l ih =>
      intro y _
      exact ih _ (step_spec K hc ⟨x, hx⟩ η φ a g hφ ha hg y i).1
  refine ⟨⟨fun S => ⟨?_⟩, he, ht.2.2.postprocess_map hm⟩, fun S => ?_⟩
  · have := ht.1 S
    change (transcript ε s S).map f Set.univ = 1
    rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]
  · change ∀ᵐ y ∂(transcript ε s S).map f, y ∈ K
    apply (ae_map_iff hm.aemeasurable hc.measurableSet).mpr
    exact ae_of_all _ fun I => hf (List.ofFn I) x hx

end PrivateMirror

theorem infinity_pinching {m b : ℕ} (hmb : m ≤ b) (X : Matrix (Fin m) (Fin b) ℝ) :
    linfNorm (matDiag hmb X) ≤ schattenInfNorm X :=
  (linfNorm_le_iff _).mpr ⟨schattenInfNorm_nonneg _, fun i => abs_entry_le_schattenInfNorm X i _⟩

namespace Spectral

open Real BodyGibbs

variable {Z : Type*} [MeasurableSpace Z] [DecidableEq Z] {m n d : ℕ}

lemma Guarantee.mono {B : Body d} {ε a b : ℝ} {loss : Z → (Fin d → ℝ) → ℝ}
    (h : Guarantee B n ε a loss) (hab : a ≤ b) : Guarantee B n ε b loss := by
  obtain ⟨M, hp, hf, hr⟩ := h
  exact ⟨M, hp, hf, fun D hD u hu =>
    (hr D hD u hu).trans (min_le_min le_rfl (by linarith))⟩

theorem one_upper (G : Geometry d m) {ε : ℝ} (hm : 1 ≤ m)
    (hn : 1 ≤ n) (he : 0 < ε) {loss : Z → (Fin d → ℝ) → ℝ}
    (ha : Admissible (ball G (p := 1) (Or.inr le_rfl)) loss) :
    Guarantee (ball G (p := 1) (Or.inr le_rfl)) n ε
      (2 * exp 1 * √((max 2 (log m) + 1) / n)) loss := by
  let L := max 2 (log m)
  let v := smoothV (L / 2)
  have hL : 2 ≤ L := le_max_left _ _
  have hv : L ≤ (v : ℝ) := by linarith [smoothV_ge_two_mul (L / 2)]
  have hv2 : 2 ≤ v := by exact_mod_cast hL.trans hv
  have hv1 : (1 : ℝ) < v := by linarith
  have hvu : (v : ℝ) < L + 2 := by
    unfold v smoothV
    push_cast
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ L / 2)]
  have h := quadratic_upper G (p := 1) (Or.inr le_rfl) hm hn he (smoothV_even _) hv2 ha
  apply h.mono
  have hm0 : (0 : ℝ) < m := by positivity
  have hq := inv_add_inv_dualExp hv1
  have hpos : (0 : ℝ) < 1 / v := by positivity
  have hi : inflation m 1 (dualExp v) ≤ exp 1 := by
    unfold inflation
    rw [div_one, max_eq_left (by linarith), show 1 - 1 / dualExp v = 1 / v by linarith,
      Real.rpow_def_of_pos hm0, exp_le_exp, mul_one_div, div_le_one (by linarith)]
    exact (le_max_right _ _).trans hv
  have hj : inflation m (dualExp v) 1 = 1 := by
    unfold inflation
    rw [div_one, max_eq_right (by linarith), Real.rpow_zero]
  unfold quadCost
  rw [hj, mul_one]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hi (by norm_num))
    (sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith : (v : ℝ)-1 ≤ L+1)
      (Nat.cast_nonneg n))) (sqrt_nonneg _) (by positivity)

theorem conjugate_even_upper (G : Geometry d m) {ε : ℝ} (hm : 1 ≤ m)
    (hn : 1 ≤ n) (he : 0 < ε) {v : ℕ} (hv : Even v) (hv2 : 2 ≤ v)
    {loss : Z → (Fin d → ℝ) → ℝ}
    (ha : Admissible (ball G (p := dualExp v)
      (Or.inr (one_lt_dualExp (by exact_mod_cast (show 1 < v by omega))).le)) loss) :
    Guarantee (ball G (p := dualExp v)
      (Or.inr (one_lt_dualExp (by exact_mod_cast (show 1 < v by omega))).le)) n ε
      (2 * √(((v : ℝ)-1) / n)) loss := by
  have h := quadratic_upper G (p := dualExp v)
    (Or.inr (one_lt_dualExp (by exact_mod_cast (show 1 < v by omega))).le) hm hn he hv hv2 ha
  simpa [quadCost, inflation] using h

end Spectral

/-- Comparison with the two privacy branches of the paper's linear result.
H is the truncated logarithm. This permits either the upper or lower cutoff. -/
theorem linear_rate_comparison {p m b E H : ℝ} (hp : 2 ≤ p) (hm : 1 ≤ m)
    (hb : 1 ≤ b) (he : 0 < E) (hh : 1 ≤ H) :
    let a := (m * b / E^2) ^ (1 / p)
    let c := m ^ (1 - 1 / p) * Real.sqrt b / E
    min 1 (min a c) ≤ minimaxPrivRate p m b E H ∧
    minimaxPrivRate p m b E H ≤ Real.sqrt H * min 1 (min a c) := by
  intro a c
  have hm0 : 0 < m := by linarith
  have hb0 : 0 < b := by linarith
  have hh0 : 0 < H := by linarith
  have hp0 : 0 < p := by linarith
  have hq : 1 / dualExp p = 1 - 1 / p := by linarith [inv_add_inv_dualExp (by linarith : 1 < p)]
  have hhalf := one_div_le_one_div_of_le (by norm_num) hp
  have h1 : 1 ≤ H ^ (1 / p) := Real.one_le_rpow hh (by positivity)
  have h2 : H ^ (1 / p) ≤ Real.sqrt H := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hh hhalf
  have ha : 0 ≤ a := by unfold a; positivity
  have hc : 0 ≤ c := by unfold c; positivity
  have h3 : c ≤ (m * b) ^ (1 - 1 / p) * H ^ (1 / p) / E := by
    unfold c
    rw [Real.mul_rpow hm0.le hb0.le]
    apply div_le_div_of_nonneg_right _ he.le
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) h1)
    rw [Real.sqrt_eq_rpow]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hb (by linarith))
      (by positivity)
  have eq1 : (m * b * H / E ^ 2) ^ (1 / p) = H ^ (1 / p) * a := by
    rw [show m * b * H / E ^ 2 = H * (m*b/E^2) by ring, Real.mul_rpow hh0.le (by positivity)]
  have eq2 : m ^ (1 - 1 / p) * Real.sqrt (b * H) / E = Real.sqrt H * c := by
    rw [Real.sqrt_mul hb0.le]; unfold c; ring
  unfold minimaxPrivRate
  dsimp only
  rw [hq, eq1, eq2]
  constructor
  · exact min_le_min le_rfl (min_le_min (le_mul_of_one_le_left ha h1)
      (le_min (le_mul_of_one_le_left hc (h1.trans h2)) h3))
  · rw [mul_min_of_nonneg _ _ (Real.sqrt_nonneg _), mul_one,
      mul_min_of_nonneg _ _ (Real.sqrt_nonneg _)]
    exact min_le_min (h1.trans h2) (min_le_min (mul_le_mul_of_nonneg_right h2 ha)
      (min_le_left _ _))


namespace SmallPower

open Real Spectral

variable {p : ℝ} {d : ℕ}

variable {m b : ℕ}

local notation "Sq" n => Matrix (Fin n) (Fin n) ℝ

/-- Interpolation on the two finite spectra extends the trace identity from
positive integer moments to all positive real powers. -/
lemma dilation_mass (hp : 0 < p) (X : Matrix (Fin m) (Fin b) ℝ) :
    ∑ i, |(matDilate_isHermitian X).eigenvalues i| ^ p = 2 * schattenNorm p X ^ p := by
  classical
  let a := fun i => |(matDilate_isHermitian X).eigenvalues i| ^ 2
  let c := fun j => singularVal X j ^ 2
  have hh (P : Polynomial ℝ) :
      ∑ i, (P.eval (a i) - P.eval 0) = 2 * ∑ j, (P.eval (c j) - P.eval 0) := by
    induction P using Polynomial.induction_on' with
    | add f g hf hg =>
      simp only [Polynomial.eval_add, add_sub_add_comm, Finset.sum_add_distrib, hf, hg, mul_add]
    | monomial k r =>
      rcases k with _|k
      · simp
      simp only [Polynomial.eval_monomial, zero_pow (Nat.succ_ne_zero _), mul_zero,
        sub_zero, ← Finset.mul_sum]
      have h := trace_matDilate_pow_two_mul (k := k+1) (by omega) X
      rw [trace_pow_eq_sum_eig_pow (matDilate_isHermitian X)] at h
      have h' := trace_pow_eq_sum_eig_pow (gramMatrix_isHermitian X) (k+1)
      change Matrix.trace ((X * Xᵀ) ^ (k+1)) = _ at h'
      rw [h'] at h
      simp only [a, c, sq_abs, ← pow_mul, ← singularVal_sq] at h ⊢
      rw [h]; ring
  let s := insert (0 : ℝ) (Finset.univ.image a ∪ Finset.univ.image c)
  let P := Lagrange.interpolate s id (fun x => x ^ (p/2))
  have ev (x : ℝ) (hx : x ∈ s) : P.eval x = x ^ (p/2) :=
    Lagrange.eval_interpolate_at_node _ (Function.injective_id.injOn) hx
  have ha (i) : P.eval (a i) = |(matDilate_isHermitian X).eigenvalues i| ^ p := by
    rw [ev _ (by simp [s])]
    unfold a
    rw [← Real.rpow_natCast_mul (abs_nonneg _)]
    congr 1; push_cast; ring
  have hc (i) : P.eval (c i) = singularVal X i ^ p := by
    rw [ev _ (by simp [s])]
    unfold c
    rw [← Real.rpow_natCast_mul (singularVal_nonneg _ _)]
    congr 1; push_cast; ring
  rw [schattenNorm_rpow hp]
  simpa only [ha, hc, ev 0 (by simp [s]), Real.zero_rpow (by positivity : p/2 ≠ 0),
    sub_zero] using hh P

def slope (p y : ℝ) := p * (if 0 ≤ y then 1 else -1) * |y| ^ (p-1)

lemma below_tangent (hp : 1 < p) (x y : ℝ) :
    |y|^p + slope p y * (x-y) ≤ |x|^p := by
  have hp0 : 0 < p := by linarith
  have h := Real.geom_mean_le_arith_mean2_weighted (show 0 ≤ 1/p by positivity)
    (show 0 ≤ (p-1)/p by positivity) (Real.rpow_nonneg (abs_nonneg x) p)
    (Real.rpow_nonneg (abs_nonneg y) p) (by field_simp; ring)
  rw [← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _),
    mul_div_cancel₀ _ hp0.ne', mul_div_cancel₀ _ hp0.ne', Real.rpow_one] at h
  have h' := mul_le_mul_of_nonneg_left h hp0.le
  field_simp at h'
  have e : |y| * |y| ^ (p-1) = |y| ^ p := by
    by_cases hy : y = 0
    · simp [hy, Real.zero_rpow hp0.ne']
    rw [mul_comm, ← Real.rpow_add_one (abs_ne_zero.mpr hy), sub_add_cancel]
  unfold slope
  split_ifs with hy
  · rw [abs_of_nonneg hy] at e ⊢
    rw [abs_of_nonneg hy] at h'
    linarith [mul_le_mul_of_nonneg_right (le_abs_self x)
      (show 0 ≤ p * y ^ (p-1) by positivity), congrArg (fun z => p*z) e]
  · have hy' : y ≤ 0 := by linarith
    rw [abs_of_nonpos hy'] at e h' ⊢
    linarith [mul_le_mul_of_nonneg_right (neg_le_abs x)
      (show 0 ≤ p * (-y) ^ (p-1) from mul_nonneg hp0.le (Real.rpow_nonneg (by linarith) _)), congrArg (fun z => p*z) e]

lemma tangent_gap (hp : 1 < p) (hp2 : p ≤ 2) (x y : ℝ) :
    |y| ^ p + slope p y * (x-y) +
      p * (p-1) / 4 * ((x-y)^2 * (max |x| |y|) ^ (p-2)) ≤ |x| ^ p := by
  linarith [scalar_deficit hp hp2 x y, below_tangent hp ((x+y)/2) y]

variable {A B C : Sq d}

def frame (h : A.IsHermitian) : Sq d := h.eigenvectorUnitary

lemma left_orth (h : A.IsHermitian) : (frame h)ᵀ * frame h = 1 := by
  simpa [frame, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    using Unitary.coe_star_mul_self h.eigenvectorUnitary

lemma right_orth (h : A.IsHermitian) : frame h * (frame h)ᵀ = 1 := by
  simpa [frame, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    using Unitary.coe_mul_star_self h.eigenvectorUnitary

def spectral (h : A.IsHermitian) (v : Fin d → ℝ) :=
  frame h * Matrix.diagonal v * (frame h)ᵀ

lemma decomp (h : A.IsHermitian) : spectral h h.eigenvalues = A := by
  simpa [spectral, frame, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.comp_def,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    h.spectral_theorem.symm

def overlap (h : A.IsHermitian) (g : B.IsHermitian) := (frame h)ᵀ * frame g
def rot (h : A.IsHermitian) (g : B.IsHermitian) (X : Sq d) := (frame h)ᵀ * X * frame g

lemma row_sum (h : A.IsHermitian) (g : B.IsHermitian) (i : Fin d) :
    ∑ j, (overlap h g i j)^2 = 1 := by
  have he : overlap h g * (overlap h g)ᵀ = 1 := by
    unfold overlap
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (frame g), right_orth, Matrix.one_mul, left_orth]
  simpa [Matrix.mul_apply, sq] using congrArg (fun T => T i i) he

lemma swap (h : A.IsHermitian) (g : B.IsHermitian) (i j : Fin d) :
    overlap h g i j = overlap g h j i := by
  change (overlap h g)ᵀ j i = _
  rw [overlap, Matrix.transpose_mul, Matrix.transpose_transpose]
  rfl

lemma rows (h : A.IsHermitian) (g : B.IsHermitian) (f : Fin d → ℝ) :
    ∑ i, ∑ j, f i * overlap h g i j ^ 2 = ∑ i, f i := by
  simp only [← Finset.mul_sum, row_sum, mul_one]

lemma cols (h : A.IsHermitian) (g : B.IsHermitian) (f : Fin d → ℝ) :
    ∑ i, ∑ j, f j * overlap h g i j ^ 2 = ∑ j, f j := by
  rw [Finset.sum_comm]
  simp_rw [swap h g]
  exact rows g h f

lemma rot_ip (h : A.IsHermitian) (g : B.IsHermitian) (X Y : Sq d) :
    matIP (rot h g X) (rot h g Y) = matIP X Y := by
  rw [matIP_eq_trace_mul_transpose, matIP_eq_trace_mul_transpose]
  unfold rot
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_assoc, ← Matrix.mul_assoc (frame g), right_orth, Matrix.one_mul,
    Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc, right_orth, Matrix.mul_one]

lemma rot_right (h : A.IsHermitian) (g : B.IsHermitian) (v : Fin d → ℝ) (i j : Fin d) :
    rot h g (spectral g v) i j = v j * overlap h g i j := by
  unfold spectral rot overlap
  rw [Matrix.mul_assoc, Matrix.mul_assoc, left_orth, Matrix.mul_one, ← Matrix.mul_assoc,
    Matrix.mul_diagonal, mul_comm]

lemma rot_diff (h : A.IsHermitian) (g : B.IsHermitian) (i j : Fin d) :
    rot h g (A-B) i j = (h.eigenvalues i - g.eigenvalues j) * overlap h g i j := by
  have he : rot h g (spectral h h.eigenvalues) i j = h.eigenvalues i * overlap h g i j := by
    unfold rot spectral overlap
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, left_orth, Matrix.one_mul, Matrix.mul_assoc,
      Matrix.diagonal_mul]
  have hf := rot_right h g g.eigenvalues i j
  rw [decomp] at he hf
  rw [show rot h g (A-B) = rot h g A - rot h g B by unfold rot; rw [Matrix.mul_sub, Matrix.sub_mul],
    Matrix.sub_apply, he, hf, sub_mul]

def mass (h : A.IsHermitian) (p : ℝ) := ∑ i, |h.eigenvalues i| ^ p

lemma rot_row_sq (h : A.IsHermitian) (g : B.IsHermitian) (k : C.IsHermitian) (i : Fin d) :
    ∑ j, rot h g C i j ^ 2 = ∑ j, k.eigenvalues j ^ 2 * overlap h k i j ^ 2 := by
  have he (f : B.IsHermitian) :
      rot h f C * (rot h f C)ᵀ = ((frame h)ᵀ * C) * ((frame h)ᵀ * C)ᵀ := by
    unfold rot
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (frame f), right_orth,
      Matrix.one_mul]
  have he' : rot h k C * (rot h k C)ᵀ = ((frame h)ᵀ * C) * ((frame h)ᵀ * C)ᵀ := by
    unfold rot
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (frame k), right_orth,
      Matrix.one_mul]
  have e := congrArg (fun T => T i i) ((he g).trans he'.symm)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, ← sq] at e
  rw [e]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 := rot_right h k k.eigenvalues i j
  rw [decomp] at h1
  rw [h1, mul_pow]

lemma weighted_young (hp : 1 < p) (hp2 : p ≤ 2) (x z : ℝ) :
    |x| ^ (2-p) * z ^ 2 ≤ (2-p)/p * |x| ^ p + (2*(p-1)/p) * |z| ^ dualExp p := by
  have hp0 : 0 < p := by linarith
  have h := Real.geom_mean_le_arith_mean2_weighted (show 0 ≤ (2-p)/p by
    exact div_nonneg (by linarith) hp0.le) (show 0 ≤ 2*(p-1)/p by positivity)
    (Real.rpow_nonneg (abs_nonneg x) p) (Real.rpow_nonneg (abs_nonneg z) (dualExp p))
    (by field_simp; ring)
  rwa [← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _),
    mul_div_cancel₀ _ hp0.ne', show dualExp p * (2*(p-1)/p) = 2 by
      unfold dualExp; field_simp, Real.rpow_two, sq_abs] at h

lemma weight_rows (hp : 1 < p) (hp2 : p ≤ 2) (h : A.IsHermitian) (g : B.IsHermitian)
    (k : C.IsHermitian) (hx : mass h p ≤ 2) (hz : mass k (dualExp p) ≤ 2) :
    ∑ i, ∑ j, |h.eigenvalues i| ^ (2-p) * rot h g C i j ^ 2 ≤ 2 := by
  have hc : (2-p)/p + 2*(p-1)/p = 1 := by
    have : 0 < p := by linarith
    field_simp; ring
  simp_rw [← Finset.mul_sum, rot_row_sq h g k, Finset.mul_sum, ← mul_assoc]
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ =>
      mul_le_mul_of_nonneg_right (weighted_young hp hp2 (h.eigenvalues i) (k.eigenvalues j))
        (sq_nonneg (overlap h k i j))
  refine hh.trans ?_
  simp only [add_mul, Finset.sum_add_distrib]
  rw [rows h k (fun i => (2-p)/p * |h.eigenvalues i|^p),
      cols h k (fun j => 2*(p-1)/p * |k.eigenvalues j|^dualExp p),
      ← Finset.mul_sum, ← Finset.mul_sum]
  have hp0 : 0 < p := by linarith
  exact (add_le_add (mul_le_mul_of_nonneg_left hx (show 0 ≤ (2-p)/p from
    div_nonneg (by linarith) hp0.le)) (mul_le_mul_of_nonneg_left hz
      (show 0 ≤ 2*(p-1)/p by positivity))).trans (by rw [← add_mul, hc, one_mul])

lemma weight_sum (hp : 1 < p) (hp2 : p ≤ 2) (h : A.IsHermitian) (g : B.IsHermitian)
    (k : C.IsHermitian) (hx : mass h p ≤ 2) (hy : mass g p ≤ 2) (hz : mass k (dualExp p) ≤ 2) :
    ∑ i, ∑ j, (max |h.eigenvalues i| |g.eigenvalues j|) ^ (2-p) * rot h g C i j ^ 2 ≤ 4 := by
  have hc : Cᵀ = C := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using k.eq
  have hswap (i j) : rot g h C j i = rot h g C i j := by
    change (rot g h C)ᵀ i j = _
    rw [rot, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hc,
      rot, Matrix.mul_assoc]
  have hh := weight_rows hp hp2 g h k hy hz
  rw [Finset.sum_comm] at hh
  simp_rw [hswap] at hh
  refine le_trans ?_ ((add_le_add (weight_rows hp hp2 h g k hx hz) hh).trans (by norm_num))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rcases le_total |h.eigenvalues i| |g.eigenvalues j| with e|e
  · rw [max_eq_right e]; exact le_add_of_nonneg_left (by positivity)
  · rw [max_eq_left e]; exact le_add_of_nonneg_right (by positivity)

lemma cross_term (p t u v w : ℝ) (hw : 0 ≤ w) (hu : w = 0 → u = 0) :
    2*t*(u*v) ≤ 4*(u^2 * w^(p-2)) + t^2/4 * (w^(2-p) * v^2) := by
  rcases hw.eq_or_lt with h|h
  · rw [hu h.symm]
    simp only [zero_mul, mul_zero, zero_pow two_ne_zero, zero_add]
    positivity
  have he : w^(p-2) * w^(2-p) = 1 := by rw [← Real.rpow_add h, show p-2+(2-p) = 0 by ring, Real.rpow_zero]
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos h (p-2))
  linarith [sq_nonneg (2*u*w^(p-2)-t*v/2), congrArg (fun x => t^2*v^2*x) he]

def W (p : ℝ) (h : A.IsHermitian) (g : B.IsHermitian) :=
  ∑ i, ∑ j, rot h g (A-B) i j ^ 2 * (max |h.eigenvalues i| |g.eigenvalues j|) ^ (p-2)

lemma weighted_dual (hp : 1 < p) (hp2 : p ≤ 2) (h : A.IsHermitian) (g : B.IsHermitian)
    (k : C.IsHermitian) (hx : mass h p ≤ 2) (hy : mass g p ≤ 2) (hz : mass k (dualExp p) ≤ 2) :
    matIP (A-B) C ^ 2 ≤ 4 * W p h g := by
  let t := matIP (A-B) C
  have hu (i j) (he : max |h.eigenvalues i| |g.eigenvalues j| = 0) :
      rot h g (A-B) i j = 0 := by
    obtain ⟨hea, heb⟩ := max_le_iff.mp he.le
    rw [rot_diff, abs_nonpos_iff.mp hea, abs_nonpos_iff.mp heb, sub_zero, zero_mul]
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ =>
      cross_term p t _ (rot h g C i j) _ (le_max_of_le_left (abs_nonneg _)) (hu i j)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hh
  change 2*t * matIP (rot h g (A-B)) (rot h g C) ≤ 4 * W p h g + _ at hh
  rw [rot_ip] at hh
  have h' := mul_le_mul_of_nonneg_left (weight_sum hp hp2 h g k hx hy hz)
    (show 0 ≤ t^2/4 by positivity)
  unfold t at *
  linarith

lemma matrix_tangent (hp : 1 < p) (hp2 : p ≤ 2) (h : A.IsHermitian) (g : B.IsHermitian)
    (k : C.IsHermitian) (hx : mass h p ≤ 2) (hy : mass g p ≤ 2) (hz : mass k (dualExp p) ≤ 2) :
    mass g p + matIP (A-B) (spectral g (slope p ∘ g.eigenvalues)) +
      p*(p-1)/16 * matIP (A-B) C ^ 2 ≤ mass h p := by
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ =>
      mul_le_mul_of_nonneg_right (tangent_gap hp hp2 (h.eigenvalues i) (g.eigenvalues j))
        (sq_nonneg (overlap h g i j))
  simp only [add_mul, Finset.sum_add_distrib] at hh
  rw [rows h g (fun i => |h.eigenvalues i| ^ p), cols h g (fun j => |g.eigenvalues j| ^ p)] at hh
  have h1 : mass g p + matIP (A-B) (spectral g (slope p ∘ g.eigenvalues)) +
      p*(p-1)/4 * W p h g ≤ mass h p := by
    refine le_trans (le_of_eq ?_) hh
    rw [← rot_ip h g]
    unfold matIP W mass
    simp only [rot_diff, rot_right, Function.comp_apply, Finset.mul_sum]
    congr 1
    · congr 1
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  linarith [mul_le_mul_of_nonneg_left (weighted_dual hp hp2 h g k hx hy hz)
    (show 0 ≤ p*(p-1) by positivity)]

lemma dilation_ip (X Z : Matrix (Fin m) (Fin b) ℝ) :
    matIP (matDilate X) (matDilate Z) = 2 * matIP X Z := by
  unfold matIP matDilate
  rw [← Equiv.sum_comp finSumFinEquiv]
  simp_rw [← Equiv.sum_comp finSumFinEquiv
    (fun j => (Matrix.reindexAlgEquiv ℝ ℝ finSumFinEquiv (Matrix.fromBlocks 0 X Xᵀ 0)) _ j *
      (Matrix.reindexAlgEquiv ℝ ℝ finSumFinEquiv (Matrix.fromBlocks 0 Z Zᵀ 0)) _ j)]
  simp only [Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Fintype.sum_sum_type]
  simp
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin b)))]
  ring

lemma dilation_le (hp : 0 < p) {X : Matrix (Fin m) (Fin b) ℝ} (hx : schattenNorm p X ≤ 1) :
    mass (matDilate_isHermitian X) p ≤ 2 := by
  unfold mass
  rw [dilation_mass hp]
  exact mul_le_of_le_one_right (by norm_num)
    (Real.rpow_le_one (schattenNorm_nonneg _ _) hx hp.le)

set_option maxHeartbeats 800000 in
theorem schatten_ball_midpoint (hp : 1 < p) (hp2 : p ≤ 2)
    (X Y : Matrix (Fin m) (Fin b) ℝ) (hx : schattenNorm p X ≤ 1) (hy : schattenNorm p Y ≤ 1) :
    schattenNorm p ((1/2 : ℝ) • (X+Y)) ^ p ≤
      (schattenNorm p X ^ p + schattenNorm p Y ^ p) / 2 -
        p * (p-1) / 32 * schattenNorm p (X-Y) ^ 2 := by
  have hp0 : 0 < p := by linarith
  let M := (1/2 : ℝ) • (X+Y)
  have hm : schattenNorm p M ≤ 1 := by
    unfold M
    rw [schattenNorm_smul hp0, abs_of_pos (by norm_num : (0 : ℝ) < 1/2)]
    linarith [schattenNorm_add_le hp.le X Y]
  obtain ⟨Z,hz,he⟩ := exists_schatten_dual_achiever hp (X-Y) (by norm_num : (0 : ℝ) ≤ 1)
  have h₁ := matrix_tangent hp hp2 _ _ _ (dilation_le hp0 hx) (dilation_le hp0 hm)
    (dilation_le (dualExp_pos hp) hz)
  have h₂ := matrix_tangent hp hp2 _ _ _ (dilation_le hp0 hy) (dilation_le hp0 hm)
    (dilation_le (dualExp_pos hp) hz)
  have opp : matDilate Y - matDilate M = -(matDilate X - matDilate M) := by
    rw [neg_sub, ← matDilate_sub, ← matDilate_sub]
    congr 1
    unfold M
    module
  have neg (T : Sq (m+b)) : matIP (matDilate Y - matDilate M) T =
      - matIP (matDilate X - matDilate M) T := by
    rw [opp]; simp only [matIP, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]
  have hi : matIP (matDilate X - matDilate M) (matDilate Z) = schattenNorm p (X-Y) := by
    rw [← matDilate_sub, dilation_ip]
    have e : X-M + (X-M) = X-Y := by unfold M; module
    rw [two_mul, ← matIP_add_left, e, he, mul_one]
  rw [neg, neg, neg_sq] at h₂
  simp only [hi, mass, dilation_mass hp0] at h₁ h₂
  linarith

def matrixCost (m n : ℕ) (p r : ℝ) :=
  Real.sqrt 32 * (m : ℝ) ^ (1 / p - 1 / r) / Real.sqrt (n * r * (r-1))

set_option maxHeartbeats 1000000 in
theorem schatten_small_upper {Z : Type*} [MeasurableSpace Z] [DecidableEq Z]
    {n : ℕ} {r ε : ℝ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hp : 1 ≤ p) (hpr : p ≤ r)
    (hr : 1 < r) (hr2 : r ≤ 2) (he : 0 < ε) {loss : Z → (Fin (m*b) → ℝ) → ℝ}
    (ha : Admissible (ball (rectangular m b) (p := p) (Or.inr hp)) loss) :
    Guarantee (ball (rectangular m b) (p := p) (Or.inr hp)) n ε (matrixCost m n p r) loss := by
  let B := ball (rectangular m b) (p := p) (Or.inr hp)
  let A := (m : ℝ) ^ (1 / p - 1 / r)
  let N := matrixCost m n p r
  have hp0 : 0 < p := by linarith
  have hr0 : 0 < r := by linarith
  have hn0 : (0 : ℝ) < n := by positivity
  have hA : 0 < A := by unfold A; positivity
  have hN : 0 < N := by unfold N matrixCost; positivity
  have hρ : ∀ x, B.ρ x = schattenNorm p (vecToMat x) :=
    fun x => finite_gauge hp0 (singularVal (vecToMat x))
  have hnorm : ∀ x ∈ B.K, schattenNorm r (vecToMat x) ≤ 1 := by
    intro x hx
    apply (schattenNorm_le_of_le hp0 hpr _).trans
    rw [← hρ]
    exact hx
  let R := fun x : Fin (m*b) → ℝ => N * schattenNorm r (vecToMat x) ^ r
  have hcont : Continuous R :=
    continuous_const.mul (((continuous_schattenNorm hr.le).comp continuous_vecToMat).rpow_const
      (fun _ => Or.inr hr0.le))
  refine capped hn he ha (by norm_num : (1 : ℝ) < 2) (r := R)
    ⟨hN, hcont, ⟨B.convex, ?_⟩, ?_, ?_⟩
  · intro x _ y _ a c h1 h2 h3
    have hcv := (convexOn_rpow hr.le).2 (schattenNorm_nonneg r (vecToMat x))
      (schattenNorm_nonneg r (vecToMat y)) h1 h2 h3
    simp only [smul_eq_mul] at hcv
    have htri : schattenNorm r (vecToMat (a • x + c • y)) ≤
        a * schattenNorm r (vecToMat x) + c * schattenNorm r (vecToMat y) := by
      rw [vecToMat_add, vecToMat_smul, vecToMat_smul]
      exact (schattenNorm_add_le hr.le _ _).trans (by rw [schattenNorm_smul hr0,
        schattenNorm_smul hr0, abs_of_nonneg h1, abs_of_nonneg h2])
    have hh := mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow (schattenNorm_nonneg _ _) htri hr0.le).trans hcv) hN.le
    simp only [R, smul_eq_mul]
    linarith
  · intro x hx
    refine ⟨mul_nonneg hN.le (Real.rpow_nonneg (schattenNorm_nonneg _ _) _),
      mul_le_of_le_one_right hN.le ?_⟩
    exact Real.rpow_le_one (schattenNorm_nonneg _ _) (hnorm x hx) hr0.le
  · intro x hx y hy
    have hs : N^2 * (n * r * (r-1)) = 32 * A^2 := by
      change (Real.sqrt 32 * A / Real.sqrt (n * r * (r-1)))^2 * _ = _
      rw [div_pow, Real.sq_sqrt (by positivity), div_mul_cancel₀ _ (by positivity),
        mul_pow, Real.sq_sqrt (by norm_num)]
    have heq : 1 / (n * N) * A^2 = N * (r * (r-1) / 32) := by
      field_simp
      linarith
    have hdist := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (schattenNorm_nonneg p (vecToMat (x-y)))
        (schattenNorm_le_dim_rpow_mul hp0 hpr _) 2) (show 0 ≤ 1 / (n * N) by positivity)
    rw [mul_pow, ← mul_assoc, heq, vecToMat_sub] at hdist
    change R _ ≤ (R x + R y) / 2 - 1 / (n * N ^ ((2 : ℝ)-1)) * B.ρ (x-y) ^ (2 : ℝ)
    rw [hρ, Real.rpow_two, show (2 : ℝ)-1 = 1 by norm_num, Real.rpow_one, vecToMat_sub]
    unfold R
    rw [vecToMat_smul, vecToMat_add]
    linarith [mul_le_mul_of_nonneg_left
      (schatten_ball_midpoint hr hr2 _ _ (hnorm x hx) (hnorm y hy)) hN.le]

end SmallPower

namespace Spectral

variable {d m n : ℕ}

attribute [local instance] isModuleTopologyOfFiniteDimensional

lemma norm_topology {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : (inferInstance : TopologicalSpace E) = moduleTopology ℝ E :=
  eq_moduleTopology ℝ E

theorem privacy_lower (G : Geometry d m) {p ε : ℝ} (hp : Valid p)
    (hd : 1 ≤ d) (hn : 1 ≤ n) (he : 0 < ε)
    (M : (Fin n → Option (Fin d → ℝ)) → Measure (Fin d → ℝ))
    (hdp : ProbPureDP M HammingAdj ε)
    (hf : ∀ S, ∀ᵐ x ∂M S, gauge p (G.σ x) ≤ 1) :
    ∃ (v : Fin d → ℝ) (γ : Set.Icc (0 : ℝ) 1), gauge p (G.σ v) ≤ 1 ∧
      min 1 ((d : ℝ) / (n * ε)) / 256 ≤
        ∫ S, (∫ x, (γ : ℝ) * gauge p (G.σ (x-v)) ∂M (activeData v S)) ∂activation γ n := by
  have hb := @BorelSpace.measurable_eq (Fin d → ℝ) _ _ inferInstance
  have ht := eq_moduleTopology ℝ (Fin d → ℝ)
  let : Norm (Fin d → ℝ) := ⟨fun x => gauge p (G.σ x)⟩
  let core : NormedSpace.Core ℝ (Fin d → ℝ) := {
    norm_nonneg := fun x => gauge_nn p (G.σ x)
    norm_smul := fun a x => G.scale p hp a x
    norm_triangle := G.add p hp
    norm_eq_zero_iff := by
      intro x
      constructor
      · intro hx
        change gauge p (G.σ x) = 0 at hx
        ext i
        have h : linfNorm (G.σ x) ≤ gauge p (G.σ x) := by
          rcases hp with rfl|hp
          · simp
          rw [finite_gauge (by linarith : 0 < p)]
          exact linfNorm_le_lpNorm (by linarith) _
        exact abs_nonpos_iff.mp ((G.coord x i).trans (h.trans hx.le))
      · rintro rfl
        exact G.zero p hp }
  let na : NormedAddCommGroup (Fin d → ℝ) := NormedAddCommGroup.ofCore core
  let sa := na.toSeminormedAddCommGroup
  let ns : NormedSpace ℝ (Fin d → ℝ) := @NormedSpace.ofCore ℝ (Fin d → ℝ) _ na.toSeminormedAddCommGroup _ core
  let met := sa.toPseudoMetricSpace
  let top := met.toUniformSpace.toTopologicalSpace
  let : BorelSpace (Fin d → ℝ) := by
    constructor
    rw [hb]
    exact congrArg (fun t => @borel (Fin d → ℝ) t)
      (ht.trans (@norm_topology (Fin d → ℝ) na ns inferInstance).symm)
  have heq : Module.finrank ℝ (Fin d → ℝ) = d := by rw [Module.finrank_pi, Fintype.card_fin]
  obtain ⟨v, γ, hv, hl⟩ := norm_ball_pure_lower hn he (hd.trans heq.ge) M hdp hf
  refine ⟨v, γ, hv, ?_⟩
  rw [heq] at hl
  unfold rareRisk at hl
  simp only [dist_eq_norm] at hl
  exact hl

end Spectral

namespace SmallPower

open Real

variable {m n : ℕ} {p : ℝ}

def kappa (p : ℝ) (m : ℕ) :=
  if p = 1 then log (2*m) else min (dualExp p) (log (2*m))

lemma kappa_bounds (hp : 1 ≤ p) (hp2 : p ≤ 2) (hm : 1 ≤ m) :
    1/2 ≤ kappa p m ∧ kappa p m ≤ log (2*m) ∧ kappa p m * (1-1/p) ≤ 1 := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hl : 1/2 ≤ log (2*m) :=
    (show (1:ℝ)/2 ≤ log 2 by linarith [Real.log_two_gt_d9]).trans
      (log_le_log (by norm_num) (by linarith))
  unfold kappa
  split_ifs with h
  · subst p; simpa using hl
  have hp1 := hp.lt_of_ne (Ne.symm h)
  have hq : 2 ≤ dualExp p := (le_div_iff₀ (by linarith : 0 < p-1)).mpr (by linarith)
  refine ⟨le_min (by linarith) hl, min_le_right _ _, ?_⟩
  rw [show 1-1/p = 1/dualExp p by linarith [inv_add_inv_dualExp hp1], mul_one_div,
    div_le_one (by linarith)]
  exact min_le_left _ _

lemma tune (hp : 1 ≤ p) (hp2 : p ≤ 2) (hm : 1 ≤ m) :
    ∃ r : ℝ, p ≤ r ∧ 1 < r ∧ r ≤ 2 ∧
      (m : ℝ) ^ (1 / p - 1 / r) ≤ exp 1 ∧ 1 ≤ 2 * kappa p m * (r-1) := by
  obtain ⟨hk,_,_⟩ := kappa_bounds hp hp2 hm
  by_cases hh : 1 ≤ 2 * kappa p m * (p-1)
  · have h : 1 < p := hp.lt_of_ne (by intro h; rw [← h] at hh; norm_num at hh)
    exact ⟨p, le_rfl, h, hp2, by rw [sub_self, Real.rpow_zero]; exact Real.one_le_exp (by norm_num), hh⟩
  have heq : kappa p m = log (2*m) := by
    unfold kappa at *
    split_ifs at * with h
    · rfl
    apply min_eq_right
    by_contra! hq
    rw [min_eq_left hq.le, mul_assoc, dualExp, div_mul_cancel₀ _ (sub_ne_zero.mpr h)] at hh
    linarith
  let L := 2 * kappa p m
  have hL : 1 ≤ L := by unfold L; linarith
  have hL0 : 0 < L := by linarith
  have hp0 : 0 < p := by linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hu : p-1 ≤ 1/L := (le_div_iff₀ hL0).mpr (by unfold L; linarith)
  have hi : 1/L ≤ 1 := (div_le_one hL0).mpr hL
  refine ⟨1+1/L, by linarith, by linarith [one_div_pos.mpr hL0], by linarith, ?_, ?_⟩
  · rw [Real.rpow_def_of_pos (by positivity), exp_le_exp]
    have hl : log m ≤ L := by
      have h := log_le_log (by positivity : 0 < (m:ℝ)) (by linarith : (m:ℝ) ≤ 2*m)
      unfold L
      linarith
    have h' : 1/p - 1/(1+1/L) ≤ 1/L := by
      have h₁ := (div_le_one hp0).mpr hp
      have h₂ : 1 - 1/L ≤ 1/(1+1/L) := (le_div_iff₀ (by positivity)).mpr
        (by nlinarith [sq_nonneg (1/L)])
      linarith
    exact (mul_le_mul_of_nonneg_left h' (log_nonneg hm1)).trans
      (by rw [mul_one_div]; exact (div_le_one hL0).mpr hl)
  · change 1 ≤ L * _
    rw [add_sub_cancel_left, mul_one_div, div_self hL0.ne']

lemma tuned_cost (hp : 1 ≤ p) (hp2 : p ≤ 2) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∃ r : ℝ, p ≤ r ∧ 1 < r ∧ r ≤ 2 ∧
      cost m n p r ≤ 8 * exp 1 * √(kappa p m / n) ∧
      matrixCost m n p r ≤ 8 * exp 1 * √(kappa p m / n) := by
  obtain ⟨r,hpr,hr,hr2,hi,hu⟩ := tune hp hp2 hm
  have hk : 0 < kappa p m := by linarith [(kappa_bounds hp hp2 hm).1]
  have hn0 : (0 : ℝ) < n := by positivity
  have he : √32 ≤ 8 * √(kappa p m / n) * √(n*r*(r-1)) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by norm_num), mul_pow, mul_pow, Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity)]
    field_simp
    nlinarith [hu.trans (le_mul_of_one_le_left (by positivity) hr.le)]
  unfold cost matrixCost
  have hh := mul_le_mul hi he (Real.sqrt_nonneg _) (exp_pos _).le
  refine ⟨r,hpr,hr,hr2, ?_, ?_⟩ <;> rw [div_le_iff₀ (by positivity)]
  · have h4 : 4 ≤ √32 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith [mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg (Nat.cast_nonneg m) (1/p-1/r))]
  · linarith

end SmallPower

namespace SmallPower

open Spectral Real

variable {Z : Type*} [MeasurableSpace Z] [DecidableEq Z] {m b n : ℕ} {p ε : ℝ}

theorem vector_kappa_upper (hp : 1 ≤ p) (hp2 : p ≤ 2) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (he : 0 < ε) {loss : Z → (Fin m → ℝ) → ℝ}
    (ha : Admissible (ball (vector m) (p := p) (Or.inr hp)) loss) :
    Guarantee (ball (vector m) (p := p) (Or.inr hp)) n ε
      (8 * exp 1 * √(kappa p m / n)) loss := by
  obtain ⟨_,hpr,hr,hr2,hc,_⟩ := tuned_cost hp hp2 hm hn
  exact (vector_small_upper hm hn hp hpr hr hr2 he ha).mono hc

theorem schatten_kappa_upper (hp : 1 ≤ p) (hp2 : p ≤ 2) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (he : 0 < ε) {loss : Z → (Fin (m*b) → ℝ) → ℝ}
    (ha : Admissible (ball (rectangular m b) (p := p) (Or.inr hp)) loss) :
    Guarantee (ball (rectangular m b) (p := p) (Or.inr hp)) n ε
      (8 * exp 1 * √(kappa p m / n)) loss := by
  obtain ⟨_,hpr,hr,hr2,_,hc⟩ := tuned_cost hp hp2 hm hn
  exact (schatten_small_upper hm hn hp hpr hr hr2 he ha).mono hc

end SmallPower

namespace Signs

open Real SmallPower

variable {d n : ℕ} {p : ℝ}

theorem statistical_calibration (hd : 2 ≤ d) (hn : 1 ≤ n) (hp : 1 ≤ p) (hp2 : p ≤ 2) :
    ∃ m : ℕ, 2 ≤ m ∧ m ≤ d ∧
      exp (-2) / 16 * min 1 (√(kappa p d / n)) ≤ factor m p * (bias m n / 8) := by
  obtain ⟨hk, hkl, hkp⟩ := kappa_bounds hp hp2 (by omega : 1 ≤ d)
  let K := kappa p d
  let m := min d ⌈exp K⌉₊
  have he : 1 < exp K := Real.one_lt_exp_iff.mpr (by unfold K; linarith)
  have hc : 2 ≤ ⌈exp K⌉₊ := by
    have h : (1:ℝ) < ⌈exp K⌉₊ := he.trans_le (Nat.le_ceil _)
    exact_mod_cast h
  have hm : 2 ≤ m := le_min hd hc
  have hm2 : 2 ≤ (m : ℝ) := by exact_mod_cast hm
  have hm0 : 0 < (m : ℝ) := by positivity
  have hd0 : 0 < (d : ℝ) := by positivity
  have hlo : K ≤ 2 * log m := by
    rcases min_choice d ⌈exp K⌉₊ with h|h
    · change m = d at h
      rw [h] at hm2 ⊢
      rw [Real.log_mul (by norm_num) hd0.ne'] at hkl
      unfold K
      linarith [log_le_log (by norm_num) hm2]
    · have h' : exp K ≤ (m:ℝ) := by rw [show m = _ from h]; exact Nat.le_ceil _
      have h₁ := (Real.le_log_iff_exp_le hm0).mpr h'
      unfold K at *
      linarith
  have hhi : log m ≤ 2 * K := by
    have h₀ : (m:ℝ) ≤ ⌈exp K⌉₊ := by exact_mod_cast (min_le_right d ⌈exp K⌉₊)
    have h₁ : (m:ℝ) ≤ 2 * exp K := by linarith [Nat.ceil_lt_add_one (exp_pos K).le]
    have h₂ : log 2 ≤ K := by
      unfold K kappa
      have h₃ := log_le_log (by norm_num : (0:ℝ) < 2)
        (show (2:ℝ) ≤ 2*d by linarith [show (2:ℝ) ≤ d by exact_mod_cast hd])
      split_ifs with h
      · exact h₃
      have hq : 2 ≤ dualExp p := (le_div_iff₀ (sub_pos.mpr (hp.lt_of_ne (Ne.symm h)))).mpr
        (by linarith)
      exact le_min (by linarith [Real.log_two_lt_d9]) h₃
    have h₄ := log_le_log hm0 h₁
    rw [log_mul (by norm_num) (exp_pos _).ne', log_exp] at h₄
    linarith
  have hf : exp (-2) ≤ factor m p := by
    unfold factor
    rw [Real.rpow_def_of_pos hm0, ← Real.exp_neg, exp_le_exp]
    have h : 0 ≤ 1 - 1/p := sub_nonneg.mpr ((div_le_one (by linarith)).mpr hp)
    unfold K at hhi
    linarith [mul_le_mul_of_nonneg_right hhi h]
  have hb : min 1 (√(kappa p d / n)) / 2 ≤ bias m n := by
    apply le_min (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
    refine le_trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)) ?_
    have hn0 : (0:ℝ) < n := by positivity
    have eq : √4 = (2:ℝ) := by
      rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← eq, ← Real.sqrt_div
      (div_nonneg (by linarith : 0 ≤ kappa p d) hn0.le)]
    apply Real.sqrt_le_sqrt
    rw [eq]
    field_simp
    unfold K at hlo
    linarith
  refine ⟨m,hm,min_le_left _ _, ?_⟩
  have h := mul_le_mul hf hb (by positivity) (by unfold factor; positivity)
  linarith

end Signs

namespace Endpoint

open Real

variable {m b n : ℕ}

def sampling (m n : ℕ) := min 1 (√m / √n)

lemma near_infty (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∃ p : ℝ, 2 ≤ p ∧ (m:ℝ)^(1/p) ≤ 1 + sampling m n / 100 ∧
      sampling m n / 2 ≤ statRate p m n := by
  let t := sampling m n
  have ht : 0 < t := by unfold t sampling; positivity
  have ht1 : t ≤ 1 := min_le_left _ _
  have hn0 : (0:ℝ) < n := by positivity
  have hm0 : (0:ℝ) < m := by positivity
  let p := max 2 (log m / log (1 + t/100))
  have hp : 2 ≤ p := le_max_left _ _
  have hp0 : 0 < p := by linarith
  have ha : (m:ℝ) ^ (1 / p) ≤ 1 + t/100 := by
    rw [Real.rpow_def_of_pos hm0, ← Real.le_log_iff_exp_le (by positivity), mul_one_div, div_le_iff₀ hp0]
    have h := (div_le_iff₀ (log_pos (by linarith : 1 < 1+t/100))).mp
      (show log m / log (1+t/100) ≤ p from le_max_right _ _)
    linarith
  refine ⟨p,hp,ha,?_⟩
  have ha' : (m:ℝ) ^ (1 / p) ≤ 2 := by linarith
  have h1 : t/2 ≤ (m:ℝ) ^ ((1:ℝ)/2 - 1/p) / √n := by
    rw [Real.rpow_sub hm0, ← Real.sqrt_eq_rpow, div_right_comm]
    exact div_le_div₀ (by positivity) (min_le_right _ _) (by positivity) ha'
  refine le_min h1 ?_
  rcases le_total n m with h|h
  · rw [Real.rpow_neg hn0.le, ← one_div]
    exact div_le_div₀ (by norm_num) ht1 (by positivity) ((Real.rpow_le_rpow hn0.le
      (by exact_mod_cast h) (by positivity : 0 ≤ 1/p)).trans ha')
  · refine h1.trans ?_
    have hpow : 0 ≤ (1:ℝ)/2 - 1/p :=
      sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) hp)
    refine (div_le_div_of_nonneg_right (Real.rpow_le_rpow hm0.le
      (show (m:ℝ) ≤ n by exact_mod_cast h) hpow) (Real.sqrt_nonneg n)).trans ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hn0, show (1:ℝ)/2 - 1/p - 1/2 = -(1/p) by ring]

lemma shift {E : Type*} [MeasurableSpace E] {n : ℕ}
    (loss : E → E → ℝ) (hl : Measurable (Function.uncurry loss))
    (f : E → E) (hf : Measurable f) (M : (Fin n → E) → Measure E)
    (hM : ∀ S, IsProbabilityMeasure (M S)) (D : Measure E) [IsProbabilityMeasure D] (u : E)
    (hb : ∀ S, ∀ᵐ x ∂M S, ∀ᵐ z ∂D, |loss z (f x)| ≤ 1)
    (hu : ∀ᵐ z ∂D, |loss z u| ≤ 1)
    {t : ℝ} (ht : 0 < t) (hd : ∀ᵐ z ∂D, |loss z u - loss z (f u)| ≤ t/100)
    (hr : t/40 ≤ ∫ S, (∫ x, (∫ z, (loss z x - loss z u) ∂D) ∂(M S).map f)
        ∂(Measure.pi fun _ : Fin n => D)) :
    t/100 ≤ ∫ S, (∫ x, (∫ z, (loss z (f x) - loss z (f u)) ∂D) ∂M S)
        ∂(Measure.pi fun _ : Fin n => D) := by
  let c := ∫ z, (loss z u - loss z (f u)) ∂D
  have hme (x) : Measurable (fun z => loss z x) := hl.comp (measurable_id.prodMk measurable_const)
  have hc : Integrable (fun z => loss z u - loss z (f u)) D :=
    Integrable.of_bound ((hme u).sub (hme (f u))).aestronglyMeasurable (t/100)
      (hd.mono fun _ h => by rwa [Real.norm_eq_abs])
  have hc' : -(t/100) ≤ c := by
    simpa [c] using integral_mono_ae (integrable_const (-(t/100))) hc
      (hd.mono fun _ h => (abs_le.mp h).1)
  let g := fun x => ∫ z, (loss z x - loss z u) ∂D
  have hg : Measurable g := by
    have h : Measurable (Function.uncurry (fun x z => loss z x - loss z u)) :=
      (hl.comp measurable_swap).sub ((hme u).comp measurable_snd)
    exact h.stronglyMeasurable.integral_prod_right.measurable
  let F := fun S => ∫ x, g x ∂(M S).map f
  let P := Measure.pi fun _ : Fin n => D
  have hP : IsProbabilityMeasure P := by unfold P; infer_instance
  change t/40 ≤ ∫ S, F S ∂P at hr
  have hF : Integrable F P := by
    by_contra hno
    rw [integral_undef hno] at hr
    linarith
  have he (S) : (∫ x, (∫ z, (loss z (f x) - loss z (f u)) ∂D) ∂M S) = F S + c := by
    have hgi (x) (hx : ∀ᵐ z ∂D, |loss z (f x)| ≤ 1) :
        Integrable (fun z => loss z (f x) - loss z u) D := by
      apply Integrable.of_bound ((hme _).sub (hme _)).aestronglyMeasurable 2
      filter_upwards [hx,hu] with z h₁ h₂
      rw [Real.norm_eq_abs]
      exact (abs_sub _ _).trans (by linarith)
    have hgf : Integrable (fun x => g (f x)) (M S) := by
      apply Integrable.of_bound (hg.comp hf).aestronglyMeasurable 2
      filter_upwards [hb S] with x hx
      refine norm_integral_le_of_norm_le_const (C := 2) ?_ |>.trans ?_
      · filter_upwards [hx,hu] with z h₁ h₂
        rw [Real.norm_eq_abs]
        exact (abs_sub _ _).trans (by linarith)
      · simp
    unfold F
    rw [integral_map hf.aemeasurable hg.aestronglyMeasurable,
      ← show (∫ _x, c ∂M S) = c by simp]
    rw [← integral_add hgf (integrable_const _)]
    refine integral_congr_ae ((hb S).mono fun x hx => ?_)
    dsimp only [g, c]
    rw [← integral_add (hgi x hx) hc]
    exact integral_congr_ae (ae_of_all _ fun z => by ring)
  simp_rw [he]
  change t/100 ≤ ∫ S, (F S + c) ∂P
  rw [integral_add hF (integrable_const _), integral_const, probReal_univ, one_smul]
  linarith



theorem vector_infinity_lower (hm : 1 ≤ m) (hn : 1 ≤ n)
    (M : (Fin n → (Fin m → ℝ)) → Measure (Fin m → ℝ))
    (hM : ∀ S, IsProbabilityMeasure (M S)) (hf : ∀ S, ∀ᵐ x ∂M S, linfNorm x ≤ 1) :
    ∃ (D : Measure (Fin m → ℝ)) (_ : IsProbabilityMeasure D) (u : Fin m → ℝ) (c : ℝ),
      0 < c ∧ (∀ᵐ z ∂D, lpNorm 1 (c • z) ≤ 1) ∧ linfNorm u ≤ 1 ∧
      sampling m n / 100 ≤
        ∫ S, (∫ x, (∫ z, (linLoss (c • z) x - linLoss (c • z) u) ∂D) ∂M S)
          ∂(Measure.pi fun _ : Fin n => D) := by
  obtain ⟨p,hp,ha,hstat⟩ := near_infty hm hn
  have hp0 : 0 < p := by linarith
  have hp1 : 1 < p := by linarith
  let a := (m:ℝ) ^ (1 / p)
  let c := a⁻¹
  let f := fun x : Fin m → ℝ => c • x
  have ha1 : 1 ≤ a := Real.one_le_rpow (by exact_mod_cast hm) (by positivity)
  have ha0 : 0 < a := by linarith
  have hc : 0 < c := inv_pos.mpr ha0
  have hm' : Measurable f := by unfold f; fun_prop
  have hb (x : Fin m → ℝ) (hx : linfNorm x ≤ 1) : lpNorm p (f x) ≤ 1 := by
    have hh := Spectral.gauge_compare (p := p) (r := 0)
      (Or.inr (by linarith)) (Or.inl rfl) x
    rw [Spectral.finite_gauge hp0, Spectral.infinite_gauge, Spectral.inflation,
      div_zero, sub_zero, max_eq_left (by positivity)] at hh
    unfold f
    rw [lpNorm_smul hp0, abs_of_pos hc]
    exact (inv_mul_le_iff₀ ha0).mpr (hh.trans (mul_le_mul_of_nonneg_left hx ha0.le))
  have hs (S) : ∀ᵐ x ∂(M S).map f, lpNorm p x ≤ 1 := by
    apply (ae_map_iff hm'.aemeasurable (isClosed_le (continuous_lpNorm hp0)
      continuous_const).measurableSet).mpr
    exact (hf S).mono hb
  obtain ⟨D,hD,u,hz,hu,hr⟩ := nonprivate_lecam_sco_lower_bound hm hn hp
    (fun S => (M S).map f) (fun _ => isProbabilityMeasure_map_measurable hm') hs
  have hL (x) (hx : lpNorm p x ≤ 1) : ∀ᵐ z ∂D, |linLoss z x| ≤ 1 := by
    filter_upwards [hz] with z h
    rw [linLoss, abs_neg, vecIP_comm]
    exact (abs_vecIP_le_lpNorm_mul hp1 x z).trans ((mul_le_of_le_one_left (lpNorm_nonneg _ _) hx).trans h)
  have eq (z x) : linLoss (c • z) x = linLoss z (f x) := by
    simp only [linLoss, f, vecIP_smul_left, vecIP_smul_right]
  refine ⟨D,hD,u,c,hc,?_,(linfNorm_le_lpNorm hp0 _).trans hu,?_⟩
  · filter_upwards [hz] with z h
    have h' := lpNorm_le_dim_rpow_mul (by norm_num : (0:ℝ) < 1)
      (one_lt_dualExp hp1).le z
    rw [div_one, show 1 - 1 / dualExp p = 1 / p by linarith [inv_add_inv_dualExp hp1]] at h'
    rw [lpNorm_smul (by norm_num : (0:ℝ) < 1), abs_of_pos hc]
    exact (inv_mul_le_iff₀ ha0).mpr (h'.trans (mul_le_mul_of_nonneg_left h ha0.le))
  simp_rw [eq]
  refine shift linLoss linLoss_measurable f hm' M hM D u
    (fun S => (hf S).mono fun x hx => hL _ (hb x hx)) (hL _ hu)
    (by unfold sampling; positivity) ?_ (le_trans (by linarith) hr)
  filter_upwards [hL _ hu] with z h
  have e : linLoss z (f u) = c * linLoss z u := by
    simp only [f, linLoss, vecIP_smul_right, mul_neg]
  have hc1 : c ≤ 1 := inv_le_one_of_one_le₀ ha1
  have hca : c*a = 1 := inv_mul_cancel₀ ha0.ne'
  rw [e, ← one_sub_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hc1)]
  refine (mul_le_of_le_one_right (sub_nonneg.mpr hc1) h).trans ?_
  change a ≤ _ at ha
  nlinarith [mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hc1)]

lemma matIP_scale (c : ℝ) (Z X : Matrix (Fin m) (Fin b) ℝ) :
    matIP (c • Z) X = c * matIP Z X := by
  simp [matIP, Matrix.smul_apply, Finset.mul_sum, mul_assoc]

lemma matIP_scale' (c : ℝ) (Z X : Matrix (Fin m) (Fin b) ℝ) :
    matIP Z (c • X) = c * matIP Z X := by
  rw [matIP_comm, matIP_scale, matIP_comm]

theorem schatten_infinity_lower (hm : 1 ≤ m) (hmb : m ≤ b) (hn : 1 ≤ n)
    (M : (Fin n → (Matrix (Fin m) (Fin b) ℝ)) → Measure (Matrix (Fin m) (Fin b) ℝ))
    (hM : ∀ S, IsProbabilityMeasure (M S)) (hf : ∀ S, ∀ᵐ x ∂M S, schattenInfNorm x ≤ 1) :
    ∃ (D : Measure (Matrix (Fin m) (Fin b) ℝ)) (_ : IsProbabilityMeasure D) (u : Matrix (Fin m) (Fin b) ℝ) (c : ℝ),
      0 < c ∧ (∀ᵐ z ∂D, schattenNorm 1 (c • z) ≤ 1) ∧ schattenInfNorm u ≤ 1 ∧
      sampling m n / 100 ≤
        ∫ S, (∫ x, (∫ z, (matLinLoss (c • z) x - matLinLoss (c • z) u) ∂D) ∂M S)
          ∂(Measure.pi fun _ : Fin n => D) := by
  obtain ⟨p,hp,ha,hstat⟩ := near_infty hm hn
  have hp0 : 0 < p := by linarith
  have hp1 : 1 < p := by linarith
  let a := (m:ℝ) ^ (1 / p)
  let c := a⁻¹
  let f := fun x : Matrix (Fin m) (Fin b) ℝ => c • x
  have ha1 : 1 ≤ a := Real.one_le_rpow (by exact_mod_cast hm) (by positivity)
  have ha0 : 0 < a := by linarith
  have hc : 0 < c := inv_pos.mpr ha0
  have hm' : Measurable f := by unfold f; fun_prop
  have hb (x : Matrix (Fin m) (Fin b) ℝ) (hx : schattenInfNorm x ≤ 1) : schattenNorm p (f x) ≤ 1 := by
    have hh := Spectral.gauge_compare (p := p) (r := 0)
      (Or.inr (by linarith)) (Or.inl rfl) (singularVal x)
    rw [Spectral.finite_gauge hp0, Spectral.infinite_gauge, Spectral.inflation,
      div_zero, sub_zero, max_eq_left (by positivity)] at hh
    unfold f
    rw [schattenNorm_smul hp0, abs_of_pos hc]
    exact (inv_mul_le_iff₀ ha0).mpr (hh.trans (mul_le_mul_of_nonneg_left hx ha0.le))
  have hs (S) : ∀ᵐ x ∂(M S).map f, schattenNorm p x ≤ 1 := by
    apply (ae_map_iff hm'.aemeasurable (isClosed_le (continuous_schattenNorm hp1.le)
      continuous_const).measurableSet).mpr
    exact (hf S).mono hb
  obtain ⟨D,hD,u,hz,hu,hr⟩ := matrix_nonprivate_lecam_sco_lower_bound hm hmb hn hp
    (fun S => (M S).map f) (fun _ => isProbabilityMeasure_map_measurable hm') hs
  have hL (x) (hx : schattenNorm p x ≤ 1) : ∀ᵐ z ∂D, |matLinLoss z x| ≤ 1 := by
    filter_upwards [hz] with z h
    rw [matLinLoss, abs_neg, matIP_comm]
    exact (abs_matIP_le_schattenNorm_mul hp1 x z).trans ((mul_le_of_le_one_left (schattenNorm_nonneg _ _) hx).trans h)
  have eq (z x) : matLinLoss (c • z) x = matLinLoss z (f x) := by
    simp only [matLinLoss, f, matIP_scale, matIP_scale']
  refine ⟨D,hD,u,c,hc,?_,(schattenInfNorm_le_schattenNorm hp0 _).trans hu,?_⟩
  · filter_upwards [hz] with z h
    have h' := schattenNorm_le_dim_rpow_mul (by norm_num : (0:ℝ) < 1)
      (one_lt_dualExp hp1).le z
    rw [div_one, show 1 - 1 / dualExp p = 1 / p by linarith [inv_add_inv_dualExp hp1]] at h'
    rw [schattenNorm_smul (by norm_num : (0:ℝ) < 1), abs_of_pos hc]
    exact (inv_mul_le_iff₀ ha0).mpr (h'.trans (mul_le_mul_of_nonneg_left h ha0.le))
  simp_rw [eq]
  refine shift matLinLoss matLinLoss_measurable f hm' M hM D u
    (fun S => (hf S).mono fun x hx => hL _ (hb x hx)) (hL _ hu)
    (by unfold sampling; positivity) ?_ (le_trans (by linarith) hr)
  filter_upwards [hL _ hu] with z h
  have e : matLinLoss z (f u) = c * matLinLoss z u := by
    simp only [f, matLinLoss, matIP_scale', mul_neg]
  have hc1 : c ≤ 1 := inv_le_one_of_one_le₀ ha1
  have hca : c*a = 1 := inv_mul_cancel₀ ha0.ne'
  rw [e, ← one_sub_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hc1)]
  refine (mul_le_of_le_one_right (sub_nonneg.mpr hc1) h).trans ?_
  change a ≤ _ at ha
  nlinarith [mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hc1)]

end Endpoint

/-- The two dimension-dependent branches in the linear corollary, clipped at one. -/
def linearPrivacy (p m b E : ℝ) :=
  min 1 (min ((m * b / E^2) ^ (1 / p)) (m ^ (1 - 1 / p) * Real.sqrt b / E))

theorem vector_linear_lower {m n : ℕ} {p ε δ : ℝ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hp : 2 < p) (he : 0 < ε) (he1 : ε ≤ 1)
    (hd : 0 < δ) (hd1 : δ ≤ 1 / (400 * n))
    (M : (Fin n → (Fin m → ℝ)) → Measure (Fin m → ℝ))
    (hdp : ProbApproxDP M HammingAdj ε δ)
    (hf : ∀ S, ∀ᵐ x ∂M S, lpNorm p x ≤ 1) :
    ∃ (D : Measure (Fin m → ℝ)) (_ : IsProbabilityMeasure D) (u : Fin m → ℝ),
      (∀ᵐ z ∂D, lpNorm (dualExp p) z ≤ 1) ∧ lpNorm p u ≤ 1 ∧
      (10 : ℝ) ^ (-74 : ℤ) / 2 * min 1
        (statRate p m n + linearPrivacy p m 1 (n * ε)) ≤
        ∫ S, (∫ x, (∫ z, (linLoss z x - linLoss z u) ∂D) ∂M S)
          ∂(Measure.pi fun _ : Fin n => D) := by
  obtain ⟨D,hD,u,hz,hu,h⟩ :=
    vector_sco_dp_minimax_lower_bound hm hn hp.le he he1 hd hd1 M hdp hf
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hl := (linear_rate_comparison hp.le hm' (by norm_num : (1:ℝ) ≤ 1)
    (by positivity : 0 < (n:ℝ)*ε) (HMinus_ge_one hm' (by positivity) hd hd1)).1
  exact ⟨D,hD,u,hz,hu,(mul_le_mul_of_nonneg_left
    (min_le_min le_rfl (add_le_add le_rfl hl)) (by positivity)).trans h⟩

theorem schatten_linear_lower {m b n : ℕ} {p ε δ : ℝ}
    (hm : 1 ≤ m) (hmb : m ≤ b) (hn : 1 ≤ n) (hp : 2 < p) (he : 0 < ε) (he1 : ε ≤ 1)
    (hd : 0 < δ) (hd1 : δ ≤ 1 / (400 * n))
    (M : (Fin n → Matrix (Fin m) (Fin b) ℝ) → Measure (Matrix (Fin m) (Fin b) ℝ))
    (hdp : ProbApproxDP M HammingAdj ε δ)
    (hf : ∀ S, ∀ᵐ x ∂M S, schattenNorm p x ≤ 1) :
    ∃ (D : Measure (Matrix (Fin m) (Fin b) ℝ)) (_ : IsProbabilityMeasure D)
      (u : Matrix (Fin m) (Fin b) ℝ),
      (∀ᵐ z ∂D, schattenNorm (dualExp p) z ≤ 1) ∧ schattenNorm p u ≤ 1 ∧
      (10 : ℝ) ^ (-122 : ℤ) / 2 * min 1
        (statRate p m n + linearPrivacy p m b (n * ε)) ≤
        ∫ S, (∫ x, (∫ z, (matLinLoss z x - matLinLoss z u) ∂D) ∂M S)
          ∂(Measure.pi fun _ : Fin n => D) := by
  obtain ⟨D,hD,u,hz,hu,h⟩ :=
    matrix_sco_dp_minimax_lower_bound hm hmb hn hp.le he he1 hd hd1 M hdp hf
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hm.trans hmb
  have hl := (linear_rate_comparison hp.le hm' hb' (by positivity : 0 < (n:ℝ)*ε)
    (HMinus_ge_one (one_le_mul_of_one_le_of_one_le hm' hb') (by positivity) hd hd1)).1
  exact ⟨D,hD,u,hz,hu,(mul_le_mul_of_nonneg_left
    (min_le_min le_rfl (add_le_add le_rfl hl)) (by positivity)).trans h⟩

section SpecAuditWitnesses

def binarySimplex (i : Fin 2) (z : Bool) : ℝ :=
  if i = 0 then endpoint z else -endpoint z

theorem simplex_strict_upper_witness :
    ProbPureDP (vertexGibbs (n := 400) 1 binarySimplex) HammingAdj 1 ∧
    ∀ D : Measure Bool, IsProbabilityMeasure D → ∀ u, vertexRisk 1 binarySimplex D u 400 < 1 := by
  obtain ⟨hdp, hr⟩ := simplex_linear_upper (n := 400) (by norm_num : (0 : ℝ) < 1)
    le_rfl (by decide) binarySimplex (fun _ => measurable_of_finite _) (by
      intro i z
      unfold binarySimplex
      split <;> cases z <;> norm_num [endpoint])
  refine ⟨hdp, fun D hD u => (hr D hD u).trans_lt ((min_le_right _ _).trans_lt ?_)⟩
  push_cast
  have hh : Real.sqrt (Real.log 2 / 400) ≤ 1 / 20 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.log_two_lt_d9]⟩
  have h2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  linarith [mul_le_mul h2 hh (Real.sqrt_nonneg _) (by norm_num)]

theorem simplex_strict_lower_witness [DecidableEq (Taxicab 1)]
    (M : (Fin 400 → Option (Taxicab 1)) → Measure (Faces 1 0 → ℝ))
    (hdp : ProbPureDP M HammingAdj 1)
    (hf : ∀ S, ∀ᵐ x ∂M S, x ∈ simplex 1 0) :
    ∃ (v : Taxicab 1) (γ : Set.Icc (0 : ℝ) 1) (u : Faces 1 0 → ℝ),
      ‖v‖ ≤ 1 ∧ u ∈ simplex 1 0 ∧ projectedLoss v u = 0 ∧
      1 / 102400 ≤ ∫ S, (∫ x, (γ : ℝ) * projectedLoss v x ∂M (activeData v S)) ∂activation γ 400 := by
  obtain ⟨v,γ,u,hv,hu,he,hr⟩ :=
    simplex_pure_lower le_rfl (by decide) (by norm_num) M hdp hf
  exact ⟨v,γ,u,hv,hu,he,le_trans (by norm_num) hr⟩

def matrixFeature (z : Bool) : Matrix (Fin 4) (Fin 5) ℝ := diagMat (by decide) (signFeature z)
def matrixSignLoss (z : Bool) := matLinLoss (matrixFeature z)

theorem schatten_strict_upper_witness :
    let M := schattenPure (n := 400) 4 1 matrixSignLoss
    ProbPureDP M HammingAdj 1 ∧
    (∀ S, ∀ᵐ X ∂M S, schattenNorm 4 X ≤ 1) ∧
    ∀ D : Measure Bool, IsProbabilityMeasure D → ∀ U, schattenNorm 4 U ≤ 1 →
      scoRisk matrixSignLoss M D U < 1 := by
  have hme : Measurable (Function.uncurry matrixSignLoss) :=
    matLinLoss_measurable.comp (((measurable_of_finite matrixFeature).comp measurable_fst).prodMk
      measurable_snd)
  have hl : ∀ z X Y, schattenNorm 4 X ≤ 1 → schattenNorm 4 Y ≤ 1 →
      |matrixSignLoss z X - matrixSignLoss z Y| ≤ schattenNorm 4 (X-Y) := by
    intro z X Y _ _
    have hq := dualExp_pos (by norm_num : (1:ℝ) < 4)
    have hg : schattenNorm (dualExp 4) (matrixFeature z) ≤ 1 := by
      rw [matrixFeature, schattenNorm_diagMat _ hq, signFeature, lpNorm_smul hq, lpNorm_stdBasisVec hq]
      cases z <;> norm_num [endpoint]
    unfold matrixSignLoss matLinLoss
    rw [neg_sub_neg, abs_sub_comm, ← matIP_sub_right, matIP_comm]
    exact (abs_matIP_le_schattenNorm_mul (by norm_num : (1:ℝ) < 4) _ _).trans
      (mul_le_of_le_one_right (schattenNorm_nonneg _ _) hg)
  have hc : ∀ z, ConvexOn ℝ (matUnitBall 4 5 4) (matrixSignLoss z) := by
    intro z
    refine ⟨matUnitBall_convex (by norm_num), ?_⟩
    intro x _ y _ a c _ _ _
    unfold matrixSignLoss matLinLoss
    rw [matIP_comm, matIP_add_left, Endpoint.matIP_scale, Endpoint.matIP_scale,
      matIP_comm x, matIP_comm y, smul_eq_mul, smul_eq_mul]
    exact le_of_eq (by ring)
  obtain ⟨hdp,hf,hr⟩ := schatten_pure_upper (n := 400) (by decide : 1 ≤ 4) (by decide : 4 ≤ 5) (by decide)
    (by norm_num : (2:ℝ) ≤ 4) (by norm_num : (0:ℝ) < 1) matrixSignLoss hme hl hc
    (by simp [matrixSignLoss, matLinLoss, matIP])
  refine ⟨hdp,hf,fun D hD u hu => (hr D hD u hu).trans_lt ((min_le_right _ _).trans_lt ?_)⟩
  have h : (4 : ℝ) ^ ((1 : ℝ) / 2 - 1 / 4) ≤ 2 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4)
      (by norm_num : (1:ℝ)/2 - 1/4 ≤ 1/2)).trans ?_
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  unfold pureBound statRate
  push_cast
  rw [show Real.sqrt 400 = 20 by rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]; norm_num]
  linarith [min_le_left ((4:ℝ)^((1:ℝ)/2-1/4) / 20) ((400:ℝ)^(-(1/(4:ℝ))))]

theorem schatten_strict_lower_witness
    (M : (Fin 400 → Matrix (Fin 4) (Fin 5) ℝ) → Measure (Matrix (Fin 4) (Fin 5) ℝ))
    (hdp : ProbPureDP M HammingAdj 1)
    (hf : ∀ S, ∀ᵐ X ∂M S, schattenNorm 4 X ≤ 1) :
    ∃ (D : Measure (Matrix (Fin 4) (Fin 5) ℝ)) (_ : IsProbabilityMeasure D)
      (U : Matrix (Fin 4) (Fin 5) ℝ),
      (∀ᵐ Z ∂D, schattenNorm (dualExp 4) Z ≤ 1) ∧ schattenNorm 4 U ≤ 1 ∧
      0 < ∫ S, (∫ X, (∫ Z, (matLinLoss Z X - matLinLoss Z U) ∂D) ∂M S)
        ∂(Measure.pi fun _ : Fin 400 => D) := by
  obtain ⟨D,hD,U,hz,hu,hr⟩ := schatten_pure_lower (by decide : 1 ≤ 4) (by decide : 4 ≤ 5) (by decide : 1 ≤ 400)
    (by norm_num : (2:ℝ) ≤ 4) (by norm_num) le_rfl M hdp hf
  refine ⟨D,hD,U,hz,hu,lt_of_lt_of_le ?_ hr⟩
  unfold pureRate statRate
  positivity

end SpecAuditWitnesses

namespace Endpoint

variable {b n : ℕ} {p : ℝ}

lemma singleton (hp : 1 ≤ p) (x : Fin 1 → ℝ) : lpNorm p x = linfNorm x := by
  have hp0 : 0 < p := by linarith
  refine le_antisymm ?_ (linfNorm_le_lpNorm hp0 _)
  have h := Spectral.gauge_compare (p := p) (r := 0) (Or.inr hp) (Or.inl rfl) x
  simpa only [Spectral.finite_gauge hp0, Spectral.infinite_gauge, Spectral.inflation,
    Nat.cast_one, Real.one_rpow, one_mul] using h

theorem vector_singleton_lower (hp : 1 ≤ p) (hn : 1 ≤ n)
    (M : (Fin n → (Fin 1 → ℝ)) → Measure (Fin 1 → ℝ))
    (hM : ∀ S, IsProbabilityMeasure (M S)) (hf : ∀ S, ∀ᵐ x ∂M S, lpNorm p x ≤ 1) :
    ∃ (D : Measure (Fin 1 → ℝ)) (_ : IsProbabilityMeasure D) (u : Fin 1 → ℝ) (c : ℝ),
      0 < c ∧ (∀ᵐ z ∂D, lpNorm 1 (c • z) ≤ 1) ∧ lpNorm p u ≤ 1 ∧
      sampling 1 n / 100 ≤
        ∫ S, (∫ x, (∫ z, (linLoss (c • z) x - linLoss (c • z) u) ∂D) ∂M S)
          ∂(Measure.pi fun _ : Fin n => D) := by
  simp only [singleton hp] at hf ⊢
  exact vector_infinity_lower le_rfl hn M hM hf

theorem schatten_singleton_lower (hp : 1 ≤ p) (hb : 1 ≤ b) (hn : 1 ≤ n)
    (M : (Fin n → (Matrix (Fin 1) (Fin b) ℝ)) → Measure (Matrix (Fin 1) (Fin b) ℝ))
    (hM : ∀ S, IsProbabilityMeasure (M S)) (hf : ∀ S, ∀ᵐ x ∂M S, schattenNorm p x ≤ 1) :
    ∃ (D : Measure (Matrix (Fin 1) (Fin b) ℝ)) (_ : IsProbabilityMeasure D)
      (u : Matrix (Fin 1) (Fin b) ℝ) (c : ℝ),
      0 < c ∧ (∀ᵐ z ∂D, schattenNorm 1 (c • z) ≤ 1) ∧ schattenNorm p u ≤ 1 ∧
      sampling 1 n / 100 ≤
        ∫ S, (∫ x, (∫ z, (matLinLoss (c • z) x - matLinLoss (c • z) u) ∂D) ∂M S)
          ∂(Measure.pi fun _ : Fin n => D) := by
  have he (x : Matrix (Fin 1) (Fin b) ℝ) : schattenNorm p x = schattenInfNorm x :=
    singleton hp _
  simp only [he] at hf ⊢
  exact schatten_infinity_lower le_rfl hb hn M hM hf

end Endpoint

namespace Threshold

variable {m b : ℕ} {t q : ℝ}

def soft (t x : ℝ) := if 0 ≤ x then max 0 (x-t) else -max 0 (-x-t)

lemma soft_error (a e : ℝ) (he : |e| ≤ t/2) :
    |soft t (a+e) - a| ≤ 2*t ∧ |soft t (a+e) - a| ≤ |a| := by
  obtain ⟨hl,hu⟩ := abs_le.mp he
  unfold soft
  split_ifs <;> rcases le_total 0 a with ha|ha <;>
    simp only [abs_le, max_def] <;> split_ifs <;>
      constructor <;> constructor <;> linarith [le_abs_self a, neg_le_abs a]

lemma interpolate (hq : 1 < q) (x : Fin m → ℝ) (hx : linfNorm x ≤ 2*t) :
    lpNorm q x ^ q ≤ (2*t) ^ (q-1) * lpNorm 1 x := by
  rw [lpNorm_rpow (by linarith : 0 < q), lpNorm_one_eq, lpNormPow, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases he : x i = 0
  · simp [he, Real.zero_rpow (by linarith : q ≠ 0)]
  have heq : |x i|^(q-1) * |x i| = |x i|^q := by
    rw [← Real.rpow_add_one (abs_ne_zero.mpr he), sub_add_cancel]
  rw [← heq]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (abs_nonneg _) ((abs_le_linfNorm _ _).trans hx) (by linarith))
    (abs_nonneg _)

theorem vector_soft_threshold (hq : 1 < q) (A E : Fin m → ℝ) (he : linfNorm E ≤ t/2) :
    lpNorm q ((fun i => soft t (A i + E i)) - A) ^ q ≤
      4 * (2*t) ^ (q-1) * lpNorm 1 A := by
  have ht : 0 ≤ t := by linarith [linfNorm_nonneg E]
  have h i := soft_error (A i) (E i) ((abs_le_linfNorm E i).trans he)
  refine (interpolate hq _ ((linfNorm_le_iff _).mpr ⟨by positivity, fun i => (h i).1⟩)).trans ?_
  rw [lpNorm_one_eq, lpNorm_one_eq, mul_comm 4, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (Finset.sum_le_sum fun i _ => (h i).2).trans
    (le_mul_of_one_le_left (by positivity) (by norm_num))

/-- The soft threshold is the residual of clipping singular values. -/
def shrink (t : ℝ) (G : Matrix (Fin m) (Fin b) ℝ) := G - spectralClip t G

/-- The normal-cone pairing, extracted from the projection argument for
`HG08.frobNormSq_spectralClip_sub_le`. -/
lemma pairing (ht : 0 ≤ t) (G : Matrix (Fin m) (Fin b) ℝ) :
    matIP (shrink t G) (spectralClip t G) = t * schattenNorm 1 (shrink t G) := by
  let C := spectralClip t G
  let U := gramEigenvectorMat G
  have hUtU : Uᵀ * U = 1 := transpose_mul_gramEigenvectorMat G
  have hUUt : U * Uᵀ = 1 := gramEigenvectorMat_mul_transpose G
  have hG_sd : G * Gᵀ = U * Matrix.diagonal (gramMatrix_isHermitian G).eigenvalues * Uᵀ :=
    gramMatrix_spectral_decomp G
  let w : Fin m → ℝ := fun i => if singularVal G i ≤ t then 1 else t / singularVal G i
  let β : Fin m → ℝ := fun i => 1 - w i
  have hdiff_eq : G - C = (U * Matrix.diagonal β * Uᵀ) * G := by
    change G - (U * Matrix.diagonal w * Uᵀ) * G = _
    calc G - U * Matrix.diagonal w * Uᵀ * G
        = (U * Matrix.diagonal (fun _ => (1 : ℝ)) * Uᵀ - U * Matrix.diagonal w * Uᵀ) * G := by
            rw [Matrix.diagonal_one, Matrix.mul_one, hUUt, Matrix.sub_mul, Matrix.one_mul]
      _ = U * (Matrix.diagonal (fun _ => (1 : ℝ)) - Matrix.diagonal w) * Uᵀ * G := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = U * Matrix.diagonal β * Uᵀ * G := by
            congr 3; ext i j; simp [Matrix.diagonal, β]; split_ifs <;> ring
  have hsym_w : (U * Matrix.diagonal w * Uᵀ)ᵀ = U * Matrix.diagonal w * Uᵀ := by
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  have hip_C : matIP (G - C) C = t * schattenNorm 1 (G - C) := by
    have htr : matIP (G - C) C = ((G - C) * Cᵀ).trace := by
      unfold matIP Matrix.trace Matrix.diag
      refine Finset.sum_congr rfl fun r _ => by simp [Matrix.mul_apply, Matrix.transpose_apply]
    conv_lhs => rw [htr, hdiff_eq]
    have hC_eq : C = U * Matrix.diagonal w * Uᵀ * G := rfl
    conv_lhs => rw [hC_eq, Matrix.transpose_mul, hsym_w]
    have hprod : (U * Matrix.diagonal β * Uᵀ * G) * (Gᵀ * (U * Matrix.diagonal w * Uᵀ)) =
        U * Matrix.diagonal (fun i => t * max 0 (singularVal G i - t)) * Uᵀ := by
      calc (U * Matrix.diagonal β * Uᵀ * G) * (Gᵀ * (U * Matrix.diagonal w * Uᵀ))
          = U * Matrix.diagonal β * Uᵀ * (G * Gᵀ) * U * Matrix.diagonal w * Uᵀ := by simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal β * (Uᵀ * U) * Matrix.diagonal (gramMatrix_isHermitian G).eigenvalues *
              (Uᵀ * U) * Matrix.diagonal w) * Uᵀ := by rw [hG_sd]; simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal β * Matrix.diagonal (gramMatrix_isHermitian G).eigenvalues * Matrix.diagonal w) * Uᵀ := by
              rw [hUtU, Matrix.mul_one, Matrix.mul_one]
        _ = U * Matrix.diagonal (fun i => t * max 0 (singularVal G i - t)) * Uᵀ := by
              congr 2; rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
              congr 1; funext i
              rw [(singularVal_sq G i).symm]; dsimp only [β, w]
              by_cases hle : singularVal G i ≤ t
              · simp only [hle, ↓reduceIte, sub_self, zero_mul, max_eq_left (by linarith : singularVal G i - t ≤ 0), mul_zero]
              · simp only [hle, ↓reduceIte, max_eq_right (by linarith : 0 ≤ singularVal G i - t)]
                have hσpos : 0 < singularVal G i := lt_of_le_of_lt ht (lt_of_not_ge hle)
                field_simp [hσpos.ne']
    rw [hprod, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUtU, Matrix.one_mul,
        Matrix.trace_diagonal, ← Finset.mul_sum, schattenNorm_one_sub_spectralClip_eq ht G]
  exact hip_C

theorem schatten_soft_threshold (hq : 1 < q) (A E : Matrix (Fin m) (Fin b) ℝ)
    (he : schattenInfNorm E ≤ t/2) :
    schattenNorm q (shrink t (A+E) - A) ^ q ≤ 4 * (2*t) ^ (q-1) * schattenNorm 1 A := by
  have ht : 0 ≤ t := by linarith [schattenInfNorm_nonneg E]
  let C := spectralClip t (A+E)
  let B := shrink t (A+E)
  have hc : schattenInfNorm C ≤ t :=
    schattenInfNorm_le_of_gram_conj (transpose_mul_gramEigenvectorMat (A+E))
      (fun i => le_min ht (singularVal_nonneg _ i)) (gramMatrix_spectralClip ht (A+E))
      ht (fun i => min_le_left _ _)
  have hd : B-A = E-C := by unfold B shrink C; abel
  have hop : schattenInfNorm (B-A) ≤ 2*t := by
    rw [hd, sub_eq_add_neg, ← neg_one_smul ℝ C]
    refine (schattenInfNorm_add_le _ _).trans ?_
    rw [schattenInfNorm_smul, abs_neg, abs_one, one_mul]
    linarith
  refine (interpolate hq (singularVal (B-A)) hop).trans ?_
  change (2*t)^(q-1) * schattenNorm 1 (B-A) ≤ _
  rcases ht.eq_or_lt with h|h
  · subst t
    simp [Real.zero_rpow (by linarith : q-1 ≠ 0)]
  have ht1 : schattenNorm 1 (B-A) ≤ schattenNorm 1 B + schattenNorm 1 A := by
    rw [sub_eq_add_neg]
    exact (schattenNorm_add_le le_rfl _ _).trans (by rw [schattenNorm_neg_mat (by norm_num)])
  have heq : matIP B C = t * schattenNorm 1 B := pairing ht _
  have h1 : matIP A C ≤ schattenNorm 1 A * t :=
    ((le_abs_self _).trans (abs_matIP_le_nuclear_mul_op A C)).trans
      (mul_le_mul_of_nonneg_left hc (schattenNorm_nonneg _ _))
  have h2 : matIP (B-A) E ≤ (schattenNorm 1 B + schattenNorm 1 A) * (t/2) :=
    ((le_abs_self _).trans (abs_matIP_le_nuclear_mul_op _ _)).trans
      (mul_le_mul ht1 he (schattenInfNorm_nonneg _) (by
        exact add_nonneg (schattenNorm_nonneg _ _) (schattenNorm_nonneg _ _)))
  have h3 : 0 ≤ matIP (B-A) (E-C) := by
    rw [← hd]
    unfold matIP
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _
  rw [matIP_sub_right, matIP_comm (B-A) C, matIP_sub_right, matIP_comm C B, matIP_comm C A] at h3
  have h4 : schattenNorm 1 B ≤ 3 * schattenNorm 1 A :=
    le_of_mul_le_mul_left (by linarith) h
  rw [mul_comm 4, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end Threshold

namespace Descent

open Real Spectral

variable {d m T : ℕ} {p η L : ℝ}

abbrev Vec (d : ℕ) := Fin d → ℝ
abbrev Form (d : ℕ) := Vec d →ₗ[ℝ] ℝ

def radius (G : Geometry d m) (p : ℝ) (x : Vec d) := gauge p (G.σ x)
def potential (G : Geometry d m) (p : ℝ) (x : Vec d) := radius G p x ^ p / p

/-- A constrained mirror step from an arbitrary linear objective. The new
supporting form is obtained by rescaling the input form into the dual ball. -/
lemma maximize (G : Geometry d m) (hp : 2 ≤ p) (w : Form d) :
    ∃ (x : Vec d) (a : Form d), radius G p x ≤ 1 ∧
      (∀ y, potential G p x + (a y - a x) ≤ potential G p y) ∧
      ∀ y, radius G p y ≤ 1 → w y - w x ≤ a y - a x := by
  let ρ := radius G p
  have hp0 : 0 < p := by linarith
  have hv : Valid p := Or.inr (by linarith)
  let B := ball G hv
  obtain ⟨v,hv1,hmax⟩ := B.compact.exists_isMaxOn ⟨0,B.zero⟩
    w.continuous_of_finiteDimensional.continuousOn
  have hn : ∀ y, 0 ≤ ρ y := fun _ => gauge_nn _ _
  have hom (c : ℝ) (y) : ρ (c • y) = |c| * ρ y := G.scale p hv c y
  let M := w v
  have hM : 0 ≤ M := by simpa [M] using (show w 0 ≤ w v from hmax B.zero)
  have hc (y) : w y ≤ M * ρ y := by
    rcases (hn y).eq_or_lt with h|h
    · have hy : y = 0 := by
        ext i
        have h1 := linfNorm_le_lpNorm hp0 (G.σ y)
        rw [← finite_gauge hp0] at h1
        exact abs_nonpos_iff.mp ((G.coord y i).trans (h1.trans h.ge))
      rw [hy, map_zero]
      exact mul_nonneg hM (hn _)
    · have hi : ρ ((ρ y)⁻¹ • y) ≤ 1 := by rw [hom,abs_of_pos (by positivity),inv_mul_cancel₀ h.ne']
      have h' : w ((ρ y)⁻¹ • y) ≤ M := hmax hi
      rwa [map_smul, smul_eq_mul, inv_mul_le_iff₀ h, mul_comm (ρ y)] at h'
  let r := min 1 M
  let s := r ^ (1 / (p-1))
  have hr : 0 ≤ r := le_min (by norm_num) hM
  have hs : 0 ≤ s := Real.rpow_nonneg hr _
  have hp1 : 0 < p-1 := by linarith
  have hs1 : s ≤ 1 := Real.rpow_le_one hr (min_le_left _ _) (by positivity)
  have hsr : s ^ (p-1) = r := by
    unfold s
    rw [← Real.rpow_mul hr, one_div_mul_cancel (by linarith : p-1 ≠ 0), Real.rpow_one]
  let a : Form d := (max 1 M)⁻¹ • w
  have hd : 0 < max 1 M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hae : (max 1 M)⁻¹ * M = r := by
    rcases le_total M 1 with h|h
    · simp [max_eq_left h,r,min_eq_right h]
    · rw [max_eq_right h,inv_mul_cancel₀ (by linarith : M ≠ 0),show r = 1 from min_eq_left h]
  let x := s • v
  have hx : ρ x ≤ s := by
    unfold x
    rw [hom, abs_of_nonneg hs]
    exact mul_le_of_le_one_right hs hv1
  have hax : a x = r*s := by
    change (max 1 M)⁻¹ * w (s • v) = _
    rw [map_smul, smul_eq_mul, ← hae]
    unfold M; ring
  refine ⟨x,a,hx.trans hs1,?_,?_⟩
  · intro y
    have hay : a y ≤ r * ρ y := by
      change (max 1 M)⁻¹ * w y ≤ _
      exact (mul_le_mul_of_nonneg_left (hc y) (inv_nonneg.mpr hd.le)).trans
        (by rw [← mul_assoc,hae])
    have h := SmallPower.below_tangent (by linarith : 1 < p) (ρ y) s
    rw [SmallPower.slope, ite_eq_left hs, abs_of_nonneg (hn y), abs_of_nonneg hs,hsr] at h
    change ρ x ^ p / p + (a y - a x) ≤ ρ y ^ p / p
    rw [hax]
    field_simp
    linarith [Real.rpow_le_rpow (hn x) hx hp0.le, mul_le_mul_of_nonneg_left hay hp0.le]
  · intro y hy
    rcases le_total M 1 with h|h
    · simp [a,max_eq_left h]
    · have hxs : x = v := by
        simp [x,s,r,min_eq_left h]
      rw [hxs]
      change w y - w v ≤ (max 1 M)⁻¹ * w y - (max 1 M)⁻¹ * w v
      rw [← mul_sub]
      have h1 : (max 1 M)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_max_left _ _)
      have h2 : w y ≤ w v := hmax hy
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]

/- The state sequence is fixed before the comparator. Each iterate solves
the constrained Bregman subproblem and the regret bound holds simultaneously
for every feasible comparator. Both concrete geometries support this update. -/
set_option maxHeartbeats 800000 in
theorem constrained_mirror_regret (G : Geometry d m) (hp : 2 ≤ p)
    (hη : 0 ≤ η) (hL : 0 ≤ L) (g : ℕ → Form d)
    (hg : ∀ t < T, ∀ x, |g t x| ≤ L * radius G p x) :
    ∃ (x : ℕ → Vec d) (a : ℕ → Form d),
      x 0 = 0 ∧ (∀ t, radius G p (x t) ≤ 1) ∧
      (∀ t, ∀ y, potential G p (x t) + (a t y - a t (x t)) ≤ potential G p y) ∧
      (∀ t, IsMinOn (fun y => η * g t y + divergence (potential G p) (a t) y (x t))
        {y | radius G p y ≤ 1} (x (t+1))) ∧
      ∀ u, radius G p u ≤ 1 →
        η * ∑ t ∈ Finset.range T, (g t (x t) - g t u) ≤
          1 / p + T * (2 * ((η * L) ^ (dualExp p) / dualExp p)) := by
  have hp0 : 0 < p := by linarith
  have hv : Valid p := Or.inr (by linarith)
  have hz : radius G p 0 = 0 := G.zero p hv
  have hz' : potential G p 0 = 0 := by simp [potential, hz, Real.zero_rpow hp0.ne']
  have nn (x) : 0 ≤ radius G p x := gauge_nn _ _
  choose X A ha using maximize G hp
  let w := fun t (s : Vec d × Form d) => s.2 - η • g t
  let s : ℕ → Vec d × Form d := Nat.rec (0,0) (fun t z => (X (w t z), A (w t z)))
  let x := fun t => (s t).1
  let a := fun t => (s t).2
  have hf : ∀ t, radius G p (x t) ≤ 1 := by
    rintro (_|t)
    · exact hz.le.trans zero_le_one
    · exact (ha (w t (s t))).1
  have hs : ∀ t y, potential G p (x t) + (a t y - a t (x t)) ≤ potential G p y := by
    rintro (_|t) y
    · change potential G p 0 + ((0 : Form d) y - (0 : Form d) 0) ≤ _
      simp only [hz', LinearMap.zero_apply, sub_zero, add_zero]
      exact div_nonneg (Real.rpow_nonneg (nn y) _) hp0.le
    · exact (ha (w t (s t))).2.1 y
  have opt (t) (y) (hy : radius G p y ≤ 1) :
      η * (g t (x (t+1)) - g t y) ≤
        (a (t+1) y - a (t+1) (x (t+1))) - (a t y - a t (x (t+1))) := by
    have h := (ha (w t (s t))).2.2 y hy
    change (a t - η • g t) y - (a t - η • g t) (x (t+1)) ≤
      a (t+1) y - a (t+1) (x (t+1)) at h
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at h
    linarith
  refine ⟨x,a,rfl,hf,hs,?_,?_⟩
  · intro t y hy
    change η * g t (x (t+1)) + divergence _ _ _ _ ≤ η * g t y + divergence _ _ _ _
    unfold divergence
    linarith [opt t y hy, hs (t+1) y]
  intro u hu
  have hm : PowerMidpoint p (radius G p) (potential G p) := by
    intro x y
    have hh := G.power p hp x y
    change radius G p _ ^ p ≤ (radius G p x ^ p + radius G p y ^ p) / 2 -
      (1/ (2:ℝ)^p) * radius G p (x-y) ^ p at hh
    unfold potential
    rw [Real.div_rpow (nn _) (by norm_num)]
    convert div_le_div_of_nonneg_right hh hp0.le using 1
    ring
  have h := mirror_regret (T := T) hp hη hL hm nn x (fun t => ⇑(a t)) (fun t => ⇑(g t))
    u (fun t y => by
      have hh := hs t ((1/2:ℝ) • (y + x t))
      rw [map_smul,map_add,smul_eq_mul] at hh
      linarith) (fun t ht => by
        have hh := (neg_le_abs _).trans (hg t ht (x (t+1) - x t))
        rw [map_sub] at hh
        linarith) (fun t _ => opt t u hu)
  refine h.trans (add_le_add_left ?_ _)
  change potential G p u - potential G p 0 - ((0 : Form d) u - (0 : Form d) 0) ≤ _
  simp only [hz', LinearMap.zero_apply, sub_zero]
  exact div_le_div_of_nonneg_right (Real.rpow_le_one (nn u) hu hp0.le) hp0.le



/-- Privacy of the whole constrained trajectory, and regret against every
fixed comparator for the privatized gradient sequence. -/
theorem private_trajectory {Z : Type*} [DecidableEq Z] {k : ℕ} [NeZero k]
    (G : Geometry d m) (hp : 2 ≤ p) {ε : ℝ} (he : 0 ≤ ε)
    (s : Z → Fin k → ℝ) (hb : ∀ z i, |s z i| ≤ 1) (hη : 0 ≤ η) (hL : 0 ≤ L)
    (g : Fin k → Form d) (hg : ∀ i x, |g i x| ≤ L * radius G p x) :
    ∃ (x : (Fin T → Fin k) → ℕ → Vec d) (a : (Fin T → Fin k) → ℕ → Form d),
      ProbPureDP (fun S => (PrivateMirror.transcript (n := T) ε s S).map x) HammingAdj ε ∧
      ∀ I, x I 0 = 0 ∧ (∀ t, radius G p (x I t) ≤ 1) ∧
        (∀ t, ∀ y, potential G p (x I t) + (a I t y - a I t (x I t)) ≤ potential G p y) ∧
        (∀ t (ht : t < T), IsMinOn
          (fun y => η * g (I ⟨t,ht⟩) y + divergence (potential G p) (a I t) y (x I t))
          {y | radius G p y ≤ 1} (x I (t+1))) ∧
        ∀ u, radius G p u ≤ 1 →
          η * ∑ i : Fin T, (g (I i) (x I i) - g (I i) u) ≤
            1 / p + T * (2 * ((η * L) ^ (dualExp p) / dualExp p)) := by
  let f (I : Fin T → Fin k) (t : ℕ) := if ht : t < T then g (I ⟨t,ht⟩) else 0
  have hf (I) : ∀ t < T, ∀ y, |f I t y| ≤ L * radius G p y := by
    intro t ht y
    simpa [f, ht] using hg (I ⟨t,ht⟩) y
  choose x a hx using fun I => constrained_mirror_regret G hp hη hL (f I) (hf I)
  have h := PrivateMirror.transcript_private (n := T) he s hb
  have hmx : Measurable x := measurable_of_finite _
  refine ⟨x,a,⟨fun S => ?_,he,h.2.2.postprocess_map hmx⟩,fun I => ?_⟩
  · have := h.1 S
    exact isProbabilityMeasure_map_measurable hmx
  · obtain ⟨h0,h1,h2,h3,h4⟩ := hx I
    refine ⟨h0,h1,h2,fun t ht => ?_,fun u hu => ?_⟩
    · simpa only [f,dite_eq_left ht] using h3 t
    · have h' := h4 u hu
      rw [← Fin.sum_univ_eq_sum_range] at h'
      simpa only [f, Fin.isLt, ↓reduceDIte, Fin.eta] using h'

end Descent

namespace Minimax

open Spectral SmallPower Signs Endpoint Real

variable {m b n d : ℕ} {p ε : ℝ}

def privacyRisk (G : Geometry d m) (p : ℝ)
    (M : (Fin n → Option (Fin d → ℝ)) → Measure (Fin d → ℝ))
    (v : Fin d → ℝ) (γ : Set.Icc (0 : ℝ) 1) :=
  ∫ S, (∫ x, (γ : ℝ) * gauge p (G.σ (x-v)) ∂M (activeData v S)) ∂activation γ n

/-- Two concrete loss families are allowed distinct algorithms. The
adversary selects the harder family after both algorithms are fixed. -/
lemma combine {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : min 1 a / 256 ≤ x) (hy : min 1 b / 256 ≤ y) :
    min 1 (a+b) / 512 ≤ max x y := by
  have hh : min 1 (a+b) ≤ min 1 a + min 1 b := by
    rcases le_total 1 a with h|h
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans (le_add_of_nonneg_right (le_min zero_le_one hb))
    rw [min_eq_right h]
    rcases le_total 1 b with h'|h'
    · rw [min_eq_left h']
      exact (min_le_left _ _).trans (le_add_of_nonneg_left ha)
    rw [min_eq_right h']
    exact min_le_right _ _
  linarith [le_max_left x y, le_max_right x y]

lemma signs_constant {x : ℝ} (hx : 0 ≤ x) : x / 256 ≤ exp (-2) / 16 * x := by
  have h : exp 2 ≤ 16 := by
    rw [show (2:ℝ) = 1+1 by norm_num, exp_add]
    nlinarith [exp_one_lt_d9, exp_pos 1]
  have h' : (1:ℝ)/16 ≤ exp (-2) := by
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (exp_pos _) h
  linarith [mul_le_mul_of_nonneg_right h' hx]


theorem vector_small_lower (hm : 2 ≤ m) (hn : 1 ≤ n)
    (hp : 1 ≤ p) (hp2 : p ≤ 2) (he : 0 < ε) :
    ∃ (k : ℕ) (e : Fin k ↪ Fin m), 2 ≤ k ∧
    ∀ (M : (Fin n → Option (Fin m → ℝ)) → Measure (Fin m → ℝ))
      (N : (Fin n → Row k) → Measure (Fin m → ℝ)),
    ProbPureDP M HammingAdj ε →
    (∀ S, ∀ᵐ x ∂M S, gauge p ((vector m).σ x) ≤ 1) →
    (∀ S, IsProbabilityMeasure (N S)) →
    (∀ S, ∀ᵐ x ∂N S, lpNorm p x ≤ 1) →
    ∃ (v : Fin m → ℝ) (γ : Set.Icc (0 : ℝ) 1) (j : Fin k),
      gauge p ((vector m).σ v) ≤ 1 ∧
      lpNorm p (stdBasisVec m (e j)) ≤ 1 ∧
      min 1 (√(kappa p m / n) + (m : ℝ) / (n*ε)) / 512 ≤
        max (privacyRisk (vector m) p M v γ)
          (∫ S, (∫ x, (∫ z, (scaledScore p (restrictCoords e) z x -
            scaledScore p (restrictCoords e) z (stdBasisVec m (e j))) ∂pop n j) ∂N S) ∂iid n (pop n j)) := by
  obtain ⟨k,hk,hkm,hcal⟩ := statistical_calibration hm hn hp hp2
  let e : Fin k ↪ Fin m := Fin.castLEEmb hkm
  refine ⟨k,e,hk,?_⟩
  intro M N hd hf hN hF
  obtain ⟨v,γ,hv,hpriv⟩ := privacy_lower (vector m) (p := p)
    (Or.inr (by linarith)) (by omega) hn he M hd hf
  obtain ⟨j,hj,hstat⟩ := vector_statistical_lower hk hn hp hp2 e N hN hF
  refine ⟨v,γ,j,hv,hj,?_⟩
  rw [max_comm]
  exact combine (Real.sqrt_nonneg _) (by positivity)
    ((signs_constant (le_min zero_le_one (Real.sqrt_nonneg _))).trans (hcal.trans hstat)) hpriv

theorem schatten_small_lower (hm : 2 ≤ m) (hmb : m ≤ b) (hn : 1 ≤ n)
    (hp : 1 ≤ p) (hp2 : p ≤ 2) (he : 0 < ε) :
    ∃ (k : ℕ) (e : Fin k ↪ Fin m), 2 ≤ k ∧
    ∀ (M : (Fin n → Option (Fin (m*b) → ℝ)) → Measure (Fin (m*b) → ℝ))
      (N : (Fin n → Row k) → Measure (Matrix (Fin m) (Fin b) ℝ)),
    ProbPureDP M HammingAdj ε →
    (∀ S, ∀ᵐ x ∂M S, gauge p ((rectangular m b).σ x) ≤ 1) →
    (∀ S, IsProbabilityMeasure (N S)) →
    (∀ S, ∀ᵐ x ∂N S, schattenNorm p x ≤ 1) →
    ∃ (v : Fin (m*b) → ℝ) (γ : Set.Icc (0 : ℝ) 1) (j : Fin k),
      gauge p ((rectangular m b).σ v) ≤ 1 ∧
      schattenNorm p (diagMat hmb (stdBasisVec m (e j))) ≤ 1 ∧
      min 1 (√(kappa p m / n) + ((m*b : ℕ) : ℝ) / (n*ε)) / 512 ≤
        max (privacyRisk (rectangular m b) p M v γ)
          (∫ S, (∫ x, (∫ z, (scaledScore p (restrictCoords e ∘ matDiag hmb) z x -
            scaledScore p (restrictCoords e ∘ matDiag hmb) z (diagMat hmb (stdBasisVec m (e j)))) ∂pop n j) ∂N S) ∂iid n (pop n j)) := by
  obtain ⟨k,hk,hkm,hcal⟩ := statistical_calibration hm hn hp hp2
  let e : Fin k ↪ Fin m := Fin.castLEEmb hkm
  refine ⟨k,e,hk,?_⟩
  intro M N hd hf hN hF
  obtain ⟨v,γ,hv,hpriv⟩ := privacy_lower (rectangular m b) (p := p)
    (Or.inr (by linarith)) (Nat.mul_pos (by omega) (by omega)) hn he M hd hf
  obtain ⟨j,hj,hstat⟩ := schatten_statistical_lower hk hn hp hp2 hmb e N hN hF
  refine ⟨v,γ,j,hv,hj,?_⟩
  rw [max_comm]
  exact combine (Real.sqrt_nonneg _) (by positivity)
    ((signs_constant (le_min zero_le_one (Real.sqrt_nonneg _))).trans (hcal.trans hstat)) hpriv

theorem vector_large_lower (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hp : 2 ≤ p) (he : 0 < ε) :
    ∀ (M : (Fin n → Option (Fin m → ℝ)) → Measure (Fin m → ℝ))
      (N : (Fin n → (Fin m → ℝ)) → Measure (Fin m → ℝ)),
    ProbPureDP M HammingAdj ε →
    (∀ S, ∀ᵐ x ∂M S, gauge p ((vector m).σ x) ≤ 1) →
    (∀ S, IsProbabilityMeasure (N S)) →
    (∀ S, ∀ᵐ x ∂N S, lpNorm p x ≤ 1) →
    ∃ (v : Fin m → ℝ) (γ : Set.Icc (0 : ℝ) 1)
      (D : Measure (Fin m → ℝ)) (_ : IsProbabilityMeasure D) (u : (Fin m → ℝ)),
      gauge p ((vector m).σ v) ≤ 1 ∧
      (∀ᵐ z ∂D, lpNorm (dualExp p) z ≤ 1) ∧ lpNorm p u ≤ 1 ∧
      min 1 (statRate p m n + (m : ℝ) / (n*ε)) / 512 ≤
        max (privacyRisk (vector m) p M v γ)
          (∫ S, (∫ x, (∫ z, (linLoss z x - linLoss z u) ∂D) ∂N S)
            ∂(Measure.pi fun _ : Fin n => D)) := by
  intro M N hd hf hN hF
  obtain ⟨v,γ,hv,hpriv⟩ := privacy_lower (vector m) (p := p)
    (Or.inr (by linarith)) (by omega) hn he M hd hf
  obtain ⟨D,hD,u,hz,hu,hstat⟩ :=
    nonprivate_lecam_sco_lower_bound hm hn hp N hN hF
  refine ⟨v,γ,D,hD,u,hv,hz,hu,?_⟩
  rw [max_comm]
  have hpos : 0 ≤ statRate p m n := by unfold statRate; positivity
  exact combine hpos (by positivity) (le_trans (by linarith [min_le_right 1 (statRate p m n)]) hstat) hpriv

theorem schatten_large_lower (hm : 1 ≤ m) (hmb : m ≤ b) (hn : 1 ≤ n)
    (hp : 2 ≤ p) (he : 0 < ε) :
    ∀ (M : (Fin n → Option (Fin (m*b) → ℝ)) → Measure (Fin (m*b) → ℝ))
      (N : (Fin n → (Matrix (Fin m) (Fin b) ℝ)) → Measure (Matrix (Fin m) (Fin b) ℝ)),
    ProbPureDP M HammingAdj ε →
    (∀ S, ∀ᵐ x ∂M S, gauge p ((rectangular m b).σ x) ≤ 1) →
    (∀ S, IsProbabilityMeasure (N S)) →
    (∀ S, ∀ᵐ x ∂N S, schattenNorm p x ≤ 1) →
    ∃ (v : Fin (m*b) → ℝ) (γ : Set.Icc (0 : ℝ) 1)
      (D : Measure (Matrix (Fin m) (Fin b) ℝ)) (_ : IsProbabilityMeasure D) (u : (Matrix (Fin m) (Fin b) ℝ)),
      gauge p ((rectangular m b).σ v) ≤ 1 ∧
      (∀ᵐ z ∂D, schattenNorm (dualExp p) z ≤ 1) ∧ schattenNorm p u ≤ 1 ∧
      min 1 (statRate p m n + ((m*b : ℕ) : ℝ) / (n*ε)) / 512 ≤
        max (privacyRisk (rectangular m b) p M v γ)
          (∫ S, (∫ x, (∫ z, (matLinLoss z x - matLinLoss z u) ∂D) ∂N S)
            ∂(Measure.pi fun _ : Fin n => D)) := by
  intro M N hd hf hN hF
  obtain ⟨v,γ,hv,hpriv⟩ := privacy_lower (rectangular m b) (p := p)
    (Or.inr (by linarith)) (Nat.mul_pos (by omega) (by omega)) hn he M hd hf
  obtain ⟨D,hD,u,hz,hu,hstat⟩ :=
    matrix_nonprivate_lecam_sco_lower_bound hm hmb hn hp N hN hF
  refine ⟨v,γ,D,hD,u,hv,hz,hu,?_⟩
  rw [max_comm]
  have hpos : 0 ≤ statRate p m n := by unfold statRate; positivity
  exact combine hpos (by positivity) (le_trans (by linarith [min_le_right 1 (statRate p m n)]) hstat) hpriv

theorem vector_infinity_lower (hm : 1 ≤ m) (hn : 1 ≤ n)
    (he : 0 < ε) :
    ∀ (M : (Fin n → Option (Fin m → ℝ)) → Measure (Fin m → ℝ))
      (N : (Fin n → (Fin m → ℝ)) → Measure (Fin m → ℝ)),
    ProbPureDP M HammingAdj ε →
    (∀ S, ∀ᵐ x ∂M S, gauge 0 ((vector m).σ x) ≤ 1) →
    (∀ S, IsProbabilityMeasure (N S)) →
    (∀ S, ∀ᵐ x ∂N S, linfNorm x ≤ 1) →
    ∃ (v : Fin m → ℝ) (γ : Set.Icc (0 : ℝ) 1)
      (D : Measure (Fin m → ℝ)) (_ : IsProbabilityMeasure D) (u : (Fin m → ℝ)) (c : ℝ),
      gauge 0 ((vector m).σ v) ≤ 1 ∧
      0 < c ∧ (∀ᵐ z ∂D, lpNorm 1 (c • z) ≤ 1) ∧ linfNorm u ≤ 1 ∧
      min 1 (sampling m n + (m : ℝ) / (n*ε)) / 512 ≤
        max (privacyRisk (vector m) 0 M v γ)
          (∫ S, (∫ x, (∫ z, (linLoss (c • z) x - linLoss (c • z) u) ∂D) ∂N S)
            ∂(Measure.pi fun _ : Fin n => D)) := by
  intro M N hd hf hN hF
  obtain ⟨v,γ,hv,hpriv⟩ := privacy_lower (vector m) (p := 0)
    (Or.inl rfl) (by omega) hn he M hd hf
  obtain ⟨D,hD,u,c,hc,hz,hu,hstat⟩ :=
    Endpoint.vector_infinity_lower hm hn N hN hF
  refine ⟨v,γ,D,hD,u,c,hv,hc,hz,hu,?_⟩
  rw [max_comm]
  have hpos : 0 ≤ sampling m n := by unfold sampling; positivity
  exact combine hpos (by positivity) (le_trans (by linarith [min_le_right 1 (sampling m n)]) hstat) hpriv

theorem schatten_infinity_lower (hm : 1 ≤ m) (hmb : m ≤ b) (hn : 1 ≤ n)
    (he : 0 < ε) :
    ∀ (M : (Fin n → Option (Fin (m*b) → ℝ)) → Measure (Fin (m*b) → ℝ))
      (N : (Fin n → (Matrix (Fin m) (Fin b) ℝ)) → Measure (Matrix (Fin m) (Fin b) ℝ)),
    ProbPureDP M HammingAdj ε →
    (∀ S, ∀ᵐ x ∂M S, gauge 0 ((rectangular m b).σ x) ≤ 1) →
    (∀ S, IsProbabilityMeasure (N S)) →
    (∀ S, ∀ᵐ x ∂N S, schattenInfNorm x ≤ 1) →
    ∃ (v : Fin (m*b) → ℝ) (γ : Set.Icc (0 : ℝ) 1)
      (D : Measure (Matrix (Fin m) (Fin b) ℝ)) (_ : IsProbabilityMeasure D) (u : (Matrix (Fin m) (Fin b) ℝ)) (c : ℝ),
      gauge 0 ((rectangular m b).σ v) ≤ 1 ∧
      0 < c ∧ (∀ᵐ z ∂D, schattenNorm 1 (c • z) ≤ 1) ∧ schattenInfNorm u ≤ 1 ∧
      min 1 (sampling m n + ((m*b : ℕ) : ℝ) / (n*ε)) / 512 ≤
        max (privacyRisk (rectangular m b) 0 M v γ)
          (∫ S, (∫ x, (∫ z, (matLinLoss (c • z) x - matLinLoss (c • z) u) ∂D) ∂N S)
            ∂(Measure.pi fun _ : Fin n => D)) := by
  intro M N hd hf hN hF
  obtain ⟨v,γ,hv,hpriv⟩ := privacy_lower (rectangular m b) (p := 0)
    (Or.inl rfl) (Nat.mul_pos (by omega) (by omega)) hn he M hd hf
  obtain ⟨D,hD,u,c,hc,hz,hu,hstat⟩ :=
    Endpoint.schatten_infinity_lower hm hmb hn N hN hF
  refine ⟨v,γ,D,hD,u,c,hv,hc,hz,hu,?_⟩
  rw [max_comm]
  have hpos : 0 ≤ sampling m n := by unfold sampling; positivity
  exact combine hpos (by positivity) (le_trans (by linarith [min_le_right 1 (sampling m n)]) hstat) hpriv

theorem vector_singleton_lower (hn : 1 ≤ n)
    (hp : 1 ≤ p) (he : 0 < ε) :
    ∀ (M : (Fin n → Option (Fin 1 → ℝ)) → Measure (Fin 1 → ℝ))
      (N : (Fin n → (Fin 1 → ℝ)) → Measure (Fin 1 → ℝ)),
    ProbPureDP M HammingAdj ε →
    (∀ S, ∀ᵐ x ∂M S, gauge p ((vector 1).σ x) ≤ 1) →
    (∀ S, IsProbabilityMeasure (N S)) →
    (∀ S, ∀ᵐ x ∂N S, lpNorm p x ≤ 1) →
    ∃ (v : Fin 1 → ℝ) (γ : Set.Icc (0 : ℝ) 1)
      (D : Measure (Fin 1 → ℝ)) (_ : IsProbabilityMeasure D) (u : (Fin 1 → ℝ)) (c : ℝ),
      gauge p ((vector 1).σ v) ≤ 1 ∧
      0 < c ∧ (∀ᵐ z ∂D, lpNorm 1 (c • z) ≤ 1) ∧ lpNorm p u ≤ 1 ∧
      min 1 (sampling 1 n + ((1:ℕ) : ℝ) / (n*ε)) / 512 ≤
        max (privacyRisk (vector 1) p M v γ)
          (∫ S, (∫ x, (∫ z, (linLoss (c • z) x - linLoss (c • z) u) ∂D) ∂N S)
            ∂(Measure.pi fun _ : Fin n => D)) := by
  intro M N hd hf hN hF
  obtain ⟨v,γ,hv,hpriv⟩ := privacy_lower (vector 1) (p := p)
    (Or.inr (by linarith)) le_rfl hn he M hd hf
  obtain ⟨D,hD,u,c,hc,hz,hu,hstat⟩ :=
    Endpoint.vector_singleton_lower hp hn N hN hF
  refine ⟨v,γ,D,hD,u,c,hv,hc,hz,hu,?_⟩
  rw [max_comm]
  have hpos : 0 ≤ sampling 1 n := by unfold sampling; positivity
  exact combine hpos (by positivity) (le_trans (by linarith [min_le_right 1 (sampling 1 n)]) hstat) hpriv

theorem schatten_singleton_lower (hmb : 1 ≤ b) (hn : 1 ≤ n)
    (hp : 1 ≤ p) (he : 0 < ε) :
    ∀ (M : (Fin n → Option (Fin (1*b) → ℝ)) → Measure (Fin (1*b) → ℝ))
      (N : (Fin n → (Matrix (Fin 1) (Fin b) ℝ)) → Measure (Matrix (Fin 1) (Fin b) ℝ)),
    ProbPureDP M HammingAdj ε →
    (∀ S, ∀ᵐ x ∂M S, gauge p ((rectangular 1 b).σ x) ≤ 1) →
    (∀ S, IsProbabilityMeasure (N S)) →
    (∀ S, ∀ᵐ x ∂N S, schattenNorm p x ≤ 1) →
    ∃ (v : Fin (1*b) → ℝ) (γ : Set.Icc (0 : ℝ) 1)
      (D : Measure (Matrix (Fin 1) (Fin b) ℝ)) (_ : IsProbabilityMeasure D) (u : (Matrix (Fin 1) (Fin b) ℝ)) (c : ℝ),
      gauge p ((rectangular 1 b).σ v) ≤ 1 ∧
      0 < c ∧ (∀ᵐ z ∂D, schattenNorm 1 (c • z) ≤ 1) ∧ schattenNorm p u ≤ 1 ∧
      min 1 (sampling 1 n + ((1*b : ℕ) : ℝ) / (n*ε)) / 512 ≤
        max (privacyRisk (rectangular 1 b) p M v γ)
          (∫ S, (∫ x, (∫ z, (matLinLoss (c • z) x - matLinLoss (c • z) u) ∂D) ∂N S)
            ∂(Measure.pi fun _ : Fin n => D)) := by
  intro M N hd hf hN hF
  obtain ⟨v,γ,hv,hpriv⟩ := privacy_lower (rectangular 1 b) (p := p)
    (Or.inr (by linarith)) (Nat.mul_pos (by omega) (by omega)) hn he M hd hf
  obtain ⟨D,hD,u,c,hc,hz,hu,hstat⟩ :=
    Endpoint.schatten_singleton_lower hp hmb hn N hN hF
  refine ⟨v,γ,D,hD,u,c,hv,hc,hz,hu,?_⟩
  rw [max_comm]
  have hpos : 0 ≤ sampling 1 n := by unfold sampling; positivity
  exact combine hpos (by positivity) (le_trans (by linarith [min_le_right 1 (sampling 1 n)]) hstat) hpriv

theorem simplex_lower {r : ℕ} (hm : 1 ≤ m) (hr : r ≤ 1) (hn : 1 ≤ n) (he : 0 < ε)
    [DecidableEq (Taxicab m)]
    (M : (Fin n → Option (Taxicab m)) → Measure (Faces m r → ℝ))
    (N : (Fin n → Row (2*m+r)) → Measure (Fin (2*m+r) → ℝ))
    (hdp : ProbPureDP M HammingAdj ε)
    (hf : ∀ S, ∀ᵐ x ∂M S, x ∈ simplex m r)
    (hN : ∀ S, IsProbabilityMeasure (N S))
    (hF : ∀ S, ∀ᵐ x ∂N S, (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1) :
    ∃ (v : Taxicab m) (γ : Set.Icc (0 : ℝ) 1) (u : Faces m r → ℝ) (j : Fin (2*m+r)),
      ‖v‖ ≤ 1 ∧ u ∈ simplex m r ∧ projectedLoss v u = 0 ∧
      min 1 (√(log (2*m+r : ℕ) / n) + ((2*m+r : ℕ) : ℝ)/(n*ε)) / 1536 ≤
        max (∫ S, (∫ x, (γ : ℝ) * projectedLoss v x ∂M (activeData v S)) ∂activation γ n)
          (∫ S, (∫ x, (∫ z, (score id z x - score id z (stdBasisVec (2*m+r) j))
            ∂pop n j) ∂N S) ∂iid n (pop n j)) := by
  let k := 2*m+r
  have hk : 2 ≤ k := by unfold k; omega
  obtain ⟨v,γ,u,hv,hu,hu',hv'⟩ := simplex_pure_lower hm hn he M hdp hf
  obtain ⟨j,hj⟩ := simplex_statistical_lower hk hn N hN hF
  let a := √(log k / n)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hn0 : (0:ℝ) < n := by positivity
  have hl : 0 ≤ log k := Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))
  have hs : min 1 a / 256 ≤ bias k n / 8 := by
    have h : min 1 a / 2 ≤ bias k n := by
      refine le_min (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)) ?_
      refine le_trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)) ?_
      apply le_of_sq_le_sq _ (by positivity)
      unfold a
      rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      field_simp
      linarith
    linarith [bias_nn k n]
  refine ⟨v,γ,u,j,hv,hu,hu',?_⟩
  rw [max_comm]
  refine le_trans ?_ (combine ha (by positivity) (hs.trans hj) hv')
  have hk' : (k : ℝ) ≤ 3*m := by exact_mod_cast (show k ≤ 3*m by unfold k; omega)
  have hd := div_le_div_of_nonneg_right hk' (show 0 ≤ (n:ℝ)*ε by positivity)
  rw [mul_div_assoc] at hd
  change min 1 (a + (k:ℝ)/(n*ε)) / 1536 ≤ _
  rcases le_total 1 (a+(m:ℝ)/(n*ε)) with h|h
  · rw [min_eq_left h]; linarith [min_le_left 1 (a+(k:ℝ)/(n*ε))]
  · rw [min_eq_right h]; linarith [min_le_right 1 (a+(k:ℝ)/(n*ε))]

end Minimax

def excess {Z E : Type*} [MeasurableSpace Z] [MeasurableSpace E] {n : ℕ}
    (loss : Z → E → ℝ) (M : (Fin n → Z) → Measure E) (D : Measure Z) (u : E) :=
  ∫ S, ∫ z, ∫ x, loss z x - loss z u ∂M S ∂D ∂(Measure.pi fun _ : Fin n => D)

lemma excess_center {Z E : Type*} [MeasurableSpace Z] [MeasurableSpace E] {n : ℕ}
    (loss : Z → E → ℝ) (c : Z → ℝ) (M : (Fin n → Z) → Measure E)
    (hM : ∀ S, IsProbabilityMeasure (M S)) (D : Measure Z) [IsProbabilityMeasure D]
    {K : Set E} (hs : ∀ S, ∀ᵐ x ∂M S, x ∈ K) {u : E} (hu : u ∈ K)
    (hm : Measurable (Function.uncurry (fun z x => loss z x - c z)))
    (hb : ∀ z x, x ∈ K → |loss z x - c z| ≤ 1) :
    excess loss M D u = scoRisk (fun z x => loss z x - c z) M D u := by
  refine integral_congr_ae (ae_of_all _ fun S => ?_)
  let f := fun z x => loss z x - c z
  have hi (z) : Integrable (f z) (M S) :=
    Integrable.of_bound (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      1 ((hs S).mono fun x hx => by rw [Real.norm_eq_abs]; exact hb z x hx)
  have hc : Integrable (fun z => f z u) D :=
    Integrable.of_bound (hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      1 (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hb z u hu)
  have hj : Integrable (fun z => ∫ x, f z x ∂M S) D := by
    refine Integrable.of_bound hm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable 1 ?_
    refine ae_of_all _ fun z => ?_
    refine (norm_integral_le_of_norm_le_const (C := 1) ?_).trans (by simp)
    exact (hs S).mono fun x hx => by rw [Real.norm_eq_abs]; exact hb z x hx
  change _ = (∫ z, (∫ x, f z x ∂M S) ∂D) - ∫ z, f z u ∂D
  rw [← integral_sub hj hc]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  change _ = (∫ x, f z x ∂M S) - f z u
  rw [← show (∫ _x, f z u ∂M S) = f z u by simp, ← integral_sub (hi z) (integrable_const _)]
  exact integral_congr_ae (ae_of_all _ fun x => by dsimp [f]; ring)

namespace EntropicSimplex

variable {d n : ℕ} {Z : Type*} [MeasurableSpace Z]

def vertex (i : Fin (d+1)) (j : Fin d) : ℝ := if i = j.succ then 1 else 0

lemma vertex_feasible (i : Fin (d+1)) : vertex i ∈ chart d := by
  cases i using Fin.cases with
  | zero => simp [vertex, chart, show ∀ j : Fin d, (0 : Fin (d+1)) ≠ j.succ from fun j => (Fin.succ_ne_zero j).symm]
  | succ i => simp [vertex, chart]; intro j; split <;> norm_num

def offset (loss : Z → (Fin d → ℝ) → ℝ) (z : Z) := (⨆ i, loss z (vertex i)) - 1

lemma offset_measurable (loss : Z → (Fin d → ℝ) → ℝ)
    (hm : Measurable (Function.uncurry loss)) : Measurable (offset loss) :=
  (Measurable.iSup (f := fun i z => loss z (vertex i)) fun _ =>
    hm.comp (measurable_id.prodMk measurable_const)).sub_const 1

omit [MeasurableSpace Z] in
lemma offset_bound (loss : Z → (Fin d → ℝ) → ℝ)
    (hl : ∀ z x y, x ∈ chart d → y ∈ chart d →
      |loss z x - loss z y| ≤ ∑ i, |complete x i - complete y i|)
    (hc : ∀ z, ConvexOn ℝ (chart d) (loss z)) (z : Z) (x : Fin d → ℝ) (hx : x ∈ chart d) :
    |loss z x - offset loss z| ≤ 1 := by
  let a := fun i => loss z (vertex i)
  have h₁ : iSup a ≤ 2 + loss z x := by
    refine ciSup_le fun i => ?_
    refine sub_le_iff_le_add.mp ((le_abs_self _).trans ((hl z _ _ (vertex_feasible i) hx).trans ?_))
    · have h' := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
        abs_sub (complete (vertex i) j) (complete x j)
      simp only [abs_of_nonneg (complete_nonneg hx _),
        abs_of_nonneg (complete_nonneg (vertex_feasible i) _), Finset.sum_add_distrib, complete_sum] at h'
      linarith
  have h₂ : loss z x ≤ iSup a := by
    have e : ∑ i, complete x i • vertex i = x := by
      ext j
      simp [Finset.sum_apply,vertex, complete]
    have h := (hc z).map_sum_le (fun i _ => complete_nonneg hx i) (complete_sum x)
      (fun i _ => vertex_feasible i)
    rw [e] at h
    refine h.trans ((Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
      (le_ciSup (Finite.bddAbove_range a) i) (complete_nonneg hx i))).trans ?_)
    rw [← Finset.sum_mul, complete_sum, one_mul]
  change |loss z x - (iSup a - 1)| ≤ 1
  rw [abs_le]
  constructor <;> linarith

open Real

/-- All real-valued convex Lipschitz losses on the simplex. Subtracting the
maximum vertex value minus one handles arbitrary data-dependent offsets,
even if the offsets themselves are not integrable. -/
theorem simplex_unrestricted_upper [DecidableEq Z] {ε : ℝ}
    (hd : 1 ≤ d) (hn : 1 ≤ n) (he : 0 < ε)
    (loss : Z → (Fin d → ℝ) → ℝ) (hm : Measurable (Function.uncurry loss))
    (hl : ∀ z x y, x ∈ chart d → y ∈ chart d →
      |loss z x - loss z y| ≤ ∑ i, |complete x i - complete y i|)
    (hc : ∀ z, ConvexOn ℝ (chart d) (loss z)) :
    let M := entropyGibbs (n := n) ε (fun z x => loss z x - offset loss z)
    ProbPureDP M HammingAdj ε ∧
    (∀ S, ∀ᵐ x ∂M S, x ∈ chart d) ∧
    ∀ D : Measure Z, IsProbabilityMeasure D → ∀ u ∈ chart d,
      excess loss M D u ≤ min 2 (4 * √2 * √(log (d+1 : ℕ) / n) + 4 * d / (n * ε)) := by
  let f := fun z x => loss z x - offset loss z
  have hm' : Measurable (Function.uncurry f) :=
    hm.sub ((offset_measurable loss hm).comp measurable_fst)
  have hc' (z) : ConvexOn ℝ (chart d) (f z) := by
    refine ⟨(hc z).1, ?_⟩
    intro x hx y hy a b ha hb hab
    have h := (hc z).2 hx hy ha hb hab
    simp only [f, smul_eq_mul] at h ⊢
    linarith [congrArg (fun t => t * offset loss z) hab]
  have hb := offset_bound loss hl hc
  obtain ⟨hdp,hs,hr⟩ := simplex_pure_upper hd hn he f hm'
    (fun z x y hx hy => by simpa [f] using hl z x y hx hy) hc' hb
  refine ⟨hdp,hs,fun D hD u hu => ?_⟩
  rw [excess_center loss (offset loss) _ hdp.1 D hs hu hm' hb]
  exact hr D hD u hu

end EntropicSimplex

namespace Spectral

/-- Removing the normalization at the origin preserves every excess and
does not require integrability of the original additive offset. -/
lemma remove_offset {Z : Type*} [MeasurableSpace Z] [DecidableEq Z]
    {d m n : ℕ} (G : Geometry d m) {p : ℝ} (hp : Valid p) {ε cost : ℝ}
    (upper : ∀ f : Z → (Fin d → ℝ) → ℝ, Admissible (ball G hp) f →
      Guarantee (ball G hp) n ε cost f)
    (loss : Z → (Fin d → ℝ) → ℝ) (hm : Measurable (Function.uncurry loss))
    (hc : ∀ z, ConvexOn ℝ (ball G hp).K (loss z))
    (hl : ∀ z x y, x ∈ (ball G hp).K → y ∈ (ball G hp).K →
      |loss z x - loss z y| ≤ (ball G hp).ρ (x-y)) :
    ∃ M : (Fin n → Z) → Measure (Fin d → ℝ),
      ProbPureDP M HammingAdj ε ∧ (∀ S, ∀ᵐ x ∂M S, x ∈ (ball G hp).K) ∧
      ∀ D : Measure Z, IsProbabilityMeasure D → ∀ u ∈ (ball G hp).K,
        excess loss M D u ≤ min 1 (4 * d / (n * ε) + 2 * cost) := by
  let f := fun z x => loss z x - loss z 0
  have hm' : Measurable (Function.uncurry f) :=
    hm.sub (hm.comp (measurable_fst.prodMk measurable_const))
  have hc' (z) : ConvexOn ℝ (ball G hp).K (f z) := by
    refine ⟨(hc z).1, ?_⟩
    intro x hx y hy a b ha hb hab
    have h := (hc z).2 hx hy ha hb hab
    simp only [f, smul_eq_mul] at h ⊢
    linarith [congrArg (fun t => t * loss z 0) hab]
  obtain ⟨M,hdp,hs,hr⟩ := upper f ⟨hm',by simp [f],hc',
    fun z x y hx hy => by simpa [f] using hl z x y hx hy⟩
  refine ⟨M,hdp,hs,fun D hD u hu => ?_⟩
  have hb (z) (x) (hx : x ∈ (ball G hp).K) : |loss z x - loss z 0| ≤ 1 := by
    have h := hl z x 0 hx (ball G hp).zero
    rw [sub_zero] at h
    exact h.trans hx
  rw [excess_center loss (fun z => loss z 0) _ hdp.1 D hs hu hm' hb]
  exact hr D hD u hu

end Spectral

namespace Spectral

open Real SmallPower

def budget (p : ℝ) (m n : ℕ) :=
  if p = 0 then 2 * (√m / √n)
  else if 2 ≤ p then 2 * statRate p m n
  else 8 * exp 1 * √(kappa p m / n)

theorem vector_all_upper {Z : Type*} [MeasurableSpace Z] [DecidableEq Z]
    {m n : ℕ} {p ε : ℝ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hp : Valid p) (he : 0 < ε)
    (loss : Z → (Fin m → ℝ) → ℝ) (hme : Measurable (Function.uncurry loss))
    (hc : ∀ z, ConvexOn ℝ (ball (vector m) hp).K (loss z))
    (hl : ∀ z x y, x ∈ (ball (vector m) hp).K → y ∈ (ball (vector m) hp).K →
      |loss z x - loss z y| ≤ (ball (vector m) hp).ρ (x-y)) :
    ∃ M : (Fin n → Z) → Measure (Fin m → ℝ),
      ProbPureDP M HammingAdj ε ∧ (∀ S, ∀ᵐ x ∂M S, x ∈ (ball (vector m) hp).K) ∧
      ∀ D : Measure Z, IsProbabilityMeasure D → ∀ u ∈ (ball (vector m) hp).K,
        excess loss M D u ≤ min 1 (4 * (m : ℕ) / (n * ε) + 2 * budget p m n) := by
  refine remove_offset (vector m) hp ?_ loss hme hc hl
  intro f ha
  unfold budget
  split_ifs with h h'
  · subst p
    exact infinity_upper _ hm hn he ha
  · exact sharp_upper _ h' hm hn he ha
  · exact vector_kappa_upper (hp.resolve_left h) (le_of_not_ge h') hm hn he ha

theorem schatten_all_upper {Z : Type*} [MeasurableSpace Z] [DecidableEq Z]
    {m b n : ℕ} {p ε : ℝ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hp : Valid p) (he : 0 < ε)
    (loss : Z → (Fin (m*b) → ℝ) → ℝ) (hme : Measurable (Function.uncurry loss))
    (hc : ∀ z, ConvexOn ℝ (ball (rectangular m b) hp).K (loss z))
    (hl : ∀ z x y, x ∈ (ball (rectangular m b) hp).K → y ∈ (ball (rectangular m b) hp).K →
      |loss z x - loss z y| ≤ (ball (rectangular m b) hp).ρ (x-y)) :
    ∃ M : (Fin n → Z) → Measure (Fin (m*b) → ℝ),
      ProbPureDP M HammingAdj ε ∧ (∀ S, ∀ᵐ x ∂M S, x ∈ (ball (rectangular m b) hp).K) ∧
      ∀ D : Measure Z, IsProbabilityMeasure D → ∀ u ∈ (ball (rectangular m b) hp).K,
        excess loss M D u ≤ min 1 (4 * ((m*b) : ℕ) / (n * ε) + 2 * budget p m n) := by
  refine remove_offset (rectangular m b) hp ?_ loss hme hc hl
  intro f ha
  unfold budget
  split_ifs with h h'
  · subst p
    exact infinity_upper _ hm hn he ha
  · exact sharp_upper _ h' hm hn he ha
  · exact schatten_kappa_upper (hp.resolve_left h) (le_of_not_ge h') hm hn he ha

end Spectral

end
end DPTheory.PureDPNonEuclideanSCO

#print axioms DPTheory.PureDPNonEuclideanSCO.Spectral.privacy_lower
#print axioms DPTheory.PureDPNonEuclideanSCO.SmallPower.vector_kappa_upper
#print axioms DPTheory.PureDPNonEuclideanSCO.SmallPower.schatten_kappa_upper
#print axioms DPTheory.PureDPNonEuclideanSCO.Signs.statistical_calibration
#print axioms DPTheory.PureDPNonEuclideanSCO.Endpoint.vector_infinity_lower
#print axioms DPTheory.PureDPNonEuclideanSCO.Endpoint.schatten_infinity_lower
#print axioms DPTheory.PureDPNonEuclideanSCO.vector_linear_lower
#print axioms DPTheory.PureDPNonEuclideanSCO.schatten_linear_lower
#print axioms DPTheory.PureDPNonEuclideanSCO.simplex_strict_upper_witness
#print axioms DPTheory.PureDPNonEuclideanSCO.simplex_strict_lower_witness
#print axioms DPTheory.PureDPNonEuclideanSCO.schatten_strict_upper_witness
#print axioms DPTheory.PureDPNonEuclideanSCO.schatten_strict_lower_witness
#print axioms DPTheory.PureDPNonEuclideanSCO.Endpoint.vector_singleton_lower
#print axioms DPTheory.PureDPNonEuclideanSCO.Endpoint.schatten_singleton_lower
#print axioms DPTheory.PureDPNonEuclideanSCO.Threshold.vector_soft_threshold
#print axioms DPTheory.PureDPNonEuclideanSCO.Threshold.schatten_soft_threshold
#print axioms DPTheory.PureDPNonEuclideanSCO.Descent.constrained_mirror_regret
#print axioms DPTheory.PureDPNonEuclideanSCO.Descent.private_trajectory
#print axioms DPTheory.PureDPNonEuclideanSCO.Minimax.vector_small_lower
#print axioms DPTheory.PureDPNonEuclideanSCO.Minimax.schatten_small_lower
#print axioms DPTheory.PureDPNonEuclideanSCO.Minimax.vector_large_lower
#print axioms DPTheory.PureDPNonEuclideanSCO.Minimax.schatten_large_lower
#print axioms DPTheory.PureDPNonEuclideanSCO.Minimax.vector_infinity_lower
#print axioms DPTheory.PureDPNonEuclideanSCO.Minimax.schatten_infinity_lower
#print axioms DPTheory.PureDPNonEuclideanSCO.Minimax.vector_singleton_lower
#print axioms DPTheory.PureDPNonEuclideanSCO.Minimax.schatten_singleton_lower
#print axioms DPTheory.PureDPNonEuclideanSCO.Minimax.simplex_lower
#print axioms DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.simplex_unrestricted_upper
#print axioms DPTheory.PureDPNonEuclideanSCO.Spectral.vector_all_upper
#print axioms DPTheory.PureDPNonEuclideanSCO.Spectral.schatten_all_upper
#print axioms DPTheory.PureDPNonEuclideanSCO.orthogonal_diagonal_pinching
#print axioms DPTheory.PureDPNonEuclideanSCO.boundary_subgradients_unbounded
#print axioms DPTheory.PureDPNonEuclideanSCO.vector_pure_upper
#print axioms DPTheory.PureDPNonEuclideanSCO.schatten_pure_upper
#print axioms DPTheory.PureDPNonEuclideanSCO.vector_pure_lower
#print axioms DPTheory.PureDPNonEuclideanSCO.vector_linear_private
#print axioms DPTheory.PureDPNonEuclideanSCO.schatten_pure_lower
#print axioms DPTheory.PureDPNonEuclideanSCO.schatten_linear_private
#print axioms DPTheory.PureDPNonEuclideanSCO.vector_power_midpoint
#print axioms DPTheory.PureDPNonEuclideanSCO.schatten_power_midpoint
#print axioms DPTheory.PureDPNonEuclideanSCO.bregman_lower
#print axioms DPTheory.PureDPNonEuclideanSCO.minimizer_stability
#print axioms DPTheory.PureDPNonEuclideanSCO.mirror_regret
#print axioms DPTheory.PureDPNonEuclideanSCO.vertex_privacy
#print axioms DPTheory.PureDPNonEuclideanSCO.vertex_population
#print axioms DPTheory.PureDPNonEuclideanSCO.simplex_linear_upper
#print axioms DPTheory.PureDPNonEuclideanSCO.zero_measure_rejected
#print axioms DPTheory.PureDPNonEuclideanSCO.deterministic_erm_rejected
#print axioms DPTheory.PureDPNonEuclideanSCO.input_independent_fails
#print axioms DPTheory.PureDPNonEuclideanSCO.strict_upper_witness
#print axioms DPTheory.PureDPNonEuclideanSCO.strict_lower_witness
#print axioms DPTheory.PureDPNonEuclideanSCO.norm_ball_pure_lower
#print axioms DPTheory.PureDPNonEuclideanSCO.simplex_pure_lower
#print axioms DPTheory.PureDPNonEuclideanSCO.BodyGibbs.contract
#print axioms DPTheory.PureDPNonEuclideanSCO.BodyGibbs.utility
#print axioms DPTheory.PureDPNonEuclideanSCO.BodyGibbs.concentration
#print axioms DPTheory.PureDPNonEuclideanSCO.BodyGibbs.stability
#print axioms DPTheory.PureDPNonEuclideanSCO.BodyGibbs.regularized_sco
#print axioms DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.entropy_midpoint
#print axioms DPTheory.PureDPNonEuclideanSCO.EntropicSimplex.simplex_pure_upper
#print axioms DPTheory.PureDPNonEuclideanSCO.Spectral.even_schatten_midpoint
#print axioms DPTheory.PureDPNonEuclideanSCO.Spectral.quadratic_upper
#print axioms DPTheory.PureDPNonEuclideanSCO.Spectral.sharp_upper
#print axioms DPTheory.PureDPNonEuclideanSCO.Spectral.infinity_upper
#print axioms DPTheory.PureDPNonEuclideanSCO.Signs.sign_lower
#print axioms DPTheory.PureDPNonEuclideanSCO.Signs.simplex_statistical_lower
#print axioms DPTheory.PureDPNonEuclideanSCO.Signs.vector_statistical_lower
#print axioms DPTheory.PureDPNonEuclideanSCO.Signs.schatten_statistical_lower
#print axioms DPTheory.PureDPNonEuclideanSCO.SmallPower.vector_small_upper
#print axioms DPTheory.PureDPNonEuclideanSCO.PrivateMirror.transcript_private
#print axioms DPTheory.PureDPNonEuclideanSCO.PrivateMirror.private_mirror_descent
#print axioms DPTheory.PureDPNonEuclideanSCO.infinity_pinching
#print axioms DPTheory.PureDPNonEuclideanSCO.Spectral.one_upper
#print axioms DPTheory.PureDPNonEuclideanSCO.Spectral.conjugate_even_upper
#print axioms DPTheory.PureDPNonEuclideanSCO.SmallPower.schatten_ball_midpoint
#print axioms DPTheory.PureDPNonEuclideanSCO.SmallPower.schatten_small_upper
#print axioms DPTheory.PureDPNonEuclideanSCO.linear_rate_comparison
#print axioms DPTheory.HG08.vector_sco_dp_minimax_lower_bound
#print axioms DPTheory.HG08.matrix_sco_dp_minimax_lower_bound
#print axioms DPTheory.HG08.nonprivate_lecam_sco_lower_bound
#print axioms DPTheory.HG08.matrix_nonprivate_lecam_sco_lower_bound
#print axioms DPTheory.HG08.prekopa_leindler_pi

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
  logInfo m!"PureDPNonEuclideanSCO automated axiom gate PASSED: {checked} declarations axiom-checked ({unsafeExempted} compiler-generated ctorIdx._impl unsafe {unsafeNoun} and {partialExempted} compiler-generated _unsafe_rec partial {partialNoun} verified and still axiom-checked); 0 sorry, 0 custom axioms, 0 opaque declarations, 0 user partial definitions, 0 user unsafe/extern/implemented_by; all axioms ⊆ \{propext, Classical.choice, Quot.sound}."
