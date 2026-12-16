module

public import DPTheory
public import DPTheory.Papers.EuclideanClusteringDP
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Tactic
meta import Lean.Util.CollectAxioms

/-!
# Polynomial-Time Differentially Private Heavy-Tailed Mean Estimation with Unknown Covariance

Scoped formalization. The scalar known-scale results below are unconditional
under their stated numerical and distributional assumptions. The multivariate
unknown-covariance rate and runtime theorems remain unverified.

* Preliminaries. `knownScale` and `hypercontractive` include probability, centering
  and integrability. The latter uses a whitening factor W with identity whitened
  second moments. `mahal_affine` and `affine_score` transport W to W A⁻¹ under
  x ↦ A x + t. This concerns the metric and Huber score, not solver equivariance.
* Huber stability lemma. `clip_firm`, `clip_inlier`, `score_growth` prove projection
  and curvature estimates in a real Hilbert space. `certified_stability` gives
  the 8.02 B/n bound when both centers pass residual checks and the first has
  enough inliers. `pin_inliers` verifies this count from the scalar soft score.
* Scalar known-scale variant. `huberPTR_all_n` scans intervals of width B/4,
  starts at a densest midpoint, takes ⌈log₂(200n)⌉ full Huber gradient steps,
  and uses a logistic pass bit and a Gaussian release. `ptrMargin_lipschitz`
  controls replacement sensitivity of the excess count above 7n/8.
  `finiteHuber_certified` proves contraction to the residual tolerance on
  positive margins. `huberPTR_all_n_private` covers every neighboring pair,
  including failed tests. `huberPTR_calibrated_private` gives (ε,δ)-DP for
  every n ≥ 1, B > 0, ε > 0 and 0 < δ < 1. `huberPTR_measurable` proves
  measurability of the mechanism.
* `huberPTR_1d_accuracy` bounds the joint probability of release and accuracy
  for i.i.d. scalar data with finite variance. `huberPTR_1d_rate` gives
  error at most 400σ/√n with probability at least 49/64 for n ≥ 4,000,000
  at (1, 10⁻⁶)-DP when the variance is at most σ². `witness_huberPTR_large_n`
  specializes to a Gaussian of mean two and variance one with error ≤ 1/5.
* Earlier scalar variant. `huberPTR` uses a public
  radius B, upper median, finite gradient descent and the integrated Laplace test.
  `huberPTR_small_private` proves worst-case privacy for n ≤ 68 via rare release.
  `certified_gaussian` covers the Gaussian component on certified pairs only.
  `step_gaussian` is global zCDP for one public-center step. `no_zcdp_support_gap`
  explains the obstruction when the hard abort creates a support gap.
* Separate benchmark. `block_estimation` selects one of b disjoint blocks uniformly
  and averages its m samples. It gives (0,1/b) privacy and seed-averaged failure
  ≤ d/(m α²) under the product law, using only whitened second moments.
  `block_affine` holds for each seed. The 1/δ sample cost is much worse than PTR.
* Proposition 3A. `spike_covariance`, `spike_posDef`, `iid_probability` and
  `scatter_k2` use a finite law supported on the origin and symmetric axis spikes.
  Any randomized diagonal readout fails on one law. `scatter_higher` gives the
  scalar higher-moment exponent. `collapse_bound` is the algebra after the fixed
  point inequality. `score_edge` refutes the proxy inequality at R² = 2.01,
  without computing the population score. `background_edge` identifies the
  positive extra term in the displayed higher-moment estimate.
* Proposition 3B. `finite_packing` gives the pure privacy bound for arbitrary
  disjoint events with successful input witnesses. `pure_range_barrier` and
  `pure_scale_barrier` exhibit a scalar target on which every dataset fails
  the 3/4 guarantee. No volume packing or Gaussian averaging theorem is used.

The manuscript's multivariate unknown-covariance scatter and Huber solvers,
their finite-iteration and privacy analyses, variable-covariance Gaussian
comparison, directional concentration, unknown-scale histogram, sharp sample
bounds and computational complexity remain paper-only. The scalar interval
test differs from the manuscript's median initialization and soft score.
No multivariate solver guarantees are postulated. Polynomial-time estimation at k = 2 with completely unknown
anisotropic positive-definite covariance at the paper's target rates remains open.
-/

@[expose] public section
noncomputable section
namespace DPTheory.HeavyTailedMeanDP
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal RealInnerProductSpace
variable {n d : ℕ}

abbrev V (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- W is an invertible whitening factor, so its precision form is WᵀW. -/
def mahal (W : V d ≃ₗ[ℝ] V d) (x μ : V d) := ‖W (x - μ)‖

theorem mahal_affine (W A : V d ≃ₗ[ℝ] V d) (b x μ : V d) :
    mahal (A.symm.trans W) (A x + b) (A μ + b) = mahal W x μ := by
  simp [mahal, ← map_sub]

def directional (P : Measure (V d)) (Z : V d → V d) (k C : ℝ) : Prop :=
  ∀ v : V d, ‖v‖ = 1 →
    Integrable (fun x => |⟪Z x, v⟫| ^ k) P ∧
    (∫ x, |⟪Z x, v⟫| ^ k ∂P) ≤ C ^ k

def knownScale (P : Measure (V d)) (μ : V d) (k σ : ℝ) : Prop :=
  IsProbabilityMeasure P ∧ 2 ≤ k ∧ 0 < σ ∧ Integrable id P ∧
  (∫ x, x ∂P) = μ ∧ directional P (fun x => x - μ) k σ

def hypercontractive (P : Measure (V d)) (μ : V d) (W : V d ≃ₗ[ℝ] V d)
    (k C : ℝ) : Prop :=
  IsProbabilityMeasure P ∧ 2 ≤ k ∧ 1 ≤ C ∧ Integrable id P ∧ (∫ x, x ∂P) = μ ∧
  (∀ v : V d, Integrable (fun x => ⟪W (x - μ), v⟫ ^ 2) P ∧
    (∫ x, ⟪W (x - μ), v⟫ ^ 2 ∂P) = ‖v‖ ^ 2) ∧
  directional P (fun x => W (x - μ)) k C

/-! ### Scatter obstruction via a finite symmetric law with a shared atom -/

abbrev Atom (d : ℕ) := Option (Fin d × Bool)

def mass (p : ℝ) : Atom d → ℝ
  | none => 1 - p
  | some _ => p / (2 * d)

def spike (a : ℝ) : Atom d → Fin d → ℝ
  | none => 0
  | some (i,b) => fun j => if i = j then (if b then a else -a) else 0

def proj (v x : Fin d → ℝ) := ∑ i, v i * x i

theorem mass_probability [NeZero d] {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (∀ i : Atom d, 0 ≤ mass p i) ∧ ∑ i : Atom d, mass p i = 1 := by
  constructor
  · rintro (_|i)
    · exact sub_nonneg.mpr hp'
    · unfold mass
      positivity
  · have hd : (d : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
    simp [Fintype.sum_option, mass]
    field_simp
    ring

theorem spike_centered (p a : ℝ) (v : Fin d → ℝ) :
    ∑ i : Atom d, mass p i * proj v (spike a i) = 0 := by
  simp [Fintype.sum_option, Fintype.sum_prod_type, mass, proj, spike]

theorem spike_covariance (p a : ℝ) (v : Fin d → ℝ) :
    ∑ i : Atom d, mass p i * proj v (spike a i) ^ 2 =
      p / (2 * d) * 2 * a ^ 2 * ∑ j, v j ^ 2 := by
  simp [Fintype.sum_option, Fintype.sum_prod_type, mass, proj, spike,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intros
  ring

theorem spike_posDef [NeZero d] {p a : ℝ} (hp : 0 < p) (ha : 0 < a)
    {v : Fin d → ℝ} (hv : v ≠ 0) :
    0 < ∑ i : Atom d, mass p i * proj v (spike a i) ^ 2 := by
  rw [spike_covariance]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
  change v j ≠ 0 at hj
  have hd : 0 < d := NeZero.pos d
  exact mul_pos (by positivity) (Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨j, mem_univ _, sq_pos_of_ne_zero hj⟩)

/-- Exact product distribution on sample indices. -/
def iidMass (p : ℝ) (u : Fin n → Atom d) := ∏ i, mass p (u i)

theorem iid_probability [NeZero d] {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    ∑ u : Fin n → Atom d, iidMass p u = 1 := by
  unfold iidMass
  rw [← Fintype.prod_sum (fun _ : Fin n => mass (d := d) p)]
  simp [(mass_probability (d := d) hp hp').2]

/-- M is the randomized readout of a single diagonal entry. -/
def scatterFailure (M : (Fin n → Fin d → ℝ) → Measure ℝ) (p a L : ℝ) :=
  let s := p / (2 * d) * 2 * a ^ 2
  ∑ u : Fin n → Atom d, iidMass p u *
    (1 - (M (spike a ∘ u)).real (Set.Icc (s / L) (L * s)))

theorem common_atom (M : (Fin n → Fin d → ℝ) → Measure ℝ)
    (hM : ∀ x, IsProbabilityMeasure (M x)) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (a L : ℝ) :
    let s := p / (2 * d) * 2 * a ^ 2
    (1 - p)^n * (1 - (M 0).real (Set.Icc (s / L) (L * s))) ≤ scatterFailure M p a L := by
  intro s
  unfold scatterFailure
  have hn : ∀ i : Atom d, 0 ≤ mass p i := by
    rintro (_|i)
    · exact sub_nonneg.mpr hp'
    · unfold mass
      positivity
  have h := Finset.single_le_sum (f := fun u : Fin n → Atom d => iidMass p u *
      (1 - (M (spike a ∘ u)).real (Set.Icc (s / L) (L * s))))
    (fun u _ => mul_nonneg (prod_nonneg fun _ _ => hn _) (sub_nonneg.mpr measureReal_le_one))
    (mem_univ (fun _ => none))
  simpa [iidMass, Function.comp_def, mass, spike, Pi.zero_def, s] using h

theorem scatter_two_point [NeZero d] (M : (Fin n → Fin d → ℝ) → Measure ℝ)
    (hM : ∀ x, IsProbabilityMeasure (M x)) {p L : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    (hn : n * p ≤ 1/10) (hL : 1 ≤ L) :
    9/20 ≤ scatterFailure M p 1 L ∨ 9/20 ≤ scatterFailure M p (2*L) L := by
  let c := p / (2 * d) * 2
  have hdpos : 0 < d := NeZero.pos d
  have hc : 0 < c := by unfold c; positivity
  have hl : 0 < L := by linarith
  let E := fun a : ℝ => Set.Icc (c * a^2 / L) (L * (c * a^2))
  have hd : Disjoint (E 1) (E (2*L)) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hh : L * (c * 1^2) < c * (2*L)^2 / L := by
      rw [lt_div_iff₀ hl]
      nlinarith [show 0 < c * L^2 by positivity]
    exact (not_le_of_gt hh) (hy.1.trans hx.2)
  have he : (M 0).real (E 1) + (M 0).real (E (2*L)) ≤ 1 := by
    rw [← measureReal_union hd measurableSet_Icc]
    exact measureReal_le_one
  have hb : 9/10 ≤ (1-p)^n := by
    simpa only [sub_eq_add_neg] using
      (show (9:ℝ)/10 ≤ (1 + -p)^n from
        le_trans (by linarith) (one_add_mul_le_pow (by linarith : -2 ≤ -p) n))
  have hf (a : ℝ) (ha : (M 0).real (E a) ≤ 1/2) : 9/20 ≤ scatterFailure M p a L :=
    le_trans (show (9:ℝ)/20 ≤ (1-p)^n * (1 - (M 0).real (E a)) by
      nlinarith) (common_atom M hM hp.le hp' a L)
  by_cases h : (M 0).real (E 1) ≤ 1/2
  · exact Or.inl (hf 1 h)
  · exact Or.inr (hf _ (by linarith))

theorem scatter_k2 [NeZero d] (M : (Fin n → Fin d → ℝ) → Measure ℝ)
    (hM : ∀ x, IsProbabilityMeasure (M x)) {L : ℝ} (hL : 1 ≤ L) :
    ∃ p a : ℝ, 0 < p ∧ p ≤ 1 ∧ 0 < a ∧ 1/4 < scatterFailure M p a L := by
  let p : ℝ := 1 / (10 * (n + 1 : ℝ))
  have hp : 0 < p := by unfold p; positivity
  have hp' : p ≤ 1 := by unfold p; rw [div_le_iff₀ (by positivity)]; linarith
  have hn : n * p ≤ 1/10 := by
    unfold p
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  rcases scatter_two_point M hM hp hp' hn hL with h|h
  · exact ⟨p,1,hp,hp',one_pos,by linarith⟩
  · exact ⟨p,2*L,hp,hp',by linarith,by linarith⟩

def pairSpike (p : ℝ) := 2*p*(1-p) + p^2/2

theorem collapse_bound {r p η s : ℝ} (hr : 2 < r) (hp : 0 < p) (hpr : p*r ≤ 1/2)
    (hfix : s ≤ (1-p)^2 * η^2 + pairSpike p * r * s) :
    0 < 1 - pairSpike p * r ∧ s ≤ (1-p)^2 * η^2 / (1 - pairSpike p * r) := by
  have h : 0 < 1 - pairSpike p * r := by
    unfold pairSpike
    nlinarith [show 0 < p^2*r from mul_pos (by positivity) (by linarith)]
  exact ⟨h, (le_div_iff₀ h).mpr (by linarith)⟩

/-- At the lower endpoint in Proposition 3A(3), r = 2.01 is a counterexample
to the strict numerical inequality for the proposed proxy. -/
theorem score_edge :
    let r : ℝ := 201/100
    let p : ℝ := (45/100)/r
    2 < r ∧ p ≤ 1/(2*r) ∧ 1/4 < 1 - pairSpike p * r := by
  norm_num [pairSpike]

section Packing
variable {X Y : Type} [DecidableEq X] [MeasurableSpace Y]
    {M : (Fin n → X) → Measure Y} {ε : ℝ}

theorem finite_packing {ι : Type} [Fintype ι] (h : ProbApproxDP M HammingAdj ε 0)
    (D : Fin n → X) (E : ι → Set Y) (hm : ∀ i, MeasurableSet (E i))
    (hd : Pairwise fun i j => Disjoint (E i) (E j))
    (ha : ∀ i, ∃ x, ENNReal.ofReal (3/4) ≤ M x (E i)) :
    (Fintype.card ι : ℝ) * (3/4) ≤ Real.exp (n * ε) := by
  choose x hx using ha
  have hp : PureDP M HammingAdj ε := by
    intro a b hab s hs
    simpa using h.2.2.2 a b hab s hs
  have := h.1 D
  have hh (i : ι) : HammingDist (x i) D ≤ n := by
    simpa [HammingDist] using (hammingDist_le_card_fintype (x := x i) (y := D))
  have he : (1:ℝ) - 1/4 = 3/4 := by norm_num
  simpa only [he] using packing_lower_bound_pureDP_hamming (β_err := 1/4)
    hp D n x hh E hm hd (by rw [he]; exact hx)

theorem no_infinite_packing (h : ProbApproxDP M HammingAdj ε 0)
    (D : Fin n → X) (E : ℕ → Set Y) (hm : ∀ i, MeasurableSet (E i))
    (hd : Pairwise fun i j => Disjoint (E i) (E j)) :
    ∃ i, ∀ x, M x (E i) < ENNReal.ofReal (3/4) := by
  by_contra! ha
  obtain ⟨k,hk⟩ := exists_nat_gt (2 * Real.exp (n * ε))
  have hb := finite_packing h D (fun i : Fin k => E i) (fun _ => hm _)
    (fun _ _ hij => hd (Fin.val_injective.ne hij)) (fun _ => ha _)
  rw [Fintype.card_fin] at hb
  linarith [Real.exp_pos (n * ε)]

end Packing

theorem pure_range_barrier {M : (Fin n → ℝ) → Measure ℝ} {ε α : ℝ}
    (h : ProbApproxDP M HammingAdj ε 0) (ha : 0 < α) :
    ∃ μ : ℝ, ∀ x, M x (Set.Icc (μ-α) (μ+α)) < ENNReal.ofReal (3/4) := by
  let E (i : ℕ) := Set.Icc (3*i*α-α) (3*i*α+α)
  have sep (i j : ℕ) (hij : i < j) : Disjoint (E i) (E j) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hh : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    nlinarith [hx.2, hy.1, mul_le_mul_of_nonneg_right hh ha.le]
  obtain ⟨i,hi⟩ := no_infinite_packing h 0 E (fun _ => measurableSet_Icc)
    (fun i j hij => (lt_or_gt_of_ne hij).elim (sep i j) (fun g => (sep j i g).symm))
  exact ⟨3*i*α,hi⟩

theorem pure_scale_barrier {M : (Fin n → ℝ) → Measure ℝ} {ε : ℝ}
    (h : ProbApproxDP M HammingAdj ε 0) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ x, M x (Set.Icc (2*σ-σ) (2*σ+σ)) < ENNReal.ofReal (3/4) := by
  let E (i : ℕ) := Set.Icc (2*(4:ℝ)^i-4^i) (2*4^i+4^i)
  have sep (i j : ℕ) (hij : i < j) : Disjoint (E i) (E j) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hh : (4:ℝ)^(i+1) ≤ 4^j := pow_le_pow_right₀ (by norm_num) hij
    rw [pow_succ] at hh
    linarith [hx.2,hy.1,show (0:ℝ) < 4^i by positivity]
  obtain ⟨i,hi⟩ := no_infinite_packing h 0 E (fun _ => measurableSet_Icc)
    (fun i j hij => (lt_or_gt_of_ne hij).elim (sep i j) (fun g => (sep j i g).symm))
  exact ⟨4^i,by positivity,hi⟩

section Huber
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {B : ℝ}

def clip (B : ℝ) (x : H) := if ‖x‖ ≤ B then x else (B / ‖x‖) • x

theorem clip_norm (hb : 0 ≤ B) (x : H) : ‖clip B x‖ ≤ B := by
  unfold clip
  split
  · assumption
  · rename_i h
    have hx : 0 < ‖x‖ := lt_of_le_of_lt hb (not_le.mp h)
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hx.ne']

theorem clipping_residual (hb : 0 < B) {k : ℝ} (hk : 1 ≤ k) (x : H) :
    ‖x - clip B x‖ ≤ ‖x‖ ^ k / B ^ (k-1) := by
  unfold clip
  split
  · rw [sub_self,norm_zero]
    positivity
  rename_i h
  have hx := lt_of_lt_of_le hb (not_le.mp h).le
  rw [show x - (B / ‖x‖) • x = (1-B / ‖x‖) • x by rw [sub_smul, one_smul],
    norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ((div_le_one hx).mpr (not_le.mp h).le)),
    sub_mul,one_mul,div_mul_cancel₀ _ hx.ne']
  apply (sub_le_self _ hb.le).trans
  rw [le_div_iff₀ (by positivity)]
  have he : ‖x‖ ^ k = ‖x‖ * ‖x‖ ^ (k-1) := by
    conv => lhs; rw [show k = 1 + (k-1) by ring,Real.rpow_add hx,Real.rpow_one]
  rw [he]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hb.le (not_le.mp h).le (by linarith)) hx.le

theorem clip_support (hb : 0 ≤ B) (x z : H) (hz : ‖z‖ ≤ B) :
    0 ≤ ⟪x - clip B x, clip B x - z⟫ := by
  unfold clip
  split
  · simp
  · rename_i h
    have hx : 0 < ‖x‖ := lt_of_le_of_lt hb (not_le.mp h)
    rw [show x - (B / ‖x‖) • x = (1-B / ‖x‖) • x by rw [sub_smul, one_smul], real_inner_smul_left, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, sq, ← mul_assoc, div_mul_cancel₀ _ hx.ne']
    apply mul_nonneg (sub_nonneg.mpr ((div_le_iff₀ hx).mpr (by linarith)))
    have hh := (le_abs_self _).trans (abs_real_inner_le_norm x z)
    nlinarith

theorem clip_firm (hb : 0 ≤ B) (x y : H) :
    ‖clip B x - clip B y‖^2 ≤ ⟪clip B x - clip B y, x-y⟫ := by
  have h := clip_support hb x _ (clip_norm hb y)
  have g := clip_support hb y _ (clip_norm hb x)
  rw [← real_inner_self_eq_norm_sq, real_inner_comm (x-y)]
  rw [← neg_sub (clip B x), inner_neg_right] at g
  simp only [inner_sub_left] at h g ⊢
  linarith

theorem clip_lipschitz (hb : 0 ≤ B) (x y : H) :
    ‖clip B x - clip B y‖ ≤ ‖x-y‖ := by
  have h := (clip_firm hb x y).trans ((le_abs_self _).trans (abs_real_inner_le_norm _ _))
  nlinarith [norm_nonneg (x-y)]

/-- Bias bound under a radial moment assumption. -/
theorem clipping_bias (P : Measure (V d)) [IsProbabilityMeasure P] (hb : 0 < B)
    {k : ℝ} (hk : 1 ≤ k) (hi : Integrable id P)
    (hm : Integrable (fun x => ‖x‖ ^ k) P) :
    ‖(∫ x, x ∂P) - ∫ x, clip B x ∂P‖ ≤ (∫ x, ‖x‖ ^ k ∂P) / B ^ (k-1) := by
  have hc : LipschitzWith 1 (clip B : V d → V d) := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    simpa [dist_eq_norm] using clip_lipschitz hb.le x y
  have hg : Integrable (clip B) P :=
    (integrable_const B).mono' hc.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall (clip_norm hb.le))
  rw [← integral_sub (show Integrable (fun x => x) P from hi) hg, ← integral_div]
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono (hi.sub hg).norm (hm.div_const _) (fun x => clipping_residual hb hk x))

/-- A single inlier supplies curvature up to displacement B/2. -/
theorem clip_inlier (hb : 0 < B) (x y : H) (hx : ‖x‖ ≤ B/2) :
    min ‖y-x‖ (B/2) * ‖y-x‖ ≤ ⟪clip B y - clip B x, y-x⟫ := by
  have he : clip B x = x := ite_eq_left (by linarith)
  by_cases h : ‖y-x‖ ≤ B/2
  · have hy : ‖y‖ ≤ B := by
      have g := norm_add_le (y-x) x
      rw [sub_add_cancel] at g
      linarith
    rw [min_eq_left h, he, show clip B y = y from ite_eq_left hy, real_inner_self_eq_norm_sq, sq]
  have hp : 0 < ‖y-x‖ := by linarith
  let t := (B/2)/‖y-x‖
  let z := t • (y-x) + x
  have ht : 0 < t := by unfold t; positivity
  have ht' : 0 < 1-t := sub_pos.mpr ((div_lt_one hp).mpr (by linarith))
  have hz : clip B z = z := by
    apply ite_eq_left
    apply (norm_add_le _ _).trans
    rw [norm_smul, Real.norm_of_nonneg ht.le, show t * ‖y-x‖ = B/2 from div_mul_cancel₀ _ hp.ne']
    linarith
  have hm := (sq_nonneg _).trans (clip_firm hb.le y z)
  rw [hz, show y-z = (1-t) • (y-x) by unfold z; rw [sub_smul, one_smul]; abel,
    real_inner_smul_right] at hm
  have hh := nonneg_of_mul_nonneg_right hm ht'
  unfold z at hh
  rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    sq, ← mul_assoc, show t * ‖y-x‖ = B/2 from div_mul_cancel₀ _ hp.ne'] at hh
  rw [he, min_eq_right (by linarith), inner_sub_left]
  linarith

def score (B : ℝ) (D : Fin n → H) (x : H) := ∑ i, clip B (x-D i)

def inliers (B : ℝ) (D : Fin n → H) (x : H) := univ.filter fun i => ‖x-D i‖ ≤ B/2

theorem score_growth (hb : 0 < B) (D : Fin n → H) (x y : H) :
    ((inliers B D x).card : ℝ) * min ‖y-x‖ (B/2) ≤ ‖score B D y - score B D x‖ := by
  by_cases he : y = x
  · simp [he, min_eq_left (show 0 ≤ B/2 by positivity)]
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  apply le_of_mul_le_mul_right _ hp
  apply le_trans _ ((le_abs_self _).trans (abs_real_inner_le_norm _ _))
  unfold score
  rw [mul_assoc, ← nsmul_eq_mul, ← Finset.sum_const, ← sum_sub_distrib, sum_inner]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (inliers B D x)) ?_)
  · apply sum_le_sum
    intro i hi
    have h := clip_inlier hb (x-D i) (y-D i) (mem_filter.mp hi).2
    simpa using h
  · intro i _ _
    simpa using (sq_nonneg _).trans (clip_firm hb.le (y-D i) (x-D i))

omit [InnerProductSpace ℝ H] in
theorem replace_sum [DecidableEq H] {D D' : Fin n → H} (h : HammingAdj D D')
    (f : H → H) {r : ℝ} (hr : 0 ≤ r) (hf : ∀ a b, ‖f a - f b‖ ≤ r) :
    ‖∑ i, f (D i) - ∑ i, f (D' i)‖ ≤ r := by
  rw [← sum_sub_distrib]
  let s := univ.filter fun i => D i ≠ D' i
  have hc : s.card ≤ 1 := h
  rw [← sum_subset (subset_univ s) (by
    intro i hi hi'
    have hh : D i = D' i := by simpa [s] using hi'
    simp [hh])]
  apply (norm_sum_le _ _).trans
  apply (sum_le_card_nsmul _ _ r (fun _ _ => hf _ _)).trans
  simpa using nsmul_le_nsmul_left hr hc

/-- Stability for two certified centers. Score is the unnormalized gradient. -/
theorem certified_stability [DecidableEq H] {D D' : Fin n → H} (h : HammingAdj D D')
    (hb : 0 < B) (hn : 64 ≤ n) {x y : H} (hi : n ≤ 2 * (inliers B D x).card)
    (hx : ‖score B D x‖ ≤ B/200) (hy : ‖score B D' y‖ ≤ B/200) :
    ‖y-x‖ ≤ 8.02 * B / n := by
  have hs : ‖score B D y - score B D' y‖ ≤ 2*B :=
    replace_sum h (fun u => clip B (y-u)) (by positivity) fun a b =>
      (norm_sub_le _ _).trans (by linarith [clip_norm hb.le (y-a), clip_norm hb.le (y-b)])
  have hu := norm_sub_le (score B D y) (score B D x)
  have hv := norm_add_le (score B D y - score B D' y) (score B D' y)
  rw [sub_add_cancel] at hv
  have hg := score_growth hb D x y
  have hc : (n : ℝ) ≤ 2 * (inliers B D x).card := by exact_mod_cast hi
  have h64 : (64:ℝ) ≤ n := by exact_mod_cast hn
  have hh : (n:ℝ) * min ‖y-x‖ (B/2) ≤ 4.02 * B := by
    linarith [mul_le_mul_of_nonneg_right hc (le_min (norm_nonneg (y-x)) (by positivity : 0 ≤ B/2))]
  have hl : ‖y-x‖ ≤ B/2 := by
    by_contra! h'
    rw [min_eq_right h'.le] at hh
    nlinarith
  rw [min_eq_left hl] at hh
  rw [le_div_iff₀ (by linarith : (0:ℝ) < n)]
  linarith

theorem root_error (hb : 0 < B) (hn : 0 < n) (D : Fin n → H) (x y : H)
    (hi : n ≤ 2 * (inliers B D x).card) (hx : ‖score B D x‖ ≤ B/200)
    (hy : score B D y = 0) : ‖y-x‖ ≤ B/(100*n) := by
  have hg := score_growth hb D x y
  rw [hy,zero_sub,norm_neg] at hg
  have hc : (n : ℝ) ≤ 2 * (inliers B D x).card := by exact_mod_cast hi
  have hh : (n:ℝ) * min ‖y-x‖ (B/2) ≤ B/100 := by
    linarith [mul_le_mul_of_nonneg_right hc (le_min (norm_nonneg (y-x)) (by positivity : 0 ≤ B/2))]
  have hl : ‖y-x‖ ≤ B/2 := by
    by_contra! h
    rw [min_eq_right h.le] at hh
    nlinarith [show (1:ℝ) ≤ n by exact_mod_cast hn]
  rw [min_eq_left hl] at hh
  rw [le_div_iff₀ (by positivity)]
  linarith

end Huber

section Blocks
variable {b m : ℕ} {X Y : Type} [MeasurableSpace Y]

def block (D : Fin (b*m) → X) (j : Fin b) (i : Fin m) :=
  D (finProdFinEquiv (j,i))

def chooseBlock (q : (Fin m → X) → Y) (D : Fin (b*m) → X) : Measure Y :=
  (b : ℝ≥0∞)⁻¹ • ∑ j : Fin b, Measure.dirac (q (block D j))

theorem chooseBlock_apply (q : (Fin m → X) → Y) (D : Fin (b*m) → X)
    {s : Set Y} (hs : MeasurableSet s) :
    chooseBlock q D s = (b : ℝ≥0∞)⁻¹ * ∑ j : Fin b, s.indicator (1 : Y → ℝ≥0∞) (q (block D j)) := by
  simp [chooseBlock, Measure.dirac_apply' _ hs]

theorem block_adj [DecidableEq X] {D D' : Fin (b*m) → X} (h : HammingAdj D D') :
    HammingAdj (block D) (block D') := by
  unfold HammingAdj HammingDist hammingDist
  apply Finset.card_le_one.mpr
  intro i hi j hj
  obtain ⟨k,hk⟩ := Function.ne_iff.mp (mem_filter.mp hi).2
  obtain ⟨l,hl⟩ := Function.ne_iff.mp (mem_filter.mp hj).2
  unfold HammingAdj HammingDist hammingDist at h
  have he := Finset.card_le_one.mp h _ (mem_filter.mpr ⟨mem_univ _,hk⟩)
    _ (mem_filter.mpr ⟨mem_univ _,hl⟩)
  exact congrArg Prod.fst (finProdFinEquiv.injective he)

theorem chooseBlock_private [DecidableEq X] (q : (Fin m → X) → Y) (hb : 0 < b) :
    ProbApproxDP (chooseBlock (b := b) q) HammingAdj 0 (b : ℝ)⁻¹ := by
  refine ⟨fun D => ⟨?_⟩, le_rfl, by positivity, ?_⟩
  · rw [chooseBlock_apply q D MeasurableSet.univ]
    simp [ENNReal.inv_mul_cancel, hb.ne']
  intro D D' h s hs
  rw [chooseBlock_apply q D hs, chooseBlock_apply q D' hs, Real.exp_zero, ENNReal.ofReal_one,
    one_mul, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
  let S := univ.filter fun i => block D i ≠ block D' i
  have hc : S.card ≤ 1 := block_adj h
  let f (x : Fin m → X) := s.indicator (1 : Y → ℝ≥0∞) (q x)
  have he : ∑ i, f (block D i) ≤ ∑ i, f (block D' i) + 1 := by
    calc
      _ ≤ ∑ i, (f (block D' i) + if i ∈ S then (1:ℝ≥0∞) else 0) := by
        apply sum_le_sum
        intro i _
        by_cases hi : block D i = block D' i
        · rw [hi]
          exact le_add_right le_rfl
        · rw [ite_eq_left (show i ∈ S by simp [S,hi])]
          exact le_trans (Set.indicator_le_self _ _ _) (le_add_left le_rfl)
      _ ≤ _ := by
        rw [sum_add_distrib, ← sum_filter]
        apply add_le_add_right
        simpa using (show (S.card : ℝ≥0∞) ≤ 1 by exact_mod_cast hc)
  simpa [mul_add,f] using mul_le_mul_right he (b : ℝ≥0∞)⁻¹

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]

def avg (D : Fin m → H) := (m : ℝ)⁻¹ • ∑ i, D i

theorem avg_affine (hm : 0 < m) (A : H ≃ₗ[ℝ] H) (t : H) (D : Fin m → H) :
    avg (fun i => A (D i) + t) = A (avg D) + t := by
  simp [avg, sum_add_distrib, smul_add, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hm.ne']

theorem block_affine (hm : 0 < m) (A : H ≃ₗ[ℝ] H) (t : H)
    (D : Fin (b*m) → H) (j : Fin b) :
    avg (block (fun i => A (D i) + t) j) = A (avg (block D j)) + t :=
  avg_affine hm A t _

end Blocks

section Utility
variable {b m : ℕ} {P : Measure (V d)} [IsProbabilityMeasure P]

def samples (P : Measure (V d)) (n : ℕ) := Measure.pi (fun _ : Fin n => P)

instance (n : ℕ) : IsProbabilityMeasure (samples P n) := by
  unfold samples
  infer_instance

theorem block_moment (j : Fin b) (f : V d → ℝ) (hf : MemLp f 2 P)
    (hz : ∫ x, f x ∂P = 0) :
    let S := fun D : Fin (b*m) → V d => ∑ i : Fin m, f (block D j i)
    Integrable (fun D => (S D)^2) (samples P (b*m)) ∧
    (∫ D, (S D)^2 ∂samples P (b*m)) = m * ∫ x, f x ^ 2 ∂P := by
  let Q := fun _ : Fin (b*m) => P
  let k := fun i : Fin m => finProdFinEquiv (j,i)
  let X := fun i : Fin m => f ∘ (Function.eval (k i) : (Fin (b*m) → V d) → V d)
  have he (i) := measurePreserving_eval Q (k i)
  have hx (i) : MemLp (X i) 2 (Measure.pi Q) := hf.comp_measurePreserving (he i)
  have hi := iIndepFun_pi (μ := Q) (X := fun _ => f) (fun _ => hf.aestronglyMeasurable.aemeasurable)
  have ht (i) : ∫ D, X i D ∂Measure.pi Q = 0 := by
    unfold X
    rw [Function.comp_def, ← integral_map (he i).measurable.aemeasurable
      (by rw [(he i).map_eq]; exact hf.aestronglyMeasurable), (he i).map_eq]
    exact hz
  have hv (i) : variance (X i) (Measure.pi Q) = ∫ x, f x ^ 2 ∂P := by
    unfold X
    rw [← variance_map (by rw [(he i).map_eq]; exact hf.aestronglyMeasurable.aemeasurable)
      (he i).measurable.aemeasurable, (he i).map_eq]
    change variance f P = _
    simp [variance_eq_integral hf.aestronglyMeasurable.aemeasurable,hz]
  have hl := memLp_finsetSum' univ (fun i _ => hx i)
  have ha := IndepFun.variance_sum (s := univ) (X := X) (fun i _ => hx i)
    (fun i _ l _ hil => hi.indepFun (show k i ≠ k l from fun h =>
      hil (congrArg Prod.snd (finProdFinEquiv.injective h))))
  have h0 : ∫ D, (∑ i, X i) D ∂Measure.pi Q = 0 := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ (fun i _ => (hx i).integrable (by norm_num))]
    simp [ht]
  rw [variance_eq_integral hl.aestronglyMeasurable.aemeasurable,h0] at ha
  have hh : (fun D : Fin (b*m) → V d => ∑ i : Fin m, f (block D j i)) = ∑ i, X i := by
    ext D
    rw [Finset.sum_apply]
    rfl
  simp_rw [show ∀ D, (∑ i, f (block (b := b) (m := m) D j i)) = (∑ i, X i) D from congrFun hh]
  exact ⟨hl.integrable_sq, by simpa [hv,samples,Q] using ha⟩

theorem block_mahal_tail {μ : V d} {W : V d ≃ₗ[ℝ] V d} {k C α : ℝ}
    (h : hypercontractive P μ W k C) (hm : 0 < m) (ha : 0 < α) (j : Fin b) :
    (samples P (b*m)).real {D | α ≤ mahal W (avg (block D j)) μ} ≤ d / (m * α^2) := by
  let Z := fun x => W (x-μ)
  let f := fun l : Fin d => fun x => Z x l
  have h2 (l : Fin d) : Integrable (fun x => f l x ^ 2) P ∧ (∫ x, f l x ^ 2 ∂P) = 1 := by
    simpa [f,Z,EuclideanSpace.inner_single_right] using
      h.2.2.2.2.2.1 (EuclideanSpace.single l 1)
  have hc : Continuous W := W.toLinearMap.continuous_of_finiteDimensional
  have hl (l) : MemLp (f l) 2 P := by
    apply (memLp_two_iff_integrable_sq _).mpr (h2 l).1
    exact ((EuclideanSpace.proj l).continuous.comp
      (hc.comp (continuous_id.sub continuous_const))).aestronglyMeasurable
  have hz (l) : ∫ x, f l x ∂P = 0 := by
    let L := (EuclideanSpace.proj (𝕜 := ℝ) l).comp
      (LinearMap.toContinuousLinearMap W.toLinearMap)
    change ∫ x, L (id x - μ) ∂P = 0
    rw [L.integral_comp_comm (φ := fun x => id x - μ) (h.2.2.2.1.sub (integrable_const μ)),
      integral_sub h.2.2.2.1 (integrable_const μ)]
    simp [id_eq,h.2.2.2.2.1]
  let S := fun l : Fin d => fun D : Fin (b*m) → V d => (∑ i : Fin m, f l (block D j i))^2
  have hs (l) : Integrable (S l) (samples P (b*m)) ∧
      (∫ D, S l D ∂samples P (b*m)) = m := by
    simpa only [(h2 l).2,mul_one] using block_moment (m := m) j (f l) (hl l) (hz l)
  have hu := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun D => sum_nonneg (s := univ) fun l _ =>
      show 0 ≤ S l D from sq_nonneg _)
    (integrable_finsetSum univ fun l _ => (hs l).1) (((m:ℝ)*α)^2)
  rw [integral_finsetSum _ (fun l _ => (hs l).1)] at hu
  simp only [fun l => (hs l).2, sum_const, card_univ, Fintype.card_fin,nsmul_eq_mul] at hu
  have he (D : Fin (b*m) → V d) : ∑ l, S l D = ((m:ℝ) * mahal W (avg (block D j)) μ)^2 := by
    have hv : ∑ i : Fin m, Z (block D j i) = (m:ℝ) • W (avg (block D j) - μ) := by
      simp [Z,avg,← map_sum,sum_sub_distrib,smul_sub,smul_smul, hm.ne',
        ← Nat.cast_smul_eq_nsmul ℝ]
    unfold mahal
    rw [← Real.norm_of_nonneg (Nat.cast_nonneg m), ← norm_smul, ← hv,
      EuclideanSpace.norm_sq_eq]
    apply sum_congr rfl
    intro l _
    change _ = ‖(EuclideanSpace.proj l) (∑ i : Fin m, Z (block D j i))‖^2
    rw [map_sum,Real.norm_eq_abs,sq_abs]
    rfl
  apply le_trans (measureReal_mono (μ := samples P (b*m)) (s₂ := {D | ((m:ℝ)*α)^2 ≤ ∑ l, S l D}) ?_)
  · rw [le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < m by positivity)
    linarith only [hu]
  · intro D hD
    change ((m:ℝ)*α)^2 ≤ ∑ l, S l D
    rw [he]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hD (by positivity)) _
end Utility

theorem block_estimation {b m : ℕ} {P : Measure (V d)} {μ : V d}
    {W : V d ≃ₗ[ℝ] V d} {k C α : ℝ} (h : hypercontractive P μ W k C)
    (hb : 0 < b) (hm : 0 < m) (ha : 0 < α) :
    ProbApproxDP (chooseBlock (b := b) (avg (m := m) (H := V d))) HammingAdj 0 (b : ℝ)⁻¹ ∧
    (b : ℝ)⁻¹ * ∑ j : Fin b, (samples P (b*m)).real
      {D | α ≤ mahal W (avg (block D j)) μ} ≤ d / (m * α^2) := by
  classical
  have := h.1
  refine ⟨chooseBlock_private _ hb, ?_⟩
  rw [inv_mul_le_iff₀ (by positivity)]
  simpa using sum_le_card_nsmul univ _ _ (fun j _ => block_mahal_tail h hm ha (b := b) j)

/-! ### Scalar Huber-PTR, in normalized coordinates -/

def weight (B r : ℝ) := min 1 (max 0 ((B/2-r)/(B/4)))

def pin (D : Fin n → ℝ) (B x : ℝ) := (∑ i, weight B ‖x - D i‖) / n

def margin (D : Fin n → ℝ) (B x : ℝ) :=
  if n < 64 ∨ B/200 < ‖score B D x‖ ∨ pin D B x ≤ 1/2 then 0
  else (n:ℝ)/34 * (pin D B x - 1/2)

theorem pin_inliers (D : Fin n → ℝ) {B : ℝ} (hb : 0 < B) (x : ℝ)
    (hi : 1/2 < pin D B x) : n ≤ 2 * (inliers B D x).card := by
  have hn : 0 < n := by
    by_contra! h
    norm_num [pin, Nat.eq_zero_of_le_zero h] at hi
  have hs : ∑ i, weight B ‖x-D i‖ ≤ ((inliers B D x).card : ℝ) := by
    rw [← sum_subset (subset_univ (inliers B D x)) (by
      intro i _ h
      have hh : B/2 < ‖x-D i‖ := by simpa [inliers] using h
      simp only [weight, max_eq_left (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr hh.le) (by positivity : 0 ≤ B/4)),min_eq_right zero_le_one])]
    simpa using sum_le_card_nsmul (inliers B D x) (fun i => weight B ‖x-D i‖) 1
      (fun _ _ => min_le_left _ _)
  have h := (lt_div_iff₀ (by positivity : (0:ℝ) < n)).mp hi
  exact_mod_cast (show (n:ℝ) ≤ 2 * (inliers B D x).card by linarith)

theorem margin_small (D : Fin n → ℝ) (B x : ℝ) (hn : n ≤ 68) : margin D B x ≤ 1 := by
  unfold margin
  split
  · norm_num
  rename_i h
  push Not at h
  have hn' : 0 < n := by omega
  have hi : pin D B x ≤ 1 := by
    apply (div_le_iff₀ (by positivity : (0:ℝ) < n)).mpr
    simpa using sum_le_card_nsmul univ (fun i => weight B ‖x-D i‖) 1
      (fun _ _ => min_le_left _ _)
  have hh : (n:ℝ) ≤ 68 := by exact_mod_cast hn
  nlinarith

def huberGD (D : Fin n → ℝ) (B : ℝ) :=
  let median := ((List.ofFn D).mergeSort)[n/2]?.getD 0
  let T := ⌈16/3 + 5 * Real.log (200*n)⌉₊
  (fun x => x - score B D x / (2*n))^[T] median

/-- Laplace survival probability, with the hard zero-margin check. -/
def pass (ε δ γ : ℝ) :=
  let z := ε/2 * (2-γ) + Real.log (4/δ)
  if γ = 0 then 0 else if 0 ≤ z then Real.exp (-z)/2 else 1 - Real.exp z/2

theorem pass_bounds (ε δ γ : ℝ) : 0 ≤ pass ε δ γ ∧ pass ε δ γ ≤ 1 := by
  unfold pass
  dsimp only
  split
  · norm_num
  split
  · rename_i h
    have hh := Real.exp_le_one_iff.mpr (neg_nonpos.mpr h)
    exact ⟨by positivity,by linarith⟩
  · rename_i h
    have hh := Real.exp_le_one_iff.mpr (not_le.mp h).le
    exact ⟨by linarith, by linarith [Real.exp_pos (ε/2 * (2-γ) + Real.log (4/δ))]⟩

theorem pass_rare {ε δ γ : ℝ} (he : 0 < ε) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hg : γ ≤ 1) : pass ε δ γ ≤ δ/8 := by
  have hl := Real.log_nonneg (show 1 ≤ 4/δ by rw [le_div_iff₀ hd]; linarith)
  have hz : Real.log (4/δ) ≤ ε/2 * (2-γ) + Real.log (4/δ) := by nlinarith
  unfold pass
  dsimp only
  split
  · positivity
  rw [ite_eq_left (hl.trans hz)]
  have hh := Real.exp_le_exp.mpr (neg_le_neg hz)
  rw [Real.exp_neg (Real.log _), Real.exp_log (by positivity), inv_div] at hh
  linarith

abbrev Output := Unit ⊕ ℝ

def testRelease (p : ℝ) (ν : Measure ℝ) : Measure Output :=
  ENNReal.ofReal (1-p) • Measure.dirac (Sum.inl ()) +
    ENNReal.ofReal p • ν.map Sum.inr

theorem release_prob {p : ℝ} (h : 0 ≤ p ∧ p ≤ 1) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (testRelease p ν) := by
  constructor
  simp [testRelease,Measure.map_apply measurable_inr,← ENNReal.ofReal_add (sub_nonneg.mpr h.2) h.1]

theorem rare_close {p q δ ε : ℝ} (he : 0 ≤ ε) (hp : 0 ≤ p ∧ p ≤ 1)
    (hq : 0 ≤ q ∧ q ≤ 1) (hp' : p ≤ δ) (hq' : q ≤ δ)
    (ν ξ : Measure ℝ) [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ] :
    EpsDeltaClose (testRelease p ν) (testRelease q ξ) ε δ := by
  have := release_prob hp ν
  intro s hs
  have h1 : 1 ≤ ENNReal.ofReal (Real.exp ε) := by
    simpa using ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr he)
  apply le_trans _ (add_le_add_left (le_mul_of_one_le_left' h1) _)
  by_cases h : (Sum.inl () : Output) ∈ s
  · apply (prob_le_one).trans
    have hh : ENNReal.ofReal (1-q) ≤ testRelease q ξ s := by
      simp [testRelease,Measure.dirac_apply' _ hs,h]
    apply le_trans _ (add_le_add_left hh _)
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hq.2) (hp.1.trans hp')]
    simpa using ENNReal.ofReal_le_ofReal (show 1 ≤ 1-q+δ by linarith)
  · apply le_trans _ (le_add_left le_rfl)
    simp only [testRelease,add_apply,smul_apply,Measure.dirac_apply' _ hs,
      Set.indicator_of_notMem h,smul_eq_mul,mul_zero,zero_add,Measure.map_apply measurable_inr hs]
    exact (mul_le_of_le_one_right' prob_le_one).trans (ENNReal.ofReal_le_ofReal hp')

def huberPTR (B ε δ : ℝ) (D : Fin n → ℝ) :=
  let x := huberGD D B
  let τ := (8.1*B/n) / min (ε/2/(5*Real.sqrt (Real.log (4/δ)))) (Real.sqrt (ε/2)/2)
  testRelease (pass ε δ (margin D B x)) (gaussianReal x (τ^2).toNNReal)

theorem huberPTR_small_private {ε δ : ℝ} (B : ℝ) (he : 0 < ε) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hn : n ≤ 68) : ProbApproxDP (huberPTR (n := n) B ε δ) HammingAdj ε δ := by
  have hp (D : Fin n → ℝ) : pass ε δ (margin D B (huberGD D B)) ≤ δ :=
    (pass_rare he hd hd' (margin_small _ _ _ hn)).trans (by linarith)
  exact ⟨fun _ => release_prob (pass_bounds _ _ _) _,he.le,hd.le,fun D D' _ =>
    rare_close he.le (pass_bounds _ _ _) (pass_bounds _ _ _) (hp D) (hp D') _ _⟩

theorem certified_gaussian {B ρ : ℝ} (hb : 0 < B) (hn : 64 ≤ n) (hr : 0 < ρ)
    {v : ℝ≥0} (hv : v ≠ 0) (hvar : (8.02 * B / n)^2 / (2*ρ) ≤ (v:ℝ)) :
    ProbZCDP (gaussianMech (fun D : Fin n → ℝ => huberGD D B) v)
      (fun D E => HammingAdj D E ∧ 0 < margin D B (huberGD D B) ∧
        0 < margin E B (huberGD E B)) ρ := by
  refine ⟨fun _ => inferInstance, hr.le, gaussianMech_zcdp (by positivity) hr ?_ hv hvar⟩
  rintro D E ⟨ha,hD,hE⟩
  unfold margin at hD hE
  split at hD
  · linarith
  rename_i hd
  split at hE
  · linarith
  rename_i he
  push Not at hd he
  rw [← Real.norm_eq_abs, norm_sub_rev]
  exact certified_stability ha hb hn (pin_inliers D hb _ hd.2.2) hd.2.1 he.2.1

/-- One step at a public center, as distinct from the private median initialization. -/
def step (B c : ℝ) (D : Fin n → ℝ) := c - score B D c / (2*n)

theorem step_gaussian {B ρ : ℝ} (c : ℝ) (hb : 0 < B) (hn : 0 < n) (hr : 0 < ρ)
    {v : ℝ≥0} (hv : v ≠ 0) (hvar : (B / n)^2 / (2*ρ) ≤ (v:ℝ)) :
    ProbZCDP (gaussianMech (step (n := n) B c) v) HammingAdj ρ := by
  refine ⟨fun _ => inferInstance, hr.le, gaussianMech_zcdp (by positivity) hr ?_ hv hvar⟩
  intro D E ha
  have hs : ‖score B D c - score B E c‖ ≤ 2*B :=
    replace_sum ha (fun u => clip B (c-u)) (by positivity) fun a b =>
      (norm_sub_le _ _).trans (by linarith [clip_norm hb.le (c-a), clip_norm hb.le (c-b)])
  unfold step
  rw [sub_sub_sub_cancel_left, ← sub_div, abs_div, abs_of_pos (by positivity : 0 < (2:ℝ)*n),
    ← Real.norm_eq_abs,norm_sub_rev,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) n)]

theorem no_zcdp_support_gap {X Y : Type} [MeasurableSpace Y] {M : X → Measure Y}
    {R : X → X → Prop} {x y : X} (h : R x y) {s : Set Y} (hx : M x s ≠ 0)
    (hy : M y s = 0) (ρ : ℝ) : ¬ ProbZCDP M R ρ := by
  intro hp
  have hd := hp.2.2 x y h 2 (by norm_num)
  rw [renyiDiv_of_not_ac (r := 2) (by norm_num) (fun ha => hx (ha hy))] at hd
  exact ENNReal.ofReal_ne_top (top_unique hd)

theorem affine_score (A W : V d ≃ₗ[ℝ] V d) (t x : V d) (D : Fin n → V d) (B : ℝ) :
    score B (fun i => (A.symm.trans W) (A (D i) + t)) ((A.symm.trans W) (A x + t)) =
      score B (fun i => W (D i)) (W x) := by
  unfold score
  apply sum_congr rfl
  intro i _
  simp [← map_sub]

theorem huberGD_constant {B : ℝ} (a : ℝ) (hb : 0 ≤ B) (hn : 0 < n) :
    huberGD (fun _ : Fin n => a) B = a := by
  have he : (List.replicate n a).mergeSort = List.replicate n a :=
    List.perm_replicate.mp (List.mergeSort_perm _ _)
  unfold huberGD
  rw [List.ofFn_const,he,List.getElem?_replicate_of_lt (by omega)]
  apply Function.iterate_fixed
  simp [score,clip,hb]

section SpecAuditWitnesses

theorem zero_rejected (ε δ : ℝ) :
    ¬ ProbApproxDP (fun _ : Fin 64 → ℝ => (0 : Measure ℝ)) HammingAdj ε δ := by
  intro h
  simpa using (h.1 0).measure_univ

theorem deterministic_rejected (hn : 0 < n) (ε : ℝ) {δ : ℝ} (hd : δ < 1) :
    ¬ ProbApproxDP (fun D : Fin n → ℝ => Measure.dirac (avg D)) HammingAdj ε δ := by
  let i : Fin n := ⟨0,hn⟩
  have h : avg (0 : Fin n → ℝ) ≠ avg (Function.update (0 : Fin n → ℝ) i 1) := by
    simp [avg,Function.update_apply , eq_comm,hn.ne']
  intro hp
  exact deterministic_not_approxDP (hammingAdj_update _ i _) h ε hd hp.2.2.2

theorem pure_rejected (M : (Fin 64 → ℝ) → Measure ℝ)
    (h : ∀ μ : ℝ, ENNReal.ofReal (3/4) ≤ M (fun _ => μ) (Set.Icc (μ-1) (μ+1))) :
    ¬ ProbApproxDP M HammingAdj 1 0 := by
  intro hp
  obtain ⟨μ,hμ⟩ := pure_range_barrier hp one_pos
  exact (hμ _).not_ge (h μ)

theorem scatter_witness (M : (Fin 100 → Fin 2 → ℝ) → Measure ℝ)
    (h : ∀ D, IsProbabilityMeasure (M D)) :
    9/20 ≤ scatterFailure M (1/1000) 1 3 ∨ 9/20 ≤ scatterFailure M (1/1000) 6 3 := by
  have g := scatter_two_point M h (by norm_num : (0:ℝ) < 1/1000) (by norm_num) (by norm_num) (by norm_num : (1:ℝ) ≤ 3)
  rw [show (2:ℝ)*3 = 6 by norm_num] at g
  exact g

theorem block_witness :
    ProbApproxDP (chooseBlock (b := 16) (avg (m := 64) (H := ℝ))) HammingAdj 0 (1/16) ∧
    ¬ ProbApproxDP (chooseBlock (b := 16) (avg (m := 64) (H := ℝ))) HammingAdj 0 0 := by
  constructor
  · simpa using chooseBlock_private (avg (m := 64) (H := ℝ)) (by decide : 0 < 16)
  intro h
  obtain ⟨μ,hμ⟩ := pure_range_barrier h one_pos
  specialize hμ (fun _ => μ)
  rw [chooseBlock_apply _ _ measurableSet_Icc] at hμ
  have he (j : Fin 16) : avg (block (m := 64) (fun _ => μ) j) = μ := by
    simp [avg,block]
  have hm : μ ∈ Set.Icc (μ-1) (μ+1) := ⟨by linarith, by linarith⟩
  simp only [he,Set.indicator_of_mem hm,Pi.one_apply,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one] at hμ
  norm_num at hμ
  rw [ENNReal.inv_mul_cancel (by norm_num) (by finiteness)] at hμ
  exact hμ.not_ge (by simpa using ENNReal.ofReal_le_ofReal (by norm_num : (3:ℝ)/4 ≤ 1))

theorem step_witness :
    ProbZCDP (gaussianMech (step (n := 64) 8 3) 1) HammingAdj (1/128) := by
  exact step_gaussian _ (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num)

theorem ptr_witness :
    ProbApproxDP (huberPTR (n := 64) 64 1 (1/10)) HammingAdj 1 (1/10) ∧
    0 < pass 1 (1/10) (margin (0 : Fin 64 → ℝ) 64 (huberGD (0 : Fin 64 → ℝ) 64)) := by
  refine ⟨huberPTR_small_private _ (by norm_num) (by norm_num) (by norm_num) (by decide),?_⟩
  rw [show huberGD (0 : Fin 64 → ℝ) 64 = 0 from huberGD_constant 0 (by norm_num) (by decide)]
  have h : margin (0 : Fin 64 → ℝ) 64 0 = 16/17 := by
    norm_num [margin,pin,weight,score,clip]
  rw [h]
  have hl := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4/(1/10))
  unfold pass
  dsimp only
  rw [ite_eq_right (by norm_num : (16:ℝ)/17 ≠ 0),ite_eq_left (by linarith)]
  positivity

theorem affine_witness (D : Fin 3 → ℝ) :
    avg (fun i => -D i + 7) = -avg D + 7 := by
  simpa using avg_affine (by decide : 0 < 3) (LinearEquiv.neg ℝ) 7 D

end SpecAuditWitnesses

/-- Standardize the scalar spike by dividing by a and multiplying by p^(-1/2). -/
def normalizedMoment (p a k : ℝ) :=
  ∑ i : Atom 1, mass p i * |(spike a i 0 / a) * p ^ (-(1:ℝ)/2)| ^ k

theorem normalized_eq {p a k : ℝ} (hp : 0 < p) (ha : 0 < a) (hk : 0 < k) :
    normalizedMoment p a k = p ^ (1-k/2) := by
  have he (z : ℝ) : |p ^ z| = p ^ z := abs_of_pos (by positivity)
  have he' : 1-k/2 = 1 + (-(1:ℝ)/2)*k := by ring
  rw [he',Real.rpow_add hp,Real.rpow_one,Real.rpow_mul hp.le]
  simp [normalizedMoment,Fintype.sum_option,Fintype.sum_prod_type,spike,mass,
    Real.zero_rpow hk.ne',ha.ne',neg_div]
  ring_nf
  rw [he]

def hardMass (C k : ℝ) := (C/2) ^ (-(2*k/(k-2)))

theorem hardMass_identity {C k : ℝ} (hc : 2 ≤ C) (hk : 2 < k) :
    hardMass C k ^ (1-k/2) = (C/2)^k := by
  unfold hardMass
  rw [← Real.rpow_mul (by linarith : 0 ≤ C/2)]
  congr 1
  field_simp [show k-2 ≠ 0 by linarith]
  ring

theorem background_edge {C k t : ℝ} (hc : 2 ≤ C) (hk : 2 < k) (ht : 0 < t) :
    (C/2)^k < hardMass C k ^ (1-k/2) + t := by
  rw [hardMass_identity hc hk]
  linarith

theorem scatter_higher (M : (Fin n → Fin 1 → ℝ) → Measure ℝ)
    (hM : ∀ D, IsProbabilityMeasure (M D)) {C k L : ℝ} (hC : 2 ≤ C)
    (hk : 2 < k) (hL : 1 ≤ L) (hn : (n:ℝ) ≤ (C/2)^(2*k/(k-2)) / 10) :
    let p := hardMass C k
    0 < p ∧ p ≤ 1 ∧ ∃ a : ℝ, 0 < a ∧ normalizedMoment p a 2 = 1 ∧
      normalizedMoment p a k = (C/2)^k ∧ 9/20 ≤ scatterFailure M p a L := by
  intro p
  have h : 1 ≤ (C/2)^(2*k/(k-2)) :=
    Real.one_le_rpow (by linarith) (div_nonneg (by linarith) (by linarith))
  have he : p = ((C/2)^(2*k/(k-2)))⁻¹ := Real.rpow_neg (by linarith) _
  have hp : 0 < p := by rw [he]; exact inv_pos.mpr (by linarith)
  have hp' : p ≤ 1 := by rw [he]; exact inv_le_one_of_one_le₀ h
  have hn' : n*p ≤ 1/10 := by
    rw [he,← div_eq_mul_inv,div_le_iff₀ (by linarith)]
    linarith
  refine ⟨hp,hp',?_⟩
  obtain ⟨a,ha,hf⟩ : ∃ a : ℝ, 0 < a ∧ 9/20 ≤ scatterFailure M p a L := by
    rcases scatter_two_point M hM hp hp' hn' hL with h1|h2
    · exact ⟨1,one_pos,h1⟩
    · exact ⟨2*L,by linarith,h2⟩
  refine ⟨a,ha,?_,?_,hf⟩
  · rw [normalized_eq hp ha (by norm_num)]
    norm_num
  · rw [normalized_eq hp ha (by linarith)]
    exact hardMass_identity hC hk

/-! ### A scalar PTR variant with a densest-interval initialization -/

def coreRows (B : ℝ) (D : Fin n → ℝ) (a : ℝ) :=
  univ.filter fun i => ‖a - D i‖ ≤ B/8

/-- Scan all possible left endpoints, retaining the earlier row on a tie. -/
def scanCenter (B : ℝ) (D : Fin n → ℝ) (l : List (Fin n)) :=
  l.foldr (fun i a => if (coreRows B D a).card ≤ (coreRows B D (D i + B/8)).card
    then D i + B/8 else a) 0

def seedCenter (B : ℝ) (D : Fin n → ℝ) := scanCenter B D (List.finRange n)

theorem scanCenter_max (B : ℝ) (D : Fin n → ℝ) (j : Fin n) (l : List (Fin n)) (hj : j ∈ l) :
    (coreRows B D (D j + B/8)).card ≤ (coreRows B D (scanCenter B D l)).card := by
  induction l with
  | nil => simp at hj
  | cons i l ih =>
    rw [show scanCenter B D (i::l) = if (coreRows B D (scanCenter B D l)).card ≤
      (coreRows B D (D i + B/8)).card then D i + B/8 else scanCenter B D l from rfl]
    rcases List.mem_cons.mp hj with rfl | hj
    · split
      · exact le_rfl
      · exact le_of_not_ge (by assumption)
    · split
      · exact (ih hj).trans (by assumption)
      · exact ih hj

theorem coreRows_measurable (B : ℝ) {a : (Fin n → ℝ) → ℝ} (ha : Measurable a) :
    Measurable fun D => (coreRows B D (a D)).card := by
  simp only [coreRows,Finset.card_filter]
  apply Finset.measurable_fun_sum
  intro i _
  exact Measurable.ite (measurableSet_le ((ha.sub (measurable_pi_apply i)).norm)
    measurable_const) measurable_const measurable_const

theorem scanCenter_measurable (B : ℝ) (l : List (Fin n)) :
    Measurable fun D => scanCenter B D l := by
  induction l with
  | nil => exact measurable_const
  | cons i l ih =>
    have hi : Measurable fun D : Fin n → ℝ => D i + B/8 := by fun_prop
    exact Measurable.ite (measurableSet_le (coreRows_measurable B ih)
      (coreRows_measurable B hi)) hi ih

def occupancy (B : ℝ) (D : Fin n → ℝ) : ℝ := (coreRows B D (seedCenter B D)).card

theorem occupancy_max (B : ℝ) (D : Fin n → ℝ) (a : ℝ) :
    ((coreRows B D a).card : ℝ) ≤ occupancy B D := by
  unfold occupancy
  apply Nat.cast_le.mpr
  by_cases h : (coreRows B D a).Nonempty
  · obtain ⟨j,hj,hmin⟩ := exists_min_image _ D h
    apply le_trans _ (scanCenter_max B D j (List.finRange n) (by simp))
    apply card_le_card
    intro i hi
    have hij := hmin i hi
    have hj' := (mem_filter.mp hj).2
    have hi' := (mem_filter.mp hi).2
    rw [Real.norm_eq_abs,abs_le] at hj' hi'
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith
  · simp [not_nonempty_iff_eq_empty.mp h]

def ptrMargin (B : ℝ) (D : Fin n → ℝ) :=
  if n < 64 then 0 else max (occupancy B D - 7*n/8) 0

theorem occupancy_change (B : ℝ) {D E : Fin n → ℝ} (h : HammingAdj D E) :
    occupancy B D ≤ occupancy B E + 1 := by
  let a := seedCenter B D
  let s := univ.filter fun i => D i ≠ E i
  have hc : s.card ≤ 1 := h
  have hs : coreRows B D a ⊆ coreRows B E a ∪ s := by
    intro i hi
    by_cases he : D i = E i
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,he ▸ (mem_filter.mp hi).2⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,he⟩)
  apply le_trans _ (add_le_add_left (occupancy_max B E a) 1)
  unfold occupancy
  exact_mod_cast (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left hc _))

theorem ptrMargin_lipschitz (B : ℝ) {D E : Fin n → ℝ} (h : HammingAdj D E) :
    |ptrMargin B D - ptrMargin B E| ≤ 1 := by
  unfold ptrMargin
  split
  · norm_num
  apply (abs_max_sub_max_le_abs _ _ _).trans
  rw [abs_le]
  constructor <;> linarith [occupancy_change B h, occupancy_change B (hammingAdj_symm h)]

variable {B : ℝ} {D E : Fin n → ℝ}

theorem ptr_cert (h : 0 < ptrMargin B D) :
    64 ≤ n ∧ 7*(n:ℝ)/8 ≤ occupancy B D := by
  unfold ptrMargin at h
  split at h
  · linarith
  rename_i hn
  exact ⟨le_of_not_gt hn, by rcases lt_max_iff.mp h with h | h <;> linarith⟩

/-- Full gradient step with the empirical loss normalized by the sample size. -/
def fullStep (B : ℝ) (D : Fin n → ℝ) (x : ℝ) := x - score B D x / n

def finiteHuber (B : ℝ) (D : Fin n → ℝ) :=
  (fullStep B D)^[Nat.clog 2 (200*n)] (seedCenter B D)

theorem core_sum_bound (h : 0 < ptrMargin B D) (f : Fin n → ℝ)
    {r s : ℝ} (hrs : r ≤ s) (hi : ∀ i ∈ coreRows B D (seedCenter B D), ‖f i‖ ≤ r)
    (ho : ∀ i, ‖f i‖ ≤ s) :
    ‖∑ i, f i‖ ≤ n * (7*r+s)/8 := by
  let t := coreRows B D (seedCenter B D)
  have hc : 7*(n:ℝ)/8 ≤ t.card := (ptr_cert h).2
  have ha := sum_le_card_nsmul t (fun i => ‖f i‖) r hi
  have hb := sum_le_card_nsmul (univ \ t) (fun i => ‖f i‖) s (fun i _ => ho i)
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_sub (show t.card ≤ n by simpa using card_le_univ t)] at hb
  rw [nsmul_eq_mul] at ha
  apply (norm_sum_le _ _).trans
  rw [← sum_sdiff (subset_univ t)]
  nlinarith [mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hrs)]

theorem fullStep_contract (hb : 0 < B) (h : 0 < ptrMargin B D) {x y : ℝ}
    (hx : ‖x - seedCenter B D‖ ≤ 3*B/8) (hy : ‖y - seedCenter B D‖ ≤ 3*B/8) :
    ‖fullStep B D x - fullStep B D y‖ ≤ ‖x-y‖/8 := by
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by have := (ptr_cert h).1; omega)
  let f := fun i => x-y - (clip B (x-D i) - clip B (y-D i))
  have hi (z : ℝ) (hz : ‖z - seedCenter B D‖ ≤ 3*B/8)
      (i) (hi : i ∈ coreRows B D (seedCenter B D)) : clip B (z-D i) = z-D i := by
    have := norm_sub_le_norm_sub_add_norm_sub z (seedCenter B D) (D i)
    exact ite_eq_left (by linarith [(mem_filter.mp hi).2] : ‖z-D i‖ ≤ B)
  have hs := core_sum_bound h f (norm_nonneg (x-y)) (by
    intro i hit
    simp [f, hi x hx i hit, hi y hy i hit]) (by
    intro i
    have hf := clip_firm hb.le (x-D i) (y-D i)
    rw [sub_sub_sub_cancel_right, Real.inner_apply] at hf
    simp only [f,Real.norm_eq_abs,sq_abs] at hf ⊢
    apply le_of_sq_le_sq _ (abs_nonneg _)
    rw [sq_abs,sq_abs]
    nlinarith [sq_nonneg (clip B (x-D i) - clip B (y-D i))])
  have he : fullStep B D x - fullStep B D y = (∑ i, f i) / n := by
    simp only [fullStep,score,f,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
    ring
  rw [he,norm_div,Real.norm_of_nonneg hn.le,div_le_iff₀ hn]
  linarith

theorem fullStep_residual (B x : ℝ) (D : Fin n → ℝ) :
    ‖fullStep B D x - x‖ = ‖score B D x‖ / n := by
  simp [fullStep,norm_div]

theorem finiteHuber_certified (hb : 0 < B) (h : 0 < ptrMargin B D) :
    n ≤ 2 * (inliers B D (finiteHuber B D)).card ∧
    ‖score B D (finiteHuber B D)‖ ≤ B/200 := by
  obtain ⟨hn,hc⟩ := ptr_cert h
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let a := seedCenter B D
  let u := fun t : ℕ => (fullStep B D)^[t] a
  have hu (t : ℕ) : u (t+1) = fullStep B D (u t) := Function.iterate_succ_apply' _ _ _
  have h0 : ‖fullStep B D a - a‖ ≤ B/4 := by
    rw [fullStep_residual,div_le_iff₀ hn']
    have hs := core_sum_bound h (fun i => clip B (a-D i)) (show B/8 ≤ B by linarith)
      (by
        intro i hi
        have hi' : ‖a-D i‖ ≤ B/8 := (mem_filter.mp hi).2
        rw [clip,ite_eq_left (show ‖a-D i‖ ≤ B by linarith)]
        exact hi') (fun i => clip_norm hb.le _)
    exact hs.trans (by nlinarith)
  have hball (t : ℕ) : ‖u t - a‖ ≤ 3*B/8 := by
    induction t with
    | zero => simp [u]; positivity
    | succ t ih =>
      rw [hu]
      apply (norm_sub_le_norm_sub_add_norm_sub _ (fullStep B D a) _).trans
      have hh := fullStep_contract hb h ih (show ‖a - seedCenter B D‖ ≤ 3*B/8 by
        rw [show seedCenter B D = a from rfl,sub_self,norm_zero]; positivity)
      linarith
  have hdec (t : ℕ) : ‖u (t+1) - u t‖ * 2^t ≤ B := by
    induction t with
    | zero => simpa [u] using h0.trans (show B/4 ≤ B by linarith)
    | succ t ih =>
      have hh := fullStep_contract hb h (hball (t+1)) (hball t)
      rw [← hu, ← hu] at hh
      rw [pow_succ]
      nlinarith [mul_le_mul_of_nonneg_right hh (show (0:ℝ) ≤ 2^t by positivity),
        mul_nonneg (norm_nonneg (u (t+1)-u t)) (show (0:ℝ) ≤ 2^t by positivity)]
  let T := Nat.clog 2 (200*n)
  change n ≤ 2 * (inliers B D (u T)).card ∧ ‖score B D (u T)‖ ≤ B/200
  constructor
  · have hs : coreRows B D a ⊆ inliers B D (u T) := by
      intro i hi
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have hi' : ‖a-D i‖ ≤ B/8 := (mem_filter.mp hi).2
      linarith [hball T, norm_sub_le_norm_sub_add_norm_sub (u T) a (D i)]
    have hl : occupancy B D ≤ ((inliers B D (u T)).card : ℝ) := Nat.cast_le.mpr (card_le_card hs)
    exact_mod_cast (show (n:ℝ) ≤ 2 * (inliers B D (u T)).card by linarith)
  · have ht : 200*(n:ℝ) ≤ 2^T := by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (200*n)
    have hh := (mul_le_mul_of_nonneg_left ht (norm_nonneg _)).trans (hdec T)
    rw [hu, fullStep_residual, ← mul_assoc, div_mul_eq_mul_div, div_mul_cancel₀ _ hn'.ne'] at hh
    linarith

theorem finiteHuber_stable (hb : 0 < B) (h : HammingAdj D E)
    (hd : 0 < ptrMargin B D) (he : 0 < ptrMargin B E) :
    |finiteHuber B D - finiteHuber B E| ≤ 8.02 * B / n := by
  obtain ⟨hi,hx⟩ := finiteHuber_certified hb hd
  rw [← Real.norm_eq_abs,norm_sub_rev]
  exact certified_stability h hb (ptr_cert hd).1 hi hx (finiteHuber_certified hb he).2

/-- Logistic test with a hard abort outside the certified region. -/
def ptrOdds (t δ g : ℝ) := δ * Real.exp (t * (g-1))

def ptrPass (t δ g : ℝ) :=
  if 0 < g then ptrOdds t δ g / (1 + ptrOdds t δ g) else 0

variable {t δ ρ : ℝ}

theorem ptrPass_bounds (hd : 0 < δ) (t g : ℝ) :
    0 ≤ ptrPass t δ g ∧ ptrPass t δ g ≤ 1 := by
  unfold ptrPass ptrOdds
  split
  · exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
  · norm_num

theorem ptrPass_rare (ht : 0 < t) (hd : 0 < δ) {g : ℝ} (hg : g ≤ 1) :
    ptrPass t δ g ≤ δ := by
  unfold ptrPass ptrOdds
  split
  · apply (div_le_self (by positivity) (by simp; positivity)).trans
    exact mul_le_of_le_one_right hd.le (Real.exp_le_one_iff.mpr (by nlinarith))
  · exact hd.le

theorem ptrOdds_change (ht : 0 < t) (hd : 0 < δ) {a b : ℝ} (h : a-b ≤ 1) :
    ptrOdds t δ a ≤ Real.exp t * ptrOdds t δ b := by
  unfold ptrOdds
  rw [mul_left_comm,← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hd.le

theorem ptrPass_ratios (ht : 0 < t) (hd : 0 < δ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (h : |a-b| ≤ 1) :
    ptrPass t δ a ≤ Real.exp t * ptrPass t δ b ∧
    1 - ptrPass t δ a ≤ Real.exp t * (1 - ptrPass t δ b) := by
  have hu : 0 < ptrOdds t δ a := by unfold ptrOdds; positivity
  have hv : 0 < ptrOdds t δ b := by unfold ptrOdds; positivity
  have h1 := Real.one_le_exp_iff.mpr ht.le
  have hab := ptrOdds_change ht hd (abs_le.mp h).2
  have hba := ptrOdds_change ht hd (show b-a ≤ 1 by linarith [(abs_le.mp h).1])
  rw [ptrPass,ptrPass,ite_eq_left ha,ite_eq_left hb]
  constructor
  · rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hab,mul_le_mul_of_nonneg_right h1 (mul_pos hu hv).le]
  · field_simp
    linarith

theorem ptr_mix {p q g : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (hg : 0 ≤ g)
    (htest : p ≤ Real.exp t * q ∧ 1-p ≤ Real.exp t * (1-q))
    {ν ξ : Measure ℝ} (h : EpsDeltaClose ν ξ g δ) :
    EpsDeltaClose (testRelease p ν) (testRelease q ξ) (t+g) δ := by
  intro s hs
  have hq := ENNReal.ofReal_le_ofReal htest.1
  have hf := ENNReal.ofReal_le_ofReal htest.2
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le] at hq hf
  have hf' : ENNReal.ofReal (1-p) ≤ ENNReal.ofReal (Real.exp (t+g)) * ENNReal.ofReal (1-q) :=
    hf.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))) _)
  simp only [testRelease,add_apply,smul_apply,smul_eq_mul,Measure.map_apply measurable_inr hs]
  rw [mul_add,add_assoc]
  apply add_le_add
  · rw [← mul_assoc]
    exact mul_le_mul_left hf' _
  · apply (mul_le_mul_right (h _ (measurable_inr hs)) _).trans
    rw [mul_add]
    apply add_le_add
    · rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
      apply (mul_le_mul_left hq _).trans
      exact le_of_eq (by ac_rfl)
    · exact mul_le_of_le_one_left' (by simpa using ENNReal.ofReal_le_ofReal hp.2)

/-- The Gaussian variance uses the certified replacement sensitivity. -/
def ptrVar (n : ℕ) (B ρ : ℝ) := ((8.02 * B / n)^2 / (2*ρ)).toNNReal

def huberPTR_all_n (B t ρ δ : ℝ) (D : Fin n → ℝ) :=
  testRelease (ptrPass t δ (ptrMargin B D)) (gaussianReal (finiteHuber B D) (ptrVar n B ρ))

def ptrEpsilon (t ρ δ : ℝ) := t + (ρ + 2 * Real.sqrt (ρ * Real.log (1/δ)))

theorem huberPTR_all_n_private (hn : 0 < n) (hb : 0 < B) (ht : 0 < t)
    (hr : 0 < ρ) (hd : 0 < δ) (hd' : δ < 1) :
    ProbApproxDP (huberPTR_all_n (n := n) B t ρ δ) HammingAdj (ptrEpsilon t ρ δ) δ := by
  let R := fun D E : Fin n → ℝ => HammingAdj D E ∧ 0 < ptrMargin B D ∧ 0 < ptrMargin B E
  have hz : ProbZCDP (gaussianMech (finiteHuber (n := n) B) (ptrVar n B ρ)) R ρ := by
    have hv : 0 < (8.02 * B / n)^2 / (2*ρ) := by positivity
    refine ⟨fun _ => inferInstance, hr.le, gaussianMech_zcdp (Δ := 8.02 * B / n)
      (by positivity) hr (fun _ _ h => finiteHuber_stable hb h.1 h.2.1 h.2.2)
      (Real.toNNReal_pos.mpr hv).ne' ?_⟩
    exact le_of_eq (Real.coe_toNNReal _ hv.le).symm
  have hg := EuclideanClustering.Gaussian.probZCDP_to_probApproxDP hr hd hd' hz
  have he : 0 ≤ ptrEpsilon t ρ δ := by unfold ptrEpsilon; positivity
  refine ⟨fun _ => release_prob (ptrPass_bounds hd _ _) _,he,hd.le,?_⟩
  intro D E ha
  have hl := ptrMargin_lipschitz B ha
  by_cases h : ptrMargin B D ≤ 1 ∧ ptrMargin B E ≤ 1
  · exact rare_close he (ptrPass_bounds hd _ _) (ptrPass_bounds hd _ _)
      (ptrPass_rare ht hd h.1) (ptrPass_rare ht hd h.2) _ _
  · have hh : 0 < ptrMargin B D ∧ 0 < ptrMargin B E := by
      rw [abs_le] at hl
      constructor <;> by_contra! h' <;> exact h ⟨by linarith, by linarith⟩
    exact ptr_mix (ptrPass_bounds hd _ _) hg.2.1 (ptrPass_ratios ht hd hh.1 hh.2 hl)
      (hg.2.2.2 D E ⟨ha,hh⟩)

theorem finiteHuber_measurable (B : ℝ) : Measurable (finiteHuber (n := n) B) := by
  have hm (k : ℕ) : Measurable fun D : Fin n → ℝ => (fullStep B D)^[k] (seedCenter B D) := by
    induction k with
    | zero => exact scanCenter_measurable B _
    | succ k ih =>
      simp only [Function.iterate_succ_apply',fullStep,score]
      apply ih.sub
      apply Measurable.div_const
      apply Finset.measurable_fun_sum
      intro i _
      have hx := ih.sub (measurable_pi_apply i)
      unfold clip
      exact Measurable.ite (measurableSet_le hx.norm measurable_const) hx
        ((measurable_const.div hx.norm).smul hx)
  exact hm _

theorem huberPTR_measurable (B t ρ δ : ℝ) :
    Measurable (huberPTR_all_n (n := n) B t ρ δ) := by
  have hc : Measurable (occupancy (n := n) B) :=
    (measurable_of_countable (fun k : ℕ => (k:ℝ))).comp
      (coreRows_measurable B (scanCenter_measurable B (List.finRange n)))
  have hm : Measurable (ptrMargin (n := n) B) := by
    unfold ptrMargin
    split <;> fun_prop
  have hp : Measurable fun D : Fin n → ℝ => ptrPass t δ (ptrMargin B D) := by
    unfold ptrPass ptrOdds
    apply Measurable.ite (measurableSet_lt measurable_const hm) _ measurable_const
    fun_prop
  have hg : Measurable fun D : Fin n → ℝ => gaussianReal (finiteHuber B D) (ptrVar n B ρ) :=
    measurable_gaussianReal.comp ((finiteHuber_measurable B).prodMk measurable_const)
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp only [huberPTR_all_n,testRelease,add_apply,smul_apply,smul_eq_mul,
    Measure.map_apply measurable_inr hs]
  exact (((measurable_const.sub hp).ennreal_ofReal).mul measurable_const).add
    (hp.ennreal_ofReal.mul ((Measure.measurable_coe (measurable_inr hs)).comp hg))

/-- Public calibration for any requested positive epsilon. -/
def ptrRho (ε δ : ℝ) := min (ε/4) ((ε/8)^2 / Real.log (1/δ))

theorem huberPTR_calibrated_private {ε : ℝ} (hn : 0 < n) (hb : 0 < B)
    (he : 0 < ε) (hd : 0 < δ) (hd' : δ < 1) :
    ProbApproxDP (huberPTR_all_n (n := n) B (ε/2) (ptrRho ε δ) δ) HammingAdj ε δ := by
  have hl := Real.log_pos (one_lt_one_div hd hd')
  have hr : 0 < ptrRho ε δ := by unfold ptrRho; positivity
  have h := huberPTR_all_n_private hn hb (half_pos he) hr hd hd'
  refine ⟨h.1,he.le,hd.le,h.2.2.2.mono ?_ le_rfl⟩
  have hh : Real.sqrt (ptrRho ε δ * Real.log (1/δ)) ≤ ε/8 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, (le_div_iff₀ hl).mp (min_le_right _ _)⟩
  unfold ptrEpsilon
  linarith [show ptrRho ε δ ≤ ε/4 from min_le_left _ _]

/-! ### Known-scale finite-variance accuracy -/

def sampleEnergy (μ : ℝ) (D : Fin n → ℝ) :=
  (∑ i, (μ - D i))^2 + ∑ i, (μ - D i)^2

def iidReal (P : Measure ℝ) (n : ℕ) := Measure.pi (fun _ : Fin n => P)

theorem energy_moment {P : Measure ℝ} [IsProbabilityMeasure P] {μ : ℝ}
    (hf : MemLp (fun x => μ-x) 2 P) (hz : ∫ x, μ-x ∂P = 0) :
    Integrable (sampleEnergy (n := n) μ) (iidReal P n) ∧
    (∫ D, sampleEnergy μ D ∂iidReal P n) = 2*n * ∫ x, (μ-x)^2 ∂P := by
  let Q := fun _ : Fin n => P
  let f := fun x => μ-x
  let X := fun i : Fin n => f ∘ (Function.eval i : (Fin n → ℝ) → ℝ)
  have he (i) := measurePreserving_eval Q i
  have hx (i) : MemLp (X i) 2 (Measure.pi Q) := hf.comp_measurePreserving (he i)
  have hi := iIndepFun_pi (μ := Q) (X := fun _ => f) (fun _ => hf.aestronglyMeasurable.aemeasurable)
  have ht (i) : ∫ D, X i D ∂Measure.pi Q = 0 := by
    unfold X
    rw [Function.comp_def, ← integral_map (he i).measurable.aemeasurable
      (by rw [(he i).map_eq]; exact hf.aestronglyMeasurable), (he i).map_eq]
    exact hz
  have hv (i) : variance (X i) (Measure.pi Q) = ∫ x, f x ^ 2 ∂P := by
    unfold X
    rw [← variance_map (by rw [(he i).map_eq]; exact hf.aestronglyMeasurable.aemeasurable)
      (he i).measurable.aemeasurable, (he i).map_eq]
    change variance f P = _
    simp [f,variance_eq_integral hf.aestronglyMeasurable.aemeasurable,hz]
  have hl := memLp_finsetSum' univ (fun i _ => hx i)
  have ha := IndepFun.variance_sum (s := univ) (X := X) (fun i _ => hx i)
    (fun i _ l _ hil => hi.indepFun hil)
  have h0 : ∫ D, (∑ i, X i) D ∂Measure.pi Q = 0 := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ (fun i _ => (hx i).integrable (by norm_num))]
    simp [ht]
  rw [variance_eq_integral hl.aestronglyMeasurable.aemeasurable,h0] at ha
  have hs := integrable_finsetSum univ (fun i _ => (hx i).integrable_sq)
  have heq : sampleEnergy (n := n) μ =
      fun D => ((∑ i, X i) D)^2 + ∑ i, (X i D)^2 := by
    ext D
    rw [Finset.sum_apply]
    rfl
  rw [heq]
  refine ⟨hl.integrable_sq.add hs, ?_⟩
  have hh (i) : (∫ D, (X i D)^2 ∂Measure.pi Q) = ∫ x, f x ^ 2 ∂P := by
    simpa [variance_eq_integral (hx i).aestronglyMeasurable.aemeasurable,ht] using hv i
  simp only [sub_zero] at ha
  change (∫ D, ((∑ i, X i) D)^2 + ∑ i, (X i D)^2 ∂Measure.pi Q) = _
  rw [integral_add hl.integrable_sq hs,ha,integral_finsetSum _ (fun i _ => (hx i).integrable_sq)]
  simp only [hv,hh,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,f]
  ring

theorem energy_good {P : Measure ℝ} [IsProbabilityMeasure P] {μ σ : ℝ}
    (hn : 0 < n) (hσ : 0 < σ) (hf : MemLp (fun x => μ-x) 2 P)
    (hz : ∫ x, μ-x ∂P = 0) (hv : (∫ x, (μ-x)^2 ∂P) ≤ σ^2) :
    7/8 ≤ (iidReal P n).real {D | sampleEnergy μ D < 16*n*σ^2} := by
  let : IsProbabilityMeasure (iidReal P n) := by unfold iidReal; infer_instance
  obtain ⟨hi,he⟩ := energy_moment (n := n) hf hz
  have hm := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun D => show 0 ≤ sampleEnergy μ D by
      unfold sampleEnergy; positivity) hi (16*n*σ^2)
  rw [he] at hm
  have hs : MeasurableSet {D : Fin n → ℝ | 16*n*σ^2 ≤ sampleEnergy μ D} := by
    apply measurableSet_le measurable_const
    unfold sampleEnergy
    fun_prop
  rw [show {D : Fin n → ℝ | sampleEnergy μ D < 16*n*σ^2} =
    {D | 16*n*σ^2 ≤ sampleEnergy μ D}ᶜ by ext; simp,probReal_compl_eq_one_sub hs]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 16*n*σ^2 by positivity)
  linarith only [hm,mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ 2*n by positivity)]

theorem energy_core {μ L : ℝ} (hb : 0 < B) (hD : sampleEnergy μ D ≤ L^2)
    (hL : L^2 ≤ n/16 * (B/8)^2) :
    15*(n:ℝ)/16 ≤ ((coreRows B D μ).card : ℝ) := by
  let s := coreRows B D μ
  have ha : ∑ i ∈ univ \ s, (B/8)^2 ≤ ∑ i, (μ-D i)^2 := by
    refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun i _ _ => sq_nonneg (μ-D i)))
    intro i hi
    have hh : B/8 < |μ-D i| := by simpa [s,coreRows,Real.norm_eq_abs] using (mem_sdiff.mp hi).2
    simpa using pow_le_pow_left₀ (by positivity) hh.le 2
  rw [sum_const,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_sub (show s.card ≤ n by simpa using card_le_univ s)] at ha
  change 15*(n:ℝ)/16 ≤ s.card
  apply le_of_mul_le_mul_right _ (show 0 < (B/8)^2 by positivity)
  unfold sampleEnergy at hD
  linarith only [ha,hD,hL,sq_nonneg (∑ i, (μ-D i))]

theorem energy_score {μ L : ℝ} (hb : 0 < B) (hl : 0 < L)
    (hD : sampleEnergy μ D ≤ L^2) : ‖score B D μ‖ ≤ L + L^2/B := by
  have hn : 0 ≤ ∑ i, (μ-D i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  unfold sampleEnergy at hD
  have hs : ‖∑ i, (μ-D i)‖ ≤ L := by
    rw [Real.norm_eq_abs]
    exact le_of_sq_le_sq (by rw [sq_abs]; linarith) hl.le
  have ht := norm_sub_le_norm_sub_add_norm_sub (score B D μ) (∑ i, (μ-D i)) 0
  rw [sub_zero,sub_zero,norm_sub_rev] at ht
  rw [add_comm L]
  apply ht.trans (add_le_add _ hs)
  unfold score
  rw [← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply le_trans (sum_le_sum (fun i _ => show ‖μ-D i - clip B (μ-D i)‖ ≤ (μ-D i)^2 / B by
    simpa [Real.norm_eq_abs,show (2:ℝ)-1 = 1 by norm_num] using clipping_residual hb (show (1:ℝ) ≤ 2 by norm_num) (μ-D i)))
  rw [← sum_div]
  exact div_le_div_of_nonneg_right (by linarith [sq_nonneg (∑ i, (μ-D i))]) hb.le

theorem finiteHuber_error {μ L r : ℝ} (hn : 64 ≤ n) (hb : 0 < B) (hl : 0 < L)
    (hD : sampleEnergy μ D ≤ L^2) (hL : L^2 ≤ n/16 * (B/8)^2)
    (hr : r < B/2) (he : L + L^2/B + B/200 ≤ n*r/2) :
    (n:ℝ)/16 ≤ ptrMargin B D ∧ ‖finiteHuber B D - μ‖ ≤ r := by
  have hc := energy_core hb hD hL
  have hm : (n:ℝ)/16 ≤ ptrMargin B D := by
    rw [ptrMargin,ite_eq_right (not_lt.mpr hn)]
    exact le_max_of_le_left (by linarith [occupancy_max B D μ])
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hy := (finiteHuber_certified hb (lt_of_lt_of_le (by positivity) hm)).2
  have hi : coreRows B D μ ⊆ inliers B D μ := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,by linarith [(mem_filter.mp hi).2]⟩
  have hcount : (n:ℝ)/2 ≤ (inliers B D μ).card := by
    have : ((coreRows B D μ).card : ℝ) ≤ (inliers B D μ).card := Nat.cast_le.mpr (card_le_card hi)
    linarith
  refine ⟨hm,?_⟩
  have hg := (score_growth hb D μ (finiteHuber B D)).trans (norm_sub_le _ _)
  have hh := mul_le_mul_of_nonneg_right hcount
    (le_min (norm_nonneg (finiteHuber B D - μ)) (by positivity : 0 ≤ B/2))
  have hm' : min ‖finiteHuber B D - μ‖ (B/2) ≤ r := by
    apply le_of_mul_le_mul_left _ hn'
    linarith only [hh,hg,hy,energy_score hb hl hD,he]
  exact (min_le_iff.mp hm').resolve_right (not_le.mpr hr)

def accurateValues (μ r : ℝ) : Set Output :=
  Sum.inr '' {x : ℝ | ‖x-μ‖ ≤ 2*r}

theorem ptrPass_high (ht : 0 < t) (hd : 0 < δ) {g : ℝ} (hg : (n:ℝ)/16 ≤ g)
    (hn : 64 ≤ n) (htest : 15 ≤ ptrOdds t δ (n/16)) : 15/16 ≤ ptrPass t δ g := by
  have hn' : (64:ℝ) ≤ n := by exact_mod_cast hn
  have hh : 15 ≤ ptrOdds t δ g := htest.trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hd.le)
  rw [ptrPass,ite_eq_left (show 0 < g by linarith),le_div_iff₀ (by linarith)]
  linarith

theorem ptr_release_accurate {x μ r p : ℝ} {v : ℝ≥0}
    (hr : 0 < r) (hx : ‖x-μ‖ ≤ r) (hv : (v:ℝ) ≤ r^2/16)
    (hp : 15/16 ≤ p) :
    ENNReal.ofReal (7/8) ≤ testRelease p (gaussianReal x v) (accurateValues μ r) := by
  let s := {z : ℝ | r ≤ |z-x|}
  have hs : MeasurableSet s := measurableSet_le measurable_const (by fun_prop)
  have hc : gaussianReal x v s ≤ ENNReal.ofReal ((v:ℝ)/r^2) := by
    simpa [s,id_eq,integral_id_gaussianReal,variance_id_gaussianReal] using
      meas_ge_le_variance_div_sq (μ := gaussianReal x v)
        (memLp_id_gaussianReal' 2 (by norm_num)) hr
  have hl : ENNReal.ofReal (15/16) ≤ gaussianReal x v sᶜ := by
    rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _),← measureReal_def,
      probReal_compl_eq_one_sub hs]
    have hc' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hc
    rw [ENNReal.toReal_ofReal (by positivity)] at hc'
    have hh : (v:ℝ)/r^2 ≤ 1/16 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    unfold Measure.real
    linarith
  have hm : MeasurableSet (accurateValues μ r) :=
    (measurableSet_le (by fun_prop : Measurable (fun z : ℝ => ‖z-μ‖)) measurable_const).inr_image
  have hsub : sᶜ ⊆ Sum.inr ⁻¹' (accurateValues μ r) := by
    intro z hz
    have hz' : ‖z-x‖ < r := by simpa [s,Real.norm_eq_abs] using hz
    exact ⟨z,show ‖z-μ‖ ≤ 2*r by linarith [norm_sub_le_norm_sub_add_norm_sub z x μ],rfl⟩
  simp only [testRelease,add_apply,smul_apply,smul_eq_mul,Measure.map_apply measurable_inr hm]
  apply le_trans _ (le_add_left le_rfl)
  apply le_trans _ (mul_le_mul' (ENNReal.ofReal_le_ofReal hp) (hl.trans (measure_mono hsub)))
  rw [← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

/-- Lower probability of a successful (non-aborting) estimate, averaged over i.i.d. data. -/
def iidOutput (P : Measure ℝ) (M : (Fin n → ℝ) → Measure Output) (s : Set Output) :=
  ∫⁻ D, M D s ∂iidReal P n

/-- All numerical conditions are public. The two error contributions (finite Huber
center and Gaussian perturbation) are each at most r on the success event. -/
theorem huberPTR_1d_accuracy {P : Measure ℝ} [IsProbabilityMeasure P] {μ σ L r : ℝ}
    (hn : 64 ≤ n) (hb : 0 < B) (ht : 0 < t) (hρ : 0 < ρ) (hd : 0 < δ)
    (hσ : 0 < σ) (hf : MemLp (fun x => μ-x) 2 P)
    (hz : ∫ x, μ-x ∂P = 0) (hv : (∫ x, (μ-x)^2 ∂P) ≤ σ^2)
    (hl : 0 < L) (hsize : 16*n*σ^2 ≤ L^2) (hL : L^2 ≤ n/16 * (B/8)^2)
    (hr : 0 < r) (hr' : r < B/2) (he : L + L^2/B + B/200 ≤ n*r/2)
    (hnoise : (8.02 * B / n)^2 / (2*ρ) ≤ r^2/16)
    (htest : 15 ≤ ptrOdds t δ (n/16)) :
    ENNReal.ofReal (49/64) ≤ iidOutput P (huberPTR_all_n (n := n) B t ρ δ) (accurateValues μ r) ∧
    ENNReal.ofReal (49/64) ≤ iidOutput P (huberPTR_all_n (n := n) B t ρ δ) (Set.range Sum.inr) := by
  let s := {D : Fin n → ℝ | sampleEnergy μ D < 16*n*σ^2}
  have hs : MeasurableSet s := by
    apply measurableSet_lt _ measurable_const
    unfold sampleEnergy
    fun_prop
  have hn' : 0 < n := by omega
  let : IsProbabilityMeasure (iidReal P n) := by unfold iidReal; infer_instance
  have hprob : ENNReal.ofReal (7/8) ≤ iidReal P n s :=
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr (energy_good hn' hσ hf hz hv)
  suffices hh : ENNReal.ofReal (49/64) ≤
      iidOutput P (huberPTR_all_n (n := n) B t ρ δ) (accurateValues μ r) by
    refine ⟨hh, hh.trans (lintegral_mono fun D => measure_mono ?_)⟩
    rintro _ ⟨z,_,rfl⟩
    exact ⟨z,rfl⟩
  apply le_trans (b := ∫⁻ D, s.indicator (fun _ => ENNReal.ofReal (7/8)) D ∂iidReal P n)
  · rw [lintegral_indicator hs,lintegral_const,Measure.restrict_apply_univ]
    apply le_trans _ (mul_le_mul_right hprob _)
    rw [← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  apply lintegral_mono
  intro D
  by_cases h : D ∈ s
  · rw [Set.indicator_of_mem h]
    have hD : sampleEnergy μ D < 16*n*σ^2 := h
    obtain ⟨hm,hx⟩ := finiteHuber_error hn hb hl (hD.le.trans hsize) hL hr' he
    apply ptr_release_accurate hr hx _ (ptrPass_high ht hd hm hn htest)
    rw [ptrVar,Real.coe_toNNReal _ (by positivity)]
    exact hnoise
  · rw [Set.indicator_of_notMem h]
    exact zero_le

/-- A concrete rate at fixed privacy budgets. The known standard deviation bound
is σ. The radius is σ√n/4 and the error bound 400σ/√n is at most σ/5. -/
theorem huberPTR_1d_rate {P : Measure ℝ} [IsProbabilityMeasure P] {μ σ : ℝ}
    (hn : 4000000 ≤ n) (hσ : 0 < σ) (hf : MemLp (fun x => μ-x) 2 P)
    (hz : ∫ x, μ-x ∂P = 0) (hv : (∫ x, (μ-x)^2 ∂P) ≤ σ^2) :
    let M := huberPTR_all_n (n := n) (Real.sqrt n*σ/4) (1/2) (1/512) (1/1000000)
    let r := 200*σ/Real.sqrt n
    ProbApproxDP M HammingAdj 1 (1/1000000) ∧
    2*r ≤ σ/5 ∧ ENNReal.ofReal (49/64) ≤ iidOutput P M (accurateValues μ r) ∧
      ENNReal.ofReal (49/64) ≤ iidOutput P M (Set.range Sum.inr) := by
  have hn' : (4000000:ℝ) ≤ n := by exact_mod_cast hn
  let u := Real.sqrt n
  have hu : 2000 ≤ u := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  have hu' : 0 < u := by linarith
  have hu2 : u^2 = (n:ℝ) := Real.sq_sqrt (by positivity)
  have ht : 15 ≤ ptrOdds (1/2) (1/1000000) (n/16) := by
    have hh : (16000000:ℝ) ≤ Real.exp 24 := by
      rw [show (24:ℝ) = (24:ℕ) * (1:ℝ) by norm_num,Real.exp_natCast_mul]
      exact le_trans (b := (2:ℝ)^24) (by norm_num)
        (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _)
    unfold ptrOdds
    linarith [hh.trans (Real.exp_le_exp.mpr (show (24:ℝ) ≤ 1/2 * ((n:ℝ)/16-1) by linarith))]
  constructor
  · have hn0 : 0 < n := by omega
    have he' : (1000000:ℝ) ≤ Real.exp 20 := by
      rw [show (20:ℝ) = (20:ℕ) * (1:ℝ) by norm_num,Real.exp_natCast_mul]
      exact le_trans (b := (2:ℝ)^20) (by norm_num)
        (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _)
    have h := huberPTR_all_n_private (n := n) (B := Real.sqrt n*σ/4) (t := 1/2)
        (ρ := 1/512) (δ := 1/1000000) (by omega) (by positivity) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    refine ⟨h.1,by norm_num,h.2.2.1,h.2.2.2.mono ?_ le_rfl⟩
    have hl := (Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 1000000)).mpr he'
    have hs : Real.sqrt (1/512 * Real.log 1000000) ≤ 1/5 := by
      rw [Real.sqrt_le_iff]
      constructor <;> linarith
    rw [ptrEpsilon,show (1:ℝ)/(1/1000000) = 1000000 by norm_num]
    linarith
  refine ⟨?_,huberPTR_1d_accuracy (L := 4*u*σ) (by omega) (by positivity) (by norm_num)
    (by norm_num) (by norm_num) hσ hf hz hv (by positivity) ?_ ?_ (by positivity) ?_ ?_ ?_ ht⟩
  · change 2*(200*σ/u) ≤ _
    rw [← mul_div_assoc,div_le_iff₀ hu']
    nlinarith
  · rw [← hu2]
    exact le_of_eq (by ring)
  · change (4*u*σ)^2 ≤ (n:ℝ)/16 * (u*σ/4/8)^2
    nlinarith only [mul_le_mul_of_nonneg_right hn' (sq_nonneg (u*σ)),sq_nonneg (u*σ)]
  · change 200*σ/u < u*σ/4/2
    rw [div_lt_iff₀ hu']
    linarith only [mul_le_mul_of_nonneg_right (hu2.symm ▸ hn' : (4000000:ℝ) ≤ u^2) hσ.le,hσ]
  · change 4*u*σ + (4*u*σ)^2/(u*σ/4) + u*σ/4/200 ≤ (n:ℝ)*(200*σ/u)/2
    rw [← hu2]
    field_simp
    nlinarith
  · change (8.02 * (u*σ/4) / n)^2 / (2*(1/512)) ≤ (200*σ/u)^2/16
    rw [← hu2]
    field_simp
    norm_num

/-- A unit-variance Gaussian with mean two. The certified error 1/5 is
strictly below both the standard deviation and the error of returning zero. -/
theorem witness_huberPTR_large_n :
    let M := huberPTR_all_n (n := 4000000) 500 (1/2) (1/512) (1/1000000)
    let P := gaussianReal 2 1
    ProbApproxDP M HammingAdj 1 (1/1000000) ∧
    ENNReal.ofReal (3/4) ≤ iidOutput P M (Set.range Sum.inr) ∧
    ENNReal.ofReal (3/4) ≤ iidOutput P M (accurateValues 2 (1/10)) ∧
    2*(1/10:ℝ) < 1 ∧ ‖(0:ℝ)-2‖ > 2*(1/10:ℝ) := by
  intro M P
  have hf : MemLp id 2 P := memLp_id_gaussianReal' _ (by norm_num)
  have hz : (∫ x, (2:ℝ)-x ∂P) = 0 := by
    have hi : Integrable (fun x : ℝ => x) P := hf.integrable (by norm_num)
    rw [integral_sub (integrable_const _) hi]
    simp [P,integral_id_gaussianReal]
  have hv : (∫ x, ((2:ℝ)-x)^2 ∂P) ≤ 1 := by
    have hh := variance_id_gaussianReal (μ := 2) (v := 1)
    rw [variance_eq_integral hf.aestronglyMeasurable.aemeasurable] at hh
    simp only [P,id_eq,integral_id_gaussianReal,NNReal.coe_one] at hh
    simp_rw [sub_sq_comm (2:ℝ)]
    exact hh.le
  have hw := huberPTR_1d_rate (n := 4000000) (μ := 2) (σ := 1) le_rfl (by norm_num)
    ((memLp_const 2).sub hf) hz (by simpa using hv)
  have hs : Real.sqrt (4000000:ℕ) = 2000 := by
    exact (Real.sqrt_eq_iff_mul_self_eq (by positivity) (by norm_num)).mpr (by norm_num)
  dsimp only at hw
  rw [hs,show (2000:ℝ)*1/4 = 500 by norm_num,show (200:ℝ)*1/2000 = 1/10 by norm_num] at hw
  obtain ⟨hdp,_,ha,hp⟩ := hw
  exact ⟨hdp,(ENNReal.ofReal_le_ofReal (by norm_num)).trans hp,
    (ENNReal.ofReal_le_ofReal (by norm_num)).trans ha,by norm_num,by norm_num [Real.norm_eq_abs]⟩

end DPTheory.HeavyTailedMeanDP
#print axioms DPTheory.HeavyTailedMeanDP.scanCenter_max
#print axioms DPTheory.HeavyTailedMeanDP.coreRows_measurable
#print axioms DPTheory.HeavyTailedMeanDP.scanCenter_measurable
#print axioms DPTheory.HeavyTailedMeanDP.occupancy_max
#print axioms DPTheory.HeavyTailedMeanDP.occupancy_change
#print axioms DPTheory.HeavyTailedMeanDP.ptrMargin_lipschitz
#print axioms DPTheory.HeavyTailedMeanDP.ptr_cert
#print axioms DPTheory.HeavyTailedMeanDP.core_sum_bound
#print axioms DPTheory.HeavyTailedMeanDP.fullStep_contract
#print axioms DPTheory.HeavyTailedMeanDP.fullStep_residual
#print axioms DPTheory.HeavyTailedMeanDP.finiteHuber_certified
#print axioms DPTheory.HeavyTailedMeanDP.finiteHuber_stable
#print axioms DPTheory.HeavyTailedMeanDP.ptrPass_bounds
#print axioms DPTheory.HeavyTailedMeanDP.ptrPass_rare
#print axioms DPTheory.HeavyTailedMeanDP.ptrOdds_change
#print axioms DPTheory.HeavyTailedMeanDP.ptrPass_ratios
#print axioms DPTheory.HeavyTailedMeanDP.ptr_mix
#print axioms DPTheory.HeavyTailedMeanDP.huberPTR_all_n_private
#print axioms DPTheory.HeavyTailedMeanDP.finiteHuber_measurable
#print axioms DPTheory.HeavyTailedMeanDP.huberPTR_measurable
#print axioms DPTheory.HeavyTailedMeanDP.huberPTR_calibrated_private
#print axioms DPTheory.HeavyTailedMeanDP.energy_moment
#print axioms DPTheory.HeavyTailedMeanDP.energy_good
#print axioms DPTheory.HeavyTailedMeanDP.energy_core
#print axioms DPTheory.HeavyTailedMeanDP.energy_score
#print axioms DPTheory.HeavyTailedMeanDP.finiteHuber_error
#print axioms DPTheory.HeavyTailedMeanDP.ptrPass_high
#print axioms DPTheory.HeavyTailedMeanDP.ptr_release_accurate
#print axioms DPTheory.HeavyTailedMeanDP.huberPTR_1d_accuracy
#print axioms DPTheory.HeavyTailedMeanDP.huberPTR_1d_rate
#print axioms DPTheory.HeavyTailedMeanDP.witness_huberPTR_large_n
#print axioms DPTheory.HeavyTailedMeanDP.mahal_affine
#print axioms DPTheory.HeavyTailedMeanDP.mass_probability
#print axioms DPTheory.HeavyTailedMeanDP.spike_centered
#print axioms DPTheory.HeavyTailedMeanDP.spike_covariance
#print axioms DPTheory.HeavyTailedMeanDP.spike_posDef
#print axioms DPTheory.HeavyTailedMeanDP.iid_probability
#print axioms DPTheory.HeavyTailedMeanDP.common_atom
#print axioms DPTheory.HeavyTailedMeanDP.scatter_two_point
#print axioms DPTheory.HeavyTailedMeanDP.scatter_k2
#print axioms DPTheory.HeavyTailedMeanDP.collapse_bound
#print axioms DPTheory.HeavyTailedMeanDP.score_edge
#print axioms DPTheory.HeavyTailedMeanDP.finite_packing
#print axioms DPTheory.HeavyTailedMeanDP.no_infinite_packing
#print axioms DPTheory.HeavyTailedMeanDP.pure_range_barrier
#print axioms DPTheory.HeavyTailedMeanDP.pure_scale_barrier
#print axioms DPTheory.HeavyTailedMeanDP.clipping_residual
#print axioms DPTheory.HeavyTailedMeanDP.clipping_bias
#print axioms DPTheory.HeavyTailedMeanDP.root_error
#print axioms DPTheory.HeavyTailedMeanDP.clip_norm
#print axioms DPTheory.HeavyTailedMeanDP.clip_support
#print axioms DPTheory.HeavyTailedMeanDP.clip_firm
#print axioms DPTheory.HeavyTailedMeanDP.clip_lipschitz
#print axioms DPTheory.HeavyTailedMeanDP.clip_inlier
#print axioms DPTheory.HeavyTailedMeanDP.score_growth
#print axioms DPTheory.HeavyTailedMeanDP.replace_sum
#print axioms DPTheory.HeavyTailedMeanDP.certified_stability
#print axioms DPTheory.HeavyTailedMeanDP.chooseBlock_apply
#print axioms DPTheory.HeavyTailedMeanDP.block_adj
#print axioms DPTheory.HeavyTailedMeanDP.chooseBlock_private
#print axioms DPTheory.HeavyTailedMeanDP.avg_affine
#print axioms DPTheory.HeavyTailedMeanDP.block_affine
#print axioms DPTheory.HeavyTailedMeanDP.block_moment
#print axioms DPTheory.HeavyTailedMeanDP.block_mahal_tail
#print axioms DPTheory.HeavyTailedMeanDP.block_estimation
#print axioms DPTheory.HeavyTailedMeanDP.pin_inliers
#print axioms DPTheory.HeavyTailedMeanDP.margin_small
#print axioms DPTheory.HeavyTailedMeanDP.pass_bounds
#print axioms DPTheory.HeavyTailedMeanDP.pass_rare
#print axioms DPTheory.HeavyTailedMeanDP.release_prob
#print axioms DPTheory.HeavyTailedMeanDP.rare_close
#print axioms DPTheory.HeavyTailedMeanDP.huberPTR_small_private
#print axioms DPTheory.HeavyTailedMeanDP.certified_gaussian
#print axioms DPTheory.HeavyTailedMeanDP.step_gaussian
#print axioms DPTheory.HeavyTailedMeanDP.no_zcdp_support_gap
#print axioms DPTheory.HeavyTailedMeanDP.affine_score
#print axioms DPTheory.HeavyTailedMeanDP.huberGD_constant
#print axioms DPTheory.HeavyTailedMeanDP.zero_rejected
#print axioms DPTheory.HeavyTailedMeanDP.deterministic_rejected
#print axioms DPTheory.HeavyTailedMeanDP.pure_rejected
#print axioms DPTheory.HeavyTailedMeanDP.scatter_witness
#print axioms DPTheory.HeavyTailedMeanDP.block_witness
#print axioms DPTheory.HeavyTailedMeanDP.step_witness
#print axioms DPTheory.HeavyTailedMeanDP.ptr_witness
#print axioms DPTheory.HeavyTailedMeanDP.affine_witness
#print axioms DPTheory.HeavyTailedMeanDP.normalized_eq
#print axioms DPTheory.HeavyTailedMeanDP.hardMass_identity
#print axioms DPTheory.HeavyTailedMeanDP.background_edge
#print axioms DPTheory.HeavyTailedMeanDP.scatter_higher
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
  logInfo m!"HeavyTailedMeanDP automated axiom gate PASSED: {checked} declarations axiom-checked ({unsafeExempted} compiler-generated ctorIdx._impl unsafe {unsafeNoun} and {partialExempted} compiler-generated _unsafe_rec partial {partialNoun} verified and still axiom-checked); 0 custom axioms, 0 opaque declarations, 0 user partial definitions, 0 user unsafe/extern/implemented_by; all axioms ⊆ \{propext, Classical.choice, Quot.sound}."
