module

public import DPTheory
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
meta import Lean.Util.CollectAxioms

/-!
# Sharp Multi-Epoch Shuffling Privacy Accounting
## Rényi and Hockey-Stick Phase Transitions for Adaptive Gaussian DP-SGD

This is a partial formalization of the supplied paper. There are three different objects:
the adaptive transcript, an explicit scalar single-target experiment, and the scalar
tail proxies. Theorems about the last two do not quantify over worst-case policies.

* Adaptive transcript model. `Policy` and `VectorPolicy` see the public release history.
  The latter uses coordinate vectors with a squared Euclidean norm bound. We work in
  units of the noise standard deviation, with independent standard normal coordinates
  (`normalVector_pi`). `transcript` and `vectorTranscript` average over the full product
  of permutation groups. `total_charge` counts one visit to each label per epoch.
  `transcript_prob` and `vectorTranscript_prob` prove normalization. `randomized_RDP`
  allows independent finite uniform auxiliary coins.
* Rényi theorem, finite baseline. `dual_moment`, `dual_comp`, `dual_uniform` and
  `adaptive_dual` establish composition by duality. `adaptive_RDP` and `vector_RDP`
  prove replacement ProbRDP for every real order p > 1 at the revealed-schedule cost
  E p (2u)² / 2. `adaptive_approxDP` charges Gaussian tails once per epoch.
  `rdp_two_approx` and `vector_approxDP` give another conversion on the same adjacency.
* Central variance and uniform-epoch corollary, scalar case. `shifted_as_shuffling`
  identifies the likelihood construction with independent uniform mixtures of shifted
  slots. `singleTarget` uses Boolean data with only the first label contributing.
  `likelihood_second` and `exact_shuffled_R2` give the forward order-two value
  E log(1 + (exp(w²) - 1)/n), including the centered replacement example at w = 2u.
  `uniform_R2` gives relative convergence for every sequence of positive epoch counts.
  `reverse_R2` is an upper bound. `singleTarget_RDP`, `singleTarget_approxDP` and
  `amplification` certify two-sided privacy and strict improvement over E w².
  `zeroOut_variance` computes the mixed slot constant and `fourthMoment` integrates
  the fourth power of the scaled lognormal against the standard Gaussian.
* Phase transitions proposition. `J_exact`, `J_rate` use w = u for reverse and w = 2u
  for replacement. `forward_rate` proves all three forward regimes. `tilt_identity`,
  `critical_identity` and `critical_separation` give the exact tilt, J_R = 1 and the
  second logarithmic scale of J_+ at the first boundary.
* Large thresholds and cutoff remark. In `JumpLaw`, f is log F, q = r/k, and c is
  log of the cutoff. `target_jump` and `forward_jump` prove the k A(r/k) rates and
  relative invariance of each fixed-k integral under every eventually nonnegative
  c = o(log n), via `cutoff_loss`. `canonical_cut` specializes to the paper's cutoff.
  `epoch_threshold` proves an actual one-pass versus two-pass approximate-DP
  separation for the single-target mechanism at epsilon = 8 log n.
* Finite approximation. `gaussian_tv` bounds scalar mean rounding, `overflow` handles
  arbitrary finite-dimensional boxes, and `hockey_event_tv` controls event error.
* `SpecAuditWitnesses` checks nonzero amplification, phase and jump examples, an
  adaptive sign policy, and rejection of null measures and deterministic disclosures.

## Remaining scope

No sharp worst-case adaptive transcript equivalent is established here, even through
order two. The scalar result does not cover KL or the full interval (1,2). Higher-order
multi-epoch sharpness remains open in this formalization. The source states a broader
all-orders result. Its marked-swap, martingale remainder, mass-allocation and domination
arguments, matched Poisson comparison, and relative multi-jump expansion of the
worst-case hockey-stick divergence are not proved here. Nor are arbitrary auxiliary
laws, infinite ambient dimension, the Bellman recursion, cell averaging and the full
discretization enclosure formalized. None of these claims is imported as a premise.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped ENNReal NNReal Topology
namespace DPTheory.MultiEpoch

/-! ### Normal exponential tilts and the single-target likelihood -/

def W (u z : ℝ) := exp (u*z - u^2/2)

theorem normal_exp (t c : ℝ) :
    ∫ z, exp (t*z + c) ∂gaussianReal 0 1 = exp (t^2/2 + c) := by
  simp_rw [Real.exp_add]
  rw [integral_mul_const]
  change mgf (fun x : ℝ => x) (gaussianReal 0 1) t * _ = _
  simp [mgf_fun_id_gaussianReal]

theorem fourthMoment (u : ℝ) (n : ℕ) :
    ∫ z, (W u z / n)^4 ∂gaussianReal 0 1 = exp (6*u^2) / (n:ℝ)^4 := by
  simp_rw [div_pow, W, ← Real.exp_natCast_mul]
  rw [integral_div]
  convert congrArg (fun x : ℝ => x / (n:ℝ)^4) (normal_exp (4*u) (-2*u^2)) using 1
  · push_cast
    ring_nf
  · ring_nf

/-- Under the target law, the replacement proxy uses w = 2u, reverse uses w = u. -/
def target (w : ℝ) (n : ℕ) (z : ℝ) := exp (w*z + w^2/2) / n

def J (w : ℝ) (n : ℕ) (a : ℝ) :=
  ∫ z, (target w n z) ^ (a-1) ∂gaussianReal 0 1

theorem J_exact (w a : ℝ) {n : ℕ} (hn : 0 < n) :
    J w n a = exp ((a-1)*(a*w^2/2 - log n)) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  unfold J target
  simp_rw [Real.rpow_def_of_pos (div_pos (exp_pos _) hn'), Real.log_div (exp_pos _).ne' hn'.ne',
    Real.log_exp]
  convert normal_exp (w*(a-1)) ((w^2/2 - log n)*(a-1)) using 1
  · congr 1
    ext z
    congr 1
    ring
  · congr 1
    ring

theorem J_rate (w c : ℝ) :
    Tendsto (fun n : ℕ => log (J w n (c*log n)) / (log n)^2) atTop
      (𝓝 (w^2*c^2/2 - c)) := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := (tendsto_const_nhds (x := c) |>.sub hl.inv_tendsto_atTop).mul_const (c*w^2/2 - 1)
  rw [sub_zero, show c * (c*w^2/2-1) = w^2*c^2/2-c by ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  simp only [Pi.inv_apply, Function.comp_apply, J_exact w _ (show 0 < n by omega), Real.log_exp]
  field_simp [(Real.log_pos hn').ne']

variable {n E : ℕ}

def base (n : ℕ) := Measure.pi (fun _ : Fin n => gaussianReal 0 1)

instance base_prob (n : ℕ) : IsProbabilityMeasure (base n) := by unfold base; infer_instance

def likelihood (w : ℝ) (z : Fin n → ℝ) := (∑ i, W w (z i)) / n

lemma likelihood_pos (w : ℝ) (hn : 0 < n) (z : Fin n → ℝ) :
    0 < likelihood w z := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact div_pos (Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty) (by positivity)

lemma tiltIntegral (v : Fin n → ℝ) :
    ∫ z, ∏ i, W (v i) (z i) ∂base n = 1 := by
  unfold base
  rw [integral_fintype_prod_eq_prod (fun i => W (v i))]
  simp [W, sub_eq_add_neg, normal_exp]

lemma slotIntegral (w : ℝ) (i : Fin n) :
    ∫ z, W w (z i) ∂base n = 1 := by
  have h (z : Fin n → ℝ) (k : Fin n) : W ((Pi.single i w : Fin n → ℝ) k) (z k) =
      if k = i then W w (z k) else 1 := by
    by_cases hk : k = i <;> simp [hk, W]
  simpa [h] using tiltIntegral (Pi.single i w)

lemma slotPair (w : ℝ) (i j : Fin n) :
    ∫ z, W w (z i) * W w (z j) ∂base n = if i = j then exp (w^2) else 1 := by
  by_cases he : i = j
  · subst j
    have h : ∀ x, W w x * W w x = W (2*w) x * exp (w^2) := by
      intro x
      simp only [W, ← Real.exp_add]
      congr 1
      ring
    simp_rw [h]
    rw [integral_mul_const, slotIntegral, one_mul, ite_true]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false he), ← tiltIntegral (Pi.single i w + Pi.single j w)]
    congr 1
    ext z
    have h : ∀ k : Fin n, W ((Pi.single i w + Pi.single j w : Fin n → ℝ) k) (z k) =
        (if k = i then W w (z k) else 1) * (if k = j then W w (z k) else 1) := by
      intro k
      by_cases hi : k = i <;> by_cases hj : k = j <;> simp_all [W]
    simp only [h, Finset.prod_mul_distrib]
    simp

lemma intOfNe {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ}
    (h : ∫ x, f x ∂μ ≠ 0) : Integrable f μ := by
  by_contra hn
  exact h (integral_undef hn)

theorem likelihood_mean (w : ℝ) (hn : 0 < n) :
    ∫ z, likelihood w z ∂base n = 1 := by
  unfold likelihood
  rw [integral_div, integral_finsetSum _ (fun i _ => intOfNe (by rw [slotIntegral]; norm_num))]
  simp [slotIntegral, div_self (show (n : ℝ) ≠ 0 by positivity)]

theorem likelihood_second (w : ℝ) (hn : 0 < n) :
    ∫ z, likelihood w z ^ 2 ∂base n = 1 + (exp (w^2)-1)/n := by
  have h (i j : Fin n) : Integrable (fun z => W w (z i) * W w (z j)) (base n) :=
    intOfNe (by rw [slotPair]; split <;> positivity)
  simp only [likelihood, div_pow, sq (∑ i, _), Finset.sum_mul, Finset.mul_sum]
  rw [integral_div, integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => h j i))]
  have e (i j : Fin n) : (if i = j then exp (w^2) else 1) =
      1 + (if i = j then exp (w^2)-1 else 0) := by split <;> ring
  simp_rw [integral_finsetSum _ (fun j _ => h j _), slotPair, e, Finset.sum_add_distrib]
  simp
  field_simp

/-- The denominator consists of E independent standard-normal vectors. -/
def reference (n E : ℕ) := Measure.pi (fun _ : Fin E => base n)

instance reference_prob (n E : ℕ) : IsProbabilityMeasure (reference n E) := by
  unfold reference
  infer_instance

def ratio (w : ℝ) (z : Fin E → Fin n → ℝ) := ∏ e, likelihood w (z e)

lemma ratio_pos (w : ℝ) (hn : 0 < n) (z : Fin E → Fin n → ℝ) :
    0 < ratio w z := Finset.prod_pos (fun _ _ => likelihood_pos w hn _)

lemma ratio_meas (w : ℝ) : Measurable (fun z : Fin E → Fin n → ℝ => ENNReal.ofReal (ratio w z)) := by
  unfold ratio likelihood W
  fun_prop

def shifted (n E : ℕ) (w : ℝ) :=
  (reference n E).withDensity (fun z => ENNReal.ofReal (ratio w z))

theorem shifted_prob (w : ℝ) (hn : 0 < n) (E : ℕ) : IsProbabilityMeasure (shifted n E w) := by
  have h : ∫ z, ratio w z ∂reference n E = 1 := by
    unfold reference ratio
    rw [integral_fintype_prod_eq_pow (likelihood w), likelihood_mean w hn, one_pow]
  constructor
  rw [shifted, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (intOfNe (h ▸ one_ne_zero : ∫ z, ratio w z ∂reference n E ≠ 0))
      (ae_of_all _ (fun z => (ratio_pos w hn z).le)), h, ENNReal.ofReal_one]

def cost (w : ℝ) (n E : ℕ) := E * log (1 + (exp (w^2)-1)/n)

lemma cost_nonneg (w : ℝ) (n E : ℕ) : 0 ≤ cost w n E := by
  have hw := Real.one_le_exp_iff.mpr (sq_nonneg w)
  exact mul_nonneg (by positivity) (Real.log_nonneg (by
    exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hw) (by positivity))))

theorem exact_shuffled_R2 (w : ℝ) (hn : 0 < n) (E : ℕ) :
    renyiDiv 2 (shifted n E w) (reference n E) = ENNReal.ofReal (cost w n E) := by
  have hw := Real.one_le_exp_iff.mpr (sq_nonneg w)
  have hp : 0 < 1 + (exp (w^2)-1)/n :=
    add_pos_of_pos_of_nonneg one_pos (div_nonneg (sub_nonneg.mpr hw) (by positivity))
  have h : ∫ z, ratio w z ^ 2 ∂reference n E = (1 + (exp (w^2)-1)/n)^E := by
    simp only [reference, ratio, ← Finset.prod_pow]
    rw [integral_fintype_prod_eq_pow (fun x => likelihood w x ^ 2), likelihood_second w hn,
      Fintype.card_fin]
  have hi : ∫⁻ z, ((shifted n E w).rnDeriv (reference n E) z) ^ (2:ℝ) ∂reference n E =
      ENNReal.ofReal ((1 + (exp (w^2)-1)/n)^E) := by
    conv_rhs => rw [← h]
    rw [ofReal_integral_eq_lintegral_ofReal (intOfNe (by rw [h]; positivity))
      (ae_of_all _ (fun z => sq_nonneg _))]
    apply lintegral_congr_ae
    filter_upwards [Measure.rnDeriv_withDensity (reference n E) (ratio_meas w)] with z hz
    rw [shifted, hz, ENNReal.rpow_two, ENNReal.ofReal_pow (ratio_pos w hn z).le]
  rw [renyiDiv_of_ac (by norm_num) (show shifted n E w ≪ reference n E from withDensity_absolutelyContinuous _ _) (by
    rw [hi]; exact ENNReal.ofReal_ne_top), hi, ENNReal.toReal_ofReal (pow_pos hp E).le, Real.log_pow]
  norm_num [cost]

theorem uniform_R2 (w : ℝ) (hw : w ≠ 0) (epochs : ℕ → ℕ) (he : ∀ k, 0 < epochs k) :
    Tendsto (fun k : ℕ => (renyiDiv 2 (shifted k (epochs k) w) (reference k (epochs k))).toReal /
      (epochs k * ((exp (w^2)-1)/k))) atTop (𝓝 1) := by
  have h := (Real.hasDerivAt_log one_ne_zero).tendsto_slope_zero
  have hv : 0 < exp (w^2)-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (sq_pos_of_ne_zero hw))
  have ht : Tendsto (fun k : ℕ => (exp (w^2)-1)/k) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with k hk
    exact (show 0 < (exp (w^2)-1)/(k:ℝ) by positivity).ne'
  simp only [inv_one, log_one, sub_zero, smul_eq_mul] at h
  refine (h.comp ht).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [exact_shuffled_R2 w hk, ENNReal.toReal_ofReal (cost_nonneg _ _ _)]
  have he' := he k
  simp only [cost, Function.comp_apply]
  field_simp

/-! ### A two-sided account for the scalar single-target experiment -/

def inverseCost (w : ℝ) (n E : ℕ) := E * (w^2/2 + w^2/(2*n))

def envelope (w : ℝ) (z : Fin n → ℝ) := ∏ i, exp ((-w/n)*z i + w^2/(2*n))

lemma envelope_mean (w : ℝ) (hn : 0 < n) :
    ∫ z, envelope w z ∂base n = exp (w^2/2 + w^2/(2*n)) := by
  unfold base envelope
  rw [integral_fintype_prod_eq_pow (fun x => exp ((-w/n)*x + w^2/(2*n))), normal_exp,
    Fintype.card_fin, ← Real.exp_natCast_mul]
  congr 1
  field_simp
  ring

lemma inverse_bound (w : ℝ) (hn : 0 < n) (z : Fin n → ℝ) :
    (likelihood w z)⁻¹ ≤ envelope w z := by
  let f := fun i => w*z i - w^2/2
  let m := (∑ i, f i) / n
  have hn' : 0 < (n : ℝ) := by positivity
  have hm : (∑ i, (f i - m + 1)) = (n : ℝ) := by
    simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, m]
    field_simp
    ring
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => Real.add_one_le_exp (f i - m))
  rw [hm] at h
  simp_rw [Real.exp_sub] at h
  rw [← Finset.sum_div, le_div_iff₀ (exp_pos _)] at h
  have he : envelope w z = exp (-m) := by
    unfold envelope
    rw [← Real.exp_sum]
    congr 1
    unfold m
    rw [Finset.sum_div, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold f
    ring
  rw [he, Real.exp_neg]
  exact one_div_le_one_div_of_le (exp_pos m) ((le_div_iff₀ hn').mpr
    (by rw [mul_comm]; exact h)) |>.trans_eq (one_div _)
    |>.trans' (one_div _).symm.le

theorem reverse_R2 (w : ℝ) (hn : 0 < n) (E : ℕ) :
    renyiDiv 2 (reference n E) (shifted n E w) ≤ ENNReal.ofReal (inverseCost w n E) := by
  have hp := shifted_prob w hn E
  have hac : reference n E ≪ shifted n E w := withDensity_absolutelyContinuous'
    (ratio_meas w).aemeasurable (ae_of_all _ (fun z => (ENNReal.ofReal_pos.mpr (ratio_pos w hn z)).ne'))
  have he : ∫ z, ∏ e, envelope w (z e) ∂reference n E = exp (inverseCost w n E) := by
    unfold reference inverseCost
    rw [integral_fintype_prod_eq_pow (envelope w), envelope_mean w hn, Fintype.card_fin,
      Real.exp_natCast_mul]
  let I := ∫⁻ z, ((reference n E).rnDeriv (shifted n E w) z) ^ (2:ℝ) ∂shifted n E w
  have hi : I ≤ ENNReal.ofReal (exp (inverseCost w n E)) := by
    conv_rhs => rw [← he]
    rw [ofReal_integral_eq_lintegral_ofReal (μ := reference n E) (f := fun z => ∏ e, envelope w (z e)) (intOfNe (by rw [he]; positivity))
      (ae_of_all _ (fun z => Finset.prod_nonneg (fun _ _ => Finset.prod_nonneg (fun _ _ => exp_nonneg _))))]
    unfold I
    unfold shifted
    rw [lintegral_withDensity_eq_lintegral_mul _ (ratio_meas w) (by fun_prop)]
    apply lintegral_mono_ae
    filter_upwards [Measure.rnDeriv_mul_rnDeriv (κ := reference n E) hac,
      Measure.rnDeriv_self (reference n E),
      Measure.rnDeriv_withDensity (reference n E) (ratio_meas w)] with z hz hs hd
    change (reference n E).rnDeriv (shifted n E w) z * (shifted n E w).rnDeriv (reference n E) z = _ at hz
    change (shifted n E w).rnDeriv (reference n E) z = _ at hd
    rw [hd, hs] at hz
    change ENNReal.ofReal (ratio w z) * ((reference n E).rnDeriv (shifted n E w) z) ^ (2:ℝ) ≤ _
    rw [ENNReal.rpow_two, sq, ← mul_assoc, mul_comm (ENNReal.ofReal (ratio w z)) ((reference n E).rnDeriv _ z), hz, one_mul,
      ENNReal.eq_inv_of_mul_eq_one_left hz, ← ENNReal.ofReal_inv_of_pos (ratio_pos w hn z)]
    apply ENNReal.ofReal_le_ofReal
    rw [ratio, ← Finset.prod_inv_distrib]
    exact Finset.prod_le_prod₀ (fun i _ => (inv_pos.mpr (likelihood_pos w hn _)).le)
      (fun i _ => inverse_bound w hn _)
  have ht := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hi
  rw [renyiDiv_of_ac (by norm_num) hac ht]
  rw [show (2:ℝ)-1 = 1 by norm_num, inv_one, one_mul]
  apply ENNReal.ofReal_le_ofReal
  change log I.toReal ≤ _
  rcases (ENNReal.toReal_nonneg (a := I)).eq_or_lt with hz | hz
  · rw [← hz, Real.log_zero]
    unfold inverseCost
    positivity
  · apply (Real.log_le_iff_le_exp hz).mpr
    simpa only [ENNReal.toReal_ofReal (exp_nonneg _)] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hi

/-- The first label carries a Boolean target, the other labels contribute zero.
Averaging over the hidden slot gives the likelihood in each independent epoch. -/
def singleTarget (n E : ℕ) (w : ℝ) (x : Fin n → Bool) :=
  if ∃ i : Fin n, i.val = 0 ∧ x i = true then shifted n E w else reference n E

def budget (w : ℝ) (n E : ℕ) := max (cost w n E) (inverseCost w n E)

theorem singleTarget_RDP (w : ℝ) (hn : 0 < n) (E : ℕ) :
    ProbRDP (singleTarget n E w) HammingAdj 2 (budget w n E) := by
  have hp := shifted_prob w hn E
  refine ⟨fun x => ?_, (cost_nonneg w n E).trans (le_max_left _ _), by norm_num, ?_⟩
  · unfold singleTarget
    split <;> infer_instance
  · intro x y _
    unfold singleTarget
    split <;> split
    · simp
    · rw [exact_shuffled_R2 w hn]
      exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
    · exact (reverse_R2 w hn E).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
    · simp

theorem amplification {w : ℝ} (hw : w ≠ 0) (hn : 1 < n) (he : 0 < E) :
    budget w n E < E*w^2 := by
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have hw' := sq_pos_of_ne_zero hw
  apply max_lt
  · apply mul_lt_mul_of_pos_left _ (by positivity)
    rw [Real.log_lt_iff_lt_exp (by
      have := sub_pos.mpr (Real.one_lt_exp_iff.mpr hw')
      positivity)]
    linarith [div_lt_self (sub_pos.mpr (Real.one_lt_exp_iff.mpr hw')) hn']
  · apply mul_lt_mul_of_pos_left _ (by positivity)
    rw [div_mul_eq_div_div]
    linarith [div_lt_self (half_pos hw') hn']

/-! ### Gaussian tails, overflow and event inequalities -/

theorem tails (μ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (gaussianReal μ 1).real {x | t < |x-μ|} ≤ 2*exp (-t^2/2) := by
  have h₁ := measure_ge_le_exp_mul_mgf (X := fun x : ℝ => x) (μ := gaussianReal μ 1)
    (μ+t) ht (integrable_exp_mul_gaussianReal _)
  have h₂ := measure_le_le_exp_mul_mgf (X := fun x : ℝ => x) (μ := gaussianReal μ 1)
    (μ-t) (neg_nonpos.mpr ht) (integrable_exp_mul_gaussianReal _)
  simp only [mgf_fun_id_gaussianReal, NNReal.coe_one, one_mul, ← Real.exp_add] at h₁ h₂
  rw [show -t*(μ+t) + (μ*t+t^2/2) = -t^2/2 by ring] at h₁
  rw [show - -t*(μ-t) + (μ*(-t)+(-t)^2/2) = -t^2/2 by ring] at h₂
  rw [two_mul]
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans (add_le_add h₁ h₂))
  intro x hx
  simp only [Set.mem_ofPred_eq, Set.mem_union, lt_abs] at *
  rcases hx with h|h
  · left; linarith
  · right; linarith

theorem overflow {d : ℕ} (μ : Fin d → ℝ) {B M : ℝ} (h : M ≤ B) (hm : ∀ i, |μ i| ≤ M) :
    (Measure.pi (fun i => gaussianReal (μ i) 1)).real {x | ∃ i, B < |x i|} ≤
      2*d*exp (-(B-M)^2/2) := by
  let P := Measure.pi (fun i => gaussianReal (μ i) 1)
  let A := fun i : Fin d => {y : ℝ | B-M < |y-μ i|}
  have hi (i : Fin d) : P.real (Function.eval i ⁻¹' A i) ≤ 2*exp (-(B-M)^2/2) := by
    have ha : MeasurableSet (A i) := measurableSet_lt measurable_const (by fun_prop)
    rw [measureReal_def, ← Measure.map_apply (measurable_pi_apply i) ha]
    simpa [P, Measure.pi_map_eval, A, measureReal_def] using tails (μ i) (sub_nonneg.mpr h)
  refine le_trans (measureReal_mono ?_) ((measureReal_iUnion_fintype_le
    (μ := P) (fun i => Function.eval i ⁻¹' A i)).trans ((Finset.sum_le_sum
      (fun i _ => hi i)).trans ?_))
  · rintro x ⟨i,hi'⟩
    apply Set.mem_iUnion.mpr
    refine ⟨i, ?_⟩
    change B-M < |x i - μ i|
    linarith [abs_sub_abs_le_abs_sub (x i) (μ i), hm i]
  · simp
    nlinarith

theorem gaussian_event {μ ν t D : ℝ} (ht : 0 ≤ t) (hd : |μ-ν| ≤ D) :
    EpsDeltaClose (gaussianReal μ 1) (gaussianReal ν 1) (D*t + D^2/2) (2*exp (-t^2/2)) := by
  intro s _
  let A := {x : ℝ | |x-μ| ≤ t}
  have ha : MeasurableSet A := measurableSet_le (by fun_prop) measurable_const
  rw [← measure_inter_add_sdiff s ha]
  apply add_le_add
  · refine le_trans ?_ (mul_le_mul_right (measure_mono (Set.inter_subset_left (s := s) (t := A))) _)
    rw [gaussianReal_apply μ one_ne_zero, gaussianReal_apply ν one_ne_zero,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (show MeasurableSet A from ha) |>.filter_mono
      (ae_mono (Measure.restrict_mono_set _ Set.inter_subset_right))] with x hx
    change |x-μ| ≤ t at hx
    have hprod := mul_le_mul hx hd (abs_nonneg _) ht
    rw [← abs_mul] at hprod
    have hsq := sq_le_sq.mpr (hd.trans (le_abs_self _))
    simp only [gaussianPDF, gaussianPDFReal, NNReal.coe_one, mul_one]
    rw [← ENNReal.ofReal_mul (exp_nonneg _), mul_left_comm, ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.exp_le_exp]
    nlinarith [le_abs_self ((x-μ)*(μ-ν))]
  · rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)]
    refine (measureReal_mono ?_).trans (tails μ ht)
    intro x hx
    exact not_le.mp (show ¬ |x-μ| ≤ t from hx.2)

/-! ### Adaptive scalar transcripts in units of the noise standard deviation -/

variable {X : Type} {b : ℕ} {u : ℝ}

/-- Policies cannot inspect the hidden permutation. The argument j counts prior releases. -/
structure Policy (X : Type) (u : ℝ) where
  query : (j : ℕ) → (Fin j → ℝ) → X → ℝ
  measurable : ∀ j x, Measurable (fun h => query j h x)
  clipped : ∀ j h x, |query j h x| ≤ u

abbrev Schedule (n b E : ℕ) := Fin E → Equiv.Perm (Fin (n*b))

def batchMean (g : Policy X u) (perm : Schedule n b E) (j : ℕ)
    (x : Fin (n*b) → X) (h : Fin j → ℝ) :=
  if hj : j < E*n then
    let a : Fin E × Fin n := finProdFinEquiv.symm ⟨j,hj⟩
    ∑ k : Fin b, g.query j h (x (perm a.1 (finProdFinEquiv (a.2,k))))
  else 0

def step (g : Policy X u) (perm : Schedule n b E) (j : ℕ) (x : Fin (n*b) → X) :
    Kernel (Fin j → ℝ) ℝ :=
  ⟨fun h => gaussianReal (batchMean g perm j x h) 1, by
    change Measurable (Function.uncurry gaussianReal ∘ fun h => (batchMean g perm j x h, (1:ℝ≥0)))
    refine measurable_gaussianReal.comp (Measurable.prodMk ?_ measurable_const)
    unfold batchMean
    split
    · exact Finset.measurable_fun_sum _ (fun _ _ => g.measurable _ _)
    · exact measurable_const⟩

instance step_markov (g : Policy X u) (perm : Schedule n b E) (j : ℕ) (x : Fin (n*b) → X) :
    IsMarkovKernel (step g perm j x) :=
  ⟨fun h => inferInstanceAs (IsProbabilityMeasure (gaussianReal (batchMean g perm j x h) 1))⟩

/-- Uniform averaging over the Cartesian product of the epoch permutation groups. -/
def transcript (g : Policy X u) (n b E : ℕ) (x : Fin (n*b) → X) :=
  (Fintype.card (Schedule n b E) : ℝ≥0∞)⁻¹ •
    ∑ perm : Schedule n b E, adaptivePi (step g perm) (E*n) x

theorem transcript_prob (g : Policy X u) (n b E : ℕ) (x : Fin (n*b) → X) :
    IsProbabilityMeasure (transcript g n b E x) := by
  constructor
  simp [transcript, ENNReal.inv_mul_cancel,
    Fintype.card_ne_zero]

/-- At each epoch a given label appears in exactly one batch. -/
def charge (perm : Schedule n b E) (i : Fin (n*b)) (v : ℝ) (j : ℕ) :=
  if hj : j < E*n then
    let a : Fin E × Fin n := finProdFinEquiv.symm ⟨j,hj⟩
    if a.2 = (finProdFinEquiv.symm ((perm a.1).symm i)).1 then v else 0
  else 0

lemma total_charge (perm : Schedule n b E) (i : Fin (n*b)) (v : ℝ) :
    ∑ j : Fin (E*n), charge perm i v j = E*v := by
  rw [← Equiv.sum_comp (finProdFinEquiv : Fin E × Fin n ≃ Fin (E*n)), Fintype.sum_prod_type]
  simp only [charge, dite_eq_left (Fin.isLt _), Fin.eta, Equiv.symm_apply_apply]
  simp

lemma batch_compare (g : Policy X u) (perm : Schedule n b E)
    {x y : Fin (n*b) → X} (i : Fin (n*b)) (hi : ∀ l, l ≠ i → x l = y l)
    (j : ℕ) (h : Fin j → ℝ) (R : Measure ℝ → Measure ℝ → ℝ → ℝ → Prop)
    (v w : ℝ) (h0 : ∀ μ, R (gaussianReal μ 1) (gaussianReal μ 1) 0 0)
    (h1 : ∀ μ ν, |μ-ν| ≤ 2*u → R (gaussianReal μ 1) (gaussianReal ν 1) v w) :
    R (step g perm j x h) (step g perm j y h) (charge perm i v j) (charge perm i w j) := by
  change R (gaussianReal (batchMean g perm j x h) 1) (gaussianReal (batchMean g perm j y h) 1) _ _
  unfold batchMean charge
  by_cases hj : j < E*n
  · simp only [dite_eq_left hj]
    let a : Fin E × Fin n := finProdFinEquiv.symm ⟨j,hj⟩
    let p : Fin n × Fin b := finProdFinEquiv.symm ((perm a.1).symm i)
    let L := fun k : Fin b => perm a.1 (finProdFinEquiv (a.2,k))
    have aux (k : Fin b) (hk : (a.2,k) ≠ p) : x (L k) = y (L k) := by
      apply hi
      intro he
      apply hk
      unfold p
      rw [← he]
      simp [L]
    by_cases ha : a.2 = p.1
    · rw [ite_eq_left ha, ite_eq_left ha]
      apply h1
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single p.2]
      · exact (abs_sub _ _).trans (by linarith [g.clipped j h (x (L p.2)), g.clipped j h (y (L p.2))])
      · intro k _ hk
        exact sub_eq_zero.mpr (congrArg (g.query j h) (aux k (fun e => hk (congrArg Prod.snd e))))
      · simp
    · have he : ∀ k, x (L k) = y (L k) := fun k => aux k (fun e => ha (congrArg Prod.fst e))
      rw [ite_eq_right ha, ite_eq_right ha]
      simp [L, a] at he
      simp only [he, finProdFinEquiv_symm_apply]
      exact h0 _
  · simp only [dite_eq_right hj]
    exact h0 _

lemma batch_private (g : Policy X u) (perm : Schedule n b E)
    {x y : Fin (n*b) → X} (i : Fin (n*b)) (hi : ∀ l, l ≠ i → x l = y l)
    {t : ℝ} (ht : 0 ≤ t) (j : ℕ) (h : Fin j → ℝ) :
    EpsDeltaClose (step g perm j x h) (step g perm j y h)
      (charge perm i (2*u*t+(2*u)^2/2) j) (charge perm i (2*exp (-t^2/2)) j) := by
  exact batch_compare g perm i hi j h EpsDeltaClose _ _ (by intro μ s _; simp)
    (fun _ _ => gaussian_event ht)

theorem adaptive_approxDP [DecidableEq X] (g : Policy X u) (hu : 0 ≤ u) (n b E : ℕ)
    {t : ℝ} (ht : 0 ≤ t) :
    ProbApproxDP (transcript g n b E) HammingAdj (E*(2*u*t+(2*u)^2/2))
      (E*(2*exp (-t^2/2))) := by
  classical
  refine ⟨transcript_prob g n b E, by positivity, by positivity, ?_⟩
  intro x y hxy s hs
  by_cases he : x = y
  · subst y
    have hε : 1 ≤ ENNReal.ofReal (exp (E*(2*u*t+(2*u)^2/2))) := by
      exact ENNReal.one_le_ofReal.mpr (Real.one_le_exp_iff.mpr (by positivity))
    exact le_add_right (le_mul_of_one_le_left' hε)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  have ha : ∀ l, l ≠ i → x l = y l := by
    intro l hl
    by_contra hne
    unfold HammingAdj HammingDist hammingDist at hxy
    exact hl (Finset.card_le_one.mp hxy l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
  let A := fun a c => a = x ∧ c = y
  have h (perm : Schedule n b E) :
      ApproxDP (adaptivePi (step g perm) (E*n)) A (E*(2*u*t+(2*u)^2/2))
        (E*(2*exp (-t^2/2))) := by
    rw [← total_charge perm i, ← total_charge perm i (2*exp (-t^2/2))]
    apply ApproxDP.adaptive_pi
    · intro j
      unfold charge
      split
      · dsimp only
        split <;> positivity
      · exact le_rfl
    · intro j hist a c hac
      obtain ⟨rfl,rfl⟩ := (show a = x ∧ c = y from hac)
      exact batch_private g perm i ha ht j hist
  let C := (Fintype.card (Schedule n b E) : ℝ≥0∞)
  have hc : C⁻¹ * C = 1 := ENNReal.inv_mul_cancel (by simp [C, Fintype.card_ne_zero]) (by simp [C])
  simp only [transcript, smul_apply, sum_apply, smul_eq_mul]
  refine le_trans (mul_le_mul_right (Finset.sum_le_sum (fun p _ => h p x y ⟨rfl,rfl⟩ s hs)) _) ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, mul_add, ← mul_assoc, mul_comm C⁻¹, mul_assoc, ← mul_assoc C⁻¹ C, hc, one_mul]

/-! ### Multi-jump hockey-stick integrals

The argument uses the log of the slot proxy. We write L for log n and q for r/k.
The threshold for k slots is exp(k*q*L). A cutoff c means log F > c.
-/

open scoped Classical in
def payoff (f : ℝ → ℝ) (q L c : ℝ) (z : Fin n → ℝ) : ℝ :=
  if ∀ i, c < f (z i) then max 0 (1 - exp (∑ i, (q*L - f (z i)))) else 0

def jump (k : ℕ) (f : ℝ → ℝ) (q L c : ℝ) :=
  ∫ z, payoff f q L c z ∂base k

lemma payoff_range (f : ℝ → ℝ) (q L c : ℝ) (z : Fin n → ℝ) :
    payoff f q L c z ∈ Set.Icc (0:ℝ) 1 := by
  unfold payoff
  split
  · exact ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _ (exp_nonneg _))⟩
  · exact ⟨le_rfl, zero_le_one⟩

lemma payoff_int {f : ℝ → ℝ} (hf : Measurable f) (q L c : ℝ) (k : ℕ) :
    Integrable (payoff f q L c) (base k) := by
  refine (integrable_const (1:ℝ)).mono' ?_ (ae_of_all _ (fun z => ?_))
  · apply Measurable.aestronglyMeasurable
    unfold payoff
    apply Measurable.ite
    · rw [Set.ofPred_forall]
      exact MeasurableSet.iInter (fun i => measurableSet_lt measurable_const
        (hf.comp (measurable_pi_apply i)))
    · fun_prop
    · exact measurable_const
  · rw [Real.norm_eq_abs, abs_of_nonneg (payoff_range _ _ _ _ _).1]
    exact (payoff_range _ _ _ _ _).2

lemma interval_lower {x : ℝ} (hx : 0 ≤ x) :
    exp (log (√(2*Real.pi))⁻¹ - (x+1)^2/2) ≤ (gaussianReal 0 1).real (Set.Icc x (x+1)) := by
  have h : 0 < (√(2*Real.pi))⁻¹ := by positivity
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _)),
    sub_eq_add_neg, Real.exp_add, Real.exp_log h]
  let a := (√(2*Real.pi))⁻¹ * exp (-((x+1)^2/2))
  have he : ∫ _y in Set.Icc x (x+1), a = a := by
    simp [Real.volume_real_Icc]
  refine he.ge.trans (setIntegral_mono_on (integrableOn_const (by finiteness))
    (integrable_gaussianPDFReal _ _).integrableOn measurableSet_Icc ?_)
  intro y hy
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, a]
  apply mul_le_mul_of_nonneg_left _ h.le
  rw [Real.exp_le_exp]
  nlinarith [hy.1, hy.2]

lemma jump_lower {k : ℕ} (hk : 0 < k) {f : ℝ → ℝ} (hf : Measurable f)
    {q L c x : ℝ} (hx : 0 ≤ x) (hc : c ≤ q*L)
    (hl : ∀ y, x ≤ y → q*L+1 ≤ f y) :
    exp (log (1-exp (-1)) + k*(log (√(2*Real.pi))⁻¹ - (x+1)^2/2)) ≤ jump k f q L c := by
  classical
  let S := Set.Icc x (x+1)
  let A := Set.univ.pi (fun _ : Fin k => S)
  have hm : MeasurableSet A := MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
  have hp : 0 < 1-exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have ha : (base k).real A = ((gaussianReal 0 1).real S)^k := by
    simp [measureReal_def, base, A, Measure.pi_pi]
  rw [Real.exp_add, Real.exp_log hp, Real.exp_natCast_mul]
  have hle := pow_le_pow_left₀ (exp_nonneg _) (interval_lower hx) k
  refine (mul_le_mul_of_nonneg_left hle hp.le).trans ?_
  have hi := (integrable_const (μ := base k) (1-exp (-1))).indicator hm
  have he : ∫ z, A.indicator (fun _ => 1-exp (-1)) z ∂base k =
      (1-exp (-1))*((gaussianReal 0 1).real S)^k := by
    rw [integral_indicator hm, setIntegral_const, ha, smul_eq_mul, mul_comm]
  rw [← he]
  apply integral_mono hi (payoff_int hf _ _ _ _)
  intro z
  by_cases hz : z ∈ A
  · have hy (i : Fin k) := hl (z i) (hz i (Set.mem_univ _)).1
    rw [Set.indicator_of_mem hz, payoff, ite_eq_left (show ∀ i, c < f (z i) by
      intro i; linarith [hy i])]
    apply le_max_of_le_right
    apply sub_le_sub_left
    rw [Real.exp_le_exp]
    refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      show q*L-f (z i) ≤ -1 by linarith [hy i])).trans ?_
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
    simp
    linarith
  · rw [Set.indicator_of_notMem hz]
    exact (payoff_range _ _ _ _ _).1

/-- An exponential test for the sum, with possibly different slopes in different slots. -/
def test (v d : Fin n → ℝ) (z : Fin n → ℝ) := exp (∑ i, (v i*z i + d i))

lemma test_mean (v d : Fin n → ℝ) :
    ∫ z, test v d z ∂base n = exp (∑ i, ((v i)^2/2 + d i)) := by
  simp only [base, test, Real.exp_sum]
  rw [integral_fintype_prod_eq_prod (fun i y => exp (v i*y + d i))]
  simp_rw [normal_exp]

lemma test_int (v d : Fin n → ℝ) : Integrable (test v d) (base n) :=
  intOfNe (by rw [test_mean]; positivity)

lemma jump_upper {f : ℝ → ℝ} {a s q L C : ℝ} (ha : 0 < a) (hs : 0 < s) (hL : 0 ≤ L)
    (hu : ∀ y, f y ≤ q*L + a*(y-s*L) + C) (k : ℕ) (c : ℝ) :
    jump k f q L c ≤ exp (k*(-(s*L)^2/2 + s*L/a*C)) := by
  let v : Fin k → ℝ := fun _ => s*L
  let d : Fin k → ℝ := fun _ => -(s*L)^2 + s*L/a*C
  have he : ∫ z, test v d z ∂base k = exp (k*(-(s*L)^2/2 + s*L/a*C)) := by
    rw [test_mean]
    simp [v,d]
    ring_nf
  rw [← he]
  apply integral_mono_of_nonneg (ae_of_all _ (fun z => (payoff_range _ _ _ _ _).1)) (test_int _ _)
  refine ae_of_all _ (fun z => ?_)
  by_cases hz : 0 < payoff f q L c z
  · apply (payoff_range _ _ _ _ _).2.trans
    rw [test, Real.one_le_exp_iff]
    have hsum : ∑ i, (q*L - f (z i)) < 0 := by
      unfold payoff at hz
      split at hz
      · exact Real.exp_lt_one_iff.mp (by grind)
      · exact (lt_irrefl _ hz).elim
    have hh := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ s*L/a by positivity) hsum.le
    rw [Finset.mul_sum] at hh
    refine (neg_nonneg.mpr hh).trans ?_
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro i _
    dsimp [v,d]
    have h := mul_le_mul_of_nonneg_left (hu (z i)) (show 0 ≤ s*L/a by positivity)
    have h' : s*L/a * (a*(z i-s*L)) = s*L*(z i-s*L) := by field_simp
    linarith
  · exact (le_of_not_gt hz).trans (exp_nonneg _)

/-- On a slot removed by the cutoff, decrease the Chernoff slope by q/(2a).
The resulting strict quadratic gap also works for q below one. -/
lemma cutoff_loss {f : ℝ → ℝ} (hf : Measurable f) {a s q L C c : ℝ}
    (ha : 0 < a) (hq : 0 < q) (hqs : q ≤ a*s) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hc : 0 ≤ c) (hc' : c ≤ q*L/2)
    (hu : ∀ y, f y ≤ q*L + a*(y-s*L) + C) (k : ℕ) :
    jump k f q L 0 - jump k f q L c ≤
      k * exp (k*(-(s*L)^2/2 + s*L/a*C) - (q/(2*a)*L)^2/2) := by
  classical
  let h := q/(2*a)
  have hh : 0 < h := by unfold h; positivity
  have hh' : h ≤ s := (div_le_iff₀ (by positivity : 0 < 2*a)).mpr (by nlinarith)
  have hq' : h*a = q/2 := by unfold h; field_simp
  let v (i j : Fin k) := if j = i then (s-h)*L else s*L
  let d (i j : Fin k) := -(v i j)*(s*L) + s*L/a*C - (if j = i then (h*L)^2 else 0)
  have hm (i : Fin k) : ∫ z, test (v i) (d i) z ∂base k =
      exp (k*(-(s*L)^2/2 + s*L/a*C) - (h*L)^2/2) := by
    rw [test_mean]
    have he (j : Fin k) : (v i j)^2/2 + d i j =
        (-(s*L)^2/2 + s*L/a*C) - (if j = i then (h*L)^2/2 else 0) := by
      by_cases hj : j = i <;> simp [v,d,hj] <;> ring
    simp_rw [he, Finset.sum_sub_distrib]
    simp [mul_add]
  have he : ∫ z, ∑ i, test (v i) (d i) z ∂base k =
      k * exp (k*(-(s*L)^2/2 + s*L/a*C) - (h*L)^2/2) := by
    rw [integral_finsetSum _ (fun i _ => test_int (v i) (d i))]
    simp [hm]
  rw [← he, jump, jump, ← integral_sub (payoff_int hf _ _ _ _) (payoff_int hf _ _ _ _)]
  apply integral_mono ((payoff_int hf _ _ _ _).sub (payoff_int hf _ _ _ _))
    (integrable_finsetSum _ (fun i _ => test_int (v i) (d i)))
  intro z
  have hn (i : Fin k) (_ : i ∈ Finset.univ) : 0 ≤ test (v i) (d i) z := exp_nonneg _
  by_cases hz : payoff f q L c z < payoff f q L 0 z
  · have hb : ¬ ∀ i, c < f (z i) := by
      intro hall
      have ha' (i) := hc.trans_lt (hall i)
      simp [payoff, hall, ha'] at hz
    push Not at hb
    obtain ⟨i,hi⟩ := hb
    have hz' := (payoff_range _ _ _ _ _).1.trans_lt hz
    have hsum : ∑ j, (q*L - f (z j)) < 0 := by
      unfold payoff at hz'
      split at hz'
      · exact Real.exp_lt_one_iff.mp (by grind)
      · exact (lt_irrefl _ hz').elim
    refine le_trans ?_ (Finset.single_le_sum hn (Finset.mem_univ i))
    refine le_trans ((sub_le_self _ (payoff_range _ _ _ _ _).1).trans
      (payoff_range _ _ _ _ _).2) ?_
    rw [test, Real.one_le_exp_iff]
    have hs : 0 < s := hh.trans_le hh'
    have hmul := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ s*L/a by positivity) hsum.le
    rw [Finset.mul_sum] at hmul
    refine (neg_nonneg.mpr hmul).trans ?_
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro j _
    have hu' := mul_le_mul_of_nonneg_left (hu (z j))
      (show 0 ≤ v i j / a by
        unfold v
        split <;> exact div_nonneg (mul_nonneg (by linarith) hL) ha.le)
    have hcancel : v i j / a * (a*(z j-s*L)) = v i j * (z j-s*L) := by field_simp
    by_cases hj : j = i
    · subst j
      have hgap := mul_le_mul_of_nonneg_left (hi.trans hc') (show 0 ≤ h*L/a by positivity)
      have heq : h*L/a*(q*L/2) = (h*L)^2 := by rw [show q = 2*(h*a) by linarith]; field_simp
      have hpos : 0 ≤ h*L/a*C := by positivity
      simp only [d,v,ite_true] at hu' hcancel ⊢
      simp only [div_eq_mul_inv] at hu' hcancel hgap heq hpos ⊢
      linarith only [hu', hcancel, hgap, heq, hpos]
    · simp [d,v,hj] at hu' hcancel ⊢
      linarith
  · exact (sub_nonpos.mpr (le_of_not_gt hz)).trans (Finset.sum_nonneg hn)

def ell (n : ℕ) := log n

lemma ell_top : Tendsto ell atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

def JumpLaw (k : ℕ) (f : ℝ → ℝ → ℝ) (q rate : ℝ) : Prop :=
  ∀ c : ℕ → ℝ, (∀ᶠ n in atTop, 0 ≤ c n) →
    Tendsto (fun n => c n / ell n) atTop (𝓝 0) →
    Tendsto (fun n => -log (jump k (f (ell n)) q (ell n) (c n)) / (ell n)^2) atTop (𝓝 rate) ∧
    Tendsto (fun n => jump k (f (ell n)) q (ell n) (c n) /
      jump k (f (ell n)) q (ell n) 0) atTop (𝓝 1)

lemma quadratic_limit (a b c : ℝ) :
    Tendsto (fun n => (a*(ell n)^2+b*ell n+c)/(ell n)^2) atTop (𝓝 a) := by
  have h := ((tendsto_const_nhds (x := a)).add ((tendsto_const_nhds (x := b)).div_atTop ell_top)).add
    ((tendsto_const_nhds (x := c)).div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp ell_top))
  simp only [add_zero] at h
  refine h.congr' ?_
  filter_upwards [ell_top.eventually (eventually_gt_atTop 0)] with n hn
  simp only [Function.comp_apply]
  field_simp

lemma jump_law {k : ℕ} (hk : 0 < k) {f : ℝ → ℝ → ℝ} {a s q C B : ℝ}
    (ha : 0 < a) (hs : 0 < s) (hq : 0 < q) (hqs : q ≤ a*s) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hf : ∀ L, Measurable (f L))
    (hu : ∀ L, 1 ≤ L → ∀ y, f L y ≤ q*L + a*(y-s*L) + C)
    (hl : ∀ L, 1 ≤ L → ∀ y, s*L+B ≤ y → q*L+1 ≤ f L y) :
    JumpLaw k f q (k*s^2/2) := by
  intro c hc ht
  let R := k*s^2/2
  let lo := fun L => log (1-exp (-1)) + k*(log (√(2*Real.pi))⁻¹ - (s*L+B+1)^2/2)
  let up := fun L => k*(-(s*L)^2/2 + s*L/a*C)
  let gap := fun L => (q/(2*a)*L)^2/2
  let I := fun n v => jump k (f (ell n)) q (ell n) v
  have ev : ∀ᶠ n in atTop, 1 ≤ ell n ∧ 0 ≤ c n ∧ c n ≤ q*ell n/2 := by
    filter_upwards [hc, ht.eventually_lt_const (half_pos hq),
      ell_top.eventually (eventually_ge_atTop 1)] with n hn ht' hL
    exact ⟨hL,hn,by linarith [(div_lt_iff₀ (show 0 < ell n by linarith)).mp ht']⟩
  have lower (n : ℕ) (h : 1 ≤ ell n) (v : ℝ) (hv : v ≤ q*ell n) :
      exp (lo (ell n)) ≤ I n v := by
    have := show 0 < ell n by linarith
    exact jump_lower hk (hf _) (by positivity : 0 ≤ s*ell n+B) hv (hl _ h)
  have hlo : Tendsto (fun n => lo (ell n)/(ell n)^2) atTop (𝓝 (-R)) := by
    refine (quadratic_limit (-R) (-(k:ℝ)*s*(B+1)) (lo 0)).congr ?_
    intro n
    dsimp [lo,R]
    ring
  have hup : Tendsto (fun n => up (ell n)/(ell n)^2) atTop (𝓝 (-R)) := by
    refine (quadratic_limit (-R) (k*s/a*C) 0).congr ?_
    intro n
    dsimp [up,R]
    ring
  constructor
  · have h₁ := hup.neg
    have h₂ := hlo.neg
    simp only [neg_neg, ← neg_div] at h₁ h₂
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂
    · filter_upwards [ev] with n hn
      have hL : 0 < ell n := by linarith [hn.1]
      have hp := (exp_pos _).trans_le (lower n hn.1 (c n) (by linarith [hn.2.2, mul_pos hq hL]))
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      exact neg_le_neg ((Real.log_le_iff_le_exp hp).mpr (jump_upper ha hs hL.le (hu _ hn.1) k _))
    · filter_upwards [ev] with n hn
      have hL : 0 < ell n := by linarith [hn.1]
      have h := Real.log_le_log (exp_pos _) (lower n hn.1 (c n) (by linarith [hn.2.2, mul_pos hq hL]))
      rw [Real.log_exp] at h
      exact div_le_div_of_nonneg_right (neg_le_neg h) (sq_nonneg _)
  · have hg : Tendsto (fun n => gap (ell n)/(ell n)^2) atTop (𝓝 ((q/(2*a))^2/2)) := by
      refine (quadratic_limit _ 0 0).congr ?_
      intro n
      dsimp [gap]
      ring
    have hd := (hup.sub hg).sub hlo
    have hneg : -R - (q / (2*a))^2/2 - -R < 0 := by
      have : 0 < (q/(2*a))^2/2 := by positivity
      linarith
    have hd' : Tendsto (fun n => up (ell n) - gap (ell n) - lo (ell n)) atTop atBot := by
      refine (hd.neg_mul_atTop hneg ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp ell_top)).congr' ?_
      filter_upwards [ev] with n hn
      have hL : 0 < ell n := by linarith [hn.1]
      simp only [Function.comp_apply, ← sub_div]
      field_simp
    have hh := ((Real.tendsto_exp_atBot.comp hd').const_mul (k:ℝ)).const_sub 1
    rw [mul_zero, sub_zero] at hh
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hh tendsto_const_nhds
    · filter_upwards [ev] with n hn
      have hL : 0 < ell n := by linarith [hn.1]
      have h0 := lower n hn.1 0 (by positivity)
      have hdif := cutoff_loss (hf _) ha hq hqs hL.le hC hn.2.1 hn.2.2 (hu _ hn.1) k
      change 1 - k * exp (up (ell n) - gap (ell n) - lo (ell n)) ≤ I n (c n) / I n 0
      rw [le_div_iff₀ ((exp_pos _).trans_le h0), sub_mul, one_mul]
      apply sub_le_comm.mpr
      refine hdif.trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h0 (by positivity))
      rw [mul_assoc, ← Real.exp_add, sub_add_cancel]
    · filter_upwards [ev] with n hn
      have hL : 0 < ell n := by linarith [hn.1]
      apply (div_le_one ((exp_pos _).trans_le (lower n hn.1 0 (by positivity)))).mpr
      apply integral_mono (payoff_int (hf _) _ _ _ _) (payoff_int (hf _) _ _ _ _)
      intro z
      unfold payoff
      split
      · next h => rw [ite_eq_left (show ∀ i, 0 < f (ell n) (z i) from fun i => hn.2.1.trans_lt (h i))]
      · split <;> simp

def logTarget (w L z : ℝ) := w*z + w^2/2 - L

def logForward (u L z : ℝ) :=
  2*u*z + 2*u^2 - log (exp L - 1 + exp (u*z+3*u^2/2))

theorem target_jump {k : ℕ} (hk : 0 < k) {w q : ℝ} (hw : 0 < w) (hq : 0 < q) :
    JumpLaw k (logTarget w) q (k*((1+q)/w)^2/2) := by
  have he : w*((1+q)/w) = 1+q := by field_simp
  apply jump_law hk hw (by positivity) hq (by linarith) (sq_nonneg w)
    (show 0 ≤ 1/w by positivity)
  · intro L
    unfold logTarget
    fun_prop
  · intro L _ y
    unfold logTarget
    linarith [congrArg (fun x => x*L) he, sq_nonneg w]
  · intro L _ y hy
    unfold logTarget
    have h : w*(1/w) = 1 := by field_simp
    linarith [mul_le_mul_of_nonneg_left hy hw.le, congrArg (fun x => x*L) he, sq_nonneg w]

lemma forward_bounds (u : ℝ) {L : ℝ} (hL : 1 ≤ L) (y : ℝ) :
    logForward u L y ≤ 2*u*y - L + (2*u^2 + log 2) ∧
    logForward u L y ≤ u*y + (2*u^2 + log 2) ∧
    min (2*u*y-L) (u*y) - log 2 ≤ logForward u L y := by
  have h2 : (2:ℝ) ≤ exp L := by linarith [Real.add_one_le_exp L]
  let d := u*y+3*u^2/2
  have hp := exp_pos d
  have h₁ := Real.log_le_log (half_pos (exp_pos L))
    (show exp L/2 ≤ exp L-1+exp d by linarith)
  rw [Real.log_div (exp_pos _).ne' (by norm_num), Real.log_exp] at h₁
  have h₂ := Real.log_le_log hp (show exp d ≤ exp L-1+exp d by linarith)
  rw [Real.log_exp] at h₂
  have h₃ : log (exp L-1+exp d) ≤ log 2 + max L d := by
    rw [Real.log_le_iff_le_exp (by linarith), Real.exp_add (log 2), Real.exp_log (by norm_num)]
    linarith [Real.exp_le_exp.mpr (le_max_left L d), Real.exp_le_exp.mpr (le_max_right L d)]
  have hl := Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
  unfold logForward
  dsimp [d] at h₁ h₂ h₃
  refine ⟨by linarith, by linarith [sq_nonneg u], ?_⟩
  rcases max_choice L (u*y+3*u^2/2) with h|h <;> rw [h] at h₃
  · linarith [min_le_left (2*u*y-L) (u*y), sq_nonneg u]
  · linarith [min_le_right (2*u*y-L) (u*y), sq_nonneg u]

theorem forward_jump {k : ℕ} (hk : 0 < k) {q : ℝ} (hu : 0 < u) (hq : 0 < q) :
    JumpLaw k (logForward u) q (k*(max ((1+q)/(2*u)) (q/u))^2/2) := by
  let s := max ((1+q)/(2*u)) (q/u)
  let B := (1+log 2)/u
  have hlog := Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
  have hB : 0 ≤ B := by unfold B; positivity
  have h₁ : 1+q ≤ 2*u*s := by
    rw [mul_comm, ← div_le_iff₀ (by positivity : 0 < 2*u)]
    exact le_max_left _ _
  have h₂ : q ≤ u*s := by
    rw [mul_comm, ← div_le_iff₀ hu]
    exact le_max_right _ _
  have hs : 0 < s := lt_of_lt_of_le (by positivity : 0 < q/u) (le_max_right _ _)
  have hf : ∀ L, Measurable (logForward u L) := by intro L; unfold logForward; fun_prop
  have hl (L : ℝ) (hL : 1 ≤ L) (y : ℝ) (hy : s*L+B ≤ y) : q*L+1 ≤ logForward u L y := by
    have he : u*B = 1+log 2 := by unfold B; field_simp
    apply le_trans _ (forward_bounds u hL y).2.2
    rw [le_sub_iff_add_le, le_min_iff]
    have h := mul_le_mul_of_nonneg_left hy hu.le
    constructor
    · linarith [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ L by linarith)]
    · linarith [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ L by linarith)]
  have hC : 0 ≤ 2*u^2+log 2 := by positivity
  rcases max_choice ((1+q)/(2*u)) (q/u) with h|h
  · apply jump_law hk (by positivity : 0 < 2*u) hs hq (by linarith) hC hB hf _ hl
    intro L hL y
    have he : 2*u*s = 1+q := by unfold s; rw [h]; field_simp
    linarith [(forward_bounds u hL y).1, congrArg (fun x => x*L) he]
  · apply jump_law hk hu hs hq h₂ hC hB hf _ hl
    intro L hL y
    have he : u*s = q := by unfold s; rw [h]; field_simp
    linarith [(forward_bounds u hL y).2.1, congrArg (fun x => x*L) he]

theorem canonical_cut (k : ℕ) (f : ℝ → ℝ → ℝ) (q rate : ℝ) (h : JumpLaw k f q rate) :
    Tendsto (fun n => jump k (f (ell n)) q (ell n) (3*(ell n)^((3:ℝ)/4)/2) /
      jump k (f (ell n)) q (ell n) 0) atTop (𝓝 1) := by
  apply (h _ _ _).2
  · filter_upwards [ell_top.eventually (eventually_gt_atTop 0)] with n hn
    positivity
  · have ht := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/4)).comp ell_top).const_mul (3/2)
    rw [mul_zero] at ht
    refine ht.congr' ?_
    filter_upwards [ell_top.eventually (eventually_gt_atTop 0)] with n hn
    simp only [Function.comp_apply]
    rw [show -((1:ℝ)/4) = 3/4 - 1 by norm_num, Real.rpow_sub_one hn.ne']
    ring

lemma gaussian_cdf (μ x : ℝ) :
    (gaussianReal μ 1) (Set.Iic x) = (gaussianReal 0 1) (Set.Iic (x-μ)) := by
  have he := gaussianReal_map_add_const (μ := 0) (v := 1) μ
  rw [zero_add] at he
  rw [← he, Measure.map_apply (by fun_prop) measurableSet_Iic]
  congr 1
  ext
  exact le_sub_iff_add_le.symm

lemma ordered_tv {μ ν : ℝ} (h : ν ≤ μ) :
    tvProb (gaussianReal μ 1) (gaussianReal ν 1) ≤ (μ-ν) / √(2*Real.pi) := by
  let m := (μ+ν)/2
  have hd : IsHahnDecomposition (gaussianReal μ 1) (gaussianReal ν 1) (Set.Iic m) := by
    refine ⟨measurableSet_Iic, ?_, ?_⟩
    all_goals
      apply Measure.le_iff.mpr
      intro A hA
      rw [Measure.restrict_apply hA, Measure.restrict_apply hA,
        gaussianReal_apply _ one_ne_zero, gaussianReal_apply _ one_ne_zero]
      apply setLIntegral_mono (measurable_gaussianPDF _ _)
      intro x hx
      simp only [gaussianPDF, gaussianPDFReal, NNReal.coe_one, mul_one]
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [Real.exp_le_exp]
    · have h' : x ≤ m := hx.2
      unfold m at h'
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ μ+ν-2*x by linarith)]
    · have h' : m < x := not_le.mp (show ¬ x ≤ m from hx.2)
      unfold m at h'
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2*x-(μ+ν) by linarith)]
  rw [tvProb_eq_of_isHahnDecomposition _ _ hd, gaussian_cdf ν, gaussian_cdf μ]
  have hs : m-μ ≤ m-ν := by linarith
  rw [← measureReal_def, ← measureReal_def, ← measureReal_sdiff (Set.Iic_subset_Iic.mpr hs)
    measurableSet_Iic, Set.Iic_sdiff_Iic, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]
  refine (setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
    (integrableOn_const (C := (√(2*Real.pi))⁻¹) (by finiteness)) measurableSet_Ioc ?_).trans ?_
  · intro x _
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one]
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)))
  · rw [setIntegral_const, Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr hs), smul_eq_mul]
    exact le_of_eq (by ring)

theorem gaussian_tv (μ ν : ℝ) :
    tvProb (gaussianReal μ 1) (gaussianReal ν 1) ≤ |μ-ν| / √(2*Real.pi) := by
  rcases le_total ν μ with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact ordered_tv h
  · rw [tvProb_comm, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    exact ordered_tv h

theorem hockey_event_tv {Ω : Type*} [MeasurableSpace Ω] (P Q P' Q' : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure P']
    [IsProbabilityMeasure Q'] {t : ℝ} (ht : 0 ≤ t) {A : Set Ω} (hA : MeasurableSet A) :
    |(P.real A - t*Q.real A) - (P'.real A - t*Q'.real A)| ≤ tvProb P P' + t*tvProb Q Q' := by
  rw [show P.real A - t*Q.real A - (P'.real A - t*Q'.real A) =
      (P.real A-P'.real A) - t*(Q.real A-Q'.real A) by ring]
  refine (abs_sub _ _).trans (add_le_add (abs_sub_le_tvProb _ _ hA) ?_)
  rw [abs_mul, abs_of_nonneg ht]
  exact mul_le_mul_of_nonneg_left (abs_sub_le_tvProb _ _ hA) ht

/-! ### Forward log-order moment rate -/

def forwardMoment (u c L : ℝ) :=
  ∫ z, exp ((c*L-1)*logForward u L z) ∂gaussianReal 0 1

lemma forward_saddle {c a s p : ℝ} (hu : 0 < u) (hc : 0 < c) (hs : 0 < s) (he : c*a = s)
    (hp : p ≤ 2*u*s-1) (hp' : p ≤ u*s)
    (ht : ∀ L y : ℝ, 1 ≤ L → min (2*u*y-L) (u*y) ≤ p*L + a*(y-s*L)) :
    Tendsto (fun n => log (forwardMoment u c (ell n))/(ell n)^2) atTop (𝓝 (c*p-s^2/2)) := by
  let C := 2*u^2+log 2
  let K := log (√(2*Real.pi))⁻¹
  let A := fun L => K - (s*L+1)^2/2 + (c*L-1)*(p*L-log 2)
  let B := fun L => ((c*L-1)*a)^2/2 + (c*L-1)*(p*L-a*(s*L)+C)
  have bound (L : ℝ) (hL : 1 ≤ L) (hl : 1 ≤ c*L) :
      exp (A L) ≤ forwardMoment u c L ∧ forwardMoment u c L ≤ exp (B L) := by
    let F := fun z => exp ((c*L-1)*logForward u L z)
    let G := fun z => exp ((c*L-1)*a*z + (c*L-1)*(p*L-a*(s*L)+C))
    have hg : ∫ z, G z ∂gaussianReal 0 1 = exp (B L) := normal_exp _ _
    have hi : Integrable G (gaussianReal 0 1) := intOfNe (by rw [hg]; positivity)
    have hfg : F ≤ G := by
      intro y
      apply Real.exp_le_exp.mpr
      obtain ⟨hb,hb',_⟩ := forward_bounds u hL y
      have hh : logForward u L y ≤ p*L+a*(y-s*L)+C := by
        have h := ht L y hL
        unfold C
        rcases min_choice (2*u*y-L) (u*y) with H|H <;> rw [H] at h <;> linarith
      linarith [mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hl)]
    have hf : Integrable F (gaussianReal 0 1) := hi.mono' (by unfold F logForward; fun_prop)
      (ae_of_all _ (fun y => by rw [Real.norm_eq_abs, abs_of_pos (show 0 < F y from exp_pos _)]; exact hfg y))
    refine ⟨?_, (integral_mono hf hi hfg).trans hg.le⟩
    let S := Set.Icc (s*L) (s*L+1)
    let r := exp ((c*L-1)*(p*L-log 2))
    have hL' : 0 ≤ L := by linarith
    have hm : MeasurableSet S := measurableSet_Icc
    have h0 := interval_lower (mul_nonneg hs.le hL')
    have hh : exp (A L) ≤ ∫ z, S.indicator (fun _ => r) z ∂gaussianReal 0 1 := by
      rw [integral_indicator hm, setIntegral_const, smul_eq_mul]
      unfold A
      rw [Real.exp_add]
      exact mul_le_mul_of_nonneg_right h0 (exp_nonneg _)
    refine hh.trans (integral_mono ((integrable_const _).indicator hm) hf ?_)
    intro y
    by_cases hy : y ∈ S
    · rw [Set.indicator_of_mem hy]
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hl)
      apply le_trans _ (forward_bounds u hL y).2.2
      have hy' : s*L ≤ y := hy.1
      apply sub_le_sub (le_min _ _) le_rfl
      · linarith [mul_le_mul_of_nonneg_right hp hL', mul_le_mul_of_nonneg_left hy' hu.le]
      · linarith [mul_le_mul_of_nonneg_right hp' hL', mul_le_mul_of_nonneg_left hy' hu.le]
    · rw [Set.indicator_of_notMem hy]
      exact exp_nonneg _
  have ev : ∀ᶠ n in atTop, 1 ≤ ell n ∧ 1 ≤ c*ell n := by
    filter_upwards [ell_top.eventually (eventually_ge_atTop 1),
      ell_top.eventually (eventually_ge_atTop (1/c))] with n hn hm
    exact ⟨hn,by rw [mul_comm]; exact (div_le_iff₀ hc).mp hm⟩
  have ha : Tendsto (fun n => A (ell n)/(ell n)^2) atTop (𝓝 (c*p-s^2/2)) := by
    refine (quadratic_limit _ (-s-c*log 2-p) (A 0)).congr ?_
    intro n
    unfold A
    ring
  have hb : Tendsto (fun n => B (ell n)/(ell n)^2) atTop (𝓝 (c*p-s^2/2)) := by
    refine (quadratic_limit _ (-c*a^2+c*C-p+a*s) (B 0)).congr ?_
    intro n
    unfold B
    rw [← he]
    ring
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ha hb
  · filter_upwards [ev] with n hn
    have h := Real.log_le_log (exp_pos _) (bound _ hn.1 hn.2).1
    rw [Real.log_exp] at h
    exact div_le_div_of_nonneg_right h (sq_nonneg _)
  · filter_upwards [ev] with n hn
    have h := bound _ hn.1 hn.2
    exact div_le_div_of_nonneg_right ((Real.log_le_iff_le_exp ((exp_pos _).trans_le h.1)).mpr h.2)
      (sq_nonneg _)

def forwardRate (u c : ℝ) :=
  if 2*u^2*c ≤ 1 then 2*u^2*c^2-c
  else if u^2*c ≤ 1 then c-1/(2*u^2) else u^2*c^2/2

theorem forward_rate {c : ℝ} (hu : 0 < u) (hc : 0 < c) :
    Tendsto (fun n => log (forwardMoment u c (ell n))/(ell n)^2) atTop (𝓝 (forwardRate u c)) := by
  unfold forwardRate
  split
  · next h =>
      rw [show 2*u^2*c^2-c = c*(2*u*(c*(2*u))-1) - (c*(2*u))^2/2 by ring]
      apply forward_saddle hu hc (by positivity) rfl le_rfl (by linarith)
      intro L y _
      exact (min_le_left _ _).trans_eq (by ring)
  · next h =>
      split
      · next h' =>
          rw [show c-1/(2*u^2) = c*1 - (1/u)^2/2 by field_simp]
          have he : c*(1/u/c) = 1/u := by field_simp
          have he' : u*(1/u) = 1 := by field_simp
          apply forward_saddle hu hc (by positivity) he (by linarith) he'.ge
          intro L y _
          have ha : u ≤ 1/u/c := by
            rw [le_div_iff₀ hc, le_div_iff₀ hu]
            linarith
          have hb : 1/u/c ≤ 2*u := by
            rw [div_le_iff₀ hc, div_le_iff₀ hu]
            linarith
          rcases le_total y (1/u*L) with h₁|h₁
          · apply le_trans (min_le_left _ _)
            linarith [mul_le_mul_of_nonpos_right hb (sub_nonpos.mpr h₁), congrArg (fun x => x*L) he']
          · apply le_trans (min_le_right _ _)
            linarith [mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr h₁), congrArg (fun x => x*L) he']
      · next h' =>
          rw [show u^2*c^2/2 = c*(u*(c*u)) - (c*u)^2/2 by ring]
          apply forward_saddle hu hc (by positivity) rfl (by linarith) le_rfl
          intro L y _
          exact (min_le_right _ _).trans_eq (by ring)

/-! ### Rényi composition via nonnegative test functions -/

section Duality

variable {Ω Γ : Type} [MeasurableSpace Ω] [MeasurableSpace Γ] {P Q : Measure Ω}
  {p q : ℝ} {M N : ℝ≥0∞}

/-- Dual form of a bound on the p-th raw likelihood moment. -/
def Dual (p q : ℝ) (M : ℝ≥0∞) (P Q : Measure Ω) :=
  ∀ f : Ω → ℝ≥0∞, Measurable f →
    ∫⁻ x, f x ∂P ≤ M ^ p⁻¹ * (∫⁻ x, f x ^ q ∂Q) ^ q⁻¹

lemma dual_of_moment [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hp : p.HolderConjugate q) (hac : P ≪ Q)
    (h : ∫⁻ x, (P.rnDeriv Q x)^p ∂Q ≤ M) : Dual p q M P Q := by
  intro f hf
  rw [← lintegral_rnDeriv_mul hac hf.aemeasurable]
  have h' := ENNReal.lintegral_mul_le_Lp_mul_Lq Q hp
    (P.measurable_rnDeriv Q).aemeasurable hf.aemeasurable
  simp only [one_div] at h'
  exact h'.trans (mul_le_mul_left (ENNReal.rpow_le_rpow h (inv_nonneg.mpr hp.nonneg)) _)

lemma dual_ac (hp : p.HolderConjugate q) (h : Dual p q M P Q) : P ≪ Q := by
  apply Measure.AbsolutelyContinuous.mk
  intro A hA hn
  have he : ∀ x, (A.indicator (1 : Ω → ℝ≥0∞) x)^q = A.indicator 1 x := by
    intro x
    by_cases hx : x ∈ A <;> simp [hx, ENNReal.zero_rpow_of_pos hp.symm.pos]
  have ht := h (A.indicator (1 : Ω → ℝ≥0∞)) (measurable_const.indicator hA)
  simp only [he, lintegral_indicator_one hA, hn, ENNReal.zero_rpow_of_pos (inv_pos.mpr hp.symm.pos),
    mul_zero, nonpos_iff_eq_zero] at ht
  exact ht

lemma dual_moment [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hp : p.HolderConjugate q) (h : Dual p q M P Q) :
    ∫⁻ x, (P.rnDeriv Q x)^p ∂Q ≤ M := by
  let L := P.rnDeriv Q
  have hL : Measurable L := P.measurable_rnDeriv Q
  let f := fun (n : ℕ) x => L x ^ (p-1) ⊓ (n:ℝ≥0∞)
  have hf (n : ℕ) : Measurable (f n) := by unfold f; fun_prop
  have hs : 0 ≤ p-1 := sub_nonneg.mpr (Real.holderConjugate_iff.mp hp).1.le
  have he (x : Ω) : L x ^ p = L x * L x ^ (p-1) := by
    conv_rhs => lhs; rw [← ENNReal.rpow_one (L x)]
    rw [← ENNReal.rpow_add_of_nonneg _ _ zero_le_one hs, add_sub_cancel]
  have hi (x : Ω) : L x ^ (p-1) = ⨆ n, f n x := by
    unfold f
    rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  change ∫⁻ x, L x ^ p ∂Q ≤ M
  simp_rw [he]
  rw [lintegral_rnDeriv_mul (dual_ac hp h) (hL.pow_const _).aemeasurable]
  simp_rw [hi]
  rw [lintegral_iSup hf (fun n m hnm x => inf_le_inf_left _ (Nat.cast_le.mpr hnm))]
  apply iSup_le
  intro n
  let I := ∫⁻ x, f n x ∂P
  have hI : I ≠ ∞ := by
    have hu : I ≤ ∫⁻ _x, (n:ℝ≥0∞) ∂P := lintegral_mono (fun _ => inf_le_right)
    exact ne_top_of_le_ne_top (by simp) hu
  have hb : ∫⁻ x, (f n x)^q ∂Q ≤ I := by
    unfold I
    rw [← lintegral_rnDeriv_mul (dual_ac hp h) (hf n).aemeasurable]
    apply lintegral_mono
    intro x
    have hq : 0 ≤ q-1 := sub_nonneg.mpr (Real.holderConjugate_iff.mp hp.symm).1.le
    have hx : (f n x)^(q-1) ≤ L x := by
      refine (ENNReal.rpow_le_rpow (show f n x ≤ L x ^ (p-1) from inf_le_left) hq).trans_eq ?_
      rw [← ENNReal.rpow_mul, show (p-1)*(q-1) = 1 by linarith [hp.sub_one_mul_conj], ENNReal.rpow_one]
    have hd := mul_le_mul_left hx (f n x)
    change f n x ^ q ≤ L x * f n x
    conv_lhs => rw [show q = (q-1)+1 by ring, ENNReal.rpow_add_of_nonneg _ _ hq zero_le_one,
      ENNReal.rpow_one]
    exact hd
  by_cases hz : I = 0
  · exact hz.le.trans bot_le
  have ht := (h _ (hf n)).trans (mul_le_mul_right
    (ENNReal.rpow_le_rpow hb (inv_nonneg.mpr hp.symm.nonneg)) _)
  apply (ENNReal.rpow_le_rpow_iff (inv_pos.mpr hp.pos)).mp
  apply (ENNReal.mul_le_mul_iff_left (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hz) hI
    (p := q⁻¹)).ne' (ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr hp.symm.nonneg) hI).ne).mp
  rw [← ENNReal.rpow_add_of_nonneg _ _ (inv_nonneg.mpr hp.nonneg) (inv_nonneg.mpr hp.symm.nonneg),
    hp.inv_add_inv_eq_one, ENNReal.rpow_one]
  exact ht

lemma dual_map (h : Dual p q M P Q) {g : Ω → Γ} (hg : Measurable g) :
    Dual p q M (P.map g) (Q.map g) := by
  intro f hf
  rw [lintegral_map hf hg, lintegral_map (hf.pow_const _) hg]
  exact h _ (hf.comp hg)

lemma dual_comp [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {κ η : Kernel Ω Γ} [IsMarkovKernel κ] [IsMarkovKernel η]
    (hp : p.HolderConjugate q) (h : Dual p q M P Q) (h' : ∀ x, Dual p q N (κ x) (η x)) :
    Dual p q (M*N) (P.compProd κ) (Q.compProd η) := by
  intro f hf
  rw [Measure.lintegral_compProd hf, Measure.lintegral_compProd (hf.pow_const _)]
  have hg : Measurable (fun x => ∫⁻ y, f (x,y) ∂κ x) :=
    Measurable.lintegral_kernel_prod_right (κ := κ) hf
  apply (h _ hg).trans
  rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hp.nonneg), mul_assoc]
  apply mul_le_mul_right
  apply (ENNReal.rpow_le_rpow_iff hp.symm.pos).mp
  rw [ENNReal.rpow_inv_rpow hp.symm.pos.ne', ENNReal.mul_rpow_of_nonneg _ _ hp.symm.nonneg,
    ENNReal.rpow_inv_rpow hp.symm.pos.ne', ← lintegral_const_mul _
      (Measurable.lintegral_kernel_prod_right (κ := η) (f := fun x y => f (x,y)^q) (hf.pow_const q))]
  apply lintegral_mono
  intro x
  have hh := ENNReal.rpow_le_rpow (h' x (fun y => f (x,y)) (hf.comp measurable_prodMk_left)) hp.symm.nonneg
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp.symm.nonneg, ENNReal.rpow_inv_rpow hp.symm.pos.ne'] at hh
  exact hh

lemma dual_uniform {ι : Type} [Fintype ι] [Nonempty ι] {μ ν : ι → Measure Ω}
    (hp : p.HolderConjugate q) (h : ∀ i, Dual p q M (μ i) (ν i)) :
    Dual p q M ((Fintype.card ι : ℝ≥0∞)⁻¹ • ∑ i, μ i)
      ((Fintype.card ι : ℝ≥0∞)⁻¹ • ∑ i, ν i) := by
  intro f hf
  let c := (Fintype.card ι : ℝ≥0∞)⁻¹
  let a := fun i => ∫⁻ x, f x ∂μ i
  let b := fun i => ∫⁻ x, f x ^ q ∂ν i
  simp only [lintegral_smul_measure, lintegral_finsetSum_measure, smul_eq_mul]
  change c * ∑ i, a i ≤ M ^ p⁻¹ * (c * ∑ i, b i) ^ q⁻¹
  rw [Finset.mul_sum, Finset.mul_sum]
  have h₁ (i : ι) : c*a i ≤ (c*M)^p⁻¹ * (c*b i)^q⁻¹ := by
    refine (mul_le_mul_right (h i f hf) c).trans_eq ?_
    change c*(M^p⁻¹*(b i)^q⁻¹) = _
    rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hp.nonneg),
      ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hp.symm.nonneg),
      mul_mul_mul_comm, ← ENNReal.rpow_add_of_nonneg _ _ (inv_nonneg.mpr hp.nonneg)
        (inv_nonneg.mpr hp.symm.nonneg), hp.inv_add_inv_eq_one, ENNReal.rpow_one]
  have h₂ := ENNReal.inner_le_Lp_mul_Lq Finset.univ (fun _ : ι => (c*M)^p⁻¹)
    (fun i => (c*b i)^q⁻¹) hp
  simp only [one_div, ENNReal.rpow_inv_rpow hp.pos.ne', ENNReal.rpow_inv_rpow hp.symm.pos.ne',
    Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← mul_assoc] at h₂
  have he : (Fintype.card ι : ℝ≥0∞)*c = 1 :=
    ENNReal.mul_inv_cancel (by simp [Fintype.card_ne_zero]) (by simp)
  rw [he, one_mul] at h₂
  exact (Finset.sum_le_sum (fun i _ => h₁ i)).trans h₂

lemma dual_from_renyi [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hp : p.HolderConjugate q) {ε : ℝ} (he : 0 ≤ ε) (h : renyiDiv p P Q ≤ ENNReal.ofReal ε) :
    Dual p q (ENNReal.ofReal (exp ((p-1)*ε))) P Q := by
  have hp' := (Real.holderConjugate_iff.mp hp).1
  unfold renyiDiv at h
  rw [ite_eq_left hp'] at h
  split at h
  · next hac =>
    apply dual_of_moment hp hac
    let I := ∫⁻ x, P.rnDeriv Q x ^ p ∂Q
    change (if I = ∞ then ∞ else ENNReal.ofReal ((p-1)⁻¹ * log I.toReal)) ≤ _ at h
    split at h
    · exact (ENNReal.ofReal_ne_top (top_unique h)).elim
    · next ht =>
      rw [ENNReal.le_ofReal_iff_toReal_le ht (exp_nonneg _)]
      rcases (ENNReal.toReal_nonneg (a := I)).eq_or_lt with hz|hz
      · exact hz.symm.le.trans (exp_nonneg _)
      · rw [← Real.log_le_iff_le_exp hz]
        exact (inv_mul_le_iff₀ (sub_pos.mpr hp')).mp ((ENNReal.ofReal_le_ofReal_iff he).mp h)
  · exact (ENNReal.ofReal_ne_top (top_unique h)).elim

lemma dual_to_renyi [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hp : p.HolderConjugate q) {ε : ℝ} (he : 0 ≤ ε)
    (h : Dual p q (ENNReal.ofReal (exp ((p-1)*ε))) P Q) :
    renyiDiv p P Q ≤ ENNReal.ofReal ε := by
  have hp' := (Real.holderConjugate_iff.mp hp).1
  have hi := dual_moment hp h
  have ht := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hi
  rw [renyiDiv_of_ac hp' (dual_ac hp h) ht]
  apply ENNReal.ofReal_le_ofReal
  rw [inv_mul_le_iff₀ (sub_pos.mpr hp')]
  rcases (ENNReal.toReal_nonneg (a := ∫⁻ x, P.rnDeriv Q x ^ p ∂Q)).eq_or_lt with hz|hz
  · rw [← hz, log_zero]
    exact mul_nonneg (sub_nonneg.mpr hp'.le) he
  · exact (Real.log_le_iff_le_exp hz).mpr (ENNReal.toReal_le_of_le_ofReal (exp_nonneg _) hi)
end Duality

lemma adaptive_dual {Y : Type} [MeasurableSpace Y] {p q : ℝ} (hp : p.HolderConjugate q)
    (κ : ∀ j, X → Kernel (Fin j → Y) Y) [∀ j x, IsMarkovKernel (κ j x)]
    (x y : X) (v : ℕ → ℝ) (hv : ∀ j, 0 ≤ v j)
    (h : ∀ j hist, renyiDiv p (κ j x hist) (κ j y hist) ≤ ENNReal.ofReal (v j)) (k : ℕ) :
    Dual p q (ENNReal.ofReal (exp ((p-1)*∑ j : Fin k, v j)))
      (adaptivePi κ k x) (adaptivePi κ k y) := by
  induction k with
  | zero =>
    apply dual_from_renyi hp (Finset.sum_nonneg (fun _ _ => hv _))
    simp [adaptivePi]
  | succ k ih =>
    have h' := dual_comp hp ih (κ := κ k x) (η := κ k y)
      (fun z => dual_from_renyi hp (hv k) (h k z))
    rw [← ENNReal.ofReal_mul (exp_nonneg _), ← Real.exp_add, ← mul_add] at h'
    simp only [adaptivePi, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
    exact dual_map h' measurable_finSnoc

/-- Revealing the schedule for the analysis charges E Gaussian releases, for arbitrary p > 1. -/
theorem adaptive_RDP [DecidableEq X] (g : Policy X u) (n b E : ℕ) {p : ℝ} (hp : 1 < p) :
    ProbRDP (transcript g n b E) HammingAdj p (E*(p*(2*u)^2/2)) := by
  have hp0 : 0 < p := by linarith
  refine ⟨transcript_prob g n b E, by positivity, hp, ?_⟩
  intro x y hxy
  have := transcript_prob g n b E x
  have := transcript_prob g n b E y
  by_cases he : x = y
  · subst y; simp
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  have ha : ∀ l, l ≠ i → x l = y l := by
    intro l hl
    by_contra hne
    unfold HammingAdj HammingDist hammingDist at hxy
    exact hl (Finset.card_le_one.mp hxy l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
  have hcon := Real.HolderConjugate.conjExponent hp
  apply dual_to_renyi hcon (by positivity)
  unfold transcript
  apply dual_uniform hcon
  intro perm
  rw [← total_charge perm i]
  apply adaptive_dual hcon
  · intro j
    unfold charge
    split
    · dsimp only
      split <;> positivity
    · exact le_rfl
  · intro j h
    refine batch_compare g perm i ha j h (fun P Q v _ => renyiDiv p P Q ≤ ENNReal.ofReal v)
      _ 0 (by intro μ; simp) ?_
    intro μ ν hd
    rw [renyiDiv_gaussianReal hp μ ν one_ne_zero, NNReal.coe_one, mul_one]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sq_le_sq.mpr (hd.trans (le_abs_self _))) hp0.le) (by norm_num))

/-! ### Identification of the tilted experiment as independent uniform slot mixtures -/

lemma pi_tilt {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (f : Fin n → Ω → ℝ) (hf : ∀ i x, 0 ≤ f i x) (hm : ∀ i, ∫ x, f i x ∂μ = 1) :
    Measure.pi (fun i => μ.withDensity (fun x => ENNReal.ofReal (f i x))) =
      (Measure.pi (fun _ : Fin n => μ)).withDensity
        (fun z => ENNReal.ofReal (∏ i, f i (z i))) := by
  have hi (i) : Integrable (f i) μ := intOfNe (by rw [hm]; norm_num)
  have hp (i) : IsProbabilityMeasure (μ.withDensity (fun x => ENNReal.ofReal (f i x))) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hi i) (ae_of_all _ (hf i)), hm, ENNReal.ofReal_one]
  have hi' : Integrable (fun z => ∏ i, f i (z i)) (Measure.pi (fun _ : Fin n => μ)) :=
    intOfNe (by rw [integral_fintype_prod_eq_prod f]; simp [hm])
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← ofReal_integral_eq_lintegral_ofReal hi'.integrableOn
      (ae_of_all _ (fun z => Finset.prod_nonneg (fun i _ => hf i (z i)))),
    Measure.restrict_pi_pi, integral_fintype_prod_eq_prod f,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (hf i))]
  apply Finset.prod_congr rfl
  intro i _
  rw [withDensity_apply _ (hs i),
    ofReal_integral_eq_lintegral_ofReal (hi i).integrableOn (ae_of_all _ (hf i))]

lemma gaussian_tilt (w : ℝ) :
    (gaussianReal 0 1).withDensity (fun z => ENNReal.ofReal (W w z)) = gaussianReal w 1 := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianReal_of_var_ne_zero w one_ne_zero,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (by unfold W; fun_prop)]
  congr 1
  ext1 z
  simp only [Pi.mul_apply, gaussianPDF, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, W]
  rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
  congr 3
  ring

def slotMixture (n : ℕ) (w : ℝ) :=
  (n : ℝ≥0∞)⁻¹ • ∑ i : Fin n, Measure.pi (fun j : Fin n => gaussianReal (if j = i then w else 0) 1)

lemma slot_mixture_eq (hn : 0 < n) (w : ℝ) :
    slotMixture n w = (base n).withDensity (fun z => ENNReal.ofReal (likelihood w z)) := by
  have he (i : Fin n) :
      Measure.pi (fun j : Fin n => gaussianReal (if j = i then w else 0) 1) =
        (base n).withDensity (fun z => ENNReal.ofReal (W w (z i))) := by
    let v := fun j : Fin n => if j = i then w else 0
    have hm (j : Fin n) : ∫ z, W (v j) z ∂gaussianReal 0 1 = 1 := by
      simp [W, sub_eq_add_neg, normal_exp]
    have ht := pi_tilt (fun j => W (v j)) (fun _ _ => exp_nonneg _) hm
    simp_rw [gaussian_tilt] at ht
    have hh (j : Fin n) (z : ℝ) : W (v j) z = if j = i then W w z else 1 := by
      by_cases hj : j = i <;> simp [v, W, hj]
    simp_rw [hh] at ht
    simpa [v,base] using ht
  ext s hs
  unfold slotMixture
  simp only [he, smul_apply, smul_eq_mul, sum_apply, withDensity_apply _ hs, likelihood,
    ENNReal.ofReal_div_of_pos (show 0 < (n:ℝ) by positivity), ENNReal.ofReal_natCast
    ]
  have hadd (z : Fin n → ℝ) : ENNReal.ofReal (∑ i, W w (z i)) = ∑ i, ENNReal.ofReal (W w (z i)) :=
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => exp_nonneg _)
  simp_rw [hadd, ENNReal.div_eq_inv_mul]
  rw [lintegral_const_mul, lintegral_finsetSum]
  · intro i _
    unfold W
    fun_prop
  · unfold W
    fun_prop

theorem shifted_as_shuffling (hn : 0 < n) (w : ℝ) (E : ℕ) :
    shifted n E w = Measure.pi (fun _ : Fin E => slotMixture n w) := by
  simp_rw [slot_mixture_eq hn]
  exact (pi_tilt (fun _ => likelihood w) (fun _ z => (likelihood_pos w hn z).le)
    (fun _ => likelihood_mean w hn)).symm



/-! ### Critical separation by tilting the target law -/

theorem tilt_identity (u α : ℝ) {n : ℕ} (hn : 0 < n) :
    (∫ z, exp ((α-1)*logForward u (ell n) z) ∂gaussianReal 0 1) =
      J (2*u) n α * ∫ z, exp ((1-α)*log (1 - 1/(n:ℝ) +
        exp (u*z+2*u^2*α-u^2/2-ell n))) ∂gaussianReal 0 1 := by
  let t := 2*u*(α-1)
  let g := fun z => exp ((1-α)*log (1 - 1/(n:ℝ) + exp (u*z+3*u^2/2-ell n)))
  have ht : (∫ z, W t z * g z ∂gaussianReal 0 1) = ∫ z, g (z+t) ∂gaussianReal 0 1 := by
    have hm : Measurable g := by unfold g; fun_prop
    have he := gaussianReal_map_add_const (μ := 0) (v := 1) t
    rw [zero_add] at he
    rw [← integral_map (by fun_prop : AEMeasurable (fun z : ℝ => z+t) (gaussianReal 0 1))
      hm.aestronglyMeasurable, he, ← gaussian_tilt t,
      integral_withDensity_eq_integral_toReal_smul (by unfold W; fun_prop)
        (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
    simp only [W, ENNReal.toReal_ofReal (exp_nonneg _), smul_eq_mul]
  have he (z : ℝ) : g (z+t) = exp ((1-α)*log (1 - 1/(n:ℝ) +
        exp (u*z+2*u^2*α-u^2/2-ell n))) := by
    unfold g t
    ring_nf
  simp_rw [he] at ht
  rw [← ht, ← integral_const_mul, J_exact _ _ hn]
  congr 1
  ext z
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hd : 0 < (n:ℝ)-1 + exp (u*z+3*u^2/2) := by linarith [exp_pos (u*z+3*u^2/2)]
  have hlog : log (1-1/(n:ℝ)+exp (u*z+3*u^2/2-ell n)) =
      log ((n:ℝ)-1+exp (u*z+3*u^2/2))-ell n := by
    rw [ell, Real.exp_sub, Real.exp_log hn0, ← Real.log_div hd.ne' hn0.ne']
    congr 1
    field_simp
  unfold g W logForward
  rw [hlog, ← Real.exp_add, ← Real.exp_add, ell, Real.exp_log hn0]
  unfold t
  congr 1
  ring

lemma critical_identity (hu : 0 < u) (hn : 0 < n) :
    J (2*u) n (ell n/(2*u^2)) = 1 ∧
    forwardMoment u (1/(2*u^2)) (ell n) =
      ∫ z, exp ((1-ell n/(2*u^2))*log (1-1/(n:ℝ) + exp (u*z-u^2/2))) ∂gaussianReal 0 1 := by
  have he : 2*u^2*(ell n/(2*u^2)) = ell n := by field_simp
  have hj : J (2*u) n (ell n/(2*u^2)) = 1 := by
    rw [J_exact _ _ hn, show ell n / (2*u^2)*(2*u)^2/2 = log n by unfold ell; field_simp]
    simp
  refine ⟨hj, ?_⟩
  rw [forwardMoment, show 1/(2*u^2)*ell n = ell n/(2*u^2) by ring, tilt_identity _ _ hn,
    hj, one_mul, he]
  congr 1
  ext z
  ring_nf



lemma log_mix_lower {x r b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1/2) (hr : 0 < r) (hr' : r ≤ 1) :
    r*(x-log r) - 2*b ≤ log (1-b+exp x) := by
  let d := 1-b+exp x
  have hd : 0 < d := by unfold d; linarith [exp_pos x]
  have h₁ := Real.log_le_sub_one_of_pos (div_pos (exp_pos x) (mul_pos hr hd))
  rw [Real.log_div (exp_pos _).ne' (mul_pos hr hd).ne', Real.log_exp,
    Real.log_mul hr.ne' hd.ne'] at h₁
  have h₂ := Real.log_le_sub_one_of_pos (div_pos (show 0 < 1-b by linarith) hd)
  rw [Real.log_div (by linarith) hd.ne'] at h₂
  have he : r*(exp x/(r*d)) + (1-b)/d = 1 := by
    field_simp
    unfold d
    ring
  have h₃ : -2*b ≤ log (1-b) := by
    apply le_trans _ (Real.one_sub_inv_le_log_of_pos (by linarith))
    rw [le_sub_comm, inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith
  change _ ≤ log d
  have hpos : 0 ≤ (1-b)/d := div_nonneg (by linarith) hd.le
  linarith [mul_le_mul_of_nonneg_left h₁ hr.le,
    mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hr'),
    mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr hr'), mul_nonneg hr.le hb, mul_nonneg hr.le hpos]

def critLo (u R : ℝ) := log (√(2*Real.pi))⁻¹ - (R/u+1)^2/2 - 1/(2*u^2)
def critHi (u R : ℝ) := (R/u)^2/2 + 1/u^2 + R/u^2*(u^2/2 + log 4 + log R - R)

lemma critical_bounds (hu : 0 < u) (hn : 2 ≤ n) (hL : 4*u^2 ≤ ell n)
    (hR : 0 < log (ell n)) (hsmall : 4*log (ell n) ≤ ell n) :
    exp (critLo u (log (ell n))) ≤ forwardMoment u (1/(2*u^2)) (ell n) ∧
    forwardMoment u (1/(2*u^2)) (ell n) ≤ exp (critHi u (log (ell n))) := by
  let L := ell n
  let R := log L
  let A := L/(2*u^2)-1
  let b := 1/(n:ℝ)
  let r := R/(A*u^2)
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hL0 : 0 < L := by unfold L; nlinarith
  have hR0 : 0 < R := hR
  have hA : 0 < A := by
    unfold A
    rw [sub_pos, lt_div_iff₀ (by positivity)]
    change _ < ell n
    nlinarith
  have ha : A*u^2 = L/2-u^2 := by unfold A; field_simp
  have ha' : L ≤ 4*(A*u^2) := by change 4*u^2 ≤ L at hL; linarith
  have hb : 0 ≤ b := by unfold b; positivity
  have hb' : b ≤ 1/2 := by unfold b; exact one_div_le_one_div_of_le (by norm_num) hn'
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1 := by
    rw [show r = R/(A*u^2) from rfl, div_le_iff₀ (by positivity)]
    change 4*R ≤ L at hsmall
    linarith
  have he : A*r = R/u^2 := by unfold r; field_simp
  have hlog : log r ≤ log 4 + log R - R := by
    have hrb : r ≤ 4*R/L := by
      unfold r
      rw [div_le_div_iff₀ (by positivity) hL0]
      nlinarith [mul_le_mul_of_nonneg_left ha' hR0.le]
    have h := Real.log_le_log hr hrb
    rw [Real.log_div (by positivity) hL0.ne', Real.log_mul (by norm_num) hR0.ne'] at h
    exact h
  have hAb : 2*A*b ≤ 1/u^2 := by
    unfold b
    have h : L ≤ n := by unfold L ell; linarith [Real.log_le_sub_one_of_pos hn0]
    field_simp
    linarith [sq_nonneg u]
  let F := fun z => exp (-A*log (1-b+exp (u*z-u^2/2)))
  let G := fun z => exp ((-R/u)*z + (1/u^2 + R/u^2*(u^2/2 + log 4 + log R - R)))
  have hg : ∫ z, G z ∂gaussianReal 0 1 = exp (critHi u R) := by
    unfold G critHi
    rw [normal_exp]
    ring_nf
  have hfg : F ≤ G := by
    intro z
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left (log_mix_lower (x := u*z-u^2/2) hb hb' hr hr') hA.le
    have h' := mul_le_mul_of_nonneg_left hlog (show 0 ≤ R/u^2 by positivity)
    have h₁ : A*r*(u*z-u^2/2-log r) = (R/u^2)*(u*z-u^2/2-log r) := by rw [he]
    have h₂ : R/u^2*(u*z) = R/u*z := by field_simp
    simp only [div_eq_mul_inv] at h h₁ h₂ h' hAb ⊢
    linarith only [h,h',hAb,h₁,h₂]
  rw [(critical_identity hu (by omega : 0 < n)).2, show 1 - ell n/(2*u^2) = -A by unfold A L; ring]
  change exp (critLo u R) ≤ (∫ z, F z ∂gaussianReal 0 1) ∧
    (∫ z, F z ∂gaussianReal 0 1) ≤ exp (critHi u R)
  have hi : Integrable G (gaussianReal 0 1) := intOfNe (by rw [hg]; positivity)
  have hm : Measurable F := by unfold F; fun_prop
  have hf : Integrable F (gaussianReal 0 1) := hi.mono' hm.aestronglyMeasurable
    (ae_of_all _ (fun z => by rw [Real.norm_eq_abs, abs_of_pos (show 0 < F z from exp_pos _)]; exact hfg z))
  refine ⟨?_, (integral_mono hf hi hfg).trans hg.le⟩
  let S := Set.Icc (R/u) (R/u+1)
  have hs : MeasurableSet S := measurableSet_Icc
  have hmap := gaussianReal_map_neg (μ := 0) (v := 1)
  rw [neg_zero] at hmap
  have hfi : Integrable (fun z => F (-z)) (gaussianReal 0 1) :=
    (show Integrable F ((gaussianReal 0 1).map (fun z => -z)) by rw [hmap]; exact hf).comp_measurable
      (by fun_prop)
  have he' : (∫ z, F z ∂gaussianReal 0 1) = ∫ z, F (-z) ∂gaussianReal 0 1 := by
    conv_lhs => rw [← hmap]
    rw [integral_map (by fun_prop) hm.aestronglyMeasurable]
  rw [he']
  let c := exp (-(1/(2*u^2)))
  have hlow : exp (critLo u R) ≤ ∫ z, S.indicator (fun _ => c) z ∂gaussianReal 0 1 := by
    rw [integral_indicator hs, setIntegral_const, smul_eq_mul, critLo, sub_eq_add_neg _ (1/(2*u^2)),
      Real.exp_add]
    exact mul_le_mul_of_nonneg_right (interval_lower (by positivity)) (exp_nonneg _)
  apply hlow.trans
  apply integral_mono ((integrable_const _).indicator hs) hfi
  intro z
  by_cases hz : z ∈ S
  · rw [Set.indicator_of_mem hz]
    apply Real.exp_le_exp.mpr
    have hzu : R ≤ u*z := by rw [mul_comm]; exact (div_le_iff₀ hu).mp hz.1
    have h₁ : exp (u*(-z)-u^2/2) ≤ 1/L := by
      rw [one_div, ← Real.exp_log hL0, ← Real.exp_neg, Real.exp_le_exp]
      change _ ≤ -R
      nlinarith
    have h₂ := Real.log_le_sub_one_of_pos
      (show 0 < 1-b+exp (u*(-z)-u^2/2) by linarith [exp_pos (u*(-z)-u^2/2)])
    have h₃ : A*(1/L) ≤ 1/(2*u^2) := by unfold A; field_simp; nlinarith
    linarith [mul_le_mul_of_nonneg_left (show log (1-b+exp (u*(-z)-u^2/2)) ≤ 1/L by linarith) hA.le]
  · rw [Set.indicator_of_notMem hz]
    exact exp_nonneg _



theorem critical_separation (hu : 0 < u) :
    Tendsto (fun n => log (forwardMoment u (1/(2*u^2)) (ell n)) / (log (ell n))^2)
      atTop (𝓝 (-1/(2*u^2))) := by
  let R := fun n => log (ell n)
  have hr : Tendsto R atTop atTop := Real.tendsto_log_atTop.comp ell_top
  have he := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have ev : ∀ᶠ n in atTop,
      exp (critLo u (R n)) ≤ forwardMoment u (1/(2*u^2)) (ell n) ∧
      forwardMoment u (1/(2*u^2)) (ell n) ≤ exp (critHi u (R n)) := by
    filter_upwards [eventually_ge_atTop 2, ell_top.eventually (eventually_ge_atTop (4*u^2)),
      hr.eventually (eventually_gt_atTop 0),
      (he.comp ell_top).eventually_lt_const (by norm_num : (0:ℝ) < 1/4)] with n hn hl hR h
    apply critical_bounds hu hn hl hR
    have hl' : 0 < ell n := lt_of_lt_of_le (by positivity) hl
    change log (ell n) / ell n < 1/4 at h
    linarith [(div_lt_iff₀ hl').mp h]
  let a := -1/(2*u^2)
  have hp (b c : ℝ) : Tendsto (fun n => (a*(R n)^2 + b*R n + c)/(R n)^2) atTop (𝓝 a) := by
    have h := ((tendsto_const_nhds (x := a)).add ((tendsto_const_nhds (x := b)).div_atTop hr)).add
      ((tendsto_const_nhds (x := c)).div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hr))
    simp only [add_zero] at h
    refine h.congr' ?_
    filter_upwards [hr.eventually (eventually_gt_atTop 0)] with n hn
    simp only [Function.comp_apply]
    field_simp
  have hlo : Tendsto (fun n => critLo u (R n)/(R n)^2) atTop (𝓝 a) := by
    refine (hp (-1/u) (critLo u 0)).congr ?_
    intro n
    unfold a critLo
    ring
  have hhi : Tendsto (fun n => critHi u (R n)/(R n)^2) atTop (𝓝 a) := by
    have h := (hp ((u^2/2 + log 4)/u^2) (1/u^2)).add ((he.comp hr).div_const (u^2))
    rw [zero_div, add_zero] at h
    refine h.congr' ?_
    filter_upwards [hr.eventually (eventually_gt_atTop 0)] with n hn
    simp only [Function.comp_apply, id_eq, critHi, a]
    field_simp
    ring
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
  · filter_upwards [ev] with n hn
    have h := Real.log_le_log (exp_pos _) hn.1
    rw [Real.log_exp] at h
    exact div_le_div_of_nonneg_right h (sq_nonneg _)
  · filter_upwards [ev] with n hn
    exact div_le_div_of_nonneg_right
      ((Real.log_le_iff_le_exp ((exp_pos _).trans_le hn.1)).mpr hn.2) (sq_nonneg _)



/-! ### Finite-dimensional adaptive Gaussian policies -/

variable {d : ℕ}

def normalVector (v : Fin d → ℝ) := (base d).map (fun z => z+v)

instance normalVector_prob (v : Fin d → ℝ) : IsProbabilityMeasure (normalVector v) :=
  ⟨by rw [normalVector, Measure.map_apply (by fun_prop) MeasurableSet.univ]; simp⟩

lemma normalVector_pi (v : Fin d → ℝ) :
    normalVector v = Measure.pi (fun i => gaussianReal (v i) 1) := by
  let f := fun i (z : ℝ) => z + v i
  have hm (i) : Measurable (f i) := by unfold f; fun_prop
  have hi (i) : IsProbabilityMeasure ((gaussianReal 0 1).map (f i)) :=
    ⟨by rw [Measure.map_apply (hm i) MeasurableSet.univ]; simp⟩
  change (Measure.pi (fun _ : Fin d => gaussianReal 0 1)).map (fun z i => f i (z i)) = _
  rw [Measure.pi_map_pi (f := f) (fun i => (hm i).aemeasurable)]
  simp [f, gaussianReal_map_add_const]

lemma vector_dual_zero {p q : ℝ} (hp : p.HolderConjugate q) (v : Fin d → ℝ) :
    Dual p q (ENNReal.ofReal (exp ((p-1)*(p*(∑ i, v i^2)/2)))) (normalVector v) (base d) := by
  let F := fun z : Fin d → ℝ => ∏ i, W (v i) (z i)
  have hf (z) : 0 < F z := Finset.prod_pos (fun _ _ => exp_pos _)
  have hm : Measurable (fun z => ENNReal.ofReal (F z)) := by unfold F W; fun_prop
  have he : normalVector v = (base d).withDensity (fun z => ENNReal.ofReal (F z)) := by
    have H := pi_tilt (μ := gaussianReal 0 1) (fun i => W (v i)) (fun _ _ => exp_nonneg _)
      (by intro i; simp [W, sub_eq_add_neg, normal_exp])
    simp_rw [gaussian_tilt] at H
    exact (normalVector_pi v).trans H
  have hI : ∫ z, (F z)^p ∂base d = exp ((p-1)*(p*(∑ i, v i^2)/2)) := by
    have h (z) : (F z)^p = (∏ i, W (p*v i) (z i)) * exp ((p-1)*(p*(∑ i, v i^2)/2)) := by
      unfold F W
      rw [← Real.exp_sum, ← Real.exp_mul, ← Real.exp_sum, ← Real.exp_add]
      congr 1
      simp only [Finset.sum_sub_distrib, ← Finset.sum_div, mul_pow, mul_assoc, ← Finset.mul_sum]
      ring
    simp_rw [h]
    rw [integral_mul_const, tiltIntegral, one_mul]
  apply dual_of_moment hp (by rw [he]; exact withDensity_absolutelyContinuous _ _)
  rw [he, ← hI, ofReal_integral_eq_lintegral_ofReal
    (intOfNe (by rw [hI]; positivity)) (ae_of_all _ (fun z => Real.rpow_nonneg (hf z).le _))]
  exact le_of_eq (lintegral_congr_ae (by
    filter_upwards [Measure.rnDeriv_withDensity (base d) hm] with z hz
    rw [hz, ENNReal.ofReal_rpow_of_pos (hf z)]))

lemma vector_dual {p q : ℝ} (hp : p.HolderConjugate q) (v w : Fin d → ℝ) :
    Dual p q (ENNReal.ofReal (exp ((p-1)*(p*(∑ i, (v i-w i)^2)/2))))
      (normalVector v) (normalVector w) := by
  have h := dual_map (vector_dual_zero hp (v-w)) (show Measurable (fun z => z+w) by fun_prop)
  unfold normalVector at *
  rw [Measure.map_map (by fun_prop) (by fun_prop)] at h
  simpa [Function.comp_def, add_assoc] using h

structure VectorPolicy (X : Type) (d : ℕ) (u : ℝ) where
  query : (j : ℕ) → (Fin j → Fin d → ℝ) → X → Fin d → ℝ
  measurable : ∀ j x, Measurable (fun h => query j h x)
  clipped : ∀ j h x, ∑ i, (query j h x i)^2 ≤ u^2

def vectorMean (g : VectorPolicy X d u) (perm : Schedule n b E) (j : ℕ)
    (x : Fin (n*b) → X) (h : Fin j → Fin d → ℝ) :=
  if hj : j < E*n then
    let a : Fin E × Fin n := finProdFinEquiv.symm ⟨j,hj⟩
    ∑ k : Fin b, g.query j h (x (perm a.1 (finProdFinEquiv (a.2,k))))
  else 0

def vectorStep (g : VectorPolicy X d u) (perm : Schedule n b E) (j : ℕ) (x : Fin (n*b) → X) :
    Kernel (Fin j → Fin d → ℝ) (Fin d → ℝ) :=
  ⟨fun h => normalVector (vectorMean g perm j x h), by
    have hm : Measurable (vectorMean g perm j x) := by
      unfold vectorMean
      split
      · exact Finset.measurable_fun_sum _ (fun _ _ => g.measurable _ _)
      · exact measurable_const
    let κ := (Kernel.deterministic _ hm).prod (Kernel.const _ (base d))
    let f := fun z : (Fin d → ℝ) × (Fin d → ℝ) => z.2 + z.1
    have hf : Measurable f := by unfold f; fun_prop
    have he : (fun h => normalVector (vectorMean g perm j x h)) = ⇑(κ.map f) := by
      ext1 h
      rw [Kernel.map_apply _ hf]
      unfold κ
      rw [Kernel.prod_apply, Kernel.deterministic_apply, Kernel.const_apply, Measure.dirac_prod,
        Measure.map_map hf measurable_prodMk_left]
      rfl
    rw [he]
    exact (κ.map f).measurable⟩

instance vectorStep_markov (g : VectorPolicy X d u) (perm : Schedule n b E) (j : ℕ) (x : Fin (n*b) → X) :
    IsMarkovKernel (vectorStep g perm j x) :=
  ⟨fun h => normalVector_prob (vectorMean g perm j x h)⟩



def vectorTranscript (g : VectorPolicy X d u) (n b E : ℕ) (x : Fin (n*b) → X) :=
  (Fintype.card (Schedule n b E) : ℝ≥0∞)⁻¹ •
    ∑ perm : Schedule n b E, adaptivePi (vectorStep g perm) (E*n) x

theorem vectorTranscript_prob (g : VectorPolicy X d u) (n b E : ℕ) (x : Fin (n*b) → X) :
    IsProbabilityMeasure (vectorTranscript g n b E x) := by
  constructor
  simp [vectorTranscript, ENNReal.inv_mul_cancel, Fintype.card_ne_zero]

lemma vector_step_RDP (g : VectorPolicy X d u) (perm : Schedule n b E)
    {x y : Fin (n*b) → X} (i : Fin (n*b)) (hi : ∀ l, l ≠ i → x l = y l)
    {p : ℝ} (hp : 1 < p) (j : ℕ) (h : Fin j → Fin d → ℝ) :
    renyiDiv p (vectorStep g perm j x h) (vectorStep g perm j y h) ≤
      ENNReal.ofReal (charge perm i (p*(2*u)^2/2) j) := by
  have hp0 : 0 < p := by linarith
  change renyiDiv p (normalVector (vectorMean g perm j x h))
    (normalVector (vectorMean g perm j y h)) ≤ _
  unfold vectorMean charge
  by_cases hj : j < E*n
  · simp only [dite_eq_left hj]
    let a : Fin E × Fin n := finProdFinEquiv.symm ⟨j,hj⟩
    let m : Fin n × Fin b := finProdFinEquiv.symm ((perm a.1).symm i)
    let L := fun k : Fin b => perm a.1 (finProdFinEquiv (a.2,k))
    have aux (k : Fin b) (hk : (a.2,k) ≠ m) : x (L k) = y (L k) := by
      apply hi
      intro he
      apply hk
      unfold m
      rw [← he]
      simp [L]
    by_cases ha : a.2 = m.1
    · rw [ite_eq_left ha]
      have hcon := Real.HolderConjugate.conjExponent hp
      refine (dual_to_renyi hcon (by positivity) (vector_dual hcon _ _)).trans ?_
      apply ENNReal.ofReal_le_ofReal
      apply div_le_div_of_nonneg_right _ (by norm_num)
      apply mul_le_mul_of_nonneg_left _ hp0.le
      have he : (∑ k, g.query j h (x (L k))) - (∑ k, g.query j h (y (L k))) =
          g.query j h (x (L m.2)) - g.query j h (y (L m.2)) := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single m.2]
        · intro k _ hk
          rw [aux k (fun e => hk (congrArg Prod.snd e)), sub_self]
        · simp
      simp only [← Pi.sub_apply]
      change ∑ l, (((∑ k, g.query j h (x (L k))) - (∑ k, g.query j h (y (L k)))) l)^2 ≤ _
      rw [he]
      let V := g.query j h (x (L m.2))
      let U := g.query j h (y (L m.2))
      change ∑ l, (V l - U l)^2 ≤ _
      refine (Finset.sum_le_sum (fun l _ =>
        show (V l - U l)^2 ≤ 2*(V l)^2 + 2*(U l)^2 by nlinarith [sq_nonneg (V l+U l)])).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      linarith [show ∑ l, V l^2 ≤ u^2 from g.clipped j h _, show ∑ l, U l^2 ≤ u^2 from g.clipped j h _]
    · have he : ∀ k, x (L k) = y (L k) := fun k => aux k (fun e => ha (congrArg Prod.fst e))
      rw [ite_eq_right ha]
      simp [L, a] at he
      simp [he]
  · simp [hj]

theorem vector_RDP [DecidableEq X] (g : VectorPolicy X d u) (n b E : ℕ) {p : ℝ} (hp : 1 < p) :
    ProbRDP (vectorTranscript g n b E) HammingAdj p (E*(p*(2*u)^2/2)) := by
  have hp0 : 0 < p := by linarith
  refine ⟨vectorTranscript_prob g n b E, by positivity, hp, ?_⟩
  intro x y hxy
  have := vectorTranscript_prob g n b E x
  have := vectorTranscript_prob g n b E y
  by_cases he : x = y
  · subst y; simp
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  have ha : ∀ l, l ≠ i → x l = y l := by
    intro l hl
    by_contra hne
    unfold HammingAdj HammingDist hammingDist at hxy
    exact hl (Finset.card_le_one.mp hxy l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
  have hcon := Real.HolderConjugate.conjExponent hp
  apply dual_to_renyi hcon (by positivity)
  unfold vectorTranscript
  apply dual_uniform hcon
  intro perm
  rw [← total_charge perm i]
  apply adaptive_dual hcon
  · intro j
    unfold charge
    split
    · dsimp only
      split <;> positivity
    · exact le_rfl
  · exact vector_step_RDP g perm i ha hp



theorem rdp_two_approx {Ω Γ : Type} [MeasurableSpace Γ] {M : Ω → Measure Γ}
    {Adj : Ω → Ω → Prop} {v ε : ℝ} (h : ProbRDP M Adj 2 v) (he : 0 ≤ ε) :
    ProbApproxDP M Adj ε (exp (v-ε)) := by
  refine ⟨h.1, he, exp_nonneg _, ?_⟩
  intro x y hxy A hA
  have := h.1 x
  have := h.1 y
  have hp : Real.HolderConjugate 2 2 := Real.holderConjugate_iff.mpr (by norm_num)
  have ht := dual_from_renyi hp h.2.1 (h.2.2.2 x y hxy)
    (A.indicator (1 : Γ → ℝ≥0∞)) (measurable_const.indicator hA)
  have hi (z) : (A.indicator (1 : Γ → ℝ≥0∞) z)^(2:ℝ) = A.indicator 1 z := by
    by_cases hz : z ∈ A <;> simp [hz]
  simp only [hi, lintegral_indicator_one hA, show (2:ℝ)-1 = 1 by norm_num, one_mul] at ht
  have hs := ENNReal.rpow_le_rpow ht (by norm_num : (0:ℝ) ≤ 2)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.rpow_inv_rpow (by norm_num),
    ENNReal.rpow_inv_rpow (by norm_num), ENNReal.rpow_two, sq] at hs
  rcases le_or_gt (M x A) (ENNReal.ofReal (exp ε) * M y A) with hl | hl
  · exact le_add_right hl
  apply le_add_left
  apply (ENNReal.mul_le_mul_iff_left (lt_of_le_of_lt bot_le hl).ne' (measure_ne_top _ _)).mp
  refine hs.trans (le_trans ?_ (mul_le_mul_right hl.le _))
  rw [← mul_assoc, ← ENNReal.ofReal_mul (exp_nonneg _), ← Real.exp_add, sub_add_cancel]

theorem vector_approxDP [DecidableEq X] (g : VectorPolicy X d u) (n b E : ℕ)
    {ε : ℝ} (he : 0 ≤ ε) :
    ProbApproxDP (vectorTranscript g n b E) HammingAdj ε (exp (E*(2*u)^2-ε)) := by
  have h := vector_RDP g n b E (p := 2) (by norm_num)
  rw [show (2:ℝ)*(2*u)^2/2 = (2*u)^2 by ring] at h
  exact rdp_two_approx h he

theorem singleTarget_approxDP (w : ℝ) (hn : 0 < n) (E : ℕ) {ε : ℝ} (he : 0 ≤ ε) :
    ProbApproxDP (singleTarget n E w) HammingAdj ε (exp (budget w n E-ε)) :=
  rdp_two_approx (singleTarget_RDP w hn E) he



/-- Independent finite uniform auxiliary coins, sampled once for the whole adaptive policy. -/
def randomized {ι : Type} [Fintype ι] (g : ι → VectorPolicy X d u) (n b E : ℕ)
    (x : Fin (n*b) → X) :=
  (Fintype.card ι : ℝ≥0∞)⁻¹ • ∑ i, vectorTranscript (g i) n b E x

theorem randomized_RDP [DecidableEq X] {ι : Type} [Fintype ι] [Nonempty ι]
    (g : ι → VectorPolicy X d u) (n b E : ℕ) {p : ℝ} (hp : 1 < p) :
    ProbRDP (randomized g n b E) HammingAdj p (E*(p*(2*u)^2/2)) := by
  have hp0 : 0 < p := by linarith
  have h (i) := vector_RDP (g i) n b E hp
  have hprob (i : ι) (x) := (h i).1 x
  have hr (x) : IsProbabilityMeasure (randomized g n b E x) := by
    constructor
    simp [randomized, ENNReal.inv_mul_cancel, Fintype.card_ne_zero]
  refine ⟨hr, by positivity, hp, ?_⟩
  intro x y hxy
  have hcon := Real.HolderConjugate.conjExponent hp
  apply dual_to_renyi hcon (by positivity)
  exact dual_uniform hcon (fun i => dual_from_renyi hcon (h i).2.1 ((h i).2.2.2 x y hxy))

/-- The forward and reverse central variance constant is a mixed lognormal moment. -/
theorem zeroOut_variance (u : ℝ) :
    ∫ z, (W (2*u) z - W u z)^2 ∂gaussianReal 0 1 =
      exp (4*u^2) + exp (u^2) - 2*exp (2*u^2) := by
  have h (a b : ℝ) : ∫ z, W a z * W b z ∂gaussianReal 0 1 = exp (a*b) := by
    have e (z) : W a z * W b z = exp ((a+b)*z + (-(a^2+b^2)/2)) := by
      unfold W
      rw [← Real.exp_add]
      congr 1
      ring
    simp_rw [e, normal_exp]
    congr 1
    ring
  have hi (a b : ℝ) : Integrable (fun z => W a z * W b z) (gaussianReal 0 1) :=
    intOfNe (by rw [h]; positivity)
  have he (z) : (W (2*u) z - W u z)^2 = W (2*u) z * W (2*u) z + W u z * W u z -
      2*(W (2*u) z * W u z) := by ring
  simp_rw [he]
  have hsum : Integrable (fun z => W (2*u) z * W (2*u) z + W u z * W u z) (gaussianReal 0 1) :=
    (hi (2*u) (2*u)).add (hi u u)
  rw [integral_sub hsum ((hi _ _).const_mul _),
    integral_add (hi _ _) (hi _ _), integral_const_mul, h, h, h]
  ring_nf



/-! ### A threshold separation on actual shuffled transcript laws

For the unit single-target experiment take ε = 8 log n. The one-pass
exception probability has a strictly faster quadratic log rate than the
two-pass lower bound from an explicit cylinder event. -/

def boxFailure (n : ℕ) := {z : Fin n → ℝ | ∃ i, 8*ell n-1 < |z i|}

def thresholdDelta (n : ℕ) := 2*n*exp (-(8*ell n-2)^2/2)

lemma box_meas (n : ℕ) : MeasurableSet (boxFailure n) := by
  unfold boxFailure
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion (fun i => measurableSet_lt measurable_const (by fun_prop))

lemma box_prob {n : ℕ} (hL : 1 ≤ ell n) (v : Fin n → ℝ) (hv : ∀ i, |v i| ≤ 1) :
    Measure.pi (fun i => gaussianReal (v i) 1) (boxFailure n) ≤ ENNReal.ofReal (thresholdDelta n) := by
  rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by unfold thresholdDelta; positivity)]
  have h := overflow v (B := 8*ell n-1) (by linarith) hv
  rw [show 8*ell n-1-1 = 8*ell n-2 by ring] at h
  exact h

lemma mixture_prob (hn : 0 < n) (w : ℝ) : IsProbabilityMeasure (slotMixture n w) := by
  constructor
  simp [slotMixture, ENNReal.inv_mul_cancel, hn.ne']

lemma mixture_box (hn : 0 < n) (hL : 1 ≤ ell n) :
    slotMixture n 1 (boxFailure n) ≤ ENNReal.ofReal (thresholdDelta n) := by
  simp only [slotMixture, smul_apply, sum_apply, smul_eq_mul]
  refine (mul_le_mul_right (Finset.sum_le_sum (fun i _ =>
    box_prob hL (fun j => if j = i then 1 else 0) (by intro j; split <;> norm_num))) _).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, ← mul_assoc,
    ENNReal.inv_mul_cancel (by simp [hn.ne']) (by simp), one_mul]

lemma one_pass_close (hn : 0 < n) (hL : 1 ≤ ell n) :
    EpsDeltaClose (shifted n 1 1) (reference n 1) (8*ell n) (thresholdDelta n) ∧
    EpsDeltaClose (reference n 1) (shifted n 1 1) (8*ell n) (thresholdDelta n) := by
  let B := (Function.eval (0 : Fin 1) : (Fin 1 → Fin n → ℝ) → Fin n → ℝ) ⁻¹' boxFailure n
  have hm : MeasurableSet B := (measurable_pi_apply _) (box_meas _)
  have he (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ] :
      (Measure.pi (fun _ : Fin 1 => μ)) B = μ (boxFailure n) := by
    unfold B
    have hme : Measurable (Function.eval (0 : Fin 1) : (Fin 1 → Fin n → ℝ) → Fin n → ℝ) := measurable_pi_apply _
    rw [← Measure.map_apply hme (box_meas n)]
    simp [Measure.pi_map_eval]
  have hP : shifted n 1 1 B ≤ ENNReal.ofReal (thresholdDelta n) := by
    have := mixture_prob hn 1
    rw [shifted_as_shuffling hn, he]
    exact mixture_box hn hL
  have hQ : reference n 1 B ≤ ENNReal.ofReal (thresholdDelta n) := by
    rw [reference, he]
    exact box_prob hL (fun _ => 0) (by simp)
  have hb (z : Fin 1 → Fin n → ℝ) (hz : z ∉ B) :
      ratio 1 z ≤ exp (8*ell n) ∧ 1 ≤ exp (8*ell n) * ratio 1 z := by
    have hi (i : Fin n) : |z 0 i| ≤ 8*ell n-1 :=
      le_of_not_gt (fun h => hz (show ∃ j, 8*ell n-1 < |z 0 j| from ⟨i,h⟩))
    have hu (i : Fin n) : W 1 (z 0 i) ≤ exp (8*ell n) :=
      Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hi i)).2])
    have hl (i : Fin n) : 1 ≤ exp (8*ell n)*W 1 (z 0 i) := by
      rw [W, ← Real.exp_add, Real.one_le_exp_iff]
      linarith [(abs_le.mp (hi i)).1]
    simp only [ratio, Fin.prod_univ_one, likelihood]
    have hn' : 0 < (n:ℝ) := by positivity
    constructor
    · rw [div_le_iff₀ hn', mul_comm]
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hu i)
    · rw [← mul_div_assoc, le_div_iff₀ hn', Finset.mul_sum]
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hl i)
  constructor
  · intro s hs
    rw [← measure_inter_add_sdiff s hm.compl]
    apply add_le_add
    · refine le_trans ?_ (mul_le_mul_right (measure_mono (Set.inter_subset_left (s := s) (t := Bᶜ))) _)
      rw [shifted, withDensity_apply _ (hs.inter hm.compl), ← setLIntegral_const]
      exact setLIntegral_mono' (hs.inter hm.compl) (fun z hz => ENNReal.ofReal_le_ofReal (hb z hz.2).1)
    · exact (measure_mono (show s \ Bᶜ ⊆ B from fun _ hz => not_not.mp hz.2)).trans hP
  · intro s hs
    rw [← measure_inter_add_sdiff s hm.compl]
    apply add_le_add
    · refine le_trans ?_ (mul_le_mul_right (measure_mono (Set.inter_subset_left (s := s) (t := Bᶜ))) _)
      rw [shifted, withDensity_apply _ (hs.inter hm.compl),
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      conv_lhs => rw [← one_mul ((reference n 1) _), ← setLIntegral_const]
      apply setLIntegral_mono' (hs.inter hm.compl)
      intro z hz
      rw [← ENNReal.ofReal_mul (exp_nonneg _)]
      exact ENNReal.one_le_ofReal.mpr (hb z hz.2).2
    · exact (measure_mono (show s \ Bᶜ ⊆ B from fun _ hz => not_not.mp hz.2)).trans hQ



lemma two_pass_disclosure (hn : 0 < n) (hL : 20 ≤ ell n) (hK : -ell n ≤ log (√(2*Real.pi))⁻¹) :
    ¬ EpsDeltaClose (shifted n 2 1) (reference n 2) (8*ell n) (thresholdDelta n) := by
  let L := ell n
  let x := 5*L+2
  let i : Fin n := ⟨0,hn⟩
  let S := Set.Icc x (x+1)
  let A := (Function.eval i : (Fin n → ℝ) → ℝ) ⁻¹' S
  let B := Set.univ.pi (fun _ : Fin 2 => A)
  have hm : MeasurableSet B := MeasurableSet.univ_pi (fun _ =>
    (measurable_pi_apply i) measurableSet_Icc)
  have he : (reference n 2).real B = ((gaussianReal 0 1).real S)^2 := by
    have he' : base n A = gaussianReal 0 1 S := by
      unfold A base
      rw [← Measure.map_apply (measurable_pi_apply i) (show MeasurableSet S from measurableSet_Icc)]
      simp [Measure.pi_map_eval]
    simp [B, reference, measureReal_def, Measure.pi_pi, he']
  have hn' : 0 < (n : ℝ) := by positivity
  have hnL : exp L = n := Real.exp_log hn'
  change 20 ≤ L at hL
  change -L ≤ _ at hK
  have hd : thresholdDelta n < (reference n 2).real B := by
    rw [he]
    have hx : 0 ≤ x := by unfold x; linarith
    refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ (exp_nonneg _) (interval_lower hx) 2)
    have h₂ : (2:ℝ) ≤ exp L := by linarith [Real.add_one_le_exp L]
    unfold thresholdDelta
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ hn'.le)
      (exp_nonneg _)) ?_
    change exp L * (n:ℝ) * exp (-(8*L-2)^2/2) < _
    rw [← hnL, ← Real.exp_add, ← Real.exp_add, ← Real.exp_natCast_mul, Real.exp_lt_exp]
    push_cast
    unfold x
    nlinarith
  have hratio (z : Fin 2 → Fin n → ℝ) (hz : z ∈ B) :
      exp (8*L)+1 ≤ ratio 1 z := by
    have h (e : Fin 2) : exp (4*L+1) ≤ likelihood 1 (z e) := by
      apply (le_div_iff₀ hn').mpr
      refine le_trans ?_ (Finset.single_le_sum (f := fun j => W 1 (z e j))
        (fun _ _ => exp_nonneg _) (Finset.mem_univ i))
      have hzi : x ≤ z e i := (hz e (Set.mem_univ _)).1
      rw [← hnL, ← Real.exp_add, W, Real.exp_le_exp]
      unfold x at hzi
      linarith
    refine le_trans ?_ (Finset.prod_le_prod₀ (fun _ _ => exp_nonneg _) (fun e _ => h e))
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_natCast_mul]
    push_cast
    rw [show 2*(4*L+1) = 8*L+2 by ring, Real.exp_add (8*L)]
    nlinarith [Real.add_one_le_exp 2, Real.one_le_exp_iff.mpr (show 0 ≤ 8*L by linarith)]
  intro h
  have hu := h B hm
  have hl : ENNReal.ofReal (exp (8*L)+1) * reference n 2 B ≤ shifted n 2 1 B := by
    rw [shifted, withDensity_apply _ hm, ← setLIntegral_const]
    exact setLIntegral_mono' hm (fun z hz => ENNReal.ofReal_le_ofReal (hratio z hz))
  rw [ENNReal.ofReal_add (exp_nonneg _) zero_le_one, ENNReal.ofReal_one, add_mul, one_mul] at hl
  have hd' : ENNReal.ofReal (thresholdDelta n) < reference n 2 B := by
    exact (ENNReal.ofReal_lt_iff_lt_toReal (by unfold thresholdDelta; positivity) (measure_ne_top _ _)).mpr hd
  exact (not_lt_of_ge (hl.trans hu)) (ENNReal.add_lt_add_left (by finiteness) hd')



theorem epoch_threshold :
    ∀ᶠ n in atTop, 0 < thresholdDelta n ∧ thresholdDelta n < 1 ∧
      ProbApproxDP (singleTarget n 1 1) HammingAdj (8*ell n) (thresholdDelta n) ∧
      ¬ ProbApproxDP (singleTarget n 2 1) HammingAdj (8*ell n) (thresholdDelta n) := by
  filter_upwards [eventually_gt_atTop 0, ell_top.eventually (eventually_ge_atTop 20),
    ell_top.eventually (eventually_ge_atTop (-log (√(2*Real.pi))⁻¹))] with n hn hl hk
  have he : 0 ≤ 8*ell n := by linarith
  have hd : 0 < thresholdDelta n := by unfold thresholdDelta; positivity
  have hp := shifted_prob 1 hn 1
  have hself (μ : Measure (Fin 1 → Fin n → ℝ)) :
      EpsDeltaClose μ μ (8*ell n) (thresholdDelta n) := by
    intro s _
    have hε := ENNReal.one_le_ofReal.mpr (Real.one_le_exp_iff.mpr he)
    exact le_add_right (le_mul_of_one_le_left' hε)
  refine ⟨hd, ?_, ⟨?_,he,hd.le,?_⟩, ?_⟩
  · have hh : -ell n ≤ log (√(2*Real.pi))⁻¹ := by linarith
    by_contra! h
    apply two_pass_disclosure hn hl hh
    intro s _
    have := shifted_prob 1 hn 2
    exact le_add_left ((prob_le_one).trans (ENNReal.one_le_ofReal.mpr h))
  · intro x
    unfold singleTarget
    split <;> infer_instance
  · intro x y _
    have h := one_pass_close hn (by linarith)
    unfold singleTarget
    split <;> split
    · exact hself _
    · exact h.1
    · exact h.2
    · exact hself _
  · intro h
    let x := fun i : Fin n => decide (i.val = 0)
    let y := fun _ : Fin n => false
    have ha : HammingAdj x y := by
      unfold HammingAdj HammingDist hammingDist
      apply Finset.card_le_one.mpr
      intro i hi j hj
      simp [x,y] at hi hj
      exact Fin.ext (hi.trans hj.symm)
    have h' := h.2.2.2 x y ha
    have hx : ∃ i : Fin n, i.val = 0 ∧ x i = true := ⟨⟨0,hn⟩,rfl,rfl⟩
    have hy : ¬∃ i : Fin n, i.val = 0 ∧ y i = true := by simp [y]
    rw [singleTarget, singleTarget, ite_eq_left hx, ite_eq_right hy] at h'
    exact two_pass_disclosure hn hl (by linarith) h'

section SpecAuditWitnesses

theorem amplified_example :
    ProbRDP (singleTarget 2 2 1) HammingAdj 2 (budget 1 2 2) ∧ budget 1 2 2 < 2 ∧
    ∃ x y : Fin 2 → Bool, HammingAdj x y ∧
      0 < renyiDiv 2 (singleTarget 2 2 1 x) (singleTarget 2 2 1 y) := by
  refine ⟨singleTarget_RDP 1 (by decide) 2, ?_, ?_⟩
  · simpa using amplification (w := 1) (n := 2) (E := 2) one_ne_zero (by decide) (by decide)
  · let x : Fin 2 → Bool := fun i => decide (i = 0)
    let y : Fin 2 → Bool := fun _ => false
    refine ⟨x, y, by unfold HammingAdj HammingDist; decide, ?_⟩
    have he : ∃ i : Fin 2, i.val = 0 ∧ x i = true := ⟨0,rfl,rfl⟩
    simp only [singleTarget, he, ite_true]
    have hn : ¬∃ i : Fin 2, i.val = 0 ∧ y i = true := by simp [y]
    rw [ite_eq_right hn, exact_shuffled_R2 _ (by decide), ENNReal.ofReal_pos]
    apply mul_pos (by norm_num)
    apply Real.log_pos
    exact lt_add_of_pos_right _ (div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by norm_num)))
      (by norm_num))

/-- The order log n lies in the separation window for unit inverse noise. -/
theorem renyi_window :
    Tendsto (fun n => log (forwardMoment 1 1 (ell n))/(ell n)^2) atTop (𝓝 (1/2)) ∧
    Tendsto (fun n : ℕ => log (J 1 n (1*log n))/(log n)^2) atTop (𝓝 (-1/2)) ∧
    Tendsto (fun n : ℕ => log (J 2 n (1*log n))/(log n)^2) atTop (𝓝 1) := by
  refine ⟨?_,?_,?_⟩
  · convert forward_rate (u := 1) (c := 1) one_pos one_pos using 2
    norm_num [forwardRate]
  · convert J_rate 1 1 using 2
    norm_num
  · convert J_rate 2 1 using 2
    norm_num

/-- At threshold n² the log rate falls from 2 to 1 with two forward jumps. -/
theorem jump_splitting :
    JumpLaw 1 (logForward 1) 2 2 ∧ JumpLaw 2 (logForward 1) 1 1 ∧
    JumpLaw 1 (logTarget 1) 2 (9/2) := by
  refine ⟨?_,?_,?_⟩
  · convert forward_jump (k := 1) (u := 1) (q := 2) (by decide) one_pos (by norm_num) using 1
    norm_num
  · convert forward_jump (k := 2) (u := 1) (q := 1) (by decide) one_pos one_pos using 1
    norm_num
  · convert target_jump (k := 1) (w := 1) (q := 2) (by decide) one_pos (by norm_num) using 1
    norm_num

def signPolicy : Policy Bool 1 where
  query j h x := if (∑ i, h i) ≤ 0 then (if x then 1 else -1) else (if x then -1 else 1)
  measurable j x := Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
    measurable_const measurable_const
  clipped j h x := by split <;> cases x <;> norm_num

theorem adaptive_example :
    ProbRDP (transcript signPolicy 2 2 2) HammingAdj 2 8 ∧
    ProbApproxDP (transcript signPolicy 2 2 2) HammingAdj 16 (4*exp (-9/2)) ∧
      4*exp (-9/2) < 1 := by
  refine ⟨?_, ?_, ?_⟩
  · convert adaptive_RDP signPolicy 2 2 2 (p := 2) (by norm_num) using 1
    norm_num
  · convert adaptive_approxDP signPolicy zero_le_one 2 2 2 (t := 3) (by norm_num) using 1 <;> norm_num
    ring_nf
  · rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_lt_one (exp_pos _)]
    linarith [Real.add_one_le_exp (9/2)]

theorem zero_rejected (p ε δ : ℝ) :
    ¬ ProbRDP (fun _ : Fin 1 → Bool => (0 : Measure ℝ)) HammingAdj p ε ∧
    ¬ ProbApproxDP (fun _ : Fin 1 → Bool => (0 : Measure ℝ)) HammingAdj ε δ := by
  constructor <;> intro h <;> simpa using (h.1 (fun _ => false)).measure_univ

def raw (x : Fin 1 → Bool) : ℝ := if x 0 then 1 else -1

theorem unnoised_rejected (p ε : ℝ) {δ : ℝ} (hd : δ < 1) :
    ¬ ProbRDP (fun x => gaussianReal (raw x) 0) HammingAdj p ε ∧
    ¬ ProbApproxDP (fun x => gaussianReal (raw x) 0) HammingAdj ε δ := by
  have ha : HammingAdj (fun _ : Fin 1 => true) (fun _ => false) := by unfold HammingAdj HammingDist; decide
  have hn : raw (fun _ => true) ≠ raw (fun _ => false) := by norm_num [raw]
  simp only [gaussianReal_zero_var]
  exact ⟨fun h => deterministic_not_rdp ha hn p ε h.2.2,
    fun h => deterministic_not_approxDP ha hn ε hd h.2.2.2⟩

theorem identity_rejected (ε : ℝ) {δ : ℝ} (hd : δ < 1) :
    ¬ ProbApproxDP (fun x : Fin 1 → Bool => Measure.dirac x) HammingAdj ε δ := by
  have ha : HammingAdj (fun _ : Fin 1 => true) (fun _ => false) := by unfold HammingAdj HammingDist; decide
  intro h
  exact deterministic_not_approxDP (f := id) ha (by decide) ε hd h.2.2.2

end SpecAuditWitnesses
end DPTheory.MultiEpoch
#print axioms DPTheory.MultiEpoch.epoch_threshold
#print axioms DPTheory.MultiEpoch.one_pass_close
#print axioms DPTheory.MultiEpoch.two_pass_disclosure
#print axioms DPTheory.MultiEpoch.total_charge
#print axioms DPTheory.MultiEpoch.adaptive_dual
#print axioms DPTheory.MultiEpoch.gaussian_event
#print axioms DPTheory.MultiEpoch.normalVector_pi
#print axioms DPTheory.MultiEpoch.vector_dual
#print axioms DPTheory.MultiEpoch.vectorTranscript_prob
#print axioms DPTheory.MultiEpoch.vector_RDP
#print axioms DPTheory.MultiEpoch.vector_approxDP
#print axioms DPTheory.MultiEpoch.randomized_RDP
#print axioms DPTheory.MultiEpoch.rdp_two_approx
#print axioms DPTheory.MultiEpoch.singleTarget_approxDP
#print axioms DPTheory.MultiEpoch.zeroOut_variance
#print axioms DPTheory.MultiEpoch.fourthMoment
#print axioms DPTheory.MultiEpoch.J_exact
#print axioms DPTheory.MultiEpoch.J_rate
#print axioms DPTheory.MultiEpoch.forward_rate
#print axioms DPTheory.MultiEpoch.tilt_identity
#print axioms DPTheory.MultiEpoch.critical_identity
#print axioms DPTheory.MultiEpoch.critical_separation
#print axioms DPTheory.MultiEpoch.forward_jump
#print axioms DPTheory.MultiEpoch.target_jump
#print axioms DPTheory.MultiEpoch.canonical_cut
#print axioms DPTheory.MultiEpoch.cutoff_loss
#print axioms DPTheory.MultiEpoch.likelihood_second
#print axioms DPTheory.MultiEpoch.shifted_prob
#print axioms DPTheory.MultiEpoch.shifted_as_shuffling
#print axioms DPTheory.MultiEpoch.exact_shuffled_R2
#print axioms DPTheory.MultiEpoch.uniform_R2
#print axioms DPTheory.MultiEpoch.reverse_R2
#print axioms DPTheory.MultiEpoch.singleTarget_RDP
#print axioms DPTheory.MultiEpoch.amplification
#print axioms DPTheory.MultiEpoch.tails
#print axioms DPTheory.MultiEpoch.overflow
#print axioms DPTheory.MultiEpoch.gaussian_tv
#print axioms DPTheory.MultiEpoch.hockey_event_tv
#print axioms DPTheory.MultiEpoch.transcript_prob
#print axioms DPTheory.MultiEpoch.adaptive_approxDP
#print axioms DPTheory.MultiEpoch.adaptive_RDP
#print axioms DPTheory.MultiEpoch.dual_moment
#print axioms DPTheory.MultiEpoch.dual_comp
#print axioms DPTheory.MultiEpoch.dual_uniform
#print axioms DPTheory.MultiEpoch.amplified_example
#print axioms DPTheory.MultiEpoch.renyi_window
#print axioms DPTheory.MultiEpoch.jump_splitting
#print axioms DPTheory.MultiEpoch.adaptive_example
#print axioms DPTheory.MultiEpoch.zero_rejected
#print axioms DPTheory.MultiEpoch.unnoised_rejected
#print axioms DPTheory.MultiEpoch.identity_rejected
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
  logInfo m!"MultiEpochShufflingSGD automated axiom gate PASSED: {checked} declarations axiom-checked ({unsafeExempted} compiler-generated ctorIdx._impl unsafe {unsafeNoun} and {partialExempted} compiler-generated _unsafe_rec partial {partialNoun} verified and still axiom-checked); 0 sorry, 0 custom axioms, 0 opaque declarations, 0 user partial definitions, 0 user unsafe/extern/implemented_by; all axioms ⊆ \{propext, Classical.choice, Quot.sound}."
