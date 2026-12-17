import DPTheory.Papers.ExactContinualCountingConstants
import DPTheory.Papers.Paper17_SyntheticInference

/-!
# Hidden orders and banded Gaussian precision

A formalization of the mathematical core of *Privacy of Shuffled Adaptive Sums with Banded
Gaussian Precision* ("What is a hidden shuffle worth?"). No external theorem is assumed.

## Model

`T` rounds, vector outputs in dimension `d`, records in a type `X`. An analyst (`Query`) picks at
round `j` a function of one record with values in the ball of radius `l j / 2`. It may depend on
every earlier coordinate of the transcript and on nothing else. `release F Q τ z` is the law of the
whitened transcript `Ỹ = F X + Z`, `F = C/σ`, when slot `u` holds record `z u` and is read at
round `τ u`. `hidden` averages it over all assignments of records to slots. `disclosed` publishes
the assignment as well. Adjacency is replacement of one record (`HammingAdj`). Queries are
measurable, arbitrary and fully adaptive in every upper bound.

`hockey P Q a` is the supremum of `P S - a Q S` over events. `prof μ a` is its value for `N(μ,1)`
against `N(0,1)`, so `prof μ e^ε = g_ε(μ²)` in the paper's notation (`prof_closed`).
`fairBound λ μ₁ μ₂` is the paper's `½ E (X_{λ,μ₁} + X'_{λ,μ₂})₊`, an exact Gaussian integral.

## What is proved

* Hockey-stick calculus. Data processing for maps and kernels, convexity, put-call reversal, the
  finite and integral formulas, equivalence with `ProbApproxDP`, exact cost of publishing an index.
* Theorem 2 (`th:fair`). The conditional stop-loss bound at every real threshold
  (`stop_loss_split`), its pointwise sharpness, the mean `1 - λ`, the adaptive two-interval step,
  and `adaptive_swap` for the banded Gaussian mechanism.
* From a pair to a shuffle. `matched_shuffle` for any matching of separated slots,
  `residue_shuffle` for classes modulo the bandwidth, `half_shuffle` for bandwidth at most half an
  epoch.
* Composition. Adaptive composition of dominating pairs, the chord-mass construction, and
  `multi_epoch_dp`, a `ProbApproxDP` certificate for the composed release. `multi_epoch_dp_split`
  is a closed-form instance. `multi_epoch_strict` certifies a curve strictly below `g_ε(E μ²)` for
  every number of epochs and every `ε ≥ 0`.
* Theorem 3 (`th:floor`). Error floors for a fixed order, a public order and hidden independent
  noise, with arbitrary precision in the first two cases, including cross-epoch blocks. They bind
  every mechanism that is private for all queries, however its privacy is accounted for.
  `floor_independent_scalar` uses only the paper's two scalar tangent checks.
* Error and sensitivity. `‖A F⁻¹‖_F² = tr(W H⁻¹)`, the noise variance it stands for, and
  diagonal entries of `H = FᵀF` as squared column norms.
* Collisions. The boundary collision count, the exact boundary moment and the worst path overlap
  for box kernels, and monotonicity of the high-noise constant `U_k(s)`.

## Witnesses and controls

* `witness_hidden_order`. Four adaptive rounds with overlapping columns. At every `ε ≥ 0` the
  hidden guarantee is strictly below the exact divergence with the order published, and that
  divergence is attained by a query that depends on the transcript.
* `witness_banded_beats_independent`. Prefix sums over eight batches at `(8, 10⁻⁶)`. An explicit
  factor of bandwidth four, made of two triangular blocks, has smaller error than every
  independent noise that is private at this budget under the same hidden order. The shift `38/25`
  of this factor is small enough for the scalar Gaussian bound, so the witness separates it from
  independent noise only and makes no claim against a public order.
* `control_disclosed`. The guarantee of the first witness is false once the order is published.
* `control_no_separation`. The pair bound is false if the columns of the two slots overlap.
* `control_independent`. Independent noise tuned to the error of the banded factor is not private.

## What stays in the paper

* The numerical certificates. All entries of Tables 1 to 3, with their quadrature, interval
  arithmetic and grid convolutions, and the numerical choice of matrices, contractions and dual
  weights. Theorem 4 (`th:numbers`), the simultaneous separation at the tabulated sizes, rests on
  these and is not claimed here. The inputs it needs are the hypotheses `hc` of `multi_epoch_dp`,
  and `hQ`, `hle` and the scalar checks of the floors.
* The clone bound (`eq:fs`), which quotes a published lemma, and the majorant argument `H ⪯ H'`.
* The exact dynamic programming recursion, the Rényi bounds under disclosure, the high-noise
  moment theorem (`th:anchor`, of which only the monotonicity of `U_k` is here), the two-position
  Rényi bound, and the phase, design and limit theorems.
* `epochs` is defined by per-epoch kernels with a fresh order and a fresh precision. The floors and
  `public_exact_uniform` use one precision matrix over all rounds (`hiddenOrder`, `publicOrder`).
  The two descriptions agree for block-diagonal precision. That identification is not formalized,
  so `multi_epoch_strict` compares the certified curve with the number `g_ε(E μ²)`, and
  `public_exact_uniform` separately shows that this number is the public value.
-/

noncomputable section
namespace DPTheory.ShuffledFTRL
open MeasureTheory ProbabilityTheory Real Set
open ExactContinualCountingConstants (gap gap_attained gap_dominates gap_iff gap_nonneg
  analyticDelta gaussian_gap)
open scoped ENNReal NNReal Matrix

/-! ## 1. The hockey-stick functional -/

section Hockey
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]

/-- The exact hockey-stick divergence `H_a(P,Q) = sup_S (P(S) - a Q(S))` over measurable
events. No absolute continuity is assumed. -/
def hockey (P Q : Measure Ω) (a : ℝ) : ℝ :=
  ⨆ S : {S : Set Ω // MeasurableSet S}, (P.real S - a * Q.real S)

variable (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

lemma hockey_bdd (a : ℝ) :
    BddAbove (range fun S : {S : Set Ω // MeasurableSet S} => P.real S - a * Q.real S) := by
  refine ⟨1 + |a|, ?_⟩
  rintro _ ⟨S, rfl⟩
  have h1 : P.real S ≤ 1 := measureReal_le_one
  have h2 : Q.real S ≤ 1 := measureReal_le_one
  have h3 : 0 ≤ Q.real S := measureReal_nonneg
  have := neg_abs_le a
  change P.real S - a * Q.real S ≤ _
  nlinarith [abs_nonneg a]

lemma le_hockey (a : ℝ) {S : Set Ω} (hS : MeasurableSet S) :
    P.real S - a * Q.real S ≤ hockey P Q a :=
  le_ciSup (hockey_bdd P Q a) ⟨S, hS⟩

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
lemma hockey_le {a c : ℝ} (h : ∀ S, MeasurableSet S → P.real S - a * Q.real S ≤ c) :
    hockey P Q a ≤ c := by
  have : Nonempty {S : Set Ω // MeasurableSet S} := ⟨⟨∅, .empty⟩⟩
  exact ciSup_le fun S => h S S.2

lemma hockey_nonneg (a : ℝ) : 0 ≤ hockey P Q a := by
  simpa using le_hockey P Q a MeasurableSet.empty

lemma one_sub_le_hockey (a : ℝ) : 1 - a ≤ hockey P Q a := by
  simpa using le_hockey P Q a MeasurableSet.univ

omit [IsProbabilityMeasure Q] in
lemma hockey_le_one {a : ℝ} (ha : 0 ≤ a) : hockey P Q a ≤ 1 :=
  hockey_le P Q fun S _ => by
    have : P.real S ≤ 1 := measureReal_le_one
    nlinarith [mul_nonneg ha (measureReal_nonneg (μ := Q) (s := S))]

lemma hockey_zero : hockey P Q 0 = 1 :=
  le_antisymm (hockey_le_one P Q le_rfl) (by simpa using one_sub_le_hockey P Q 0)

lemma hockey_antitone : Antitone (hockey P Q) := fun a b hab =>
  hockey_le P Q fun S hS => (by
    nlinarith [mul_le_mul_of_nonneg_right hab (measureReal_nonneg (μ := Q) (s := S))] :
      P.real S - b * Q.real S ≤ P.real S - a * Q.real S).trans (le_hockey P Q a hS)

/-- The curve is a supremum of affine functions of the threshold. -/
theorem hockey_convexOn : ConvexOn ℝ univ (hockey P Q) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => hockey_le P Q fun S hS => ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (le_hockey P Q x hS) ha
  have h2 := mul_le_mul_of_nonneg_left (le_hockey P Q y hS) hb
  simp only [smul_eq_mul]
  have : P.real S = a * P.real S + b * P.real S := by rw [← add_mul, hab, one_mul]
  linarith

/-- Reversal (put-call parity) of the two hypotheses. -/
theorem hockey_reverse {a : ℝ} (ha : 0 < a) :
    hockey P Q a = 1 - a + a * hockey Q P a⁻¹ := by
  apply le_antisymm
  · refine hockey_le P Q fun S hS => ?_
    have h := mul_le_mul_of_nonneg_left (le_hockey Q P a⁻¹ hS.compl) ha.le
    rw [probReal_compl_eq_one_sub hS, probReal_compl_eq_one_sub hS] at h
    have e : a * (1 - Q.real S - a⁻¹ * (1 - P.real S)) = a * (1 - Q.real S) - (1 - P.real S) := by
      field_simp
    linarith
  · have : hockey Q P a⁻¹ ≤ (hockey P Q a - (1 - a)) / a := by
      refine hockey_le Q P fun S hS => ?_
      rw [le_div_iff₀ ha]
      have h := le_hockey P Q a hS.compl
      rw [probReal_compl_eq_one_sub hS, probReal_compl_eq_one_sub hS] at h
      have e : (Q.real S - a⁻¹ * P.real S) * a = a * Q.real S - P.real S := by field_simp
      linarith
    rw [le_div_iff₀ ha] at this
    linarith

/-- The bridge to the project's `(ε, δ)` predicate. -/
theorem hockey_iff {ε δ : ℝ} (hd : 0 ≤ δ) :
    hockey P Q (exp ε) ≤ δ ↔ EpsDeltaClose P Q ε δ := by
  have he (S : Set Ω) : P S ≤ ENNReal.ofReal (exp ε) * Q S + ENNReal.ofReal δ ↔
      P.real S - exp ε * Q.real S ≤ δ := by
    rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) (by finiteness), ENNReal.toReal_add
      (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_ofReal (exp_pos _).le,
      ENNReal.toReal_ofReal hd]
    unfold Measure.real
    constructor <;> intro hh <;> linarith
  exact ⟨fun h S hS => (he S).mpr ((le_hockey P Q _ hS).trans h),
    fun h => hockey_le P Q fun S hS => (he S).mp (h S hS)⟩

/-- A mechanism is approximately private exactly when all its adjacent curves pass. -/
theorem probApproxDP_iff_hockey {X : Type} {M : X → Measure Ω} {Adj : X → X → Prop}
    (hM : ∀ x, IsProbabilityMeasure (M x)) {ε δ : ℝ} (hε : 0 ≤ ε) (hd : 0 ≤ δ) :
    ProbApproxDP M Adj ε δ ↔ ∀ x y, Adj x y → hockey (M x) (M y) (exp ε) ≤ δ :=
  ⟨fun h x y hxy => (hockey_iff _ _ hd).mpr (h.2.2.2 x y hxy),
    fun h => ⟨hM, hε, hd, fun x y hxy => (hockey_iff _ _ hd).mp (h x y hxy)⟩⟩

/-- The integral formula `∫ (dP/dQ - a)₊ dQ`. -/
theorem hockey_eq_gap (h : P ≪ Q) (a : ℝ) : hockey P Q a = gap P Q a := by
  apply le_antisymm (hockey_le P Q fun S _ => gap_dominates h a S)
  obtain ⟨S, hS, e⟩ := gap_attained h a
  exact e ▸ le_hockey P Q a hS

/-- The finite formula `∑ (p - a q)₊`. -/
theorem hockey_finite [Fintype Ω] [MeasurableSingletonClass Ω] (a : ℝ) :
    hockey P Q a = ∑ i, max (P.real {i} - a * Q.real {i}) 0 := by
  classical
  have sum (R : Measure Ω) [IsProbabilityMeasure R] (S : Set Ω) :
      R.real S = ∑ i, if i ∈ S then R.real {i} else 0 := by
    rw [← Finset.sum_filter, sum_measureReal_singleton]
    congr 1; ext i; simp
  apply le_antisymm
  · refine hockey_le P Q fun S _ => ?_
    rw [sum P S, sum Q S, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs
    · exact le_max_left _ _
    · simp
  · have hS : MeasurableSet {i | 0 < P.real {i} - a * Q.real {i}} := (Set.toFinite _).measurableSet
    refine le_trans (le_of_eq ?_) (le_hockey P Q a hS)
    rw [sum P, sum Q, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mem_ofPred_eq]
    split_ifs with h
    · exact max_eq_left h.le
    · simpa using le_of_not_gt h

/-- Deterministic post-processing. -/
theorem hockey_map_le {f : Ω → Ξ} (hf : Measurable f) (a : ℝ) :
    hockey (P.map f) (Q.map f) a ≤ hockey P Q a :=
  hockey_le _ _ fun S hS => by
    rw [map_measureReal_apply hf hS, map_measureReal_apply hf hS]
    exact le_hockey P Q a (hf hS)

lemma hockey_map_equiv (e : Ω ≃ᵐ Ξ) (a : ℝ) : hockey (P.map e) (Q.map e) a = hockey P Q a := by
  have := Paper17.isProb_map (μ := P) e.measurable
  have := Paper17.isProb_map (μ := Q) e.measurable
  apply le_antisymm (hockey_map_le P Q e.measurable a)
  have h := hockey_map_le (P.map e) (Q.map e) e.symm.measurable a
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

/-- Data processing through an arbitrary Markov kernel. -/
theorem hockey_bind_le (κ : Kernel Ω Ξ) [IsMarkovKernel κ] {a : ℝ} (ha : 0 ≤ a) :
    hockey (P.bind κ) (Q.bind κ) a ≤ hockey P Q a := by
  rcases ha.eq_or_lt with rfl | ha
  · rw [hockey_zero P Q]
    have : IsProbabilityMeasure (P.bind κ) := inferInstance
    exact hockey_le_one _ _ le_rfl
  have h := ((hockey_iff P Q (ε := log a) (hockey_nonneg P Q a)).mp (by rw [exp_log ha])).bind
    κ.measurable
  have := (hockey_iff (P.bind κ) (Q.bind κ) (hockey_nonneg P Q a)).mpr h
  rwa [exp_log ha] at this

/-! ### Uniform mixtures -/

variable {ι : Type} [Fintype ι] [Nonempty ι]

/-- The uniform mixture of a finite family, i.e. an unpublished uniform draw of the index. -/
def avg (μ : ι → Measure Ω) : Measure Ω := (Fintype.card ι : ℝ≥0∞)⁻¹ • ∑ i, μ i

omit [Nonempty ι] in
lemma avg_apply (μ : ι → Measure Ω) (S : Set Ω) :
    avg μ S = (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i, μ i S := by
  simp [avg]

instance avg_prob (μ : ι → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)] :
    IsProbabilityMeasure (avg μ) := ⟨by
  rw [avg_apply]
  simp only [measure_univ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)⟩

omit [Nonempty ι] in
lemma avg_real (μ : ι → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)] (S : Set Ω) :
    (avg μ).real S = (∑ i, (μ i).real S) / Fintype.card ι := by
  rw [Measure.real, avg_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum fun i _ => measure_ne_top _ _, inv_mul_eq_div]
  rfl

omit [Nonempty ι] in
/-- Joint convexity, in the uniform-mixture form used for hidden indices. -/
theorem hockey_avg_le (μ ν : ι → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] (a : ℝ) :
    hockey (avg μ) (avg ν) a ≤ (∑ i, hockey (μ i) (ν i) a) / Fintype.card ι :=
  hockey_le _ _ fun S hS => by
    rw [avg_real, avg_real, ← mul_div_assoc, ← sub_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => le_hockey _ _ a hS) (by simp)

/-- The uniform mixture with the index published next to the output. -/
def reveal [MeasurableSpace ι] (μ : ι → Measure Ω) : Measure (ι × Ω) :=
  avg fun i => (μ i).map (Prod.mk i)

section
variable [MeasurableSpace ι] [MeasurableSingletonClass ι]

instance reveal_prob (μ : ι → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)] :
    IsProbabilityMeasure (reveal μ) := by
  have (i : ι) : IsProbabilityMeasure ((μ i).map (Prod.mk i)) :=
    Paper17.isProb_map measurable_prodMk_left
  unfold reveal; infer_instance

/-- Publishing the index gives exactly the average of the conditional divergences. -/
theorem hockey_reveal (μ ν : ι → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] (a : ℝ) :
    hockey (reveal μ) (reveal ν) a = (∑ i, hockey (μ i) (ν i) a) / Fintype.card ι := by
  have mk (i : ι) : Measurable (Prod.mk i : Ω → ι × Ω) := measurable_prodMk_left
  have hp (i : ι) : IsProbabilityMeasure ((μ i).map (Prod.mk i)) := Paper17.isProb_map (mk i)
  have hq (i : ι) : IsProbabilityMeasure ((ν i).map (Prod.mk i)) := Paper17.isProb_map (mk i)
  apply le_antisymm
  · refine (hockey_avg_le _ _ a).trans ?_
    gcongr with i
    exact hockey_map_le _ _ (mk i) a
  · apply le_of_forall_pos_le_add
    intro e he
    have pick (i : ι) : ∃ S : Set Ω, MeasurableSet S ∧
        hockey (μ i) (ν i) a - e < (μ i).real S - a * (ν i).real S := by
      have : Nonempty {S : Set Ω // MeasurableSet S} := ⟨⟨∅, .empty⟩⟩
      obtain ⟨S, hS⟩ := exists_lt_of_lt_ciSup (sub_lt_self (hockey (μ i) (ν i) a) he)
      exact ⟨S, S.2, hS⟩
    choose S hS hh using pick
    let U : Set (ι × Ω) := {p | p.2 ∈ S p.1}
    have hU : MeasurableSet U := by
      have : U = ⋃ i, ({i} ×ˢ S i) := by ext ⟨i, x⟩; simp [U]
      rw [this]
      exact .iUnion fun i => (measurableSet_singleton i).prod (hS i)
    have h := le_hockey (reveal μ) (reveal ν) a hU
    unfold reveal at h
    rw [avg_real, avg_real, ← mul_div_assoc, ← sub_div, Finset.mul_sum,
      ← Finset.sum_sub_distrib] at h
    rw [← sub_le_iff_le_add]
    refine le_trans ?_ h
    have hc : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    rw [div_sub' hc.ne', div_le_div_iff_of_pos_right hc]
    calc _ = ∑ i, (hockey (μ i) (ν i) a - e) := by simp [Finset.sum_sub_distrib]
      _ ≤ _ := Finset.sum_le_sum fun i _ => by
        rw [map_measureReal_apply (mk i) hU, map_measureReal_apply (mk i) hU]
        exact (hh i).le

omit [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- Hiding the index is post-processing of publishing it. -/
theorem hidden_le_public [Nonempty ι] (μ ν : ι → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] (a : ℝ) [MeasurableSpace ι] [MeasurableSingletonClass ι] :
    hockey (avg μ) (avg ν) a ≤ hockey (reveal μ) (reveal ν) a :=
  (hockey_avg_le μ ν a).trans (hockey_reveal μ ν a).ge
end

end Hockey

/-! ## 2. The Gaussian profile and the two-sided stop-loss variable -/

section Profile

/-- Standard scalar Gaussian law. -/
abbrev γ : Measure ℝ := gaussianReal 0 1

/-- Likelihood ratio of `N(μ,1)` against `N(0,1)`. -/
def Y (μ z : ℝ) : ℝ := exp (μ * z - μ ^ 2 / 2)

lemma Y_pos (μ z : ℝ) : 0 < Y μ z := exp_pos _
lemma Y_cont (μ : ℝ) : Continuous (Y μ) := by unfold Y; fun_prop

lemma Y_refl (μ z : ℝ) : Y μ z * Y μ (μ - z) = 1 := by
  rw [Y, Y, ← exp_add, exp_eq_one_iff]; ring

lemma Y_neg_mul (μ z : ℝ) : Y μ z * Y μ (-z) ≤ 1 := by
  rw [Y, Y, ← exp_add, exp_le_one_iff]; nlinarith [sq_nonneg μ]

lemma Y_density (μ : ℝ) :
    (fun y => ((gaussianReal μ 1).rnDeriv γ y).toReal) =ᵐ[γ] Y μ := by
  filter_upwards [gaussianReal_rnDeriv_gaussianReal μ 0 one_ne_zero] with y hy
  have hg : gaussianPDFReal μ 1 y = Y μ y * gaussianPDFReal 0 1 y := by
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, Y]
    rw [mul_left_comm, ← Real.exp_add]
    congr 2; ring
  simp only [hy, gaussianPDF_def, ENNReal.toReal_div, ENNReal.toReal_ofReal
    (gaussianPDFReal_nonneg _ _ _)]
  rw [hg, mul_div_cancel_right₀ _ (gaussianPDFReal_pos 0 1 y one_ne_zero).ne']

lemma shift_ac (μ : ℝ) : gaussianReal μ 1 ≪ γ := gaussianReal_absolutelyContinuous μ 0 one_ne_zero

lemma Y_int (μ : ℝ) : Integrable (Y μ) γ :=
  (integrable_congr (Y_density μ)).mp Measure.integrable_toReal_rnDeriv

/-- Gaussian likelihood tilting. -/
lemma tilt (μ : ℝ) (f : ℝ → ℝ) : ∫ z, Y μ z * f z ∂γ = ∫ z, f z ∂gaussianReal μ 1 := by
  rw [← integral_rnDeriv_smul (shift_ac μ)]
  refine integral_congr_ae ?_
  filter_upwards [Y_density μ] with z hz
  rw [← hz, smul_eq_mul]

lemma Y_mean (μ : ℝ) : ∫ z, Y μ z ∂γ = 1 := by simpa using tilt μ fun _ => 1

lemma neg_map : γ.map (fun z : ℝ => -z) = γ := by
  simpa using gaussianReal_map_neg (μ := 0) (v := 1)

lemma integral_neg_gauss (f : ℝ → ℝ) : ∫ z, f (-z) ∂γ = ∫ z, f z ∂γ := by
  conv_rhs => rw [← neg_map]
  exact (integral_map_equiv (MeasurableEquiv.neg ℝ) f).symm

lemma reflect_map (μ : ℝ) : γ.map (fun z : ℝ => μ - z) = gaussianReal μ 1 := by
  simpa using gaussianReal_map_const_sub (μ := 0) (v := 1) μ

lemma swap_int {f : ℝ → ℝ} (hf : Continuous f) (μ : ℝ) :
    ∫ z, f (μ - z) ∂gaussianReal μ 1 = ∫ z, f z ∂γ := by
  rw [← reflect_map, integral_map (by fun_prop) (by fun_prop)]
  simp

lemma pos_int {f : ℝ → ℝ} {ρ : Measure ℝ} (hf : Integrable f ρ) :
    Integrable (fun z => max (f z) 0) ρ := hf.pos_part

/-- The scalar Gaussian hockey-stick profile at multiplicative threshold `κ`. -/
def prof (μ κ : ℝ) : ℝ := ∫ z, max (Y μ z - κ) 0 ∂γ

theorem prof_eq_hockey (μ κ : ℝ) : hockey (gaussianReal μ 1) γ κ = prof μ κ := by
  rw [hockey_eq_gap _ _ (shift_ac μ), gap, prof]
  refine integral_congr_ae ?_
  filter_upwards [Y_density μ] with z hz
  rw [hz]

/-- The closed form `Φ(μ/2 - ε/μ) - e^ε Φ(-μ/2 - ε/μ)` of the paper's `g_ε(μ²)`. -/
theorem prof_closed {μ : ℝ} (hμ : 0 < μ) (ε : ℝ) : prof μ (exp ε) = analyticDelta μ ε := by
  rw [← prof_eq_hockey, hockey_eq_gap _ _ (shift_ac μ), gaussian_gap hμ]

lemma prof_nonneg (μ κ : ℝ) : 0 ≤ prof μ κ := integral_nonneg fun _ => le_max_right _ _

/-- Homogeneity of a call on the likelihood ratio. -/
lemma call_scale (μ : ℝ) {a : ℝ} (ha : 0 < a) (c : ℝ) :
    ∫ z, max (a * Y μ z - c) 0 ∂γ = a * prof μ (c / a) := by
  rw [prof, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only
  rw [mul_max_of_nonneg _ _ ha.le, mul_zero, mul_sub, mul_div_cancel₀ _ ha.ne']

/-- Put-call symmetry of the Gaussian pair. -/
lemma put_call (μ a c : ℝ) :
    ∫ z, max (c - a * Y μ z) 0 ∂γ = ∫ z, max (c * Y μ z - a) 0 ∂γ := by
  have h : ∀ z, max (c - a * Y μ z) 0 = Y μ z * max (c * Y μ (μ - z) - a) 0 := by
    intro z
    rw [mul_max_of_nonneg _ _ (Y_pos μ z).le, mul_zero]
    congr 1
    linear_combination (-c) * Y_refl μ z
  simp_rw [h]
  rw [tilt μ fun z => max (c * Y μ (μ - z) - a) 0]
  exact swap_int (f := fun z => max (c * Y μ z - a) 0)
    (((continuous_const.mul (Y_cont μ)).sub continuous_const).max continuous_const) μ

/-- The random variable `X_{λ,μ}` of the paper, realized on one standard normal. Its positive
part is a call on `Y` and its negative part a put on an independent-looking reflected copy. -/
def swapX (l μ z : ℝ) : ℝ := max (Y μ z - l) 0 - max (l * Y μ (-z) - 1) 0

variable {l μ : ℝ}

lemma swapX_cont (l μ : ℝ) : Continuous (swapX l μ) := by
  have := Y_cont μ
  unfold swapX; fun_prop

lemma swapX_int (l μ : ℝ) : Integrable (swapX l μ) γ := by
  refine ((Y_int μ).sub (integrable_const l)).pos_part.sub ?_
  have : Integrable (fun z => Y μ (-z)) γ := by
    have h := Y_int μ
    rw [← neg_map] at h
    exact (integrable_map_equiv (MeasurableEquiv.neg ℝ) _).mp h
  exact ((this.const_mul l).sub (integrable_const 1)).pos_part

/-- The two tails of `X` are disjoint. -/
lemma tails_disjoint (l μ z : ℝ) : Y μ z ≤ l ∨ l * Y μ (-z) ≤ 1 := by
  by_contra! h
  have := mul_lt_mul_of_pos_right h.1 (Y_pos μ (-z))
  linarith [Y_neg_mul μ z, h.2]

/-- Positive part of `X`, exactly `(Y-λ)₊`. -/
theorem swapX_pos (l μ z : ℝ) : max (swapX l μ z) 0 = max (Y μ z - l) 0 := by
  unfold swapX
  rcases tails_disjoint l μ z with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), zero_sub]
    exact max_eq_right (neg_nonpos.mpr (le_max_right _ _))
  · rw [max_eq_right (sub_nonpos.mpr h), sub_zero, max_assoc, max_self]

/-- Negative part of `X`, exactly `(λY'-1)₊` with `Y'` the reflected copy. -/
theorem swapX_neg (l μ z : ℝ) : max (-swapX l μ z) 0 = max (l * Y μ (-z) - 1) 0 := by
  unfold swapX
  rcases tails_disjoint l μ z with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), zero_sub, neg_neg, max_assoc, max_self]
  · rw [max_eq_right (sub_nonpos.mpr h), sub_zero]
    exact max_eq_right (neg_nonpos.mpr (le_max_right _ _))

/-- The call function `C_{λ,μ}(t) = E (X - t)₊`. -/
def call (l μ t : ℝ) : ℝ := ∫ z, max (swapX l μ z - t) 0 ∂γ

lemma call_int (l μ t : ℝ) : Integrable (fun z => max (swapX l μ z - t) 0) γ :=
  ((swapX_int l μ).sub (integrable_const t)).pos_part

lemma call_nonneg (l μ t : ℝ) : 0 ≤ call l μ t := integral_nonneg fun _ => le_max_right _ _

/-- The paper's first branch: for `t ≥ 0`, `C(t) = g_{log(λ+t)}(μ²)`. -/
theorem call_of_nonneg (l μ : ℝ) {t : ℝ} (ht : 0 ≤ t) : call l μ t = prof μ (l + t) := by
  refine integral_congr_ae (.of_forall fun z => ?_)
  have h := swapX_pos l μ z
  simp only [max_def] at h ⊢
  split_ifs at h ⊢ <;> linarith

/-- The mean of `X` is `1-λ`, by tilting. -/
theorem swapX_mean (l μ : ℝ) : ∫ z, swapX l μ z ∂γ = 1 - l := by
  have hi : Integrable (fun z => max (Y μ z - l) 0) γ := ((Y_int μ).sub (integrable_const l)).pos_part
  have hj : Integrable (fun z => max (l * Y μ (-z) - 1) 0) γ := by
    simpa [swapX_neg] using (swapX_int l μ).neg.pos_part
  unfold swapX
  rw [integral_sub hi hj, integral_neg_gauss fun z => max (l * Y μ z - 1) 0]
  have e := put_call μ 1 l
  simp only [one_mul] at e
  rw [← e, ← integral_sub hi]
  · have (z : ℝ) : max (Y μ z - l) 0 - max (l - Y μ z) 0 = Y μ z - l := by
      rw [← neg_sub (Y μ z) l]; exact posPart_sub_negPart _
    simp_rw [this]
    rw [integral_sub (Y_int μ) (integrable_const _), Y_mean]; simp
  · exact ((integrable_const l).sub (Y_int μ)).pos_part

/-- Put-call parity for `X`. -/
theorem call_parity (l μ t : ℝ) :
    call l μ t = 1 - l - t + ∫ z, max (t - swapX l μ z) 0 ∂γ := by
  have h (z : ℝ) : max (swapX l μ z - t) 0 = (swapX l μ z - t) + max (t - swapX l μ z) 0 := by
    rcases le_total (swapX l μ z) t with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]; ring
  unfold call
  simp_rw [h]
  have hi : Integrable (fun z => swapX l μ z - t) γ := (swapX_int l μ).sub (integrable_const t)
  have hj : Integrable (fun z => max (t - swapX l μ z) 0) γ :=
    ((integrable_const t).sub (swapX_int l μ)).pos_part
  rw [integral_add hi hj, integral_sub (swapX_int l μ) (integrable_const t), swapX_mean]
  simp

/-- The paper's second branch: for `t ≤ 0`, `C(t) = (1-t) g_{log(λ/(1-t))}(μ²)`. -/
theorem call_of_nonpos (l μ : ℝ) {t : ℝ} (ht : t ≤ 0) :
    call l μ t = (1 - t) * prof μ (l / (1 - t)) := by
  have h1 : 0 < 1 - t := by linarith
  have e (z : ℝ) : max (t - swapX l μ z) 0 = max (l * Y μ (-z) - (1 - t)) 0 := by
    have h := swapX_neg l μ z
    simp only [max_def] at h ⊢
    split_ifs at h ⊢ <;> linarith
  rw [call_parity]
  simp_rw [e]
  rw [integral_neg_gauss fun z => max (l * Y μ z - (1 - t)) 0, ← put_call, ← call_scale μ h1]
  have hi : Integrable (fun z => max ((1 - t) * Y μ z - l) 0) γ :=
    (((Y_int μ).const_mul (1 - t)).sub (integrable_const l)).pos_part
  have hj : Integrable (fun z => max (l - (1 - t) * Y μ z) 0) γ :=
    ((integrable_const l).sub ((Y_int μ).const_mul (1 - t))).pos_part
  rw [eq_comm, ← sub_eq_iff_eq_add, ← integral_sub hi hj]
  have (z : ℝ) : max ((1 - t) * Y μ z - l) 0 - max (l - (1 - t) * Y μ z) 0 =
      (1 - t) * Y μ z - l := by
    rw [← neg_sub ((1 - t) * Y μ z) l]; exact posPart_sub_negPart _
  simp_rw [this]
  rw [integral_sub ((Y_int μ).const_mul _) (integrable_const _), integral_const_mul, Y_mean]
  simp; ring

/-- The two-sided stop-loss bound `½ E (X_{λ,μ₁} + X'_{λ,μ₂})₊`, with `X'` independent. -/
def fairBound (l μ₁ μ₂ : ℝ) : ℝ :=
  (∫ x, ∫ y, max (swapX l μ₁ x + swapX l μ₂ y) 0 ∂γ ∂γ) / 2

/-- The equivalent one-dimensional form `½ E C_{λ,μ₂}(-X_{λ,μ₁})`. -/
theorem fairBound_eq_call (l μ₁ μ₂ : ℝ) :
    fairBound l μ₁ μ₂ = (∫ x, call l μ₂ (-swapX l μ₁ x) ∂γ) / 2 := by
  unfold fairBound call
  simp only [sub_neg_eq_add, add_comm]

lemma pair_int (l μ₁ μ₂ : ℝ) :
    Integrable (fun p : ℝ × ℝ => max (swapX l μ₁ p.1 + swapX l μ₂ p.2) 0) (γ.prod γ) :=
  (((swapX_int l μ₁).comp_fst γ).add ((swapX_int l μ₂).comp_snd γ)).pos_part

lemma fairBound_nonneg (l μ₁ μ₂ : ℝ) : 0 ≤ fairBound l μ₁ μ₂ :=
  div_nonneg (integral_nonneg fun _ => integral_nonneg fun _ => le_max_right _ _) zero_le_two

lemma fairBound_prod (l μ₁ μ₂ : ℝ) :
    fairBound l μ₁ μ₂ = (∫ p, max (swapX l μ₁ p.1 + swapX l μ₂ p.2) 0 ∂γ.prod γ) / 2 := by
  rw [fairBound, integral_prod _ (pair_int l μ₁ μ₂)]

lemma fairBound_comm (l μ₁ μ₂ : ℝ) : fairBound l μ₁ μ₂ = fairBound l μ₂ μ₁ := by
  unfold fairBound
  rw [integral_integral_swap (pair_int l μ₁ μ₂)]
  simp only [add_comm]

/-- The Gaussian law charges every nonempty open set. -/
lemma gauss_open {U : Set ℝ} (hU : IsOpen U) (h : U.Nonempty) : 0 < γ U :=
  pos_iff_ne_zero.mpr fun h0 =>
    (hU.measure_pos volume h).ne' (gaussianReal_absolutelyContinuous' 0 one_ne_zero h0)

/-- **Strict value of the hidden bit.** At every finite budget and positive shift the fair swap
bound is strictly below the disclosed average. -/
theorem fairBound_lt (hl : 0 < l) {μ₁ μ₂ : ℝ} (h1 : 0 < μ₁) (h2 : 0 < μ₂) :
    fairBound l μ₁ μ₂ < (prof μ₁ l + prof μ₂ l) / 2 := by
  let f := fun p : ℝ × ℝ => max (swapX l μ₁ p.1) 0 + max (swapX l μ₂ p.2) 0 -
    max (swapX l μ₁ p.1 + swapX l μ₂ p.2) 0
  have i1 := ((swapX_int l μ₁).pos_part).comp_fst γ
  have i2 := ((swapX_int l μ₂).pos_part).comp_snd γ
  have hi : Integrable f (γ.prod γ) := (i1.add i2).sub (pair_int l μ₁ μ₂)
  have hn : 0 ≤ f := fun p => by
    simp only [f, Pi.zero_apply, sub_nonneg]
    exact max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
      (add_nonneg (le_max_right _ _) (le_max_right _ _))
  have hc : Continuous f := by
    have := swapX_cont l μ₁; have := swapX_cont l μ₂
    unfold f; fun_prop
  obtain ⟨x, hx⟩ : ∃ x, 0 < swapX l μ₁ x := by
    refine ⟨(log (l + 1) + μ₁ ^ 2 / 2) / μ₁, ?_⟩
    have e : Y μ₁ ((log (l + 1) + μ₁ ^ 2 / 2) / μ₁) = l + 1 := by
      rw [Y, mul_div_cancel₀ _ h1.ne', add_sub_cancel_right, exp_log (by linarith)]
    have h := swapX_pos l μ₁ ((log (l + 1) + μ₁ ^ 2 / 2) / μ₁)
    rw [e, add_sub_cancel_left, max_eq_left zero_le_one] at h
    by_contra! h'
    rw [max_eq_right h'] at h
    exact zero_ne_one h
  obtain ⟨y, hy⟩ : ∃ y, swapX l μ₂ y < 0 := by
    refine ⟨-((log (2 / l) + μ₂ ^ 2 / 2) / μ₂), ?_⟩
    have e : Y μ₂ ((log (2 / l) + μ₂ ^ 2 / 2) / μ₂) = 2 / l := by
      rw [Y, mul_div_cancel₀ _ h2.ne', add_sub_cancel_right, exp_log (by positivity)]
    have h := swapX_neg l μ₂ (-((log (2 / l) + μ₂ ^ 2 / 2) / μ₂))
    rw [neg_neg, e, mul_div_cancel₀ _ hl.ne', show (2:ℝ) - 1 = 1 by norm_num,
      max_eq_left zero_le_one] at h
    by_contra! h'
    rw [max_eq_right (neg_nonpos.mpr h')] at h
    exact zero_ne_one h
  let U := {x | 0 < swapX l μ₁ x} ×ˢ {y | swapX l μ₂ y < 0}
  have hU : 0 < (γ.prod γ) U := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos
      (gauss_open (isOpen_lt continuous_const (swapX_cont _ _)) ⟨x, hx⟩).ne'
      (gauss_open (isOpen_lt (swapX_cont _ _) continuous_const) ⟨y, hy⟩).ne'
  have hp : 0 < ∫ p, f p ∂γ.prod γ := by
    rw [integral_pos_iff_support_of_nonneg hn hi]
    refine hU.trans_le (measure_mono ?_)
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    simp only [mem_ofPred_eq] at ha hb
    have : 0 < f (a, b) := by
      simp only [f, max_eq_left ha.le, max_eq_right hb.le, sub_pos, add_zero]
      exact max_lt (by linarith) ha
    exact this.ne'
  have e1 : ∫ p : ℝ × ℝ, max (swapX l μ₁ p.1) 0 ∂γ.prod γ = prof μ₁ l := by
    rw [integral_fun_fst (μ := γ) (ν := γ) fun x => max (swapX l μ₁ x) 0]
    simp [swapX_pos, prof]
  have e2 : ∫ p : ℝ × ℝ, max (swapX l μ₂ p.2) 0 ∂γ.prod γ = prof μ₂ l := by
    rw [integral_fun_snd (μ := γ) (ν := γ) fun x => max (swapX l μ₂ x) 0]
    simp [swapX_pos, prof]
  have : ∫ p, f p ∂γ.prod γ = prof μ₁ l + prof μ₂ l -
      ∫ p, max (swapX l μ₁ p.1 + swapX l μ₂ p.2) 0 ∂γ.prod γ := by
    rw [← e1, ← e2, ← integral_add i1 i2]
    exact integral_sub (i1.add i2) (pair_int l μ₁ μ₂)
  rw [fairBound_prod]
  linarith

end Profile

/-! ## 3. Conditional stop-loss bounds and the adaptive two-interval theorem -/

section Abstract
variable {U V : Type} [MeasurableSpace U] [MeasurableSpace V]

/-- The pair `(A,B)` is no easier to test than `N(μ,1)` against `N(0,1)`, at every threshold. -/
def Below (A B : Measure U) (μ : ℝ) : Prop := ∀ κ, 0 ≤ κ → hockey A B κ ≤ prof μ κ

/-- **Convex split.** For three laws that are pairwise Gaussian-dominated, the difference
`A - λB` tested against the reference `R` at any real threshold is bounded by the call on `X`.
For `t ≥ 0` the null is mixed with the reference, for `t < 0` the alternative is. -/
theorem stop_loss_split {A B R : Measure U} [IsProbabilityMeasure A] [IsProbabilityMeasure B]
    [IsProbabilityMeasure R] {l μ : ℝ} (hl : 0 < l) (hab : Below A B μ) (har : Below A R μ)
    (hrb : Below R B μ) (t : ℝ) {S : Set U} (hS : MeasurableSet S) :
    A.real S - l * B.real S - t * R.real S ≤ call l μ t := by
  rcases le_total 0 t with ht | ht
  · rw [call_of_nonneg l μ ht]
    have hs : 0 < l + t := by linarith
    have h1 := (le_hockey A B (l + t) hS).trans (hab _ hs.le)
    have h2 := (le_hockey A R (l + t) hS).trans (har _ hs.le)
    have h3 := add_le_add (mul_le_mul_of_nonneg_left h1 hl.le) (mul_le_mul_of_nonneg_left h2 ht)
    rw [← add_mul] at h3
    refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) h3) hs
    ring
  · rw [call_of_nonpos l μ ht]
    have hs : 0 < 1 - t := by linarith
    have hk : 0 ≤ l / (1 - t) := by positivity
    have h1 := (le_hockey A B _ hS).trans (hab _ hk)
    have h2 := (le_hockey R B _ hS).trans (hrb _ hk)
    have h3 := add_le_add h1 (mul_le_mul_of_nonneg_left h2 (neg_nonneg.mpr ht))
    have e : (1 - t) * (l / (1 - t)) = l := mul_div_cancel₀ _ hs.ne'
    have : A.real S - l * B.real S - t * R.real S = (A.real S - l / (1 - t) * B.real S) +
        -t * (R.real S - l / (1 - t) * B.real S) := by
      linear_combination (B.real S) * e
    rw [this]
    linarith

/-- The single-interval bound is attained at each threshold: take the common response equal to
the null for `t ≥ 0` and equal to the alternative for `t ≤ 0`. -/
theorem stop_loss_sharp (l μ t : ℝ) :
    ∃ A B R : Measure ℝ, IsProbabilityMeasure A ∧ IsProbabilityMeasure B ∧
      IsProbabilityMeasure R ∧ Below A B μ ∧ (A = R ∨ B = R) ∧
      ∃ S, MeasurableSet S ∧ A.real S - l * B.real S - t * R.real S = call l μ t := by
  have hb : Below (gaussianReal μ 1) γ μ := fun κ _ => (prof_eq_hockey μ κ).le
  have attain (a : ℝ) : ∃ S, MeasurableSet S ∧
      prof μ a = (gaussianReal μ 1).real S - a * γ.real S := by
    rw [← prof_eq_hockey, hockey_eq_gap _ _ (shift_ac μ)]
    exact gap_attained (shift_ac μ) a
  rcases le_total 0 t with ht | ht
  · obtain ⟨S, hS, e⟩ := attain (l + t)
    refine ⟨_, _, γ, inferInstance, inferInstance, inferInstance, hb, Or.inr rfl, S, hS, ?_⟩
    rw [call_of_nonneg l μ ht, e]; ring
  · obtain ⟨S, hS, e⟩ := attain (l / (1 - t))
    refine ⟨_, _, gaussianReal μ 1, inferInstance, inferInstance, inferInstance, hb, Or.inl rfl,
      S, hS, ?_⟩
    have h : (1 - t) * (l / (1 - t)) = l := mul_div_cancel₀ _ (by linarith)
    rw [call_of_nonpos l μ ht, e]
    linear_combination (γ.real S) * h

/-- The same bound for the likelihood differences: the law of `p - λq` is below `X` in
stop-loss order. Together with equal means this is convex order. -/
theorem likelihood_stop_loss {A B R : Measure U} [IsProbabilityMeasure A]
    [IsProbabilityMeasure B] [IsProbabilityMeasure R] (hA : A ≪ R) (hB : B ≪ R) {l μ : ℝ}
    (hl : 0 < l) (hab : Below A B μ) (har : Below A R μ) (hrb : Below R B μ) (t : ℝ) :
    ∫ u, max ((A.rnDeriv R u).toReal - l * (B.rnDeriv R u).toReal - t) 0 ∂R ≤ call l μ t := by
  let D := fun u => (A.rnDeriv R u).toReal - l * (B.rnDeriv R u).toReal - t
  have mD : Measurable D := by unfold D; fun_prop
  have hS : MeasurableSet {u | 0 < D u} := measurableSet_lt measurable_const mD
  have e : (fun u => max (D u) 0) = {u | 0 < D u}.indicator D := by
    funext u
    by_cases h : 0 < D u
    · rw [indicator_of_mem (by exact h), max_eq_left h.le]
    · rw [indicator_of_notMem (by exact h), max_eq_right (le_of_not_gt h)]
  have i1 : Integrable (fun u => (A.rnDeriv R u).toReal) R := Measure.integrable_toReal_rnDeriv
  have i2 : Integrable (fun u => (B.rnDeriv R u).toReal) R := Measure.integrable_toReal_rnDeriv
  change ∫ u, max (D u) 0 ∂R ≤ _
  rw [e, integral_indicator hS]
  unfold D
  have i3 : Integrable (fun u => (A.rnDeriv R u).toReal - l * (B.rnDeriv R u).toReal) R :=
    i1.sub (i2.const_mul l)
  rw [integral_sub i3.integrableOn (integrable_const t).integrableOn,
    integral_sub i1.integrableOn (i2.const_mul l).integrableOn, integral_const_mul,
    Measure.setIntegral_toReal_rnDeriv hA, Measure.setIntegral_toReal_rnDeriv hB,
    setIntegral_const, smul_eq_mul, mul_comm _ t]
  exact stop_loss_split hl hab har hrb t hS

/-- Equality of means, the other half of convex order. -/
theorem likelihood_mean {A B R : Measure U} [IsProbabilityMeasure A]
    [IsProbabilityMeasure B] [IsProbabilityMeasure R] (hA : A ≪ R) (hB : B ≪ R) (l μ : ℝ) :
    ∫ u, ((A.rnDeriv R u).toReal - l * (B.rnDeriv R u).toReal) ∂R = ∫ z, swapX l μ z ∂γ := by
  rw [swapX_mean, integral_sub Measure.integrable_toReal_rnDeriv
    (Measure.integrable_toReal_rnDeriv.const_mul l), integral_const_mul,
    Measure.integral_toReal_rnDeriv hA, Measure.integral_toReal_rnDeriv hB]
  simp

/-- Stop-loss order is preserved by adding independent noise. This is the only use of convex
order in the two-interval composition. -/
theorem stop_loss_convolve {R : Measure U} [IsProbabilityMeasure R] {D : U → ℝ}
    (hD : Integrable D R) {l μ₁ μ₂ : ℝ} (h : ∀ t, ∫ u, max (D u - t) 0 ∂R ≤ call l μ₁ t) :
    ∫ u, call l μ₂ (-D u) ∂R ≤ 2 * fairBound l μ₁ μ₂ := by
  have hi : Integrable (fun p : U × ℝ => max (D p.1 + swapX l μ₂ p.2) 0) (R.prod γ) :=
    ((hD.comp_fst γ).add ((swapX_int l μ₂).comp_snd R)).pos_part
  have e : ∫ u, call l μ₂ (-D u) ∂R = ∫ z, ∫ u, max (D u - -swapX l μ₂ z) 0 ∂R ∂γ := by
    rw [← integral_integral_swap (by simpa [Function.uncurry_def] using hi)]
    unfold call
    simp only [sub_neg_eq_add, add_comm]
  rw [e, fairBound_comm, fairBound_eq_call, mul_div_cancel₀ _ two_ne_zero]
  refine integral_mono ?_ ?_ fun z => h _
  · simpa using hi.integral_prod_right
  · have := (pair_int l μ₂ μ₁).integral_prod_left
    unfold call
    simpa [add_comm] using this

/-- Sections of events under a composition of laws. -/
lemma compProd_real (A : Measure U) [IsProbabilityMeasure A] (κ : Kernel U V) [IsMarkovKernel κ]
    {S : Set (U × V)} (hS : MeasurableSet S) :
    (A ⊗ₘ κ).real S = ∫ u, (κ u).real (Prod.mk u ⁻¹' S) ∂A := by
  rw [Measure.real, Measure.compProd_apply hS]
  exact (integral_toReal (Kernel.measurable_kernel_prodMk_left hS).aemeasurable
    (.of_forall fun u => measure_lt_top _ _)).symm

/-- **Two disjoint intervals, abstract form.** The first interval moves the prefix law from `R`
to `A` or `B` and leaves the continuation at `κr`. The second keeps the prefix at `R` and moves
the continuation to `κa` or `κb`. Both orderings share the reference `R ⊗ κr`, so the first
likelihood difference is already known when the second interval starts. -/
theorem two_interval_event {A B R : Measure U} [IsProbabilityMeasure A]
    [IsProbabilityMeasure B] [IsProbabilityMeasure R] (hA : A ≪ R) (hB : B ≪ R)
    {κr κa κb : Kernel U V} [IsMarkovKernel κr] [IsMarkovKernel κa] [IsMarkovKernel κb]
    {l μ₁ μ₂ : ℝ} (hl : 0 < l) (hab : Below A B μ₁) (har : Below A R μ₁) (hrb : Below R B μ₁)
    (kab : ∀ u, Below (κa u) (κb u) μ₂) (kar : ∀ u, Below (κa u) (κr u) μ₂)
    (krb : ∀ u, Below (κr u) (κb u) μ₂) {S : Set (U × V)} (hS : MeasurableSet S) :
    (A ⊗ₘ κr).real S + (R ⊗ₘ κa).real S - l * ((B ⊗ₘ κr).real S + (R ⊗ₘ κb).real S) ≤
      2 * fairBound l μ₁ μ₂ := by
  let f (κ : Kernel U V) (u : U) := (κ u).real (Prod.mk u ⁻¹' S)
  have mf (κ : Kernel U V) [IsMarkovKernel κ] : Measurable (f κ) :=
    (Kernel.measurable_kernel_prodMk_left hS).ennreal_toReal
  have bf (κ : Kernel U V) [IsMarkovKernel κ] (u : U) : ‖f κ u‖ ≤ 1 := by
    rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one
  have jf (κ : Kernel U V) [IsMarkovKernel κ] : Integrable (f κ) R :=
    .of_bound (mf κ).aestronglyMeasurable 1 (.of_forall (bf κ))
  let a := fun u => (A.rnDeriv R u).toReal
  let b := fun u => (B.rnDeriv R u).toReal
  have ia : Integrable a R := Measure.integrable_toReal_rnDeriv
  have ib : Integrable b R := Measure.integrable_toReal_rnDeriv
  have jm {c : U → ℝ} (hc : Integrable c R) : Integrable (fun u => c u * f κr u) R :=
    hc.mul_bdd (mf κr).aestronglyMeasurable (.of_forall (bf κr))
  have ea : ∫ u, f κr u ∂A = ∫ u, a u * f κr u ∂R := (integral_rnDeriv_smul hA).symm
  have eb : ∫ u, f κr u ∂B = ∫ u, b u * f κr u ∂R := (integral_rnDeriv_smul hB).symm
  let D := fun u => a u - l * b u
  have iD : Integrable D R := ia.sub (ib.const_mul l)
  have key : ∫ u, (D u * f κr u + f κa u - l * f κb u) ∂R ≤ ∫ u, call l μ₂ (-D u) ∂R := by
    refine integral_mono (((jm iD).add (jf κa)).sub ((jf κb).const_mul l)) ?_ fun u => ?_
    · have hi : Integrable (fun p : U × ℝ => max (D p.1 + swapX l μ₂ p.2) 0) (R.prod γ) :=
        ((iD.comp_fst γ).add ((swapX_int l μ₂).comp_snd R)).pos_part
      unfold call
      simpa [add_comm] using hi.integral_prod_left
    · have h := stop_loss_split hl (kab u) (kar u) (krb u) (-D u)
        (S := Prod.mk u ⁻¹' S) (measurable_prodMk_left hS)
      change D u * f κr u + f κa u - l * f κb u ≤ _
      refine le_trans (le_of_eq ?_) h
      ring
  refine le_trans (le_of_eq ?_) (key.trans (stop_loss_convolve iD
    (likelihood_stop_loss hA hB hl hab har hrb)))
  rw [compProd_real _ _ hS, compProd_real _ _ hS, compProd_real _ _ hS, compProd_real _ _ hS]
  change ∫ u, f κr u ∂A + ∫ u, f κa u ∂R - l * (∫ u, f κr u ∂B + ∫ u, f κb u ∂R) = _
  have e (u : U) : D u * f κr u + f κa u - l * f κb u =
      (a u * f κr u + f κa u) - l * (b u * f κr u + f κb u) := by unfold D; ring
  simp_rw [e]
  have i1 : Integrable (fun u => a u * f κr u + f κa u) R := (jm ia).add (jf κa)
  have i2 : Integrable (fun u => l * (b u * f κr u + f κb u)) R :=
    ((jm ib).add (jf κb)).const_mul l
  rw [integral_sub i1 i2, integral_const_mul, integral_add (jm ia) (jf κa), integral_add (jm ib) (jf κb), ea, eb]

end Abstract

/-! ## 4. Adaptive Gaussian transcripts

The transcript law is the repository's sequential kernel `Paper17.adaptiveGaussKernel` with unit
noise: coordinate `k` is normal with variance one around a mean chosen from the earlier
coordinates. Vector rounds are read coordinate by coordinate. -/

section Transcript

/-- Predictable scalar means for `K` coordinates, indexed by a hypothesis in `α`. -/
abbrev Drift (K : ℕ) (α : Type) := ∀ k : Fin K, α → (Fin k.1 → ℝ) → ℝ

variable {α β : Type}

/-- Law of the adaptive transcript. -/
abbrev law (K : ℕ) (q : Drift K α) (x : α) : Measure (Fin K → ℝ) :=
  Paper17.adaptiveGaussKernel 1 K q x

lemma law_prob {K : ℕ} {q : Drift K α} (hq : ∀ k z, Measurable (q k z)) (x : α) :
    IsProbabilityMeasure (law K q x) := Paper17.isProbabilityMeasure_adaptiveGaussKernel 1 K q hq x

/-- The law only depends on the means under the hypothesis at hand. -/
lemma law_congr : ∀ {K : ℕ} {q : Drift K α} {q' : Drift K β} {x : α} {y : β}
    (_ : ∀ k h, q k x h = q' k y h), law K q x = law K q' y
  | 0, _, _, _, _, _ => by simp only [law, Paper17.adaptiveGaussKernel]
  | K + 1, q, q', x, y, h => by
    have ih : law K (fun k => q k.castSucc) x = law K (fun k => q' k.castSucc) y :=
      law_congr fun k h' => h k.castSucc h'
    have e : q (Fin.last K) x = q' (Fin.last K) y := funext (h (Fin.last K))
    simp only [law, Paper17.adaptiveGaussKernel] at ih ⊢
    rw [ih, e]

lemma snoc_measurable {K : ℕ} (h : Fin K → ℝ) :
    Measurable fun z : ℝ => Fin.snoc (α := fun _ => ℝ) h z :=
  (measurable_finSnoc (k := K) (β := ℝ)).comp (measurable_const.prodMk measurable_id)

/-- Appending one coordinate, as a kernel. -/
lemma step_measurable {W : Type} [MeasurableSpace W] {K : ℕ} {m : W × (Fin K → ℝ) → ℝ}
    (hm : Measurable m) {S : Set (Fin (K + 1) → ℝ)} (hS : MeasurableSet S) :
    Measurable fun p : W × (Fin K → ℝ) => ((gaussianReal (m p) (Paper17.nnSq 1)).map
      fun z : ℝ => Fin.snoc (α := fun _ => ℝ) p.2 z) S := by
  let κ : Kernel (W × (Fin K → ℝ)) ℝ :=
    ⟨fun p => gaussianReal (m p) (Paper17.nnSq 1),
      measurable_gaussianReal.comp (hm.prodMk measurable_const)⟩
  have : IsMarkovKernel κ := ⟨fun p => inferInstanceAs (IsProbabilityMeasure (gaussianReal _ _))⟩
  have hs : Measurable fun q : (W × (Fin K → ℝ)) × ℝ => Fin.snoc (α := fun _ => ℝ) q.1.2 q.2 :=
    measurable_finSnoc.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have h := Kernel.measurable_kernel_prodMk_left (κ := κ) (hs hS)
  convert h using 2 with p
  rw [Measure.map_apply (snoc_measurable p.2) hS]
  rfl

/-- Transcript laws vary measurably with a measurable parameter in the means. -/
lemma law_measurable {W : Type} [MeasurableSpace W] : ∀ {K : ℕ} (Q : W → Drift K α) (x : α)
    (_ : ∀ k : Fin K, Measurable fun p : W × (Fin k.1 → ℝ) => Q p.1 k x p.2),
    Measurable fun w => law K (Q w) x
  | 0, Q, x, _ => by simp only [law, Paper17.adaptiveGaussKernel]; exact measurable_const
  | K + 1, Q, x, hQ => by
    have hsec (w : W) (k : Fin (K + 1)) : Measurable (Q w k x) :=
      (hQ k).comp (measurable_const.prodMk measurable_id)
    let Qi : W → Drift K Unit := fun w k _ => Q w k.castSucc x
    have hi (w : W) : law K (fun k => Q w k.castSucc) x = law K (Qi w) () :=
      law_congr fun _ _ => rfl
    let κ : Kernel W (Fin K → ℝ) := ⟨fun w => law K (fun k => Q w k.castSucc) x,
      law_measurable (fun w k => Q w k.castSucc) x fun k => hQ k.castSucc⟩
    have : IsMarkovKernel κ := ⟨fun w => by
      change IsProbabilityMeasure (law K (fun k => Q w k.castSucc) x)
      rw [hi]; exact law_prob (fun k _ => hsec w k.castSucc) ()⟩
    refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
    have hm := step_measurable (hQ (Fin.last K)) hS
    have h := Measurable.lintegral_kernel_prod_right' (κ := κ) hm
    convert h using 2 with w
    simp only [law, Paper17.adaptiveGaussKernel]
    rw [Measure.bind_apply hS
      (Paper17.measurable_adaptiveGaussStep 1 K _ (hsec w (Fin.last K))).aemeasurable]
    rfl

/-- Means of the first `j` coordinates. -/
def pre {j r : ℕ} (q : Drift (j + r) α) : Drift j α := fun k => q (Fin.castAdd r k)

/-- Means of the last `r` coordinates after the prefix `u`. -/
def suf {j r : ℕ} (q : Drift (j + r) α) (u : Fin j → ℝ) : Drift r α :=
  fun k x v => q (Fin.natAdd j k) x (Fin.append u v)

lemma append_measurable (j r : ℕ) :
    Measurable fun p : (Fin j → ℝ) × (Fin r → ℝ) => Fin.append p.1 p.2 := by
  refine measurable_pi_iff.mpr fun i => ?_
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i
  · simp only [Fin.append_left]; exact (measurable_pi_apply k).comp measurable_fst
  · simp only [Fin.append_right]; exact (measurable_pi_apply k).comp measurable_snd

lemma suf_measurable {j r : ℕ} {q : Drift (j + r) α} (hq : ∀ k z, Measurable (q k z)) (x : α)
    (k : Fin r) : Measurable fun p : (Fin j → ℝ) × (Fin k.1 → ℝ) => suf q p.1 k x p.2 :=
  (hq (Fin.natAdd j k) x).comp (append_measurable j k.1)

/-- The continuation kernel. -/
def sufK {j r : ℕ} (q : Drift (j + r) α) (hq : ∀ k z, Measurable (q k z)) (x : α) :
    Kernel (Fin j → ℝ) (Fin r → ℝ) :=
  ⟨fun u => law r (suf q u) x, law_measurable (fun u => suf q u) x (suf_measurable hq x)⟩

lemma suf_section {j r : ℕ} {q : Drift (j + r) α} (hq : ∀ k z, Measurable (q k z))
    (u : Fin j → ℝ) (k : Fin r) (z : α) : Measurable (suf q u k z) :=
  (suf_measurable hq z k).comp (measurable_const.prodMk measurable_id)

instance {j r : ℕ} (q : Drift (j + r) α) (hq : ∀ k z, Measurable (q k z)) (x : α) :
    IsMarkovKernel (sufK q hq x) := ⟨fun u => law_prob (suf_section hq u) x⟩

/-- **Conditioning on the past.** A transcript is its prefix followed by the transcript of the
remaining means with that prefix substituted. -/
theorem law_split {j : ℕ} : ∀ {r : ℕ} (q : Drift (j + r) α) (hq : ∀ k z, Measurable (q k z))
    (x : α), law (j + r) q x =
      (law j (pre q) x ⊗ₘ sufK q hq x).map fun p => Fin.append p.1 p.2
  | 0, q, hq, x => by
    have := law_prob (q := pre q) (fun k z => hq _ z) x
    ext S hS
    change Set (Fin j → ℝ) at S
    rw [Measure.map_apply (append_measurable j 0) hS,
      Measure.compProd_apply (append_measurable j 0 hS)]
    have e (u : Fin j → ℝ) : sufK q hq x u (Prod.mk u ⁻¹'
        ((fun p : (Fin j → ℝ) × (Fin 0 → ℝ) => Fin.append p.1 p.2) ⁻¹' S)) = S.indicator 1 u := by
      change law 0 (suf q u) x _ = _
      simp only [law, Paper17.adaptiveGaussKernel]
      rw [Measure.dirac_apply' _ (measurable_prodMk_left (append_measurable j 0 hS))]
      have : Fin.append u (Fin.elim0 : Fin 0 → ℝ) = u := by
        funext i; exact Fin.append_left u _ i
      have hm : (Fin.elim0 : Fin 0 → ℝ) ∈ Prod.mk u ⁻¹'
          ((fun p : (Fin j → ℝ) × (Fin 0 → ℝ) => Fin.append p.1 p.2) ⁻¹' S) ↔ u ∈ S := by
        change Fin.append u (Fin.elim0 : Fin 0 → ℝ) ∈ S ↔ _
        rw [this]
      by_cases h : u ∈ S
      · rw [indicator_of_mem (hm.mpr h), indicator_of_mem h]; rfl
      · rw [indicator_of_notMem (mt hm.mp h), indicator_of_notMem h]
    simp_rw [e]
    exact (lintegral_indicator_one hS).symm
  | r + 1, q, hq, x => by
    let qi : Drift (j + r) α := fun k => q k.castSucc
    have hqi : ∀ k z, Measurable (qi k z) := fun k z => hq k.castSucc z
    have ih := law_split qi hqi x
    have hp := law_prob (q := pre q) (fun k z => hq _ z) x
    ext S hS
    rw [Measure.map_apply (append_measurable j (r + 1)) hS,
      Measure.compProd_apply (append_measurable j (r + 1) hS)]
    have e1 : law (j + (r + 1)) q x = (law (j + r) qi x).bind fun h =>
        (gaussianReal (q (Fin.last (j + r)) x h) (Paper17.nnSq 1)).map
          fun z : ℝ => Fin.snoc (α := fun _ => ℝ) h z := by
      simp only [law, Paper17.adaptiveGaussKernel]; rfl
    have hstep := Paper17.measurable_adaptiveGaussStep 1 (j + r) _ (hq (Fin.last (j + r)) x)
    have hm1 := (Measure.measurable_coe hS).comp hstep
    have : IsProbabilityMeasure (law j (pre qi) x) := hp
    have l1 := lintegral_map (μ := law j (pre qi) x ⊗ₘ sufK qi hqi x) hm1 (append_measurable j r)
    have l2 := Measure.lintegral_compProd (μ := law j (pre qi) x) (κ := sufK qi hqi x)
      (hm1.comp (append_measurable j r))
    simp only [Function.comp_apply] at l1 l2
    rw [e1, Measure.bind_apply hS hstep.aemeasurable, ih, l1, l2]
    refine lintegral_congr fun u => ?_
    have hs := suf_section hq u
    have hm : MeasurableSet (Prod.mk u ⁻¹'
        ((fun p : (Fin j → ℝ) × (Fin (r + 1) → ℝ) => Fin.append p.1 p.2) ⁻¹' S)) :=
      measurable_prodMk_left (append_measurable j (r + 1) hS)
    change _ = law (r + 1) (suf q u) x _
    simp only [law, Paper17.adaptiveGaussKernel]
    rw [Measure.bind_apply hm
      (Paper17.measurable_adaptiveGaussStep 1 r _ (hs (Fin.last r) x)).aemeasurable]
    refine lintegral_congr fun v => ?_
    rw [Measure.map_apply (snoc_measurable _) hS, Measure.map_apply (snoc_measurable _) hm]
    congr 1
    ext z
    simp only [mem_preimage, Fin.append_snoc]

/-- The adaptive Gaussian comparison at every nonnegative threshold. A pathwise bound `μ²` on
the squared predictable shift gives the scalar profile. -/
theorem law_below {K : ℕ} {q : Drift K α} (hq : ∀ k z, Measurable (q k z)) {μ : ℝ} (hμ : 0 ≤ μ)
    {x y : α} (hV : ∀ h, Paper17.adaptiveQuadVar 1 K q x y h ≤ μ ^ 2) :
    Below (law K q x) (law K q y) μ := by
  intro κ hκ
  have hx := law_prob hq x
  have hy := law_prob hq y
  rcases hκ.eq_or_lt with rfl | hκ
  · rw [hockey_zero, ← prof_eq_hockey, hockey_zero]
  have hac : law K q x ≪ law K q y := by
    rw [law, Paper17.adaptiveGaussKernel_eq_withDensity one_pos K q hq x y]
    exact withDensity_absolutelyContinuous _ _
  have hf := (Paper17.theorem1_part1_adaptiveGaussFilter_probFDP
    (Adj := fun a b => a = x ∧ b = y) one_pos hμ K q hq
    (by rintro _ _ ⟨rfl, rfl⟩; exact hV)).2.2 x y ⟨rfl, rfl⟩
  have hg := (gap_iff (shift_ac μ) (log κ) (prof μ κ) (prof_nonneg μ κ)).mp
    (by rw [exp_log hκ, ← hockey_eq_gap _ _ (shift_ac μ), prof_eq_hockey])
  rw [hockey_eq_gap _ _ hac]
  have := (gap_iff hac (log κ) (prof μ κ) (prof_nonneg μ κ)).mpr fun t ht => by
    refine (hg t ht).trans (le_trans (le_of_eq ?_) (hf t ht))
    rw [Paper17.tradeoffFn_gaussianReal_eq _ _ one_ne_zero ht.1]
    simp [abs_of_nonneg hμ]
  rwa [exp_log hκ] at this

lemma law_ac {K : ℕ} {q : Drift K α} (hq : ∀ k z, Measurable (q k z)) (x y : α) :
    law K q x ≪ law K q y := by
  rw [law, Paper17.adaptiveGaussKernel_eq_withDensity one_pos K q hq x y]
  exact withDensity_absolutelyContinuous _ _

end Transcript

section Process
variable {α : Type}

/-- The squared predictable shift splits along a prefix. -/
lemma quadVar_split {j r : ℕ} (q : Drift (j + r) α) (x y : α) (u : Fin j → ℝ) (v : Fin r → ℝ) :
    Paper17.adaptiveQuadVar 1 (j + r) q x y (Fin.append u v) =
      Paper17.adaptiveQuadVar 1 j (pre q) x y u +
        Paper17.adaptiveQuadVar 1 r (suf q u) x y v := by
  unfold Paper17.adaptiveQuadVar
  rw [Fin.sum_univ_add]
  have e1 (k : Fin j) : Paper17.prefixHist (Fin.castAdd r k) (Fin.append u v) =
      Paper17.prefixHist k u := by
    funext i
    exact Fin.append_left u v ⟨i.1, i.2.trans k.2⟩
  have e2 (k : Fin r) : Paper17.prefixHist (Fin.natAdd j k) (Fin.append u v) =
      Fin.append u (Paper17.prefixHist k v) := by
    funext i
    refine Fin.addCases (m := j) (n := k.1) (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]; exact Fin.append_left u v i
    · rw [Fin.append_right]; exact Fin.append_right u v ⟨i.1, i.2.trans k.2⟩
  simp only [e1, e2]
  rfl

/-- **Adaptive two-interval theorem.** Two disjoint blocks of coordinates, arbitrary predictable
means, and one reference hypothesis `r₀`. Changing to `a₁,b₁` only moves means before coordinate
`j`, changing to `a₂,b₂` only from `j` on. All pairwise energies are bounded pathwise. -/
theorem two_interval_process {K j : ℕ} (hj : j ≤ K) {q : Drift K α}
    (hq : ∀ k z, Measurable (q k z)) {r₀ a₁ b₁ a₂ b₂ : α}
    (late : ∀ k : Fin K, j ≤ k.1 → ∀ h, q k a₁ h = q k r₀ h ∧ q k b₁ h = q k r₀ h)
    (early : ∀ k : Fin K, k.1 < j → ∀ h, q k a₂ h = q k r₀ h ∧ q k b₂ h = q k r₀ h)
    {l μ₁ μ₂ : ℝ} (hl : 0 < l) (h1 : 0 ≤ μ₁) (h2 : 0 ≤ μ₂)
    (vab : ∀ h, Paper17.adaptiveQuadVar 1 K q a₁ b₁ h ≤ μ₁ ^ 2)
    (var : ∀ h, Paper17.adaptiveQuadVar 1 K q a₁ r₀ h ≤ μ₁ ^ 2)
    (vrb : ∀ h, Paper17.adaptiveQuadVar 1 K q r₀ b₁ h ≤ μ₁ ^ 2)
    (wab : ∀ h, Paper17.adaptiveQuadVar 1 K q a₂ b₂ h ≤ μ₂ ^ 2)
    (war : ∀ h, Paper17.adaptiveQuadVar 1 K q a₂ r₀ h ≤ μ₂ ^ 2)
    (wrb : ∀ h, Paper17.adaptiveQuadVar 1 K q r₀ b₂ h ≤ μ₂ ^ 2)
    {S : Set (Fin K → ℝ)} (hS : MeasurableSet S) :
    (law K q a₁).real S + (law K q a₂).real S -
      l * ((law K q b₁).real S + (law K q b₂).real S) ≤ 2 * fairBound l μ₁ μ₂ := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hj
  have hp : ∀ k z, Measurable (pre q k z) := fun k z => hq _ z
  have pr (x : α) : IsProbabilityMeasure (law j (pre q) x) := law_prob hp x
  have sp (x : α) : (law (j + r) q x).real S = (law j (pre q) x ⊗ₘ sufK q hq x).real
      ((fun p : (Fin j → ℝ) × (Fin r → ℝ) => Fin.append p.1 p.2) ⁻¹' S) := by
    rw [law_split q hq x, map_measureReal_apply (append_measurable j r) hS]
  have ka : sufK q hq a₁ = sufK q hq r₀ := by
    ext1 u
    exact law_congr fun k h => (late (Fin.natAdd j k) (Nat.le_add_right _ _) _).1
  have kb : sufK q hq b₁ = sufK q hq r₀ := by
    ext1 u
    exact law_congr fun k h => (late (Fin.natAdd j k) (Nat.le_add_right _ _) _).2
  have pa : law j (pre q) a₂ = law j (pre q) r₀ :=
    law_congr fun k h => (early (Fin.castAdd r k) k.2 _).1
  have pb : law j (pre q) b₂ = law j (pre q) r₀ :=
    law_congr fun k h => (early (Fin.castAdd r k) k.2 _).2
  have E {x y : α} {μ : ℝ} (hμ : 0 ≤ μ)
      (h : ∀ h, Paper17.adaptiveQuadVar 1 (j + r) q x y h ≤ μ ^ 2) :
      Below (law j (pre q) x) (law j (pre q) y) μ := law_below hp hμ fun u => by
    have := h (Fin.append u 0)
    rw [quadVar_split] at this
    linarith [Paper17.adaptiveQuadVar_nonneg 1 r (suf q u) x y 0]
  have L {x y : α} {μ : ℝ} (hμ : 0 ≤ μ)
      (h : ∀ h, Paper17.adaptiveQuadVar 1 (j + r) q x y h ≤ μ ^ 2) (u : Fin j → ℝ) :
      Below (sufK q hq x u) (sufK q hq y u) μ :=
    law_below (suf_section hq u) hμ fun v => by
      have := h (Fin.append u v)
      rw [quadVar_split] at this
      linarith [Paper17.adaptiveQuadVar_nonneg 1 j (pre q) x y u]
  rw [sp a₁, sp a₂, sp b₁, sp b₂, ka, kb, pa, pb]
  exact two_interval_event (law_ac hp _ _) (law_ac hp _ _) hl (E h1 vab) (E h1 var) (E h1 vrb)
    (L h2 wab) (L h2 war) (L h2 wrb) (append_measurable j r hS)

end Process

/-! ## 5. Banded precision and hidden schedules -/

section Mechanism
variable {T d : ℕ} {X : Type}

/-- Causal adaptive queries with radius `l_j / 2`. The query at time `j` sees the individual
record and exactly the `j·d` transcript coordinates of earlier times. -/
structure Query (T d : ℕ) (X : Type) (l : Fin T → ℝ) where
  g : ∀ j : Fin T, X → (Fin (j.1 * d) → ℝ) → Fin d → ℝ
  meas : ∀ j x, Measurable (g j x)
  radius : ∀ j x h, ∑ a, (g j x h a) ^ 2 ≤ (l j / 2) ^ 2

/-- The radius bound makes `l_j` a diameter. -/
lemma Query.diam {l : Fin T → ℝ} (Q : Query T d X l) (j : Fin T) (x x' : X)
    (h : Fin (j.1 * d) → ℝ) : ∑ a, (Q.g j x h a - Q.g j x' h a) ^ 2 ≤ l j ^ 2 := by
  have : ∑ a, (Q.g j x h a - Q.g j x' h a) ^ 2 ≤
      ∑ a, (2 * (Q.g j x h a) ^ 2 + 2 * (Q.g j x' h a) ^ 2) :=
    Finset.sum_le_sum fun a _ => by nlinarith [sq_nonneg (Q.g j x h a + Q.g j x' h a)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at this
  linarith [Q.radius j x h, Q.radius j x' h]

/-- Zero-padded restriction of a partial history. -/
def clip {k : ℕ} (n : ℕ) (h : Fin k → ℝ) : Fin n → ℝ :=
  fun i => if hi : i.1 < k then h ⟨i.1, hi⟩ else 0

lemma clip_measurable (k n : ℕ) : Measurable (clip (k := k) n) := by
  refine measurable_pi_iff.mpr fun i => ?_
  unfold clip
  split_ifs
  · exact measurable_pi_apply _
  · exact measurable_const

/-- Coordinates before time `j`. -/
def past (j : Fin T) (y : Fin (T * d) → ℝ) : Fin (j.1 * d) → ℝ :=
  fun i => y ⟨i.1, i.2.trans_le (Nat.mul_le_mul_right d j.2.le)⟩

variable {Slot : Type} [Fintype Slot]

/-- Conditional means of the whitened release `Ỹ = F X + Z` for a fixed schedule. Slot `u`
holds record `z u` and is processed at time `τ u`. Coordinate `k` is component `k % d` of time
`k / d`. -/
def mean (F : Matrix (Fin T) (Fin T) ℝ) {l : Fin T → ℝ} (Q : Query T d X l) (τ : Slot → Fin T) :
    Drift (T * d) (Slot → X) :=
  fun k z h => ∑ u, F k.divNat (τ u) * Q.g (τ u) (z u) (clip _ h) k.modNat

/-- Law of the whitened transcript with a fixed schedule and slot contents `z`. -/
def release (F : Matrix (Fin T) (Fin T) ℝ) {l : Fin T → ℝ} (Q : Query T d X l) (τ : Slot → Fin T)
    (z : Slot → X) : Measure (Fin (T * d) → ℝ) := law (T * d) (mean F Q τ) z

variable {F : Matrix (Fin T) (Fin T) ℝ} {l : Fin T → ℝ} {Q : Query T d X l} {τ : Slot → Fin T}

lemma mean_measurable (F : Matrix (Fin T) (Fin T) ℝ) (Q : Query T d X l) (τ : Slot → Fin T)
    (k : Fin (T * d)) (z : Slot → X) : Measurable (mean F Q τ k z) := by
  unfold mean
  refine Finset.measurable_sum _ fun u _ => measurable_const.mul ?_
  exact (measurable_pi_apply _).comp ((Q.meas _ _).comp (clip_measurable _ _))

instance release_prob (F : Matrix (Fin T) (Fin T) ℝ) (Q : Query T d X l) (τ : Slot → Fin T)
    (z : Slot → X) : IsProbabilityMeasure (release F Q τ z) := law_prob (mean_measurable F Q τ) z

/-- Causal factor with at most `b` nonzero diagonals: `F t j ≠ 0` only for `j ≤ t < j + b`. -/
def Banded (b : ℕ) (F : Matrix (Fin T) (Fin T) ℝ) : Prop :=
  ∀ t j, F t j ≠ 0 → j.1 ≤ t.1 ∧ t.1 < j.1 + b

lemma Banded.zero_above {b : ℕ} (h : Banded b F) {t j : Fin T} (hlt : t.1 < j.1) : F t j = 0 := by
  by_contra h0; exact absurd (h t j h0).1 (by omega)

lemma Banded.zero_below {b : ℕ} (h : Banded b F) {t j : Fin T} (hlt : j.1 + b ≤ t.1) :
    F t j = 0 := by
  by_contra h0; exact absurd (h t j h0).2 (by omega)

/-- The precision `H = FᵀF` has bandwidth `b` too. -/
theorem Banded.gram {b : ℕ} (h : Banded b F) {i j : Fin T} (hij : i.1 + b ≤ j.1 ∨ j.1 + b ≤ i.1) :
    (Fᵀ * F) i j = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [Matrix.transpose_apply]
  by_contra h0
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp h0
  have := h t i h1; have := h t j h2
  omega

/-- Diagonal precision entries are squared column norms (the sensitivities). -/
lemma gram_diag (F : Matrix (Fin T) (Fin T) ℝ) (j : Fin T) :
    (Fᵀ * F) j j = ∑ t, (F t j) ^ 2 := by
  simp [Matrix.mul_apply, sq]

lemma clip_past {j : Fin T} {k : Fin (T * d)} (h : j.1 ≤ k.divNat.1) (y : Fin (T * d) → ℝ) :
    clip (j.1 * d) (Paper17.prefixHist k y) = past j y := by
  funext i
  have : i.1 < k.1 := i.2.trans_le (Nat.mul_le_of_le_div _ _ _ h)
  simp [clip, this, Paper17.prefixHist, past]

lemma sum_coords (φ : Fin T → Fin d → ℝ) :
    ∑ k : Fin (T * d), φ k.divNat k.modNat = ∑ t, ∑ a, φ t a := by
  rw [← Fintype.sum_prod_type' φ]
  exact (finProdFinEquiv (m := T) (n := d)).symm.sum_comp fun p => φ p.1 p.2

/-- **Energy identity.** The squared predictable shift between two slot contents, for a causal
factor, on every transcript. -/
theorem energy_eq (hF : ∀ t j : Fin T, t.1 < j.1 → F t j = 0) (z z' : Slot → X)
    (y : Fin (T * d) → ℝ) :
    Paper17.adaptiveQuadVar 1 (T * d) (mean F Q τ) z z' y =
      ∑ t, ∑ a, (∑ u, F t (τ u) *
        (Q.g (τ u) (z u) (past (τ u) y) a - Q.g (τ u) (z' u) (past (τ u) y) a)) ^ 2 := by
  rw [← sum_coords]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [div_one, mean, mean, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← mul_sub]
  rcases lt_or_ge k.divNat.1 (τ u).1 with h | h
  · rw [hF _ _ h, zero_mul, zero_mul]
  · rw [clip_past h]

/-- Replacing the content of one slot costs at most `l² H_{jj}`. -/
theorem energy_single (hF : ∀ t j : Fin T, t.1 < j.1 → F t j = 0) {z z' : Slot → X} {u : Slot}
    (hz : ∀ v, v ≠ u → z v = z' v) (y : Fin (T * d) → ℝ) :
    Paper17.adaptiveQuadVar 1 (T * d) (mean F Q τ) z z' y ≤ (Fᵀ * F) (τ u) (τ u) * l (τ u) ^ 2 := by
  classical
  rw [energy_eq hF]
  have e (t : Fin T) (a : Fin d) : ∑ v, F t (τ v) *
      (Q.g (τ v) (z v) (past (τ v) y) a - Q.g (τ v) (z' v) (past (τ v) y) a) =
      F t (τ u) * (Q.g (τ u) (z u) (past (τ u) y) a - Q.g (τ u) (z' u) (past (τ u) y) a) :=
    Finset.sum_eq_single u (fun v _ hv => by rw [hz v hv, sub_self, mul_zero]) (by simp)
  simp_rw [e, mul_pow, ← Finset.mul_sum]
  rw [← Finset.sum_mul, gram_diag]
  exact mul_le_mul_of_nonneg_left (Q.diam _ _ _ _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- A schedule with one record changed is Gaussian-dominated, with no hiding. -/
theorem single_below (hF : ∀ t j : Fin T, t.1 < j.1 → F t j = 0) {z z' : Slot → X} {u : Slot}
    (hz : ∀ v, v ≠ u → z v = z' v) {μ : ℝ} (hμ : 0 ≤ μ)
    (hs : (Fᵀ * F) (τ u) (τ u) * l (τ u) ^ 2 ≤ μ ^ 2) :
    Below (release F Q τ z) (release F Q τ z') μ :=
  law_below (mean_measurable F Q τ) hμ fun y => (energy_single hF hz y).trans hs

/-- Means move only inside the column interval of the changed slot. -/
lemma mean_congr {z z' : Slot → X} {u : Slot} (hz : ∀ v, v ≠ u → z v = z' v)
    {k : Fin (T * d)} (hk : F k.divNat (τ u) = 0) (h : Fin k.1 → ℝ) :
    mean F Q τ k z h = mean F Q τ k z' h := by
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : v = u
  · rw [hv, hk, zero_mul, zero_mul]
  · rw [hz v hv]

variable [DecidableEq Slot]

/-- Event form of the fair exchange between two bandwidth-separated slots. The record `c` is the
common label used as reference in both slots. -/
theorem fair_swap_event {b : ℕ} (hF : Banded b F) (z : Slot → X) {u v : Slot}
    (sep : (τ u).1 + b ≤ (τ v).1) (a a' c : X) {lam μ₁ μ₂ : ℝ} (hl : 0 < lam)
    (h1 : 0 ≤ μ₁) (h2 : 0 ≤ μ₂)
    (s1 : (Fᵀ * F) (τ u) (τ u) * l (τ u) ^ 2 ≤ μ₁ ^ 2)
    (s2 : (Fᵀ * F) (τ v) (τ v) * l (τ v) ^ 2 ≤ μ₂ ^ 2)
    {S : Set (Fin (T * d) → ℝ)} (hS : MeasurableSet S) :
    let put := fun s t : X => Function.update (Function.update z u s) v t
    (release F Q τ (put a c)).real S + (release F Q τ (put c a)).real S -
      lam * ((release F Q τ (put a' c)).real S + (release F Q τ (put c a')).real S) ≤
      2 * fairBound lam μ₁ μ₂ := by
  intro put
  have low : ∀ t j : Fin T, t.1 < j.1 → F t j = 0 := fun t j h => hF.zero_above h
  have pu (s s' t : X) : ∀ w, w ≠ u → put s t w = put s' t w := fun w hw => by
    by_cases h : w = v <;> simp [put, h, hw]
  have pv (s t t' : X) : ∀ w, w ≠ v → put s t w = put s t' w := fun w hw => by
    simp [put, hw, Function.update_apply]
  have dv (k : Fin (T * d)) : k.divNat.1 = k.1 / d := rfl
  refine two_interval_process (K := T * d) (j := (τ v).1 * d) (r₀ := put c c)
    (Nat.mul_le_mul_right d (τ v).2.le) (mean_measurable F Q τ) (fun k hk h => ?_)
    (fun k hk h => ?_) hl h1 h2 ?_ ?_ ?_ ?_ ?_ ?_ hS
  · have hd : 0 < d := by rcases Nat.eq_zero_or_pos d with rfl | h; exact absurd k.2 (by simp); exact h
    have : F k.divNat (τ u) = 0 := hF.zero_below (by
      rw [dv]; exact sep.trans ((Nat.le_div_iff_mul_le hd).mpr hk))
    exact ⟨mean_congr (pu _ _ _) this h, mean_congr (pu _ _ _) this h⟩
  · have : F k.divNat (τ v) = 0 := hF.zero_above (by
      rw [dv]; exact Nat.div_lt_of_lt_mul (hk.trans_eq (mul_comm _ _)))
    exact ⟨mean_congr (pv _ _ _) this h, mean_congr (pv _ _ _) this h⟩
  · exact fun y => (energy_single low (pu _ _ _) y).trans s1
  · exact fun y => (energy_single low (pu _ _ _) y).trans s1
  · exact fun y => (energy_single low (pu _ _ _) y).trans s1
  · exact fun y => (energy_single low (pv _ _ _) y).trans s2
  · exact fun y => (energy_single low (pv _ _ _) y).trans s2
  · exact fun y => (energy_single low (pv _ _ _) y).trans s2

/-- **Theorem 2 (adaptive hockey-stick swap).** The target `a` against `a'`, exchanged by a fair
hidden bit with an arbitrary common label `c` between two slots whose column intervals are
disjoint. Queries are arbitrary causal functions of the transcript. -/
theorem adaptive_swap {b : ℕ} (hF : Banded b F) (z : Slot → X) {u v : Slot}
    (sep : (τ u).1 + b ≤ (τ v).1) (a a' c : X) {lam μ₁ μ₂ : ℝ} (hl : 0 < lam)
    (h1 : 0 ≤ μ₁) (h2 : 0 ≤ μ₂)
    (s1 : (Fᵀ * F) (τ u) (τ u) * l (τ u) ^ 2 ≤ μ₁ ^ 2)
    (s2 : (Fᵀ * F) (τ v) (τ v) * l (τ v) ^ 2 ≤ μ₂ ^ 2) :
    let put := fun s t : X => Function.update (Function.update z u s) v t
    hockey (avg fun i : Bool => release F Q τ (if i then put a c else put c a))
      (avg fun i : Bool => release F Q τ (if i then put a' c else put c a')) lam ≤
      fairBound lam μ₁ μ₂ := by
  intro put
  refine hockey_le _ _ fun S hS => ?_
  have h := fair_swap_event (Q := Q) hF z sep a a' c hl h1 h2 s1 s2 hS
  rw [avg_real, avg_real]
  simp only [Fintype.sum_bool, Fintype.card_bool, ite_true, Bool.false_eq_true, ite_false,
    Nat.cast_ofNat]
  change (_ + _) - lam * (_ + _) ≤ _ at h
  linarith

end Mechanism

/-! ## 6. One epoch with a hidden uniform order -/

section Shuffle
variable {T d n : ℕ} {X Slot : Type} [Fintype Slot] [DecidableEq Slot]

/-- Under a uniform assignment each record has a uniform slot. -/
theorem sum_order [Nonempty (Fin n ≃ Slot)] [Nonempty Slot] (r : Fin n) (φ : Slot → ℝ) :
    (∑ ω : Fin n ≃ Slot, φ (ω r)) / Fintype.card (Fin n ≃ Slot) =
      (∑ u, φ u) / Fintype.card Slot := by
  have orb (s s' : Slot) : ∑ p : Equiv.Perm Slot, φ (p s) = ∑ p : Equiv.Perm Slot, φ (p s') := by
    rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap s s')) fun p : Equiv.Perm Slot => φ (p s)]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [Equiv.Perm.mul_apply]
  have inv (p : Equiv.Perm Slot) : ∑ ω : Fin n ≃ Slot, φ (p (ω r)) =
      ∑ ω : Fin n ≃ Slot, φ (ω r) := by
    let e : (Fin n ≃ Slot) ≃ (Fin n ≃ Slot) :=
      ⟨fun ω => ω.trans p, fun ω => ω.trans p.symm, fun ω => by ext; simp, fun ω => by ext; simp⟩
    exact e.sum_comp fun ω => φ (ω r)
  have tot (s : Slot) : (Fintype.card Slot : ℝ) * ∑ p : Equiv.Perm Slot, φ (p s) =
      Fintype.card (Equiv.Perm Slot) * ∑ u, φ u := by
    calc _ = ∑ s' : Slot, ∑ p : Equiv.Perm Slot, φ (p s') := by
          rw [Finset.sum_congr rfl fun s' _ => orb s' s]; simp
      _ = ∑ p : Equiv.Perm Slot, ∑ u, φ u := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun p _ => Equiv.sum_comp p φ
      _ = _ := by simp
  have key : (Fintype.card (Equiv.Perm Slot) : ℝ) * ∑ ω : Fin n ≃ Slot, φ (ω r) =
      ∑ ω : Fin n ≃ Slot, ∑ p : Equiv.Perm Slot, φ (p (ω r)) := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun p _ => inv p]; simp
  have hS : (Fintype.card Slot : ℝ) ≠ 0 := by simp
  have hP : (Fintype.card (Equiv.Perm Slot) : ℝ) ≠ 0 := by simp
  have hO : (Fintype.card (Fin n ≃ Slot) : ℝ) ≠ 0 := by simp
  rw [div_eq_div_iff hO hS]
  apply mul_left_cancel₀ hP
  have : (Fintype.card (Equiv.Perm Slot) : ℝ) * ((∑ ω : Fin n ≃ Slot, φ (ω r)) *
      Fintype.card Slot) = ∑ ω : Fin n ≃ Slot,
        ((Fintype.card Slot : ℝ) * ∑ p : Equiv.Perm Slot, φ (p (ω r))) := by
    rw [← mul_assoc, key, mul_comm, Finset.mul_sum]
  rw [this, Finset.sum_congr rfl fun ω _ => tot (ω r)]
  simp; ring

variable {F : Matrix (Fin T) (Fin T) ℝ} {l : Fin T → ℝ} {Q : Query T d X l} {τ : Slot → Fin T}

instance orderSpace : MeasurableSpace (Fin n ≃ Slot) := ⊤
instance : DiscreteMeasurableSpace (Fin n ≃ Slot) := ⟨fun _ => trivial⟩

/-- One epoch of the mechanism with an unpublished uniform assignment of the `n` records to the
slots. Only the transcript is released. -/
def hidden (F : Matrix (Fin T) (Fin T) ℝ) (Q : Query T d X l) (τ : Slot → Fin T)
    (x : Fin n → X) : Measure (Fin (T * d) → ℝ) :=
  avg fun ω : Fin n ≃ Slot => release F Q τ (x ∘ ω.symm)

/-- The same epoch with the assignment published. -/
def disclosed (F : Matrix (Fin T) (Fin T) ℝ) (Q : Query T d X l) (τ : Slot → Fin T)
    (x : Fin n → X) : Measure ((Fin n ≃ Slot) × (Fin (T * d) → ℝ)) :=
  reveal fun ω : Fin n ≃ Slot => release F Q τ (x ∘ ω.symm)

instance hidden_prob [Nonempty (Fin n ≃ Slot)] (x : Fin n → X) :
    IsProbabilityMeasure (hidden F Q τ x) := by unfold hidden; infer_instance

instance disclosed_prob [Nonempty (Fin n ≃ Slot)] (x : Fin n → X) :
    IsProbabilityMeasure (disclosed F Q τ x) := by unfold disclosed; infer_instance

/-- Guarantee charged to a slot by a matching `σ`. Fixed points are disclosed singletons. -/
def slotBound (lam : ℝ) (μ : Fin T → ℝ) (τ : Slot → Fin T) (σ : Slot → Slot) (u : Slot) : ℝ :=
  if σ u = u then prof (μ (τ u)) lam else fairBound lam (μ (τ u)) (μ (τ (σ u)))

lemma exists_index [DecidableEq X] (hn : 0 < n) {x x' : Fin n → X} (h : HammingAdj x x') :
    ∃ r, ∀ i, i ≠ r → x i = x' i := by
  have hc : (Finset.univ.filter fun i => x i ≠ x' i).card ≤ 1 := h
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rcases Finset.card_le_one_iff_subset_singleton.mp hc with ⟨r, hr⟩
  exact ⟨r, fun i hi => by
    by_contra h0
    exact hi (Finset.mem_singleton.mp (hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)))⟩

/-- **Residue-class / matching reduction.** Let `σ` be any matching of the slots whose edges join
times at least `b` apart. For a factor of bandwidth `b` the hidden uniform order is at least as
private as the average over slots of the fair two-slot bounds. -/
theorem matched_shuffle [Nonempty (Fin n ≃ Slot)] [Nonempty Slot] [DecidableEq X] {b : ℕ}
    (hF : Banded b F) {σ : Slot → Slot} (hσ : Function.Involutive σ)
    (sep : ∀ u, σ u ≠ u → (τ u).1 + b ≤ (τ (σ u)).1 ∨ (τ (σ u)).1 + b ≤ (τ u).1)
    {μ : Fin T → ℝ} (hμ : ∀ j, 0 ≤ μ j) (hs : ∀ j, (Fᵀ * F) j j * l j ^ 2 ≤ μ j ^ 2)
    {lam : ℝ} (hl : 0 < lam) {x x' : Fin n → X} (hx : HammingAdj x x') :
    hockey (hidden F Q τ x) (hidden F Q τ x') lam ≤
      (∑ u, slotBound lam μ τ σ u) / Fintype.card Slot := by
  have low : ∀ t j : Fin T, t.1 < j.1 → F t j = 0 := fun t j h => hF.zero_above h
  have hn : 0 < n := by
    obtain ⟨ω⟩ := ‹Nonempty (Fin n ≃ Slot)›
    obtain ⟨s⟩ := ‹Nonempty Slot›
    exact (ω.symm s).pos
  obtain ⟨r, hr⟩ := exists_index hn hx
  refine hockey_le _ _ fun S hS => ?_
  unfold hidden
  rw [avg_real, avg_real, ← mul_div_assoc, ← sub_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
  let f := fun ω : Fin n ≃ Slot => (release F Q τ (x ∘ ω.symm)).real S -
    lam * (release F Q τ (x' ∘ ω.symm)).real S
  change (∑ ω, f ω) / _ ≤ _
  -- exchange the target with its partner
  let ι : (Fin n ≃ Slot) → (Fin n ≃ Slot) := fun ω => ω.trans (Equiv.swap (ω r) (σ (ω r)))
  have ιr (ω : Fin n ≃ Slot) : ι ω r = σ (ω r) := by simp [ι]
  have hι : Function.Involutive ι := fun ω => by
    ext i
    change Equiv.swap (ι ω r) (σ (ι ω r)) (Equiv.swap (ω r) (σ (ω r)) (ω i)) = ω i
    rw [ιr, hσ, Equiv.swap_comm, Equiv.swap_apply_self]
  have pair (ω : Fin n ≃ Slot) : f ω + f (ι ω) ≤ 2 * slotBound lam μ τ σ (ω r) := by
    by_cases hfix : σ (ω r) = ω r
    · have : ι ω = ω := by simp [ι, hfix]
      have hb : f ω ≤ prof (μ (τ (ω r))) lam := by
        refine (le_hockey _ _ lam hS).trans ((single_below low (u := ω r) (fun v hv => ?_)
          (hμ _) (hs _)) lam hl.le)
        exact hr _ fun h => hv (by rw [← h, Equiv.apply_symm_apply])
      rw [this, slotBound, ite_eq_left hfix]
      linarith
    · rw [slotBound, ite_eq_right hfix]
      let z := x ∘ ω.symm
      let c := x (ω.symm (σ (ω r)))
      have hc : x' (ω.symm (σ (ω r))) = c := by
        exact (hr _ fun h => hfix ((Equiv.symm_apply_eq ω).mp h)).symm
      -- contents of the four schedules
      have e (w : Fin n → X) (hw : ∀ i, i ≠ r → x i = w i) :
          w ∘ ω.symm = Function.update (Function.update z (ω r) (w r)) (σ (ω r)) c ∧
          w ∘ (ι ω).symm = Function.update (Function.update z (ω r) c) (σ (ω r)) (w r) := by
        have hwc : w (ω.symm (σ (ω r))) = c := by
          exact (hw _ fun h => hfix ((Equiv.symm_apply_eq ω).mp h)).symm
        constructor
        · funext s
          by_cases h2 : s = σ (ω r)
          · subst h2; simp [hwc]
          · rw [Function.update_of_ne h2]
            by_cases h1 : s = ω r
            · subst h1; simp
            · rw [Function.update_of_ne h1]
              exact (hw _ fun h => h1 (by rw [← h, Equiv.apply_symm_apply])).symm
        · funext s
          have es : (ι ω).symm s = ω.symm (Equiv.swap (ω r) (σ (ω r)) s) := by simp [ι]
          rw [Function.comp_apply, es]
          by_cases h2 : s = σ (ω r)
          · subst h2; simp
          · rw [Function.update_of_ne h2]
            by_cases h1 : s = ω r
            · subst h1; simp [hwc]
            · rw [Function.update_of_ne h1, Equiv.swap_apply_of_ne_of_ne h1 h2]
              exact (hw _ fun h => h1 (by rw [← h, Equiv.apply_symm_apply])).symm
      obtain ⟨p1, p2⟩ := e x fun _ _ => rfl
      obtain ⟨q1, q2⟩ := e x' hr
      have comm (s t : X) : Function.update (Function.update z (ω r) s) (σ (ω r)) t =
          Function.update (Function.update z (σ (ω r)) t) (ω r) s :=
        Function.update_comm (Ne.symm hfix) _ _ _
      change ((release F Q τ (x ∘ ω.symm)).real S - lam * (release F Q τ (x' ∘ ω.symm)).real S) +
        ((release F Q τ (x ∘ (ι ω).symm)).real S -
          lam * (release F Q τ (x' ∘ (ι ω).symm)).real S) ≤ _
      rw [p1, p2, q1, q2]
      rcases sep _ hfix with h | h
      · have := fair_swap_event (Q := Q) hF z h (x r) (x' r) c hl (hμ _) (hμ _)
          (hs _) (hs _) hS
        dsimp only at this
        linarith
      · have := fair_swap_event (Q := Q) hF z h (x r) (x' r) c hl (hμ _) (hμ _)
          (hs _) (hs _) hS
        dsimp only at this
        rw [comm, comm, comm, comm, fairBound_comm]
        linarith
  have sum : 2 * ∑ ω, f ω ≤ 2 * ∑ ω : Fin n ≃ Slot, slotBound lam μ τ σ (ω r) := by
    have h := Equiv.sum_comp (hι.toPerm ι) f
    change ∑ ω, f (ι ω) = _ at h
    calc 2 * ∑ ω, f ω = ∑ ω, (f ω + f (ι ω)) := by rw [Finset.sum_add_distrib, h]; ring
      _ ≤ ∑ ω : Fin n ≃ Slot, 2 * slotBound lam μ τ σ (ω r) := Finset.sum_le_sum fun ω _ => pair ω
      _ = _ := (Finset.mul_sum _ _ _).symm
  have h := sum_order r (slotBound lam μ τ σ)
  rw [← h]
  exact div_le_div_of_nonneg_right (by linarith) (by simp)

omit [DecidableEq Slot] in
/-- **Residue classes are separated.** Distinct times in one class modulo `b` have disjoint
column intervals in every factor of bandwidth `b`. -/
theorem residue_disjoint {b : ℕ} (hF : Banded b F) {i j : Fin T} (hij : i.1 < j.1)
    (hmod : i.1 ≡ j.1 [MOD b]) : i.1 + b ≤ j.1 ∧ ∀ t t', F t i ≠ 0 → F t' j ≠ 0 → t.1 < t'.1 := by
  have h := hmod.add_le_of_lt hij
  exact ⟨h, fun t t' h1 h2 => by have := hF _ _ h1; have := hF _ _ h2; omega⟩

/-- Consecutive pairing inside each residue class modulo `b`. The last slot of an odd class is
left alone. -/
def residuePair (b : ℕ) (j : Fin T) : Fin T :=
  if j.1 / b % 2 = 0 then if h : j.1 + b < T then ⟨j.1 + b, h⟩ else j
  else ⟨j.1 - b, (Nat.sub_le _ _).trans_lt j.2⟩

lemma residuePair_spec {b : ℕ} (hb : 0 < b) : Function.Involutive (residuePair (T := T) b) ∧
    ∀ j : Fin T, residuePair b j ≠ j →
      j.1 + b ≤ (residuePair b j).1 ∨ (residuePair b j).1 + b ≤ j.1 := by
  have up (j : ℕ) : (j + b) / b = j / b + 1 := Nat.add_div_right _ hb
  have big {j : ℕ} (h : j / b % 2 ≠ 0) : b ≤ j := by
    by_contra! h'
    exact h (by rw [Nat.div_eq_of_lt h'])
  have down {j : ℕ} (h : j / b % 2 ≠ 0) : (j - b) / b + 1 = j / b := by
    have := up (j - b)
    rw [Nat.sub_add_cancel (big h)] at this
    exact this.symm
  constructor
  · intro j
    unfold residuePair
    by_cases h : j.1 / b % 2 = 0
    · by_cases h' : j.1 + b < T
      · have e : ¬ (j.1 + b) / b % 2 = 0 := by rw [up]; omega
        simp [h, h', e]
      · simp [h, h']
    · have e : (j.1 - b) / b % 2 = 0 := by have := down h; omega
      have e2 : j.1 - b + b = j.1 := Nat.sub_add_cancel (big h)
      simp [h, e, e2]
  · intro j hj
    unfold residuePair at hj ⊢
    by_cases h : j.1 / b % 2 = 0
    · by_cases h' : j.1 + b < T
      · left; simp [h, h']
      · simp [h, h'] at hj
    · right
      simp [h, Nat.sub_add_cancel (big h)]

/-- The time of a slot when `T` batches of size `B` are cut from the order. -/
abbrev batch (T B : ℕ) : Fin T × Fin B → Fin T := Prod.fst

/-- The hidden-order bound obtained from residue classes modulo `b`, for every number of batches,
every batch size and every bandwidth. -/
theorem residue_shuffle {B : ℕ} [Nonempty (Fin n ≃ Fin T × Fin B)] [Nonempty (Fin T × Fin B)]
    [DecidableEq X] {b : ℕ} (hb : 0 < b) (hF : Banded b F)
    {μ : Fin T → ℝ} (hμ : ∀ j, 0 ≤ μ j) (hs : ∀ j, (Fᵀ * F) j j * l j ^ 2 ≤ μ j ^ 2)
    {lam : ℝ} (hl : 0 < lam) {x x' : Fin n → X} (hx : HammingAdj x x') :
    hockey (hidden F Q (batch T B) x) (hidden F Q (batch T B) x') lam ≤
      (∑ j, slotBound lam μ id (residuePair b) j) / T := by
  obtain ⟨inv, sep⟩ := residuePair_spec (T := T) hb
  have h := matched_shuffle (Q := Q) (τ := (batch T B)) hF
    (σ := fun u : Fin T × Fin B => (residuePair b u.1, u.2)) (fun u => by simp [inv u.1])
    (fun u hu => sep u.1 fun h => hu (by simp [h])) hμ hs hl hx
  refine h.trans (le_of_eq ?_)
  have e (u : Fin T × Fin B) : slotBound lam μ (batch T B)
      (fun u : Fin T × Fin B => (residuePair b u.1, u.2)) u = slotBound lam μ id (residuePair b) u.1 := by
    unfold slotBound
    simp [Prod.ext_iff]
  simp_rw [e, Fintype.sum_prod_type]
  have hB : (B : ℝ) ≠ 0 := by
    obtain ⟨u⟩ := ‹Nonempty (Fin T × Fin B)›
    exact_mod_cast (u.2.pos).ne'
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Fintype.card_prod, Nat.cast_mul]
  rw [← Finset.mul_sum, mul_comm (T : ℝ), mul_div_mul_left _ _ hB]

/-- Pairing of the two halves of an epoch with an even number of batches. -/
def halfPair (k : ℕ) (j : Fin (2 * k)) : Fin (2 * k) :=
  if h : j.1 < k then ⟨j.1 + k, by omega⟩ else ⟨j.1 - k, by omega⟩

lemma halfPair_spec {k : ℕ} : Function.Involutive (halfPair k) ∧
    ∀ j, j.1 + k ≤ (halfPair k j).1 ∨ (halfPair k j).1 + k ≤ j.1 := by
  constructor
  · intro j
    ext
    unfold halfPair
    by_cases h : j.1 < k
    · simp [h]
    · have h1 : j.1 - k < k := by omega
      simp [h, h1]; omega
  · intro j
    unfold halfPair
    by_cases h : j.1 < k
    · simp [h]
    · simp [h]; omega

/-- **Hidden order, one epoch.** For `2k` batches and any factor of bandwidth at most `k`, all
adaptive queries, and all replacement-adjacent data, the released transcript satisfies the fair
pair bound. Neighbouring columns may overlap freely. -/
theorem half_shuffle {k B : ℕ} {F : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ} {l : Fin (2 * k) → ℝ}
    {Q : Query (2 * k) d X l} [Nonempty (Fin n ≃ Fin (2 * k) × Fin B)]
    [Nonempty (Fin (2 * k) × Fin B)] [DecidableEq X] {b : ℕ} (hbk : b ≤ k) (hF : Banded b F)
    {μ : ℝ} (hμ : 0 ≤ μ) (hs : ∀ j, (Fᵀ * F) j j * l j ^ 2 ≤ μ ^ 2)
    {lam : ℝ} (hl : 0 < lam) {x x' : Fin n → X} (hx : HammingAdj x x') :
    hockey (hidden F Q (batch (2 * k) B) x)
      (hidden F Q (batch (2 * k) B) x') lam ≤ fairBound lam μ μ := by
  obtain ⟨inv, sep⟩ := halfPair_spec (k := k)
  have hk : 0 < k := by
    obtain ⟨u⟩ := ‹Nonempty (Fin (2 * k) × Fin B)›
    have := u.1.pos; omega
  have h := matched_shuffle (Q := Q) (τ := (batch (2 * k) B)) hF
    (σ := fun u : Fin (2 * k) × Fin B => (halfPair k u.1, u.2)) (fun u => by simp [inv u.1])
    (fun u _ => (sep u.1).imp (Nat.add_le_add_left hbk _).trans
      (Nat.add_le_add_left hbk _).trans) (μ := fun _ => μ)
    (fun _ => hμ) hs hl hx
  refine h.trans (le_of_eq ?_)
  have e (u : Fin (2 * k) × Fin B) : slotBound lam (fun _ => μ)
      (batch (2 * k) B) (fun u : Fin (2 * k) × Fin B => (halfPair k u.1, u.2)) u =
      fairBound lam μ μ := by
    unfold slotBound
    rw [ite_eq_right]
    intro h
    have h1 : halfPair k u.1 = u.1 := congrArg Prod.fst h
    rcases sep u.1 with h | h <;> rw [h1] at h <;> omega
  simp_rw [e]
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- Every epoch, hidden or published, is dominated by the scalar Gaussian pair. -/
theorem disclosed_below [Nonempty (Fin n ≃ Slot)] [DecidableEq X]
    (low : ∀ t j : Fin T, t.1 < j.1 → F t j = 0) {μ : ℝ} (hμ : 0 ≤ μ)
    (hs : ∀ j, (Fᵀ * F) j j * l j ^ 2 ≤ μ ^ 2) {x x' : Fin n → X} (hx : HammingAdj x x') :
    Below (disclosed F Q τ x) (disclosed F Q τ x') μ := by
  intro κ hκ
  unfold disclosed
  rw [hockey_reveal]
  have hO : (Fintype.card (Fin n ≃ Slot) : ℝ) ≠ 0 := by simp
  have hb (ω : Fin n ≃ Slot) : hockey (release F Q τ (x ∘ ω.symm))
      (release F Q τ (x' ∘ ω.symm)) κ ≤ prof μ κ := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : x = x' := Subsingleton.elim _ _
      rw [this]
      refine (law_below (mean_measurable F Q τ) hμ fun y => ?_) κ hκ
      simp [Paper17.adaptiveQuadVar, sq_nonneg]
    · obtain ⟨r, hr⟩ := exists_index hn hx
      exact single_below low (u := ω r)
        (fun v hv => hr _ fun h => hv (by rw [← h, Equiv.apply_symm_apply])) hμ (hs _) κ hκ
  calc _ ≤ (∑ _ω : Fin n ≃ Slot, prof μ κ) / Fintype.card (Fin n ≃ Slot) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => hb ω) (by simp)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_div_cancel_left₀ _ hO]

theorem hidden_below [Nonempty (Fin n ≃ Slot)] [DecidableEq X]
    (low : ∀ t j : Fin T, t.1 < j.1 → F t j = 0) {μ : ℝ} (hμ : 0 ≤ μ)
    (hs : ∀ j, (Fᵀ * F) j j * l j ^ 2 ≤ μ ^ 2) {x x' : Fin n → X} (hx : HammingAdj x x') :
    Below (hidden F Q τ x) (hidden F Q τ x') μ := fun κ hκ =>
  (hidden_le_public _ _ κ).trans (disclosed_below low hμ hs hx κ hκ)

end Shuffle

/-! ## 7. Dominating pairs and composition over epochs -/

section Compose
variable {Ω Ω' Ξ Ξ' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Ξ]
  [MeasurableSpace Ξ']

/-- `(U,V)` dominates `(P,Q)` at every threshold. -/
def Dominated (P Q : Measure Ω) (U V : Measure Ξ) : Prop :=
  ∀ a, 0 ≤ a → hockey P Q a ≤ hockey U V a

/-- Density of a law against the sum of the two hypotheses. -/
def dens (P ρ : Measure Ω) (x : Ω) : ℝ := (P.rnDeriv ρ x).toReal

lemma dens_nonneg (P ρ : Measure Ω) (x : Ω) : 0 ≤ dens P ρ x := ENNReal.toReal_nonneg
lemma dens_measurable (P ρ : Measure Ω) : Measurable (dens P ρ) :=
  (Measure.measurable_rnDeriv P ρ).ennreal_toReal
lemma dens_int (P ρ : Measure Ω) [IsFiniteMeasure P] : Integrable (dens P ρ) ρ :=
  Measure.integrable_toReal_rnDeriv

lemma left_ac (P Q : Measure Ω) : P ≪ P + Q := Measure.AbsolutelyContinuous.rfl.add_right Q
lemma right_ac (P Q : Measure Ω) : Q ≪ P + Q := by
  rw [add_comm]; exact Measure.AbsolutelyContinuous.rfl.add_right P

/-- The two-parameter value `sup_S (a P(S) - c Q(S))` as an integral. -/
def value (P Q : Measure Ω) (a c : ℝ) : ℝ :=
  ∫ x, max (a * dens P (P + Q) x - c * dens Q (P + Q) x) 0 ∂(P + Q)

variable (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

lemma value_int (a c : ℝ) : Integrable
    (fun x => a * dens P (P + Q) x - c * dens Q (P + Q) x) (P + Q) :=
  ((dens_int P _).const_mul a).sub ((dens_int Q _).const_mul c)

lemma value_event (a c : ℝ) (S : Set Ω) :
    ∫ x in S, (a * dens P (P + Q) x - c * dens Q (P + Q) x) ∂(P + Q) =
      a * P.real S - c * Q.real S := by
  rw [integral_sub ((dens_int P _).const_mul a).integrableOn
    ((dens_int Q _).const_mul c).integrableOn, integral_const_mul, integral_const_mul]
  congr 2
  · exact Measure.setIntegral_toReal_rnDeriv (left_ac P Q) S
  · exact Measure.setIntegral_toReal_rnDeriv (right_ac P Q) S

lemma le_value (a c : ℝ) (S : Set Ω) : a * P.real S - c * Q.real S ≤ value P Q a c := by
  rw [← value_event]
  exact (setIntegral_mono (value_int P Q a c).integrableOn
    (value_int P Q a c).pos_part.integrableOn fun _ => le_max_left _ _).trans
    (setIntegral_le_integral (value_int P Q a c).pos_part (.of_forall fun _ => le_max_right _ _))

lemma value_attained (a c : ℝ) : ∃ S, MeasurableSet S ∧
    value P Q a c = a * P.real S - c * Q.real S := by
  let f := fun x => a * dens P (P + Q) x - c * dens Q (P + Q) x
  have hf : Measurable f :=
    ((dens_measurable P _).const_mul a).sub ((dens_measurable Q _).const_mul c)
  refine ⟨{x | 0 < f x}, measurableSet_lt measurable_const hf, ?_⟩
  rw [← value_event, ← integral_indicator (measurableSet_lt measurable_const hf)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  by_cases h : 0 < f x
  · rw [indicator_of_mem (by exact h)]; exact max_eq_left h.le
  · rw [indicator_of_notMem (by exact h)]; exact max_eq_right (le_of_not_gt h)

/-- The two-parameter value is the homogeneous extension of the hockey-stick curve. -/
lemma value_eq {a : ℝ} (ha : 0 < a) (c : ℝ) : value P Q a c = a * hockey P Q (c / a) := by
  have e (S : Set Ω) : a * P.real S - c * Q.real S = a * (P.real S - c / a * Q.real S) := by
    field_simp
  apply le_antisymm
  · obtain ⟨S, hS, h⟩ := value_attained P Q a c
    rw [h, e]
    exact mul_le_mul_of_nonneg_left (le_hockey P Q _ hS) ha.le
  · rw [← le_div_iff₀' ha]
    refine hockey_le P Q fun S _ => ?_
    rw [le_div_iff₀' ha, ← e]
    exact le_value P Q a c S

lemma value_zero {c : ℝ} (hc : 0 ≤ c) : value P Q 0 c = 0 := by
  obtain ⟨S, _, h⟩ := value_attained P Q 0 c
  refine le_antisymm ?_ (integral_nonneg fun _ => le_max_right _ _)
  rw [h]
  nlinarith [mul_nonneg hc (measureReal_nonneg (μ := Q) (s := S))]

variable {P Q}
variable {U V : Measure Ξ} [IsProbabilityMeasure U] [IsProbabilityMeasure V]

lemma Dominated.value_le (h : Dominated P Q U V) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    value P Q a c ≤ value U V a c := by
  rcases ha.eq_or_lt with rfl | ha
  · rw [value_zero P Q hc, value_zero U V hc]
  · rw [value_eq P Q ha, value_eq U V ha]
    exact mul_le_mul_of_nonneg_left (h _ (by positivity)) ha.le

omit [IsProbabilityMeasure U] [IsProbabilityMeasure V] in
lemma compose_int (hU : IsFiniteMeasure U) (hV : IsFiniteMeasure V) (lam : ℝ) :
    Integrable (fun p : Ω × Ξ => max (dens P (P + Q) p.1 * dens U (U + V) p.2 -
      lam * (dens Q (P + Q) p.1 * dens V (U + V) p.2)) 0) ((P + Q).prod (U + V)) :=
  (((dens_int P (P + Q)).mul_prod (dens_int U (U + V))).sub
    (((dens_int Q (P + Q)).mul_prod (dens_int V (U + V))).const_mul lam)).pos_part

/-- First half of composition: only the second, adaptive experiment is replaced by a dominating
pair. The first experiment enters through its own curve. -/
theorem compose_second {κ η : Kernel Ω Ω'} [IsMarkovKernel κ] [IsMarkovKernel η]
    (h : ∀ x, Dominated (κ x) (η x) U V) {lam : ℝ} (hl : 0 ≤ lam) :
    hockey (P ⊗ₘ κ) (Q ⊗ₘ η) lam ≤
      ∫ t, value P Q (dens U (U + V) t) (lam * dens V (U + V) t) ∂(U + V) := by
  refine hockey_le _ _ fun S hS => ?_
  let f (κ : Kernel Ω Ω') (x : Ω) := (κ x).real (Prod.mk x ⁻¹' S)
  have mf (κ : Kernel Ω Ω') [IsMarkovKernel κ] : Measurable (f κ) :=
    (Kernel.measurable_kernel_prodMk_left hS).ennreal_toReal
  have bf (κ : Kernel Ω Ω') [IsMarkovKernel κ] (x : Ω) : ‖f κ x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one
  have i1 : Integrable (fun x => dens P (P + Q) x * f κ x) (P + Q) :=
    (dens_int P _).mul_bdd (mf κ).aestronglyMeasurable (.of_forall (bf κ))
  have i2 : Integrable (fun x => lam * (dens Q (P + Q) x * f η x)) (P + Q) :=
    ((dens_int Q _).mul_bdd (mf η).aestronglyMeasurable (.of_forall (bf η))).const_mul lam
  have e1 : (P ⊗ₘ κ).real S = ∫ x, dens P (P + Q) x * f κ x ∂(P + Q) :=
    (compProd_real P κ hS).trans (integral_rnDeriv_smul (left_ac P Q)).symm
  have e2 : (Q ⊗ₘ η).real S = ∫ x, dens Q (P + Q) x * f η x ∂(P + Q) :=
    (compProd_real Q η hS).trans (integral_rnDeriv_smul (right_ac P Q)).symm
  have hi := compose_int (P := P) (Q := Q) (U := U) (V := V) inferInstance inferInstance lam
  rw [e1, e2, ← integral_const_mul, ← integral_sub i1 i2]
  calc ∫ x, (dens P (P + Q) x * f κ x - lam * (dens Q (P + Q) x * f η x)) ∂(P + Q)
      ≤ ∫ x, ∫ t, max (dens P (P + Q) x * dens U (U + V) t -
          lam * (dens Q (P + Q) x * dens V (U + V) t)) 0 ∂(U + V) ∂(P + Q) := by
        refine integral_mono (i1.sub i2) hi.integral_prod_left fun x => ?_
        have h1 := le_value (κ x) (η x) (dens P (P + Q) x) (lam * dens Q (P + Q) x)
          (Prod.mk x ⁻¹' S)
        have h2 := (h x).value_le (dens_nonneg P (P + Q) x)
          (mul_nonneg hl (dens_nonneg Q (P + Q) x))
        simp only [f, ← mul_assoc]
        refine (h1.trans h2).trans (le_of_eq ?_)
        unfold value
        simp only [mul_assoc]
    _ = ∫ t, ∫ x, max (dens P (P + Q) x * dens U (U + V) t -
          lam * (dens Q (P + Q) x * dens V (U + V) t)) 0 ∂(P + Q) ∂(U + V) :=
        integral_integral_swap hi
    _ = _ := by
        refine integral_congr_ae (.of_forall fun t => ?_)
        refine integral_congr_ae (.of_forall fun x => ?_)
        simp only
        congr 1
        ring

/-- The same formula is exact for independent products. -/
theorem value_prod (lam : ℝ) :
    ∫ t, value P Q (dens U (U + V) t) (lam * dens V (U + V) t) ∂(U + V) ≤
      hockey (P.prod U) (Q.prod V) lam := by
  have hi := compose_int (P := P) (Q := Q) (U := U) (V := V) inferInstance inferInstance lam
  let G := fun p : Ω × Ξ => dens P (P + Q) p.1 * dens U (U + V) p.2 -
    lam * (dens Q (P + Q) p.1 * dens V (U + V) p.2)
  have hG : Measurable G :=
    (((dens_measurable P _).comp measurable_fst).mul ((dens_measurable U _).comp measurable_snd)).sub
      ((((dens_measurable Q _).comp measurable_fst).mul
        ((dens_measurable V _).comp measurable_snd)).const_mul lam)
  have hS : MeasurableSet {p | 0 < G p} := measurableSet_lt measurable_const hG
  have real (A : Measure Ω) (B : Measure Ξ) [IsProbabilityMeasure A] [IsProbabilityMeasure B]
      (hA : A ≪ P + Q) (hB : B ≪ U + V) : (A.prod B).real {p | 0 < G p} =
      ∫ p in {p | 0 < G p}, dens A (P + Q) p.1 * dens B (U + V) p.2 ∂(P + Q).prod (U + V) := by
    have e : A.prod B = ((P + Q).prod (U + V)).withDensity
        fun p => A.rnDeriv (P + Q) p.1 * B.rnDeriv (U + V) p.2 := by
      rw [← prod_withDensity (Measure.measurable_rnDeriv _ _) (Measure.measurable_rnDeriv _ _),
        Measure.withDensity_rnDeriv_eq _ _ hA, Measure.withDensity_rnDeriv_eq _ _ hB]
    have hm : Measurable fun p : Ω × Ξ => A.rnDeriv (P + Q) p.1 * B.rnDeriv (U + V) p.2 :=
      ((Measure.measurable_rnDeriv _ _).comp measurable_fst).mul
        ((Measure.measurable_rnDeriv _ _).comp measurable_snd)
    have hfin : ∀ᵐ p ∂(P + Q).prod (U + V), A.rnDeriv (P + Q) p.1 * B.rnDeriv (U + V) p.2 < ∞ := by
      refine ae_lt_top hm ?_
      rw [← setLIntegral_univ, ← withDensity_apply _ .univ, ← e]
      exact measure_ne_top _ _
    rw [Measure.real]
    conv_lhs => rw [e, withDensity_apply _ hS]
    rw [← integral_toReal hm.aemeasurable (ae_restrict_of_ae hfin)]
    simp only [ENNReal.toReal_mul, dens]
  refine le_trans (le_of_eq ?_) (le_hockey _ _ lam hS)
  rw [real P U (left_ac P Q) (left_ac U V), real Q V (right_ac P Q) (right_ac U V),
    ← integral_const_mul, ← integral_sub
      ((dens_int P (P + Q)).mul_prod (dens_int U (U + V))).integrableOn
      (((dens_int Q (P + Q)).mul_prod (dens_int V (U + V))).const_mul lam).integrableOn,
    ← integral_indicator hS]
  calc _ = ∫ t, ∫ x, max (G (x, t)) 0 ∂(P + Q) ∂(U + V) := by
        refine integral_congr_ae (.of_forall fun t => ?_)
        refine integral_congr_ae (.of_forall fun x => ?_)
        simp only [G]
        congr 1
        ring
    _ = ∫ p, max (G p) 0 ∂(P + Q).prod (U + V) := (integral_prod_symm _ hi).symm
    _ = _ := by
        refine integral_congr_ae (.of_forall fun p => ?_)
        by_cases h : 0 < G p
        · rw [indicator_of_mem (by exact h)]; exact max_eq_left h.le
        · rw [indicator_of_notMem (by exact h)]; exact max_eq_right (le_of_not_gt h)

/-- **Adaptive composition of dominating pairs.** Hypotheses are needed at every history of the
second experiment. No absolute continuity or tightness is assumed. -/
theorem Dominated.compProd {U' V' : Measure Ξ'} [IsProbabilityMeasure U'] [IsProbabilityMeasure V']
    {κ η : Kernel Ω Ω'} [IsMarkovKernel κ] [IsMarkovKernel η] (h₁ : Dominated P Q U' V')
    (h₂ : ∀ x, Dominated (κ x) (η x) U V) :
    Dominated (P ⊗ₘ κ) (Q ⊗ₘ η) (U'.prod U) (V'.prod V) := by
  intro lam hl
  refine (compose_second h₂ hl).trans (le_trans ?_ (value_prod lam))
  have i (A B : Measure Ω) [IsProbabilityMeasure A] [IsProbabilityMeasure B] :
      Integrable (fun t => value A B (dens U (U + V) t) (lam * dens V (U + V) t)) (U + V) := by
    have hi := (compose_int (P := A) (Q := B) (U := U) (V := V)
      inferInstance inferInstance lam).integral_prod_right
    refine (integrable_congr (.of_forall fun t => ?_)).mp hi
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only
    congr 1
    ring
  have i' : Integrable (fun t => value U' V' (dens U (U + V) t) (lam * dens V (U + V) t))
      (U + V) := by
    have hi := (compose_int (P := U') (Q := V') (U := U) (V := V)
      inferInstance inferInstance lam).integral_prod_right
    refine (integrable_congr (.of_forall fun t => ?_)).mp hi
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only
    congr 1
    ring
  exact integral_mono (i P Q) i' fun t =>
    h₁.value_le (dens_nonneg _ _ _) (mul_nonneg hl (dens_nonneg _ _ _))

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure U]
  [IsProbabilityMeasure V] in
lemma Dominated.trans {U' V' : Measure Ξ'} (h₁ : Dominated P Q U V)
    (h₂ : Dominated U V U' V') : Dominated P Q U' V' := fun a ha => (h₁ a ha).trans (h₂ a ha)

end Compose

section Epochs
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]

/-- Equal hypotheses are dominated by every pair. -/
lemma Dominated.refl_left (P : Measure Ω) [IsProbabilityMeasure P] (U V : Measure Ξ)
    [IsProbabilityMeasure U] [IsProbabilityMeasure V] : Dominated P P U V := fun a _ => by
  refine hockey_le P P fun S _ => ?_
  have h0 : 0 ≤ P.real S := measureReal_nonneg
  have h1 : P.real S ≤ 1 := measureReal_le_one
  rcases le_total a 1 with h | h
  · exact le_trans (by nlinarith) (one_sub_le_hockey U V a)
  · exact le_trans (by nlinarith) (hockey_nonneg U V a)

lemma pi_snoc {k : ℕ} (U : ℕ → Measure Ξ) [∀ j, IsProbabilityMeasure (U j)] :
    ((Measure.pi fun j : Fin k => U j).prod (U k)).map
      (fun p => Fin.snoc (α := fun _ => Ξ) p.1 p.2) = Measure.pi fun j : Fin (k + 1) => U j := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply measurable_finSnoc (.univ_pi hs)]
  have : (fun p : (Fin k → Ξ) × Ξ => Fin.snoc (α := fun _ => Ξ) p.1 p.2) ⁻¹' univ.pi s =
      (univ.pi fun j : Fin k => s j.castSucc) ×ˢ s (Fin.last k) := by
    ext p
    simp only [mem_preimage, mem_univ_pi, mem_prod, Fin.forall_fin_succ', Fin.snoc_castSucc,
      Fin.snoc_last]
  rw [this, Measure.prod_prod, Measure.pi_pi, Fin.prod_univ_castSucc]
  rfl

lemma snoc_split_measurable {k : ℕ} :
    Measurable fun f : Fin (k + 1) → Ξ => ((fun j : Fin k => f j.castSucc), f (Fin.last k)) :=
  (measurable_pi_iff.mpr fun _ => measurable_pi_apply _).prodMk (measurable_pi_apply _)

lemma prod_dominated_pi {k : ℕ} (U V : ℕ → Measure Ξ) [∀ j, IsProbabilityMeasure (U j)]
    [∀ j, IsProbabilityMeasure (V j)] :
    Dominated ((Measure.pi fun j : Fin k => U j).prod (U k))
      ((Measure.pi fun j : Fin k => V j).prod (V k))
      (Measure.pi fun j : Fin (k + 1) => U j) (Measure.pi fun j : Fin (k + 1) => V j) := by
  intro a _
  have back (W : ℕ → Measure Ξ) [∀ j, IsProbabilityMeasure (W j)] :
      (Measure.pi fun j : Fin (k + 1) => W j).map
        (fun f => ((fun j : Fin k => f j.castSucc), f (Fin.last k))) =
      (Measure.pi fun j : Fin k => W j).prod (W k) := by
    rw [← pi_snoc W, Measure.map_map snoc_split_measurable measurable_finSnoc]
    have e : ((fun f : Fin (k + 1) → Ξ => ((fun j : Fin k => f j.castSucc), f (Fin.last k))) ∘
        fun p : (Fin k → Ξ) × Ξ => Fin.snoc (α := fun _ => Ξ) p.1 p.2) = id := by
      funext p; simp
    rw [e, Measure.map_id]
  rw [← back U, ← back V]
  exact hockey_map_le _ _ snoc_split_measurable a

/-- Composition of `E` adaptive rounds, each dominated at every history. -/
theorem Dominated.adaptive {α : Type} {κ : ∀ j : ℕ, α → Kernel (Fin j → Ω) Ω}
    [∀ j x, IsMarkovKernel (κ j x)] {U V : ℕ → Measure Ξ} [∀ j, IsProbabilityMeasure (U j)]
    [∀ j, IsProbabilityMeasure (V j)] {x y : α}
    (h : ∀ j w, Dominated (κ j x w) (κ j y w) (U j) (V j)) (k : ℕ) :
    Dominated (adaptivePi κ k x) (adaptivePi κ k y) (Measure.pi fun j : Fin k => U j)
      (Measure.pi fun j : Fin k => V j) := by
  induction k with
  | zero => simp only [adaptivePi]; exact .refl_left _ _ _
  | succ k ih =>
    intro a ha
    simp only [adaptivePi]
    exact (hockey_map_le _ _ measurable_finSnoc a).trans
      ((ih.compProd (h k) a ha).trans (prod_dominated_pi U V a ha))

/-! ### Chord masses -/

/-- A finite dominating pair read off a piecewise linear call envelope. Null mass `q i` sits at
likelihood ratio `node i`, the missing null mass at ratio zero, and alternative mass `top` at
infinity. Both laws have mass one. -/
structure Chord (N : ℕ) where
  node : Fin N → ℝ
  q : Fin N → ℝ
  top : ℝ
  node_nonneg : ∀ i, 0 ≤ node i
  q_nonneg : ∀ i, 0 ≤ q i
  top_nonneg : 0 ≤ top
  null_mass : ∑ i, q i ≤ 1
  alt_mass : top + ∑ i, node i * q i = 1

namespace Chord
variable {N : ℕ} (c : Chord N)

/-- The call envelope: the chord interpolant with constant upper tail `top`. -/
def curve (a : ℝ) : ℝ := c.top + ∑ i, c.q i * max (c.node i - a) 0

/-- Atoms: `inl i` at a node, `inr false` at ratio zero, `inr true` at infinity. -/
abbrev Atom (N : ℕ) := Fin N ⊕ Bool
instance : MeasurableSingletonClass (Atom N) := ⟨fun s => by
  rcases s with i | b
  · rw [← image_singleton]; exact measurableSet_inl_image.mpr (measurableSet_singleton i)
  · rw [← image_singleton]; exact measurableSet_inr_image.mpr (measurableSet_singleton b)⟩

def altW : Atom N → ℝ := Sum.elim (fun i => c.node i * c.q i) fun b => if b then c.top else 0
def nullW : Atom N → ℝ := Sum.elim c.q fun b => if b then 0 else 1 - ∑ i, c.q i

@[simp] lemma altW_inl (i : Fin N) : c.altW (.inl i) = c.node i * c.q i := rfl
@[simp] lemma altW_top : c.altW (.inr true) = c.top := rfl
@[simp] lemma altW_zero : c.altW (.inr false) = 0 := rfl
@[simp] lemma nullW_inl (i : Fin N) : c.nullW (.inl i) = c.q i := rfl
@[simp] lemma nullW_top : c.nullW (.inr true) = 0 := rfl
@[simp] lemma nullW_zero : c.nullW (.inr false) = 1 - ∑ i, c.q i := rfl

lemma altW_nonneg (s : Atom N) : 0 ≤ c.altW s := by
  rcases s with i | _ | _
  · exact mul_nonneg (c.node_nonneg i) (c.q_nonneg i)
  · exact le_rfl
  · exact c.top_nonneg

lemma nullW_nonneg (s : Atom N) : 0 ≤ c.nullW s := by
  rcases s with i | _ | _
  · exact c.q_nonneg i
  · exact sub_nonneg.mpr c.null_mass
  · exact le_rfl

/-- Finite atomic law with given weights. -/
def law (w : Atom N → ℝ) : Measure (Atom N) := ∑ s, ENNReal.ofReal (w s) • Measure.dirac s

lemma law_apply {w : Atom N → ℝ} (s : Atom N) : law w {s} = ENNReal.ofReal (w s) := by
  classical
  have e : law w {s} = ∑ t, ENNReal.ofReal (w t) * Measure.dirac t {s} := by simp [law]
  rw [e, Finset.sum_eq_single s]
  · simp
  · intro b _ hb; simp [hb]
  · simp

lemma law_prob {w : Atom N → ℝ} (hw : ∀ s, 0 ≤ w s) (h1 : ∑ s, w s = 1) :
    IsProbabilityMeasure (law w) := ⟨by
  have e : law w univ = ∑ t, ENNReal.ofReal (w t) := by simp [law]
  rw [e, ← ENNReal.ofReal_sum_of_nonneg fun s _ => hw s, h1, ENNReal.ofReal_one]⟩

instance alt_prob : IsProbabilityMeasure (law c.altW) := law_prob c.altW_nonneg (by
  simp only [altW, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_bool]
  simpa [add_comm] using c.alt_mass)

instance null_prob : IsProbabilityMeasure (law c.nullW) := law_prob c.nullW_nonneg (by
  simp [nullW, Fintype.sum_sum_type])

lemma law_real {w : Atom N → ℝ} (hw : ∀ s, 0 ≤ w s) (s : Atom N) : (law w).real {s} = w s := by
  rw [Measure.real, law_apply, ENNReal.toReal_ofReal (hw s)]

/-- The atoms reproduce the envelope exactly at every nonnegative threshold. -/
theorem hockey_eq {a : ℝ} (ha : 0 ≤ a) : hockey (law c.altW) (law c.nullW) a = c.curve a := by
  rw [hockey_finite]
  simp only [law_real c.altW_nonneg, law_real c.nullW_nonneg, Fintype.sum_sum_type,
    Fintype.sum_bool, altW_inl, altW_top, altW_zero, nullW_inl, nullW_top, nullW_zero]
  have e : max (0 - a * (1 - ∑ i, c.q i)) 0 = 0 := max_eq_right (by
    nlinarith [mul_nonneg ha (sub_nonneg.mpr c.null_mass)])
  rw [e, mul_zero, sub_zero, max_eq_left c.top_nonneg, add_zero, curve, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_max_of_nonneg _ _ (c.q_nonneg i), mul_zero]
  congr 1
  ring

lemma curve_zero : c.curve 0 = 1 := by
  rw [curve, ← c.alt_mass]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sub_zero, max_eq_left (c.node_nonneg i), mul_comm]

/-- **Chord domination.** An upper bound at the nodes bounds the whole convex decreasing
hockey-stick curve by the chord envelope, hence by the finite pair. -/
theorem dominates {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : ∀ i, hockey P Q (c.node i) ≤ c.curve (c.node i)) :
    Dominated P Q (law c.altW) (law c.nullW) := by
  classical
  intro a ha
  rw [c.hockey_eq ha]
  -- nodes to the left, together with the origin
  let L : Finset ℝ := insert 0 ((Finset.univ.image c.node).filter fun t => t ≤ a)
  have hL : L.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  obtain ⟨u, hu, hmax⟩ := L.exists_max_image id hL
  have uprop : u ≤ a ∧ hockey P Q u ≤ c.curve u := by
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact ⟨ha, by rw [hockey_zero, curve_zero]⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hu
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
      exact ⟨h2, h i⟩
  have left (i : Fin N) (hi : c.node i ≤ a) : c.node i ≤ u :=
    hmax _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hi⟩))
  let R : Finset ℝ := (Finset.univ.image c.node).filter fun t => a < t
  by_cases hR : R.Nonempty
  · obtain ⟨v, hv, hmin⟩ := R.exists_min_image id hR
    obtain ⟨h1, hav⟩ := Finset.mem_filter.mp hv
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h1
    have right (i : Fin N) (hi : a < c.node i) : c.node j ≤ c.node i :=
      hmin _ (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hi⟩)
    have huv : 0 < c.node j - u := by linarith [uprop.1]
    let s := (c.node j - a) / (c.node j - u)
    let t := (a - u) / (c.node j - u)
    have hs : 0 ≤ s := div_nonneg (by linarith) huv.le
    have ht : 0 ≤ t := div_nonneg (by linarith [uprop.1]) huv.le
    have hst : s + t = 1 := by unfold s t; field_simp; ring
    have hc : s * u + t * c.node j = a := by unfold s t; field_simp; ring
    have conv := (hockey_convexOn P Q).2 (mem_univ u) (mem_univ (c.node j)) hs ht hst
    simp only [smul_eq_mul, hc] at conv
    have aff : s * c.curve u + t * c.curve (c.node j) = c.curve a := by
      unfold curve
      have e (i : Fin N) : s * max (c.node i - u) 0 + t * max (c.node i - c.node j) 0 =
          max (c.node i - a) 0 := by
        rcases le_or_gt (c.node i) a with hi | hi
        · have h1 := left i hi
          rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
          ring
        · have h1 := right i hi
          rw [max_eq_left (by linarith [uprop.1]), max_eq_left (by linarith),
            max_eq_left (by linarith)]
          linear_combination (c.node i) * hst - hc
      calc _ = (s + t) * c.top + ∑ i, c.q i * (s * max (c.node i - u) 0 +
            t * max (c.node i - c.node j) 0) := by
            simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
            have r1 (i : Fin N) : s * (c.q i * max (c.node i - u) 0) =
              c.q i * (s * max (c.node i - u) 0) := by ring
            have r2 (i : Fin N) : t * (c.q i * max (c.node i - c.node j) 0) =
              c.q i * (t * max (c.node i - c.node j) 0) := by ring
            simp only [r1, r2]
            ring
        _ = _ := by simp only [e, hst, one_mul]
    rw [← aff]
    exact conv.trans (add_le_add (mul_le_mul_of_nonneg_left uprop.2 hs)
      (mul_le_mul_of_nonneg_left (h j) ht))
  · have all (i : Fin N) : c.node i ≤ a := by
      by_contra! hi
      exact hR ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), hi⟩⟩
    have e1 : c.curve u = c.curve a := by
      unfold curve
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [max_eq_right (by linarith [left i (all i)]), max_eq_right (by linarith [all i])]
    exact (hockey_antitone P Q uprop.1).trans (uprop.2.trans e1.le)

/-- The exact composed tail of `E` copies of the atomic pair. -/
def tail (E : ℕ) (a : ℝ) : ℝ :=
  ∑ s : Fin E → Atom N, max (∏ j, c.altW (s j) - a * ∏ j, c.nullW (s j)) 0

lemma tail_eq (E : ℕ) (a : ℝ) : hockey (Measure.pi fun _ : Fin E => law c.altW)
    (Measure.pi fun _ : Fin E => law c.nullW) a = c.tail E a := by
  rw [hockey_finite]
  refine Finset.sum_congr rfl fun s _ => ?_
  have e {w : Atom N → ℝ} (hw : ∀ s, 0 ≤ w s) [IsProbabilityMeasure (law w)] :
      (Measure.pi fun _ : Fin E => law w).real {s} = ∏ j, w (s j) := by
    rw [Measure.real, Measure.pi_singleton, ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun j _ => law_real hw (s j)
  rw [e c.altW_nonneg, e c.nullW_nonneg]

lemma tail_nonneg (E : ℕ) (a : ℝ) : 0 ≤ c.tail E a := Finset.sum_nonneg fun _ _ => le_max_right _ _

/-- The finite certificate used numerically: infinite mass costs at most `E · top`, and the
remaining strings are convolved over the nodes only. -/
theorem tail_le (E : ℕ) {a : ℝ} (ha : 0 ≤ a) : c.tail E a ≤
    E * c.top + ∑ s : Fin E → Fin N,
      max (∏ j, c.node (s j) * c.q (s j) - a * ∏ j, c.q (s j)) 0 := by
  suffices h : ∀ α a : ℝ, 0 ≤ α → 0 ≤ a →
      ∑ s : Fin E → Atom N, max (α * ∏ j, c.altW (s j) - a * ∏ j, c.nullW (s j)) 0 ≤
      α * (E * c.top) + ∑ s : Fin E → Fin N,
        max (α * ∏ j, c.node (s j) * c.q (s j) - a * ∏ j, c.q (s j)) 0 by
    simpa [tail] using h 1 a zero_le_one ha
  clear ha a
  induction E with
  | zero => intro α a _ _; simp
  | succ E ih =>
    intro α a hα ha
    have split {ι : Type} [Fintype ι] (w v : ι → ℝ) : ∑ s : Fin (E + 1) → ι,
        max (α * ∏ j, w (s j) - a * ∏ j, v (s j)) 0 =
        ∑ t, ∑ s : Fin E → ι,
          max (α * w t * ∏ j, w (s j) - a * v t * ∏ j, v (s j)) 0 := by
      rw [← (Fin.consEquiv fun _ => ι).sum_comp, Fintype.sum_prod_type]
      simp [Fin.consEquiv, Fin.prod_univ_succ, mul_assoc]
    rw [split, split fun i => c.node i * c.q i, Fintype.sum_sum_type, Fintype.sum_bool]
    have h1 : ∑ i : Fin N, ∑ s : Fin E → Atom N, max (α * c.altW (.inl i) * ∏ j, c.altW (s j) -
        a * c.nullW (.inl i) * ∏ j, c.nullW (s j)) 0 ≤
        ∑ i : Fin N, (α * (c.node i * c.q i) * (E * c.top) + ∑ s : Fin E → Fin N,
          max (α * (c.node i * c.q i) * ∏ j, c.node (s j) * c.q (s j) -
            a * c.q i * ∏ j, c.q (s j)) 0) :=
      Finset.sum_le_sum fun i _ => ih _ _
        (mul_nonneg hα (mul_nonneg (c.node_nonneg i) (c.q_nonneg i)))
        (mul_nonneg ha (c.q_nonneg i))
    have h2 : ∑ s : Fin E → Atom N, max (α * c.altW (.inr true) * ∏ j, c.altW (s j) -
        a * c.nullW (.inr true) * ∏ j, c.nullW (s j)) 0 = α * c.top := by
      have h : c.tail E 0 = 1 := by rw [← tail_eq, hockey_zero]
      have e (s : Fin E → Atom N) : max (α * c.altW (.inr true) * ∏ j, c.altW (s j) -
          a * c.nullW (.inr true) * ∏ j, c.nullW (s j)) 0 =
          α * c.top * max (∏ j, c.altW (s j) - 0 * ∏ j, c.nullW (s j)) 0 := by
        have hp : 0 ≤ ∏ j, c.altW (s j) := Finset.prod_nonneg fun j _ => c.altW_nonneg _
        have : 0 ≤ α * c.top * ∏ j, c.altW (s j) :=
          mul_nonneg (mul_nonneg hα c.top_nonneg) hp
        rw [altW_top, nullW_top, mul_zero, zero_mul, sub_zero, sub_zero,
          max_eq_left this, max_eq_left hp]
      simp_rw [e]
      rw [← Finset.mul_sum]
      change α * c.top * c.tail E 0 = _
      rw [h, mul_one]
    have h3 : ∑ s : Fin E → Atom N, max (α * c.altW (.inr false) * ∏ j, c.altW (s j) -
        a * c.nullW (.inr false) * ∏ j, c.nullW (s j)) 0 = 0 := by
      refine Finset.sum_eq_zero fun s _ => max_eq_right ?_
      have hp : 0 ≤ ∏ j, c.nullW (s j) := Finset.prod_nonneg fun j _ => c.nullW_nonneg _
      have := mul_nonneg (mul_nonneg ha (c.nullW_nonneg (.inr false))) hp
      rw [altW_zero, mul_zero, zero_mul]
      linarith
    rw [h2, h3]
    refine (add_le_add_left h1 _).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    have hm : ∑ i, c.node i * c.q i ≤ 1 := by linarith [c.alt_mass, c.top_nonneg]
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hα)
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) E) c.top_nonneg)
    push_cast
    linarith

end Chord
end Epochs

/-! ## 8. The composed multi-epoch release -/

lemma loosen {X Ω : Type} [MeasurableSpace Ω] {M : X → Measure Ω} {Adj : X → X → Prop}
    {ε δ δ' : ℝ} (h : ProbApproxDP M Adj ε δ) (hd : δ ≤ δ') : ProbApproxDP M Adj ε δ' :=
  have := h.1
  (probApproxDP_iff_hockey h.1 h.2.1 (h.2.2.1.trans hd)).mpr fun x y hxy =>
    ((probApproxDP_iff_hockey h.1 h.2.1 h.2.2.1).mp h x y hxy).trans hd

section Program
variable {T d n : ℕ} {X Slot H : Type} [Fintype Slot] [DecidableEq Slot] [MeasurableSpace H]
  {l : Fin T → ℝ}

/-- An analyst for many epochs. At the start of epoch `e` the causal queries of that epoch are
chosen from everything published so far. -/
structure Program (H : Type) [MeasurableSpace H] (T d : ℕ) (X : Type) (l : Fin T → ℝ) where
  ask : ∀ e : ℕ, (Fin e → H) → Query T d X l
  joint : ∀ e j x, Measurable fun p : (Fin e → H) × (Fin (j.1 * d) → ℝ) => (ask e p.1).g j x p.2

/-- A measurable family of measures mixes measurably. -/
lemma avg_measurable {ι W Ω : Type} [Fintype ι] [MeasurableSpace W] [MeasurableSpace Ω]
    {μ : W → ι → Measure Ω} (h : ∀ i, Measurable fun w => μ w i) :
    Measurable fun w => avg (μ w) := by
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  simp_rw [avg_apply]
  exact (Finset.measurable_sum _ fun i _ => (Measure.measurable_coe hS).comp (h i)).const_mul _

omit [DecidableEq Slot] in
lemma release_measurable {W : Type} [MeasurableSpace W] (F : Matrix (Fin T) (Fin T) ℝ)
    (Q : W → Query T d X l) (τ : Slot → Fin T) (z : Slot → X)
    (hQ : ∀ j x, Measurable fun p : W × (Fin (j.1 * d) → ℝ) => (Q p.1).g j x p.2) :
    Measurable fun w => release F (Q w) τ z := by
  refine law_measurable (fun w => mean F (Q w) τ) z fun k => ?_
  unfold mean
  refine Finset.measurable_sum _ fun u _ => measurable_const.mul ?_
  exact (measurable_pi_apply _).comp ((hQ (τ u) (z u)).comp
    (measurable_fst.prodMk ((clip_measurable _ _).comp measurable_snd)))

/-- Epoch `e` with a fresh hidden order, as a kernel from the published history. -/
def hiddenK (F : ℕ → Matrix (Fin T) (Fin T) ℝ) (A : Program (Fin (T * d) → ℝ) T d X l)
    (τ : Slot → Fin T) (e : ℕ) (x : Fin n → X) :
    Kernel (Fin e → Fin (T * d) → ℝ) (Fin (T * d) → ℝ) :=
  ⟨fun w => hidden (F e) (A.ask e w) τ x,
    avg_measurable fun ω => release_measurable (F e) (A.ask e) τ (x ∘ ω.symm) (A.joint e)⟩

instance (F : ℕ → Matrix (Fin T) (Fin T) ℝ) (A : Program (Fin (T * d) → ℝ) T d X l)
    (τ : Slot → Fin T) (e : ℕ) (x : Fin n → X) [Nonempty (Fin n ≃ Slot)] :
    IsMarkovKernel (hiddenK F A τ e x) := ⟨fun _ => hidden_prob x⟩

/-- The `E`-epoch mechanism. Each epoch draws an independent hidden order, the precision resets,
and the analyst adapts to all earlier transcripts. -/
def epochs (F : ℕ → Matrix (Fin T) (Fin T) ℝ) (A : Program (Fin (T * d) → ℝ) T d X l)
    (τ : Slot → Fin T) [Nonempty (Fin n ≃ Slot)] (E : ℕ) (x : Fin n → X) :
    Measure (Fin E → Fin (T * d) → ℝ) := adaptivePi (hiddenK F A τ) E x

end Program

section HalfEpochs
variable {k B d n : ℕ} {X : Type} {l : Fin (2 * k) → ℝ} [DecidableEq X]
  [Nonempty (Fin n ≃ Fin (2 * k) × Fin B)] [Nonempty (Fin (2 * k) × Fin B)]

/-- One epoch as a bundled `ProbApproxDP` certificate. -/
theorem one_epoch_dp {b : ℕ} (hbk : b ≤ k) {F : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ}
    (hF : Banded b F) (Q : Query (2 * k) d X l) {μ : ℝ} (hμ : 0 ≤ μ)
    (hs : ∀ j, (Fᵀ * F) j j * l j ^ 2 ≤ μ ^ 2) {ε : ℝ} (hε : 0 ≤ ε) :
    ProbApproxDP (hidden (n := n) F Q (batch (2 * k) B)) HammingAdj ε
      (fairBound (exp ε) μ μ) :=
  (probApproxDP_iff_hockey (fun _ => hidden_prob _) hε (fairBound_nonneg _ _ _)).mpr
    fun _ _ h => half_shuffle hbk hF hμ hs (exp_pos ε) h

/-- **Theorem 2 composed over epochs.** Any chord whose nodes lie above the fair two-slot curve
dominates every epoch at every history. The `E`-epoch adaptive release is therefore
`(ε, c.tail E e^ε)`-DP, where `c.tail E` is the finite `E`-fold convolution of the chord masses. -/
theorem multi_epoch_dp {b N : ℕ} (hbk : b ≤ k) {F : ℕ → Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ}
    (hF : ∀ e, Banded b (F e)) (A : Program (Fin (2 * k * d) → ℝ) (2 * k) d X l) {μ : ℝ}
    (hμ : 0 ≤ μ) (hs : ∀ e j, ((F e)ᵀ * F e) j j * l j ^ 2 ≤ μ ^ 2) (c : Chord N)
    (hc : ∀ i, 0 < c.node i → fairBound (c.node i) μ μ ≤ c.curve (c.node i))
    (E : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    ProbApproxDP (epochs (n := n) F A (batch (2 * k) B) E) HammingAdj ε (c.tail E (exp ε)) := by
  refine (probApproxDP_iff_hockey (fun _ => by unfold epochs; infer_instance) hε
    (c.tail_nonneg _ _)).mpr fun x y h => ?_
  rw [← c.tail_eq]
  refine Dominated.adaptive (U := fun _ => Chord.law c.altW) (V := fun _ => Chord.law c.nullW)
    (fun e w => c.dominates fun i => ?_) E (exp ε) (exp_pos ε).le
  change hockey (hidden (F e) (A.ask e w) _ x) (hidden (F e) (A.ask e w) _ y) _ ≤ _
  rcases (c.node_nonneg i).eq_or_lt with h0 | h0
  · rw [← h0, hockey_zero, c.curve_zero]
  · exact (half_shuffle hbk (hF e) hμ (hs e) h0 h).trans (hc i h0)

/-- The same guarantee with the finite certificate evaluated in practice. -/
theorem multi_epoch_dp_nodes {b N : ℕ} (hbk : b ≤ k)
    {F : ℕ → Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ}
    (hF : ∀ e, Banded b (F e)) (A : Program (Fin (2 * k * d) → ℝ) (2 * k) d X l) {μ : ℝ}
    (hμ : 0 ≤ μ) (hs : ∀ e j, ((F e)ᵀ * F e) j j * l j ^ 2 ≤ μ ^ 2) (c : Chord N)
    (hc : ∀ i, 0 < c.node i → fairBound (c.node i) μ μ ≤ c.curve (c.node i))
    (E : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    ProbApproxDP (epochs (n := n) F A (batch (2 * k) B) E) HammingAdj ε
      (E * c.top + ∑ s : Fin E → Fin N,
        max (∏ j, c.node (s j) * c.q (s j) - exp ε * ∏ j, c.q (s j)) 0) :=
  loosen (multi_epoch_dp hbk hF A hμ hs c hc E hε) (c.tail_le E (exp_pos ε).le)

end HalfEpochs

/-- The chord with a single node. -/
def Chord.single (a t : ℝ) (ha : 1 ≤ a) (h0 : 0 ≤ t) (h1 : t ≤ 1) : Chord 1 where
  node _ := a
  q _ := (1 - t) / a
  top := t
  node_nonneg _ := by linarith
  q_nonneg _ := div_nonneg (by linarith) (by linarith)
  top_nonneg := h0
  null_mass := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul]
    exact (div_le_one (by linarith)).mpr (by linarith)
  alt_mass := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul,
      mul_div_cancel₀ _ (by linarith : a ≠ 0)]
    ring

lemma fairBound_le_one {lam : ℝ} (hl : 0 < lam) {μ₁ μ₂ : ℝ} (h1 : 0 < μ₁) (h2 : 0 < μ₂) :
    fairBound lam μ₁ μ₂ ≤ 1 := by
  have h := fairBound_lt hl h1 h2
  have a1 := prof_eq_hockey μ₁ lam
  have a2 := prof_eq_hockey μ₂ lam
  have := hockey_le_one (gaussianReal μ₁ 1) (gaussianReal 0 1) hl.le
  have := hockey_le_one (gaussianReal μ₂ 1) (gaussianReal 0 1) hl.le
  linarith

/-- An explicit closed-form instance: one node at `e^{ε/E}`. The infinite mass is charged `E`
times and the finite part is exactly `ε`. -/
theorem multi_epoch_dp_split {k B d n : ℕ} {X : Type} {l : Fin (2 * k) → ℝ} [DecidableEq X]
    [Nonempty (Fin n ≃ Fin (2 * k) × Fin B)] [Nonempty (Fin (2 * k) × Fin B)]
    {b : ℕ} (hbk : b ≤ k) {F : ℕ → Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ}
    (hF : ∀ e, Banded b (F e)) (A : Program (Fin (2 * k * d) → ℝ) (2 * k) d X l) {μ : ℝ}
    (hμ : 0 < μ) (hs : ∀ e j, ((F e)ᵀ * F e) j j * l j ^ 2 ≤ μ ^ 2)
    {E : ℕ} (hE : 0 < E) {ε : ℝ} (hε : 0 ≤ ε) :
    ProbApproxDP (epochs (n := n) F A (batch (2 * k) B) E) HammingAdj ε
      (E * fairBound (exp (ε / E)) μ μ) := by
  have hE' : (0 : ℝ) < E := by exact_mod_cast hE
  have ha : 1 ≤ exp (ε / E) := one_le_exp (by positivity)
  let c := Chord.single (exp (ε / E)) (fairBound (exp (ε / E)) μ μ) ha (fairBound_nonneg _ _ _)
    (fairBound_le_one (exp_pos _) hμ hμ)
  refine loosen (multi_epoch_dp_nodes hbk hF A hμ.le hs c (fun i _ => ?_) E hε) (le_of_eq ?_)
  · change fairBound (exp (ε / E)) μ μ ≤
      fairBound (exp (ε / E)) μ μ + ∑ _, _ * max (exp (ε / E) - exp (ε / E)) 0
    simp
  · refine (congrArg (_ + ·) (Finset.sum_eq_zero fun s _ => ?_)).trans (add_zero _)
    refine max_eq_right (le_of_eq ?_)
    change ∏ _j : Fin E, exp (ε / E) * ((1 - fairBound (exp (ε / E)) μ μ) / exp (ε / E)) -
      exp ε * ∏ _j : Fin E, ((1 - fairBound (exp (ε / E)) μ μ) / exp (ε / E)) = 0
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← exp_natCast_mul, mul_div_cancel₀ _ hE'.ne', sub_self]

/-! ## 9. Exact divergences when the shift energy is constant -/

section Exact
variable {α : Type}

lemma martingale_measurable {K : ℕ} {q : Drift K α} (hq : ∀ k z, Measurable (q k z)) (x y : α) :
    Measurable (Paper17.adaptiveMartingale 1 K q x y) := by
  unfold Paper17.adaptiveMartingale
  refine Finset.measurable_sum _ fun k _ => ?_
  exact (((hq k x).comp (Paper17.measurable_prefixHist k)).sub
    ((hq k y).comp (Paper17.measurable_prefixHist k))).div_const 1 |>.mul
    (((measurable_pi_apply k).sub ((hq k y).comp (Paper17.measurable_prefixHist k))).div_const 1)

/-- With constant energy the log-likelihood martingale is exactly normal, for every adaptive
choice of means. -/
theorem martingale_law {K : ℕ} {q : Drift K α} (hq : ∀ k z, Measurable (q k z)) {x y : α} {s : ℝ}
    (hV : ∀ h, Paper17.adaptiveQuadVar 1 K q x y h = s ^ 2) :
    (law K q y).map (Paper17.adaptiveMartingale 1 K q x y) = γ.map fun z => s * z := by
  have hy := law_prob hq y
  have hm := martingale_measurable hq x y
  have : IsProbabilityMeasure ((law K q y).map (Paper17.adaptiveMartingale 1 K q x y)) :=
    Paper17.isProb_map hm
  have hs : Measurable fun z : ℝ => s * z := by fun_prop
  have : IsProbabilityMeasure (γ.map fun z => s * z) := Paper17.isProb_map hs
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [gaussianReal_map_const_mul, charFun_gaussianReal, charFun_apply_real,
    integral_map hm.aemeasurable (by fun_prop)]
  have h := Paper17.adaptiveGaussKernel_complex_martingale one_pos K q hq x y
    (fun h => (hV h).le) t
  simp_rw [hV, Complex.exp_add] at h
  rw [integral_mul_const] at h
  have e : ∫ z, Complex.exp (t * (Paper17.adaptiveMartingale 1 K q x y z : ℂ) * Complex.I)
      ∂law K q y = ∫ z, Complex.exp (Complex.I * t * (Paper17.adaptiveMartingale 1 K q x y z : ℂ))
      ∂law K q y := integral_congr_ae (ae_of_all _ fun z => by
    change Complex.exp _ = Complex.exp _
    congr 1; ring)
  rw [e, eq_div_of_mul_eq (Complex.exp_ne_zero _) h, one_div, ← Complex.exp_neg]
  congr 1
  push_cast
  ring

/-- **Exact scalar reduction.** Constant shift energy `s²` gives exactly the hockey-stick curve
of `N(s,1)` against `N(0,1)`. -/
theorem law_exact {K : ℕ} {q : Drift K α} (hq : ∀ k z, Measurable (q k z)) {x y : α} {s : ℝ}
    (hV : ∀ h, Paper17.adaptiveQuadVar 1 K q x y h = s ^ 2) (κ : ℝ) :
    hockey (law K q x) (law K q y) κ = prof s κ := by
  have hx := law_prob hq x
  have hy := law_prob hq y
  have hm := martingale_measurable hq x y
  rw [hockey_eq_gap _ _ (law_ac hq x y), ExactContinualCountingConstants.gap]
  have hd := Paper17.adaptiveGaussKernel_eq_withDensity one_pos K q hq x y
  have hr : (fun h => ((law K q x).rnDeriv (law K q y) h).toReal) =ᵐ[law K q y]
      fun h => exp (Paper17.adaptiveMartingale 1 K q x y h - s ^ 2 / 2) := by
    have hf : Measurable fun h => ENNReal.ofReal
        (exp (Paper17.adaptiveMartingale 1 K q x y h - s ^ 2 / 2)) := by fun_prop
    have : law K q x = (law K q y).withDensity fun h => ENNReal.ofReal
        (exp (Paper17.adaptiveMartingale 1 K q x y h - s ^ 2 / 2)) := by
      rw [law, hd]; simp_rw [hV]
    filter_upwards [Measure.rnDeriv_withDensity (law K q y) hf] with h hh
    rw [this, hh, ENNReal.toReal_ofReal (exp_pos _).le]
  calc _ = ∫ h, max (exp (Paper17.adaptiveMartingale 1 K q x y h - s ^ 2 / 2) - κ) 0
        ∂law K q y := integral_congr_ae (by filter_upwards [hr] with h hh; rw [hh])
    _ = ∫ m, max (exp (m - s ^ 2 / 2) - κ) 0 ∂(law K q y).map
        (Paper17.adaptiveMartingale 1 K q x y) :=
        (integral_map hm.aemeasurable (by fun_prop : Measurable fun m : ℝ =>
          max (exp (m - s ^ 2 / 2) - κ) 0).aestronglyMeasurable).symm
    _ = _ := by
        rw [martingale_law hq hV, integral_map (by fun_prop) (by fun_prop : Measurable fun m : ℝ =>
          max (exp (m - s ^ 2 / 2) - κ) 0).aestronglyMeasurable]
        rfl

end Exact

/-! ## 10. Critical shifts

`crit a q` is the paper's `z(a,q)`, the squared shift with `g_a(z) = q`. -/

section Critical
open Paper03 (stdNormalCDF)

lemma gauss_tail (u z : ℝ) : (gaussianReal u 1).real (Ioi z) = stdNormalCDF (u - z) := by
  have hh : (gaussianReal u 1).real (Iic z) + (gaussianReal u 1).real (Ioi z) = 1 := by
    rw [← measureReal_union (Set.disjoint_left.mpr fun _ h1 h2 =>
      not_lt.mpr (Set.mem_Iic.mp h1) (Set.mem_Ioi.mp h2)) measurableSet_Ioi,
      Iic_union_Ioi, probReal_univ]
  rw [Paper03.gaussianReal_Iic_eq_stdNormalCDF] at hh
  rw [← neg_sub z, Paper03.stdNormalCDF_neg]
  linarith

/-- Every half line is a test. -/
lemma prof_lower (μ κ z : ℝ) : stdNormalCDF (μ - z) - κ * stdNormalCDF (-z) ≤ prof μ κ := by
  have h := le_hockey (gaussianReal μ 1) γ κ (S := Ioi z) measurableSet_Ioi
  rwa [gauss_tail, gauss_tail, zero_sub, prof_eq_hockey] at h

lemma prof_antitone (μ : ℝ) {a b : ℝ} (h : a ≤ b) : prof μ b ≤ prof μ a := by
  rw [← prof_eq_hockey, ← prof_eq_hockey]
  exact hockey_antitone _ _ h

/-- The Gaussian profile is strictly increasing in the shift. -/
theorem prof_strict (ε : ℝ) : StrictMonoOn (fun μ => prof μ (exp ε)) (Ioi 0) := by
  intro x hx y hy hxy
  refine lt_of_lt_of_le ?_ (prof_lower y (exp ε) (x / 2 + ε / x))
  simp only [prof_closed hx, analyticDelta]
  rw [show -x / 2 - ε / x = -(x / 2 + ε / x) by ring]
  exact sub_lt_sub_right (Paper03.stdNormalCDF_strictMono
    (show x / 2 - ε / x < y - (x / 2 + ε / x) by linarith)) _

lemma prof_cont (ε : ℝ) : ContinuousOn (fun μ => prof μ (exp ε)) (Ioi 0) := by
  have h : ContinuousOn (fun μ => analyticDelta μ ε) (Ioi 0) := by
    unfold analyticDelta
    have c1 : ContinuousOn (fun μ : ℝ => μ / 2 - ε / μ) (Ioi 0) :=
      (continuousOn_id.div_const 2).sub (continuousOn_const.div continuousOn_id fun x hx => hx.ne')
    have c2 : ContinuousOn (fun μ : ℝ => -μ / 2 - ε / μ) (Ioi 0) :=
      (continuousOn_id.neg.div_const 2).sub
        (continuousOn_const.div continuousOn_id fun x hx => hx.ne')
    exact (Paper03.stdNormalCDF_continuous.comp_continuousOn c1).sub
      (continuousOn_const.mul (Paper03.stdNormalCDF_continuous.comp_continuousOn c2))
  exact h.congr fun μ hμ => prof_closed hμ ε

lemma cdf_zero : stdNormalCDF 0 = 1 / 2 := by
  have h := Paper03.stdNormalCDF_neg 0
  rw [neg_zero] at h
  linarith

/-- `z(a,q)` exists and is unique. -/
theorem crit_exists {ε q : ℝ} (hε : 0 ≤ ε) (h0 : 0 < q) (h1 : q < 1) :
    ∃! z : ℝ, 0 < z ∧ prof (√z) (exp ε) = q := by
  -- a small shift
  obtain ⟨u, hu, hu'⟩ : ∃ u : ℝ, 0 < u ∧ prof u (exp ε) ≤ q := by
    have hc : Filter.Tendsto (fun μ : ℝ => stdNormalCDF (μ / 2) - stdNormalCDF (-(μ / 2)))
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      have : Continuous fun μ : ℝ => stdNormalCDF (μ / 2) - stdNormalCDF (-(μ / 2)) :=
        (Paper03.stdNormalCDF_continuous.comp (by fun_prop)).sub
          (Paper03.stdNormalCDF_continuous.comp (by fun_prop))
      have h := this.tendsto 0
      simp only [zero_div, neg_zero, sub_self] at h
      exact h.mono_left nhdsWithin_le_nhds
    obtain ⟨u, h, hu⟩ := ((hc.eventually (ge_mem_nhds h0)).and self_mem_nhdsWithin).exists
    refine ⟨u, hu, (prof_antitone u (one_le_exp hε)).trans ?_⟩
    rw [← exp_zero, prof_closed hu, analyticDelta]
    simpa [neg_div] using h
  -- a large shift
  obtain ⟨v, hv, hv'⟩ : ∃ v : ℝ, u < v ∧ q ≤ prof v (exp ε) := by
    have a : Filter.Tendsto (fun μ : ℝ => μ / 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_id.atTop_div_const two_pos
    have hc : Filter.Tendsto (fun μ : ℝ => stdNormalCDF (μ / 2) -
        exp ε * stdNormalCDF (-(μ / 2))) Filter.atTop (nhds (1 - exp ε * 0)) :=
      (Paper03.stdNormalCDF_tendsto_atTop.comp a).sub
        ((Paper03.stdNormalCDF_tendsto_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp a)).const_mul _)
    rw [mul_zero, sub_zero] at hc
    obtain ⟨v, h, hv⟩ := ((hc.eventually (le_mem_nhds h1)).and (Filter.eventually_gt_atTop u)).exists
    refine ⟨v, hv, h.trans (le_trans (le_of_eq ?_) (prof_lower v (exp ε) (v / 2)))⟩
    rw [sub_half]
  obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc hv.le
    ((prof_cont ε).mono fun x hx => hu.trans_le hx.1) ⟨hu', hv'⟩
  have hs0 : 0 < s := hu.trans_le hs.1
  refine ⟨s ^ 2, ⟨by positivity, by rw [sqrt_sq hs0.le]; exact hs'⟩, ?_⟩
  rintro z ⟨hz, e⟩
  have := (prof_strict ε).injOn (sqrt_pos.mpr hz) hs0 (e.trans hs'.symm)
  rw [← this, sq_sqrt hz.le]

open Classical in
/-- The critical squared shift `z(a,q)`. -/
def crit (ε q : ℝ) : ℝ :=
  if h : ∃ z : ℝ, 0 < z ∧ prof (√z) (exp ε) = q then h.choose else 0

theorem crit_spec {ε q : ℝ} (hε : 0 ≤ ε) (h0 : 0 < q) (h1 : q < 1) :
    0 < crit ε q ∧ prof (√(crit ε q)) (exp ε) = q := by
  have h := (crit_exists hε h0 h1).exists
  rw [crit, dite_eq_left h]
  exact h.choose_spec

/-- A squared shift passes the test exactly up to `z(a,q)`. -/
theorem prof_le_iff {ε q x : ℝ} (hε : 0 ≤ ε) (h0 : 0 < q) (h1 : q < 1) (hx : 0 < x) :
    prof (√x) (exp ε) ≤ q ↔ x ≤ crit ε q := by
  obtain ⟨hz, e⟩ := crit_spec hε h0 h1
  have h := (prof_strict ε).le_iff_le (sqrt_pos.mpr hx) (sqrt_pos.mpr hz)
  simp only [e] at h
  rw [h, sqrt_le_sqrt_iff hz.le]

end Critical

/-! ## 11. Error, sensitivity and the trace objective -/

section Utility
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Total noise variance per coordinate of the workload estimate, `‖A F⁻¹‖_F²`. -/
def errorSq (A F : Matrix ι ι ℝ) : ℝ := ∑ s, ∑ t, ((A * F⁻¹) s t) ^ 2

omit [DecidableEq ι] in
lemma frob_trace (G : Matrix ι ι ℝ) : ∑ s, ∑ t, (G s t) ^ 2 = (G * Gᵀ).trace := by
  simp [Matrix.trace, Matrix.mul_apply, sq]

/-- `‖A F⁻¹‖_F² = tr(W H⁻¹)` with `W = AᵀA` and `H = FᵀF`. -/
theorem errorSq_eq_trace (A : Matrix ι ι ℝ) (F : Matrix ι ι ℝ) :
    errorSq A F = ((Aᵀ * A) * (Fᵀ * F)⁻¹).trace := by
  rw [errorSq, frob_trace, Matrix.mul_inv_rev, Matrix.transpose_mul, ← Matrix.transpose_nonsing_inv,
    ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc]

omit [DecidableEq ι] in
/-- A linear image of white noise has variance equal to the squared norm of its coefficients. -/
lemma noise_var (c : ι → ℝ) :
    ∫ z, (∑ t, c t * z t) ^ 2 ∂(Measure.pi fun _ : ι => γ) = ∑ t, c t ^ 2 := by
  have hm (t : ι) : MemLp (fun z : ℝ => c t * z) 2 γ :=
    (memLp_id_gaussianReal 2).const_mul (c t)
  have hv := variance_sum_pi (μ := fun _ : ι => γ) (X := fun t z => c t * z) hm
  have hm' (t : ι) : MemLp (fun z : ι → ℝ => c t * z t) 2 (Measure.pi fun _ : ι => γ) :=
    (hm t).comp_measurePreserving (measurePreserving_eval _ t)
  have h0 : ∫ z, (∑ t, fun z : ι → ℝ => c t * z t) z ∂(Measure.pi fun _ : ι => γ) = 0 := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun t _ => (hm' t).integrable one_le_two]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [integral_const_mul, integral_comp_eval (μ := fun _ : ι => γ) (f := fun z : ℝ => z)
      (by fun_prop), integral_id_gaussianReal, mul_zero]
  rw [variance_of_integral_eq_zero (Finset.aemeasurable_sum _ fun t _ => (hm' t).aemeasurable) h0] at hv
  simp only [Finset.sum_apply] at hv
  rw [hv]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [variance_const_mul]
  simp

/-- The error of the released estimate `A F⁻¹ Ỹ = A X + A F⁻¹ Z`, per coordinate. -/
theorem expected_error (A F : Matrix ι ι ℝ) :
    ∑ s, ∫ z, (((A * F⁻¹) *ᵥ z) s) ^ 2 ∂(Measure.pi fun _ : ι => γ) = errorSq A F :=
  Finset.sum_congr rfl fun _ _ => noise_var _

/-- **Matrix mechanism relation.** For `A = B C` and noise scale `σ`, the whitened factor is
`F = C/σ`. The error is `σ²‖B‖_F²`, and squared sensitivities are squared column norms of `C`
over `σ²`. -/
theorem factorization_error {A B C : Matrix ι ι ℝ} (hC : IsUnit C.det) (hA : A = B * C) {σ : ℝ}
    (hσ : σ ≠ 0) : errorSq A (σ⁻¹ • C) = σ ^ 2 * ∑ s, ∑ t, (B s t) ^ 2 ∧
      ∀ j, ((σ⁻¹ • C)ᵀ * (σ⁻¹ • C)) j j = (∑ t, (C t j) ^ 2) / σ ^ 2 := by
  constructor
  · have e : A * (σ⁻¹ • C)⁻¹ = σ • B := by
      have : (σ⁻¹ • C) * (σ • C⁻¹) = 1 := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hσ, one_smul,
          Matrix.mul_nonsing_inv _ hC]
      rw [Matrix.inv_eq_right_inv this, hA, Matrix.mul_smul, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hC, Matrix.mul_one]
    simp only [errorSq, e, Matrix.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  · intro j
    rw [Matrix.mul_apply, Finset.sum_div]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp

/-- **Utility lower bound.** A contraction `Q` and diagonal lower bounds `a_i ≤ (QᵀA)_ii` turn
precision diagonals into an error bound for every factorization. -/
theorem utility_bound {A F : Matrix ι ι ℝ} (hF : IsUnit F.det) (Q : Matrix ι ι ℝ)
    (hQ : ∀ v : ι → ℝ, ∑ i, (Qᵀ *ᵥ v) i ^ 2 ≤ ∑ s, v s ^ 2) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hle : ∀ i, a i ≤ (Qᵀ * A) i i) :
    ∑ i, a i ^ 2 / (Fᵀ * F) i i ≤ errorSq A F := by
  set G := A * F⁻¹ with hG
  have hA : A = G * F := by rw [hG, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hF, Matrix.mul_one]
  have row (i : ι) : a i ^ 2 / (Fᵀ * F) i i ≤ ∑ t, ((Qᵀ * G) i t) ^ 2 := by
    have hH : 0 ≤ (Fᵀ * F) i i := by
      simpa [Matrix.mul_apply] using Finset.sum_nonneg fun t _ => mul_self_nonneg (F t i)
    refine div_le_of_le_mul₀ hH (Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_
    have e : (Qᵀ * A) i i = ∑ t, (Qᵀ * G) i t * F t i := by
      rw [hA, ← Matrix.mul_assoc, Matrix.mul_apply]
    have e2 : (Fᵀ * F) i i = ∑ t, F t i ^ 2 := by simp [Matrix.mul_apply, sq]
    calc a i ^ 2 ≤ ((Qᵀ * A) i i) ^ 2 := pow_le_pow_left₀ (ha i) (hle i) 2
      _ ≤ _ := by rw [e, e2]; exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  calc _ ≤ ∑ i, ∑ t, ((Qᵀ * G) i t) ^ 2 := Finset.sum_le_sum fun i _ => row i
    _ = ∑ t, ∑ i, (Qᵀ *ᵥ fun s => G s t) i ^ 2 := by rw [Finset.sum_comm]; rfl
    _ ≤ ∑ t, ∑ s, G s t ^ 2 := Finset.sum_le_sum fun t _ => hQ _
    _ = _ := by rw [Finset.sum_comm]; rfl

/-- For independent noise the objective separates over times. -/
theorem errorSq_diagonal (A : Matrix ι ι ℝ) {f : ι → ℝ} (hf : ∀ i, f i ≠ 0) :
    errorSq A (Matrix.diagonal f) = ∑ i, (Aᵀ * A) i i / f i ^ 2 := by
  have e : (Matrix.diagonal f)⁻¹ = Matrix.diagonal fun i => (f i)⁻¹ :=
    Matrix.inv_eq_right_inv (by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      exact congrArg _ (funext fun i => mul_inv_cancel₀ (hf i)))
  rw [errorSq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply, Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [e, Matrix.mul_diagonal, Matrix.transpose_apply]
  ring

omit [DecidableEq ι] in
/-- Cauchy-Schwarz in the form used by all three floors. -/
lemma cauchy {a x v : ι → ℝ} (hx : ∀ i, 0 < x i) (hv : ∀ i, 0 ≤ v i) :
    (∑ i, a i * √(v i)) ^ 2 ≤ (∑ i, a i ^ 2 / x i) * ∑ i, v i * x i := by
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => by have := hx i; positivity)
    (fun i _ => mul_nonneg (hv i) (hx i).le) fun i _ => le_of_eq ?_
  rw [mul_pow, sq_sqrt (hv i)]
  have := (hx i).ne'
  field_simp

end Utility

/-! ## 12. Repeated epochs, probe queries and the three disclosure models -/

section Runs
variable {E m B n d : ℕ} {X : Type}

/-- Absolute time of batch `j` in epoch `e`. -/
def time (p : Fin E × Fin m) : Fin (E * m) := finProdFinEquiv p

@[simp] lemma time_div (p : Fin E × Fin m) : (time p).divNat = p.1 :=
  congrArg Prod.fst (finProdFinEquiv.symm_apply_apply p)

lemma sum_time (φ : Fin (E * m) → ℝ) : ∑ i, φ i = ∑ e, ∑ j, φ (time (e, j)) := by
  rw [← Fintype.sum_prod_type' fun e j => φ (time (e, j))]
  exact (finProdFinEquiv.sum_comp φ).symm

/-- Time of a slot, for `E` epochs of `m` batches of size `B`. -/
abbrev slotTime (E m B : ℕ) (u : Fin E × (Fin m × Fin B)) : Fin (E * m) := time (u.1, u.2.1)

/-- All epochs with a fixed schedule `ω`. The precision `FᵀF` may couple epochs arbitrarily. -/
def run (F : Matrix (Fin (E * m)) (Fin (E * m)) ℝ) (Q : Query (E * m) d X fun _ => 1)
    (ω : Fin E → (Fin n ≃ Fin m × Fin B)) (x : Fin n → X) : Measure (Fin (E * m * d) → ℝ) :=
  release F Q (slotTime E m B) fun u => x ((ω u.1).symm u.2)

instance run_prob (F : Matrix (Fin (E * m)) (Fin (E * m)) ℝ) (Q : Query (E * m) d X fun _ => 1)
    (ω : Fin E → (Fin n ≃ Fin m × Fin B)) (x : Fin n → X) :
    IsProbabilityMeasure (run F Q ω x) := by unfold run; infer_instance

/-- One deterministic order, repeated in every epoch. -/
def fixedOrder (F : Matrix (Fin (E * m)) (Fin (E * m)) ℝ) (Q : Query (E * m) d X fun _ => 1)
    (o : Fin n ≃ Fin m × Fin B) (x : Fin n → X) : Measure (Fin (E * m * d) → ℝ) :=
  run F Q (fun _ => o) x

/-- Independent uniform orders, published with the transcript. -/
def publicOrder (F : Matrix (Fin (E * m)) (Fin (E * m)) ℝ) (Q : Query (E * m) d X fun _ => 1)
    (x : Fin n → X) : Measure ((Fin E → (Fin n ≃ Fin m × Fin B)) × (Fin (E * m * d) → ℝ)) :=
  reveal fun ω => run F Q ω x

/-- Independent uniform orders, kept secret. -/
def hiddenOrder (B : ℕ) (F : Matrix (Fin (E * m)) (Fin (E * m)) ℝ)
    (Q : Query (E * m) d X fun _ => 1) (x : Fin n → X) : Measure (Fin (E * m * d) → ℝ) :=
  avg fun ω : Fin E → (Fin n ≃ Fin m × Fin B) => run F Q ω x

/-- The probe. At time `i` the binary label of a record is written with amplitude `w i` in the
direction reserved for its epoch. Different epochs use orthogonal directions. -/
def probe (hd : E ≤ d) (ρ : X → Bool) (w : Fin (E * m) → ℝ) (hw : ∀ i, w i ^ 2 ≤ 1) :
    Query (E * m) d X fun _ => 1 where
  g t x _ a := if a = Fin.castLE hd t.divNat then
    w t * (if ρ x then 1 / 2 else -(1 / 2)) else 0
  meas _ _ := measurable_const
  radius t x _ := by
    rw [Finset.sum_eq_single (Fin.castLE hd t.divNat)
      (fun a _ ha => by rw [ite_eq_right ha, zero_pow two_ne_zero]) (by simp), ite_eq_left rfl, mul_pow]
    have := hw t
    by_cases h : ρ x
    · rw [ite_eq_left h]; linarith
    · rw [ite_eq_right h]; linarith

/-- Means of the probe experiment. `none` is the homogeneous null, `some S` puts the target at
the path `S`. -/
def pathDrift (B : ℕ) (hd : E ≤ d) (F : Matrix (Fin (E * m)) (Fin (E * m)) ℝ)
    (w : Fin (E * m) → ℝ) : Drift (E * m * d) (Option (Fin E → Fin m)) := fun k o _ =>
  ∑ u : Fin E × (Fin m × Fin B), F k.divNat (slotTime E m B u) *
    (if k.modNat = Fin.castLE hd u.1 then w (slotTime E m B u) * -(1 / 2) else 0) +
  o.elim 0 fun S => ∑ e, if k.modNat = Fin.castLE hd e then
    F k.divNat (time (e, S e)) * w (time (e, S e)) else 0

/-- The path of record `r`. -/
abbrev path (ω : Fin E → (Fin n ≃ Fin m × Fin B)) (r : Fin n) : Fin E → Fin m := fun e => (ω e r).1

lemma run_null (F : Matrix (Fin (E * m)) (Fin (E * m)) ℝ) (hd : E ≤ d) {ρ : X → Bool} {c : X}
    (hc : ρ c = false) {w : Fin (E * m) → ℝ} (hw : ∀ i, w i ^ 2 ≤ 1)
    (ω : Fin E → (Fin n ≃ Fin m × Fin B)) :
    run F (probe hd ρ w hw) ω (fun _ => c) = law _ (pathDrift B hd F w) none := by
  refine law_congr fun k h => ?_
  simp [mean, probe, pathDrift, hc]

lemma run_path (F : Matrix (Fin (E * m)) (Fin (E * m)) ℝ) (hd : E ≤ d) {ρ : X → Bool} {a c : X}
    (ha : ρ a = true) (hc : ρ c = false) {w : Fin (E * m) → ℝ} (hw : ∀ i, w i ^ 2 ≤ 1)
    (ω : Fin E → (Fin n ≃ Fin m × Fin B)) (r : Fin n) :
    run F (probe hd ρ w hw) ω (Function.update (fun _ => c) r a) =
      law _ (pathDrift B hd F w) (some (path ω r)) := by
  refine law_congr fun k h => ?_
  simp only [mean, probe, pathDrift, Option.elim_some]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type (fun u : Fin E × (Fin m × Fin B) => _),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hk : k.modNat = Fin.castLE hd e
  · simp only [hk, ite_true]
    rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Finset.sum_eq_single (ω e r)]
    · simp [ha]; ring
    · intro s _ hs
      have : (ω e).symm s ≠ r := fun h => hs (by rw [← h, Equiv.apply_symm_apply])
      simp [Function.update_of_ne this, hc]
    · simp
  · simp [hk]

lemma pathDrift_measurable (B : ℕ) (hd : E ≤ d) (F : Matrix (Fin (E * m)) (Fin (E * m)) ℝ)
    (w : Fin (E * m) → ℝ) (k : Fin (E * m * d)) (o : Option (Fin E → Fin m)) :
    Measurable (pathDrift B hd F w k o) := measurable_const

/-- Orthogonal directions add in squares. -/
lemma orthogonal_sum {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {f : ι → κ}
    (hf : Function.Injective f) (c : ι → ℝ) :
    ∑ a, (∑ e, if a = f e then c e else 0) ^ 2 = ∑ e, c e ^ 2 := by
  classical
  have h (a : κ) : (∑ e, if a = f e then c e else 0) ^ 2 = ∑ e, if a = f e then c e ^ 2 else 0 := by
    by_cases ha : ∃ e, a = f e
    · obtain ⟨e, rfl⟩ := ha
      simp [hf.eq_iff]
    · push Not at ha
      simp [ha]
  simp_rw [h]
  rw [Finset.sum_comm]
  simp

/-- Squared shift of a path, `X_S = ∑_e w² H_{ii}` at the visited times `i`. -/
def shiftSq (F : Matrix (Fin (E * m)) (Fin (E * m)) ℝ) (w : Fin (E * m) → ℝ) (S : Fin E → Fin m) :
    ℝ := ∑ e, w (time (e, S e)) ^ 2 * (Fᵀ * F) (time (e, S e)) (time (e, S e))

lemma shiftSq_nonneg (F : Matrix (Fin (E * m)) (Fin (E * m)) ℝ) (w : Fin (E * m) → ℝ)
    (S : Fin E → Fin m) : 0 ≤ shiftSq F w S :=
  Finset.sum_nonneg fun e _ => mul_nonneg (sq_nonneg _) (by
    rw [gram_diag]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Orthogonal epoch directions make the energy exactly `X_S`, whatever the cross-epoch blocks of
the precision are. -/
theorem path_energy (B : ℕ) (hd : E ≤ d) (F : Matrix (Fin (E * m)) (Fin (E * m)) ℝ)
    (w : Fin (E * m) → ℝ) (S : Fin E → Fin m) (h : Fin (E * m * d) → ℝ) :
    Paper17.adaptiveQuadVar 1 _ (pathDrift B hd F w) (some S) none h = √(shiftSq F w S) ^ 2 := by
  rw [sq_sqrt (shiftSq_nonneg F w S), Paper17.adaptiveQuadVar]
  simp only [pathDrift, Option.elim_some, Option.elim_none, add_zero, add_sub_cancel_left, div_one]
  rw [sum_coords fun (t : Fin (E * m)) (a : Fin d) => (∑ e, if a = Fin.castLE hd e then
    F t (time (e, S e)) * w (time (e, S e)) else 0) ^ 2]
  simp_rw [orthogonal_sum (Fin.castLE_injective hd)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [gram_diag, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by ring

/-- Exact divergence of one path from the homogeneous null. -/
theorem path_exact (B : ℕ) (hd : E ≤ d) (F : Matrix (Fin (E * m)) (Fin (E * m)) ℝ)
    (w : Fin (E * m) → ℝ) (S : Fin E → Fin m) (κ : ℝ) :
    hockey (law _ (pathDrift B hd F w) (some S)) (law _ (pathDrift B hd F w) none) κ =
      prof (√(shiftSq F w S)) κ :=
  law_exact (pathDrift_measurable B hd F w) (path_energy B hd F w S) κ

/-- Under independent uniform orders the path of a record is uniform on `[m]^E`. -/
theorem sum_paths [Nonempty (Fin n ≃ Fin m × Fin B)] [Nonempty (Fin m × Fin B)] (r : Fin n)
    (φ : (Fin E → Fin m) → ℝ) :
    (∑ ω : Fin E → (Fin n ≃ Fin m × Fin B), φ (path ω r)) /
      Fintype.card (Fin E → (Fin n ≃ Fin m × Fin B)) = (∑ S, φ S) / (m : ℝ) ^ E := by
  classical
  obtain ⟨s⟩ := ‹Nonempty (Fin m × Fin B)›
  have : Nonempty (Fin m × Fin B) := ⟨s⟩
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast s.1.pos.ne'
  have hB : (B : ℝ) ≠ 0 := by exact_mod_cast s.2.pos.ne'
  have one (j : Fin m) : ∑ o : Fin n ≃ Fin m × Fin B, (if (o r).1 = j then (1 : ℝ) else 0) =
      Fintype.card (Fin n ≃ Fin m × Fin B) / m := by
    have h := sum_order r fun u : Fin m × Fin B => if u.1 = j then (1 : ℝ) else 0
    have hO : (Fintype.card (Fin n ≃ Fin m × Fin B) : ℝ) ≠ 0 := by simp
    rw [div_eq_iff hO] at h
    have hs : ∑ u : Fin m × Fin B, (if u.1 = j then (1 : ℝ) else 0) = B := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
      simp
    rw [h, hs, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    push_cast
    field_simp
  have e (ω : Fin E → (Fin n ≃ Fin m × Fin B)) : φ (path ω r) =
      ∑ S : Fin E → Fin m, φ S * ∏ e, if (ω e r).1 = S e then (1 : ℝ) else 0 := by
    rw [Finset.sum_eq_single (path ω r)]
    · simp
    · intro S _ hS
      obtain ⟨e, he⟩ := Function.ne_iff.mp hS
      rw [Finset.prod_eq_zero (Finset.mem_univ e) (ite_eq_right fun h => he h.symm), mul_zero]
    · simp
  simp_rw [e]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have p (S : Fin E → Fin m) : ∑ ω : Fin E → (Fin n ≃ Fin m × Fin B),
      ∏ e, (if (ω e r).1 = S e then (1 : ℝ) else 0) =
      (Fintype.card (Fin n ≃ Fin m × Fin B) / m) ^ E := by
    rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ => Finset.univ)
      fun e (o : Fin n ≃ Fin m × Fin B) => if (o r).1 = S e then (1 : ℝ) else 0]
    simp_rw [one]
    simp [div_pow]
  simp_rw [p]
  rw [← Finset.sum_mul, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Nat.cast_pow, div_pow]
  have : (Fintype.card (Fin n ≃ Fin m × Fin B) : ℝ) ^ E ≠ 0 := by simp
  field_simp

end Runs

/-! ## 13. Three variance floors (Theorem 3, `th:floor`) -/

section Floors

/-- **Union test.** Testing against one common null with the union of the component events. No
independence of the tests is used. -/
theorem union_test {ι Ω : Type} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω] (P : ι → Measure Ω)
    (Q : Measure Ω) [∀ i, IsProbabilityMeasure (P i)] [IsProbabilityMeasure Q]
    (hac : ∀ i, P i ≪ Q) {a : ℝ} (ha : 0 ≤ a) :
    (∑ i, hockey (P i) Q (Fintype.card ι * a)) / Fintype.card ι ≤ hockey (avg P) Q a := by
  have h (i : ι) : ∃ S, MeasurableSet S ∧
      (P i).real S - Fintype.card ι * a * Q.real S = hockey (P i) Q (Fintype.card ι * a) := by
    obtain ⟨S, hS, e⟩ := ExactContinualCountingConstants.gap_attained (hac i) (Fintype.card ι * a)
    exact ⟨S, hS, by rw [hockey_eq_gap _ _ (hac i)]; exact e.symm⟩
  choose S hS e using h
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  refine le_trans ?_ (le_hockey (avg P) Q a (MeasurableSet.iUnion hS))
  have h1 : (∑ i, (P i).real (S i)) / Fintype.card ι ≤ (avg P).real (⋃ i, S i) := by
    rw [avg_real]
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun i _ => measureReal_mono (subset_iUnion S i)) hc.le
  have h2 : Q.real (⋃ i, S i) ≤ ∑ i, Q.real (S i) := measureReal_iUnion_fintype_le _
  simp_rw [← e]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sub_div, mul_assoc, mul_div_cancel_left₀ _ hc.ne']
  exact sub_le_sub h1 (mul_le_mul_of_nonneg_left h2 ha)

/-- Dropping all but one component of a mixture. -/
lemma component_test {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω] (P : ι → Measure Ω)
    {P₁ Q : Measure Ω} [∀ i, IsProbabilityMeasure (P i)] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure P₁] {a p : ℝ} (hp : 0 < p) (s : Finset ι) (hs : ∀ i ∈ s, P i = P₁)
    (hcard : p * Fintype.card ι ≤ s.card) (hι : 0 < Fintype.card ι) :
    p * hockey P₁ Q (a / p) ≤ hockey (avg P) Q a := by
  have : Nonempty ι := Fintype.card_pos_iff.mp hι
  rw [← le_div_iff₀' hp]
  refine hockey_le _ _ fun S hS => ?_
  rw [le_div_iff₀' hp, mul_sub, ← mul_assoc, mul_div_cancel₀ _ hp.ne']
  refine le_trans (sub_le_sub_right ?_ _) (le_hockey (avg P) Q a hS)
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hι
  rw [avg_real, le_div_iff₀ hc]
  calc p * P₁.real S * Fintype.card ι = p * Fintype.card ι * P₁.real S := by ring
    _ ≤ s.card * P₁.real S := mul_le_mul_of_nonneg_right hcard measureReal_nonneg
    _ = ∑ i ∈ s, (P i).real S := by
        rw [Finset.sum_congr rfl fun i hi => by rw [hs i hi]]; simp
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ => measureReal_nonneg

variable {E m B n d : ℕ} {X : Type} [DecidableEq X]
  {F A : Matrix (Fin (E * m)) (Fin (E * m)) ℝ} {ε δ : ℝ}

lemma probe_adj (r : Fin n) (a c : X) :
    HammingAdj (Function.update (fun _ => c) r a) (fun _ : Fin n => c) := by
  change (Finset.univ.filter fun i => Function.update (fun _ : Fin n => c) r a i ≠ c).card ≤ 1
  refine (Finset.card_le_card fun i hi => ?_).trans_eq (Finset.card_singleton r)
  rw [Finset.mem_singleton]
  by_contra h
  simp [Function.update_of_ne h] at hi

/-- Squared sensitivities of an invertible factor are positive. -/
lemma gram_pos (hF : IsUnit F.det) (i : Fin (E * m)) : 0 < (Fᵀ * F) i i := by
  rw [gram_diag]
  refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) fun h => ?_
  have h0 : ∀ t, F t i = 0 := fun t => by
    have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h.symm t (Finset.mem_univ t)
    exact pow_eq_zero_iff two_ne_zero |>.mp this
  exact hF.ne_zero (Matrix.det_eq_zero_of_column_eq_zero i h0)

lemma one_sq_le (i : Fin (E * m)) : (fun _ : Fin (E * m) => (1 : ℝ)) i ^ 2 ≤ 1 := by simp

/-- **Fixed order.** Every position repeats in each epoch, so its energies add. -/
theorem fixed_test [Nontrivial X] (hd : E ≤ d) (o : Fin n ≃ Fin m × Fin B)
    (hdp : ∀ Q : Query (E * m) d X fun _ => 1, ProbApproxDP (fixedOrder F Q o) HammingAdj ε δ)
    (j : Fin m) (hB : 0 < B) :
    prof (√(∑ e, (Fᵀ * F) (time (e, j)) (time (e, j)))) (exp ε) ≤ δ := by
  classical
  obtain ⟨a, c, hac⟩ := exists_pair_ne X
  let ρ : X → Bool := fun x => decide (x = a)
  let r := o.symm (j, ⟨0, hB⟩)
  have h := hdp (probe hd ρ (fun _ => 1) one_sq_le)
  have h := (probApproxDP_iff_hockey h.1 h.2.1 h.2.2.1).mp h _ _ (probe_adj r a c)
  unfold fixedOrder at h
  rw [run_path F hd (by simp [ρ]) (by simp [ρ, hac.symm]), run_null F hd (by simp [ρ, hac.symm]),
    path_exact] at h
  simpa [shiftSq, path, r] using h

/-- **Theorem 3, fixed order.** -/
theorem floor_fixed [Nontrivial X] (hd : E ≤ d) (hE : 0 < E) (hB : 0 < B)
    (o : Fin n ≃ Fin m × Fin B) (hF : IsUnit F.det) (hε : 0 ≤ ε) (h0 : 0 < δ) (h1 : δ < 1)
    (hdp : ∀ Q : Query (E * m) d X fun _ => 1, ProbApproxDP (fixedOrder F Q o) HammingAdj ε δ)
    (Qs : Matrix (Fin (E * m)) (Fin (E * m)) ℝ)
    (hQ : ∀ v : Fin (E * m) → ℝ, ∑ i, (Qsᵀ *ᵥ v) i ^ 2 ≤ ∑ s, v s ^ 2) {a : Fin (E * m) → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hle : ∀ i, a i ≤ (Qsᵀ * A) i i) :
    ∑ j : Fin m, (∑ e, a (time (e, j))) ^ 2 / crit ε δ ≤ errorSq A F := by
  have hz := (crit_spec hε h0 h1).1
  refine le_trans ?_ (utility_bound hF Qs hQ ha hle)
  rw [sum_time, Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  have : Nonempty (Fin E) := ⟨⟨0, hE⟩⟩
  have hp : 0 < ∑ e, (Fᵀ * F) (time (e, j)) (time (e, j)) :=
    Finset.sum_pos (fun e _ => gram_pos hF _) Finset.univ_nonempty
  have hx := (prof_le_iff hε h0 h1 hp).mp (fixed_test hd o hdp j hB)
  calc _ ≤ (∑ e, a (time (e, j))) ^ 2 / ∑ e, (Fᵀ * F) (time (e, j)) (time (e, j)) :=
        div_le_div_of_nonneg_left (sq_nonneg _) hp hx
    _ ≤ _ := Finset.sq_sum_div_le_sum_sq_div _ _ fun e _ => gram_pos hF _

/-- Product weights of mean one do not change the mean of a single coordinate elsewhere. -/
lemma sum_weighted (hm : (m : ℝ) ≠ 0) {v : Fin E → Fin m → ℝ} (hv : ∀ e, ∑ j, v e j = m)
    (e₀ : Fin E) (x : Fin m → ℝ) :
    (∑ S : Fin E → Fin m, (∏ e, v e (S e)) * x (S e₀)) / (m : ℝ) ^ E = (∑ j, v e₀ j * x j) / m := by
  classical
  have e (S : Fin E → Fin m) : (∏ e, v e (S e)) * x (S e₀) =
      ∏ e, v e (S e) * (if e = e₀ then x (S e) else 1) := by
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ e₀]; simp
  simp_rw [e]
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ => Finset.univ)
    fun e (j : Fin m) => v e j * (if e = e₀ then x j else 1)]
  have h (e : Fin E) : ∑ j, v e j * (if e = e₀ then x j else 1) =
      m * (if e = e₀ then (∑ j, v e j * x j) / m else 1) := by
    by_cases he : e = e₀
    · simp [he, mul_div_cancel₀ _ hm]
    · simp [he, hv]
  simp_rw [h]
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ e₀]
  simp [mul_div_cancel_left₀ _ (pow_ne_zero E hm)]

lemma sum_coordinate (hm : (m : ℝ) ≠ 0) (e₀ : Fin E) (x : Fin m → ℝ) :
    (∑ S : Fin E → Fin m, x (S e₀)) / (m : ℝ) ^ E = (∑ j, x j) / m := by
  simpa using sum_weighted hm (v := fun _ _ => 1) (by simp) e₀ x

/-- **Public order.** The average over published paths is an exact testing cost. -/
theorem public_test [Nontrivial X] [Nonempty (Fin n ≃ Fin m × Fin B)] [Nonempty (Fin m × Fin B)]
    (hd : E ≤ d)
    (hdp : ∀ Q : Query (E * m) d X fun _ => 1,
      ProbApproxDP (publicOrder (B := B) (n := n) F Q) HammingAdj ε δ) :
    (∑ S : Fin E → Fin m, prof (√(shiftSq F (fun _ => 1) S)) (exp ε)) / (m : ℝ) ^ E ≤ δ := by
  classical
  obtain ⟨a, c, hac⟩ := exists_pair_ne X
  let ρ : X → Bool := fun x => decide (x = a)
  obtain ⟨o⟩ := ‹Nonempty (Fin n ≃ Fin m × Fin B)›
  have : Nonempty (Fin n ≃ Fin m × Fin B) := ⟨o⟩
  obtain ⟨s⟩ := ‹Nonempty (Fin m × Fin B)›
  have : Nonempty (Fin m × Fin B) := ⟨s⟩
  let r := o.symm s
  have h := hdp (probe hd ρ (fun _ => 1) one_sq_le)
  have h := (probApproxDP_iff_hockey h.1 h.2.1 h.2.2.1).mp h _ _ (probe_adj r a c)
  unfold publicOrder at h
  rw [hockey_reveal] at h
  simp_rw [run_path F hd (ρ := ρ) (a := a) (c := c) (by simp [ρ]) (by simp [ρ, hac.symm]),
    run_null F hd (ρ := ρ) (c := c) (by simp [ρ, hac.symm]), path_exact] at h
  rwa [sum_paths r fun S => prof (√(shiftSq F (fun _ => 1) S)) (exp ε)] at h

/-- The conjugate cost `max_{0 ≤ x ≤ M} (y x - τ g_ε(x))`. -/
def conj (ε τ M y : ℝ) : ℝ := ⨆ x : Icc (0 : ℝ) M, (y * x - τ * prof (√x) (exp ε))

lemma le_conj {ε τ M y x : ℝ} (hτ : 0 ≤ τ) (hy : 0 ≤ y) (hx : x ∈ Icc 0 M) :
    y * x ≤ conj ε τ M y + τ * prof (√x) (exp ε) := by
  have hb : BddAbove (range fun x : Icc (0 : ℝ) M => y * x - τ * prof (√x) (exp ε)) := by
    refine ⟨y * M, ?_⟩
    rintro _ ⟨x, rfl⟩
    have := mul_le_mul_of_nonneg_left x.2.2 hy
    have := mul_nonneg hτ (prof_nonneg (√x) (exp ε))
    simp only
    linarith
  have := le_ciSup hb ⟨x, hx⟩
  simp only at this
  unfold conj
  linarith

/-- One visited position costs at most the whole path. -/
lemma diag_le_shift (F : Matrix (Fin (E * m)) (Fin (E * m)) ℝ) (S : Fin E → Fin m) (e : Fin E) :
    (Fᵀ * F) (time (e, S e)) (time (e, S e)) ≤ shiftSq F (fun _ => 1) S := by
  have := Finset.single_le_sum (f := fun e => (1 : ℝ) ^ 2 * (Fᵀ * F) (time (e, S e)) (time (e, S e)))
    (fun e _ => by
      rw [gram_diag]; exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    (Finset.mem_univ e)
  simpa [shiftSq] using this

lemma prof_sqrt_mono {x y : ℝ} (hx : 0 < x) (h : x ≤ y) (ω : ℝ) :
    prof (√x) (exp ω) ≤ prof (√y) (exp ω) :=
  (prof_strict ω).monotoneOn (sqrt_pos.mpr hx) (sqrt_pos.mpr (hx.trans_le h)) (sqrt_le_sqrt h)

/-- An average bound over paths bounds each position at level `mδ`. -/
lemma single_of_average (hm : (m : ℝ) ≠ 0) (hF : IsUnit F.det) {ω : ℝ}
    (h : (∑ S : Fin E → Fin m, prof (√(shiftSq F (fun _ => 1) S)) (exp ω)) / (m : ℝ) ^ E ≤ δ)
    (e : Fin E) (j : Fin m) :
    prof (√((Fᵀ * F) (time (e, j)) (time (e, j)))) (exp ω) ≤ m * δ := by
  have hm' : (0 : ℝ) < m := lt_of_le_of_ne (by positivity) hm.symm
  have e1 := sum_coordinate hm e fun i =>
    if i = j then prof (√((Fᵀ * F) (time (e, j)) (time (e, j)))) (exp ω) else 0
  rw [Finset.sum_ite_eq' Finset.univ j] at e1
  simp only [Finset.mem_univ, ite_true] at e1
  rw [← div_le_iff₀' hm', ← e1]
  refine le_trans (div_le_div_of_nonneg_right (Finset.sum_le_sum fun S _ => ?_) (by positivity)) h
  by_cases hS : S e = j
  · rw [ite_eq_left hS, ← hS]
    exact prof_sqrt_mono (gram_pos hF _) (diag_le_shift F S e) ω
  · rw [ite_eq_right hS]; exact prof_nonneg _ _

/-- **Theorem 3, public order.** The weights `v` have mean one in every epoch and `τ > 0` is the
dual variable. The constant is `𝓡 = τδ + E_S max_{0≤x≤M}(v_S x - τ g_ε(x))`, `M = E z(ε, mδ)`. -/
theorem floor_public [Nontrivial X] [Nonempty (Fin n ≃ Fin m × Fin B)]
    [Nonempty (Fin m × Fin B)] (hd : E ≤ d) (hE : 0 < E) (hF : IsUnit F.det) (hε : 0 ≤ ε)
    (h0 : 0 < δ) (h1 : m * δ < 1)
    (hdp : ∀ Q : Query (E * m) d X fun _ => 1,
      ProbApproxDP (publicOrder (B := B) (n := n) F Q) HammingAdj ε δ)
    (Qs : Matrix (Fin (E * m)) (Fin (E * m)) ℝ)
    (hQ : ∀ v : Fin (E * m) → ℝ, ∑ i, (Qsᵀ *ᵥ v) i ^ 2 ≤ ∑ s, v s ^ 2) {a : Fin (E * m) → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hle : ∀ i, a i ≤ (Qsᵀ * A) i i) {v : Fin E → Fin m → ℝ}
    (hv0 : ∀ e j, 0 < v e j) (hv : ∀ e, ∑ j, v e j = m) {τ : ℝ} (hτ : 0 < τ) :
    (∑ e, ∑ j, a (time (e, j)) * √(v e j)) ^ 2 /
      (m * (τ * δ + (∑ S : Fin E → Fin m, conj ε τ (E * crit ε (m * δ)) (∏ e, v e (S e))) /
        (m : ℝ) ^ E)) ≤ errorSq A F := by
  have hm' : 0 < m := by
    obtain ⟨s⟩ := ‹Nonempty (Fin m × Fin B)›
    exact s.1.pos
  have hmp : (0 : ℝ) < m := by exact_mod_cast hm'
  have hm : (m : ℝ) ≠ 0 := hmp.ne'
  let x : Fin E → Fin m → ℝ := fun e j => (Fᵀ * F) (time (e, j)) (time (e, j))
  have hx (e : Fin E) (j : Fin m) : 0 < x e j := gram_pos hF _
  have ht := public_test hd hdp
  have hone (e : Fin E) (j : Fin m) : x e j ≤ crit ε (m * δ) :=
    (prof_le_iff hε (by positivity) h1 (hx e j)).mp (single_of_average hm hF ht e j)
  have hX (S : Fin E → Fin m) : shiftSq F (fun _ => 1) S = ∑ e, x e (S e) := by simp [shiftSq, x]
  set R := τ * δ + (∑ S : Fin E → Fin m, conj ε τ (E * crit ε (m * δ)) (∏ e, v e (S e))) /
        (m : ℝ) ^ E with hR
  -- the weighted mean of the diagonal
  have key : (∑ e, ∑ j, v e j * x e j) / m ≤ R := by
    have e1 : (∑ S : Fin E → Fin m, (∏ e, v e (S e)) * shiftSq F (fun _ => 1) S) / (m : ℝ) ^ E =
        (∑ e, ∑ j, v e j * x e j) / m := by
      simp_rw [hX, Finset.mul_sum]
      rw [Finset.sum_comm, Finset.sum_div, Finset.sum_div]
      exact Finset.sum_congr rfl fun e _ => sum_weighted hm hv e (x e)
    rw [← e1]
    have b (S : Fin E → Fin m) : (∏ e, v e (S e)) * shiftSq F (fun _ => 1) S ≤
        conj ε τ (E * crit ε (m * δ)) (∏ e, v e (S e)) +
          τ * prof (√(shiftSq F (fun _ => 1) S)) (exp ε) := by
      refine le_conj hτ.le (Finset.prod_nonneg fun e _ => (hv0 e _).le)
        ⟨shiftSq_nonneg _ _ _, ?_⟩
      rw [hX]
      exact (Finset.sum_le_sum fun e _ => hone e (S e)).trans_eq (by simp)
    calc _ ≤ (∑ S : Fin E → Fin m, (conj ε τ (E * crit ε (m * δ)) (∏ e, v e (S e)) +
          τ * prof (√(shiftSq F (fun _ => 1) S)) (exp ε))) / (m : ℝ) ^ E :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun S _ => b S) (by positivity)
      _ = (∑ S : Fin E → Fin m, conj ε τ (E * crit ε (m * δ)) (∏ e, v e (S e))) / (m : ℝ) ^ E +
          τ * ((∑ S : Fin E → Fin m, prof (√(shiftSq F (fun _ => 1) S)) (exp ε)) /
            (m : ℝ) ^ E) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, add_div, mul_div_assoc]
      _ ≤ _ := by rw [hR, add_comm]; exact add_le_add_left (mul_le_mul_of_nonneg_left ht hτ.le) _
  have hsum : 0 < ∑ e, ∑ j, v e j * x e j :=
    Finset.sum_pos (fun e _ => Finset.sum_pos (fun j _ => mul_pos (hv0 e j) (hx e j))
      ⟨⟨0, hm'⟩, Finset.mem_univ _⟩) ⟨⟨0, hE⟩, Finset.mem_univ _⟩
  have hRp : 0 < m * R := by
    have := (div_pos hsum hmp).trans_le key
    positivity
  rw [div_le_iff₀ hRp]
  have cs := cauchy (ι := Fin E × Fin m) (a := fun p => a (time p)) (x := fun p => x p.1 p.2)
    (v := fun p => v p.1 p.2) (fun p => hx _ _) fun p => (hv0 _ _).le
  simp only [Fintype.sum_prod_type] at cs
  refine cs.trans (mul_le_mul ?_ ?_ hsum.le ?_)
  · have := utility_bound hF Qs hQ ha hle
    rwa [sum_time] at this
  · rwa [div_le_iff₀' hmp] at key
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

end Floors

section Independent
variable {E m B n d : ℕ} {X : Type} [DecidableEq X]
  {F A : Matrix (Fin (E * m)) (Fin (E * m)) ℝ} {ε δ : ℝ}

/-- With hidden orders only the uniform path mixture is visible. -/
lemma hidden_mixture [Nonempty (Fin n ≃ Fin m × Fin B)] [Nonempty (Fin m × Fin B)] (r : Fin n)
    {Ω : Type} [MeasurableSpace Ω] (P : (Fin E → Fin m) → Measure Ω)
    [∀ S, IsProbabilityMeasure (P S)] [Nonempty (Fin E → Fin m)] :
    avg (fun ω : Fin E → (Fin n ≃ Fin m × Fin B) => P (path ω r)) = avg P := by
  ext S hS
  rw [← ofReal_measureReal, ← ofReal_measureReal (μ := avg P), avg_real, avg_real,
    sum_paths r fun p => (P p).real S]
  simp

/-- Hidden orders as a mixture against one Gaussian null. -/
lemma hidden_pair [Nontrivial X] [Nonempty (Fin n ≃ Fin m × Fin B)] [Nonempty (Fin m × Fin B)]
    (hd : E ≤ d)
    (hdp : ∀ Q : Query (E * m) d X fun _ => 1,
      ProbApproxDP (hiddenOrder (n := n) B F Q) HammingAdj ε δ)
    {w : Fin (E * m) → ℝ} (hw : ∀ i, w i ^ 2 ≤ 1) :
    hockey (avg fun S : Fin E → Fin m => law _ (pathDrift B hd F w) (some S))
      (law _ (pathDrift B hd F w) none) (exp ε) ≤ δ := by
  classical
  obtain ⟨a, c, hac⟩ := exists_pair_ne X
  let ρ : X → Bool := fun x => decide (x = a)
  obtain ⟨o⟩ := ‹Nonempty (Fin n ≃ Fin m × Fin B)›
  have : Nonempty (Fin n ≃ Fin m × Fin B) := ⟨o⟩
  obtain ⟨s⟩ := ‹Nonempty (Fin m × Fin B)›
  have : Nonempty (Fin m × Fin B) := ⟨s⟩
  have : Nonempty (Fin E → Fin m) := ⟨fun _ => s.1⟩
  have hp (p) : IsProbabilityMeasure (law _ (pathDrift B hd F w) p) :=
    law_prob (pathDrift_measurable B hd F w) p
  have h := hdp (probe hd ρ w hw)
  have h := (probApproxDP_iff_hockey h.1 h.2.1 h.2.2.1).mp h _ _ (probe_adj (o.symm s) a c)
  unfold hiddenOrder at h
  simp_rw [run_path F hd (ρ := ρ) (a := a) (c := c) (by simp [ρ]) (by simp [ρ, hac.symm]),
    run_null F hd (ρ := ρ) (c := c) (by simp [ρ, hac.symm])] at h
  rw [hidden_mixture (o.symm s) fun S => law _ (pathDrift B hd F w) (some S)] at h
  have e : avg (fun _ : Fin E → (Fin n ≃ Fin m × Fin B) => law _ (pathDrift B hd F w) none) =
      law _ (pathDrift B hd F w) none := by
    ext S _
    rw [← ofReal_measureReal, ← ofReal_measureReal (μ := law _ (pathDrift B hd F w) none), avg_real]
    simp
  rwa [e] at h

/-- **Hidden order, union test.** `δ ≥ E_S g_{ε + E log m}(X_S)` for every precision. -/
theorem hidden_union [Nontrivial X] [Nonempty (Fin n ≃ Fin m × Fin B)] [Nonempty (Fin m × Fin B)]
    (hd : E ≤ d)
    (hdp : ∀ Q : Query (E * m) d X fun _ => 1,
      ProbApproxDP (hiddenOrder (n := n) B F Q) HammingAdj ε δ) :
    (∑ S : Fin E → Fin m, prof (√(shiftSq F (fun _ => 1) S)) (exp (ε + E * log m))) /
      (m : ℝ) ^ E ≤ δ := by
  obtain ⟨s⟩ := ‹Nonempty (Fin m × Fin B)›
  have : Nonempty (Fin m × Fin B) := ⟨s⟩
  have : Nonempty (Fin E → Fin m) := ⟨fun _ => s.1⟩
  have hm : (0 : ℝ) < m := by exact_mod_cast s.1.pos
  have hp (p) : IsProbabilityMeasure (law _ (pathDrift B hd F fun _ => 1) p) :=
    law_prob (pathDrift_measurable B hd F _) p
  have h := (union_test (fun S : Fin E → Fin m => law _ (pathDrift B hd F fun _ => 1) (some S))
    (law _ (pathDrift B hd F fun _ => 1) none)
    (fun S => law_ac (pathDrift_measurable B hd F _) _ _) (exp_pos ε).le).trans
    (hidden_pair hd hdp one_sq_le)
  have e : (Fintype.card (Fin E → Fin m) : ℝ) * exp ε = exp (ε + E * log m) := by
    rw [exp_add, exp_natCast_mul, exp_log hm, mul_comm]; simp
  simp_rw [path_exact] at h
  rw [e] at h
  simpa using h

/-- **Hidden order, one-time test.** `g_{ε + log m}(H_ii) ≤ m δ` at every time, for every
precision and every number of epochs. -/
theorem hidden_single [Nontrivial X] [Nonempty (Fin n ≃ Fin m × Fin B)] [Nonempty (Fin m × Fin B)]
    (hd : E ≤ d)
    (hdp : ∀ Q : Query (E * m) d X fun _ => 1,
      ProbApproxDP (hiddenOrder (n := n) B F Q) HammingAdj ε δ) (e : Fin E) (j : Fin m) :
    prof (√((Fᵀ * F) (time (e, j)) (time (e, j)))) (exp (ε + log m)) ≤ m * δ := by
  classical
  obtain ⟨s⟩ := ‹Nonempty (Fin m × Fin B)›
  have : Nonempty (Fin m × Fin B) := ⟨s⟩
  have : Nonempty (Fin E → Fin m) := ⟨fun _ => s.1⟩
  have hm : (0 : ℝ) < m := by exact_mod_cast s.1.pos
  let w : Fin (E * m) → ℝ := fun i => if i = time (e, j) then 1 else 0
  have hw (i) : w i ^ 2 ≤ 1 := by by_cases h : i = time (e, j) <;> simp [w, h]
  have tinj : Function.Injective (time (E := E) (m := m)) := finProdFinEquiv.injective
  have hwt (e' : Fin E) (j' : Fin m) : w (time (e', j')) = if e' = e ∧ j' = j then 1 else 0 := by
    simp [w, tinj.eq_iff]
  have hp (p) : IsProbabilityMeasure (law _ (pathDrift B hd F w) p) :=
    law_prob (pathDrift_measurable B hd F w) p
  let S₀ : Fin E → Fin m := fun _ => j
  -- all paths through the probed position look alike
  have same (S : Fin E → Fin m) (hS : S e = j) :
      law _ (pathDrift B hd F w) (some S) = law _ (pathDrift B hd F w) (some S₀) := by
    refine law_congr fun k h => ?_
    simp only [pathDrift, Option.elim_some, hwt]
    congr 1
    refine Finset.sum_congr rfl fun e' _ => ?_
    by_cases he : e' = e
    · simp [he, hS, S₀]
    · simp [he]
  have hcard : (1 / m : ℝ) * Fintype.card (Fin E → Fin m) ≤
      (Finset.univ.filter fun S : Fin E → Fin m => S e = j).card := by
    have h := sum_coordinate hm.ne' e fun i => if i = j then (1 : ℝ) else 0
    rw [div_eq_iff (by positivity)] at h
    rw [Finset.card_filter]
    push_cast
    rw [h]
    simp
  have h := (component_test (fun S : Fin E → Fin m => law _ (pathDrift B hd F w) (some S))
    (P₁ := law _ (pathDrift B hd F w) (some S₀)) (Q := law _ (pathDrift B hd F w) none)
    (a := exp ε) (one_div_pos.mpr hm) _ (fun S hS => same S (Finset.mem_filter.mp hS).2)
    hcard Fintype.card_pos).trans (hidden_pair hd hdp hw)
  have e1 : shiftSq F w S₀ = (Fᵀ * F) (time (e, j)) (time (e, j)) := by
    unfold shiftSq
    rw [Finset.sum_eq_single e (fun e' _ he => by simp [hwt, he]) (by simp)]
    simp [hwt, S₀]
  rw [path_exact, e1, show exp ε / (1 / m) = exp (ε + log m) by
    rw [exp_add, exp_log hm, div_div_eq_mul_div, div_one], one_div, inv_mul_le_iff₀ hm] at h
  exact h

/-- **Theorem 3, hidden independent noise.** One precision per update, orders kept secret. The
tangent hypothesis is the paper's requirement that `g_ω` lie above a line through `(y_*, δ)` with
positive slope on `[0, M]`. -/
theorem floor_independent [Nontrivial X] [Nonempty (Fin n ≃ Fin m × Fin B)]
    [Nonempty (Fin m × Fin B)] (hd : E ≤ d) (hE : 0 < E) {f : Fin (E * m) → ℝ}
    (hf : ∀ i, f i ≠ 0) (hε : 0 ≤ ε) (h0 : 0 < δ) (h1 : m * δ < 1)
    (hdp : ∀ Q : Query (E * m) d X fun _ => 1,
      ProbApproxDP (hiddenOrder (n := n) B (Matrix.diagonal f) Q) HammingAdj ε δ)
    (A : Matrix (Fin (E * m)) (Fin (E * m)) ℝ) {y κ : ℝ} (hκ : 0 < κ)
    (htan : ∀ x ∈ Icc 0 (E * crit (ε + log m) (m * δ)),
      δ + κ * (x - y) ≤ prof (√x) (exp (ε + E * log m))) :
    (∑ i, √((Aᵀ * A) i i)) ^ 2 / (m * y) ≤ errorSq A (Matrix.diagonal f) := by
  have hm' : 0 < m := by
    obtain ⟨s⟩ := ‹Nonempty (Fin m × Fin B)›
    exact s.1.pos
  have hmp : (0 : ℝ) < m := by exact_mod_cast hm'
  have hF : IsUnit (Matrix.diagonal f).det := by
    rw [Matrix.det_diagonal]; exact (Finset.prod_ne_zero_iff.mpr fun i _ => hf i).isUnit
  let x : Fin E → Fin m → ℝ := fun e j =>
    ((Matrix.diagonal f)ᵀ * Matrix.diagonal f) (time (e, j)) (time (e, j))
  have hxf (e : Fin E) (j : Fin m) : x e j = f (time (e, j)) ^ 2 := by simp [x, sq]
  have hx (e : Fin E) (j : Fin m) : 0 < x e j := gram_pos hF _
  have hlog : 0 ≤ log m := log_nonneg (by exact_mod_cast hm')
  have hone (e : Fin E) (j : Fin m) : x e j ≤ crit (ε + log m) (m * δ) :=
    (prof_le_iff (by positivity) (by positivity) h1 (hx e j)).mp (hidden_single hd hdp e j)
  have hX (S : Fin E → Fin m) : shiftSq (Matrix.diagonal f) (fun _ => 1) S = ∑ e, x e (S e) := by
    simp only [shiftSq, x, one_pow, one_mul]
  have hy : (∑ e, ∑ j, x e j) / m ≤ y := by
    have e1 : (∑ S : Fin E → Fin m, ∑ e, x e (S e)) / (m : ℝ) ^ E = (∑ e, ∑ j, x e j) / m := by
      rw [Finset.sum_comm, Finset.sum_div, Finset.sum_div]
      exact Finset.sum_congr rfl fun e _ => sum_coordinate hmp.ne' e (x e)
    have h := hidden_union hd hdp
    have b (S : Fin E → Fin m) : δ + κ * (∑ e, x e (S e) - y) ≤
        prof (√(shiftSq (Matrix.diagonal f) (fun _ => 1) S)) (exp (ε + E * log m)) := by
      rw [hX]
      exact htan _ ⟨Finset.sum_nonneg fun e _ => (hx e _).le,
        (Finset.sum_le_sum fun e _ => hone e (S e)).trans_eq (by simp)⟩
    have h2 := (div_le_div_of_nonneg_right (Finset.sum_le_sum fun S _ => b S)
      (by positivity : 0 ≤ (m : ℝ) ^ E)).trans h
    have hc : (m : ℝ) ^ E ≠ 0 := by positivity
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, add_div, mul_div_assoc,
      sub_div, e1] at h2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, mul_div_cancel_left₀ _ hc] at h2
    have : κ * ((∑ e, ∑ j, x e j) / m - y) ≤ 0 := by linarith
    by_contra! hlt
    linarith [mul_pos hκ (sub_pos.mpr hlt)]
  have hsum : 0 < ∑ e, ∑ j, x e j :=
    Finset.sum_pos (fun e _ => Finset.sum_pos (fun j _ => hx e j)
      ⟨⟨0, hm'⟩, Finset.mem_univ _⟩) ⟨⟨0, hE⟩, Finset.mem_univ _⟩
  have hyp : 0 < m * y := mul_pos hmp ((div_pos hsum hmp).trans_le hy)
  rw [div_le_iff₀ hyp, errorSq_diagonal A hf]
  have hW (i : Fin (E * m)) : 0 ≤ (Aᵀ * A) i i := by
    rw [gram_diag]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have cs := cauchy (a := fun i => √((Aᵀ * A) i i)) (x := fun i => f i ^ 2) (v := fun _ => 1)
    (fun i => by have := hf i; positivity) fun _ => zero_le_one
  simp only [sqrt_one, mul_one, one_mul, sq_sqrt (hW _)] at cs
  refine cs.trans (mul_le_mul_of_nonneg_left ?_
    (Finset.sum_nonneg fun i _ => div_nonneg (hW i) (sq_nonneg _)))
  rw [sum_time]
  simp_rw [← hxf]
  rwa [div_le_iff₀' hmp] at hy

end Independent

/-! ### The scalar tangent checks -/

section Tangent

/-- Derivative of `g_a` in the squared shift, `φ(√x/2 - a/√x)/(2√x)`. -/
def slope (a x : ℝ) : ℝ := Paper17.stdNormalPDF (√x / 2 - a / √x) / (2 * √x)

lemma slope_pos (a : ℝ) {x : ℝ} (hx : 0 < x) : 0 < slope a x :=
  div_pos (Paper17.stdNormalPDF_pos _) (mul_pos two_pos (sqrt_pos.mpr hx))

lemma arg_deriv (a c : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun s : ℝ => c * s - a / s) (c + a / s ^ 2) s := by
  have e : (fun s : ℝ => c * s - a / s) = fun s : ℝ => c * s - a * s⁻¹ := by
    funext s; rw [div_eq_mul_inv]
  rw [e]
  refine (((hasDerivAt_id' s).const_mul c).fun_sub ((hasDerivAt_inv hs.ne').const_mul a)).congr_deriv ?_
  rw [div_eq_mul_inv]; ring

lemma pdf_symm (a : ℝ) {s : ℝ} (hs : 0 < s) : exp a * Paper17.stdNormalPDF (-(1 / 2) * s - a / s) =
    Paper17.stdNormalPDF (1 / 2 * s - a / s) := by
  rw [Paper17.stdNormalPDF_eq, Paper17.stdNormalPDF_eq, mul_left_comm, ← exp_add]
  congr 2
  have := hs.ne'
  field_simp
  ring

/-- Differentiating in the shift itself leaves a single density. -/
lemma delta_deriv (a : ℝ) {s : ℝ} (hs : 0 < s) : HasDerivAt (fun s => analyticDelta s a)
    (Paper17.stdNormalPDF (1 / 2 * s - a / s)) s := by
  have e : (fun s => analyticDelta s a) = fun s => Paper17.stdNormalCDF (1 / 2 * s - a / s) -
      exp a * Paper17.stdNormalCDF (-(1 / 2) * s - a / s) := by
    funext s
    unfold analyticDelta
    rw [show s / 2 = 1 / 2 * s by ring, show -s / 2 = -(1 / 2) * s by ring]
    rfl
  rw [e]
  have h1 := (Paper17.hasDerivAt_stdNormalCDF _).comp s (arg_deriv a (1 / 2) hs)
  have h2 := (Paper17.hasDerivAt_stdNormalCDF _).comp s (arg_deriv a (-(1 / 2)) hs)
  refine (h1.sub (h2.const_mul (exp a))).congr_deriv ?_
  rw [← mul_assoc, pdf_symm a hs]
  ring

theorem prof_deriv (a : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x => prof (√x) (exp a)) (slope a x) x := by
  have h := (delta_deriv a (sqrt_pos.mpr hx)).comp x (hasDerivAt_sqrt hx.ne')
  refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [slope, show √x / 2 = 1 / 2 * √x by ring]; ring
  · filter_upwards [lt_mem_nhds hx] with y hy
    exact prof_closed (sqrt_pos.mpr hy) a

/-- Where the curvature of `g_a` changes sign. -/
def inflection (a : ℝ) : ℝ := 2 * (√(1 + a ^ 2) - 1)

lemma slope_log (a : ℝ) {x : ℝ} (hx : 0 < x) : slope a x =
    (√(2 * π))⁻¹ / 2 * exp (a / 2) * exp (-x / 8 - a ^ 2 / 2 * x⁻¹ - log x / 2) := by
  have hs := sqrt_pos.mpr hx
  have e2 : (√x)⁻¹ = exp (-(log x / 2)) := by
    rw [exp_neg, ← log_sqrt hx.le, exp_log hs]
  have c : 2 * (√x / 2) * (a / √x) = a := by field_simp
  have q : -(√x / 2 - a / √x) ^ 2 / 2 = a / 2 + (-x / 8 - a ^ 2 / 2 * x⁻¹) := by
    rw [sub_sq, c, div_pow, div_pow, sq_sqrt hx.le, div_eq_mul_inv (a ^ 2)]
    ring
  rw [slope, Paper17.stdNormalPDF_eq, q, sub_eq_add_neg _ (log x / 2), exp_add, exp_add (-x / 8 - _),
    ← e2, div_eq_mul_inv _ (2 * √x), mul_inv]
  ring

lemma exponent_deriv (a : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x => -x / 8 - a ^ 2 / 2 * x⁻¹ - log x / 2)
      ((4 * (1 + a ^ 2) - (x + 2) ^ 2) / (8 * x ^ 2)) x := by
  refine ((((hasDerivAt_id' x).fun_neg.div_const 8).fun_sub
    ((hasDerivAt_inv hx.ne').const_mul (a ^ 2 / 2))).fun_sub
      ((hasDerivAt_log hx.ne').div_const 2)).congr_deriv ?_
  field_simp
  ring

lemma slope_le {a x y : ℝ} (h : -x / 8 - a ^ 2 / 2 * x⁻¹ - log x / 2 ≤
    -y / 8 - a ^ 2 / 2 * y⁻¹ - log y / 2) (hx : 0 < x) (hy : 0 < y) : slope a x ≤ slope a y := by
  rw [slope_log a hx, slope_log a hy]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr h) (by positivity)

/-- `g_a` is convex below the inflection point. -/
lemma slope_mono {a x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ inflection a) :
    slope a x ≤ slope a y := by
  refine slope_le ?_ hx (hx.trans_le hxy)
  have hp (z) (hz : z ∈ Icc x y) : 0 < z := hx.trans_le hz.1
  refine monotoneOn_of_deriv_nonneg (convex_Icc x y)
    (fun z hz => (exponent_deriv a (hp z hz)).continuousAt.continuousWithinAt)
    (fun z hz => (exponent_deriv a (hp z (interior_subset hz))).differentiableAt.differentiableWithinAt)
    (fun z hz => ?_) (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy) hxy
  have hz := interior_subset hz
  rw [(exponent_deriv a (hp z hz)).deriv]
  refine div_nonneg (sub_nonneg.mpr ?_) (by positivity)
  have h1 : z + 2 ≤ 2 * √(1 + a ^ 2) := by have := hz.2.trans hy; unfold inflection at this; linarith
  calc (z + 2) ^ 2 ≤ (2 * √(1 + a ^ 2)) ^ 2 := pow_le_pow_left₀ (by linarith [hp z hz]) h1 2
    _ = _ := by rw [mul_pow, sq_sqrt (by positivity)]; norm_num

/-- `g_a` is concave above the inflection point. -/
lemma slope_anti {a x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hi : inflection a ≤ x) :
    slope a y ≤ slope a x := by
  refine slope_le ?_ (hx.trans_le hxy) hx
  have hp (z) (hz : z ∈ Icc x y) : 0 < z := hx.trans_le hz.1
  refine antitoneOn_of_deriv_nonpos (convex_Icc x y)
    (fun z hz => (exponent_deriv a (hp z hz)).continuousAt.continuousWithinAt)
    (fun z hz => (exponent_deriv a (hp z (interior_subset hz))).differentiableAt.differentiableWithinAt)
    (fun z hz => ?_) (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy) hxy
  have hz := interior_subset hz
  rw [(exponent_deriv a (hp z hz)).deriv]
  refine div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ?_) (by positivity)
  have h1 : 2 * √(1 + a ^ 2) ≤ z + 2 := by have := hi.trans hz.1; unfold inflection at this; linarith
  calc _ = (2 * √(1 + a ^ 2)) ^ 2 := by rw [mul_pow, sq_sqrt (by positivity)]; norm_num
    _ ≤ (z + 2) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2

lemma rise_ge {a u v c : ℝ} (hu : 0 < u) (huv : u ≤ v) (h : ∀ z ∈ Icc u v, c ≤ slope a z) :
    c * (v - u) ≤ prof (√v) (exp a) - prof (√u) (exp a) := by
  have hp (z) (hz : z ∈ Icc u v) : 0 < z := hu.trans_le hz.1
  refine (convex_Icc u v).mul_sub_le_image_sub_of_le_deriv (f := fun x => prof (√x) (exp a))
    (fun z hz => (prof_deriv a (hp z hz)).continuousAt.continuousWithinAt)
    (fun z hz => (prof_deriv a (hp z (interior_subset hz))).differentiableAt.differentiableWithinAt)
    (fun z hz => ?_) u (left_mem_Icc.mpr huv) v (right_mem_Icc.mpr huv) huv
  rw [(prof_deriv a (hp z (interior_subset hz))).deriv]
  exact h z (interior_subset hz)

lemma rise_le {a u v c : ℝ} (hu : 0 < u) (huv : u ≤ v) (h : ∀ z ∈ Icc u v, slope a z ≤ c) :
    prof (√v) (exp a) - prof (√u) (exp a) ≤ c * (v - u) := by
  have hp (z) (hz : z ∈ Icc u v) : 0 < z := hu.trans_le hz.1
  refine (convex_Icc u v).image_sub_le_mul_sub_of_deriv_le (f := fun x => prof (√x) (exp a))
    (fun z hz => (prof_deriv a (hp z hz)).continuousAt.continuousWithinAt)
    (fun z hz => (prof_deriv a (hp z (interior_subset hz))).differentiableAt.differentiableWithinAt)
    (fun z hz => ?_) u (left_mem_Icc.mpr huv) v (right_mem_Icc.mpr huv) huv
  rw [(prof_deriv a (hp z (interior_subset hz))).deriv]
  exact h z (interior_subset hz)

/-- **Sufficient scalar checks.** If `y` is below the inflection point and the tangent at `y` is
below `g_a` at the endpoint `M`, it is below `g_a` on all of `[0,M]`. -/
theorem tangent_check {a y M : ℝ} (ha : 0 ≤ a) (hy : 0 < y) (hi : y ≤ inflection a)
    (hM : prof (√y) (exp a) + slope a y * (M - y) ≤ prof (√M) (exp a)) :
    ∀ x ∈ Icc 0 M, prof (√y) (exp a) + slope a y * (x - y) ≤ prof (√x) (exp a) := by
  have low (x : ℝ) (hx : 0 < x) (hxi : x ≤ inflection a) :
      prof (√y) (exp a) + slope a y * (x - y) ≤ prof (√x) (exp a) := by
    rcases le_total x y with h | h
    · have := rise_le hx h fun z hz => slope_mono (hx.trans_le hz.1) hz.2 hi
      linarith
    · have := rise_ge hy h fun z hz => slope_mono hy hz.1 (hz.2.trans hxi)
      linarith
  intro x hx
  rcases hx.1.eq_or_lt with rfl | h0
  · -- the value at zero, by small shifts
    refine le_trans ?_ (prof_nonneg _ _)
    by_contra! hlt
    set q := min (prof (√y) (exp a) + slope a y * (0 - y)) (1 / 2) with hq
    have q0 : 0 < q := lt_min hlt (by norm_num)
    have q1 : q < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hyq : q < prof (√y) (exp a) := (min_le_left _ _).trans_lt (by
      nlinarith [mul_pos (slope_pos a hy) hy])
    obtain ⟨z0, e⟩ := crit_spec ha q0 q1
    have hzy : crit a q ≤ y := by
      by_contra! h
      have := prof_sqrt_mono hy h.le a
      linarith
    have h := low _ z0 (hzy.trans hi)
    rw [e] at h
    have := mul_pos (slope_pos a hy) z0
    have := min_le_left (prof (√y) (exp a) + slope a y * (0 - y)) (1 / 2)
    linarith
  · rcases le_total x (inflection a) with h | h
    · exact low x h0 h
    · have hI : 0 < inflection a := hy.trans_le hi
      rcases le_total (slope a y) (slope a x) with hs | hs
      · have h1 := rise_ge hI h fun z hz => hs.trans (slope_anti (hI.trans_le hz.1) hz.2 hz.1)
        have h2 := low _ hI le_rfl
        linarith
      · have h1 := rise_le h0 hx.2 fun z hz => (slope_anti h0 hz.1 h).trans hs
        linarith

end Tangent

/-- **Theorem 3, hidden independent noise, with the paper's scalar checks.** Here
`ω = ε + E log m`, `y_* = z(ω, δ)` and `M = E z(ε + log m, mδ)`. -/
theorem floor_independent_scalar {E m B n d : ℕ} {X : Type} [DecidableEq X] {ε δ : ℝ}
    [Nontrivial X] [Nonempty (Fin n ≃ Fin m × Fin B)]
    [Nonempty (Fin m × Fin B)] (hd : E ≤ d) (hE : 0 < E) {f : Fin (E * m) → ℝ}
    (hf : ∀ i, f i ≠ 0) (hε : 0 ≤ ε) (h0 : 0 < δ) (h1 : m * δ < 1)
    (hdp : ∀ Q : Query (E * m) d X fun _ => 1,
      ProbApproxDP (hiddenOrder (n := n) B (Matrix.diagonal f) Q) HammingAdj ε δ)
    (A : Matrix (Fin (E * m)) (Fin (E * m)) ℝ)
    (c1 : crit (ε + E * log m) δ ≤ inflection (ε + E * log m))
    (c2 : δ + slope (ε + E * log m) (crit (ε + E * log m) δ) *
        (E * crit (ε + log m) (m * δ) - crit (ε + E * log m) δ) ≤
      prof (√(E * crit (ε + log m) (m * δ))) (exp (ε + E * log m))) :
    (∑ i, √((Aᵀ * A) i i)) ^ 2 / (m * crit (ε + E * log m) δ) ≤
      errorSq A (Matrix.diagonal f) := by
  have hm : 0 < m := by
    obtain ⟨s⟩ := ‹Nonempty (Fin m × Fin B)›
    exact s.1.pos
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hω : 0 ≤ ε + E * log m := by have := log_nonneg hm1; positivity
  obtain ⟨hy, e⟩ := crit_spec hω h0 (by nlinarith)
  refine floor_independent hd hE hf hε h0 h1 hdp A (slope_pos (ε + E * log m) hy) ?_
  have h := tangent_check (M := E * crit (ε + log m) (m * δ)) hω hy c1 (by rw [e]; exact c2)
  rwa [e] at h

/-! ## 14. Boundary collisions and the high-noise constant -/

section Collisions

/-- **Collision count.** Between two successive uniform epochs of length `m`, exactly `g` of the
`m²` position pairs are `g` apart, for `g < m`. -/
theorem collision_count {m g : ℕ} (hg : g < m) :
    (Finset.univ.filter fun p : Fin m × Fin m => m + p.2.1 = p.1.1 + g).card = g := by
  refine (Finset.card_bij (t := Finset.range g) (fun p _ => p.2.1) (fun p hp => ?_)
    (fun p hp q hq h => ?_) fun j hj => ?_).trans (Finset.card_range g)
  · have := (Finset.mem_filter.mp hp).2
    exact Finset.mem_range.mpr (by omega)
  · have h1 := (Finset.mem_filter.mp hp).2
    have h2 := (Finset.mem_filter.mp hq).2
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext h)
  · have := Finset.mem_range.mp hj
    exact ⟨(⟨m - g + j, by omega⟩, ⟨j, by omega⟩),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only; omega⟩, rfl⟩

/-- Overlap of normalized length-`b` boxes at distance `g`. -/
def overlap (b : ℕ) (g : ℝ) : ℝ := max (1 - g / b) 0

/-- **Exact boundary moment.** For two epochs the average of `e^{c·overlap}` over uniform position
pairs is `1 + ∑_{g<b} (g/m²)(e^{c(1-g/b)} - 1)`. -/
theorem boundary_moment {m b : ℕ} (hb : 0 < b) (hbm : b ≤ m) (c : ℝ) :
    (∑ p : Fin m × Fin m, exp (c * overlap b (m + p.2.1 - p.1.1))) / (m : ℝ) ^ 2 =
      1 + ∑ g ∈ Finset.Ico 1 b, (g : ℝ) / (m : ℝ) ^ 2 * (exp (c * (1 - g / b)) - 1) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hm : (0 : ℝ) < m := by exact_mod_cast hb.trans_le hbm
  have e (p : Fin m × Fin m) : exp (c * overlap b (m + p.2.1 - p.1.1)) =
      1 + ∑ g ∈ Finset.Ico 1 b, if m + p.2.1 = p.1.1 + g then exp (c * (1 - g / b)) - 1 else 0 := by
    by_cases h : m + p.2.1 - p.1.1 < b
    · have hmem : m + p.2.1 - p.1.1 ∈ Finset.Ico 1 b := Finset.mem_Ico.mpr ⟨by omega, h⟩
      rw [Finset.sum_eq_single _ (fun g _ hg => ite_eq_right fun h' => hg (by omega))
        (fun h' => absurd hmem h'), ite_eq_left (by omega)]
      have hc : ((m + p.2.1 - p.1.1 : ℕ) : ℝ) = m + p.2.1 - p.1.1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [overlap, max_eq_left, hc, add_sub_cancel]
      rw [sub_nonneg, div_le_one hb', ← hc]
      exact_mod_cast h.le
    · have hz : (∑ g ∈ Finset.Ico 1 b, if m + p.2.1 = p.1.1 + g then
          exp (c * (1 - g / b)) - 1 else 0) = 0 := Finset.sum_eq_zero fun g hg => ite_eq_right (by
        have := (Finset.mem_Ico.mp hg).2; omega)
      rw [hz, add_zero, overlap, max_eq_right, mul_zero, exp_zero]
      rw [sub_nonpos, one_le_div hb']
      have h1 : b + p.1.1 ≤ m + p.2.1 := by omega
      have h2 : (b : ℝ) + p.1.1 ≤ m + p.2.1 := by exact_mod_cast h1
      linarith
  simp_rw [e]
  rw [Finset.sum_add_distrib, Finset.sum_comm, add_div]
  refine congrArg₂ (· + ·) (by simp; field_simp) ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun g hg => ?_
  · have h2 := (Finset.mem_Ico.mp hg).2
    rw [← Finset.sum_filter, Finset.sum_const, collision_count (h2.trans_le hbm), nsmul_eq_mul]
    ring

/-- Total overlap of a path with positions `S 0, S 1, …` over `n` successive boundaries. -/
def totalOverlap (m b n : ℕ) (S : ℕ → ℕ) : ℝ :=
  ∑ e ∈ Finset.range n, overlap b (m + S (e + 1) - S e)

/-- **Worst path.** Two successive boundaries cannot both profit fully, so `E` epochs (that is
`E-1` boundaries) collect at most `⌊E/2⌋ (1 - 1/b)`, and alternating endpoints attain it. -/
theorem worst_overlap {m b : ℕ} (hb : 0 < b) (hbm : b ≤ m) (n : ℕ) :
    IsGreatest {r | ∃ S : ℕ → ℕ, (∀ e, S e < m) ∧ r = totalOverlap m b n S}
      (((n + 1) / 2 : ℕ) * (1 - 1 / b : ℝ)) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hbm' : (b : ℝ) ≤ m := by exact_mod_cast hbm
  have base : 0 ≤ 1 - 1 / (b : ℝ) := by rw [sub_nonneg, div_le_one hb']; exact hb1
  constructor
  · refine ⟨fun e => if e % 2 = 0 then m - 1 else 0, fun e => by
      by_cases h : e % 2 = 0 <;> simp [h] <;> omega, ?_⟩
    have hm1 : ((m - 1 : ℕ) : ℝ) = m - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have even (e : ℕ) (h : e % 2 = 0) : overlap b (m + ((if (e + 1) % 2 = 0 then m - 1 else 0 : ℕ) : ℝ) -
        ((if e % 2 = 0 then m - 1 else 0 : ℕ) : ℝ)) = 1 - 1 / b := by
      rw [ite_eq_right (by omega : ¬ (e + 1) % 2 = 0), ite_eq_left h, hm1, overlap,
        show (m : ℝ) + ((0 : ℕ) : ℝ) - (m - 1) = 1 by simp, max_eq_left base]
    have odd (e : ℕ) (h : ¬ e % 2 = 0) : overlap b (m + ((if (e + 1) % 2 = 0 then m - 1 else 0 : ℕ) : ℝ) -
        ((if e % 2 = 0 then m - 1 else 0 : ℕ) : ℝ)) = 0 := by
      rw [ite_eq_left (by omega : (e + 1) % 2 = 0), ite_eq_right h, hm1, overlap, max_eq_right]
      rw [sub_nonpos, one_le_div hb']
      push_cast
      linarith
    unfold totalOverlap
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih]
      by_cases h : n % 2 = 0
      · rw [even n h, show (n + 1 + 1) / 2 = (n + 1) / 2 + 1 by omega]; push_cast; ring
      · rw [odd n h, show (n + 1 + 1) / 2 = (n + 1) / 2 by omega, add_zero]
  · rintro _ ⟨S, hS, rfl⟩
    have one (e : ℕ) : overlap b (m + S (e + 1) - S e) ≤ 1 - 1 / b := by
      refine max_le ?_ base
      have : ((S e : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast hS e
      have : (1 : ℝ) / b ≤ (m + S (e + 1) - S e) / b :=
        div_le_div_of_nonneg_right (by linarith [(Nat.cast_nonneg (S (e + 1)) : (0 : ℝ) ≤ _)]) hb'.le
      linarith
    have two (e : ℕ) : overlap b (m + S (e + 1) - S e) + overlap b (m + S (e + 1 + 1) - S (e + 1)) ≤
        1 - 1 / b := by
      rcases le_total (1 - ((m : ℝ) + S (e + 1) - S e) / b) 0 with h | h
      · rw [overlap, max_eq_right h, zero_add]; exact one (e + 1)
      rcases le_total (1 - ((m : ℝ) + S (e + 1 + 1) - S (e + 1)) / b) 0 with h' | h'
      · rw [overlap, overlap, max_eq_right h', add_zero]; exact one e
      rw [overlap, overlap, max_eq_left h, max_eq_left h']
      have h1 : ((S e : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast hS e
      have h2 : (0 : ℝ) ≤ S (e + 1 + 1) := Nat.cast_nonneg _
      have : ((b : ℝ) + 1) / b ≤ ((m : ℝ) + S (e + 1) - S e) / b +
          ((m : ℝ) + S (e + 1 + 1) - S (e + 1)) / b := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by linarith) hb'.le
      rw [add_div, div_self hb'.ne'] at this
      linarith
    unfold totalOverlap
    induction n using Nat.twoStepInduction with
    | zero => simp
    | one => simpa using one 0
    | more n ih _ =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, show (n + 2 + 1) / 2 = (n + 1) / 2 + 1 by omega]
      push_cast
      linarith [two n]

end Collisions

section HighNoise

/-- The constants of the high-noise moment bound. -/
def vConst (s : ℝ) : ℝ := 2 * (exp s - exp (s / 2))
def kConst (s : ℝ) : ℝ := exp (6 * s) - 4 * exp (3 * s) + 6 * exp s - 3
def uConst (k : ℕ) (s : ℝ) : ℝ :=
  (exp s - 1 + (k - 1) * exp s * vConst s) / k ^ 2 +
    3 * √(kConst s) * (1 + 4 * (k - 1) * exp (3 * s)) * √(exp (6 * s) - 1) / k ^ 2

lemma vConst_mono {s t : ℝ} (hs : 0 ≤ s) (h : s ≤ t) : vConst s ≤ vConst t := by
  have e (x : ℝ) : exp x = exp (x / 2) * exp (x / 2) := by rw [← exp_add]; ring_nf
  have h1 : 1 ≤ exp (s / 2) := one_le_exp (by linarith)
  have h2 : exp (s / 2) ≤ exp (t / 2) := exp_le_exp.mpr (by linarith)
  unfold vConst
  rw [e s, e t]
  nlinarith

lemma kConst_mono {s t : ℝ} (hs : 0 ≤ s) (h : s ≤ t) : kConst s ≤ kConst t := by
  have h6 (x : ℝ) : exp (6 * x) = exp x ^ 6 := by rw [← exp_natCast_mul]; norm_num
  have h3 (x : ℝ) : exp (3 * x) = exp x ^ 3 := by rw [← exp_natCast_mul]; norm_num
  unfold kConst
  rw [h6, h6, h3, h3]
  have h1 : 1 ≤ exp s := one_le_exp hs
  have h2 : exp s ≤ exp t := exp_le_exp.mpr h
  set x := exp s
  set y := exp t
  have fac : y ^ 6 - 4 * y ^ 3 + 6 * y - 3 - (x ^ 6 - 4 * x ^ 3 + 6 * x - 3) =
      (y - x) * ((y ^ 2 + x * y + x ^ 2) * (y ^ 3 + x ^ 3 - 4) + 6) := by ring
  have hy : 1 ≤ y := h1.trans h2
  have a1 : 3 ≤ y ^ 2 + x * y + x ^ 2 := by nlinarith
  have a2 : 2 ≤ y ^ 3 + x ^ 3 := by
    have := one_le_pow₀ (n := 3) hy; have := one_le_pow₀ (n := 3) h1; linarith
  have pos : 0 ≤ (y ^ 2 + x * y + x ^ 2) * (y ^ 3 + x ^ 3 - 4) + 6 := by
    set u := x - 1 with hu
    set v := y - 1 with hv
    have hx' : x = u + 1 := by rw [hu]; ring
    have hy' : y = v + 1 := by rw [hv]; ring
    have u0 : 0 ≤ u := by rw [hu]; linarith
    have v0 : 0 ≤ v := by rw [hv]; linarith
    rw [hx', hy']
    ring_nf
    positivity
  nlinarith [mul_nonneg (sub_nonneg.mpr h2) pos]

/-- The high-noise constant is monotone in the per-column energy, for every class size. -/
theorem uConst_mono {k : ℕ} (hk : 0 < k) {s t : ℝ} (hs : 0 ≤ s) (h : s ≤ t) :
    uConst k s ≤ uConst k t := by
  have hk1 : (0 : ℝ) ≤ k - 1 := by rw [sub_nonneg]; exact_mod_cast hk
  have e0 : exp s ≤ exp t := exp_le_exp.mpr h
  have v0 : 0 ≤ vConst s := by
    have := vConst_mono le_rfl hs; simpa [vConst] using this
  unfold uConst
  refine add_le_add (div_le_div_of_nonneg_right ?_ (by positivity))
    (div_le_div_of_nonneg_right ?_ (by positivity))
  · have := mul_le_mul (mul_le_mul_of_nonneg_left e0 hk1) (vConst_mono hs h) v0 (by positivity)
    linarith
  · have a1 : √(kConst s) ≤ √(kConst t) := sqrt_le_sqrt (kConst_mono hs h)
    have a2 : √(exp (6 * s) - 1) ≤ √(exp (6 * t) - 1) :=
      sqrt_le_sqrt (sub_le_sub_right (exp_le_exp.mpr (by linarith)) 1)
    have a3 : 1 + 4 * (k - 1) * exp (3 * s) ≤ 1 + 4 * ((k : ℝ) - 1) * exp (3 * t) :=
      add_le_add_right (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity)) 1
    gcongr

end HighNoise

/-! ## 15. Witness: hiding the order is strictly better than publishing it -/

section Separation

/-- A history-dependent query. The sign of the released label is chosen from the sum of the whole
past transcript. -/
def signQuery (T : ℕ) : Query T 1 Bool fun _ => 1 where
  g _ x h _ := (if 0 ≤ ∑ i, h i then 1 else -1) * (if x then 1 / 2 else -(1 / 2))
  meas _ _ := by
    refine measurable_pi_iff.mpr fun _ => Measurable.mul_const ?_ _
    exact Measurable.ite (measurableSet_le measurable_const
      (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)) measurable_const measurable_const
  radius _ x h := by
    rw [Fintype.sum_unique]
    by_cases h1 : 0 ≤ ∑ i, h i <;> by_cases h2 : x <;> simp [h1, h2]

/-- The query really uses the transcript, from the second round on. -/
theorem signQuery_adaptive {T : ℕ} (j : Fin T) (hj : 0 < j.1) :
    ∃ h h' : Fin (j.1 * 1) → ℝ, (signQuery T).g j true h ≠ (signQuery T).g j true h' := by
  refine ⟨fun _ => 1, fun _ => -1, fun h => ?_⟩
  have h := congrFun h 0
  have h1 : ¬ (0 : ℝ) ≤ ∑ _i : Fin (j.1 * 1), (-1 : ℝ) := by
    simpa using Nat.pos_iff_ne_zero.mp hj
  have h2 : (0 : ℝ) ≤ ∑ _i : Fin (j.1 * 1), (1 : ℝ) := by simp
  simp only [signQuery, ite_eq_right h1, ite_eq_left h2, ite_true] at h
  norm_num at h

variable {T n : ℕ} {Slot : Type} [Fintype Slot] [DecidableEq Slot]
  {F : Matrix (Fin T) (Fin T) ℝ} {τ : Slot → Fin T}

omit [DecidableEq Slot] in
/-- For the sign query a changed slot costs exactly `H_{jj}`, on every transcript. -/
theorem sign_energy (hF : ∀ t j : Fin T, t.1 < j.1 → F t j = 0) {z z' : Slot → Bool} {u : Slot}
    (hz : ∀ v, v ≠ u → z v = z' v) (hu : z u ≠ z' u) (y : Fin (T * 1) → ℝ) :
    Paper17.adaptiveQuadVar 1 (T * 1) (mean F (signQuery T) τ) z z' y =
      √((Fᵀ * F) (τ u) (τ u)) ^ 2 := by
  have h0 : 0 ≤ (Fᵀ * F) (τ u) (τ u) := by
    rw [gram_diag]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [energy_eq hF, sq_sqrt h0, gram_diag]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Fintype.sum_unique, Finset.sum_eq_single u
    (fun v _ hv => by rw [hz v hv, sub_self, mul_zero]) (by simp), mul_pow]
  have : ((signQuery T).g (τ u) (z u) (past (τ u) y) default -
      (signQuery T).g (τ u) (z' u) (past (τ u) y) default) ^ 2 = 1 := by
    have key (c : ℝ) (hc : c ^ 2 = 1) (a b : Bool) (hab : a ≠ b) :
        (c * (if a then 1 / 2 else -(1 / 2)) - c * (if b then 1 / 2 else -(1 / 2))) ^ 2 = 1 := by
      cases a <;> cases b <;> first
        | exact absurd rfl hab
        | (simp only [ite_true, Bool.false_eq_true, ite_false]; linear_combination hc)
    exact key _ (by split_ifs <;> norm_num) _ _ hu
  rw [this, mul_one]

/-- **Exact price of publishing the order.** The disclosed divergence for an adaptive query is the
exact average `|Slot|⁻¹ ∑_u g(H_{uu})` of scalar Gaussian divergences. -/
theorem disclosed_exact [Nonempty (Fin n ≃ Slot)] [Nonempty Slot]
    (hF : ∀ t j : Fin T, t.1 < j.1 → F t j = 0) {x x' : Fin n → Bool} {r : Fin n}
    (hx : ∀ i, i ≠ r → x i = x' i) (hr : x r ≠ x' r) (κ : ℝ) :
    hockey (disclosed F (signQuery T) τ x) (disclosed F (signQuery T) τ x') κ =
      (∑ u, prof (√((Fᵀ * F) (τ u) (τ u))) κ) / Fintype.card Slot := by
  unfold disclosed
  rw [hockey_reveal]
  have e (ω : Fin n ≃ Slot) : hockey (release F (signQuery T) τ (x ∘ ω.symm))
      (release F (signQuery T) τ (x' ∘ ω.symm)) κ = prof (√((Fᵀ * F) (τ (ω r)) (τ (ω r)))) κ :=
    law_exact (mean_measurable F _ τ) (sign_energy hF (u := ω r)
      (fun v hv => hx _ fun h => hv (by rw [← h, Equiv.apply_symm_apply])) (by simpa using hr)) κ
  simp_rw [e]
  exact sum_order r fun u => prof (√((Fᵀ * F) (τ u) (τ u))) κ

/-- **The value of a hidden order, at every threshold.** For any factor of bandwidth `b ≤ k` with
equal column norms `μ > 0`, every adaptive query has hidden divergence at most
`fairBound λ μ μ`, which is strictly below the exact divergence `g(μ²)` of the same mechanism
with its order published. -/
theorem hidden_lt_disclosed {k B b : ℕ} {F : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ}
    [Nonempty (Fin n ≃ Fin (2 * k) × Fin B)] [Nonempty (Fin (2 * k) × Fin B)] (hbk : b ≤ k)
    (hF : Banded b F) {μ : ℝ} (hμ : 0 < μ) (hs : ∀ j, (Fᵀ * F) j j = μ ^ 2) {lam : ℝ}
    (hl : 0 < lam) {x x' : Fin n → Bool} {r : Fin n}
    (hx : ∀ i, i ≠ r → x i = x' i) (hr : x r ≠ x' r) :
    (∀ Q : Query (2 * k) 1 Bool fun _ => 1, hockey (hidden F Q (batch (2 * k) B) x)
      (hidden F Q (batch (2 * k) B) x') lam ≤ fairBound lam μ μ) ∧
    fairBound lam μ μ < prof μ lam ∧
    hockey (disclosed F (signQuery (2 * k)) (batch (2 * k) B) x)
      (disclosed F (signQuery (2 * k)) (batch (2 * k) B) x') lam = prof μ lam := by
  have hadj : HammingAdj x x' := by
    change (Finset.univ.filter fun i => x i ≠ x' i).card ≤ 1
    refine (Finset.card_le_card fun i hi => ?_).trans_eq (Finset.card_singleton r)
    rw [Finset.mem_singleton]
    by_contra h
    exact (Finset.mem_filter.mp hi).2 (hx i h)
  refine ⟨fun Q => half_shuffle hbk hF hμ.le (fun j => by rw [hs]; simp) hl hadj, ?_, ?_⟩
  · have := fairBound_lt hl hμ hμ; linarith
  · rw [disclosed_exact (fun t j h => hF.zero_above h) hx hr]
    simp_rw [hs, sqrt_sq hμ.le]
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_div_cancel_left₀]
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

/-- A four-round factor of bandwidth two whose neighbouring columns overlap. All columns have
norm one. -/
def F4 : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ :=
  !![3 / 5, 0, 0, 0; 4 / 5, 3 / 5, 0, 0; 0, 4 / 5, 3 / 5, 0; 0, 0, 4 / 5, 1]

lemma F4_banded : Banded 2 F4 := by
  intro t j h
  fin_cases t <;> fin_cases j <;> first | exact absurd rfl h | simp

lemma F4_columns (j : Fin (2 * 2)) : (F4ᵀ * F4) j j = 1 ^ 2 := by
  rw [gram_diag]
  change ∑ t : Fin 4, F4 t j ^ 2 = _
  rw [Fin.sum_univ_four]
  fin_cases j <;> simp [F4] <;> norm_num

/-- Neighbouring columns of the witness interact, so it is not independent noise in disguise. -/
theorem F4_overlap : (F4ᵀ * F4) (0 : Fin 4) (1 : Fin 4) = 12 / 25 := by
  rw [Matrix.mul_apply]
  change ∑ t : Fin 4, F4ᵀ 0 t * F4 t 1 = _
  rw [Fin.sum_univ_four]
  simp [F4]; norm_num

/-- Adjacent four-record datasets. -/
def x4 : Fin 4 → Bool := ![true, false, true, false]
def x4' : Fin 4 → Bool := ![false, false, true, false]

instance order4 : Nonempty (Fin 4 ≃ Fin (2 * 2) × Fin 1) := ⟨(Equiv.prodUnique (Fin 4) (Fin 1)).symm⟩
instance slots4 : Nonempty (Fin (2 * 2) × Fin 1) := ⟨(0, 0)⟩

/-- **Witness A.** Four adaptive rounds, bandwidth two, batch size one. At every `ε ≥ 0` the
hidden-order mechanism is `(ε, fairBound e^ε 1 1)`-DP for every adaptive query. Its exact
divergence with the order published is `g_ε(1) = Φ(1/2-ε) - e^ε Φ(-1/2-ε)`, strictly larger. -/
theorem witness_hidden_order {ε : ℝ} (hε : 0 ≤ ε) :
    (∀ Q : Query (2 * 2) 1 Bool fun _ => 1,
      ProbApproxDP (hidden (n := 4) F4 Q (batch (2 * 2) 1)) HammingAdj ε
        (fairBound (exp ε) 1 1)) ∧
    fairBound (exp ε) 1 1 < ExactContinualCountingConstants.analyticDelta 1 ε ∧
    hockey (disclosed F4 (signQuery (2 * 2)) (batch (2 * 2) 1) x4)
      (disclosed F4 (signQuery (2 * 2)) (batch (2 * 2) 1) x4') (exp ε) =
        ExactContinualCountingConstants.analyticDelta 1 ε := by
  obtain ⟨_, h1, h2⟩ := hidden_lt_disclosed (n := 4) (k := 2) (B := 1) le_rfl F4_banded one_pos
    F4_columns (exp_pos ε) (x := x4) (x' := x4') (r := 0)
    (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | rfl) (by simp [x4, x4'])
  rw [prof_closed one_pos] at h1 h2
  exact ⟨fun Q => one_epoch_dp le_rfl F4_banded Q zero_le_one
    (fun j => by rw [F4_columns]; simp) hε, h1, h2⟩

/-- **Negative control 1.** Publishing the order destroys the guarantee. The same mechanism, the
same noise and the same queries fail `(ε, fairBound e^ε 1 1)`-DP at every budget. -/
theorem control_disclosed (ε : ℝ) :
    ¬ ProbApproxDP (disclosed (n := 4) F4 (signQuery (2 * 2)) (batch (2 * 2) 1)) HammingAdj ε
      (fairBound (exp ε) 1 1) := by
  intro h
  obtain ⟨_, h1, h2⟩ := witness_hidden_order h.2.1
  have h3 := (probApproxDP_iff_hockey h.1 h.2.1 h.2.2.1).mp h x4 x4' (by
    change (Finset.univ.filter fun i => x4 i ≠ x4' i).card ≤ 1
    decide)
  rw [h2] at h3
  exact absurd h3 (not_le.mpr h1)

end Separation

/-! ## 16. Negative control: without separation the hidden bound fails -/

section NoSeparation

/-- The plain label query, which ignores the transcript. -/
def labelQuery (T : ℕ) : Query T 1 Bool fun _ => 1 where
  g _ x _ _ := if x then 1 / 2 else -(1 / 2)
  meas _ _ := measurable_const
  radius _ x _ := by
    rw [Fintype.sum_unique]
    by_cases h : x <;> simp [h]

/-- The last coordinate of a transcript whose last mean is constant. -/
lemma law_last {α : Type} {K : ℕ} {q : Drift (K + 1) α} (hq : ∀ k z, Measurable (q k z)) {x : α}
    {c : ℝ} (hc : ∀ h, q (Fin.last K) x h = c) (z : ℝ) :
    (law (K + 1) q x).real {y | z < y (Fin.last K)} = Paper03.stdNormalCDF (c - z) := by
  have hS : MeasurableSet {y : Fin (K + 1) → ℝ | z < y (Fin.last K)} :=
    measurableSet_lt measurable_const (measurable_pi_apply _)
  have hp := law_prob (q := fun k : Fin K => q k.castSucc) (fun k z => hq k.castSucc z) x
  have e : law (K + 1) q x {y | z < y (Fin.last K)} = gaussianReal c 1 (Ioi z) := by
    simp only [law, Paper17.adaptiveGaussKernel]
    rw [Measure.bind_apply hS
      (Paper17.measurable_adaptiveGaussStep 1 K _ (hq (Fin.last K) x)).aemeasurable]
    have h (u : Fin K → ℝ) : (gaussianReal (q (Fin.last K) x u) (Paper17.nnSq 1)).map
        (fun v : ℝ => Fin.snoc (α := fun _ => ℝ) u v) {y | z < y (Fin.last K)} =
        gaussianReal c 1 (Ioi z) := by
      rw [Measure.map_apply (snoc_measurable u) hS, hc]
      have : Paper17.nnSq 1 = 1 := by ext; simp
      rw [this]
      congr 1
      ext v
      simp
    rw [lintegral_congr h, lintegral_const]
    simp only [law] at hp
    simp
  rw [Measure.real, e, ← gauss_tail c z, Measure.real]

/-- Two rounds with overlapping columns `(p,q)` and `(0,μ)`. -/
def F2 (p q μ : ℝ) : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℝ := !![p, 0; q, μ]

instance order2 : Nonempty (Fin 2 ≃ Fin (2 * 1) × Fin 1) := ⟨(Equiv.prodUnique (Fin 2) (Fin 1)).symm⟩
instance slots2 : Nonempty (Fin (2 * 1) × Fin 1) := ⟨(0, 0)⟩

/-- **Negative control 2.** Drop only the separation hypothesis `b ≤ k`. For every budget and
every `μ > 0` there is an invertible two-round factor of bandwidth two, with all column norms
equal to `μ`, whose hidden uniform order violates the bound of `half_shuffle`. -/
theorem control_no_separation {μ lam : ℝ} (hμ : 0 < μ) (hl : 0 < lam) :
    ∃ F : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℝ, IsUnit F.det ∧ Banded 2 F ∧
      (∀ j, (Fᵀ * F) j j = μ ^ 2) ∧ ∃ x x' : Fin 2 → Bool, HammingAdj x x' ∧
      fairBound lam μ μ < hockey (hidden F (labelQuery (2 * 1)) (batch (2 * 1) 1) x)
        (hidden F (labelQuery (2 * 1)) (batch (2 * 1) 1) x') lam := by
  -- the optimal scalar test
  let z := μ / 2 + log lam / μ - μ
  have opt : Paper03.stdNormalCDF (-z) - lam * Paper03.stdNormalCDF (-μ - z) = prof μ lam := by
    conv_rhs => rw [← exp_log hl, prof_closed hμ]
    unfold ExactContinualCountingConstants.analyticDelta
    rw [exp_log hl, show μ / 2 - log lam / μ = -z by simp only [z]; ring,
      show -μ / 2 - log lam / μ = -μ - z by simp only [z]; ring]
  have strict : fairBound lam μ μ < prof μ lam := by have := fairBound_lt hl hμ hμ; linarith
  -- a factor close to the degenerate one
  let ψ : ℝ → ℝ := fun q => Paper03.stdNormalCDF (-(μ - q) / 2 - z) -
    lam * Paper03.stdNormalCDF (-(μ + q) / 2 - z)
  have hψ : Continuous ψ :=
    (Paper03.stdNormalCDF_continuous.comp (by fun_prop)).sub
      (continuous_const.mul (Paper03.stdNormalCDF_continuous.comp (by fun_prop)))
  have hψμ : ψ μ = prof μ lam := by
    rw [← opt]; simp only [ψ]
    rw [show -(μ - μ) / 2 - z = -z by ring, show -(μ + μ) / 2 - z = -μ - z by ring]
  obtain ⟨q, ⟨hq, hq0⟩, hqμ⟩ : ∃ q, (fairBound lam μ μ < ψ q ∧ 0 < q) ∧ q < μ := by
    have h1 : ∀ᶠ q in nhds μ, fairBound lam μ μ < ψ q :=
      hψ.continuousAt.eventually (lt_mem_nhds (by rw [hψμ]; exact strict))
    have h2 : ∀ᶠ q in nhds μ, 0 < q := lt_mem_nhds hμ
    exact (((h1.and h2).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Iio μ ∈ nhdsWithin μ (Iio μ))).exists
  have hp : 0 < μ ^ 2 - q ^ 2 := by nlinarith
  let p := √(μ ^ 2 - q ^ 2)
  have hp0 : 0 < p := sqrt_pos.mpr hp
  have hpq : p ^ 2 + q ^ 2 = μ ^ 2 := by simp only [p]; rw [sq_sqrt hp.le]; ring
  refine ⟨F2 p q μ, ?_, ?_, ?_, ![true, false], ![false, false], ?_, hq.trans_le ?_⟩
  · have : (F2 p q μ).det = p * μ := by
      change Matrix.det !![p, 0; q, μ] = _
      rw [Matrix.det_fin_two_of]; ring
    rw [this]; exact (mul_pos hp0 hμ).ne'.isUnit
  · intro t j h
    fin_cases t <;> fin_cases j <;> first | exact absurd rfl h | simp
  · intro j
    rw [gram_diag]
    change ∑ t : Fin 2, F2 p q μ t j ^ 2 = _
    rw [Fin.sum_univ_two]
    fin_cases j <;> simp [F2, hpq]
  · change (Finset.univ.filter fun i => (![true, false] : Fin 2 → Bool) i ≠ ![false, false] i).card ≤ 1
    decide
  · -- test the second coordinate only
    have hm (z : Fin (2 * 1) × Fin 1 → Bool) (h) :
        mean (F2 p q μ) (labelQuery (2 * 1)) (batch (2 * 1) 1) (Fin.last 1) z h =
          q * (if z (0, 0) then 1 / 2 else -(1 / 2)) + μ * (if z (1, 0) then 1 / 2 else -(1 / 2)) := by
      unfold mean
      rw [Fintype.sum_prod_type]
      change ∑ t : Fin 2, _ = _
      rw [Fin.sum_univ_two, Fintype.sum_unique, Fintype.sum_unique]
      rfl
    have hr (z' : Fin (2 * 1) × Fin 1 → Bool) : (release (F2 p q μ) (labelQuery (2 * 1))
        (batch (2 * 1) 1) z').real {y | z < y (Fin.last 1)} = Paper03.stdNormalCDF
          (q * (if z' (0, 0) then 1 / 2 else -(1 / 2)) +
            μ * (if z' (1, 0) then 1 / 2 else -(1 / 2)) - z) :=
      law_last (K := 1) (mean_measurable (T := 2 * 1) (d := 1) (F2 p q μ) (labelQuery (2 * 1))
        (batch (2 * 1) 1)) (hm z') z
    have hS : MeasurableSet {y : Fin (2 * 1 * 1) → ℝ | z < y (Fin.last 1)} :=
      measurableSet_lt measurable_const (measurable_pi_apply _)
    refine le_trans ?_ (le_hockey _ _ lam hS)
    unfold hidden
    rw [avg_real, avg_real]
    have hc : (0 : ℝ) < Fintype.card (Fin 2 ≃ Fin (2 * 1) × Fin 1) := by
      exact_mod_cast Fintype.card_pos
    refine sub_le_sub ?_ (le_of_eq ?_)
    · rw [le_div_iff₀ hc, mul_comm, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
      refine Finset.sum_le_sum fun ω _ => ?_
      rw [hr]
      refine Paper03.stdNormalCDF_strictMono.monotone ?_
      have hne : ω.symm (0, 0) ≠ ω.symm (1, 0) := fun h => by
        have := ω.symm.injective h; simp at this
      have two (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      rcases two (ω.symm (0, 0)) with h0 | h0 <;> rcases two (ω.symm (1, 0)) with h1 | h1
      · exact absurd (h0.trans h1.symm) hne
      · simp [h0, h1]; linarith
      · simp [h0, h1]; linarith
      · exact absurd (h0.trans h1.symm) hne
    · have e (ω : Fin 2 ≃ Fin (2 * 1) × Fin 1) : (release (F2 p q μ) (labelQuery (2 * 1))
          (batch (2 * 1) 1) (![false, false] ∘ ω.symm)).real {y | z < y (Fin.last 1)} =
          Paper03.stdNormalCDF (-(μ + q) / 2 - z) := by
        rw [hr]
        have hf (i : Fin 2) : (![false, false] : Fin 2 → Bool) i = false := by
          fin_cases i <;> rfl
        congr 1
        simp [hf]; ring
      simp_rw [e]
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_div_cancel_left₀ _ hc.ne']

end NoSeparation

/-! ## 17. Independent noise under a hidden order -/

section Spike
variable {T d B n : ℕ} {X : Type}

/-- A query that reads the binary label at the single time `j`. -/
def spike (hd : 0 < d) (ρ : X → Bool) (j : Fin T) : Query T d X fun _ => 1 where
  g t x _ a := if t = j then if a = ⟨0, hd⟩ then if ρ x then 1 / 2 else -(1 / 2) else 0 else 0
  meas _ _ := measurable_const
  radius t x _ := by
    rw [Finset.sum_eq_single ⟨0, hd⟩ (fun a _ ha => by simp [ha]) (by simp)]
    by_cases h : t = j <;> by_cases h' : ρ x <;> simp [h, h']

/-- Means of the spike experiment, indexed by the total label at time `j`. -/
def spikeDrift (hd : 0 < d) (F : Matrix (Fin T) (Fin T) ℝ) (j : Fin T) : Drift (T * d) ℝ :=
  fun k v _ => if k.modNat = ⟨0, hd⟩ then F k.divNat j * v else 0

lemma spike_release (hd : 0 < d) (F : Matrix (Fin T) (Fin T) ℝ) (ρ : X → Bool) (j : Fin T)
    (z : Fin T × Fin B → X) : release F (spike hd ρ j) (batch T B) z =
      law _ (spikeDrift hd F j) (∑ b, if ρ (z (j, b)) then (1 / 2 : ℝ) else -(1 / 2)) := by
  refine law_congr fun k h => ?_
  unfold mean spikeDrift spike
  rw [Fintype.sum_prod_type, Finset.sum_eq_single j (fun t _ ht => by simp [ht]) (by simp)]
  by_cases hk : k.modNat = ⟨0, hd⟩
  · simp [hk, Finset.mul_sum]
  · simp [hk]

lemma spike_exact (hd : 0 < d) (F : Matrix (Fin T) (Fin T) ℝ) (j : Fin T) {v v' : ℝ}
    (hv : v - v' = 1) (κ : ℝ) : hockey (law _ (spikeDrift hd F j) v)
      (law _ (spikeDrift hd F j) v') κ = prof (√((Fᵀ * F) j j)) κ := by
  refine law_exact (fun k z => measurable_const) (fun h => ?_) κ
  have h0 : 0 ≤ (Fᵀ * F) j j := by
    rw [gram_diag]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [sq_sqrt h0, gram_diag, Paper17.adaptiveQuadVar]
  change ∑ k : Fin (T * d), (((if k.modNat = ⟨0, hd⟩ then F k.divNat j * v else 0) -
    (if k.modNat = ⟨0, hd⟩ then F k.divNat j * v' else 0)) / 1) ^ 2 = _
  simp only [div_one]
  rw [sum_coords fun (t : Fin T) (a : Fin d) => ((if a = ⟨0, hd⟩ then F t j * v else 0) -
    (if a = ⟨0, hd⟩ then F t j * v' else 0)) ^ 2]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_eq_single ⟨0, hd⟩ (fun a _ ha => by simp [ha]) (by simp)]
  simp only [ite_true]
  rw [← mul_sub, hv, mul_one]

/-- **One-time test for one epoch.** Every hidden-order mechanism that is `(ε,δ)`-DP for all
queries satisfies `g_{ε + log T}(H_jj) ≤ T δ` at each time, whatever its accountant. -/
theorem one_time_test [DecidableEq X] [Nontrivial X] [Nonempty (Fin n ≃ Fin T × Fin B)]
    [Nonempty (Fin T × Fin B)] (hd : 0 < d) {F : Matrix (Fin T) (Fin T) ℝ} {ε δ : ℝ}
    (hdp : ∀ Q : Query T d X fun _ => 1,
      ProbApproxDP (hidden (n := n) F Q (batch T B)) HammingAdj ε δ) (j : Fin T) :
    prof (√((Fᵀ * F) j j)) (exp (ε + log T)) ≤ T * δ := by
  classical
  obtain ⟨a, c, hac⟩ := exists_pair_ne X
  let ρ : X → Bool := fun x => decide (x = a)
  have ha : ρ a = true := by simp [ρ]
  have hc : ρ c = false := by simp [ρ, hac.symm]
  obtain ⟨s⟩ := ‹Nonempty (Fin T × Fin B)›
  have : Nonempty (Fin T × Fin B) := ⟨s⟩
  obtain ⟨o⟩ := ‹Nonempty (Fin n ≃ Fin T × Fin B)›
  have : Nonempty (Fin n ≃ Fin T × Fin B) := ⟨o⟩
  let r := o.symm s
  have hT : (0 : ℝ) < T := by exact_mod_cast j.pos
  have hB : (B : ℝ) ≠ 0 := by exact_mod_cast s.2.pos.ne'
  have hp (v : ℝ) : IsProbabilityMeasure (law _ (spikeDrift hd F j) v) :=
    law_prob (fun k z => measurable_const) v
  let v₀ : ℝ := ∑ _b : Fin B, -(1 / 2)
  have h := hdp (spike hd ρ j)
  have h := (probApproxDP_iff_hockey h.1 h.2.1 h.2.2.1).mp h _ _ (probe_adj r a c)
  have null : hidden F (spike hd ρ j) (batch T B) (fun _ : Fin n => c) =
      law _ (spikeDrift hd F j) v₀ := by
    have e (ω : Fin n ≃ Fin T × Fin B) : release F (spike hd ρ j) (batch T B)
        ((fun _ : Fin n => c) ∘ ω.symm) = law _ (spikeDrift hd F j) v₀ := by
      rw [spike_release]; simp [hc, v₀]
    unfold hidden
    simp_rw [e]
    ext S _
    rw [← ofReal_measureReal, ← ofReal_measureReal (μ := law _ (spikeDrift hd F j) v₀), avg_real]
    simp
  rw [null] at h
  let P₁ := law _ (spikeDrift hd F j) (v₀ + 1)
  have hcard : (1 / T : ℝ) * Fintype.card (Fin n ≃ Fin T × Fin B) ≤
      (Finset.univ.filter fun ω : Fin n ≃ Fin T × Fin B => (ω r).1 = j).card := by
    have h := sum_order r fun u : Fin T × Fin B => if u.1 = j then (1 : ℝ) else 0
    have hO : (Fintype.card (Fin n ≃ Fin T × Fin B) : ℝ) ≠ 0 := by simp
    rw [div_eq_iff hO] at h
    have hs : ∑ u : Fin T × Fin B, (if u.1 = j then (1 : ℝ) else 0) = B := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
      simp
    rw [hs, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
    rw [Finset.card_filter]
    push_cast at h ⊢
    rw [h]
    refine mul_le_mul_of_nonneg_right (le_of_eq ?_) (by positivity)
    field_simp
  have same (ω : Fin n ≃ Fin T × Fin B) (hω : (ω r).1 = j) : release F (spike hd ρ j) (batch T B)
      (Function.update (fun _ => c) r a ∘ ω.symm) = P₁ := by
    rw [spike_release]
    change law _ _ _ = law _ _ _
    congr 1
    rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Finset.sum_eq_single (ω r).2]
    · have : ω.symm (j, (ω r).2) = r := by rw [← hω]; simp
      simp only [Function.comp_apply, this, Function.update_self, ha, ite_true]
      norm_num
    · intro b _ hb
      have : ω.symm (j, b) ≠ r := fun h => hb (by rw [← h]; simp)
      simp [Function.update_of_ne this, hc]
    · simp
  have h := (component_test (fun ω : Fin n ≃ Fin T × Fin B => release F (spike hd ρ j) (batch T B)
    (Function.update (fun _ => c) r a ∘ ω.symm)) (P₁ := P₁) (Q := law _ (spikeDrift hd F j) v₀)
    (a := exp ε) (one_div_pos.mpr hT) _ (fun ω hω => same ω (Finset.mem_filter.mp hω).2)
    hcard Fintype.card_pos).trans h
  rw [spike_exact hd F j (by ring), show exp ε / (1 / T) = exp (ε + log T) by
    rw [exp_add, exp_log hT, div_div_eq_mul_div, div_one], one_div, inv_mul_le_iff₀ hT] at h
  exact h

end Spike

/-! ## 18. Certified Gaussian tails -/

section Tails
open Paper17 (stdNormalPDF stdNormalCDF)

lemma tail_deriv (t : ℝ) : HasDerivAt (fun t => stdNormalCDF (-t)) (-stdNormalPDF t) t := by
  have h := (Paper17.hasDerivAt_stdNormalCDF (-t)).comp t (hasDerivAt_neg t)
  rw [Paper17.stdNormalPDF_neg, mul_neg_one] at h
  exact h

lemma pdf_deriv (t : ℝ) : HasDerivAt stdNormalPDF (-t * stdNormalPDF t) t := by
  have e : stdNormalPDF = fun x : ℝ => (√(2 * π))⁻¹ * exp (-x ^ 2 / 2) :=
    funext Paper17.stdNormalPDF_eq
  rw [e]
  have h := ((((hasDerivAt_id' t).fun_pow 2).fun_neg.div_const 2).exp).const_mul (√(2 * π))⁻¹
  refine h.congr_deriv ?_
  simp; ring

lemma tail_lim : Filter.Tendsto (fun t => stdNormalCDF (-t)) Filter.atTop (nhds 0) :=
  Paper17.stdNormalCDF_tendsto_atBot.comp Filter.tendsto_neg_atTop_atBot

lemma pdf_le_one (t : ℝ) : stdNormalPDF t ≤ 1 := by
  rw [Paper17.stdNormalPDF_eq]
  have h1 : (√(2 * π))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_sqrt.mpr (by linarith [pi_gt_three]))
  have h2 : exp (-t ^ 2 / 2) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
  exact (mul_le_mul h1 h2 (exp_pos _).le zero_le_one).trans_eq (one_mul 1)

/-- A function with negative slope and limit zero at infinity is nonnegative. -/
lemma nonneg_of_decreasing {f f' : ℝ → ℝ} {a : ℝ} (hf : ∀ t, a ≤ t → HasDerivAt f (f' t) t)
    (hn : ∀ t, a ≤ t → f' t ≤ 0) (hl : Filter.Tendsto f Filter.atTop (nhds 0)) : 0 ≤ f a := by
  have anti : AntitoneOn f (Ici a) := antitoneOn_of_deriv_nonpos (convex_Ici a)
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hf t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    fun t ht => by rw [(hf t (interior_subset ht)).deriv]; exact hn t (interior_subset ht)
  exact le_of_tendsto hl ((Filter.eventually_ge_atTop a).mono fun t ht =>
    anti (mem_Ici.mpr le_rfl) ht ht)

lemma small_lim {f : ℝ → ℝ} (h0 : ∀ t, 1 ≤ t → 0 ≤ f t) (h1 : ∀ t, 1 ≤ t → f t ≤ 1 / t) :
    Filter.Tendsto f Filter.atTop (nhds 0) := by
  have h : Filter.Tendsto (fun t : ℝ => 1 / t) Filter.atTop (nhds 0) := by
    simpa using tendsto_inv_atTop_zero (𝕜 := ℝ)
  exact squeeze_zero' ((Filter.eventually_ge_atTop 1).mono h0)
    ((Filter.eventually_ge_atTop 1).mono h1) h

/-- Mills bound from above. -/
theorem tail_upper {t : ℝ} (ht : 0 < t) : stdNormalCDF (-t) ≤ stdNormalPDF t / t := by
  rw [← sub_nonneg]
  refine nonneg_of_decreasing (f := fun t => stdNormalPDF t / t - stdNormalCDF (-t))
    (f' := fun t => -(stdNormalPDF t / t ^ 2)) (fun s hs => ?_) (fun s _ => ?_) ?_
  · have hs0 : s ≠ 0 := (ht.trans_le hs).ne'
    refine (((pdf_deriv s).fun_div (hasDerivAt_id' s) hs0).fun_sub (tail_deriv s)).congr_deriv ?_
    field_simp
    ring
  · have := (Paper17.stdNormalPDF_pos s).le
    exact neg_nonpos.mpr (by positivity)
  · have h := (small_lim (f := fun t => stdNormalPDF t / t)
      (fun s hs => div_nonneg (Paper17.stdNormalPDF_pos s).le (by linarith))
      fun s hs => div_le_div_of_nonneg_right (pdf_le_one s) (by linarith)).sub tail_lim
    simpa using h

/-- Mills bound from below. -/
theorem tail_lower (t : ℝ) :
    stdNormalPDF t * (t / (1 + t ^ 2)) ≤ stdNormalCDF (-t) := by
  rw [← sub_nonneg]
  refine nonneg_of_decreasing
    (f := fun t => stdNormalCDF (-t) - stdNormalPDF t * (t / (1 + t ^ 2)))
    (f' := fun t => -(2 * stdNormalPDF t / (1 + t ^ 2) ^ 2)) (fun s _ => ?_) (fun s _ => ?_) ?_
  · have hs : 1 + s ^ 2 ≠ 0 := by positivity
    have h1 := (hasDerivAt_id' s).fun_div (((hasDerivAt_id' s).fun_pow 2).const_add 1) hs
    refine ((tail_deriv s).fun_sub ((pdf_deriv s).fun_mul h1)).congr_deriv ?_
    field_simp
    ring
  · have := (Paper17.stdNormalPDF_pos s).le
    exact neg_nonpos.mpr (by positivity)
  · have h := tail_lim.sub (small_lim (f := fun t => stdNormalPDF t * (t / (1 + t ^ 2)))
      (fun s hs => mul_nonneg (Paper17.stdNormalPDF_pos s).le
        (div_nonneg (by linarith) (by positivity))) fun s hs => by
        refine (mul_le_of_le_one_left (div_nonneg (by linarith) (by positivity))
          (pdf_le_one s)).trans ?_
        rw [div_le_div_iff₀ (by positivity) (by linarith)]
        nlinarith)
    simpa using h

/-- The profile with one density factored out. With `t = a/μ - μ/2` both tails share the density
`φ(t)`, since `e^a φ(t+μ) = φ(t)`. -/
lemma prof_tails {μ : ℝ} (hμ : 0 < μ) (a : ℝ) : prof μ (exp a) =
    stdNormalCDF (-(a / μ - μ / 2)) - exp a * stdNormalCDF (-(a / μ + μ / 2)) := by
  rw [prof_closed hμ]
  unfold ExactContinualCountingConstants.analyticDelta
  rw [show μ / 2 - a / μ = -(a / μ - μ / 2) by ring, show -μ / 2 - a / μ = -(a / μ + μ / 2) by ring]
  rfl

lemma pdf_shift {μ : ℝ} (hμ : 0 < μ) (a : ℝ) :
    exp a * stdNormalPDF (a / μ + μ / 2) = stdNormalPDF (a / μ - μ / 2) := by
  rw [Paper17.stdNormalPDF_eq, Paper17.stdNormalPDF_eq, mul_left_comm, ← exp_add]
  congr 2
  field_simp
  ring

/-- Certified upper bound for the profile. -/
theorem prof_upper {μ a : ℝ} (hμ : 0 < μ) (ht : 0 < a / μ - μ / 2) : prof μ (exp a) ≤
    stdNormalPDF (a / μ - μ / 2) * (1 / (a / μ - μ / 2) -
      (a / μ + μ / 2) / (1 + (a / μ + μ / 2) ^ 2)) := by
  have h1 := tail_upper ht
  have h2 := mul_le_mul_of_nonneg_left (tail_lower (a / μ + μ / 2))
    (exp_pos a).le
  rw [← mul_assoc, pdf_shift hμ] at h2
  rw [prof_tails hμ, mul_sub, mul_one_div]
  linarith

/-- Certified lower bound for the profile. -/
theorem prof_lower_tail {μ a : ℝ} (hμ : 0 < μ) (hs : 0 < a / μ + μ / 2) :
    stdNormalPDF (a / μ - μ / 2) * ((a / μ - μ / 2) / (1 + (a / μ - μ / 2) ^ 2) -
      1 / (a / μ + μ / 2)) ≤ prof μ (exp a) := by
  have h1 := tail_lower (a / μ - μ / 2)
  have h2 := mul_le_mul_of_nonneg_left (tail_upper hs)
    (exp_pos a).le
  rw [← mul_div_assoc, pdf_shift hμ] at h2
  rw [prof_tails hμ, mul_sub, mul_one_div]
  linarith

end Tails

/-! ## 19. Witness: bandwidth four beats every independent noise at `(8, 10⁻⁶)`

Eight batches, ordinary prefix sums, one hidden uniform order. All numbers below are proved. -/

section Banded

attribute [local irreducible] errorSq

lemma norm_const_bounds : (3984 / 10000 : ℝ) ≤ (√(2 * π))⁻¹ ∧ (√(2 * π))⁻¹ ≤ 2 / 5 := by
  have h0 : 0 < √(2 * π) := sqrt_pos.mpr (by positivity)
  constructor
  · rw [le_inv_comm₀ (by norm_num) h0, sqrt_le_left (by norm_num)]
    have := pi_lt_d4
    norm_num; linarith
  · rw [inv_le_comm₀ h0 (by norm_num)]
    refine le_sqrt_of_sq_le ?_
    have := pi_gt_d4
    norm_num; linarith

/-- The disclosed Gaussian certificate at shift `38/25`. -/
theorem certificate_upper : prof (38 / 25) (exp 8) ≤ 1 / 10 ^ 6 := by
  have h := prof_upper (μ := 38 / 25) (a := 8) (by norm_num) (by norm_num)
  refine h.trans ?_
  have he : exp (-(8 / (38 / 25) - 38 / 25 / 2) ^ 2 / 2 : ℝ) ≤ 1 / 25000 := by
    have e1 : (2.7182818283 : ℝ) ^ 10 ≤ exp 10 := by
      have : exp (10 : ℝ) = exp 1 ^ 10 := by rw [← exp_natCast_mul]; norm_num
      rw [this]; exact pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 10
    have e2 : (1.139 : ℝ) ≤ exp 0.139 := by have := add_one_le_exp (0.139 : ℝ); linarith
    have e3 : (25000 : ℝ) ≤ exp 10.139 := by
      rw [show (10.139 : ℝ) = 10 + 0.139 by norm_num, exp_add]
      exact le_trans (by norm_num) (mul_le_mul e1 e2 (by norm_num) (exp_pos _).le)
    calc _ ≤ exp (-10.139 : ℝ) := exp_le_exp.mpr (by norm_num)
      _ = (exp 10.139)⁻¹ := exp_neg _
      _ ≤ _ := by rw [one_div]; exact inv_anti₀ (by norm_num) e3
  have hd : Paper17.stdNormalPDF (8 / (38 / 25) - 38 / 25 / 2) ≤ 2 / 5 * (1 / 25000) := by
    rw [Paper17.stdNormalPDF_eq]
    exact mul_le_mul norm_const_bounds.2 he (exp_pos _).le (by norm_num)
  refine (mul_le_mul_of_nonneg_right hd (by norm_num)).trans ?_
  norm_num

/-- A shift `1003/500` fails the necessary one-time test for eight slots. -/
theorem certificate_lower : 8 * (1 / 10 ^ 6) < prof (1003 / 500) (exp (8 + log 8)) := by
  have hlog : log 8 ≤ 2.0795 := by
    have : log (8 : ℝ) = 3 * log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]; norm_num
    have := log_two_lt_d9
    linarith
  refine lt_of_lt_of_le ?_ (prof_antitone _ (exp_le_exp.mpr (add_le_add_right hlog 8)))
  refine lt_of_lt_of_le ?_ (prof_lower_tail (by norm_num) (by norm_num))
  have he : 3 / 10000 ≤ exp (-((8 + 2.0795) / (1003 / 500) - 1003 / 500 / 2) ^ 2 / 2 : ℝ) := by
    have e1 : exp 8 ≤ (2.7182818286 : ℝ) ^ 8 := by
      have : exp (8 : ℝ) = exp 1 ^ 8 := by rw [← exp_natCast_mul]; norm_num
      rw [this]; exact pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 8
    have e2 : exp 0.087 ≤ (1.0953 : ℝ) := by
      have h := add_one_le_exp (-0.087 : ℝ)
      rw [exp_neg] at h
      have h0 := exp_pos (0.087 : ℝ)
      rw [le_inv_comm₀ (by norm_num) h0] at h
      exact h.trans (by norm_num)
    have e3 : exp 8.087 ≤ (10000 / 3 : ℝ) := by
      rw [show (8.087 : ℝ) = 8 + 0.087 by norm_num, exp_add]
      exact (mul_le_mul e1 e2 (exp_pos _).le (by norm_num)).trans (by norm_num)
    calc (3 / 10000 : ℝ) ≤ (exp 8.087)⁻¹ := by
          rw [le_inv_comm₀ (by norm_num) (exp_pos _)]; exact e3.trans (by norm_num)
      _ = exp (-8.087) := (exp_neg _).symm
      _ ≤ _ := exp_le_exp.mpr (by norm_num)
  have hd : 3984 / 10000 * (3 / 10000) ≤
      Paper17.stdNormalPDF ((8 + 2.0795) / (1003 / 500) - 1003 / 500 / 2) := by
    rw [Paper17.stdNormalPDF_eq]
    exact mul_le_mul norm_const_bounds.1 he (by norm_num) (by positivity)
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right hd (by norm_num))
  norm_num

/-- Integer form of the factor. Two diagonal blocks of size four. -/
def M8 : Matrix (Fin (2 * 4)) (Fin (2 * 4)) ℤ :=
  !![35, 0, 0, 0, 0, 0, 0, 0; 24, 39, 0, 0, 0, 0, 0, 0; 16, 20, 40, 0, 0, 0, 0, 0;
    21, 24, 30, 50, 0, 0, 0, 0; 0, 0, 0, 0, 41, 0, 0, 0; 0, 0, 0, 0, 23, 44, 0, 0;
    0, 0, 0, 0, 15, 21, 47, 0; 0, 0, 0, 0, 8, 11, 17, 50]

/-- Integer form of its inverse, up to the factor `1157356200`. -/
def N8 : Matrix (Fin (2 * 4)) (Fin (2 * 4)) ℤ :=
  !![33067320, 0, 0, 0, 0, 0, 0, 0; -20349120, 29675800, 0, 0, 0, 0, 0, 0;
    -3052368, -14837900, 28933905, 0, 0, 0, 0, 0;
    -2289276, -5341644, -17360343, 23147124, 0, 0, 0, 0; 0, 0, 0, 0, 28228200, 0, 0, 0;
    0, 0, 0, 0, -14755650, 26303550, 0, 0; 0, 0, 0, 0, -2416050, -11752650, 24624600, 0;
    0, 0, 0, 0, -448812, -1790880, -8372364, 23147124]

def P8 : Matrix (Fin (2 * 4)) (Fin (2 * 4)) ℤ := fun t j => if j ≤ t then 1 else 0

/-- The ordinary prefix-sum workload. -/
def prefix8 : Matrix (Fin (2 * 4)) (Fin (2 * 4)) ℝ := P8.map (Int.castRingHom ℝ)

lemma prefix8_apply (t j : Fin (2 * 4)) : prefix8 t j = if j ≤ t then 1 else 0 := by
  by_cases h : j ≤ t <;> simp [prefix8, P8, h]

/-- The bandwidth-four whitened factor, column norms at most `38/25`. -/
def F8 : Matrix (Fin (2 * 4)) (Fin (2 * 4)) ℝ := (19 / 625 : ℝ) • M8.map (Int.castRingHom ℝ)

lemma F8_banded : Banded 4 F8 := by
  have h : ∀ t j : Fin (2 * 4), M8 t j ^ 2 = 0 ∨ (j.1 ≤ t.1 ∧ t.1 < j.1 + 4) := by decide +kernel
  intro t j h0
  refine (h t j).resolve_left fun h1 => h0 ?_
  simp [F8, pow_eq_zero_iff two_ne_zero |>.mp h1]

lemma F8_columns (j : Fin (2 * 4)) : (F8ᵀ * F8) j j ≤ (38 / 25) ^ 2 := by
  have h : ∀ j : Fin (2 * 4), ∑ t, M8 t j ^ 2 ≤ 2500 := by decide +kernel
  have h1 : ((∑ t, M8 t j ^ 2 : ℤ) : ℝ) ≤ 2500 := by exact_mod_cast h j
  rw [gram_diag]
  have e : ∑ t, F8 t j ^ 2 = (19 / 625) ^ 2 * ((∑ t, M8 t j ^ 2 : ℤ) : ℝ) := by
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by simp [F8, mul_pow]
  rw [e]
  linarith

lemma F8_right_inv : F8 * ((625 / 19 / 1157356200 : ℝ) • N8.map (Int.castRingHom ℝ)) = 1 := by
  have h : ∀ i j, (M8 * N8) i j = if i = j then 1157356200 else 0 := by decide +kernel
  have h1 : M8.map (Int.castRingHom ℝ) * N8.map (Int.castRingHom ℝ) =
      (1157356200 : ℝ) • (1 : Matrix (Fin (2 * 4)) (Fin (2 * 4)) ℝ) := by
    rw [← Matrix.map_mul]
    ext i j
    rw [Matrix.map_apply, h, Matrix.smul_apply, Matrix.one_apply]
    by_cases hij : i = j <;> simp [hij]
  rw [F8, Matrix.smul_mul, Matrix.mul_smul, h1, smul_smul, smul_smul]
  norm_num

/-- The exact error of the banded factor on prefix sums. -/
theorem F8_error : errorSq prefix8 F8 =
    (625 / 19 / 1157356200) ^ 2 * 11044090637604925 := by
  have h : ∑ s, ∑ t, (P8 * N8) s t ^ 2 = 11044090637604925 := by decide +kernel
  rw [errorSq, Matrix.inv_eq_right_inv F8_right_inv, Matrix.mul_smul, prefix8, ← Matrix.map_mul]
  have h1 : ((∑ s, ∑ t, (P8 * N8) s t ^ 2 : ℤ) : ℝ) = 11044090637604925 := by rw [h]; norm_num
  rw [← h1]
  push_cast
  simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, mul_pow]; rfl

lemma prefix8_gram : ∑ i, (prefix8ᵀ * prefix8) i i = 36 := by
  have h : ∑ i, ∑ t, P8 t i ^ 2 = 36 := by decide +kernel
  have h1 : ((∑ i, ∑ t, P8 t i ^ 2 : ℤ) : ℝ) = 36 := by rw [h]; norm_num
  rw [← h1]
  push_cast
  exact Finset.sum_congr rfl fun i _ => by rw [gram_diag]; rfl

variable {n B d : ℕ} {X : Type} [DecidableEq X]
  [Nonempty (Fin n ≃ Fin (2 * 4) × Fin B)] [Nonempty (Fin (2 * 4) × Fin B)]

/-- The banded factor meets the budget for every adaptive query. -/
theorem banded_private (Q : Query (2 * 4) d X fun _ => 1) :
    ProbApproxDP (hidden (n := n) F8 Q (batch (2 * 4) B)) HammingAdj 8 (1 / 10 ^ 6) := by
  refine loosen (one_epoch_dp (k := 4) le_rfl F8_banded Q (μ := 38 / 25) (by norm_num)
    (fun j => by simpa using F8_columns j) (by norm_num)) ?_
  have := fairBound_lt (exp_pos 8) (show (0 : ℝ) < 38 / 25 by norm_num)
    (show (0 : ℝ) < 38 / 25 by norm_num)
  linarith [certificate_upper]

/-- Constant independent noise with the same certificate also meets the budget. The class of
competitors is nonempty. -/
theorem independent_private (Q : Query (2 * 4) d X fun _ => 1) :
    ProbApproxDP (hidden (n := n) (Matrix.diagonal fun _ => (38 / 25 : ℝ)) Q (batch (2 * 4) B))
      HammingAdj 8 (1 / 10 ^ 6) := by
  refine loosen (one_epoch_dp (k := 4) (b := 4) le_rfl (fun t j h => ?_) Q (μ := 38 / 25)
    (by norm_num) (fun j => by simp [sq]) (by norm_num)) ?_
  · have : t = j := by by_contra h'; exact h (Matrix.diagonal_apply_ne _ h')
    subst this; omega
  · have := fairBound_lt (exp_pos 8) (show (0 : ℝ) < 38 / 25 by norm_num)
      (show (0 : ℝ) < 38 / 25 by norm_num)
    linarith [certificate_upper]

/-- Any hidden independent noise at this budget has every precision at most `(1003/500)²`. -/
theorem independent_cap [Nontrivial X] (hd : 0 < d) {f : Fin (2 * 4) → ℝ}
    (hdp : ∀ Q : Query (2 * 4) d X fun _ => 1, ProbApproxDP
      (hidden (n := n) (Matrix.diagonal f) Q (batch (2 * 4) B)) HammingAdj 8 (1 / 10 ^ 6))
    (j : Fin (2 * 4)) : f j ^ 2 ≤ (1003 / 500) ^ 2 := by
  by_contra! h
  have h1 := one_time_test hd hdp j
  have e : ((Matrix.diagonal f)ᵀ * Matrix.diagonal f) j j = f j ^ 2 := by simp [sq]
  rw [e] at h1
  have h2 := prof_sqrt_mono (by norm_num) h.le (8 + log 8)
  rw [sqrt_sq (by norm_num)] at h2
  have h3 := certificate_lower
  push_cast at h1
  norm_num at h1 h2 h3
  linarith

lemma F8_error_lt : errorSq prefix8 F8 < 36 / (1003 / 500) ^ 2 := by rw [F8_error]; norm_num

/-- The resulting error floor for hidden independent noise. -/
theorem independent_error [Nontrivial X] (hd : 0 < d) {f : Fin (2 * 4) → ℝ} (hf : ∀ i, f i ≠ 0)
    (hdp : ∀ Q : Query (2 * 4) d X fun _ => 1, ProbApproxDP
      (hidden (n := n) (Matrix.diagonal f) Q (batch (2 * 4) B)) HammingAdj 8 (1 / 10 ^ 6)) :
    36 / (1003 / 500) ^ 2 ≤ errorSq prefix8 (Matrix.diagonal f) := by
  have hW (i) : 0 ≤ (prefix8ᵀ * prefix8) i i := by
    rw [gram_diag]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [errorSq_diagonal _ hf, ← prefix8_gram, Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_left (hW i) ?_
    (independent_cap hd hdp i)
  have := hf i; positivity

/-- **Witness B.** At `(ε,δ) = (8, 10⁻⁶)` and for eight-batch prefix sums under one hidden uniform
order, the explicit factor `F8` of bandwidth four is private for every adaptive query, and its
error is strictly below that of every invertible diagonal design that is private at the same
budget, however that design is accounted for. -/
theorem witness_banded_beats_independent [Nontrivial X] (hd : 0 < d) :
    Banded 4 F8 ∧ IsUnit F8.det ∧
    (∀ Q : Query (2 * 4) d X fun _ => 1,
      ProbApproxDP (hidden (n := n) F8 Q (batch (2 * 4) B)) HammingAdj 8 (1 / 10 ^ 6)) ∧
    ∀ f : Fin (2 * 4) → ℝ, (∀ i, f i ≠ 0) →
      (∀ Q : Query (2 * 4) d X fun _ => 1, ProbApproxDP
        (hidden (n := n) (Matrix.diagonal f) Q (batch (2 * 4) B)) HammingAdj 8 (1 / 10 ^ 6)) →
      errorSq prefix8 F8 < errorSq prefix8 (Matrix.diagonal f) := by
  exact ⟨F8_banded, Matrix.isUnit_det_of_right_inverse F8_right_inv, banded_private,
    fun f hf hdp => F8_error_lt.trans_le (independent_error hd hf hdp)⟩

/-- **Negative control 3.** Independent noise tuned to the error of the banded factor loses the
guarantee. Constant precision `(201/100)²` has error at most that of `F8`, and some query then
breaks `(8, 10⁻⁶)`-DP. -/
theorem control_independent [Nontrivial X] (hd : 0 < d) :
    errorSq prefix8 (Matrix.diagonal fun _ => (201 / 100 : ℝ)) ≤ errorSq prefix8 F8 ∧
    ¬ ∀ Q : Query (2 * 4) d X fun _ => 1, ProbApproxDP
      (hidden (n := n) (Matrix.diagonal fun _ => (201 / 100 : ℝ)) Q (batch (2 * 4) B))
        HammingAdj 8 (1 / 10 ^ 6) := by
  constructor
  · rw [errorSq_diagonal _ fun _ => by norm_num, ← Finset.sum_div, prefix8_gram, F8_error]
    norm_num
  · intro h
    have := independent_cap hd h 0
    norm_num at this

end Banded

/-! ## 20. A strict gain at every budget and every number of epochs -/

section Iterate

/-- Against a Gaussian second experiment the composition formula is an average of the first
curve over the second likelihood ratio. -/
theorem gaussian_compose {Ω : Type} [MeasurableSpace Ω] (P Q : Measure Ω) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (μ lam : ℝ) :
    ∫ t, value P Q (dens (gaussianReal μ 1) (gaussianReal μ 1 + γ) t)
      (lam * dens γ (gaussianReal μ 1 + γ) t) ∂(gaussianReal μ 1 + γ) =
      ∫ t, Y μ t * hockey P Q (lam / Y μ t) ∂γ := by
  set U := gaussianReal μ 1 with hU
  have hac : U + γ ≪ γ := (shift_ac μ).add_left Measure.AbsolutelyContinuous.rfl
  have h1 : (fun t => dens U (U + γ) t) =ᵐ[U + γ] fun t => Y μ t * dens γ (U + γ) t := by
    filter_upwards [Measure.rnDeriv_mul_rnDeriv (κ := U + γ) (shift_ac μ), hac.ae_le (Y_density μ)]
      with t h h'
    rw [dens, ← h, Pi.mul_apply, ENNReal.toReal_mul, h', dens]
  rw [← integral_rnDeriv_smul (right_ac U γ)]
  refine integral_congr_ae ?_
  filter_upwards [h1] with t h
  rw [h, smul_eq_mul]
  change value P Q _ _ = dens γ (U + γ) t * _
  rcases (dens_nonneg γ (U + γ) t).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero, mul_zero, zero_mul, value_zero P Q le_rfl]
  · rw [value_eq P Q (mul_pos (Y_pos μ t) h0), mul_div_mul_right _ _ h0.ne']
    ring

/-- One more Gaussian round applied to a curve `g`. -/
def again (μ : ℝ) (g : ℝ → ℝ) (lam : ℝ) : ℝ := ∫ t, Y μ t * g (lam / Y μ t) ∂γ

lemma Y_mono {μ : ℝ} (hμ : 0 ≤ μ) : Monotone (Y μ) := fun _ _ h => by
  unfold Y
  exact exp_le_exp.mpr (sub_le_sub_right (mul_le_mul_of_nonneg_left h hμ) _)

/-- Curves that occur as privacy profiles: decreasing on positive thresholds, values in `[0,1]`. -/
structure Curve (g : ℝ → ℝ) : Prop where
  anti : AntitoneOn g (Ioi 0)
  nonneg : ∀ a, 0 < a → 0 ≤ g a
  le_one : ∀ a, 0 < a → g a ≤ 1

lemma hockey_curve {Ω : Type} [MeasurableSpace Ω] (P Q : Measure Ω) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] : Curve (hockey P Q) :=
  ⟨fun _ _ _ _ h => hockey_antitone P Q h, fun a _ => hockey_nonneg P Q a,
    fun _ ha => hockey_le_one P Q ha.le⟩

lemma prof_curve (μ : ℝ) : Curve (prof μ) := by
  have e : prof μ = hockey (gaussianReal μ 1) γ := funext fun κ => (prof_eq_hockey μ κ).symm
  rw [e]; exact hockey_curve _ _

lemma Curve.integrable {g : ℝ → ℝ} (hg : Curve g) {μ : ℝ} (hμ : 0 ≤ μ) {lam : ℝ} (hl : 0 < lam) :
    Integrable (fun t => Y μ t * g (lam / Y μ t)) γ := by
  have hm : Monotone fun t => g (lam / Y μ t) := fun s t h =>
    hg.anti (div_pos hl (Y_pos μ t)) (div_pos hl (Y_pos μ s))
      (div_le_div_of_nonneg_left hl.le (Y_pos μ s) (Y_mono hμ h))
  refine (Y_int μ).mul_bdd (c := 1) hm.measurable.aestronglyMeasurable (.of_forall fun t => ?_)
  have hp := div_pos hl (Y_pos μ t)
  rw [Real.norm_of_nonneg (hg.nonneg _ hp)]
  exact hg.le_one _ hp

lemma Curve.again {g : ℝ → ℝ} (hg : Curve g) {μ : ℝ} (hμ : 0 ≤ μ) : Curve (again μ g) where
  anti a ha b hb h := by
    refine integral_mono (hg.integrable hμ hb) (hg.integrable hμ ha) fun t => ?_
    exact mul_le_mul_of_nonneg_left (hg.anti (div_pos ha (Y_pos μ t)) (div_pos hb (Y_pos μ t))
      (div_le_div_of_nonneg_right h (Y_pos μ t).le)) (Y_pos μ t).le
  nonneg a ha := integral_nonneg fun t =>
    mul_nonneg (Y_pos μ t).le (hg.nonneg _ (div_pos ha (Y_pos μ t)))
  le_one a ha := by
    rw [← Y_mean μ]
    refine integral_mono (hg.integrable hμ ha) (Y_int μ) fun t => ?_
    exact mul_le_of_le_one_right (Y_pos μ t).le (hg.le_one _ (div_pos ha (Y_pos μ t)))

lemma again_mono {g h : ℝ → ℝ} (hg : Curve g) (hh : Curve h) {μ : ℝ} (hμ : 0 ≤ μ)
    (hle : ∀ a, 0 < a → g a ≤ h a) {lam : ℝ} (hl : 0 < lam) : again μ g lam ≤ again μ h lam :=
  integral_mono (hg.integrable hμ hl) (hh.integrable hμ hl) fun t =>
    mul_le_mul_of_nonneg_left (hle _ (div_pos hl (Y_pos μ t))) (Y_pos μ t).le

/-- Strict inequality of curves survives another round. -/
lemma again_lt {g h : ℝ → ℝ} (hg : Curve g) (hh : Curve h) {μ : ℝ} (hμ : 0 ≤ μ)
    (hlt : ∀ a, 0 < a → g a < h a) {lam : ℝ} (hl : 0 < lam) : again μ g lam < again μ h lam := by
  have i1 := hg.integrable hμ hl
  have i2 := hh.integrable hμ hl
  have hp (t : ℝ) : 0 < Y μ t * h (lam / Y μ t) - Y μ t * g (lam / Y μ t) := by
    rw [← mul_sub]
    exact mul_pos (Y_pos μ t) (sub_pos.mpr (hlt _ (div_pos hl (Y_pos μ t))))
  rw [again, again, ← sub_pos, ← integral_sub i2 i1,
    integral_pos_iff_support_of_nonneg (fun t => (hp t).le) (i2.sub i1)]
  have : Function.support (fun t => Y μ t * h (lam / Y μ t) - Y μ t * g (lam / Y μ t)) = univ :=
    eq_univ_of_forall fun t => (hp t).ne'
  rw [this, measure_univ]
  exact one_pos

/-- **Gaussian composition.** Shifts add in squares. -/
theorem again_prof (μ s : ℝ) {lam : ℝ} : again μ (prof s) lam = prof (√(μ ^ 2 + s ^ 2)) lam := by
  set r := √(μ ^ 2 + s ^ 2) with hr
  have hr2 : r ^ 2 = μ ^ 2 + s ^ 2 := sq_sqrt (by positivity)
  let F : ℝ → ℝ := fun w => max (exp (w - r ^ 2 / 2) - lam) 0
  have hF : Measurable F := by fun_prop
  have law1 : (γ.prod γ).map (fun p : ℝ × ℝ => μ * p.1 + s * p.2) = γ.map fun z => r * z := by
    have e (c : ℝ) : γ.map (fun z => c * z) = gaussianReal 0 (Paper17.nnSq c) := by
      have h := Paper17.gaussianReal_map_affine 0 1 c 0
      simpa using h
    have hv : Paper17.nnSq r = Paper17.nnSq μ + Paper17.nnSq s := NNReal.eq hr2
    have h := gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0) (v₁ := Paper17.nnSq μ)
      (v₂ := Paper17.nnSq s)
    rw [add_zero] at h
    rw [e r, hv, ← h, ← e, ← e, Measure.conv, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have int : Integrable (fun p : ℝ × ℝ => F (μ * p.1 + s * p.2)) (γ.prod γ) := by
    have h : Integrable F (γ.map fun z => r * z) := by
      rw [integrable_map_measure hF.aestronglyMeasurable (by fun_prop)]
      exact ((Y_int r).sub (integrable_const lam)).pos_part
    rw [← law1] at h
    exact (integrable_map_measure hF.aestronglyMeasurable (by fun_prop)).mp h
  calc again μ (prof s) lam = ∫ t, ∫ z, F (μ * t + s * z) ∂γ ∂γ := by
        refine integral_congr_ae (.of_forall fun t => ?_)
        simp only
        rw [← call_scale s (Y_pos μ t)]
        refine integral_congr_ae (.of_forall fun z => ?_)
        simp only [F, Y]
        rw [← exp_add, hr2]
        congr 3
        ring
    _ = ∫ p, F (μ * p.1 + s * p.2) ∂γ.prod γ := (integral_prod _ int).symm
    _ = ∫ w, F w ∂(γ.prod γ).map (fun p : ℝ × ℝ => μ * p.1 + s * p.2) :=
        (integral_map (by fun_prop) hF.aestronglyMeasurable).symm
    _ = _ := by
        rw [law1, integral_map (by fun_prop) hF.aestronglyMeasurable]
        rfl

/-- The fair bound is a curve. -/
lemma fairBound_curve {μ : ℝ} (hμ : 0 < μ) : Curve fun lam => fairBound lam μ μ where
  anti a _ b _ h := by
    have hs (z : ℝ) : swapX b μ z ≤ swapX a μ z := by
      unfold swapX
      refine sub_le_sub (max_le_max (by linarith) le_rfl) (max_le_max ?_ le_rfl)
      exact sub_le_sub_right (mul_le_mul_of_nonneg_right h (Y_pos μ _).le) 1
    simp only [fairBound_prod]
    refine div_le_div_of_nonneg_right (integral_mono (pair_int b μ μ) (pair_int a μ μ)
      fun p => max_le_max (add_le_add (hs _) (hs _)) le_rfl) zero_le_two
  nonneg a _ := fairBound_nonneg a μ μ
  le_one _ ha := fairBound_le_one ha hμ hμ

/-- The certified curve of `E + 1` epochs: one fair bound followed by `E` scalar Gaussian rounds. -/
def multi (μ : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun lam => fairBound lam μ μ
  | E + 1 => again μ (multi μ E)

lemma multi_curve {μ : ℝ} (hμ : 0 < μ) : ∀ E, Curve (multi μ E)
  | 0 => fairBound_curve hμ
  | E + 1 => (multi_curve hμ E).again hμ.le

/-- **Strict gain at every budget.** For every number of epochs the certified hidden curve lies
strictly below the exact public value `g(E μ²)` at every threshold. -/
theorem multi_lt {μ : ℝ} (hμ : 0 < μ) : ∀ (E : ℕ) {lam : ℝ}, 0 < lam →
    multi μ E lam < prof (√((E + 1 : ℕ) * μ ^ 2)) lam
  | 0, lam, hl => by
    have := fairBound_lt hl hμ hμ
    simp only [multi, zero_add, Nat.cast_one, one_mul, sqrt_sq hμ.le]
    linarith
  | E + 1, lam, hl => by
    have h := again_lt (multi_curve hμ E) (prof_curve _) hμ.le (fun a ha => multi_lt hμ E ha) hl
    rw [again_prof, sq_sqrt (by positivity)] at h
    rw [show ((E + 1 + 1 : ℕ) : ℝ) * μ ^ 2 = μ ^ 2 + (E + 1 : ℕ) * μ ^ 2 by push_cast; ring]
    exact h

variable {k B d n : ℕ} {X : Type} {l : Fin (2 * k) → ℝ} [DecidableEq X]
  [Nonempty (Fin n ≃ Fin (2 * k) × Fin B)] [Nonempty (Fin (2 * k) × Fin B)]

/-- **Hidden orders over many epochs, strict form.** `E + 1` adaptively composed epochs with fresh
hidden orders and bandwidth at most half an epoch are `(ε, multi μ E e^ε)`-DP, and this value is
strictly below `g_ε((E+1) μ²)`, the exact divergence when the orders are published. -/
theorem multi_epoch_strict {b : ℕ} (hbk : b ≤ k) {F : ℕ → Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ}
    (hF : ∀ e, Banded b (F e)) (A : Program (Fin (2 * k * d) → ℝ) (2 * k) d X l) {μ : ℝ}
    (hμ : 0 < μ) (hs : ∀ e j, ((F e)ᵀ * F e) j j * l j ^ 2 ≤ μ ^ 2) (E : ℕ) {ε : ℝ}
    (hε : 0 ≤ ε) :
    ProbApproxDP (epochs (n := n) F A (batch (2 * k) B) (E + 1)) HammingAdj ε
      (multi μ E (exp ε)) ∧
    multi μ E (exp ε) < prof (√((E + 1 : ℕ) * μ ^ 2)) (exp ε) := by
  have main (x y : Fin n → X) (h : HammingAdj x y) : ∀ (E : ℕ) {lam : ℝ}, 0 < lam →
      hockey (epochs F A (batch (2 * k) B) (E + 1) x) (epochs F A (batch (2 * k) B) (E + 1) y)
        lam ≤ multi μ E lam := by
    intro E
    induction E with
    | zero =>
      intro lam hl
      unfold epochs
      simp only [adaptivePi]
      refine (hockey_map_le _ _ measurable_finSnoc lam).trans (hockey_le _ _ fun S hS => ?_)
      have e (z : Fin n → X) : ((Measure.dirac (Fin.elim0 : Fin 0 → Fin (2 * k * d) → ℝ)) ⊗ₘ
          hiddenK F A (batch (2 * k) B) 0 z).real S =
          (hidden (F 0) (A.ask 0 Fin.elim0) (batch (2 * k) B) z).real (Prod.mk Fin.elim0 ⁻¹' S) := by
        rw [compProd_real _ _ hS, integral_dirac]
        rfl
      rw [e, e]
      exact (le_hockey _ _ lam (measurable_prodMk_left hS)).trans
        (half_shuffle hbk (hF 0) hμ.le (hs 0) hl h)
    | succ E ih =>
      intro lam hl
      have hp (z : Fin n → X) : IsProbabilityMeasure (epochs F A (batch (2 * k) B) (E + 1) z) := by
        unfold epochs; infer_instance
      have e (z : Fin n → X) : epochs F A (batch (2 * k) B) (E + 1 + 1) z =
          ((epochs F A (batch (2 * k) B) (E + 1) z) ⊗ₘ hiddenK F A (batch (2 * k) B) (E + 1) z).map
            fun p => Fin.snoc (α := fun _ => Fin (2 * k * d) → ℝ) p.1 p.2 := rfl
      rw [e, e]
      refine (hockey_map_le _ _ measurable_finSnoc lam).trans ?_
      refine (compose_second (U := gaussianReal μ 1) (V := γ) (fun w a ha => ?_) hl.le).trans ?_
      · rw [prof_eq_hockey]
        exact hidden_below (fun t j h => (hF _).zero_above h) hμ.le (hs _) h a ha
      · rw [gaussian_compose]
        exact again_mono (hockey_curve _ _) (multi_curve hμ E) hμ.le (fun a ha => ih ha) hl
  exact ⟨(probApproxDP_iff_hockey (fun _ => by unfold epochs; infer_instance) hε
    ((multi_curve hμ E).nonneg _ (exp_pos ε))).mpr fun x y h => main x y h E (exp_pos ε),
    multi_lt hμ E (exp_pos ε)⟩

end Iterate

section PublicExact
variable {E m B n d : ℕ} {X : Type}

/-- **Exact public value over many epochs.** With orthogonal epoch directions the divergence of
the release that publishes independent orders is the exact path average `E_S g(X_S)`, for every
precision, including cross-epoch blocks. -/
theorem public_exact [Nonempty (Fin n ≃ Fin m × Fin B)] [Nonempty (Fin m × Fin B)] (hd : E ≤ d)
    (F : Matrix (Fin (E * m)) (Fin (E * m)) ℝ) {ρ : X → Bool} {a c : X} (ha : ρ a = true)
    (hc : ρ c = false) (r : Fin n) (κ : ℝ) :
    hockey (publicOrder (B := B) F (probe hd ρ (fun _ => 1) one_sq_le)
        (Function.update (fun _ => c) r a))
      (publicOrder (B := B) F (probe hd ρ (fun _ => 1) one_sq_le) fun _ => c) κ =
      (∑ S : Fin E → Fin m, prof (√(shiftSq F (fun _ => 1) S)) κ) / (m : ℝ) ^ E := by
  unfold publicOrder
  rw [hockey_reveal]
  simp_rw [run_path F hd ha hc, run_null F hd hc, path_exact]
  exact sum_paths r fun S => prof (√(shiftSq F (fun _ => 1) S)) κ

/-- Equal column norms `μ` give exactly `g(E μ²)`. -/
theorem public_exact_uniform [Nonempty (Fin n ≃ Fin m × Fin B)] [Nonempty (Fin m × Fin B)]
    (hd : E ≤ d) {F : Matrix (Fin (E * m)) (Fin (E * m)) ℝ} {μ : ℝ}
    (hs : ∀ i, (Fᵀ * F) i i = μ ^ 2) {ρ : X → Bool} {a c : X} (ha : ρ a = true)
    (hc : ρ c = false) (r : Fin n) (κ : ℝ) :
    hockey (publicOrder (B := B) F (probe hd ρ (fun _ => 1) one_sq_le)
        (Function.update (fun _ => c) r a))
      (publicOrder (B := B) F (probe hd ρ (fun _ => 1) one_sq_le) fun _ => c) κ =
      prof (√(E * μ ^ 2)) κ := by
  have hm : (m : ℝ) ^ E ≠ 0 := by
    obtain ⟨s⟩ := ‹Nonempty (Fin m × Fin B)›
    exact pow_ne_zero _ (by exact_mod_cast s.1.pos.ne')
  rw [public_exact hd F ha hc]
  simp [shiftSq, hs, mul_div_cancel_left₀ _ hm]

end PublicExact

/-! ## Axiom audit -/

#print axioms hockey_convexOn
#print axioms hockey_reverse
#print axioms hockey_iff
#print axioms probApproxDP_iff_hockey
#print axioms hockey_eq_gap
#print axioms hockey_finite
#print axioms hockey_map_le
#print axioms hockey_bind_le
#print axioms hockey_avg_le
#print axioms hockey_reveal
#print axioms hidden_le_public
#print axioms prof_eq_hockey
#print axioms prof_closed
#print axioms put_call
#print axioms swapX_pos
#print axioms swapX_neg
#print axioms swapX_mean
#print axioms tails_disjoint
#print axioms call_of_nonneg
#print axioms call_of_nonpos
#print axioms call_parity
#print axioms fairBound_eq_call
#print axioms fairBound_lt
#print axioms stop_loss_split
#print axioms stop_loss_sharp
#print axioms likelihood_stop_loss
#print axioms likelihood_mean
#print axioms stop_loss_convolve
#print axioms two_interval_event
#print axioms law_split
#print axioms law_below
#print axioms two_interval_process
#print axioms Banded.gram
#print axioms gram_diag
#print axioms energy_eq
#print axioms energy_single
#print axioms single_below
#print axioms fair_swap_event
#print axioms adaptive_swap
#print axioms sum_order
#print axioms matched_shuffle
#print axioms residue_disjoint
#print axioms residue_shuffle
#print axioms half_shuffle
#print axioms disclosed_below
#print axioms hidden_below
#print axioms compose_second
#print axioms value_prod
#print axioms Dominated.compProd
#print axioms Dominated.adaptive
#print axioms Chord.hockey_eq
#print axioms Chord.dominates
#print axioms Chord.tail_eq
#print axioms Chord.tail_le
#print axioms one_epoch_dp
#print axioms multi_epoch_dp
#print axioms multi_epoch_dp_nodes
#print axioms multi_epoch_dp_split
#print axioms martingale_law
#print axioms law_exact
#print axioms prof_strict
#print axioms crit_exists
#print axioms crit_spec
#print axioms prof_le_iff
#print axioms errorSq_eq_trace
#print axioms expected_error
#print axioms factorization_error
#print axioms utility_bound
#print axioms errorSq_diagonal
#print axioms path_energy
#print axioms path_exact
#print axioms sum_paths
#print axioms union_test
#print axioms fixed_test
#print axioms floor_fixed
#print axioms public_test
#print axioms floor_public
#print axioms hidden_union
#print axioms hidden_single
#print axioms floor_independent
#print axioms prof_deriv
#print axioms tangent_check
#print axioms floor_independent_scalar
#print axioms collision_count
#print axioms boundary_moment
#print axioms worst_overlap
#print axioms uConst_mono
#print axioms signQuery_adaptive
#print axioms sign_energy
#print axioms disclosed_exact
#print axioms hidden_lt_disclosed
#print axioms F4_banded
#print axioms F4_columns
#print axioms F4_overlap
#print axioms witness_hidden_order
#print axioms control_disclosed
#print axioms control_no_separation
#print axioms one_time_test
#print axioms tail_upper
#print axioms tail_lower
#print axioms prof_upper
#print axioms prof_lower_tail
#print axioms certificate_upper
#print axioms certificate_lower
#print axioms F8_banded
#print axioms F8_columns
#print axioms F8_error
#print axioms banded_private
#print axioms independent_private
#print axioms independent_cap
#print axioms independent_error
#print axioms witness_banded_beats_independent
#print axioms control_independent
#print axioms gaussian_compose
#print axioms again_prof
#print axioms multi_lt
#print axioms multi_epoch_strict
#print axioms public_exact
#print axioms public_exact_uniform

end DPTheory.ShuffledFTRL
