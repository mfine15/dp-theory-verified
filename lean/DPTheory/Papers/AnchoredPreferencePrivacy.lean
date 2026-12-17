import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import DPTheory.Papers.Paper11_NonConvexSCO
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Last-iterate and sampling privacy for anchored preference learning

The schedule is arbitrary and finite. The Gaussian law and testing results
are for real-valued states in terminal units. The affine witness uses
time-varying maps and makes no attainment claim for a fixed cyclic loss.
The single-token result uses a scalar common suffix and averages over the
pre-visit history. Its size parameter is given by the smoothed sigmoid.
Adaptive draws have finite alphabets and measurable continuation kernels.
The reverse KL example proves local curvature and pathwise linearization
at each fixed horizon. It does not assert convergence of divergences.
-/
noncomputable section
namespace DPTheory.Anchored
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

/-!
## Schedules in terminal units

Scaling the state after step i by its positive terminal weight w turns the
Lipschitz bound into one and replaces sensitivity and variance by w s and
w² σ². The schedule uses these coordinates throughout.
-/

structure Step where
  d : ℝ
  v : ℝ≥0
  hd : 0 ≤ d
  hv : 0 < (v : ℝ)

def need : List Step → ℝ → ℝ
  | [], _ => 0
  | i :: l, p => max 0 (i.v * p + need l p - i.d)

lemma need_nonneg (l : List Step) (p : ℝ) : 0 ≤ need l p := by
  cases l <;> simp [need]

lemma need_zero (l : List Step) : need l 0 = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [need, ih, i.hd]

lemma need_cont (l : List Step) : Continuous (need l) := by
  induction l with
  | nil => exact continuous_const
  | cons i l ih =>
    change Continuous (fun p : ℝ => max 0 (i.v * p + need l p - i.d))
    fun_prop

/-- Prefix feasibility with an initial balance x and residual z. -/
inductive Pay : List Step → ℝ → ℝ → ℝ → Prop
  | nil (x : ℝ) (hx : 0 ≤ x) : Pay [] x x 0
  | cons {i : Step} {l : List Step} {x a y z c : ℝ}
      (ha : 0 ≤ a) (hy : 0 ≤ y) (bal : a + y = x + i.d)
      (rest : Pay l y z c) : Pay (i :: l) x z (a^2 / i.v + c)

/-- Slopes are nondecreasing and can increase only at contact points.
The final two indices are the preceding slope and the sum of v p². -/
inductive Polygon : List Step → ℝ → ℝ → ℝ → Prop
  | nil (p : ℝ) : Polygon [] 0 p 0
  | cons {i : Step} {l : List Step} {x p q y H : ℝ}
      (hp : 0 ≤ p) (inc : p ≤ q) (touch : x * (q-p) = 0)
      (hy : 0 ≤ y) (bal : i.v * q + y = x + i.d)
      (rest : Polygon l y q H) : Polygon (i :: l) x p (i.v * q^2 + H)

theorem polygon_exists (l : List Step) {p : ℝ} (hp : 0 ≤ p) :
    ∃ H, Polygon l (need l p) p H := by
  induction l generalizing p with
  | nil => exact ⟨0, .nil p⟩
  | cons i l ih =>
    have hv := i.hv
    let f := fun q : ℝ => i.v * q + need l q
    obtain ⟨q, hq, ht, hb⟩ : ∃ q, p ≤ q ∧ need (i :: l) p * (q-p) = 0 ∧
        f q = need (i :: l) p + i.d := by
      by_cases h : i.d ≤ f p
      · refine ⟨p, le_rfl, by ring, ?_⟩
        change f p = max 0 (f p - i.d) + i.d
        rw [max_eq_right (sub_nonneg.mpr h), sub_add_cancel]
      have he : need (i :: l) p = 0 := max_eq_left (sub_nonpos.mpr (le_of_not_ge h))
      have hc : Continuous f := (continuous_const.mul continuous_id).add (need_cont l)
      have hu : p ≤ i.d / i.v := (le_div_iff₀ hv).mpr (by
        unfold f at h
        linarith [need_nonneg l p])
      have hu' : i.d ≤ f (i.d / i.v) := by
        unfold f
        rw [mul_div_cancel₀ _ hv.ne']
        exact le_add_of_nonneg_right (need_nonneg _ _)
      obtain ⟨q, hq, eq⟩ := intermediate_value_Icc hu hc.continuousOn
        (show i.d ∈ Set.Icc (f p) (f (i.d / i.v)) from ⟨le_of_not_ge h, hu'⟩)
      exact ⟨q, hq.1, by rw [he, zero_mul], by rw [he, zero_add, eq]⟩
    obtain ⟨H, hH⟩ := ih (hp.trans hq)
    exact ⟨_, .cons hp hq ht (need_nonneg _ _) hb hH⟩

theorem schedule_exists (l : List Step) : ∃ H, Polygon l 0 0 H := by
  simpa only [need_zero] using polygon_exists l (le_refl (0 : ℝ))

variable {l : List Step} {x p H z c : ℝ}

lemma Pay.nonneg (h : Pay l x z c) : 0 ≤ c := by
  induction h with
  | nil => exact le_rfl
  | cons _ _ _ _ ih => positivity

lemma Polygon.feasible (h : Polygon l x p H) : Pay l x 0 H := by
  induction h with
  | nil => exact .nil 0 le_rfl
  | @cons i l x p q y H hp inc _ hy bal _ ih =>
    have hv := i.hv
    have e : (i.v * q)^2 / (i.v : ℝ) = i.v * q^2 := by field_simp
    rw [← e]
    exact .cons (mul_nonneg hv.le (hp.trans inc)) hy bal ih

lemma Polygon.dual (h : Polygon l x p H) {u : ℝ} (hu : 0 ≤ u) (a : Pay l u 0 c) :
    H + 2*p*(u-x) ≤ c := by
  induction h generalizing u c with
  | nil => cases a; simp
  | @cons i l x p q y H hp inc touch hy bal rest ih =>
    cases a with
    | @cons _ _ _ b w _ k _ hw eq tail =>
      have hv := i.hv
      have sq : 0 ≤ b^2 / (i.v : ℝ) - 2*q*b + i.v*q^2 := by
        rw [show b^2 / (i.v : ℝ) - 2*q*b + i.v*q^2 = (b-i.v*q)^2 / i.v by
          field_simp; ring]
        positivity
      linarith [ih hw tail, mul_nonneg hu (sub_nonneg.mpr inc), congrArg (q * ·) eq,
        congrArg (q * ·) bal]

theorem polygon_minimum (h : Polygon l 0 0 H) :
    IsLeast {k | Pay l 0 0 k} H := by
  exact ⟨h.feasible, fun _ a => by simpa using h.dual le_rfl a⟩

def transcript : List Step → ℝ
  | [] => 0
  | i :: t => i.d^2 / i.v + transcript t

theorem transcript_bound (h : Polygon l 0 0 H) : H ≤ transcript l := by
  apply (polygon_minimum h).2
  change Pay l 0 0 (transcript l)
  clear h
  induction l with
  | nil => exact .nil 0 le_rfl
  | cons i t ih => exact .cons i.hd le_rfl (by ring) ih

open scoped ProbabilityTheory

def noise (f : ℝ → ℝ) (hf : Measurable f) (v : ℝ≥0) : Kernel ℝ ℝ :=
  ⟨fun u => gaussianReal (f u) v, measurable_gaussianReal.comp (hf.prodMk measurable_const)⟩

instance (f : ℝ → ℝ) (hf : Measurable f) (v : ℝ≥0) : IsMarkovKernel (noise f hf v) :=
  ⟨fun _ => inferInstanceAs (IsProbabilityMeasure (gaussianReal _ _))⟩

/-- Scalar Gaussian recursions. Public contractions can be folded into
the next mean function or the final observation. -/
inductive Chain : List Step → Kernel ℝ ℝ → Kernel ℝ ℝ → Prop
  | nil : Chain [] Kernel.id Kernel.id
  | cons {i : Step} {t : List Step} {P Q : Kernel ℝ ℝ} {f g : ℝ → ℝ}
      (hf : Measurable f) (hg : Measurable g)
      (lip : ∀ u w, |f u - g w| ≤ |u-w| + i.d)
      (tail : Chain t P Q) :
      Chain (i :: t) (P ∘ₖ noise f hf i.v) (Q ∘ₖ noise g hg i.v)

variable {P Q : Kernel ℝ ℝ} {α : ℝ}

lemma Chain.markov (h : Chain l P Q) : IsMarkovKernel P ∧ IsMarkovKernel Q := by
  induction h with
  | nil => exact ⟨inferInstance, inferInstance⟩
  | cons _ _ _ _ ih =>
    obtain ⟨_, _⟩ := ih
    exact ⟨inferInstance, inferInstance⟩

lemma translate {m n a y : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y) (h : |m-n| ≤ a+y) :
    ∃ b, |b| ≤ a ∧ |m-b-n| ≤ y := by
  rw [abs_le] at h
  refine ⟨max (-a) (min a (m-n)), ?_, ?_⟩ <;> rw [abs_le] <;>
    simp only [max_def, min_def] <;> split_ifs <;> constructor <;> linarith

variable {Ω : Type} [MeasurableSpace Ω] [MeasurableSpace.CountablyGenerated Ω]

lemma bind_cost {I : Type} [MeasurableSpace I] {U V : Measure I} [IsProbabilityMeasure U] [IsProbabilityMeasure V]
    {A B : Kernel I Ω} [IsMarkovKernel A] [IsMarkovKernel B]
    {a b : ℝ} (hr : 1 < α) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : renyiDiv α U V ≤ ENNReal.ofReal a)
    (hk : ∀ t, renyiDiv α (A t) (B t) ≤ ENNReal.ofReal b) :
    renyiDiv α (U.bind A) (V.bind B) ≤ ENNReal.ofReal (a+b) := by
  have h := Paper11.renyiDiv_map_le hr (U ⊗ₘ A) (V ⊗ₘ B) measurable_snd
  change renyiDiv α (U ⊗ₘ A).snd (V ⊗ₘ B).snd ≤ _ at h
  rw [Measure.snd_compProd, Measure.snd_compProd] at h
  exact h.trans (Paper11.renyiDiv_compProd_le hr ha hb hu hk)

theorem residual_composition (h : Chain l P Q) (pay : Pay l x z c)
    (hr : 1 < α) (K : Kernel ℝ Ω) [IsMarkovKernel K] {C : ℝ} (hc : 0 ≤ C)
    (cost : ∀ u w, |u-w| ≤ z → renyiDiv α (K u) (K w) ≤ ENNReal.ofReal C)
    {u w : ℝ} (dist : |u-w| ≤ x) :
    renyiDiv α ((K ∘ₖ P) u) ((K ∘ₖ Q) w) ≤ ENNReal.ofReal (α*c/2+C) := by
  have hr' : 0 < α := by linarith
  induction h generalizing x c u w with
  | nil =>
    cases pay
    simpa using cost u w dist
  | @cons i t P Q f g hf hg lip tail ih =>
    cases pay with
    | @cons _ _ _ a y _ k ha hy bal rest =>
      obtain ⟨b, hb, hd⟩ := translate ha hy ((lip u w).trans (by linarith))
      obtain ⟨_, _⟩ := tail.markov
      have hv := i.hv
      have hk := rest.nonneg
      have e : (K ∘ₖ (P ∘ₖ noise f hf i.v)) u = (gaussianReal (f u) i.v).bind (K ∘ₖ P) := by
        rw [← Kernel.comp_assoc]; rfl
      have e' : (K ∘ₖ (Q ∘ₖ noise g hg i.v)) w = (gaussianReal (f u-b) i.v).bind
          ((K ∘ₖ Q).comap (fun r : ℝ => r-(f u-b-g w)) (by fun_prop)) := by
        rw [← Kernel.comp_assoc, Kernel.comp_apply]
        have em := gaussianReal_map_sub_const (μ := f u-b) (v := i.v) (f u-b-g w)
        rw [sub_sub_cancel] at em
        change (gaussianReal (g w) i.v).bind (K ∘ₖ Q) = _
        rw [← em, Measure.bind_map (by fun_prop) (Kernel.measurable _).aemeasurable]
        rfl
      rw [e, e', show α*(a^2 / (i.v : ℝ)+k)/2+C =
        α*a^2/(2*i.v)+(α*k/2+C) by field_simp; ring]
      apply bind_cost hr (by positivity) (by positivity)
      · rw [renyiDiv_gaussianReal hr _ _ (NNReal.coe_ne_zero.mp hv.ne')]
        apply ENNReal.ofReal_le_ofReal
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ hr'.le
        have hdist : |f u - (f u-b)| ≤ a := by
          -- The displacement itself is b, while the remaining gap is charged downstream.
          simpa using hb
        exact sq_le_sq.mpr (hdist.trans (le_abs_self a))
      · intro r
        simp only [Kernel.comap_apply]
        apply ih rest
        simp only [sub_sub_cancel]
        exact hd

theorem last_iterate (h : Chain l P Q) (poly : Polygon l 0 0 H) (hr : 1 < α) (u : ℝ) :
    renyiDiv α (P u) (Q u) ≤ ENNReal.ofReal (α*H/2) := by
  have e := residual_composition h poly.feasible hr Kernel.id (le_refl 0)
    (fun a b hab => by
      have eq := sub_eq_zero.mp (abs_nonpos_iff.mp hab)
      rw [eq, renyiDiv_self]; exact bot_le) (u := u) (w := u) (by simp)
  simpa using e

lemma gaussian_mix (m b q : ℝ) (v V : ℝ≥0) :
    (gaussianReal m v).bind (fun r => gaussianReal (q*r+b) V) =
      gaussianReal (q*m+b) (NNReal.mk (q^2) (sq_nonneg q) * v + V) := by
  have hm : Measurable (fun u : ℝ => gaussianReal (u+b) V) :=
    measurable_gaussianReal.comp ((measurable_id.add measurable_const).prodMk measurable_const)
  rw [← gaussianReal_conv_gaussianReal, ← gaussianReal_map_const_mul (μ := m) (v := v) q,
    ← Measure.bind_map (m := gaussianReal m v) (f := (q * ·)) (by fun_prop) hm.aemeasurable]
  ext S hS
  rw [Measure.bind_apply hS hm.aemeasurable, Measure.conv, Measure.map_apply measurable_add hS,
    Measure.prod_apply (measurable_add hS)]
  refine lintegral_congr fun u => ?_
  rw [add_comm u b, ← gaussianReal_map_const_add (μ := b) (v := V) u,
    Measure.map_apply (by fun_prop) hS]
  rfl

lemma affine_step {R : Kernel ℝ ℝ} {q b t : ℝ} {V : ℝ≥0}
    (law : ∀ u, (R u).map (t * ·) = gaussianReal (q*u+b) V)
    (m : ℝ) (v : ℝ≥0) :
    ((gaussianReal m v).bind R).map (t * ·) =
      gaussianReal (q*m+b) (NNReal.mk (q^2) (sq_nonneg q) * v + V) := by
  rw [Measure.map_bind R.measurable.aemeasurable (by fun_prop)]
  simp_rw [law]
  exact gaussian_mix _ _ _ _ _

/-- The factor p/q telescopes through the suffix. Both laws are displayed
after the same terminal multiplication. Zero slopes require no division
hypothesis because the preceding slope is then zero too. -/
theorem affine_witness (h : Polygon l x p H) :
    ∃ (A B : Kernel ℝ ℝ) (t : ℝ) (V : ℝ≥0), Chain l A B ∧ (V : ℝ) = H ∧
      (∀ u, (A u).map (t * ·) = gaussianReal (p*u+(H-p*x)) V) ∧
      (∀ u, (B u).map (t * ·) = gaussianReal (p*u+0) V) := by
  induction h with
  | nil p => exact ⟨_, _, p, 0, .nil, rfl, by simp [Kernel.id_apply, Measure.map_dirac' (show Measurable (p * ·) by fun_prop)], by simp [Kernel.id_apply, Measure.map_dirac' (show Measurable (p * ·) by fun_prop)]⟩
  | @cons i l x p q y H hp inc touch hy bal rest ih =>
    obtain ⟨A,B,t,V,chain,hV,ha,hb⟩ := ih
    have hq := hp.trans inc
    have can : q * (p/q) = p := by
      rcases hq.eq_or_lt with e|e
      · have : p = 0 := by linarith
        simp [this]
      exact mul_div_cancel₀ _ e.ne'
    have sm : p/q ≤ 1 := div_le_one_of_le₀ inc hq
    have lip : ∀ u w : ℝ, |p/q*u+i.d-p/q*w| ≤ |u-w| + i.d := by
      intro u w
      rw [show p/q*u+i.d-p/q*w = p/q*(u-w)+i.d by ring]
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_of_nonneg (div_nonneg hp hq), abs_of_nonneg i.hd]
      gcongr
      exact mul_le_of_le_one_left (abs_nonneg _) sm
    refine ⟨_, _, t, NNReal.mk (q^2) (sq_nonneg q) * i.v + V,
      .cons (by fun_prop) (by fun_prop) lip chain, ?_, ?_, ?_⟩
    · simp [hV, mul_comm]
    · intro u
      change ((gaussianReal (p/q*u+i.d) i.v).bind A).map (t * ·) = _
      rw [affine_step ha]
      congr 1
      rw [mul_add, ← mul_assoc, can]
      linarith [congrArg (q * ·) bal]
    · intro u
      change ((gaussianReal (p/q*u) i.v).bind B).map (t * ·) = _
      rw [affine_step hb, ← mul_assoc, can]

theorem exact_schedule (l : List Step) :
    ∃ H, Polygon l 0 0 H ∧ H ≤ transcript l ∧
      (∀ A B, Chain l A B → ∀ r : ℝ, 1 < r → renyiDiv r (A 0) (B 0) ≤ ENNReal.ofReal (r*H/2)) ∧
      ∃ A B, Chain l A B ∧ ∀ r : ℝ, 1 < r → renyiDiv r (A 0) (B 0) = ENNReal.ofReal (r*H/2) := by
  obtain ⟨H,poly⟩ := schedule_exists l
  obtain ⟨A,B,t,V,h,hV,ha,hb⟩ := affine_witness poly
  refine ⟨H,poly,transcript_bound poly,fun _ _ g _ hr => last_iterate g poly hr 0,
    A,B,h,fun r hr => le_antisymm (last_iterate h poly hr 0) ?_⟩
  obtain ⟨_,_⟩ := h.markov
  by_cases hv : V = 0
  · simp [← hV,hv]
  apply le_trans _ (Paper11.renyiDiv_map_le hr (A 0) (B 0)
    (show Measurable (t * ·) by fun_prop))
  rw [ha,hb,renyiDiv_gaussianReal hr _ _ hv, ← hV]
  have hn := NNReal.coe_ne_zero.mpr hv
  simp only [zero_mul, sub_zero, add_zero, zero_add]
  apply ENNReal.ofReal_le_ofReal
  exact le_of_eq (by field_simp)

/-! ## Bounded exponential tilts -/

def Z (t s : ℝ) := 1-t+t*exp s

lemma Z_pos {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (s : ℝ) : 0 < Z t s := by
  unfold Z
  rcases ht.1.eq_or_lt with e|e
  · simp [← e]
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht.2) (by positivity)

/-- Endpoint experiment with null mass t at the upper end of the range. -/
def binaryCost (α h t : ℝ) := (log (Z t (α*h)) - α*log (Z t h))/(α-1)

lemma binary_quadratic (hr : 1 < α) (h : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    binaryCost α h t ≤ α*h^2/8 := by
  let f := fun u : ℝ => u^2*h^2/8 - log (Z t (u*h))
  let g := fun u : ℝ => u*h^2/4 - (t*exp (u*h)*h)/Z t (u*h)
  let k := fun u : ℝ => (h*(1-t-t*exp (u*h)))^2 / (4*Z t (u*h)^2)
  have dz : ∀ u, HasDerivAt (fun a : ℝ => Z t (a*h)) (t*exp (u*h)*h) u := by
    intro u
    convert! (((hasDerivAt_id' u).mul_const h).exp.const_mul t).const_add (1-t) using 1
    ring
  have df : ∀ u, HasDerivAt f (g u) u := by
    intro u
    convert ((((hasDerivAt_id' u).pow 2).mul_const (h^2)).div_const 8).sub
      ((dz u).log (Z_pos ht _).ne') using 1
    simp [g]; ring
  have dg : ∀ u, HasDerivAt g (k u) u := by
    intro u
    have hu := Z_pos ht (u*h)
    convert (((hasDerivAt_id' u).mul_const (h^2)).div_const 4).sub
      (((((hasDerivAt_id' u).mul_const h).exp.const_mul t).mul_const h).div (dz u) hu.ne') using 1
    unfold k
    rw [div_eq_iff (by positivity : 4*Z t (u*h)^2 ≠ 0), sub_mul,
      show 4*Z t (u*h)^2 = Z t (u*h)^2 * 4 by ring, ← mul_assoc, ← mul_assoc,
      div_mul_cancel₀ _ (pow_ne_zero 2 hu.ne')]
    unfold Z
    ring
  have cv : ConvexOn ℝ Set.univ f := convexOn_of_hasDerivWithinAt2_nonneg convex_univ
    (continuous_iff_continuousAt.mpr fun u => (df u).continuousAt).continuousOn
    (fun u _ => (df u).hasDerivWithinAt) (fun u _ => (dg u).hasDerivWithinAt)
    (fun u _ => by unfold k; positivity)
  have ha : 0 < α := by linarith
  have bound := cv.2 (Set.mem_univ α) (Set.mem_univ 0) (show 0 ≤ 1/α by positivity)
    (show 0 ≤ 1-1/α from sub_nonneg.mpr (div_le_one_of_le₀ hr.le ha.le)) (by ring)
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
    one_div, inv_mul_cancel₀ ha.ne', show f 0 = 0 by simp [f,Z], mul_zero, add_zero,
    inv_mul_eq_div] at bound
  have b := (le_div_iff₀ ha).mp bound
  simp only [f, one_pow, one_mul] at b
  exact (div_le_iff₀ (sub_pos.mpr hr)).mpr (by linarith)

/-- Variational form of the exact one-query cost. -/
def M (α h : ℝ) := sSup (binaryCost α h '' Set.Icc 0 1)

lemma cost_le_M (hr : 1 < α) (h : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    binaryCost α h t ≤ M α h :=
  le_csSup ⟨α*h^2/8, by rintro _ ⟨u,hu,rfl⟩; exact binary_quadratic hr h hu⟩ ⟨t,ht,rfl⟩

theorem M_quadratic (hr : 1 < α) (h : ℝ) : 0 ≤ M α h ∧ M α h ≤ α*h^2/8 := by
  constructor
  · simpa [binaryCost,Z] using cost_le_M hr h (Set.left_mem_Icc.mpr zero_le_one)
  · apply csSup_le ((Set.nonempty_Icc.mpr zero_le_one).image _)
    rintro _ ⟨u,hu,rfl⟩
    exact binary_quadratic hr h hu

section Tokens
variable {ι : Type} [Fintype ι] [Nonempty ι]

def soft (f : ι → ℝ) (i : ι) := exp (f i) / ∑ j, exp (f j)

lemma part_pos (f : ι → ℝ) : 0 < ∑ j, exp (f j) :=
  Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty

lemma soft_pos (f : ι → ℝ) (i : ι) : 0 < soft f i := div_pos (exp_pos _) (part_pos _)

lemma soft_sum (f : ι → ℝ) : ∑ i, soft f i = 1 := by
  unfold soft
  rw [← Finset.sum_div, div_self (part_pos f).ne']

def Osc (f g : ι → ℝ) (h : ℝ) := ∀ i j, f i-g i-(f j-g j) ≤ h

variable {f g : ι → ℝ} {h : ℝ}

lemma soft_tilt (o : Osc f g h) :
    ∃ (U : ι → ℝ) (m : ℝ), 0 < m ∧ (∀ i, U i ∈ Set.Icc 0 h) ∧
      (∀ i, exp (U i) / m * soft g i = soft f i) := by
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ (fun i => f i-g i)
    Finset.univ_nonempty
  refine ⟨fun i => f i-g i-(f j-g j), (∑ i, exp (f i)) / (exp (f j-g j)*(∑ i, exp (g i))),
    div_pos (part_pos _) (mul_pos (exp_pos _) (part_pos _)),
    fun i => ⟨sub_nonneg.mpr (hj i (Finset.mem_univ _)), o i j⟩, ?_⟩
  intro i
  simp only [soft, exp_sub]
  have hg := part_pos g
  have hf := part_pos f
  field_simp

lemma chord {u : ℝ} (hu : u ∈ Set.Icc 0 h) (hr : 1 < α) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, exp u = Z t h ∧ exp (α*u) ≤ Z t (α*h) := by
  rcases (hu.1.trans hu.2).eq_or_lt with e|e
  · have : u = 0 := le_antisymm (hu.2.trans e.ge) hu.1
    exact ⟨0,⟨le_rfl,zero_le_one⟩,by simp [this,Z],by simp [this,Z]⟩
  have hp := sub_pos.mpr (one_lt_exp_iff.mpr e)
  let t := (exp u-1)/(exp h-1)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr (one_le_exp_iff.mpr hu.1)) hp.le
  have ht' : t ≤ 1 := (div_le_one hp).mpr (sub_le_sub (exp_le_exp.mpr hu.2) le_rfl)
  have eq : exp u = Z t h := by
    unfold Z t
    field_simp; ring
  refine ⟨t,⟨ht,ht'⟩,eq,?_⟩
  have b := (convexOn_rpow hr.le).2 (Set.mem_Ici.mpr zero_le_one)
    (Set.mem_Ici.mpr (exp_pos h).le) (sub_nonneg.mpr ht') ht (sub_add_cancel 1 t)
  simp only [smul_eq_mul, mul_one, Real.one_rpow] at b
  rw [mul_comm, exp_mul, eq, mul_comm α, Z, Z, exp_mul]
  exact b

lemma tilt_moment (o : Osc f g h) (hr : 1 < α) :
    ∃ L : ι → ℝ, (∀ i, 0 ≤ L i) ∧ (∀ i, L i * soft g i = soft f i) ∧
      ∑ i, L i ^ α * soft g i ≤ exp ((α-1)*M α h) := by
  obtain ⟨U,m,hm,hu,eq⟩ := soft_tilt o
  choose t ht he hb using fun i => chord (hu i) hr
  let T := ∑ i, t i * soft g i
  have hT : T ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg (ht i).1 (soft_pos _ _).le, ?_⟩
    exact (Finset.sum_le_sum fun i _ =>
      mul_le_of_le_one_left (soft_pos g i).le (ht i).2).trans_eq (soft_sum g)
  have avg (s : ℝ) : ∑ i, Z (t i) s * soft g i = Z T s := by
    simp only [Z, T, add_mul, sub_mul, one_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      soft_sum, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  have em : Z T h = m := by
    rw [← avg]
    simp_rw [← he]
    calc
      _ = ∑ i, soft f i * m := Finset.sum_congr rfl fun i _ => by
        rw [← eq i]; field_simp
      _ = m := by rw [← Finset.sum_mul, soft_sum, one_mul]
  refine ⟨fun i => exp (U i) / m, fun _ => by positivity, eq, ?_⟩
  calc
    _ ≤ ∑ i, Z (t i) (α*h)*soft g i / m^α := by
      apply Finset.sum_le_sum
      intro i _
      rw [Real.div_rpow (exp_pos _).le hm.le, ← Real.exp_mul, mul_comm (U i),
        div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hb i)
        (soft_pos _ _).le) (by positivity)
    _ = exp ((α-1)*binaryCost α h T) := by
      rw [← Finset.sum_div, avg, binaryCost, mul_div_cancel₀ _ (sub_pos.mpr hr).ne',
        exp_sub, exp_log (Z_pos hT _), em, mul_comm α (log m), exp_mul, exp_log hm]
    _ ≤ _ := exp_le_exp.mpr (mul_le_mul_of_nonneg_left (cost_le_M hr h hT) (sub_nonneg.mpr hr.le))

theorem softmax_renyi [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {U V : Measure ι} [IsProbabilityMeasure U] [IsProbabilityMeasure V]
    (hu : ∀ i, U {i} = ENNReal.ofReal (soft f i))
    (hv : ∀ i, V {i} = ENNReal.ofReal (soft g i))
    (o : Osc f g h) (hr : 1 < α) : renyiDiv α U V ≤ ENNReal.ofReal (M α h) := by
  obtain ⟨L,hL,eq,b⟩ := tilt_moment o hr
  have hm : Measurable (fun i => ENNReal.ofReal (L i)) := measurable_of_countable _
  have den : U = V.withDensity (fun i => ENNReal.ofReal (L i)) := by
    refine Measure.ext_of_singleton fun i => ?_
    rw [hu, withDensity_apply _ (measurableSet_singleton i), lintegral_singleton, hv,
      ← ENNReal.ofReal_mul (hL i), eq]
  apply (Paper11.renyiDiv_le_iff_moment_le hr (M_quadratic hr h).1).mpr
  rw [den]
  refine ⟨withDensity_absolutelyContinuous _ _, ?_⟩
  have ae := V.rnDeriv_withDensity hm
  have ea := lintegral_congr_ae (ae.fun_comp fun a => a ^ α)
  simp only [Function.comp_def] at ea
  rw [ea, lintegral_fintype]
  apply le_trans _ (ENNReal.ofReal_le_ofReal b)
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ =>
    mul_nonneg (Real.rpow_nonneg (hL i) _) (soft_pos _ _).le)]
  apply le_of_eq
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hv, ENNReal.ofReal_rpow_of_nonneg (hL i) (by linarith : 0 ≤ α),
    ENNReal.ofReal_mul (Real.rpow_nonneg (hL i) _)]

/-- A decision tree of categorical draws. The continuation kernel may
depend on the entire history and can retain the sampled symbol in Ω. -/
inductive Draw (ι Ω : Type) [Fintype ι] [MeasurableSpace ι] [MeasurableSpace Ω]
    (h : ℝ) : ℕ → Measure Ω → Measure Ω → Prop
  | stop (μ : Measure Ω) [IsProbabilityMeasure μ] : Draw ι Ω h 0 μ μ
  | ask {n : ℕ} {U V : Measure ι} [IsProbabilityMeasure U] [IsProbabilityMeasure V]
      {A B : Kernel ι Ω} [IsMarkovKernel A] [IsMarkovKernel B]
      {f g : ι → ℝ} (hu : ∀ i, U {i} = ENNReal.ofReal (soft f i))
      (hv : ∀ i, V {i} = ENNReal.ofReal (soft g i)) (o : Osc f g h)
      (next : ∀ i, Draw ι Ω h n (A i) (B i)) :
      Draw ι Ω h (n+1) (U.bind A) (V.bind B)

variable [MeasurableSpace ι] [MeasurableSingletonClass ι] {n : ℕ}

theorem adaptive {U V : Measure Ω} (tree : Draw ι Ω h n U V) (hr : 1 < α) :
    renyiDiv α U V ≤ ENNReal.ofReal (n*M α h) := by
  have hm := (M_quadratic hr h).1
  induction tree with
  | stop => rw [renyiDiv_self]; exact bot_le
  | @ask k _ _ _ _ _ _ _ _ _ _ hu hv o _ ih =>
    rw [Nat.cast_succ, add_mul, one_mul, add_comm]
    exact bind_cost hr hm (by positivity) (softmax_renyi hu hv o hr) ih

omit [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
lemma temperature {τ L : ℝ} (ht : 0 < τ) (o : Osc f g (L*z)) :
    Osc (fun i => f i/τ) (fun i => g i/τ) (L/τ*z) := by
  intro i j
  simp only [← sub_div, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (o i j) ht.le

theorem joint_api (hP : Chain l P Q) (pay : Pay l 0 z c) (hr : 1 < α)
    {τ L : ℝ} (_ht : 0 < τ) (K : Kernel ℝ Ω) [IsMarkovKernel K]
    (tree : ∀ u w, |u-w| ≤ z → Draw ι Ω (L/τ*z) n (K u) (K w)) (u : ℝ) :
    renyiDiv α ((K ∘ₖ P) u) ((K ∘ₖ Q) u) ≤ ENNReal.ofReal (α*c/2+n*M α (L/τ*z)) ∧
    α*c/2+n*M α (L/τ*z) ≤ α/2*(c+n*(L/τ)^2*z^2/4) := by
  have hm := M_quadratic hr (L/τ*z)
  refine ⟨residual_composition hP pay hr K (mul_nonneg (by positivity) hm.1)
    (fun a b d => adaptive (tree a b d) hr) (by simp), ?_⟩
  have := mul_le_mul_of_nonneg_left hm.2 (Nat.cast_nonneg (α := ℝ) n)
  linarith

end Tokens

/-! ## Randomized token tests -/

def sig (t : ℝ) := exp t / (1 + exp t)

lemma sig_range (t : ℝ) : sig t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by unfold sig; positivity, (div_le_one (by positivity)).mpr (by linarith)⟩

lemma sig_mono : Monotone sig := by
  intro u w d
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith [exp_le_exp.mpr d])

def Linked (f F : ℝ → ℝ) (b : ℝ) :=
  ∀ x y t : ℝ, f x ≤ F t → f y ≤ F (t+b*|y-x|)

section Test
variable {ι : Type} [Fintype ι] [Nonempty ι]
def reject (f a : ι → ℝ) := ∑ i, a i * soft f i

variable {a f g : ι → ℝ}

lemma reject_range (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1) (f : ι → ℝ) :
    reject f a ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Finset.sum_nonneg fun i _ => mul_nonneg (ha i).1 (soft_pos _ _).le,
    (Finset.sum_le_sum fun i _ =>
      mul_le_of_le_one_left (soft_pos f i).le (ha i).2).trans_eq (soft_sum f)⟩

theorem softmax_odds (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1) {h : ℝ} (o : Osc f g h) :
    reject f a * (1-reject g a) ≤ exp h * reject g a * (1-reject f a) := by
  have comp (w : ι → ℝ) : 1-reject w a = ∑ i, (1-a i)*soft w i := by
    simp [reject,sub_mul,Finset.sum_sub_distrib,soft_sum]
  have point (i j : ι) : soft f i * soft g j ≤ exp h * soft g i * soft f j := by
    have e := exp_le_exp.mpr (show f i+g j ≤ h+g i+f j by linarith [o i j])
    simp only [exp_add] at e
    unfold soft
    have hp := part_pos f
    have hq := part_pos g
    field_simp
    exact e
  rw [comp, comp]
  unfold reject
  simp only [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  linarith [mul_le_mul_of_nonneg_left (point j i)
    (mul_nonneg (ha j).1 (sub_nonneg.mpr (ha i).2))]

theorem softmax_link (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1) {h t : ℝ}
    (o : Osc f g h) (size : reject g a ≤ sig t) : reject f a ≤ sig (t+h) := by
  have e := (le_div_iff₀ (by positivity : 0 < 1+exp t)).mp size
  have b := mul_le_mul_of_nonneg_right
    (show reject g a ≤ exp t * (1-reject g a) by linarith)
    (mul_nonneg (exp_pos h).le (sub_nonneg.mpr (reject_range ha f).2))
  have hg : 0 < 1-reject g a := sub_pos.mpr (size.trans_lt
    ((div_lt_one (by positivity)).mpr (by linarith)))
  unfold sig
  rw [exp_add, le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hg
  linarith [softmax_odds ha o]

lemma binary_reject (u : ℝ) :
    reject (fun i : Bool => if i then u else 0) (fun i => if i then 1 else 0) = sig u := by
  simp [reject,soft,sig,add_comm]

theorem token_tv (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1) {h : ℝ} (hh : 0 ≤ h)
    (o : Osc f g h) : reject f a - reject g a ≤ tanh (h/4) := by
  let r := exp (h/2)
  have hr : 1 ≤ r := one_le_exp_iff.mpr (by linarith)
  have hp : 0 < r := exp_pos _
  have et : tanh (h/4) = (r-1)/(r+1) := by
    rw [tanh_eq, div_eq_div_iff (by positivity) (by positivity)]
    unfold r
    have e : exp (h/2) * exp (-(h/4)) = exp (h/4) := by
      rw [← exp_add]; congr 1; ring
    linarith
  have ho := softmax_odds ha o
  rw [show exp h = r^2 by unfold r; rw [sq, ← exp_add]; congr 1; ring] at ho
  have hg := reject_range ha g
  have hpos : 0 < 1+(r^2-1)*reject g a :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg (by nlinarith) hg.1)
  rw [et, le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hpos
  linarith [mul_le_mul_of_nonneg_left ho (show 0 ≤ r+1 by positivity),
    mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg ((r+1)*reject g a-1))]

end Test

def Test (f : ℝ → ℝ) := Measurable f ∧ ∀ x, f x ∈ Set.Icc (0 : ℝ) 1
def smooth (v : ℝ≥0) (f : ℝ → ℝ) (x : ℝ) := ∫ z, f z ∂gaussianReal x v

variable {f g : ℝ → ℝ} {v : ℝ≥0}

lemma Test.comp (hf : Test f) (hg : Measurable g) : Test (fun u => f (g u)) :=
  ⟨hf.1.comp hg, fun _ => hf.2 _⟩

lemma Test.norm (hf : Test f) (u : ℝ) : ‖f u‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (hf.2 u).1]
  exact (hf.2 u).2

lemma Test.int (hf : Test f) (μ : Measure ℝ) [IsFiniteMeasure μ] : Integrable f μ :=
  (integrable_const (1 : ℝ)).mono' hf.1.aestronglyMeasurable (ae_of_all _ hf.norm)

lemma Test.sm (hf : Test f) (v : ℝ≥0) : Test (smooth v f) := by
  refine ⟨(hf.1.stronglyMeasurable.integral_kernel
    (κ := noise id measurable_id v)).measurable, fun u => ?_⟩
  refine ⟨integral_nonneg (fun z => (hf.2 z).1), ?_⟩
  simpa [smooth] using integral_mono (hf.int (gaussianReal u v)) (integrable_const (1 : ℝ))
    (fun z => (hf.2 z).2)

lemma smooth_shift (hf : Test f) (x y : ℝ) (v : ℝ≥0) :
    smooth v f (x+y) = smooth v (fun z => f (z+y)) x := by
  unfold smooth
  rw [← gaussianReal_map_add_const, integral_map (by fun_prop) hf.1.aestronglyMeasurable]

lemma Test.density (hf : Test f) (x : ℝ) (v : ℝ≥0) :
    Integrable (fun z => gaussianPDFReal x v z * f z) :=
  (integrable_gaussianPDFReal _ _).mul_bdd hf.1.aestronglyMeasurable (ae_of_all _ hf.norm)

/-- A single crossing in the unfavorable direction cannot improve
power after shifting the normal mean to the right. -/
theorem crossing (hf : Test f) (hg : Test g) (hv : v ≠ 0)
    (cross : ∀ a b, f a < g a → g b < f b → b ≤ a)
    (base : smooth v f 0 ≤ smooth v g 0) {d : ℝ} (hd : 0 ≤ d) :
    smooth v f d ≤ smooth v g d := by
  let R := fun z : ℝ => exp ((2*d*z-d^2)/(2*v))
  have mono : Monotone R := by
    intro a b hab
    apply exp_le_exp.mpr
    gcongr
  have eq (z : ℝ) : gaussianPDFReal d v z = R z * gaussianPDFReal 0 v z := by
    unfold R gaussianPDFReal
    rw [mul_left_comm, ← exp_add]
    congr 2
    ring
  let F := fun m z : ℝ => gaussianPDFReal m v z * f z - gaussianPDFReal m v z * g z
  have int (m : ℝ) : Integrable (F m) := (hf.density m v).sub (hg.density m v)
  have iff (m : ℝ) : smooth v f m ≤ smooth v g m ↔ (∫ z, F m z) ≤ 0 := by
    unfold smooth F
    rw [integral_sub (hf.density _ _) (hg.density _ _), sub_nonpos,
      integral_gaussianReal_eq_integral_smul hv, integral_gaussianReal_eq_integral_smul hv]
    rfl
  rw [iff] at base ⊢
  have mul (z : ℝ) : F d z = R z * F 0 z := by unfold F; rw [eq]; ring
  by_cases hn : ∃ a, f a < g a
  · obtain ⟨a,ha⟩ := hn
    let S := insert (0 : ℝ) (R '' {z | g z < f z})
    have ub (w : ℝ) (hw : f w < g w) : R w ∈ upperBounds S := by
      rintro _ (rfl | ⟨b,hb,rfl⟩)
      · exact (exp_pos _).le
      exact mono (cross w b hw hb)
    have hS : BddAbove S := ⟨_, ub a ha⟩
    have hc : 0 ≤ sSup S := le_csSup hS (Set.mem_insert _ _)
    have bound : F d ≤ fun z => sSup S * F 0 z := by
      intro z
      rw [mul]
      rcases lt_trichotomy (f z) (g z) with hz|hz|hz
      · exact mul_le_mul_of_nonpos_right (csSup_le (Set.insert_nonempty _ _) (ub z hz))
          (sub_nonpos.mpr (mul_le_mul_of_nonneg_left hz.le (gaussianPDFReal_nonneg _ _ _)))
      · simp [F,hz]
      exact mul_le_mul_of_nonneg_right (le_csSup hS (Set.mem_insert_of_mem _ ⟨z,hz,rfl⟩))
        (sub_nonneg.mpr (mul_le_mul_of_nonneg_left hz.le (gaussianPDFReal_nonneg _ _ _)))
    apply (integral_mono (int d) ((int 0).const_mul _) bound).trans
    rw [integral_const_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hc base
  · push Not at hn
    have hp : 0 ≤ F 0 := fun z => sub_nonneg.mpr
      (mul_le_mul_of_nonneg_left (hn z) (gaussianPDFReal_nonneg _ _ _))
    have ae := (integral_eq_zero_iff_of_nonneg hp (int 0)).mp
      (le_antisymm base (integral_nonneg hp))
    apply le_of_eq
    calc
      _ = ∫ _ : ℝ, (0 : ℝ) := integral_congr_ae (by
        filter_upwards [ae] with z hz
        rw [mul,hz]; simp)
      _ = 0 := by simp

lemma smooth_affine (hf : Test f) (v V : ℝ≥0) (m q t : ℝ) :
    smooth v (fun z => smooth V f (q*z+t)) m =
      smooth (NNReal.mk (q^2) (sq_nonneg q) * v + V) f (q*m+t) := by
  let A := noise (fun z => q*z+t) (by fun_prop) V
  let B := noise id measurable_id v
  have eq : (A ∘ₖ B) m = gaussianReal (q*m+t) (NNReal.mk (q^2) (sq_nonneg q) * v + V) :=
    gaussian_mix m t q v V
  unfold smooth
  rw [← eq, Kernel.integral_comp (hf.int _)]
  rfl

lemma sig_test : Test sig := ⟨by unfold sig; fun_prop, sig_range⟩

lemma smooth_mono (v : ℝ≥0) : Monotone (smooth v sig) := by
  intro u w h
  rw [← zero_add u, smooth_shift sig_test, ← zero_add w, smooth_shift sig_test]
  exact integral_mono ((sig_test.comp (measurable_id.add_const u)).int _)
    ((sig_test.comp (measurable_id.add_const w)).int _) (fun _ => sig_mono (add_le_add le_rfl h))

lemma orient (hf : Test f) {s : ℝ} (hs : |s| = 1) (u d : ℝ) (v : ℝ≥0) :
    smooth v (fun z => f (s*z+u)) d = smooth v f (s*d+u) := by
  have sq : NNReal.mk (s^2) (sq_nonneg s) = 1 := by
    apply NNReal.eq
    change s^2 = (1 : ℝ)
    rw [← sq_abs, hs, one_pow]
  unfold smooth
  conv_rhs => rw [← gaussianReal_map_add_const,
    show gaussianReal (s*d) v = (gaussianReal d v).map (s * ·) by
      rw [gaussianReal_map_const_mul,sq,one_mul],
    Measure.map_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) hf.1.aestronglyMeasurable]
  rfl

/-- Scalar link smoothing in threshold form, avoiding inverse conventions. -/
theorem smoothing {b : ℝ} {V : ℝ≥0} (hv : v ≠ 0) (hf : Test f)
    (link : Linked f (smooth V sig) b) :
    Linked (smooth v f) (smooth (NNReal.mk (b^2) (sq_nonneg b)*v+V) sig) b := by
  intro u w t size
  obtain ⟨s,hs,eq⟩ : ∃ s : ℝ, |s| = 1 ∧ s*|w-u|+u = w := by
    rcases le_total u w with e|e
    · exact ⟨1,abs_one,by rw [abs_of_nonneg (sub_nonneg.mpr e)]; ring⟩
    exact ⟨-1,by simp,by rw [abs_of_nonpos (sub_nonpos.mpr e)]; ring⟩
  have ht := hf.comp (show Measurable (fun z : ℝ => s*z+u) by fun_prop)
  have hg := (sig_test.sm V).comp (show Measurable (fun z : ℝ => b*z+t) by fun_prop)
  have cr : ∀ a c : ℝ, f (s*a+u) < smooth V sig (b*a+t) →
      smooth V sig (b*c+t) < f (s*c+u) → c ≤ a := by
    intro a c ha hc
    by_contra! e
    have d := link _ (s*c+u) _ ha.le
    rw [show s*c+u-(s*a+u) = s*(c-a) by ring, abs_mul, hs, one_mul,
      abs_of_nonneg (sub_nonneg.mpr e.le), show b*a+t+b*(c-a) = b*c+t by ring] at d
    exact hc.not_ge d
  have base : smooth v (fun z => f (s*z+u)) 0 ≤
      smooth v (fun z => smooth V sig (b*z+t)) 0 := by
    rw [orient hf hs, smooth_affine sig_test]
    simpa using size
  have d := crossing ht hg hv cr base (abs_nonneg (w-u))
  rw [orient hf hs, eq, smooth_affine sig_test, add_comm (b*|w-u|)] at d
  exact d

structure Common where
  var : ℝ≥0
  pos : var ≠ 0
  map : ℝ → ℝ
  meas : Measurable map
  lip : ∀ u w, |map u-map w| ≤ |u-w|

def back (f : ℝ → ℝ) : List Common → ℝ → ℝ
  | [] => f
  | i :: t => smooth i.var (fun z => back f t (i.map z))

def variance : List Common → ℝ≥0
  | [] => 0
  | i :: t => i.var + variance t

lemma backward (hf : Test f) {b : ℝ} (hb : 0 ≤ b) (link : Linked f sig b)
    (s : List Common) :
    Test (back f s) ∧ Linked (back f s)
      (smooth (NNReal.mk (b^2) (sq_nonneg b) * variance s) sig) b := by
  induction s with
  | nil => simpa [back,variance,show smooth 0 sig = sig by ext; simp [smooth]] using And.intro hf link
  | cons i t ih =>
    rw [back, variance, mul_add]
    have hm := ih.1.comp i.meas
    refine ⟨hm.sm _, smoothing i.pos hm ?_⟩
    intro u w a d
    exact (ih.2 _ _ _ d).trans (smooth_mono _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left (i.lip w u) hb)))

theorem token_envelope {ι : Type} [Fintype ι] [Nonempty ι]
    {a : ι → ℝ} (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    (logits : ℝ → ι → ℝ) (hm : ∀ i, Measurable (fun u => logits u i))
    {b : ℝ} (hb : 0 ≤ b) (ho : ∀ u w, Osc (logits u) (logits w) (b*|u-w|))
    (s : List Common) :
    Linked (back (fun u => reject (logits u) a) s)
      (smooth (NNReal.mk (b^2) (sq_nonneg b) * variance s) sig) b := by
  refine (backward ⟨?_,fun u => reject_range ha (logits u)⟩ hb
    (fun u w _ size => softmax_link ha (ho w u) size) s).2
  unfold reject soft
  fun_prop

theorem token_sharp (s : List Common) (b t u : ℝ) :
    back (fun x => reject (fun i : Bool => if i then b*x+t else 0)
      (fun i => if i then 1 else 0)) (s.map (fun i => ⟨i.var, i.pos, id, measurable_id, fun _ _ => le_rfl⟩)) u =
      smooth (NNReal.mk (b^2) (sq_nonneg b)*variance s) sig (b*u+t) := by
  simp_rw [binary_reject]
  induction s generalizing u with
  | nil => simp [back,variance,smooth]
  | cons i s ih =>
    simp only [List.map_cons,back,id_eq,variance,mul_add]
    simp_rw [ih]
    exact smooth_affine sig_test _ _ _ _ _

open Filter Topology

theorem intercept (v : ℝ≥0) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ t, smooth v sig t = u := by
  let μ := gaussianReal 0 v
  let F := fun t z : ℝ => sig (z+t)
  have he : smooth v sig = fun t => ∫ z, F t z ∂μ := by
    funext t
    simpa [F,μ,smooth] using smooth_shift sig_test 0 t v
  rw [he]
  have hm (t : ℝ) : AEStronglyMeasurable (F t) μ :=
    (sig_test.comp (measurable_id.add_const t)).1.aestronglyMeasurable
  have hb (t : ℝ) : ∀ᵐ z ∂μ, ‖F t z‖ ≤ 1 := ae_of_all _ fun _ => sig_test.norm _
  have hc := continuous_of_dominated hm hb (integrable_const (1 : ℝ))
    (ae_of_all _ fun z => by unfold F sig; fun_prop (disch := intro; positivity))
  have lim {l : Filter ℝ} [l.IsCountablyGenerated] {a : ℝ}
      (hl : ∀ z, Tendsto (fun t => F t z) l (𝓝 a)) :
      Tendsto (fun t => ∫ z, F t z ∂μ) l (𝓝 a) := by
    simpa using tendsto_integral_filter_of_dominated_convergence
      (μ := μ) (l := l) (f := fun _ => a) (fun _ => 1)
      (Eventually.of_forall hm) (Eventually.of_forall hb) (integrable_const _)
      (ae_of_all _ hl)
  have lo : Tendsto (fun t => ∫ z, F t z ∂μ) atBot (𝓝 0) := by
    apply lim
    intro z
    have d := tendsto_exp_atBot.const_mul (exp z)
    simpa [F,sig,exp_add,Pi.div_def] using d.div (d.const_add 1) (by simp)
  have hi : Tendsto (fun t => ∫ z, F t z ∂μ) atTop (𝓝 1) := by
    apply lim
    intro z
    have d := (tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul (exp (-z))
    have h := (d.const_add 1).inv₀ (by simp)
    simp only [mul_zero,add_zero,inv_one,Function.comp_def] at h
    apply h.congr
    intro t
    unfold F sig
    rw [exp_add,exp_neg,exp_neg]
    field_simp; ring
  obtain ⟨a,ha⟩ := (lo.eventually (gt_mem_nhds hu.1)).exists
  obtain ⟨b,hb'⟩ := (hi.eventually (lt_mem_nhds hu.2)).exists
  exact intermediate_value_univ a b hc ⟨ha.le,hb'.le⟩

theorem token_hockey {b D t ε : ℝ} (hf : Linked f (smooth v sig) b)
    (size : f 0 = smooth v sig t) (hd : 0 ≤ D) :
    f D - exp ε * f 0 ≤ smooth v sig (t+b*D) - exp ε * smooth v sig t := by
  have h := hf 0 D t size.le
  rw [sub_zero,abs_of_nonneg hd] at h
  rw [size]
  exact sub_le_sub h le_rfl

/-! ## Gaussian testing via supporting lines -/

def cut (z : ℝ) : ℝ := if 0 < z then 1 else 0
lemma cut_test : Test cut := by
  refine ⟨Measurable.ite measurableSet_Ioi measurable_const measurable_const, ?_⟩
  intro z
  unfold cut
  split <;> simp

/-- All hockey-stick inequalities for the pair N(C,C), N(0,C).
The parameter t is the negative of the threshold. -/
def Dom (C : ℝ≥0) (a b : ℝ) :=
  ∀ t : ℝ, a - smooth C cut (C+t) ≤ exp (-t-C/2)*(b-smooth C cut t)

lemma dom_zero {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) : Dom 0 a a := by
  intro t
  simp only [smooth,gaussianReal_zero_var,integral_dirac,NNReal.coe_zero,zero_add,
    zero_div,sub_zero,cut]
  split
  · next e =>
      nlinarith [(exp_le_one_iff.mpr (neg_nonpos.mpr e.le)),ha.2]
  · next e =>
      simpa using le_mul_of_one_le_left ha.1 (one_le_exp_iff.mpr (neg_nonneg.mpr (le_of_not_gt e)))

lemma dom_average (hf : Test f) (hg : Test g) {C : ℝ≥0}
    (dom : ∀ z, Dom C (f z) (g z)) (v : ℝ≥0) :
    Dom C (smooth v f 0) (smooth v g 0) := by
  intro t
  have b := integral_mono ((hf.int (gaussianReal 0 v)).sub (integrable_const _))
    (((hg.int _).sub (integrable_const _)).const_mul _) (fun z => dom z t)
  simpa [integral_sub, integral_const_mul, hf.int, hg.int, smooth] using b

lemma gaussian_price (a z t H : ℝ) (_hv : v ≠ 0) :
    gaussianPDFReal a v z * exp (-(a/v*z+t)-H/2) =
      exp (-t-(a^2/v+H)/2)*gaussianPDFReal 0 v z := by
  unfold gaussianPDFReal
  rw [mul_assoc, mul_left_comm (exp _), ← exp_add, ← exp_add]
  congr 2
  ring

lemma dom_shift (hf : Test f) (hg : Test g) {C : ℝ≥0}
    (dom : ∀ z, Dom C (f z) (g z)) (hv : v ≠ 0) (a : ℝ) :
    Dom (NNReal.mk ((a/(v : ℝ))^2) (sq_nonneg _) * v + C)
      (smooth v f a) (smooth v g 0) := by
  intro t
  let q := a/(v : ℝ)
  let A := fun z => smooth C cut (q*z+(C+t))
  let B := fun z => smooth C cut (q*z+t)
  have hA : Test A := (cut_test.sm _).comp (by fun_prop)
  have hB : Test B := (cut_test.sm _).comp (by fun_prop)
  have hn := NNReal.coe_ne_zero.mpr hv
  have eq : ((NNReal.mk (q^2) (sq_nonneg _) * v + C : ℝ≥0) : ℝ) = a^2/v+C := by
    change q^2*(v : ℝ)+C = _
    unfold q
    field_simp
  have ea : q*a+(C+t) = a^2/v+C+t := by unfold q; ring
  change smooth v f a - smooth _ cut (((NNReal.mk (q^2) (sq_nonneg _) * v + C : ℝ≥0) : ℝ)+t) ≤ _
  rw [eq, ← ea, ← smooth_affine cut_test v C a q (C+t),
    show smooth _ cut t = smooth v B 0 by unfold B; rw [smooth_affine cut_test]; simp [q]]
  change smooth v f a - smooth v A a ≤ exp (-t-(a^2/v+C)/2)*(smooth v g 0-smooth v B 0)
  unfold smooth
  simp only [integral_gaussianReal_eq_integral_smul hv, smul_eq_mul]
  rw [← integral_sub (hf.density _ _) (hA.density _ _),
    ← integral_sub (hg.density _ _) (hB.density _ _), ← integral_const_mul]
  apply integral_mono ((hf.density _ _).sub (hA.density _ _))
    (((hg.density _ _).sub (hB.density _ _)).const_mul _)
  intro z
  simp only [Pi.sub_apply, ← mul_sub]
  rw [← mul_assoc, ← gaussian_price a z t C hv, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (gaussianPDFReal_nonneg _ _ _)
  unfold A B
  rw [show q*z+(C+t) = C+(q*z+t) by ring]
  exact dom z (q*z+t)

lemma dom_step (hf : Test f) (hg : Test g) {C : ℝ≥0} {y m n a : ℝ}
    (dom : ∀ r s, |r-s| ≤ y → Dom C (f r) (g s)) (hv : v ≠ 0)
    (ha : 0 ≤ a) (hy : 0 ≤ y) (hd : |m-n| ≤ a+y) :
    ∃ V : ℝ≥0, (V : ℝ) = a^2/v+C ∧ Dom V (smooth v f m) (smooth v g n) := by
  obtain ⟨b,hb,he⟩ := translate ha hy hd
  let r := b/a
  have er : r*a = b := by
    rcases ha.eq_or_lt with e|e
    · have h := abs_nonpos_iff.mp (hb.trans e.ge)
      simp [r,h]
    exact div_mul_cancel₀ _ e.ne'
  have hr : r^2 ≤ 1 := by
    have le : |r| ≤ 1 := by
      unfold r
      rw [abs_div,abs_of_nonneg ha]
      exact div_le_one_of_le₀ hb ha
    nlinarith [sq_abs r, abs_nonneg r]
  let W := NNReal.mk ((1-r^2)*v) (mul_nonneg (sub_nonneg.mpr hr) v.coe_nonneg)
  have ev : NNReal.mk (r^2) (sq_nonneg _) * v + W = v := by
    apply NNReal.eq
    change r^2*(v : ℝ)+(1-r^2)*v = v
    ring
  have h1 := (hf.sm W).comp (show Measurable (fun z : ℝ => r*z+(m-b)) by fun_prop)
  have h2 := (hg.sm W).comp (show Measurable (fun z : ℝ => r*z+n) by fun_prop)
  have d : ∀ z, Dom C (smooth W f (r*z+(m-b))) (smooth W g (r*z+n)) := by
    intro z
    rw [← zero_add (r*z+(m-b)), ← zero_add (r*z+n), smooth_shift hf, smooth_shift hg]
    exact dom_average (hf.comp (measurable_id.add_const _)) (hg.comp (measurable_id.add_const _))
      (fun u => dom _ _ (by simpa only [add_sub_add_left_eq_sub, add_sub_add_left_eq_sub] using he)) _
  have s := dom_shift h1 h2 d hv a
  rw [smooth_affine hf, smooth_affine hg, ev, er, add_sub_cancel, mul_zero, zero_add] at s
  refine ⟨_, ?_, s⟩
  have hn := NNReal.coe_ne_zero.mpr hv
  change (a/(v : ℝ))^2*v+C = _
  field_simp

def observe (P : Kernel ℝ ℝ) (f : ℝ → ℝ) (u : ℝ) := ∫ z, f z ∂P u

lemma Test.observeTest (hf : Test f) (P : Kernel ℝ ℝ) [IsMarkovKernel P] :
    Test (observe P f) := by
  refine ⟨(hf.1.stronglyMeasurable.integral_kernel (κ := P)).measurable, fun u =>
    ⟨integral_nonneg (fun z => (hf.2 z).1), ?_⟩⟩
  simpa [observe] using integral_mono (hf.int (P u)) (integrable_const (1 : ℝ))
    (fun z => (hf.2 z).2)

theorem gaussian_testing (h : Chain l P Q) (pay : Pay l x 0 c) (hf : Test f)
    {u w : ℝ} (hd : |u-w| ≤ x) :
    Dom c.toNNReal (observe P f u) (observe Q f w) := by
  induction h generalizing x c u w with
  | nil =>
    cases pay
    have e := sub_eq_zero.mp (abs_nonpos_iff.mp hd)
    simpa [observe,Kernel.id_apply,e] using dom_zero (hf.2 w)
  | @cons i t P Q F G hF hG lip tail ih =>
    cases pay with
    | @cons _ _ _ a y _ k ha hy bal rest =>
      obtain ⟨_,_⟩ := tail.markov
      obtain ⟨V,hV,d⟩ := dom_step (hf.observeTest P) (hf.observeTest Q)
        (fun _ _ h' => ih rest h') (NNReal.coe_ne_zero.mp i.hv.ne') ha hy
        ((lip u w).trans (by linarith))
      rw [Real.coe_toNNReal _ rest.nonneg] at hV
      rw [← hV,Real.toNNReal_coe]
      unfold observe
      rw [Kernel.integral_comp (hf.int _), Kernel.integral_comp (hf.int _)]
      exact d

theorem gaussian_power (h : Chain l P Q) (poly : Polygon l 0 0 H) (hf : Test f)
    (u t : ℝ) (size : observe Q f u ≤ smooth H.toNNReal cut t) :
    observe P f u ≤ smooth H.toNNReal cut (H+t) := by
  have b := gaussian_testing h poly.feasible hf (u := u) (w := u) (by simp) t
  rw [Real.coe_toNNReal _ poly.feasible.nonneg] at b
  exact sub_nonpos.mp (b.trans (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (sub_nonpos.mpr size)))

theorem gaussian_attained (poly : Polygon l 0 0 H) :
    ∃ A B, Chain l A B ∧ ∀ t, ∃ f, Test f ∧
      observe A f 0 = smooth H.toNNReal cut (H+t) ∧ observe B f 0 = smooth H.toNNReal cut t := by
  obtain ⟨A,B,r,V,h,hV,ha,hb⟩ := affine_witness poly
  refine ⟨A,B,h,fun t => ⟨fun z => cut (r*z+t),cut_test.comp (by fun_prop),?_,?_⟩⟩
  · rw [← hV,Real.toNNReal_coe,smooth_shift cut_test]
    have e := ha 0
    simp only [zero_mul,sub_zero,zero_add] at e
    unfold smooth observe
    rw [← hV] at e
    rw [← e, integral_map (by fun_prop) (cut_test.comp (show Measurable (fun z : ℝ => z+t) by fun_prop)).1.aestronglyMeasurable]
  · rw [← hV,Real.toNNReal_coe,← zero_add t,smooth_shift cut_test]
    have e := hb 0
    simp only [zero_mul,add_zero] at e
    unfold smooth observe
    rw [← e, integral_map (by fun_prop) (cut_test.comp (show Measurable (fun z : ℝ => z+t) by fun_prop)).1.aestronglyMeasurable]
    simp

/-! ## Negative controls and local reverse KL obstruction -/

def binaryKL (u : ℝ) := sig u*u - log (1+exp u) + log 2
def score (u : ℝ) := u*sig u*(1-sig u)
def curvature (u : ℝ) := sig u*(1-sig u)*(1+u*(1-2*sig u))

lemma sig_deriv (u : ℝ) : HasDerivAt sig (sig u*(1-sig u)) u := by
  convert! (hasDerivAt_exp u).div ((hasDerivAt_exp u).const_add 1) (by positivity) using 1
  unfold sig
  field_simp

lemma kl_deriv (u : ℝ) : HasDerivAt binaryKL (score u) u := by
  convert! (((sig_deriv u).mul (hasDerivAt_id' u)).sub
    (((hasDerivAt_exp u).const_add 1).log (by positivity))).add_const (log 2) using 1
  unfold score sig
  ring

lemma score_deriv (u : ℝ) : HasDerivAt score (curvature u) u := by
  convert! ((hasDerivAt_id' u).mul (sig_deriv u)).mul ((sig_deriv u).const_sub 1) using 1
  unfold curvature
  simp only [Pi.mul_apply]
  ring

theorem kl_obstruction : deriv (deriv binaryKL) 2 = curvature 2 ∧ curvature 2 < 0 := by
  refine ⟨?_,?_⟩
  · rw [show deriv binaryKL = score from funext fun u => (kl_deriv u).deriv]
    exact (score_deriv _).deriv
  have he : 3 < exp 2 := by
    rw [show (2 : ℝ) = 1+1 by norm_num,exp_add]
    nlinarith [exp_one_gt_two]
  have h : 3/4 < sig 2 := (lt_div_iff₀ (by positivity)).mpr (by linarith)
  have h' : sig 2 < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  exact mul_neg_of_pos_of_neg (mul_pos (by linarith : 0 < sig 2) (sub_pos.mpr h')) (by linarith)

def tilted (η lam β u : ℝ) :=
  u - η*(lam*u + β*score u - (lam*2 + β*score 2))

def path (F : ℝ → ℝ) : List ℝ → ℝ → ℝ
  | [], _ => 2
  | a :: l, e => F (path F l e) + e*a

def linearPath (r : ℝ) : List ℝ → ℝ
  | [] => 0
  | a :: l => r*linearPath r l+a

/-- Innovations (including any private shifts) are listed last first. -/
theorem kl_path_limit (η lam β : ℝ) (l : List ℝ) :
    Tendsto (fun e => (path (tilted η lam β) l e - 2)/e) (𝓝[>] 0)
      (𝓝 (linearPath (1-η*(lam+β*curvature 2)) l)) := by
  let F := tilted η lam β
  let r := 1-η*(lam+β*curvature 2)
  have h : HasDerivAt F r 2 := by
    convert! (hasDerivAt_id' (2 : ℝ)).sub
      (((((hasDerivAt_id' (2 : ℝ)).const_mul lam).add
      ((score_deriv 2).const_mul β)).sub_const (lam*2 + β*score 2)).const_mul η) using 1
    simp [r]
  have work : path F l 0 = 2 ∧ HasDerivAt (path F l) (linearPath r l) 0 := by
    induction l with
    | nil => exact ⟨rfl,hasDerivAt_const _ _⟩
    | cons a t ih =>
      refine ⟨by simp [path,ih.1,F,tilted],?_⟩
      have h' : HasDerivAt F r (path F t 0) := by rw [ih.1]; exact h
      simpa only [one_mul,linearPath,path,Pi.add_def,Function.comp_def] using
        (h'.comp 0 ih.2).add ((hasDerivAt_id' (0 : ℝ)).mul_const a)
  simpa only [zero_add,work.1,smul_eq_mul,div_eq_inv_mul,F,r] using work.2.tendsto_slope_zero_right

theorem curvature_threshold {η β : ℝ} (he : 0 < η) (hb : 0 < β) (lam : ℝ) :
    0 < -β*curvature 2 ∧
    (1 < 1-η*(lam+β*curvature 2) ↔ lam < -β*curvature 2) ∧
    (1 = 1-η*(lam+β*curvature 2) ↔ lam = -β*curvature 2) := by
  refine ⟨mul_pos_of_neg_of_neg (neg_neg_of_pos hb) kl_obstruction.2,?_,?_⟩
  · constructor
    · intro h
      by_contra! e
      linarith [mul_nonneg he.le (show 0 ≤ lam+β*curvature 2 by linarith)]
    · intro h
      linarith [mul_neg_of_pos_of_neg he (show lam+β*curvature 2 < 0 by linarith)]
  · rw [eq_sub_iff_add_eq,add_eq_left,mul_eq_zero,or_iff_right he.ne']
    constructor <;> intro <;> linarith

/-! ## The virtual final payment -/

lemma split_payment (i : Step) (hx : 0 ≤ x) (h : Pay (l ++ [i]) x 0 c) :
    ∃ z k, Pay l x z k ∧ 0 ≤ z ∧ c = k + (z+i.d)^2 / i.v := by
  induction l generalizing x c with
  | nil =>
    cases h with
    | cons ha hy eq tail =>
      cases tail
      simp only [add_zero] at eq
      exact ⟨_,_,.nil _ hx,hx,by rw [eq]; ring⟩
  | cons j l ih =>
    cases h with
    | cons ha hy eq rest =>
      obtain ⟨z,k,p,hz,e⟩ := ih hy rest
      exact ⟨_,_,.cons ha hy eq p,hz,by rw [e]; ring⟩

def virtual (n : ℕ) (b : ℝ) (hn : 0 < n) (hb : 0 < b) : Step :=
  ⟨0,NNReal.mk (4/(n*b^2)) (by positivity),le_rfl,show (0 : ℝ) < 4/(n*b^2) by positivity⟩

theorem extended_api {ι : Type} [Fintype ι] [Nonempty ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {n : ℕ} {L τ : ℝ} (hn : 0 < n) (ht : 0 < τ) (hL : 0 < L)
    (chain : Chain l P Q) (hr : 1 < α) (K : Kernel ℝ Ω) [IsMarkovKernel K]
    (tree : ∀ z, 0 ≤ z → ∀ u w, |u-w| ≤ z → Draw ι Ω (L/τ*z) n (K u) (K w))
    (poly : Polygon (l ++ [virtual n (L/τ) hn (div_pos hL ht)]) 0 0 H) (u : ℝ) :
    renyiDiv α ((K ∘ₖ P) u) ((K ∘ₖ Q) u) ≤ ENNReal.ofReal (α*H/2) := by
  obtain ⟨z,k,pay,hz,eq⟩ := split_payment _ le_rfl poly.feasible
  have b := joint_api chain pay hr ht K (tree z hz) u
  apply b.1.trans
  apply ENNReal.ofReal_le_ofReal
  apply b.2.trans_eq
  change H = k + (z+0)^2 / (4/(n*(L/τ)^2)) at eq
  rw [eq]
  field_simp
  ring

def signal : List Step → ℝ
  | [] => 0
  | i :: t => i.d + signal t

lemma scale_payment (pay : Pay l x z c) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {u : ℝ} (hu : t*x ≤ u) :
    Pay l u (u-t*x+(1-t)*signal l+t*z) (t^2*c) := by
  induction pay generalizing u with
  | nil x hx =>
    rw [signal,show u-t*x+(1-t)*0+t*x = u by ring,mul_zero]
    exact .nil u (by nlinarith [ht.1])
  | @cons i l x a y z c ha hy bal rest ih =>
    have le : t*y ≤ u+i.d-t*a := by
      linarith [congrArg (t * ·) bal, mul_nonneg (sub_nonneg.mpr ht.2) i.hd]
    have h := ih le
    rw [signal,show u-t*x+(1-t)*(i.d+signal l) = u+i.d-t*a-t*y+(1-t)*signal l by
      linarith [congrArg (t * ·) bal],
      show t^2*(a^2 / (i.v : ℝ)+c) = (t*a)^2 / i.v + t^2*c by ring]
    exact .cons (mul_nonneg ht.1 ha) ((mul_nonneg ht.1 hy).trans le) (by ring) h

lemma pay_append {i : Step} (p : Pay l x z c) (hz : 0 ≤ z) (hi : i.d = 0) :
    Pay (l ++ [i]) x 0 (c+z^2/i.v) := by
  induction p with
  | nil x hx =>
    rw [zero_add,← add_zero (x^2 / (i.v : ℝ))]
    exact .cons hx le_rfl (by rw [hi]) (.nil _ le_rfl)
  | cons ha hy eq _ ih =>
    rw [add_assoc]
    exact .cons ha hy eq (ih hz)

theorem strict_improvement {i : Step} {G : ℝ} (hi : i.d = 0)
    (h : Polygon l 0 0 H) (hH : 0 < H) (ext : Polygon (l ++ [i]) 0 0 G) :
    G ≤ H * signal l ^ 2 / (H*i.v+signal l ^ 2) ∧ G < H := by
  let D := signal l
  let t := D^2/(H*i.v+D^2)
  have hv := i.hv
  have hp : 0 < H*i.v+D^2 := by positivity
  have ht : t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by unfold t; positivity,(div_le_one hp).mpr (le_add_of_nonneg_left (by positivity))⟩
  have a := scale_payment h.feasible ht (u := 0) (by simp)
  simp only [mul_zero,sub_zero,add_zero,zero_add] at a
  have hd : 0 ≤ signal l := by
    clear h ext a ht hp
    induction l with
    | nil => exact le_rfl
    | cons j l ih => exact add_nonneg j.hd ih
  have b := (polygon_minimum ext).2 (pay_append a (mul_nonneg (sub_nonneg.mpr ht.2) hd) hi)
  have e : t^2*H+((1-t)*D)^2 / i.v = H*D^2/(H*i.v+D^2) := by
    unfold t
    field_simp
    ring
  rw [← show D = signal l from rfl, e] at b
  exact ⟨b,b.trans_lt ((div_lt_iff₀ hp).mpr (by nlinarith [mul_pos (sq_pos_of_pos hH) hv]))⟩

def visit : Step := ⟨1,1,by norm_num,by norm_num⟩
def quiet : Step := ⟨0,1,by norm_num,by norm_num⟩

theorem concrete : Polygon [visit,quiet] 0 0 (1/2) ∧
    Polygon [quiet,visit] 0 0 1 ∧ transcript [visit,quiet] = 1 := by
  constructor
  · have t : Polygon [quiet] (1/2) (1/2) (1/4) := by
      convert Polygon.cons (i := quiet) (x := 1/2) (p := 1/2) (q := 1/2)
        (by norm_num) le_rfl (by ring) le_rfl (by norm_num [quiet]) (.nil _) using 1
      norm_num [quiet]
    convert Polygon.cons (i := visit) (x := 0) (p := 0) le_rfl (by norm_num : (0 : ℝ) ≤ 1/2)
      (by ring) (by norm_num) (by norm_num [visit]) t using 1
    norm_num [visit]
  refine ⟨?_,by norm_num [transcript,visit,quiet]⟩
  have t : Polygon [visit] 0 0 1 := by
    convert Polygon.cons (i := visit) (x := 0) (p := 0) (q := 1)
      le_rfl zero_le_one (by ring) le_rfl (by norm_num [visit]) (.nil _) using 1
    norm_num [visit]
  convert Polygon.cons (i := quiet) (x := 0) (p := 0) (q := 0)
    le_rfl le_rfl (by ring) le_rfl (by norm_num [quiet]) t using 1
  norm_num


/-- The maximizing endpoint mass, in closed form. -/
def star (α h : ℝ) :=
  ((exp (α*h)-1)-α*(exp h-1))/((α-1)*(exp (α*h)-1)*(exp h-1))

lemma binary_positive (hr : 1 < α) {h : ℝ} (hh : 0 < h) :
    0 < binaryCost α h (1/2) := by
  have hp := one_lt_exp_iff.mpr hh
  have e := (strictConvexOn_rpow hr).2 (Set.mem_Ici.mpr zero_le_one)
    (Set.mem_Ici.mpr (exp_pos h).le) hp.ne
    (show (0 : ℝ) < 1/2 by norm_num) (show (0 : ℝ) < 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, mul_one, Real.one_rpow] at e
  have b : Z (1/2) h ^ α < Z (1/2) (α*h) := by
    unfold Z
    rw [mul_comm α, exp_mul, show (1 : ℝ)-1/2 = 1/2 by norm_num]
    exact e
  apply div_pos _ (sub_pos.mpr hr)
  apply sub_pos.mpr
  have ht := Z_pos (show (1/2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by norm_num) h
  rw [← Real.log_rpow ht]
  exact Real.log_lt_log (by positivity) b

theorem M_exact (hr : 1 < α) {h : ℝ} (hh : 0 < h) :
    star α h ∈ Set.Ioo (0 : ℝ) 1 ∧ M α h = binaryCost α h (star α h) := by
  have hc : ContinuousOn (binaryCost α h) (Set.Icc (0 : ℝ) 1) := by
    unfold binaryCost
    have hc' (s : ℝ) : ContinuousOn (fun t => log (Z t s)) (Set.Icc (0 : ℝ) 1) :=
      (show Continuous (fun t => Z t s) by unfold Z; fun_prop).continuousOn.log
        (fun _ ht => (Z_pos ht s).ne')
    exact ((hc' _).sub (continuousOn_const.mul (hc' _))).div_const _
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one) hc
  have hp := (binary_positive hr hh).trans_le (hm (show (1/2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by norm_num))
  have hi : t ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne ht.1 ?_,lt_of_le_of_ne ht.2 ?_⟩ <;> intro e <;> subst t <;>
      simp [binaryCost,Z] at hp
  have dz (s : ℝ) : HasDerivAt (fun u => log (Z u s)) ((exp s-1)/Z t s) t := by
    apply HasDerivAt.log (f := fun u => Z u s) _ (Z_pos ht s).ne'
    convert! ((hasDerivAt_id' t).const_sub 1).add ((hasDerivAt_id' t).mul_const (exp s)) using 1
    ring
  have d := (hm.isLocalMax (Icc_mem_nhds hi.1 hi.2)).hasDerivAt_eq_zero
    (((dz (α*h)).sub ((dz h).const_mul α)).div_const (α-1))
  have ha := Z_pos ht (α*h)
  have hb := Z_pos ht h
  have h1 := sub_pos.mpr hr
  have h2 := sub_pos.mpr (one_lt_exp_iff.mpr hh)
  have h3 := sub_pos.mpr (one_lt_exp_iff.mpr (mul_pos (by linarith : 0 < α) hh))
  have eq : star α h = t := by
    unfold star
    rw [div_eq_iff (by positivity)]
    field_simp at d
    unfold Z at d
    linarith
  rw [eq]
  refine ⟨hi,le_antisymm ?_ (cost_le_M hr h ht)⟩
  apply csSup_le ((Set.nonempty_Icc.mpr zero_le_one).image _)
  rintro _ ⟨u,hu,rfl⟩
  exact hm hu

theorem M_zero (hr : 1 < α) : M α 0 = 0 := by
  have h := M_quadratic hr 0
  simpa using le_antisymm (show M α 0 ≤ 0 by simpa using h.2) h.1

/-! ## Transcript equality and terminal rescaling -/

def Ordered : List Step → ℝ → Prop
  | [], _ => True
  | i :: s, r => r ≤ i.d/i.v ∧ Ordered s (i.d/i.v)

lemma raw_pay (l : List Step) : Pay l 0 0 (transcript l) := by
  induction l with
  | nil => exact .nil 0 le_rfl
  | cons i l ih => exact .cons i.hd le_rfl (by ring) ih

lemma raw_ordered (h : Polygon l x p H) (hx : x = 0) (e : H = transcript l) :
    Ordered l p := by
  induction h with
  | nil => trivial
  | @cons i l x p q y H hp inc touch hy bal rest ih =>
    subst x
    have d := rest.dual le_rfl (raw_pay l)
    have hv := i.hv
    rw [transcript] at e
    have he : (i.d-i.v*q)^2 / (i.v : ℝ) ≤ 0 := by
      rw [show (i.d-i.v*q)^2 / (i.v : ℝ) = i.d^2/i.v-2*q*i.d+i.v*q^2 by
        field_simp; ring]
      linarith [congrArg (q * ·) bal]
    have hq : i.d = i.v*q := sub_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (by simpa using (div_le_iff₀ hv).mp he) (sq_nonneg _)))
    rw [Ordered, hq, mul_div_cancel_left₀ _ hv.ne']
    refine ⟨inc, ih (by linarith) ?_⟩
    rw [hq,show (i.v*q)^2 / (i.v : ℝ) = i.v*q^2 by field_simp] at e
    linarith

lemma ordered_raw (l : List Step) (hp : 0 ≤ p) (o : Ordered l p) :
    Polygon l 0 p (transcript l) := by
  induction l generalizing p with
  | nil => exact .nil _
  | cons i l ih =>
    rw [Ordered] at o
    have hv := i.hv
    rw [transcript,show i.d^2 / (i.v : ℝ) = i.v*(i.d/i.v)^2 by field_simp]
    exact .cons hp o.1 (by ring) le_rfl (by rw [mul_div_cancel₀ _ hv.ne']; ring)
      (ih (hp.trans o.1) o.2)

theorem transcript_equality (h : Polygon l 0 0 H) : H = transcript l ↔ Ordered l 0 := by
  refine ⟨raw_ordered h rfl, fun o => ?_⟩
  exact (polygon_minimum h).unique (polygon_minimum (ordered_raw _ le_rfl o))

theorem terminal_rescaling {w r s : ℝ} (hw : 0 < w) (hr : 0 < r)
    (lip : ∀ a b, |f a-g b| ≤ r*|a-b|+s) (a b : ℝ) :
    |w*f (a/(w*r))-w*g (b/(w*r))| ≤ |a-b| + w*s := by
  rw [← mul_sub,abs_mul,abs_of_pos hw]
  apply (mul_le_mul_of_nonneg_left (lip _ _) hw.le).trans
  rw [← sub_div,abs_div,abs_of_pos (mul_pos hw hr),mul_add,← mul_assoc,
    mul_div_cancel₀ _ (mul_pos hw hr).ne']

/-! ## Strict loss from sampling one token -/

lemma integral_strict {μ : Measure ℝ} [NeZero μ] {F G : ℝ → ℝ}
    (hf : Integrable F μ) (hg : Integrable G μ)
    (lt : ∀ᵐ z ∂μ, F z < G z) : (∫ z, F z ∂μ) < ∫ z, G z ∂μ := by
  have hn : 0 ≤ᵐ[μ] G-F := lt.mono fun _ h => sub_nonneg.mpr h.le
  apply lt_of_le_of_ne (integral_mono_ae hf hg (lt.mono fun _ h => h.le))
  intro e
  have eq := (integral_eq_zero_iff_of_nonneg_ae hn (hg.sub hf)).mp
    (by simp only [Pi.sub_apply]; rw [integral_sub hg hf,e,sub_self])
  obtain ⟨z,hz,hz'⟩ := (lt.and eq).exists
  exact (sub_pos.mpr hz).ne' hz'

/-- At the same size, a Gaussian threshold strictly beats every
everywhere-interior randomized test of the scalar weight. -/
theorem strict_gaussian {D k : ℝ} (hd : 0 < D) (hv : v ≠ 0)
    (hf : Test f) (interior : ∀ u, f u ∈ Set.Ioo (0 : ℝ) 1)
    (size : smooth v f 0 ≤ smooth v cut k) :
    smooth v f D < smooth v cut (D+k) := by
  let g := fun z => cut (z+k)
  have hg : Test g := cut_test.comp (measurable_id.add_const k)
  have base : smooth v f 0 ≤ smooth v g 0 := by
    exact
      size.trans_eq (show smooth v cut k = smooth v g 0 by simpa [g] using smooth_shift cut_test 0 k v)
  let R := fun z : ℝ => exp ((2*D*z-D^2)/(2*v))
  have hr : StrictMono R := by
    intro a b hab
    apply exp_lt_exp.mpr
    have := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    gcongr
  have eq (z : ℝ) : gaussianPDFReal D v z = R z * gaussianPDFReal 0 v z := by
    unfold R gaussianPDFReal
    rw [mul_left_comm, ← exp_add]
    congr 2
    ring
  let F := fun m z : ℝ => gaussianPDFReal m v z * f z - gaussianPDFReal m v z * g z
  have int (m : ℝ) : Integrable (F m) := (hf.density m v).sub (hg.density m v)
  have val (m : ℝ) : (∫ z, F m z) = smooth v f m - smooth v g m := by
    unfold F smooth
    rw [integral_sub (hf.density _ _) (hg.density _ _),
      integral_gaussianReal_eq_integral_smul hv, integral_gaussianReal_eq_integral_smul hv]
    rfl
  have strict : ∀ᵐ z, F D z < R (-k)*F 0 z := by
    filter_upwards [volume.ae_ne (-k)] with z hz
    rw [show F D z = R z * F 0 z by unfold F; rw [eq]; ring]
    have pos := gaussianPDFReal_pos 0 v z hv
    rcases hz.lt_or_gt with h|h
    · apply mul_lt_mul_of_pos_right (hr h)
      simp only [F,g,cut,ite_eq_right (show ¬0 < z+k by linarith),mul_zero,sub_zero]
      exact mul_pos pos (interior z).1
    apply mul_lt_mul_of_neg_right (hr h)
    simp only [F,g,cut,ite_eq_left (show 0 < z+k by linarith),mul_one]
    exact sub_neg.mpr (mul_lt_of_lt_one_right pos (interior z).2)
  have b := integral_strict (int D) ((int 0).const_mul _) strict
  rw [integral_const_mul,val,val] at b
  rw [smooth_shift cut_test]
  exact sub_neg.mp (b.trans_le (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (sub_nonpos.mpr base)))

theorem token_strict {D b k t : ℝ} (hd : 0 < D) (hv : v ≠ 0)
    (size : smooth (NNReal.mk (b^2) (sq_nonneg b)*v) sig t ≤ smooth v cut k) :
    smooth (NNReal.mk (b^2) (sq_nonneg b)*v) sig (t+b*D) < smooth v cut (D+k) := by
  have e (u : ℝ) : smooth v (fun z => sig (b*z+t)) u =
      smooth (NNReal.mk (b^2) (sq_nonneg b)*v) sig (b*u+t) := by
    simpa [show smooth 0 sig = sig by ext; simp [smooth]] using smooth_affine sig_test v 0 u b t
  rw [add_comm, ← e]
  exact strict_gaussian hd hv (sig_test.comp (by fun_prop))
    (fun z => ⟨by unfold sig; positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩)
    (by rw [e,mul_zero,zero_add]; exact size)

lemma binary_osc {b : ℝ} (hb : 0 ≤ b) (t u w : ℝ) :
    Osc (fun i : Bool => if i then b*u+t else 0)
      (fun i : Bool => if i then b*w+t else 0) (b*|u-w|) := by
  intro i j
  have hp := mul_le_mul_of_nonneg_left (le_abs_self (u-w)) hb
  have hn := mul_le_mul_of_nonneg_left (neg_le_abs (u-w)) hb
  cases i <;> cases j <;> simp only [Bool.false_eq_true,↓reduceIte] <;> linarith

theorem pointwise_attainment (s : List Common) (b : ℝ) (hb : 0 ≤ b)
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ t : ℝ, (∀ x y, Osc (fun i : Bool => if i then b*x+t else 0)
      (fun i : Bool => if i then b*y+t else 0) (b*|x-y|)) ∧
      smooth (NNReal.mk (b^2) (sq_nonneg b)*variance s) sig t = u ∧
      ∀ D, back (fun x => reject (fun i : Bool => if i then b*x+t else 0)
        (fun i => if i then 1 else 0))
        (s.map (fun i => ⟨i.var,i.pos,id,measurable_id,fun _ _ => le_rfl⟩)) D =
        smooth (NNReal.mk (b^2) (sq_nonneg b)*variance s) sig (t+b*D) := by
  obtain ⟨t,ht⟩ := intercept (NNReal.mk (b^2) (sq_nonneg b)*variance s) hu
  exact ⟨t,binary_osc hb t,ht,fun D => by rw [token_sharp,add_comm t]⟩

omit [MeasurableSpace.CountablyGenerated Ω] in
lemma Draw.mono {ι : Type} [Fintype ι] [MeasurableSpace ι] {n : ℕ} {h h' : ℝ}
    {U V : Measure Ω} (tree : Draw ι Ω h n U V) (le : h ≤ h') :
    Draw ι Ω h' n U V := by
  induction tree with
  | stop μ => exact .stop μ
  | ask hu hv o _ ih => exact .ask hu hv (fun i j => (o i j).trans le) ih

theorem api_schedule {ι : Type} [Fintype ι] [Nonempty ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {n : ℕ} {L τ : ℝ} (hn : 0 < n) (ht : 0 < τ) (hL : 0 < L)
    (chain : Chain l P Q) (hr : 1 < α) (K : Kernel ℝ Ω) [IsMarkovKernel K]
    (tree : ∀ u w, Draw ι Ω (L/τ*|u-w|) n (K u) (K w)) (u : ℝ) :
    ∃ G, Polygon (l ++ [virtual n (L/τ) hn (div_pos hL ht)]) 0 0 G ∧
      renyiDiv α ((K ∘ₖ P) u) ((K ∘ₖ Q) u) ≤ ENNReal.ofReal (α*G/2) ∧
      ∀ H, Polygon l 0 0 H → 0 < H → G < H := by
  obtain ⟨G,p⟩ := schedule_exists (l ++ [virtual n (L/τ) hn (div_pos hL ht)])
  exact ⟨G,p,extended_api hn ht hL chain hr K
    (fun _ _ a b e => (tree a b).mono (mul_le_mul_of_nonneg_left e (by positivity))) p u,
    fun _ poly hp => (strict_improvement rfl poly hp p).2⟩

theorem repeated_control (n : ℕ) :
    Polygon (List.replicate n visit) 0 0 n ∧ transcript (List.replicate n visit) = n := by
  have e : transcript (List.replicate n visit) = n := by
    induction n with
    | zero => simp [transcript]
    | succ n ih => rw [List.replicate_succ,transcript,ih]; simp [visit, add_comm]
  have ord (p : ℝ) (hp : p ≤ 1) : Ordered (List.replicate n visit) p := by
    clear e
    induction n generalizing p with
    | zero => trivial
    | succ n ih =>
      rw [List.replicate_succ,Ordered]
      exact ⟨by simpa [visit] using hp,ih _ (by simp [visit])⟩
  exact ⟨e ▸ ordered_raw _ le_rfl (ord 0 zero_le_one),e⟩

/-! ## Removing conditioning on the common past

A mixture of binary experiments obeys the tangent inequality for the
logistic transition. Gaussian single crossing then gives a supporting
line for the smoothed experiment at every interior size.
-/

def Binary (f : ℝ → ℝ) := Test f ∧
  ∀ z d : ℝ, f (z+d) * (1+(exp d-1)*f z) = exp d*f z

lemma shifted_binary (a : ℝ) : Binary (fun z => sig (z+a)) := by
  refine ⟨sig_test.comp (measurable_id.add_const a), fun z d => ?_⟩
  dsimp only
  unfold sig
  rw [show z+d+a = z+a+d by ring,exp_add (z+a) d]
  field_simp
  ring

lemma tangent (hf : Binary f) (z t : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    (1+(exp d-1)*sig (z+t))^2*(f (z+d)-sig (z+d+t)) ≤ exp d*(f z-sig (z+t)) := by
  have E := sub_nonneg.mpr (one_le_exp_iff.mpr hd)
  have h := hf.2 z d
  have k := (shifted_binary t).2 z d
  have hp := add_pos_of_pos_of_nonneg one_pos (mul_nonneg E (hf.1.2 z).1)
  apply le_of_mul_le_mul_right _ hp
  have sq := mul_nonneg (mul_nonneg (exp_pos d).le E) (sq_nonneg (f z-sig (z+t)))
  linarith only [sq,congrArg ((1+(exp d-1)*sig (z+t))^2 * ·) h,
    congrArg (((1+(exp d-1)*sig (z+t))*(1+(exp d-1)*f z)) * ·) k]

lemma mix_power (hf : Binary f) (hg : Binary g) {d w t : ℝ} (hd : 0 ≤ d)
    (hw : w ∈ Set.Icc (0 : ℝ) 1)
    (size : w*smooth v f 0+(1-w)*smooth v g 0 ≤ smooth v sig t) :
    w*smooth v f d+(1-w)*smooth v g d ≤ smooth v sig (t+d) := by
  let m := fun z => w*f z+(1-w)*g z
  have hw' := sub_nonneg.mpr hw.2
  have hm : Test m := by
    refine ⟨(measurable_const.mul hf.1.1).add (measurable_const.mul hg.1.1),fun u => ?_⟩
    exact ⟨add_nonneg (mul_nonneg hw.1 (hf.1.2 u).1) (mul_nonneg hw' (hg.1.2 u).1),
      by unfold m; linarith [mul_le_mul_of_nonneg_left (hf.1.2 u).2 hw.1,
        mul_le_mul_of_nonneg_left (hg.1.2 u).2 hw']⟩
  have em (u : ℝ) : smooth v m u = w*smooth v f u+(1-w)*smooth v g u := by
    unfold smooth m
    rw [integral_add ((hf.1.int _).const_mul _) ((hg.1.int _).const_mul _),
      integral_const_mul,integral_const_mul]
  have eg (u : ℝ) : smooth v (fun z => sig (z+t)) u = smooth v sig (t+u) := by
    rw [add_comm,smooth_shift sig_test]
  rw [← em] at size ⊢
  rw [← eg]
  have point (z s : ℝ) (hs : 0 ≤ s) (h : m z ≤ sig (z+t)) : m (z+s) ≤ sig (z+s+t) := by
    have e := sub_nonneg.mpr (one_le_exp_iff.mpr hs)
    have pos := add_pos_of_pos_of_nonneg one_pos (mul_nonneg e (sig_range (z+t)).1)
    apply sub_nonpos.mp
    apply nonpos_of_mul_nonpos_right _ (sq_pos_of_pos pos)
    unfold m at *
    linarith only [mul_le_mul_of_nonneg_left (tangent hf z t hs) hw.1,
      mul_le_mul_of_nonneg_left (tangent hg z t hs) hw',mul_le_mul_of_nonneg_left h (exp_pos s).le]
  by_cases hv : v = 0
  · simp [hv,smooth] at size ⊢
    simpa using point 0 d hd (by simpa using size)
  apply crossing hm (shifted_binary t).1 hv _ _ hd
  · intro a b ha hb
    by_contra! h
    exact hb.not_ge (by simpa using point a (b-a) (sub_nonneg.mpr h.le) ha.le)
  · rw [eg,add_zero]
    exact size

lemma link_interior (v : ℝ≥0) (t : ℝ) : smooth v sig t ∈ Set.Ioo (0 : ℝ) 1 := by
  have hi := sig_test.int (gaussianReal t v)
  constructor
  · simpa [smooth] using integral_strict (integrable_const (0 : ℝ)) hi
      (ae_of_all _ fun z => by unfold sig; positivity)
  · simpa [smooth] using integral_strict hi (integrable_const (1 : ℝ))
      (ae_of_all _ fun z => (div_lt_one (by positivity)).mpr (by linarith))

lemma zero_binary : Binary (fun _ => 0) := by
  exact ⟨⟨measurable_const,fun _ => ⟨le_rfl,zero_le_one⟩⟩,by simp⟩

lemma one_binary : Binary (fun _ => 1) := by
  exact ⟨⟨measurable_const,fun _ => ⟨zero_le_one,le_rfl⟩⟩,by simp⟩

lemma support (v : ℝ≥0) (t : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ f, Binary f →
      smooth v f d - smooth v sig (t+d) ≤ k*(smooth v f 0 - smooth v sig t) := by
  let A := fun f => smooth v f 0
  let B := fun f => smooth v f d
  let u := smooth v sig t
  let r := smooth v sig (t+d)
  let S := insert (0 : ℝ) ((fun f => (B f-r)/(A f-u)) '' {f | Binary f ∧ u < A f})
  have below (f) (hf : Binary f) (h : A f ≤ u) : B f ≤ r := by
    simpa [B,r] using mix_power (v := v) (t := t) hf hf hd (Set.right_mem_Icc.mpr zero_le_one)
      (by simpa using h)
  have ub (f) (hf : Binary f) (h : A f < u) : (r-B f)/(u-A f) ∈ upperBounds S := by
    rintro _ (rfl | ⟨g,⟨hg,hg'⟩,rfl⟩)
    · exact div_nonneg (sub_nonneg.mpr (below _ hf h.le)) (sub_nonneg.mpr h.le)
    have pos := sub_pos.mpr (h.trans hg')
    let w := (A g-u)/(A g-A f)
    have hw : w ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hg'.le) pos.le,(div_le_one pos).mpr (by linarith)⟩
    have e : w*A f+(1-w)*A g = u := by unfold w; field_simp; ring
    have b : w*B f+(1-w)*B g ≤ r := mix_power hf hg hd hw e.le
    rw [div_le_div_iff₀ (sub_pos.mpr hg') (sub_pos.mpr h)]
    unfold w at b
    field_simp at b
    linarith
  have bdd : BddAbove S := ⟨_, ub _ zero_binary (by
    simpa [A,u,smooth] using (link_interior v t).1)⟩
  refine ⟨sSup S,le_csSup bdd (Set.mem_insert _ _),fun f hf => ?_⟩
  change B f-r ≤ sSup S*(A f-u)
  rcases lt_trichotomy (A f) u with h|h|h
  · have a := (le_div_iff₀ (sub_pos.mpr h)).mp (csSup_le (Set.insert_nonempty _ _) (ub f hf h))
    linarith
  · rw [h,sub_self,mul_zero]
    exact sub_nonpos.mpr (below f hf h.le)
  exact (div_le_iff₀ (sub_pos.mpr h)).mp
    (le_csSup bdd (Set.mem_insert_of_mem _ ⟨f,⟨hf,h⟩,rfl⟩))

lemma conditional_binary {a b d : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ t, a ≤ smooth v sig t → b ≤ smooth v sig (t+d)) :
    ∃ f, Binary f ∧ smooth v f 0 = a ∧ b ≤ smooth v f d := by
  rcases ha.1.eq_or_lt with e|e
  · have hz : b ≤ 0 := by
      by_contra! hp
      obtain ⟨t,ht⟩ := intercept v (show b/2 ∈ Set.Ioo (0 : ℝ) 1 from
        ⟨by linarith, by linarith [hb.2]⟩)
      have k := h (t-d) (e.ge.trans (link_interior _ _).1.le)
      rw [sub_add_cancel,ht] at k
      linarith
    exact ⟨_,zero_binary,by simpa [smooth] using e,by simpa [smooth] using hz⟩
  rcases ha.2.eq_or_lt with e'|e'
  · exact ⟨_,one_binary,by simpa [smooth] using e'.symm,by simpa [smooth] using hb.2⟩
  obtain ⟨t,ht⟩ := intercept v (show a ∈ Set.Ioo (0 : ℝ) 1 from ⟨e,e'⟩)
  refine ⟨_,shifted_binary t,?_,?_⟩
  · simpa using (smooth_shift sig_test 0 t v).symm.trans (by simpa using ht : smooth v sig (0+t) = a)
  · rw [← smooth_shift sig_test,add_comm]
    exact h t ht.ge

/-- Single-token envelope with an arbitrary common distribution of
pre-visit states, in terms of conditional rejection probabilities. -/
theorem average_token {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {a b : X → ℝ} (ma : Measurable a) (mb : Measurable b)
    (ha : ∀ x, a x ∈ Set.Icc (0 : ℝ) 1) (hb : ∀ x, b x ∈ Set.Icc (0 : ℝ) 1)
    {d t : ℝ} (hd : 0 ≤ d)
    (h : ∀ x s, a x ≤ smooth v sig s → b x ≤ smooth v sig (s+d))
    (size : (∫ x, a x ∂μ) ≤ smooth v sig t) :
    (∫ x, b x ∂μ) ≤ smooth v sig (t+d) := by
  obtain ⟨k,hk,hk'⟩ := support v t hd
  have point (x) : b x-smooth v sig (t+d) ≤ k*(a x-smooth v sig t) := by
    obtain ⟨f,hf,eq,le⟩ := conditional_binary (ha x) (hb x) (h x)
    rw [← eq]
    exact (sub_le_sub le le_rfl).trans (hk' _ hf)
  have int {c : X → ℝ} (mc : Measurable c) (hc : ∀ x, c x ∈ Set.Icc (0 : ℝ) 1) :
      Integrable c μ := (integrable_const (1 : ℝ)).mono' mc.aestronglyMeasurable
        (ae_of_all _ fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (hc x).1]; exact (hc x).2)
  have bnd := integral_mono ((int mb hb).sub (integrable_const _))
    (((int ma ha).sub (integrable_const _)).const_mul _) point
  simp only [Pi.sub_apply,integral_const_mul,integral_sub (int mb hb) (integrable_const _),
    integral_sub (int ma ha) (integrable_const _),integral_const,probReal_univ,one_smul] at bnd
  exact sub_nonpos.mp (bnd.trans (mul_nonpos_of_nonneg_of_nonpos hk (sub_nonpos.mpr size)))

theorem one_token {X ι : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    [Fintype ι] [Nonempty ι] {a : ι → ℝ} (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    (logits : ℝ → ι → ℝ) (hm : ∀ i, Measurable (fun u => logits u i))
    {L τ D t : ℝ} (hl : 0 ≤ L) (ht : 0 < τ) (hd : 0 ≤ D)
    (ho : ∀ u w, Osc (logits u) (logits w) (L*|u-w|))
    (s : List Common) (m n : X → ℝ) (mm : Measurable m) (mn : Measurable n)
    (gap : ∀ x, |m x-n x| ≤ D) :
    let b := L/τ
    let V := NNReal.mk (b^2) (sq_nonneg b)*variance s
    let F := back (fun u => reject (fun i => logits u i/τ) a) s
    (∫ x, F (n x) ∂μ) ≤ smooth V sig t →
      (∫ x, F (m x) ∂μ) ≤ smooth V sig (t+b*D) := by
  intro b V F size
  have hb : 0 ≤ b := div_nonneg hl ht.le
  let G := fun u i => logits u i/τ
  have hg (i) : Measurable (fun u => G u i) := (hm i).div_const _
  have osc (u w) : Osc (G u) (G w) (b*|u-w|) := temperature ht (ho u w)
  have valid : Test F := by
    refine (backward (f := fun u => reject (G u) a)
      ⟨?_,fun u => reject_range ha (G u)⟩ hb
      (fun u w _ size => softmax_link ha (osc w u) size) s).1
    unfold reject soft
    fun_prop
  apply average_token (valid.1.comp mn) (valid.1.comp mm)
    (fun x => valid.2 (n x)) (fun x => valid.2 (m x)) (mul_nonneg hb hd) _ size
  intro x r hr
  exact (token_envelope ha G hg hb osc s (n x) (m x) r hr).trans
    (smooth_mono _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left (gap x) hb)))

#print axioms polygon_exists
#print axioms schedule_exists
#print axioms polygon_minimum
#print axioms transcript_bound
#print axioms residual_composition
#print axioms last_iterate
#print axioms affine_witness
#print axioms exact_schedule
#print axioms M_quadratic
#print axioms softmax_renyi
#print axioms adaptive
#print axioms joint_api
#print axioms softmax_odds
#print axioms softmax_link
#print axioms token_tv
#print axioms crossing
#print axioms smoothing
#print axioms token_envelope
#print axioms token_sharp
#print axioms intercept
#print axioms token_hockey
#print axioms gaussian_testing
#print axioms gaussian_power
#print axioms gaussian_attained
#print axioms kl_obstruction
#print axioms kl_path_limit
#print axioms curvature_threshold
#print axioms extended_api
#print axioms strict_improvement
#print axioms concrete
#print axioms M_exact
#print axioms M_zero
#print axioms transcript_equality
#print axioms terminal_rescaling
#print axioms strict_gaussian
#print axioms token_strict
#print axioms pointwise_attainment
#print axioms api_schedule
#print axioms repeated_control
#print axioms average_token
#print axioms one_token
#print axioms temperature

end DPTheory.Anchored
