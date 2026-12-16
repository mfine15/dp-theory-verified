module

public import DPTheory
public import Mathlib.Analysis.Complex.ExponentialBounds
meta import Lean.Util.CollectAxioms

/-!
# Distribution-Shifted Public-Assisted Differential Privacy

Partial formalization of the supplied paper (problem 34). Names below follow
the source labels because the paper uses a shared counter for remarks.
All probabilities in the sampling arguments are finite sums over normalized
nonnegative laws. The learner kernels are PMFs, with DPTheory privacy on
their induced measures. A returned index is interpreted using the fixed
public data. Releasing this index also reveals which representative was used.

## Learning

* Cover transfer and unified upper bound. `ratio_transfer`, `chi_transfer`,
  `tv_transfer` and `compare_error` prove the finite event and loss inequalities.
  `cover_private` and `cover_pac` implement Algorithm 1 using one representative
  per realized trace. For transfer radius a and excess g the failure bound is
  |C| times the sum of (1−τ)^m and exp(−ntg/2) for 4t ≤ g, 2t ≤ ε, 0 ≤ t ≤ 1.
  `realizable_em` gives a fast private selection bound for a low-risk candidate.

* Ordered cuts. `chain_net` builds deterministic witnesses for heavy gaps
  by bucketing their lower endpoints by mass. `envelopes_width` takes a
  union bound over d cuts. For l public rows, width 2dτ fails with probability
  at most dk(1−τ)^l for kτ > 1. There are at most (l+1)^d codes.
  `ordered_private`, `ordered_cover`, `ordered_stages` and `unified_shift_pac`
  give pure privacy, proper selection and two-stage learning with independent
  private blocks. For private width a ≤ 2α−4g the two exponents are ntg/2
  and mvg/2, where t,v ≤ min(1/4,ε/2), 8t times comparator risk ≤ g,
  and 4va ≤ g. Thus t can be constant at zero risk for constant ε.
  Take g=(2α−η)/8 for TV. For ratio and chi-square take g=α/4 with
  2dτ ≤ α/M or 2dτ+√(2κdτ) ≤ α respectively. These are finite laws and
  finite ordered parameters. `copies_model` and `box_model` use d and 2d
  cuts. `finite_bracket_pac` charges the probability of a failed public
  bracket construction for an arbitrary finite family. `brackets_pac` handles
  arbitrary finite classes at a domain-size cost.
  No general VC epsilon-net, Sauer rate or separability result is claimed.
* Lower bounds. `tree_lower` treats predictable trees and finite decoders
  with public labels. `copies_shatter` and `copies_vc_upper` separate VC
  dimension d from tree depth l. `copy_signal` resamples one path, charging
  for public hits on its copy. `copies_ratio_lower`, `copies_chi_lower`
  and `copies_tv_lower` give public rates Md/α, d(α+κ)/α² and d/(2α−η)
  under the explicit finite-depth tail and group-privacy slack constraints.
  `copies_breakdown` rules out learning above 2α under its depth condition
  for every public size. `vc_private_lower` fixes an anchor in a shattered
  (d+1)-tuple and charges privacy only for non-anchor records in the
  multiplicative term. `two_point_lower` also applies at VC dimension two.
  `unlabeled_vc_lower` gives the zero-shift private constraint for all
  public sizes. `pure_depth_breakdown` chooses a finite obstructing depth
  independently of public size under pure privacy.
  These bounds do not establish the paper's boosting, iterated-log regime,
  agnostic private lower rates or infinite-domain approximate-DP impossibility.
  `readLabel_exact` identifies an exception to the claimed universal
  labeled-public private lower bound: for VC dimension one, restricting the
  class at one point can leave dimension zero. Two constants on a singleton
  require zero private records for every positive accuracy target.

## Synthetic data

* Low-KL references. `ratio_reference` and `chi_reference` give exponential
  failure bounds for simultaneous error α/8 and KL budgets log(2M) and
  log(96(1+κ)/α), via a bounded second moment and truncated weights.
* Synthetic upper bound. `public_private`, `public_synthetic` and
  `empirical_synthetic` cover direct release of public rows for any finite
  family of event queries. `mw_progress` and `mw_termination` prove the
  multiplicative weights potential argument. `script_exists` pads
  a successful MW trajectory with zero updates. `private_synthetic`,
  `ratio_pmw` and `chi_pmw` select a trajectory by the exponential mechanism
  on maximum empirical discrepancy. The released script decodes to a
  weighted law on public rows. `query_markov` uses the one-flag threshold
  for simultaneous empirical and population accuracy. Enumerating
  (2|I|+1)^T scripts gives a statistical construction with linear T in the
  log count. It does not give the paper's adaptive polynomial runtime,
  advanced composition rate or augmented TV reference.
* `markov` and `flag_markov` prove the average-to-tail and flag inequalities.
  Simplex anti-concentration, rank, PCPP and the cryptographic reduction
  are not formalized. The latter is conditional on one-way functions in the
  source. No such assumption is imported here.

`two_copy_upper`, `two_copy_public_only_fails`, `two_copy_lower` and
`pmw_witness` give numerical examples. The latter handles either point mass
on Bool with fair public rows, for example T=1024, n=524288 and m=4194304.
`SpecAuditWitnesses` includes the strict regimes at α = 1/8 for the same
threshold family and the negative controls. The final gate traverses all
local declarations, including generated helpers.
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset Real
open scoped ENNReal BigOperators
namespace DPTheory.PublicAssistedShift

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I] {n m : ℕ}

structure Law (X : Type) [Fintype X] where
  w : X → ℝ
  pos : ∀ x, 0 ≤ w x
  total : ∑ x, w x = 1

def avg (P : Law X) (f : X → ℝ) := ∑ x, P.w x * f x

theorem mono (P : Law X) {f g : X → ℝ} (h : ∀ x, f x ≤ g x) :
    avg P f ≤ avg P g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (P.pos x)

@[simp] theorem const (P : Law X) (a : ℝ) : avg P (fun _ => a) = a := by
  simp [avg, ← sum_mul, P.total]

theorem add (P : Law X) (f g : X → ℝ) :
    avg P (fun x => f x + g x) = avg P f + avg P g := by
  simp [avg, mul_add, sum_add_distrib]

theorem scale (P : Law X) (a : ℝ) (f : X → ℝ) :
    avg P (fun x => a * f x) = a * avg P f := by
  simp [avg, mul_sum, mul_left_comm]

theorem bound (P : Law X) {f : X → ℝ} {a : ℝ} (h : ∀ x, f x ≤ a) : avg P f ≤ a :=
  (mono P h).trans_eq (const P a)

theorem nonneg (P : Law X) {f : X → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ avg P f :=
  (const P 0).symm.trans_le (mono P h)

def iid (P : Law X) (n : ℕ) : Law (Fin n → X) where
  w s := ∏ j, P.w (s j)
  pos s := prod_nonneg fun j _ => P.pos (s j)
  total := by
    rw [← Fintype.prod_sum (fun (_ : Fin n) (x : X) => P.w x)]
    simp [P.total]

theorem tensor (P : Law X) (f : X → ℝ) :
    avg (iid P n) (fun s => ∏ j, f (s j)) = avg P f ^ n := by
  simp only [avg, iid, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (x : X) => P.w x * f x)]
  simp

open scoped Classical in
def ind (p : Prop) : ℝ := if p then 1 else 0

@[simp] theorem yes {p : Prop} (hp : p) : ind p = 1 := by simp [ind, hp]
@[simp] theorem no {p : Prop} (hp : ¬p) : ind p = 0 := by simp [ind, hp]

theorem markov (P : Law X) (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) {t : ℝ} (ht : 0 < t) :
    avg P (fun x => ind (t ≤ f x)) ≤ avg P f / t := by
  rw [le_div_iff₀ ht, mul_comm, ← scale]
  apply mono
  intro x
  by_cases h : t ≤ f x
  · simp [h]
  · simpa [h] using hf x

def TV (P Q : Law X) (η : ℝ) :=
  ∀ E : X → Prop, |avg P (fun x => ind (E x)) - avg Q (fun x => ind (E x))| ≤ η

def Ratio (P Q : Law X) (M : ℝ) := ∀ x, P.w x ≤ M * Q.w x

def Chi (P Q : Law X) (κ : ℝ) :=
  ∃ r : X → ℝ, (∀ x, P.w x = Q.w x * r x) ∧ avg Q (fun x => (r x - 1)^2) ≤ κ

variable {P Q : Law X} {M κ η τ α ε : ℝ}

theorem ratio_transfer (h : Ratio P Q M) (E : X → Prop) :
    avg P (fun x => ind (E x)) ≤ M * avg Q (fun x => ind (E x)) := by
  rw [← scale]
  apply sum_le_sum
  intro x _
  by_cases e : E x
  · simpa [e, mul_comm M] using h x
  · simp [e]

theorem tv_transfer (h : TV P Q η) (E : X → Prop) :
    avg P (fun x => ind (E x)) ≤ avg Q (fun x => ind (E x)) + η := by
  linarith [(abs_le.mp (h E)).2]

theorem chi_transfer (h : Chi P Q κ) (E : X → Prop) :
    avg P (fun x => ind (E x)) ≤ avg Q (fun x => ind (E x)) +
      √(κ * avg Q (fun x => ind (E x))) := by
  obtain ⟨r, hr, hk⟩ := h
  let f x := ind (E x)
  let a := avg P f - avg Q f
  let b := avg Q f
  have hb : 0 ≤ b := nonneg Q fun x => by unfold f ind; split <;> norm_num
  have aux (t : ℝ) : 2*t*a ≤ κ + t^2*b := by
    have H : 2*t*avg P f ≤ avg Q (fun x => (r x - 1)^2) +
        (t^2 + 2*t) * avg Q f := by
      unfold avg
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_le_sum
      intro x _
      rw [hr]
      by_cases e : E x
      · simp only [f, yes e, mul_one]
        nlinarith [mul_nonneg (Q.pos x) (sq_nonneg (r x - 1 - t))]
      · simp only [f, no e, mul_zero, add_zero]
        exact mul_nonneg (Q.pos x) (sq_nonneg _)
    unfold a b
    linarith
  suffices a ≤ √(κ*b) by unfold a b f at this; linarith
  apply le_sqrt_of_sq_le
  rcases hb.eq_or_lt with hz | hp
  · have ha : a = 0 := by
      by_contra hn
      have hh := aux ((κ + 1) / (2*a))
      rw [← hz, mul_zero] at hh
      rw [mul_comm 2, mul_assoc, div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hn)] at hh
      linarith
    simp [ha, ← hz]
  · have hh := aux (a / b)
    field_simp at hh
    nlinarith

def law (p : PMF I) : Law I where
  w i := (p i).toReal
  pos _ := ENNReal.toReal_nonneg
  total := by
    have hp := p.tsum_coe
    rw [tsum_fintype] at hp
    rw [← ENNReal.toReal_sum (fun i _ => p.apply_ne_top i), hp]
    simp

theorem swap (P : Law X) (f : X → I → ℝ) :
    avg P (fun x => ∑ i, f x i) = ∑ i, avg P (fun x => f x i) := by
  simp only [avg, mul_sum]
  exact sum_comm

def score (L : I → X → Prop) (s : Fin n → X) (i : I) := -∑ j, ind (L i (s j))

variable [Nonempty I]

def chooseEM (L : I → X → Prop) (ε : ℝ) (s : Fin n → X) :=
  expMechPMF (score L) 1 ε s

omit [Fintype X] in
theorem privateEM [DecidableEq X] [MeasurableSpace I] [MeasurableSingletonClass I]
    (L : I → X → Prop) (hε : 0 ≤ ε) :
    ProbPureDP (fun s : Fin n → X => (chooseEM L ε s).toMeasure) HammingAdj ε := by
  refine ⟨fun _ => by unfold chooseEM; infer_instance, hε,
    expMechPMF_pureDP (u := score L) zero_lt_one hε ?_⟩
  intro s t h i
  simp only [score, neg_sub_neg, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j, (if s j ≠ t j then (1 : ℝ) else 0) := by
      apply sum_le_sum
      intro j _
      by_cases e : s j = t j
      · simp [e]
      · unfold ind; split_ifs <;> norm_num
    _ ≤ 1 := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast h

omit [Fintype X] in
theorem em_weight (L : I → X → Prop) (s : Fin n → X) (i k : I)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ ε/2) :
    (law (chooseEM L ε s)).w i ≤
      ∏ j, exp (t * (ind (L k (s j)) - ind (L i (s j)))) := by
  rw [← Real.exp_sum, ← mul_sum, sum_sub_distrib]
  by_cases e : (∑ j, ind (L i (s j))) ≤ ∑ j, ind (L k (s j))
  · have h := ENNReal.toReal_mono ENNReal.one_ne_top ((chooseEM L ε s).coe_le_one i)
    rw [ENNReal.toReal_one] at h
    exact h.trans (Real.one_le_exp (mul_nonneg ht0 (sub_nonneg.mpr e)))
  let c := ε / (2 * 1)
  have hc : t ≤ c := by simpa [c] using ht
  change ((expMechPMF (score L) 1 ε s) i).toReal ≤ _
  rw [expMechPMF, boltzmannPMF_apply, ENNReal.toReal_ofReal
    (div_nonneg (exp_pos _).le (expPartition_pos _ _ _).le)]
  calc
    _ ≤ exp (c * score L s i) / exp (c * score L s k) :=
      div_le_div_of_nonneg_left (exp_pos _).le (exp_pos _)
        (single_le_sum (f := fun a => exp (c * score L s a))
          (fun _ _ => (exp_pos _).le) (mem_univ k))
    _ ≤ _ := by
      rw [← exp_sub, exp_le_exp, ← mul_sub, score, score, neg_sub_neg]
      exact mul_le_mul_of_nonpos_right hc (sub_nonpos.mpr (le_of_not_ge e))

def risk (P : Law X) (l : X → Prop) := avg P (fun x => ind (l x))

theorem mgf (P : Law X) (l k : X → Prop) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    avg P (fun x => exp (t * (ind (k x) - ind (l x)))) ≤
      exp ((t + t^2)*risk P k + (t^2 - t)*risk P l) := by
  refine le_trans ?_ (Real.add_one_le_exp _)
  unfold risk
  rw [← scale, ← scale, ← add, show (1 : ℝ) = avg P (fun _ => 1) from (const P 1).symm, ← add]
  apply mono
  intro x
  have hp := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le
    (show |t| ≤ 1 by rwa [abs_of_nonneg ht]))).2
  have hn := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le
    (show |-t| ≤ 1 by rwa [abs_neg, abs_of_nonneg ht]))).2
  by_cases a : k x <;> by_cases b : l x <;> simp [a,b] <;> nlinarith

def failure (P : Law X) (L : I → X → Prop) (n : ℕ) (ε : ℝ) (bad : I → Prop) :=
  avg (iid P n) fun s => risk (law (chooseEM L ε s)) bad

/-- Population utility via likelihood comparison and an iid exponential moment. -/
theorem em_pac (P : Law X) (L : I → X → Prop) (k : I) (bad : I → Prop)
    {t r : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (he : t ≤ ε/2)
    (gap : ∀ i, bad i → (t + t^2)*risk P (L k) + (t^2-t)*risk P (L i) ≤ -r) :
    failure P L n ε bad ≤ Fintype.card I * exp (-(n*r)) := by
  unfold failure risk
  simp only [avg]
  simp_rw [mul_sum]
  rw [sum_comm]
  suffices ∀ i, avg (iid P n) (fun s => (law (chooseEM L ε s)).w i * ind (bad i)) ≤
      exp (-(n*r)) by
    exact (sum_le_sum (s := univ) (fun i _ => this i)).trans_eq (by simp)
  intro i
  by_cases b : bad i
  · simp only [yes b, mul_one]
    refine (mono _ (fun s => em_weight L s i k ht he)).trans ?_
    rw [tensor P (fun x => exp (t * (ind (L k x) - ind (L i x))))]
    refine (pow_le_pow_left₀ (nonneg P (fun _ => (exp_pos _).le))
      ((mgf P (L i) (L k) ht ht').trans (exp_le_exp.mpr (gap i b))) n).trans_eq ?_
    rw [← exp_natCast_mul, mul_neg]
  · simp [b, (exp_pos _).le]

theorem risk_bounds (P : Law X) (l : X → Prop) : 0 ≤ risk P l ∧ risk P l ≤ 1 :=
  ⟨nonneg P fun _ => by unfold ind; split <;> simp,
   bound P fun _ => by unfold ind; split <;> simp⟩

theorem agnostic (P : Law X) (L : I → X → Prop) (k : I) (bad : I → Prop)
    {t g : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (he : t ≤ ε/2) (hg : 4*t ≤ g)
    (gap : ∀ i, bad i → risk P (L k) + g ≤ risk P (L i)) :
    failure P L n ε bad ≤ Fintype.card I * exp (-(n*(t*g/2))) := by
  apply em_pac P L k bad ht ht' he
  intro i hi
  nlinarith [mul_le_mul_of_nonneg_left (gap i hi) ht,
    mul_le_mul_of_nonneg_left hg ht,
    mul_le_mul_of_nonneg_left (risk_bounds P (L i)).2 (sq_nonneg t),
    mul_le_mul_of_nonneg_left (risk_bounds P (L k)).2 (sq_nonneg t)]

theorem miss (Q : Law X) (E : X → Prop) :
    risk (iid Q m) (fun u => ∀ j, ¬ E (u j)) = (1 - risk Q E)^m := by
  have H : avg Q (fun x => ind (¬ E x)) = 1 - risk Q E := by
    rw [eq_sub_iff_add_eq, risk, ← add]
    convert const Q 1 using 2
    funext x
    by_cases h : E x <;> simp [h]
  rw [← H, ← tensor, risk]
  congr 1
  funext u
  by_cases h : ∀ j, ¬ E (u j)
  · simp [h]
  · rw [no h]
    push Not at h
    obtain ⟨j,hj⟩ := h
    exact (prod_eq_zero (mem_univ j) (by simp [hj])).symm

omit [Nonempty I] in
theorem union_bound (P : Law X) (E : I → X → Prop) :
    risk P (fun x => ∃ i, E i x) ≤ ∑ i, risk P (E i) := by
  unfold risk
  rw [← swap P (fun x i => ind (E i x))]
  apply mono
  intro x
  have H (i : I) (_ : i ∈ univ) : 0 ≤ ind (E i x) := by unfold ind; split <;> simp
  by_cases h : ∃ i, E i x
  · rw [yes h]
    obtain ⟨i,hi⟩ := h
    exact (yes hi).symm.trans_le (single_le_sum H (mem_univ i))
  · rw [no h]
    exact sum_nonneg H

def marginal (D : Law (X × Bool)) : Law X where
  w x := ∑ b, D.w (x,b)
  pos x := sum_nonneg fun b _ => D.pos (x,b)
  total := (Fintype.sum_prod_type D.w).symm.trans D.total

theorem proj (D : Law (X × Bool)) (E : X → Prop) :
    risk D (fun z => E z.1) = risk (marginal D) E := by
  simp [risk, avg, marginal, Fintype.sum_prod_type, add_mul]

def err (c : X → Bool) (z : X × Bool) := c z.1 ≠ z.2

theorem compare_error (D : Law (X × Bool)) (h c : X → Bool) :
    risk D (err h) ≤ risk D (err c) + risk (marginal D) (fun x => h x ≠ c x) := by
  rw [← proj, risk, risk, risk, ← add]
  apply mono
  intro z
  unfold err ind
  split_ifs <;> first | norm_num1; done | grind

open scoped Classical

abbrev Traces (C : I → X → Bool) (u : Fin m → X) :=
  Set.range fun i j => C i (u j)

def rep (C : I → X → Bool) (u : Fin m → X) (a : Traces C u) := a.property.choose

def coverLoss (C : I → X → Bool) (u : Fin m → X) (a : Traces C u) :=
  err (C (rep C u a))

omit [Fintype X] in
theorem cover_private [DecidableEq X] (C : I → X → Bool) (u : Fin m → X) (he : 0 ≤ ε) :
    ProbPureDP (fun s : Fin n → X × Bool =>
      (chooseEM (coverLoss C u) ε s).toMeasure) HammingAdj ε :=
  privateEM _ he

/-- All three shifts enter via the indicated modulus of event transfer. -/
def Transfer (P Q : Law X) (τ a : ℝ) :=
  ∀ E, risk Q E ≤ τ → risk P E ≤ a

theorem ratio_modulus (h : Ratio P Q M) (hm : 0 ≤ M) : Transfer P Q τ (M*τ) :=
  fun E hE => (ratio_transfer h E).trans (mul_le_mul_of_nonneg_left hE hm)

theorem chi_modulus (h : Chi P Q κ) (hk : 0 ≤ κ) : Transfer P Q τ (τ + √(κ*τ)) :=
  fun E hE => (chi_transfer h E).trans
    (add_le_add hE (sqrt_le_sqrt (mul_le_mul_of_nonneg_left hE hk)))

theorem tv_modulus (h : TV P Q η) : Transfer P Q τ (τ+η) :=
  fun E hE => (tv_transfer h E).trans (by exact add_le_add_left hE _)

/-- Finite-class Algorithm 1. Public and labeled private draws are independent. -/
theorem cover_pac (C : I → X → Bool) (c : I) (D : Law (X × Bool))
    {a t g : ℝ} (hs : Transfer (marginal D) Q τ a)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (he : t ≤ ε/2) (hg : 4*t ≤ g) (hτ : τ ≤ 1) :
    avg (iid Q m) (fun u => failure D (coverLoss C u) n ε
      (fun i => risk D (err (C c)) + a + g < risk D (coverLoss C u i))) ≤
      Fintype.card I * (1-τ)^m + Fintype.card I * exp (-(n*(t*g/2))) := by
  let E i x := C i x ≠ C c x
  let B i (u : Fin m → X) := τ < risk Q (E i) ∧ ∀ j, ¬ E i (u j)
  have pub : risk (iid Q m) (fun u => ∃ i, B i u) ≤ Fintype.card I * (1-τ)^m := by
    apply (union_bound _ B).trans
    have H (i : I) : risk (iid Q m) (B i) ≤ (1-τ)^m := by
      by_cases h : τ < risk Q (E i)
      · simp only [B, h, true_and, miss]
        exact pow_le_pow_left₀ (sub_nonneg.mpr (risk_bounds Q _).2)
          (by linarith : 1 - risk Q (E i) ≤ 1-τ) _
      · simp only [B, h, false_and]
        rw [risk, show (fun _ : Fin m → X => ind False) = fun _ => 0 by ext; simp, const]
        exact pow_nonneg (sub_nonneg.mpr hτ) _
    exact (sum_le_sum (s := univ) fun i _ => H i).trans_eq (by simp)
  apply le_trans _ (add_le_add_left pub _)
  conv_rhs => lhs; unfold risk
  rw [← const (iid Q m) (Fintype.card I * exp _), ← add]
  apply mono
  intro u
  by_cases h : ∃ i, B i u
  · rw [yes h]
    apply bound
    intro s
    exact (risk_bounds _ _).2.trans (le_add_of_nonneg_right (by positivity))
  rw [no h, zero_add]
  let k : Traces C u := ⟨_, c, rfl⟩
  have H : risk Q (E (rep C u k)) ≤ τ := by
    by_contra! h'
    exact h ⟨_, h', fun j => not_not.mpr (congrFun k.property.choose_spec j)⟩
  have hk := (compare_error D (C (rep C u k)) (C c)).trans
    (add_le_add_right (hs _ H) _)
  refine (agnostic D (coverLoss C u) k _ ht ht' he hg ?_).trans ?_
  · intro i hi
    exact (add_le_add_left hk g).trans (le_of_lt hi)
  · apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    exact_mod_cast Fintype.card_range_le (f := fun i j => C i (u j))

def joint (p : PMF I) (q : I → PMF Bool) :=
  p.bind fun i => PMF.map (fun b => (i,b)) (q i)

omit [Fintype I] [Nonempty I] in
theorem joint_atom (p : PMF I) (q : I → PMF Bool) (i : I) (b : Bool) :
    joint p q (i,b) = p i * q i b := by
  rw [joint, PMF.bind_apply, tsum_eq_single i]
  · simp [PMF.map_apply]
  · intro j hj
    simp [PMF.map_apply, hj.symm]

def leftBlock (m : ℕ) (s : Fin (n+m) → X) := fun j : Fin n => s (Fin.castAdd m j)
def rightBlock (n : ℕ) (s : Fin (n+m) → X) := fun j : Fin m => s (Fin.natAdd n j)

omit [Fintype X] in
theorem restrict_adj [DecidableEq X] {s t : Fin n → X} (h : HammingAdj s t)
    {f : Fin m → Fin n} (hf : Function.Injective f) :
    HammingAdj (fun i => s (f i)) (fun i => t (f i)) := by
  unfold HammingAdj HammingDist hammingDist at *
  simp only [card_le_one, mem_filter, mem_univ, true_and] at *
  exact fun a ha b hb => hf (h _ ha _ hb)

omit [Fintype X] in
theorem split_adj [DecidableEq X] {s t : Fin (n+m) → X} (h : HammingAdj s t) :
    leftBlock m s = leftBlock m t ∨ rightBlock n s = rightBlock n t := by
  unfold HammingAdj HammingDist hammingDist at h
  simp only [card_le_one, mem_filter, mem_univ, true_and] at h
  by_contra! e
  obtain ⟨i,hi⟩ := Function.ne_iff.mp e.1
  obtain ⟨j,hj⟩ := Function.ne_iff.mp e.2
  have H := congrArg Fin.val (h (Fin.castAdd m i) hi (Fin.natAdd n j) hj)
  simp at H
  omega

def outside (B : I → Bool → X → Bool) (i : I) (z : X × Bool) :=
  B i false z.1 = B i true z.1 ∧ err (B i false) z

def inside (B : I → Bool → X → Bool) (i : I) (b : Bool) (z : X × Bool) :=
  B i false z.1 ≠ B i true z.1 ∧ err (B i b) z

def twoStage (B : I → Bool → X → Bool) (ε : ℝ) (n m : ℕ) (s : Fin (n+m) → X × Bool) :=
  joint (chooseEM (outside B) ε (leftBlock m s))
    fun i => chooseEM (inside B i) ε (rightBlock n s)

omit [Fintype X] in
theorem twoStage_private [DecidableEq X] [MeasurableSpace I] [DiscreteMeasurableSpace I]
    (B : I → Bool → X → Bool) (he : 0 ≤ ε) :
    ProbPureDP (fun s => (twoStage B ε n m s).toMeasure) HammingAdj ε := by
  refine ⟨fun _ => by infer_instance, he, ?_⟩
  rw [pureDP_pmf_iff]
  intro s t h ⟨i,b⟩
  simp only [twoStage, joint_atom]
  rcases split_adj h with e | e
  · rw [e, mul_left_comm]
    have H := (privateEM (n := m) (inside B i) he).2.2
    rw [pureDP_pmf_iff] at H
    exact mul_le_mul_right (H _ _ (restrict_adj h (Fin.natAdd_injective m n)) b) _
  · rw [e, ← mul_assoc]
    have H := (privateEM (n := n) (outside B) he).2.2
    rw [pureDP_pmf_iff] at H
    exact mul_le_mul_left (H _ _ (restrict_adj h (Fin.castAdd_injective n m)) i) _

omit [Fintype I] [Nonempty I] in
theorem endpoint_error (D : Law (X × Bool)) (B : I → Bool → X → Bool) (i : I) (b : Bool) :
    risk D (err (B i b)) = risk D (outside B i) + risk D (inside B i b) := by
  unfold risk
  rw [← add]
  congr 1
  funext z
  unfold outside inside err
  cases b <;> cases a : B i false z.1 <;> cases c : B i true z.1 <;>
    cases z.2 <;> simp

omit [Fintype I] [Nonempty I] in
theorem best_bit (D : Law (X × Bool)) (B : I → Bool → X → Bool) (i : I)
    (hs : TV (marginal D) Q η) (hw : risk Q (fun x => B i false x ≠ B i true x) ≤ τ) :
    ∃ b, risk D (inside B i b) ≤ (τ + η)/2 := by
  have h := tv_modulus hs _ hw
  rw [← proj] at h
  have H : risk D (inside B i false) + risk D (inside B i true) ≤ τ + η := by
    refine le_trans ?_ h
    unfold risk
    rw [← add]
    apply mono
    intro z
    unfold inside err
    cases a : B i false z.1 <;> cases c : B i true z.1 <;> cases z.2 <;> simp [a,c]
  by_cases e : risk D (inside B i false) ≤ (τ+η)/2
  · exact ⟨false,e⟩
  · exact ⟨true,by linarith⟩

omit [Nonempty I] in
theorem joint_risk (p : PMF I) (q : I → PMF Bool) (bad : I × Bool → Prop) :
    risk (law (joint p q)) bad = avg (law p) (fun i => risk (law (q i)) fun b => bad (i,b)) := by
  simp only [risk, avg, law, Fintype.sum_prod_type, joint_atom, ENNReal.toReal_mul,
    mul_sum, mul_assoc]

theorem exchange (P : Law X) (Q : Law Y) (f : X → Y → ℝ) :
    avg P (fun x => avg Q (f x)) = avg Q (fun y => avg P (fun x => f x y)) := by
  simp only [avg, mul_sum]
  rw [sum_comm]
  simp only [mul_left_comm]

def twoFailure (D : Law (X × Bool)) (B : I → Bool → X → Bool) (ε : ℝ)
    (n m : ℕ) (a : ℝ) :=
  avg (iid D n) fun s => avg (iid D m) fun u =>
    risk (law (twoStage B ε n m (Fin.append s u))) fun ib => a < risk D (err (B ib.1 ib.2))

/-- Algorithm 2 on a fixed valid public bracket family. The comparator can be agnostic.
The margin g is one eighth of 2α − η. -/
theorem twoStage_pac (D : Law (X × Bool)) (B : I → Bool → X → Bool)
    (c : X → Bool) (k : I) (hc : ∀ x, B k false x = B k true x → c x = B k false x)
    (hs : TV (marginal D) Q η) (_hα : η < 2*α)
    (hw : ∀ i, risk Q (fun x => B i false x ≠ B i true x) ≤ (2*α-η)/4)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (he : t ≤ ε/2) (hg : 4*t ≤ (2*α-η)/8) :
    twoFailure D B ε n m (risk D (err c) + α) ≤
      Fintype.card I * exp (-(n*(t*((2*α-η)/8)/2))) +
        2 * exp (-(m*(t*((2*α-η)/8)/2))) := by
  let g := (2*α-η)/8
  let bad i := risk D (err c) + g < risk D (outside B i)
  have hk : risk D (outside B k) ≤ risk D (err c) := by
    apply mono
    intro z
    by_cases h : B k false z.1 = B k true z.1
    · simp [outside, err, h, hc _ h]
    · simp [outside, h, ind]
      split <;> simp
  have H := agnostic (n := n) D (outside B) k bad ht.le ht' he hg
    (fun i hi => (add_le_add_left hk g).trans (le_of_lt hi))
  refine le_trans ?_ (add_le_add_left H _)
  unfold twoFailure failure
  rw [← const (iid D n) (2 * exp _), ← add]
  apply mono
  intro s
  simp only [twoStage, joint_risk]
  have hl (u : Fin m → X × Bool) : leftBlock m (Fin.append s u) = s :=
    funext (Fin.append_left s u)
  have hr (u : Fin m → X × Bool) : rightBlock n (Fin.append s u) = u :=
    funext (Fin.append_right s u)
  simp only [hl, hr]
  conv_rhs => lhs; unfold risk
  rw [exchange, ← const (law (chooseEM (outside B) ε s)) (2 * exp _), ← add]
  apply mono
  intro i
  by_cases hi : bad i
  · rw [yes hi]
    apply bound
    intro u
    exact (risk_bounds _ _).2.trans (le_add_of_nonneg_right (by positivity))
  rw [no hi, zero_add]
  obtain ⟨b,hb⟩ := best_bit D B i hs (hw i)
  have A := agnostic (n := m) D (inside B i) b
    (fun j => risk D (err c) + α < risk D (err (B i j))) ht.le ht' he hg
  rw [Fintype.card_bool, Nat.cast_ofNat] at A
  apply A
  intro j hj
  rw [endpoint_error] at hj
  unfold bad g at hi
  linarith

/-- Elementary bounded-difference tail with a nonoptimized constant. -/
theorem upper_tail (P : Law X) (f : X → ℝ) (hz : avg P f = 0)
    (hf : ∀ x, |f x| ≤ 1) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 2) :
    risk (iid P n) (fun s => n*r ≤ ∑ j, f (s j)) ≤ exp (-(n*r^2/4)) := by
  let t := r/2
  have ht : 0 ≤ t := by unfold t; linarith
  have ht' : t ≤ 1 := by unfold t; linarith
  have H : avg P (fun x => exp (t*f x)) ≤ exp (t^2) := by
    refine le_trans ?_ (add_one_le_exp _)
    have A : avg P (fun x => t*f x + (t^2+1)) = t^2+1 := by
      rw [add, scale, hz, const]; ring
    rw [← A]
    apply mono
    intro x
    have hu : |t*f x| ≤ t := by
      rw [abs_mul, abs_of_nonneg ht]
      exact mul_le_of_le_one_right ht (hf x)
    have h := (abs_le.mp (abs_exp_sub_one_sub_id_le (hu.trans ht'))).2
    nlinarith [sq_le_sq.mpr (hu.trans (le_abs_self t))]
  apply le_of_mul_le_mul_left _ (exp_pos (t*(n*r)))
  rw [← exp_add, risk, ← scale]
  calc
    _ ≤ avg (iid P n) (fun s => ∏ j, exp (t * f (s j))) := by
      apply mono
      intro s
      rw [← exp_sum, ← mul_sum]
      by_cases h : n*r ≤ ∑ j, f (s j)
      · rw [yes h, mul_one]
        exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left h ht)
      · rw [no h, mul_zero]; exact (exp_pos _).le
    _ ≤ _ := by
      rw [tensor P (fun x => exp (t*f x))]
      refine (pow_le_pow_left₀ (nonneg _ fun _ => (exp_pos _).le) H n).trans_eq ?_
      rw [← exp_natCast_mul]
      unfold t
      ring_nf

def empirical (s : Fin n → X) (E : X → Prop) := (∑ j, ind (E (s j))) / n

theorem concentration (P : Law X) (E : X → Prop) {r : ℝ}
    (hn : 0 < n) (hr : 0 < r) (hr' : r ≤ 2) :
    risk (iid P n) (fun s => r ≤ |empirical s E - risk P E|) ≤ 2*exp (-(n*r^2/4)) := by
  let f x := ind (E x) - risk P E
  have hf : ∀ x, |f x| ≤ 1 := by
    intro x
    have h := risk_bounds P E
    unfold f ind
    split <;> rw [abs_le] <;> constructor <;> linarith
  have hz : avg P f = 0 := by
    simp only [f, sub_eq_add_neg, add, const, ← show avg P (fun x => ind (E x)) = risk P E from rfl,
      add_neg_cancel]
  have hneg : avg P (fun x => -f x) = 0 := by
    simpa using scale P (-1) f |>.trans (by rw [hz, mul_zero])
  have H := add_le_add (upper_tail (n := n) P f hz hf hr hr')
    (upper_tail (n := n) P (fun x => -f x) hneg (fun x => by simpa using hf x) hr hr')
  rw [← two_mul] at H
  refine le_trans ?_ H
  unfold risk
  rw [← add]
  apply mono
  intro s
  simp only [show avg P (fun x => ind (E x)) = risk P E from rfl]
  rw [sum_neg_distrib, show (∑ j, f (s j)) = (n : ℝ)*(empirical s E - risk P E) by
    simp [f, empirical, sum_sub_distrib, nsmul_eq_mul, mul_sub, mul_div_cancel₀ _ (by positivity : (n : ℝ) ≠ 0)]]
  have h : (0 : ℝ) < n := by positivity
  rw [← mul_neg, mul_le_mul_iff_right₀ h, mul_le_mul_iff_right₀ h, le_abs]
  unfold ind
  split_ifs <;> first | norm_num1; done | grind

/- Public release for arbitrary finite query families, including all one- and two-way cells. -/
omit [Nonempty I] in
theorem public_synthetic (E : I → X → Prop) (h : TV P Q η)
    (hm : 0 < m) (ha : η < α) (ha' : α-η ≤ 2) :
    risk (iid Q m) (fun u => ∃ i, α < |empirical u (E i) - risk P (E i)|) ≤
      Fintype.card I * (2 * exp (-(m*(α-η)^2/4))) := by
  apply (union_bound _ (fun i u => α < |empirical u (E i) - risk P (E i)|)).trans
  rw [← card_univ, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro i _
  refine le_trans ?_ (concentration Q (E i) hm (sub_pos.mpr ha) ha')
  apply mono
  intro u
  have H : |risk P (E i) - risk Q (E i)| ≤ η := h _
  have K := abs_sub_le (empirical u (E i)) (risk Q (E i)) (risk P (E i))
  rw [abs_sub_comm (risk Q _) (risk P _)] at K
  unfold ind
  split_ifs <;> linarith

omit [Fintype X] [Fintype Y] in
theorem public_private [DecidableEq X] [MeasurableSpace Y] (y : Y) :
    ProbPureDP (fun _ : Fin n → X => Measure.dirac y) HammingAdj 0 := by
  refine ⟨fun _ => by infer_instance, le_rfl, ?_⟩
  intro _ _ _ _ _
  simp

/-- Exact average-to-tail step for the flag check, allowing arbitrary dependence
between output coordinates. -/
theorem flag_markov (P : Law X) (wrong : I → X → Prop)
    (h : ∀ i, risk P (wrong i) ≤ α) :
    risk P (fun x => (Fintype.card I : ℝ)/4 ≤ ∑ i, ind (wrong i x)) ≤ 4*α := by
  have hc : (0 : ℝ) < Fintype.card I := by positivity
  refine (markov P (fun x => ∑ i, ind (wrong i x))
    (fun x => sum_nonneg fun i _ => by unfold ind; split <;> simp)
    (by positivity : 0 < (Fintype.card I : ℝ)/4)).trans ?_
  rw [swap, div_le_iff₀ (by positivity)]
  exact (sum_le_sum (s := univ) (fun i _ => h i)).trans_eq (by simp; ring)

section Lower

variable {d : ℕ} {δ : ℝ}

def coin (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) : Law Bool where
  w b := if b then p else 1-p
  pos b := by cases b <;> simp [hp.1, hp.2]
  total := by simp

def fair := coin (1/2) (by constructor <;> norm_num)

abbrev Path (d : ℕ) := Fin d → Bool

/-- Nodes are predictable along each root-to-leaf path. -/
def Predictable (node : Path d → Fin d → X) :=
  ∀ s t j, (∀ i, i < j → s i = t i) → node s j = node t j

def mistakes (node : Path d → Fin d → X) (h : X → Bool) (s : Path d) : Path d :=
  fun i => decide (h (node s i) ≠ s i)

omit [Fintype X] in
theorem mistakes_injective {node : Path d → Fin d → X} (hn : Predictable node)
    (h : X → Bool) : Function.Injective (mistakes node h) := by
  intro s t e
  funext j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    have H := congrFun e j
    simp only [mistakes, hn s t j ih] at H
    cases a : h (node t j) <;> cases b : s j <;> cases c : t j <;> simp_all

theorem fair_invariant (f : Path d → Path d) (hf : Function.Injective f)
    (E : Path d → Prop) :
    risk (iid fair d) (fun s => E (f s)) = risk (iid fair d) E := by
  have h (b : Bool) : fair.w b = 1/2 := by cases b <;> norm_num [fair,coin]
  let e := Equiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩
  simp only [risk, avg, iid, h, prod_const, card_univ, Fintype.card_fin]
  exact e.sum_comp (fun s => (1/2 : ℝ)^d * ind (E s))

def pathError (p : ℝ) (node : Path d → Fin d → X) (h : X → Bool) (s : Path d) :=
  p * empirical (mistakes node h s) (· = true)

omit [Fintype X] in
theorem hidden_tail {node : Path d → Fin d → X} (hn : Predictable node)
    (h : X → Bool) (hd : 0 < d) (ha : 0 ≤ α) (he : 2*α < η) :
    risk (iid fair d) (fun s => pathError η node h s ≤ α) ≤
      2 * exp (-(d*(1/2-α/η)^2/4)) := by
  have heta : 0 < η := by linarith
  have hr : 0 < 1/2-α/η := sub_pos.mpr ((div_lt_iff₀ heta).mpr (by linarith))
  have hr' : 1/2-α/η ≤ 2 := by linarith [div_nonneg ha heta.le]
  unfold pathError
  rw [fair_invariant _ (mistakes_injective hn h)
    (fun s => η * empirical s (· = true) ≤ α)]
  refine le_trans ?_ (concentration fair (· = true) hd hr hr')
  apply mono
  intro s
  have H : risk fair (· = true) = 1/2 := by norm_num [risk, avg, fair, coin]
  by_cases e : η * empirical s (· = true) ≤ α
  · have K := (le_div_iff₀ heta).mpr (by rwa [mul_comm] : empirical s (· = true) * η ≤ α)
    have S : 1/2-α/η ≤ |empirical s (· = true) - risk fair (· = true)| := by
      rw [H]
      exact le_trans (by linarith) (neg_le_abs _)
    simp only [yes e, yes S, le_refl]
  · simp [e,ind]
    split <;> simp

omit [Nonempty I] in
theorem event_real [MeasurableSpace I] [DiscreteMeasurableSpace I]
    (p : PMF I) (E : I → Prop) :
    (p.toMeasure {i | E i}).toReal = risk (law p) E := by
  rw [PMF.toMeasure_apply_fintype, ENNReal.toReal_sum]
  · apply sum_congr rfl
    intro i _
    by_cases h : E i <;> simp [Set.indicator, law,h]
  · intro i _
    by_cases h : E i <;> simp [Set.indicator,h,p.apply_ne_top]

def slack (n : ℕ) (ε δ : ℝ) := (∑ j ∈ range n, exp (j*ε))*δ

omit [Fintype X] [Nonempty I] in
theorem group_event [MeasurableSpace I] [DiscreteMeasurableSpace I] [DecidableEq X]
    (A : (Fin n → X) → PMF I)
    (hp : ProbApproxDP (fun s => (A s).toMeasure) HammingAdj ε δ)
    (s t : Fin n → X) (E : I → Prop) :
    risk (law (A s)) E ≤ exp (n*ε)*risk (law (A t)) E + slack n ε δ := by
  have hn : HammingDist s t ≤ n := by
    unfold HammingDist hammingDist
    exact (card_filter_le _ _).trans (by simp)
  have H := hp.2.2.2.group_privacy_hamming hp.2.2.1 n s t hn
    {i | E i} MeasurableSet.of_discrete
  have hδ := hp.2.2.1
  have hsl : 0 ≤ slack n ε δ := by unfold slack; positivity
  have K := ENNReal.toReal_mono (by finiteness) H
  unfold slack at hsl
  dsimp only at K
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (exp_pos _).le, ENNReal.toReal_ofReal hsl, event_real, event_real] at K
  exact K

def mix (R : Law X) (x₀ : X) (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) : Law X where
  w x := p * R.w x + (1-p) * ind (x=x₀)
  pos x := add_nonneg (mul_nonneg hp.1 (R.pos x))
    (mul_nonneg (sub_nonneg.mpr hp.2) (by unfold ind; split <;> simp))
  total := by simp [sum_add_distrib, ← mul_sum, R.total, ind]

variable {p q : ℝ}

theorem mix_avg (R : Law X) (x₀ : X) (hp : p ∈ Set.Icc (0 : ℝ) 1) (f : X → ℝ) :
    avg (mix R x₀ p hp) f = p * avg R f + (1-p)*f x₀ := by
  simp [avg, mix, add_mul, sum_add_distrib, mul_sum, mul_assoc, ind, ite_mul]

theorem mix_tv (R : Law X) (x₀ : X) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hle : q ≤ p) :
    TV (mix R x₀ p hp) (mix R x₀ q hq) (p-q) := by
  intro E
  rw [mix_avg, mix_avg, abs_le]
  have A := mul_le_mul_of_nonneg_left (risk_bounds R E).2 (sub_nonneg.mpr hle)
  have B := mul_nonneg (sub_nonneg.mpr hle) (risk_bounds R E).1
  unfold risk at A B
  by_cases h : E x₀ <;> simp only [yes, no, h, not_false_eq_true] <;> constructor <;> linarith

theorem mix_ratio (R : Law X) (x₀ : X) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hm : 1 ≤ M) (he : p = M*q) :
    Ratio (mix R x₀ p hp) (mix R x₀ q hq) M := by
  intro x
  simp only [mix, he]
  by_cases h : x=x₀ <;> simp [h] <;> linarith

theorem mix_chi (R : Law X) (x₀ : X) (h0 : R.w x₀ = 0)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (h1 : 0 < q) (h2 : q < 1) :
    Chi (mix R x₀ p hp) (mix R x₀ q hq) ((p-q)^2/(q*(1-q))) := by
  let r (x : X) := if x=x₀ then (1-p)/(1-q) else p/q
  have hn := sub_pos.mpr h2
  refine ⟨r, ?_, ?_⟩
  · intro x
    by_cases h : x=x₀
    · simp [mix, h,h0,r]; field_simp
    · simp [mix,h,r]; field_simp
  · rw [mix_avg, show avg R (fun x => (r x - 1)^2) = (p/q-1)^2 by
      refine Eq.trans ?_ (const R _)
      apply sum_congr rfl
      intro x _
      by_cases h : x=x₀ <;> simp [h,r,h0]]
    simp only [r, ite_true]
    apply le_of_eq
    field_simp
    ring

theorem chi_rate (hp : 0 < p) (hp' : p ≤ 1/2) (hk : 0 ≤ κ)
    (he : q = p^2/(p+κ/2)) :
    0 < q ∧ q ≤ p ∧ (p-q)^2/(q*(1-q)) ≤ κ := by
  have hq : 0 < q := by rw [he]; positivity
  have hl : q ≤ p := by
    rw [he, div_le_iff₀ (by positivity)]
    nlinarith
  have H : p^2 = q*(p+κ/2) := by rw [he, div_mul_cancel₀ _ (by positivity)]
  refine ⟨hq,hl,?_⟩
  rw [div_le_iff₀ (mul_pos hq (by linarith))]
  nlinarith [mul_nonneg (sub_nonneg.mpr hl) hq.le,
    mul_nonneg (mul_nonneg hk hq.le) (show 0 ≤ 1/2-q by linarith)]

def pathLaw (hd : 0 < d) (v : Fin d → X) : Law X where
  w x := (∑ j, ind (v j = x)) / d
  pos x := div_nonneg (sum_nonneg fun _ _ => by unfold ind; split <;> simp) (by positivity)
  total := by
    rw [← sum_div, sum_comm]
    simp [ind, (show (d : ℝ) ≠ 0 by positivity)]

theorem path_avg (hd : 0 < d) (v : Fin d → X) (f : X → ℝ) :
    avg (pathLaw hd v) f = (∑ j, f (v j))/d := by
  simp only [avg,pathLaw, div_mul_eq_mul_div, ← sum_div, sum_mul]
  rw [sum_comm]
  simp [ind,ite_mul]

def accuracy (A : (Fin m → X × Bool) → (Fin n → X × Bool) → PMF I)
    (decode : I → X → Bool) (C : X → Bool) (P Q : Law X) (α : ℝ) :=
  avg (iid Q m) fun u => avg (iid P n) fun s =>
    risk (law (A (fun j => (u j,C (u j))) (fun j => (s j,C (s j))))) fun i =>
      risk P (fun x => decode i x ≠ C x) ≤ α

variable [MeasurableSpace I] [DiscreteMeasurableSpace I] [DecidableEq X]

omit [Nonempty I] in
theorem no_signal (A : (Fin m → X × Bool) → (Fin n → X × Bool) → PMF I)
    (priv : ∀ u, ProbApproxDP (fun s => (A u s).toMeasure) HammingAdj ε δ)
    (decode : I → X → Bool) (C : X → Bool) (P R : Law X) (x₀ : X)
    (hc : C x₀ = false) (hq : q ∈ Set.Icc (0 : ℝ) 1) (E : I → Prop)
    (hE : ∀ i, risk P (fun x => decode i x ≠ C x) ≤ α → E i) :
    accuracy A decode C P (mix R x₀ q hq) α ≤
      1 - (1-q)^m + (exp (n*ε)*risk (law (A (fun _ => (x₀,false))
        (fun _ => (x₀,false)))) E + slack n ε δ) := by
  let Q := mix R x₀ q hq
  let B (u : Fin m → X) := ∀ j, ¬ (u j ≠ x₀)
  let a := exp (n*ε)*risk (law (A (fun _ => (x₀,false))
        (fun _ => (x₀,false)))) E + slack n ε δ
  have ha : 0 ≤ a := by
    have hd := priv (fun _ => (x₀,false)) |>.2.2.1
    exact add_nonneg (mul_nonneg (exp_pos _).le (risk_bounds _ _).1)
      (mul_nonneg (sum_nonneg fun _ _ => (exp_pos _).le) hd)
  have missB : (1-q)^m ≤ risk (iid Q m) B := by
    unfold B
    rw [miss Q (fun x => x ≠ x₀)]
    apply pow_le_pow_left₀ (sub_nonneg.mpr hq.2)
    apply sub_le_sub_left
    unfold Q risk
    rw [mix_avg]
    simp only [ne_eq, not_true_eq_false, no not_false, mul_zero, add_zero]
    exact mul_le_of_le_one_right hq.1 (risk_bounds _ _).2
  have H : avg (iid Q m) (fun u => 1 + (-1)*ind (B u) + a) ≤ 1 - (1-q)^m + a := by
    rw [add, add, scale, const, const]
    unfold risk at missB
    linarith
  refine le_trans ?_ H
  apply mono
  intro u
  apply bound
  intro s
  by_cases hu : B u
  · have eq : (fun j => (u j,C (u j))) = fun _ => (x₀,false) := by
      funext j
      simp [not_not.mp (hu j), hc]
    rw [eq, yes hu, show (1 : ℝ) + -1*1+a = a by ring]
    refine le_trans ?_ (group_event _ (priv (fun _ => (x₀,false)))
      (fun j => (s j,C (s j))) (fun _ => (x₀,false)) E)
    apply mono
    intro i
    specialize hE i
    unfold ind
    split_ifs <;> first | norm_num1; done | grind
  · rw [no hu, mul_zero, add_zero]
    exact (risk_bounds _ _).2.trans (le_add_of_nonneg_right ha)

/- Finite-depth lower bound for arbitrary improper decoders, even with public labels.
At q = 0 the public term vanishes for every m. -/
omit [Nonempty I] in
theorem tree_lower (A : (Fin m → X × Bool) → (Fin n → X × Bool) → PMF I)
    (priv : ∀ u, ProbApproxDP (fun s => (A u s).toMeasure) HammingAdj ε δ)
    (decode : I → X → Bool) (x₀ : X) (C : Path d → X → Bool)
    (node : Path d → Fin d → X) (hn : Predictable node)
    (hc : ∀ s, C s x₀ = false) (realize : ∀ s j, C s (node s j) = s j)
    (hd : 0 < d) (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (ha : 0 ≤ α) (he : 2*α < p) :
    avg (iid fair d) (fun s => accuracy A decode (C s)
      (mix (pathLaw hd (node s)) x₀ p hp) (mix (pathLaw hd (node s)) x₀ q hq) α) ≤
      1 - (1-q)^m + (exp (n*ε)*(2 * exp (-(d*(1/2-α/p)^2/4))) + slack n ε δ) := by
  let E s i := pathError p node (decode i) s ≤ α
  let L := law (A (fun _ => (x₀,false)) (fun _ => (x₀,false)))
  have H : avg (iid fair d) (fun s => risk L (E s)) ≤ 2 * exp (-(d*(1/2-α/p)^2/4)) := by
    unfold risk
    rw [exchange]
    exact bound L fun i => hidden_tail hn (decode i) hd ha he
  refine le_trans ?_ (add_le_add_right
    (add_le_add_left (mul_le_mul_of_nonneg_left H (exp_pos (n*ε)).le) (slack n ε δ))
    (1-(1-q)^m))
  rw [← scale, ← const (iid fair d) (slack n ε δ), ← add,
    ← const (iid fair d) (1-(1-q)^m), ← add]
  apply mono
  intro s
  apply no_signal A priv decode _ _ _ x₀ (hc s) hq (E s)
  intro i hi
  unfold risk at hi
  rw [mix_avg, path_avg] at hi
  refine le_trans ?_ hi
  refine le_trans ?_ (le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr hp.2) (by unfold ind; split <;> simp)))
  simp [pathError, empirical, mistakes, realize]

end Lower

variable {d : ℕ}

abbrev Point (d : ℕ) := Option (Path d)

/-- Lexicographic initial segment with a common negative anchor. -/
def threshold (s : Path d) : Point d → Bool
  | none => false
  | some v => decide (∀ j, (∀ i, i < j → v i = s i) → v j = true → s j = true)

def splitPoint (s : Path d) (j : Fin d) : Point d :=
  some fun i => if i < j then s i else decide (i = j)

theorem split_predictable : Predictable (splitPoint (d := d)) := by
  intro s t j h
  unfold splitPoint
  congr 1
  funext i
  split
  · exact h i ‹_›
  · rfl

theorem split_realized (s : Path d) (j : Fin d) :
    threshold s (splitPoint s j) = s j := by
  unfold splitPoint threshold
  have H (i : Fin d) (hi : i < j) : (if i < j then s i else decide (i=j)) = s i :=
    by simp [hi]
  cases h : s j
  · apply decide_eq_false
    intro e
    simpa [h] using e j H (by simp)
  · apply decide_eq_true
    intro i _ hi
    by_cases e : i < j
    · simpa [e] using hi
    · simp [e] at hi
      exact hi ▸ h

theorem anchor_zero (hd : 0 < d) (s : Path d) :
    (pathLaw hd (splitPoint s)).w none = 0 := by
  simp [pathLaw,splitPoint]

variable {δ p q : ℝ} [MeasurableSpace I] [DiscreteMeasurableSpace I]

abbrev Learner (d m n : ℕ) (I : Type) :=
  (Fin m → Point d × Bool) → (Fin n → Point d × Bool) → PMF I

def Learns (A : Learner d m n I) (decode : I → Point d → Bool) (α : ℝ)
    (shift : Law (Point d) → Law (Point d) → Prop) :=
  ∀ s P Q, shift P Q → 15/16 ≤ accuracy A decode (threshold s) P Q α

omit [Nonempty I] in
theorem sample_barrier (A : Learner d m n I)
    (priv : ∀ u, ProbApproxDP (fun s => (A u s).toMeasure) HammingAdj ε δ)
    (decode : I → Point d → Bool) (shift : Law (Point d) → Law (Point d) → Prop)
    (pac : Learns A decode α shift) (hd : 0 < d)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (ha : 0 ≤ α) (he : 2*α < p)
    (small : exp (n*ε)*(2 * exp (-(d*(1/2-α/p)^2/4))) + slack n ε δ ≤ 7/16)
    (hs : ∀ R : Law (Point d), R.w none = 0 → shift (mix R none p hp) (mix R none q hq)) :
    1/2 ≤ m*q := by
  have H := tree_lower A priv decode none threshold splitPoint split_predictable
    (fun _ => rfl) split_realized hd hp hq ha he
  have L := (mono (iid fair d) (fun s =>
    pac s _ _ (hs _ (anchor_zero hd s)))).trans H
  rw [const] at L
  have G := one_add_mul_le_pow (show (-2 : ℝ) ≤ -q by linarith [hq.2]) m
  rw [← sub_eq_add_neg] at G
  linarith

omit [Nonempty I] in
theorem ratio_lower (A : Learner d m n I)
    (priv : ∀ u, ProbApproxDP (fun s => (A u s).toMeasure) HammingAdj ε δ)
    (decode : I → Point d → Bool) (hm : 1 ≤ M)
    (pac : Learns A decode α (fun P Q => Ratio P Q M)) (hd : 0 < d)
    (ha : 0 < α) (ha' : 4*α ≤ 1)
    (small : exp (n*ε)*(2 * exp (-(d*(1/2-α/(4*α))^2/4))) + slack n ε δ ≤ 7/16) :
    M/(8*α) ≤ m := by
  have hM : 0 < M := by linarith
  have hp : 4*α ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, ha'⟩
  have hq : 4*α/M ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_iff₀ hM).mpr (by linarith)⟩
  have H := sample_barrier A priv decode _ pac hd hp hq ha.le (by linarith) small
    (fun R _ => mix_ratio R none hp hq hm (by field_simp))
  rw [div_le_iff₀ (by positivity)]
  field_simp at H
  linarith

omit [Nonempty I] in
theorem chi_lower (A : Learner d m n I)
    (priv : ∀ u, ProbApproxDP (fun s => (A u s).toMeasure) HammingAdj ε δ)
    (decode : I → Point d → Bool) (hk : 0 ≤ κ)
    (pac : Learns A decode α (fun P Q => Chi P Q κ)) (hd : 0 < d)
    (ha : 0 < α) (ha' : 4*α ≤ 1/2)
    (small : exp (n*ε)*(2 * exp (-(d*(1/2-α/(4*α))^2/4))) + slack n ε δ ≤ 7/16) :
    (4*α+κ/2)/(2*(4*α)^2) ≤ m := by
  let q := (4*α)^2/(4*α+κ/2)
  obtain ⟨h1,h2,h3⟩ := chi_rate (by positivity) ha' hk (rfl : q = _)
  have hp : 4*α ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hq : q ∈ Set.Icc (0 : ℝ) 1 := ⟨h1.le, by linarith⟩
  have H := sample_barrier A priv decode _ pac hd hp hq ha.le (by linarith) small
    (fun R hr => by
      obtain ⟨r,h,h'⟩ := mix_chi R none hr hp hq h1 (by linarith)
      exact ⟨r,h,h'.trans h3⟩)
  unfold q at H
  rw [div_le_iff₀ (by positivity)]
  field_simp at H
  linarith

omit [Nonempty I] in
theorem tv_lower (A : Learner d m n I)
    (priv : ∀ u, ProbApproxDP (fun s => (A u s).toMeasure) HammingAdj ε δ)
    (decode : I → Point d → Bool)
    (pac : Learns A decode α (fun P Q => TV P Q η)) (hd : 0 < d)
    (ha : 0 ≤ α) (ha' : 4*α ≤ 1) (hη : 0 ≤ η) (h : η < 2*α)
    (small : exp (n*ε)*(2 * exp (-(d*(1/2-α/(4*α-η))^2/4))) + slack n ε δ ≤ 7/16) :
    1/(4*(2*α-η)) ≤ m := by
  have hp : 4*α-η ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hq : 2*(2*α-η) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have H := sample_barrier A priv decode _ pac hd hp hq ha (by linarith) small
    (fun R _ => by
      have K := mix_tv R none hp hq (by linarith)
      rwa [show 4*α-η-2*(2*α-η) = η by ring] at K)
  rw [div_le_iff₀ (by linarith)]
  linarith

omit [Nonempty I] in
theorem breakdown (A : Learner d m n I)
    (priv : ∀ u, ProbApproxDP (fun s => (A u s).toMeasure) HammingAdj ε δ)
    (decode : I → Point d → Bool) (hd : 0 < d)
    (hp : η ∈ Set.Icc (0 : ℝ) 1) (ha : 0 ≤ α) (he : 2*α < η)
    (small : exp (n*ε)*(2 * exp (-(d*(1/2-α/η)^2/4))) + slack n ε δ ≤ 7/16) :
    ¬ Learns A decode α (fun P Q => TV P Q η) := by
  intro pac
  have H := sample_barrier A priv decode _ pac hd hp
    (show (0 : ℝ) ∈ Set.Icc 0 1 by simp) ha he small
    (fun R _ => by simpa using mix_tv R none hp (show (0 : ℝ) ∈ Set.Icc 0 1 by simp) hp.1)
  norm_num at H

section SpecAuditWitnesses

theorem exp_eight {x : ℝ} (hx : 8 ≤ x) : exp (-x) ≤ 1/256 := by
  rw [exp_neg, ← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  calc
    (256 : ℝ) = 2^8 := by norm_num
    _ ≤ exp 1 ^ 8 := pow_le_pow_left₀ (by norm_num) exp_one_gt_two.le _
    _ ≤ exp x := by rw [← exp_natCast_mul, exp_le_exp]; norm_num; exact hx

def anchored (_ : Unit) (b : Bool) (x : Point d) := x.isSome && b

def atom (x₀ : X) : Law X where
  w x := ind (x=x₀)
  pos x := by unfold ind; split <;> simp
  total := by simp [ind]

def labeled (P : Law X) (c : X → Bool) : Law (X × Bool) where
  w z := if z.2 = c z.1 then P.w z.1 else 0
  pos z := by split <;> simp [P.pos]
  total := by rw [Fintype.sum_prod_type]; simp [P.total]

theorem marginal_labeled (P : Law X) (c : X → Bool) : marginal (labeled P c) = P := by
  cases P
  simp [marginal,labeled]

theorem realizable (P : Law X) (c : X → Bool) : risk (labeled P c) (err c) = 0 := by
  simp only [risk, avg, labeled, err]
  apply sum_eq_zero
  intro z _
  by_cases h : z.2 = c z.1 <;> simp [h]

theorem nontrivial_thresholds (hd : 0 < d) :
    threshold (fun _ : Fin d => false) ≠ threshold (fun _ : Fin d => true) := by
  intro H
  let j : Fin d := ⟨0,hd⟩
  have h := congrFun H (splitPoint (fun _ => false) j)
  rw [split_realized] at h
  simp [splitPoint,threshold] at h

/-- At α = 1/8, the shift 3/16 lies strictly beyond α and below 2α.
The public law is a point mass. The guarantee holds for every threshold
and every private marginal within this TV ball. -/
theorem upper_witness (s : Path d) (P : Law (Point d))
    (h : TV P (atom none) (3/16)) (hn : 1048576 ≤ n) :
    ProbPureDP (fun z => (twoStage (anchored (d := d)) 1 n n z).toMeasure) HammingAdj 1 ∧
    twoFailure (labeled P (threshold s)) anchored 1 n n (1/8) ≤ 1/16 := by
  refine ⟨twoStage_private _ zero_le_one, ?_⟩
  have hc : ∀ x, anchored () false x = anchored () true x →
      threshold s x = anchored () false x := by
    intro x; cases x <;> simp [anchored,threshold]
  have hs : TV (marginal (labeled P (threshold s))) (atom none) (3/16) := by
    rwa [marginal_labeled]
  have H := twoStage_pac (n := n) (m := n) (α := 1/8) (ε := 1) (t := 1/512)
    _ anchored (threshold s) () hc hs (by norm_num)
    (by intro i; norm_num [risk,avg,atom,ind,anchored]) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [realizable, zero_add] at H
  refine H.trans ?_
  have hN : (1048576 : ℝ) ≤ n := by exact_mod_cast hn
  have he := exp_eight (show 8 ≤ (n : ℝ)*(1/512*((2*(1/8)-3/16)/8)/2) by linarith)
  rw [Fintype.card_unit, Nat.cast_one]
  linarith

omit [Nonempty I] in
theorem lower_witness (A : Learner d m n I)
    (priv : ∀ u, ProbPureDP (fun s => (A u s).toMeasure) HammingAdj 1)
    (decode : I → Point d → Bool) (hd : 64*(n+8) ≤ d) :
    ¬ Learns A decode (1/8) (fun P Q => TV P Q (1/2)) := by
  apply breakdown A (δ := 0) (fun u => (priv u).toProbApproxDP le_rfl) decode (by omega)
    (by constructor <;> norm_num) (by norm_num) (by norm_num)
  have hD : 64*((n : ℝ)+8) ≤ d := by exact_mod_cast hd
  rw [slack, mul_zero, add_zero, mul_left_comm, ← exp_add]
  have h := exp_eight (show 8 ≤ (d : ℝ)*(1/2-1/8/(1/2))^2/4 - n by linarith)
  rw [neg_sub] at h
  rw [mul_one, ← sub_eq_add_neg]
  linarith

theorem zero_rejected (ε δ : ℝ) :
    ¬ ProbApproxDP (fun _ : Fin 1 → Bool => (0 : Measure Bool)) HammingAdj ε δ := by
  intro h
  have H := (h.1 (fun _ => false)).measure_univ
  simp at H

def exactERM (z : Fin 1 → Unit × Bool) := (z 0).2

theorem erm_rejected (ε : ℝ) (hd : δ < 1) :
    ¬ ProbApproxDP (fun z => Measure.dirac (exactERM z)) HammingAdj ε δ := by
  intro h
  exact deterministic_not_approxDP (f := exactERM) (x := fun _ => ((),false))
    (y := fun _ => ((),true)) (by simp [HammingAdj, HammingDist, hammingDist]) (by decide) ε hd h.2.2.2

theorem independent_rejected (p : PMF Bool) :
    ¬ ∀ b : Bool, 15/16 ≤ risk (law p) (· = b) := by
  intro h
  have H : risk (law p) (· = true) + risk (law p) (· = false) = 1 := by
    unfold risk
    rw [← add]
    refine Eq.trans ?_ (const (law p) 1)
    congr 1
    funext b
    cases b <;> simp
  linarith [h true,h false]

/-- On the singleton domain the two constants shatter the unique point.
One realizable public label gives exact learning with zero private records,
including when the shift budget exceeds twice the requested accuracy. -/
theorem labeled_counterexample (P Q : Law Unit) (b : Bool) :
    (∀ y : Bool, ∃ c : Bool, (fun _ : Unit => c) () = y) ∧
    (∀ u : Fin 1 → Unit × Bool, ProbPureDP
      (fun _ : Fin 0 → Unit × Bool => Measure.dirac (u 0).2) HammingAdj 0) ∧
    avg (iid Q 1) (fun u => risk P (fun _ =>
      ((fun j => (u j,b)) (0 : Fin 1)).2 ≠ b)) = 0 := by
  exact ⟨fun y => ⟨y,rfl⟩, fun _ => public_private _, by simp [risk]⟩

/-- The upper witness admits a private marginal with genuine off-support mass
strictly larger than the accuracy target. -/
theorem off_support (d : ℕ) :
    ∃ P : Law (Point d), TV P (atom none) (3/16) ∧
      risk P (· ≠ none) = 3/16 ∧ risk (atom (none : Point d)) (· ≠ none) = 0 := by
  let R : Law (Point d) := atom (some (fun _ => true))
  have hp : (3/16 : ℝ) ∈ Set.Icc 0 1 := by constructor <;> norm_num
  have hq : (0 : ℝ) ∈ Set.Icc 0 1 := by simp
  refine ⟨mix R none _ hp, ?_, ?_, by simp [risk,avg,atom,ind]⟩
  · have H := mix_tv R none hp hq hp.1
    have e : mix R none _ hq = atom none := by simp [mix,atom]
    rwa [e,sub_zero] at H
  · rw [risk,mix_avg]
    simp [R,avg,atom,ind]

def readLabel (u : Fin 1 → Unit × Bool) (_ : Fin 0 → Unit × Bool) := PMF.pure (u 0).2

theorem readLabel_exact (P Q : Law Unit) (b : Bool) (ha : 0 ≤ α) :
    (∀ u, ProbApproxDP (fun s => (readLabel u s).toMeasure) HammingAdj 1 0) ∧
      accuracy readLabel (fun i _ => i) (fun _ => b) P Q α = 1 := by
  constructor
  · intro u
    refine ⟨fun _ => by infer_instance, zero_le_one, le_rfl, ?_⟩
    intro x y _ E _
    have H : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (exp 1) := by
      exact_mod_cast ENNReal.one_le_ofReal.mpr (one_le_exp zero_le_one)
    unfold readLabel
    exact (le_mul_of_one_le_left' H).trans le_self_add
  · have H : risk (law (PMF.pure b)) (fun i => risk P (fun _ => i ≠ b) ≤ α) = 1 := by
      cases b <;> simp [risk,avg,law,PMF.pure_apply,ha]
    simp only [accuracy,readLabel,H,const]

end SpecAuditWitnesses

section PublicBrackets

variable {l : ℕ}

def unseen (u : Fin l → X) (x : X) := ∀ j, x ≠ u j

def brackets (C : I → X → Bool) (u : Fin l → X) (a : Traces C u) (b : Bool) (x : X) :=
  if unseen u x then b else C (rep C u a) x

omit [Fintype X] [MeasurableSpace I] [DiscreteMeasurableSpace I] in
theorem brackets_private [DecidableEq X] (C : I → X → Bool) (u : Fin l → X) (he : 0 ≤ ε) :
    ProbPureDP (fun s => (twoStage (brackets C u) ε n m s).toMeasure) HammingAdj ε :=
  twoStage_private _ he

theorem unseen_tail (Q : Law X) (hτ : τ ≤ 1) :
    risk (iid Q l) (fun u => τ < risk Q (unseen u)) ≤
      2^Fintype.card X * (1-τ)^l := by
  let B (S : Finset X) (u : Fin l → X) := τ < risk Q (· ∈ S) ∧ ∀ j, u j ∉ S
  refine le_trans ?_ ((union_bound (iid Q l) B).trans ?_)
  · apply mono
    intro u
    have H (h : τ < risk Q (unseen u)) : ∃ S, B S u := by
      refine ⟨univ.filter (unseen u), ?_, ?_⟩
      · simpa using h
      · intro j
        simp [unseen]
    unfold ind
    split_ifs <;> first | norm_num1; done | grind
  · have H (S : Finset X) : risk (iid Q l) (B S) ≤ (1-τ)^l := by
      by_cases h : τ < risk Q (· ∈ S)
      · simp only [B,h,true_and]
        rw [miss Q (fun x => x ∈ S)]
        exact pow_le_pow_left₀ (sub_nonneg.mpr (risk_bounds Q _).2) (by linarith) _
      · simp only [B,h,false_and]
        simp [risk, pow_nonneg (sub_nonneg.mpr hτ)]
    exact (sum_le_sum (s := univ) fun S _ => H S).trans_eq (by simp)

omit [MeasurableSpace I] [DiscreteMeasurableSpace I] in
theorem brackets_pac (C : I → X → Bool) (c : I) (D : Law (X × Bool))
    (hs : TV (marginal D) Q η) (hα : η < 2*α) (hτ : (2*α-η)/4 ≤ 1)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (he : t ≤ ε/2) (hg : 4*t ≤ (2*α-η)/8) :
    avg (iid Q l) (fun u => twoFailure D (brackets C u) ε n m (risk D (err (C c)) + α)) ≤
      2^Fintype.card X * (1-(2*α-η)/4)^l +
        (Fintype.card I * exp (-(n*(t*((2*α-η)/8)/2))) +
          2 * exp (-(m*(t*((2*α-η)/8)/2)))) := by
  refine le_trans ?_ (add_le_add_left (unseen_tail (l := l) Q hτ) _)
  conv_rhs => lhs; unfold risk
  rw [← const (iid Q l) (Fintype.card I * exp _ + 2 * exp _), ← add]
  apply mono
  intro u
  simp only [show avg Q (fun x => ind (unseen u x)) = risk Q (unseen u) from rfl]
  by_cases h : (2*α-η)/4 < risk Q (unseen u)
  · rw [yes h]
    apply bound
    intro s
    apply bound
    intro v
    exact (risk_bounds _ _).2.trans (le_add_of_nonneg_right (by positivity))
  rw [no h, zero_add]
  let k : Traces C u := ⟨_, c, rfl⟩
  have hc : ∀ x, brackets C u k false x = brackets C u k true x → C c x = brackets C u k false x := by
    intro x e
    by_cases H : unseen u x
    · simp [brackets,H] at e
    · simp only [brackets, H, ↓reduceIte]
      unfold unseen at H
      push Not at H
      obtain ⟨j,rfl⟩ := H
      exact (congrFun k.property.choose_spec j).symm
  have hw (i : Traces C u) : risk Q (fun x => brackets C u i false x ≠ brackets C u i true x)
      ≤ (2*α-η)/4 := by
    refine le_trans ?_ (le_of_not_gt h)
    apply mono
    intro x
    by_cases H : unseen u x <;> simp [brackets,H]
  refine (twoStage_pac D (brackets C u) _ k hc hs hα hw ht ht' he hg).trans ?_
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  exact_mod_cast Fintype.card_range_le (f := fun i j => C i (u j))

end PublicBrackets

section Reweighting

theorem truncation_bias (hs : Chi P Q κ) {B : ℝ} (hb : 0 < B) :
    ∃ r : X → ℝ, (∀ x, 0 ≤ r x ∧ r x ≤ B) ∧ avg Q (fun x => r x ^ 2) ≤ 1+κ ∧
      ∀ E : X → Prop, risk P E - avg Q (fun x => r x * ind (E x)) ∈
        Set.Icc (0 : ℝ) ((1+κ)/B) := by
  obtain ⟨r, hr, hk⟩ := hs
  have H : avg Q (fun x => r x ^ 2) ≤ 1+κ := by
    have H1 : avg Q r = 1 := by simp only [avg, ← hr, P.total]
    have H2 : avg Q (fun x => r x ^ 2) = avg Q (fun x => (r x-1)^2) +
        (2 * avg Q r + (-1)) := by
      conv_rhs => rhs; rhs; rw [← const Q (-1)]
      rw [← scale, ← add, ← add]
      congr 1; funext; ring
    linarith
  let w x := min |r x| B
  have hw (x) : 0 ≤ w x ∧ w x ≤ B :=
    ⟨le_min (abs_nonneg _) hb.le, min_le_right _ _⟩
  refine ⟨w, hw, (mono Q ?_).trans H, ?_⟩
  · intro x
    exact sq_le_sq.mpr (by rw [abs_of_nonneg (hw x).1]; exact min_le_left _ _)
  intro E
  have H1 (x) : 0 ≤ P.w x * ind (E x) - Q.w x * (w x * ind (E x)) ∧
      B*(P.w x * ind (E x) - Q.w x * (w x * ind (E x))) ≤ Q.w x * r x ^ 2 := by
    rw [hr]
    rcases (Q.pos x).eq_or_lt with h|h
    · simp [← h]
    have hpos : 0 ≤ r x := nonneg_of_mul_nonneg_right ((hr x) ▸ P.pos x) h
    by_cases e : E x
    · simp only [yes e, mul_one, w, abs_of_nonneg hpos, ← mul_sub]
      constructor
      · exact mul_nonneg h.le (sub_nonneg.mpr (min_le_left _ _))
      rw [mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ h.le
      rcases le_total (r x) B with h'|h'
      · rw [min_eq_left h']; nlinarith
      · rw [min_eq_right h']; nlinarith
    · simp [e, mul_nonneg h.le (sq_nonneg (r x))]
  unfold risk avg
  rw [← sum_sub_distrib]
  refine ⟨sum_nonneg (fun x _ => (H1 x).1), ?_⟩
  rw [le_div_iff₀ hb, mul_comm, mul_sum]
  exact (sum_le_sum (fun x _ => (H1 x).2)).trans H

/-- Relative entropy on a finite support, used with positive reference law. -/
def entropy (R W : Law X) := avg R (fun x => log (R.w x) - log (W.w x))

theorem entropy_nonneg (R W : Law X) (hw : ∀ x, 0 < W.w x) : 0 ≤ entropy R W := by
  have H : ∑ x, (R.w x - W.w x) = 0 := by simp [sum_sub_distrib,R.total,W.total]
  refine H.symm.trans_le ?_
  apply sum_le_sum
  intro x _
  rcases (R.pos x).eq_or_lt with h|h
  · rw [← h, zero_mul]; linarith [hw x]
  have K := log_le_sub_one_of_pos (div_pos (hw x) h)
  rw [log_div (hw x).ne' h.ne'] at K
  have L := mul_le_mul_of_nonneg_right K h.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ h.ne'] at L
  linarith

def normalizer (W : Law X) (f : X → ℝ) (t : ℝ) :=
  avg W (fun x => exp (t*f x))

theorem normalizer_pos (W : Law X) (f : X → ℝ) (t : ℝ) :
    0 < normalizer W f t := by
  have h : ∃ x, 0 < W.w x := by
    by_contra! h
    have H := sum_nonpos (s := univ) (fun x _ => h x)
    rw [W.total] at H
    norm_num at H
  obtain ⟨x,hx⟩ := h
  exact sum_pos' (fun y _ => mul_nonneg (W.pos y) (exp_pos _).le)
    ⟨x,mem_univ _,mul_pos hx (exp_pos _)⟩

def update (W : Law X) (f : X → ℝ) (t : ℝ) : Law X where
  w x := W.w x * exp (t*f x) / normalizer W f t
  pos x := div_nonneg (mul_nonneg (W.pos x) (exp_pos _).le) (normalizer_pos _ _ _).le
  total := by rw [← sum_div]; exact div_self (normalizer_pos W f t).ne'

theorem mw_progress (R W : Law X) (hw : ∀ x, 0 < W.w x)
    (f : X → ℝ) (hf : ∀ x, |f x| ≤ 1) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (gap : 2*t < avg R f - avg W f) (ht0 : 0 < t) :
    t^2 < entropy R W - entropy R (update W f t) := by
  have H : normalizer W f t ≤ t*avg W f + (t^2+1) := by
    have A : avg W (fun x => t*f x + (t^2+1)) = t*avg W f + (t^2+1) := by
      rw [add, scale, const]
    rw [← A]
    apply mono
    intro x
    have hu : |t*f x| ≤ t := by
      rw [abs_mul, abs_of_nonneg ht]
      exact mul_le_of_le_one_right ht (hf x)
    have h := (abs_le.mp (abs_exp_sub_one_sub_id_le (hu.trans ht'))).2
    nlinarith [sq_le_sq.mpr (hu.trans (le_abs_self t))]
  have L := log_le_sub_one_of_pos (normalizer_pos W f t)
  have D : entropy R W - entropy R (update W f t) =
      t*avg R f - log (normalizer W f t) := by
    conv_rhs => rhs; rw [← const R (log (normalizer W f t))]
    rw [← scale]
    simp only [entropy, avg, ← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    simp only [update, log_div (mul_pos (hw x) (exp_pos _)).ne' (normalizer_pos W f t).ne',
      log_mul (hw x).ne' (exp_pos _).ne', log_exp]
    ring
  rw [D]
  nlinarith [mul_lt_mul_of_pos_left gap ht0]

end Reweighting

/-- Strict progress even at an integral round budget excludes T consecutive updates. -/
theorem mw_termination (R : Law X) (W : ℕ → Law X) (f : ℕ → X → ℝ)
    (hw : ∀ i x, 0 < (W i).w x) (hf : ∀ i x, |f i x| ≤ 1) {t : ℝ}
    (ht : 0 < t) (ht' : t ≤ 1) (hn : 0 < n)
    (budget : entropy R (W 0) ≤ n*t^2)
    (step : ∀ i, i < n → W (i+1) = update (W i) (f i) t) :
    ∃ i < n, avg R (f i) - avg (W i) (f i) ≤ 2*t := by
  by_contra! h
  have H : ∑ _i ∈ range n, t^2 <
      ∑ i ∈ range n, (entropy R (W i) - entropy R (W (i+1))) := by
    apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hn.ne')
    intro i hi
    rw [step i (mem_range.mp hi)]
    exact mw_progress R _ (hw i) _ (hf i) ht.le ht' (h i (mem_range.mp hi)) ht
  rw [sum_const, card_range, nsmul_eq_mul, sum_range_sub' (fun i => entropy R (W i))] at H
  linarith [entropy_nonneg R (W n) (hw n)]

omit [MeasurableSpace I] [DiscreteMeasurableSpace I] [Nonempty I] in
theorem empirical_synthetic (E : I → X → Prop) (h : TV P Q η)
    (hm : 0 < m) (hn : 0 < n) (ha : η < α) (ha' : α-η ≤ 2) :
    avg (iid Q m) (fun u => risk (iid P n) (fun s => ∃ i,
      α < |empirical u (E i) - empirical s (E i)|)) ≤
      Fintype.card I * (2 * exp (-(m*((α-η)/2)^2/4))) +
      Fintype.card I * (2 * exp (-(n*((α-η)/2)^2/4))) := by
  let r := (α-η)/2
  have H (R : Law X) (k : ℕ) (hk : 0 < k) :
      risk (iid R k) (fun s => ∃ i, r ≤ |empirical s (E i) - risk R (E i)|) ≤
        Fintype.card I * (2 * exp (-(k*r^2/4))) := by
    refine (union_bound _ (fun i s => r ≤ |empirical s (E i) - risk R (E i)|)).trans ?_
    exact (sum_le_sum (s := univ) (fun i _ =>
      concentration R (E i) hk (show 0 < r by unfold r; linarith)
        (by unfold r; linarith))).trans_eq (by simp)
  refine le_trans ?_ (add_le_add (H Q m hm) (H P n hn))
  let B (u : Fin m → X) := ∃ i, r ≤ |empirical u (E i) - risk Q (E i)|
  let F (s : Fin n → X) := ∃ i, r ≤ |empirical s (E i) - risk P (E i)|
  have K : avg (iid Q m) (fun u => ind (B u) + risk (iid P n) F) =
      risk (iid Q m) B + risk (iid P n) F := by rw [add, const]; rfl
  refine le_trans ?_ K.le
  apply mono
  intro u
  by_cases hu : B u
  · rw [yes hu]
    exact (risk_bounds _ _).2.trans (le_add_of_nonneg_right (risk_bounds _ _).1)
  rw [no hu, zero_add]
  apply mono
  intro s
  have A (a : ∃ i, α < |empirical u (E i) - empirical s (E i)|) : F s := by
    obtain ⟨i,hi⟩ := a
    refine ⟨i,?_⟩
    have H1 := lt_of_not_ge (fun e => hu ⟨i,e⟩)
    have H2 : |risk P (E i) - risk Q (E i)| ≤ η := h _
    have H3 := abs_sub_le (empirical u (E i)) (risk Q (E i)) (empirical s (E i))
    have H4 := abs_sub_le (empirical s (E i)) (risk P (E i)) (risk Q (E i))
    rw [abs_sub_comm (risk Q _)] at H3
    unfold r at *
    linarith
  unfold ind
  split_ifs <;> first | norm_num1; done | grind

omit [MeasurableSpace I] [DiscreteMeasurableSpace I] in
theorem realizable_em (P : Law X) (L : I → X → Prop) (k : I)
    (hk : risk P (L k) ≤ α/4) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/4) (he : t ≤ ε/2) :
    failure P L n ε (fun i => α < risk P (L i)) ≤
      Fintype.card I * exp (-(n*(t*α/4))) := by
  apply em_pac P L k _ ht (by linarith) he
  intro i hi
  have ha : 0 ≤ α := by linarith [(risk_bounds P (L k)).1]
  have A : t^2-t ≤ 0 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hk (show 0 ≤ t+t^2 by positivity),
    mul_le_mul_of_nonpos_left hi.le A,
    mul_le_mul_of_nonneg_right (show t^2 ≤ t/4 by nlinarith) ha, mul_nonneg ht ha]

section Importance
variable {V B r : ℝ}

theorem variance_tail (Q : Law X) (f : X → ℝ)
    (hf : ∀ x, |f x| ≤ B) (hv : avg Q (fun x => f x ^ 2) ≤ V)
    (hV : 0 < V) (hr : 0 < r) (hB : r*B ≤ 2*V) :
    risk (iid Q n) (fun u => n*(avg Q f + r) ≤ ∑ j, f (u j)) ≤
      exp (-(n*r^2/(4*V))) := by
  let t := r/(2*V)
  have ht : 0 < t := by unfold t; positivity
  have H : avg Q (fun x => exp (t*f x)) ≤ exp (t*avg Q f + t^2*V) := by
    refine le_trans ?_ (add_one_le_exp _)
    refine le_trans ?_ (add_le_add_left (add_le_add_right
      (mul_le_mul_of_nonneg_left hv (sq_nonneg t)) (t*avg Q f)) 1)
    conv_rhs => rhs; rw [← const Q 1]
    rw [← scale, ← scale, ← add, ← add]
    apply mono
    intro x
    have hu : |t*f x| ≤ 1 := by
      rw [abs_mul, abs_of_pos ht]
      refine (mul_le_mul_of_nonneg_left (hf x) ht.le).trans ?_
      unfold t
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith
    have h := (abs_le.mp (abs_exp_sub_one_sub_id_le hu)).2
    rw [mul_pow] at h
    linarith
  apply le_of_mul_le_mul_left _ (exp_pos (t*(n*(avg Q f + r))))
  rw [← exp_add, risk, ← scale]
  calc
    _ ≤ avg (iid Q n) (fun u => ∏ j, exp (t * f (u j))) := by
      apply mono
      intro u
      rw [← exp_sum, ← mul_sum]
      by_cases h : n*(avg Q f + r) ≤ ∑ j, f (u j)
      · rw [yes h, mul_one]
        exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left h ht.le)
      · rw [no h, mul_zero]; exact (exp_pos _).le
    _ ≤ _ := by
      rw [tensor Q (fun x => exp (t*f x))]
      refine (pow_le_pow_left₀ (nonneg _ fun _ => (exp_pos _).le) H n).trans_eq ?_
      rw [← exp_natCast_mul]
      congr 1
      unfold t
      field_simp
      ring

def est (u : Fin n → X) (f : X → ℝ) := (∑ j, f (u j))/n

theorem variance_two_sided (Q : Law X) (f : X → ℝ)
    (hf : ∀ x, |f x| ≤ B) (hv : avg Q (fun x => f x ^ 2) ≤ V)
    (hV : 0 < V) (hr : 0 < r) (hB : r*B ≤ 2*V) (hn : 0 < n) :
    risk (iid Q n) (fun u => r ≤ |est u f - avg Q f|) ≤ 2 * exp (-(n*r^2/(4*V))) := by
  have H := add_le_add (variance_tail (n := n) Q f hf hv hV hr hB)
    (variance_tail (n := n) Q (fun x => -f x) (B := B) (V := V)
      (fun x => by simpa using hf x) (by simpa using hv) hV hr hB)
  rw [← two_mul] at H
  refine le_trans ?_ H
  unfold risk
  rw [← add]
  apply mono
  intro u
  have A : avg Q (fun x => -f x) = -avg Q f := by simp [avg]
  simp only [A, sum_neg_distrib, le_abs, est]
  have h : (0 : ℝ) < n := by positivity
  unfold ind
  split_ifs <;> first | norm_num1; done | (field_simp at *; grind)

def uniform (hn : 0 < n) : Law (Fin n) where
  w _ := 1/n
  pos _ := by positivity
  total := by simp [nsmul_eq_mul, (show (n : ℝ) ≠ 0 by positivity)]

def weights (w : Fin n → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : 0 < ∑ j, w j) : Law (Fin n) where
  w j := w j / ∑ k, w k
  pos j := div_nonneg (hw j) hs.le
  total := by rw [← sum_div, div_self hs.ne']

theorem weights_entropy (hn : 0 < n) (w : Fin n → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hb : ∀ j, w j ≤ B) (hs : 0 < ∑ j, w j)
    (h : (n : ℝ)/2 ≤ ∑ j, w j) :
    entropy (weights w hw hs) (uniform hn) ≤ log (2*B) := by
  let R := weights w hw hs
  refine le_trans ?_ (const R (log (2*B))).le
  unfold entropy avg
  apply sum_le_sum
  intro j _
  rcases (R.pos j).eq_or_lt with hz | hp
  · change R.w j * _ ≤ R.w j * _
    rw [← hz, zero_mul, zero_mul]
  apply mul_le_mul_of_nonneg_left _ hp.le
  change log (R.w j) - log (1/n) ≤ _
  rw [← log_div hp.ne' (by positivity)]
  apply log_le_log (div_pos hp (by positivity))
  change (w j / ∑ k, w k) / (1 / (n : ℝ)) ≤ _
  rw [one_div, div_inv_eq_mul, div_mul_eq_mul_div, div_le_iff₀ hs]
  nlinarith [mul_le_mul_of_nonneg_right (hb j) (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_left h ((hw j).trans (hb j))]
end Importance

section Reference
variable {V B r : ℝ}

def Reference (P : Law X) (E : I → X → Prop) (hn : 0 < n) (a K : ℝ) (u : Fin n → X) :=
  ∃ R : Law (Fin n), entropy R (uniform hn) ≤ K ∧
    ∀ i, |risk R (fun j => E i (u j)) - risk P (E i)| ≤ a

omit [MeasurableSpace I] [DiscreteMeasurableSpace I] [Nonempty I] in
theorem reweight (E : I → X → Prop) (hn : 0 < n)
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x ∧ w x ≤ B)
    (hv : avg Q (fun x => w x ^ 2) ≤ V)
    (bias : ∀ F, risk P F - avg Q (fun x => w x * ind (F x)) ∈ Set.Icc (0 : ℝ) r)
    (hV : 0 < V) (hr : 0 < r) (hr' : r ≤ 1/8) (hB : r*B ≤ 2*V) :
    risk (iid Q n) (fun u => ¬ Reference P E hn (6*r) (log (2*B)) u) ≤
      (Fintype.card I + 1) * (2 * exp (-(n*r^2/(4*V)))) := by
  let F : Option I → X → Prop := fun i => Option.elim i (fun _ => True) E
  let f i x := w x * ind (F i x)
  let Bad i (u : Fin n → X) := r ≤ |est u (f i) - avg Q (f i)|
  have H (i) : risk (iid Q n) (Bad i) ≤ 2*exp (-(n*r^2/(4*V))) := by
    refine variance_two_sided Q (f i) ?_ ((mono Q ?_).trans hv) hV hr hB hn
    · intro x
      by_cases h : F i x <;> simp [f,h, abs_of_nonneg (hw x).1, (hw x).2,
        (hw x).1.trans (hw x).2]
    · intro x
      by_cases h : F i x <;> simp [f,h,sq_nonneg]
  refine le_trans ?_ ((union_bound (iid Q n) Bad).trans
    ((sum_le_sum (s := univ) (fun i _ => H i)).trans_eq (by simp)))
  apply mono
  intro u
  by_cases h : ∃ i, Bad i u
  · rw [yes h]
    unfold ind; split <;> simp
  rw [no h]
  have good (i) : |est u (f i) - risk P (F i)| ≤ 2*r := by
    have H1 : |est u (f i) - avg Q (f i)| < r := lt_of_not_ge (fun e => h ⟨i,e⟩)
    have H2 : risk P (F i) - avg Q (f i) ∈ Set.Icc (0 : ℝ) r := bias _
    rw [abs_lt] at H1
    rw [abs_le]
    constructor <;> linarith [H2.1,H2.2]
  have H0 : |est u w - 1| ≤ 2*r := by
    simpa [f,F,risk] using good none
  have H1 := abs_le.mp H0
  have H2 : 3/4 ≤ est u w := by linarith
  have hn' : (0 : ℝ) < n := by positivity
  have H3 := (le_div_iff₀ hn').mp H2
  have hsum : 0 < ∑ j, w (u j) := by linarith
  have hExist : Reference P E hn (6*r) (log (2*B)) u := by
    let W := weights (fun j => w (u j)) (fun j => (hw _).1) hsum
    refine ⟨W, weights_entropy hn _ _ (fun j => (hw (u j)).2) hsum (by linarith), ?_⟩
    intro i
    have K : risk W (fun j => E i (u j)) = est u (f (some i)) / est u w := by
      simp only [risk,avg,W,weights,div_mul_eq_mul_div,← sum_div,est,f,F,Option.elim]
      field_simp
    rw [K,abs_le,le_sub_iff_add_le, sub_le_iff_le_add,le_div_iff₀ (by linarith : 0 < est u w),
      div_le_iff₀ (by linarith : 0 < est u w)]
    have hi : |est u (f (some i)) - risk P (E i)| ≤ 2*r := good (some i)
    have hi' := abs_le.mp hi
    have hprod := mul_le_mul_of_nonneg_right H2 hr.le
    have hmul := abs_le.mp (show |(est u w - 1)*risk P (E i)| ≤ 2*r by
      rw [abs_mul, abs_of_nonneg (risk_bounds P _).1]
      exact (mul_le_of_le_one_right (abs_nonneg _) (risk_bounds P _).2).trans H0)
    constructor <;> nlinarith
  simp [hExist]
end Reference

omit [Nonempty I] [MeasurableSpace I] [DiscreteMeasurableSpace I] in
theorem chi_reference (hs : Chi P Q κ) (hk : 0 ≤ κ) (E : I → X → Prop)
    (hn : 0 < n) (ha : 0 < α) (ha' : α ≤ 1) :
    risk (iid Q n) (fun u => ¬ Reference P E hn (α/8) (log (96*(1+κ)/α)) u) ≤
      (Fintype.card I + 1) * (2 * exp (-(n*(α/48)^2/(4*(1+κ))))) := by
  obtain ⟨w, hw, hv, hb⟩ := truncation_bias hs
    (show 0 < 48*(1+κ)/α by positivity)
  have K : (1+κ)/(48*(1+κ)/α) = α/48 := by field_simp
  rw [K] at hb
  have H := reweight E hn w hw hv hb (by positivity) (by positivity) (by linarith)
    (by field_simp; linarith)
  rwa [show 6*(α/48) = α/8 by ring, show 2*(48*(1+κ)/α) = 96*(1+κ)/α by ring] at H

omit [Nonempty I] [MeasurableSpace I] [DiscreteMeasurableSpace I] in
theorem ratio_reference (hs : Ratio P Q M) (hm : 1 ≤ M) (E : I → X → Prop)
    (hn : 0 < n) (ha : 0 < α) (ha' : α ≤ 1) :
    risk (iid Q n) (fun u => ¬ Reference P E hn (α/8) (log (2*M)) u) ≤
      (Fintype.card I + 1) * (2 * exp (-(n*(α/48)^2/(4*M)))) := by
  let w x := P.w x / Q.w x
  have hw (x) : 0 ≤ w x ∧ w x ≤ M := by
    refine ⟨div_nonneg (P.pos x) (Q.pos x), ?_⟩
    rcases (Q.pos x).eq_or_lt with h|h
    · simp [w,← h]; linarith
    exact (div_le_iff₀ h).mpr (hs x)
  have H (x) : Q.w x * w x = P.w x := by
    rcases (Q.pos x).eq_or_lt with h|h
    · have h' := hs x
      rw [← h,mul_zero] at h'
      rw [← h, zero_mul]
      exact le_antisymm (P.pos x) h'
    unfold w
    field_simp
  have hv : avg Q (fun x => w x ^ 2) ≤ M := by
    have H1 : avg Q w = 1 := by simp only [avg,H,P.total]
    refine le_trans ?_ (show avg Q (fun x => M*w x) = M by rw [scale,H1,mul_one]).le
    apply mono
    intro x
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hw x).2 (hw x).1
  have hb (F) : risk P F - avg Q (fun x => w x * ind (F x)) ∈ Set.Icc (0 : ℝ) (α/48) := by
    simp [risk,avg,← mul_assoc,H]; positivity
  have K := reweight E hn w hw hv hb (by linarith) (by positivity) (by linarith)
    (by nlinarith)
  rwa [show 6*(α/48) = α/8 by ring] at K


section ProductLower
variable {l : ℕ}

/-- The extra point is a common negative anchor. Each of d copies has
2^l ordered positions. The all-false path is the least position. -/
abbrev Copies (d l : ℕ) := Option (Fin d × Path l)

def cuts (s : Fin d → Path l) : Copies d l → Bool
  | none => false
  | some (j,x) => threshold (s j) (some x)

def branch (j : Fin d) (s : Path l) (i : Fin l) : Copies d l :=
  some (j, fun k => if k < i then s k else decide (k = i))

theorem copies_shatter (hl : 0 < l) :
    ∃ x : Fin d → Copies d l, Function.Injective x ∧
      (∀ j, x j ≠ none) ∧ ∀ b : Path d, ∃ s, ∀ j, cuts s (x j) = b j := by
  let i : Fin l := ⟨0,hl⟩
  refine ⟨fun j => branch j (fun _ => false) i, by simp [Function.Injective,branch],
    by simp [branch], fun b => ⟨fun j _ => b j, fun j => ?_⟩⟩
  have e : branch j (fun _ => false) i = branch j (fun _ => b j) i := by
    unfold branch; congr 3
  dsimp only
  rw [e]
  exact split_realized (fun _ => b j) i

theorem branch_predictable (j : Fin d) : Predictable (branch (l := l) j) := by
  intro s t i h
  simp only [branch]
  congr 3
  funext k
  split
  · exact h k ‹_›
  · rfl

/- A fixed anchor and a shattered set disjoint from it suffice. -/
omit [Nonempty I] in
theorem shattered_barrier [DecidableEq X]
    (A : (Fin m → X × Bool) → (Fin n → X × Bool) → PMF I)
    (priv : ∀ u, ProbApproxDP (fun s => (A u s).toMeasure) HammingAdj ε δ)
    (decode : I → X → Bool) (x₀ : X) (v : Fin d → X) (hv : ∀ i, v i ≠ x₀)
    (C : Path d → X → Bool) (hc : ∀ s, C s x₀ = false) (sh : ∀ s i, C s (v i) = s i)
    (hd : 0 < d) (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (ha : 0 ≤ α) (he : 2*α < p)
    (shift : Law X → Law X → Prop)
    (hs : ∀ R : Law X, R.w x₀ = 0 → shift (mix R x₀ p hp) (mix R x₀ q hq))
    (pac : ∀ s P Q, shift P Q → 15/16 ≤ accuracy A decode (C s) P Q α) :
    15/16 ≤ m*q + (exp (n*ε)*(2 * exp (-(d*(1/2-α/p)^2/4))) + slack n ε δ) := by
  have H := tree_lower A priv decode x₀ C (fun _ => v) (by intro _ _ _ _; rfl)
    hc sh hd hp hq ha he
  have L := (mono (iid fair d) (fun s =>
    pac s _ _ (hs (pathLaw hd v) (by simp [pathLaw,hv])))).trans H
  rw [const] at L
  have G := one_add_mul_le_pow (show (-2 : ℝ) ≤ -q by linarith [hq.2]) m
  rw [← sub_eq_add_neg] at G
  linarith

def forest (hd : 0 < d) (hl : 0 < l) (s : Fin d → Path l) : Law (Copies d l) where
  w x := (∑ j, (pathLaw hl (branch j (s j))).w x) / d
  pos _ := div_nonneg (sum_nonneg fun _ _ => Law.pos _ _) (by positivity)
  total := by
    rw [← sum_div, sum_comm]
    simp [Law.total, (show (d : ℝ) ≠ 0 by positivity)]

theorem forest_avg (hd : 0 < d) (hl : 0 < l) (s : Fin d → Path l)
    (f : Copies d l → ℝ) :
    avg (forest hd hl s) f =
      (∑ j, avg (pathLaw hl (branch j (s j))) f) / d := by
  simp only [avg,forest,div_mul_eq_mul_div,← sum_div,sum_mul]
  rw [sum_comm]

/-- Swap one coordinate with an independent path of the same law. -/
theorem resample (R : Law X) (j : Fin d) (F : (Fin d → X) → ℝ) :
    avg (iid R d) F = avg (iid R d) (fun s => avg R (fun t => F (Function.update s j t))) := by
  let e : ((Fin d → X) × X) ≃ ((Fin d → X) × X) :=
    ⟨fun (s,t) => (Function.update s j t,s j),fun (s,t) => (Function.update s j t,s j),
      by intro z; simp, by intro z; simp⟩
  have H := e.sum_comp (fun z => (iid R d).w z.1 * (R.w z.2 * F z.1))
  have eq (s : Fin d → X) (t : X) :
      (iid R d).w (Function.update s j t) * R.w (s j) = (iid R d).w s * R.w t := by
    unfold iid
    dsimp
    rw [← mul_prod_erase _ _ (mem_univ j), ← mul_prod_erase _ (fun k => R.w (s k)) (mem_univ j)]
    rw [Function.update_self]
    have h := prod_congr (s₁ := univ.erase j) (s₂ := univ.erase j) rfl
      (f := fun k => R.w (Function.update s j t k)) (g := fun k => R.w (s k))
      (fun k hk => by rw [Function.update_of_ne (mem_erase.mp hk).1])
    rw [h]; ring
  simp only [Fintype.sum_prod_type,e,Equiv.coe_fn_mk, ← mul_assoc,eq] at H
  simp only [mul_assoc, ← mul_sum, ← sum_mul,R.total,one_mul] at H
  exact H.symm

abbrev CopyAlg (d l m n : ℕ) (I : Type) :=
  (Fin m → Copies d l × Bool) → (Fin n → Copies d l × Bool) → PMF I

def CopyPAC (A : CopyAlg d l m n I) (dec : I → Copies d l → Bool) (α : ℝ)
    (shift : Law (Copies d l) → Law (Copies d l) → Prop) :=
  ∀ s P Q, shift P Q → 15/16 ≤ accuracy A dec (cuts s) P Q α

def experiment (A : CopyAlg d l m n I) (s : Fin d → Path l)
    (P Q : Law (Copies d l)) (E : I → Prop) :=
  avg (iid Q m) fun u => avg (iid P n) fun v =>
    risk (law (A (fun k => (u k,cuts s (u k))) (fun k => (v k,cuts s (v k))))) E

def onCopy (j : Fin d) (x : Copies d l) := ∃ y, x = some (j,y)

/- On a public miss, both the public density and the labels are invariant
under replacing path j. Compare every private sample to the anchor database
before integrating over that path. -/
omit [Nonempty I] in
theorem copy_signal (A : CopyAlg d l m n I)
    (priv : ∀ u, ProbApproxDP (fun z => (A u z).toMeasure) HammingAdj ε δ)
    (dec : I → Copies d l → Bool) (j : Fin d) (hl : 0 < l)
    (P Q : (Fin d → Path l) → Law (Copies d l))
    (mass : ∀ s, risk (Q s) (onCopy j) ≤ q)
    (same : ∀ s t x, ¬onCopy j x → (Q (Function.update s j t)).w x = (Q s).w x)
    (ha : 0 ≤ α) (he : 2*α < p) :
    avg (iid (iid fair l) d) (fun s => experiment A s (P s) (Q s)
      (fun i => pathError p (branch j) (dec i) (s j) ≤ α)) ≤
      m*q + (exp (n*ε)*(2*exp (-(l*(1/2-α/p)^2/4))) + slack n ε δ) := by
  rw [resample _ j]
  apply bound
  intro s
  let B (u : Fin m → Copies d l) := ∀ k, ¬onCopy j (u k)
  let L (u : Fin m → Copies d l) := law (A (fun k => (u k,cuts s (u k))) (fun _ => (none,false)))
  let E (t : Path l) (i : I) := pathError p (branch j) (dec i) t ≤ α
  let a t u := exp (n*ε)*risk (L u) (E t) + slack n ε δ
  have H : avg (iid fair l) (fun t => avg (iid (Q s) m) (a t)) ≤
      exp (n*ε)*(2*exp (-(l*(1/2-α/p)^2/4))) + slack n ε δ := by
    rw [exchange]
    apply bound
    intro u
    unfold a risk
    rw [add,const,scale,exchange]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (bound _ fun i =>
      hidden_tail (branch_predictable j) (dec i) hl ha he) (exp_pos _).le) _
  refine le_trans ?_ (add_le_add_right H _)
  rw [← const (iid fair l) (m*q), ← add]
  apply mono
  intro t
  let r := Function.update s j t
  have G := one_add_mul_le_pow (show (-2 : ℝ) ≤ -risk (Q r) (onCopy j) by
    linarith [(risk_bounds (Q r) (onCopy j)).2]) m
  rw [← sub_eq_add_neg, ← miss] at G
  have hb : 1 - risk (iid (Q r) m) B ≤ m*q := by
    unfold B
    linarith [mul_le_mul_of_nonneg_left (mass r) (Nat.cast_nonneg (α := ℝ) m)]
  refine le_trans ?_ (add_le_add_left hb _)
  rw [show 1 - risk (iid (Q r) m) B = avg (iid (Q r) m) (fun u => 1 + (-1)*ind (B u)) by
    rw [add,scale,const]; unfold risk; ring]
  unfold experiment avg
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro u _
  have hn : 0 ≤ a t u := add_nonneg (mul_nonneg (exp_pos _).le (risk_bounds _ _).1)
    (mul_nonneg (sum_nonneg fun _ _ => (exp_pos _).le) (priv (fun _ => (none,false))).2.2.1)
  dsimp only
  by_cases hu : B u
  · have eq : (iid (Q r) m).w u = (iid (Q s) m).w u :=
      prod_congr (s₁ := univ) rfl fun k _ => same s t _ (hu k)
    have ec (k) : cuts r (u k) = cuts s (u k) := by
      have hk := hu k
      cases h : u k with
      | none => rfl
      | some z =>
        have ne : z.1 ≠ j := by rintro e; exact hk ⟨z.2, by rw [h,← e]⟩
        simp [cuts,r,ne]
    rw [yes hu,show Function.update s j t = r from rfl,eq]
    rw [mul_one,add_neg_cancel,mul_zero,zero_add]
    apply mul_le_mul_of_nonneg_left _ (Law.pos _ _)
    apply bound
    intro v
    simp only [ec,show r j = t from Function.update_self ..]
    exact group_event _ (priv (fun k => (u k,cuts s (u k)))) _ (fun _ => (none,false)) (E t)
  · rw [no hu,mul_zero,add_zero,mul_one]
    exact le_trans (mul_le_of_le_one_right (Law.pos _ _) (bound _ fun _ => (risk_bounds _ _).2))
      (le_add_of_nonneg_right (mul_nonneg (Law.pos _ _) hn))

theorem forest_mass (hd : 0 < d) (hl : 0 < l) (s : Fin d → Path l) (j : Fin d)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    risk (mix (forest hd hl s) none q hq) (onCopy j) ≤ q/d := by
  rw [risk,mix_avg,forest_avg]
  have h (k : Fin d) : avg (pathLaw hl (branch k (s k))) (fun x => ind (onCopy j x)) =
      ind (k=j) := by
    rw [path_avg]
    by_cases e : k = j
    · simp [onCopy,branch,ind,e, (show (l : ℝ) ≠ 0 by positivity)]
    · simp [onCopy,branch,ind,e]
  simp_rw [h]
  rw [show (∑ k : Fin d, ind (k=j)) = 1 by
    rw [sum_eq_single j] <;> simp_all]
  simp [onCopy,div_eq_mul_inv]

theorem forest_same (hd : 0 < d) (hl : 0 < l) (j : Fin d) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (s : Fin d → Path l) (t : Path l) (x : Copies d l) (hx : ¬onCopy j x) :
    (mix (forest hd hl (Function.update s j t)) none q hq).w x =
      (mix (forest hd hl s) none q hq).w x := by
  have H (a : Path l) : (pathLaw hl (branch j a)).w x = 0 := by
    have ne (i) : branch j a i ≠ x := fun e => hx ⟨_,e.symm⟩
    simp [pathLaw,ne]
  simp only [mix,forest]
  congr 3
  apply sum_congr rfl
  intro k _
  by_cases e : k = j
  · simp [e,H]
  · simp [e]

def tailCost (n l : ℕ) (ε δ r : ℝ) :=
  exp (n*ε)*(2*exp (-(l*(1/2-r/1)^2/4))) + slack n ε δ

/- If a successful decoder is inaccurate on copy zero, its mean error over
copies must be at most r/2. Hence at least half the copies have error ≤ r.
The distinguished copy lets the TV proof put extra private mass there. -/
omit [Nonempty I] in
theorem product_barrier (A : CopyAlg d l m n I)
    (priv : ∀ u, ProbApproxDP (fun z => (A u z).toMeasure) HammingAdj ε δ)
    (dec : I → Copies d l → Bool) (hd : 0 < d) (hl : 0 < l)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (P : (Fin d → Path l) → Law (Copies d l))
    (pac : ∀ s, 15/16 ≤ accuracy A dec (cuts s) (P s) (mix (forest hd hl s) none q hq) α)
    {r : ℝ} (hr : 0 ≤ r) (hr' : 2*r < 1)
    (small : tailCost n l ε δ r ≤ 1/16)
    (loss : ∀ s i, risk (P s) (fun x => dec i x ≠ cuts s x) ≤ α →
      pathError 1 (branch ⟨0,hd⟩) (dec i) (s ⟨0,hd⟩) > r →
      (∑ j, pathError 1 (branch j) (dec i) (s j)) ≤ d*(r/2)) :
    (d : ℝ)/8 ≤ m*q := by
  let R := iid (iid fair l) d
  let Q s := mix (forest hd hl s) none q hq
  let z : Fin d := ⟨0,hd⟩
  let E j (s : Fin d → Path l) i := pathError 1 (branch j) (dec i) (s j) ≤ r
  let F j s := experiment A s (P s) (Q s) (E j s)
  have D : (0 : ℝ) < d := by positivity
  have U (j) : avg R (F j) ≤ m*(q/d) + 1/16 :=
    (copy_signal A priv dec j hl P Q (fun s => forest_mass hd hl s j hq)
      (forest_same hd hl j hq) hr hr').trans (add_le_add_right small _)
  have H : avg R (fun s => (d:ℝ)/2*(15/16)) ≤
      avg R (fun s => (d:ℝ)/2*F z s + ∑ j, F j s) := by
    apply mono
    intro s
    refine le_trans (mul_le_mul_of_nonneg_left (pac s) (by positivity : 0 ≤ (d:ℝ)/2)) ?_
    unfold F experiment accuracy risk
    simp only [← scale, ← swap, ← add]
    apply mono
    intro u
    apply mono
    intro v
    apply mono
    intro i
    have N (j) (_ : j ∈ univ) : 0 ≤ ind (E j s i) := by unfold ind; split <;> simp
    by_cases h : avg (P s) (fun x => ind (dec i x ≠ cuts s x)) ≤ α
    · rw [yes h,mul_one]
      by_cases e : E z s i
      · rw [yes e,mul_one]; exact le_add_of_nonneg_right (sum_nonneg N)
      rw [no e,mul_zero,zero_add]
      have L := loss s i h (lt_of_not_ge e)
      by_cases h0 : r = 0
      · have N' (j) (_ : j ∈ univ) : 0 ≤ pathError 1 (branch j) (dec i) (s j) := by
          unfold pathError empirical
          exact mul_nonneg zero_le_one (div_nonneg (sum_nonneg fun _ _ => by unfold ind; split <;> simp) (by positivity))
        exact False.elim (e ((single_le_sum N' (mem_univ z)).trans (L.trans (by simp [h0]))))
      have K : (∑ _j : Fin d, r) ≤ ∑ j, (r * ind (E j s i) + pathError 1 (branch j) (dec i) (s j)) := by
        apply sum_le_sum
        intro j _
        by_cases b : E j s i
        · rw [yes b,mul_one]
          apply le_add_of_nonneg_right
          unfold pathError empirical
          exact mul_nonneg zero_le_one (div_nonneg (sum_nonneg fun _ _ => by unfold ind; split <;> simp) (by positivity))
        rw [no b,mul_zero,zero_add]
        exact le_of_not_ge b
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_add_distrib,← mul_sum] at K
      apply le_of_mul_le_mul_left _ (lt_of_le_of_ne hr (Ne.symm h0))
      linarith
    rw [no h,mul_zero]
    exact add_nonneg (mul_nonneg (by positivity) (N z (mem_univ _))) (sum_nonneg N)
  rw [const,add,scale,swap] at H
  have B := H.trans (add_le_add (mul_le_mul_of_nonneg_left (U z) (by positivity))
    (sum_le_sum (s := univ) fun j _ => U j))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at B
  field_simp at B
  linarith

theorem branch_error (hl : 0 < l) (s : Fin d → Path l) (j : Fin d) (h : Copies d l → Bool) :
    avg (pathLaw hl (branch j (s j))) (fun x => ind (h x ≠ cuts s x)) =
      pathError 1 (branch j) h (s j) := by
  have H (k) : cuts s (branch j (s j) k) = s j k := split_realized _ _
  rw [path_avg]
  simp [pathError,empirical,mistakes,H]

omit [Nonempty I] in
theorem copies_barrier (A : CopyAlg d l m n I)
    (priv : ∀ u, ProbApproxDP (fun z => (A u z).toMeasure) HammingAdj ε δ)
    (dec : I → Copies d l → Bool) (hd : 0 < d) (hl : 0 < l)
    (hp : 8*α ∈ Set.Icc (0 : ℝ) 1) (ha : 0 < α) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (small : tailCost n l ε δ (1/4) ≤ 1/16)
    (shift : Law (Copies d l) → Law (Copies d l) → Prop)
    (pac : CopyPAC A dec α shift)
    (hs : ∀ R, Law.w R none = 0 → shift (mix R none _ hp) (mix R none _ hq)) :
    (d:ℝ)/8 ≤ m*q := by
  refine product_barrier A priv dec hd hl hq (fun s => mix (forest hd hl s) none _ hp)
    (fun s => pac s _ _ (hs _ (by simp [forest,pathLaw,branch]))) (by norm_num)
    (by norm_num) small ?_
  intro s i h _
  rw [risk,mix_avg,forest_avg] at h
  simp_rw [branch_error] at h
  have N : 0 ≤ (1-8*α)*ind (dec i none ≠ cuts s none) :=
    mul_nonneg (sub_nonneg.mpr hp.2) (by unfold ind; split <;> simp)
  have L := (le_add_of_nonneg_right N).trans h
  field_simp at L
  linarith

omit [Nonempty I] in
theorem copies_ratio_lower (A : CopyAlg d l m n I)
    (priv : ∀ u, ProbApproxDP (fun z => (A u z).toMeasure) HammingAdj ε δ)
    (dec : I → Copies d l → Bool) (hd : 0 < d) (hl : 0 < l)
    (ha : 0 < α) (ha' : 8*α ≤ 1/2) (hm : 1 ≤ M)
    (small : tailCost n l ε δ (1/4) ≤ 1/16)
    (pac : CopyPAC A dec α (fun P Q => Ratio P Q M)) :
    d*M/(64*α) ≤ m := by
  have hp : 8*α ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hM : 0 < M := by linarith
  have hq : 8*α/M ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_iff₀ hM).mpr (by linarith)⟩
  have H := copies_barrier A priv dec hd hl hp ha hq small _ pac
    (fun R _ => mix_ratio R none hp hq hm (by field_simp))
  rw [div_le_iff₀ (by positivity)]
  field_simp at H
  linarith

omit [Nonempty I] in
theorem copies_chi_lower (A : CopyAlg d l m n I)
    (priv : ∀ u, ProbApproxDP (fun z => (A u z).toMeasure) HammingAdj ε δ)
    (dec : I → Copies d l → Bool) (hd : 0 < d) (hl : 0 < l)
    (ha : 0 < α) (ha' : 8*α ≤ 1/2) (hk : 0 ≤ κ)
    (small : tailCost n l ε δ (1/4) ≤ 1/16)
    (pac : CopyPAC A dec α (fun P Q => Chi P Q κ)) :
    d*(8*α+κ/2)/(8*(8*α)^2) ≤ m := by
  have hp : 8*α ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  let q := (8*α)^2/(8*α+κ/2)
  obtain ⟨h1,h2,h3⟩ := chi_rate (by positivity) ha' hk (rfl : q = _)
  have hq : q ∈ Set.Icc (0 : ℝ) 1 := ⟨h1.le, by linarith⟩
  have H := copies_barrier A priv dec hd hl hp ha hq small _ pac (fun R hr => by
    obtain ⟨r,h,h'⟩ := mix_chi R none hr hp hq h1 (by linarith)
    exact ⟨r,h,h'.trans h3⟩)
  unfold q at H
  rw [div_le_iff₀ (by positivity)]
  field_simp at H
  linarith

/-- Move η mass from the anchor to G while retaining q mass on F. -/
def boostedLaw (F G : Law X) (x : X) (hq : 0 ≤ q) (he : 0 ≤ η) (h : q+η ≤ 1) : Law X where
  w y := q*F.w y + η*G.w y + (1-(q+η))*ind (y=x)
  pos y := add_nonneg (add_nonneg (mul_nonneg hq (F.pos _)) (mul_nonneg he (G.pos _)))
    (mul_nonneg (sub_nonneg.mpr h) (by unfold ind; split <;> simp))
  total := by simp [sum_add_distrib,← mul_sum,F.total,G.total,ind]

theorem boosted_avg (F G : Law X) (x : X) (hq : 0 ≤ q) (he : 0 ≤ η) (h : q+η ≤ 1)
    (f : X → ℝ) : avg (boostedLaw F G x hq he h) f =
      q*avg F f + η*avg G f + (1-(q+η))*f x := by
  simp [avg,boostedLaw,add_mul,sum_add_distrib,mul_sum,mul_assoc,ind,ite_mul]

omit [Nonempty I] in
theorem copies_tv_lower (A : CopyAlg d l m n I)
    (priv : ∀ u, ProbApproxDP (fun z => (A u z).toMeasure) HammingAdj ε δ)
    (dec : I → Copies d l → Bool) (hd : 0 < d) (hl : 0 < l)
    (ha : 8*α ≤ 1) (he : 0 ≤ η) (he' : η < 2*α)
    (small : tailCost n l ε δ (α/(4*α-η)) ≤ 1/16)
    (pac : CopyPAC A dec α (fun P Q => TV P Q η)) :
    d/(32*(2*α-η)) ≤ m := by
  let q := 4*(2*α-η)
  have hq : q ∈ Set.Icc (0 : ℝ) 1 := ⟨by unfold q; linarith, by unfold q; linarith⟩
  have H : q+η ≤ 1 := by unfold q; linarith
  let z : Fin d := ⟨0,hd⟩
  let P (s : Fin d → Path l) :=
    boostedLaw (forest hd hl s) (pathLaw hl (branch z (s z))) none hq.1 he H
  have shift (s) : TV (P s) (mix (forest hd hl s) none _ hq) η := by
    intro E
    unfold P
    rw [boosted_avg,mix_avg,abs_le]
    have K := risk_bounds (pathLaw hl (branch z (s z))) E
    unfold risk at K
    have B := mul_le_mul_of_nonneg_left K.2 he
    have C := mul_nonneg he K.1
    by_cases b : E none <;> simp only [yes,no,b,not_false_eq_true] <;> constructor <;> linarith
  have hD : 0 < 4*α-η := by linarith
  have hα : 0 < α := by linarith
  rw [div_le_iff₀ (by linarith)]
  suffices (d:ℝ)/8 ≤ m*q by unfold q at this; linarith
  refine product_barrier A priv dec hd hl hq P (fun s => pac s _ _ (shift s))
    (by positivity) (by rw [← mul_div_assoc,div_lt_iff₀ hD]; linarith) small ?_
  intro s i L B
  unfold P at L
  rw [risk,boosted_avg,forest_avg,branch_error] at L
  simp_rw [branch_error] at L
  have N : 0 ≤ (1-(q+η))*ind (dec i none ≠ cuts s none) :=
    mul_nonneg (sub_nonneg.mpr H) (by unfold ind; split <;> simp)
  have K := (le_add_of_nonneg_right N).trans L
  have R := mul_le_mul_of_nonneg_left B.le he
  have V : 0 < q := by unfold q; linarith
  apply le_of_mul_le_mul_left _ (div_pos V (by positivity : 0 < (d:ℝ)))
  rw [← mul_assoc,div_mul_cancel₀ _ (by positivity : (d:ℝ) ≠ 0),div_mul_eq_mul_div,mul_div_assoc]
  have e : q*(α/(4*α-η)/2) + η*(α/(4*α-η)) = α := by unfold q; field_simp; ring
  unfold z at K
  linarith

omit [Nonempty I] in
theorem copies_breakdown (A : CopyAlg d l m n I)
    (priv : ∀ u, ProbApproxDP (fun z => (A u z).toMeasure) HammingAdj ε δ)
    (dec : I → Copies d l → Bool) (hd : 0 < d) (hl : 0 < l)
    (hp : η ∈ Set.Icc (0 : ℝ) 1) (ha : 0 ≤ α) (he : 2*α < η)
    (small : exp (n*ε)*(2 * exp (-(l*(1/2-α/η)^2/4))) + slack n ε δ ≤ 7/16) :
    ¬ CopyPAC A dec α (fun P Q => TV P Q η) := by
  intro pac
  let j : Fin d := ⟨0,hd⟩
  have hq : (0 : ℝ) ∈ Set.Icc 0 1 := by simp
  have H := tree_lower A priv dec none (fun t => cuts (fun _ => t)) (branch j)
    (branch_predictable _) (fun _ => rfl) (fun s i => split_realized s i) hl hp hq ha he
  have L := (mono (iid fair l) (fun s => pac (fun _ => s) _ _
    (show TV (mix (pathLaw hl (branch j s)) none _ hp) (mix (pathLaw hl (branch j s)) none _ hq) η from
      by simpa using mix_tv (pathLaw hl (branch j s)) none hp hq hp.1))).trans H
  rw [const] at L
  norm_num at L
  linarith

end ProductLower


section ChainBrackets
variable {l k : ℕ} {T : Type} [Fintype T] [LinearOrder T] [Nonempty T]

def gap (A : T → X → Prop) (a b : T) (x : X) := A b x ∧ ¬ A a x

omit [Fintype T] [Nonempty T] in
theorem gap_mass (A : T → X → Prop) (h : ∀ a b, a ≤ b → ∀ x, A a x → A b x)
    (Q : Law X) {a b : T} (hab : a ≤ b) :
    risk Q (gap A a b) + risk Q (A a) = risk Q (A b) := by
  unfold risk
  rw [← add]
  congr 1
  funext x
  specialize h a b hab x
  unfold gap ind
  split_ifs <;> first | norm_num1; done | grind

/- For each bucket take the last cut of mass at most (i+1)τ and the first
above (i+2)τ. The gap between these fixed cuts lies in every offending
interval whose lower endpoint has mass in bucket i. -/
omit [Nonempty T] in
theorem chain_net (A : T → X → Prop) (h : ∀ a b, a ≤ b → ∀ x, A a x → A b x)
    (Q : Law X) (ht : 0 < τ) (ht' : τ ≤ 1) (hk : 1 < k*τ) :
    risk (iid Q l) (fun u => ∃ a b, a ≤ b ∧ 2*τ < risk Q (gap A a b) ∧
      ∀ j, ¬gap A a b (u j)) ≤ k*(1-τ)^l := by
  let E (i : Fin k) (u : Fin l → X) := ∃ a b, risk Q (A a) ≤ (i.val+1:ℝ)*τ ∧
    (i.val+2:ℝ)*τ < risk Q (A b) ∧ ∀ j, ¬gap A a b (u j)
  refine le_trans ?_ ((union_bound (iid Q l) E).trans ?_)
  · apply mono
    intro u
    by_cases H : ∃ a b, a ≤ b ∧ 2*τ < risk Q (gap A a b) ∧ ∀ j, ¬gap A a b (u j)
    · rw [yes H]
      obtain ⟨a,b,hab,hw,hm⟩ := H
      let v := risk Q (A a)/τ
      have ha := risk_bounds Q (A a)
      have V : v < k := (div_lt_iff₀ ht).mpr (ha.2.trans_lt hk)
      have W := (le_div_iff₀ ht).mp (Nat.floor_le (show 0 ≤ v from div_nonneg ha.1 ht.le))
      have U := (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one v)
      rw [yes (show ∃ i, E i u from ⟨⟨⌊v⌋₊,Nat.floor_lt (div_nonneg ha.1 ht.le) |>.mpr V⟩,
        a,b,U.le,by dsimp only; linarith [gap_mass A h Q hab],hm⟩)]
    rw [no H]
    unfold ind; split <;> simp
  refine (sum_le_sum (s := univ) (g := fun _ => (1-τ)^l) ?_).trans_eq (by simp)
  intro i _
  by_cases e : ∃ u, E i u
  · obtain ⟨u,a,b,ha,hb,_⟩ := e
    let L := univ.filter (fun t => risk Q (A t) ≤ (i.val+1:ℝ)*τ)
    let U := univ.filter (fun t => (i.val+2:ℝ)*τ < risk Q (A t))
    have hl : L.Nonempty := ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
    have hu : U.Nonempty := ⟨b,mem_filter.mpr ⟨mem_univ _,hb⟩⟩
    let x := L.max' hl
    let y := U.min' hu
    have hx := (mem_filter.mp (L.max'_mem hl)).2
    have hy := (mem_filter.mp (U.min'_mem hu)).2
    have xy : x ≤ y := by
      by_contra! e
      have M := gap_mass A h Q e.le
      unfold x y at M
      linarith [(risk_bounds Q (gap A (U.min' hu) (L.max' hl))).1]
    have w : τ ≤ risk Q (gap A x y) := by
      have M := gap_mass A h Q xy
      unfold x y at *
      linarith
    refine le_trans ?_ ((miss (m := l) Q (gap A x y)).le.trans
      (pow_le_pow_left₀ (sub_nonneg.mpr (risk_bounds _ _).2) (sub_le_sub_left w _) _))
    apply mono
    intro v
    by_cases H : E i v
    · rw [yes H]
      obtain ⟨c,d,hc,hd,hm⟩ := H
      have cx : c ≤ x := L.le_max' _ (mem_filter.mpr ⟨mem_univ _,hc⟩)
      have yd : y ≤ d := U.min'_le _ (mem_filter.mpr ⟨mem_univ _,hd⟩)
      rw [yes (show ∀ j, ¬gap A x y (v j) from fun j g =>
        hm j ⟨h _ _ yd _ g.1,fun t => g.2 (h _ _ cx _ t)⟩)]
    rw [no H]; unfold ind; split <;> simp
  push Not at e
  simp [risk,e,pow_nonneg (sub_nonneg.mpr ht')]

def countCut (A : T → X → Prop) (u : Fin l → X) (a : T) : Fin (l+1) :=
  ⟨(univ.filter fun i => A a (u i)).card,Nat.lt_succ_of_le ((card_filter_le _ _).trans (by simp))⟩

def code (A : Fin d → T → X → Prop) (u : Fin l → X) (s : Fin d → T) :=
  fun j => countCut (A j) u (s j)

abbrev Codes (A : Fin d → T → X → Prop) (u : Fin l → X) := Set.range (code A u)

def fiberCut (A : Fin d → T → X → Prop) (u : Fin l → X) (c : Codes A u) (j : Fin d) :=
  univ.filter fun a => countCut (A j) u a = c.val j

omit [Nonempty T] [Fintype X] [LinearOrder T] in
theorem fiber_nonempty (A : Fin d → T → X → Prop) (u : Fin l → X) (c : Codes A u) (j : Fin d) :
    (fiberCut A u c j).Nonempty :=
  ⟨c.property.choose j,mem_filter.mpr ⟨mem_univ _,congrFun c.property.choose_spec j⟩⟩

def ambiguous (A : Fin d → T → X → Prop) (u : Fin l → X) (c : Codes A u) (j : Fin d) :=
  gap (A j) ((fiberCut A u c j).min' (fiber_nonempty _ _ _ _))
    ((fiberCut A u c j).max' (fiber_nonempty _ _ _ _))

def model (A : Fin d → T → X → Prop) (f : X → Path d → Bool) (s : Fin d → T) (x : X) :=
  f x (fun j => decide (A j (s j) x))

/-- Evaluate a representative where all coordinate predicates are fixed.
On the remaining points the two endpoints give opposite predictions. -/
def envelope (A : Fin d → T → X → Prop) (f : X → Path d → Bool)
    (u : Fin l → X) (c : Codes A u) (b : Bool) (x : X) :=
  if ∃ j, ambiguous A u c j x then b else model A f c.property.choose x

def OrderedCuts (A : Fin d → T → X → Prop) :=
  ∀ j a b, a ≤ b → ∀ x, A j a x → A j b x

omit [Nonempty T] [Fintype X] in
theorem envelopes_cover (A : Fin d → T → X → Prop) (h : OrderedCuts A)
    (f : X → Path d → Bool) (u : Fin l → X) (s : Fin d → T) (x : X) :
    let c : Codes A u := ⟨_,s,rfl⟩
    envelope A f u c false x = envelope A f u c true x →
      model A f s x = envelope A f u c false x := by
  intro c e
  by_cases H : ∃ j, ambiguous A u c j x
  · simp [envelope,H] at e
  simp only [envelope,H,↓reduceIte,model]
  congr 1
  funext j
  let L := fiberCut A u c j
  have hn := fiber_nonempty A u c j
  have M (a) (ha : a ∈ L) : A j a x ↔ A j (L.min' hn) x := by
    refine ⟨fun g => by_contra fun ng => H ⟨j,h j _ _ (L.le_max' _ ha) x g,ng⟩,
      h j _ _ (L.min'_le _ ha) x⟩
  rw [M _ (show s j ∈ L from mem_filter.mpr ⟨mem_univ _,rfl⟩),
    M _ (show c.property.choose j ∈ L from mem_filter.mpr ⟨mem_univ _,congrFun c.property.choose_spec j⟩)]

omit [Nonempty T] in
theorem envelopes_width (A : Fin d → T → X → Prop) (h : OrderedCuts A)
    (f : X → Path d → Bool) (Q : Law X) (ht : 0 < τ) (ht' : τ ≤ 1) (hk : 1 < k*τ) :
    risk (iid Q l) (fun u => ∃ c : Codes A u, d*(2*τ) <
      risk Q (fun x => envelope A f u c false x ≠ envelope A f u c true x)) ≤
      d*(k*(1-τ)^l) := by
  let E j (u : Fin l → X) := ∃ a b, a ≤ b ∧ 2*τ < risk Q (gap (A j) a b) ∧
      ∀ i, ¬gap (A j) a b (u i)
  refine le_trans ?_ ((union_bound (iid Q l) E).trans ((sum_le_sum (s := univ)
    fun j _ => chain_net (l := l) (A j) (h j) Q ht ht' hk).trans_eq (by simp)))
  apply mono
  intro u
  by_cases H : ∃ j, E j u
  · rw [yes H]; unfold ind; split <;> simp
  rw [no H]
  suffices ∀ c : Codes A u,
      risk Q (fun x => envelope A f u c false x ≠ envelope A f u c true x) ≤ d*(2*τ) by
    rw [no (not_exists.mpr fun c => not_lt.mpr (this c))]
  intro c
  refine le_trans ?_ ((union_bound Q (ambiguous A u c)).trans ?_)
  · apply mono
    intro x
    by_cases b : ∃ j, ambiguous A u c j x <;> simp [envelope,b]
  refine (sum_le_sum (s := univ) (g := fun _ => 2*τ) ?_).trans_eq (by simp)
  intro j _
  let L := fiberCut A u c j
  have hn := fiber_nonempty A u c j
  let a := L.min' hn
  let b := L.max' hn
  have hab : a ≤ b := L.min'_le _ (L.max'_mem hn)
  have hc : countCut (A j) u a = countCut (A j) u b :=
    (mem_filter.mp (L.min'_mem hn)).2.trans (mem_filter.mp (L.max'_mem hn)).2.symm
  have eq : (univ.filter fun i => A j a (u i)) = (univ.filter fun i => A j b (u i)) :=
    eq_of_subset_of_card_le (fun i hi => mem_filter.mpr ⟨mem_univ _,h j _ _ hab _ (mem_filter.mp hi).2⟩) (congrArg Fin.val hc).ge
  by_contra! e
  apply H
  refine ⟨j,a,b,hab,e,fun i g => g.2 ?_⟩
  have hi : i ∈ univ.filter (fun k => A j b (u k)) := mem_filter.mpr ⟨mem_univ i,g.1⟩
  rw [← eq] at hi
  exact (mem_filter.mp hi).2

section Fast
variable {g t v a : ℝ}

omit [MeasurableSpace I] [DiscreteMeasurableSpace I] in
theorem local_em (P : Law X) (L : I → X → Prop) (k : I) (bad : I → Prop)
    (ht : 0 ≤ t) (ht' : t ≤ 1/4) (he : t ≤ ε/2) (hg : 0 ≤ g)
    (hk : 8*t*risk P (L k) ≤ g) (sep : ∀ i, bad i → risk P (L k) + g ≤ risk P (L i)) :
    failure P L n ε bad ≤ Fintype.card I * exp (-(n*(t*g/2))) := by
  apply em_pac P L k _ ht (by linarith) he
  intro i hi
  have B : t^2-t ≤ 0 := by nlinarith
  linarith [mul_le_mul_of_nonpos_left (sep i hi) B,
    mul_le_mul_of_nonneg_left hk ht,
    mul_le_mul_of_nonneg_right (show t^2 ≤ t/4 by nlinarith) hg]

omit [MeasurableSpace I] [DiscreteMeasurableSpace I] in
theorem fast_stages (D : Law (X × Bool)) (B : I → Bool → X → Bool)
    (c : X → Bool) (k : I) (hc : ∀ x, B k false x = B k true x → c x = B k false x)
    (hw : ∀ i, risk (marginal D) (fun x => B i false x ≠ B i true x) ≤ a)
    (hg : 0 ≤ g) (margin : 2*g + a/2 ≤ α)
    (ht : 0 ≤ t) (ht' : t ≤ 1/4) (he : t ≤ ε/2)
    (hv : 0 ≤ v) (hv' : v ≤ 1/4) (hev : v ≤ ε/2)
    (first : 8*t*risk D (err c) ≤ g) (second : 4*v*a ≤ g) :
    twoFailure D B ε n m (risk D (err c) + α) ≤
      Fintype.card I * exp (-(n*(t*g/2))) + 2 * exp (-(m*(v*g/2))) := by
  let bad i := risk D (err c) + g < risk D (outside B i)
  have hk : risk D (outside B k) ≤ risk D (err c) := by
    apply mono
    intro z
    by_cases h : B k false z.1 = B k true z.1
    · simp [outside, err, h, hc _ h]
    · simp [outside, h, ind]
      split <;> simp
  have H := local_em (n := n) D (outside B) k bad ht ht' he hg
    ((mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ 8*t)).trans first)
    (fun i hi => (add_le_add_left hk g).trans (le_of_lt hi))
  refine le_trans ?_ (add_le_add_left H _)
  unfold twoFailure failure
  rw [← const (iid D n) (2 * exp _), ← add]
  apply mono
  intro s
  simp only [twoStage, joint_risk]
  have hl (u : Fin m → X × Bool) : leftBlock m (Fin.append s u) = s :=
    funext (Fin.append_left s u)
  have hr (u : Fin m → X × Bool) : rightBlock n (Fin.append s u) = u :=
    funext (Fin.append_right s u)
  simp only [hl, hr]
  conv_rhs => lhs; rw [risk]
  rw [exchange, ← const (law (chooseEM (outside B) ε s)) (2 * exp _), ← add]
  apply mono
  intro i
  by_cases hi : bad i
  · rw [yes hi]
    apply bound
    intro u
    exact (risk_bounds _ _).2.trans (le_add_of_nonneg_right (by positivity))
  rw [no hi, zero_add]
  obtain ⟨b,hb⟩ := best_bit D B i (Q := marginal D) (η := 0)
    (by intro E; simp) (hw i)
  have A := local_em (n := m) D (inside B i) b
    (fun j => risk D (err c) + α < risk D (err (B i j))) hv hv' hev hg
    (by linarith [mul_le_mul_of_nonneg_left hb hv])
  rw [Fintype.card_bool, Nat.cast_ofNat] at A
  apply A
  intro j hj
  rw [endpoint_error] at hj
  unfold bad at hi
  linarith

end Fast

variable {g t v a : ℝ}

omit [Fintype X] in
theorem ordered_private [DecidableEq X] (A : Fin d → T → X → Prop)
    (f : X → Path d → Bool) (u : Fin l → X) (he : 0 ≤ ε) :
    ProbPureDP (fun z => (twoStage (envelope A f u) ε n m z).toMeasure) HammingAdj ε ∧
    ProbPureDP (fun z : Fin n → X × Bool => (chooseEM (fun c : Codes A u =>
      err (model A f c.property.choose)) ε z).toMeasure) HammingAdj ε :=
  ⟨twoStage_private _ he,privateEM _ he⟩

omit [Fintype X] [LinearOrder T] [Nonempty T] in
theorem code_size (A : Fin d → T → X → Prop) (u : Fin l → X) :
    (Fintype.card (Codes A u) : ℝ) ≤ ((l:ℝ)+1)^d := by
  have H := Fintype.card_le_of_injective (Subtype.val : Codes A u → Fin d → Fin (l+1))
    Subtype.val_injective
  simp only [Fintype.card_fun,Fintype.card_fin] at H
  exact_mod_cast H

theorem ordered_stages (A : Fin d → T → X → Prop) (h : OrderedCuts A)
    (f : X → Path d → Bool) (s : Fin d → T) (D : Law (X × Bool))
    (htau : 0 < τ) (hu : τ ≤ 1) (hk : 1 < k*τ)
    (hs : Transfer (marginal D) Q (d*(2*τ)) a)
    (hg : 0 ≤ g) (margin : 2*g + a/2 ≤ α)
    (ht : 0 ≤ t) (ht' : t ≤ 1/4) (he : t ≤ ε/2)
    (hv : 0 ≤ v) (hv' : v ≤ 1/4) (hev : v ≤ ε/2)
    (first : 8*t*risk D (err (model A f s)) ≤ g) (second : 4*v*a ≤ g) :
    avg (iid Q l) (fun u => twoFailure D (envelope A f u) ε n m
        (risk D (err (model A f s)) + α)) ≤
      d*(k*(1-τ)^l) + (((l:ℝ)+1)^d * exp (-(n*(t*g/2))) + 2 * exp (-(m*(v*g/2)))) := by
  refine le_trans ?_ (add_le_add_left (envelopes_width (l := l) A h f Q htau hu hk) _)
  conv_rhs => lhs; rw [risk]
  rw [← const (iid Q l) (_ * exp _ + 2 * exp _), ← add]
  apply mono
  intro u
  by_cases H : ∃ c : Codes A u, d*(2*τ) <
      risk Q (fun x => envelope A f u c false x ≠ envelope A f u c true x)
  · rw [yes H]
    apply bound
    intro w
    apply bound
    intro y
    exact (risk_bounds _ _).2.trans (le_add_of_nonneg_right (by positivity))
  rw [no H,zero_add]
  push Not at H
  exact (fast_stages D (envelope A f u) (model A f s) ⟨_,s,rfl⟩
    (envelopes_cover A h f u s) (fun i => hs _ (H i)) hg margin ht ht' he hv hv' hev first second).trans
    (add_le_add_left (mul_le_mul_of_nonneg_right (code_size A u) (exp_pos _).le) _)

theorem ordered_cover (A : Fin d → T → X → Prop) (h : OrderedCuts A)
    (f : X → Path d → Bool) (s : Fin d → T) (D : Law (X × Bool))
    (htau : 0 < τ) (hu : τ ≤ 1) (hk : 1 < k*τ)
    (hs : Transfer (marginal D) Q (d*(2*τ)) a)
    (hg : 0 ≤ g) (margin : g + a ≤ α)
    (ht : 0 ≤ t) (ht' : t ≤ 1/4) (he : t ≤ ε/2)
    (first : 8*t*(risk D (err (model A f s)) + a) ≤ g) :
    avg (iid Q l) (fun u => failure D (fun c : Codes A u => err (model A f c.property.choose))
      n ε (fun c => risk D (err (model A f s)) + α < risk D (err (model A f c.property.choose)))) ≤
      d*(k*(1-τ)^l) + ((l:ℝ)+1)^d * exp (-(n*(t*g/2))) := by
  refine le_trans ?_ (add_le_add_left (envelopes_width (l := l) A h f Q htau hu hk) _)
  conv_rhs => lhs; rw [risk]
  rw [← const (iid Q l) (_ * exp _), ← add]
  apply mono
  intro u
  by_cases H : ∃ c : Codes A u, d*(2*τ) <
      risk Q (fun x => envelope A f u c false x ≠ envelope A f u c true x)
  · rw [yes H]
    apply bound
    intro w
    exact (risk_bounds _ _).2.trans (le_add_of_nonneg_right (by positivity))
  rw [no H,zero_add]
  push Not at H
  let c : Codes A u := ⟨_,s,rfl⟩
  have K : risk D (err (model A f c.property.choose)) ≤ risk D (err (model A f s)) + a := by
    refine (compare_error _ _ _).trans (add_le_add_right (le_trans ?_ (hs _ (H c))) _)
    apply mono
    intro x
    by_cases b : envelope A f u c false x = envelope A f u c true x
    · have e := envelopes_cover A h f u s x b
      change model A f s x = envelope A f u c false x at e
      by_cases g : ∃ j, ambiguous A u c j x
      · simp [envelope,g] at b
      simp [envelope,g] at e
      simp [e,b]
    rw [yes b]; unfold ind; split <;> simp
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (code_size A u) (exp_pos _).le)
  apply local_em _ _ c _ ht ht' he hg ((mul_le_mul_of_nonneg_left K (by positivity)).trans first)
  intro i hi
  linarith

end ChainBrackets


section PrivateMW
variable {T : ℕ} {t a r g K : ℝ}

/-- Each slot encodes a query and a sign, or a zero update after stopping. -/
abbrev Script (I : Type) (T : ℕ) := Fin T → Option (I × Bool)

def direction (E : I → X → Prop) (u : Fin m → X) (b : Option (I × Bool)) (j : Fin m) :=
  match b with
  | none => (0 : ℝ)
  | some (i,true) => ind (E i (u j))
  | some (i,false) => -ind (E i (u j))

def iterateMW (E : I → X → Prop) (hm : 0 < m) (u : Fin m → X)
    (t : ℝ) (b : ℕ → Option (I × Bool)) : ℕ → Law (Fin m) :=
  Nat.rec (uniform hm) (fun k W => update W (direction E u (b k)) t)

def synth (E : I → X → Prop) (hm : 0 < m) (u : Fin m → X)
    (t : ℝ) (b : Script I T) :=
  iterateMW E hm u t (fun i => if h : i < T then b ⟨i,h⟩ else none) T

def ans (E : I → X → Prop) (u : Fin m → X) (W : Law (Fin m)) (i : I) :=
  risk W (fun j => E i (u j))

omit [Fintype I] [MeasurableSpace I] [DiscreteMeasurableSpace I] [Nonempty I] [Fintype X] in
theorem script_exists (E : I → X → Prop) (hm : 0 < m) (u : Fin m → X)
    (R : Law (Fin m)) (ht : 0 < t) (ht' : t ≤ 1) (hT : 0 < T)
    (budget : entropy R (uniform hm) ≤ T*t^2) :
    ∃ b : Script I T, ∀ i, |ans E u R i - ans E u (synth E hm u t b) i| ≤ 2*t := by
  have H (W : Law (Fin m)) : ∃ b : Option (I × Bool),
      avg R (direction E u b) - avg W (direction E u b) ≤ 2*t →
      ∀ i, |ans E u R i - ans E u W i| ≤ 2*t := by
    by_cases h : ∀ i, |ans E u R i - ans E u W i| ≤ 2*t
    · exact ⟨none, fun _ => h⟩
    push Not at h
    obtain ⟨i,hi⟩ := h
    rcases lt_abs.mp hi with h|h
    · exact ⟨some (i,true),fun g => False.elim (h.not_ge g)⟩
    refine ⟨some (i,false),fun g => False.elim (h.not_ge ?_)⟩
    simp [direction,avg,ans,risk,sum_neg_distrib] at g ⊢
    linarith
  choose b hb using H
  let W : ℕ → Law (Fin m) := Nat.rec (uniform hm)
    (fun _ V => update V (direction E u (b V)) t)
  have pos (i : ℕ) (j) : 0 < (W i).w j := by
    induction i with
    | zero => exact div_pos one_pos (by positivity : 0 < (m:ℝ))
    | succ k ih => exact div_pos (mul_pos ih (exp_pos _)) (normalizer_pos _ _ _)
  have bd (i : ℕ) (j) : |direction E u (b (W i)) j| ≤ 1 := by
    cases b (W i) with
    | none => simp [direction]
    | some z => rcases z with ⟨i,_|_⟩ <;> simp [direction,ind] <;> split <;> simp
  obtain ⟨k,hk,h⟩ := mw_termination R W _ pos bd ht ht' hT budget (fun _ _ => rfl)
  let c : Script I T := fun i => if i.val < k then b (W i.val) else none
  let B (i : ℕ) := if h : i < T then c ⟨i,h⟩ else none
  have eq (i : ℕ) (hi : i ≤ T) : iterateMW E hm u t B i = W (min i k) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      change update (iterateMW E hm u t B i) (direction E u (B i)) t = _
      rw [ih (by omega)]
      by_cases e : i < k
      · rw [min_eq_left e.le,min_eq_left e,show B i = b (W i) by simp [B,c,e,e.trans hk]]
      rw [min_eq_right (by omega : k ≤ i),min_eq_right (by omega : k ≤ i+1),
        show B i = none by simp [B,c,e,show i < T by omega]]
      have z : normalizer (W k) (direction E u none) t = 1 := by simp [normalizer,direction]
      have ext (V U : Law (Fin m)) (e : V.w = U.w) : V = U := by cases V; cases U; congr
      apply ext
      funext j
      simp [update,z,direction]
  refine ⟨c,?_⟩
  have e : synth E hm u t c = W k := (eq T le_rfl).trans (by rw [min_eq_right hk.le])
  rw [e]
  exact hb _ h

def deviation (E : I → X → Prop) (u : Fin m → X) (s : Fin n → X) (W : Law (Fin m)) :=
  univ.sup' univ_nonempty fun i => |ans E u W i - empirical s (E i)|

def utility (E : I → X → Prop) (hm : 0 < m) (u : Fin m → X)
    (t : ℝ) (s : Fin n → X) (b : Script I T) :=
  -(n:ℝ)*deviation E u s (synth E hm u t b)

/-- Release the whole script. The score is minus n times the maximum
absolute empirical discrepancy of its decoded synthetic law. -/
def pmw (E : I → X → Prop) (hm : 0 < m) (u : Fin m → X)
    (T : ℕ) (t ε : ℝ) (s : Fin n → X) : PMF (Script I T) :=
  expMechPMF (utility E hm u t) 1 ε s

omit [Fintype X] [MeasurableSpace I] [DiscreteMeasurableSpace I] in
theorem dev_change [DecidableEq X] (E : I → X → Prop) (u : Fin m → X)
    (s v : Fin n → X) (W : Law (Fin m)) (_hn : 0 < n) (h : HammingAdj s v) :
    deviation E u s W ≤ deviation E u v W + 1/n := by
  apply sup'_le
  intro i _
  refine (abs_sub_le _ (empirical v (E i)) _).trans (add_le_add
    (le_sup' (f := fun i => |ans E u W i - empirical v (E i)|) (mem_univ i)) ?_)
  rw [empirical,empirical,← sub_div,abs_div,show |(n:ℝ)| = n by simp]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j, (if s j ≠ v j then (1 : ℝ) else 0) := by
      apply sum_le_sum
      intro j _
      by_cases e : s j = v j
      · simp [e]
      · unfold ind; split_ifs <;> norm_num
    _ ≤ 1 := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast h

local instance scriptSpace : MeasurableSpace (Script I T) := ⊤
local instance scriptSingleton : MeasurableSingletonClass (Script I T) := ⟨fun _ => trivial⟩

omit [Fintype X] [MeasurableSpace I] [DiscreteMeasurableSpace I] in
theorem pmw_private [DecidableEq X] (E : I → X → Prop) (hm : 0 < m) (u : Fin m → X)
    (T : ℕ) (t : ℝ) (hn : 0 < n) (he : 0 ≤ ε) (hd : 0 ≤ δ) :
    ProbApproxDP (fun s : Fin n → X => (pmw E hm u T t ε s).toMeasure) HammingAdj ε δ := by
  apply ProbPureDP.toProbApproxDP _ hd
  refine ⟨fun _ => by infer_instance,he,expMechPMF_pureDP (u := utility E hm u t)
    zero_lt_one he ?_⟩
  intro s v h b
  have h' : HammingAdj v s := by simpa [HammingAdj,HammingDist,hammingDist,ne_comm] using h
  have H := dev_change E u s v (synth E hm u t b) hn h
  have G := dev_change E u v s (synth E hm u t b) hn h'
  field_simp at H G
  unfold utility
  rw [abs_le]
  constructor <;> linarith

omit [Fintype X] [MeasurableSpace I] [DiscreteMeasurableSpace I] in
theorem pmw_selection (E : I → X → Prop) (hm : 0 < m) (u : Fin m → X) (s : Fin n → X)
    (b : Script I T) (he : 0 ≤ ε)
    (H : deviation E u s (synth E hm u t b) ≤ a) :
    risk (law (pmw E hm u T t ε s)) (fun c => a+g < deviation E u s (synth E hm u t c)) ≤
      ((2*(Fintype.card I:ℝ)+1)^T)*exp (-(n*ε*g/2)) := by
  let L := utility E hm u t (T := T) (n := n)
  let r := ε/(2*1)
  have hc : (Fintype.card (Script I T) : ℝ) = (2*(Fintype.card I:ℝ)+1)^T := by
    simp [Script,mul_comm]
  rw [← hc,← card_univ,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro c _
  dsimp only
  by_cases e : a+g < deviation E u s (synth E hm u t c)
  · rw [yes e,mul_one]
    change ((expMechPMF L 1 ε s) c).toReal ≤ _
    rw [expMechPMF, boltzmannPMF_apply, ENNReal.toReal_ofReal
      (div_nonneg (exp_pos _).le (expPartition_pos _ _ _).le)]
    calc
      _ ≤ exp (r * L s c) / exp (r * L s b) :=
        div_le_div_of_nonneg_left (exp_pos _).le (exp_pos _)
          (single_le_sum (f := fun z => exp (r * L s z))
            (fun _ _ => (exp_pos _).le) (mem_univ b))
      _ ≤ _ := by
        rw [← exp_sub, exp_le_exp]
        unfold L r utility
        linarith [mul_le_mul_of_nonneg_left (show deviation E u s (synth E hm u t b) + g ≤
          deviation E u s (synth E hm u t c) by linarith) (by positivity : 0 ≤ n*ε)]
  rw [no e,mul_zero]
  exact (exp_pos _).le

omit [MeasurableSpace I] [DiscreteMeasurableSpace I] [Nonempty I] in
theorem query_markov (P : Law X) (E : I → X → Prop) (hn : 0 < n) (hr : 0 < r) (hr' : r ≤ 2) :
    risk (iid P n) (fun s => ∃ i, r ≤ |empirical s (E i) - risk P (E i)|) ≤
      Fintype.card I * (2*exp (-(n*r^2/4))) := by
  let f (s : Fin n → X) i := ind (r ≤ |empirical s (E i) - risk P (E i)|)
  have N s i (_ : i ∈ univ) : 0 ≤ f s i := by unfold f ind; split <;> simp
  have H := markov (iid P n) (fun s => ∑ i, f s i) (fun s => sum_nonneg (N s)) one_pos
  rw [div_one,swap] at H
  refine le_trans ?_ (H.trans ((sum_le_sum (s := univ) (fun i _ =>
    concentration P (E i) hn hr hr')).trans_eq (by simp)))
  apply mono
  intro s
  unfold f
  by_cases e : ∃ i, r ≤ |empirical s (E i) - risk P (E i)|
  · rw [yes e]
    obtain ⟨i,hi⟩ := e
    have Hs : 1 ≤ ∑ j, f s j := (yes hi).symm.trans_le (single_le_sum (N s) (mem_univ i))
    exact (yes Hs).symm.le
  rw [no e]; unfold ind; split <;> simp

def releaseFailure (P Q : Law X) (E : I → X → Prop) (hm : 0 < m)
    (n T : ℕ) (t ε α : ℝ) :=
  avg (iid Q m) fun u => avg (iid P n) fun s => risk (law (pmw E hm u T t ε s)) fun b =>
    ∃ i, α < |ans E u (synth E hm u t b) i - risk P (E i)| ∨
      α < |ans E u (synth E hm u t b) i - empirical s (E i)|

omit [MeasurableSpace I] [DiscreteMeasurableSpace I] in
theorem private_synthetic [DecidableEq X] (P Q : Law X) (E : I → X → Prop)
    (hm : 0 < m) (hn : 0 < n) (hT : 0 < T)
    (he : 0 ≤ ε) (hd : 0 ≤ δ) (ht : 0 < t) (ht' : t ≤ 1) (hr : 0 < r) (hr' : r ≤ 2)
    (budget : K ≤ T*t^2) (margin : 2*t+a+2*r+g ≤ α) :
    (∀ u, ProbApproxDP (fun s : Fin n → X => (pmw E hm u T t ε s).toMeasure) HammingAdj ε δ) ∧
    releaseFailure P Q E hm n T t ε α ≤
      risk (iid Q m) (fun u => ¬Reference P E hm a K u) +
        (Fintype.card I * (2*exp (-(n*r^2/4))) +
          ((2*(Fintype.card I:ℝ)+1)^T)*exp (-(n*ε*g/2))) := by
  refine ⟨fun u => pmw_private E hm u T t hn he hd,?_⟩
  let Z := ((2*(Fintype.card I:ℝ)+1)^T)*exp (-(n*ε*g/2))
  have hz : 0 ≤ Z := by unfold Z; positivity
  conv_rhs => lhs; rw [risk]
  rw [← const (iid Q m) (_ + Z),← add]
  apply mono
  intro u
  by_cases hu : ¬Reference P E hm a K u
  · rw [yes hu]
    apply bound
    intro s
    exact (risk_bounds _ _).2.trans (le_add_of_nonneg_right (by positivity))
  rw [no hu,zero_add]
  obtain ⟨R,hR,ref⟩ := not_not.mp hu
  obtain ⟨b,hb⟩ := script_exists E hm u R ht ht' hT (hR.trans budget)
  refine le_trans ?_ (add_le_add_left (query_markov P E hn hr hr') Z)
  conv_rhs => lhs; rw [risk]
  rw [← const (iid P n) Z,← add]
  apply mono
  intro s
  by_cases hs : ∃ i, r ≤ |empirical s (E i) - risk P (E i)|
  · rw [yes hs]
    exact (risk_bounds _ _).2.trans (le_add_of_nonneg_right hz)
  rw [no hs,zero_add]
  push Not at hs
  have B : deviation E u s (synth E hm u t b) ≤ 2*t+a+r := by
    apply sup'_le
    intro i _
    have H := abs_le.mp (hb i)
    have G : |ans E u R i - risk P (E i)| ≤ a := ref i
    rw [abs_le] at G ⊢
    constructor <;> linarith [abs_lt.mp (hs i)]
  refine le_trans ?_ (pmw_selection (g := g) E hm u s b he B)
  apply mono
  intro c
  by_cases e : 2*t+a+r+g < deviation E u s (synth E hm u t c)
  · rw [yes e]; unfold ind; split <;> simp
  rw [no e]
  apply le_of_eq
  apply no
  rintro ⟨i,hi⟩
  have V : |ans E u (synth E hm u t c) i - empirical s (E i)| ≤ 2*t+a+r+g :=
    (le_sup' (f := fun i => |ans E u (synth E hm u t c) i - empirical s (E i)|)
      (mem_univ i)).trans (le_of_not_gt e)
  rcases hi with h|h
  · exact h.not_ge ((abs_sub_le _ (empirical s (E i)) _).trans (by linarith [hs i]))
  · linarith

omit [MeasurableSpace I] [DiscreteMeasurableSpace I] in
theorem ratio_pmw [DecidableEq X] (E : I → X → Prop)
    (hs : Ratio P Q M) (h : 1 ≤ M)
    (hm : 0 < m) (hn : 0 < n) (hT : 0 < T)
    (he : 0 ≤ ε) (hd : 0 ≤ δ) (ht : 0 < t) (ht' : t ≤ 1) (hr : 0 < r) (hr' : r ≤ 2)
    (ha : 0 < α) (ha' : α ≤ 1)
    (budget : log (2*M) ≤ T*t^2) (margin : 2*t+α/8+2*r+g ≤ α) :
    (∀ u, ProbApproxDP (fun s : Fin n → X => (pmw E hm u T t ε s).toMeasure) HammingAdj ε δ) ∧
    releaseFailure P Q E hm n T t ε α ≤
      (Fintype.card I + 1) * (2 * exp (-(m*(α/48)^2/(4*M)))) +
        (Fintype.card I * (2*exp (-(n*r^2/4))) +
          ((2*(Fintype.card I:ℝ)+1)^T)*exp (-(n*ε*g/2))) := by
  obtain ⟨p,L⟩ := private_synthetic P Q E hm hn hT he hd ht ht' hr hr' budget margin
  exact ⟨p,L.trans (add_le_add_left (ratio_reference hs h E hm ha ha') _)⟩

omit [MeasurableSpace I] [DiscreteMeasurableSpace I] in
theorem chi_pmw [DecidableEq X] (E : I → X → Prop)
    (hs : Chi P Q κ) (h : 0 ≤ κ)
    (hm : 0 < m) (hn : 0 < n) (hT : 0 < T)
    (he : 0 ≤ ε) (hd : 0 ≤ δ) (ht : 0 < t) (ht' : t ≤ 1) (hr : 0 < r) (hr' : r ≤ 2)
    (ha : 0 < α) (ha' : α ≤ 1)
    (budget : log (96*(1+κ)/α) ≤ T*t^2) (margin : 2*t+α/8+2*r+g ≤ α) :
    (∀ u, ProbApproxDP (fun s : Fin n → X => (pmw E hm u T t ε s).toMeasure) HammingAdj ε δ) ∧
    releaseFailure P Q E hm n T t ε α ≤
      (Fintype.card I + 1) * (2 * exp (-(m*(α/48)^2/(4*(1+κ))))) +
        (Fintype.card I * (2*exp (-(n*r^2/4))) +
          ((2*(Fintype.card I:ℝ)+1)^T)*exp (-(n*ε*g/2))) := by
  obtain ⟨p,L⟩ := private_synthetic P Q E hm hn hT he hd ht ht' hr hr' budget margin
  exact ⟨p,L.trans (add_le_add_left (chi_reference hs h E hm ha ha') _)⟩

def cells (i x : Bool) := x = i

theorem pmw_witness (b : Bool) (hT : 1024 ≤ T) (hN : 512*T ≤ n) (hm : 0 < m) (hu : 4194304 ≤ m) (hn : 262144 ≤ n) :
    (∀ u, ProbApproxDP (fun s : Fin n → Bool => (pmw cells hm u T (1/16) 1 s).toMeasure)
      HammingAdj 1 0) ∧
    releaseFailure (atom b) fair cells hm n T (1/16) 1 (1/4) ≤ 1/16 ∧
    (1/4 : ℝ) < |risk fair (cells true) - risk (atom b) (cells true)| := by
  have H : Ratio (atom b) fair 2 := by intro x; cases b <;> cases x <;> norm_num [atom,fair,coin,ind]
  have hR : (1024:ℝ) ≤ T := by exact_mod_cast hT
  have hS : 512*(T:ℝ) ≤ n := by exact_mod_cast hN
  have B : log (2*2) ≤ (T:ℝ)*(1/16)^2 := by
    refine (log_le_sub_one_of_pos (by norm_num)).trans ?_
    norm_num; linarith only [hR]
  obtain ⟨p,L⟩ := ratio_pmw (n := n) (α := 1/4) (ε := 1) (δ := 0) (T := T)
    (t := 1/16) (g := 1/32) (r := 1/32) cells H (by norm_num) hm (by omega)
    (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) B (by norm_num)
  refine ⟨p,L.trans ?_,by cases b <;> norm_num [risk,avg,fair,coin,atom,cells,ind]⟩
  clear L p B H
  have U : (4194304:ℝ) ≤ m := by exact_mod_cast hu
  have N : (262144:ℝ) ≤ n := by exact_mod_cast hn
  have X := exp_eight (show 8 ≤ (m:ℝ)*(1/4/48)^2/(4*2) by norm_num; linarith only [U])
  have Y := exp_eight (show 8 ≤ (n:ℝ)*(1/32)^2/4 by norm_num; linarith only [N])
  have Z : (2*(Fintype.card Bool:ℝ)+1)^T * exp (-(n*1*(1/32)/2)) ≤ 1/256 := by
    have H5 : 2*(Fintype.card Bool:ℝ)+1 ≤ exp 4 := by
      rw [Fintype.card_bool,Nat.cast_ofNat]; linarith [Real.add_one_le_exp 4]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) H5 T) (exp_pos _).le).trans ?_
    rw [← exp_natCast_mul,← exp_add]
    apply le_trans _ (exp_eight (le_refl 8))
    rw [exp_le_exp]
    linarith only [hS,hR]
  rw [Fintype.card_bool,Nat.cast_ofNat] at Z ⊢
  linarith only [X,Y,Z]

end PrivateMW


section Geometry
variable {l N : ℕ}

def copyCuts (d l : ℕ) (j : Fin d) (a : Lex (Path l)) (x : Copies d l) :=
  ∃ v, x = some (j,v) ∧ toLex v ≤ a

def readCopy : Copies d l → Path d → Bool
  | none, _ => false
  | some (j,_), b => b j

theorem ordered_copies : OrderedCuts (copyCuts d l) := by
  rintro j a b h x ⟨v,e,hv⟩
  exact ⟨v,e,hv.trans h⟩

theorem copies_model (s : Fin d → Path l) :
    model (copyCuts d l) readCopy (fun j => toLex (s j)) = cuts s := by
  funext x
  cases x with
  | none => rfl
  | some z =>
    rcases z with ⟨j,v⟩
    have H : toLex v ≤ toLex (s j) ↔
        ∀ k, (∀ i, i < k → v i = s j i) → v k = true → s j k = true := by
      rw [← not_lt]
      change (¬∃ k, (∀ i, i < k → s j i = v i) ∧ s j k < v k) ↔ _
      constructor
      · intro h k e g
        by_contra b
        exact h ⟨k,fun i hi => (e i hi).symm,by rw [g, Bool.eq_false_iff.mpr b]; decide⟩
      rintro h ⟨k,e,g⟩
      have K := h k (fun i hi => (e i hi).symm)
      have G : s j k = false ∧ v k = true := by
        revert g; clear K; generalize s j k = a; generalize v k = b; cases a <;> cases b <;> decide
      exact Bool.false_ne_true (G.1.symm.trans (K G.2))
    simp [model,copyCuts,readCopy,cuts,threshold,H]

def boxCuts (d N : ℕ) (j : Fin (d+d)) (a : Fin N) (x : Fin d → Fin N) :=
  Fin.addCases (motive := fun _ => Prop) (fun i => x i ≤ a) (fun i => a.rev ≤ x i) j

theorem ordered_boxes : OrderedCuts (boxCuts d N) := by
  intro j a b h x
  induction j using Fin.addCases with
  | left i => simpa only [boxCuts,Fin.addCases_right,Fin.addCases_left,Fin.append_right,Fin.append_left,Fin.rev_rev] using (fun e : x i ≤ a => e.trans h)
  | right i => simpa only [boxCuts,Fin.addCases_right,Fin.addCases_left,Fin.append_right,Fin.append_left,Fin.rev_rev] using (fun e : a.rev ≤ x i => (Fin.rev_le_rev.mpr h).trans e)

theorem box_model (lo hi : Fin d → Fin N) (x : Fin d → Fin N) :
    model (boxCuts d N) (fun _ b => decide (∀ i, b i = true))
      (Fin.append hi (fun j => (lo j).rev)) x = true ↔ ∀ i, lo i ≤ x i ∧ x i ≤ hi i := by
  simp only [model,decide_eq_true_eq]
  constructor
  · intro H j
    exact ⟨by simpa only [boxCuts,Fin.addCases_right,Fin.addCases_left,Fin.append_right,Fin.append_left,Fin.rev_rev] using H (Fin.natAdd d j),
      by simpa only [boxCuts,Fin.addCases_right,Fin.addCases_left,Fin.append_right,Fin.append_left,Fin.rev_rev] using H (Fin.castAdd d j)⟩
  intro H j
  induction j using Fin.addCases with
  | left i => simpa only [boxCuts,Fin.addCases_right,Fin.addCases_left,Fin.append_right,Fin.append_left,Fin.rev_rev] using (H i).2
  | right i => simpa only [boxCuts,Fin.addCases_right,Fin.addCases_left,Fin.append_right,Fin.append_left,Fin.rev_rev] using (H i).1

theorem copies_vc_upper {k : ℕ} (x : Fin k → Copies d l)
    (sh : ∀ b : Path k, ∃ s, ∀ i, cuts s (x i) = b i) : k ≤ d := by
  obtain ⟨s,h⟩ := sh (fun _ => true)
  have ex (i) : ∃ z, x i = some z := by
    cases e : x i with
    | none => simpa [e,cuts] using h i
    | some z => exact ⟨_,rfl⟩
  choose z hz using ex
  have sep (i j) (ne : i ≠ j) (eq : (z i).1 = (z j).1) :
      toLex (z i).2 < toLex (z j).2 := by
    obtain ⟨u,hu⟩ := sh (fun a => decide (a=i))
    have L := hu i
    have R := hu j
    rw [← copies_model,hz] at L R
    simp [model,readCopy,copyCuts,ne.symm] at L R
    obtain ⟨v,hv,hl⟩ := L
    rw [show v = (z i).2 from (congrArg Prod.snd hv).symm,eq] at hl
    exact lt_of_le_of_lt hl (R _ rfl)
  have inj : Function.Injective (fun i => (z i).1) := by
    intro i j e
    by_contra hn
    exact (sep i j hn e).not_ge (sep j i (Ne.symm hn) e.symm).le
  simpa using Fintype.card_le_of_injective _ inj

theorem two_copy_upper {u : ℕ} (hu : 8192 ≤ u) (hu' : u ≤ 16384) (s : Fin 2 → Path l) (P Q : Law (Copies 2 l))
    (h : TV P Q (3/16)) (hn : 65536 ≤ n) (hm : 524288 ≤ m) :
    (∀ u : Fin u → Copies 2 l, ProbPureDP (fun z =>
      (twoStage (envelope (copyCuts 2 l) readCopy u) 1 n m z).toMeasure) HammingAdj 1) ∧
    avg (iid Q u) (fun u => twoFailure (labeled P (cuts s))
      (envelope (copyCuts 2 l) readCopy u) 1 n m (1/8)) ≤ 1/16 := by
  refine ⟨fun u => (ordered_private _ _ u zero_le_one).1,?_⟩
  have hs : Transfer (marginal (labeled P (cuts s))) Q ((2:ℕ)*(2*(1/256:ℝ)))
      ((2:ℕ)*(2*(1/256:ℝ))+3/16) := by rw [marginal_labeled]; exact tv_modulus h
  have H := ordered_stages (l := u) (n := n) (m := m) (k := 512) (t := 1/4) (v := 1/128)
    (g := 1/128) (α := 1/8) (ε := 1) _ ordered_copies readCopy (fun j => toLex (s j))
    _ (by norm_num) (by norm_num) (by norm_num) hs (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [copies_model,realizable]; norm_num) (by norm_num)
  rw [copies_model,realizable,zero_add] at H
  refine H.trans ?_
  clear H hs
  have N : (65536:ℝ) ≤ n := by exact_mod_cast hn
  have M : (524288:ℝ) ≤ m := by exact_mod_cast hm
  have V : (8192:ℝ) ≤ u := by exact_mod_cast hu
  have W : (u:ℝ) ≤ 16384 := by exact_mod_cast hu'
  have B : (1-1/256:ℝ)^u ≤ (1/256:ℝ)^4 := by
    refine (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1-1/256)
      (show (1-1/256:ℝ) ≤ exp (-(1/256)) by linarith [Real.add_one_le_exp (-(1/256))]) u).trans ?_
    refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le (exp_eight (le_refl 8)) 4)
    rw [← exp_natCast_mul,← exp_natCast_mul,exp_le_exp]
    norm_num; linarith only [V]
  have C : exp (-(n*(1/4*(1/128)/2))) ≤ (1/256:ℝ)^8 := by
    refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le (exp_eight (le_refl 8)) 8)
    rw [← exp_natCast_mul,exp_le_exp]; norm_num; linarith
  have D := exp_eight (show 8 ≤ (m:ℝ)*(1/128*(1/128)/2) by linarith)
  refine le_trans (b := (2:ℝ)*(512*(1/256)^4) +
    ((16384+1)^2*(1/256)^8+2*(1/256))) ?_ (by norm_num)
  simp only [Nat.cast_ofNat]
  gcongr

omit [Nonempty I] in
theorem two_copy_lower (A : CopyAlg 2 l m n I)
    (priv : ∀ u, ProbPureDP (fun z => (A u z).toMeasure) HammingAdj 1)
    (dec : I → Copies 2 l → Bool) (hl : 64*(n+8) ≤ l) :
    ¬ CopyPAC A dec (1/8) (fun P Q => TV P Q (1/2)) := by
  apply copies_breakdown A (δ := 0) (fun u => (priv u).toProbApproxDP le_rfl) dec
    (by omega) (by omega) (by constructor <;> norm_num) (by norm_num) (by norm_num)
  have hD : 64*((n : ℝ)+8) ≤ l := by exact_mod_cast hl
  rw [slack, mul_zero, add_zero, mul_left_comm, ← exp_add]
  have h := exp_eight (show 8 ≤ (l : ℝ)*(1/2-1/8/(1/2))^2/4 - n by linarith)
  rw [neg_sub] at h
  rw [mul_one, ← sub_eq_add_neg]
  linarith

end Geometry

section PrivateLower

omit [Fintype X] [Nonempty I] in
theorem distance_event [DecidableEq X]
    (A : (Fin n → X) → PMF I)
    (hp : ProbApproxDP (fun s => (A s).toMeasure) HammingAdj ε δ)
    (s t : Fin n → X) (E : I → Prop) :
    risk (law (A s)) E ≤ exp ((HammingDist s t:ℝ)*ε)*risk (law (A t)) E + slack n ε δ := by
  have hn : HammingDist s t ≤ n := by
    unfold HammingDist hammingDist
    exact (card_filter_le _ _).trans (by simp)
  have H := hp.2.2.2.group_privacy_hamming hp.2.2.1 (HammingDist s t) s t le_rfl
    {i | E i} MeasurableSet.of_discrete
  have hδ := hp.2.2.1
  have hsl : 0 ≤ slack (HammingDist s t) ε δ := by unfold slack; positivity
  have K := ENNReal.toReal_mono (by finiteness) H
  unfold slack at hsl
  dsimp only at K
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (exp_pos _).le, ENNReal.toReal_ofReal hsl, event_real, event_real] at K
  refine K.trans (add_le_add_right (mul_le_mul_of_nonneg_right ?_ hδ) _)
  exact sum_le_sum_of_subset_of_nonneg (range_mono hn) (fun _ _ _ => (exp_pos _).le)

theorem atom_iid (x : X) (f : (Fin m → X) → ℝ) :
    avg (iid (atom x) m) f = f (fun _ => x) := by
  unfold avg
  rw [sum_eq_single (fun _ => x)]
  · simp [iid,atom]
  · intro s _ h
    obtain ⟨j,hj⟩ := Function.ne_iff.mp h
    have H : (iid (atom x) m).w s = 0 := prod_eq_zero (s := univ) (mem_univ j)
      (by simp [atom,hj])
    rw [H,zero_mul]
  · simp

omit [Nonempty I] in
theorem private_anchor [DecidableEq X]
    (A : (Fin m → X × Bool) → (Fin n → X × Bool) → PMF I)
    (priv : ∀ u, ProbApproxDP (fun s => (A u s).toMeasure) HammingAdj ε δ)
    (decode : I → X → Bool) (x₀ : X) (C : X → Bool) (hc : C x₀ = false)
    (R : Law X) (hp : p ∈ Set.Icc (0 : ℝ) 1) (E : I → Prop)
    (hE : ∀ i, risk (mix R x₀ p hp) (fun x => decode i x ≠ C x) ≤ α → E i) :
    accuracy A decode C (mix R x₀ p hp) (atom x₀) α ≤
      exp (n*(p*(exp ε-1))) * risk (law (A (fun _ => (x₀,false))
        (fun _ => (x₀,false)))) E + slack n ε δ := by
  let u : Fin m → X × Bool := fun _ => (x₀,false)
  let v : Fin n → X × Bool := fun _ => (x₀,false)
  let a := risk (law (A u v)) E
  let P := mix R x₀ p hp
  let f (x : X) := exp (if x ≠ x₀ then ε else 0)
  have he := (priv u).2.1
  have B : avg P f ≤ exp (p*(exp ε-1)) := by
    have H : avg R f ≤ exp ε := bound R fun x => by
      unfold f; split <;> exact exp_le_exp.mpr (by linarith)
    unfold P
    rw [mix_avg,show f x₀ = 1 by simp [f]]
    linarith [mul_le_mul_of_nonneg_left H hp.1,Real.add_one_le_exp (p*(exp ε-1))]
  have U : avg (iid P n) (fun s => a*(∏ j, f (s j)) + slack n ε δ) ≤
      exp (n*(p*(exp ε-1))) * a + slack n ε δ := by
    rw [add,const,scale,tensor,exp_natCast_mul,mul_comm a]
    exact add_le_add_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (nonneg _ fun _ => (exp_pos _).le) B n) (risk_bounds _ _).1) _
  unfold accuracy
  rw [atom_iid]
  simp only [hc]
  refine le_trans ?_ U
  apply mono
  intro s
  let z (j) := (s j,C (s j))
  have D : exp ((HammingDist z v:ℝ)*ε) = ∏ j, f (s j) := by
    unfold f
    rw [← exp_sum,← sum_filter,sum_const,nsmul_eq_mul]
    simp [HammingDist,hammingDist,z,v,show ∀ x, (x = x₀ ∧ C x = false) ↔ x = x₀ from
      fun x => ⟨And.left,fun h => ⟨h,h.symm ▸ hc⟩⟩]
  have K := distance_event _ (priv u) z v E
  rw [D,mul_comm] at K
  refine le_trans ?_ K
  apply mono
  intro i
  specialize hE i
  unfold ind
  split_ifs <;> first | norm_num1; done | grind

omit [Nonempty I] in
theorem off_support_private [DecidableEq X]
    (A : (Fin m → X × Bool) → (Fin n → X × Bool) → PMF I)
    (priv : ∀ u, ProbApproxDP (fun s => (A u s).toMeasure) HammingAdj ε δ)
    (decode : I → X → Bool) (x₀ : X) (v : Fin d → X)
    (C : Path d → X → Bool) (hc : ∀ s, C s x₀ = false) (sh : ∀ s i, C s (v i) = s i)
    (hd : 0 < d) (hp : η ∈ Set.Icc (0 : ℝ) 1) (ha : 0 ≤ α) (he : 2*α < η)
    (pac : ∀ s P Q, TV P Q η → 15/16 ≤ accuracy A decode (C s) P Q α) :
    15/16 ≤ exp (n*(η*(exp ε-1))) * (2*exp (-(d*(1/2-α/η)^2/4))) + slack n ε δ := by
  let E s i := pathError η (fun _ => v) (decode i) s ≤ α
  let L := law (A (fun _ => (x₀,false)) (fun _ => (x₀,false)))
  have H : avg (iid fair d) (fun s => risk L (E s)) ≤ 2*exp (-(d*(1/2-α/η)^2/4)) := by
    unfold risk
    rw [exchange]
    exact bound L fun i => hidden_tail (node := fun _ => v) (by intro _ _ _ _; rfl)
      (decode i) hd ha he
  refine le_trans ?_ (add_le_add_left
    (mul_le_mul_of_nonneg_left H (exp_pos (n*(η*(exp ε-1)))).le) _)
  rw [← scale,← const (iid fair d) (slack n ε δ),← add,← const (iid fair d) (15/16)]
  apply mono
  intro s
  have hq : (0 : ℝ) ∈ Set.Icc 0 1 := by simp
  have hs : TV (mix (pathLaw hd v) x₀ η hp) (atom x₀) η := by
    simpa [mix,atom] using mix_tv (pathLaw hd v) x₀ hp hq hp.1
  refine (pac s _ _ hs).trans (private_anchor A priv decode _ _ (hc s) _ hp (E s) ?_)
  intro i hi
  rw [risk,mix_avg,path_avg] at hi
  refine le_trans ?_ hi
  refine le_trans ?_ (le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr hp.2) (by unfold ind; split <;> simp)))
  simp [pathError,empirical,mistakes,sh]

omit [Nonempty I] in
theorem vc_private_lower [DecidableEq X] {J : Type} (C : J → X → Bool)
    (v : Fin (d+1) → X) (sh : ∀ s : Path (d+1), ∃ j, ∀ i, C j (v i) = s i)
    (A : (Fin m → X × Bool) → (Fin n → X × Bool) → PMF I)
    (priv : ∀ u, ProbApproxDP (fun s => (A u s).toMeasure) HammingAdj ε δ)
    (decode : I → X → Bool)
    (hd : 0 < d) (hp : η ∈ Set.Icc (0 : ℝ) 1) (ha : 0 ≤ α) (he : 2*α < η)
    (pac : ∀ j P Q, TV P Q η → 15/16 ≤ accuracy A decode (C j) P Q α) :
    15/16 ≤ exp (n*(η*(exp ε-1))) * (2*exp (-(d*(1/2-α/η)^2/4))) + slack n ε δ := by
  choose j hj using sh
  exact off_support_private A priv decode (v 0) (fun i : Fin d => v i.succ)
    (fun s => C (j (Fin.cons false s))) (fun s => by simp [hj]) (fun s i => by simp [hj])
    hd hp ha he (fun s => pac _)

omit [Nonempty I] in
theorem two_point_lower [DecidableEq X] {J : Type} (C : J → X → Bool)
    (x y : X) (sh : ∀ b : Bool, ∃ j, C j x = false ∧ C j y = b)
    (A : (Fin m → X × Bool) → (Fin n → X × Bool) → PMF I)
    (priv : ∀ u, ProbApproxDP (fun s => (A u s).toMeasure) HammingAdj ε δ)
    (decode : I → X → Bool) (hp : η ∈ Set.Icc (0 : ℝ) 1) (he : α < η)
    (pac : ∀ j P Q, TV P Q η → 15/16 ≤ accuracy A decode (C j) P Q α) :
    15/16 ≤ exp (n*(η*(exp ε-1)))/2 + slack n ε δ := by
  let L := law (A (fun _ => (x,false)) (fun _ => (x,false)))
  let E (b : Bool) (i : I) := decode i y = b
  have B : risk L (E true) + risk L (E false) = 1 := by
    unfold risk
    rw [← add]
    refine Eq.trans ?_ (const L 1)
    congr 1
    funext i
    cases t : decode i y <;> simp [E,t]
  have low : ∃ b, risk L (E b) ≤ 1/2 := by
    by_cases h : risk L (E true) ≤ 1/2
    · exact ⟨_,h⟩
    exact ⟨false,by linarith⟩
  obtain ⟨b,hb⟩ := low
  obtain ⟨j,hx,hy⟩ := sh b
  have hq : (0 : ℝ) ∈ Set.Icc 0 1 := by simp
  have hs : TV (mix (atom y) x η hp) (atom x) η := by
    simpa [mix,atom] using mix_tv (atom y) x hp hq hp.1
  have K : ∀ i, risk (mix (atom y) x η hp) (fun z => decode i z ≠ C j z) ≤ α → E b i := by
    intro i hi
    by_contra e
    unfold E at e
    rw [risk,mix_avg] at hi
    have H : avg (atom y) (fun z => ind (decode i z ≠ C j z)) = 1 := by
      unfold avg
      rw [sum_eq_single y]
      · simp [atom,hy,e]
      · intro w _ hw; simp [atom,hw]
      · simp
    rw [H] at hi
    linarith [mul_nonneg (sub_nonneg.mpr hp.2)
      (show 0 ≤ ind (decode i x ≠ C j x) by unfold ind; split <;> simp)]
  have U := (pac j _ _ hs).trans (private_anchor A priv decode _ _ hx _ hp (E b) K)
  rw [div_eq_mul_one_div (exp _)]
  exact U.trans (add_le_add_left (mul_le_mul_of_nonneg_left hb (exp_pos _).le) _)

/- Unlabeled public rows may be arbitrarily numerous. Use a single hard
marginal for all targets, so that the public expectation commutes with the
uniform choice of labels. Equal marginals belong to all three shift families. -/
def unlabeledAccuracy (A : (Fin m → X) → (Fin n → X × Bool) → PMF I)
    (dec : I → X → Bool) (c : X → Bool) (P Q : Law X) (α : ℝ) :=
  avg (iid Q m) fun u => avg (iid P n) fun s =>
    risk (law (A u (fun i => (s i,c (s i))))) (fun i => risk P (fun x => dec i x ≠ c x) ≤ α)

theorem no_shift (P : Law X) (hm : 1 ≤ M) (hk : 0 ≤ κ) (he : 0 ≤ η) :
    Ratio P P M ∧ Chi P P κ ∧ TV P P η := by
  refine ⟨fun x => le_mul_of_one_le_left (P.pos x) hm,⟨fun _ => 1,by simp,?_⟩,?_⟩
  · simpa using hk
  · intro E; simpa using he

omit [Nonempty I] in
theorem unlabeled_vc_lower [DecidableEq X] {J : Type} (C : J → X → Bool)
    (v : Fin (d+1) → X) (sh : ∀ s : Path (d+1), ∃ j, ∀ i, C j (v i) = s i)
    (A : (Fin m → X) → (Fin n → X × Bool) → PMF I)
    (priv : ∀ u, ProbApproxDP (fun s => (A u s).toMeasure) HammingAdj ε δ)
    (dec : I → X → Bool) (hd : 0 < d) (ha : 0 < α) (ha' : 4*α ≤ 1)
    (pac : ∀ j P, 15/16 ≤ unlabeledAccuracy A dec (C j) P P α) :
    15/16 ≤ exp (n*(4*α*(exp ε-1))) * (2*exp (-(d*(1/2-α/(4*α))^2/4))) +
      slack n ε δ := by
  choose j hj using sh
  let c (s : Path d) := C (j (Fin.cons false s))
  let x := v 0
  let w (i : Fin d) := v i.succ
  have hc (s) : c s x = false := by simp [c,x,hj]
  have hw (s i) : c s (w i) = s i := by simp [c,w,hj]
  have hp : 4*α ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith,ha'⟩
  let P := mix (pathLaw hd w) x _ hp
  let E s i := pathError (4*α) (fun _ => w) (dec i) s ≤ α
  have L : 15/16 ≤ avg (iid fair d) (fun s => unlabeledAccuracy A dec (c s) P P α) :=
    (const _ _).symm.trans_le (mono _ fun s => pac (j (Fin.cons false s)) P)
  refine L.trans ?_
  unfold unlabeledAccuracy
  rw [exchange]
  apply bound
  intro u
  let R := law (A u (fun _ => (x,false)))
  have H : avg (iid fair d) (fun s => risk R (E s)) ≤ 2*exp (-(d*(1/2-α/(4*α))^2/4)) := by
    unfold risk
    rw [exchange]
    exact bound R fun i => hidden_tail (node := fun _ => w) (by intro _ _ _ _; rfl)
      (dec i) hd ha.le (by linarith)
  refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_left H
    (exp_pos (n*(4*α*(exp ε-1)))).le) _)
  rw [← scale,← const (iid fair d) (slack n ε δ),← add]
  apply mono
  intro s
  have K : ∀ i, risk P (fun y => dec i y ≠ c s y) ≤ α → E s i := by
    intro i hi
    rw [risk,show P = mix (pathLaw hd w) x _ hp from rfl,mix_avg,path_avg] at hi
    refine le_trans ?_ hi
    refine le_trans ?_ (le_add_of_nonneg_right
      (mul_nonneg (sub_nonneg.mpr hp.2) (by unfold ind; split <;> simp)))
    simp [pathError,empirical,mistakes,hw]
  have B := private_anchor (m := 0) (fun _ => A u) (fun _ => priv u) dec x (c s) (hc s)
    (pathLaw hd w) hp (E s) K
  rw [accuracy,atom_iid] at B
  exact B

omit [Nonempty I] in
theorem pure_depth_breakdown (hd : 0 < d) (hp : η ∈ Set.Icc (0 : ℝ) 1)
    (ha : 0 ≤ α) (he : 2*α < η) (n : ℕ) (ε : ℝ) :
    ∃ L : ℕ, ∀ l ≥ L, ∀ m : ℕ, ∀ A : CopyAlg d l m n I,
      (∀ u, ProbPureDP (fun z => (A u z).toMeasure) HammingAdj ε) →
      ∀ dec, ¬CopyPAC A dec α (fun P Q => TV P Q η) := by
  have r : 0 < 1/2-α/η := sub_pos.mpr ((div_lt_iff₀ (by linarith : 0 < η)).mpr (by linarith))
  obtain ⟨L,hL⟩ := exists_nat_gt ((n*ε+8)*4/(1/2-α/η)^2)
  refine ⟨L+1,fun l hl m A priv dec => ?_⟩
  apply copies_breakdown A (δ := 0) (fun u => (priv u).toProbApproxDP le_rfl) dec
    hd (by omega) hp ha he
  have hD : (L:ℝ) ≤ l := by exact_mod_cast (show L ≤ l by omega)
  have D := (div_lt_iff₀ (by positivity : 0 < (1/2-α/η)^2)).mp (hL.trans_le hD)
  rw [slack,mul_zero,add_zero,mul_left_comm,← exp_add]
  have h := exp_eight (show 8 ≤ (l:ℝ)*(1/2-α/η)^2/4-n*ε by linarith)
  rw [neg_sub] at h
  rw [← sub_eq_add_neg]
  linarith

end PrivateLower

section Unified
variable {l k : ℕ} {g t v β : ℝ} {T : Type} [Fintype T] [Nonempty T] [LinearOrder T]

def ShiftBudget (P Q : Law X) (w a : ℝ) :=
  (∃ M, Ratio P Q M ∧ 1 ≤ M ∧ M*w ≤ a) ∨
  (∃ κ, Chi P Q κ ∧ 0 ≤ κ ∧ w + √(κ*w) ≤ a) ∨
  (∃ η, TV P Q η ∧ w + η ≤ a)

theorem shift_budget {w a : ℝ} (H : ShiftBudget P Q w a) : Transfer P Q w a := by
  intro E h
  rcases H with ⟨M,hM,hm,hw⟩|⟨κ,hK,hk,hw⟩|⟨η,hE,hw⟩
  · exact (ratio_modulus hM (by linarith) E h).trans hw
  · exact (chi_modulus hK hk E h).trans hw
  · exact (tv_modulus hE E h).trans hw

theorem log_tail {b r : ℝ} (hb : 0 < b) (hβ : 0 < β) (h : log (3*b/β) ≤ r) :
    b*exp (-r) ≤ β/3 := by
  have H := (exp_le_exp.mpr h)
  rw [exp_log (by positivity),div_le_iff₀ hβ] at H
  rw [exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem unified_shift_pac [DecidableEq X] (A : Fin d → T → X → Prop) (h : OrderedCuts A)
    (f : X → Path d → Bool) (s : Fin d → T) (D : Law (X × Bool))
    (hd : 0 < d) (htau : 0 < τ) (hu : τ ≤ 1) (hk : 1 < k*τ) (hβ : 0 < β)
    (hs : ShiftBudget (marginal D) Q (d*(2*τ)) (2*α-4*g))
    (hg : 0 < g) (ht : 0 < t) (ht' : t ≤ 1/4) (he : t ≤ ε/2)
    (hv : 0 < v) (hv' : v ≤ 1/4) (hev : v ≤ ε/2)
    (first : 8*t*risk D (err (model A f s)) ≤ g) (second : 4*v*(2*α-4*g) ≤ g)
    (pub : log (3*((d:ℝ)*k)/β) ≤ l*τ)
    (priv₁ : log (3*(((l:ℝ)+1)^d)/β) ≤ n*(t*g/2))
    (priv₂ : log (3*2/β) ≤ m*(v*g/2)) :
    (∀ u : Fin l → X, ProbPureDP (fun z =>
      (twoStage (envelope A f u) ε n m z).toMeasure) HammingAdj ε) ∧
    avg (iid Q l) (fun u => twoFailure D (envelope A f u) ε n m
        (risk D (err (model A f s)) + α)) ≤ β := by
  refine ⟨fun u => twoStage_private _ (by linarith),?_⟩
  refine (ordered_stages A h f s D htau hu hk (shift_budget hs) hg.le
    (by linarith) ht.le ht' he hv.le hv' hev first second).trans ?_
  have K : 0 < k := by by_contra! e; norm_num [Nat.eq_zero_of_le_zero e] at hk
  have H : (1-τ)^l ≤ exp (-(l*τ)) := by
    rw [← mul_neg,exp_natCast_mul]
    exact pow_le_pow_left₀ (sub_nonneg.mpr hu) (by linarith [Real.add_one_le_exp (-τ)]) _
  rw [← mul_assoc]
  have B := (mul_le_mul_of_nonneg_left H (by positivity : 0 ≤ (d:ℝ)*k)).trans
    (log_tail (by positivity) hβ pub)
  linarith only [B,log_tail (by positivity) hβ priv₁, log_tail (by norm_num) hβ priv₂]

omit [Nonempty I] in
theorem two_copy_public_only_fails (hl : 0 < l) (A : CopyAlg 2 l m n I)
    (priv : ∀ u, ProbPureDP (fun z => (A u z).toMeasure) HammingAdj 0)
    (dec : I → Copies 2 l → Bool) :
    ¬ CopyPAC A dec (1/8) (fun P Q => TV P Q (3/16)) := by
  intro pac
  obtain ⟨x,_,_,sh⟩ := copies_shatter (d := 2) hl
  have H := two_point_lower (δ := 0) (η := 3/16) (α := 1/8) cuts none (x 0)
    (fun b => by obtain ⟨s,hs⟩ := sh (fun _ => b); exact ⟨s,rfl,hs 0⟩)
    A (fun u => (priv u).toProbApproxDP le_rfl) dec
    (by constructor <;> norm_num) (by norm_num) pac
  norm_num [slack] at H

theorem finite_bracket_pac [DecidableEq X] (D : Law (X × Bool)) (c : X → Bool)
    (B : (Fin l → X) → I → Bool → X → Bool)
    (hs : ShiftBudget (marginal D) Q τ (2*α-4*g))
    (hg : 0 < g) (ht : 0 < t) (ht' : t ≤ 1/4) (he : t ≤ ε/2)
    (hv : 0 < v) (hv' : v ≤ 1/4) (hev : v ≤ ε/2)
    (first : 8*t*risk D (err c) ≤ g) (second : 4*v*(2*α-4*g) ≤ g) :
    (∀ u, ProbPureDP (fun z => (twoStage (B u) ε n m z).toMeasure) HammingAdj ε) ∧
    avg (iid Q l) (fun u => twoFailure D (B u) ε n m (risk D (err c) + α)) ≤
      risk (iid Q l) (fun u => ¬((∃ k, ∀ x, B u k false x = B u k true x → c x = B u k false x) ∧
        ∀ i, risk Q (fun x => B u i false x ≠ B u i true x) ≤ τ)) +
        (Fintype.card I * exp (-(n*(t*g/2))) + 2 * exp (-(m*(v*g/2)))) := by
  refine ⟨fun u => twoStage_private _ (by linarith),?_⟩
  conv_rhs => lhs; rw [risk]
  rw [← const (iid Q l) (_ * exp _ + 2 * exp _), ← add]
  apply mono
  intro u
  by_cases H : (∃ k, ∀ x, B u k false x = B u k true x → c x = B u k false x) ∧
        ∀ i, risk Q (fun x => B u i false x ≠ B u i true x) ≤ τ
  · rw [no (not_not.mpr H),zero_add]
    obtain ⟨⟨k,hk⟩,hw⟩ := H
    exact fast_stages D _ _ k hk (fun i => shift_budget hs _ (hw i)) hg.le (by linarith)
      ht.le ht' he hv.le hv' hev first second
  rw [yes H]
  apply bound
  intro w
  apply bound
  intro y
  exact (risk_bounds _ _).2.trans (le_add_of_nonneg_right (by positivity))

end Unified

end DPTheory.PublicAssistedShift

#print axioms DPTheory.PublicAssistedShift.copies_shatter
#print axioms DPTheory.PublicAssistedShift.branch_predictable
#print axioms DPTheory.PublicAssistedShift.shattered_barrier
#print axioms DPTheory.PublicAssistedShift.forest_avg
#print axioms DPTheory.PublicAssistedShift.resample
#print axioms DPTheory.PublicAssistedShift.copy_signal
#print axioms DPTheory.PublicAssistedShift.forest_mass
#print axioms DPTheory.PublicAssistedShift.forest_same
#print axioms DPTheory.PublicAssistedShift.product_barrier
#print axioms DPTheory.PublicAssistedShift.branch_error
#print axioms DPTheory.PublicAssistedShift.copies_barrier
#print axioms DPTheory.PublicAssistedShift.copies_ratio_lower
#print axioms DPTheory.PublicAssistedShift.copies_chi_lower
#print axioms DPTheory.PublicAssistedShift.boosted_avg
#print axioms DPTheory.PublicAssistedShift.copies_tv_lower
#print axioms DPTheory.PublicAssistedShift.copies_breakdown
#print axioms DPTheory.PublicAssistedShift.gap_mass
#print axioms DPTheory.PublicAssistedShift.chain_net
#print axioms DPTheory.PublicAssistedShift.fiber_nonempty
#print axioms DPTheory.PublicAssistedShift.envelopes_cover
#print axioms DPTheory.PublicAssistedShift.envelopes_width
#print axioms DPTheory.PublicAssistedShift.local_em
#print axioms DPTheory.PublicAssistedShift.fast_stages
#print axioms DPTheory.PublicAssistedShift.ordered_private
#print axioms DPTheory.PublicAssistedShift.code_size
#print axioms DPTheory.PublicAssistedShift.ordered_stages
#print axioms DPTheory.PublicAssistedShift.ordered_cover
#print axioms DPTheory.PublicAssistedShift.script_exists
#print axioms DPTheory.PublicAssistedShift.dev_change
#print axioms DPTheory.PublicAssistedShift.pmw_private
#print axioms DPTheory.PublicAssistedShift.pmw_selection
#print axioms DPTheory.PublicAssistedShift.query_markov
#print axioms DPTheory.PublicAssistedShift.private_synthetic
#print axioms DPTheory.PublicAssistedShift.ratio_pmw
#print axioms DPTheory.PublicAssistedShift.chi_pmw
#print axioms DPTheory.PublicAssistedShift.pmw_witness
#print axioms DPTheory.PublicAssistedShift.ordered_copies
#print axioms DPTheory.PublicAssistedShift.copies_model
#print axioms DPTheory.PublicAssistedShift.ordered_boxes
#print axioms DPTheory.PublicAssistedShift.box_model
#print axioms DPTheory.PublicAssistedShift.copies_vc_upper
#print axioms DPTheory.PublicAssistedShift.two_copy_upper
#print axioms DPTheory.PublicAssistedShift.two_copy_lower
#print axioms DPTheory.PublicAssistedShift.distance_event
#print axioms DPTheory.PublicAssistedShift.atom_iid
#print axioms DPTheory.PublicAssistedShift.private_anchor
#print axioms DPTheory.PublicAssistedShift.off_support_private
#print axioms DPTheory.PublicAssistedShift.vc_private_lower
#print axioms DPTheory.PublicAssistedShift.two_point_lower
#print axioms DPTheory.PublicAssistedShift.no_shift
#print axioms DPTheory.PublicAssistedShift.unlabeled_vc_lower
#print axioms DPTheory.PublicAssistedShift.pure_depth_breakdown
#print axioms DPTheory.PublicAssistedShift.shift_budget
#print axioms DPTheory.PublicAssistedShift.log_tail
#print axioms DPTheory.PublicAssistedShift.unified_shift_pac
#print axioms DPTheory.PublicAssistedShift.two_copy_public_only_fails
#print axioms DPTheory.PublicAssistedShift.finite_bracket_pac

#print axioms DPTheory.PublicAssistedShift.ratio_transfer
#print axioms DPTheory.PublicAssistedShift.chi_transfer
#print axioms DPTheory.PublicAssistedShift.tv_transfer
#print axioms DPTheory.PublicAssistedShift.privateEM
#print axioms DPTheory.PublicAssistedShift.em_pac
#print axioms DPTheory.PublicAssistedShift.realizable_em
#print axioms DPTheory.PublicAssistedShift.cover_private
#print axioms DPTheory.PublicAssistedShift.cover_pac
#print axioms DPTheory.PublicAssistedShift.twoStage_private
#print axioms DPTheory.PublicAssistedShift.twoStage_pac
#print axioms DPTheory.PublicAssistedShift.brackets_private
#print axioms DPTheory.PublicAssistedShift.brackets_pac
#print axioms DPTheory.PublicAssistedShift.tree_lower
#print axioms DPTheory.PublicAssistedShift.sample_barrier
#print axioms DPTheory.PublicAssistedShift.ratio_lower
#print axioms DPTheory.PublicAssistedShift.chi_lower
#print axioms DPTheory.PublicAssistedShift.tv_lower
#print axioms DPTheory.PublicAssistedShift.breakdown
#print axioms DPTheory.PublicAssistedShift.public_private
#print axioms DPTheory.PublicAssistedShift.public_synthetic
#print axioms DPTheory.PublicAssistedShift.empirical_synthetic
#print axioms DPTheory.PublicAssistedShift.markov
#print axioms DPTheory.PublicAssistedShift.flag_markov
#print axioms DPTheory.PublicAssistedShift.truncation_bias
#print axioms DPTheory.PublicAssistedShift.reweight
#print axioms DPTheory.PublicAssistedShift.chi_reference
#print axioms DPTheory.PublicAssistedShift.ratio_reference
#print axioms DPTheory.PublicAssistedShift.mw_progress
#print axioms DPTheory.PublicAssistedShift.mw_termination
#print axioms DPTheory.PublicAssistedShift.nontrivial_thresholds
#print axioms DPTheory.PublicAssistedShift.off_support
#print axioms DPTheory.PublicAssistedShift.readLabel_exact
#print axioms DPTheory.PublicAssistedShift.upper_witness
#print axioms DPTheory.PublicAssistedShift.lower_witness
#print axioms DPTheory.PublicAssistedShift.zero_rejected
#print axioms DPTheory.PublicAssistedShift.erm_rejected
#print axioms DPTheory.PublicAssistedShift.independent_rejected
#print axioms DPTheory.PublicAssistedShift.labeled_counterexample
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
  logInfo m!"PublicAssistedShiftDP automated axiom gate PASSED: {checked} declarations axiom-checked ({unsafeExempted} compiler-generated ctorIdx._impl unsafe {unsafeNoun} and {partialExempted} compiler-generated _unsafe_rec partial {partialNoun} verified and still axiom-checked); 0 custom axioms, 0 opaque declarations, 0 user partial definitions, 0 user unsafe/extern/implemented_by; all axioms ⊆ \{propext, Classical.choice, Quot.sound}."

