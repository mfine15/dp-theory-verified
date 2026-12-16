module
public import DPTheory
public import Mathlib.Analysis.Complex.ExponentialBounds
meta import Lean.Util.CollectAxioms

/-!
# Two-party CDP, Fourier reconstruction, weak transfer and KL barriers

The Compiler namespace verifies finite mathematical steps of the quarter-power
reduction. These include the Fourier flip and energy bounds, erasure simulation,
the binary decoder, the two orientations, chosen-input masking, triple sharing
and the recursive error and privacy estimates. The proofs use explicit finite
laws and numerical hypotheses. They do not construct circuit ensembles or prove
the full computational simulation theorem.

The unrestricted implication from sub-square-root
two-party computational DP to OT remains open. This module does not establish
the paper's asymptotic two-oracle or multiscale impossibility theorems.

* Channel interface. `uniformInputs` is the input PMF. `channel` gives the
  conditional law with randomized response and a discrete Laplace count.
  `asymmetric_privacy` and `estimate_tail` verify both marginal guarantees and
  the conditional error bound for sign and bit counts. This example uses
  unbounded noise. The finite binomial and discrete Gaussian constructions,
  their accuracy, coupling and running-time analysis remain outside this file.
* Public interaction. `Tree`, `play` and `public_count` implement a public start
  event with prefix access. `Reveal.tree` restricts the allowed moves and
  `Reveal.freeze` fixes the branch-one receiver. The finite information bound
  applies to arbitrary joint row laws with full-support marginals, including
  tapes. It does not impose independence or uniformity on arbitrary tapes.
* Repeated binary posterior lemma. `chi_product`, `chi_post` and
  `repeated_posterior_KL` prove the finite contraction with coefficient
  25 N ρ² for all dominated input pairs, including degenerate priors.
  `iid_KL` is additivity for product laws. Tensorization of contraction for
  correlated alternatives, the noisy shift and slice projection lemmas
  and joint simulation kernel are still needed for the paper's main bound.
* Fictitious receiver. `posterior_mismatch` and `posterior_distance_tail`
  bound the Bayes update and the independent-coordinate distance tail.
  `tape_interval` and `threshold_interval_budget` handle threshold tape
  reconstruction with k + n² bits via balanced integer bucket sizes.
  The adaptive correlation detector, rejection simulation and transfer
  between narrow and broad experiments are not proved here.
* Forced-tree lemma. `forced_leaf` identifies the exact conditional KL.
  `forced_tree_KL` and `reveal_forced_budget` prove the expected s log 2
  bound at fixed receiver view by induction on the tree.
* Finite bit prediction. `independent_prediction`, `finite_call_barrier` and
  `reveal_information_barrier` prove success ≤ advantage + prediction +
  √(2 t I) for the same finite row law, using a public exhaustive majority
  table. `signal_mutual_information` and `posterior_call_barrier` instantiate
  this argument on the repeated binary experiment. This loss grows with
  the call count. The table need not be efficient. The polynomial-call PPT
  theorem, arbitrary-target quantization and universal OT/AWEC corollary
  do not follow from these finite results.
* Estimate-dependent feedback. `delivery_overlap` proves the pair-selection
  inequality of the delivery overlap lemma given finite weights and
  normalized delivery densities. Building those densities from multiscale
  protocols and the signed-prediction argument are still outstanding.
* `SpecAuditWitnesses` contains negative controls and two eight-call
  exclusions. The examples concern finite bit sources only.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
namespace DPTheory.Papers.TwoPartyKLBarriers
noncomputable section

variable {Ω : Type} [Fintype Ω]

def Law (p : Ω → ℝ) : Prop := (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

def iid (n : ℕ) (p : Ω → ℝ) (x : Fin n → Ω) : ℝ := ∏ i, p (x i)

theorem sum_iid (n : ℕ) (p : Ω → ℝ) :
    ∑ x, iid n p x = (∑ i, p i) ^ n := by
  simpa [iid] using (Fintype.prod_sum (κ := fun _ : Fin n => Ω) (fun _ => p)).symm

theorem Law.iidLaw {p : Ω → ℝ} (hp : Law p) (n : ℕ) : Law (iid n p) :=
  ⟨fun _ => prod_nonneg fun _ _ => hp.1 _, by rw [sum_iid, hp.2, one_pow]⟩

omit [Fintype Ω] in
theorem iid_pos {p : Ω → ℝ} (h : ∀ i, 0 < p i) (n : ℕ) (x : Fin n → Ω) :
    0 < iid n p x := prod_pos fun _ _ => h _

lemma chi_second {p q : Ω → ℝ} (hp : Law p) (hq : Law q) (h : ∀ i, 0 < q i) :
    1 + chiSqFin p q = ∑ i, p i ^ 2 / q i := by
  have he (i : Ω) : p i ^ 2 / q i = (p i - q i)^2 / q i + 2 * p i - q i := by
    field_simp [(h i).ne']
    ring
  simp_rw [he, sum_sub_distrib, sum_add_distrib, ← mul_sum, hp.2, hq.2]
  unfold chiSqFin
  ring

theorem chi_product {p q : Ω → ℝ} (hp : Law p) (hq : Law q) (h : ∀ i, 0 < q i)
    (n : ℕ) : 1 + chiSqFin (iid n p) (iid n q) = (1 + chiSqFin p q)^n := by
  rw [chi_second (hp.iidLaw n) (hq.iidLaw n) (iid_pos h n), chi_second hp hq h,
    ← sum_iid n (fun i => p i ^ 2 / q i)]
  simp [iid, prod_div_distrib, sq, prod_mul_distrib]

lemma chi_repeat {p q : Ω → ℝ} (hp : Law p) (hq : Law q) (h : ∀ i, 0 < q i)
    {r : ℝ} (hc : chiSqFin p q ≤ 25 * r^2) {n : ℕ} (hn : 25 * n * r^2 ≤ 1) :
    chiSqFin (iid n p) (iid n q) ≤ 50 * n * r^2 := by
  let x := (n : ℝ) * (25 * r^2)
  have hx : 0 ≤ x := by unfold x; positivity
  have hx' : x ≤ 1 := by unfold x; linarith
  have he := convexOn_exp.2 (Set.mem_univ (1 : ℝ)) (Set.mem_univ (0 : ℝ)) hx
    (sub_nonneg.mpr hx') (show x + (1 - x) = 1 by ring)
  simp only [smul_eq_mul, mul_one, mul_zero, add_zero, Real.exp_zero] at he
  have hpow : 1 + chiSqFin (iid n p) (iid n q) ≤ Real.exp x := by
    rw [chi_product hp hq h, show x = _ from rfl, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by linarith [chiSqFin_nonneg (p := p) hq.1])
      (by linarith [Real.add_one_le_exp (25 * r^2)]) _
  have : Real.exp x ≤ 1 + 2*x := by nlinarith [Real.exp_one_lt_d9]
  unfold x at *
  linarith

def bern (v : ℝ) (b : Bool) : ℝ := if b then v else 1-v

lemma bernLaw {v : ℝ} (h : v ∈ Set.Icc (0 : ℝ) 1) : Law (bern v) := by
  constructor
  · intro b
    cases b <;> simp [bern, h.1, h.2]
  · simp [bern]

def mix (q : ℝ) (a b : Ω → ℝ) (i : Ω) := q * a i + (1-q) * b i

lemma mixLaw {a b : Ω → ℝ} (ha : Law a) (hb : Law b) {q : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) 1) : Law (mix q a b) := by
  exact ⟨fun i => add_nonneg (mul_nonneg hq.1 (ha.1 i))
    (mul_nonneg (sub_nonneg.mpr hq.2) (hb.1 i)), by
      simp [mix, sum_add_distrib, ← mul_sum, ha.2, hb.2]⟩

omit [Fintype Ω] in
lemma mix_pos {a b : Ω → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) {q : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (i : Ω) : 0 < mix q a b i := by
  unfold mix
  rcases hq.1.eq_or_lt with h | h
  · simp [← h, hb i]
  exact add_pos_of_pos_of_nonneg (mul_pos h (ha i))
    (mul_nonneg (sub_nonneg.mpr hq.2) (hb i).le)

lemma chi_mix {a b : Ω → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (u : ℝ) :
    chiSqFin (mix u a b) (mix q a b) ≤
      (u-q)^2 * (q * chiSqFin b a + (1-q) * chiSqFin a b) := by
  unfold chiSqFin
  rw [mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
  apply sum_le_sum
  intro i _
  have h := mix_pos ha hb hq i
  have he : mix u a b i - mix q a b i = (u-q)*(a i-b i) := by unfold mix; ring
  rw [he, mul_pow, mul_div_assoc, ← neg_sub (a i) (b i), neg_sq]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hi := ha i
  have hj := hb i
  field_simp
  unfold mix
  nlinarith only [mul_nonneg (mul_nonneg hq.1 (sub_nonneg.mpr hq.2))
    (sq_nonneg ((a i-b i)^2))]

def post (v r : ℝ) := v * (1+r) / (1 + (2*v-1)*r)

lemma post_bounds {v r : ℝ} (hv : v ∈ Set.Ioo (0 : ℝ) 1) (hr : |r| ≤ 1/4) :
    (3/4 : ℝ) ≤ 1 + (2*v-1)*r ∧ ∀ i, 0 < bern (post v r) i := by
  have hh : |(2*v-1)*r| ≤ 1/4 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr
      ⟨by linarith [hv.1], by linarith [hv.2]⟩)).trans hr
  have hd : (3/4 : ℝ) ≤ 1 + (2*v-1)*r := by linarith [(abs_le.mp hh).1]
  have hd' : 0 < 1 + (2*v-1)*r := by linarith
  obtain ⟨hl,hu⟩ := abs_le.mp hr
  refine ⟨hd, ?_⟩
  intro i
  cases i <;> simp only [bern, Bool.false_eq_true, ↓reduceIte, post]
  · rw [sub_pos, div_lt_iff₀ hd']
    nlinarith [mul_pos (sub_pos.mpr hv.2) (show 0 < 1-r by linarith)]
  · exact div_pos (mul_pos hv.1 (by linarith)) hd'

set_option maxHeartbeats 1000000 in
lemma chi_post {v r : ℝ} (hv : v ∈ Set.Ioo (0 : ℝ) 1) (hr : |r| ≤ 1/4) :
    chiSqFin (bern (post v r)) (bern (post v (-r))) ≤ 25*r^2 := by
  have h := (post_bounds hv hr).1
  have h' := (post_bounds hv (r := -r) (by rwa [abs_neg])).1
  have hd : 0 < 1 + (2*v-1)*r := by linarith
  have hd' : 0 < 1 + (2*v-1)*(-r) := by linarith
  obtain ⟨hl,hu⟩ := abs_le.mp hr
  have hp : 0 < 1+r := by linarith
  have hm : 0 < 1-r := by linarith
  have hv' := hv.1
  have hw := sub_pos.mpr hv.2
  let d := 1+(2*v-1)*r
  let e := 1+(2*v-1)*(-r)
  have de : d ≠ 0 := hd.ne'
  have ee : e ≠ 0 := hd'.ne'
  have he : 1 - post v (-r) = (1-v)*(1+r)/e := by
    change 1 - v*(1 + -r)/e = _
    rw [sub_div' ee, div_left_inj₀ ee]
    unfold e
    ring
  have diff : post v r - post v (-r) = 4*r*v*(1-v)/(d*e) := by
    rw [post, post, div_sub_div _ _ de ee, div_left_inj₀ (mul_ne_zero de ee)]
    unfold d e
    ring
  have heq : chiSqFin (bern (post v r)) (bern (post v (-r))) =
      16*r^2*v*(1-v)/((1+(2*v-1)*r)^2*(1-r^2)) := by
    simp only [chiSqFin, Fintype.sum_bool, bern, Bool.false_eq_true, ↓reduceIte]
    rw [show 1-post v r-(1-post v (-r)) = -(post v r-post v (-r)) by ring,
      neg_sq, diff, he, show post v (-r) = v*(1-r)/e by rw [post, sub_eq_add_neg]; rfl,
      show 1-r^2 = (1-r)*(1+r) by ring]
    change _ = _ / (d^2 * _)
    field_simp [de, ee, hm.ne', hp.ne', hw.ne', hv'.ne']
    ring
  have hsq : 15/16 ≤ 1-r^2 := by nlinarith
  have hden : 1/2 ≤ (1+(2*v-1)*r)^2*(1-r^2) := by
    nlinarith [mul_le_mul (show (9:ℝ)/16 ≤ (1+(2*v-1)*r)^2 by nlinarith)
      hsq (by norm_num) (sq_nonneg _)]
  rw [heq, div_le_iff₀ (by linarith)]
  nlinarith only [mul_le_mul_of_nonneg_left hden (sq_nonneg r),
    mul_le_mul_of_nonneg_left (show v*(1-v) ≤ 1/4 by nlinarith [sq_nonneg (v-1/2)])
      (sq_nonneg r), sq_nonneg r]

def repeated (n : ℕ) (v r q : ℝ) :=
  mix q (iid n (bern (post v r))) (iid n (bern (post v (-r))))

theorem repeated_posterior_KL {v r q u : ℝ} {n : ℕ}
    (hv : v ∈ Set.Icc (0 : ℝ) 1) (hr : |r| ≤ 1/4)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hac : ∀ i, bern q i = 0 → bern u i = 0) (hn : 25 * n * r^2 ≤ 1) :
    klDivFin (repeated n v r u) (repeated n v r q) ≤
      25 * n * r^2 * klDivFin (bern u) (bern q) := by
  have hk := tvFin_sq_le_half_klDivFin (bernLaw hu).1 (bernLaw hu).2
    (bernLaw hq).1 (bernLaw hq).2 hac
  have ht : tvFin (bern u) (bern q) = |u-q| := by
    simp only [tvFin, Fintype.sum_bool, bern, Bool.false_eq_true, ↓reduceIte]
    rw [show 1-u-(1-q) = -(u-q) by ring, abs_neg]
    ring
  rw [ht, sq_abs] at hk
  have hc : 0 ≤ 25 * (n:ℝ) * r^2 := by positivity
  by_cases he : post v r = post v (-r)
  · have hm (x : ℝ) : repeated n v r x = iid n (bern (post v (-r))) := by
      funext i
      unfold repeated mix
      rw [he]
      ring
    rw [hm, hm]
    have hz (x : ℝ) : x * Real.log (x/x) = 0 := by
      by_cases h : x = 0
      · simp [h]
      simp [div_self h]
    unfold klDivFin at *
    simp_rw [hz, sum_const_zero]
    exact mul_nonneg hc (by linarith [sq_nonneg (u-q)])
  have hvi : v ∈ Set.Ioo (0 : ℝ) 1 := by
    obtain ⟨hl,hh⟩ := abs_le.mp hr
    rcases hv.1.eq_or_lt with h | h
    · exact (he (by simp [← h, post])).elim
    rcases hv.2.eq_or_lt with h' | h'
    · apply False.elim ∘ he
      simp [h', post, show (2:ℝ)-1=1 by norm_num, div_self (show 1+r ≠ 0 by linarith),
        div_self (show 1 + -r ≠ 0 by linarith)]
    exact ⟨h,h'⟩
  have hr' : |-r| ≤ 1/4 := by rwa [abs_neg]
  have ha := (post_bounds hvi hr).2
  have hb := (post_bounds hvi hr').2
  have la : Law (bern (post v r)) := ⟨fun i => (ha i).le, by simp [bern]⟩
  have lb : Law (bern (post v (-r))) := ⟨fun i => (hb i).le, by simp [bern]⟩
  have ca := chi_repeat la lb hb (chi_post hvi hr) hn
  have cb := chi_repeat lb la ha (by simpa using chi_post hvi hr') hn
  have lq := mixLaw (la.iidLaw n) (lb.iidLaw n) hq
  have lu := mixLaw (la.iidLaw n) (lb.iidLaw n) hu
  refine (klDivFin_le_chiSqFin lu.1 lu.2 lq.1 lq.2
    (fun i h => ((mix_pos (iid_pos ha n) (iid_pos hb n) hq i).ne' h).elim)).trans ?_
  refine (chi_mix (iid_pos ha n) (iid_pos hb n) hq u).trans ?_
  have h := add_le_add (mul_le_mul_of_nonneg_left cb hq.1)
    (mul_le_mul_of_nonneg_left ca (sub_nonneg.mpr hq.2))
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (u-q)),
    mul_le_mul_of_nonneg_left hk hc]

/-- Bayes update with prior mismatch mass v, including noiseless and always-flip reports. -/
def mismatch (p v : ℝ) := v*p / (v*p + (1-v)*(1-p))

theorem posterior_mismatch {p r : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hr : |r| ≤ 1/4) :
    mismatch p ((1+r)/2) ≤ 5*p/(3+2*p) ∧ 5*p/(3+2*p) ≤ 5/3*p := by
  obtain ⟨hl,hu⟩ := abs_le.mp hr
  obtain ⟨hp0,hp1⟩ := hp
  have hd : 0 < (1+r)/2*p + (1-(1+r)/2)*(1-p) := by
    nlinarith [mul_nonneg hp0 (show 0 ≤ r+1/4 by linarith),
      mul_nonneg (sub_nonneg.mpr hp1) (show 0 ≤ 1/4-r by linarith)]
  unfold mismatch
  rw [div_le_div_iff₀ hd (by positivity), div_le_iff₀ (by positivity)]
  constructor
  · nlinarith only [mul_nonneg (mul_nonneg hp0 (sub_nonneg.mpr hp1)) (sub_nonneg.mpr hu)]
  · nlinarith

/-- The subinterval for a retained k-bit tape, in half-open notation. -/
def interval (k a : ℕ) (flip : Bool) : ℕ × ℕ :=
  if flip then (0,a) else (a,2^k)

theorem tape_interval (k a : ℕ) (ha : a ≤ 2^k) (flip : Bool) :
    (interval k a flip).2 - (interval k a flip).1 ≤ 2^k ∧
    ∀ x : Fin (2^k), ((decide (x.val < a)) = flip ↔
      (interval k a flip).1 ≤ x.val ∧ x.val < (interval k a flip).2) := by
  cases flip <;> simp [interval, ha]

/-- Divide B equiprobable tapes among m outputs, assigning one additional
tape to each of the first B mod m outputs. -/
def bucket (B m : ℕ) (i : Fin m) : ℕ := B / m + if i.val < B % m then 1 else 0

lemma bucket_sum (B m : ℕ) (hm : 0 < m) : ∑ i : Fin m, bucket B m i = B := by
  have hh : ∑ i : Fin m, (if i.val < B % m then 1 else 0 : ℕ) = B % m := by
    let j : Fin m := ⟨B % m, Nat.mod_lt B hm⟩
    change ∑ i : Fin m, (if i < j then 1 else 0 : ℕ) = j.val
    rw [← sum_filter]
    rw [show univ.filter (fun a => a < j) = Iio j by ext; simp]
    simp
  unfold bucket
  rw [sum_add_distrib, hh, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, add_comm]
  exact Nat.mod_add_div _ _

def rounded (B m : ℕ) (i : Fin m) : ℝ := (bucket B m i : ℝ) / B

theorem roundedLaw {B m : ℕ} (hB : 0 < B) (hm : 0 < m) : Law (rounded B m) := by
  refine ⟨fun i => by unfold rounded; positivity, ?_⟩
  unfold rounded
  rw [← sum_div, ← Nat.cast_sum, bucket_sum B m hm, div_self (by positivity)]

lemma bucket_error {B m : ℕ} (hB : 0 < B) (hm : 0 < m) (i : Fin m) :
    |rounded B m i - 1/(m:ℝ)| ≤ 1/(B:ℝ) := by
  have h := Nat.mod_add_div B m
  have hr := Nat.mod_lt B hm
  have lo : B ≤ m * bucket B m i + m := by
    unfold bucket
    rw [Nat.mul_add]
    omega
  have hi : m * bucket B m i ≤ B + m := by
    unfold bucket
    rw [Nat.mul_add]
    split <;> simp only [mul_one, mul_zero] <;> omega
  unfold rounded
  rw [abs_le]
  have l : (B : ℝ) ≤ m * (bucket B m i : ℝ) + m := by exact_mod_cast lo
  have u : (m : ℝ) * (bucket B m i : ℝ) ≤ B + m := by exact_mod_cast hi
  constructor <;> field_simp <;> linarith

theorem threshold_interval_budget {m k : ℕ} (hm : 0 < m) (hk : m ≤ 2^k) (n : ℕ) :
    Law (rounded (2^(k+n^2)) m) ∧
    ∑ i : Fin m, |rounded (2^(k+n^2)) m i - 1/(m:ℝ)| ≤ 1/(2:ℝ)^(n^2) := by
  refine ⟨roundedLaw (by positivity) hm, ?_⟩
  apply (sum_le_sum (s := univ) (fun i _ =>
    bucket_error (B := 2^(k+n^2)) (by positivity) hm i)).trans
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    pow_add]
  field_simp
  exact_mod_cast Nat.mul_le_mul_right (2^(n^2)) hk


lemma iid_expect {p : Ω → ℝ} (hp : Law p) {n : ℕ} (i : Fin n) (f : Ω → ℝ) :
    ∑ x, iid n p x * f (x i) = ∑ a, p a * f a := by
  let g (j : Fin n) (a : Ω) := p a * if j = i then f a else 1
  have he (x : Fin n → Ω) : iid n p x * f (x i) = ∏ j, g j (x j) := by
    simp only [g, prod_mul_distrib, iid]
    simp
  simp_rw [he]
  rw [← Fintype.prod_sum (κ := fun _ => Ω) g, prod_eq_single i]
  · simp [g]
  · intro j _ hj
    simp [g, hj, hp.2]
  · simp

theorem iid_KL {p q : Ω → ℝ} (hp : Law p) (hq : ∀ i, 0 < q i) (n : ℕ) :
    klDivFin (iid n p) (iid n q) = n * klDivFin p q := by
  have he (x : Fin n → Ω) :
      iid n p x * Real.log (iid n p x / iid n q x) =
        ∑ i, iid n p x * Real.log (p (x i) / q (x i)) := by
    rw [← mul_sum]
    by_cases hz : iid n p x = 0
    · simp [hz]
    have hn (i : Fin n) (_ : i ∈ univ) : p (x i) / q (x i) ≠ 0 := by
      exact div_ne_zero (fun h => hz (prod_eq_zero (mem_univ i) h)) (hq _).ne'
    rw [← Real.log_prod hn, prod_div_distrib]
    rfl
  unfold klDivFin
  simp_rw [he]
  rw [sum_comm]
  simp_rw [iid_expect hp _ (fun a => Real.log (p a / q a))]
  simp

/-- Product prior for the two private views. -/
def independent {A B : Type} (a : A → ℝ) (b : B → ℝ) (x : A × B) := a x.1 * b x.2

variable {A B : Type} [Fintype A] [Fintype B]

lemma independentLaw {a : A → ℝ} {b : B → ℝ} (ha : Law a) (hb : Law b) :
    Law (independent a b) := by
  refine ⟨fun x => mul_nonneg (ha.1 _) (hb.1 _), ?_⟩
  simp [independent, Fintype.sum_prod_type, ← mul_sum, hb.2, ha.2]

def expVal (p f : Ω → ℝ) := ∑ x, p x * f x

theorem transfer {p q f : Ω → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    expVal p f - expVal q f ≤ 2 * tvFin p q := by
  unfold expVal tvFin
  rw [← sum_sub_distrib, ← mul_assoc, show (2:ℝ)*(1/2)=1 by norm_num, one_mul]
  apply sum_le_sum
  intro i _
  rw [← sub_mul]
  exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hf i))

/-- The two axes of a row array are reorganized into two private inputs. -/
def splitRows (t : ℕ) : (Fin t → A × B) ≃ ((Fin t → A) × (Fin t → B)) where
  toFun x := (fun i => (x i).1, fun i => (x i).2)
  invFun x i := (x.1 i, x.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

theorem independent_sum (a : A → ℝ) (b : B → ℝ) (t : ℕ)
    (f : (Fin t → A) → (Fin t → B) → ℝ) :
    expVal (iid t (independent a b)) (fun x => f ((splitRows t x).1) ((splitRows t x).2)) =
      ∑ x, ∑ y, iid t a x * iid t b y * f x y := by
  unfold expVal
  rw [← Equiv.sum_comp (splitRows (A := A) (B := B) t).symm, Fintype.sum_prod_type]
  simp [iid, independent, splitRows, prod_mul_distrib]

/-! ## Finite public interaction

Each path has its own continuation. A fresh call increments a public
index, and every local operation factors through the corresponding prefix.
The bit nodes allow arbitrary local computations, including coordinate
messages and private-tape messages. Public coins are fixed for the tree.
-/

inductive Tree (X Y : Type) (t : ℕ) : ℕ → Type where
  | leaf {m} (target : (Fin m → X) → Bool) (decode : (Fin m → Y) → Bool) : Tree X Y t m
  | start {m} (room : m < t) (next : Tree X Y t (m+1)) : Tree X Y t m
  | alice {m} (send : (Fin m → X) → Bool) (next : Bool → Tree X Y t m) : Tree X Y t m
  | bob {m} (send : Bool → (Fin m → Y) → Bool) (next : Bool → Tree X Y t m) : Tree X Y t m

def startedRows {X : Type} {m t : ℕ} (h : m ≤ t) (x : Fin t → X) (i : Fin m) :=
  x (Fin.castLE h i)

def hit (x y : Bool) : ℝ := if x = y then 1 else 0

def best (a : A → ℝ) (f : A → Bool) : Bool :=
  if ∑ i, a i * hit (f i) false ≤ ∑ i, a i * hit (f i) true then true else false

lemma best_spec (a : A → ℝ) (f : A → Bool) (b : Bool) :
    ∑ i, a i * hit (f i) b ≤ ∑ i, a i * hit (f i) (best a f) := by
  unfold best
  split <;> cases b <;> first | exact le_rfl | assumption | exact le_of_not_ge (by assumption)

def restrictWeight {X : Type} (a : X → ℝ) (s : X → Bool) (c : Bool) (x : X) :=
  if s x = c then a x else 0

structure Result where
  started : ℕ
  target : Bool
  decoded : Bool
  predicted : Bool

variable {t m : ℕ}

/-- The predicted bit uses the public path and prior only. The prediction
table is computed by summing the weights of compatible Alice inputs. -/
def play {m : ℕ} (a : (Fin t → A) → ℝ) (branch : Bool) (x : Fin t → A) (y : Fin t → B)
    (T : Tree A B t m) (h : m ≤ t) : Result :=
  match T with
  | .leaf f g => ⟨m, f (startedRows h x), g (startedRows h y), best a (f ∘ startedRows h)⟩
  | .start room next => play a branch x y next room
  | .alice s next =>
    let c := s (startedRows h x)
    play (restrictWeight a (s ∘ startedRows h) c) branch x y (next c) h
  | .bob s next => play a branch x y (next (s branch (startedRows h y))) h

def Result.gap (r : Result) := hit r.target r.decoded - hit r.target r.predicted

lemma Result.bound (r : Result) : |r.gap| ≤ 1 := by
  unfold Result.gap hit
  split <;> split <;> norm_num

omit [Fintype B] in
lemma public_count (a : (Fin t → A) → ℝ) (branch : Bool) (x : Fin t → A) (y : Fin t → B)
    (T : Tree A B t m) (h : m ≤ t) :
    m ≤ (play a branch x y T h).started ∧ (play a branch x y T h).started ≤ t := by
  induction T generalizing a with
  | leaf => simp [play, h]
  | start room _ ih =>
    rw [play]
    exact ⟨le_trans (Nat.le_succ _) (ih a room).1, (ih a room).2⟩
  | alice s next ih => rw [play]; exact ih _ _ _
  | bob s next ih => rw [play]; exact ih _ _ _

lemma split_alice (a : A → ℝ) (b : B → ℝ) (s : A → Bool) (f : Bool → A → B → ℝ) :
    ∑ x, ∑ y, a x * b y * f (s x) x y =
      ∑ c, ∑ x, ∑ y, restrictWeight a s c x * b y * f c x y := by
  rw [sum_comm (f := fun c x => ∑ y, restrictWeight a s c x * b y * f c x y)]
  apply sum_congr rfl
  intro x _
  cases h : s x <;> simp [restrictWeight, h]

lemma split_bob (a : A → ℝ) (b : B → ℝ) (s : B → Bool) (f : Bool → A → B → ℝ) :
    ∑ x, ∑ y, a x * b y * f (s y) x y =
      ∑ c, ∑ x, ∑ y, a x * restrictWeight b s c y * f c x y := by
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro x _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro y _
  cases h : s y <;> simp [restrictWeight, h]

theorem independent_prediction (T : Tree A B t m) (h : m ≤ t)
    (a : (Fin t → A) → ℝ) (b : (Fin t → B) → ℝ) (hb : ∀ i, 0 ≤ b i) :
    ∑ x, ∑ y, a x * b y * (play a false x y T h).gap ≤ 0 := by
  induction T generalizing a b with
  | leaf f g =>
    rw [sum_comm]
    apply sum_nonpos
    intro y _
    have hh := mul_le_mul_of_nonneg_right (best_spec a (f ∘ startedRows h) (g (startedRows h y))) (hb y)
    simp only [sum_mul, Function.comp_apply] at hh
    simp only [play, Result.gap, mul_sub, sub_mul, sum_sub_distrib, sub_nonpos, mul_right_comm (a _) (b y)]
    exact hh
  | start room _ ih => simp only [play]; exact ih room a b hb
  | alice s next ih =>
    let u := s ∘ startedRows h
    let f := fun c x y => (play (restrictWeight a u c) false x y (next c) h).gap
    simp only [play]
    exact (split_alice a b u f).trans_le (sum_nonpos fun c _ => ih c h _ b hb)
  | bob s next ih =>
    let u := s false ∘ startedRows h
    let f := fun c x y => (play a false x y (next c) h).gap
    simp only [play]
    apply (split_bob a b u f).trans_le
    apply sum_nonpos
    intro c _
    apply ih c h
    intro i
    unfold restrictWeight
    split <;> simp [hb]

def run (T : Tree A B t 0) (a : A → ℝ) (branch : Bool) (x : Fin t → A × B) : Result :=
  play (iid t a) branch (splitRows t x).1 (splitRows t x).2 T (Nat.zero_le _)

def success (T : Tree A B t 0) (p : A × B → ℝ) (a : A → ℝ) :=
  expVal (iid t p) fun x =>
    let r := run T a false x
    hit r.target r.decoded

def predict (T : Tree A B t 0) (p : A × B → ℝ) (a : A → ℝ) (branch : Bool) :=
  expVal (iid t p) fun x =>
    let r := run T a branch x
    hit r.target r.predicted

/-- Alice tests agreement with the public prediction. Bob uses that same
prediction on branch one. No efficiency bound on the table is asserted. -/
theorem finite_call_barrier (T : Tree A B t 0) {p : A × B → ℝ} {a : A → ℝ} {b : B → ℝ}
    (hp : Law p) (ha : Law a) (hb : Law b) (pa : ∀ i, 0 < a i) (pb : ∀ i, 0 < b i) :
    success T p a ≤ |predict T p a false - predict T p a true| + predict T p a true +
      Real.sqrt (2*t*klDivFin p (independent a b)) := by
  let q := independent a b
  let f := fun x => (run T a false x).gap
  have pq : ∀ x, 0 < q x := fun x => mul_pos (pa _) (pb _)
  have lq : Law q := independentLaw ha hb
  have hi : expVal (iid t q) f ≤ 0 := by
    unfold f run q
    rw [independent_sum a b t (fun x y => (play (iid t a) false x y T (Nat.zero_le _)).gap)]
    exact independent_prediction T _ _ _ (hb.iidLaw t).1
  have hd := transfer (p := iid t p) (q := iid t q) (f := f) (fun x => Result.bound _)
  have he : expVal (iid t p) f = success T p a - predict T p a false := by
    simp only [f, expVal, Result.gap, success, predict, mul_sub, sum_sub_distrib]
  have hk := tvFin_sq_le_half_klDivFin (hp.iidLaw t).1 (hp.iidLaw t).2
    (lq.iidLaw t).1 (lq.iidLaw t).2 (fun i h => ((iid_pos pq t i).ne' h).elim)
  rw [iid_KL hp pq] at hk
  have hs : 2 * tvFin (iid t p) (iid t q) ≤ Real.sqrt (2*t*klDivFin p q) :=
    Real.le_sqrt_of_sq_le (by linarith)
  change _ ≤ _ + Real.sqrt (2*t*klDivFin p q)
  linarith [le_abs_self (predict T p a false - predict T p a true)]

/-! ## Asymmetric channel interface -/

abbrev Cube (n : ℕ) := Fin n → Bool
variable {n : ℕ}

def uniformInputs (n : ℕ) : PMF (Cube n × Cube n) :=
  PMF.ofFintype (fun _ => ENNReal.ofReal ((1:ℝ) / (2^n * 2^n))) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    simp [Cube]
    field_simp)

def contribution (sign x y : Bool) : ℤ :=
  if (if sign then x == y else x && y) then 1 else 0

def count (sign : Bool) (y x : Cube n) := ∑ i, contribution sign (x i) (y i)

def estimate (sign : Bool) (n : ℕ) (w : ℤ) := if sign then 2*w - n else w

def inner (sign : Bool) (x y : Cube n) := estimate sign n (count sign y x)

lemma adjacent_cases {x y : Cube n} (h : HammingAdj x y) :
    (∀ i, x i = y i) ∨ ∃ i, ∀ j ≠ i, x j = y j := by
  by_cases he : ∀ i, x i = y i
  · exact Or.inl he
  push Not at he
  obtain ⟨i,hi⟩ := he
  unfold HammingAdj HammingDist hammingDist at h
  refine Or.inr ⟨i, fun j hj => ?_⟩
  by_contra hn
  exact hj (card_le_one.mp h j (by simp [hn]) i (by simp [hi]))

lemma sensitivity (sign : Bool) (y : Cube n) (x x' : Cube n) (h : HammingAdj x x') :
    |count sign y x - count sign y x'| ≤ (1 : ℕ) := by
  rcases adjacent_cases h with he | ⟨i,hi⟩
  · simp [funext he]
  unfold count
  rw [← sum_sub_distrib, sum_eq_single i]
  · unfold contribution
    split_ifs <;> norm_num
  · intro j _ hj
    simp [hi j hj]
  · simp

def aliceView (η : ℝ) (x y : Cube n) : Measure (Cube n × Cube n) :=
  (Measure.pi fun i => (rrBoolPMF η (y i)).toMeasure).map (Prod.mk x)

def bobView (sign : Bool) {ε : ℝ} (he : 0 < ε) (x y : Cube n) :
    Measure (Cube n × ℤ) :=
  ((discLapMech (count sign y) 1 (by decide) ε he x).map
    (fun w => (y, estimate sign n w))).toMeasure

instance alice_prob (η : ℝ) (x y : Cube n) : IsProbabilityMeasure (aliceView η x y) := by
  unfold aliceView
  refine ⟨?_⟩
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.univ, Set.preimage_univ, measure_univ]

instance bob_prob (sign : Bool) {ε : ℝ} (he : 0 < ε) (x y : Cube n) :
    IsProbabilityMeasure (bobView sign he x y) := by unfold bobView; infer_instance

/-- Fixed-input joint law. Only the second projection receives the estimate. -/
def channel (sign : Bool) (η : ℝ) {ε : ℝ} (he : 0 < ε) (x y : Cube n) :=
  (aliceView η x y).prod (bobView sign he x y)

theorem asymmetric_privacy (sign : Bool) {η ε : ℝ} (hη : 0 ≤ η) (he : 0 < ε)
    (x y : Cube n) :
    ProbPureDP (fun v => (channel sign η he x v).fst) HammingAdj η ∧
    ProbPureDP (fun u => (channel sign η he u y).snd) HammingAdj ε := by
  simp only [channel, Measure.fst_prod, Measure.snd_prod]
  refine ⟨⟨fun _ => inferInstance, hη, ?_⟩, ⟨fun _ => inferInstance, he.le, ?_⟩⟩
  · have hh := PureDP.parallel_pi (m := n) (B := fun _ => Bool) (β := fun _ => Bool)
      (Adj := @HammingAdj n Bool _) (AdjB := fun _ _ _ => True) (fun i z => z i)
      (by
        intro z w hz
        rcases adjacent_cases hz with hu | ⟨i,hi⟩
        · exact Or.inl hu
        · exact Or.inr ⟨i,trivial,hi⟩)
      (fun _ b => (rrBoolPMF η b).toMeasure) hη (fun _ => rrBoolPMF_pureDP hη)
    exact hh.postprocess_map (f := Prod.mk x) Measurable.of_discrete
  · exact (discLapMech_pureDP (by decide : 0 < 1) he (sensitivity sign y)).postprocess_pmf_map
      (fun w => (y, estimate sign n w))

theorem estimate_tail (sign : Bool) {ε : ℝ} (he : 0 < ε) (x y : Cube n) (k : ℕ) :
    bobView sign he x y {v | 2*(k:ℤ) < |v.2 - inner sign x y|} ≤
      ENNReal.ofReal (Real.exp (-ε*k)) := by
  unfold bobView discLapMech
  simp only [Nat.cast_one, div_one, PMF.map_comp, pmf_map_toMeasure]
  rw [Measure.map_apply Measurable.of_discrete (Set.to_countable _).measurableSet]
  apply le_trans _ (discLapPMF_tail_le he k)
  apply measure_mono
  intro z hz
  simp only [Set.mem_preimage, Function.comp_apply, Set.mem_ofPred_eq, inner, estimate] at *
  split at hz
  · rw [show 2 * (count sign y x + z) - n - (2 * count sign y x - n) = 2*z by ring,
      abs_mul] at hz
    norm_num at hz
    omega
  · rw [add_sub_cancel_left] at hz
    omega

/-! ## Forced-history accounting with fixed receiver view

After fixing Bob and public coins, deterministic moves can be contracted.
Ordinary tests restrict both weights. Forcing a bit duplicates the
reference law and restricts only the execution law. The index is the
remaining syntactic budget on every path.
-/

inductive Forced (X : Type) : ℕ → Type where
  | done {s} : Forced X s
  | reveal {s} (f : X → Bool) (next : Bool → Forced X s) : Forced X s
  | extra {s} (f : X → Bool) (next : Bool → Forced X s) : Forced X (s+1)

def mass (a : A → ℝ) := ∑ x, a x
def normalize (a : A → ℝ) (x : A) := a x / mass a

lemma split_mass (a : A → ℝ) (s : A → Bool) :
    mass (restrictWeight a s true) + mass (restrictWeight a s false) = mass a := by
  unfold mass
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  cases h : s i <;> simp [h, restrictWeight]

def SubLaw {X : Type} (a p : X → ℝ) :=
  ∀ i, 0 ≤ p i ∧ (a i = 0 ∨ a i = p i)

omit [Fintype A] in
lemma SubLaw.split {a p : A → ℝ} (h : SubLaw a p) (f : A → Bool) (c : Bool) :
    SubLaw (restrictWeight a f c) (restrictWeight p f c) ∧
    SubLaw (restrictWeight a f c) p := by
  constructor <;> intro i <;> unfold restrictWeight <;> split
  · exact h i
  · simp
  · exact h i
  · exact ⟨(h i).1, Or.inl rfl⟩

lemma SubLaw.bounds {a p : A → ℝ} (h : SubLaw a p) :
    0 ≤ mass a ∧ mass a ≤ mass p := by
  constructor
  · apply sum_nonneg
    intro i _
    rcases h i with ⟨hp,he | he⟩ <;> simp [he, hp]
  · apply sum_le_sum
    intro i _
    rcases h i with ⟨hp,he | he⟩ <;> simp [he, hp]

lemma normalized_law {a : A → ℝ} (ha : ∀ i, 0 ≤ a i) (h : 0 < mass a) :
    Law (normalize a) := by
  refine ⟨fun i => div_nonneg (ha i) h.le, ?_⟩
  unfold normalize
  rw [← sum_div]
  exact div_self h.ne'

theorem forced_leaf {a p : A → ℝ} (h : SubLaw a p) (ha : 0 < mass a) :
    Law (normalize a) ∧ Law (normalize p) ∧
    (∀ i, normalize p i = 0 → normalize a i = 0) ∧
    klDivFin (normalize a) (normalize p) = Real.log (mass p / mass a) := by
  have hp := ha.trans_le h.bounds.2
  have la := normalized_law (a := a) (by
    intro i
    rcases h i with ⟨hi,he | he⟩ <;> simp [he, hi]) ha
  refine ⟨la, normalized_law (fun i => (h i).1) hp, ?_, ?_⟩
  · intro i hi
    rcases (h i).2 with e | e
    · simp [normalize,e]
    · have he := (div_eq_zero_iff.mp hi).resolve_right hp.ne'
      simp [normalize,e,he]
  · have hh (i : A) : normalize a i * Real.log (normalize a i / normalize p i) =
        normalize a i * Real.log (mass p / mass a) := by
      by_cases hz : a i = 0
      · simp [normalize, hz]
      have he := (h i).2.resolve_left hz
      unfold normalize
      rw [← he]
      congr 2
      field_simp
    unfold klDivFin
    simp_rw [hh, ← sum_mul, la.2, one_mul]

def forcedKL {s : ℕ} (T : Forced A s) (a p : A → ℝ) : ℝ :=
  match T with
  | .done => mass a * klDivFin (normalize a) (normalize p)
  | .reveal f next => ∑ c, forcedKL (next c) (restrictWeight a f c) (restrictWeight p f c)
  | .extra f next => ∑ c, forcedKL (next c) (restrictWeight a f c) p

lemma forced_potential {s : ℕ} (T : Forced A s) {a p : A → ℝ} (h : SubLaw a p)
    {d : ℝ} (hd : 0 < d) :
    forcedKL T a p ≤ mass a * (s * Real.log 2 + Real.log d) + mass p / d - mass a := by
  induction T generalizing a p d with
  | @done s =>
    rw [forcedKL]
    obtain ⟨h0,h1⟩ := h.bounds
    rcases h0.eq_or_lt with hz | ha
    · simp [← hz, div_nonneg (h0.trans h1) hd.le]
    have hp := ha.trans_le h1
    rw [(forced_leaf h ha).2.2.2]
    have hh := Real.log_le_sub_one_of_pos (div_pos (div_pos hp ha) hd)
    rw [Real.log_div (div_pos hp ha).ne' hd.ne'] at hh
    have hu := mul_le_mul_of_nonneg_left hh ha.le
    rw [mul_sub, mul_sub, show mass a * (mass p / mass a / d) = mass p / d by field_simp] at hu
    have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith [show 0 ≤ mass a * (s * Real.log 2) by positivity]
  | reveal f _ ih =>
    rw [forcedKL, Fintype.sum_bool]
    have ht := ih true (h.split f true).1 hd
    have hf := ih false (h.split f false).1 hd
    conv_rhs => rw [← split_mass a f, ← split_mass p f, add_div]
    linarith
  | extra f _ ih =>
    rw [forcedKL, Fintype.sum_bool, Nat.cast_succ]
    have ht := ih true (h.split f true).2 (show 0 < 2*d by positivity)
    have hf := ih false (h.split f false).2 (show 0 < 2*d by positivity)
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hd.ne',
      show mass p / (2*d) = mass p / d / 2 by ring] at ht hf
    conv_rhs => rw [← split_mass a f]
    linarith

theorem forced_tree_KL {s : ℕ} (T : Forced A s) {p : A → ℝ} (hp : Law p) :
    forcedKL T p p ≤ s * Real.log 2 := by
  have h := forced_potential T (a := p) (p := p) (fun i => ⟨hp.1 i, Or.inr rfl⟩)
    (show (0:ℝ) < 1 by norm_num)
  simpa [mass, hp.2] using h

/-- Finite real laws here always lift to normalized PMFs. -/
def asPMF (p : Ω → ℝ) (hp : Law p) : PMF Ω :=
  PMF.ofFintype (fun i => ENNReal.ofReal (p i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hp.1 i), hp.2, ENNReal.ofReal_one])

theorem asPMF_real {p : Ω → ℝ} (hp : Law p) (x : Ω) :
    (asPMF p hp x).toReal = p x := by
  simp [asPMF, ENNReal.toReal_ofReal (hp.1 x)]


/-! ## Contraction and mutual information for the repeated binary experiment -/

def mutualInfo (p : A × B → ℝ) :=
  klDivFin p (independent (fun x => ∑ y, p (x,y)) (fun y => ∑ x, p (x,y)))

def fair := bern (1/2)

lemma fair_law : Law fair := bernLaw (by norm_num [Set.mem_Icc])

lemma fair_pos (i : Bool) : 0 < fair i := by cases i <;> norm_num [fair, bern]

def trials (n : ℕ) (v r : ℝ) (i : Bool) :=
  repeated n v r (if i then 1 else 0)

def signalRow (n : ℕ) (v r : ℝ) (z : Bool × Cube n) :=
  fair z.1 * trials n v r z.1 z.2

lemma trials_law {v r : ℝ} (hv : v ∈ Set.Ioo (0 : ℝ) 1) (hr : |r| ≤ 1/4) (n : ℕ)
    (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    Law (repeated n v r u) ∧ ∀ z, 0 < repeated n v r u z := by
  have ha := (post_bounds hv hr).2
  have hb := (post_bounds hv (r := -r) (by rwa [abs_neg])).2
  have la : Law (bern (post v r)) := ⟨fun i => (ha i).le, by simp [bern]⟩
  have lb : Law (bern (post v (-r))) := ⟨fun i => (hb i).le, by simp [bern]⟩
  exact ⟨mixLaw (la.iidLaw n) (lb.iidLaw n) hu, mix_pos (iid_pos ha n) (iid_pos hb n) hu⟩

lemma signal_marginals {v r : ℝ} (hv : v ∈ Set.Ioo (0 : ℝ) 1) (hr : |r| ≤ 1/4) (n : ℕ) :
    Law (signalRow n v r) ∧ (fun x => ∑ y, signalRow n v r (x,y)) = fair ∧
    (fun y => ∑ x, signalRow n v r (x,y)) = repeated n v r (1/2) := by
  have h (x : Bool) : Law (trials n v r x) :=
    (trials_law hv hr n _ (by cases x <;> norm_num [Set.mem_Icc])).1
  have hl (x : Bool) : ∑ y, signalRow n v r (x,y) = fair x := by
    simp only [signalRow, ← mul_sum, (h x).2, mul_one]
  refine ⟨⟨fun i => mul_nonneg (fair_pos _).le ((h _).1 _), ?_⟩, funext hl, ?_⟩
  · rw [Fintype.sum_prod_type]
    simp_rw [hl, fair_law.2]
  · funext y
    simp [signalRow, fair, bern, trials, repeated, mix]

theorem signal_mutual_information {v r : ℝ} (hv : v ∈ Set.Ioo (0 : ℝ) 1)
    (hr : |r| ≤ 1/4) (hn : 25 * n * r^2 ≤ 1) :
    mutualInfo (signalRow n v r) ≤ 25 * n * r^2 * Real.log 2 := by
  obtain ⟨_,hl,hy⟩ := signal_marginals hv hr n
  unfold mutualInfo
  rw [hl,hy]
  have h (x : Bool) : klDivFin (trials n v r x) (repeated n v r (1/2)) ≤
      25 * n * r^2 * Real.log 2 := by
    have hh := repeated_posterior_KL (v := v) (q := 1/2) (u := if x then 1 else 0)
      ⟨hv.1.le, hv.2.le⟩ hr (by norm_num [Set.mem_Icc])
      (by cases x <;> norm_num [Set.mem_Icc]) (fun i e => ((fair_pos i).ne' e).elim) hn
    have he : klDivFin (bern (if x then 1 else 0)) fair = Real.log 2 := by
      cases x <;> norm_num [klDivFin, fair, bern]
    unfold fair at he
    rw [he] at hh
    exact hh
  have he (x : Bool) : ∑ y, signalRow n v r (x,y) *
      Real.log (signalRow n v r (x,y) / independent fair (repeated n v r (1/2)) (x,y)) =
      fair x * klDivFin (trials n v r x) (repeated n v r (1/2)) := by
    simp only [signalRow, independent, mul_div_mul_left _ _ (fair_pos x).ne',
      klDivFin, mul_sum, mul_assoc]
  unfold klDivFin
  rw [Fintype.sum_prod_type]
  simp_rw [he]
  refine (sum_le_sum (s := univ) (fun x _ => mul_le_mul_of_nonneg_left (h x)
    (fair_pos x).le)).trans ?_
  rw [← sum_mul, fair_law.2, one_mul]

theorem posterior_call_barrier (T : Tree Bool (Cube n) t 0) {v r : ℝ}
    (hv : v ∈ Set.Ioo (0 : ℝ) 1) (hr : |r| ≤ 1/4) (hn : 25 * n * r^2 ≤ 1) :
    success T (signalRow n v r) fair ≤
      |predict T (signalRow n v r) fair false - predict T (signalRow n v r) fair true| +
      predict T (signalRow n v r) fair true + Real.sqrt (2*t*(25*n*r^2*Real.log 2)) := by
  obtain ⟨hp,hl,hy⟩ := signal_marginals hv hr n
  have hb := trials_law hv hr n (1/2) (by norm_num [Set.mem_Icc])
  have hi := signal_mutual_information hv hr hn
  unfold mutualInfo at hi
  rw [hl,hy] at hi
  exact (finite_call_barrier T hp fair_law hb.1 fair_pos hb.2).trans
    (add_le_add le_rfl (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hi (by positivity))))


/-! ## Coordinate syntax and receiver-fixed histories -/

abbrev Sender (n : ℕ) (R : Type) := Cube n × Cube n × R
abbrev Tape (n k : ℕ) (S : Type) := Cube n × (Fin n → Fin (2^k)) × S
abbrev Receiver (n k : ℕ) (S Z : Type) := Tape n k S × Z

def report {k : ℕ} (a : Fin (2^k+1)) (y : Bool) (tape : Fin (2^k)) :=
  xor y (decide (tape.val < a.val))

abbrev Addresses (n : ℕ) := Finset (ℕ × Fin n)

def holes (X Y : Addresses n) (r : ℕ) :=
  (univ.filter fun i : Fin n => (r,i) ∉ X ∧ (r,i) ∉ Y).card

/-- The state consists of started rows, remaining Alice/Bob budgets, number
of Alice extras already sent and the two used address sets. Requiring
tape-only inputs at a delivery extra node enforces estimate independence.
The two successors must be valid even when a bit is forced. -/
inductive Reveal (n k t s₀ h : ℕ) (R S Z : Type) :
    ℕ → ℕ → ℕ → ℕ → Addresses n → Addresses n → Type where
  | leaf {m s b j X Y} (ok : ∀ r < m, holes X Y r ≤ h)
      (f : (Fin m → Sender n R) → Bool) (g : (Fin m → Receiver n k S Z) → Bool) :
      Reveal n k t s₀ h R S Z m s b j X Y
  | start {m s b j X Y} (room : m < t)
      (next : Reveal n k t s₀ h R S Z (m+1) s b j X Y) : Reveal n k t s₀ h R S Z m s b j X Y
  | sendX {m s b j X Y} (early : j ≤ s₀) (r : Fin m) (i : Fin n) (fresh : (r.val,i) ∉ X)
      (next : Bool → Reveal n k t s₀ h R S Z m s b j (insert (r.val,i) X) Y) :
      Reveal n k t s₀ h R S Z m s b j X Y
  | sendY {m s b j X Y} (early : j ≤ s₀) (r : Fin m) (i : Fin n) (fresh : (r.val,i) ∉ Y)
      (alt : (Fin m → Receiver n k S Z) → Bool)
      (next : Bool → Reveal n k t s₀ h R S Z m s b j X (insert (r.val,i) Y)) :
      Reveal n k t s₀ h R S Z m s b j X Y
  | extraA {m s b j X Y} (f : (Fin m → Sender n R) → Bool)
      (next : Bool → Reveal n k t s₀ h R S Z m s b (j+1) X Y) :
      Reveal n k t s₀ h R S Z m (s+1) b j X Y
  | extraB {m s b j X Y} (delivery : (Fin m → Tape n k S) → Bool)
      (alt : (Fin m → Receiver n k S Z) → Bool)
      (next : Bool → Reveal n k t s₀ h R S Z m s b j X Y) :
      Reveal n k t s₀ h R S Z m s (b+1) j X Y

variable {R S Z : Type} {k s₀ h : ℕ}

def Reveal.tree (a : Fin (2^k+1)) {m s b j : ℕ} {X Y : Addresses n}
    (T : Reveal n k t s₀ h R S Z m s b j X Y) : Tree (Sender n R) (Receiver n k S Z) t m :=
  match T with
  | .leaf _ f g => .leaf f g
  | .start room next => .start room (next.tree a)
  | .sendX _ r i _ next => .alice (fun x => (x r).1 i) (fun c => (next c).tree a)
  | .sendY _ r i _ alt next =>
    .bob (fun branch y => if branch then alt y else report a ((y r).1.1 i) ((y r).1.2.1 i))
      (fun c => (next c).tree a)
  | .extraA f next => .alice f (fun c => (next c).tree a)
  | .extraB delivery alt next =>
    .bob (fun branch y => if branch then alt y else delivery (fun i => (y i).1))
      (fun c => (next c).tree a)

/-- Branch one after fixing all receiver data, retaining the exact
distinction between ordinary reveals and forced sender bits. -/
def Reveal.freeze (y : Fin t → Receiver n k S Z) {m s b j : ℕ} {X Y : Addresses n}
    (T : Reveal n k t s₀ h R S Z m s b j X Y) (hm : m ≤ t) :
    Forced (Fin t → Sender n R) s :=
  match T with
  | .leaf .. => .done
  | .start room next => next.freeze y room
  | .sendX _ r i _ next =>
    .reveal (fun x => (startedRows hm x r).1 i) (fun c => (next c).freeze y hm)
  | .sendY _ _ _ _ alt next => (next (alt (startedRows hm y))).freeze y hm
  | .extraA f next => .extra (f ∘ startedRows hm) (fun c => (next c).freeze y hm)
  | .extraB _ alt next => (next (alt (startedRows hm y))).freeze y hm

theorem reveal_forced_budget [Fintype R] {s b : ℕ}
    (T : Reveal n k t s₀ h R S Z 0 s b 0 ∅ ∅) (y : Fin t → Receiver n k S Z)
    {p : (Fin t → Sender n R) → ℝ} (hp : Law p) :
    forcedKL (T.freeze y (Nat.zero_le _)) p p ≤ s * Real.log 2 :=
  forced_tree_KL _ hp


/-- Instantiation on the indexed adaptive syntax. The reference factors
need full support. Choosing the actual marginals gives mutual information. -/
theorem reveal_information_barrier [Fintype R] [Fintype S] [Fintype Z] {s b : ℕ}
    (T : Reveal n k t s₀ h R S Z 0 s b 0 ∅ ∅) (a : Fin (2^k+1))
    (p : Sender n R × Receiver n k S Z → ℝ) (hp : Law p)
    (pa : ∀ i, 0 < ∑ j, p (i,j)) (pb : ∀ j, 0 < ∑ i, p (i,j)) :
    let l := fun i => ∑ j, p (i,j)
    success (T.tree a) p l ≤
      |predict (T.tree a) p l false - predict (T.tree a) p l true| +
        predict (T.tree a) p l true + Real.sqrt (2*t*mutualInfo p) := by
  have he := hp.2
  rw [Fintype.sum_prod_type] at he
  exact finite_call_barrier _ hp ⟨fun i => (pa i).le, he⟩
    ⟨fun i => (pb i).le, by rw [sum_comm]; exact he⟩ pa pb


/-! ## Finite overlap estimate for delivery probabilities -/

def overlap {K : ℕ} (w : A → ℝ) (r : Fin K → A → ℝ) (i j : Fin K) :=
  ∑ v, w v * r i v * r j v

lemma overlap_comm {K : ℕ} (w : A → ℝ) (r : Fin K → A → ℝ) (i j : Fin K) :
    overlap w r i j = overlap w r j i := by
  unfold overlap
  exact sum_congr rfl fun v _ => mul_right_comm _ _ _

/-- Part (c) of the delivery overlap lemma. Inputs are subprobability
weights for each scale relative to one finite dominating measure. -/
theorem delivery_overlap {K : ℕ} (hK : 1 < K) {W : ℝ} (hW : 0 < W)
    (w : A → ℝ) (r : Fin K → A → ℝ) (hw : ∀ v, 0 ≤ w v)
    (hwt : ∑ v, w v ≤ W) (hr : ∀ i v, r i v ∈ Set.Icc (0:ℝ) 1)
    (hm : ∀ i, ∑ v, w v * r i v = 1) :
    ∃ i j, i < j ∧ (K/W - 1) / (K-1:ℝ) ≤ overlap w r i j := by
  let d := ((K:ℝ)/W - 1) / (K-1:ℝ)
  let u := (K:ℝ)/W
  let S := fun v => ∑ i, r i v
  have hk : (1:ℝ) < K := by exact_mod_cast hK
  have hc : (K:ℝ) = W*u := by unfold u; field_simp
  have hd : (K-1:ℝ)*d = u-1 := by
    unfold d u
    field_simp [(sub_pos.mpr hk).ne']
  have hs : ∑ v, w v * S v = K := by
    unfold S
    simp_rw [mul_sum]
    rw [sum_comm]
    simp [hm]
  have hsq : (K:ℝ)*u ≤ ∑ v, w v * S v ^ 2 := by
    have hh : ∑ v, 2*u*(w v*S v) - ∑ v, u^2*w v ≤ ∑ v, w v * S v ^ 2 := by
      rw [← sum_sub_distrib]
      apply sum_le_sum
      intro v _
      nlinarith only [mul_nonneg (hw v) (sq_nonneg (S v-u))]
    rw [← mul_sum, ← mul_sum, hs] at hh
    linarith only [hh, mul_le_mul_of_nonneg_left hwt (sq_nonneg u),
      congrArg (fun x => x*u) hc]
  have he : ∑ i, ∑ j, overlap w r i j = ∑ v, w v * S v ^ 2 := by
    unfold overlap
    conv_lhs =>
      arg 2
      ext i
      rw [sum_comm]
    rw [sum_comm]
    apply sum_congr rfl
    intro v _
    simp [S, ← mul_sum, ← sum_mul, sq, mul_assoc]
  rw [← he] at hsq
  by_contra! h
  have hlt (i : Fin K) : ∑ j, overlap w r i j < u := by
    have hm' : overlap w r i i ≤ 1 := by
      unfold overlap
      rw [← hm i]
      apply sum_le_sum
      intro v _
      exact mul_le_of_le_one_right (mul_nonneg (hw v) (hr i v).1) (hr i v).2
    have hoff (j : Fin K) (hj : j ≠ i) : overlap w r i j < d := by
      rcases lt_or_gt_of_ne hj with hj | hj
      · rw [overlap_comm]
        exact h j i hj
      · exact h i j hj
    have hne : (univ.erase i).Nonempty := by
      rw [← card_pos, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      omega
    have ho := sum_lt_sum_of_nonempty hne (fun j hj => hoff j (mem_erase.mp hj).1)
    rw [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ _), card_univ,
      Fintype.card_fin, Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one, hd] at ho
    rw [← add_sum_erase _ _ (mem_univ i)]
    linarith
  have hne : (univ : Finset (Fin K)).Nonempty := by
    rw [← card_pos, card_univ, Fintype.card_fin]
    omega
  have hu := sum_lt_sum_of_nonempty hne (fun i _ => hlt i)
  rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin] at hu
  exact (not_lt.mpr hsq) hu


/-! ## Fictitious-receiver distance test -/

def flips (x : Cube n) : ℝ := ∑ i, if x i then (1:ℝ) else 0
def bits (p : Fin n → ℝ) (x : Cube n) : ℝ := ∏ i, bern (p i) (x i)

lemma bits_law {p : Fin n → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) :
    Law (bits p) := by
  refine ⟨fun x => prod_nonneg fun i _ => (bernLaw (hp i)).1 _, ?_⟩
  unfold bits
  rw [← Fintype.prod_sum (κ := fun _ => Bool) (fun i => bern (p i))]
  exact prod_eq_one fun i _ => (bernLaw (hp i)).2

theorem flip_tail {p : Fin n → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) (J : ℝ) :
    (∑ x : Cube n, if J < flips x then bits p x else 0) ≤
      Real.exp (2 * ∑ i, p i - J) := by
  let f (i : Fin n) (b : Bool) := bern (p i) b * Real.exp (if b then 1 else 0)
  have he (x : Cube n) : bits p x * Real.exp (flips x) = ∏ i, f i (x i) := by
    simp only [bits, flips, Real.exp_sum, f, prod_mul_distrib]
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), sum_mul]
  calc
    _ ≤ ∑ x : Cube n, ∏ i, f i (x i) := by
      apply sum_le_sum
      intro x _
      rw [← he]
      split
      · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by exact le_of_lt (by assumption)))
          ((bits_law hp).1 _)
      · rw [zero_mul]
        exact mul_nonneg ((bits_law hp).1 _) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Fintype.prod_sum (κ := fun _ => Bool) f, mul_sum, Real.exp_sum]
      apply prod_le_prod₀
      · exact fun i _ => sum_nonneg fun j _ =>
          mul_nonneg ((bernLaw (hp i)).1 j) (Real.exp_pos _).le
      intro i _
      simp [f, bern]
      nlinarith [Real.add_one_le_exp (2*p i), Real.exp_one_lt_d9, (hp i).1]

lemma mismatch_range {p v : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    mismatch p v ∈ Set.Icc (0:ℝ) 1 := by
  have ha := mul_nonneg hv.1 hp.1
  have hb := mul_nonneg (sub_nonneg.mpr hv.2) (sub_nonneg.mpr hp.2)
  refine ⟨div_nonneg ha (add_nonneg ha hb), ?_⟩
  unfold mismatch
  rcases (add_nonneg ha hb).eq_or_lt with hz | hz
  · rw [← hz, div_zero]; norm_num
  rw [div_le_iff₀ hz]
  linarith

theorem posterior_distance_tail {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (r : Fin n → ℝ) (hr : ∀ i, |r i| ≤ 1/4) (J : ℝ) :
    (∑ x : Cube n, if J < flips x then bits (fun i => mismatch p ((1+r i)/2)) x else 0) ≤
      Real.exp (6*n*p - J) := by
  have hm (i : Fin n) := mismatch_range hp (v := (1+r i)/2) (by
    obtain ⟨hl,hu⟩ := abs_le.mp (hr i)
    exact ⟨by linarith, by linarith⟩)
  apply (flip_tail hm J).trans
  apply Real.exp_le_exp.mpr
  have hs := sum_le_sum (s := univ) (fun i _ =>
    (posterior_mismatch hp (hr i)).1.trans (posterior_mismatch hp (hr i)).2)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hp.1]

section SpecAuditWitnesses

theorem zero_rejected (ε δ : ℝ) :
    ¬ ProbApproxDP (fun _ : Bool => (0 : Measure Bool)) (fun _ _ => True) ε δ := by
  intro h
  have hh := (h.1 true).measure_univ
  simp at hh

theorem identity_rejected (ε : ℝ) {δ : ℝ} (hd : δ < 1) :
    ¬ ProbApproxDP (fun x : Bool => Measure.dirac x) (fun _ _ => True) ε δ := by
  intro h
  exact deterministic_not_approxDP (f := id) (Adj := fun _ _ => True)
    (x := true) (y := false) trivial (by decide) ε hd h.2.2.2

theorem full_reveal_rejected (ε : ℝ) {δ : ℝ} (hd : δ < 1) (f : Bool → Bool) :
    ¬ ProbApproxDP (fun x : Bool => Measure.dirac (f x,x)) (fun _ _ => True) ε δ := by
  intro h
  exact deterministic_not_approxDP (f := fun x => (f x,x)) (Adj := fun _ _ => True)
    (x := true) (y := false) trivial (by simp) ε hd h.2.2.2

theorem mismatch_witness :
    mismatch (1/8) (5/8) = 5/26 ∧ (5:ℝ)/26 < 5/3*(1/8) := by
  norm_num [mismatch]

theorem contraction_witness :
    klDivFin (repeated 4 (1/2) (1/20) (3/4)) (repeated 4 (1/2) (1/20) (1/2)) ≤
      1/4 * klDivFin (bern (3/4)) (bern (1/2)) ∧
    1/8 ≤ klDivFin (bern (3/4)) (bern (1/2)) := by
  have h (i : Bool) : bern (1/2) i = 0 → bern (3/4) i = 0 := by
    cases i <;> norm_num [bern]
  have ha := bernLaw (v := 3/4) (by norm_num [Set.mem_Icc])
  have hb := bernLaw (v := 1/2) (by norm_num [Set.mem_Icc])
  constructor
  · convert repeated_posterior_KL (v := 1/2) (r := 1/20) (n := 4)
      (by norm_num [Set.mem_Icc]) (by norm_num) (by norm_num [Set.mem_Icc])
      (by norm_num [Set.mem_Icc]) h (by norm_num) using 1
    norm_num
  · apply le_trans _ (tvFin_sq_le_half_klDivFin ha.1 ha.2 hb.1 hb.2 h)
    norm_num [tvFin, bern]

/-- A dyadic one-coordinate bit channel. Given independent fair x and y,
Alice gets an RR copy of y, and Bob an independent RR copy of x AND y.
Each local response uses six fair bits. -/
def coin (x y : Bool) : ℝ := if x = y then 33/64 else 31/64

abbrev Pair := Bool × Bool

def row (v : Pair × Pair) : ℝ :=
  1/4 * coin v.2.1 v.1.2 * coin (v.1.1 && v.2.1) v.2.2

def flat (_ : Pair) : ℝ := 1/4

lemma flatLaw : Law flat := by
  constructor
  · intro i; norm_num [flat]
  · norm_num [flat, Fintype.sum_prod_type]

lemma rowLaw : Law row := by
  constructor
  · intro i
    unfold row coin
    split_ifs <;> norm_num
  · norm_num [row, Fintype.sum_prod_type, coin]

def rowPMF := asPMF row rowLaw

def coinPMF (x : Bool) : PMF Bool :=
  asPMF (coin x) (by
    constructor
    · intro i; unfold coin; split <;> norm_num
    · cases x <;> norm_num [coin])

lemma coin_privacy : ProbPureDP (fun x => (coinPMF x).toMeasure) (fun _ _ => True)
    (Real.log (33/31)) := by
  refine ⟨fun _ => inferInstance, Real.log_nonneg (by norm_num), ?_⟩
  rw [pureDP_pmf_iff]
  intro x y _ b
  simp only [coinPMF, asPMF, PMF.ofFintype_apply, Real.exp_log (by norm_num : (0:ℝ)<33/31),
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 33/31)]
  apply ENNReal.ofReal_le_ofReal
  unfold coin
  split_ifs <;> norm_num

theorem row_factor (x y u z : Bool) :
    (rowPMF ((x,u),(y,z))).toReal =
      1/4 * (coinPMF y u).toReal * (coinPMF (x && y) z).toReal := by
  simp only [rowPMF, coinPMF, asPMF_real, row]

lemma row_cost : klDivFin row (independent flat flat) ≤ 1/256 := by
  have l := independentLaw flatLaw flatLaw
  apply (klDivFin_le_chiSqFin rowLaw.1 rowLaw.2 l.1 l.2
    (by intro i; norm_num [independent,flat])).trans
  norm_num [chiSqFin, Fintype.sum_prod_type, row, coin, independent, flat]

/-- Even after eight calls, simultaneous 95% correctness, 5% hiding
advantage and 55% prediction ceiling are impossible on this row law. -/
theorem eight_call_exclusion (T : Tree Pair Pair 8 0) :
    ¬ (19/20 ≤ success T row flat ∧
       |predict T row flat false - predict T row flat true| ≤ 1/20 ∧
       predict T row flat true ≤ 11/20) := by
  have h (i : Pair) : 0 < flat i := by norm_num [flat]
  have hb := finite_call_barrier T rowLaw flatLaw flatLaw h h
  have hs : Real.sqrt (2*(8:ℕ)*klDivFin row (independent flat flat)) ≤ 1/4 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num, by push_cast; linarith [row_cost]⟩
  rintro ⟨h₁,h₂,h₃⟩
  have hbad := h₁.trans (hb.trans (add_le_add (add_le_add h₂ h₃) hs))
  norm_num at hbad


theorem contracted_exclusion (T : Tree Bool (Cube 4) 8 0) :
    let p := signalRow 4 (1/3) (1/256)
    ¬ (19/20 ≤ success T p fair ∧
       |predict T p fair false - predict T p fair true| ≤ 1/20 ∧
       predict T p fair true ≤ 11/20) := by
  have hb := posterior_call_barrier T (v := 1/3) (r := 1/256)
    (by norm_num [Set.mem_Ioo]) (by norm_num) (by norm_num)
  have hs : Real.sqrt (2*(8:ℕ)*(25*(4:ℕ)*(1/256)^2*Real.log 2)) ≤ 1/4 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num, by push_cast; linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]⟩
  intro p
  rintro ⟨h₁,h₂,h₃⟩
  have hbad := h₁.trans (hb.trans (add_le_add (add_le_add h₂ h₃) hs))
  norm_num at hbad

end SpecAuditWitnesses

namespace Compiler


/-- The fourth-power error budget gives the required draw-count bound.
Here D is exp ε and E is its rounded upper bound. -/
theorem quarter_power_budget {D E L n : ℝ} (hd : 1 ≤ D) (he : D ≤ E)
    (hu : E ≤ 4*D^2) (hl : 1 ≤ L)
    (budget : (200*10^19)^4 * D^6 * L^4 ≤ n) :
    let k := 10^38 * E * L^2
    1 ≤ k ∧ (5000*D*k)^2 ≤ n ∧ 10^30 * D * (1000*L)^2 ≤ k/4 := by
  intro k
  have hd' : 0 < D := by linarith
  have he' : 0 < E := by linarith
  have hL : 1 ≤ L^2 := by nlinarith
  have ed := mul_le_mul_of_nonneg_right he (sq_nonneg L)
  have dL := le_mul_of_one_le_left (sq_nonneg L) hd
  refine ⟨by unfold k; linarith, ?_, by unfold k; linarith⟩
  have h : 5000*D*k ≤ 5000*D*(10^38*(4*D^2)*L^2) := by
    unfold k
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by positivity)) (sq_nonneg _))
      (by positivity)
  have hp : 0 ≤ 5000*D*k := by unfold k; positivity
  refine (pow_le_pow_left₀ hp h 2).trans ?_
  linarith [show 0 ≤ D^6 * L^4 by positivity]
/-! ## Fourier analysis on the sign cube -/

abbrev Cube (d : ℕ) := Fin d → Bool
variable {d : ℕ}

def signBit (b : Bool) : ℝ := if b then -1 else 1

def walsh (w s : Cube d) : ℝ := ∏ i, signBit (w i && s i)

def coeff (g : Cube d → ℝ) (w : Cube d) : ℝ :=
  (Fintype.card (Cube d) : ℝ)⁻¹ * ∑ s, walsh w s * g s

theorem walsh_orthogonal (s t : Cube d) :
    ∑ w, walsh w s * walsh w t =
      if s = t then (Fintype.card (Cube d) : ℝ) else 0 := by
  by_cases h : s = t
  · subst t
    have e (w : Cube d) : walsh w s * walsh w s = 1 := by
      unfold walsh
      rw [← prod_mul_distrib]
      exact prod_eq_one fun i _ => by simp [signBit]; split <;> norm_num
    simp [e]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    simp only [ite_eq_right h, walsh, ← prod_mul_distrib]
    rw [← Fintype.prod_sum (κ := fun _ : Fin d => Bool)
      (fun j b => signBit (b && s j) * signBit (b && t j))]
    apply prod_eq_zero (mem_univ i)
    cases hs : s i <;> cases ht : t i <;> simp_all [signBit]

theorem walsh_parseval (g : Cube d → ℝ) :
    ∑ w, coeff g w ^ 2 = (Fintype.card (Cube d) : ℝ)⁻¹ * ∑ s, g s ^ 2 := by
  let N := (Fintype.card (Cube d) : ℝ)
  have hn : N ≠ 0 := by unfold N; positivity
  have inv (s : Cube d) : ∑ w, walsh w s * coeff g w = g s := by
    calc
      _ = N⁻¹ * ∑ t, (∑ w, walsh w s * walsh w t) * g t := by
        simp only [coeff, mul_left_comm (walsh _ _) N⁻¹, N, mul_sum, sum_mul]
        rw [sum_comm]
        apply sum_congr rfl
        intro t _
        apply sum_congr rfl
        intro w _
        ring
      _ = g s := by
        simp only [walsh_orthogonal, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
        change N⁻¹ * (N * g s) = _
        rw [inv_mul_cancel_left₀ hn]
  calc
    _ = N⁻¹ * ∑ s, (∑ w, walsh w s * coeff g w) * g s := by
      simp only [sq, mul_sum, sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro w _
      conv_lhs => lhs; unfold coeff
      rw [mul_assoc, sum_mul, mul_sum]
      exact sum_congr rfl fun s _ => by unfold N; ring
    _ = _ := by simp only [inv, sq, N]

def single (j : Fin d) : Cube d := fun i => decide (i = j)

lemma walsh_single (j : Fin d) (s : Cube d) : walsh (single j) s = signBit (s j) := by
  unfold walsh
  rw [prod_eq_single j]
  · simp [single]
  · intro i _ h
    simp [single, h, signBit]
  · simp

def singletonCoeff (g : Cube d → ℂ) (j : Fin d) : ℂ :=
  (Fintype.card (Cube d) : ℂ)⁻¹ * ∑ s, (signBit (s j) : ℂ) * g s

def constantCoeff (g : Cube d → ℂ) : ℂ :=
  (Fintype.card (Cube d) : ℂ)⁻¹ * ∑ s, g s

theorem singleton_parseval (g : Cube d → ℂ) (hg : ∀ s, ‖g s‖ = 1) :
    ∑ j, ‖singletonCoeff g j‖ ^ 2 ≤ 1 := by
  classical
  have inj : Function.Injective (@single d) := by
    intro i j h
    simpa [single] using (congrFun h i).symm
  let F (w : Cube d) := coeff (fun s => (g s).re) w ^ 2 + coeff (fun s => (g s).im) w ^ 2
  have e (j : Fin d) : ‖singletonCoeff g j‖ ^ 2 = F (single j) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [ singletonCoeff, F,
      coeff, walsh_single, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero, Complex.re_sum, Complex.im_sum, sq]
  simp_rw [e]
  rw [← sum_image inj.injOn]
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => ?_)).trans_eq ?_
  · unfold F
    positivity
  · unfold F
    rw [sum_add_distrib, walsh_parseval, walsh_parseval, ← mul_add, ← sum_add_distrib]
    have h (s : Cube d) : (g s).re ^ 2 + (g s).im ^ 2 = 1 := by
      simpa [Complex.normSq_apply, sq] using
        (Complex.normSq_eq_norm_sq (g s)).trans (by rw [hg, one_pow])
    simp [h]

def flipSign (z : Cube d) (j : Fin d) : Cube d := fun i => if i = j then !(z i) else z i

def dotSigns (z s : Cube d) := ∑ i, signBit (z i) * signBit (s i)

def phase (f : Cube d → ℝ) (t : ℝ) (z s : Cube d) : ℂ :=
  Complex.exp (↑(t * (f s - dotSigns z s)) * Complex.I)

theorem fourier_flip (f : Cube d → ℝ) (t : ℝ) (z : Cube d) (j : Fin d) :
    singletonCoeff (phase f t (flipSign z j)) j =
      (Real.cos (2*t) : ℂ) * singletonCoeff (phase f t z) j +
      Complex.I * signBit (z j) * Real.sin (2*t) * constantCoeff (phase f t z) := by
  have point (s : Cube d) :
      (signBit (s j) : ℂ) * phase f t (flipSign z j) s =
        (Real.cos (2*t) : ℂ) * ((signBit (s j) : ℂ) * phase f t z s) +
        Complex.I * signBit (z j) * Real.sin (2*t) * phase f t z s := by
    have e : dotSigns (flipSign z j) s = dotSigns z s - 2 * signBit (z j) * signBit (s j) := by
      unfold dotSigns
      rw [eq_sub_iff_add_eq]
      conv_lhs =>
        rhs
        rw [← show (∑ i, if i = j then 2 * signBit (z i) * signBit (s i) else 0) =
          2 * signBit (z j) * signBit (s j) by simp]
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      by_cases hi : i = j
      · subst i
        cases hj : z j <;> cases hs : s j <;> norm_num [flipSign, hj, hs, signBit]
      · simp [flipSign, hi]
    unfold phase
    rw [e, show t * (f s - (dotSigns z s - 2 * signBit (z j) * signBit (s j))) =
      t * (f s - dotSigns z s) + 2*t * signBit (z j) * signBit (s j) by ring,
      Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_mul_I (↑(2*t * signBit (z j) * signBit (s j))),
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    cases hz : z j <;> cases hs : s j <;> simp [signBit, Real.sin_neg, Real.cos_neg] <;> ring
  unfold singletonCoeff constantCoeff
  simp_rw [point, sum_add_distrib, ← mul_sum]
  ring

theorem flip_separation {B C : ℂ} {t h : ℝ} (z : Bool) (hh : 0 < h)
    (hb : ‖B‖ ≤ 3*h) (hc : 8*h ≤ |Real.sin (2*t)| * ‖C‖) :
    h < ‖(Real.cos (2*t) : ℂ) * B + Complex.I * signBit z * Real.sin (2*t) * C‖ := by
  have e : |signBit z| = 1 := by cases z <;> norm_num [signBit]
  have u := norm_sub_norm_le (Complex.I * (signBit z : ℂ) * Real.sin (2*t) * C)
    (-((Real.cos (2*t) : ℂ) * B))
  rw [sub_neg_eq_add, add_comm] at u
  simp only [norm_neg, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
    e, one_mul] at u
  linarith [mul_le_mul_of_nonneg_right (Real.abs_cos_le_one (2*t)) (norm_nonneg B)]

theorem sin_frequency {t : ℝ} (ht : |t| ≤ 1) :
    0.8 * |t| ≤ |Real.sin (2*t)| := by
  have sq : |t|^2 ≤ 1 := by nlinarith [abs_nonneg t]
  have c : 1/2 ≤ |Real.cos t| := by
    rw [sq_abs] at sq
    linarith [Real.one_sub_sq_div_two_le_cos (x := t), le_abs_self (Real.cos t)]
  have s : 0.8 * |t| ≤ |Real.sin t| := by
    have e := Real.abs_sub_sin_le t
    have a := abs_sub_abs_le_abs_sub t (Real.sin t)
    linarith [mul_le_mul_of_nonneg_left sq (abs_nonneg t), abs_nonneg t]
  rw [Real.sin_two_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  nlinarith [mul_le_mul_of_nonneg_left c (abs_nonneg (Real.sin t))]

/-- On accurate estimates, acceptance at the altered candidate places the
true singleton in the exceptional set counted by the energy bound. -/
theorem flipped_acceptance (f : Cube d → ℝ) (z : Cube d) (j : Fin d)
    {t a : ℝ} (ha : 1 ≤ a) (ht : |t| ≤ 1) (hl : 10^(-5:ℤ)/a ≤ |t|)
    (B C : ℂ) (hb : ‖B‖ ≤ 2*(10^(-10:ℤ)/a)) (hc : 0.00015 ≤ ‖C‖)
    (eb : ‖singletonCoeff (phase f t z) j - B‖ ≤ 10^(-10:ℤ)/a)
    (ec : ‖C - constantCoeff (phase f t z)‖ ≤ 10^(-10:ℤ)/a) :
    10^(-10:ℤ)/a < ‖singletonCoeff (phase f t (flipSign z j)) j‖ := by
  have ha' : 0 < a := by linarith
  have u : 10^(-10:ℤ)/a ≤ (0.00005:ℝ) := by
    rw [div_le_iff₀ ha']
    norm_num
    linarith
  have c : 0.0001 ≤ ‖constantCoeff (phase f t z)‖ := by
    linarith [norm_sub_norm_le C (constantCoeff (phase f t z))]
  rw [fourier_flip]
  apply flip_separation _ (by positivity)
  · linarith [norm_sub_norm_le (singletonCoeff (phase f t z) j) B]
  · have s := (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 0.8)).trans
      (sin_frequency ht)
    refine le_trans ?_ (mul_le_mul s c (by norm_num) (abs_nonneg _))
    field_simp
    norm_num

/-- Averaging the difference frequency gives a nonnegative kernel at every residual. -/
theorem difference_kernel {p : Ω → ℝ} (x : Ω → ℝ) :
    (∑ u, p u * ∑ v, p v * Real.cos (x u - x v)) =
      (∑ u, p u * Real.cos (x u))^2 + (∑ u, p u * Real.sin (x u))^2 := by
  simp only [Real.cos_sub, sq, sum_mul, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring

theorem small_ball_kernel {p : Ω → ℝ} (hp : Law p) (x : Ω → ℝ)
    (close : Prop) [Decidable close] (hx : close → ∀ u v, |x u - x v| ≤ 1) :
    (if close then (1:ℝ)/2 else 0) ≤ ∑ u, p u * ∑ v, p v * Real.cos (x u - x v) := by
  split
  next h =>
    have avg {f : Ω → ℝ} (hf : ∀ i, 1/2 ≤ f i) : 1/2 ≤ ∑ i, p i * f i := by
      simpa [← sum_mul, hp.2] using
        sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left (hf i) (hp.1 i))
    apply avg
    intro i
    apply avg
    intro j
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := x i - x j),
      sq_le_sq.mpr (by simpa using hx h i j : |x i - x j| ≤ |(1:ℝ)|)]
  next =>
    rw [difference_kernel]
    positivity

/-- Convert the small-ball lower bound on the mean real part into mass above threshold. -/
theorem small_ball_mass {p : Ω → ℝ} (hp : Law p) (C : Ω → ℂ)
    (hC : ∀ i, ‖C i‖ ≤ 1) (hm : 0.0009 / 2 ≤ ∑ i, p i * (C i).re) :
    0.00025 ≤ ∑ i, p i * (if 0.0002 ≤ ‖C i‖ then 1 else 0) := by
  have b (i : Ω) : (C i).re ≤ 0.0002 + (if 0.0002 ≤ ‖C i‖ then 1 else 0) := by
    have := Complex.re_le_norm (C i)
    split <;> linarith [hC i]
  have h := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (b i) (hp.1 i)
  simp only [mul_add, sum_add_distrib, ← sum_mul, hp.2] at h
  linarith

theorem singleton_tail (g : Cube d → ℂ) (hg : ∀ s, ‖g s‖ = 1) {h : ℝ} (hh : 0 < h) :
    ((univ.filter fun j => h < ‖singletonCoeff g j‖).card : ℝ) * h^2 ≤ 1 := by
  calc
    _ = ∑ _j ∈ univ.filter (fun j => h < ‖singletonCoeff g j‖), h^2 := by simp
    _ ≤ ∑ j ∈ univ.filter (fun j => h < ‖singletonCoeff g j‖), ‖singletonCoeff g j‖^2 :=
      sum_le_sum fun _ hj => pow_le_pow_left₀ hh.le (mem_filter.mp hj).2.le _
    _ ≤ ∑ j, ‖singletonCoeff g j‖^2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
    _ ≤ 1 := singleton_parseval g hg

/-- For each fixed side information record, the average real part of the actual
constant coefficient dominates half the fraction of successful queries. -/
theorem small_ball_fourier {p : Ω → ℝ} (hp : Law p) (freq : Ω → ℝ)
    (f : Cube d → ℝ) (z : Cube d) (a : ℝ)
    (hf : ∀ u v, |freq u - freq v| * a ≤ 1) :
    (Fintype.card (Cube d) : ℝ)⁻¹ *
      (∑ s, if |f s - dotSigns z s| ≤ a then (1:ℝ)/2 else 0) ≤
    ∑ u, p u * ∑ v, p v * (constantCoeff (phase f (freq u - freq v) z)).re := by
  let R (s : Cube d) := f s - dotSigns z s
  have h (s : Cube d) := small_ball_kernel hp (fun u => freq u * R s) (|R s| ≤ a)
    (fun hs u v => by
      rw [← sub_mul, abs_mul]
      exact (mul_le_mul_of_nonneg_left hs (abs_nonneg _)).trans (hf u v))
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) (fun s _ => h s))
    (by positivity : 0 ≤ (Fintype.card (Cube d) : ℝ)⁻¹)).trans_eq ?_
  have e (u v : Ω) : (constantCoeff (phase f (freq u - freq v) z)).re =
      (Fintype.card (Cube d) : ℝ)⁻¹ * ∑ s, Real.cos (freq u * R s - freq v * R s) := by
    simp only [constantCoeff, phase, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum,
      Complex.exp_mul_I, Complex.add_re, Complex.I_re, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, mul_zero, add_zero, R, sub_mul]
  simp only [e, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [sum_comm]
  exact sum_congr rfl fun v _ => sum_congr rfl fun s _ => by ring

/-- The two union bounds include both sampling error and the singleton tail.
Here E is the privacy multiplier and a is the reconstruction radius. -/
theorem reconstruction_gap {a E m realAcc flipAcc : ℝ} (ha : 1 ≤ a) (he : 1 ≤ E)
    (hm : 10^30 * E * a^2 ≤ m)
    (hr : 0.00025 - 0.000023 - (1 / (m * (10^(-10:ℤ)/a)^2) + 1/m) ≤ realAcc)
    (hf : flipAcc ≤ 1 / (m * (10^(-10:ℤ)/a)^2) + 1/m) :
    1/m ≤ realAcc - E * flipAcc := by
  have ha' : 0 < a := by linarith
  have he' : 0 < E := by linarith
  have hm' : 0 < m := lt_of_lt_of_le (by positivity) hm
  have h : 1 / (m * (10^(-10:ℤ)/a)^2) + 1/m = (10^20 * a^2 + 1)/m := by
    norm_num
    field_simp
    ring
  rw [h] at hr hf
  have a2 : 1 ≤ a^2 := by nlinarith
  have ae : a^2 ≤ E * a^2 := le_mul_of_one_le_left (sq_nonneg _) he
  have ea : E ≤ E * a^2 := le_mul_of_one_le_right he'.le a2
  have bound : 1/m + (10^20 * a^2 + 1)/m + E * ((10^20 * a^2 + 1)/m) ≤
      0.00025 - 0.000023 := by
    field_simp
    linarith
  linarith [mul_le_mul_of_nonneg_left hf he'.le]

/-- Splice fresh signs into the hidden block. Subtracting the known complement
from Bob's estimate leaves exactly the residual for the hidden inner product. -/
theorem erasure_simulation {H U : Finset (Fin d)} (h : H ⊆ U)
    (x y s : Cube d) (estimate : Cube d → ℝ) :
    let y' := fun i => if i ∈ H then s i else y i
    (estimate y' - ∑ i ∈ U \ H, signBit (x i) * signBit (y i)) -
      (∑ i ∈ H, signBit (x i) * signBit (s i)) =
    estimate y' - ∑ i ∈ U, signBit (x i) * signBit (y' i) := by
  intro y'
  rw [← sum_sdiff h (f := fun i => signBit (x i) * signBit (y' i)), sub_sub]
  congr 1
  exact congrArg₂ (· + ·)
    (sum_congr rfl fun i hi => by simp [y', (mem_sdiff.mp hi).2])
    (sum_congr rfl fun i hi => by simp [y', hi])

theorem erasure_accuracy {success fail simulated : ℝ} (hs : 0.001 < success)
    (hf : fail ≤ 0.0001) (hsim : success - fail ≤ simulated) :
    0.0009 < simulated := by linarith

theorem erasure_privacy_gap {n m E δ realAcc flipAcc : ℝ} (hn : 0 < n) (hm : 0 < m)
    (hd : δ ≤ 1/(3*n)) (ht : 1/m ≤ realAcc - E * flipAcc) :
    1/(2*n) - 1/(3*n) = 1/(6*n) ∧
    1/(6*n) ≤ m/(2*n) * realAcc - E * (m/(2*n) * flipAcc) - δ := by
  have h : 1/(2*n) - 1/(3*n) = 1/(6*n) := by field_simp; ring
  have e : m/(2*n) * (1/m) = 1/(2*n) := by field_simp
  have u := mul_le_mul_of_nonneg_left ht (show 0 ≤ m/(2*n) by positivity)
  rw [e] at u
  exact ⟨h, by linarith⟩

/-- Averaging a local acceptance probability after the fair guess and the
membership test. The block may depend on the sampled configuration. -/
theorem local_to_global {n m : ℕ} (hm : 0 < m) (H : Fin m ↪ Fin n)
    (accept : Fin n → ℝ) :
    (∑ i, if i ∈ univ.image H then accept i / 2 else 0) / n =
      (m:ℝ)/(2*n) * ((∑ j, accept (H j)) / m) := by
  classical
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_image H.injective.injOn, ← sum_div]
  have h : (m:ℝ) ≠ 0 := by positivity
  by_cases hn : n = 0
  · simp [hn]
  · field_simp

/-- Contradiction for an erased-value attack. The test estimates are needed
only when the simulated small-ball success exceeds the reconstruction threshold. -/
theorem erased_value_security {n m E a δ success fail simulated realAcc flipAcc : ℝ}
    (hn : 0 < n) (ha : 1 ≤ a) (he : 1 ≤ E) (hm : 10^30 * E * a^2 ≤ m)
    (hd : δ ≤ 1/(3*n)) (hf : fail ≤ 0.0001) (hs : success - fail ≤ simulated)
    (test : 0.0009 < simulated →
      0.00025 - 0.000023 - (1 / (m * (10^(-10:ℤ)/a)^2) + 1/m) ≤ realAcc ∧
      flipAcc ≤ 1 / (m * (10^(-10:ℤ)/a)^2) + 1/m)
    (privacy : m/(2*n)*realAcc ≤ E * (m/(2*n)*flipAcc) + δ) : success ≤ 0.001 := by
  by_contra! h
  obtain ⟨hr, ht⟩ := test (erasure_accuracy h hf hs)
  have ha' : 0 < a := by linarith
  have he' : 0 < E := by linarith
  have hm' : 0 < m := lt_of_lt_of_le (by positivity) hm
  have gap := (erasure_privacy_gap hn hm' hd (reconstruction_gap ha he hm hr ht)).2
  linarith [show 0 < 1/(6*n) by positivity]

/-! ## From approximate erasure to chosen inputs -/

/-- Squared Walsh coefficients are the decoder's probability law. -/
theorem decoder_law (predict : Cube d → Bool) :
    Law (fun w => coeff (fun s => signBit (predict s)) w ^ 2) := by
  refine ⟨fun _ => sq_nonneg _, ?_⟩
  rw [walsh_parseval]
  have e (b : Bool) : signBit b ^ 2 = 1 := by cases b <;> norm_num [signBit]
  simp [e]

def hashBit (w s : Cube d) : Bool := decide (walsh w s = -1)

lemma walsh_sign (w s : Cube d) : walsh w s = 1 ∨ walsh w s = -1 := by
  have h : walsh w s ^ 2 = 1 := by
    unfold walsh
    rw [← prod_pow]
    apply prod_eq_one
    intro i _
    unfold signBit
    split <;> norm_num
  exact sq_eq_one_iff.mp h

theorem coefficient_bias (predict : Cube d → Bool) (w : Cube d) :
    coeff (fun s => signBit (predict s)) w =
      2 * ((Fintype.card (Cube d) : ℝ)⁻¹ *
        ∑ s, if predict s = hashBit w s then (1:ℝ) else 0) - 1 := by
  have e (s : Cube d) : walsh w s * signBit (predict s) =
      2 * (if predict s = hashBit w s then (1:ℝ) else 0) - 1 := by
    rcases walsh_sign w s with h | h <;> cases hp : predict s <;>
      norm_num [signBit, hashBit, h]
  unfold coeff
  simp_rw [e, sum_sub_distrib, ← mul_sum]
  rw [sum_const, card_univ, nsmul_eq_mul, mul_one]
  have hn : (Fintype.card (Cube d) : ℝ) ≠ 0 := by positivity
  field_simp

theorem squared_bias_success {p : Ω → ℝ} (hp : Law p) (b : Ω → ℝ) :
    (∑ i, p i * b i)^2 ≤ ∑ i, p i * b i ^ 2 := by
  let μ := ∑ i, p i * b i
  have h : 0 ≤ ∑ i, p i * (b i - μ)^2 :=
    sum_nonneg fun i _ => mul_nonneg (hp.1 i) (sq_nonneg _)
  have e (i : Ω) : p i * (b i - μ)^2 = p i * b i ^ 2 - p i * b i * (2*μ) + p i * μ^2 := by ring
  simp_rw [e, sum_add_distrib, sum_sub_distrib, ← sum_mul, hp.2] at h
  unfold μ at h
  linarith

theorem erased_bit_bias {p : Ω → ℝ} (hp : Law p) (predict : Ω → Cube d → Bool)
    (w : Ω → Cube d)
    (h : ∑ i, p i * coeff (fun s => signBit (predict i s)) (w i) ^ 2 ≤ 0.001) :
    |∑ i, p i * coeff (fun s => signBit (predict i s)) (w i)| ≤ 0.04 := by
  have u := (squared_bias_success hp
    (fun i => coeff (fun s => signBit (predict i s)) (w i))).trans h
  rw [abs_le]
  constructor <;> nlinarith

theorem bin_accuracy {L Δ err : ℝ} (hl : 0 < L) (hd : Δ ≤ L) (he : err ≤ 0.001) :
    err + Δ / (1000*L) ≤ 0.002 := by
  have : Δ / (1000*L) ≤ 0.001 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  linarith

theorem bin_recovery (x u M : ℤ) (hm : 0 < M) :
    |x - ((x + u) / M * M - u)| < M := by
  rw [show x - ((x + u) / M * M - u) = (x + u) % M by
    rw [Int.emod_def]; ring, abs_of_nonneg (Int.emod_nonneg _ hm.ne')]
  exact Int.emod_lt_of_pos _ hm

lemma average_abs {p : Ω → ℝ} (hp : Law p) {f : Ω → ℝ} {a : ℝ}
    (h : ∀ i, |f i| ≤ a) : |∑ i, p i * f i| ≤ a := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have u := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (h i) (hp.1 i)
  simpa [abs_mul, abs_of_nonneg (hp.1 _), ← sum_mul, hp.2] using u

def pairTest (p q : Ω → ℝ) (D : Ω → Ω → ℝ) := ∑ i, p i * ∑ j, q j * D i j

/-- Insert the double-erasure distribution between the two orientations. -/
theorem orientation_hybrid {p₀ p₁ : Ω → ℝ} (hp : Law p₁) (D : Ω → Ω → ℝ)
    (h₀ : ∀ j, |(∑ i, p₀ i * D i j) - ∑ i, p₁ i * D i j| ≤ 0.001)
    (h₁ : ∀ i, |(∑ j, p₁ j * D i j) - ∑ j, p₀ j * D i j| ≤ 0.001) :
    |pairTest p₀ p₁ D - pairTest p₁ p₀ D| ≤ 0.002 := by
  have swap (p : Ω → ℝ) : pairTest p p₁ D = ∑ j, p₁ j * ∑ i, p i * D i j := by
    simp only [pairTest, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have a : |pairTest p₀ p₁ D - pairTest p₁ p₁ D| ≤ 0.001 := by
    rw [swap, swap]
    simpa only [mul_sub, sum_sub_distrib] using average_abs hp h₀
  have b : |pairTest p₁ p₁ D - pairTest p₁ p₀ D| ≤ 0.001 := by
    simpa only [pairTest, mul_sub, sum_sub_distrib] using average_abs hp h₁
  exact (abs_sub_le _ (pairTest p₁ p₁ D) _).trans (by linarith)

/-- The survivor record includes its true bit, the orientation and the past.
Fixing that entire record reduces each conditional test to an erased-bit test. -/
theorem chosen_input_bias {S V : Type} [Fintype S] {p : S → ℝ} (hp : Law p)
    (q : Ω → ℝ) (erased : Ω → Bool) (view : Ω → V) (chosen : S → Bool)
    (h : ∀ g : V → Bool, |∑ j, q j * (signBit (erased j) * signBit (g (view j)))| ≤ 0.04)
    (test : S → Bool → V → Bool) :
    |∑ i, p i * ∑ j, q j *
      (signBit (erased j) * signBit (test i (chosen i) (view j)))| ≤ 0.04 :=
  average_abs hp fun i => h (test i (chosen i))

def ciphertext (x A : Bool → Bool) (c C i : Bool) := x i ^^ A (i ^^ (c ^^ C))

theorem chosen_input_correct (x A : Bool → Bool) (c C B : Bool) :
    (ciphertext x A c C c ^^ B = x c ↔ B = A C) ∧
    ciphertext x A c C (!c) = (x (!c) ^^ A (!C)) := by
  cases c <;> cases C <;> cases B <;> cases h : A true <;> cases k : A false <;>
    simp [ciphertext, h, k]

/-- A fair mask hides the unchosen plaintext even with the chosen side fixed. -/
theorem fair_mask (test : Bool → ℝ) (x y : Bool) :
    ∑ b, test (x ^^ b) = ∑ b, test (y ^^ b) := by
  cases x <;> cases y <;> simp [add_comm]

/-! ## Sharing and recursive amplification -/

def shares (x a b : Bool) : Fin 3 → Bool := ![a, b, x ^^ a ^^ b]

def parity (v : Fin 3 → Bool) := v 0 ^^ v 1 ^^ v 2

theorem share_correct (x a b : Bool) : parity (shares x a b) = x := by decide +revert

/-- For any missing position, the other two shares are uniform. The test can
ignore either of the remaining entries, covering every smaller subset too. -/
theorem strict_subset_parity (x : Bool) (j : Fin 3) (test : Bool → Bool → ℝ) :
    (∑ a, ∑ b, test (shares x a b (j+1)) (shares x a b (j+2))) =
      ∑ a, ∑ b, test a b := by
  fin_cases j <;> cases x <;> norm_num [shares, Fin.add_def] <;> ring

def selectShare (x₀ x₁ : Bool) (u c : Fin 3 → Bool) (j : Fin 3) :=
  u j ^^ (c j && (x₀ ^^ x₁))

theorem choice_share_correct (x₀ x₁ a b : Bool) (c : Fin 3 → Bool) :
    selectShare x₀ x₁ (shares x₀ a b) c =
      shares (if parity c then x₁ else x₀) (a ^^ (c 0 && (x₀ ^^ x₁)))
        (b ^^ (c 1 && (x₀ ^^ x₁))) := by
  funext j
  fin_cases j <;> simp [selectShare, shares, parity]
  generalize c 0 = i
  generalize c 1 = k
  generalize c 2 = l
  decide +revert

theorem choice_share_uniform (x₀ x₁ : Bool) (c : Fin 3 → Bool) (test : (Fin 3 → Bool) → ℝ) :
    (∑ a, ∑ b, test (selectShare x₀ x₁ (shares x₀ a b) c)) =
      ∑ a, ∑ b, test (shares (if parity c then x₁ else x₀) a b) := by
  simp_rw [choice_share_correct]
  generalize (c 0 && (x₀ ^^ x₁)) = i
  generalize (c 1 && (x₀ ^^ x₁)) = j
  cases i <;> cases j <;> simp <;> ring

/-- If the model tests cannot improve their squared-loss objective, the
replacement sample has the necessary accuracy against every Boolean test. -/
theorem model_test_gap (p H h : Ω → ℝ) (D : Ω → Bool → ℝ) {τ : ℝ}
    (hstop : |∑ i, p i * ((H i - h i) * ((D i true - D i false)/2))| ≤ τ) :
    |(∑ i, p i * ((1+H i)/2 * D i true + (1-H i)/2 * D i false)) -
      ∑ i, p i * ((1+h i)/2 * D i true + (1-h i)/2 * D i false)| ≤ τ := by
  rw [← sum_sub_distrib]
  refine le_trans (le_of_eq (congrArg abs ?_)) hstop
  exact sum_congr rfl fun _ _ => by ring

theorem model_energy_drop {p : Ω → ℝ} (hp : Law p) (H h f next : Ω → ℝ)
    {τ : ℝ} (ht : 0 < τ) (hf : ∀ i, |f i| ≤ 1)
    (hclip : ∀ i, (H i - next i)^2 ≤ (H i - (h i + τ*f i))^2)
    (gain : τ < ∑ i, p i * ((H i - h i)*f i)) :
    (∑ i, p i * (H i - next i)^2) < (∑ i, p i * (H i - h i)^2) - τ^2 := by
  have point (i : Ω) : p i * (H i - next i)^2 ≤
      p i * (H i - h i)^2 - 2*τ * (p i * ((H i - h i)*f i)) + p i * τ^2 := by
    have e : f i ^ 2 ≤ 1 := by
      simpa using sq_le_sq.mpr (by simpa using hf i : |f i| ≤ |(1:ℝ)|)
    have h₁ := mul_le_mul_of_nonneg_left (hclip i) (hp.1 i)
    linarith [mul_le_mul_of_nonneg_left e (show 0 ≤ p i * τ^2 from
      mul_nonneg (hp.1 i) (sq_nonneg _))]
  have h₁ := sum_le_sum (s := univ) fun i _ => point i
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, hp.2] at h₁
  linarith [mul_lt_mul_of_pos_left gain ht]

def majority (a b c : Bool) := (a && b) || (a && c) || (b && c)

theorem majority_errors (x a b c : Bool) :
    (majority a b c ^^ x) = majority (a ^^ x) (b ^^ x) (c ^^ x) := by decide +revert

def markWeight (p : ℝ) (b : Bool) := if b then p else 1-p

def tripleRisk (p q r : ℝ) (bad : Bool → Bool → Bool → Bool) : ℝ :=
  ∑ a, ∑ b, ∑ c, if bad a b c then markWeight p a * markWeight q b * markWeight r c else 0

/-- Independent children may have different error rates at fixed inputs. -/
theorem triple_bounds {p q r u : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hp' : p ≤ u) (hq' : q ≤ u) (hr' : r ≤ u) (h1 : r ≤ 1) :
    tripleRisk p q r (fun a b c => a || b || c) ≤ 3*u ∧
    tripleRisk p q r (fun a b c => a && b && c) ≤ u^3 ∧
    tripleRisk p q r majority ≤ 3*u^2 := by
  have pq := mul_le_mul hp' hq' hq (hp.trans hp')
  have pr := mul_le_mul hp' hr' hr (hp.trans hp')
  have qr := mul_le_mul hq' hr' hr (hp.trans hp')
  have h := mul_nonneg (mul_nonneg hp hq) hr
  have h' := mul_le_mul pq hr' hr (mul_self_nonneg _)
  norm_num [tripleRisk, majority, markWeight]
  refine ⟨?_, ?_, ?_⟩
  · linarith [mul_nonneg hp hr, mul_nonneg hq hr,
      mul_nonneg (mul_nonneg hp hq) (sub_nonneg.mpr h1)]
  · linarith
  · linarith

structure Bounds where
  p : ℝ
  q : ℝ
  r : ℝ

def messageSharing (b : Bounds) : Bounds := ⟨3*b.p, b.q^3, 3*b.r⟩
def choiceSharing (b : Bounds) : Bounds := ⟨b.p^3, 3*b.q, 3*b.r⟩
def correctErrors (b : Bounds) : Bounds := ⟨3*b.p, 3*b.q, 3*b.r^2⟩
def amplify (b : Bounds) := correctErrors (choiceSharing (messageSharing b))

theorem amplification_step (b : Bounds) :
    amplify b = ⟨81*b.p^3, 9*b.q^3, 243*b.r^2⟩ := by
  unfold amplify correctErrors choiceSharing messageSharing
  congr 1 <;> ring

def initial : Bounds := ⟨0.003, 0.041, 0.002⟩

def levels : ℕ → Bounds
  | 0 => initial
  | t+1 => amplify (levels t)

def rate (t : ℕ) : ℝ := (1/2:ℝ)^(2^t : ℕ)

theorem rate_half (t : ℕ) : 0 < rate t ∧ rate t ≤ 1/2 := by
  unfold rate
  exact ⟨by positivity, pow_le_of_le_one (by norm_num) (by norm_num) (by positivity)⟩

theorem amplification_decay (t : ℕ) :
    0 ≤ 9*(levels t).p ∧ 9*(levels t).p < rate t ∧
    0 ≤ 3*(levels t).q ∧ 3*(levels t).q < rate t ∧
    0 ≤ 243*(levels t).r ∧ 243*(levels t).r < rate t := by
  induction t with
  | zero => norm_num [levels, initial, rate]
  | succ t ih =>
    obtain ⟨hp, hp', hq, hq', hr, hr'⟩ := ih
    have hu := (rate_half t).2
    have cube {x : ℝ} (h : 0 ≤ x) (h' : x < rate t) : x^3 < rate (t+1) := by
      have e : rate (t+1) = rate t ^ 2 := by unfold rate; rw [pow_succ 2 t, pow_mul]
      rw [e]
      exact lt_of_le_of_lt (by nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1-x by linarith)] :
        x^3 ≤ x^2) (pow_lt_pow_left₀ h' h (by decide))
    have s : (243*(levels t).r)^2 < rate (t+1) := by
      rw [show rate (t+1) = rate t ^ 2 by unfold rate; rw [pow_succ 2 t, pow_mul]]
      exact pow_lt_pow_left₀ hr' hr (by decide)
    rw [levels, amplification_step]
    have p : 0 ≤ (levels t).p := by linarith
    have q : 0 ≤ (levels t).q := by linarith
    refine ⟨by positivity, ?_, by positivity, ?_, by positivity, ?_⟩
    · linarith [cube hp hp']
    · linarith [cube hq hq']
    · linarith

def depth (κ : ℕ) := (Nat.log 2 κ).succ
def leaves (t : ℕ) := 27^t

theorem polynomial_overhead (κ : ℕ) :
    leaves (depth κ) ≤ (2*(κ+1))^5 ∧ rate (depth κ) < (1/2:ℝ)^κ := by
  have hl : 2^Nat.log 2 κ ≤ κ+1 := by
    by_cases h : κ = 0
    · simp [h]
    · exact (Nat.pow_log_le_self 2 h).trans (Nat.le_succ _)
  constructor
  · calc
      _ ≤ (2^5)^depth κ := Nat.pow_le_pow_left (by decide) _
      _ = (2^depth κ)^5 := by rw [← pow_mul, Nat.mul_comm, pow_mul]
      _ ≤ _ := Nat.pow_le_pow_left (by unfold depth; rw [pow_succ]; omega) _
  · exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num)
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) κ)

/-- Mark the deterministic component with probability |h|, otherwise use
a fresh fair bit. This reproduces the specified conditional sign mean. -/
theorem mark_mixture (h : ℝ) (hh : |h| ≤ 1) :
    0 ≤ 1 - |h| ∧ |h| * (if 0 ≤ h then 1 else 0) + (1 - |h|)/2 = (1+h)/2 := by
  refine ⟨sub_nonneg.mpr hh, ?_⟩
  split
  next h' => rw [abs_of_nonneg h']; ring
  next h' => rw [abs_of_neg (lt_of_not_ge h')]; ring

/-- The extra sign direction at termination controls the mass of bad marks. -/
theorem mark_bound (p H h : Ω → ℝ) {b τ : ℝ}
    (predict : ∀ g : Ω → Bool, |∑ i, p i * (H i * signBit (g i))| ≤ b)
    (stop : (∑ i, p i * ((h i - H i) * signBit (decide (h i < 0)))) ≤ τ) :
    ∑ i, p i * |h i| ≤ b + τ := by
  have e (i : Ω) : p i * ((h i - H i) * signBit (decide (h i < 0))) =
      p i * |h i| - p i * (H i * signBit (decide (h i < 0))) := by
    by_cases hi : h i < 0
    · simp [signBit, hi, abs_of_neg hi]; ring
    · simp [signBit, hi, abs_of_nonneg (le_of_not_gt hi)]; ring
  simp_rw [e, sum_sub_distrib] at stop
  linarith [(abs_le.mp (predict (fun i => decide (h i < 0)))).2]

theorem leaf_bounds {p q r τ : ℝ} (hp : p ≤ 0.002 + τ) (hq : q ≤ 0.04 + τ)
    (hr : r ≤ 0.001 + 0.001) (ht : τ ≤ 0.001) :
    p ≤ initial.p ∧ q ≤ initial.q ∧ r ≤ initial.r := by
  simp only [initial]
  exact ⟨by linarith, by linarith, by linarith⟩

theorem compiler_convergence (κ : ℕ) :
    leaves (depth κ) ≤ (2*(κ+1))^5 ∧
    (levels (depth κ)).p < (1/2:ℝ)^κ ∧
    (levels (depth κ)).q < (1/2:ℝ)^κ ∧
    (levels (depth κ)).r < (1/2:ℝ)^κ := by
  obtain ⟨hl, h⟩ := polynomial_overhead κ
  obtain ⟨hp, hp', hq, hq', hr, hr'⟩ := amplification_decay (depth κ)
  exact ⟨hl, by linarith, by linarith, by linarith⟩


/-- The same convergence applies when actual risks at each stage only satisfy
upper bounds, including leaves with strictly smaller prediction biases. -/
theorem recursive_security (b : ℕ → Bounds)
    (nonneg : ∀ t, 0 ≤ (b t).p ∧ 0 ≤ (b t).q ∧ 0 ≤ (b t).r)
    (base : (b 0).p ≤ initial.p ∧ (b 0).q ≤ initial.q ∧ (b 0).r ≤ initial.r)
    (step : ∀ t, (b (t+1)).p ≤ (amplify (b t)).p ∧
      (b (t+1)).q ≤ (amplify (b t)).q ∧ (b (t+1)).r ≤ (amplify (b t)).r)
    (κ : ℕ) :
    (b (depth κ)).p < (1/2:ℝ)^κ ∧ (b (depth κ)).q < (1/2:ℝ)^κ ∧
      (b (depth κ)).r < (1/2:ℝ)^κ := by
  have bound (t : ℕ) : (b t).p ≤ (levels t).p ∧ (b t).q ≤ (levels t).q ∧
      (b t).r ≤ (levels t).r := by
    induction t with
    | zero => exact base
    | succ t ih =>
      obtain ⟨p, q, r⟩ := nonneg t
      have s := step t
      rw [amplification_step] at s
      rw [levels, amplification_step]
      exact ⟨s.1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p ih.1 _) (by norm_num)),
        s.2.1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ q ih.2.1 _) (by norm_num)),
        s.2.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ r ih.2.2 _) (by norm_num))⟩
  obtain ⟨p, q, r⟩ := bound (depth κ)
  obtain ⟨_, hp, hq, hr⟩ := compiler_convergence κ
  exact ⟨p.trans_lt hp, q.trans_lt hq, r.trans_lt hr⟩

/-- Two replacements per leaf, one on each side of the privacy comparison. -/
theorem replacement_hybrid {N : ℕ} (a b : ℕ → ℝ) {τ η : ℝ}
    (ha : ∀ i < N, |a i - a (i+1)| ≤ τ) (hb : ∀ i < N, |b i - b (i+1)| ≤ τ)
    (h : |a N - b N| ≤ η) : |a 0 - b 0| ≤ 2*N*τ + η := by
  have aux (f : ℕ → ℝ) (hf : ∀ i < N, |f i - f (i+1)| ≤ τ) :
      |f 0 - f N| ≤ N*τ := by
    have e := sum_le_sum (s := range N) fun i hi => hf i (mem_range.mp hi)
    have s := (abs_sum_le_sum_abs _ _).trans e
    rw [sum_range_sub'] at s
    simpa using s
  have t := aux b hb
  rw [abs_sub_comm] at t
  linarith [aux a ha, abs_sub_le (a 0) (a N) (b 0), abs_sub_le (a N) (b N) (b 0)]

set_option exponentiation.threshold 401 in
/-- Concrete dimension, rounded radius, draw count and hidden-block size at
zero privacy loss. The security parameter can grow independently. -/
theorem compiler_witness :
    ∃ n L k m : ℕ, n = 2^400 ∧ L = 400 ∧ k = 10^38 * L^2 ∧ 4*m = k ∧
      0 < m ∧ (5000*k)^2 ≤ n ∧ 10^30 * (1000*L)^2 ≤ m ∧
      (400*10^19*L)^4 ≤ n ∧
      ∀ κ : ℕ, leaves (depth κ) ≤ (2*(κ+1))^5 ∧
        (levels (depth κ)).p < (1/2:ℝ)^κ ∧
        (levels (depth κ)).q < (1/2:ℝ)^κ ∧
        (levels (depth κ)).r < (1/2:ℝ)^κ := by
  refine ⟨2^400, 400, 10^38 * 400^2, 10^38 * 200^2, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_,
    compiler_convergence⟩ <;> norm_num

#print axioms quarter_power_budget
#print axioms walsh_orthogonal
#print axioms walsh_parseval
#print axioms singleton_parseval
#print axioms fourier_flip
#print axioms flip_separation
#print axioms sin_frequency
#print axioms flipped_acceptance
#print axioms difference_kernel
#print axioms small_ball_kernel
#print axioms small_ball_mass
#print axioms singleton_tail
#print axioms small_ball_fourier
#print axioms reconstruction_gap
#print axioms erasure_simulation
#print axioms erasure_accuracy
#print axioms erasure_privacy_gap
#print axioms local_to_global
#print axioms erased_value_security
#print axioms decoder_law
#print axioms coefficient_bias
#print axioms squared_bias_success
#print axioms erased_bit_bias
#print axioms bin_accuracy
#print axioms bin_recovery
#print axioms orientation_hybrid
#print axioms chosen_input_bias
#print axioms chosen_input_correct
#print axioms fair_mask
#print axioms share_correct
#print axioms strict_subset_parity
#print axioms choice_share_correct
#print axioms choice_share_uniform
#print axioms model_test_gap
#print axioms model_energy_drop
#print axioms majority_errors
#print axioms triple_bounds
#print axioms amplification_step
#print axioms rate_half
#print axioms amplification_decay
#print axioms polynomial_overhead
#print axioms mark_mixture
#print axioms mark_bound
#print axioms leaf_bounds
#print axioms compiler_convergence
#print axioms recursive_security
#print axioms replacement_hybrid
#print axioms compiler_witness

end Compiler
end
end DPTheory.Papers.TwoPartyKLBarriers

#print axioms DPTheory.Papers.TwoPartyKLBarriers.asymmetric_privacy
#print axioms DPTheory.Papers.TwoPartyKLBarriers.estimate_tail
#print axioms DPTheory.Papers.TwoPartyKLBarriers.public_count
#print axioms DPTheory.Papers.TwoPartyKLBarriers.threshold_interval_budget
#print axioms DPTheory.Papers.TwoPartyKLBarriers.posterior_mismatch
#print axioms DPTheory.Papers.TwoPartyKLBarriers.repeated_posterior_KL
#print axioms DPTheory.Papers.TwoPartyKLBarriers.forced_tree_KL
#print axioms DPTheory.Papers.TwoPartyKLBarriers.iid_KL
#print axioms DPTheory.Papers.TwoPartyKLBarriers.independent_prediction
#print axioms DPTheory.Papers.TwoPartyKLBarriers.finite_call_barrier
#print axioms DPTheory.Papers.TwoPartyKLBarriers.zero_rejected
#print axioms DPTheory.Papers.TwoPartyKLBarriers.identity_rejected
#print axioms DPTheory.Papers.TwoPartyKLBarriers.full_reveal_rejected
#print axioms DPTheory.Papers.TwoPartyKLBarriers.mismatch_witness
#print axioms DPTheory.Papers.TwoPartyKLBarriers.contraction_witness
#print axioms DPTheory.Papers.TwoPartyKLBarriers.coin_privacy
#print axioms DPTheory.Papers.TwoPartyKLBarriers.row_factor
#print axioms DPTheory.Papers.TwoPartyKLBarriers.row_cost
#print axioms DPTheory.Papers.TwoPartyKLBarriers.eight_call_exclusion
#print axioms DPTheory.Papers.TwoPartyKLBarriers.reveal_forced_budget
#print axioms DPTheory.Papers.TwoPartyKLBarriers.reveal_information_barrier
#print axioms DPTheory.Papers.TwoPartyKLBarriers.signal_mutual_information
#print axioms DPTheory.Papers.TwoPartyKLBarriers.posterior_call_barrier
#print axioms DPTheory.Papers.TwoPartyKLBarriers.contracted_exclusion
#print axioms DPTheory.Papers.TwoPartyKLBarriers.delivery_overlap
#print axioms DPTheory.Papers.TwoPartyKLBarriers.flip_tail
#print axioms DPTheory.Papers.TwoPartyKLBarriers.posterior_distance_tail
#print axioms DPTheory.Papers.TwoPartyKLBarriers.tape_interval
#print axioms DPTheory.Papers.TwoPartyKLBarriers.forced_leaf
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
  logInfo m!"TwoPartyKLBarriers automated axiom gate PASSED: {checked} declarations axiom-checked ({unsafeExempted} compiler-generated ctorIdx._impl unsafe {unsafeNoun} and {partialExempted} compiler-generated _unsafe_rec partial {partialNoun} verified and still axiom-checked); 0 custom axioms, 0 opaque declarations, 0 user partial definitions, 0 user unsafe/extern/implemented_by; all axioms ⊆ \{propext, Classical.choice, Quot.sound}."
