module

public import DPTheory
public import Mathlib.Combinatorics.SetFamily.Shatter
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
meta import Lean.Util.CollectAxioms

/-!
# Thresholds, interior points and VC-1 classes

Formalization of the main matching rates in *Exact Θ(log* N · log log* N) Sample Complexity for Private
Interior Points, Proper Thresholds, and VC-1 Classes*. The fixed-size model uses ordered
vectors and replacement adjacency. The recursive algorithm and wrappers also
use multisets and add/remove adjacency. Thresholds on `Fin N` use the
cut index in `Fin (N+1)`, so both constant functions are present. All logarithms in
real expressions are natural. `logStar` uses the least dominating binary tower.

## Results and correspondence

* Recursion depth and size invariant. `depth_bound` proves termination within
  `logStar M` steps. `size_invariant` proves the arithmetic bound for a loss of
  at most eight blocks per step. `schedule_bound` bounds the scheduled row count
  by an explicit multiple of k(1 + log k) for k = 1 + logStar M and δ = ε/k^p
  with fixed ε, β and natural p. The matching theorems below instantiate this schedule.
* Main upper bound, base case. `median_score`, `ip_private`, `ip_tail`, `ip_upper`
  and `ip_sample_bound` analyze exponential sampling by the paper's interiority score.
  The sufficient sample size here is 4 log(N/β)/ε, valid on any finite nonempty
  linear order. `IPAcc` is a success probability on each database.
* Proper learning. `learn_private`, `finite_pac`, `class_sample_bound` and
  `threshold_pac` analyze exponential sampling by negative empirical mistake count.
  `PAC` sums over all i.i.d. samples and the randomized proper output, for every
  input PMF and realizable target. The bound depends on log of the number of concepts.
  Privacy applies even to inconsistent labels. `pac_mono` relaxes the tolerances.
* Ramsey lemma. `reservoir` and `finite_ramsey` prove a finite ordered coloring
  theorem using a slightly larger base case. `ramsey_tower` allows six tower
  levels per recursion. `ramsey_fits` gives the domain comparison.
* Direct interior point criterion. `erasure_packing` uses deterministic balanced
  blocks and changes at most two blocks. `block_lower`, `ip_linear`,
  `ip_log_lower` and `ip_power_lower` give explicit replacement lower bounds.
* Two-point erasure for proper thresholds. `moment`, `threshold_erasure` and
  `threshold_block_lower` average group privacy over i.i.d. index words.
  `threshold_linear` and `threshold_power_lower` prove explicit sample bounds.
  For both tasks, with m = floor(logStar N / 16), the power bounds give
  n > (m+1) floor(log(m) min(γ,1) / log(b)) for b = 9 and 81 respectively,
  when ε ≤ 1 and δ ≤ 1/(100 n^(1+γ)). Success is 3/4, with PAC error 1/4.
* Single-database obstruction. `single_database` freezes an erased word by Ramsey
  coloring. `dual_dimension`, `column_bound`, `separating_rows` and `vc_obstruction`
  use masked i.i.d. rows and the Sauer–Shelah bound. `tower_obstruction` and
  `power_obstruction` quantify over all families on the same realizable sample.
  The latter covers 4 ≤ m ≤ logStar N / 16 and m ≤ n ≤
  (m+1) floor(log(m) min(γ,1) / log(60)), with excluded mass 1/(8m²).
  This is a variant with different constants and parameter range.
* VC-1 extension. `laminar` and `chain_identifies` prove nesting after centering
  and identification by support membership. `binary_search` builds a mistake tree
  from prefix patterns. `tree_card`, `threshold_vc`, `threshold_Ldim` and
  `vc_one_lower` give the worst-case lower bound via a concrete threshold class.
* Improper controls. `randomBits_separation` and `randomBits_private` cover
  uniform random bits. `pointwise_private` and `pointwise_error` prove pure
  privacy and the exact repeated-label error of full-cube exponential sampling.
* Multiset IP and wrappers. `bagIP_private` and `bagIP_tail` analyze exponential
  sampling. `band_substitution`, `all_sizes_private`, `padRanks_exact` and
  `band_to_replacement` transfer a size-band guarantee by inserting before deleting.
  `padded_ip_upper` instantiates the all-sizes wrapper with exponential sampling.
* Recursive mechanism. `recIP` samples the finite table of noisy comparisons by
  pushing forward independent unit-interval coordinates through inverse Laplace
  CDF formulas. `runIP` uses that table, truncated buffers, heavy nodes, branch
  depths and index-weighted lifts. `recIP_probability` verifies normalization.
  `core_card`, `depthInput_card` and `recursive_size` verify the actual size loss.
  `buffer_sync`, `buffer_ratio`, `heavyScore_change`, `heavyScore_le` and
  `heavy_stop_shift` prove local coupling facts. `recIP_base` and `recIP_base_upper`
  give the base-case law, privacy and tail bound for universes of size at most 8.
* Threshold conversion. `fromIP_private` charges four band comparisons on arbitrary
  labels. `errors_tail`, `cut_witnesses` and `fromIP_pac` give an additive failure
  term 2 exp(r − n(1 − exp(−1))α) independent of domain size. `bag_threshold_upper`
  instantiates this with exponential sampling. `uniformRow_exact`, `uniformRow_band`,
  `uniformRow_wrapper` and `row_threshold_upper` cover large slack via a uniform row.
  `row_wrapper_witness` uses 32 rows and `row_vc_threshold_witness` uses 160 examples
  on any finite threshold domain. `pure_threshold_rejected` excludes pure privacy
  at ε = 1 for the latter accuracy when N ≥ 2·3^n. `recIP_base_witness` is a
  base-case instance only.
* VC-1. `rankWindow_exact`, `rankWindow_stable` and `prefixWindow_private` handle
  descending depth ranks for any public row map and band-private IP algorithm.
  `laminar_split`, `extension_exists` and `vc_extension` use a binary split at a
  maximal trace in place of the paper's multiway list recursion. `validation_tail`
  and `vc_extension_validation` prove a proper private validation guarantee for
  a fixed nonempty version space. The list is independent of the target and law.
* The `SpecAuditWitnesses` sections include positive and impossibility instances,
  exact deterministic, zero-measure and input-independent controls. The final gate
  checks all declarations in this module.

* Depth stability. `depth_path_invariant` and `depth_stability` use the upper
  tail counts after deletion. The paired depth multisets are adjacent, and
  the paths agree at every interior depth from either side.
* Recursive utility. `lift_candidate`, `heavyDraw_exact` and `liftDraw_tail`
  justify the returning steps. The left discard inside `scoringRows` uses the
  original order explicitly. `runIP_tail` needs only a table that never stops
  on zero. `stopLaw_tail` bounds violations under the shared noise law.
  `recIP_tail` and `recIP_scheduled_accuracy` prove accuracy for every depth.
  `recIP_rows_accuracy` and `recIP_threshold_pac` transfer it to ordered samples.
  `recIP_accuracy_witness` uses depth three and the inverse-square schedule
  and excludes all input-independent laws. It proves accuracy alone.
* Privacy components. `joint_buffer_sync`, `buffer_trajectory`,
  `shiftStop_injective` and `stopping_trajectory` give an invertible buffer
  transformation on eligible source lists, a single exp(b) likelihood factor,
  and preservation of the stopping comparisons under translation.
  `liftDraw_private` and `liftDraw_stable` compare lifts. `occupied_card`
  uses pairs of records for a quadratic bound. `heavyIndex_tail`,
  `heavyIndex_private` and `heavyDraw_private` control changes of support
  by charging the two small-score tails.
* Ancestor selection. `ancestorHistogram_private`, `ancestorHistogram_tail`
  and `mappedHistogram_private` analyze a binary exponential test of the
  strict majority margin among qualifying keys. This replaces the paper's
  noisy maximum. `ancestor_exists`, `ancestorKey_unique`, `ancestorKey_present`,
  `centered_tree` and `vc_level_bound` construct and bound ancestor levels.
  `vcAncestor_private`, `vcAncestor_tail`, `prefixWindow_counts`,
  `vc_window_counts`, `prefixChoice_tail` and `missedWindow_tail` control
  the selected version space. `vcPrefix_private` transfers band privacy.
* Proper learning on two independent blocks. `recIP_vc_prefix` averages
  the missed mass guarantee over the first block. `properValidators`,
  `split_pac`, `split_private` and `recIP_vc_pac` give a proper recursive
  PAC bound and privacy transfer for any band-private depth mechanism.
  The first and last blocks are fixed by position under the i.i.d. law.

* Global recursive privacy. `noiseLaw_density` derives the Laplace density
  from the actual inverse CDF and `noiseLaw_shift` bounds translated integrals.
  `stopLaw_integral`, `recIP_integral` and `conditionalRun_succ` disintegrate
  the finite table into one shared threshold and independent level noises.
  `mixStop_compare` and `sum_coupled_cuts` compare the two branches and sum
  the injectively paired buffers. `conditionalRun_compare` inducts on public
  fuel with bounded tests ordered on interior points. It charges 4b on equal
  subproblems and 7b on neighbors. `recIP_compare` pays one further b for the
  shared threshold. The proof uses a t/10 noise cutoff and integrates the
  noisy stopping decisions directly at each level.
* Calibrated releases. `recIP_band_private`, `scheduled_privacy_loss` and
  `recIP_scheduled_private` give (ε/5, δ/1000) privacy on the size band.
  `recIP_padded_upper` gives all-sizes add/remove privacy and
  `recIP_private_upper` gives substitution privacy and accuracy at the
  scheduled size. `recIP_private_witness` uses the actual recursive law at
  depth three, δ = 1/(100 n²), and 100 n below the binary logarithm rounded
  up. It excludes all input-independent laws. `recIP_threshold_upper` and
  `recIP_vc_upper` give private proper learners with explicit sample budgets
  and failure bounds 2β and 4β respectively.
* Matching bounds. `ip_matching`, `threshold_matching` and `vc_one_matching`
  give positive explicit constant multiples of k log k above and below for
  k ≥ `rateStart`, with k = logStar N or logStar L. The upper and lower
  mechanisms use the same slack c/n^(1+γ) for any γ > 0 and 0 < c ≤ 1/100,
  and 0 < ε ≤ 1. Success is 3/4 and the learning error tolerance is 1/4.
  The VC upper sample size is uniform over all nonempty finite classes of
  VC dimension at most one and Littlestone dimension at most L.

## Scope

The lower bounds do not reproduce the paper's full parameter dependence or
leading constants. No unrestricted improper sample lower bound is inferred
from separation alone.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal BigOperators
namespace DPTheory.ThresholdsVC1
noncomputable section

def tower : ℕ → ℕ
  | 0 => 1
  | j+1 => 2 ^ tower j

theorem tower_strict : StrictMono tower :=
  strictMono_nat_of_lt_succ fun _ => Nat.lt_two_pow_self

theorem tower_exists (M : ℕ) : ∃ j, M ≤ tower j := ⟨M, tower_strict.id_le M⟩

def logStar (M : ℕ) := Nat.find (tower_exists M)

theorem logStar_le {M j : ℕ} : logStar M ≤ j ↔ M ≤ tower j :=
  ⟨fun h => (Nat.find_spec (tower_exists M)).trans (tower_strict.monotone h),
    Nat.find_min' (tower_exists M)⟩

theorem logStar_tower (j : ℕ) : logStar (tower j) = j :=
  le_antisymm (logStar_le.mpr le_rfl)
    (tower_strict.le_iff_le.mp (logStar_le.mp le_rfl))

def shrink (M : ℕ) := 1 + Nat.clog 2 M

lemma shrink_steps (j M : ℕ) (h : M ≤ 2 * tower j) : shrink^[j] M ≤ 8 := by
  induction j generalizing M with
  | zero => simp [tower] at h; simpa using h.trans (by decide : 2 ≤ 8)
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    have hc : Nat.clog 2 M ≤ tower j + 1 := by
      apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
      simpa [tower, pow_succ, Nat.mul_comm] using h
    cases j with
    | zero => simp [tower] at hc; simp [shrink]; omega
    | succ j =>
      have ht : 2 ≤ tower (j+1) := tower_strict.monotone (show 1 ≤ j+1 by omega)
      apply ih
      unfold shrink
      omega

def depth (M : ℕ) := Nat.find (show ∃ j, shrink^[j] M ≤ 8 from
  ⟨logStar M, shrink_steps _ _ (by have := logStar_le.mp (le_refl (logStar M)); omega)⟩)

theorem depth_bound (M : ℕ) : shrink^[depth M] M ≤ 8 ∧ depth M ≤ logStar M := by
  unfold depth
  exact ⟨Nat.find_spec (p := fun j => shrink^[j] M ≤ 8) _, Nat.find_min' _ (shrink_steps _ _ (by
    have := logStar_le.mp (le_refl (logStar M)); omega))⟩

theorem size_invariant {D i t n : ℕ} (hi : i < D)
    (hn : (8 * D + 2) * t ≤ n + 8 * i * t) :
    4 * t ≤ n - 6 * t ∧ (8 * (D - (i+1)) + 2) * t ≤ n - 6 * t - 2 * t := by
  have he : 8 * D + 2 = 8 * (D - (i+1)) + 2 + 8 + 8 * i := by omega
  rw [he, add_mul, add_mul] at hn
  have := Nat.mul_le_mul_right t (show 2 ≤ 8 * (D - (i+1)) + 2 by omega)
  omega

variable {n N : ℕ} {ε δ β α : ℝ}

def countRows {X : Type} (x : Fin n → X) (p : X → Prop) [DecidablePred p] :=
  (univ.filter fun i => p (x i)).card

lemma count_change {X : Type} [DecidableEq X] {x y : Fin n → X} (h : HammingAdj x y)
    (p : X → Prop) [DecidablePred p] : countRows x p ≤ countRows y p + 1 := by
  have hs : (univ.filter fun i => p (x i)) ⊆
      (univ.filter fun i => p (y i)) ∪ (univ.filter fun i => x i ≠ y i) := by
    intro i hi
    simp only [mem_union, mem_filter, mem_univ, true_and] at *
    by_cases e : x i = y i
    · exact .inl (e ▸ hi)
    · exact .inr e
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left h _))

section IP
variable {X : Type} [LinearOrder X]

def score (x : Fin n → X) (z : X) : ℝ :=
  ↑(min (countRows x (· ≤ z)) (countRows x (z ≤ ·)))

def Interior (x : Fin n → X) (z : X) : Prop :=
  (∃ i, x i ≤ z) ∧ (∃ j, z ≤ x j)

lemma score_change {x y : Fin n → X} (h : HammingAdj x y) (z : X) :
    score x z ≤ score y z + 1 := by
  unfold score
  exact_mod_cast (show min (countRows x (· ≤ z)) (countRows x (z ≤ ·)) ≤
    min (countRows y (· ≤ z)) (countRows y (z ≤ ·)) + 1 by
      have := count_change h (· ≤ z)
      have := count_change h (z ≤ ·)
      omega)

variable [Fintype X] [Nonempty X]

theorem median_score (x : Fin n → X) : (n : ℝ) / 2 ≤ optScore score x := by
  let L := fun z : X => countRows x (· ≤ z)
  let A := univ.filter fun z => n ≤ 2 * L z
  have ha : A.Nonempty := by
    let m := (univ : Finset X).max' univ_nonempty
    have hm : ∀ i, x i ≤ m := fun i => le_max' _ _ (mem_univ _)
    refine ⟨m, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    simp [L, countRows, hm]
    omega
  let z := A.min' ha
  have hl : n ≤ 2 * L z := (mem_filter.mp (min'_mem _ ha)).2
  have hr : n ≤ 2 * countRows x (z ≤ ·) := by
    by_contra! h
    let B := univ.filter fun i => ¬ z ≤ x i
    have hb : countRows x (z ≤ ·) + B.card = n := by
      simpa [countRows, B] using
        (card_filter_add_card_filter_not (s := univ) (fun i => z ≤ x i))
    obtain ⟨i, hi, hmax⟩ := exists_max_image B x (card_pos.mp (by omega))
    have hc : B.card ≤ L (x i) := card_le_card fun j hj =>
      mem_filter.mpr ⟨mem_univ _, hmax _ hj⟩
    exact (mem_filter.mp hi).2 (min'_le _ _ (mem_filter.mpr ⟨mem_univ _, by omega⟩ : x i ∈ A))
  refine le_trans ?_ (le_sup' (s := univ) (score x) (mem_univ z))
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  unfold score
  change n ≤ 2 * countRows x (· ≤ z) at hl
  exact_mod_cast (show n ≤ min (countRows x (· ≤ z)) (countRows x (z ≤ ·)) * 2 by omega)

variable [MeasurableSpace X] [MeasurableSingletonClass X]

def ip (ε : ℝ) (x : Fin n → X) := (expMechPMF score 1 ε x).toMeasure

theorem ip_private (he : 0 ≤ ε) (hd : 0 ≤ δ) :
    ProbApproxDP (ip ε : (Fin n → X) → Measure X) HammingAdj ε δ := by
  refine ⟨fun _ => by unfold ip; infer_instance, he, hd,
    (expMechPMF_pureDP zero_lt_one he ?_).approxDP⟩
  intro x y h z
  exact abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr (score_change h z),
    sub_le_iff_le_add'.mpr (score_change (hammingAdj_symm h) z)⟩

theorem ip_tail (he : 0 ≤ ε) (x : Fin n → X) :
    ip ε x {z | ¬ Interior x z} ≤
      ENNReal.ofReal (Fintype.card X * Real.exp (-(ε * n / 4))) := by
  have ht := expMechPMF_utility_tail score zero_lt_one he x (n / 2)
  rw [show ε * (n / 2 : ℝ) / (2 * 1) = ε * n / 4 by ring] at ht
  refine le_trans (measure_mono ?_) ht
  intro z hz
  change ¬ Interior x z at hz
  change score x z ≤ _
  refine le_trans ?_ (sub_nonneg.mpr (median_score x))
  by_contra! hp
  have pos : 0 < min (countRows x (· ≤ z)) (countRows x (z ≤ ·)) := by
    unfold score at hp
    exact_mod_cast hp
  obtain ⟨i, hi⟩ := card_pos.mp (lt_min_iff.mp pos).1
  obtain ⟨j, hj⟩ := card_pos.mp (lt_min_iff.mp pos).2
  exact hz ⟨⟨i, (mem_filter.mp hi).2⟩, ⟨j, (mem_filter.mp hj).2⟩⟩

def IPAcc (M : (Fin n → X) → Measure X) (β : ℝ) :=
  ∀ x, ENNReal.ofReal (1 - β) ≤ M x {z | Interior x z}

theorem ip_packing {M : (Fin n → X) → Measure X} (hp : ProbApproxDP M HammingAdj ε δ)
    (hu : IPAcc M β) :
    (Fintype.card X : ℝ) * (1 - β - (∑ j ∈ range n, Real.exp (j * ε)) * δ) ≤
      Real.exp (n * ε) := by
  let a : X := Classical.arbitrary X
  let := hp.1 (fun _ => a)
  refine packing_lower_bound_approxDP_hamming hp.2.2.2 hp.2.2.1 (fun _ => a) n
    (fun z _ => z) (fun z => ?_) (fun z => {z}) (fun z => measurableSet_singleton z)
    (fun i j hij => Set.disjoint_singleton.mpr hij) (fun z => (hu _).trans (measure_mono ?_))
  · unfold HammingDist hammingDist; exact (card_filter_le univ _).trans (by simp)
  · rintro w ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    exact le_antisymm hj hi
end IP

section Learning
variable {X H : Type} [Fintype X] [Fintype H] [Nonempty H]

def labeled (f : H → X → Bool) (t : H) (s : Fin n → X) :=
  fun i => (s i, f t (s i))

def quality (f : H → X → Bool) (s : Fin n → X × Bool) (h : H) : ℝ :=
  -(countRows s (fun a => f h a.1 ≠ a.2) : ℝ)

def learn (f : H → X → Bool) (ε : ℝ) (s : Fin n → X × Bool) : PMF H :=
  expMechPMF (quality f) 1 ε s

omit [Fintype X] in
theorem learn_private [DecidableEq X] [MeasurableSpace H] [MeasurableSingletonClass H]
    (f : H → X → Bool) (he : 0 ≤ ε) (hd : 0 ≤ δ) :
    ProbApproxDP (fun s : Fin n → X × Bool => (learn f ε s).toMeasure) HammingAdj ε δ := by
  refine ⟨fun _ => by infer_instance, he, hd, (expMechPMF_pureDP zero_lt_one he ?_).approxDP⟩
  intro x y h a
  unfold quality
  have hh (u v : Fin n → X × Bool) (hu : HammingAdj u v) :
      (countRows u (fun b => f a b.1 ≠ b.2) : ℝ) ≤
        (countRows v (fun b => f a b.1 ≠ b.2) : ℝ) + 1 := by
    exact_mod_cast count_change hu (fun b => f a b.1 ≠ b.2)
  rw [abs_le]
  constructor <;> linarith [hh x y h, hh y x (hammingAdj_symm h)]

lemma mass_one (p : PMF X) : ∑ x, (p x).toReal = 1 := by
  have h := p.tsum_coe
  rw [tsum_fintype] at h
  simpa only [ENNReal.toReal_sum (fun x _ => p.apply_ne_top x), ENNReal.toReal_one]
    using congrArg ENNReal.toReal h

def risk (p : PMF X) (g t : X → Bool) : ℝ :=
  ∑ x, if g x ≠ t x then (p x).toReal else 0

def iid (p : PMF X) (s : Fin n → X) : ℝ := ∏ i, (p (s i)).toReal

theorem iid_mass (p : PMF X) : ∑ s : Fin n → X, iid p s = 1 := by
  unfold iid
  rw [← Fintype.prod_sum (fun (_ : Fin n) (x : X) => (p x).toReal)]
  simp [mass_one]

/-- Joint probability of population error above α, expanded over the finite sample space. -/
def failure (f : H → X → Bool) (A : (Fin n → X × Bool) → PMF H)
    (p : PMF X) (t : H) (α : ℝ) : ℝ :=
  ∑ h, if α < risk p (f h) (f t) then
    ∑ s, iid p s * (A (labeled f t s) h).toReal else 0

def PAC (f : H → X → Bool) (A : (Fin n → X × Bool) → PMF H) (α β : ℝ) :=
  ∀ (p : PMF X) (t : H), failure f A p t α ≤ β

omit [Fintype X] in
lemma realizable_atom (f : H → X → Bool) (t h : H) (s : Fin n → X) :
    (learn f ε (labeled f t s) h).toReal ≤
      ∏ i, if f h (s i) ≠ f t (s i) then Real.exp (-(ε / 2)) else 1 := by
  have ht : quality f (labeled f t s) t = 0 := by simp [quality, countRows, labeled]
  have hz : 1 ≤ expPartition (ε / (2 * 1)) (quality f) (labeled f t s) := by
    unfold expPartition
    simpa [ht] using (single_le_sum
      (f := fun a => Real.exp (ε / (2 * 1) * quality f (labeled f t s) a))
      (fun a _ => Real.exp_nonneg _) (mem_univ t))
  unfold learn expMechPMF
  rw [boltzmannPMF_apply, ENNReal.toReal_ofReal (div_nonneg (Real.exp_nonneg _)
    (zero_le_one.trans hz))]
  refine (div_le_self (Real.exp_nonneg _) hz).trans (le_of_eq ?_)
  rw [← Finset.prod_filter, prod_const, ← Real.exp_natCast_mul]
  simp only [quality, countRows, labeled, mul_one]
  congr 1
  rw [mul_neg, mul_neg, mul_comm]; congr

def decay (ε : ℝ) := 1 - Real.exp (-(ε / 2))

lemma mean_atom (f : H → X → Bool) (t h : H) (p : PMF X) :
    (∑ s : Fin n → X, iid p s * (learn f ε (labeled f t s) h).toReal) ≤
      Real.exp (-(n * decay ε * risk p (f h) (f t))) := by
  let w := fun x => (p x).toReal * (if f h x ≠ f t x then Real.exp (-(ε / 2)) else 1)
  have hw : ∑ x, w x = 1 - decay ε * risk p (f h) (f t) := by
    unfold risk
    conv_rhs => lhs; rw [← mass_one p]
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    unfold w decay
    split <;> ring
  calc
    _ ≤ ∑ s : Fin n → X, ∏ i, w (s i) := by
      refine sum_le_sum fun s _ => ?_
      unfold w
      rw [prod_mul_distrib]
      exact mul_le_mul_of_nonneg_left (realizable_atom _ _ _ _)
        (prod_nonneg fun _ _ => ENNReal.toReal_nonneg)
    _ = (∑ x, w x) ^ n := by
      rw [← Fintype.prod_sum (fun (_ : Fin n) (x : X) => w x)]
      simp
    _ ≤ Real.exp (-(decay ε * risk p (f h) (f t))) ^ n := by
      refine pow_le_pow_left₀ (sum_nonneg fun x _ => ?_) ?_ _
      · unfold w; split <;> positivity
      · rw [hw]
        linarith [Real.add_one_le_exp (-(decay ε * risk p (f h) (f t)))]
    _ = _ := by rw [← Real.exp_natCast_mul]; congr 1; ring

theorem finite_pac (f : H → X → Bool) (he : 0 ≤ ε)
    (hb : Fintype.card H * Real.exp (-(n * decay ε * α)) ≤ β) :
    PAC f (learn f ε (n := n)) α β := by
  intro p t
  unfold failure
  refine le_trans ?_ hb
  rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
  refine sum_le_sum fun h _ => ?_
  split
  next hh =>
    refine (mean_atom _ _ _ _).trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
    have hd : 0 ≤ decay ε := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    exact mul_le_mul_of_nonneg_left hh.le (by positivity)
  next => exact Real.exp_nonneg _
end Learning

def threshold (a : Fin (N+1)) (x : Fin N) : Bool := decide (x.val < a.val)

theorem threshold_pac (he : 0 ≤ ε) (hd : 0 ≤ δ)
    (hb : ((N : ℝ) + 1) * Real.exp (-(n * decay ε * α)) ≤ β) :
    ProbApproxDP (fun s : Fin n → Fin N × Bool => (learn threshold ε s).toMeasure)
      HammingAdj ε δ ∧ PAC threshold (learn (threshold (N := N)) ε (n := n)) α β :=
  ⟨learn_private _ he hd, finite_pac _ he (by simpa using hb)⟩

section VC
variable {X H : Type}

/-- VC dimension at most one, expressed by exclusion of a shattered pair. -/
def VCOne (f : H → X → Bool) : Prop :=
  ∀ x y, x ≠ y → ¬ ∀ a b : Bool, ∃ h, f h x = a ∧ f h y = b

theorem threshold_vc : VCOne (threshold (N := N)) := by
  intro x y hxy h
  obtain ⟨i, hi⟩ := h true false
  obtain ⟨j, hj⟩ := h false true
  simp [threshold] at hi hj
  omega

def supportAt (f : H → X → Bool) (base : H) (x : X) : Set H :=
  {h | f h x ≠ f base x}

lemma bool_other (a b c : Bool) : a ≠ b → b ≠ c → a = c := by decide +revert

theorem laminar {f : H → X → Bool} (hv : VCOne f) (base : H) (x y : X)
    (hi : (supportAt f base x ∩ supportAt f base y).Nonempty) :
    supportAt f base x ⊆ supportAt f base y ∨
    supportAt f base y ⊆ supportAt f base x := by
  by_cases e : x = y
  · exact .inl (e ▸ Set.Subset.rfl)
  by_contra! h
  obtain ⟨u, ux, uy⟩ := Set.not_subset.mp h.1
  obtain ⟨v, vy, vx⟩ := Set.not_subset.mp h.2
  obtain ⟨w, wx, wy⟩ := hi
  simp only [supportAt, Set.mem_ofPred_eq, not_not] at ux uy vx vy wx wy
  apply hv x y e
  intro a b
  by_cases ha : f base x = a <;> by_cases hb : f base y = b
  · exact ⟨base, ha, hb⟩
  · exact ⟨v, vx.trans ha, bool_other _ _ _ vy hb⟩
  · exact ⟨u, bool_other _ _ _ ux ha, uy.trans hb⟩
  · exact ⟨w, bool_other _ _ _ wx ha, bool_other _ _ _ wy hb⟩

theorem chain_identifies {f : H → X → Bool} (hf : Function.Injective f)
    (base h g : H) (he : ∀ x, h ∈ supportAt f base x ↔ g ∈ supportAt f base x) : h = g := by
  apply hf
  funext x
  specialize he x
  simp only [supportAt, Set.mem_ofPred_eq] at he
  exact (show ∀ a b c : Bool, (a ≠ c ↔ b ≠ c) → a = b by decide) _ _ _ he

/-- A strict chain with d+1 distinct prefix patterns supports binary search. -/
def ShattersTree (f : H → X → Bool) : ℕ → Set H → Prop
  | 0, C => C.Nonempty
  | d+1, C => ∃ x, ∀ b, ShattersTree f d {h | h ∈ C ∧ f h x = b}

theorem binary_search (f : H → X → Bool) (d : ℕ) (C : Set H)
    (g : ℕ → H) (hg : ∀ j < 2 ^ d, g j ∈ C)
    (hx : ∀ i, 0 < i → i < 2 ^ d → ∃ x, ∀ j < 2 ^ d, f (g j) x = decide (i ≤ j)) :
    ShattersTree f d C := by
  induction d generalizing C g with
  | zero => exact ⟨g 0, hg 0 (by decide)⟩
  | succ d ih =>
    rw [pow_succ] at hg hx
    have hp : 0 < 2 ^ d := by positivity
    obtain ⟨x, h⟩ := hx (2 ^ d) hp (by omega)
    refine ⟨x, ?_⟩
    rintro (_ | _)
    · apply ih _ g
      · intro j hj
        exact ⟨hg j (by omega), by rw [h j (by omega)]; simp [hj]⟩
      · intro i hi he
        obtain ⟨y, hy⟩ := hx i hi (by omega)
        exact ⟨y, fun j hj => hy j (by omega)⟩
    · apply ih _ (fun j => g (2 ^ d + j))
      · intro j hj
        exact ⟨hg _ (by omega), by rw [h _ (by omega)]; simp⟩
      · intro i _ he
        obtain ⟨y, hy⟩ := hx (2 ^ d + i) (by omega) (by omega)
        exact ⟨y, fun j hj => by rw [hy _ (by omega)]; simp⟩
end VC

section Converse
variable {X H : Type} [Fintype X] [Fintype H] [Nonempty X] [Nonempty H]

omit [Nonempty H] in
lemma pac_witness {f : H → X → Bool} {A : (Fin n → X × Bool) → PMF H}
    (hu : PAC f A α β) (t : H) (p : PMF X)
    (hsep : ∀ h, h ≠ t → α < risk p (f h) (f t)) :
    ∃ s, 1 - β ≤ (A (labeled f t s) t).toReal := by
  let q := fun h => ∑ s, iid p s * (A (labeled f t s) h).toReal
  have hn : ∀ h, 0 ≤ q h := fun _ => sum_nonneg fun _ _ =>
    mul_nonneg (prod_nonneg fun _ _ => ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
  have hq : ∑ h, q h = 1 := by
    unfold q
    rw [sum_comm]
    simp_rw [← mul_sum, mass_one, mul_one]
    exact iid_mass p
  have hl : 1 ≤ failure f A p t α + q t := by
    classical
    unfold failure
    have heq : q t = ∑ h, if h = t then q h else 0 := by simp
    rw [heq]
    rw [← sum_add_distrib, ← hq]
    apply sum_le_sum
    intro h _
    by_cases e : h = t
    · subst h
      rw [ite_eq_left rfl]
      exact le_add_of_nonneg_left (by split; exact hn t; exact le_rfl)
    · rw [ite_eq_left (hsep h e), ite_eq_right e, add_zero]
  by_contra! h
  obtain ⟨s, _, hm⟩ := exists_max_image univ
    (fun s => (A (labeled f t s) t).toReal) univ_nonempty
  have hle : q t ≤ (A (labeled f t s) t).toReal := by
    calc
      _ ≤ ∑ u, iid p u * (A (labeled f t s) t).toReal :=
        sum_le_sum fun u hu' => mul_le_mul_of_nonneg_left (hm u hu')
          (prod_nonneg fun _ _ => ENNReal.toReal_nonneg)
      _ = _ := by rw [← sum_mul, iid_mass, one_mul]
  linarith [hu p t, h s]

omit [Nonempty H] in
theorem pac_packing [DecidableEq X] [MeasurableSpace H] [MeasurableSingletonClass H]
    {f : H → X → Bool} {A : (Fin n → X × Bool) → PMF H}
    (hp : ProbApproxDP (fun s => (A s).toMeasure) HammingAdj ε δ)
    (hu : PAC f A α β) (hs : ∀ t, ∃ p : PMF X, ∀ h, h ≠ t → α < risk p (f h) (f t)) :
    (Fintype.card H : ℝ) * (1 - β - (∑ j ∈ range n, Real.exp (j * ε)) * δ) ≤
      Real.exp (n * ε) := by
  have hw (t : H) : ∃ s, 1 - β ≤ (A (labeled f t s) t).toReal := by
    obtain ⟨p, h⟩ := hs t
    exact pac_witness hu t p h
  choose s h using hw
  refine packing_lower_bound_approxDP_hamming hp.2.2.2 hp.2.2.1
    (fun _ => (Classical.arbitrary X, false)) n (fun t => labeled f t (s t))
    (fun t => ?_) (fun t => {t}) (fun t => measurableSet_singleton t)
    (fun _ _ hij => Set.disjoint_singleton.mpr hij) (fun t => ?_)
  · unfold HammingDist hammingDist; exact (card_filter_le univ _).trans (by simp)
  · rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    exact (ENNReal.ofReal_le_ofReal (h t)).trans ENNReal.ofReal_toReal_le

omit [Nonempty X] [Nonempty H] [Fintype H] in
lemma two_points [DecidableEq X] (x y : X) :
    ∃ p : PMF X, ∀ g t : X → Bool, g x ≠ t x ∨ g y ≠ t y → 1/2 ≤ risk p g t := by
  let w := fun z : X => (if x = z then (1:ℝ) else 0) + (if y = z then 1 else 0)
  have hw (z) : 0 ≤ w z := by unfold w; split_ifs <;> norm_num
  have hz : ∑ z, w z = 2 := by simp [w, sum_add_distrib]; norm_num
  let p := weightedPMF w hw (by rw [hz]; norm_num)
  have ha (z) (e : z = x ∨ z = y) : (1:ℝ)/2 ≤ (p z).toReal := by
    unfold p
    rw [weightedPMF_apply, hz, ENNReal.toReal_ofReal (by have := hw z; positivity)]
    rcases e with rfl | rfl <;> unfold w <;> split_ifs <;> norm_num <;> contradiction
  refine ⟨p, fun g t e => ?_⟩
  obtain ⟨z, he, hn⟩ : ∃ z, (z = x ∨ z = y) ∧ g z ≠ t z :=
    e.elim (fun h => ⟨x, .inl rfl, h⟩) (fun h => ⟨y, .inr rfl, h⟩)
  unfold risk
  refine le_trans ?_ (single_le_sum (f := fun a => if g a ≠ t a then (p a).toReal else 0)
    (fun a _ => by split <;> positivity) (mem_univ z))
  rw [ite_eq_left hn]
  exact ha z he

theorem threshold_packing [NeZero N] {A : (Fin n → Fin N × Bool) → PMF (Fin (N+1))}
    (hp : ProbApproxDP (fun s => (A s).toMeasure) HammingAdj ε δ)
    (hu : PAC threshold A α β) (ha : α < 1/2) :
    ((N : ℝ) + 1) * (1 - β - (∑ j ∈ range n, Real.exp (j * ε)) * δ) ≤
      Real.exp (n * ε) := by
  suffices hs : ∀ t : Fin (N+1), ∃ p : PMF (Fin N),
      ∀ h, h ≠ t → α < risk p (threshold h) (threshold t) by
    simpa using pac_packing hp hu hs
  intro t
  have hn := NeZero.ne N
  obtain ⟨p, h⟩ := two_points (⟨t.val - 1, by omega⟩ : Fin N)
    ⟨min t.val (N - 1), by omega⟩
  refine ⟨p, fun a e => ha.trans_le (h _ _ ?_)⟩
  rcases lt_or_gt_of_ne e with lt | gt
  · left
    have h₁ : ¬ t.val - 1 < a.val := by omega
    have h₂ : t.val - 1 < t.val := by omega
    simp [threshold, h₁, h₂]
  · right
    have h₁ : min t.val (N-1) < a.val := by omega
    have h₂ : ¬ min t.val (N-1) < t.val := by omega
    simp only [threshold, h₁, h₂, decide_true, decide_false]; decide
end Converse

section Improper
variable {X : Type} [Fintype X] [DecidableEq X]

def flipAt (x : X) (h : X → Bool) : X → Bool :=
  fun y => if y = x then !h y else h y

def flipEquiv (x : X) : Equiv.Perm (X → Bool) :=
  Function.Involutive.toPerm (flipAt x) (by
    intro h; funext y; by_cases e : y = x <;> simp [flipAt, e])

def eventMass {Y : Type} [Fintype Y] (q : PMF Y) (P : Y → Prop) [DecidablePred P] :=
  ∑ y, if P y then (q y).toReal else 0

lemma paired_mass {Y : Type} [Fintype Y] (q : PMF Y) (P : Y → Prop) [DecidablePred P]
    (e : Equiv.Perm Y) (c : ℝ) (hc : 0 ≤ c) (hs : ∀ y, P (e y) ↔ ¬ P y)
    (hr : ∀ y, P y → (q (e y)).toReal = c * (q y).toReal) :
    eventMass q P = 1 / (1 + c) := by
  rw [eq_div_iff (by positivity : 1 + c ≠ 0), mul_add, mul_one, mul_comm _ c]
  unfold eventMass
  rw [mul_sum]
  have h : (∑ y, c * (if P y then (q y).toReal else 0)) =
      ∑ y, if P y then 0 else (q y).toReal := by
    rw [← Equiv.sum_comp e (fun y => if P y then 0 else (q y).toReal)]
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : P y
    · simp [hs, hy, hr y hy]
    · simp [hs, hy]
  rw [h, ← sum_add_distrib, ← mass_one q]
  exact sum_congr rfl fun y _ => by split <;> simp

/-- The full Boolean cube with the zero-temperature coefficient (uniform weights). -/
def randomBits (X : Type) [Fintype X] [DecidableEq X] : PMF (X → Bool) :=
  learn id 0 (Fin.elim0 : Fin 0 → X × Bool)

theorem randomBits_private [MeasurableSpace (X → Bool)] [MeasurableSingletonClass (X → Bool)] :
    ProbApproxDP (fun _ : Fin n → X × Bool => (randomBits X).toMeasure) HammingAdj 0 0 := by
  refine ⟨fun _ => by infer_instance, le_rfl, le_rfl, ?_⟩
  intro u v _ s _
  simp

theorem randomBits_separation {x y : X} (h : x ≠ y) :
    eventMass (randomBits X) (fun g => g x ≠ g y) = 1 / 2 := by
  rw [show (2 : ℝ) = 1 + 1 by norm_num]
  refine paired_mass _ _ (flipEquiv x) _ zero_le_one ?_ ?_
  · intro g
    change flipAt x g x ≠ flipAt x g y ↔ _
    cases hx : g x <;> cases hy : g y <;> simp [flipAt, hx, hy, h.symm]
  · intro g _
    simp [randomBits, learn, expMechPMF, boltzmannPMF_apply]

/-- Full-cube exponential sampling implements the pointwise randomized response control. -/
theorem pointwise_private [MeasurableSpace (X → Bool)] [MeasurableSingletonClass (X → Bool)]
    (he : 0 ≤ ε) :
    ProbApproxDP (fun s : Fin n → X × Bool => (learn id ε s).toMeasure) HammingAdj ε 0 :=
  learn_private id he le_rfl

theorem pointwise_error (s : Fin n → X × Bool) (x : X) (b : Bool)
    (hc : ∀ i, (s i).1 = x → (s i).2 = b) :
    eventMass (learn id ε s) (fun g => g x ≠ b) =
      1 / (1 + Real.exp (ε / 2 * countRows s (·.1 = x))) := by
  refine paired_mass _ _ (flipEquiv x) _ (Real.exp_nonneg _) ?_ ?_
  · intro g
    change flipAt x g x ≠ b ↔ _
    cases hx : g x <;> cases b <;> simp [flipAt, hx]
  intro g hg
  change g x ≠ b at hg
  have hq : quality id s (flipAt x g) =
      (countRows s (·.1 = x) : ℝ) + quality id s g := by
    unfold quality countRows
    simp only [id_eq, ← sum_boole, ← sum_neg_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases e : (s i).1 = x
    · have he : (!g x) = b := by cases h : g x <;> cases b <;> simp_all
      simp [flipAt, e, hc i e, he, hg]
    · simp [flipAt, e]
  change ((learn id ε s) (flipAt x g)).toReal = _
  unfold learn expMechPMF
  rw [boltzmannPMF_apply, boltzmannPMF_apply, hq, mul_one, mul_add, Real.exp_add,
    mul_div_assoc, ENNReal.ofReal_mul (Real.exp_nonneg _), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_nonneg _)]
end Improper

theorem ip_upper {X : Type} [LinearOrder X] [Fintype X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (he : 0 ≤ ε) (hd : 0 ≤ δ)
    (hb : Fintype.card X * Real.exp (-(ε * n / 4)) ≤ β) :
    ProbApproxDP (ip ε : (Fin n → X) → Measure X) HammingAdj ε δ ∧
    IPAcc (ip ε : (Fin n → X) → Measure X) β := by
  refine ⟨ip_private he hd, fun x => ?_⟩
  let B := {z | ¬ Interior x z}
  have hm : MeasurableSet B := Set.Finite.measurableSet (Set.toFinite _)
  have hc : {z | Interior x z} = Bᶜ := by ext; simp [B]
  have hp := (ip_private he hd).1 x
  rw [hc, measure_compl hm (measure_ne_top _ _), measure_univ,
    ENNReal.ofReal_sub 1 (le_trans (by positivity) hb), ENNReal.ofReal_one]
  exact tsub_le_tsub_left ((ip_tail he x).trans (ENNReal.ofReal_le_ofReal hb)) _

section SpecAuditWitnesses

theorem zero_rejected (ε δ : ℝ) :
    ¬ ProbApproxDP (fun _ : Fin n → Fin 4 => (0 : Measure (Fin 4))) HammingAdj ε δ := by
  intro h
  have he := (h.1 (fun _ => 0)).measure_univ
  simp at he

theorem exact_rejected (ε : ℝ) (hd : δ < 1)
    (f : (Fin n → Fin 4) → Fin 4) (hf : ∀ s, Interior s (f s)) :
    ¬ ProbApproxDP (fun x => Measure.dirac (f x)) HammingAdj ε δ := by
  intro hp
  have hconst {k : ℕ} {u v : Fin n → Fin 4} (h : AdjChain HammingAdj k u v) : f u = f v := by
    induction h with
    | refl => rfl
    | @step _ a b _ hab _ ih =>
      have he : f a = f b := by
        by_contra hn
        exact deterministic_not_approxDP hab hn ε hd hp.2.2.2
      exact he.trans ih
  have hw (z : Fin 4) : f (fun _ => z) = z := by
    obtain ⟨⟨_, h⟩, ⟨_, k⟩⟩ := hf (fun _ => z)
    exact le_antisymm k h
  have hh : HammingDist (fun _ : Fin n => (0 : Fin 4)) (fun _ => 1) ≤ n := by
    unfold HammingDist hammingDist; exact (card_filter_le univ _).trans (by simp)
  have he := hconst (adjChain_hammingAdj_of_hammingDist_le hh)
  rw [hw, hw] at he
  contradiction

theorem independent_ip_rejected (q : Measure (Fin 4)) [IsProbabilityMeasure q] :
    ¬ IPAcc (fun _ : Fin n → Fin 4 => q) (1/4) := by
  intro hu
  have hp : ProbApproxDP (fun _ : Fin n → Fin 4 => q) HammingAdj 0 0 :=
    ⟨fun _ => by infer_instance, le_rfl, le_rfl, fun _ _ _ _ _ => by simp⟩
  have h := ip_packing hp hu
  norm_num at h

theorem independent_threshold_rejected (q : PMF (Fin 4)) :
    ¬ PAC threshold (fun _ : Fin n → Fin 3 × Bool => q) (1/4) (1/4) := by
  intro hu
  have hp : ProbApproxDP (fun _ : Fin n → Fin 3 × Bool => q.toMeasure) HammingAdj 0 0 :=
    ⟨fun _ => by infer_instance, le_rfl, le_rfl, fun _ _ _ _ _ => by simp⟩
  have h := threshold_packing (A := fun _ => q) hp hu (by norm_num)
  norm_num at h

lemma exp_four : 4 * Real.exp (-4) ≤ 1 / 4 := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  have h : (2 : ℝ)^4 ≤ Real.exp 4 := by
    convert pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 4 using 1
    rw [← Real.exp_natCast_mul]; norm_num
  linarith

theorem ip_witness :
    ProbApproxDP (ip 1 : (Fin 16 → Fin 4) → Measure (Fin 4)) HammingAdj 1 0 ∧
    IPAcc (ip 1 : (Fin 16 → Fin 4) → Measure (Fin 4)) (1/4) := by
  apply ip_upper zero_le_one le_rfl
  norm_num
  exact exp_four

lemma pac_numerics : (3 + 1 : ℝ) * Real.exp (-((48 : ℕ) * decay 1 * (1 / 4))) ≤ 1/4 := by
  have h : 1/3 ≤ decay 1 := by
    unfold decay
    rw [Real.exp_neg]
    have he := Real.add_one_le_exp (1/2)
    have hi : (Real.exp (1/2))⁻¹ ≤ 2/3 := by
      rw [inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
      linarith
    linarith
  norm_num
  exact le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
    (by norm_num : (0:ℝ) ≤ 4)) exp_four

theorem threshold_witness :
    VCOne (threshold (N := 3)) ∧
    ProbApproxDP (fun s : Fin 48 → Fin 3 × Bool => (learn threshold 1 s).toMeasure)
      HammingAdj 1 0 ∧
    PAC threshold (learn (threshold (N := 3)) 1 (n := 48)) (1/4) (1/4) :=
  ⟨threshold_vc, threshold_pac zero_le_one le_rfl (by simpa using pac_numerics)⟩

theorem ip_lower_witness (M : (Fin 1 → Fin 4) → Measure (Fin 4))
    (hp : ProbApproxDP M HammingAdj 1 (1/100)) : ¬ IPAcc M (1/4) := by
  intro h
  have hh := ip_packing hp h
  norm_num [Finset.sum_range_one] at hh
  linarith [Real.exp_one_lt_d9]

theorem threshold_lower_witness (A : (Fin 1 → Fin 3 × Bool) → PMF (Fin 4))
    (hp : ProbApproxDP (fun s => (A s).toMeasure) HammingAdj 1 (1/100)) :
    ¬ PAC threshold A (1/4) (1/4) := by
  intro h
  have hh := threshold_packing hp h (by norm_num)
  norm_num [Finset.sum_range_one] at hh
  linarith [Real.exp_one_lt_d9]

end SpecAuditWitnesses

section Ramsey

/-- A version of the paper's recurrence starting with a zero-arity coloring. -/
def ramsey (s c : ℕ) : ℕ → ℕ
  | 0 => s
  | j+1 => let r := ramsey s c j; (r+1) * (c ^ (r ^ j)) ^ r

variable {X C : Type} [LinearOrder X] [Fintype C] [Nonempty C] {j r s : ℕ}

def appendPoint (a : Fin j → X) (x : X) : Fin (j+1) → X :=
  Fin.snoc (α := fun _ => X) a x

omit [LinearOrder X] in
@[simp] lemma append_cast (a : Fin j → X) (x : X) (i : Fin j) :
    appendPoint a x i.castSucc = a i := Fin.snoc_castSucc _ _ _

omit [LinearOrder X] in
@[simp] lemma append_last (a : Fin j → X) (x : X) :
    appendPoint a x (Fin.last j) = x := Fin.snoc_last _ _

/-- Select a prefix while preserving a reservoir on which every prefix color is constant. -/
lemma reservoir [Fintype X] (hj : 0 < j) (f : (Fin (j+1) → X) → C)
    (h : (r+1) * (Fintype.card C ^ (r ^ j)) ^ r ≤ Fintype.card X)
    (t : ℕ) (ht : t ≤ r) :
    ∃ (a : Fin t → X) (P : Finset X), StrictMono a ∧
      (r-t+1) * (Fintype.card C ^ (r ^ j)) ^ (r-t) ≤ P.card ∧
      (∀ i, ∀ z ∈ P, a i < z) ∧
      (∀ u : Fin j → Fin t, ∀ z ∈ P, ∀ w ∈ P,
        f (appendPoint (a ∘ u) z) = f (appendPoint (a ∘ u) w)) ∧
      (∀ (u : Fin j → Fin t) (k : Fin t), (∀ i, u i < k) → ∀ z ∈ P,
        f (appendPoint (a ∘ u) (a k)) = f (appendPoint (a ∘ u) z)) := by
  classical
  let B := Fintype.card C ^ (r ^ j)
  have hb : 0 < B := by unfold B; positivity
  induction t with
  | zero =>
    refine ⟨Fin.elim0, univ, fun i => Fin.elim0 i, by simpa using h,
      fun i => Fin.elim0 i, ?_, fun _ k => Fin.elim0 k⟩
    intro u
    exact Fin.elim0 (u ⟨0, hj⟩)
  | succ t ih =>
    obtain ⟨a, P, ha, hp, hall, hs, hk⟩ := ih (by omega)
    change (r-t+1)*B^(r-t) ≤ P.card at hp
    have hne : P.Nonempty := card_pos.mp (lt_of_lt_of_le (by positivity) hp)
    let z := P.min' hne
    have hz : z ∈ P := min'_mem _ _
    let a' := appendPoint a z
    let color := fun w : X => fun u : Fin j → Fin (t+1) => f (appendPoint (a' ∘ u) w)
    let d := r-(t+1)
    have hsize : Fintype.card ((Fin j → Fin (t+1)) → C) * ((d+1)*B^d) ≤
        (P.erase z).card := by
      rw [card_erase_of_mem hz, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin]
      refine le_trans (Nat.mul_le_mul_right _ (show Fintype.card C ^ ((t+1)^j) ≤ B from
        Nat.pow_le_pow_right Fintype.card_pos (Nat.pow_le_pow_left ht _))) ?_
      rw [show r-t = d+1 by unfold d; omega, pow_succ] at hp
      have hh : B * ((d+1)*B^d) + B^d*B = (d+1+1)*(B^d*B) := by ring
      have : 0 < B^d*B := by positivity
      omega
    obtain ⟨c, _, hc⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
      (fun w (_ : w ∈ P.erase z) => mem_univ (color w)) univ_nonempty (by simpa using hsize :
        (univ : Finset ((Fin j → Fin (t+1)) → C)).card * ((d+1)*B^d) ≤ (P.erase z).card)
    let Q := (P.erase z).filter fun w => color w = c
    have sub : Q ⊆ P := fun _ hw => (mem_erase.mp (mem_filter.mp hw).1).2
    refine ⟨a', Q, ?_, hc, ?_, ?_, ?_⟩
    · intro i k hik
      induction i using Fin.lastCases <;> induction k using Fin.lastCases <;>
        simp only [a', append_last, append_cast] <;> first | exact ha (Fin.castSucc_lt_castSucc_iff.mp hik) | exact hall _ _ hz | exact False.elim (not_lt_of_ge (Fin.le_last _) hik)
    · intro i w hw
      induction i using Fin.lastCases with
      | last => simpa [a'] using min'_lt_of_mem_erase_min' P hne (mem_filter.mp hw).1
      | cast i => simpa [a'] using hall i w (sub hw)
    · intro u v hv w hw
      exact congrFun ((mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm) u
    · intro u k hu w hw
      let v : Fin j → Fin t := fun i => ⟨(u i).val, by have := hu i; omega⟩
      have he : a' ∘ u = a ∘ v := by
        funext i
        exact append_cast a z (v i)
      rw [he]
      induction k using Fin.lastCases with
      | last => simpa [a'] using hs v z hz w (sub hw)
      | cast k =>
        have hv : ∀ i, v i < k := fun i => hu i
        simpa [a'] using hk v k hv w (sub hw)

theorem finite_ramsey [Fintype X] (f : (Fin j → X) → C)
    (h : ramsey s (Fintype.card C) j ≤ Fintype.card X) :
    ∃ (a : Fin s → X) (c : C), StrictMono a ∧
      ∀ u : Fin j → Fin s, StrictMono u → f (a ∘ u) = c := by
  classical
  induction j generalizing X with
  | zero =>
    let a := (univ : Finset X).orderEmbOfCardLe (show s ≤ _ by simpa [ramsey] using h)
    exact ⟨a, f Fin.elim0, a.strictMono, fun _ _ => congrArg f (Subsingleton.elim _ _)⟩
  | succ j ih =>
    by_cases hj : j = 0
    · subst j
      let g := fun x : X => f (fun _ => x)
      have hs : Fintype.card C * s ≤ Fintype.card X := by
        simp only [ramsey, pow_zero, pow_one] at h
        cases s with
        | zero => simp
        | succ s =>
          rw [mul_comm]
          exact le_trans (Nat.mul_le_mul (by omega)
            (Nat.le_self_pow (by omega : s+1 ≠ 0) _)) h
      obtain ⟨c, _, hc⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
        (fun x (_ : x ∈ univ) => mem_univ (g x)) univ_nonempty
        (show (univ : Finset C).card * s ≤ (univ : Finset X).card by simpa)
      let P := univ.filter (fun x => g x = c)
      let a := P.orderEmbOfCardLe hc
      refine ⟨a, c, a.strictMono, fun u _ => ?_⟩
      have he : a ∘ u = fun _ => a (u 0) := funext fun i => by
        rw [show i = 0 by omega]; rfl
      rw [he]
      exact (mem_filter.mp (P.orderEmbOfCardLe_mem hc (u 0))).2
    let r := ramsey s (Fintype.card C) j
    obtain ⟨a, P, ha, hp, _, _, hk⟩ := reservoir (Nat.pos_of_ne_zero hj) f
      (r := r) h r le_rfl
    obtain ⟨z, hz⟩ := card_pos.mp (show 0 < P.card by simpa using hp)
    let g := fun v : Fin j → Fin r => f (appendPoint (a ∘ v) z)
    obtain ⟨b, c, hb, hc⟩ := ih g (by rw [Fintype.card_fin])
    refine ⟨a ∘ b, c, ha.comp hb, fun u hu => ?_⟩
    let v := fun i : Fin j => u i.castSucc
    have hv : StrictMono v := fun _ _ hi => hu (Fin.castSucc_lt_castSucc_iff.mpr hi)
    have he : (a ∘ b) ∘ u = appendPoint (a ∘ (b ∘ v)) (a (b (u (Fin.last j)))) := by
      funext i
      induction i using Fin.lastCases <;> simp [v]
    rw [he, hk (b ∘ v) _ (fun i => hb (hu (Fin.castSucc_lt_last i))) _ hz]
    exact hc v hv
end Ramsey

section Erasure
variable {m K u : ℕ} [NeZero m] [NeZero K]

def gap (x : Fin (m+1) → Fin N) (i : Fin m) :=
  Set.Icc (x i.castSucc) (x i.succ)

lemma gaps_cover (x : Fin (m+1) → Fin N) (hx : StrictMono x)
    (w : Fin n → Fin (m+1)) :
    {z | Interior (x ∘ w) z} ⊆ ⋃ i, gap x i := by
  rintro z ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  let S := univ.filter fun i => x i ≤ z
  have hs : S.Nonempty := ⟨w a, mem_filter.mpr ⟨mem_univ _, ha⟩⟩
  let l := S.max' hs
  have hl : x l ≤ z := (mem_filter.mp (max'_mem S hs)).2
  have hm := NeZero.ne m
  let i : Fin m := ⟨min l.val (m-1), by omega⟩
  apply Set.mem_iUnion.mpr
  refine ⟨i, (hx.monotone (show i.castSucc ≤ l by simp [i, Fin.le_def])).trans hl, ?_⟩
  by_cases h : l < i.succ
  · by_contra! h'
    exact h.not_ge (le_max' S i.succ (mem_filter.mpr ⟨mem_univ _, h'.le⟩))
  · exact hb.trans (hx.monotone (by simp only [i, Fin.lt_def, Fin.val_succ, Fin.le_def] at *; omega))

lemma heavy_gap {M : (Fin n → Fin N) → Measure (Fin N)} (hu : IPAcc M (1/4))
    (x : Fin (m+1) → Fin N) (hx : StrictMono x) (w : Fin n → Fin (m+1)) :
    ∃ i, ENNReal.ofReal (3 / (4 * m)) ≤ M (x ∘ w) (gap x i) := by
  by_contra! h
  have hle := (hu (x ∘ w)).trans ((measure_mono (gaps_cover x hx w)).trans
    (measure_iUnion_fintype_le _ _))
  have hs : ∑ i, M (x ∘ w) (gap x i) < ∑ _ : Fin m, ENNReal.ofReal (3 / (4 * m)) :=
    ENNReal.sum_lt_sum_of_nonempty univ_nonempty (fun i _ => h i)
  have he : ∑ _ : Fin m, ENNReal.ofReal (3 / (4 * m)) = ENNReal.ofReal (1-1/4) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 1
    have hm : (m:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
    field_simp
    ring
  exact (hle.trans_lt hs).ne he.symm

def slide (i : Fin m) (k : Fin K) (j : Fin (m+1)) : Fin (m+1+2*K) :=
  ⟨if j.val < i.val then j.val else if j.val ≤ i.val+1 then j.val + 2*k.val
    else j.val + 2*K, by split_ifs <;> omega⟩

omit [NeZero m] [NeZero K] in
lemma slide_mono (i : Fin m) (k : Fin K) : StrictMono (slide i k) := by
  intro a b hab
  simp only [slide, Fin.lt_def]
  split_ifs <;> omega

omit [NeZero m] [NeZero K] in
lemma gaps_disjoint (a : Fin (m+1+2*K) → Fin N) (ha : StrictMono a) (i : Fin m) :
    Pairwise (fun k l : Fin K => Disjoint (gap (a ∘ slide i k) i) (gap (a ∘ slide i l) i)) := by
  have hd (k l : Fin K) (e : k < l) :
      Disjoint (gap (a ∘ slide i k) i) (gap (a ∘ slide i l) i) := by
    have h : slide i k i.succ < slide i l i.castSucc := by
      simp only [slide, Fin.val_succ, Fin.val_castSucc, Fin.lt_def]
      split_ifs <;> omega
    exact Set.disjoint_left.mpr fun _ hv hw => (ha h).not_ge (hw.1.trans hv.2)
  intro k l e
  exact (lt_or_gt_of_ne e).elim (hd k l) (fun h => (hd l k h).symm)

omit [NeZero m] in
lemma block_word (hn : n ≤ (m+1)*u) :
    ∃ w : Fin n → Fin (m+1), ∀ j, (univ.filter fun b => w b = j).card ≤ u := by
  let emb := (finProdFinEquiv (m := m+1) (n := u)).symm
  let a := fun b : Fin n => emb (Fin.castLE hn b)
  refine ⟨fun b => (a b).1, fun j => ?_⟩
  let S := univ.filter fun b => (a b).1 = j
  have he : Set.InjOn (fun b => (a b).2) ↑S := by
    intro b hb c hc e
    have eq : a b = a c := Prod.ext
      ((mem_filter.mp hb).2.trans (mem_filter.mp hc).2.symm) e
    exact Fin.ext (congrArg (fun i : Fin ((m+1)*u) => i.val) (emb.injective eq))
  rw [← card_image_of_injOn he]
  exact (card_le_univ _).trans (by simp)

theorem erasure_packing {M : (Fin n → Fin N) → Measure (Fin N)}
    (hp : ProbApproxDP M HammingAdj ε δ) (hu : IPAcc M (1/4))
    (hn : n ≤ (m+1)*u) (hN : ramsey (m+1+2*K) m (m+1) ≤ N) :
    (K:ℝ) * (3/(4*m) - (∑ j ∈ range (2*u), Real.exp (j * ε)) * δ) ≤
      Real.exp ((2*u : ℕ) * ε) := by
  classical
  obtain ⟨w, hw⟩ := block_word hn
  have hex (x : Fin (m+1) → Fin N) : ∃ i, StrictMono x →
      ENNReal.ofReal (3/(4*m)) ≤ M (x ∘ w) (gap x i) := by
    by_cases h : StrictMono x
    · obtain ⟨i, hi⟩ := heavy_gap hu x h w
      exact ⟨i, fun _ => hi⟩
    · exact ⟨0, fun he => (h he).elim⟩
  choose color hc using hex
  obtain ⟨a, i, ha, hi⟩ := finite_ramsey (s := m+1+2*K) color (by simpa using hN)
  let D := fun k : Fin K => (a ∘ slide i k) ∘ w
  have hd (k : Fin K) : HammingDist (D k) (D 0) ≤ 2*u := by
    have hs : (univ.filter fun b => D k b ≠ D 0 b) ⊆
        (univ.filter fun b => w b = i.castSucc) ∪ (univ.filter fun b => w b = i.succ) := by
      intro b hb
      simp only [mem_union, mem_filter, mem_univ, true_and]
      by_contra! h
      have h₁ : (w b).val ≠ i.val := fun e => h.1 (Fin.ext e)
      have h₂ : (w b).val ≠ i.val+1 := fun e => h.2 (Fin.ext e)
      apply (mem_filter.mp hb).2
      apply congrArg a
      apply Fin.ext
      simp only [slide]
      split_ifs <;> omega
    exact (card_le_card hs).trans ((card_union_le _ _).trans
      ((Nat.add_le_add (hw _) (hw _)).trans (by omega)))
  have he (k : Fin K) : ENNReal.ofReal (1 - (1 - 3/(4*m))) ≤
      M (D k) (gap (a ∘ slide i k) i) := by
    have h := hc _ (ha.comp (slide_mono i k))
    rw [hi _ (slide_mono i k)] at h
    simpa [D] using h
  have hprob := hp.1 (D 0)
  simpa using packing_lower_bound_approxDP_hamming hp.2.2.2 hp.2.2.1 (D 0) (2*u) D hd
    (fun k => gap (a ∘ slide i k) i) (fun _ => measurableSet_Icc) (gaps_disjoint a ha i) he
end Erasure

section Rates

lemma square_le_pow (a : ℕ) (ha : 4 ≤ a) : a*a ≤ 2^a := by
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ a ha ih => rw [pow_succ]; nlinarith

lemma tower_mul {d a b : ℕ} (hd : 2 ≤ d) (ha : a ≤ tower d) (hb : b ≤ tower d) :
    a*b ≤ tower (d+1) :=
  (Nat.mul_le_mul ha hb).trans (square_le_pow _ (tower_strict.monotone hd))

lemma tower_pow {d a b : ℕ} (hd : 2 ≤ d) (ha : a ≤ tower d) (hb : b ≤ tower d) :
    a^b ≤ tower (d+2) := by
  calc
    _ ≤ (2 ^ tower d)^b := Nat.pow_le_pow_left (ha.trans Nat.lt_two_pow_self.le) _
    _ = 2 ^ (tower d * b) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ tower (d+1) := Nat.pow_le_pow_right (by decide) (tower_mul hd le_rfl hb)
    _ = _ := rfl

theorem ramsey_tower {s c j d : ℕ} (hd : 2 ≤ d) (hs : s ≤ tower d)
    (hc : c ≤ tower d) (hj : j ≤ tower d) :
    ramsey s c j ≤ tower (d + 6*j) := by
  induction j with
  | zero => simpa [ramsey]
  | succ j ih =>
    let e := d + 6*j
    let r := ramsey s c j
    have hr : r ≤ tower e := ih (by omega)
    have hde : tower d ≤ tower e := tower_strict.monotone (by unfold e; omega)
    have he : 2 ≤ e := by unfold e; omega
    have h1 := tower_pow he hr (hj.trans hde)
    have h2 := tower_pow (show 2 ≤ e+2 by omega)
      ((hc.trans hde).trans (tower_strict.monotone (show e ≤ e+2 by omega))) h1
    have h3 : r+1 ≤ tower (e+4) := (Nat.succ_le_of_lt (lt_of_le_of_lt hr
      (tower_strict (show e < e+4 by omega))))
    rw [show d+6*(j+1) = e+5+1 by unfold e; omega]
    change (r+1)*(c^(r^j))^r ≤ _
    rw [← pow_mul, ← pow_succ]
    exact tower_mul (by omega) (h3.trans (tower_strict.monotone (by omega)))
      (h2.trans (tower_strict.monotone (by omega)))

theorem ramsey_fits {m u : ℕ} (hm : 2 ≤ m) (hu : u ≤ m)
    (hk : 16*m ≤ logStar N) :
    ramsey (m+1+2*(2*m*9^u+1)) m (m+1) ≤ N := by
  let d := m+3
  have hd : 2 ≤ d := by unfold d; omega
  have ht : 9 ≤ tower d := le_trans (show 9 ≤ tower 3 by decide)
    (tower_strict.monotone (by unfold d; omega))
  have htm : m+1 ≤ tower d := le_trans (by unfold d; omega : m+1 ≤ d) (tower_strict.id_le d)
  have he := tower_pow hd ht (show u ≤ tower d by omega)
  have hf : 2*m ≤ tower (d+1) := tower_mul hd (by omega) (by omega)
  have hg : 2*m*9^u ≤ tower (d+2+1) :=
    tower_mul (by omega) (hf.trans (tower_strict.monotone (by omega))) he
  have hl : tower d ≤ tower (d+2+1) := tower_strict.monotone (by omega)
  have hs : m+1+2*(2*m*9^u+1) ≤ tower (d+2+1+1) := by
    refine le_trans ?_ (tower_mul (by omega) (show 5 ≤ tower (d+2+1) by omega) le_rfl)
    change m+1+2*(2*m*9^u+1) ≤ 5*tower (d+2+1)
    omega
  have hx : tower d ≤ tower (d+2+1+1) := tower_strict.monotone (by omega)
  refine (ramsey_tower (by omega) hs (show m ≤ _ by omega) (show m+1 ≤ _ by omega)).trans ?_
  by_contra! h
  have := logStar_le.mpr h.le
  unfold d at *
  omega

lemma group_cost (u : ℕ) :
    Real.exp ((2*u : ℕ) * (1:ℝ)) ≤ 9^u ∧
    (∑ j ∈ range (2*u), Real.exp (j * (1:ℝ))) ≤ 9^u := by
  have he : Real.exp ((2*u : ℕ) * (1:ℝ)) ≤ 9^u := by
    rw [Real.exp_natCast_mul, pow_mul]
    exact pow_le_pow_left₀ (by positivity)
      (by nlinarith [Real.exp_one_lt_three, Real.exp_pos 1] : Real.exp 1 ^ 2 ≤ 9) _
  refine ⟨he, ?_⟩
  rw [group_privacy_delta_closed_form one_ne_zero]
  have h := Real.exp_one_gt_two
  rw [div_le_iff₀ (by linarith : 0 < Real.exp 1 - 1)]
  nlinarith [show (0:ℝ) ≤ 9^u by positivity]

theorem block_lower {m u : ℕ} {M : (Fin n → Fin N) → Measure (Fin N)}
    (hp : ProbApproxDP M HammingAdj ε δ) (ha : IPAcc M (1/4)) (he : ε ≤ 1)
    (hm : 2 ≤ m) (hu : u ≤ m) (hk : 16*m ≤ logStar N)
    (hd : (9:ℝ)^u * δ ≤ 1/(4*m)) : (m+1)*u < n := by
  by_contra! hn
  let : NeZero m := ⟨by omega⟩
  have hp' : ProbApproxDP M HammingAdj 1 δ :=
    ⟨hp.1, zero_le_one, hp.2.2.1, hp.2.2.2.mono he le_rfl⟩
  have h := erasure_packing hp' ha hn (ramsey_fits hm hu hk)
  have hδ := hp.2.2.1
  have hs := (mul_le_mul_of_nonneg_right (group_cost u).2 hδ).trans hd
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hl : 1/(2*(m:ℝ)) ≤ 3/(4*m) -
      (∑ j ∈ range (2*u), Real.exp (j * (1:ℝ))) * δ := by
    have hh : 1/(2*(m:ℝ)) = 3/(4*m) - 1/(4*m) := by field_simp; ring
    rw [hh]
    exact sub_le_sub_left hs _
  have hb := (mul_le_mul_of_nonneg_left hl
    (Nat.cast_nonneg (α := ℝ) (2*m*9^u+1))).trans (h.trans (group_cost u).1)
  rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)] at hb
  push_cast at hb
  linarith

theorem ip_linear {M : (Fin n → Fin N) → Measure (Fin N)}
    (hp : ProbApproxDP M HammingAdj ε δ) (ha : IPAcc M (1/4)) (he : ε ≤ 1)
    (hn : 0 < n) (hk : 32 ≤ logStar N) (hd : δ ≤ 1/(100 * (n:ℝ))) :
    logStar N / 16 ≤ n := by
  let m := logStar N / 16
  have hm : 2 ≤ m := by unfold m; omega
  have hm' : 16*m ≤ logStar N := by unfold m; omega
  have h1 : 2 ≤ n := by
    by_contra! hh
    have hne : n = 1 := by omega
    subst n
    have hN : 4 ≤ N := by
      by_contra! h
      have := logStar_le.mpr (show N ≤ tower 2 from h.le)
      omega
    let _ : NeZero N := ⟨by omega⟩
    have hb := ip_packing hp ha
    norm_num at hd hb
    have hNr : (4:ℝ) ≤ N := by exact_mod_cast hN
    nlinarith [Real.exp_le_exp.mpr he, Real.exp_one_lt_d9, mul_nonneg (sub_nonneg.mpr hNr) (sub_nonneg.mpr hd)]
  suffices m ≤ n from this
  ·
    by_contra! h
    have hl := block_lower (m := n) (u := 1) hp ha he h1 (by omega) (by omega)
    have hsmall : (9:ℝ)^1 * δ ≤ 1/(4*n) := by
      refine le_trans (mul_le_mul_of_nonneg_left hd (by norm_num)) ?_
      field_simp
      linarith
    specialize hl hsmall
    omega

theorem ip_log_lower {M : (Fin n → Fin N) → Measure (Fin N)}
    (hp : ProbApproxDP M HammingAdj ε δ) (ha : IPAcc M (1/4)) (he : ε ≤ 1)
    (hn : 0 < n) (hk : 32 ≤ logStar N) (hd : δ ≤ 1/(100 * (n:ℝ)^2)) :
    (logStar N / 16 + 1) * Nat.log 9 (logStar N / 16) < n := by
  let m := logStar N / 16
  have hm : 2 ≤ m := by unfold m; omega
  have hm' : 16*m ≤ logStar N := by unfold m; omega
  have hmn : m ≤ n := ip_linear hp ha he hn hk (hd.trans (by
    have hr : (1:ℝ) ≤ n := by exact_mod_cast hn
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith))
  apply block_lower hp ha he hm (Nat.log_le_self _ _) hm'
  have hr : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hlog : (9:ℝ)^Nat.log 9 m ≤ m := by exact_mod_cast Nat.pow_log_le_self 9 (by omega : m ≠ 0)
  refine le_trans (mul_le_mul hlog hd hp.2.2.1 (by positivity)) ?_
  have hnr : (m:ℝ) ≤ n := by exact_mod_cast hmn
  field_simp
  nlinarith
end Rates

/-- Inverse-polynomial slack with arbitrary positive exponent. -/
theorem ip_power_lower {M : (Fin n → Fin N) → Measure (Fin N)} {γ : ℝ}
    (hp : ProbApproxDP M HammingAdj ε δ) (ha : IPAcc M (1/4)) (he : ε ≤ 1)
    (hn : 0 < n) (hk : 32 ≤ logStar N) (hg : 0 < γ)
    (hd : δ ≤ 1/(100 * (n:ℝ)^(1+γ))) :
    let m := logStar N / 16
    (m+1) * ⌊Real.log m * min γ 1 / Real.log 9⌋₊ < n := by
  intro m
  have hm : 2 ≤ m := by unfold m; omega
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hr : (0:ℝ) < m := by linarith
  rw [Real.rpow_add (by positivity : (0:ℝ) < n), Real.rpow_one] at hd
  have hmn : m ≤ n := by
    apply ip_linear hp ha he hn hk
    refine hd.trans (one_div_le_one_div_of_le (by positivity) ?_)
    have := Real.one_le_rpow hn1 hg.le
    nlinarith
  let u := ⌊Real.log m * min γ 1 / Real.log 9⌋₊
  have h9 : 0 < Real.log 9 := Real.log_pos (by norm_num)
  have hx : 0 ≤ Real.log m := Real.log_nonneg hm1
  have hu : (9:ℝ)^u ≤ (m:ℝ)^min γ 1 := by
    have hl : (u:ℝ) ≤ Real.log m * min γ 1 / Real.log 9 := Nat.floor_le (by positivity)
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 9),
      Real.rpow_def_of_pos hr]
    apply Real.exp_le_exp.mpr
    rw [mul_comm (Real.log 9)]
    exact (le_div_iff₀ h9).mp hl
  have hum : u ≤ m := by
    have h : (9:ℝ)^u ≤ m := hu.trans ((Real.rpow_le_rpow_of_exponent_le hm1
      (min_le_right γ 1)).trans_eq (Real.rpow_one _))
    exact Nat.lt_two_pow_self.le.trans ((Nat.pow_le_pow_left (by decide : 2 ≤ 9) u).trans
      (by exact_mod_cast h))
  apply block_lower hp ha he hm hum (by unfold m; omega)
  have hmr : (m:ℝ) ≤ n := by exact_mod_cast hmn
  have hnr : (9:ℝ)^u ≤ (n:ℝ)^γ := hu.trans
    ((Real.rpow_le_rpow hr.le hmr (by positivity)).trans
      (Real.rpow_le_rpow_of_exponent_le hn1 (min_le_left _ _)))
  refine (mul_le_mul hnr hd hp.2.2.1 (by positivity)).trans ?_
  have hpos : 0 < (n:ℝ)^γ := by positivity
  field_simp
  linarith

section SpecAuditWitnesses
theorem large_ip_lower_witness
    (M : (Fin 10 → Fin (tower 144)) → Measure (Fin (tower 144)))
    (hp : ProbApproxDP M HammingAdj 1 (1/(100*10^2))) :
    ¬ IPAcc M (1/4) := by
  intro hu
  have h := ip_log_lower hp hu le_rfl (by decide) (by rw [logStar_tower]; decide)
    (by norm_num)
  rw [logStar_tower] at h
  exact (by decide : ¬ (144 / 16 + 1) * Nat.log 9 (144 / 16) < 10) h
end SpecAuditWitnesses

section Sampling
variable {X Y : Type} [Fintype X] [Fintype Y]

lemma map_average (p : PMF X) (x : X → Y) (g : Y → ℝ) :
    ∑ y, (p.map x y).toReal * g y = ∑ i, (p i).toReal * g (x i) := by
  classical
  have he (y) : (p.map x y).toReal = ∑ i, if y = x i then (p i).toReal else 0 := by
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
    · apply sum_congr rfl
      intro i _
      split <;> simp
    · intro i _
      split
      · exact p.apply_ne_top _
      · simp
  simp_rw [he, sum_mul]
  rw [sum_comm]
  simp [ite_mul]

lemma iid_map (p : PMF X) (x : X → Y) (g : (Fin n → Y) → ℝ) :
    ∑ s, iid (p.map x) s * g s = ∑ w, iid p w * g (x ∘ w) := by
  classical
  have he (y) : (p.map x y).toReal = ∑ i, if y = x i then (p i).toReal else 0 := by
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
    · apply sum_congr rfl
      intro i _
      split <;> simp
    · intro i _
      split
      · exact p.apply_ne_top _
      · simp
  have hi (s : Fin n → Y) : iid (p.map x) s =
      ∑ w, if s = x ∘ w then iid p w else 0 := by
    unfold iid
    simp_rw [he]
    rw [Fintype.prod_sum]
    apply sum_congr rfl
    intro w _
    split
    next e => simp [e]
    next e =>
      obtain ⟨i, h⟩ := Function.ne_iff.mp e
      exact prod_eq_zero (mem_univ i) (ite_eq_right h)
  simp_rw [hi, sum_mul]
  rw [sum_comm]
  simp [ite_mul]

def flat (X : Type) [Fintype X] [Nonempty X] : PMF X :=
  weightedPMF (fun _ => 1) (fun _ => zero_le_one) (by simp [Fintype.card_pos])

theorem flat_mass [Nonempty X] (x : X) : (flat X x).toReal = 1 / Fintype.card X := by
  unfold flat
  rw [weightedPMF_apply, ENNReal.toReal_ofReal (by positivity)]
  simp

lemma risk_map (p : PMF X) (x : X → Y) (g t : Y → Bool) :
    risk (p.map x) g t = risk p (g ∘ x) (t ∘ x) := by
  simpa [risk, mul_ite] using map_average p x (fun y => if g y ≠ t y then 1 else 0)
end Sampling

section ProperLower
variable {m K u : ℕ}

def middle (x : Fin (m+1) → Fin N) : Fin (N+1) :=
  (x ⟨m/2, by omega⟩).succ

def liftPoints (x : Fin (m+1) → Fin N) := fun j => (x j).castSucc

lemma middle_labels (x : Fin (m+1) → Fin N) (hx : StrictMono x) (j : Fin (m+1)) :
    threshold (middle x) (x j) = decide (j.val ≤ m/2) := by
  have he : (x j).val < (middle x).val ↔ j.val ≤ m/2 := by
    change (x j).val < (x ⟨m/2, by omega⟩).val + 1 ↔ _
    rw [Nat.lt_succ_iff]
    exact hx.le_iff_le
  simp only [threshold, he]

lemma outside_risk (hm : 4 ≤ m) (x : Fin (m+1) → Fin N) (hx : StrictMono x)
    (a : Fin (N+1)) (h : (∀ j, a.val ≤ (x j).val) ∨ ∀ j, (x j).val < a.val) :
    1/4 < risk ((flat _).map x) (threshold a) (threshold (middle x)) := by
  rw [risk_map]
  let S := univ.filter fun j => threshold a (x j) ≠ threshold (middle x) (x j)
  have hc : m/2 ≤ S.card := by
    rcases h with h | h
    · let g : Fin (m/2) → Fin (m+1) := fun i => ⟨i.val, by omega⟩
      have hg : Function.Injective g := fun i j he => Fin.ext (congrArg
        (fun z : Fin (m+1) => z.val) he)
      have hs : univ.image g ⊆ S := by
        intro z hz
        obtain ⟨i, _, rfl⟩ := mem_image.mp hz
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        have h1 : ¬ (x (g i)).val < a.val := by
          have ht : a.val ≤ (x (g i)).val := h _
          omega
        have h2 : (g i).val ≤ m/2 := i.isLt.le
        rw [middle_labels x hx]
        simp [threshold, h1, h2]
      simpa [card_image_of_injective _ hg] using card_le_card hs
    · let g : Fin (m/2) → Fin (m+1) := fun i => ⟨m/2 + 1 + i.val, by omega⟩
      have hg : Function.Injective g := by
        intro i j he
        simp [g] at he
        exact Fin.ext he
      have hs : univ.image g ⊆ S := by
        intro z hz
        obtain ⟨i, _, rfl⟩ := mem_image.mp hz
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        have h1 : (x (g i)).val < a.val := h _
        have h2 : ¬ (g i).val ≤ m/2 := by unfold g; simp; omega
        rw [middle_labels x hx]
        simp [threshold, h1, h2]
      simpa [card_image_of_injective _ hg] using card_le_card hs
  unfold risk
  simp only [Function.comp_apply, flat_mass, Fintype.card_fin, ← sum_filter, sum_const,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  change 1/4 < (S.card:ℝ) * (1 / (m+1 : ℝ))
  have hh : (m:ℝ) + 1 < 4 * (S.card:ℝ) := by
    exact_mod_cast (show m+1 < 4*S.card by omega)
  field_simp
  linarith

def training (x : Fin (m+1) → Fin N) (w : Fin n → Fin (m+1)) :=
  fun i => (x (w i), decide ((w i).val ≤ m/2))

abbrev Learner (n N : ℕ) := (Fin n → Fin N × Bool) → PMF (Fin (N+1))

def law {Y : Type} (A : (Fin n → Fin N × Bool) → PMF Y) (x : Fin (m+1) → Fin N) (a : Y) :=
  ∑ w, iid (flat _) w * (A (training x w) a).toReal

lemma law_pac (A : Learner n N) (ha : PAC threshold A (1/4) (1/4))
    (x : Fin (m+1) → Fin N) (hx : StrictMono x) :
    (∑ a, if 1/4 < risk ((flat _).map x) (threshold a) (threshold (middle x))
      then law A x a else 0) ≤ 1/4 := by
  have he (w : Fin n → Fin (m+1)) :
      labeled threshold (middle x) (x ∘ w) = training x w := by
    funext i
    simp [labeled, training, middle_labels x hx]
  specialize ha ((flat _).map x) (middle x)
  unfold failure at ha
  simp_rw [iid_map, he] at ha
  exact ha

def gapProb (A : Learner n N) (x : Fin (m+1) → Fin N) (i : Fin m) :=
  ∑ w, iid (flat _) w *
    ((A (training x w)).toMeasure (gap (liftPoints x) i)).toReal

lemma lift_mono {x : Fin (m+1) → Fin N} (h : StrictMono x) : StrictMono (liftPoints x) :=
  fun _ _ e => Fin.castSucc_lt_castSucc_iff.mpr (h e)

lemma pac_gap (hm : 4 ≤ m) (A : Learner n N) (ha : PAC threshold A (1/4) (1/4))
    (x : Fin (m+1) → Fin N) (hx : StrictMono x) :
    ∃ i, 3 / (4*m : ℝ) ≤ gapProb A x i := by
  classical
  let _ : NeZero m := ⟨by omega⟩
  let bad := fun a => 1/4 < risk ((flat _).map x) (threshold a) (threshold (middle x))
  let G := gap (liftPoints x)
  have he (i : Fin m) : gapProb A x i = ∑ a, if a ∈ G i then law A x a else 0 := by
    have hh (q : PMF (Fin (N+1))) : (q.toMeasure (G i)).toReal =
        ∑ a, if a ∈ G i then (q a).toReal else 0 := by
      rw [PMF.toMeasure_apply_fintype, ENNReal.toReal_sum]
      · apply sum_congr rfl
        intro a _
        by_cases e : a ∈ G i <;> simp [e]
      · intro a _
        by_cases e : a ∈ G i <;> simp [e, PMF.apply_ne_top]
    unfold gapProb
    change (∑ w, iid (flat _) w * ((A (training x w)).toMeasure (G i)).toReal) = _
    simp_rw [hh, mul_sum, mul_ite, mul_zero]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    by_cases h : a ∈ G i <;> simp [h, law]
  have hn (a) : 0 ≤ law A x a := sum_nonneg fun _ _ =>
    mul_nonneg (prod_nonneg fun _ _ => ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
  have ht : ∑ a, law A x a = 1 := by
    unfold law
    rw [sum_comm]
    simp_rw [← mul_sum, mass_one, mul_one]
    exact iid_mass _
  have hl : 1 ≤ (∑ a, if bad a then law A x a else 0) + ∑ i, gapProb A x i := by
    simp_rw [he]
    rw [sum_comm (f := fun i a => if a ∈ G i then law A x a else 0),
      ← sum_add_distrib]
    conv_lhs => rw [← ht]
    apply sum_le_sum
    intro a _
    have hnn (i : Fin m) (_ : i ∈ univ) : 0 ≤ if a ∈ G i then law A x a else 0 := by
      split; exact hn _; exact le_rfl
    split
    · exact le_add_of_nonneg_right (sum_nonneg hnn)
    next h =>
      have hi : Interior (liftPoints x) a := by
        by_contra e
        apply h
        apply outside_risk hm x hx
        unfold Interior at e
        rcases not_and_or.mp e with e | e
        · exact .inl fun j => (lt_of_not_ge (fun hh => e ⟨j, hh⟩)).le
        · exact .inr fun j => lt_of_not_ge (fun hh => e ⟨j, hh⟩)
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (gaps_cover _ (lift_mono hx) id hi)
      rw [zero_add]
      exact le_trans (le_of_eq (ite_eq_left (show a ∈ G i from hi)).symm)
        (single_le_sum hnn (mem_univ i))
  have hb : (∑ a, if bad a then law A x a else 0) ≤ 1/4 := law_pac A ha x hx
  by_contra! h
  have hh := sum_lt_sum_of_nonempty univ_nonempty (fun i _ => h i)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
  have hmr : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  rw [show (m:ℝ)*(3/(4*m)) = 3/4 by field_simp] at hh
  linarith

def hits (i : Fin m) (w : Fin n → Fin (m+1)) :=
  countRows w (fun z => z = i.castSucc ∨ z = i.succ)

lemma moment (i : Fin m) (hn : n ≤ (m+1)*u) :
    (∑ w : Fin n → Fin (m+1), iid (flat _) w * Real.exp (hits i w)) ≤ (60:ℝ)^u := by
  let p := flat (Fin (m+1))
  let f := fun j : Fin (m+1) => (p j).toReal *
    (if j = i.castSucc ∨ j = i.succ then Real.exp 1 else 1)
  have he (w : Fin n → Fin (m+1)) :
      iid p w * Real.exp (hits i w) = ∏ a, f (w a) := by
    unfold f
    rw [prod_mul_distrib, ← prod_filter, prod_const, ← Real.exp_natCast_mul, mul_one]
    rfl
  change (∑ w : Fin n → Fin (m+1), iid p w * _) ≤ _
  simp_rw [he]
  rw [← Fintype.prod_sum (fun (_ : Fin n) j => f j), prod_const, card_univ, Fintype.card_fin]
  let d : ℝ := 2 / ((m:ℝ)+1)
  have hf : ∑ j, f j ≤ Real.exp (4/((m:ℝ)+1)) := by
    calc
      _ ≤ ∑ j, ((p j).toReal + (if j = i.castSucc then d else 0) +
            (if j = i.succ then d else 0)) := by
        apply sum_le_sum
        intro j _
        simp only [f, p, flat_mass, Fintype.card_fin, Nat.cast_add, Nat.cast_one, d]
        split_ifs <;> first | tauto | (field_simp; linarith [Real.exp_one_lt_three])
      _ ≤ _ := by
        simp [sum_add_distrib, mass_one, d]
        convert Real.add_one_le_exp (4/((m:ℝ)+1)) using 1
        ring
  refine (pow_le_pow_left₀ (sum_nonneg (fun j _ => by unfold f; split <;> positivity)) hf n).trans ?_
  rw [← Real.exp_natCast_mul]
  have he' : (n:ℝ) ≤ ((m:ℝ)+1)*u := by exact_mod_cast hn
  calc
    _ ≤ Real.exp ((u:ℝ)*4) := Real.exp_le_exp.mpr (by field_simp; linarith)
    _ = Real.exp 4 ^ u := Real.exp_natCast_mul _ _
    _ ≤ _ := by
      apply pow_le_pow_left₀ (Real.exp_nonneg _)
      have h := pow_le_pow_left₀ (Real.exp_nonneg _) Real.exp_one_lt_d9.le 4
      rw [← Real.exp_natCast_mul] at h
      norm_num at h
      linarith

lemma sum_group {Y : Type} [MeasurableSpace Y] [MeasurableSingletonClass Y] [Fintype Y]
    {A : (Fin n → Fin N × Bool) → PMF Y} (hp : ProbApproxDP (fun s => (A s).toMeasure) HammingAdj 1 δ)
    (D : Fin K → Fin n → Fin N × Bool) (B : Fin n → Fin N × Bool)
    (d : ℕ) (hd : ∀ i, HammingDist (D i) B ≤ d)
    (E : Fin K → Set Y) (hE : Pairwise (fun i j => Disjoint (E i) (E j))) :
    ∑ i, ((A (D i)).toMeasure (E i)).toReal ≤ Real.exp d * (1 + K * δ) := by
  have hm (i) : MeasurableSet (E i) := (Set.toFinite _).measurableSet
  have ht : ∑ i, ((A B).toMeasure (E i)).toReal ≤ 1 := by
    have he := measure_iUnion (μ := (A B).toMeasure) hE hm
    rw [tsum_fintype] at he
    rw [← ENNReal.toReal_sum (fun i _ => measure_ne_top _ _), ← he]
    exact measureReal_le_one
  have hδ := hp.2.2.1
  let S := ∑ j ∈ range d, Real.exp ((j:ℝ)*1)
  have hs : S ≤ Real.exp d := by
    unfold S
    rw [group_privacy_delta_closed_form one_ne_zero, mul_one]
    rw [div_le_iff₀ (by linarith [Real.exp_one_gt_two] : 0 < Real.exp 1 - 1)]
    nlinarith [Real.exp_one_gt_two, Real.exp_pos d]
  calc
    _ ≤ ∑ i, Real.exp d * (((A B).toMeasure (E i)).toReal + δ) := by
      apply sum_le_sum
      intro i _
      have h := hp.2.2.2.group_privacy_hamming hδ d (D i) B (hd i) (E i) (hm i)
      have hr := ENNReal.toReal_mono (by finiteness) h
      rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, mul_one,
        ENNReal.toReal_ofReal (Real.exp_nonneg _), ENNReal.toReal_ofReal
          (mul_nonneg (sum_nonneg fun _ _ => Real.exp_nonneg _) hδ)] at hr
      rw [mul_add]
      exact hr.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hs hδ))
    _ ≤ _ := by
      rw [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add ht le_rfl) (Real.exp_nonneg _)

theorem threshold_erasure [NeZero K] (hm : 4 ≤ m) {A : Learner n N}
    (hp : ProbApproxDP (fun s => (A s).toMeasure) HammingAdj 1 δ)
    (ha : PAC threshold A (1/4) (1/4))
    (hn : n ≤ (m+1)*u) (hN : ramsey (m+1+2*K) m (m+1) ≤ N) :
    (K:ℝ) * (3/(4*m)) ≤ 60^u * (1 + K * δ) := by
  classical
  let _ : NeZero m := ⟨by omega⟩
  have hex (x : Fin (m+1) → Fin N) : ∃ i, StrictMono x → 3/(4*m : ℝ) ≤ gapProb A x i := by
    by_cases h : StrictMono x
    · obtain ⟨i, hi⟩ := pac_gap hm A ha x h
      exact ⟨i, fun _ => hi⟩
    · exact ⟨0, fun he => (h he).elim⟩
  choose color hc using hex
  obtain ⟨a, i, ha', hi⟩ := finite_ramsey (s := m+1+2*K) color (by simpa using hN)
  let x := fun k : Fin K => a ∘ slide i k
  have hl (k : Fin K) : 3/(4*m : ℝ) ≤ gapProb A (x k) i := by
    have h := hc _ (ha'.comp (slide_mono i k))
    rw [hi _ (slide_mono i k)] at h
    exact h
  have hd (w : Fin n → Fin (m+1)) (k : Fin K) :
      HammingDist (training (x k) w) (training (x 0) w) ≤ hits i w := by
    unfold HammingDist hammingDist hits countRows
    apply card_le_card
    intro b hb
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    by_contra! h
    have h₁ : (w b).val ≠ i.val := fun e => h.1 (Fin.ext e)
    have h₂ : (w b).val ≠ i.val+1 := fun e => h.2 (Fin.ext e)
    apply (mem_filter.mp hb).2
    have he : slide i k (w b) = slide i (0 : Fin K) (w b) := by
      apply Fin.ext
      simp only [slide]
      split_ifs <;> omega
    simp [training, x, he]
  have hδ := hp.2.2.1
  have hh := sum_le_sum (s := univ) (fun k _ => hl k)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
  refine hh.trans ?_
  unfold gapProb
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (moment i hn)
    (by positivity : (0:ℝ) ≤ 1 + K * δ))
  rw [sum_mul]
  apply sum_le_sum
  intro w _
  rw [← mul_sum, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun _ _ => ENNReal.toReal_nonneg)
  exact sum_group hp _ _ _ (hd w) _ (gaps_disjoint (fun j => (a j).castSucc)
    (fun _ _ h => Fin.castSucc_lt_castSucc_iff.mpr (ha' h)) i)
end ProperLower

theorem threshold_block_lower {m u : ℕ} {A : Learner n N}
    (hp : ProbApproxDP (fun s => (A s).toMeasure) HammingAdj ε δ)
    (ha : PAC threshold A (1/4) (1/4)) (he : ε ≤ 1) (hm : 4 ≤ m)
    (hu : 2*u+1 ≤ m) (hk : 16*m ≤ logStar N) (hd : (60:ℝ)^u * δ ≤ 3/(5*m)) :
    (m+1)*u < n := by
  by_contra! hn
  have hp' : ProbApproxDP (fun s => (A s).toMeasure) HammingAdj 1 δ :=
    ⟨hp.1, zero_le_one, hp.2.2.1, hp.2.2.2.mono he le_rfl⟩
  let K := 2*m*9^(2*u+1)+1
  have h := threshold_erasure hm hp' ha hn (ramsey_fits (by omega) hu hk)
  have hmr : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hl : 1/(8*(m:ℝ)) ≤ 3/(4*m) - (60:ℝ)^u*δ := by
    refine le_trans ?_ (sub_le_sub_left hd _)
    field_simp
    linarith
  have hb : (K:ℝ)*(1/(8*m)) ≤ 60^u := by
    have hh := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) K)
    change (K:ℝ) * _ ≤ _ * (1 + K * δ) at h
    linarith
  rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)] at hb
  unfold K at hb
  push_cast at hb
  rw [pow_succ, pow_mul] at hb
  have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 60) (by norm_num : (60:ℝ) ≤ 9^2) u
  nlinarith [mul_le_mul_of_nonneg_left hs hmr.le,
    show (0:ℝ) ≤ m * 60^u by positivity]

theorem threshold_linear {A : Learner n N}
    (hp : ProbApproxDP (fun s => (A s).toMeasure) HammingAdj ε δ)
    (ha : PAC threshold A (1/4) (1/4)) (he : ε ≤ 1)
    (hn : 0 < n) (hk : 64 ≤ logStar N) (hd : δ ≤ 1/(100 * (n:ℝ))) :
    logStar N / 16 ≤ n := by
  have hN : 100 ≤ N := by
    by_contra! h
    have := logStar_le.mpr (show N ≤ tower 4 from h.le.trans (by decide))
    omega
  have h4 : 4 ≤ n := by
    by_contra! hh
    let _ : NeZero N := ⟨by omega⟩
    have hp' : ProbApproxDP (fun s => (A s).toMeasure) HammingAdj 1 δ :=
      ⟨hp.1, zero_le_one, hp.2.2.1, hp.2.2.2.mono he le_rfl⟩
    have h := threshold_packing hp' ha (by norm_num)
    rw [group_privacy_delta_closed_form one_ne_zero, mul_one] at h
    have he3 : Real.exp n ≤ 27 := by
      have hh' : (n:ℝ) ≤ 3 := by exact_mod_cast (show n ≤ 3 by omega)
      refine (Real.exp_le_exp.mpr hh').trans ?_
      have he' := pow_le_pow_left₀ (Real.exp_nonneg _) Real.exp_one_lt_three.le 3
      rw [← Real.exp_natCast_mul] at he'
      norm_num at he'
      exact he'
    have hδ : δ ≤ 1/100 := hd.trans (by
      have : (1:ℝ) ≤ n := by exact_mod_cast hn
      apply one_div_le_one_div_of_le (by norm_num); linarith)
    have hs : (Real.exp n - 1)/(Real.exp 1 - 1) ≤ 27 := by
      rw [div_le_iff₀ (by linarith [Real.exp_one_gt_two] : 0 < Real.exp 1 - 1)]
      linarith [Real.exp_one_gt_two]
    have hx := mul_le_mul hs hδ hp.2.2.1 (by norm_num)
    have hnr : (100:ℝ) ≤ N := by exact_mod_cast hN
    nlinarith [mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (N:ℝ)+1)]
  by_contra! h
  have hl := threshold_block_lower (m := n) (u := 1) hp ha he h4 (by omega) (by omega)
  have hsmall : (60:ℝ)^1 * δ ≤ 3/(5*n) := by
    refine le_trans (mul_le_mul_of_nonneg_left hd (by norm_num)) ?_
    field_simp
    linarith
  specialize hl hsmall
  omega

theorem threshold_power_lower {A : Learner n N} {γ : ℝ}
    (hp : ProbApproxDP (fun s => (A s).toMeasure) HammingAdj ε δ) (ha : PAC threshold A (1/4) (1/4)) (he : ε ≤ 1)
    (hn : 0 < n) (hk : 64 ≤ logStar N) (hg : 0 < γ)
    (hd : δ ≤ 1/(100 * (n:ℝ)^(1+γ))) :
    let m := logStar N / 16
    (m+1) * ⌊Real.log m * min γ 1 / Real.log 81⌋₊ < n := by
  intro m
  have hm : 4 ≤ m := by unfold m; omega
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hr : (0:ℝ) < m := by linarith
  rw [Real.rpow_add (by positivity : (0:ℝ) < n), Real.rpow_one] at hd
  have hmn : m ≤ n := by
    apply threshold_linear hp ha he hn hk
    refine hd.trans (one_div_le_one_div_of_le (by positivity) ?_)
    have := Real.one_le_rpow hn1 hg.le
    nlinarith
  let u := ⌊Real.log m * min γ 1 / Real.log 81⌋₊
  have h9 : 0 < Real.log 81 := Real.log_pos (by norm_num)
  have hx : 0 ≤ Real.log m := Real.log_nonneg hm1
  have hu : (81:ℝ)^u ≤ (m:ℝ)^min γ 1 := by
    have hl : (u:ℝ) ≤ Real.log m * min γ 1 / Real.log 81 := Nat.floor_le (by positivity)
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 81),
      Real.rpow_def_of_pos hr]
    apply Real.exp_le_exp.mpr
    rw [mul_comm (Real.log 81)]
    exact (le_div_iff₀ h9).mp hl
  have hum : 2*u+1 ≤ m := by
    have h : (81:ℝ)^u ≤ m := hu.trans ((Real.rpow_le_rpow_of_exponent_le hm1
      (min_le_right γ 1)).trans_eq (Real.rpow_one _))
    have hh : 81^u ≤ m := by exact_mod_cast h
    have ht : 2^(2*u) ≤ m := by
      rw [pow_mul]
      exact (Nat.pow_le_pow_left (by decide : 2^2 ≤ 81) u).trans hh
    exact Nat.lt_two_pow_self.trans_le ht
  apply threshold_block_lower hp ha he hm hum (by unfold m; omega)
  have hmr : (m:ℝ) ≤ n := by exact_mod_cast hmn
  have hnr : (81:ℝ)^u ≤ (n:ℝ)^γ := hu.trans
    ((Real.rpow_le_rpow hr.le hmr (by positivity)).trans
      (Real.rpow_le_rpow_of_exponent_le hn1 (min_le_left _ _)))
  have h60 := (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 60) (by norm_num : (60:ℝ) ≤ 81) u).trans hnr
  refine (mul_le_mul h60 hd hp.2.2.1 (by positivity)).trans ?_
  have hpos : 0 < (n:ℝ)^γ := by positivity
  field_simp
  linarith

section Littlestone
variable {H X : Type}

theorem tree_card [Fintype H] (f : H → X → Bool) (d : ℕ) (C : Set H)
    (ht : ShattersTree f d C) : 2^d ≤ C.ncard := by
  classical
  induction d generalizing C with
  | zero =>
    rw [pow_zero]
    exact (Set.ncard_pos (Set.toFinite C)).mpr ht
  | succ d ih =>
    obtain ⟨x, hx⟩ := ht
    let B := fun b => {h | h ∈ C ∧ f h x = b}
    have hd : Disjoint (B false) (B true) := Set.disjoint_left.mpr
      fun _ h h' => Bool.false_ne_true (h.2.symm.trans h'.2)
    have he : B false ∪ B true = C := by
      ext h
      cases e : f h x <;> simp [B, e]
    rw [pow_succ, mul_two, ← he, Set.ncard_union_eq hd]
    exact Nat.add_le_add (ih _ (hx false)) (ih _ (hx true))

def LdimLE (f : H → X → Bool) (L : ℕ) : Prop :=
  ¬ ShattersTree f (L+1) Set.univ

theorem threshold_Ldim (N : ℕ) : LdimLE (threshold (N := N)) (Nat.log 2 (N+1)) := by
  intro h
  have hh := tree_card _ _ _ h
  simp at hh
  exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (N+1)).not_ge hh

theorem vc_one_lower (L : ℕ) (hk : 64 ≤ logStar L) (hn : 0 < n) (he : ε ≤ 1)
    {γ : ℝ} (hg : 0 < γ) (hd : δ ≤ 1/(100 * (n:ℝ)^(1+γ))) :
    ∃ f : Fin (L+1) → Fin L → Bool, VCOne f ∧ LdimLE f L ∧
      ∀ A : Learner n L, ProbApproxDP (fun s => (A s).toMeasure) HammingAdj ε δ →
        PAC f A (1/4) (1/4) →
        let m := logStar L / 16
        (m+1) * ⌊Real.log m * min γ 1 / Real.log 81⌋₊ < n := by
  refine ⟨threshold, threshold_vc, ?_, fun _ hp ha =>
    threshold_power_lower hp ha he hn hk hg hd⟩
  intro h
  have hh := tree_card _ _ _ h
  simp at hh
  exact Nat.lt_two_pow_self.not_ge hh
end Littlestone

section SpecAuditWitnesses

theorem large_threshold_lower_witness (A : Learner 82 (tower 1296))
    (hp : ProbApproxDP (fun s => (A s).toMeasure) HammingAdj 1 (1/(100*82^2))) :
    ¬ PAC threshold A (1/4) (1/4) := by
  intro hu
  have h := threshold_power_lower (γ := 1) hp hu le_rfl (by decide)
    (by rw [logStar_tower]; decide) zero_lt_one (by norm_num)
  rw [logStar_tower] at h
  have hlog : Real.log 81 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ) < 81)).ne'
  norm_num [div_self hlog] at h

theorem randomBits_witness :
    ProbApproxDP (fun _ : Fin 4 → Fin 3 × Bool => (randomBits (Fin 3)).toMeasure)
      HammingAdj 0 0 ∧ eventMass (randomBits (Fin 3)) (fun g => g 0 ≠ g 1) = 1/2 :=
  ⟨randomBits_private, randomBits_separation (by decide)⟩

theorem pointwise_witness :
    ProbApproxDP (fun s : Fin 4 → Fin 3 × Bool => (learn id 1 s).toMeasure) HammingAdj 1 0 ∧
      eventMass (learn id 1 (fun _ : Fin 4 => ((0 : Fin 3), true))) (fun g => g 0 ≠ true) < 1/4 := by
  refine ⟨pointwise_private zero_le_one, ?_⟩
  rw [pointwise_error _ _ _ (by simp)]
  norm_num [countRows]
  have h := pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num) (by decide : 2 ≠ 0)
  rw [← Real.exp_natCast_mul] at h
  norm_num at h
  rw [← one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith
end SpecAuditWitnesses

section OutputLaw
variable {m K u : ℕ} {η : ℝ}

abbrev Improper (n N : ℕ) := (Fin n → Fin N × Bool) → PMF (Fin N → Bool)

def AgreesPAC (A : Improper n N) : Prop :=
  ∀ (p : PMF (Fin N)) (t : Fin (N+1)),
    (∑ g, if 1/4 < risk p g (threshold t) then
      ∑ s, iid p s * (A (labeled threshold t s) g).toReal else 0) ≤ 1/4

def diff (a b : Fin N) : Set (Fin N → Bool) := {g | g a ≠ g b}

def cutEvent (x : Fin (m+1) → Fin N) (i : Fin m) :=
  diff (x i.castSucc) (x i.succ)

lemma good_cut (hm : 4 ≤ m) (x : Fin (m+1) → Fin N) (hx : StrictMono x)
    (g : Fin N → Bool)
    (h : ¬ 1/4 < risk ((flat _).map x) g (threshold (middle x))) :
    ∃ i, g ∈ cutEvent x i := by
  by_contra! hno
  have he (j : Fin (m+1)) : g (x j) = g (x 0) := by
    induction j using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have he : ¬ g (x i.castSucc) ≠ g (x i.succ) := hno i
      exact (not_not.mp he).symm.trans ih
  apply h
  rw [risk_map]
  cases hb : g (x 0) with
  | false =>
    have hh := outside_risk hm x hx 0 (.inl fun _ => Nat.zero_le _)
    rw [risk_map] at hh
    have eq : g ∘ x = threshold (N := N) 0 ∘ x := by
      funext j; simp [he, hb, threshold]
    rw [eq]; exact hh
  | true =>
    have hh := outside_risk hm x hx (Fin.last N) (.inr fun j => (x j).isLt)
    rw [risk_map] at hh
    have eq : g ∘ x = threshold (Fin.last N) ∘ x := by
      funext j; simp [he, hb, threshold]
    rw [eq]; exact hh

lemma improper_law_pac (A : Improper n N) (ha : AgreesPAC A)
    (x : Fin (m+1) → Fin N) (hx : StrictMono x) :
    (∑ a, if 1/4 < risk ((flat _).map x) a (threshold (middle x))
      then law A x a else 0) ≤ 1/4 := by
  have he (w : Fin n → Fin (m+1)) :
      labeled threshold (middle x) (x ∘ w) = training x w := by
    funext i
    simp [labeled, training, middle_labels x hx]
  specialize ha ((flat _).map x) (middle x)

  simp_rw [iid_map, he] at ha
  exact ha

def cutProb (A : Improper n N) (x : Fin (m+1) → Fin N) (i : Fin m) :=
  ∑ w, iid (flat _) w *
    ((A (training x w)).toMeasure (cutEvent x i)).toReal

lemma pac_cut (hm : 4 ≤ m) (A : Improper n N) (ha : AgreesPAC A)
    (x : Fin (m+1) → Fin N) (hx : StrictMono x) :
    ∃ i, 3 / (4*m : ℝ) ≤ cutProb A x i := by
  classical
  let _ : NeZero m := ⟨by omega⟩
  let bad := fun a => 1/4 < risk ((flat _).map x) a (threshold (middle x))
  let G := cutEvent x
  have he (i : Fin m) : cutProb A x i = ∑ a, if a ∈ G i then law A x a else 0 := by
    have hh (q : PMF (Fin N → Bool)) : (q.toMeasure (G i)).toReal =
        ∑ a, if a ∈ G i then (q a).toReal else 0 := by
      rw [PMF.toMeasure_apply_fintype, ENNReal.toReal_sum]
      · apply sum_congr rfl
        intro a _
        by_cases e : a ∈ G i <;> simp [e]
      · intro a _
        by_cases e : a ∈ G i <;> simp [e, PMF.apply_ne_top]
    unfold cutProb
    change (∑ w, iid (flat _) w * ((A (training x w)).toMeasure (G i)).toReal) = _
    simp_rw [hh, mul_sum, mul_ite, mul_zero]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    by_cases h : a ∈ G i <;> simp [h, law]
  have hn (a) : 0 ≤ law A x a := sum_nonneg fun _ _ =>
    mul_nonneg (prod_nonneg fun _ _ => ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
  have ht : ∑ a, law A x a = 1 := by
    unfold law
    rw [sum_comm]
    simp_rw [← mul_sum, mass_one, mul_one]
    exact iid_mass _
  have hl : 1 ≤ (∑ a, if bad a then law A x a else 0) + ∑ i, cutProb A x i := by
    simp_rw [he]
    rw [sum_comm (f := fun i a => if a ∈ G i then law A x a else 0),
      ← sum_add_distrib]
    conv_lhs => rw [← ht]
    apply sum_le_sum
    intro a _
    have hnn (i : Fin m) (_ : i ∈ univ) : 0 ≤ if a ∈ G i then law A x a else 0 := by
      split; exact hn _; exact le_rfl
    split
    · exact le_add_of_nonneg_right (sum_nonneg hnn)
    next h =>
      obtain ⟨i, hi⟩ := good_cut hm x hx a h
      rw [zero_add]
      exact le_trans (le_of_eq (ite_eq_left (show a ∈ G i from hi)).symm)
        (single_le_sum hnn (mem_univ i))
  have hb : (∑ a, if bad a then law A x a else 0) ≤ 1/4 := improper_law_pac A ha x hx
  by_contra! h
  have hh := sum_lt_sum_of_nonempty univ_nonempty (fun i _ => h i)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
  have hmr : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  rw [show (m:ℝ)*(3/(4*m)) = 3/4 by field_simp] at hh
  linarith

def erased [NeZero N] (x : Fin (m+1) → Fin N) (i : Fin m) (w : Fin n → Fin (m+1)) :=
  fun j => if w j = i.castSucc ∨ w j = i.succ then ((0 : Fin N), true) else training x w j

lemma erased_witness [NeZero N] (hm : 4 ≤ m) {A : Improper n N}
    (hp : ProbApproxDP (fun s => (A s).toMeasure) HammingAdj 1 δ)
    (ha : AgreesPAC A) (hn : n ≤ (m+1)*u) (hη : 0 ≤ η)
    (hsmall : 60^u * (η + δ) < 3/(4*m : ℝ))
    (x : Fin (m+1) → Fin N) (hx : StrictMono x) :
    ∃ i w, η ≤ ((A (erased x i w)).toMeasure (cutEvent x i)).toReal := by
  obtain ⟨i, hi⟩ := pac_cut hm A ha x hx
  by_contra! h
  have hδ := hp.2.2.1
  apply hsmall.not_ge
  refine hi.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (moment i hn)
    (show 0 ≤ η + δ by positivity)))
  rw [sum_mul]
  refine sum_le_sum fun w _ => ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun _ _ => ENNReal.toReal_nonneg)
  have hd : HammingDist (training x w) (erased x i w) ≤ hits i w := by
    unfold HammingDist hammingDist hits countRows
    apply card_le_card
    intro b hb
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    by_contra h'
    exact (mem_filter.mp hb).2 (by simp [erased, h'])
  have ht := hp.2.2.2.group_privacy_hamming hδ _ _ _ hd (cutEvent x i)
    (Set.toFinite _).measurableSet
  have hr := ENNReal.toReal_mono (by finiteness) ht
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, mul_one,
    ENNReal.toReal_ofReal (Real.exp_nonneg _), ENNReal.toReal_ofReal
      (mul_nonneg (sum_nonneg fun _ _ => Real.exp_nonneg _) hδ),
      group_privacy_delta_closed_form one_ne_zero, mul_one] at hr
  rw [mul_add]
  refine hr.trans (add_le_add (mul_le_mul_of_nonneg_left (h i w).le (Real.exp_nonneg _))
    (mul_le_mul_of_nonneg_right ?_ hδ))
  rw [div_le_iff₀ (by linarith [Real.exp_one_gt_two] : 0 < Real.exp 1 - 1)]
  nlinarith [Real.exp_one_gt_two, Real.exp_pos (hits i w)]

def twoSlots (i : Fin m) (a b : Fin K) (j : Fin (m+1)) : Fin (m+1+K) :=
  ⟨if j.val < i.val then j.val else if j.val = i.val then i.val + a.val
   else if j.val = i.val+1 then i.val + b.val else j.val + K, by split_ifs <;> omega⟩

lemma slots_mono (i : Fin m) {a b : Fin K} (h : a < b) : StrictMono (twoSlots i a b) := by
  intro j l e
  simp only [twoSlots, Fin.lt_def]
  split_ifs <;> omega

/-- A common realizable input, independent of the pair tested. -/
theorem single_database [NeZero N] (hm : 4 ≤ m) (hk : 2 ≤ K) {A : Improper n N}
    (hp : ProbApproxDP (fun s => (A s).toMeasure) HammingAdj ε δ)
    (he : ε ≤ 1) (ha : AgreesPAC A) (hn : n ≤ (m+1)*u) (hη : 0 ≤ η)
    (hsmall : 60^u * (η + δ) < 3/(4*m : ℝ))
    (hN : ramsey (m+1+K) (m * (m+1)^n) (m+1) ≤ N) :
    ∃ (S : Fin n → Fin N × Bool) (t : Fin (N+1)) (W : Fin K → Fin N),
      (∀ j, threshold t (S j).1 = (S j).2) ∧ StrictMono W ∧
      ∀ a b, a < b → η ≤ ((A S).toMeasure (diff (W a) (W b))).toReal := by
  classical
  let _ : NeZero m := ⟨by omega⟩
  have hp' : ProbApproxDP (fun s => (A s).toMeasure) HammingAdj 1 δ :=
    ⟨hp.1, zero_le_one, hp.2.2.1, hp.2.2.2.mono he le_rfl⟩
  have hex (x : Fin (m+1) → Fin N) : ∃ c : Fin m × (Fin n → Fin (m+1)), StrictMono x →
      η ≤ ((A (erased x c.1 c.2)).toMeasure (cutEvent x c.1)).toReal := by
    by_cases h : StrictMono x
    · obtain ⟨i, w, hw⟩ := erased_witness hm hp' ha hn hη hsmall x h
      exact ⟨(i,w), fun _ => hw⟩
    · exact ⟨(0, fun _ => 0), fun he => (h he).elim⟩
  choose color hc using hex
  obtain ⟨z, ⟨i,w⟩, hz, hi⟩ := finite_ramsey (s := m+1+K) color
    (by simpa [Fintype.card_fun] using hN)
  let a₀ : Fin K := ⟨0, by omega⟩
  let b₀ : Fin K := ⟨1, by omega⟩
  let x := z ∘ twoSlots i a₀ b₀
  let S := erased x i w
  let W := fun a : Fin K => z ⟨i.val + a.val, by omega⟩
  refine ⟨S, middle x, W, ?_, ?_, ?_⟩
  · intro j
    unfold S erased
    split
    · simp [threshold, middle]
    · exact middle_labels x (hz.comp (slots_mono i (show a₀ < b₀ by unfold a₀ b₀; simp))) _
  · intro a b h
    exact hz (show (⟨i.val + a.val, by omega⟩ : Fin (m+1+K)) <
      ⟨i.val + b.val, by omega⟩ by simp [Fin.lt_def, show a.val < b.val from h])
  · intro a b h
    have hh := hc _ (hz.comp (slots_mono i h))
    rw [hi _ (slots_mono i h)] at hh
    have he' : erased (z ∘ twoSlots i a b) i w = S := by
      funext j
      unfold S erased
      split
      · rfl
      next h' =>
        have h₁ : (w j).val ≠ i.val := fun e => h' (.inl (Fin.ext e))
        have h₂ : (w j).val ≠ i.val+1 := fun e => h' (.inr (Fin.ext e))
        simp [training, x, twoSlots, h₁, h₂]
    have hg : cutEvent (z ∘ twoSlots i a b) i = diff (W a) (W b) := by
      simp [cutEvent, W, twoSlots]
    change η ≤ ((A (erased (z ∘ twoSlots i a b) i w)).toMeasure
      (cutEvent (z ∘ twoSlots i a b) i)).toReal at hh
    rw [he', hg] at hh
    exact hh
end OutputLaw

section DualPacking
variable {s v K d : ℕ}

def VCAtMost (F : Finset (Fin N → Bool)) (v : ℕ) :=
  ¬ ∃ x : Fin (v+1) → Fin N, ∀ b : Fin (v+1) → Bool, ∃ g ∈ F, g ∘ x = b

def column (F : Finset (Fin N → Bool)) (r : Fin s → Fin N → Bool) (x : Fin N) :=
  univ.filter fun i => r i ∈ F ∧ r i x = true

lemma dual_dimension (F : Finset (Fin N → Bool)) (hv : VCAtMost F v)
    (r : Fin s → Fin N → Bool) (W : Fin K → Fin N) (S : Finset (Fin s))
    (h : (univ.image (column F r ∘ W)).Shatters S) : S.card < 2^(v+1) := by
  by_contra! hsize
  let B := Fin (v+1) → Bool
  have hc : Fintype.card B ≤ Fintype.card (↥S) := by
    simpa [B, Fintype.card_fun] using hsize
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  have hm (b : B) : r (e b).val ∈ F := by
    obtain ⟨t, ht, he⟩ := h.exists_superset
    obtain ⟨i, _, rfl⟩ := mem_image.mp ht
    exact (mem_filter.mp (he (e b).property)).2.1
  have hx (j : Fin (v+1)) : ∃ x : Fin N, ∀ b : B, r (e b).val x = b j := by
    let T := (univ.filter fun b : B => b j = true).image fun b => (e b).val
    have hs : T ⊆ S := by
      intro i hi
      obtain ⟨b, _, rfl⟩ := mem_image.mp hi
      exact (e b).property
    obtain ⟨t, ht, he⟩ := h hs
    obtain ⟨i, _, rfl⟩ := mem_image.mp ht
    refine ⟨W i, fun b => ?_⟩
    have hh : (e b).val ∈ T ↔ b j = true := by
      constructor
      · intro h'
        obtain ⟨c, hc, heq⟩ := mem_image.mp h'
        have : c = b := e.injective (Subtype.ext heq)
        exact this ▸ (mem_filter.mp hc).2
      · intro h'
        exact mem_image.mpr ⟨b, mem_filter.mpr ⟨mem_univ _, h'⟩, rfl⟩
    rw [← he] at hh
    simp only [mem_inter, (e b).property, Function.comp_apply, column, mem_filter,
      mem_univ, hm b, true_and] at hh
    exact Bool.eq_iff_iff.mpr hh
  choose x hx using hx
  exact hv ⟨x, fun b => ⟨_, hm b, funext fun j => hx j b⟩⟩

lemma padded_subsets (C : Finset (Finset (Fin s))) (h : ∀ S ∈ C, S.card ≤ d) :
    C.card ≤ (s+1)^d := by
  let enc := fun f : Fin d → Option (Fin s) => univ.filter fun i => ∃ j, f j = some i
  have hs : C ⊆ univ.image enc := by
    intro S hS
    let a := S.orderEmbOfFin rfl
    let f := fun j : Fin d => if hj : j.val < S.card then some (a ⟨j.val, hj⟩) else none
    refine mem_image.mpr ⟨f, mem_univ _, ?_⟩
    ext i
    simp only [enc, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨j, hj⟩
      unfold f at hj
      split at hj
      next he =>
        rw [← Option.some.inj hj]
        exact S.orderEmbOfFin_mem rfl _
      next => contradiction
    · intro hi
      obtain ⟨j,hj⟩ := (show i ∈ Set.range a by
        simpa [a, Finset.range_orderEmbOfFin] using hi)
      refine ⟨⟨j.val, j.isLt.trans_le (h _ hS)⟩, ?_⟩
      simp [f, j.isLt, hj]
  exact (card_le_card hs).trans (card_image_le.trans (by simp))

lemma column_bound (F : Finset (Fin N → Bool)) (hv : VCAtMost F v)
    (r : Fin s → Fin N → Bool) (W : Fin K → Fin N)
    (hi : Function.Injective (column F r ∘ W)) : K ≤ (s+1)^(2^(v+1)) := by
  let C := univ.image (column F r ∘ W)
  have he : C.card = K := by simp [C, card_image_of_injective _ hi]
  rw [← he]
  exact (card_le_card_shatterer C).trans (padded_subsets _ fun S hS =>
    (dual_dimension F hv r W S (mem_shatterer.mp hS)).le)

variable {η : ℝ}

lemma iid_event {Y : Type} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (q : PMF Y) (E : Set Y) [DecidablePred (· ∈ E)] :
    (∑ r : Fin s → Y, if ∀ j, r j ∈ E then iid q r else 0) = (q.toMeasure.real E)^s := by
  classical
  have he : q.toMeasure.real E = ∑ g, if g ∈ E then (q g).toReal else 0 := by
    unfold Measure.real
    rw [PMF.toMeasure_apply_fintype, ENNReal.toReal_sum]
    · apply sum_congr rfl
      intro g _
      by_cases h : g ∈ E <;> simp [h]
    · intro g _
      by_cases h : g ∈ E <;> simp [h, PMF.apply_ne_top]
  conv_rhs => rw [he, ← Fintype.card_fin s, ← card_univ, ← prod_const, Fintype.prod_sum]
  simp [prod_ite_zero, iid]

lemma separating_rows (q : PMF (Fin N → Bool)) (W : Fin K → Fin N)
    (hsep : ∀ a b, a < b → η ≤ q.toMeasure.real (diff (W a) (W b)))
    (F : Finset (Fin N → Bool)) (hf : 1-η/2 ≤ q.toMeasure.real (↑F))
    (hs : (K:ℝ)^2 * Real.exp (-(s*η/2)) < 1) :
    ∃ r : Fin s → Fin N → Bool, Function.Injective (column F r ∘ W) := by
  classical
  let E := fun p : Fin K × Fin K => (↑F ∩ diff (W p.1) (W p.2))ᶜ
  let cost := fun (r : Fin s → Fin N → Bool) (p : Fin K × Fin K) =>
    if p.1 < p.2 then (if ∀ j, r j ∈ E p then iid q r else 0) else 0
  have hc (p) : (∑ r, cost r p) ≤ Real.exp (-(s*η/2)) := by
    by_cases h : p.1 < p.2
    · simp only [cost, ite_eq_left h]
      refine le_trans (le_of_eq (iid_event (s := s) q (E p))) ?_
      have hprob : q.toMeasure.real (E p) ≤ Real.exp (-(η/2)) := by
        have hsub : diff (W p.1) (W p.2) ⊆
            ((↑F : Set _) ∩ diff (W p.1) (W p.2)) ∪ (↑F : Set _)ᶜ := by
          intro g hg
          by_cases he : g ∈ F
          · exact .inl ⟨he,hg⟩
          · exact .inr he
        have hl := (hsep _ _ h).trans ((measureReal_mono hsub).trans (measureReal_union_le _ _))
        rw [measureReal_compl F.measurableSet, probReal_univ] at hl
        unfold E
        rw [measureReal_compl (Set.toFinite _).measurableSet, probReal_univ]
        linarith [Real.add_one_le_exp (-(η/2))]
      exact (pow_le_pow_left₀ measureReal_nonneg hprob s).trans_eq (by
        rw [← Real.exp_natCast_mul]; congr 1; ring)
    · simp [cost, h, Real.exp_nonneg]
  by_contra! h
  have ht (r : Fin s → Fin N → Bool) : iid q r ≤ ∑ p, cost r p := by
    have hex : ∃ a b, a < b ∧ column F r (W a) = column F r (W b) := by
      by_contra! hh
      apply h r
      intro a b he
      rcases lt_trichotomy a b with hl | hl | hl
      · exact (hh a b hl he).elim
      · exact hl
      · exact (hh b a hl he.symm).elim
    obtain ⟨a,b,hab,he⟩ := hex
    have hh (j) : r j ∈ E (a,b) := by
      rintro ⟨hj, hn⟩
      have hu : j ∈ column F r (W a) ↔ j ∈ column F r (W b) := by rw [he]
      simp [column, show r j ∈ F from hj] at hu
      exact hn hu
    have hnn : 0 ≤ iid q r := prod_nonneg fun _ _ => ENNReal.toReal_nonneg
    have heq : cost r (a,b) = iid q r := by simp [cost, hab, hh]
    exact heq.ge.trans (single_le_sum (f := cost r)
      (fun p _ => by unfold cost; split_ifs <;> first | exact hnn | exact le_rfl)
      (mem_univ (a,b)))
  have ht' := sum_le_sum (s := univ) (fun r _ => ht r)
  rw [iid_mass, sum_comm] at ht'
  have hl := ht'.trans (sum_le_sum fun p _ => hc p)
  simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
    ← sq, Nat.cast_pow] at hl
  exact hs.not_ge hl

theorem vc_obstruction {m u : ℕ} [NeZero N] (hm : 4 ≤ m) (hk : 2 ≤ K)
    {A : Improper n N} (hp : ProbApproxDP (fun s => (A s).toMeasure) HammingAdj ε δ)
    (he : ε ≤ 1) (ha : AgreesPAC A) (hn : n ≤ (m+1)*u) (hη : 0 ≤ η)
    (hsmall : 60^u * (η + δ) < 3/(4*m : ℝ))
    (hN : ramsey (m+1+K) (m * (m+1)^n) (m+1) ≤ N)
    (hs : (K:ℝ)^2 * Real.exp (-(s*η/2)) < 1) (hv : (s+1)^(2^(v+1)) < K) :
    ∃ (S : Fin n → Fin N × Bool) (t : Fin (N+1)),
      (∀ j, threshold t (S j).1 = (S j).2) ∧
      ∀ F : Finset (Fin N → Bool), VCAtMost F v → (A S).toMeasure.real (↑F) < 1-η/2 := by
  obtain ⟨S,t,W,ht,_,hw⟩ := single_database hm hk hp he ha hn hη hsmall hN
  refine ⟨S,t,ht, fun F hf => ?_⟩
  by_contra! h
  obtain ⟨r, hr⟩ := separating_rows (A S) W hw F h hs
  exact hv.not_ge (column_bound F hf r W hr)
end DualPacking

section OutputRate
variable {m u d : ℕ}

lemma tower_add {a b : ℕ} (hd : 2 ≤ d) (ha : a ≤ tower d) (hb : b ≤ tower d) :
    a+b ≤ tower (d+1) := by
  have hh : 2 ≤ tower d := hd.trans (tower_strict.id_le d)
  exact (show a+b ≤ 2*tower d by omega).trans (tower_mul hd hh le_rfl)

lemma obstruction_fits (hm : 4 ≤ m) (hk : 16*m ≤ logStar N) (hn : n ≤ (m+1)*u)
    (hu : u ≤ m) :
    let B := tower (logStar N / 3 + 2)
    ramsey (m+1+2^(B^2)) (m * (m+1)^n) (m+1) ≤ N := by
  intro B
  let e := logStar N / 3 + 2
  have he : 2 ≤ e := by unfold e; omega
  have ht : m+1 ≤ tower e := le_trans (show m+1 ≤ e by unfold e; omega) (tower_strict.id_le e)
  have hn' : n ≤ tower (e+1) := hn.trans (tower_mul he ht (by omega))
  have hl (j : ℕ) : tower e ≤ tower (e+j) := tower_strict.monotone (by omega)
  have hc : m * (m+1)^n ≤ tower (e+3+1) := tower_mul (by omega)
    ((show m ≤ tower e by omega).trans (hl 3))
    (tower_pow (by omega) (ht.trans (hl 1)) hn')
  have hb : B^2 ≤ tower (e+1) := by rw [sq]; exact tower_mul he le_rfl le_rfl
  have hb' : 2^(B^2) ≤ tower (e+1+1) := Nat.pow_le_pow_right (by decide : 0 < 2) hb
  have hs : m+1+2^(B^2) ≤ tower (e+3+1) :=
    tower_add (by omega) (ht.trans (hl 3)) (hb'.trans (tower_strict.monotone (by omega)))
  refine (ramsey_tower (by omega) hs hc (ht.trans (hl 4))).trans ?_
  by_contra! h
  have := logStar_le.mpr h.le
  unfold e at *
  omega

lemma dimension_room (hd : 8 ≤ d) :
    let B := tower (d+2)
    (B^4+1)^(2^(tower d+1)) < 2^(B^2) := by
  intro B
  let a := tower (d+1)
  have ha : 8 ≤ a := le_trans (by omega : 8 ≤ d+1) (tower_strict.id_le _)
  have hb : B = 2^a := rfl
  have hc : 4*a+1 < B := by rw [hb]; nlinarith [square_le_pow a (by omega)]
  have he : B^4+1 ≤ 2^B := by
    calc
      _ ≤ B^4*2 := by have : 0 < B^4 := by rw [hb]; positivity
                      omega
      _ = 2^(a*4+1) := by rw [pow_succ 2 (a*4), pow_mul, hb]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have ht : 2^(tower d+1) < B := by rw [pow_succ]; change a*2 < B; omega
  refine lt_of_le_of_lt (Nat.pow_le_pow_left he _) ?_
  rw [← pow_mul, sq]
  exact Nat.pow_lt_pow_right (by decide) (Nat.mul_lt_mul_of_pos_left ht (by omega))

lemma sampling_room {B : ℕ} (hm : 4 ≤ m) (hb : 5*m ≤ B) (hu : 60^u ≤ m) :
    ((2^(B^2) : ℕ):ℝ)^2 * Real.exp (-(((B^4:ℕ):ℝ) * (1/(4*m*60^u)) / 2)) < 1 := by
  have hr : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hbr : 5*(m:ℝ) ≤ B := by exact_mod_cast hb
  have hur : (60:ℝ)^u ≤ m := by exact_mod_cast hu
  have hpos : (0:ℝ) < B := by linarith
  have he : (2:ℝ)*B^2 < B^4 * (1/(4*m*60^u)) / 2 := by
    have hh : (16:ℝ)*m*60^u < B^2 := by
      nlinarith [mul_le_mul_of_nonneg_left hur hr.le, pow_le_pow_left₀ (by positivity) hbr 2]
    field_simp
    nlinarith [mul_lt_mul_of_pos_left hh (sq_pos_of_pos hpos)]
  push_cast
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
  refine lt_of_le_of_lt ?_ (Real.exp_lt_exp.mpr he)
  have h4 : (4:ℝ) < Real.exp 2 := by
    have h := pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num) (by decide : 2 ≠ 0)
    rw [← Real.exp_natCast_mul] at h
    norm_num at h
    exact h
  rw [mul_comm (2:ℝ) ((B:ℝ)^2), ← Nat.cast_pow, Real.exp_natCast_mul, ← pow_mul,
    Nat.mul_comm, pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by norm_num; exact h4.le) _

theorem tower_obstruction [NeZero N] {A : Improper n N}
    (hp : ProbApproxDP (fun s => (A s).toMeasure) HammingAdj ε δ)
    (he : ε ≤ 1) (ha : AgreesPAC A)
    (hm : 4 ≤ m) (hk : 16*m ≤ logStar N) (hn : n ≤ (m+1)*u)
    (hu : 60^u ≤ m) (hd : (60:ℝ)^u * δ ≤ 1/(4*m)) :
    ∃ (S : Fin n → Fin N × Bool) (t : Fin (N+1)),
      (∀ j, threshold t (S j).1 = (S j).2) ∧
      ∀ F : Finset (Fin N → Bool), VCAtMost F (tower (logStar N / 3)) →
        (A S).toMeasure.real (↑F) < 1-(1/(4*m*60^u))/2 := by
  let d := logStar N / 3
  let B := tower (d+2)
  have hb : 5*m ≤ B := le_trans (show 5*m ≤ d+2 by unfold d; omega) (tower_strict.id_le _)
  have hk' : 2 ≤ 2^(B^2) := Nat.le_self_pow (by have : 0 < B := by omega
                                                positivity) _
  have hr : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hsmall : (60:ℝ)^u * (1/(4*m*60^u) + δ) < 3/(4*m) := by
    rw [mul_add]
    refine lt_of_le_of_lt (add_le_add le_rfl hd) ?_
    field_simp
    linarith
  have hum : u ≤ m := Nat.lt_two_pow_self.le.trans
    ((Nat.pow_le_pow_left (by decide : 2 ≤ 60) u).trans hu)
  exact vc_obstruction hm hk' hp he ha hn (by positivity) hsmall
    (obstruction_fits hm hk hn hum) (sampling_room hm hb hu) (dimension_room (by omega))
end OutputRate

theorem power_obstruction {m : ℕ} [NeZero N] {A : Improper n N} {γ : ℝ}
    (hp : ProbApproxDP (fun s => (A s).toMeasure) HammingAdj ε δ)
    (he : ε ≤ 1) (ha : AgreesPAC A)
    (hm : 4 ≤ m) (hk : 16*m ≤ logStar N) (hmn : m ≤ n) (hg : 0 < γ)
    (hd : δ ≤ 1/(100 * (n:ℝ)^(1+γ)))
    (hn : n ≤ (m+1)*⌊Real.log m * min γ 1 / Real.log 60⌋₊) :
    ∃ (S : Fin n → Fin N × Bool) (t : Fin (N+1)),
      (∀ j, threshold t (S j).1 = (S j).2) ∧
      ∀ F : Finset (Fin N → Bool), VCAtMost F (tower (logStar N / 3)) →
        (A S).toMeasure.real (↑F) < 1-1/(8*(m:ℝ)^2) := by
  let u := ⌊Real.log m * min γ 1 / Real.log 60⌋₊
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hmr : (m:ℝ) ≤ n := by exact_mod_cast hmn
  have hr : (0:ℝ) < m := by linarith
  have hn' : (0:ℝ) < n := by linarith
  have hx : 0 ≤ Real.log m := Real.log_nonneg hm1
  have h60 : 0 < Real.log 60 := Real.log_pos (by norm_num)
  have hu : (60:ℝ)^u ≤ (m:ℝ)^min γ 1 := by
    have hl : (u:ℝ) ≤ Real.log m * min γ 1 / Real.log 60 := Nat.floor_le (by positivity)
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 60),
      Real.rpow_def_of_pos hr]
    exact Real.exp_le_exp.mpr (by rw [mul_comm (Real.log 60)]; exact (le_div_iff₀ h60).mp hl)
  have hum : (60:ℝ)^u ≤ m := hu.trans ((Real.rpow_le_rpow_of_exponent_le hm1
    (min_le_right γ 1)).trans_eq (Real.rpow_one _))
  have hs : (60:ℝ)^u * δ ≤ 1/(4*m) := by
    rw [Real.rpow_add hn', Real.rpow_one] at hd
    have hnr : (60:ℝ)^u ≤ (n:ℝ)^γ := hu.trans
      ((Real.rpow_le_rpow hr.le hmr (by positivity)).trans
        (Real.rpow_le_rpow_of_exponent_le (hm1.trans hmr) (min_le_left _ _)))
    refine (mul_le_mul hnr hd hp.2.2.1 (by positivity)).trans ?_
    have hpos : 0 < (n:ℝ)^γ := by positivity
    field_simp
    linarith
  obtain ⟨S,t,ht,hf⟩ := tower_obstruction hp he ha hm hk hn (by exact_mod_cast hum) hs
  refine ⟨S,t,ht,fun F hF => (hf F hF).trans_le (sub_le_sub_left ?_ _)⟩
  change 1/(8*(m:ℝ)^2) ≤ 1/(4*m*60^u)/2
  field_simp
  nlinarith

section SpecAuditWitnesses

def singletonClass (h x : Fin 3) : Bool := decide (x = h)

theorem singleton_vc : VCOne singletonClass := by
  intro x y he h
  obtain ⟨i, hi⟩ := h true true
  simp [singletonClass] at hi
  exact he (hi.1.trans hi.2.symm)

theorem singleton_witness :
    VCOne singletonClass ∧
    ProbApproxDP (fun s : Fin 48 → Fin 3 × Bool => (learn singletonClass 1 s).toMeasure)
      HammingAdj 1 0 ∧ PAC singletonClass (learn singletonClass 1 (n := 48)) (1/4) (1/4) := by
  refine ⟨singleton_vc, learn_private _ zero_le_one le_rfl, finite_pac _ zero_le_one ?_⟩
  refine le_trans ?_ pac_numerics
  exact mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_nonneg _)

theorem independent_singleton_rejected (q : PMF (Fin 3)) :
    ¬ PAC singletonClass (fun _ : Fin n → Fin 3 × Bool => q) (1/4) (1/4) := by
  intro hu
  have hp : ProbApproxDP (fun _ : Fin n → Fin 3 × Bool => q.toMeasure) HammingAdj 0 0 :=
    ⟨fun _ => by infer_instance, le_rfl, le_rfl, fun _ _ _ _ _ => by simp⟩
  have hs (t : Fin 3) : ∃ p : PMF (Fin 3), ∀ h, h ≠ t →
      1/4 < risk p (singletonClass h) (singletonClass t) := by
    obtain ⟨p,hp'⟩ := two_points t t
    refine ⟨p, fun h e => lt_of_lt_of_le (by norm_num : (1:ℝ)/4 < 1/2) (hp' _ _ ?_)⟩
    simp [singletonClass, Ne.symm e]
  have h := pac_packing (A := fun _ => q) hp hu hs
  norm_num at h

theorem vc_lower_witness :
    ∃ f : Fin (tower 1296+1) → Fin (tower 1296) → Bool, VCOne f ∧ LdimLE f (tower 1296) ∧
      ∀ A : Learner 82 (tower 1296),
        ProbApproxDP (fun s => (A s).toMeasure) HammingAdj 1 (1/(100*82^2)) →
          ¬ PAC f A (1/4) (1/4) := by
  have hdim (L : ℕ) : LdimLE (threshold (N := L)) L := by
    intro h
    have hh := tree_card _ _ _ h
    simp at hh
    exact Nat.lt_two_pow_self.not_ge hh
  exact ⟨threshold, threshold_vc, hdim _, large_threshold_lower_witness⟩

theorem output_witness (A : Improper 61 (tower 960))
    (hp : ProbApproxDP (fun s => (A s).toMeasure) HammingAdj 1 (1/(100*61^2)))
    (ha : AgreesPAC A) :
    ∃ (S : Fin 61 → Fin (tower 960) × Bool) (t : Fin (tower 960+1)),
      (∀ j, threshold t (S j).1 = (S j).2) ∧
      ∀ F : Finset (Fin (tower 960) → Bool), VCAtMost F (tower 320) →
        (A S).toMeasure.real (↑F) < 1-1/(8*60^2) := by
  let _ : NeZero (tower 960) := ⟨(lt_of_lt_of_le (by decide : 0 < 960)
    (tower_strict.id_le 960)).ne'⟩
  have hlog : Real.log 60 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ) < 60)).ne'
  have h := power_obstruction (m := 60) (γ := 1) hp le_rfl ha (by decide)
    (by rw [logStar_tower]) (by decide) zero_lt_one (by norm_num)
    (by norm_num [div_self hlog])
  rw [logStar_tower] at h
  exact_mod_cast h
end SpecAuditWitnesses


section SampleBounds

lemma exponential_budget {C t : ℝ} (hc : 0 < C) (hb : 0 < β)
    (ht : Real.log (C / β) ≤ t) : C * Real.exp (-t) ≤ β := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), mul_comm]
  exact (div_le_iff₀ hb).mp ((Real.log_le_iff_le_exp (by positivity)).mp ht)

theorem ip_sample_bound [NeZero N] (he : 0 < ε) (hb : 0 < β)
    (hn : 4 * Real.log (N / β) / ε ≤ n) :
    ProbApproxDP (ip ε : (Fin n → Fin N) → Measure (Fin N)) HammingAdj ε 0 ∧
    IPAcc (ip ε : (Fin n → Fin N) → Measure (Fin N)) β := by
  apply ip_upper he.le le_rfl
  rw [Fintype.card_fin]
  have hN := Nat.pos_of_ne_zero (NeZero.ne N)
  apply exponential_budget (by positivity) hb
  linarith [(div_le_iff₀ he).mp hn]

theorem class_sample_bound {X H : Type} [Fintype X] [DecidableEq X] [Fintype H] [Nonempty H]
    [MeasurableSpace H] [MeasurableSingletonClass H] (f : H → X → Bool)
    (he : 0 < ε) (ha : 0 < α) (hb : 0 < β)
    (hn : Real.log (Fintype.card H / β) / (decay ε * α) ≤ n) :
    ProbApproxDP (fun s : Fin n → X × Bool => (learn f ε s).toMeasure) HammingAdj ε 0 ∧
    PAC f (learn f ε (n := n)) α β := by
  have hd : 0 < decay ε := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  refine ⟨learn_private _ he.le le_rfl, finite_pac _ he.le (exponential_budget
    (by positivity) hb ?_)⟩
  rw [mul_assoc]
  exact (div_le_iff₀ (by positivity)).mp hn

theorem pac_mono {X H : Type} [Fintype X] [Fintype H]
    {f : H → X → Bool} {A : (Fin n → X × Bool) → PMF H}
    (h : PAC f A α β) {a b : ℝ} (ha : α ≤ a) (hb : β ≤ b) : PAC f A a b := by
  intro p t
  refine le_trans ?_ ((h p t).trans hb)
  unfold failure
  apply sum_le_sum
  intro g _
  split
  next hg => rw [ite_eq_left (ha.trans_lt hg)]
  next =>
    split
    · exact sum_nonneg fun _ _ =>
        mul_nonneg (prod_nonneg fun _ _ => ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
    · exact le_rfl

end SampleBounds

section Ranked
variable {X : Type} [LinearOrder X] {r : ℕ}

def firstRanks (r : ℕ) (s : Multiset X) : Multiset X := ↑((s.sort (· ≤ ·)).take r)

lemma firstRanks_card (s : Multiset X) (hr : r ≤ s.card) :
    (firstRanks r s).card = r := by simp [firstRanks, hr]

lemma firstRanks_le (r : ℕ) (s : Multiset X) : firstRanks r s ≤ s :=
  (Multiset.coe_le.mpr (List.take_sublist r (s.sort (· ≤ ·))).subperm).trans_eq
    (Multiset.sort_eq _ _)

lemma ranks_insert_list (x : X) (l : List X) (r : ℕ) :
    (l.take r).Sublist ((l.orderedInsert (· ≤ ·) x).take (r+1)) := by
  induction l generalizing r with
  | nil => simp
  | cons a l ih =>
    rw [List.orderedInsert_cons]
    split
    · simp only [List.take_succ_cons]
      exact List.Sublist.cons _ (.refl _)
    · cases r with
      | zero => simp
      | succ r => exact List.Sublist.cons_cons _ (ih r)

lemma sort_insert (x : X) (s : Multiset X) :
    (x ::ₘ s).sort (· ≤ ·) = (s.sort (· ≤ ·)).orderedInsert (· ≤ ·) x := by
  conv_lhs => rw [← Multiset.sort_eq s (· ≤ ·)]
  change (↑(x :: s.sort (· ≤ ·)) : Multiset X).sort (· ≤ ·) = _
  rw [Multiset.coe_sort, List.mergeSort_eq_insertionSort, List.insertionSort_cons,
    (Multiset.pairwise_sort _ _).insertionSort_eq]

lemma ranks_insert (x : X) (s : Multiset X) (r : ℕ) :
    firstRanks r s ≤ firstRanks (r+1) (x ::ₘ s) := by
  unfold firstRanks
  rw [sort_insert]
  exact Multiset.coe_le.mpr (ranks_insert_list x _ r).subperm

omit [LinearOrder X] in
lemma one_more {s t : Multiset X} (hle : s ≤ t) (h : t.card = s.card + 1) :
    ∃ a, t = a ::ₘ s := by
  obtain ⟨u, rfl⟩ := Multiset.le_iff_exists_add.mp hle
  obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp (show u.card = 1 by simpa using h)
  exact ⟨a, by rw [add_comm, Multiset.singleton_add]⟩

def RankAdj (s t : Multiset X) : Prop :=
  s = t ∨ ∃ u a b, s = a ::ₘ u ∧ t = b ::ₘ u

omit [LinearOrder X] in
lemma RankAdj.symm {s t : Multiset X} (h : RankAdj s t) : RankAdj t s := by
  rcases h with e | ⟨u,a,b,e,f⟩
  · exact .inl e.symm
  · exact .inr ⟨u,b,a,f,e⟩

lemma ranks_stable (x : X) (s : Multiset X) (hr : r ≤ s.card) :
    RankAdj (firstRanks r (x ::ₘ s)) (firstRanks r s) := by
  cases r with
  | zero => exact .inl (by simp [firstRanks])
  | succ r =>
    have h := firstRanks_card s (Nat.le_of_succ_le hr)
    obtain ⟨a, ha⟩ := one_more (ranks_insert x s r)
      (by rw [h, firstRanks_card _ (by simp; omega)])
    have hl : firstRanks r s ≤ firstRanks (r+1) s :=
      Multiset.coe_le.mpr (List.take_sublist_take_left (Nat.le_succ r)).subperm
    obtain ⟨b, hb⟩ := one_more hl (by rw [h, firstRanks_card _ hr])
    exact .inr ⟨_, a, b, ha, hb⟩

def padRanks (r : ℕ) (m : X) (s : Multiset X) :=
  firstRanks r (s + Multiset.replicate r m)

lemma padRanks_card (r : ℕ) (m : X) (s : Multiset X) :
    (padRanks r m s).card = r := firstRanks_card _ (by simp)

lemma padRanks_stable (r : ℕ) (m : X) {s t : Multiset X} (h : AddRemoveAdj s t) :
    RankAdj (padRanks r m s) (padRanks r m t) := by
  unfold padRanks
  rcases h with rfl | ⟨x, rfl⟩ | ⟨x, rfl⟩
  · exact .inl rfl
  · rw [Multiset.cons_add]
    exact ranks_stable _ _ (by simp)
  · rw [Multiset.cons_add]
    exact (ranks_stable _ _ (by simp)).symm

lemma padRanks_sort (r : ℕ) (m : X) (hm : ∀ x, x ≤ m) (s : Multiset X) :
    (s + Multiset.replicate r m).sort (· ≤ ·) =
      s.sort (· ≤ ·) ++ List.replicate r m := by
  have hs : (s.sort (· ≤ ·) ++ List.replicate r m).Pairwise (· ≤ ·) := by
    refine List.pairwise_append.mpr ⟨Multiset.pairwise_sort _ _,
      List.pairwise_replicate.mpr (.inr le_rfl), ?_⟩
    intro a _ b hb
    rw [(List.mem_replicate.mp hb).2]
    exact hm a
  conv_lhs => rw [← Multiset.sort_eq s (· ≤ ·), ← Multiset.coe_replicate, Multiset.coe_add]
  rw [Multiset.coe_sort, List.mergeSort_eq_insertionSort, hs.insertionSort_eq]

lemma padRanks_exact (m : X) (hm : ∀ x, x ≤ m) (s : Multiset X) (hs : s.card = r) :
    padRanks r m s = s := by
  unfold padRanks firstRanks
  rw [padRanks_sort r m hm, List.take_append_of_le_length (by simp [hs]),
    List.take_of_length_le (by simp [hs]), Multiset.sort_eq]

def bandAdj (r : ℕ) (s t : Multiset X) : Prop :=
  AddRemoveAdj s t ∧ s.card ∈ Set.Icc r (r+4) ∧ t.card ∈ Set.Icc r (r+4)

def twiceSlack (ε δ : ℝ) := Real.exp ε * δ + δ

variable {Y : Type} [MeasurableSpace Y] {A : Multiset X → Measure Y}

omit [LinearOrder X] in
theorem band_substitution (hp : ProbApproxDP A (bandAdj r) ε δ)
    {s t : Multiset X} (hs : s.card = r) (h : RankAdj s t) :
    EpsDeltaClose (A s) (A t) (ε+ε) (twiceSlack ε δ) := by
  have hd := hp.2.2.1
  have step := hp.2.2.2
  rcases h with rfl | ⟨u,a,b,rfl,rfl⟩
  · have hh := step _ _ (show bandAdj r s s from
      ⟨addRemoveAdj_refl _, by simp [hs], by simp [hs]⟩)
    exact EpsDeltaClose.trans hd hd hh hh
  · simp only [Multiset.card_cons] at hs
    apply EpsDeltaClose.trans hd hd (ν := A (b ::ₘ a ::ₘ u))
    · exact step _ _ ⟨addRemoveAdj_cons_right _ _, by simp [hs], by simp [hs]⟩
    · exact step _ _ ⟨.inr (.inl ⟨a, Multiset.cons_swap _ _ _⟩), by simp [hs], by simp [hs]⟩

theorem all_sizes_private (m : X) (hp : ProbApproxDP A (bandAdj r) ε δ) :
    ProbApproxDP (fun s => A (padRanks r m s)) AddRemoveAdj (ε+ε) (twiceSlack ε δ) := by
  have hd := hp.2.2.1
  exact ⟨fun _ => hp.1 _, add_nonneg hp.2.1 hp.2.1,
    add_nonneg (mul_nonneg (Real.exp_nonneg _) hd) hd,
    fun _ _ h => band_substitution hp (padRanks_card _ _ _) (padRanks_stable _ _ h)⟩

def rows {Z : Type} (x : Fin n → Z) := univ.val.map x

lemma rows_count {Z : Type} (x : Fin n → Z) (p : Z → Prop) [DecidablePred p] :
    (rows x).countP p = countRows x p := by
  rw [rows, Multiset.countP_map]
  rfl

def bagScore (s : Multiset X) (z : X) : ℝ :=
  ↑(min (s.countP (· ≤ z)) (s.countP (z ≤ ·)))

def BagInterior (s : Multiset X) (z : X) : Prop :=
  (∃ x ∈ s, x ≤ z) ∧ (∃ y ∈ s, z ≤ y)

lemma bagScore_change {s t : Multiset X} (h : AddRemoveAdj s t) (z : X) :
    bagScore s z ≤ bagScore t z + 1 := by
  unfold bagScore
  rcases h with rfl | ⟨x, rfl⟩ | ⟨x, rfl⟩
  · linarith
  all_goals
    simp only [Multiset.countP_cons]; norm_cast; split_ifs <;> omega

variable [Fintype X] [Nonempty X]

lemma bag_median (s : Multiset X) : (s.card : ℝ) / 2 ≤ optScore bagScore s := by
  let l := s.sort (· ≤ ·)
  have he : rows l.get = s := by
    rw [rows, Fin.univ_val_map, List.ofFn_get, Multiset.sort_eq]
  have hs : bagScore s = score l.get := by
    conv_lhs => rw [← he]
    funext z
    simp only [bagScore, score, rows_count]
  have h := median_score l.get
  unfold optScore at *
  rw [hs, ← show l.length = s.card from Multiset.length_sort _]
  exact h

def bagIP (ε : ℝ) (s : Multiset X) := expMechPMF bagScore 1 ε s

variable [MeasurableSpace X] [MeasurableSingletonClass X]

theorem bagIP_private (he : 0 ≤ ε) :
    ProbApproxDP (fun s : Multiset X => (bagIP ε s).toMeasure) AddRemoveAdj ε 0 := by
  refine ⟨fun _ => by infer_instance, he, le_rfl,
    (expMechPMF_pureDP zero_lt_one he ?_).approxDP⟩
  intro s t h z
  exact abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr (bagScore_change h z),
    sub_le_iff_le_add'.mpr (bagScore_change (addRemoveAdj_symm h) z)⟩

theorem bagIP_tail (he : 0 ≤ ε) (s : Multiset X) :
    (bagIP ε s).toMeasure {z | ¬ BagInterior s z} ≤
      ENNReal.ofReal (Fintype.card X * Real.exp (-(ε * s.card / 4))) := by
  have ht := expMechPMF_utility_tail bagScore zero_lt_one he s (s.card / 2 : ℝ)
  rw [show ε * (s.card / 2 : ℝ) / (2 * 1) = ε * s.card / 4 by ring] at ht
  refine le_trans (measure_mono ?_) ht
  intro z hz
  change ¬ BagInterior s z at hz
  change bagScore s z ≤ _
  refine le_trans ?_ (sub_nonneg.mpr (bag_median s))
  by_contra! h
  unfold bagScore at h
  have h' : 0 < min (s.countP (· ≤ z)) (s.countP (z ≤ ·)) := by exact_mod_cast h
  exact hz ⟨Multiset.countP_pos.mp (lt_min_iff.mp h').1,
    Multiset.countP_pos.mp (lt_min_iff.mp h').2⟩

/-- All input sizes are private. At the target size the original law is unchanged. -/
theorem padded_ip_upper (m : X) (hm : ∀ x, x ≤ m) (he : 0 ≤ ε)
    (hb : Fintype.card X * Real.exp (-(ε * r / 4)) ≤ β) :
    ProbApproxDP (fun s => (bagIP ε (padRanks r m s)).toMeasure) AddRemoveAdj (ε+ε) 0 ∧
    ∀ s : Multiset X, s.card = r →
      (bagIP ε (padRanks r m s)).toMeasure {z | ¬ BagInterior s z} ≤ ENNReal.ofReal β := by
  have hp := bagIP_private (X := X) he
  constructor
  · have hband : ProbApproxDP (fun s : Multiset X => (bagIP ε s).toMeasure)
        (bandAdj r) ε 0 := ⟨hp.1, he, le_rfl, fun _ _ h => hp.2.2.2 _ _ h.1⟩
    simpa [twiceSlack] using all_sizes_private m hband
  · intro s hs
    rw [padRanks_exact m hm s hs]
    exact (bagIP_tail he s).trans (ENNReal.ofReal_le_ofReal (by rwa [hs]))

end Ranked

section Conversion
variable {X Z : Type} {r : ℕ}

lemma rows_change [DecidableEq Z] {s t : Fin n → Z} (h : HammingAdj s t) :
    RankAdj (rows s) (rows t) := by
  by_cases he : s = t
  · exact .inl (by rw [he])
  obtain ⟨i, hi⟩ := Function.ne_iff.mp he
  let u := (univ.erase i).val
  have heq : univ.val = i ::ₘ u := (Multiset.cons_erase (by simp : i ∈ univ.val)).symm
  have hmap : u.map s = u.map t := by
    refine Multiset.map_congr rfl ?_
    intro j hj
    have hji := (mem_erase.mp (show j ∈ univ.erase i from hj)).1
    by_contra hn
    have hc : (univ.filter fun k => s k ≠ t k).card ≤ 1 := h
    exact hji (card_le_one.mp hc j (mem_filter.mpr ⟨mem_univ _, hn⟩)
      i (mem_filter.mpr ⟨mem_univ _, hi⟩))
  unfold rows
  rw [heq, Multiset.map_cons, Multiset.map_cons, hmap]
  exact .inr ⟨_,_,_,rfl,rfl⟩

lemma mapped_ranks [LinearOrder X] (g : Z → X) (m : X) (r : ℕ)
    {s t : Multiset Z} (h : RankAdj s t) :
    RankAdj (padRanks r m (s.map g)) (padRanks r m (t.map g)) := by
  rcases h with rfl | ⟨u,a,b,rfl,rfl⟩
  · exact .inl rfl
  cases r with
  | zero => exact .inl (by simp [padRanks, firstRanks])
  | succ r =>
    unfold padRanks
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.cons_add, Multiset.cons_add]
    let w := u.map g + Multiset.replicate (r+1) m
    have haux (x : X) : ∃ y, firstRanks (r+1) (x ::ₘ w) = y ::ₘ firstRanks r w :=
      one_more (ranks_insert x w r) (by
        rw [firstRanks_card _ (by simp [w]; omega), firstRanks_card _ (by simp [w]; omega)])
    obtain ⟨x,hx⟩ := haux (g a)
    obtain ⟨y,hy⟩ := haux (g b)
    exact .inr ⟨_,x,y,hx,hy⟩

lemma RankAdj.add_right {s t : Multiset X} (h : RankAdj s t) (u : Multiset X) :
    RankAdj (s+u) (t+u) := by
  rcases h with rfl | ⟨w,a,b,rfl,rfl⟩
  · exact .inl rfl
  · exact .inr ⟨_,_,_,Multiset.cons_add _ _ _,Multiset.cons_add _ _ _⟩

def posCut (z : Fin N × Bool) : Fin (N+1) := if z.2 then z.1.succ else 0
def negCut (z : Fin N × Bool) : Fin (N+1) := if z.2 then Fin.last N else z.1.castSucc

def positives (r : ℕ) (s : Fin n → Fin N × Bool) : Multiset (Fin (N+1)) :=
  padRanks (X := (Fin (N+1))ᵒᵈ) r 0 ((rows s).map posCut)

def negatives (r : ℕ) (s : Fin n → Fin N × Bool) : Multiset (Fin (N+1)) :=
  padRanks r (Fin.last N) ((rows s).map negCut)

def cutInput (r : ℕ) (s : Fin n → Fin N × Bool) := positives r s + negatives r s

lemma cutInput_card (r : ℕ) (s : Fin n → Fin N × Bool) : (cutInput r s).card = r+r := by
  unfold cutInput
  rw [Multiset.card_add]
  exact congrArg₂ (· + ·) (padRanks_card (X := (Fin (N+1))ᵒᵈ) _ _ _) (padRanks_card _ _ _)

def fromIP (r : ℕ) (A : Multiset (Fin (N+1)) → PMF (Fin (N+1)))
    (s : Fin n → Fin N × Bool) := A (cutInput r s)

theorem fromIP_private {A : Multiset (Fin (N+1)) → PMF (Fin (N+1))}
    (hp : ProbApproxDP (fun s => (A s).toMeasure) (bandAdj (r+r)) ε δ) :
    ProbApproxDP (fun s : Fin n → Fin N × Bool => (fromIP r A s).toMeasure)
      HammingAdj ((ε+ε)+(ε+ε)) (twiceSlack (ε+ε) (twiceSlack ε δ)) := by
  have hd := hp.2.2.1
  have hd' : 0 ≤ twiceSlack ε δ := by unfold twiceSlack; positivity
  have he := hp.2.1
  refine ⟨fun _ => by infer_instance, by positivity, ?_, ?_⟩
  · exact add_nonneg (mul_nonneg (Real.exp_nonneg _) hd') hd'
  intro s t h
  have h₁ : RankAdj (positives r s) (positives r t) :=
    mapped_ranks (X := (Fin (N+1))ᵒᵈ) posCut 0 r (rows_change h)
  have h₂ : RankAdj (negatives r s) (negatives r t) :=
    mapped_ranks negCut (Fin.last N) r (rows_change h)
  have hm : (positives r t + negatives r s).card = r+r := by
    rw [Multiset.card_add]
    exact congrArg₂ (· + ·) (padRanks_card (X := (Fin (N+1))ᵒᵈ) _ _ _) (padRanks_card _ _ _)
  exact EpsDeltaClose.trans hd' hd'
    (band_substitution hp (cutInput_card r s) (h₁.add_right _))
    (band_substitution hp hm (by
      unfold cutInput
      rw [add_comm (positives r t) (negatives r s), add_comm (positives r t) (negatives r t)]
      exact h₂.add_right _))

end Conversion

section CutAccuracy
variable {r : ℕ}

lemma ranks_before {X : Type} [LinearOrder X] {z : X} {s : Multiset X}
    (h : z ∈ firstRanks r s) : s.countP (· < z) < r := by
  let l := s.sort (· ≤ ·)
  have hz : z ∈ l.take r := h
  have he : (↑(l.take r) : Multiset X) + ↑(l.drop r) = s := by
    rw [Multiset.coe_add, List.take_append_drop, Multiset.sort_eq]
  have hp : (l.take r ++ l.drop r).Pairwise (· ≤ ·) := by
    rw [List.take_append_drop]
    exact Multiset.pairwise_sort _ _
  have hd : (↑(l.drop r) : Multiset X).countP (· < z) = 0 :=
    Multiset.countP_eq_zero.mpr fun y hy =>
      not_lt_of_ge ((List.pairwise_append.mp hp).2.2 z hz y hy)
  have hn : (↑(l.take r) : Multiset X).countP (· < z) ≠ (↑(l.take r) : Multiset X).card :=
    fun e => (lt_irrefl z) (Multiset.countP_eq_card.mp e z hz)
  have hb := Multiset.countP_le_card (· < z) (↑(l.take r) : Multiset X)
  rw [← he, Multiset.countP_add, hd]
  have hl : (↑(l.take r) : Multiset X).card ≤ r := by simp
  omega

lemma padded_before {X : Type} [LinearOrder X] {m z : X} {s : Multiset X}
    (h : z ∈ padRanks r m s) : s.countP (· < z) < r :=
  lt_of_le_of_lt (Multiset.countP_le_of_le _ (Multiset.le_add_right _ _)) (ranks_before h)

lemma padded_all {X : Type} [LinearOrder X] {m z : X} {s : Multiset X}
    (h : z ∈ padRanks r m s) {P : X → Prop} (hm : P m) (hs : ∀ a ∈ s, P a) : P z := by
  have hz := Multiset.mem_of_le (firstRanks_le r (s + Multiset.replicate r m)) h
  rcases Multiset.mem_add.mp hz with h' | h'
  · exact hs _ h'
  · rw [(Multiset.mem_replicate.mp h').2]
    exact hm

def errors (t a : Fin (N+1)) (s : Fin n → Fin N) :=
  countRows s fun x => threshold a x ≠ threshold t x

lemma few_left {t a b : Fin (N+1)} {s : Fin n → Fin N}
    (ha : a ≤ b) (hb : b < t) (h : BagInterior (cutInput r (labeled threshold t s)) a) :
    errors t b s < r := by
  obtain ⟨z,hz,hza⟩ := h.1
  rcases Multiset.mem_add.mp hz with hpos | hneg
  · have hh : ((rows (labeled threshold t s)).map posCut).countP (z < ·) < r :=
      padded_before (X := (Fin (N+1))ᵒᵈ) (s := (rows (labeled threshold t s)).map posCut)
        (m := 0) hpos
    rw [rows, Multiset.map_map, Multiset.countP_map] at hh
    unfold errors countRows
    refine lt_of_le_of_lt (card_le_card ?_) (show
      (univ.filter fun i => z < posCut (labeled threshold t s i)).card < r from hh)
    intro i hi
    simp [threshold, labeled, posCut] at hi ⊢
    split <;> simp only [Fin.lt_def, Fin.val_succ, Fin.val_zero] <;> omega
  · have hz' : t ≤ z := by
      apply padded_all (m := Fin.last N) (s := (rows (labeled threshold t s)).map negCut)
        hneg (Fin.le_last _)
      intro y hy
      obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hy
      obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hw
      simp [negCut, labeled, threshold]
      split <;> simp only [Fin.le_def, Fin.val_castSucc, Fin.val_last] <;> omega
    omega

lemma few_right {t a b : Fin (N+1)} {s : Fin n → Fin N}
    (ha : b ≤ a) (hb : t < b) (h : BagInterior (cutInput r (labeled threshold t s)) a) :
    errors t b s < r := by
  obtain ⟨z,hz,haz⟩ := h.2
  rcases Multiset.mem_add.mp hz with hpos | hneg
  · have hz' : z ≤ t := by
      apply padded_all (X := (Fin (N+1))ᵒᵈ) (m := 0)
        (s := (rows (labeled threshold t s)).map posCut) (P := fun x => (show Fin (N+1) from x) ≤ t)
        hpos (Fin.zero_le _)
      intro y hy
      obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hy
      obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hw
      simp [posCut, labeled, threshold]
      split <;> simp only [Fin.le_def, Fin.val_succ, Fin.val_zero] <;> omega
    omega
  · have hh := padded_before (s := (rows (labeled threshold t s)).map negCut)
      (m := Fin.last N) hneg
    rw [rows, Multiset.map_map, Multiset.countP_map] at hh
    unfold errors countRows
    refine lt_of_le_of_lt (card_le_card ?_) (show
      (univ.filter fun i => negCut (labeled threshold t s i) < z).card < r from hh)
    intro i hi
    simp [threshold, labeled, negCut] at hi ⊢
    split <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_last] <;> omega

end CutAccuracy

section TailConversion
variable {r : ℕ}

lemma errors_tail (p : PMF (Fin N)) (t b : Fin (N+1))
    (h : α < risk p (threshold b) (threshold t)) :
    (∑ s : Fin n → Fin N, if errors t b s < r then iid p s else 0) ≤
      Real.exp (r - n * (1 - Real.exp (-1)) * α) := by
  let w := fun x => (p x).toReal *
    (if threshold b x ≠ threshold t x then Real.exp (-1) else 1)
  have hw : ∑ x, w x = 1 - (1 - Real.exp (-1)) * risk p (threshold b) (threshold t) := by
    unfold risk
    conv_rhs => lhs; rw [← mass_one p]
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    unfold w
    split <;> ring
  have hw0 (x) : 0 ≤ w x := by unfold w; split <;> positivity
  calc
    _ ≤ ∑ s : Fin n → Fin N, Real.exp r * ∏ i, w (s i) := by
      refine sum_le_sum fun s _ => ?_
      split
      next hs =>
        unfold w
        rw [prod_mul_distrib, ← Finset.prod_filter, prod_const, ← Real.exp_natCast_mul,
          mul_left_comm, ← Real.exp_add]
        apply le_mul_of_one_le_right (prod_nonneg fun _ _ => ENNReal.toReal_nonneg)
        apply Real.one_le_exp_iff.mpr
        unfold errors countRows at hs
        linarith [Nat.cast_le (α := ℝ) |>.mpr hs.le]
      next => exact mul_nonneg (Real.exp_nonneg _) (prod_nonneg fun _ _ => hw0 _)
    _ = Real.exp r * (∑ x, w x) ^ n := by
      rw [← mul_sum, ← Fintype.prod_sum (fun (_ : Fin n) (x : Fin N) => w x)]
      simp
    _ ≤ Real.exp r * Real.exp (-((1 - Real.exp (-1)) * α)) ^ n := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      apply pow_le_pow_left₀ (sum_nonneg fun _ _ => hw0 _)
      rw [hw]
      have hd : 0 ≤ 1 - Real.exp (-1) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))
      linarith [mul_le_mul_of_nonneg_left h.le hd, Real.add_one_le_exp (-((1 - Real.exp (-1)) * α))]
    _ = _ := by rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; ring

lemma cut_witnesses (p : PMF (Fin N)) (t : Fin (N+1)) (ha : 0 ≤ α) :
    ∃ B : Finset (Fin (N+1)), B.card ≤ 2 ∧
      (∀ b ∈ B, α < risk p (threshold b) (threshold t)) ∧
      ∀ (s : Fin n → Fin N) a, α < risk p (threshold a) (threshold t) →
        BagInterior (cutInput r (labeled threshold t s)) a → ∃ b ∈ B, errors t b s < r := by
  let bad := fun a => α < risk p (threshold a) (threshold t)
  let L := univ.filter fun a => bad a ∧ a < t
  let R := univ.filter fun a => bad a ∧ t < a
  let U := L.filter fun x => ∀ y ∈ L, y ≤ x
  let V := R.filter fun x => ∀ y ∈ R, x ≤ y
  have hu : U.card ≤ 1 := card_le_one.mpr fun x hx y hy =>
    le_antisymm ((mem_filter.mp hy).2 x (mem_filter.mp hx).1)
      ((mem_filter.mp hx).2 y (mem_filter.mp hy).1)
  have hv : V.card ≤ 1 := card_le_one.mpr fun x hx y hy =>
    le_antisymm ((mem_filter.mp hx).2 y (mem_filter.mp hy).1)
      ((mem_filter.mp hy).2 x (mem_filter.mp hx).1)
  refine ⟨U ∪ V, (card_union_le _ _).trans (by omega), ?_, ?_⟩
  · intro b hb
    rcases mem_union.mp hb with hh | hh <;> exact (mem_filter.mp (mem_filter.mp hh).1).2.1
  intro s a hbad hi
  rcases lt_trichotomy a t with h | rfl | h
  · have hm : a ∈ L := mem_filter.mpr ⟨mem_univ _, hbad, h⟩
    have hn : L.Nonempty := ⟨a,hm⟩
    have hx := max'_mem L hn
    exact ⟨_, mem_union_left _ (mem_filter.mpr ⟨hx, fun _ hy => le_max' L _ hy⟩),
      few_left (le_max' L _ hm) (mem_filter.mp hx).2.2 hi⟩
  · simp [risk] at hbad
    exact False.elim (not_lt_of_ge ha hbad)
  · have hm : a ∈ R := mem_filter.mpr ⟨mem_univ _, hbad, h⟩
    have hn : R.Nonempty := ⟨a,hm⟩
    have hx := min'_mem R hn
    exact ⟨_, mem_union_right _ (mem_filter.mpr ⟨hx, fun _ hy => min'_le R _ hy⟩),
      few_right (min'_le R _ hm) (mem_filter.mp hx).2.2 hi⟩

end TailConversion

section ProperConversion
variable {r : ℕ}

lemma pmf_event_real {X : Type} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (q : PMF X) (P : X → Prop) [DecidablePred P] :
    (q.toMeasure {x | P x}).toReal = eventMass q P := by
  rw [PMF.toMeasure_apply_fintype, ENNReal.toReal_sum]
  · apply sum_congr rfl
    intro x _
    by_cases h : P x <;> simp [h]
  · intro x _
    by_cases h : P x <;> simp [h, PMF.apply_ne_top]

theorem fromIP_pac {A : Multiset (Fin (N+1)) → PMF (Fin (N+1))}
    (ha : 0 ≤ α) (hb : 0 ≤ β)
    (hu : ∀ s : Multiset (Fin (N+1)), s.card = r+r →
      (A s).toMeasure {z | ¬ BagInterior s z} ≤ ENNReal.ofReal β) :
    PAC threshold (fromIP r A (n := n)) α
      (β + 2 * Real.exp (r - n * (1 - Real.exp (-1)) * α)) := by
  classical
  intro p t
  let bad := fun a => α < risk p (threshold a) (threshold t)
  let F := fun s : Fin n → Fin N => cutInput r (labeled threshold t s)
  obtain ⟨B,hB,hbad,hw⟩ := cut_witnesses (n := n) (r := r) p t ha
  have hn (s : Fin n → Fin N) : 0 ≤ iid p s :=
    prod_nonneg fun _ _ => ENNReal.toReal_nonneg
  have he : failure threshold (fromIP r A (n := n)) p t α =
      ∑ s, iid p s * eventMass (A (F s)) bad := by
    unfold failure eventMass
    simp_rw [mul_sum, mul_ite, mul_zero]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    by_cases h : bad a
    · simp [bad] at h
      simp [bad,h,F,fromIP]
    · change ¬ α < risk p (threshold a) (threshold t) at h
      simp [bad,h]
  rw [he]
  calc
    _ ≤ ∑ s, (iid p s * β + ∑ b ∈ B, if errors t b s < r then iid p s else 0) := by
      refine sum_le_sum fun s _ => ?_
      by_cases h : ∃ b ∈ B, errors t b s < r
      · obtain ⟨b,hb',hsmall⟩ := h
        have hle : eventMass (A (F s)) bad ≤ 1 := by
          rw [← mass_one (A (F s))]
          apply sum_le_sum
          intro a _
          split <;> simp
        refine (mul_le_of_le_one_right (hn s) hle).trans (le_add_of_nonneg_of_le
          (mul_nonneg (hn s) hb) ?_)
        exact (show iid p s = if errors t b s < r then iid p s else 0 by rw [ite_eq_left hsmall]).le.trans
          (single_le_sum (f := fun b => if errors t b s < r then iid p s else 0)
            (fun _ _ => by split <;> simp [hn]) hb')
      · refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left ?_ (hn s))
          (sum_nonneg fun _ _ => by split <;> simp [hn])
        rw [← pmf_event_real, ← ENNReal.toReal_ofReal hb]
        apply ENNReal.toReal_mono ENNReal.ofReal_ne_top
        refine le_trans (measure_mono ?_) (hu (F s) (cutInput_card _ _))
        exact fun a ha' hi => h (hw s a ha' hi)
    _ = β + ∑ b ∈ B, ∑ s : Fin n → Fin N, if errors t b s < r then iid p s else 0 := by
      rw [sum_add_distrib, ← sum_mul, iid_mass, one_mul, sum_comm]
    _ ≤ _ := by
      apply add_le_add_right
      refine (sum_le_sum (fun b hb' => errors_tail (r := r) (n := n) p t b (hbad b hb'))).trans ?_
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hB) (Real.exp_nonneg _)

theorem bag_threshold_upper (r : ℕ) (he : 0 ≤ ε) (ha : 0 ≤ α) :
    ProbApproxDP (fun s : Fin n → Fin N × Bool => (fromIP r (bagIP ε) s).toMeasure)
      HammingAdj (4*ε) 0 ∧ PAC threshold (fromIP r (bagIP ε) (N := N) (n := n)) α
      (((N : ℝ)+1) * Real.exp (-(ε * (r+r : ℕ) / 4)) +
        2 * Real.exp (r - n * (1 - Real.exp (-1)) * α)) := by
  have hp := bagIP_private (X := Fin (N+1)) he
  constructor
  · have hh := fromIP_private (n := n) (N := N) (r := r) (A := bagIP ε)
      (ε := ε) (δ := 0) ⟨hp.1, he, le_rfl, fun _ _ h => hp.2.2.2 _ _ h.1⟩
    simpa [twiceSlack, show ε+ε+(ε+ε) = 4*ε by ring] using hh
  · apply fromIP_pac ha (by positivity)
    intro s hs
    simpa [hs] using bagIP_tail he s

end ProperConversion

section UniformRow
variable {X : Type} [LinearOrder X] [Fintype X] [Nonempty X] {r : ℕ}

omit [Nonempty X] in
lemma count_mass (s : Multiset X) : (∑ x, (s.count x : ℝ)) = s.card := by
  exact_mod_cast Multiset.sum_count_eq_card (s := univ) (m := s) (fun _ _ => mem_univ _)

def uniformRow (s : Multiset X) : PMF X :=
  if h : 0 < s.card then
    weightedPMF (fun x => (s.count x : ℝ)) (fun _ => by positivity)
      (by rw [count_mass]; positivity)
  else PMF.pure (Classical.arbitrary X)

variable [MeasurableSpace X] [MeasurableSingletonClass X]

lemma uniformRow_event (s : Multiset X) (hs : 0 < s.card) (E : Set X)
    [DecidablePred (· ∈ E)] :
    (uniformRow s).toMeasure E =
      ENNReal.ofReal ((s.countP (· ∈ E) : ℝ) / s.card) := by
  have he : (∑ x, if x ∈ E then (s.count x : ℝ) else 0) = s.countP (· ∈ E) := by
    clear hs
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons a s ih =>
      rw [Multiset.countP_cons, Nat.cast_add, ← ih]
      have hterm (x : X) : (if x ∈ E then ((a ::ₘ s).count x : ℝ) else 0) =
          (if x ∈ E then (s.count x : ℝ) else 0) +
            (if x = a then (if a ∈ E then (1:ℝ) else 0) else 0) := by
        by_cases hx : x = a
        · subst x; by_cases ha : a ∈ E <;> simp [ha]
        · simp [hx]
      simp_rw [hterm]
      rw [sum_add_distrib]
      simp
  rw [PMF.toMeasure_apply_fintype, ← he, sum_div,
    ENNReal.ofReal_sum_of_nonneg (by intro i _; split <;> positivity)]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ E
  · rw [Set.indicator_of_mem hi, uniformRow, dite_eq_left hs, weightedPMF_apply,
      count_mass, ite_eq_left hi]
  · simp [hi]

theorem uniformRow_exact (s : Multiset X) (hs : 0 < s.card) :
    (uniformRow s).toMeasure {z | ¬ BagInterior s z} = 0 := by
  classical
  rw [uniformRow_event s hs, Multiset.countP_eq_zero.mpr
    (show ∀ x ∈ s, x ∉ {z | ¬ BagInterior s z} from
      fun x hx h => h ⟨⟨x,hx,le_rfl⟩,⟨x,hx,le_rfl⟩⟩)]
  simp

lemma uniformRow_close {s t : Multiset X} (hr : 0 < r)
    (hs : r ≤ s.card) (ht : r ≤ t.card)
    (h : ∀ P : X → Prop, ∀ [DecidablePred P], s.countP P ≤ t.countP P + 1)
    (hc : t.card ≤ s.card ∨ s ≤ t ∧ t.card ≤ s.card + 1) :
    EpsDeltaClose (uniformRow s).toMeasure (uniformRow t).toMeasure 0 (1 / r) := by
  classical
  intro E _
  have hs' := hr.trans_le hs
  have ht' := hr.trans_le ht
  rw [Real.exp_zero, ENNReal.ofReal_one, one_mul, uniformRow_event s hs',
    uniformRow_event t ht', ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  let P := fun x => x ∈ E
  have hr' : (0 : ℝ) < r := by positivity
  have hsR : (r : ℝ) ≤ s.card := by exact_mod_cast hs
  have htR : (r : ℝ) ≤ t.card := by exact_mod_cast ht
  rcases hc with hle | ⟨hle, hcard⟩
  · calc
      _ ≤ ((t.countP P : ℝ) + 1) / s.card := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast h P
      _ ≤ _ := by
        rw [add_div]
        exact add_le_add (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (by exact_mod_cast hle)) (one_div_le_one_div_of_le hr' hsR)
  · have hm : (s.countP P : ℝ) ≤ t.countP P :=
      by exact_mod_cast Multiset.countP_le_of_le P hle
    have hu : (s.countP P : ℝ) ≤ s.card := by exact_mod_cast Multiset.countP_le_card P s
    have hv : (t.card : ℝ) ≤ s.card + 1 := by exact_mod_cast hcard
    refine le_trans ?_ (add_le_add (div_le_div_of_nonneg_right hm (by positivity))
      (one_div_le_one_div_of_le hr' htR))
    rw [← add_div, div_le_div_iff₀ (by positivity) (by positivity)]
    change (s.countP P : ℝ) * _ ≤ _
    nlinarith [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α := ℝ) (s.countP P))]

theorem uniformRow_band (hr : 0 < r) :
    ProbApproxDP (fun s : Multiset X => (uniformRow s).toMeasure) (bandAdj r) 0 (1/r) := by
  refine ⟨fun _ => by infer_instance, le_rfl, by positivity, ?_⟩
  rintro s t ⟨h,hs,ht⟩
  apply uniformRow_close hr hs.1 ht.1
  · intro P _
    rcases h with rfl | ⟨x,rfl⟩ | ⟨x,rfl⟩
    · omega
    all_goals rw [Multiset.countP_cons]; split <;> omega
  · rcases h with rfl | ⟨x,rfl⟩ | ⟨x,rfl⟩
    · exact .inl le_rfl
    · exact .inl (by simp)
    · exact .inr ⟨Multiset.le_cons_self _ _, by simp⟩

theorem uniformRow_wrapper (m : X) (hm : ∀ x, x ≤ m) (hr : 0 < r) :
    ProbApproxDP (fun s => (uniformRow (padRanks r m s)).toMeasure) AddRemoveAdj 0 (1/r) ∧
    ∀ s : Multiset X, s.card = r →
      (uniformRow (padRanks r m s)).toMeasure {z | ¬ BagInterior s z} = 0 := by
  constructor
  · refine ⟨fun _ => by infer_instance, le_rfl, by positivity, ?_⟩
    intro s t h
    apply uniformRow_close hr (padRanks_card _ _ _).ge (padRanks_card _ _ _).ge
    · intro P _
      rcases padRanks_stable r m h with he | ⟨u,a,b,he,hf⟩
      · rw [he]; omega
      · rw [he,hf,Multiset.countP_cons,Multiset.countP_cons]; split_ifs <;> omega
    · exact .inl (by rw [padRanks_card, padRanks_card])
  · intro s hs
    rw [padRanks_exact m hm _ hs]
    exact uniformRow_exact _ (by omega)

end UniformRow

theorem row_threshold_upper {r : ℕ} (hr : 0 < r) (ha : 0 ≤ α) :
    ProbApproxDP (fun s : Fin n → Fin N × Bool => (fromIP r uniformRow s).toMeasure)
      HammingAdj 0 (2/r) ∧ PAC threshold (fromIP r uniformRow (N := N) (n := n)) α
      (2 * Real.exp (r - n * (1 - Real.exp (-1)) * α)) := by
  constructor
  · have hh := fromIP_private (n := n) (N := N) (r := r) (A := uniformRow)
      (uniformRow_band (by omega))
    have he : twiceSlack (0+0) (twiceSlack 0 (1/((r+r : ℕ) : ℝ))) = 2/r := by
      simp only [twiceSlack, add_zero, Real.exp_zero, one_mul, Nat.cast_add]
      field_simp
      ring
    rw [he] at hh
    simpa using hh
  · rw [← zero_add (2 * Real.exp _)]
    apply fromIP_pac ha le_rfl
    intro s hs
    rw [uniformRow_exact s (by omega), ENNReal.ofReal_zero]

section SpecAuditWitnesses

theorem row_wrapper_witness :
    ProbApproxDP (fun s : Multiset (Fin (N+1)) =>
      (uniformRow (padRanks 32 (Fin.last N) s)).toMeasure) AddRemoveAdj 0 (1/32) ∧
    ∀ s : Multiset (Fin (N+1)), s.card = 32 →
      (uniformRow (padRanks 32 (Fin.last N) s)).toMeasure {z | ¬ BagInterior s z} = 0 := by
  simpa using uniformRow_wrapper (Fin.last N) Fin.le_last (r := 32) (by decide)

theorem row_vc_threshold_witness :
    VCOne (threshold (N := N)) ∧
    ProbApproxDP (fun s : Fin 160 → Fin N × Bool => (fromIP 16 uniformRow s).toMeasure)
      HammingAdj 0 (1/8) ∧
    PAC threshold (fromIP 16 uniformRow (N := N) (n := 160)) (1/4) (1/4) := by
  obtain ⟨hp,hu⟩ := row_threshold_upper (n := 160) (N := N) (r := 16) (α := 1/4)
    (by decide) (by norm_num)
  refine ⟨threshold_vc, by norm_num at hp; exact hp, pac_mono hu le_rfl ?_⟩
  have he : Real.exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) Real.exp_one_gt_two.le
  have hh : Real.exp ((16 : ℕ) - (160 : ℕ) * (1 - Real.exp (-1)) * (1/4)) ≤
      Real.exp (-4) := by
    apply Real.exp_le_exp.mpr
    push_cast
    linarith
  linarith [exp_four, Real.exp_pos (-4)]

/-- The same sample budget cannot achieve pure privacy on sufficiently large domains. -/
theorem pure_threshold_rejected [NeZero N] (hn : 2 * 3^n ≤ N)
    (A : (Fin n → Fin N × Bool) → PMF (Fin (N+1))) :
    ¬ (ProbApproxDP (fun s => (A s).toMeasure) HammingAdj 1 0 ∧
      PAC threshold A (1/4) (1/4)) := by
  rintro ⟨hp,hu⟩
  have h := threshold_packing (A := A) hp hu (by norm_num)
  have he := pow_le_pow_left₀ (Real.exp_nonneg _) Real.exp_one_lt_three.le n
  rw [← Real.exp_natCast_mul] at he
  have hn' : 2 * (3 : ℝ)^n ≤ N := by exact_mod_cast hn
  simp only [mul_zero, sub_zero, mul_one] at h he
  linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) n]

end SpecAuditWitnesses

section Buffer
variable {X : Type} [LinearOrder X]

def discard (k : ℕ) (s : Multiset X) : Multiset X := ↑((s.sort (· ≤ ·)).drop k)

lemma discard_card (k : ℕ) (s : Multiset X) : (discard k s).card = s.card - k := by
  simp [discard]

lemma discard_insertion (x : X) (s : Multiset X) {k : ℕ} (hk : k ≤ s.card) :
    ∃ a, discard k (x ::ₘ s) = a ::ₘ discard k s := by
  apply one_more
  · unfold discard
    rw [sort_insert]
    apply Multiset.coe_le.mpr
    apply List.Sublist.subperm
    apply List.Sublist.drop
    generalize s.sort (· ≤ ·) = l
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.orderedInsert_cons]
      split
      · exact .cons _ (.refl _)
      · exact .cons_cons _ ih
  · rw [discard_card, discard_card, Multiset.card_cons]
    omega

lemma inserted_prefix (x : X) (l : List X) (t : ℕ) :
    (l.orderedInsert (· ≤ ·) x).take t = l.take t ∨
    (l.orderedInsert (· ≤ ·) x).drop (t+1) = l.drop t := by
  induction l generalizing t with
  | nil => exact .inr (by simp)
  | cons a l ih =>
    cases t with
    | zero => exact .inl rfl
    | succ t =>
      rw [List.orderedInsert_cons]
      split
      · exact .inr rfl
      · rcases ih t with he | he
        · exact .inl (by simp only [List.take_succ_cons, he])
        · exact .inr he

/-- Either keep the buffer and propagate one extra row, or shift by one
and synchronize. The decision depends only on the fixed scoring prefix. -/
theorem buffer_sync (x : X) (s : Multiset X) {t j : ℕ} (hs : 3*t ≤ s.card) (hj : j < 2*t) :
    (firstRanks t (x ::ₘ s) = firstRanks t s ∧
      ∃ a, discard (t+j) (x ::ₘ s) = a ::ₘ discard (t+j) s) ∨
    (firstRanks t (x ::ₘ s) ≠ firstRanks t s ∧
      RankAdj (firstRanks t (x ::ₘ s)) (firstRanks t s) ∧
      discard (t+(j+1)) (x ::ₘ s) = discard (t+j) s) := by
  by_cases he : firstRanks t (x ::ₘ s) = firstRanks t s
  · exact .inl ⟨he, discard_insertion _ _ (by omega)⟩
  refine .inr ⟨he, ranks_stable _ _ (by omega), ?_⟩
  obtain h | h := inserted_prefix x (s.sort (· ≤ ·)) t
  · exact False.elim (he (by unfold firstRanks; rw [sort_insert, h]))
  · have hh := congrArg (List.drop j) h
    rw [List.drop_drop, List.drop_drop] at hh
    unfold discard
    rw [sort_insert, show t+(j+1) = t+1+j by omega, hh]

def bufferLaw (b : ℝ) (t : ℕ) : PMF (Fin (2*t+1)) :=
  boltzmannPMF b (fun (_ : Unit) j => -|(j.val : ℝ) - t|) ()

theorem buffer_ratio {b : ℝ} (hb : 0 ≤ b) {t : ℕ} (i j : Fin (2*t+1))
    (hij : i.val ≤ j.val + 1) (hji : j.val ≤ i.val + 1) :
    bufferLaw b t i ≤ ENNReal.ofReal (Real.exp b) * bufferLaw b t j := by
  unfold bufferLaw
  rw [boltzmannPMF_apply, boltzmannPMF_apply, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
    ← mul_div_assoc, ← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_right _ (expPartition_pos _ _ _).le
  apply Real.exp_le_exp.mpr
  have hd : |(j.val : ℝ) - i.val| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [show (i.val : ℝ) ≤ j.val + 1 by exact_mod_cast hij,
      show (j.val : ℝ) ≤ i.val + 1 by exact_mod_cast hji]
  have ha := abs_add_le ((j.val : ℝ) - i.val) (i.val - (t : ℝ))
  rw [sub_add_sub_cancel] at ha
  nlinarith [mul_le_mul_of_nonneg_left (ha.trans (add_le_add_left hd _)) hb]

end Buffer

section RecursiveIP

/-- Inverse CDF on the open unit interval. The endpoints have measure zero. -/
def laplaceQuantile (b u : ℝ) :=
  if u ≤ 1/2 then Real.log (2*u) / b else -Real.log (2*(1-u)) / b

lemma laplaceQuantile_measurable (b : ℝ) : Measurable (laplaceQuantile b) := by
  unfold laplaceQuantile
  apply Measurable.ite (measurableSet_le measurable_id measurable_const) <;> fun_prop

abbrev StopTable (D n : ℕ) := Fin D → Fin (n+1) → Bool

/-- Index none supplies the shared threshold. Each level has its own independent
coordinate. Only finitely many integer heavy scores can occur. -/
def stopTable (D n t : ℕ) (b : ℝ) (u : Option (Fin D) → ℝ) : StopTable D n :=
  fun i k => if 3*(t : ℝ)/4 + laplaceQuantile b (u none) ≤
    k.val + laplaceQuantile b (u (some i)) then true else false

lemma stopTable_measurable (D n t : ℕ) (b : ℝ) : Measurable (stopTable D n t b) := by
  refine Measurable.of_eval fun i => Measurable.of_eval fun k => ?_
  exact Measurable.ite (measurableSet_le
    (measurable_const.add ((laplaceQuantile_measurable b).comp (measurable_pi_apply none)))
    (measurable_const.add ((laplaceQuantile_measurable b).comp (measurable_pi_apply (some i)))))
    measurable_const measurable_const

def stopLaw (D n t : ℕ) (b : ℝ) : PMF (StopTable D n) := by
  let μ : Measure ℝ := volume.restrict (Set.Icc 0 1)
  haveI : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Icc]⟩
  let ν : Measure (Option (Fin D) → ℝ) := Measure.pi fun _ => μ
  haveI : IsProbabilityMeasure ν := by unfold ν; infer_instance
  haveI : IsProbabilityMeasure (ν.map (stopTable D n t b)) := by
    constructor
    rw [Measure.map_apply (stopTable_measurable _ _ _ _) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]
  exact (ν.map (stopTable D n t b)).toPMF

end RecursiveIP

section HeavyPath
variable {M : ℕ}

def treeHeight (M : ℕ) := Nat.clog 2 (M+1)

def clampLeaf (M x : ℕ) : Fin (M+1) := ⟨min x M, by omega⟩

/-- Nodes are indexed by depth and horizontal position, counting from zero.
Addresses beyond the end of a level have weight zero. -/
def nodeMass (s : Multiset (Fin (M+1))) (d v : ℕ) :=
  s.countP fun x => x.val / 2^(treeHeight M - d) = v

def splitMass (s : Multiset (Fin (M+1))) (d v : ℕ) :=
  min (nodeMass s (d+1) (2*v)) (nodeMass s (d+1) (2*v+1))

abbrev NodeAddr (M : ℕ) := Fin (treeHeight M) × Fin (2^treeHeight M)

def nodeQuality (s : Multiset (Fin (M+1))) (v : NodeAddr M) :=
  splitMass s v.1.val v.2.val

def heavyScore (s : Multiset (Fin (M+1))) := univ.sup (nodeQuality s)

def pathAddr (s : Multiset (Fin (M+1))) : ℕ → ℕ
  | 0 => 0
  | d+1 =>
    let v := pathAddr s d
    if nodeMass s (d+1) (2*v) < nodeMass s (d+1) (2*v+1) then 2*v+1 else 2*v

def branchDepth (s : Multiset (Fin (M+1))) (x : Fin (M+1)) : Fin (treeHeight M+1) :=
  (univ.filter fun d : Fin (treeHeight M+1) =>
    x.val / 2^(treeHeight M - d.val) = pathAddr s d.val).sup id

def depthInput (t : ℕ) (s : Multiset (Fin (M+1))) : Multiset (Fin (treeHeight M+1)) :=
  discard (X := (Fin (treeHeight M+1))ᵒᵈ) (2*t) (s.map (branchDepth s))

def middleLeaf (M d v : ℕ) :=
  clampLeaf M ((2*v+1) * 2^(treeHeight M - (d+1)) - 1)

def heavyDraw (b : ℝ) (s : Multiset (Fin (M+1))) : PMF (Fin (M+1)) := by
  classical
  let V := {v : NodeAddr M // 0 < nodeQuality s v}
  exact if h : Nonempty V then
    letI : Nonempty V := h
    (boltzmannPMF b (fun (_ : Unit) (v : V) => (nodeQuality s v.val : ℝ)) ()).map
      (fun v => middleLeaf M v.val.1.val v.val.2.val)
  else PMF.pure 0

def liftDraw (b : ℝ) (s c : Multiset (Fin (M+1))) (d : Fin (treeHeight M+1)) :
    PMF (Fin (M+1)) :=
  let v := pathAddr s d.val
  let w := 2^(treeHeight M - d.val)
  let k := if d.val < treeHeight M then 2 else 1
  let leaf := fun i : Fin (k+1) =>
    if i.val = 0 then clampLeaf M (v*w)
    else if i.val = 1 then clampLeaf M ((v+1)*w-1)
    else middleLeaf M d.val v
  (boltzmannPMF b (fun (_ : Unit) i => bagScore c (leaf i)) ()).map leaf

def rightDiscard (k : ℕ) (s : Multiset (Fin (M+1))) : Multiset (Fin (M+1)) :=
  discard (X := (Fin (M+1))ᵒᵈ) k s

def coreRows (t j k : ℕ) (s : Multiset (Fin (M+1))) :=
  rightDiscard (t+k) (discard (t+j) s)

def scoringRows (t j : ℕ) (s : Multiset (Fin (M+1))) : Multiset (Fin (M+1)) :=
  firstRanks t s + (show Multiset (Fin (M+1)) from
    firstRanks (X := (Fin (M+1))ᵒᵈ) t (discard (X := Fin (M+1)) (t+j) s))

theorem core_card (s : Multiset (Fin (M+1))) (t j k : ℕ) :
    (coreRows t j k s).card = s.card - (2*t+j+k) := by
  have he : (coreRows t j k s).card = (discard (t+j) s).card - (t+k) :=
    discard_card (X := (Fin (M+1))ᵒᵈ) _ _
  rw [he, discard_card]
  omega

theorem depthInput_card (s : Multiset (Fin (M+1))) (t : ℕ) :
    (depthInput t s).card = s.card - 2*t := by
  exact (discard_card (X := (Fin (treeHeight M+1))ᵒᵈ) (2*t) (s.map (branchDepth s))).trans
    (congrArg (fun k => k - 2*t) (Multiset.card_map (branchDepth s) s))

theorem recursive_size (s : Multiset (Fin (M+1))) {D t : ℕ}
    (j k : Fin (2*t+1)) (hs : (8*(D+1)+2)*t ≤ s.card) :
    4*t ≤ (coreRows t j k s).card ∧
    (8*D+2)*t ≤ (depthInput t (coreRows t j k s)).card := by
  rw [depthInput_card, core_card]
  have he : (8*(D+1)+2)*t = (8*D+2)*t + 8*t := by ring
  have h₀ : 2*t ≤ (8*D+2)*t := Nat.mul_le_mul_right _ (by omega)
  omega

/-- Fuel is the public universe recursion depth. The table is sampled once
before recursion. The two truncated buffers are sampled anew at each level. -/
def runIP (b : ℝ) (t n : ℕ) : (D M : ℕ) → StopTable D n →
    Multiset (Fin (M+1)) → PMF (Fin (M+1))
  | 0, _, _, s => bagIP (2*b) s
  | D+1, M, table, s =>
    (bufferLaw b t).bind fun j =>
    (bufferLaw b t).bind fun k =>
      let a := coreRows t j k s
      let g := clampLeaf n (heavyScore a)
      if table 0 g then heavyDraw b a
      else (runIP b t n D (treeHeight M) (fun i => table i.succ) (depthInput t a)).bind
        (liftDraw b a (scoringRows t j s))

def recIP (b : ℝ) (t : ℕ) (s : Multiset (Fin (M+1))) : PMF (Fin (M+1)) :=
  let D := depth (M+1)
  (stopLaw D s.card t b).bind fun table => runIP b t s.card D M table s

theorem recIP_probability (b : ℝ) (t : ℕ) (s : Multiset (Fin (M+1))) :
    IsProbabilityMeasure (recIP b t s).toMeasure := by infer_instance

theorem recIP_base (b : ℝ) (t : ℕ) (s : Multiset (Fin (M+1))) (hm : M+1 ≤ 8) :
    recIP b t s = bagIP (2*b) s := by
  have hd : depth (M+1) = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' _ hm)
  dsimp only [recIP]
  rw [hd]
  exact PMF.bind_const _ _

end HeavyPath

section RecursiveBounds
variable {M : ℕ}

lemma nodeMass_change {s t : Multiset (Fin (M+1))} (h : AddRemoveAdj s t) (d v : ℕ) :
    nodeMass s d v ≤ nodeMass t d v + 1 := by
  unfold nodeMass
  rcases h with rfl | ⟨x,rfl⟩ | ⟨x,rfl⟩
  · omega
  all_goals rw [Multiset.countP_cons]; split <;> omega

theorem heavyScore_change {s t : Multiset (Fin (M+1))} (h : AddRemoveAdj s t) :
    heavyScore s ≤ heavyScore t + 1 := by
  refine Finset.sup_le fun v hv => ?_
  have hq : nodeQuality t v ≤ heavyScore t := le_sup (f := nodeQuality t) hv
  have hl := nodeMass_change h (v.1.val+1) (2*v.2.val)
  have hr := nodeMass_change h (v.1.val+1) (2*v.2.val+1)
  unfold nodeQuality splitMass at hq ⊢
  omega

theorem heavyScore_le (s : Multiset (Fin (M+1))) : heavyScore s ≤ s.card := by
  refine Finset.sup_le fun v _ => ?_
  exact (min_le_left _ _).trans (Multiset.countP_le_card _ _)

/-- The shared threshold shift preserves continuation. An additional shift of
two units in the stopping noise preserves the first heavy stop. -/
theorem heavy_stop_shift {s t : Multiset (Fin (M+1))} (h : AddRemoveAdj s t)
    (R Z c : ℝ) :
    (↑(heavyScore s) + Z < c + R → ↑(heavyScore t) + Z < c + (R+1)) ∧
    (c + R ≤ ↑(heavyScore s) + Z → c + (R+1) ≤ ↑(heavyScore t) + (Z+2)) := by
  have h₁ : (heavyScore s : ℝ) ≤ heavyScore t + 1 := by exact_mod_cast heavyScore_change h
  have h₂ : (heavyScore t : ℝ) ≤ heavyScore s + 1 := by
    exact_mod_cast heavyScore_change (addRemoveAdj_symm h)
  constructor <;> intro hh <;> linarith

theorem recIP_base_upper {b : ℝ} (t : ℕ) (hm : M+1 ≤ 8) (hb : 0 ≤ b) :
    ProbApproxDP (fun s : Multiset (Fin (M+1)) => (recIP b t s).toMeasure)
      AddRemoveAdj (2*b) 0 ∧
    ∀ s : Multiset (Fin (M+1)), 2*t ≤ s.card →
      (recIP b t s).toMeasure {z | ¬ BagInterior s z} ≤
        ENNReal.ofReal (8 * Real.exp (-(b*t))) := by
  simp_rw [fun s => recIP_base b t s hm]
  refine ⟨bagIP_private (by positivity), fun s hs => (bagIP_tail (by positivity) s).trans ?_⟩
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul _ _ (Real.exp_nonneg _) (by norm_num)
  · rw [Fintype.card_fin]; exact_mod_cast hm
  · apply Real.exp_le_exp.mpr
    have hh : 2*(t : ℝ) ≤ s.card := by exact_mod_cast hs
    nlinarith [mul_le_mul_of_nonneg_left hh hb]

end RecursiveBounds

section PrefixWindow
variable {X Z : Type} [LinearOrder X] {r : ℕ}

/-- Drop the first r ranks and select the next r. Padding makes this total even
for short input vectors. Use the dual order for descending depth ranks. -/
def rankWindow (m : X) (r : ℕ) (s : Multiset X) := padRanks r m (discard r s)

lemma rankWindow_exact (m : X) (hm : ∀ x, x ≤ m) (s : Multiset X) (hs : 2*r ≤ s.card) :
    rankWindow m r s = firstRanks r (discard r s) := by
  unfold rankWindow padRanks firstRanks
  rw [padRanks_sort r m hm, List.take_append_of_le_length (by
    rw [Multiset.length_sort, discard_card]; omega)]

lemma rankWindow_stable (m : X) {s t : Multiset X} (h : RankAdj s t) (hs : 2*r ≤ s.card) :
    RankAdj (rankWindow m r s) (rankWindow m r t) := by
  rcases h with rfl | ⟨u,a,b,rfl,rfl⟩
  · exact .inl rfl
  by_cases hr : r = 0
  · subst r; exact .inl (by simp [rankWindow, padRanks, firstRanks])
  rw [Multiset.card_cons] at hs
  obtain ⟨x,hx⟩ := discard_insertion a u (k := r) (by omega)
  obtain ⟨y,hy⟩ := discard_insertion b u (k := r) (by omega)
  unfold rankWindow
  rw [hx,hy]
  have hh : RankAdj (x ::ₘ discard r u) (y ::ₘ discard r u) := .inr ⟨_,_,_,rfl,rfl⟩
  simpa using mapped_ranks id m r hh

def prefixWindow (r : ℕ) (g : Z → Fin (N+1)) (s : Fin n → Z) : Multiset (Fin (N+1)) :=
  rankWindow (X := (Fin (N+1))ᵒᵈ) 0 r (rows (g ∘ s))

theorem prefixWindow_private [DecidableEq Z] (g : Z → Fin (N+1)) (hn : 2*r ≤ n)
    {A : Multiset (Fin (N+1)) → PMF (Fin (N+1))}
    (hp : ProbApproxDP (fun s => (A s).toMeasure) (bandAdj r) ε δ) :
    ProbApproxDP (fun s : Fin n → Z => (A (prefixWindow r g s)).toMeasure)
      HammingAdj (ε+ε) (twiceSlack ε δ) := by
  have hd := hp.2.2.1
  refine ⟨fun _ => by infer_instance, add_nonneg hp.2.1 hp.2.1,
    add_nonneg (mul_nonneg (Real.exp_nonneg _) hd) hd, ?_⟩
  intro s t h
  have hmap : HammingAdj (g ∘ s) (g ∘ t) := by
    unfold HammingAdj HammingDist hammingDist
    refine le_trans (card_le_card ?_) (show (univ.filter fun i => s i ≠ t i).card ≤ 1 from h)
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, fun he => (mem_filter.mp hi).2 (congrArg g he)⟩
  have hlen : 2*r ≤ (rows (g ∘ s)).card := by simpa [rows] using hn
  exact band_substitution hp (padRanks_card (X := (Fin (N+1))ᵒᵈ) _ _ _)
    (rankWindow_stable (X := (Fin (N+1))ᵒᵈ) 0 (rows_change hmap) hlen)

end PrefixWindow

section LaminarExtension
open scoped Classical
variable {X H : Type} [Fintype X] {f : H → X → Bool}

/-- The coordinates on which some member of U makes a false positive
relative to t after centering at base. -/
def fpRegion (f : H → X → Bool) (base t : H) (U : Set H) : Finset X :=
  univ.filter fun x => t ∉ supportAt f base x ∧ ∃ h ∈ U, h ∈ supportAt f base x

lemma mem_fpRegion {base t : H} {U : Set H} {x : X} :
    x ∈ fpRegion f base t U ↔ t ∉ supportAt f base x ∧ ∃ h ∈ U, h ∈ supportAt f base x := by
  simp [fpRegion]

def fpCost (f : H → X → Bool) (base t : H) (p : PMF X) (U : Set H) :=
  ∑ x ∈ fpRegion f base t U, (p x).toReal

lemma fpCost_mono (base t : H) (p : PMF X) {U V : Set H} (h : U ⊆ V) :
    fpCost f base t p U ≤ fpCost f base t p V := by
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => ENNReal.toReal_nonneg)
  intro x hx
  obtain ⟨_, ht, a, ha, he⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mem_univ _, ht, a, h ha, he⟩

lemma fpCost_add (base t : H) (p : PMF X) {U V : Set H}
    (h : Disjoint (fpRegion f base t U) (fpRegion f base t V)) :
    fpCost f base t p U + fpCost f base t p V ≤ fpCost f base t p (U ∪ V) := by
  unfold fpCost
  rw [← sum_union h]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => ENNReal.toReal_nonneg)
  intro x hx
  rcases mem_union.mp hx with hx | hx
  · obtain ⟨_, ht, a, ha, he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_univ _, ht, a, .inl ha, he⟩
  · obtain ⟨_, ht, a, ha, he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_univ _, ht, a, .inr ha, he⟩

/-- A maximal proper nonempty trace splits the version space. A coordinate
that excludes the target cannot hit both sides of this split. -/
lemma laminar_split [Fintype H] (hv : VCOne f) (base : H) (U : Set H)
    (hs : ∃ x, (U ∩ supportAt f base x).Nonempty ∧ ¬ U ⊆ supportAt f base x) :
    ∃ V W : Set H, V.Nonempty ∧ W.Nonempty ∧ V ∪ W = U ∧
      ∀ t ∈ U, Disjoint (fpRegion f base t V) (fpRegion f base t W) := by
  let T := fun x => U ∩ supportAt f base x
  let C := univ.filter fun x => (T x).Nonempty ∧ ¬ U ⊆ supportAt f base x
  obtain ⟨x,hx⟩ := hs
  obtain ⟨y,hy,hmax⟩ := exists_max_image C (fun z => (T z).toFinset.card)
    ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩
  obtain ⟨_,hy₁,hy₂⟩ := mem_filter.mp hy
  obtain ⟨w,hw,hn⟩ := Set.not_subset.mp hy₂
  refine ⟨T y, U \ supportAt f base y, hy₁, ⟨w,hw,hn⟩, ?_, ?_⟩
  · ext a
    simp only [T, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]
    tauto
  intro t ht
  apply Finset.disjoint_left.mpr
  intro z hz hz'
  obtain ⟨htz,a,⟨hau,hay⟩,haz⟩ := mem_fpRegion.mp hz
  obtain ⟨_,b,⟨hbu,hby⟩,hbz⟩ := mem_fpRegion.mp hz'
  have hyz := (laminar hv base y z ⟨a,hay,haz⟩).resolve_right (fun h => hby (h hbz))
  have hzc : z ∈ C := mem_filter.mpr ⟨mem_univ _, ⟨a,hau,haz⟩, fun h => htz (h ht)⟩
  have hlt : (T y).toFinset ⊂ (T z).toFinset := by
    refine ⟨?_, fun h => hby (Set.mem_toFinset.mp (h
      (Set.mem_toFinset.mpr (show b ∈ T z from ⟨hbu,hbz⟩)))).2⟩
    intro c hc
    obtain ⟨hu,hyc⟩ := Set.mem_toFinset.mp hc
    exact Set.mem_toFinset.mpr ⟨hu,hyz hyc⟩
  exact (not_lt_of_ge (hmax _ hzc)) (card_lt_card hlt)

/-- A list depending only on the version space and public class, simultaneously
for every target in that space and every population distribution. -/
def ExtensionSpec (f : H → X → Bool) (base : H) (U : Set H) (J : ℕ) (L : Finset H) :=
  (↑L : Set H) ⊆ U ∧ L.Nonempty ∧ L.card ≤ 2^J ∧
    ∀ t ∈ U, ∀ p : PMF X, ∃ h ∈ L,
      ((J : ℝ)+1) * fpCost f base t p {h} ≤ fpCost f base t p U

lemma extension_step {U V : Set H} {base t : H} {J : ℕ} {L K : Finset H}
    (hL : ExtensionSpec f base U J L) (hK : ExtensionSpec f base V J K)
    (ht : t ∈ U) (p : PMF X)
    (hd : Disjoint (fpRegion f base t U) (fpRegion f base t V)) :
    ∃ h ∈ L ∪ K, (((J+1 : ℕ) : ℝ)+1) * fpCost f base t p {h} ≤ fpCost f base t p (U ∪ V) := by
  obtain ⟨a,ha,ha'⟩ := hL.2.2.2 t ht p
  obtain ⟨b,hb⟩ := hK.2.1
  have hb' : fpCost f base t p {b} ≤ fpCost f base t p V :=
    fpCost_mono _ _ _ (Set.singleton_subset_iff.mpr (hK.1 hb))
  have hsum := fpCost_add base t p hd
  rcases le_total (fpCost f base t p {a}) (fpCost f base t p {b}) with hab | hba
  · refine ⟨a, mem_union_left _ ha, ?_⟩
    push_cast
    linarith
  · refine ⟨b, mem_union_right _ hb, ?_⟩
    push_cast
    linarith [mul_le_mul_of_nonneg_left hba (by positivity : 0 ≤ (J : ℝ)+1)]

theorem extension_exists [Fintype H] (hv : VCOne f) (base : H) (J : ℕ) (U : Set H) (hu : U.Nonempty) :
    ∃ L, ExtensionSpec f base U J L := by
  induction J generalizing U with
  | zero =>
    obtain ⟨a,ha⟩ := hu
    refine ⟨{a}, by simpa, by simp, by simp, fun t _ p => ⟨a, by simp, ?_⟩⟩
    simpa using fpCost_mono (f := f) base t p (Set.singleton_subset_iff.mpr ha)
  | succ J ih =>
    by_cases hs : ∃ x, (U ∩ supportAt f base x).Nonempty ∧ ¬ U ⊆ supportAt f base x
    · obtain ⟨V,W,hv',hw,rfl,hd⟩ := laminar_split hv base U hs
      obtain ⟨L,hL⟩ := ih V hv'
      obtain ⟨K,hK⟩ := ih W hw
      refine ⟨L ∪ K, ?_, hL.2.1.mono subset_union_left, ?_, ?_⟩
      · rw [coe_union]
        exact Set.union_subset_union hL.1 hK.1
      · rw [pow_succ, mul_two]
        exact (card_union_le _ _).trans (Nat.add_le_add hL.2.2.1 hK.2.2.1)
      intro t ht p
      have hh := hd t ht
      rcases ht with ht | ht
      · exact extension_step hL hK ht p hh
      · rw [Finset.union_comm, Set.union_comm]
        exact extension_step hK hL ht p hh.symm
    · obtain ⟨a,ha⟩ := hu
      refine ⟨{a}, by simpa, by simp, by rw [card_singleton]; exact Nat.one_le_pow _ _ (by decide), fun t ht p => ⟨a,by simp,?_⟩⟩
      have he : fpRegion f base t {a} = ∅ := by
        apply eq_empty_of_forall_notMem
        intro x hx
        obtain ⟨htx,b,hb,hbx⟩ := mem_fpRegion.mp hx
        have hbu := (Set.singleton_subset_iff.mpr ha) hb
        exact hs ⟨x,⟨b,hbu,hbx⟩,fun h => htx (h ht)⟩
      unfold fpCost
      rw [he,sum_empty,mul_zero]
      exact sum_nonneg fun _ _ => ENNReal.toReal_nonneg

end LaminarExtension

section ProperExtension
open scoped Classical
variable {X H : Type} [Fintype X] {f : H → X → Bool}

def missedPrefix (f : H → X → Bool) (base t : H) (p : PMF X) (U : Set H) :=
  ∑ x, if t ∈ supportAt f base x ∧ ¬ U ⊆ supportAt f base x then (p x).toReal else 0

lemma extension_risk (base t : H) (p : PMF X) {U : Set H} {h : H} (hh : h ∈ U) :
    risk p (f h) (f t) ≤ missedPrefix f base t p U + fpCost f base t p {h} := by
  unfold risk missedPrefix fpCost fpRegion
  rw [sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  by_cases e : f h x = f t x
  · rw [ite_eq_right (not_not.mpr e)]
    split_ifs <;> positivity
  rw [ite_eq_left e]
  by_cases ht : t ∈ supportAt f base x
  · have hn : ¬ U ⊆ supportAt f base x := by
      intro hu
      have hh' := hu hh
      change f h x ≠ f base x at hh'
      change f t x ≠ f base x at ht
      exact e (bool_other _ _ _ hh' (Ne.symm ht))
    rw [ite_eq_left (And.intro ht hn)]
    exact le_add_of_nonneg_right (by split <;> positivity)
  · have he : f t x = f base x := not_not.mp ht
    have hh' : h ∈ supportAt f base x := fun h' => e (h'.trans he.symm)
    have hpos : t ∉ supportAt f base x ∧ ∃ g ∈ ({h} : Set H), g ∈ supportAt f base x :=
      ⟨ht,h,rfl,hh'⟩
    rw [ite_eq_left hpos]
    exact le_add_of_nonneg_left (by split <;> positivity)

/-- The list is fixed before the choice of distribution and realizable target.
A binary split at a maximal trace replaces the multiway budget rule. -/
theorem vc_extension [Fintype H] (hv : VCOne f) (base : H) {U : Set H}
    (hu : U.Nonempty) (J : ℕ) :
    ∃ L : Finset H, (↑L : Set H) ⊆ U ∧ L.Nonempty ∧ L.card ≤ 2^J ∧
      ∀ t ∈ U, ∀ p : PMF X, ∃ h ∈ L,
        risk p (f h) (f t) ≤ missedPrefix f base t p U + 1 / ((J : ℝ)+1) := by
  obtain ⟨L,hL⟩ := extension_exists hv base J U hu
  refine ⟨L,hL.1,hL.2.1,hL.2.2.1,fun t ht p => ?_⟩
  obtain ⟨h,hh,hh'⟩ := hL.2.2.2 t ht p
  refine ⟨h,hh,(extension_risk base t p (hL.1 hh)).trans (add_le_add_right ?_ _)⟩
  rw [le_div_iff₀ (by positivity), mul_comm]
  refine hh'.trans ?_
  rw [← mass_one p]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => ENNReal.toReal_nonneg)

end ProperExtension

section Validation
variable {X H : Type} [Fintype X] [Fintype H] [Nonempty H] {b : ℝ}

def lossBit (g y : X → Bool) (x : X) : ℝ := if g x ≠ y x then 1 else 0

omit [Fintype X] in
lemma validation_atom (f : H → X → Bool) (y : X → Bool) (g h : H) (s : Fin n → X) :
    (learn f (2*b) (fun i => (s i, y (s i))) h).toReal ≤
      ∏ i, Real.exp (b * (lossBit (f g) y (s i) - lossBit (f h) y (s i))) := by
  let z := fun i => (s i, y (s i))
  have hz : Real.exp (b * quality f z g) ≤ expPartition b (quality f) z :=
    single_le_sum (f := fun a => Real.exp (b * quality f z a))
      (fun a _ => Real.exp_nonneg _) (mem_univ g)
  have he (a : H) : quality f z a = -∑ i, lossBit (f a) y (s i) := by
    simp only [quality, countRows, z, lossBit, ← sum_boole]
  unfold learn expMechPMF
  rw [boltzmannPMF_apply, show 2*b/(2*1) = b by ring,
    ENNReal.toReal_ofReal (div_nonneg (Real.exp_nonneg _) (expPartition_pos _ _ _).le)]
  refine (div_le_div_of_nonneg_left (Real.exp_nonneg _) (Real.exp_pos _) hz).trans_eq ?_
  change Real.exp (b * quality f z h) / _ = _
  rw [← Real.exp_sub, ← Real.exp_sum, ← mul_sum, sum_sub_distrib, he, he]
  congr 1
  ring

omit [Fintype H] [Nonempty H] in
lemma loss_mean (g h y : X → Bool) (p : PMF X) (hb : 0 ≤ b) (hb' : b ≤ 1/2)
    (ha : 0 ≤ α) (hg : risk p g y ≤ α/4) (hh : α < risk p h y) :
    (∑ x, (p x).toReal * Real.exp (b * (lossBit g y x - lossBit h y x))) ≤
      Real.exp (-(b*α/4)) := by
  have he := Real.add_one_le_exp b
  have hm := Real.add_one_le_exp (-b)
  have hmul := Real.exp_add b (-b)
  rw [add_neg_cancel, Real.exp_zero] at hmul
  have he2 : Real.exp b ≤ 2 := by nlinarith [Real.exp_pos b]
  have hdec : b/2 ≤ 1 - Real.exp (-b) := by
    nlinarith [mul_le_mul_of_nonneg_right he (Real.exp_nonneg (-b)),
      mul_le_mul_of_nonneg_left (show 1/2 ≤ Real.exp (-b) by linarith) hb]
  have hup : Real.exp b - 1 ≤ 2 * (1 - Real.exp (-b)) := by
    nlinarith [mul_le_mul_of_nonneg_right he2 (by linarith : 0 ≤ 1 - Real.exp (-b))]
  calc
    _ ≤ 1 + (Real.exp b - 1) * risk p g y - (1 - Real.exp (-b)) * risk p h y := by
      unfold risk
      conv_rhs => lhs; lhs; rw [← mass_one p]
      rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_le_sum fun x _ => ?_
      unfold lossBit
      have hx := ENNReal.toReal_nonneg (a := p x)
      split_ifs <;> simp only [sub_self, mul_zero, Real.exp_zero, mul_one, sub_zero, zero_sub,
        mul_neg] <;> nlinarith [mul_nonneg hx (show 0 ≤ Real.exp b + Real.exp (-b) - 2 by linarith)]
    _ ≤ _ := by
      have hc : 0 ≤ 1 - Real.exp (-b) := by linarith
      linarith [mul_le_mul_of_nonneg_left hg (by linarith : 0 ≤ Real.exp b - 1),
        mul_le_mul_of_nonneg_right hup ha, mul_le_mul_of_nonneg_left hh.le hc,
        mul_le_mul_of_nonneg_right hdec ha, Real.add_one_le_exp (-(b*α/4))]

theorem validation_tail (f : H → X → Bool) (y : X → Bool) (p : PMF X)
    (hb : 0 ≤ b) (hb' : b ≤ 1/2) (ha : 0 ≤ α) (hg : ∃ g, risk p (f g) y ≤ α/4) :
    (∑ h, if α < risk p (f h) y then
      ∑ s : Fin n → X, iid p s * (learn f (2*b) (fun i => (s i, y (s i))) h).toReal
      else 0) ≤ Fintype.card H * Real.exp (-(n*b*α/4)) := by
  obtain ⟨g,hg⟩ := hg
  rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
  refine sum_le_sum fun h _ => ?_
  split
  next hh =>
    let w := fun x => (p x).toReal * Real.exp (b * (lossBit (f g) y x - lossBit (f h) y x))
    calc
      _ ≤ ∑ s : Fin n → X, ∏ i, w (s i) := by
        refine sum_le_sum fun s _ => ?_
        unfold w
        rw [prod_mul_distrib]
        exact mul_le_mul_of_nonneg_left (validation_atom f y g h s)
          (prod_nonneg fun _ _ => ENNReal.toReal_nonneg)
      _ = (∑ x, w x) ^ n := by
        rw [← Fintype.prod_sum (fun (_ : Fin n) (x : X) => w x)]
        simp
      _ ≤ Real.exp (-(b*α/4)) ^ n := by
        exact pow_le_pow_left₀ (sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
          (Real.exp_nonneg _)) (loss_mean _ _ _ p hb hb' ha hg hh) _
      _ = _ := by rw [← Real.exp_natCast_mul]; congr 1; ring
  next => exact Real.exp_nonneg _

end Validation

/-- Conditional on a fixed public version space, the list and the validation
mechanism are chosen without access to the target or its distribution. -/
theorem vc_extension_validation {X H : Type} [Fintype X] [DecidableEq X]
    [Fintype H] [MeasurableSpace H] [MeasurableSingletonClass H]
    {f : H → X → Bool} (hv : VCOne f) (base : H) {U : Set H} (hu : U.Nonempty)
    {J : ℕ} {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1/2) (ha : 0 ≤ α)
    (hj : 1 / ((J : ℝ)+1) ≤ α/8) :
    ∃ L : Finset H, (↑L : Set H) ⊆ U ∧ L.card ≤ 2^J ∧
      ∃ A : (Fin n → X × Bool) → PMF ↥L,
        ProbApproxDP (fun s => (A s).toMeasure) HammingAdj (2*b) 0 ∧
        ∀ t ∈ U, ∀ p : PMF X, missedPrefix f base t p U ≤ α/8 →
          (∑ h : ↥L, if α < risk p (f h) (f t) then
            ∑ s : Fin n → X, iid p s * (A (labeled f t s) h).toReal else 0) ≤
              (2 : ℝ)^J * Real.exp (-(n*b*α/4)) := by
  obtain ⟨L,hsub,hne,hcard,hacc⟩ := vc_extension hv base hu J
  have : Nonempty ↥L := hne.to_subtype
  let g : ↥L → X → Bool := fun h => f h
  refine ⟨L,hsub,hcard,learn g (2*b),learn_private _ (by positivity) le_rfl,?_⟩
  intro t ht p hm
  obtain ⟨h,hh,hr⟩ := hacc t ht p
  have hg : ∃ a : ↥L, risk p (g a) (f t) ≤ α/4 :=
    ⟨⟨h,hh⟩,hr.trans (by linarith)⟩
  refine (validation_tail (n := n) g (f t) p hb hb' ha hg).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
  rw [Fintype.card_coe]
  exact_mod_cast hcard

section ReplacementBridge
variable {X : Type} [LinearOrder X] [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]

omit [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X] in
lemma rows_interior (x : Fin n → X) (z : X) : BagInterior (rows x) z ↔ Interior x z := by
  simp [BagInterior, rows, Interior]

theorem band_to_replacement {A : Multiset X → PMF X}
    (hp : ProbApproxDP (fun s => (A s).toMeasure) (bandAdj n) ε δ) (hb : 0 ≤ β)
    (hu : ∀ s : Multiset X, s.card = n →
      (A s).toMeasure {z | ¬ BagInterior s z} ≤ ENNReal.ofReal β) :
    ProbApproxDP (fun x : Fin n → X => (A (rows x)).toMeasure)
      SubstAdj (ε+ε) (twiceSlack ε δ) ∧
    IPAcc (fun x : Fin n → X => (A (rows x)).toMeasure) β := by
  have hd := hp.2.2.1
  have hc (x : Fin n → X) : (rows x).card = n := by simp [rows]
  refine ⟨⟨fun _ => by infer_instance, add_nonneg hp.2.1 hp.2.1,
    add_nonneg (mul_nonneg (Real.exp_nonneg _) hd) hd,
    fun x _ h => band_substitution hp (hc x) (rows_change h)⟩, fun x => ?_⟩
  let B := {z | ¬ BagInterior (rows x) z}
  have he : {z | Interior x z} = Bᶜ := by ext; simp [B, rows_interior]
  rw [he, measure_compl (Set.Finite.measurableSet (Set.toFinite _)) (measure_ne_top _ _),
    measure_univ, ENNReal.ofReal_sub 1 hb, ENNReal.ofReal_one]
  exact tsub_le_tsub_left (hu _ (hc x)) _

end ReplacementBridge

section SpecAuditWitnesses

theorem recIP_base_witness :
    ProbApproxDP (fun x : Fin 16 → Fin 4 => (recIP (1/2) 8 (rows x)).toMeasure)
      SubstAdj 1 0 ∧
    IPAcc (fun x : Fin 16 → Fin 4 => (recIP (1/2) 8 (rows x)).toMeasure) (1/4) := by
  have he : (fun x : Fin 16 → Fin 4 => (recIP (1/2) 8 (rows x)).toMeasure) = ip 1 := by
    funext x
    rw [recIP_base _ _ _ (by decide), bagIP, show (2:ℝ)*(1/2) = 1 by norm_num]
    have hs : bagScore (rows x) = score x := by
      funext z
      simp only [bagScore, score, rows_count]
    unfold ip expMechPMF
    congr 1
    ext z
    simp only [boltzmannPMF_apply, expPartition, hs]
  rw [he]
  exact ip_witness

end SpecAuditWitnesses

section RecursiveSchedule

def confidenceScale (M : ℕ) (ε δ β : ℝ) :=
  10^6 * ((depth M : ℝ)+1) / (β * min δ ε)

def blockSize (M : ℕ) (ε δ β : ℝ) :=
  ⌈64 * Real.log (confidenceScale M ε δ β) / (ε/40)⌉₊

def scheduledRows (M : ℕ) (ε δ β : ℝ) :=
  (8 * depth M + 2) * blockSize M ε δ β

/-- Arithmetic bound on the algorithm's public input size for polynomial slack
in the tower height. This does not assert accuracy or privacy at that size. -/
theorem schedule_bound (M p : ℕ) (he : 0 < ε) (he' : ε ≤ 1) (hb : 0 < β) (hb' : β ≤ 1) :
    let k := (logStar M : ℝ) + 1
    let δ := ε / k^p
    (scheduledRows M ε δ β : ℝ) ≤
      8*k * (64 * (Real.log (10^6 / (β*ε)) + (p+1 : ℕ) * Real.log k) / (ε/40) + 1) := by
  intro k d
  have hk : 1 ≤ k := by unfold k; simp
  have hk0 : 0 < k := by linarith
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ ε := div_le_self he.le (one_le_pow₀ hk)
  have hD : (depth M : ℝ) + 1 ≤ k := by
    unfold k
    exact add_le_add_left (Nat.cast_le.mpr (depth_bound M).2) _
  have hscale : confidenceScale M ε d β = 10^6 / (β*ε) * ((depth M : ℝ)+1) * k^p := by
    unfold confidenceScale
    rw [min_eq_left hd']
    unfold d
    field_simp
  have hl : 1 ≤ confidenceScale M ε d β := by
    unfold confidenceScale
    rw [min_eq_left hd', le_div_iff₀ (by positivity)]
    have hbd := mul_le_mul hb' (hd'.trans he') hd.le zero_le_one
    linarith [Nat.cast_nonneg (α := ℝ) (depth M)]
  have hu : Real.log (confidenceScale M ε d β) ≤
      Real.log (10^6 / (β*ε)) + (p+1 : ℕ) * Real.log k := by
    rw [← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
    apply Real.log_le_log (by linarith)
    rw [hscale, pow_succ k p, mul_comm (k^p), ← mul_assoc]
    gcongr
  unfold scheduledRows blockSize
  rw [Nat.cast_mul]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · push_cast
    linarith
  · have hlog := Real.log_nonneg hl
    refine (Nat.ceil_lt_add_one (by positivity : 0 ≤
      64 * Real.log (confidenceScale M ε d β) / (ε/40))).le.trans ?_
    gcongr

end RecursiveSchedule

section DepthStability

lemma ranks_discard {X : Type} [LinearOrder X] (k : ℕ) (s : Multiset X) :
    firstRanks k s + discard k s = s := by
  unfold firstRanks discard
  rw [Multiset.coe_add, List.take_append_drop, Multiset.sort_eq]

lemma discard_le {X : Type} [LinearOrder X] (k : ℕ) (s : Multiset X) :
    discard k s ≤ s :=
  (Multiset.le_add_left _ _).trans_eq (ranks_discard k s)

lemma ranks_separate {X : Type} [LinearOrder X] {k l : ℕ} {s : Multiset X}
    (h : k ≤ l) {x y : X} (hx : x ∈ firstRanks k s) (hy : y ∈ discard l s) : x ≤ y := by
  let a := s.sort (· ≤ ·)
  have hp : (a.take k ++ a.drop k).Pairwise (· ≤ ·) := by
    rw [List.take_append_drop]
    exact Multiset.pairwise_sort _ _
  exact (List.pairwise_append.mp hp).2.2 x hx y ((List.drop_sublist_drop_left a h).subset hy)

lemma discard_count {X : Type} [LinearOrder X] (s : Multiset X) (k : ℕ) (d : X) :
    (discard k s).countP (· ≤ d) = s.countP (· ≤ d) - k := by
  have he := congrArg (Multiset.countP (· ≤ d)) (ranks_discard k s)
  rw [Multiset.countP_add] at he
  by_cases h : 0 < (discard k s).countP (· ≤ d)
  · obtain ⟨y,hy,hd⟩ := Multiset.countP_pos.mp h
    have hc := Multiset.countP_eq_card.mpr
      (show ∀ x ∈ firstRanks k s, x ≤ d from fun _ hx =>
        (ranks_separate le_rfl hx hy).trans hd)
    have hk := Multiset.countP_le_card (· ≤ d) (discard k s)
    rw [discard_card] at hk
    rw [hc, firstRanks_card _ (by omega)] at he
    omega
  · have hc := Multiset.countP_le_card (· ≤ d) (firstRanks k s)
    have hk : (firstRanks k s).card ≤ k := by simp [firstRanks]
    omega

lemma depth_counts_ext {H : ℕ} {a b : Multiset (Fin (H+1))}
    (h : ∀ d : Fin (H+1), a.countP (d ≤ ·) = b.countP (d ≤ ·)) : a = b := by
  apply Multiset.ext.mpr
  intro d
  have step (s : Multiset (Fin (H+1))) :
      s.countP (d ≤ ·) = s.count d + s.countP (d < ·) := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons x s ih =>
      rw [Multiset.countP_cons, Multiset.count_cons, Multiset.countP_cons, ih]
      split_ifs <;> omega
  have h' : a.countP (d < ·) = b.countP (d < ·) := by
    by_cases hd : d.val < H
    · let i : Fin (H+1) := ⟨d.val+1, by omega⟩
      have e : (d < ·) = (i ≤ ·) := funext fun x => propext (by change d.val < x.val ↔ d.val + 1 ≤ x.val; omega)
      simp_rw [e, h]
    · rw [Multiset.countP_eq_zero.mpr (by intros; omega),
          Multiset.countP_eq_zero.mpr (by intros; omega)]
  have he := h d
  rw [step, step, h'] at he
  omega

variable {M t : ℕ} {a b : Multiset (Fin (M+1))}

lemma path_parent (s : Multiset (Fin (M+1))) (d : ℕ) :
    pathAddr s (d+1) / 2 = pathAddr s d := by
  rw [pathAddr]
  dsimp
  split <;> omega

lemma addr_parent (x : Fin (M+1)) {d : ℕ} (h : d < treeHeight M) :
    x.val / 2^(treeHeight M - (d+1)) / 2 = x.val / 2^(treeHeight M - d) := by
  rw [Nat.div_div_eq_div_mul, ← pow_succ, show treeHeight M - (d+1)+1 = treeHeight M-d by omega]

lemma path_prefix (s : Multiset (Fin (M+1))) (x : Fin (M+1)) {i j : ℕ}
    (h : i ≤ j) (hj : j ≤ treeHeight M)
    (he : x.val / 2^(treeHeight M-j) = pathAddr s j) :
    x.val / 2^(treeHeight M-i) = pathAddr s i := by
  induction h with
  | refl => exact he
  | @step j h ih =>
    apply ih (by omega)
    rw [← addr_parent x (show j < treeHeight M by omega), he, path_parent]

lemma branchDepth_ge (s : Multiset (Fin (M+1))) (x : Fin (M+1))
    (d : Fin (treeHeight M+1)) :
    d ≤ branchDepth s x ↔ x.val / 2^(treeHeight M-d.val) = pathAddr s d.val := by
  refine ⟨fun h => ?_, fun h => le_sup (f := id) (mem_filter.mpr ⟨mem_univ d,h⟩)⟩
  by_cases hd : d = ⊥
  · subst d
    change x.val / 2^(treeHeight M-0) = pathAddr s 0
    rw [Nat.sub_zero, pathAddr]
    exact Nat.div_eq_of_lt (x.isLt.trans_le
      ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp le_rfl))
  obtain ⟨j,hj,hij⟩ := (Finset.le_sup_iff (bot_lt_iff_ne_bot.mpr hd)).mp h
  exact path_prefix s x (i := d.val) (j := j.val) hij (by omega) (mem_filter.mp hj).2

def along (t : ℕ) (s p : Multiset (Fin (M+1))) :=
  discard (X := (Fin (treeHeight M+1))ᵒᵈ) (2*t) (s.map (branchDepth p))

lemma along_count (s p : Multiset (Fin (M+1))) (t : ℕ) (d : Fin (treeHeight M+1)) :
    (show Multiset (Fin (treeHeight M+1)) from along t s p).countP (d ≤ ·) =
      nodeMass s d.val (pathAddr p d.val) - 2*t := by
  refine (discard_count (X := (Fin (treeHeight M+1))ᵒᵈ)
    (s.map (branchDepth p)) (2*t) d).trans ?_
  change (s.map (branchDepth p)).countP (d ≤ ·) - 2*t = _
  rw [Multiset.countP_map, ← Multiset.countP_eq_card_filter]
  exact congrArg (· - 2*t) (Multiset.countP_congr rfl fun x _ => propext (branchDepth_ge p x d))

lemma split_lt (ha : heavyScore a < t) {d v : ℕ} (hd : d < treeHeight M) :
    splitMass a d v < t := by
  by_cases hv : v < 2^treeHeight M
  · let w : NodeAddr M := (⟨d,hd⟩,⟨v,hv⟩)
    have he : nodeQuality a w ≤ heavyScore a := le_sup (f := nodeQuality a) (mem_univ w)
    exact he.trans_lt ha
  have hm : M+1 ≤ 2^treeHeight M := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp le_rfl
  have he : nodeMass a (d+1) (2*v) = 0 := by
    apply Multiset.countP_eq_zero.mpr
    intro x _
    have := Nat.div_le_self x.val (2^(treeHeight M-(d+1)))
    omega
  unfold splitMass
  omega

lemma path_forced (ha : heavyScore a < t) {d v : ℕ} (hd : d < treeHeight M)
    (hp : v / 2 = pathAddr a d) (hm : t ≤ nodeMass a (d+1) v) :
    pathAddr a (d+1) = v := by
  have hs := split_lt (v := pathAddr a d) ha hd
  unfold splitMass at hs
  rw [pathAddr]
  dsimp
  rcases show v = 2*pathAddr a d ∨ v = 2*pathAddr a d + 1 by omega with h | h <;>
    rw [h] at hm ⊢ <;> split <;> omega

lemma path_agree (p : Multiset (Fin (M+1))) (h : AddRemoveAdj a b)
    (hb : heavyScore b < t) {d : ℕ} (hd : d ≤ treeHeight M)
    (hm : 2*t < nodeMass a d (pathAddr p d)) : pathAddr b d = pathAddr p d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have hp : nodeMass a (d+1) (pathAddr p (d+1)) ≤ nodeMass a d (pathAddr p d) := by
      unfold nodeMass
      rw [Multiset.countP_eq_card_filter, Multiset.countP_eq_card_filter]
      apply Multiset.card_le_card
      refine Multiset.le_filter.mpr ⟨Multiset.filter_le _ _, ?_⟩
      intro x hmem
      have hx := (Multiset.mem_filter.mp hmem).2
      rw [← addr_parent x (show d < treeHeight M by omega), hx, path_parent]
    apply path_forced hb (by omega)
    · rw [path_parent, ih (by omega) (hm.trans_le hp)]
    · have := nodeMass_change h (d+1) (pathAddr p (d+1))
      omega


/-- Upper-tail counts after trimming are unchanged if the path is computed
on a neighboring light database. -/
theorem depth_path_invariant (h : AddRemoveAdj a b) (ha : heavyScore a < t)
    (hb : heavyScore b < t) : depthInput t a = along t a b := by
  apply depth_counts_ext
  intro d
  change (show Multiset (Fin (treeHeight M+1)) from along t a a).countP (d ≤ ·) = _
  rw [along_count, along_count]
  by_cases e : pathAddr a d.val = pathAddr b d.val
  · rw [e]
  have h₁ : nodeMass a d.val (pathAddr a d.val) ≤ 2*t :=
    le_of_not_gt fun hh => e (path_agree a h hb (by omega) hh).symm
  have h₂ : nodeMass a d.val (pathAddr b d.val) ≤ 2*t :=
    le_of_not_gt fun hh => e (path_agree b (addRemoveAdj_refl a) ha (by omega) hh)
  omega

lemma interior_path_agree (h : AddRemoveAdj a b) (hb : heavyScore b < t)
    {d : Fin (treeHeight M+1)} (hd : BagInterior (depthInput t a) d) :
    pathAddr a d.val = pathAddr b d.val := by
  have hc : 0 < (depthInput t a).countP (d ≤ ·) := Multiset.countP_pos.mpr hd.2
  rw [show depthInput t a = along t a a from rfl, along_count] at hc
  exact (path_agree a h hb (by omega) (by omega)).symm

/-- Depth stability, including agreement on any interior return on either side. -/
theorem depth_stability (h : AddRemoveAdj a b) (ha : heavyScore a < t)
    (hb : heavyScore b < t) (sa : 2*t ≤ a.card) (sb : 2*t ≤ b.card) :
    AddRemoveAdj (depthInput t a) (depthInput t b) ∧
    ∀ d, BagInterior (depthInput t a) d ∨ BagInterior (depthInput t b) d →
      pathAddr a d.val = pathAddr b d.val := by
  refine ⟨?_, fun d hd => hd.elim (interior_path_agree h hb)
    (fun e => (interior_path_agree (addRemoveAdj_symm h) ha e).symm)⟩
  rw [depth_path_invariant h ha hb]
  have aux {X : Type} [LinearOrder X] (g : Fin (M+1) → X) :
      AddRemoveAdj (discard (2*t) (a.map g)) (discard (2*t) (b.map g)) := by
    rcases h with rfl | ⟨x,rfl⟩ | ⟨x,rfl⟩
    · exact .inl rfl
    · rw [Multiset.map_cons]
      exact .inr (.inl (discard_insertion _ _ (by rw [Multiset.card_map]; exact sb)))
    · rw [Multiset.map_cons]
      exact .inr (.inr (discard_insertion _ _ (by rw [Multiset.card_map]; exact sa)))
  exact aux (X := (Fin (treeHeight M+1))ᵒᵈ) (branchDepth b)

end DepthStability


section LiftAccuracy
variable {M t : ℕ} {a s : Multiset (Fin (M+1))}

lemma addr_bounds {x w v : ℕ} (hw : 0 < w) (h : x / w = v) :
    v*w ≤ x ∧ x < (v+1)*w :=
  ⟨(Nat.le_div_iff_mul_le hw).mp h.ge, (Nat.div_lt_iff_lt_mul hw).mp (by omega)⟩

lemma middle_interior {d v : ℕ} (h : 0 < splitMass a d v) :
    BagInterior a (middleLeaf M d v) := by
  obtain ⟨hl,hr⟩ := lt_min_iff.mp h
  obtain ⟨x,hx,he⟩ := Multiset.countP_pos.mp hl
  obtain ⟨y,hy,hf⟩ := Multiset.countP_pos.mp hr
  have h₁ := (addr_bounds (by positivity) he).2
  have h₂ := (addr_bounds (by positivity) hf).1
  refine ⟨⟨x,hx,?_⟩,⟨y,hy,?_⟩⟩ <;>
    simp only [Fin.le_def, middleLeaf, clampLeaf] <;> omega

def liftLeaf (a : Multiset (Fin (M+1))) (d : Fin (treeHeight M+1))
    (i : Fin ((if d.val < treeHeight M then 2 else 1)+1)) :=
  let v := pathAddr a d.val
  let w := 2^(treeHeight M-d.val)
  if i.val = 0 then clampLeaf M (v*w)
  else if i.val = 1 then clampLeaf M ((v+1)*w-1)
  else middleLeaf M d.val v

lemma depth_record {d : Fin (treeHeight M+1)} (hd : d ∈ depthInput t a) :
    ∃ x ∈ a, branchDepth a x = d :=
  Multiset.mem_map.mp (Multiset.mem_of_le
    (discard_le (X := (Fin (treeHeight M+1))ᵒᵈ) (2*t) (a.map (branchDepth a))) hd)

lemma split_at_branch {d : Fin (treeHeight M+1)} (hd : d.val < treeHeight M)
    {x : Fin (M+1)} (hx : x ∈ a) (he : branchDepth a x = d) :
    0 < splitMass a d.val (pathAddr a d.val) := by
  let j : Fin (treeHeight M+1) := ⟨d.val+1, by omega⟩
  let u := x.val / 2^(treeHeight M-(d.val+1))
  have hu : u / 2 = pathAddr a d.val :=
    (addr_parent x hd).trans ((branchDepth_ge a x d).mp he.ge)
  have hn : u ≠ pathAddr a (d.val+1) := fun h =>
    (show ¬ j ≤ branchDepth a x by rw [he]; change ¬ d.val+1 ≤ d.val; omega)
      ((branchDepth_ge a x j).mpr h)
  have hm : 0 < nodeMass a (d.val+1) u := Multiset.countP_pos.mpr ⟨x,hx,rfl⟩
  rw [pathAddr] at hn
  dsimp at hn
  unfold splitMass
  rcases show u = 2*pathAddr a d.val ∨ u = 2*pathAddr a d.val+1 by omega with h | h <;>
    rw [h] at hm hn <;> split at hn <;> omega

theorem lift_candidate {d : Fin (treeHeight M+1)} (hd : BagInterior (depthInput t a) d) :
    ∃ i, BagInterior a (liftLeaf a d i) := by
  obtain ⟨⟨l,hl,hld⟩,⟨r,hr,hdr⟩⟩ := hd
  obtain ⟨x,hx,hxl⟩ := depth_record hl
  obtain ⟨y,hy,hyr⟩ := depth_record hr
  let v := pathAddr a d.val
  let w := 2^(treeHeight M-d.val)
  have hw : 0 < w := by unfold w; positivity
  have he : y.val / w = v := (branchDepth_ge a y d).mp (hyr.symm ▸ hdr)
  obtain ⟨hy₁,hy₂⟩ := addr_bounds hw he
  have left (h : x.val ≤ v*w) : BagInterior a (clampLeaf M (v*w)) := by
    refine ⟨⟨x,hx,?_⟩,⟨y,hy,?_⟩⟩ <;> simp only [Fin.le_def, clampLeaf] <;> omega
  by_cases h : x.val ≤ v*w
  · exact ⟨⟨0,by omega⟩, left h⟩
  by_cases h' : (v+1)*w ≤ x.val
  · refine ⟨⟨1,by split <;> omega⟩, ?_⟩
    change BagInterior a (clampLeaf M ((v+1)*w-1))
    refine ⟨⟨y,hy,?_⟩,⟨x,hx,?_⟩⟩ <;> simp only [Fin.le_def, clampLeaf] <;> omega
  have hj : d.val < treeHeight M := by
    by_contra! hh
    have : w = 1 := by simp [w, Nat.sub_eq_zero_of_le hh]
    rw [this, mul_one] at h h'
    omega
  have hxv : x.val / w = v := by
    have := (Nat.le_div_iff_mul_le hw).mpr (show v*w ≤ x.val by omega)
    have := (Nat.div_lt_iff_lt_mul hw).mpr (show x.val < (v+1)*w by omega)
    omega
  have eq := le_antisymm (hxl.trans_le hld) ((branchDepth_ge a x d).mpr hxv)
  exact ⟨⟨2,by simp [hj]⟩, middle_interior (split_at_branch hj hx eq)⟩

lemma scoring_lower {j k : ℕ} (hs : 2*t+j ≤ s.card) {z : Fin (M+1)}
    (hz : BagInterior (coreRows t j k s) z) :
    (t : ℝ) ≤ bagScore (scoringRows t j s) z := by
  obtain ⟨⟨x,hx,hxz⟩,⟨y,hy,hzy⟩⟩ := hz
  let r := discard (t+j) s
  let c : Multiset (Fin (M+1)) := firstRanks (X := (Fin (M+1))ᵒᵈ) t r
  have hc : c.card = t := firstRanks_card (X := (Fin (M+1))ᵒᵈ) r
    (by change t ≤ (discard (t+j) s).card; rw [discard_card]; omega)
  have hl : (firstRanks t s).countP (· ≤ z) = t := by
    rw [Multiset.countP_eq_card.mpr, firstRanks_card _ (by omega)]
    intro u hu
    have hxr : x ∈ r := Multiset.mem_of_le
      (discard_le (X := (Fin (M+1))ᵒᵈ) (t+k) r) hx
    exact (ranks_separate (Nat.le_add_right t j) hu hxr).trans hxz
  have hr : c.countP (z ≤ ·) = t := by
    rw [Multiset.countP_eq_card.mpr, hc]
    intro u hu
    exact hzy.trans (ranks_separate (X := (Fin (M+1))ᵒᵈ) (s := r)
      (Nat.le_add_right t k) hu hy)
  unfold bagScore
  apply Nat.cast_le.mpr
  change t ≤ min ((firstRanks t s + c).countP (· ≤ z)) ((firstRanks t s + c).countP (z ≤ ·))
  rw [Multiset.countP_add, Multiset.countP_add, hl, hr]
  omega

end LiftAccuracy


section RecursiveUtility

lemma bind_bound {X Y : Type} [MeasurableSpace Y] [MeasurableSingletonClass Y] [Finite Y]
    (p : PMF X) (f : X → PMF Y) (E : Set Y) {c : ℝ≥0∞}
    (h : ∀ x, (f x).toMeasure E ≤ c) : (p.bind f).toMeasure E ≤ c := by
  rw [PMF.toMeasure_bind_apply _ _ _ (Set.toFinite E).measurableSet]
  calc
    _ ≤ ∑' x, p x * c := tsum_le_tsum fun x => mul_le_mul_right (h x) _
    _ = c := by rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

lemma bind_bad {X Y : Type} [MeasurableSpace Y] [MeasurableSingletonClass Y] [Finite Y]
    [MeasurableSpace X] [MeasurableSingletonClass X] [Finite X]
    (p : PMF X) (f : X → PMF Y) (E : Set Y) (B : Set X) {c : ℝ≥0∞}
    (h : ∀ x, x ∉ B → (f x).toMeasure E ≤ c) :
    (p.bind f).toMeasure E ≤ p.toMeasure B + c := by
  classical
  rw [PMF.toMeasure_bind_apply _ _ _ (Set.toFinite E).measurableSet,
    PMF.toMeasure_apply_eq_tsum]
  calc
    _ ≤ ∑' x, (B.indicator p x + p x * c) := by
      apply tsum_le_tsum
      intro x
      dsimp only
      by_cases hx : x ∈ B
      · rw [Set.indicator_of_mem hx]
        apply le_add_right
        simpa using mul_le_mul_right (prob_le_one (μ := (f x).toMeasure) (s := E)) (p x)
      · exact le_add_left (mul_le_mul_right (h x hx) _)
    _ = _ := by rw [tsum_add, ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

variable {M t D : ℕ} {a s : Multiset (Fin (M+1))} {b : ℝ}

lemma core_sub (s : Multiset (Fin (M+1))) (t j k : ℕ) : coreRows t j k s ≤ s :=
  (discard_le (X := (Fin (M+1))ᵒᵈ) (t+k)
    (show Multiset (Fin (M+1)) from discard (t+j) s)).trans (discard_le _ _)

lemma scoring_sub (s : Multiset (Fin (M+1))) (t j : ℕ) : scoringRows t j s ≤ s := by
  have hr : discard (t+j) s ≤ discard t s :=
    Multiset.coe_le.mpr (List.drop_sublist_drop_left _ (Nat.le_add_right t j)).subperm
  exact (add_le_add le_rfl ((firstRanks_le (X := (Fin (M+1))ᵒᵈ) t
    (discard (X := Fin (M+1)) (t+j) s)).trans hr)).trans_eq (ranks_discard t s)

lemma interior_mono (h : a ≤ s) {z} (hz : BagInterior a z) : BagInterior s z := by
  obtain ⟨⟨x,hx,h₁⟩,⟨y,hy,h₂⟩⟩ := hz
  exact ⟨⟨x,Multiset.mem_of_le h hx,h₁⟩,⟨y,Multiset.mem_of_le h hy,h₂⟩⟩

theorem heavyDraw_exact (b : ℝ) (h : 0 < heavyScore a) (hs : a ≤ s) :
    (heavyDraw b a).toMeasure {z | ¬ BagInterior s z} = 0 := by
  classical
  let V := {v : NodeAddr M // 0 < nodeQuality a v}
  have hv : Nonempty V := by
    obtain ⟨v,_,he⟩ := Finset.lt_sup_iff.mp h
    exact ⟨⟨v,he⟩⟩
  unfold heavyDraw
  rw [dite_eq_left hv, PMF.toMeasure_apply_eq_zero_iff _ (Set.toFinite _).measurableSet,
    PMF.support_map]
  apply Set.disjoint_left.mpr
  rintro _ ⟨v,_,rfl⟩ hn
  exact hn (interior_mono hs (middle_interior v.property))

theorem liftDraw_tail (hb : 0 ≤ b) {j k : ℕ} (hs : 2*t+j ≤ s.card)
    {d} (hd : BagInterior (depthInput t (coreRows t j k s)) d) :
    (liftDraw b (coreRows t j k s) (scoringRows t j s) d).toMeasure
      {z | ¬ BagInterior s z} ≤ ENNReal.ofReal (3 * Real.exp (-(b*t))) := by
  let f := liftLeaf (coreRows t j k s) d
  let u := fun (_ : Unit) i => bagScore (scoringRows t j s) (f i)
  obtain ⟨i,hi⟩ := lift_candidate hd
  have ho : (t : ℝ) ≤ optScore u () :=
    (scoring_lower hs hi).trans (Finset.le_sup' (u ()) (mem_univ i))
  have ht := expMechPMF_utility_tail u zero_lt_one (show 0 ≤ 2*b by positivity) () t
  unfold expMechPMF at ht
  rw [show 2*b / (2*1) = b by ring, show 2*b*t / (2*1) = b*t by ring,
    Fintype.card_fin] at ht
  change ((boltzmannPMF b u ()).map f).toMeasure _ ≤ _
  rw [PMF.toMeasure_map_apply _ _ _ (measurable_of_finite f) (Set.toFinite _).measurableSet]
  refine (measure_mono ?_).trans (ht.trans (ENNReal.ofReal_le_ofReal ?_))
  · intro l hl
    change ¬ BagInterior s (f l) at hl
    change bagScore _ _ ≤ _
    refine le_trans ?_ (sub_nonneg.mpr ho)
    by_contra! h
    unfold bagScore at h
    rw [Nat.cast_pos, lt_min_iff] at h
    exact hl (interior_mono (scoring_sub s t j)
      ⟨Multiset.countP_pos.mp h.1,Multiset.countP_pos.mp h.2⟩)
  · apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
    split <;> norm_num

end RecursiveUtility


section UtilityInduction

def safeStops {D n : ℕ} (T : StopTable D n) := ∀ i, T i 0 = false

/-- Utility on any comparison table that never stops on a zero score.
No independence between levels is needed here. -/
theorem runIP_tail {M D t : ℕ} {b : ℝ} (hb : 0 ≤ b) (T : StopTable D n)
    (ht : safeStops T) (s : Multiset (Fin (M+1))) (hm : shrink^[D] (M+1) ≤ 8)
    (hs : (8*D+2)*t ≤ s.card) :
    (runIP b t n D M T s).toMeasure {z | ¬ BagInterior s z} ≤
      ENNReal.ofReal ((8+3*(D : ℝ))*Real.exp (-(b*t))) := by
  induction D generalizing M with
  | zero =>
    rw [runIP]
    have h₀ : 2*t ≤ s.card := by simpa using hs
    have hu : M+1 ≤ 8 := hm
    simpa only [recIP_base b t s hu, Nat.cast_zero, mul_zero, add_zero] using
      (recIP_base_upper t hu hb).2 s h₀
  | succ D ih =>
    rw [runIP]
    apply bind_bound
    intro j
    apply bind_bound
    intro k
    obtain ⟨_,hs'⟩ := recursive_size s j k hs
    dsimp only
    split
    next he =>
      have hp : 0 < heavyScore (coreRows t j k s) := by
        by_contra! hz
        rw [Nat.eq_zero_of_le_zero hz, show clampLeaf n 0 = 0 by ext; simp [clampLeaf],
          ht 0] at he
        contradiction
      rw [heavyDraw_exact b hp (core_sub s t j k)]
      exact bot_le
    next =>
      let a := coreRows t j k s
      have hm' : shrink^[D] (treeHeight M+1) ≤ 8 := by
        rw [Function.iterate_succ_apply, shrink, Nat.add_comm 1] at hm
        exact hm
      have hu := ih (fun i => T i.succ) (fun i => ht i.succ) (depthInput t a) hm' hs'
      have hsize : 2*t+j.val ≤ s.card := by
        have h₀ := Nat.mul_le_mul_right t (show 4 ≤ 8*(D+1)+2 by omega)
        omega
      refine (bind_bad _ _ _ {d | ¬ BagInterior (depthInput t a) d}
        (c := ENNReal.ofReal (3*Real.exp (-(b*t)))) ?_).trans ?_
      · intro d hd
        exact liftDraw_tail (k := k.val) hb hsize (not_not.mp hd)
      · refine (add_le_add_left hu _).trans ?_
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        push_cast
        exact le_of_eq (by ring)

end UtilityInduction


section ComparisonTail

lemma laplace_central {b u r : ℝ} (hb : 0 < b) (hr : 0 ≤ r)
    (hl : Real.exp (-(b*r))/2 ≤ u) (hu : u ≤ 1 - Real.exp (-(b*r))/2) :
    -r ≤ laplaceQuantile b u ∧ laplaceQuantile b u ≤ r := by
  have aux (x : ℝ) (hx : Real.exp (-(b*r))/2 ≤ x) (hx' : x ≤ 1/2) :
      -r ≤ Real.log (2*x) / b ∧ Real.log (2*x) / b ≤ 0 := by
    have he : Real.exp (-(b*r)) ≤ 2*x := by linarith
    have hp := (Real.exp_pos _).trans_le he
    rw [le_div_iff₀ hb, div_le_iff₀ hb, zero_mul]
    exact ⟨by rw [neg_mul, mul_comm]; exact (Real.le_log_iff_exp_le hp).mpr he,
      Real.log_nonpos hp.le (by linarith)⟩
  unfold laplaceQuantile
  split
  next h => exact ⟨(aux u hl h).1, (aux u hl h).2.trans hr⟩
  next h =>
    rw [neg_div]
    obtain ⟨h₁,h₂⟩ := aux (1-u) (by linarith) (by linarith)
    constructor <;> linarith

lemma unit_tails {q : ℝ} (hq : 0 ≤ q) :
    (volume.restrict (Set.Icc (0 : ℝ) 1)) (Set.Icc q (1-q))ᶜ ≤ ENNReal.ofReal (2*q) := by
  rw [Measure.restrict_apply measurableSet_Icc.compl]
  have hi : (Set.Icc q (1-q))ᶜ ∩ Set.Icc (0 : ℝ) 1 ⊆
      Set.Icc 0 q ∪ Set.Icc (1-q) 1 := by
    intro x hx
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Icc, Set.mem_union] at *
    grind
  refine (measure_mono hi).trans ((measure_union_le _ _).trans ?_)
  rw [Real.volume_Icc, Real.volume_Icc, sub_zero, sub_sub_cancel,
    ← ENNReal.ofReal_add hq hq, two_mul]

theorem stopLaw_tail (D n : ℕ) {b : ℝ} {t : ℕ} (hb : 0 < b) (ht : 0 < t) :
    (stopLaw D n t b).toMeasure {T | ¬ safeStops T} ≤
      ENNReal.ofReal (((D : ℝ)+1) * Real.exp (-(b*(t/4)))) := by
  let μ : Measure ℝ := volume.restrict (Set.Icc 0 1)
  have : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Icc]⟩
  let ν : Measure (Option (Fin D) → ℝ) := Measure.pi fun _ => μ
  let q := Real.exp (-(b*(t/4 : ℝ)))/2
  let E := (Set.Icc q (1-q))ᶜ
  unfold stopLaw
  rw [Measure.toPMF_toMeasure, Measure.map_apply (stopTable_measurable _ _ _ _)
    (Set.toFinite _).measurableSet]
  have he : stopTable D n t b ⁻¹' {T | ¬ safeStops T} ⊆
      ⋃ i : Option (Fin D), (fun u => u i) ⁻¹' E := by
    intro u hu
    by_contra hn
    have hc (i : Option (Fin D)) : u i ∈ Set.Icc q (1-q) :=
      by_contra fun h => hn (Set.mem_iUnion.mpr ⟨i,h⟩)
    have hq (i) := laplace_central hb (show 0 ≤ (t : ℝ)/4 by positivity)
      (hc i).1 (hc i).2
    apply hu
    intro i
    simp only [stopTable, Fin.val_zero, Nat.cast_zero, zero_add]
    split
    · have hp : (0 : ℝ) < t := by exact_mod_cast ht
      linarith [(hq none).1, (hq (some i)).2]
    · rfl
  refine (measure_mono he).trans ((measure_iUnion_le _).trans ?_)
  have hμ (i : Option (Fin D)) : ν ((fun u => u i) ⁻¹' E) ≤ ENNReal.ofReal (2*q) := by
    have hp := measurePreserving_eval (fun _ : Option (Fin D) => μ) i
    rw [hp.measure_preimage measurableSet_Icc.compl.nullMeasurableSet]
    exact unit_tails (by unfold q; positivity)
  refine (tsum_le_tsum hμ).trans ?_
  rw [tsum_fintype, Finset.sum_const, card_univ, Fintype.card_option, Fintype.card_fin,
    nsmul_eq_mul, show 2*q = Real.exp (-(b*(t/4))) by unfold q; ring,
    ENNReal.ofReal_mul (show 0 ≤ (D : ℝ)+1 by positivity)]
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_one, Nat.cast_add, Nat.cast_one]

end ComparisonTail


section AccuracySchedule
variable {M t : ℕ} {b : ℝ}

/-- Unconditional utility after averaging the shared noisy table and all buffers. -/
theorem recIP_tail (hb : 0 < b) (ht : 0 < t) (s : Multiset (Fin (M+1)))
    (hs : (8*depth (M+1)+2)*t ≤ s.card) :
    (recIP b t s).toMeasure {z | ¬ BagInterior s z} ≤
      ENNReal.ofReal ((9+4*(depth (M+1) : ℝ))*Real.exp (-(b*(t/4)))) := by
  let D := depth (M+1)
  unfold recIP
  refine (bind_bad _ _ _ {T | ¬safeStops T}
    (c := ENNReal.ofReal ((8+3*(D : ℝ))*Real.exp (-(b*t)))) ?_).trans ?_
  · intro T h
    exact runIP_tail hb.le T (not_not.mp h) s (depth_bound _).1 hs
  · refine (add_le_add_left (stopLaw_tail D s.card hb ht) _).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hu : Real.exp (-(b*t)) ≤ Real.exp (-(b*(t/4))) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg hb.le (Nat.cast_nonneg (α := ℝ) t)]
    unfold D at *
    nlinarith [mul_le_mul_of_nonneg_left hu
      (show 0 ≤ 8+3*(depth (M+1) : ℝ) by positivity)]

theorem recIP_scheduled_accuracy (he : 0 < ε) (he' : ε ≤ 1) (hd : 0 < δ)
    (hb : 0 < β) (hb' : β ≤ 1) (s : Multiset (Fin (M+1)))
    (hs : scheduledRows (M+1) ε δ β ≤ s.card) :
    (recIP (ε/40) (blockSize (M+1) ε δ β) s).toMeasure {z | ¬ BagInterior s z} ≤
      ENNReal.ofReal β := by
  let B := confidenceScale (M+1) ε δ β
  let b := ε/40
  let t := blockSize (M+1) ε δ β
  let D : ℝ := depth (M+1)
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have hb₀ : 0 < b := by unfold b; positivity
  have hm : 0 < min δ ε := lt_min hd he
  have hm' : min δ ε ≤ 1 := (min_le_right _ _).trans he'
  have hc : 9+4*D < β*B := by
    unfold B confidenceScale
    rw [← mul_div_assoc, lt_div_iff₀ (by positivity)]
    change (9+4*D)*(β*min δ ε) < β*(10^6*(D+1))
    have hx := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hb.le hm')
      (show 0 ≤ 9+4*D by positivity)
    exact hx.trans_lt (by rw [mul_comm _ β]; gcongr; linarith)
  have hB : 1 < B := by
    have hpos : 0 < B := by unfold B confidenceScale; positivity
    linarith [mul_le_of_le_one_left hpos.le hb']
  have hl := Real.log_pos hB
  have hceil : 64*Real.log B ≤ (t : ℝ)*b :=
    (div_le_iff₀ hb₀).mp (Nat.le_ceil _)
  have ht : 0 < t := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, zero_mul] at hceil
    linarith
  refine (recIP_tail hb₀ ht s hs).trans (ENNReal.ofReal_le_ofReal ?_)
  have hu : Real.exp (-(b*(t/4))) ≤ B⁻¹ := by
    rw [← Real.exp_log (show 0 < B by linarith), ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    linarith
  exact (mul_le_mul_of_nonneg_left hu (show 0 ≤ 9+4*D by positivity)).trans
    ((mul_inv_le_iff₀ (show 0 < B by linarith)).mpr hc.le)

end AccuracySchedule


section AccuracyTransfers

theorem recIP_rows_accuracy (he : 0 < ε) (he' : ε ≤ 1) (hd : 0 < δ)
    (hb : 0 < β) (hb' : β ≤ 1) (hn : scheduledRows (N+1) ε δ β ≤ n) :
    IPAcc (fun x : Fin n → Fin (N+1) =>
      (recIP (ε/40) (blockSize (N+1) ε δ β) (rows x)).toMeasure) β := by
  intro x
  let B := {z | ¬ BagInterior (rows x) z}
  have e : {z | Interior x z} = Bᶜ := by ext; simp [B, rows_interior]
  rw [e, measure_compl (Set.toFinite _).measurableSet (measure_ne_top _ _),
    measure_univ, ENNReal.ofReal_sub 1 hb.le, ENNReal.ofReal_one]
  exact tsub_le_tsub_left (recIP_scheduled_accuracy he he' hd hb hb' (rows x)
    (by simpa [rows] using hn)) _

theorem recIP_threshold_pac {r : ℕ} (he : 0 < ε) (he' : ε ≤ 1) (hd : 0 < δ)
    (hb : 0 < β) (hb' : β ≤ 1) (ha : 0 ≤ α) (hr : scheduledRows (N+1) ε δ β ≤ r+r) :
    PAC threshold (fromIP r (recIP (ε/40) (blockSize (N+1) ε δ β)) (N := N) (n := n))
      α (β + 2 * Real.exp (r - n * (1 - Real.exp (-1)) * α)) := by
  apply fromIP_pac ha hb.le
  intro s hs
  exact recIP_scheduled_accuracy he he' hd hb hb' s (hs.symm ▸ hr)

end AccuracyTransfers

section BufferCoupling

variable {X : Type} [LinearOrder X] {t : ℕ}

def shiftBuffer (s u : Multiset X) (j : Fin (2*t+1)) : Fin (2*t+1) :=
  if firstRanks t s = firstRanks t u then j
  else clampLeaf (2*t) (j.val + u.card - s.card)

lemma shiftBuffer_step {s u : Multiset X} (h : AddRemoveAdj s u)
    (hs : 3*t ≤ s.card) (hu : 3*t ≤ u.card) (j : Fin (2*t+1))
    (hj : 0 < j.val) (hj' : j.val < 2*t) :
    let i := shiftBuffer s u j
    shiftBuffer u s i = j ∧ i.val ≤ j.val+1 ∧ j.val ≤ i.val+1 ∧
    ((i = j ∧ firstRanks t s = firstRanks t u ∧
      AddRemoveAdj (discard (t+j.val) s) (discard (t+i.val) u)) ∨
     (RankAdj (firstRanks t s) (firstRanks t u) ∧
       discard (t+j.val) s = discard (t+i.val) u)) := by
  by_cases e : firstRanks t s = firstRanks t u
  · have he : shiftBuffer s u j = j := by simp [shiftBuffer,e]
    have he' : shiftBuffer u s j = j := by simp [shiftBuffer,e]
    dsimp only
    rw [he, he']
    refine ⟨rfl, by omega, by omega, .inl ⟨rfl,e,?_⟩⟩
    rcases h with rfl | ⟨x,rfl⟩ | ⟨x,rfl⟩
    · exact .inl rfl
    · exact .inr (.inl (discard_insertion _ _ (by omega)))
    · exact .inr (.inr (discard_insertion _ _ (by omega)))
  have he : shiftBuffer u s (shiftBuffer s u j) = j := by
    ext
    simp only [shiftBuffer, ite_eq_right e, ite_eq_right (Ne.symm e), clampLeaf]
    rcases h with rfl | ⟨x,rfl⟩ | ⟨x,rfl⟩ <;> simp [Multiset.card_cons] <;> omega
  refine ⟨he, ?_⟩
  rcases h with rfl | ⟨x,rfl⟩ | ⟨x,rfl⟩
  · exact (e rfl).elim
  · have hi : (shiftBuffer (x ::ₘ u) u j).val = j.val-1 := by
      simp only [shiftBuffer, ite_eq_right e, clampLeaf, Multiset.card_cons]
      omega
    obtain ⟨_,hr,hd⟩ := (buffer_sync x u hu (show j.val-1 < 2*t by omega)).resolve_left
      (fun hh => e hh.1)
    rw [Nat.sub_add_cancel hj] at hd
    rw [hi]
    exact ⟨by omega,by omega,.inr ⟨hr,hd⟩⟩
  · have hi : (shiftBuffer s (x ::ₘ s) j).val = j.val+1 := by
      simp only [shiftBuffer, ite_eq_right e, clampLeaf, Multiset.card_cons]
      omega
    obtain ⟨_,hr,hd⟩ := (buffer_sync x s hs hj').resolve_left (fun hh => e hh.1.symm)
    rw [hi]
    exact ⟨by omega,by omega,.inr ⟨hr.symm,hd.symm⟩⟩

end BufferCoupling


section JointBuffers
variable {M t : ℕ} {s u : Multiset (Fin (M+1))} {b : ℝ}

abbrev Cuts (t : ℕ) := Fin (2*t+1) × Fin (2*t+1)

def insideCuts (c : Cuts t) :=
  (0 < c.1.val ∧ c.1.val < 2*t) ∧ (0 < c.2.val ∧ c.2.val < 2*t)

def cutWeight (b : ℝ) (c : Cuts t) := bufferLaw b t c.1 * bufferLaw b t c.2

def restRows (s : Multiset (Fin (M+1))) (j : Fin (2*t+1)) :=
  discard (t+j.val) s

def shiftCuts (s u : Multiset (Fin (M+1))) (c : Cuts t) : Cuts t :=
  let j := shiftBuffer s u c.1
  (j, shiftBuffer (X := (Fin (M+1))ᵒᵈ) (restRows s c.1) (restRows u j) c.2)

lemma shiftCuts_self (s : Multiset (Fin (M+1))) (c : Cuts t) : shiftCuts s s c = c := by
  simp [shiftCuts, shiftBuffer]

def cutCore (s : Multiset (Fin (M+1))) (c : Cuts t) :=
  coreRows t c.1.val c.2.val s

def cutScores (s : Multiset (Fin (M+1))) (c : Cuts t) :=
  scoringRows t c.1.val s

/-- Either both buffers and all scoring rows agree, or synchronization
has occurred and there is only one possible scoring substitution. -/
theorem joint_buffer_sync (hb : 0 ≤ b) (h : AddRemoveAdj s u)
    (hs : 6*t ≤ s.card) (hu : 6*t ≤ u.card) {c : Cuts t} (hc : insideCuts c) :
    let e := shiftCuts s u c
    shiftCuts u s e = c ∧
    ((e = c ∧ cutScores s c = cutScores u e ∧ AddRemoveAdj (cutCore s c) (cutCore u e)) ∨
     (cutWeight b c ≤ ENNReal.ofReal (Real.exp b) * cutWeight b e ∧
      RankAdj (cutScores s c) (cutScores u e) ∧ cutCore s c = cutCore u e)) := by
  rcases c with ⟨j,k⟩
  obtain ⟨⟨hj,hj'⟩,⟨hk,hk'⟩⟩ := hc
  change 0 < j.val at hj
  change j.val < 2*t at hj'
  let i := shiftBuffer s u j
  obtain ⟨hinv,hij,hji,hl⟩ := shiftBuffer_step h (by omega) (by omega) j hj hj'
  have hr : AddRemoveAdj (restRows s j) (restRows u i) :=
    hl.elim (fun h => h.2.2) (fun h => .inl h.2)
  let l := shiftBuffer (X := (Fin (M+1))ᵒᵈ) (restRows s j) (restRows u i) k
  have h₁ : 3*t ≤ (restRows s j).card := by unfold restRows; rw [discard_card]; omega
  have h₂ : 3*t ≤ (restRows u i).card := by unfold restRows; rw [discard_card]; omega
  obtain ⟨hrev,hlk,hkl,hr'⟩ := shiftBuffer_step (X := (Fin (M+1))ᵒᵈ) hr h₁ h₂ k hk hk'
  refine ⟨?_, ?_⟩
  · simp only [shiftCuts, hinv, restRows] at *
    exact Prod.ext rfl hrev
  · have eq : shiftCuts s u (j,k) = (i,l) := rfl
    rw [eq]
    rcases hl with ⟨hi,hfirst,_⟩ | ⟨hadj,he⟩
    · change i = j at hi
      rcases hr' with ⟨he,hsecond,hcore⟩ | ⟨ha,hcore⟩
      · change l = k at he
        refine .inl ⟨Prod.ext hi he, ?_, hcore⟩
        exact congrArg₂ (· + ·) hfirst hsecond
      · refine .inr ⟨?_,?_,hcore⟩
        · change bufferLaw b t j * bufferLaw b t k ≤
            ENNReal.ofReal (Real.exp b) * (bufferLaw b t i * bufferLaw b t l)
          rw [hi, mul_left_comm]
          exact mul_le_mul_right (buffer_ratio hb k l hkl hlk) _
        · have aux {a b c d : Multiset (Fin (M+1))} (h : a = b) (h' : RankAdj c d) :
              RankAdj (a+c) (b+d) := by
            rw [h, add_comm b c, add_comm b d]
            exact h'.add_right _
          exact aux hfirst ha
    · change restRows s j = restRows u i at he
      have hl' : l = k := by simp [l, he, shiftBuffer]
      rw [hl']
      refine .inr ⟨?_,?_,?_⟩
      · change bufferLaw b t j * bufferLaw b t k ≤
          ENNReal.ofReal (Real.exp b) * (bufferLaw b t i * bufferLaw b t k)
        rw [← mul_assoc]
        exact mul_le_mul_left (buffer_ratio hb j i hji hij) _
      · let R := fun r : Multiset (Fin (M+1)) =>
          (show Multiset (Fin (M+1)) from firstRanks (X := (Fin (M+1))ᵒᵈ) t r)
        change RankAdj (firstRanks t s + R (restRows s j)) (firstRanks t u + R (restRows u i))
        rw [he]
        exact hadj.add_right _
      · exact congrArg (rightDiscard (t+k.val)) he

end JointBuffers


section Trajectory
variable {M t : ℕ} {s u : Multiset (Fin (M+1))} {b : ℝ}

def nextRows (s : Multiset (Fin (M+1))) (c : Cuts t) :=
  depthInput t (cutCore s c)

/-- A list records the executed levels only. Its final cut can be a heavy
stop. Each earlier cut must continue with room for a unit score change. -/
def lightPrefix {t : ℕ} : {M : ℕ} → Multiset (Fin (M+1)) → List (Cuts t) → Prop
  | _, _, [] => True
  | _, s, c :: cs => insideCuts c ∧
      (cs ≠ [] → heavyScore (cutCore s c) + 1 < t) ∧ lightPrefix (nextRows s c) cs

def shiftTrace {t : ℕ} : {M : ℕ} → Multiset (Fin (M+1)) → Multiset (Fin (M+1)) →
    List (Cuts t) → List (Cuts t)
  | _, _, _, [] => []
  | _, s, u, c :: cs =>
    let e := shiftCuts s u c
    e :: shiftTrace (nextRows s c) (nextRows u e) cs

def traceWeight (b : ℝ) (cs : List (Cuts t)) := (cs.map (cutWeight b)).prod

/-- Each paired level has adjacent cores. Either the scoring blocks are
equal, or this is the unique synchronization and all later cuts coincide. -/
def alignedTrace {t : ℕ} : {M : ℕ} → Multiset (Fin (M+1)) → Multiset (Fin (M+1)) →
    List (Cuts t) → List (Cuts t) → Prop
  | _, _, _, [], [] => True
  | _, s, u, c :: cs, e :: es =>
    AddRemoveAdj (cutCore s c) (cutCore u e) ∧
    ((c = e ∧ cutScores s c = cutScores u e) ∨
      (RankAdj (cutScores s c) (cutScores u e) ∧ cutCore s c = cutCore u e ∧ cs = es)) ∧
    (cs ≠ [] → AddRemoveAdj (nextRows s c) (nextRows u e) ∧
      ∀ d, BagInterior (nextRows s c) d →
        liftLeaf (cutCore s c) d = liftLeaf (cutCore u e) d) ∧
    alignedTrace (nextRows s c) (nextRows u e) cs es
  | _, _, _, _, _ => False

lemma shiftTrace_self (s : Multiset (Fin (M+1))) (cs : List (Cuts t)) :
    shiftTrace s s cs = cs := by
  induction cs generalizing M with
  | nil => rfl
  | cons c cs ih => rw [shiftTrace]; simp only [shiftCuts_self, ih]

lemma traceWeight_cons (b : ℝ) (c : Cuts t) (cs : List (Cuts t)) :
    traceWeight b (c::cs) = cutWeight b c * traceWeight b cs := by
  simp [traceWeight]

lemma traceWeight_relax (hb : 0 ≤ b) (x : ℝ≥0∞) :
    x ≤ ENNReal.ofReal (Real.exp b) * x := by
  exact le_mul_of_one_le_left' (by simpa using ENNReal.ofReal_le_ofReal (Real.one_le_exp hb))

/-- The transformation of all executed buffers has a left inverse, and
its likelihood loss is independent of the number of levels. -/
theorem buffer_trajectory (hb : 0 ≤ b) (h : AddRemoveAdj s u) (cs : List (Cuts t))
    (hs : (8*cs.length+2)*t ≤ s.card) (hu : (8*cs.length+2)*t ≤ u.card)
    (hg : lightPrefix s cs) :
    let es := shiftTrace s u cs
    shiftTrace u s es = cs ∧ alignedTrace s u cs es ∧
      traceWeight b cs ≤ ENNReal.ofReal (Real.exp b) * traceWeight b es := by
  induction cs generalizing M with
  | nil => exact ⟨rfl,trivial,traceWeight_relax hb _⟩
  | cons c cs ih =>
    rw [List.length_cons] at hs hu
    rw [lightPrefix] at hg
    let e := shiftCuts s u c
    let a := nextRows s c
    let a' := nextRows u e
    let es := shiftTrace a a' cs
    have h₀ := Nat.mul_le_mul_right t (show 6 ≤ 8*(cs.length+1)+2 by omega)
    obtain ⟨hinv,hcut⟩ := joint_buffer_sync hb h (by omega) (by omega) hg.1
    have hc : AddRemoveAdj (cutCore s c) (cutCore u e) :=
      hcut.elim (fun hc => hc.2.2) (fun hc => .inl hc.2.2)
    obtain ⟨hs₁,hs₂⟩ := recursive_size s c.1 c.2 hs
    obtain ⟨hu₁,hu₂⟩ := recursive_size u e.1 e.2 hu
    have hnext (hn : cs ≠ []) : AddRemoveAdj a a' ∧
        ∀ d, BagInterior a d → liftLeaf (cutCore s c) d = liftLeaf (cutCore u e) d := by
      have hl := hg.2.1 hn
      have hl' := heavyScore_change (addRemoveAdj_symm hc)
      obtain ⟨hadj,hpath⟩ := depth_stability (t := t) hc (by omega) (by omega)
        ((show 2*t ≤ 4*t by omega).trans hs₁) ((show 2*t ≤ 4*t by omega).trans hu₁)
      refine ⟨hadj, fun d hd => ?_⟩
      unfold liftLeaf
      rw [hpath d (.inl hd)]
    have hi : shiftTrace a' a es = cs ∧ alignedTrace a a' cs es ∧
        traceWeight b cs ≤ ENNReal.ofReal (Real.exp b) * traceWeight b es := by
      by_cases hn : cs = []
      · subst cs
        exact ⟨rfl,trivial,traceWeight_relax hb _⟩
      exact ih (hnext hn).1 hs₂ hu₂ hg.2.2
    change shiftTrace u s (e::es) = c::cs ∧ alignedTrace s u (c::cs) (e::es) ∧
      traceWeight b (c::cs) ≤ ENNReal.ofReal (Real.exp b) * traceWeight b (e::es)
    have hback : shiftCuts u s e = c := hinv
    rw [shiftTrace, alignedTrace, traceWeight_cons, traceWeight_cons]
    dsimp only
    rw [hback]
    refine ⟨congrArg (List.cons c) hi.1, ?_⟩
    rcases hcut with ⟨he,hscore,_⟩ | ⟨hw,hscore,he⟩
    · refine ⟨⟨hc,.inl ⟨he.symm,hscore⟩,hnext,hi.2.1⟩,?_⟩
      change e = c at he
      rw [he, mul_left_comm]
      exact mul_le_mul_right hi.2.2 _
    · have hsame : a = a' := congrArg (depthInput t) he
      have ht : es = cs := by unfold es; rw [hsame, shiftTrace_self]
      refine ⟨⟨hc,.inr ⟨hscore,he,ht.symm⟩,hnext,hi.2.1⟩,?_⟩
      rw [ht, ← mul_assoc]
      exact mul_le_mul_left hw _

end Trajectory


section StopTrajectory
variable {M t : ℕ} {s u : Multiset (Fin (M+1))} {b : ℝ}

/-- The list contains all executed comparisons. A final true comparison
indicates a heavy stop, while a final false comparison reaches the base. -/
def followsStops {t : ℕ} (heavy : Bool) (R : ℝ) :
    {M : ℕ} → Multiset (Fin (M+1)) → List (Cuts t) → (ℕ → ℝ) → Prop
  | _, _, [], _ => heavy = false
  | _, s, c :: cs, Z =>
    if heavy = true ∧ cs = [] then 3*(t : ℝ)/4 + R ≤ heavyScore (cutCore s c) + Z 0
    else heavyScore (cutCore s c) + Z 0 < 3*(t : ℝ)/4 + R ∧
      followsStops heavy R (nextRows s c) cs (fun i => Z (i+1))

def shiftStop (heavy : Bool) (l : ℕ) (Z : ℕ → ℝ) (i : ℕ) :=
  if heavy = true ∧ i+1 = l then Z i + 2 else Z i

theorem shiftStop_injective (heavy : Bool) (l : ℕ) :
    Function.Injective (shiftStop heavy l) := by
  intro Z W h
  funext i
  have he := congrFun h i
  unfold shiftStop at he
  split at he <;> linarith

lemma aligned_stops {cs es : List (Cuts t)} (ha : alignedTrace s u cs es)
    {heavy : Bool} {R : ℝ} {Z : ℕ → ℝ} (hf : followsStops heavy R s cs Z) :
    followsStops heavy (R+1) u es (shiftStop heavy cs.length Z) := by
  induction cs generalizing M es Z with
  | nil =>
    cases es with
    | nil => exact hf
    | cons => exact False.elim ha
  | cons c cs ih =>
    cases es with
    | nil => exact False.elim ha
    | cons e es =>
      rw [alignedTrace] at ha
      have hlen : cs = [] ↔ es = [] := by
        have htail := ha.2.2.2
        cases cs <;> cases es <;> simp_all only [alignedTrace, List.cons_ne_nil,
          iff_self]
      have hshift := heavy_stop_shift ha.1 R (Z 0) (3*(t : ℝ)/4)
      rw [followsStops] at hf ⊢
      simp only [← hlen, List.length_cons]
      split
      next h =>
        rw [ite_eq_left h] at hf
        simpa [shiftStop,h.1,h.2] using hshift.2 hf
      next h =>
        rw [ite_eq_right h] at hf
        have hz : shiftStop heavy (cs.length+1) Z 0 = Z 0 := by
          simp [shiftStop, h]
        rw [hz]
        refine ⟨hshift.1 hf.1, ?_⟩
        have he : (fun i => shiftStop heavy (cs.length+1) Z (i+1)) =
            shiftStop heavy cs.length (fun i => Z (i+1)) := by
          funext i
          simp [shiftStop]
        rw [he]
        exact ih ha.2.2.2 hf.2

lemma light_of_stops {cs : List (Cuts t)} {heavy : Bool} {R : ℝ} {Z : ℕ → ℝ}
    (ht : 8 ≤ t) (hc : ∀ c ∈ cs, insideCuts c) (hr : R ≤ (t : ℝ)/16)
    (hz : ∀ i, i < cs.length → -(t : ℝ)/16 ≤ Z i)
    (hf : followsStops heavy R s cs Z) : lightPrefix s cs := by
  induction cs generalizing M Z with
  | nil => trivial
  | cons c cs ih =>
    rw [lightPrefix]
    refine ⟨hc c (by simp), ?_⟩
    by_cases hn : cs = []
    · subst cs
      exact ⟨fun h => (h rfl).elim,trivial⟩
    rw [followsStops, ite_eq_right (fun h => hn h.2)] at hf
    refine ⟨fun _ => ?_, ih (fun c h => hc c (by simp [h])) (fun i hi =>
      hz (i+1) (by simp [hi])) hf.2⟩
    have hu : (8 : ℝ) ≤ t := by exact_mod_cast ht
    have he : (heavyScore (cutCore s c) : ℝ) + 1 < t := by
      linarith [hf.1, hz 0 (by simp)]
    exact_mod_cast he

theorem stopping_trajectory (hb : 0 ≤ b) (h : AddRemoveAdj s u) (cs : List (Cuts t))
    (hs : (8*cs.length+2)*t ≤ s.card) (hu : (8*cs.length+2)*t ≤ u.card)
    {heavy : Bool} {R : ℝ} {Z : ℕ → ℝ} (ht : 8 ≤ t) (hc : ∀ c ∈ cs, insideCuts c)
    (hr : R ≤ (t : ℝ)/16) (hz : ∀ i, i < cs.length → -(t : ℝ)/16 ≤ Z i)
    (hf : followsStops heavy R s cs Z) :
    let es := shiftTrace s u cs
    shiftTrace u s es = cs ∧ alignedTrace s u cs es ∧
    traceWeight b cs ≤ ENNReal.ofReal (Real.exp b) * traceWeight b es ∧
    followsStops heavy (R+1) u es (shiftStop heavy cs.length Z) := by
  obtain ⟨hi,ha,hw⟩ := buffer_trajectory hb h cs hs hu (light_of_stops ht hc hr hz hf)
  exact ⟨hi,ha,hw,aligned_stops ha hf⟩

end StopTrajectory


section LiftPrivacy
variable {M : ℕ} {a a' s u : Multiset (Fin (M+1))} {b : ℝ}

lemma bagScore_rank (h : RankAdj s u) (z : Fin (M+1)) :
    |bagScore s z - bagScore u z| ≤ 1 := by
  rcases h with rfl | ⟨w,x,y,rfl,rfl⟩
  · simp
  unfold bagScore
  rw [abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  norm_cast
  simp only [Multiset.countP_cons]
  split_ifs <;> omega

/-- A common candidate list costs at most 2b even when a scoring block
changes by substitution. Repeated leaves keep their separate index weights. -/
theorem liftDraw_private (hb : 0 ≤ b) (h : RankAdj s u) (d : Fin (treeHeight M+1))
    (hf : liftLeaf a d = liftLeaf a' d) (E : Set (Fin (M+1))) :
    (liftDraw b a s d).toMeasure E ≤ ENNReal.ofReal (Real.exp (2*b)) *
      (liftDraw b a' u d).toMeasure E := by
  let f := liftLeaf a d
  let g := liftLeaf a' d
  let scoreAt := fun (c : Multiset (Fin (M+1))) i => bagScore c (g i)
  have hp := expMechPMF_pureDP (Adj := RankAdj) (u := scoreAt) zero_lt_one
    (show 0 ≤ 2*b by positivity) (fun _ _ h i => bagScore_rank h (g i)) s u h
    (g ⁻¹' E) (Set.toFinite _).measurableSet
  unfold expMechPMF at hp
  rw [show 2*b / (2*1) = b by ring] at hp
  change ((boltzmannPMF b (fun c i => bagScore c (f i)) s).map f).toMeasure E ≤
    _ * ((boltzmannPMF b scoreAt u).map g).toMeasure E
  have he : f = g := hf
  rw [he, PMF.toMeasure_map_apply _ _ _ (measurable_of_finite g) (Set.toFinite _).measurableSet,
    PMF.toMeasure_map_apply _ _ _ (measurable_of_finite g) (Set.toFinite _).measurableSet]
  exact hp

theorem liftDraw_stable {t : ℕ} (h : AddRemoveAdj a a') (hl : heavyScore a' < t)
    {d} (hd : BagInterior (depthInput t a) d) :
    liftDraw b a s d = liftDraw b a' s d := by
  unfold liftDraw
  rw [interior_path_agree h hl hd]

end LiftPrivacy


section HeavySupport
variable {M : ℕ} {a a' : Multiset (Fin (M+1))}

abbrev Occupied (s : Multiset (Fin (M+1))) := {v : NodeAddr M // 0 < nodeQuality s v}

lemma nodeQuality_change (h : AddRemoveAdj a a') (v : NodeAddr M) :
    nodeQuality a v ≤ nodeQuality a' v + 1 := by
  have hl := nodeMass_change h (v.1.val+1) (2*v.2.val)
  have hr := nodeMass_change h (v.1.val+1) (2*v.2.val+1)
  unfold nodeQuality splitMass
  omega

lemma occupied_neighbor (h : AddRemoveAdj a a') (v : Occupied a)
    (hv : 2 ≤ nodeQuality a v.val) : 0 < nodeQuality a' v.val := by
  have := nodeQuality_change h v.val
  omega

def straddles (v : NodeAddr M) (x y : Fin (M+1)) :=
  x.val / 2^(treeHeight M-(v.1.val+1)) = 2*v.2.val ∧
  y.val / 2^(treeHeight M-(v.1.val+1)) = 2*v.2.val+1

lemma common_ancestor {x y : Fin (M+1)} {i j : ℕ} (h : i ≤ j) (hj : j ≤ treeHeight M)
    (he : x.val / 2^(treeHeight M-j) = y.val / 2^(treeHeight M-j)) :
    x.val / 2^(treeHeight M-i) = y.val / 2^(treeHeight M-i) := by
  induction h with
  | refl => exact he
  | @step j h ih =>
    apply ih (by omega)
    rw [← addr_parent x (show j < treeHeight M by omega),
      ← addr_parent y (show j < treeHeight M by omega), he]

lemma straddles_depth {x y : Fin (M+1)} {v w : NodeAddr M}
    (h : straddles v x y) (g : straddles w x y) : w.1.val ≤ v.1.val := by
  by_contra! hlt
  have he : x.val / 2^(treeHeight M-w.1.val) = y.val / 2^(treeHeight M-w.1.val) := by
    rw [← addr_parent x w.1.isLt, ← addr_parent y w.1.isLt, g.1, g.2]
    omega
  have hh := common_ancestor (show v.1.val+1 ≤ w.1.val by omega) w.1.isLt.le he
  rw [h.1,h.2] at hh
  omega

/-- Charging a split to an ordered pair of occupied leaves gives a
quadratic support bound, sufficient for a logarithmic block size. -/
theorem occupied_card (s : Multiset (Fin (M+1))) :
    Fintype.card (Occupied s) ≤ s.card^2 := by
  have hw (v : Occupied s) : ∃ p : ↥s.toFinset × ↥s.toFinset,
      straddles v.val p.1.val p.2.val := by
    obtain ⟨hl,hr⟩ := lt_min_iff.mp v.property
    obtain ⟨x,hx,he⟩ := Multiset.countP_pos.mp hl
    obtain ⟨y,hy,hf⟩ := Multiset.countP_pos.mp hr
    exact ⟨(⟨x,by simpa using hx⟩,⟨y,by simpa using hy⟩),he,hf⟩
  choose p hp using hw
  have hi : Function.Injective p := by
    intro v w h
    have hv := hp v
    rw [h] at hv
    have hw' := hp w
    have he := le_antisymm (straddles_depth hw' hv) (straddles_depth hv hw')
    have hl := hv.1
    rw [he, hw'.1] at hl
    exact Subtype.ext (Prod.ext (Fin.ext he) (Fin.ext (by omega)))
  refine (Fintype.card_le_of_injective p hi).trans ?_
  rw [Fintype.card_prod, Fintype.card_coe, pow_two]
  exact Nat.mul_le_mul s.toFinset_card_le s.toFinset_card_le

def heavyIndexLaw (b : ℝ) (s : Multiset (Fin (M+1))) [Nonempty (Occupied s)] :=
  boltzmannPMF b (fun (_ : Unit) (v : Occupied s) => (nodeQuality s v.val : ℝ)) ()

/-- Probability of the only positive scores that may vanish on an adjacent input. -/
theorem heavyIndex_tail {b : ℝ} (hb : 0 ≤ b) (s : Multiset (Fin (M+1)))
    [Nonempty (Occupied s)] :
    (heavyIndexLaw b s).toMeasure {v | nodeQuality s v.val ≤ 1} ≤
      ENNReal.ofReal ((s.card : ℝ)^2 * Real.exp (b*(1-heavyScore s))) := by
  let f := fun (_ : Unit) (v : Occupied s) => (nodeQuality s v.val : ℝ)
  have hpos : 0 < heavyScore s := by
    obtain ⟨v⟩ := ‹Nonempty (Occupied s)›
    exact v.property.trans_le (le_sup (f := nodeQuality s) (mem_univ v.val))
  obtain ⟨v,_,he⟩ := (Finset.le_sup_iff hpos).mp (le_refl (heavyScore s))
  let w : Occupied s := ⟨v,hpos.trans_le he⟩
  have ho : (heavyScore s : ℝ) ≤ optScore f () :=
    (Nat.cast_le.mpr he).trans (Finset.le_sup' (f ()) (mem_univ w))
  have hu := expMechPMF_utility_tail f zero_lt_one (show 0 ≤ 2*b by positivity) ()
    ((heavyScore s : ℝ)-1)
  unfold expMechPMF at hu
  rw [show 2*b / (2*1) = b by ring,
    show -(2*b*((heavyScore s : ℝ)-1)/(2*1)) = b*(1-heavyScore s) by ring] at hu
  refine (measure_mono ?_).trans (hu.trans (ENNReal.ofReal_le_ofReal ?_))
  · intro j hj
    change nodeQuality s j.val ≤ 1 at hj
    change f () j ≤ _
    have hj' : f () j ≤ 1 := by unfold f; exact_mod_cast hj
    linarith
  · apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
    exact_mod_cast occupied_card s

end HeavySupport


section HeavyPrivacy
variable {M : ℕ} {a a' : Multiset (Fin (M+1))} {b : ℝ}

def heavyPartition (b : ℝ) (s : Multiset (Fin (M+1))) :=
  expPartition b (fun (_ : Unit) (v : Occupied s) => (nodeQuality s v.val : ℝ)) ()

def heavyFactor (b : ℝ) (s u : Multiset (Fin (M+1))) :=
  ENNReal.ofReal (Real.exp b * heavyPartition b u / heavyPartition b s)

def heavyBad (b : ℝ) (s : Multiset (Fin (M+1))) :=
  (s.card : ℝ)^2 * Real.exp (b*(1-heavyScore s))

lemma heavy_atom [Nonempty (Occupied a)] [Nonempty (Occupied a')]
    (hb : 0 ≤ b) (h : AddRemoveAdj a a') (v : Occupied a) (w : Occupied a')
    (he : v.val = w.val) :
    heavyIndexLaw b a v ≤ heavyFactor b a a' * heavyIndexLaw b a' w := by
  have hp : 0 < heavyPartition b a := expPartition_pos _ _ _
  have hq : 0 < heavyPartition b a' := expPartition_pos _ _ _
  unfold heavyIndexLaw heavyFactor
  rw [boltzmannPMF_apply, boltzmannPMF_apply, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  change Real.exp (b*nodeQuality a v.val) / heavyPartition b a ≤
    _ * (Real.exp (b*nodeQuality a' w.val) / heavyPartition b a')
  have e : (nodeQuality a v.val : ℝ) ≤ nodeQuality a' w.val + 1 := by
    rw [← he]
    exact_mod_cast nodeQuality_change h v.val
  field_simp
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith)

lemma heavy_good [Nonempty (Occupied a)] [Nonempty (Occupied a')]
    (hb : 0 ≤ b) (h : AddRemoveAdj a a') (E : Set (NodeAddr M)) :
    (heavyIndexLaw b a).toMeasure {v | v.val ∈ E ∧ 2 ≤ nodeQuality a v.val} ≤
      heavyFactor b a a' * (heavyIndexLaw b a').toMeasure {w | w.val ∈ E} := by
  let G := {v : Occupied a | v.val ∈ E ∧ 2 ≤ nodeQuality a v.val}
  let H := {w : Occupied a' | w.val ∈ E}
  let f : G → H := fun v => ⟨⟨v.val.val, occupied_neighbor h v.val v.property.2⟩,v.property.1⟩
  have hi : Function.Injective f := by
    intro x y he
    exact Subtype.ext (Subtype.ext (congrArg (fun z : H => z.val.val) he))
  rw [PMF.toMeasure_apply_eq_tsum, PMF.toMeasure_apply_eq_tsum,
    ← tsum_subtype G, ← tsum_subtype H]
  calc
    _ ≤ ∑' v : G, heavyFactor b a a' * heavyIndexLaw b a' (f v).val :=
      tsum_le_tsum fun v => heavy_atom hb h v.val (f v).val rfl
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul_right (tsum_comp_le_tsum_of_injective hi
        (fun w : H => heavyIndexLaw b a' w.val)) _

lemma heavy_split [Nonempty (Occupied a)] (hb : 0 ≤ b) (E : Set (NodeAddr M)) :
    (heavyIndexLaw b a).toMeasure {v | v.val ∈ E} ≤
      (heavyIndexLaw b a).toMeasure {v | v.val ∈ E ∧ 2 ≤ nodeQuality a v.val} +
        ENNReal.ofReal (heavyBad b a) := by
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans
    (add_le_add le_rfl (heavyIndex_tail hb a)))
  intro v hv
  by_cases h : 2 ≤ nodeQuality a v.val
  · exact .inl ⟨hv,h⟩
  · exact .inr (show nodeQuality a v.val ≤ 1 by omega)

theorem heavyIndex_private [Nonempty (Occupied a)] [Nonempty (Occupied a')]
    (hb : 0 ≤ b) (h : AddRemoveAdj a a') (E : Set (NodeAddr M)) :
    (heavyIndexLaw b a).toMeasure {v | v.val ∈ E} ≤
      ENNReal.ofReal (Real.exp (2*b)) * (heavyIndexLaw b a').toMeasure {w | w.val ∈ E} +
        ENNReal.ofReal (heavyBad b a + heavyBad b a') := by
  have hp : 0 < heavyPartition b a := expPartition_pos _ _ _
  have hq : 0 < heavyPartition b a' := expPartition_pos _ _ _
  have he : heavyFactor b a a' * heavyFactor b a' a = ENNReal.ofReal (Real.exp (2*b)) := by
    unfold heavyFactor
    rw [← ENNReal.ofReal_mul (by positivity), two_mul, Real.exp_add]
    congr 1
    field_simp
  have hrev : 1 ≤ heavyFactor b a' a + ENNReal.ofReal (heavyBad b a') := by
    have hh := (heavy_split (a := a') hb Set.univ).trans
      (add_le_add_left (heavy_good hb (addRemoveAdj_symm h) Set.univ) _)
    simpa using hh
  let x := (heavyIndexLaw b a).toMeasure {v | v.val ∈ E ∧ 2 ≤ nodeQuality a v.val}
  let y := (heavyIndexLaw b a').toMeasure {w | w.val ∈ E}
  have hx : x ≤ 1 := prob_le_one
  have hxy : x ≤ heavyFactor b a a' * y := heavy_good hb h E
  have h1 : x ≤ ENNReal.ofReal (Real.exp (2*b)) * y + ENNReal.ofReal (heavyBad b a') := by
    calc
      x ≤ x * (heavyFactor b a' a + ENNReal.ofReal (heavyBad b a')) :=
        le_mul_of_one_le_right' hrev
      _ ≤ (heavyFactor b a a' * y)*heavyFactor b a' a + 1*ENNReal.ofReal (heavyBad b a') := by
        rw [mul_add]
        exact add_le_add (mul_le_mul_left hxy _) (mul_le_mul_left hx _)
      _ = _ := by rw [mul_right_comm, he, one_mul]
  rw [ENNReal.ofReal_add (by unfold heavyBad; positivity) (by unfold heavyBad; positivity),
    add_comm (ENNReal.ofReal (heavyBad b a)), ← add_assoc]
  exact (heavy_split hb E).trans (add_le_add_left h1 _)

end HeavyPrivacy


section HeavyRelease
variable {M : ℕ} {a a' : Multiset (Fin (M+1))} {b : ℝ}

lemma occupied_nonempty (ha : 0 < heavyScore a) : Nonempty (Occupied a) := by
  obtain ⟨v,_,he⟩ := Finset.lt_sup_iff.mp ha
  exact ⟨⟨v,he⟩⟩

lemma heavyDraw_law (b : ℝ) (s : Multiset (Fin (M+1))) [h : Nonempty (Occupied s)] :
    heavyDraw b s = (heavyIndexLaw b s).map
      (fun v => middleLeaf M v.val.1.val v.val.2.val) := by
  unfold heavyDraw
  rw [dite_eq_left h]
  rfl

theorem heavyDraw_private (hb : 0 ≤ b) (h : AddRemoveAdj a a')
    (ha : 0 < heavyScore a) (ha' : 0 < heavyScore a') :
    EpsDeltaClose (heavyDraw b a).toMeasure (heavyDraw b a').toMeasure
      (2*b) (heavyBad b a + heavyBad b a') := by
  have := occupied_nonempty ha
  have := occupied_nonempty ha'
  intro E hE
  rw [heavyDraw_law, heavyDraw_law,
    PMF.toMeasure_map_apply _ _ _ (measurable_of_finite _) hE,
    PMF.toMeasure_map_apply _ _ _ (measurable_of_finite _) hE]
  exact heavyIndex_private hb h {v | middleLeaf M v.1.val v.2.val ∈ E}

end HeavyRelease

section AncestorHistogram
variable {K : Type} [DecidableEq K] {s u : Fin n → Option K} {b τ : ℝ}

/-- The absent key denotes a row that does not reach the public depth. -/
def ancestorMargin (s : Fin n → Option K) (k : K) : ℝ :=
  (countRows s (· = some k) : ℝ) - countRows s (fun a => a ≠ none ∧ a ≠ some k)

lemma ancestorMargin_change (h : HammingAdj s u) (k : K) :
    ancestorMargin s k ≤ ancestorMargin u k + 2 := by
  have h₁ := count_change h (· = some k)
  have h₂ := count_change (hammingAdj_symm h) (fun a => a ≠ none ∧ a ≠ some k)
  unfold ancestorMargin
  have hx := Nat.cast_le (α := ℝ) |>.mpr h₁
  have hy := Nat.cast_le (α := ℝ) |>.mpr h₂
  push_cast at hx hy
  linarith

lemma ancestorMargin_unique {k l : K} (hk : 0 < ancestorMargin s k)
    (hl : 0 < ancestorMargin s l) : k = l := by
  by_contra hn
  have aux (x y : K) (h : x ≠ y) : (countRows s (· = some x) : ℝ) ≤
      countRows s (fun a => a ≠ none ∧ a ≠ some y) := by
    apply Nat.cast_le.mpr
    apply card_le_card
    intro i hi
    simp only [mem_filter, mem_univ, true_and] at *
    simp [(show s i = some x from hi),h]
  unfold ancestorMargin at hk hl
  linarith [aux k l hn,aux l k (Ne.symm hn)]

def majorityKey (s : Fin n → Option K) : Option K := by
  classical
  exact if h : ∃ k, 0 < ancestorMargin s k then some h.choose else none

lemma majorityKey_eq {k : K} (h : 0 < ancestorMargin s k) : majorityKey s = some k := by
  classical
  unfold majorityKey
  have he : ∃ k, 0 < ancestorMargin s k := ⟨k,h⟩
  rw [dite_eq_left he]
  exact congrArg some (ancestorMargin_unique he.choose_spec h)

def majorityGap (s : Fin n → Option K) :=
  match majorityKey s with
  | none => (0 : ℝ)
  | some k => ancestorMargin s k

lemma gap_dominates (s : Fin n → Option K) (k : K) :
    ancestorMargin s k ≤ majorityGap s := by
  by_cases h : 0 < ancestorMargin s k
  · simp [majorityGap, majorityKey_eq h]
  have hn : 0 ≤ majorityGap s := by
    by_cases he : ∃ k, 0 < ancestorMargin s k
    · rw [majorityGap, majorityKey_eq he.choose_spec]
      exact he.choose_spec.le
    · simp [majorityGap,majorityKey,he]
  exact (le_of_not_gt h).trans hn

lemma gap_nonneg (s : Fin n → Option K) : 0 ≤ majorityGap s := by
  by_cases he : ∃ k, 0 < ancestorMargin s k
  · exact he.choose_spec.le.trans (gap_dominates s _)
  · simp [majorityGap,majorityKey,he]

lemma gap_change (h : HammingAdj s u) : majorityGap s ≤ majorityGap u + 2 := by
  rw [majorityGap]
  cases majorityKey s with
  | none => exact add_nonneg (gap_nonneg u) (by norm_num)
  | some k =>
    exact (ancestorMargin_change h k).trans (add_le_add_left (gap_dominates u k) _)

lemma gap_small (h : HammingAdj s u) (he : majorityKey s ≠ majorityKey u) :
    majorityGap s ≤ 2 := by
  unfold majorityGap
  cases hs : majorityKey s with
  | none => norm_num
  | some k =>
    have hu : ancestorMargin u k ≤ 0 := le_of_not_gt fun hk => he (hs.trans (majorityKey_eq hk).symm)
    change ancestorMargin s k ≤ 2
    linarith [ancestorMargin_change h k]

def gapScore (τ : ℝ) (s : Fin n → Option K) (i : Bool) :=
  if i then majorityGap s else τ

def ancestorHistogram (b τ : ℝ) (s : Fin n → Option K) : PMF (Option K) :=
  (expMechPMF (gapScore τ) 2 (4*b) s).map (fun i => if i then majorityKey s else none)

lemma gap_private (hb : 0 ≤ b) (τ : ℝ) :
    PureDP (fun s : Fin n → Option K => (expMechPMF (gapScore τ) 2 (4*b) s).toMeasure)
      HammingAdj (4*b) := by
  apply expMechPMF_pureDP (by norm_num) (by positivity)
  intro x y h i
  cases i
  · simp [gapScore]
  · simp only [gapScore, ↓reduceIte]
    exact abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr (gap_change h),
      sub_le_iff_le_add'.mpr (gap_change (hammingAdj_symm h))⟩

lemma gap_tail (hb : 0 ≤ b) (s : Fin n → Option K) (τ : ℝ) (i : Bool) :
    (expMechPMF (gapScore τ) 2 (4*b) s).toMeasure {i} ≤
      ENNReal.ofReal (2*Real.exp (b*(gapScore τ s i - gapScore τ s (!i)))) := by
  have ht := expMechPMF_utility_tail (gapScore τ) (show (0 : ℝ) < 2 by norm_num)
    (show 0 ≤ 4*b by positivity) s (gapScore τ s (!i) - gapScore τ s i)
  rw [Fintype.card_bool, Nat.cast_ofNat, show -(4*b*(gapScore τ s (!i) - gapScore τ s i)/(2*2)) =
    b*(gapScore τ s i - gapScore τ s (!i)) by ring] at ht
  refine (measure_mono ?_).trans ht
  rintro x (rfl : x = i)
  change gapScore _ _ _ ≤ _
  have ho : gapScore τ s (!x) ≤ optScore (gapScore τ) s :=
    le_sup' (gapScore τ s) (mem_univ _)
  linarith

end AncestorHistogram


section HistogramBounds
variable {K : Type} [DecidableEq K] [MeasurableSpace (Option K)] {b τ : ℝ}

/-- Privacy on arbitrary labels, with the absent key interpreted as the root. -/
theorem ancestorHistogram_private (hb : 0 ≤ b) (τ : ℝ) :
    ProbApproxDP (fun s : Fin n → Option K => (ancestorHistogram b τ s).toMeasure)
      HammingAdj (4*b) (2*Real.exp (b*(2-τ))) := by
  refine ⟨fun _ => by infer_instance, by positivity, by positivity, ?_⟩
  intro s u h E hE
  unfold ancestorHistogram
  rw [PMF.toMeasure_map_apply _ _ _ (measurable_of_finite _) hE,
    PMF.toMeasure_map_apply _ _ _ (measurable_of_finite _) hE]
  let F := (fun i : Bool => if i then majorityKey u else none) ⁻¹' E
  have hp := gap_private hb τ s u h F (Set.toFinite _).measurableSet
  by_cases he : majorityKey s = majorityKey u
  · rw [he]
    exact le_add_right hp
  have ht := gap_tail hb s τ true
  simp only [gapScore, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ht
  have hu := gap_small h he
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans
    (add_le_add hp (ht.trans (ENNReal.ofReal_le_ofReal ?_))))
  · intro i hi
    cases i
    · exact .inl hi
    · exact .inr rfl
  · gcongr

theorem ancestorHistogram_tail [Fintype K] [MeasurableSingletonClass (Option K)] (hb : 0 ≤ b) (s : Fin n → Option K)
    (k : K) {r : ℕ} (hr : 0 < r) (hc : r ≤ countRows s (· = some k))
    (hu : ∀ i, s i = none ∨ s i = some k) :
    (ancestorHistogram b τ s).toMeasure {v | v ≠ some k} ≤
      ENNReal.ofReal (2*Real.exp (b*(τ-r))) := by
  have hzero : countRows s (fun a => a ≠ none ∧ a ≠ some k) = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hi
    exact (hu i).elim h₁ h₂
  have hm : (r : ℝ) ≤ ancestorMargin s k := by
    unfold ancestorMargin
    rw [hzero,Nat.cast_zero,sub_zero]
    exact_mod_cast hc
  have he := majorityKey_eq ((Nat.cast_pos.mpr hr).trans_le hm)
  have hg := hm.trans (gap_dominates s k)
  have ht := gap_tail hb s τ false
  simp only [gapScore, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at ht
  unfold ancestorHistogram
  rw [PMF.toMeasure_map_apply _ _ _ (measurable_of_finite _) (Set.toFinite _).measurableSet]
  refine (measure_mono ?_).trans (ht.trans (ENNReal.ofReal_le_ofReal ?_))
  · intro i hi
    cases i
    · rfl
    · exact (hi he).elim
  · gcongr

theorem mappedHistogram_private {Z : Type} [DecidableEq Z] (g : Z → Option K)
    (hb : 0 ≤ b) (τ : ℝ) :
    ProbApproxDP (fun s : Fin n → Z => (ancestorHistogram b τ (g ∘ s)).toMeasure)
      HammingAdj (4*b) (2*Real.exp (b*(2-τ))) := by
  have hp := ancestorHistogram_private (K := K) (n := n) hb τ
  refine ⟨fun _ => by infer_instance, hp.2.1, hp.2.2.1, ?_⟩
  intro s u h
  apply hp.2.2.2
  unfold HammingAdj HammingDist hammingDist
  refine le_trans (card_le_card ?_) (show (univ.filter fun i => s i ≠ u i).card ≤ 1 from h)
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _, fun he => (mem_filter.mp hi).2 (congrArg g he)⟩

end HistogramBounds


section AncestorKeys
open scoped Classical
variable {X H : Type} [Fintype X] {f : H → X → Bool} {base t : H}

def supportPath (f : H → X → Bool) (base : H) (U : Set H) :=
  (univ.image (supportAt f base)).filter (fun V => U ⊆ V)

def level (f : H → X → Bool) (base : H) (U : Set H) :=
  (supportPath f base U).card

lemma path_mem {U V : Set H} :
    V ∈ supportPath f base U ↔ (∃ x, supportAt f base x = V) ∧ U ⊆ V := by
  simp [supportPath]

lemma level_strict {U V : Set H} (hu : ∃ x, supportAt f base x = U) (h : U ⊂ V) :
    level f base V < level f base U := by
  apply card_lt_card
  refine ⟨fun W hw => ?_,fun hn => h.2 ?_⟩
  · obtain ⟨hx,hv⟩ := path_mem.mp hw
    exact path_mem.mpr ⟨hx,h.1.trans hv⟩
  · exact (path_mem.mp (hn (path_mem.mpr ⟨hu,Set.Subset.rfl⟩))).2

lemma level_order (hv : VCOne f) {U V : Set H} (hu : ∃ x, supportAt f base x = U)
    (hw : ∃ x, supportAt f base x = V) (ht : t ∈ U) (ht' : t ∈ V)
    (hd : level f base V ≤ level f base U) : U ⊆ V := by
  obtain ⟨x,rfl⟩ := hu
  obtain ⟨y,rfl⟩ := hw
  rcases laminar hv base x y ⟨t,ht,ht'⟩ with h | h
  · exact h
  · exact by_contra fun hn => hd.not_gt (level_strict ⟨y,rfl⟩ ⟨h,hn⟩)

theorem ancestor_exists (hv : VCOne f) {U : Set H} (ht : t ∈ U) {d : ℕ}
    (hd : 0 < d) (hu : d ≤ level f base U) :
    ∃ V ∈ supportPath f base U, level f base V = d := by
  let P := supportPath f base U
  have hi : Set.InjOn (level f base) (↑P) := by
    intro V hV W hW he
    obtain ⟨hv₁,hv₂⟩ := path_mem.mp hV
    obtain ⟨hw₁,hw₂⟩ := path_mem.mp hW
    exact Set.Subset.antisymm
      (level_order hv hv₁ hw₁ (hv₂ ht) (hw₂ ht) he.ge)
      (level_order hv hw₁ hv₁ (hw₂ ht) (hv₂ ht) he.le)
  have he : P.image (level f base) = Icc 1 P.card := by
    apply eq_of_subset_of_card_le
    · intro i hi'
      obtain ⟨V,hV,rfl⟩ := mem_image.mp hi'
      obtain ⟨hv₁,hv₂⟩ := path_mem.mp hV
      refine mem_Icc.mpr ⟨card_pos.mpr ⟨V,path_mem.mpr ⟨hv₁,Set.Subset.rfl⟩⟩,
        card_le_card ?_⟩
      intro W hw
      obtain ⟨hw₁,hw₂⟩ := path_mem.mp hw
      exact path_mem.mpr ⟨hw₁,hv₂.trans hw₂⟩
    · rw [card_image_of_injOn hi, Nat.card_Icc]
      omega
  exact mem_image.mp (show d ∈ P.image (level f base) by rw [he]; exact mem_Icc.mpr ⟨hd,hu⟩)

def ancestorKey (f : H → X → Bool) (base : H) (d : ℕ) (z : X × Bool) : Option (Set H) :=
  if z.2 ≠ f base z.1 ∧ 0 < d then
    if h : ∃ V ∈ supportPath f base (supportAt f base z.1), level f base V = d then
      some h.choose
    else none
  else none

lemma ancestorKey_spec {x : X} {d : ℕ} {V : Set H}
    (h : ancestorKey f base d (x,f t x) = some V) :
    (∃ y, supportAt f base y = V) ∧ t ∈ V ∧ level f base V = d := by
  unfold ancestorKey at h
  dsimp only at h
  split at h
  next hp =>
    split at h
    next he =>
      obtain ⟨hv,hl⟩ := he.choose_spec
      obtain ⟨hy,hs⟩ := path_mem.mp hv
      cases Option.some.inj h
      exact ⟨hy,hs hp.1,hl⟩
    next => contradiction
  next => contradiction

theorem ancestorKey_unique (hv : VCOne f) {x y : X} {d : ℕ} {U V : Set H}
    (hx : ancestorKey f base d (x,f t x) = some U)
    (hy : ancestorKey f base d (y,f t y) = some V) : U = V := by
  obtain ⟨hu,ht,hd⟩ := ancestorKey_spec hx
  obtain ⟨hw,ht',he⟩ := ancestorKey_spec hy
  exact Set.Subset.antisymm (level_order hv hu hw ht ht' (by omega))
    (level_order hv hw hu ht' ht (by omega))

theorem ancestorKey_present (hv : VCOne f) {x : X} {d : ℕ} (hd : 0 < d)
    (ht : t ∈ supportAt f base x) (hu : d ≤ level f base (supportAt f base x)) :
    ∃ V, ancestorKey f base d (x,f t x) = some V := by
  have he := ancestor_exists hv ht hd hu
  exact ⟨he.choose,by simp [ancestorKey, show f t x ≠ f base x from ht,hd,he]⟩

end AncestorKeys


section VCHistogram
open scoped Classical
variable {X H : Type} [Fintype X] {f : H → X → Bool} {base t : H}
  {d r : ℕ} {b τ : ℝ}

def reaches (f : H → X → Bool) (base t : H) (d : ℕ) (x : X) :=
  t ∈ supportAt f base x ∧ d ≤ level f base (supportAt f base x)

def beyondMass (f : H → X → Bool) (base t : H) (d : ℕ) (p : PMF X) :=
  ∑ x, if reaches f base t (d+1) x then (p x).toReal else 0

def selectedSpace (v : Option (Set H)) := v.getD Set.univ

lemma key_missed (hv : VCOne f) {x : X} {V : Set H}
    (h : ancestorKey f base d (x,f t x) = some V) (p : PMF X) :
    missedPrefix f base t p V ≤ beyondMass f base t d p := by
  obtain ⟨hw,ht,he⟩ := ancestorKey_spec h
  apply sum_le_sum
  intro y _
  split
  next hy =>
    have hd : d < level f base (supportAt f base y) := by
      by_contra! hle
      exact hy.2 (level_order hv hw ⟨y,rfl⟩ ht hy.1 (hle.trans_eq he.symm))
    rw [ite_eq_left (show reaches f base t (d+1) y from ⟨hy.1,hd⟩)]
  next => split <;> positivity

def vcAncestor (f : H → X → Bool) (base : H) (d : ℕ) (b τ : ℝ)
    (s : Fin n → X × Bool) :=
  ancestorHistogram b τ (ancestorKey f base d ∘ s)

variable [MeasurableSpace (Option (Set H))]

theorem vcAncestor_private [DecidableEq X] (f : H → X → Bool) (base : H)
    (d : ℕ) (hb : 0 ≤ b) (τ : ℝ) :
    ProbApproxDP (fun s : Fin n → X × Bool => (vcAncestor f base d b τ s).toMeasure)
      HammingAdj (4*b) (2*Real.exp (b*(2-τ))) :=
  mappedHistogram_private (ancestorKey f base d) hb τ

variable [Fintype H] [MeasurableSingletonClass (Option (Set H))]

theorem vcAncestor_tail (hv : VCOne f) (hb : 0 ≤ b) (s : Fin n → X)
    (hd : 0 < d) (hr : 0 < r) (hc : r ≤ countRows s (reaches f base t d)) (p : PMF X) :
    (vcAncestor f base d b τ (labeled f t s)).toMeasure
      {v | t ∉ selectedSpace v ∨ beyondMass f base t d p <
        missedPrefix f base t p (selectedSpace v)} ≤ ENNReal.ofReal (2*Real.exp (b*(τ-r))) := by
  obtain ⟨i,hi⟩ := card_pos.mp (hr.trans_le hc)
  obtain ⟨ht,hl⟩ := (mem_filter.mp hi).2
  obtain ⟨V,hV⟩ := ancestorKey_present hv hd ht hl
  let keys := ancestorKey f base d ∘ labeled f t s
  have hcount : r ≤ countRows keys (· = some V) := by
    refine hc.trans (card_le_card ?_)
    intro j hj
    obtain ⟨ht',hl'⟩ := (mem_filter.mp hj).2
    obtain ⟨W,hW⟩ := ancestorKey_present hv hd ht' hl'
    exact mem_filter.mpr ⟨mem_univ _,hW.trans (congrArg some (ancestorKey_unique hv hW hV))⟩
  have hkeys (j : Fin n) : keys j = none ∨ keys j = some V := by
    cases he : keys j with
    | none => exact .inl rfl
    | some W =>
      change ancestorKey f base d (s j,f t (s j)) = some W at he
      exact .inr (congrArg some (ancestorKey_unique hv he hV))
  refine (measure_mono ?_).trans (ancestorHistogram_tail hb keys V hr hcount hkeys)
  intro v hv' he
  subst v
  exact hv'.elim (fun h => h (ancestorKey_spec hV).2.1)
    (fun h => (key_missed hv hV p).not_gt h)

end VCHistogram


section RecursiveExample

lemma depth_three {M : ℕ} (h : Nat.clog 2 M = 2147483648) : depth M = 3 := by
  have he : shrink M = 2147483649 := by unfold shrink; rw [h]
  have h₃ : shrink^[3] M ≤ 8 := by
    rw [Function.iterate_succ_apply, he]
    decide
  have hd : depth M ≤ 3 := Nat.find_min' _ h₃
  have hu := (depth_bound M).1
  have hm : 8 < M := by
    by_contra! hl
    have := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
      (show M ≤ 2^3 by omega)
    omega
  interval_cases hd' : depth M
  · exact (hm.not_ge hu).elim
  · rw [Function.iterate_succ_apply, he] at hu
    exact False.elim ((by decide : ¬ shrink^[0] 2147483649 ≤ 8) hu)
  · rw [Function.iterate_succ_apply, he] at hu
    exact False.elim ((by decide : ¬ shrink^[1] 2147483649 ≤ 8) hu)
  · rfl

def squareSlack (n : ℕ) : ℝ := 1 / (100*(n : ℝ)^2)

/-- A sublogarithmic-size accuracy instance at the inverse-square schedule.
The final clause excludes every input-independent probability distribution. -/
theorem recIP_accuracy_witness :
    ∃ M : ℕ, depth (M+1) = 3 ∧ 100*10000000 < Nat.clog 2 (M+1) ∧
      scheduledRows (M+1) 1 (squareSlack 10000000) (1/4) ≤ 10000000 ∧
      IPAcc (fun x : Fin 10000000 → Fin (M+1) => (recIP (1/40)
        (blockSize (M+1) 1 (squareSlack 10000000) (1/4)) (rows x)).toMeasure) (1/4) ∧
      ∀ q : Measure (Fin (M+1)), IsProbabilityMeasure q →
        ¬ IPAcc (fun _ : Fin 10000000 → Fin (M+1) => q) (1/4) := by
  have hex (k : ℕ) : ∃ M, Nat.clog 2 (M+1) = k := by
    refine ⟨2^k-1, ?_⟩
    rw [Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide)), Nat.clog_pow _ _ (by decide)]
  obtain ⟨M,hm⟩ := hex 2147483648
  have hd := depth_three hm
  have hs : scheduledRows (M+1) 1 (squareSlack 10000000) (1/4) ≤ 10000000 := by
    have hu : confidenceScale (M+1) 1 (squareSlack 10000000) (1/4) ≤ Real.exp 80 := by
      have hp := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 80
      rw [← Real.exp_natCast_mul] at hp
      norm_num at hp
      unfold confidenceScale squareSlack
      rw [hd]
      norm_num
      linarith
    have hl := Real.log_le_log (by unfold confidenceScale squareSlack; positivity) hu
    rw [Real.log_exp] at hl
    have ht : blockSize (M+1) 1 (squareSlack 10000000) (1/4) ≤ 204800 := by
      apply Nat.ceil_le.mpr
      push_cast
      linarith
    unfold scheduledRows
    rw [hd]
    omega
  refine ⟨M,hd,by omega,hs,recIP_rows_accuracy (by norm_num) le_rfl
    (by unfold squareSlack; positivity) (by norm_num) (by norm_num) hs,?_⟩
  intro q hq hu
  have hp : ProbApproxDP (fun _ : Fin 10000000 → Fin (M+1) => q) HammingAdj 0 0 :=
    ⟨fun _ => hq, le_rfl, le_rfl, fun _ _ _ _ _ => by simp⟩
  have h := ip_packing hp hu
  have hM : 1 ≤ M := by
    by_contra! he
    rw [show M = 0 by omega] at hm
    contradiction
  norm_num at h
  linarith [show (1 : ℝ) ≤ M by exact_mod_cast hM]

end RecursiveExample


section VCTreeHeight
open scoped Classical
variable {H X : Type} {f : H → X → Bool}

def centeredClass (f : H → X → Bool) (base : H) (h : H) (x : X) :=
  decide (h ∈ supportAt f base x)

theorem centered_tree {d : ℕ} (base : H) {C : Set H}
    (h : ShattersTree (centeredClass f base) d C) : ShattersTree f d C := by
  induction d generalizing C with
  | zero => exact h
  | succ d ih =>
    obtain ⟨x,hx⟩ := h
    refine ⟨x, fun b => ?_⟩
    have he : {h | h ∈ C ∧ f h x = b} =
        {h | h ∈ C ∧ centeredClass f base h x = decide (b ≠ f base x)} := by
      ext h
      simp only [centeredClass, Set.mem_ofPred_eq]
      apply and_congr_right
      intro _
      conv_rhs => rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
      simp only [supportAt, Set.mem_ofPred_eq]
      cases f h x <;> cases b <;> cases f base x <;> simp
    rw [he]
    exact ih (hx _)

variable [Fintype X]

theorem vc_level_bound {L : ℕ} (hv : VCOne f) (hl : LdimLE f L) (base : H)
    {U : Set H} (hu : U.Nonempty) : level f base U < 2^(L+1) := by
  by_contra! h
  obtain ⟨t,ht⟩ := hu
  let k := 2^(L+1)
  have ex (i : ℕ) (hi : 0 < i ∧ i ≤ k) :
      ∃ x, U ⊆ supportAt f base x ∧ level f base (supportAt f base x) = i := by
    obtain ⟨V,hV,he⟩ := ancestor_exists hv ht hi.1 (hi.2.trans h)
    obtain ⟨⟨x,rfl⟩,hx⟩ := path_mem.mp hV
    exact ⟨x,hx,he⟩
  have hx : Nonempty X := ⟨(ex 1 ⟨by decide,by unfold k; exact Nat.one_le_pow _ _ (by decide)⟩).choose⟩
  let x (i : ℕ) := if hi : 0 < i ∧ i ≤ k then (ex i hi).choose else Classical.arbitrary X
  let V (i : ℕ) := supportAt f base (x i)
  have spec (i : ℕ) (hi : 0 < i) (hi' : i ≤ k) : t ∈ V i ∧ level f base (V i) = i := by
    have he := (ex i ⟨hi,hi'⟩).choose_spec
    simpa [V,x,hi,hi'] using And.intro (he.1 ht) he.2
  have monoV {i j : ℕ} (hi : 0 < i) (hij : i ≤ j) (hj : j ≤ k) : V j ⊆ V i := by
    obtain ⟨ht₁,he₁⟩ := spec i hi (hij.trans hj)
    obtain ⟨ht₂,he₂⟩ := spec j (hi.trans_le hij) hj
    exact level_order hv ⟨x j,rfl⟩ ⟨x i,rfl⟩ ht₂ ht₁ (by omega)
  have pat (j : ℕ) : ∃ g : H, ∀ i, 0 < i → i < k → j < k → (g ∈ V i ↔ i ≤ j) := by
    by_cases hj : 0 < j ∧ j < k
    · have hne : ¬ V j ⊆ V (j+1) := by
        intro hs
        have eq := Set.Subset.antisymm hs (monoV hj.1 (by omega) hj.2)
        have h₁ := (spec j hj.1 hj.2.le).2
        rw [eq, (spec (j+1) (by omega) hj.2).2] at h₁
        omega
      obtain ⟨g,hg,hg'⟩ := Set.not_subset.mp hne
      refine ⟨g, fun i hi hi' _ => ⟨fun hgi => ?_,fun hij => monoV hi hij hj.2.le hg⟩⟩
      by_contra! hlt
      exact hg' (monoV (by omega) hlt hi'.le hgi)
    · refine ⟨base, fun i hi _ hj' => ?_⟩
      have : ¬ i ≤ j := by omega
      simp [V,supportAt,this]
  choose g hg using pat
  apply hl
  apply centered_tree base
  apply binary_search _ _ _ g (fun _ _ => Set.mem_univ _)
  intro i hi hi'
  refine ⟨x i,fun j hj => ?_⟩
  change decide (g j ∈ V i) = _
  simp [hg j i hi hi' hj]

end VCTreeHeight


section WindowCounts
variable {r : ℕ}

lemma rank_window_counts {X : Type} [LinearOrder X] (s : Multiset X) (m : X)
    (hm : ∀ x, x ≤ m) (hs : 2*r ≤ s.card) (z : X)
    (h : BagInterior (rankWindow m r s) z) :
    r < s.countP (· ≤ z) ∧ s.countP (· < z) < 2*r := by
  rw [rankWindow_exact m hm _ hs] at h
  obtain ⟨⟨x,hx,hxz⟩,⟨y,hy,hzy⟩⟩ := h
  have hc : 0 < (discard r s).countP (· ≤ z) :=
    Multiset.countP_pos.mpr ⟨x,Multiset.mem_of_le (firstRanks_le _ _) hx,hxz⟩
  rw [discard_count] at hc
  refine ⟨by omega,?_⟩
  have ha : (discard r s).countP (· < z) ≤ (discard r s).countP (· < y) := by
    rw [Multiset.countP_eq_card_filter, Multiset.countP_eq_card_filter]
    refine Multiset.card_le_card (Multiset.le_filter.mpr ⟨Multiset.filter_le _ _,?_⟩)
    exact fun _ hh => lt_of_lt_of_le (Multiset.mem_filter.mp hh).2 hzy
  have he := congrArg (Multiset.countP (· < z)) (ranks_discard r s)
  rw [Multiset.countP_add] at he
  have hp := Multiset.countP_le_card (· < z) (firstRanks r s)
  rw [firstRanks_card _ (by omega)] at hp
  have := ranks_before hy
  omega

theorem prefixWindow_counts {Z : Type} (g : Z → Fin (N+1)) (s : Fin n → Z)
    (hn : 2*r ≤ n) {d} (hd : BagInterior (prefixWindow r g s) d) :
    r < countRows (g ∘ s) (d ≤ ·) ∧ countRows (g ∘ s) (d < ·) < 2*r := by
  rw [← rows_count, ← rows_count]
  exact rank_window_counts (X := (Fin (N+1))ᵒᵈ) (r := r) (rows (g ∘ s)) 0
    (fun x => Fin.zero_le x) (by simpa [rows] using hn) d ⟨hd.2,hd.1⟩

end WindowCounts

section VCDepthRows
open scoped Classical
variable {X H : Type} [Fintype X] {f : H → X → Bool} {base t : H}
  {d : Fin (N+1)} {r L : ℕ}

def depthRow (f : H → X → Bool) (base : H) (N : ℕ) (z : X × Bool) :=
  if z.2 ≠ f base z.1 ∧ (supportAt f base z.1).Nonempty then
    clampLeaf N (level f base (supportAt f base z.1))
  else 0

lemma depthRow_reaches {x : X} (hd : 0 < d.val) :
    d ≤ depthRow f base N (x,f t x) ↔ reaches f base t d.val x := by
  unfold depthRow reaches
  dsimp only
  split
  next h =>
    simp only [Fin.le_def, clampLeaf, le_min_iff]
    exact ⟨fun h' => ⟨h.1,h'.1⟩, fun h' => ⟨h'.2,by omega⟩⟩
  next h =>
    exact iff_of_false (by simp only [Fin.le_def, Fin.val_zero]; omega) (fun h' => h ⟨h'.1,t,h'.1⟩)

lemma depthRow_beyond (hv : VCOne f) (hl : LdimLE f L) (hn : 2^(L+1) ≤ N+1)
    {x : X} : d < depthRow f base N (x,f t x) ↔ reaches f base t (d.val+1) x := by
  unfold depthRow reaches
  dsimp only
  split
  next h =>
    have := vc_level_bound hv hl base h.2
    simp only [Fin.lt_def, clampLeaf, lt_min_iff]
    exact ⟨fun h' => ⟨h.1,h'.1⟩,fun h' => ⟨h'.2,by omega⟩⟩
  next h =>
    exact iff_of_false (by simp only [Fin.lt_def, Fin.val_zero]; omega) (fun h' => h ⟨h'.1,t,h'.1⟩)

theorem vc_window_counts (hv : VCOne f) (hl : LdimLE f L) (hu : 2^(L+1) ≤ N+1)
    {s : Fin n → X} (hn : 2*r ≤ n)
    (hd : BagInterior (prefixWindow r (depthRow f base N) (labeled f t s)) d) :
    (0 < d.val → r < countRows s (reaches f base t d.val)) ∧
      countRows s (reaches f base t (d.val+1)) < 2*r := by
  obtain ⟨h₁,h₂⟩ := prefixWindow_counts _ _ hn hd
  refine ⟨fun he => ?_,?_⟩
  · exact h₁.trans_le (card_le_card fun i hi => mem_filter.mpr
      ⟨mem_univ _,(depthRow_reaches he).mp (mem_filter.mp hi).2⟩)
  · exact lt_of_le_of_lt (card_le_card fun i hi => mem_filter.mpr
      ⟨mem_univ _,(depthRow_beyond hv hl hu).mpr (mem_filter.mp hi).2⟩) h₂

end VCDepthRows


section VCPrefix
open scoped Classical
variable {X H : Type} [Fintype X] {f : H → X → Bool} {base t : H}
  {r L : ℕ} {b τ : ℝ}

def prefixChoice (f : H → X → Bool) (base : H) (b τ : ℝ)
    (s : Fin n → X × Bool) (d : Fin (N+1)) : PMF (Option (Set H)) :=
  if d.val = 0 then PMF.pure none else vcAncestor f base d.val b τ s

def vcPrefix (f : H → X → Bool) (base : H) (r : ℕ) (b τ : ℝ)
    (A : Multiset (Fin (N+1)) → PMF (Fin (N+1))) (s : Fin n → X × Bool) :=
  (A (prefixWindow r (depthRow f base N) s)).bind (prefixChoice f base b τ s)

variable [MeasurableSpace (Option (Set H))]

theorem vcPrefix_private [DecidableEq X] [DiscreteMeasurableSpace (Option (Set H))]
    (f : H → X → Bool) (base : H) (hb : 0 ≤ b) (τ : ℝ) (hn : 2*r ≤ n)
    {A : Multiset (Fin (N+1)) → PMF (Fin (N+1))}
    (hp : ProbApproxDP (fun s => (A s).toMeasure) (bandAdj r) ε δ) :
    ProbApproxDP (fun s : Fin n → X × Bool => (vcPrefix f base r b τ A s).toMeasure)
      HammingAdj (ε+ε+4*b) (twiceSlack ε δ + 2*Real.exp (b*(2-τ))) := by
  have hw := prefixWindow_private (depthRow f base N) hn hp
  have he := hw.2.1
  have hd := hw.2.2.1
  refine ⟨fun _ => by infer_instance, by positivity, by positivity, ?_⟩
  refine ApproxDP.adaptive_pmf_bind (P₁ := fun s => A (prefixWindow r (depthRow f base N) s))
    (P₂ := prefixChoice f base b τ) hd (by positivity) hw.2.2.2 ?_
  intro d
  by_cases hz : d.val = 0
  · intro s u _ E _
    simp only [prefixChoice,hz,↓reduceIte]
    apply le_add_right
    apply le_mul_of_one_le_left'
    rw [ENNReal.one_le_ofReal]
    exact Real.one_le_exp (by positivity)
  · simpa only [prefixChoice,hz,↓reduceIte] using
      (vcAncestor_private (n := n) f base d.val hb τ).2.2.2

def badVersion (f : H → X → Bool) (base t : H) (p : PMF X) (α : ℝ) :=
  {v : Option (Set H) | t ∉ selectedSpace v ∨ α < missedPrefix f base t p (selectedSpace v)}

def missedWindow (N r : ℕ) (f : H → X → Bool) (base t : H) (p : PMF X) (α : ℝ)
    (s : Fin n → X) :=
  ∃ d : Fin (N+1), α < beyondMass f base t d.val p ∧
    countRows s (reaches f base t (d.val+1)) < 2*r

variable [Fintype H] [MeasurableSingletonClass (Option (Set H))]

theorem prefixChoice_tail (hv : VCOne f) (hl : LdimLE f L) (hu : 2^(L+1) ≤ N+1)
    (hb : 0 ≤ b) (hr : 0 < r) (hn : 2*r ≤ n) (p : PMF X) (s : Fin n → X)
    (hg : ¬ missedWindow N r f base t p α s) {d : Fin (N+1)}
    (hd : BagInterior (prefixWindow r (depthRow f base N) (labeled f t s)) d) :
    (prefixChoice f base b τ (labeled f t s) d).toMeasure (badVersion f base t p α) ≤
      ENNReal.ofReal (2*Real.exp (b*(τ-r))) := by
  obtain ⟨hc,he⟩ := vc_window_counts hv hl hu hn hd
  have hm : beyondMass f base t d.val p ≤ α := le_of_not_gt fun h => hg ⟨d,h,he⟩
  unfold prefixChoice
  split
  next hz =>
    have hroot : missedPrefix f base t p Set.univ ≤ beyondMass f base t d.val p := by
      apply sum_le_sum
      intro x _
      split
      next h =>
        have hx : 0 < level f base (supportAt f base x) :=
          card_pos.mpr ⟨_,path_mem.mpr ⟨⟨x,rfl⟩,Set.Subset.rfl⟩⟩
        rw [ite_eq_left (show reaches f base t (d.val+1) x from ⟨h.1,by omega⟩)]
      next => split <;> positivity
    have hz' : none ∉ badVersion f base t p α := fun h =>
      h.elim (fun h => h (Set.mem_univ _)) (fun h => (hroot.trans hm).not_gt h)
    apply le_trans _ (bot_le : (0 : ℝ≥0∞) ≤ _)
    apply le_of_eq
    change _ = (0 : ℝ≥0∞)
    rw [PMF.toMeasure_apply_eq_zero_iff _ (Set.toFinite _).measurableSet]
    simp [hz']
  next hz =>
    have hpos : 0 < d.val := Nat.pos_of_ne_zero hz
    refine (measure_mono ?_).trans (vcAncestor_tail hv hb s hpos hr (hc hpos).le p)
    exact fun _ h => h.imp_right (fun h' => hm.trans_lt h')

end VCPrefix

section WindowProbability
open scoped Classical
variable {r : ℕ}

lemma countRows_tail {X : Type} [Fintype X] (p : PMF X) (P : X → Prop) [DecidablePred P]
    (h : α < (∑ x, if P x then (p x).toReal else 0)) :
    (∑ s : Fin n → X, if countRows s P < r then iid p s else 0) ≤
      Real.exp (r - n * (1 - Real.exp (-1)) * α) := by
  let w := fun x => (p x).toReal *
    (if P x then Real.exp (-1) else 1)
  have hw : ∑ x, w x = 1 - (1 - Real.exp (-1)) * (∑ x, if P x then (p x).toReal else 0) := by
    conv_rhs => lhs; rw [← mass_one p]
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    unfold w
    split <;> ring
  have hw0 (x) : 0 ≤ w x := by unfold w; split <;> positivity
  calc
    _ ≤ ∑ s : Fin n → X, Real.exp r * ∏ i, w (s i) := by
      refine sum_le_sum fun s _ => ?_
      split
      next hs =>
        unfold w
        rw [prod_mul_distrib, ← Finset.prod_filter, prod_const, ← Real.exp_natCast_mul,
          mul_left_comm, ← Real.exp_add]
        apply le_mul_of_one_le_right (prod_nonneg fun _ _ => ENNReal.toReal_nonneg)
        apply Real.one_le_exp_iff.mpr
        unfold countRows at hs
        linarith [Nat.cast_le (α := ℝ) |>.mpr hs.le]
      next => exact mul_nonneg (Real.exp_nonneg _) (prod_nonneg fun _ _ => hw0 _)
    _ = Real.exp r * (∑ x, w x) ^ n := by
      rw [← mul_sum, ← Fintype.prod_sum (fun (_ : Fin n) (x : X) => w x)]
      simp
    _ ≤ Real.exp r * Real.exp (-((1 - Real.exp (-1)) * α)) ^ n := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      apply pow_le_pow_left₀ (sum_nonneg fun _ _ => hw0 _)
      rw [hw]
      have hd : 0 ≤ 1 - Real.exp (-1) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))
      linarith [mul_le_mul_of_nonneg_left h.le hd, Real.add_one_le_exp (-((1 - Real.exp (-1)) * α))]
    _ = _ := by rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; ring


theorem missedWindow_tail {X H : Type} [Fintype X] (N : ℕ) (f : H → X → Bool)
    (base t : H) (p : PMF X) (r : ℕ) (α : ℝ) :
    (∑ s : Fin n → X, if missedWindow N r f base t p α s then iid p s else 0) ≤
      Real.exp ((2*r : ℕ) - n * (1 - Real.exp (-1)) * α) := by
  let B := univ.filter (fun d : Fin (N+1) => α < beyondMass f base t d.val p)
  by_cases h : B.Nonempty
  · let d := B.max' h
    have hd := (mem_filter.mp (max'_mem B h)).2
    refine le_trans ?_ (countRows_tail (n := n) (r := 2*r) p
      (reaches f base t (d.val+1)) (α := α) hd)
    apply sum_le_sum
    intro s _
    have hn : 0 ≤ iid p s := prod_nonneg fun _ _ => ENNReal.toReal_nonneg
    split
    next he =>
      obtain ⟨i,hi,hs⟩ := he
      have hid : i ≤ d := le_max' B _ (mem_filter.mpr ⟨mem_univ _,hi⟩)
      have hh : countRows s (reaches f base t (d.val+1)) < 2*r := by
        refine lt_of_le_of_lt (card_le_card ?_) hs
        intro j hj
        obtain ⟨hj₁,hj₂⟩ := (mem_filter.mp hj).2
        exact mem_filter.mpr ⟨mem_univ _,hj₁,by omega⟩
      rw [ite_eq_left hh]
    next => split <;> simp [hn]
  · have he (s : Fin n → X) : ¬ missedWindow N r f base t p α s := by
      rintro ⟨i,hi,_⟩
      exact h ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    simp [he, Real.exp_nonneg]

end WindowProbability


section RecursiveVCPrefix
open scoped Classical
variable {X H : Type} [Fintype X] [Fintype H] [MeasurableSpace (Option (Set H))]
  [MeasurableSingletonClass (Option (Set H))] {f : H → X → Bool} {r L : ℕ} {τ : ℝ}

/-- The missed mass guarantee includes the depth selection, adaptive
ancestor histogram, and probability over the entire first sample. -/
theorem recIP_vc_prefix (hv : VCOne f) (hl : LdimLE f L) (hu : 2^(L+1) ≤ N+1)
    (base t : H) (p : PMF X) (he : 0 < ε) (he' : ε ≤ 1) (hd : 0 < δ)
    (hb : 0 < β) (hb' : β ≤ 1) (hr : 0 < r) (hn : 2*r ≤ n)
    (hs : scheduledRows (N+1) ε δ β ≤ r) :
    (∑ s : Fin n → X, iid p s *
      ((vcPrefix (N := N) f base r (ε/40) τ (recIP (ε/40) (blockSize (N+1) ε δ β))
        (labeled f t s)).toMeasure (badVersion f base t p α)).toReal) ≤
      β + 2*Real.exp ((ε/40)*(τ-r)) + Real.exp ((2*r : ℕ) - n*(1-Real.exp (-1))*α) := by
  let c := β + 2*Real.exp ((ε/40)*(τ-r))
  have hc : 0 ≤ c := by unfold c; positivity
  have hn' (s : Fin n → X) : 0 ≤ iid p s := prod_nonneg fun _ _ => ENNReal.toReal_nonneg
  refine le_trans (b := ∑ s : Fin n → X, (iid p s*c +
    if missedWindow N r f base t p α s then iid p s else 0)) ?_ ?_
  · apply sum_le_sum
    intro s _
    split
    next =>
      refine le_add_of_nonneg_of_le (mul_nonneg (hn' s) hc) (mul_le_of_le_one_right (hn' s) ?_)
      exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by rw [ENNReal.ofReal_one]; exact prob_le_one)
    next hg =>
      rw [add_zero]
      apply mul_le_mul_of_nonneg_left _ (hn' s)
      apply ENNReal.toReal_le_of_le_ofReal hc
      let W := prefixWindow r (depthRow f base N) (labeled f t s)
      have hw : W.card = r := padRanks_card (X := (Fin (N+1))ᵒᵈ) _ _ _
      have hacc := recIP_scheduled_accuracy he he' hd hb hb' W (hs.trans_eq hw.symm)
      unfold vcPrefix
      refine (bind_bad _ _ _ {d | ¬ BagInterior W d}
        (c := ENNReal.ofReal (2*Real.exp ((ε/40)*(τ-r)))) ?_).trans ?_
      · intro d hd'
        exact prefixChoice_tail hv hl hu (by positivity) hr hn p s hg (not_not.mp hd')
      · unfold c
        rw [ENNReal.ofReal_add hb.le (by positivity)]
        exact add_le_add_left hacc _
  · rw [sum_add_distrib, ← sum_mul, iid_mass, one_mul]
    exact add_le_add_right (missedWindow_tail N f base t p r α) _

end RecursiveVCPrefix


section SplitAccuracy
open scoped Classical
variable {X H V : Type} [Fintype X] [Fintype H] [Fintype V] {m : ℕ}

def splitLearn (A : (Fin n → X × Bool) → PMF V) (B : V → (Fin m → X × Bool) → PMF H)
    (s : Fin (n+m) → X × Bool) :=
  (A (fun i => s (Fin.castAdd m i))).bind fun v => B v (fun i => s (Fin.natAdd n i))

omit [Fintype X] in
lemma iid_append (p : PMF X) (s : Fin n → X) (u : Fin m → X) :
    iid p (Fin.append s u) = iid p s * iid p u := by
  unfold iid
  rw [Fin.prod_univ_add]
  simp

lemma mass_bind (q : PMF V) (B : V → PMF H) (P : H → Prop) [DecidablePred P] :
    eventMass (q.bind B) P = ∑ v, (q v).toReal * eventMass (B v) P := by
  unfold eventMass
  simp_rw [mul_sum]
  rw [sum_comm (s := (univ : Finset V))]
  apply sum_congr rfl
  intro h _
  by_cases he : P h
  · simp only [he, ↓reduceIte, PMF.bind_apply, tsum_fintype]
    rw [ENNReal.toReal_sum]
    · simp [ENNReal.toReal_mul]
    · intro v _
      exact ENNReal.mul_ne_top (q.apply_ne_top v) ((B v).apply_ne_top h)
  · simp [he]

lemma failure_rows (f : H → X → Bool) (A : (Fin n → X × Bool) → PMF H)
    (p : PMF X) (t : H) (α : ℝ) :
    failure f A p t α = ∑ s, iid p s *
      eventMass (A (labeled f t s)) (fun h => α < risk p (f h) (f t)) := by
  unfold failure eventMass
  simp_rw [mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro h _
  split <;> simp_all

lemma failure_le_one (f : H → X → Bool) (A : (Fin n → X × Bool) → PMF H)
    (p : PMF X) (t : H) (α : ℝ) : failure f A p t α ≤ 1 := by
  rw [failure_rows, ← iid_mass (n := n) p]
  apply sum_le_sum
  intro s _
  apply mul_le_of_le_one_right (prod_nonneg fun _ _ => ENNReal.toReal_nonneg)
  rw [← mass_one (A (labeled f t s))]
  exact sum_le_sum fun _ _ => by split <;> simp

lemma split_failure (f : H → X → Bool) (A : (Fin n → X × Bool) → PMF V)
    (B : V → (Fin m → X × Bool) → PMF H) (p : PMF X) (t : H) (α : ℝ) :
    failure f (splitLearn A B) p t α = ∑ s, iid p s *
      ∑ v, (A (labeled f t s) v).toReal * failure f (B v) p t α := by
  rw [failure_rows, ← Equiv.sum_comp (Fin.appendEquiv n m), Fintype.sum_prod_type]
  apply sum_congr rfl
  intro s _
  simp only [Fin.appendEquiv_apply, splitLearn, labeled,
    Fin.append_left, Fin.append_right, mass_bind, failure_rows]
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro u _
  rw [show iid p (Fin.appendEquiv n m (s,u)) = iid p s * iid p u from iid_append p s u]
  unfold labeled
  ring

theorem split_pac [MeasurableSpace V] [MeasurableSingletonClass V]
    {f : H → X → Bool} {A : (Fin n → X × Bool) → PMF V}
    {B : V → (Fin m → X × Bool) → PMF H} {η : ℝ} (hη : 0 ≤ η)
    (bad : H → PMF X → Set V)
    (ha : ∀ t p, (∑ s, iid p s *
      ((A (labeled f t s)).toMeasure (bad t p)).toReal) ≤ β)
    (hb : ∀ v t p, v ∉ bad t p → failure f (B v) p t α ≤ η) :
    PAC f (splitLearn A B) α (β+η) := by
  intro p t
  rw [split_failure]
  refine le_trans (b := ∑ s, iid p s *
    (((A (labeled f t s)).toMeasure (bad t p)).toReal + η)) ?_ ?_
  · apply sum_le_sum
    intro s _
    apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun _ _ => ENNReal.toReal_nonneg)
    let q := A (labeled f t s)
    have he : (q.toMeasure (bad t p)).toReal = eventMass q (· ∈ bad t p) := pmf_event_real _ _
    change _ ≤ (q.toMeasure (bad t p)).toReal + η
    rw [he, eventMass, ← one_mul η, ← mass_one q, sum_mul, ← sum_add_distrib]
    apply sum_le_sum
    intro v _
    split
    next =>
      exact le_add_of_le_of_nonneg
        (mul_le_of_le_one_right ENNReal.toReal_nonneg (failure_le_one _ _ _ _ _))
        (mul_nonneg ENNReal.toReal_nonneg hη)
    next h =>
      rw [zero_add]
      exact mul_le_mul_of_nonneg_left (hb v t p h) ENNReal.toReal_nonneg
  · simp_rw [mul_add]
    rw [sum_add_distrib, ← sum_mul, iid_mass, one_mul]
    exact add_le_add_left (ha t p) _

end SplitAccuracy


section SplitPrivacy
variable {X H V : Type} {m : ℕ}

lemma hamming_reindex {Z : Type} [DecidableEq Z] {s u : Fin n → Z}
    (h : HammingAdj s u) {g : Fin m → Fin n} (hg : Function.Injective g) :
    HammingAdj (s ∘ g) (u ∘ g) := by
  let S := univ.filter (fun i => (s ∘ g) i ≠ (u ∘ g) i)
  have he : S.image g ⊆ univ.filter (fun i => s i ≠ u i) := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  change S.card ≤ 1
  rw [← card_image_of_injective S hg]
  exact (card_le_card he).trans h

theorem split_private [DecidableEq X] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    [MeasurableSpace H] [DiscreteMeasurableSpace H]
    {A : (Fin n → X × Bool) → PMF V} {B : V → (Fin m → X × Bool) → PMF H}
    {ε' δ' : ℝ} (ha : ProbApproxDP (fun s => (A s).toMeasure) HammingAdj ε δ)
    (he : 0 ≤ ε') (hd : 0 ≤ δ')
    (hb : ∀ v, ProbApproxDP (fun s => (B v s).toMeasure) HammingAdj ε' δ') :
    ProbApproxDP (fun s => (splitLearn A B s).toMeasure) HammingAdj (ε+ε') (δ+δ') := by
  refine ⟨fun _ => by infer_instance, add_nonneg ha.2.1 he, add_nonneg ha.2.2.1 hd, ?_⟩
  refine ApproxDP.adaptive_pmf_bind
    (P₁ := fun s => A (s ∘ Fin.castAdd m)) (P₂ := fun s v => B v (s ∘ Fin.natAdd n))
    ha.2.2.1 hd ?_ ?_
  · exact fun _ _ h => ha.2.2.2 _ _ (hamming_reindex h (Fin.castAdd_injective _ _))
  · exact fun v _ _ h => (hb v).2.2.2 _ _ (hamming_reindex h (Fin.natAdd_injective _ _))

end SplitPrivacy

section ProperValidators
open scoped Classical
variable {X H : Type} [Fintype X] [DecidableEq X] [Fintype H]
  [MeasurableSpace H] [DiscreteMeasurableSpace H] {f : H → X → Bool} {J : ℕ} {b : ℝ}

theorem properValidators (hv : VCOne f) (base : H) (hb : 0 ≤ b) (hb' : b ≤ 1/2)
    (ha : 0 ≤ α) (hj : 1 / ((J : ℝ)+1) ≤ α/8) :
    ∃ B : Option (Set H) → (Fin n → X × Bool) → PMF H,
      (∀ v, ProbApproxDP (fun s => (B v s).toMeasure) HammingAdj (2*b) 0) ∧
      ∀ v t p, v ∉ badVersion f base t p (α/8) →
        failure f (B v) p t α ≤ (2 : ℝ)^J * Real.exp (-(n*b*α/4)) := by
  have aux (v : Option (Set H)) :
      ∃ B : (Fin n → X × Bool) → PMF H,
        ProbApproxDP (fun s => (B s).toMeasure) HammingAdj (2*b) 0 ∧
        ∀ t p, v ∉ badVersion f base t p (α/8) →
          failure f B p t α ≤ (2 : ℝ)^J * Real.exp (-(n*b*α/4)) := by
    let U := if (selectedSpace v).Nonempty then selectedSpace v else Set.univ
    have hu : U.Nonempty := by
      unfold U
      split
      next h => exact h
      next => exact ⟨base,Set.mem_univ _⟩
    obtain ⟨L,_,_,A,hp,hacc⟩ := vc_extension_validation (n := n) hv base hu hb hb' ha hj
    refine ⟨fun s => (A s).map Subtype.val,
      ⟨fun _ => by infer_instance,hp.2.1,le_rfl,?_⟩,?_⟩
    · exact ApproxDP.postprocess_pmf_map (P := A) hp.2.2.2 Subtype.val
    intro t p hg
    have ht : t ∈ selectedSpace v := by_contra fun h => hg (.inl h)
    have hm : missedPrefix f base t p (selectedSpace v) ≤ α/8 :=
      le_of_not_gt fun h => hg (.inr h)
    have he : U = selectedSpace v := by simp [U,Set.nonempty_of_mem ht]
    have htail := hacc t (he.symm ▸ ht) p (by rw [he]; exact hm)
    rw [failure_rows]
    refine le_trans (le_of_eq ?_) htail
    let P := fun h => α < risk p (f h) (f t)
    have hmap (q : PMF ↥L) : eventMass (q.map Subtype.val) P =
        eventMass q (fun h => P h.val) := by
      rw [← pmf_event_real, ← pmf_event_real,
        PMF.toMeasure_map_apply _ _ _ (measurable_of_finite _) (Set.toFinite _).measurableSet]
      rfl
    simp_rw [show (fun h => α < risk p (f h) (f t)) = P from rfl, hmap]
    unfold eventMass P
    simp_rw [mul_sum, mul_ite, mul_zero]
    rw [sum_comm]
    apply sum_congr rfl
    intro h _
    split <;> simp_all
  choose B hB using aux
  exact ⟨B,fun v => (hB v).1,fun v => (hB v).2⟩

end ProperValidators


section VCSplitLearner
open scoped Classical
variable {X H : Type} [Fintype X] [DecidableEq X] [Fintype H]
  [MeasurableSpace H] [DiscreteMeasurableSpace H] {f : H → X → Bool} {J m r L : ℕ}

/-- The same proper validators work for the recursive accuracy theorem
and for the privacy transfer from any band-private depth mechanism. -/
theorem recIP_vc_pac (hv : VCOne f) (hl : LdimLE f L) (hu : 2^(L+1) ≤ N+1)
    (base : H) (τ : ℝ) (he : 0 < ε) (he' : ε ≤ 1) (hd : 0 < δ)
    (hb : 0 < β) (hb' : β ≤ 1) (hr : 0 < r) (hn : 2*r ≤ n)
    (hs : scheduledRows (N+1) ε δ β ≤ r) (ha : 0 ≤ α) (hj : 1 / ((J : ℝ)+1) ≤ α/8) :
    let b := ε/40
    ∃ B : Option (Set H) → (Fin m → X × Bool) → PMF H,
      PAC f (splitLearn (n := n) (vcPrefix (N := N) f base r b τ
        (recIP b (blockSize (N+1) ε δ β))) B) α
        (β + 2*Real.exp (b*(τ-r)) + Real.exp ((2*r : ℕ) - n*(1-Real.exp (-1))*(α/8)) +
          (2 : ℝ)^J * Real.exp (-(m*b*α/4))) ∧
      ∀ (A : Multiset (Fin (N+1)) → PMF (Fin (N+1))) (e d : ℝ),
        ProbApproxDP (fun s => (A s).toMeasure) (bandAdj r) e d →
        ProbApproxDP (fun s : Fin (n+m) → X × Bool =>
          (splitLearn (n := n) (vcPrefix f base r b τ A) B s).toMeasure)
          HammingAdj (e+e+4*b+2*b) (twiceSlack e d + 2*Real.exp (b*(2-τ))) := by
  intro b
  let : MeasurableSpace (Option (Set H)) := ⊤
  have : DiscreteMeasurableSpace (Option (Set H)) := ⟨fun _ => trivial⟩
  have hb₀ : 0 ≤ b := by unfold b; positivity
  have hb₁ : b ≤ 1/2 := by unfold b; linarith
  obtain ⟨B,hB,hacc⟩ := properValidators (n := m) hv base hb₀ hb₁ ha hj
  refine ⟨B, ?_, ?_⟩
  · apply split_pac (by positivity) (fun t p => badVersion f base t p (α/8)) _ hacc
    intro t p
    exact recIP_vc_prefix hv hl hu base t p he he' hd hb hb' hr hn hs
  · intro A e d hp
    have hc := vcPrefix_private f base hb₀ τ hn hp
    simpa only [add_zero] using split_private (A := vcPrefix f base r b τ A)
      (B := B) hc (show 0 ≤ 2*b by positivity) le_rfl hB

end VCSplitLearner


section LaplaceLaw
variable {b c : ℝ}

def unitLaw : Measure ℝ := volume.restrict (Set.Icc 0 1)

instance unitLaw_probability : IsProbabilityMeasure unitLaw := ⟨by simp [unitLaw, Real.volume_Icc]⟩

def noiseLaw (b : ℝ) := unitLaw.map (laplaceQuantile b)

instance noiseLaw_probability (b : ℝ) : IsProbabilityMeasure (noiseLaw b) := by
  constructor
  rw [noiseLaw, Measure.map_apply (laplaceQuantile_measurable b) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

lemma quantile_left (hb : 0 < b) (hc : c ≤ 0) :
    noiseLaw b (Set.Iic c) = ENNReal.ofReal (Real.exp (b*c)/2) := by
  have he : Real.exp (b*c) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hb.le hc)
  have heq : laplaceQuantile b ⁻¹' Set.Iic c ∩ Set.Ioo 0 1 = Set.Ioc 0 (Real.exp (b*c)/2) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioo, Set.mem_Ioc, laplaceQuantile]
    by_cases hx : x ≤ 1/2
    · rw [ite_eq_left hx]
      constructor
      · rintro ⟨h,h₀,_⟩
        rw [div_le_iff₀ hb, Real.log_le_iff_le_exp (by positivity), mul_comm c] at h
        exact ⟨h₀,by linarith⟩
      · rintro ⟨h₀,h⟩
        rw [div_le_iff₀ hb, Real.log_le_iff_le_exp (by positivity), mul_comm c]
        exact ⟨by linarith,h₀,by linarith⟩
    · rw [ite_eq_right hx]
      constructor
      · rintro ⟨h,_,hx'⟩
        have hn := Real.log_neg (show 0 < 2*(1-x) by linarith) (by linarith)
        rw [div_le_iff₀ hb] at h
        nlinarith
      · rintro ⟨_,h⟩
        linarith
  rw [noiseLaw, Measure.map_apply (laplaceQuantile_measurable b) measurableSet_Iic,
    unitLaw, ← restrict_Ioo_eq_restrict_Icc, Measure.restrict_apply
      (measurableSet_Iic.preimage (laplaceQuantile_measurable b)), heq, Real.volume_Ioc, sub_zero]

lemma quantile_right (hb : 0 < b) (hc : 0 ≤ c) :
    noiseLaw b (Set.Ioi c) = ENNReal.ofReal (Real.exp (-b*c)/2) := by
  have he : Real.exp (-b*c) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have heq : laplaceQuantile b ⁻¹' Set.Ioi c ∩ Set.Ioo 0 1 = Set.Ioo (1-Real.exp (-b*c)/2) 1 := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi, Set.mem_Ioo, laplaceQuantile]
    by_cases hx : x ≤ 1/2
    · rw [ite_eq_left hx]
      constructor
      · rintro ⟨h,h₀,_⟩
        have hn := Real.log_nonpos (show 0 ≤ 2*x by positivity) (by linarith)
        rw [lt_div_iff₀ hb] at h
        nlinarith
      · rintro ⟨h,_⟩
        linarith
    · rw [ite_eq_right hx]
      constructor
      · rintro ⟨h,_,hx'⟩
        rw [lt_div_iff₀ hb, lt_neg, Real.log_lt_iff_lt_exp (by linarith),
          mul_comm c, ← neg_mul] at h
        exact ⟨by linarith,hx'⟩
      · rintro ⟨h,hx'⟩
        rw [lt_div_iff₀ hb, lt_neg, Real.log_lt_iff_lt_exp (by linarith), mul_comm c, ← neg_mul]
        exact ⟨by linarith,by linarith,hx'⟩
  rw [noiseLaw, Measure.map_apply (laplaceQuantile_measurable b) measurableSet_Ioi,
    unitLaw, ← restrict_Ioo_eq_restrict_Icc, Measure.restrict_apply
      (measurableSet_Ioi.preimage (laplaceQuantile_measurable b)), heq, Real.volume_Ioo, sub_sub_cancel]

def noiseDensity (b x : ℝ) := ENNReal.ofReal (b/2) * ENNReal.ofReal (Real.exp (-b*|x|))

lemma density_left (hb : 0 < b) (hc : c ≤ 0) :
    volume.withDensity (noiseDensity b) (Set.Iic c) = noiseLaw b (Set.Iic c) := by
  rw [withDensity_apply _ measurableSet_Iic, quantile_left hb hc]
  have he : Set.EqOn (noiseDensity b)
      (fun x => ENNReal.ofReal (b/2) * ENNReal.ofReal (Real.exp (b*x))) (Set.Iic c) := by
    intro x hx
    simp [noiseDensity, abs_of_nonpos ((Set.mem_Iic.mp hx).trans hc)]
  rw [setLIntegral_congr_fun measurableSet_Iic he, lintegral_const_mul _ (by fun_prop),
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Iic hb c)
      (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le), integral_exp_mul_Iic hb,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

lemma density_right (hb : 0 < b) (hc : 0 ≤ c) :
    volume.withDensity (noiseDensity b) (Set.Ioi c) = noiseLaw b (Set.Ioi c) := by
  rw [withDensity_apply _ measurableSet_Ioi, quantile_right hb hc]
  have he : Set.EqOn (noiseDensity b)
      (fun x => ENNReal.ofReal (b/2) * ENNReal.ofReal (Real.exp (-b*x))) (Set.Ioi c) := by
    intro x hx
    simp [noiseDensity, abs_of_nonneg (hc.trans (Set.mem_Ioi.mp hx).le)]
  rw [setLIntegral_congr_fun measurableSet_Ioi he, lintegral_const_mul _ (by fun_prop),
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi (neg_neg_of_pos hb) c)
      (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le),
    integral_exp_mul_Ioi (neg_neg_of_pos hb), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

theorem noiseLaw_density (hb : 0 < b) : noiseLaw b = volume.withDensity (noiseDensity b) := by
  let μ := volume.withDensity (noiseDensity b)
  have ht : μ Set.univ = 1 := by
    rw [← measure_add_measure_compl (s := Set.Iic 0) measurableSet_Iic, Set.compl_Iic,
      show μ = _ from rfl, density_left hb le_rfl, density_right hb le_rfl,
      ← Set.compl_Iic, measure_add_measure_compl measurableSet_Iic, measure_univ]
  apply Measure.ext_of_Iic
  intro c
  rcases le_total c 0 with hc | hc
  · exact (density_left hb hc).symm
  · have hm : μ Set.univ ≠ ⊤ := by rw [ht]; simp
    rw [← Set.compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top _ _),
      measure_compl measurableSet_Ioi (ne_top_of_le_ne_top hm (measure_mono (Set.subset_univ _))),
      density_right hb hc, ht, measure_univ]

end LaplaceLaw


section NoiseShift

theorem noiseLaw_shift {b : ℝ} (hb : 0 < b) (a : ℝ) (f : ℝ → ℝ≥0∞)
    (hf : Measurable f) :
    (∫⁻ x, f (x+a) ∂noiseLaw b) ≤ ENNReal.ofReal (Real.exp (b*|a|)) *
      ∫⁻ x, f x ∂noiseLaw b := by
  have hd : Measurable (noiseDensity b) := by unfold noiseDensity; fun_prop
  rw [noiseLaw_density hb, lintegral_withDensity_eq_lintegral_mul _ hd (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ hd hf,
    ← lintegral_add_right_eq_self (μ := volume) (noiseDensity b * f) a,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro x
  simp only [Pi.mul_apply, ← mul_assoc]
  apply mul_le_mul_left
  unfold noiseDensity
  rw [mul_left_comm _ (ENNReal.ofReal (b/2))]
  apply mul_le_mul_right
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left (abs_add_le x a) hb.le]

def rawTable (D n t : ℕ) (R : ℝ) (Z : Fin D → ℝ) : StopTable D n :=
  fun i k => if 3*(t : ℝ)/4 + R ≤ k.val + Z i then true else false

lemma rawTable_measurable (D n t : ℕ) :
    Measurable (fun z : (Fin D → ℝ) × ℝ => rawTable D n t z.2 z.1) := by
  refine Measurable.of_eval fun i => Measurable.of_eval fun k => ?_
  exact Measurable.ite (measurableSet_le (measurable_const.add measurable_snd)
    (measurable_const.add ((measurable_pi_apply i).comp measurable_fst)))
    measurable_const measurable_const

def noiseVector (b : ℝ) (D : ℕ) := Measure.pi fun _ : Fin D => noiseLaw b

instance noiseVector_probability (b : ℝ) (D : ℕ) : IsProbabilityMeasure (noiseVector b D) := by
  unfold noiseVector
  infer_instance

theorem stopLaw_integral (D n t : ℕ) (b : ℝ) (f : StopTable D n → ℝ≥0∞) :
    (∫⁻ T, f T ∂(stopLaw D n t b).toMeasure) =
      ∫⁻ R, ∫⁻ Z, f (rawTable D n t R Z) ∂noiseVector b D ∂noiseLaw b := by
  let e := (MeasurableEquiv.piOptionEquivProd (fun _ : Option (Fin D) => ℝ)).symm
  let g := fun z : (Fin D → ℝ) × ℝ => rawTable D n t z.2 z.1
  let μ := (noiseVector b D).prod (noiseLaw b)
  let ν := Measure.pi (fun _ : Option (Fin D) => unitLaw)
  have he : MeasurePreserving e μ (Measure.pi (fun _ => noiseLaw b)) :=
    ⟨e.measurable, Measure.pi_map_piOptionEquivProd (fun _ : Option (Fin D) => noiseLaw b)⟩
  have hp : MeasurePreserving
      (fun z : Option (Fin D) → ℝ => fun i => laplaceQuantile b (z i))
      ν (Measure.pi fun _ => noiseLaw b) :=
    measurePreserving_pi _ _ (f := fun _ => laplaceQuantile b)
      (fun _ => ⟨laplaceQuantile_measurable b,rfl⟩)
  have hf := measurable_of_finite f
  have hg : Measurable (f ∘ g) := hf.comp (rawTable_measurable _ _ _)
  have hfg := hg.comp e.symm.measurable
  unfold stopLaw
  rw [Measure.toPMF_toMeasure, lintegral_map hf (stopTable_measurable _ _ _ _)]
  calc
    _ = ∫⁻ z, ((f ∘ g) ∘ e.symm) z ∂Measure.pi (fun _ : Option (Fin D) => noiseLaw b) :=
      hp.lintegral_comp hfg
    _ = ∫⁻ z, (f ∘ g) z ∂μ := by
      rw [← he.lintegral_comp hfg]
      simp only [Function.comp_apply, MeasurableEquiv.symm_apply_apply]
    _ = _ := lintegral_prod_symm _ hg.aemeasurable

end NoiseShift


section FiniteTests

variable {X Y : Type} [Fintype X] [Fintype Y]

def testMass (p : PMF X) (f : X → ℝ≥0∞) := ∑ x, p x * f x

lemma testMass_one (p : PMF X) : testMass p (fun _ => 1) = 1 := by
  simpa [testMass,tsum_fintype] using p.tsum_coe

lemma testMass_bound (p : PMF X) {f : X → ℝ≥0∞} (hf : ∀ x, f x ≤ 1) :
    testMass p f ≤ 1 := by
  rw [← testMass_one p]
  exact sum_le_sum fun x _ => mul_le_mul_right (hf x) _

lemma testMass_affine (p : PMF X) {f g : X → ℝ≥0∞} {c d : ℝ≥0∞}
    (h : ∀ x, f x ≤ c*g x + d) : testMass p f ≤ c*testMass p g+d := by
  unfold testMass
  refine (sum_le_sum (s := univ) (fun x _ => mul_le_mul_right (h x) (p x))).trans ?_
  simp_rw [mul_add, mul_left_comm (p _) c]
  rw [sum_add_distrib, ← mul_sum, ← sum_mul, show ∑ x, p x = 1 by simpa [tsum_fintype] using p.tsum_coe, one_mul]

lemma testMass_bind (p : PMF X) (A : X → PMF Y) (f : Y → ℝ≥0∞) :
    testMass (p.bind A) f = testMass p (fun x => testMass (A x) f) := by
  unfold testMass
  simp_rw [PMF.bind_apply, tsum_fintype, sum_mul, mul_assoc, mul_sum]
  rw [sum_comm]

variable [MeasurableSpace X] [MeasurableSingletonClass X]

lemma testMass_event (p : PMF X) (E : Set X) :
    testMass p (E.indicator (fun _ => 1)) = p.toMeasure E := by
  classical
  rw [PMF.toMeasure_apply_eq_tsum, tsum_fintype]
  apply sum_congr rfl
  intro x _
  by_cases hx : x ∈ E <;> simp [hx]

lemma testMass_private {p q : PMF X} {e d : ℝ} (h : EpsDeltaClose p.toMeasure q.toMeasure e d)
    {f : X → ℝ≥0∞} (hf : ∀ x, f x ≤ 1) :
    testMass p f ≤ ENNReal.ofReal (Real.exp e)*testMass q f + ENNReal.ofReal d := by
  classical
  let c := ENNReal.ofReal (Real.exp e)
  let S := {x | c*q x < p x}
  have hs := h S (Set.toFinite _).measurableSet
  have hn : c * q.toMeasure S ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  apply (ENNReal.add_le_add_iff_right hn).mp
  calc
    _ ≤ p.toMeasure S + c * testMass q f := by
      rw [PMF.toMeasure_apply_eq_tsum, PMF.toMeasure_apply_eq_tsum, tsum_fintype,
        tsum_fintype, testMass, testMass, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      apply sum_le_sum
      intro x _
      by_cases hx : x ∈ S
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, ← mul_assoc]
        obtain ⟨a,ha⟩ := exists_add_of_le (le_of_lt (show c*q x < p x from hx))
        rw [ha,add_mul]
        have hh := mul_le_of_le_one_right' (hf x) (a := a)
        exact (add_le_add_left (add_le_add_right hh _) _).trans_eq (by ring)
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero,
          add_zero, zero_add, ← mul_assoc]
        exact mul_le_mul_left (le_of_not_gt hx) _
    _ ≤ _ := (add_le_add_left hs _).trans_eq (by unfold c; ring)

lemma testMass_interior {p q : PMF X} {e d : ℝ} (h : EpsDeltaClose p.toMeasure q.toMeasure e d)
    {f g : X → ℝ≥0∞} (hf : ∀ x, f x ≤ 1) (hg : ∀ x, g x ≤ 1)
    (P : X → Prop) (hfg : ∀ x, P x → f x ≤ g x) :
    testMass p f ≤ ENNReal.ofReal (Real.exp e)*testMass q g + ENNReal.ofReal d +
      p.toMeasure {x | ¬ P x} := by
  classical
  refine le_trans (b := testMass p g + p.toMeasure {x | ¬ P x}) ?_
    (add_le_add_left (testMass_private h hg) _)
  rw [← testMass_event, testMass, testMass, testMass, ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  rw [← mul_add]
  apply mul_le_mul_right
  by_cases hx : P x
  · exact le_add_right (hfg x hx)
  · simpa [hx] using le_add_left (hf x) (b := g x)

end FiniteTests


section ConditionalRun
variable {M D t : ℕ} {b R : ℝ}

def conditionalRun (b : ℝ) (t n D : ℕ) (R : ℝ) (s : Multiset (Fin (M+1)))
    (f : Fin (M+1) → ℝ≥0∞) :=
  ∫⁻ Z, testMass (runIP b t n D M (rawTable D n t R Z) s) f ∂noiseVector b D

lemma conditionalRun_measurable (b : ℝ) (t n D : ℕ) (s : Multiset (Fin (M+1)))
    (f : Fin (M+1) → ℝ≥0∞) : Measurable (fun R => conditionalRun b t n D R s f) :=
  Measurable.lintegral_prod_left
    ((measurable_of_finite (fun T => testMass (runIP b t n D M T s) f)).comp
      (rawTable_measurable D n t))

lemma conditionalRun_bound (b : ℝ) (t n D : ℕ) (R : ℝ) (s : Multiset (Fin (M+1)))
    {f : Fin (M+1) → ℝ≥0∞} (hf : ∀ x, f x ≤ 1) : conditionalRun b t n D R s f ≤ 1 := by
  refine (lintegral_mono (g := fun _ => 1) fun _ => testMass_bound _ hf).trans ?_
  simp

lemma conditionalRun_affine (b : ℝ) (t n D : ℕ) (R : ℝ) (s : Multiset (Fin (M+1)))
    {f g : Fin (M+1) → ℝ≥0∞} {c d : ℝ≥0∞} (h : ∀ x, f x ≤ c*g x + d) :
    conditionalRun b t n D R s f ≤ c*conditionalRun b t n D R s g+d := by
  have hm : Measurable (fun Z => testMass (runIP b t n D M (rawTable D n t R Z) s) g) :=
    (measurable_of_finite (fun T => testMass (runIP b t n D M T s) g)).comp
      ((rawTable_measurable _ _ _).comp (measurable_id.prodMk measurable_const))
  unfold conditionalRun
  refine (lintegral_mono (fun Z => testMass_affine
    (runIP b t n D M (rawTable D n t R Z) s) h)).trans ?_
  rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hm]
  simp

theorem recIP_integral (b : ℝ) (t : ℕ) (s : Multiset (Fin (M+1))) (E : Set (Fin (M+1))) :
    (recIP b t s).toMeasure E =
      ∫⁻ R, conditionalRun b t s.card (depth (M+1)) R s (E.indicator (fun _ => 1)) ∂noiseLaw b := by
  rw [← testMass_event, recIP, testMass_bind]
  unfold conditionalRun
  rw [← stopLaw_integral _ _ _ _ (fun T => testMass (runIP b t s.card (depth (M+1)) M T s)
    (E.indicator (fun _ => 1))), lintegral_fintype]
  apply sum_congr rfl
  intro T _
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton T), mul_comm]

lemma vector_step (b : ℝ) (F : (Fin (D+1) → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ Z, F Z ∂noiseVector b (D+1)) =
      ∫⁻ z, ∫⁻ Z, F (Fin.cons z Z) ∂noiseVector b D ∂noiseLaw b := by
  have hp := (measurePreserving_piFinSuccAbove
    (fun _ : Fin (D+1) => noiseLaw b) 0).symm
  unfold noiseVector
  rw [← hp.lintegral_comp hF, lintegral_prod _ (by exact (hF.comp hp.measurable).aemeasurable)]
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]

def stopSet (t G : ℕ) (R : ℝ) := {z : ℝ | 3*(t : ℝ)/4 + R ≤ G + z}

lemma stopSet_measurable (t G : ℕ) (R : ℝ) : MeasurableSet (stopSet t G R) :=
  measurableSet_le measurable_const (measurable_const.add measurable_id)

def mixStop (b : ℝ) (t G : ℕ) (R : ℝ) (H F : ℝ≥0∞) :=
  noiseLaw b (stopSet t G R) * H + noiseLaw b (stopSet t G R)ᶜ * F

lemma mixStop_integral (b : ℝ) (t G : ℕ) (R : ℝ) (H F : ℝ≥0∞) :
    (∫⁻ z, (if 3*(t : ℝ)/4 + R ≤ G + z then H else F) ∂noiseLaw b) =
      mixStop b t G R H F := by
  let _ : DecidablePred (· ∈ stopSet t G R) := fun z =>
    inferInstanceAs (Decidable (3*(t : ℝ)/4 + R ≤ G + z))
  have he : (fun z : ℝ => if 3*(t : ℝ)/4 + R ≤ G + z then H else F) =
      (stopSet t G R).piecewise (fun _ => H) (fun _ => F) := rfl
  rw [he,lintegral_piecewise (stopSet_measurable _ _ _).nullMeasurableSet]
  simp [mixStop, mul_comm]

def atCut (b : ℝ) (t n D : ℕ) (R : ℝ) (s : Multiset (Fin (M+1)))
    (f : Fin (M+1) → ℝ≥0∞) (c : Cuts t) :=
  mixStop b t (heavyScore (cutCore s c)) R
    (testMass (heavyDraw b (cutCore s c)) f)
    (conditionalRun b t n D R (nextRows s c)
      (fun d => testMass (liftDraw b (cutCore s c) (cutScores s c) d) f))

def tableCut (b : ℝ) (t n D : ℕ) (s : Multiset (Fin (M+1)))
    (f : Fin (M+1) → ℝ≥0∞) (c : Cuts t) (T : StopTable (D+1) n) :=
  let a := cutCore s c
  if T 0 (clampLeaf n (heavyScore a)) then testMass (heavyDraw b a) f
  else testMass (runIP b t n D (treeHeight M) (fun i => T i.succ) (nextRows s c))
    (fun d => testMass (liftDraw b a (cutScores s c) d) f)

lemma tableCut_integral (b : ℝ) (t n D : ℕ) (R : ℝ) (s : Multiset (Fin (M+1)))
    (hs : s.card ≤ n) (f : Fin (M+1) → ℝ≥0∞) (c : Cuts t) :
    (∫⁻ Z, tableCut b t n D s f c (rawTable (D+1) n t R Z) ∂noiseVector b (D+1)) =
      atCut b t n D R s f c := by
  have hq : heavyScore (cutCore s c) ≤ n := (heavyScore_le _).trans
    ((Multiset.card_le_card (core_sub s t c.1 c.2)).trans hs)
  have hm : Measurable (fun Z => tableCut b t n D s f c (rawTable (D+1) n t R Z)) :=
    (measurable_of_finite (tableCut b t n D s f c)).comp
      ((rawTable_measurable _ _ _).comp (measurable_id.prodMk measurable_const))
  rw [vector_step _ _ hm]
  unfold atCut
  rw [← mixStop_integral]
  apply lintegral_congr
  intro z
  by_cases h : 3*(t : ℝ)/4 + R ≤ heavyScore (cutCore s c) + z
  · simp [tableCut, rawTable,clampLeaf,min_eq_left hq,h]
  · have he (Z : Fin D → ℝ) : (fun i : Fin D => rawTable (D+1) n t R (Fin.cons z Z) i.succ) =
        rawTable D n t R Z := by funext i k; simp [rawTable]
    simp [tableCut, he,rawTable,clampLeaf,min_eq_left hq,h,conditionalRun]

end ConditionalRun


section ConditionalRecursion
variable {M : ℕ}

lemma runIP_cut (b : ℝ) (t n D : ℕ) (T : StopTable (D+1) n)
    (s : Multiset (Fin (M+1))) (f : Fin (M+1) → ℝ≥0∞) :
    testMass (runIP b t n (D+1) M T s) f =
      ∑ c : Cuts t, cutWeight b c * tableCut b t n D s f c T := by
  rw [runIP, testMass_bind, testMass, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro j _
  rw [testMass_bind, testMass, mul_sum]
  apply sum_congr rfl
  intro k _
  unfold cutWeight tableCut cutCore cutScores nextRows
  dsimp only
  rw [mul_assoc]
  split
  · rfl
  · rw [testMass_bind]
    rfl

theorem conditionalRun_succ (b : ℝ) (t n D : ℕ) (R : ℝ) (s : Multiset (Fin (M+1)))
    (hs : s.card ≤ n) (f : Fin (M+1) → ℝ≥0∞) :
    conditionalRun b t n (D+1) R s f =
      ∑ c : Cuts t, cutWeight b c * atCut b t n D R s f c := by
  have hm (c : Cuts t) : Measurable (fun Z => tableCut b t n D s f c (rawTable (D+1) n t R Z)) :=
    (measurable_of_finite (tableCut b t n D s f c)).comp
      ((rawTable_measurable _ _ _).comp (measurable_id.prodMk measurable_const))
  unfold conditionalRun
  simp_rw [runIP_cut]
  rw [lintegral_finsetSum _ (f := fun c Z => cutWeight b c *
    tableCut b t n D s f c (rawTable (D+1) n t R Z)) (fun c _ => measurable_const.mul (hm c))]
  apply sum_congr rfl
  intro c _
  rw [lintegral_const_mul _ (hm c), tableCut_integral _ _ _ _ _ _ hs]

end ConditionalRecursion


section MixturePrivacy
variable {b R : ℝ} {t G G' : ℕ}

def price (b k : ℝ) := ENNReal.ofReal (Real.exp (k*b))
def rare (b : ℝ) (t : ℕ) := ENNReal.ofReal (Real.exp (-(b*((t : ℝ)/10))))

lemma price_mul (b j k : ℝ) : price b j * price b k = price b (j+k) := by
  unfold price
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, add_mul]

lemma price_mono (hb : 0 ≤ b) {j k : ℝ} (h : j ≤ k) : price b j ≤ price b k :=
  ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h hb))

lemma price_one (hb : 0 ≤ b) {j : ℝ} (h : 0 ≤ j) : 1 ≤ price b j := by
  unfold price
  rw [ENNReal.one_le_ofReal]
  exact Real.one_le_exp (mul_nonneg h hb)

lemma rare_upper (hb : 0 < b) (t : ℕ) :
    noiseLaw b (Set.Ioi ((t : ℝ)/10)) ≤ rare b t := by
  rw [quantile_right hb (by positivity), neg_mul]
  exact ENNReal.ofReal_le_ofReal (half_le_self (Real.exp_nonneg _))

lemma rare_lower (hb : 0 < b) (t : ℕ) :
    noiseLaw b (Set.Iic (-((t : ℝ)/10))) ≤ rare b t := by
  rw [quantile_left hb (by exact neg_nonpos.mpr (by positivity)), mul_neg]
  exact ENNReal.ofReal_le_ofReal (half_le_self (Real.exp_nonneg _))

lemma shifted_stop (hb : 0 < b) (hg : G ≤ G'+1) (t : ℕ) (R : ℝ) :
    noiseLaw b (stopSet t G R) ≤ price b 2 * noiseLaw b (stopSet t G' (R+1)) := by
  let S := stopSet t G' (R+1)
  have he := noiseLaw_shift hb 2 (S.indicator (fun _ => 1))
    (measurable_const.indicator (stopSet_measurable _ _ _))
  rw [lintegral_indicator (stopSet_measurable _ _ _), setLIntegral_one,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm b] at he
  refine le_trans ?_ he
  rw [← setLIntegral_one, ← lintegral_indicator (stopSet_measurable _ _ _)]
  apply lintegral_mono
  intro z
  by_cases h : z ∈ stopSet t G R
  · have hs : z+2 ∈ S := by
      change 3*(t : ℝ)/4+R ≤ G+z at h
      change 3*(t : ℝ)/4+(R+1) ≤ G'+(z+2)
      linarith [show (G : ℝ) ≤ G'+1 by exact_mod_cast hg]
    simp [hs,h]
  · simp [h]

lemma shifted_continue (hg : G' ≤ G+1) (t : ℕ) (R b : ℝ) :
    noiseLaw b (stopSet t G R)ᶜ ≤ noiseLaw b (stopSet t G' (R+1))ᶜ := by
  apply measure_mono
  intro z hz h
  apply hz
  change 3*(t : ℝ)/4+(R+1) ≤ G'+z at h
  change 3*(t : ℝ)/4+R ≤ G+z
  linarith [show (G' : ℝ) ≤ G+1 by exact_mod_cast hg]

lemma mixStop_bound (b : ℝ) (t G : ℕ) (R : ℝ) {H F : ℝ≥0∞}
    (hh : H ≤ 1) (hf : F ≤ 1) : mixStop b t G R H F ≤ 1 := by
  refine (add_le_add (mul_le_of_le_one_right' hh) (mul_le_of_le_one_right' hf)).trans ?_
  rw [measure_add_measure_compl (stopSet_measurable _ _ _), measure_univ]

theorem mixStop_compare (hb : 0 < b) (ht : 32 ≤ t) (hr : |R| ≤ (t : ℝ)/10)
    (hg : G ≤ G'+1) (hg' : G' ≤ G+1) {H F H' F' c d e : ℝ≥0∞}
    (hc : price b 4 ≤ c) (hh : H ≤ 1) (hf : F ≤ 1)
    (hstop : t ≤ 2*G → H ≤ price b 2 * H' + d)
    (hnext : G+1 < t → F ≤ c * F' + e) :
    mixStop b t G R H F ≤ c * mixStop b t G' (R+1) H' F' +
      (d + e + 2 * rare b t) := by
  let p := noiseLaw b (stopSet t G R)
  let q := noiseLaw b (stopSet t G R)ᶜ
  let p' := noiseLaw b (stopSet t G' (R+1))
  let q' := noiseLaw b (stopSet t G' (R+1))ᶜ
  obtain ⟨hl,hu⟩ := abs_le.mp hr
  have ht' : (32 : ℝ) ≤ t := by exact_mod_cast ht
  have h₁ : p*H ≤ c*(p'*H') + (d+rare b t) := by
    by_cases h : t ≤ 2*G
    · refine (mul_le_mul_right (hstop h) p).trans ?_
      rw [mul_add]
      refine add_le_add ?_ (le_add_right (mul_le_of_le_one_left' (show p ≤ 1 from prob_le_one)))
      have hp : p ≤ price b 2 * p' := shifted_stop hb hg t R
      refine (mul_le_mul_left hp _).trans ?_
      rw [mul_mul_mul_comm, price_mul, show (2:ℝ)+2 = 4 by norm_num]
      exact mul_le_mul_left hc _
    · have hp : p ≤ rare b t := by
        refine (measure_mono ?_).trans (rare_upper hb t)
        intro z hz
        change 3*(t : ℝ)/4 + R ≤ G+z at hz
        change (t : ℝ)/10 < z
        linarith [show (2 : ℝ)*G < t by exact_mod_cast lt_of_not_ge h]
      exact le_add_left (le_add_left ((mul_le_of_le_one_right' hh).trans hp))
  have h₂ : q*F ≤ c*(q'*F') + (e+rare b t) := by
    by_cases h : G+1 < t
    · refine (mul_le_mul_right (hnext h) q).trans ?_
      rw [mul_add,mul_left_comm]
      exact add_le_add (mul_le_mul_right (mul_le_mul_left (shifted_continue hg' t R b) _) _)
        (le_add_right (mul_le_of_le_one_left' (show q ≤ 1 from prob_le_one)))
    · have hq : q ≤ rare b t := by
        refine (measure_mono ?_).trans (rare_lower hb t)
        intro z hz
        change ¬3*(t : ℝ)/4 + R ≤ G+z at hz
        change z ≤ -((t : ℝ)/10)
        linarith [show (t : ℝ) ≤ G+1 by exact_mod_cast le_of_not_gt h]
      exact le_add_left (le_add_left ((mul_le_of_le_one_right' hf).trans hq))
  exact (add_le_add h₁ h₂).trans_eq (by unfold mixStop p' q'; ring)

end MixturePrivacy


section CutSummation
variable {b : ℝ} {t : ℕ}

lemma rare_exp (hb : 0 ≤ b) (t : ℕ) :
    ENNReal.ofReal (Real.exp (-(b*t))) ≤ rare b t := by
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg hb (Nat.cast_nonneg (α := ℝ) t)]

lemma endpoint_weight (hb : 0 ≤ b) (i : Fin (2*t+1)) (h : ¬ (0 < i.val ∧ i.val < 2*t)) :
    bufferLaw b t i ≤ rare b t := by
  let f := fun (_ : Unit) (j : Fin (2*t+1)) => -|(j.val : ℝ) - t|
  have hp : 1 ≤ expPartition b f () := by
    let j : Fin (2*t+1) := ⟨t,by omega⟩
    have hu := Finset.single_le_sum (f := fun x => Real.exp (b * f () x))
      (fun x _ => Real.exp_nonneg _) (mem_univ j)
    simpa [j,f,expPartition] using hu
  have he : f () i = -(t : ℝ) := by
    rcases show i.val = 0 ∨ i.val = 2*t by omega with hi | hi
    · simp [f,hi]
    · unfold f
      rw [hi]
      push_cast
      rw [two_mul,add_sub_cancel_right,abs_of_nonneg (by positivity)]
  change boltzmannPMF b f () i ≤ _
  rw [boltzmannPMF_apply, he, mul_neg]
  exact (ENNReal.ofReal_le_ofReal (div_le_self (Real.exp_nonneg _) hp)).trans (rare_exp hb t)

lemma cutWeight_sum (b : ℝ) (t : ℕ) : ∑ c : Cuts t, cutWeight b c = 1 := by
  have he : ∑ i, bufferLaw b t i = 1 := by simpa [tsum_fintype] using (bufferLaw b t).tsum_coe
  rw [Fintype.sum_prod_type]
  simp [cutWeight,← mul_sum,he]

lemma outside_weight (hb : 0 ≤ b) (c : Cuts t) (h : ¬ insideCuts c) :
    cutWeight b c ≤ rare b t := by
  by_cases hj : 0 < c.1.val ∧ c.1.val < 2*t
  · exact (mul_le_of_le_one_left' ((bufferLaw b t).coe_le_one _)).trans
      (endpoint_weight hb _ (fun hk => h ⟨hj,hk⟩))
  · exact (mul_le_of_le_one_right' ((bufferLaw b t).coe_le_one _)).trans (endpoint_weight hb _ hj)

def cutLoss (b : ℝ) (t : ℕ) := (Fintype.card (Cuts t) : ℝ≥0∞) * rare b t

theorem sum_coupled_cuts (hb : 0 ≤ b) (F G : Cuts t → ℝ≥0∞) (shift : Cuts t → Cuts t)
    (inv : Cuts t → Cuts t) {C d : ℝ≥0∞} (hf : ∀ c, F c ≤ 1)
    (h : ∀ c, insideCuts c → inv (shift c) = c ∧
      cutWeight b c * F c ≤ C * (cutWeight b (shift c) * G (shift c)) + cutWeight b c * d) :
    ∑ c, cutWeight b c * F c ≤ C * (∑ e, cutWeight b e * G e) + d + cutLoss b t := by
  classical
  let g := fun c => C * (cutWeight b c * G c)
  let S := univ.filter (fun c : Cuts t => insideCuts c)
  have hi : Set.InjOn shift (↑S) := by
    intro x hx y hy he
    exact (h x (mem_filter.mp hx).2).1.symm.trans
      ((congrArg inv he).trans (h y (mem_filter.mp hy).2).1)
  have he : (∑ c, if insideCuts c then g (shift c) else 0) ≤
      C * (∑ e, cutWeight b e * G e) := by
    rw [← sum_filter, mul_sum]
    change ∑ c ∈ S, g (shift c) ≤ ∑ c, g c
    rw [← sum_image hi]
    exact sum_le_sum_of_subset (subset_univ _)
  calc
    _ ≤ ∑ c, ((if insideCuts c then g (shift c) else 0) + cutWeight b c*d + rare b t) := by
      apply sum_le_sum
      intro c _
      split
      next hc => exact le_add_right (h c hc).2
      next hc => exact le_add_left ((mul_le_of_le_one_right' (hf c)).trans (outside_weight hb c hc))
    _ ≤ _ := by
      rw [sum_add_distrib, sum_add_distrib, ← sum_mul, cutWeight_sum, one_mul, sum_const,
        card_univ,nsmul_eq_mul]
      exact add_le_add_left (add_le_add_left he _) _

end CutSummation


section RecursiveComparison
variable {M t D B n' : ℕ} {s u : Multiset (Fin (M+1))} {b R : ℝ}

def pairPrice (b : ℝ) (s u : Multiset (Fin (M+1))) :=
  if s = u then price b 4 else price b 7

def liftCharge (s u : Multiset (Fin (M+1))) : ℝ := if s = u then 0 else 2

def heavyLoss (b : ℝ) (t B : ℕ) := 2 * (B : ℝ≥0∞)^2 * rare b t

def returnLoss (b : ℝ) (t : ℕ) := price b 7 * (3 * rare b t)

def stepLoss (b : ℝ) (t B : ℕ) :=
  heavyLoss b t B + returnLoss b t + 2 * rare b t

def depthLoss (b : ℝ) (t B D : ℕ) :=
  8 * rare b t + (D : ℝ≥0∞) * (stepLoss b t B + cutLoss b t)

lemma pairPrice_bounds (hb : 0 ≤ b) (s u : Multiset (Fin (M+1))) :
    price b 4 ≤ pairPrice b s u ∧ pairPrice b s u ≤ price b 7 := by
  unfold pairPrice
  split <;> constructor <;> exact price_mono hb (by norm_num)

lemma heavyBad_bound (hb : 0 ≤ b) (hs : s.card ≤ B) (ht : 32 ≤ t)
    (hg : t ≤ 2*(heavyScore s + 1)) :
    ENNReal.ofReal (heavyBad b s) ≤ (B : ℝ≥0∞)^2 * rare b t := by
  unfold heavyBad rare
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]
  apply mul_le_mul' (by gcongr)
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  rw [← mul_neg]
  apply mul_le_mul_of_nonneg_left _ hb
  have ht' : (32 : ℝ) ≤ t := by exact_mod_cast ht
  have hg' : (t : ℝ) ≤ 2*((heavyScore s : ℝ)+1) := by exact_mod_cast hg
  linarith

lemma heavy_test (hb : 0 ≤ b) (ht : 32 ≤ t) (h : AddRemoveAdj s u)
    (hs : s.card ≤ B) (hu : u.card ≤ B) (hg : t ≤ 2*heavyScore s)
    {w : Multiset (Fin (M+1))} (hw : s ≤ w) {f g : Fin (M+1) → ℝ≥0∞}
    (hf : ∀ x, f x ≤ 1) (hg' : ∀ x, g x ≤ 1)
    (hfg : ∀ x, BagInterior w x → f x ≤ g x) :
    testMass (heavyDraw b s) f ≤ price b 2 * testMass (heavyDraw b u) g + heavyLoss b t B := by
  have hchange := heavyScore_change h
  have hp : 0 < heavyScore s := by omega
  have hh := testMass_interior (heavyDraw_private hb h hp (by omega)) hf hg' _ hfg
  rw [heavyDraw_exact b hp hw,add_zero, ENNReal.ofReal_add
    (by unfold heavyBad; positivity) (by unfold heavyBad; positivity)] at hh
  refine hh.trans (add_le_add_right ?_ _)
  unfold heavyLoss
  rw [two_mul,add_mul]
  exact add_le_add (heavyBad_bound hb hs ht (by omega)) (heavyBad_bound hb hu ht (by omega))

def returnTest (b : ℝ) (s : Multiset (Fin (M+1))) (c : Cuts t) (f : Fin (M+1) → ℝ≥0∞)
    (d : Fin (treeHeight M+1)) :=
  testMass (liftDraw b (cutCore s c) (cutScores s c) d) f

lemma lift_test (hb : 0 ≤ b) {c e : Cuts t} (hs : 6*t ≤ s.card)
    (h : AddRemoveAdj (cutCore s c) (cutCore u e))
    (hl : heavyScore (cutCore u e) < t) (hr : RankAdj (cutScores s c) (cutScores u e))
    {f g : Fin (M+1) → ℝ≥0∞} (hf : ∀ x, f x ≤ 1) (hg : ∀ x, g x ≤ 1)
    (hfg : ∀ x, BagInterior s x → f x ≤ g x)
    (d) (hd : BagInterior (nextRows s c) d) :
    returnTest b s c f d ≤ price b (liftCharge (cutScores s c) (cutScores u e)) *
      returnTest b u e g d + 3 * rare b t := by
  have hp : EpsDeltaClose (liftDraw b (cutCore s c) (cutScores s c) d).toMeasure
      (liftDraw b (cutCore u e) (cutScores u e) d).toMeasure
      (liftCharge (cutScores s c) (cutScores u e)*b) 0 := by
    intro E _
    unfold liftCharge
    split
    next he =>
      rw [he, liftDraw_stable h hl hd]
      simp
    next =>
      rw [ENNReal.ofReal_zero,add_zero]
      exact liftDraw_private hb hr d (by unfold liftLeaf; rw [interior_path_agree h hl hd]) E
  have hh := testMass_interior hp hf hg _ hfg
  rw [ENNReal.ofReal_zero,add_zero] at hh
  refine hh.trans (add_le_add_right ?_ _)
  refine (liftDraw_tail (s := s) (t := t) (j := c.1.val) (k := c.2.val) hb
    (by omega) hd).trans ?_
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  exact mul_le_mul_right (rare_exp hb t) _

def RunComparison (b : ℝ) (t B D : ℕ) (R : ℝ) : Prop :=
  ∀ {M n n' : ℕ} {s u : Multiset (Fin (M+1))}, AddRemoveAdj s u →
    shrink^[D] (M+1) ≤ 8 → s.card ≤ n → u.card ≤ n' → s.card ≤ B → u.card ≤ B →
    (8*D+2)*t ≤ s.card → (8*D+2)*t ≤ u.card →
    ∀ f g : Fin (M+1) → ℝ≥0∞, (∀ x, f x ≤ 1) → (∀ x, g x ≤ 1) →
    (∀ x, BagInterior s x → f x ≤ g x) →
    conditionalRun b t n D R s f ≤
      pairPrice b s u * conditionalRun b t n' D (R+1) u g + depthLoss b t B D

lemma compare_base (hb : 0 ≤ b) (t B : ℕ) (R : ℝ) : RunComparison b t B 0 R := by
  intro M n n' s u h hm _ _ _ _ hs _ f g hf hg hfg
  have hh := testMass_interior ((bagIP_private (show 0 ≤ 2*b by positivity)).2.2.2 s u h)
    hf hg _ hfg
  have ht := (recIP_base_upper t (show M+1 ≤ 8 from hm) hb).2 s (by simpa using hs)
  rw [recIP_base b t s hm, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat] at ht
  rw [ENNReal.ofReal_zero, add_zero] at hh
  simp only [conditionalRun, runIP, lintegral_const, measure_univ, mul_one, depthLoss,
    Nat.cast_zero, zero_mul, add_zero]
  exact hh.trans (add_le_add (mul_le_mul_left ((price_mono hb (by norm_num : (2:ℝ) ≤ 4)).trans
    (pairPrice_bounds hb s u).1) _) (ht.trans (mul_le_mul_right (rare_exp hb t) _)))

end RecursiveComparison


section CoupledStep
variable {M t D B n' : ℕ} {s u : Multiset (Fin (M+1))} {b R : ℝ} {c e : Cuts t}

lemma nextRows_le (s : Multiset (Fin (M+1))) (c : Cuts t) :
    (nextRows s c).card ≤ s.card := by
  rw [nextRows, depthInput_card, cutCore, core_card]
  omega

lemma compare_return (hb : 0 ≤ b) (ih : RunComparison b t B D R)
    (hm : shrink^[D+1] (M+1) ≤ 8) (hs : s.card ≤ n) (hu : u.card ≤ n')
    (hs' : s.card ≤ B) (hu' : u.card ≤ B)
    (hs₀ : (8*(D+1)+2)*t ≤ s.card) (hu₀ : (8*(D+1)+2)*t ≤ u.card)
    (h : AddRemoveAdj (cutCore s c) (cutCore u e))
    (hr : RankAdj (cutScores s c) (cutScores u e))
    (hl : heavyScore (cutCore s c)+1 < t)
    {f g : Fin (M+1) → ℝ≥0∞} (hf : ∀ x, f x ≤ 1) (hg : ∀ x, g x ≤ 1)
    (hfg : ∀ x, BagInterior s x → f x ≤ g x) :
    conditionalRun b t n D R (nextRows s c) (returnTest b s c f) ≤
      pairPrice b (nextRows s c) (nextRows u e) *
        price b (liftCharge (cutScores s c) (cutScores u e)) *
        conditionalRun b t n' D (R+1) (nextRows u e) (returnTest b u e g) +
      (returnLoss b t + depthLoss b t B D) := by
  have hl' := (heavyScore_change (addRemoveAdj_symm h)).trans_lt hl
  obtain ⟨h₁,h₂⟩ := recursive_size s c.1 c.2 hs₀
  obtain ⟨h₃,h₄⟩ := recursive_size u e.1 e.2 hu₀
  have hadj : AddRemoveAdj (nextRows s c) (nextRows u e) :=
    (depth_stability h (by omega) hl' ((show 2*t ≤ 4*t by omega).trans h₁)
      ((show 2*t ≤ 4*t by omega).trans h₃)).1
  have hm' : shrink^[D] (treeHeight M+1) ≤ 8 := by
    rw [Function.iterate_succ_apply, shrink, Nat.add_comm 1] at hm
    exact hm
  let k := price b (liftCharge (cutScores s c) (cutScores u e))
  let v := fun d => min 1 (k*returnTest b u e g d + 3*rare b t)
  have he (d) (hd : BagInterior (nextRows s c) d) : returnTest b s c f d ≤ v d := by
    have := Nat.mul_le_mul_right t (show 6 ≤ 8*(D+1)+2 by omega)
    exact le_min (testMass_bound _ hf) (lift_test hb (by omega) h hl' hr hf hg hfg d hd)
  have hi := ih hadj hm' ((nextRows_le s c).trans hs) ((nextRows_le u e).trans hu)
    ((nextRows_le s c).trans hs') ((nextRows_le u e).trans hu') h₂ h₄
    _ v (fun _ => testMass_bound _ hf) (fun _ => min_le_left _ _) he
  have ha := conditionalRun_affine b t n' D (R+1) (nextRows u e)
    (f := v) (g := returnTest b u e g) (c := k) (d := 3*rare b t) (fun _ => min_le_right _ _)
  refine hi.trans ((add_le_add_left (mul_le_mul_right ha _) _).trans ?_)
  rw [mul_add, ← mul_assoc, ← add_assoc]
  exact add_le_add_left (add_le_add_right (mul_le_mul_left (pairPrice_bounds hb _ _).2 _) _) _

lemma compare_atCut (hb : 0 < b) (ht : 32 ≤ t) (hR : |R| ≤ (t : ℝ)/10)
    (ih : RunComparison b t B D R)
    (hm : shrink^[D+1] (M+1) ≤ 8) (hs : s.card ≤ n) (hu : u.card ≤ n')
    (hs' : s.card ≤ B) (hu' : u.card ≤ B)
    (hs₀ : (8*(D+1)+2)*t ≤ s.card) (hu₀ : (8*(D+1)+2)*t ≤ u.card)
    (h : AddRemoveAdj (cutCore s c) (cutCore u e))
    (hr : RankAdj (cutScores s c) (cutScores u e))
    {f g : Fin (M+1) → ℝ≥0∞} (hf : ∀ x, f x ≤ 1) (hg : ∀ x, g x ≤ 1)
    (hfg : ∀ x, BagInterior s x → f x ≤ g x) :
    atCut b t n D R s f c ≤
      pairPrice b (nextRows s c) (nextRows u e) *
        price b (liftCharge (cutScores s c) (cutScores u e)) *
        atCut b t n' D (R+1) u g e + (depthLoss b t B D + stepLoss b t B) := by
  have hprice := (pairPrice_bounds hb.le (nextRows s c) (nextRows u e)).1
  have hcost : 1 ≤ price b (liftCharge (cutScores s c) (cutScores u e)) :=
    price_one hb.le (by unfold liftCharge; split <;> norm_num)
  have hc := hprice.trans (le_mul_of_one_le_right' hcost)
  have h₁ := core_sub s t c.1 c.2
  have h₂ := core_sub u t e.1 e.2
  refine (mixStop_compare hb ht hR (heavyScore_change h) (heavyScore_change (addRemoveAdj_symm h))
    hc (testMass_bound _ hf) (conditionalRun_bound _ _ _ _ _ _ (fun _ => testMass_bound _ hf))
    (fun hq => heavy_test hb.le ht h ((Multiset.card_le_card h₁).trans hs')
      ((Multiset.card_le_card h₂).trans hu') hq h₁ hf hg hfg)
    (fun hl => compare_return hb.le ih hm hs hu hs' hu' hs₀ hu₀ h hr hl hf hg hfg)).trans_eq ?_
  unfold stepLoss atCut
  unfold returnTest
  ring

lemma cut_price (hb : 0 ≤ b) (h : AddRemoveAdj s u) (hs : 6*t ≤ s.card)
    (hu : 6*t ≤ u.card) (hc : insideCuts c) :
    let e := shiftCuts s u c
    shiftCuts u s e = c ∧ AddRemoveAdj (cutCore s c) (cutCore u e) ∧
    RankAdj (cutScores s c) (cutScores u e) ∧
    cutWeight b c * (pairPrice b (nextRows s c) (nextRows u e) *
      price b (liftCharge (cutScores s c) (cutScores u e))) ≤ pairPrice b s u * cutWeight b e := by
  by_cases he : s = u
  · subst u
    dsimp only
    rw [shiftCuts_self,shiftCuts_self]
    refine ⟨rfl,.inl rfl,.inl rfl,?_⟩
    simp [pairPrice,liftCharge,price,mul_comm]
  obtain ⟨hi,hj⟩ := joint_buffer_sync hb h hs hu hc
  refine ⟨hi,?_⟩
  rw [show pairPrice b s u = price b 7 by simp [pairPrice,he]]
  rcases hj with ⟨he',hs',ha⟩ | ⟨hw,hr,ha⟩
  · refine ⟨ha,.inl hs',?_⟩
    rw [hs',liftCharge,ite_eq_left rfl,show price b 0 = 1 by simp [price],mul_one,he',mul_comm]
    exact mul_le_mul_left (pairPrice_bounds hb _ _).2 _
  · refine ⟨.inl ha,hr,?_⟩
    have hn : nextRows s c = nextRows u (shiftCuts s u c) := congrArg (depthInput t) ha
    rw [hn,pairPrice,ite_eq_left rfl]
    have hq : price b (liftCharge (cutScores s c) (cutScores u (shiftCuts s u c))) ≤ price b 2 :=
      price_mono hb (by unfold liftCharge; split <;> norm_num)
    have hw' : cutWeight b c ≤ price b 1 * cutWeight b (shiftCuts s u c) := by
      simpa only [price,one_mul] using hw
    refine (mul_le_mul' hw' (mul_le_mul_right hq _)).trans_eq ?_
    rw [mul_right_comm, price_mul, price_mul]
    norm_num

end CoupledStep


section GlobalComparison
variable {M t D B n' : ℕ} {s u : Multiset (Fin (M+1))} {b R : ℝ}

theorem conditionalRun_compare (hb : 0 < b) (ht : 32 ≤ t) (hR : |R| ≤ (t : ℝ)/10)
    (B D : ℕ) : RunComparison b t B D R := by
  induction D with
  | zero => exact compare_base hb.le t B R
  | succ D ih =>
    intro M n n' s u h hm hs hu hs' hu' hs₀ hu₀ f g hf hg hfg
    rw [conditionalRun_succ _ _ _ _ _ _ hs,conditionalRun_succ _ _ _ _ _ _ hu]
    refine (sum_coupled_cuts hb.le _ (atCut b t n' D (R+1) u g) (shiftCuts s u) (shiftCuts u s)
      (C := pairPrice b s u) (d := depthLoss b t B D + stepLoss b t B) ?_ ?_).trans_eq ?_
    · intro c
      exact mixStop_bound _ _ _ _ (testMass_bound _ hf)
        (conditionalRun_bound _ _ _ _ _ _ (fun _ => testMass_bound _ hf))
    · intro c hc
      have := Nat.mul_le_mul_right t (show 6 ≤ 8*(D+1)+2 by omega)
      obtain ⟨hi,ha,hr,hp⟩ := cut_price hb.le h (by omega) (by omega) hc
      refine ⟨hi, (mul_le_mul_right
        (compare_atCut hb ht hR ih hm hs hu hs' hu' hs₀ hu₀ ha hr hf hg hfg) _).trans ?_⟩
      rw [mul_add, ← mul_assoc, ← mul_assoc (pairPrice b s u)]
      exact add_le_add_left (mul_le_mul_left hp _) _
    · unfold depthLoss
      push_cast
      ring

lemma outside_threshold (hb : 0 < b) (t : ℕ) :
    noiseLaw b {R | ¬ |R| ≤ (t : ℝ)/10} ≤ 2*rare b t := by
  rw [two_mul]
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans
    (add_le_add (rare_lower hb t) (rare_upper hb t)))
  intro z hz
  change ¬ |z| ≤ _ at hz
  rw [abs_le] at hz
  exact or_iff_not_imp_left.mpr fun h => lt_of_not_ge fun h' => hz ⟨(lt_of_not_ge h).le,h'⟩

lemma threshold_integral (hb : 0 < b) {F G : ℝ → ℝ≥0∞}
    (hG : Measurable G) (hf : ∀ R, F R ≤ 1) {d : ℝ≥0∞}
    (h : ∀ R, |R| ≤ (t : ℝ)/10 → F R ≤ price b 7 * G (R+1) + d) :
    (∫⁻ R, F R ∂noiseLaw b) ≤ price b 8 * (∫⁻ R, G R ∂noiseLaw b) + d + 2*rare b t := by
  classical
  let S := {R : ℝ | ¬ |R| ≤ (t : ℝ)/10}
  have hm : MeasurableSet S := (measurableSet_le (show Measurable (fun x : ℝ => |x|) by fun_prop) measurable_const).compl
  have hg : Measurable (fun R => G (R+1)) := hG.comp (measurable_id.add measurable_const)
  have he := noiseLaw_shift hb 1 G hG
  rw [abs_one,mul_one] at he
  calc
    _ ≤ ∫⁻ R, (price b 7 * G (R+1) + d + S.indicator (fun _ => 1) R) ∂noiseLaw b := by
      apply lintegral_mono
      intro R
      by_cases hr : R ∈ S
      · simp only [Set.indicator_of_mem hr]
        exact le_add_left (hf R)
      · exact le_add_right (h R (not_not.mp hr))
    _ ≤ _ := by
      rw [lintegral_add_right _ (measurable_const.indicator hm),lintegral_indicator hm,
        setLIntegral_one,lintegral_add_right _ measurable_const,lintegral_const_mul _ hg,
        lintegral_const,measure_univ,mul_one]
      refine add_le_add (add_le_add_left ?_ _) (outside_threshold hb t)
      refine (mul_le_mul_right he _).trans_eq ?_
      rw [← mul_assoc, show ENNReal.ofReal (Real.exp b) = price b 1 by simp [price],
        price_mul, show (7:ℝ)+1 = 8 by norm_num]

def totalLoss (b : ℝ) (t B D : ℕ) := depthLoss b t B D + 2 * rare b t

theorem recIP_compare (hb : 0 < b) (ht : 32 ≤ t) (h : AddRemoveAdj s u)
    (hs : s.card ≤ B) (hu : u.card ≤ B)
    (hs₀ : (8*depth (M+1)+2)*t ≤ s.card) (hu₀ : (8*depth (M+1)+2)*t ≤ u.card)
    (E : Set (Fin (M+1))) :
    (recIP b t s).toMeasure E ≤ price b 8 * (recIP b t u).toMeasure E +
      totalLoss b t B (depth (M+1)) := by
  rw [recIP_integral,recIP_integral,totalLoss,← add_assoc]
  have hf (x : Fin (M+1)) : E.indicator (fun _ => (1 : ℝ≥0∞)) x ≤ 1 := by
    classical
    by_cases h : x ∈ E <;> simp [h]
  refine threshold_integral hb (conditionalRun_measurable _ _ _ _ _ _)
    (fun R => conditionalRun_bound _ _ _ _ R _ hf) ?_
  intro R hR
  have hh := conditionalRun_compare hb ht hR B (depth (M+1)) h (depth_bound _).1
    le_rfl le_rfl hs hu hs₀ hu₀ _ _ hf hf (fun _ _ => le_rfl)
  exact hh.trans (add_le_add_left (mul_le_mul_left (pairPrice_bounds hb.le s u).2 _) _)

end GlobalComparison


section BandPrivacy

def privacyLoss (b : ℝ) (t B D : ℕ) :=
  (10 + (D : ℝ) * (2*(B : ℝ)^2 + Real.exp (7*b)*3 + 2 + (2*(t : ℝ)+1)^2)) *
    Real.exp (-(b*((t : ℝ)/10)))

lemma totalLoss_eq (b : ℝ) (t B D : ℕ) :
    totalLoss b t B D = ENNReal.ofReal (privacyLoss b t B D) := by
  unfold totalLoss depthLoss stepLoss heavyLoss returnLoss cutLoss price rare privacyLoss Cuts
  rw [Fintype.card_prod, Fintype.card_fin]
  repeat first
    | rw [ENNReal.ofReal_mul (by positivity)]
    | rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    | rw [ENNReal.ofReal_pow (by positivity)]
    | rw [ENNReal.ofReal_natCast]
    | rw [ENNReal.ofReal_ofNat]
    | rw [ENNReal.ofReal_one]
  push_cast
  ring

theorem recIP_band_private {M r t : ℕ} {b : ℝ} (hb : 0 < b) (ht : 32 ≤ t)
    (hr : (8*depth (M+1)+2)*t ≤ r) :
    ProbApproxDP (fun s : Multiset (Fin (M+1)) => (recIP b t s).toMeasure)
      (bandAdj r) (8*b) (privacyLoss b t (r+4) (depth (M+1))) := by
  refine ⟨fun _ => by infer_instance, by positivity, by unfold privacyLoss; positivity, ?_⟩
  rintro s u ⟨h,hs,hu⟩ E _
  rw [← totalLoss_eq]
  exact recIP_compare hb ht h hs.2 hu.2 (hr.trans hs.1) (hr.trans hu.1) E

end BandPrivacy


section CalibratePrivacy
variable {M : ℕ}

lemma scale_room (M : ℕ) (he : 0 < ε) (he' : ε ≤ 1) (hd : 0 < δ)
    (hb : 0 < β) (hb' : β ≤ 1) :
    let A := confidenceScale M ε δ β
    10^6 ≤ A ∧ 10^6*((depth M : ℝ)+1) ≤ A*ε ∧
      10^6*((depth M : ℝ)+1) ≤ A*δ := by
  intro A
  have ha : 0 < A := by unfold A confidenceScale; positivity
  have hm := lt_min hd he
  have h₀ : 10^6*((depth M : ℝ)+1) ≤ A*min δ ε := by
    calc
      _ = A * (β*min δ ε) := by
        unfold A confidenceScale
        rw [div_mul_cancel₀ _ (by positivity)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hm.le hb') ha.le
  have h₁ := h₀.trans (mul_le_mul_of_nonneg_left (min_le_right δ ε) ha.le)
  exact ⟨by linarith [mul_le_of_le_one_right ha.le he',Nat.cast_nonneg (α := ℝ) (depth M)],
    h₁,h₀.trans (mul_le_mul_of_nonneg_left (min_le_left δ ε) ha.le)⟩

lemma calibration_sizes {A : ℝ} {D t : ℕ} (he : 0 < ε) (he' : ε ≤ 1)
    (ha : 10^6 ≤ A) (hD : 10^6*((D : ℝ)+1) ≤ A*ε)
    (ht : t = ⌈64 * Real.log A / (ε/40)⌉₊) :
    32 ≤ t ∧ ((8*(D : ℝ)+2)*t + 4 ≤ A^2) ∧
    Real.exp (-((ε/40)*((t : ℝ)/10))) ≤ (A^6)⁻¹ := by
  have ha' : 0 < A := by linarith
  have hl : 1 ≤ Real.log A := (Real.le_log_iff_exp_le ha').mpr
    (by linarith [Real.exp_one_lt_three])
  have hlo : 64 * Real.log A ≤ (t : ℝ)*(ε/40) :=
    (div_le_iff₀ (by positivity)).mp (by rw [ht]; exact Nat.le_ceil _)
  have hhi : (t : ℝ) < 64 * Real.log A / (ε/40) + 1 := by
    rw [ht]
    exact Nat.ceil_lt_add_one (div_nonneg (by linarith) (by positivity))
  have htε : (t : ℝ)*ε ≤ 2600*A := by
    have := (lt_div_iff₀ (show 0 < ε/40 by positivity)).mp
      (show (t : ℝ)-1 < 64 * Real.log A / (ε/40) by linarith)
    linarith [Real.log_le_sub_one_of_pos ha']
  refine ⟨?_,?_,?_⟩
  · have hh : (32 : ℝ) ≤ t := by
      nlinarith [mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) t) he']
    exact_mod_cast hh
  · have h₁ := mul_le_mul_of_nonneg_right hD (Nat.cast_nonneg (α := ℝ) t)
    have h₂ := mul_le_mul_of_nonneg_left htε ha'.le
    nlinarith [Nat.cast_nonneg (α := ℝ) t]
  · rw [← Real.exp_log (pow_pos ha' 6), ← Real.exp_neg, Real.log_pow]
    apply Real.exp_le_exp.mpr
    push_cast
    linarith

lemma loss_polynomial {A : ℝ} {D t r : ℕ} (he : ε ≤ 1) (ha : 10^6 ≤ A)
    (hD : 10^6*((D : ℝ)+1) ≤ A*δ)
    (hr : (r : ℝ)+4 ≤ A^2) (ht : 2*(t : ℝ)+1 ≤ A^2)
    (hq : Real.exp (-((ε/40)*((t : ℝ)/10))) ≤ (A^6)⁻¹) :
    privacyLoss (ε/40) t (r+4) D ≤ δ/1000 := by
  have ha' : 1 ≤ A := by linarith
  have hp : 0 < A := by linarith
  have h₄ := one_le_pow₀ ha' (n := 4)
  have h₁ : ((r : ℝ)+4)^2 ≤ A^4 := by
    rw [show A^4 = (A^2)^2 by ring]
    gcongr
  have h₂ : (2*(t : ℝ)+1)^2 ≤ A^4 := by
    rw [show A^4 = (A^2)^2 by ring]
    gcongr
  have h₃ : Real.exp (7*(ε/40)) ≤ 3 :=
    (Real.exp_le_exp.mpr (by linarith : 7*(ε/40) ≤ 1)).trans Real.exp_one_lt_three.le
  have hd : 0 ≤ δ := nonneg_of_mul_nonneg_right
    ((by positivity : 0 ≤ 10^6*((D : ℝ)+1)).trans hD) hp
  unfold privacyLoss
  push_cast
  refine le_trans (b := (24*((D : ℝ)+1)*A^4)*(A^6)⁻¹)
    (mul_le_mul ?_ hq (by positivity) (by positivity)) ?_
  · have hx : 2*((r : ℝ)+4)^2 + Real.exp (7*(ε/40))*3 + 2 + (2*(t : ℝ)+1)^2 ≤
        14*A^4 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) D)]
  · rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), show A^6 = A^2*A^4 by ring,
      ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hx : A*δ ≤ A^2*δ := mul_le_mul_of_nonneg_right (by nlinarith) hd
    linarith [Nat.cast_nonneg (α := ℝ) D]

theorem scheduled_privacy_loss (M : ℕ) (he : 0 < ε) (he' : ε ≤ 1)
    (hd : 0 < δ) (hb : 0 < β) (hb' : β ≤ 1) :
    32 ≤ blockSize M ε δ β ∧
    privacyLoss (ε/40) (blockSize M ε δ β) (scheduledRows M ε δ β + 4) (depth M) ≤ δ/1000 := by
  obtain ⟨ha,h₁,h₂⟩ := scale_room M he he' hd hb hb'
  obtain ⟨ht,hr,hq⟩ := calibration_sizes (t := blockSize M ε δ β) he he' ha h₁ rfl
  refine ⟨ht,loss_polynomial he' ha h₂ ?_ ?_ hq⟩
  · unfold scheduledRows
    push_cast
    exact hr
  · nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (depth M))
      (Nat.cast_nonneg (α := ℝ) (blockSize M ε δ β))]

end CalibratePrivacy


section SharpIP
variable {M : ℕ}

lemma relax_privacy {X Y : Type} [MeasurableSpace Y] {A : X → Measure Y} {adj : X → X → Prop}
    {e d : ℝ} (h : ProbApproxDP A adj e d) (he : e ≤ ε) (hd : d ≤ δ) :
    ProbApproxDP A adj ε δ :=
  ⟨h.1,h.2.1.trans he,h.2.2.1.trans hd,h.2.2.2.mono he hd⟩

lemma slack_four {e d : ℝ} (he : e ≤ 1) (hd : 0 ≤ d) : twiceSlack e d ≤ 4*d := by
  have hh := (Real.exp_le_exp.mpr he).trans Real.exp_one_lt_three.le
  unfold twiceSlack
  nlinarith [mul_le_mul_of_nonneg_right hh hd]

theorem recIP_scheduled_private (M : ℕ) (he : 0 < ε) (he' : ε ≤ 1)
    (hd : 0 < δ) (hb : 0 < β) (hb' : β ≤ 1) :
    ProbApproxDP (fun s : Multiset (Fin (M+1)) =>
      (recIP (ε/40) (blockSize (M+1) ε δ β) s).toMeasure)
      (bandAdj (scheduledRows (M+1) ε δ β)) (ε/5) (δ/1000) := by
  obtain ⟨ht,hδ⟩ := scheduled_privacy_loss (M+1) he he' hd hb hb'
  exact relax_privacy (recIP_band_private (by positivity : 0 < ε/40) ht le_rfl)
    (by linarith) hδ

theorem recIP_padded_upper (M : ℕ) (he : 0 < ε) (he' : ε ≤ 1)
    (hd : 0 < δ) (hb : 0 < β) (hb' : β ≤ 1) :
    let r := scheduledRows (M+1) ε δ β
    let A := recIP (M := M) (ε/40) (blockSize (M+1) ε δ β)
    ProbApproxDP (fun s => (A (padRanks r (Fin.last M) s)).toMeasure) AddRemoveAdj ε δ ∧
    ∀ s : Multiset (Fin (M+1)), s.card = r → (A (padRanks r (Fin.last M) s)).toMeasure {z | ¬ BagInterior s z} ≤
      ENNReal.ofReal β := by
  intro r A
  have hp := all_sizes_private (Fin.last M) (recIP_scheduled_private M he he' hd hb hb')
  refine ⟨relax_privacy hp (by linarith)
    ((slack_four (by linarith) (by positivity)).trans (by linarith)), ?_⟩
  intro s hs
  rw [padRanks_exact _ Fin.le_last s hs]
  exact recIP_scheduled_accuracy he he' hd hb hb' s hs.ge

theorem recIP_private_upper (M : ℕ) (he : 0 < ε) (he' : ε ≤ 1)
    (hd : 0 < δ) (hb : 0 < β) (hb' : β ≤ 1) :
    let n := scheduledRows (M+1) ε δ β
    let A := fun x : Fin n → Fin (M+1) =>
      (recIP (ε/40) (blockSize (M+1) ε δ β) (rows x)).toMeasure
    ProbApproxDP A SubstAdj ε δ ∧ IPAcc A β := by
  obtain ⟨hp,ha⟩ := band_to_replacement (A := recIP (ε/40) (blockSize (M+1) ε δ β))
    (recIP_scheduled_private M he he' hd hb hb') hb.le
    (fun s hs => recIP_scheduled_accuracy he he' hd hb hb' s hs.ge)
  exact ⟨relax_privacy hp (by linarith)
    ((slack_four (by linarith) (by positivity)).trans (by linarith)),ha⟩

lemma scheduled_min (M : ℕ) (he : 0 < ε) (he' : ε ≤ 1) (hd : 0 < δ)
    (hb : 0 < β) (hb' : β ≤ 1) :
    64 ≤ scheduledRows M ε δ β ∧
    2 * blockSize M ε δ β ≤ scheduledRows M ε δ β := by
  have ht := (scheduled_privacy_loss M he he' hd hb hb').1
  have h : 2 * blockSize M ε δ β ≤ scheduledRows M ε δ β :=
    Nat.mul_le_mul_right _ (by omega)
  exact ⟨by omega,h⟩

theorem recIP_private_witness :
    ∃ M n : ℕ, depth (M+1) = 3 ∧ 64 ≤ n ∧ 100*n < Nat.clog 2 (M+1) ∧
      ∃ t : ℕ, let A := fun x : Fin n → Fin (M+1) => (recIP (1/40) t (rows x)).toMeasure
               ProbApproxDP A HammingAdj 1 (squareSlack n) ∧ IPAcc A (1/4) ∧
               ∀ q : Measure (Fin (M+1)), IsProbabilityMeasure q →
                 ¬ IPAcc (fun _ : Fin n → Fin (M+1) => q) (1/4) := by
  obtain ⟨M,hd,hlog,hs,_,_⟩ := recIP_accuracy_witness
  let δ₀ := squareSlack 10000000
  let r := scheduledRows (M+1) 1 δ₀ (1/4)
  have hp : 0 < δ₀ := by unfold δ₀ squareSlack; positivity
  have hr : 64 ≤ r := (scheduled_min (M+1) (by norm_num) le_rfl hp (by norm_num) (by norm_num)).1
  have hu : r ≤ 10000000 := hs
  have hc : δ₀ ≤ squareSlack r := by
    have hr' : 0 < r := by omega
    unfold δ₀ squareSlack
    gcongr
  obtain ⟨hpriv,hacc⟩ := recIP_private_upper M (by norm_num) le_rfl hp
    (by norm_num : (0 : ℝ) < 1/4) (by norm_num)
  refine ⟨M,r,hd,hr,by omega,blockSize (M+1) 1 δ₀ (1/4),
    relax_privacy hpriv le_rfl hc,hacc,?_⟩
  intro q hq hacc'
  have hq' : ProbApproxDP (fun _ : Fin r → Fin (M+1) => q) HammingAdj 0 0 :=
    ⟨fun _ => hq, le_rfl, le_rfl, fun _ _ _ _ _ => by simp⟩
  have h := ip_packing hq' hacc'
  have hM : 1 ≤ M := by
    by_contra! hM
    rw [show M = 0 by omega] at hlog
    contradiction
  norm_num at h
  linarith [show (1 : ℝ) ≤ M by exact_mod_cast hM]

end SharpIP


section LearnerCalibration
variable {M r : ℕ}

lemma schedule_exponential (M : ℕ) (he : 0 < ε) (he' : ε ≤ 1) (hd : 0 < δ)
    (hb : 0 < β) (hb' : β ≤ 1) :
    let b := ε/40
    let t := blockSize M ε δ β
    64 ≤ b*t ∧ 2*Real.exp (-(b*((t : ℝ)/10))) ≤ β ∧
      2*Real.exp (-(b*((t : ℝ)/10))) ≤ δ/2 := by
  intro b t
  let A := confidenceScale M ε δ β
  obtain ⟨ha,hε,hδ⟩ := scale_room M he he' hd hb hb'
  have ha' : 0 < A := by unfold A; linarith
  have hl : 1 ≤ Real.log A := (Real.le_log_iff_exp_le ha').mpr
    (by unfold A; linarith [Real.exp_one_lt_three])
  have hbt : 64 * Real.log A ≤ (t : ℝ)*b :=
    (div_le_iff₀ (by unfold b; positivity)).mp (Nat.le_ceil _)
  have he₁ : Real.exp (-(b*((t : ℝ)/10))) ≤ A⁻¹ := by
    rw [← Real.exp_log ha', ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    linarith
  have hm := lt_min hd he
  have hβ : 10^6 * ((depth M : ℝ)+1) ≤ A*β := by
    have hu := (min_le_right δ ε).trans he'
    calc
      _ = A * (β*min δ ε) := by
        unfold A confidenceScale
        rw [div_mul_cancel₀ _ (by positivity)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hb.le hu) ha'.le
  have hx := mul_le_mul_of_nonneg_left he₁ (by norm_num : (0 : ℝ) ≤ 2)
  change 10^6*((depth M : ℝ)+1) ≤ A*δ at hδ
  refine ⟨by linarith, hx.trans ((mul_inv_le_iff₀ ha').mpr ?_),
    hx.trans ((mul_inv_le_iff₀ ha').mpr ?_)⟩ <;>
    linarith [Nat.cast_nonneg (α := ℝ) (depth M)]

lemma sample_decay {r n : ℕ} (hn : 64*(r : ℝ) ≤ n*α) :
    2*(r : ℝ) - n*(1-Real.exp (-1))*(α/8) ≤ -(r : ℝ) ∧
    (r : ℝ) - n*(1-Real.exp (-1))*α ≤ -(r : ℝ) := by
  have he : Real.exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) Real.exp_one_gt_two.le
  have hpos : 0 ≤ (n : ℝ)*α := (by positivity : 0 ≤ 64*(r : ℝ)).trans hn
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right he hpos, Nat.cast_nonneg (α := ℝ) r]

lemma validation_budget {J m : ℕ} {b : ℝ} (hb : 0 < β)
    (hm : J + Real.log (1/β) ≤ (m : ℝ)*b*α/4) :
    (2 : ℝ)^J * Real.exp (-(m*b*α/4)) ≤ β := by
  have hJ : (2 : ℝ)^J ≤ Real.exp J := by
    simpa [← Real.exp_natCast_mul] using
      pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le J
  refine (mul_le_mul_of_nonneg_right hJ (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add,← Real.le_log_iff_exp_le hb]
  rw [one_div,Real.log_inv] at hm
  linarith

end LearnerCalibration


section SharpLearning

theorem recIP_threshold_upper (N : ℕ) (he : 0 < ε) (he' : ε ≤ 1) (hd : 0 < δ)
    (hb : 0 < β) (hb' : β ≤ 1) (ha : 0 ≤ α)
    (hn : 64*(scheduledRows (N+1) ε δ β : ℝ) ≤ n*α) :
    ∃ A : Learner n N, ProbApproxDP (fun s => (A s).toMeasure) HammingAdj ε δ ∧
      PAC threshold A α (2*β) := by
  let t := blockSize (N+1) ε δ β
  let r := (4*depth (N+1)+1)*t
  have hr : r+r = scheduledRows (N+1) ε δ β := by unfold r t scheduledRows; ring
  let A := recIP (M := N) (ε/40) t
  refine ⟨fromIP r A, ?_, ?_⟩
  · have hp := recIP_scheduled_private N he he' hd hb hb'
    rw [← hr] at hp
    have h₁ := slack_four (show ε/5 ≤ 1 by linarith) (show 0 ≤ δ/1000 by positivity)
    have h₂ := slack_four (show ε/5+ε/5 ≤ 1 by linarith)
      (show 0 ≤ twiceSlack (ε/5) (δ/1000) by unfold twiceSlack; positivity)
    exact relax_privacy (fromIP_private (n := n) (A := A) hp) (by linarith) (by linarith)
  · refine pac_mono (recIP_threshold_pac he he' hd hb hb' ha hr.ge) le_rfl ?_
    have he₁ := (schedule_exponential (N+1) he he' hd hb hb').2.1
    have ht := (scheduled_min (N+1) he he' hd hb hb').2
    have h₀ : (ε/40)*((t : ℝ)/10) ≤ scheduledRows (N+1) ε δ β := by
      have hh : 2*(t : ℝ) ≤ scheduledRows (N+1) ε δ β := by exact_mod_cast ht
      nlinarith [mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) t) he']
    have h₁ : (r : ℝ) ≤ scheduledRows (N+1) ε δ β := Nat.cast_le.mpr (by omega)
    have h₂ := (sample_decay hn).2
    have hu := Real.exp_le_exp.mpr (show (r : ℝ) - n*(1-Real.exp (-1))*α ≤
      -(ε/40*((t : ℝ)/10)) by linarith)
    unfold t at hu
    linarith

theorem recIP_vc_upper {X H : Type} [Fintype X] [DecidableEq X] [Fintype H]
    [MeasurableSpace H] [DiscreteMeasurableSpace H] {f : H → X → Bool} {J m L : ℕ}
    (hv : VCOne f) (hl : LdimLE f L) (hu : 2^(L+1) ≤ N+1) (base : H)
    (he : 0 < ε) (he' : ε ≤ 1) (hd : 0 < δ) (hb : 0 < β) (hb' : β ≤ 1)
    (ha : 0 ≤ α) (hj : 1 / ((J : ℝ)+1) ≤ α/8)
    (hn : 2 * scheduledRows (N+1) ε δ β ≤ n)
    (hn' : 64*(scheduledRows (N+1) ε δ β : ℝ) ≤ n*α)
    (hm : J + Real.log (1/β) ≤ (m : ℝ)*(ε/40)*α/4) :
    ∃ A : (Fin (n+m) → X × Bool) → PMF H,
      ProbApproxDP (fun s => (A s).toMeasure) HammingAdj ε δ ∧ PAC f A α (4*β) := by
  let r := scheduledRows (N+1) ε δ β
  let b := ε/40
  let t := blockSize (N+1) ε δ β
  let τ := (r : ℝ)/2
  obtain ⟨h₁,h₂⟩ := scheduled_min (N+1) he he' hd hb hb'
  have hr : 64 ≤ r := h₁
  have ht : 2*(t : ℝ) ≤ r := by exact_mod_cast h₂
  have hr' : (64 : ℝ) ≤ r := by exact_mod_cast hr
  have hsmall : b*((t : ℝ)/10) ≤ r := by
    unfold b
    nlinarith [mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) t) he']
  have hb₀ : 0 < b := by unfold b; positivity
  obtain ⟨_,hacc,hpriv⟩ := schedule_exponential (N+1) he he' hd hb hb'
  have hu₁ : 2*Real.exp (b*(2-τ)) ≤ δ/2 := by
    refine le_trans ?_ hpriv
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    change b*(2-τ) ≤ -(b*((t : ℝ)/10))
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (by unfold τ; linarith) hb₀.le
  have hu₂ : 2*Real.exp (b*(τ-r)) ≤ β := by
    refine le_trans ?_ hacc
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    change b*(τ-r) ≤ -(b*((t : ℝ)/10))
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (by unfold τ; linarith) hb₀.le
  obtain ⟨B,hpac,hp⟩ := recIP_vc_pac (m := m) hv hl hu base τ he he' hd hb hb'
    (show 0 < r by omega) hn le_rfl ha hj
  refine ⟨_, ?_, pac_mono hpac le_rfl ?_⟩
  · have hpriv' := hp _ _ _ (recIP_scheduled_private N he he' hd hb hb')
    have h₃ := slack_four (show ε/5 ≤ 1 by linarith) (show 0 ≤ δ/1000 by positivity)
    unfold b at hu₁
    exact relax_privacy hpriv' (by linarith) (by linarith)
  · have hsample : Real.exp ((2*r : ℕ) - n*(1-Real.exp (-1))*(α/8)) ≤ β := by
      have h₃ := (sample_decay hn').1
      change 2*(r : ℝ) - n*(1-Real.exp (-1))*(α/8) ≤ -(r : ℝ) at h₃
      have h₄ : Real.exp (-((ε/40)*((t : ℝ)/10))) ≤ β := by
        unfold t
        linarith [Real.exp_pos (-((ε/40)*((blockSize (N+1) ε δ β : ℝ)/10)))]
      refine le_trans (Real.exp_le_exp.mpr ?_) h₄
      push_cast
      exact h₃.trans (neg_le_neg hsmall)
    have hm' := validation_budget hb hm
    unfold b at hu₂
    linarith

end SharpLearning


section MatchingRates
variable {c γ : ℝ} {M k : ℕ}

def sampleRate (k : ℕ) := (k : ℝ) * Real.log k
def powerSlack (c γ : ℝ) (n : ℕ) := c / (n : ℝ)^(1+γ)
def schedulePower (γ : ℝ) := ⌈3*(1+γ)+1⌉₊
def rateSlack (ε γ : ℝ) (M : ℕ) := ε / ((logStar M : ℝ)+1)^schedulePower γ

def upperConstant (ε γ : ℝ) :=
  8192 * (64 * (Real.log (10^6 / ((1/16)*ε)) + 2*((schedulePower γ : ℝ)+1)) / (ε/40) + 1)

def lowerConstant (γ : ℝ) := min γ 1 / (64 * Real.log 81)

def rateStart (ε c γ : ℝ) :=
  max 1024 ⌈max (upperConstant ε γ) (max (1/c) (Real.exp (4*Real.log 81/min γ 1)))⌉₊

lemma constant_positive (he : 0 < ε) (he' : ε ≤ 1) (hg : 0 < γ) :
    0 < lowerConstant γ ∧ 0 < upperConstant ε γ := by
  have h₁ := Real.log_pos (by norm_num : (1:ℝ) < 81)
  have h₂ : 0 < Real.log (10^6 / ((1/16)*ε)) := by
    apply Real.log_pos
    rw [lt_div_iff₀ (by positivity)]
    linarith
  unfold lowerConstant upperConstant
  constructor <;> positivity

lemma rateStart_spec (hk : rateStart ε c γ ≤ k) :
    1024 ≤ k ∧ upperConstant ε γ ≤ k ∧ 1/c ≤ k ∧
      Real.exp (4*Real.log 81/min γ 1) ≤ k := by
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hk
  have hh := (Nat.le_ceil _).trans (Nat.cast_le (α := ℝ) |>.mpr h₂)
  exact ⟨h₁,by simpa only [max_le_iff] using hh⟩

lemma lower_rate (hg : 0 < γ) (hk : rateStart ε c γ ≤ k) {a : ℝ}
    (ha : 1 < a) (ha' : a ≤ 81)
    (hn : (k/16+1) * ⌊Real.log (k/16 : ℕ) * min γ 1 / Real.log a⌋₊ < n) :
    lowerConstant γ * sampleRate k < n := by
  let m := k/16
  obtain ⟨hk₀,_,_,hx⟩ := rateStart_spec hk
  have h₀ : (1024 : ℝ) ≤ k := by exact_mod_cast hk₀
  have hkp : (0 : ℝ) < k := by linarith
  have hm : (k : ℝ) ≤ 32*m := by exact_mod_cast (show k ≤ 32*m by unfold m; omega)
  have hm' : (k : ℝ) ≤ 16*((m : ℝ)+1) := by
    exact_mod_cast (show k ≤ 16*(m+1) by unfold m; omega)
  have hmp : (0 : ℝ) < m := by linarith
  have hmg : (k : ℝ) ≤ (m : ℝ)^2 := by nlinarith
  have hl := Real.log_le_log hkp hmg
  rw [Real.log_pow] at hl
  push_cast at hl
  have hγ : 0 < min γ 1 := by positivity
  have h81 := Real.log_pos (by norm_num : (1 : ℝ) < 81)
  have hla := Real.log_pos ha
  have hlog := Real.log_le_log (by linarith : 0 < a) ha'
  have ht := (div_le_iff₀ hγ).mp ((Real.le_log_iff_exp_le hkp).mpr hx)
  let u := ⌊Real.log m * min γ 1 / Real.log a⌋₊
  have hf : Real.log m * min γ 1 < ((u : ℝ)+1)*Real.log a :=
    (div_lt_iff₀ hla).mp (Nat.lt_floor_add_one _)
  have hu : Real.log k * min γ 1 ≤ 4*(u : ℝ)*Real.log 81 := by
    nlinarith [mul_le_mul_of_nonneg_right hl hγ.le,
      mul_le_mul_of_nonneg_left hlog (show 0 ≤ (u : ℝ)+1 by positivity)]
  have he : ((m : ℝ)+1)*u < n := by exact_mod_cast hn
  refine lt_of_le_of_lt ?_ he
  unfold lowerConstant sampleRate
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hu hkp.le,
    mul_le_mul_of_nonneg_right hm' (show 0 ≤ (u : ℝ)*Real.log 81 by positivity)]

lemma upper_rate (he : 0 < ε) (he' : ε ≤ 1) (hk : 1024 ≤ k)
    (hM : logStar M + 1 ≤ 2*k) (γ : ℝ) :
    512 * (scheduledRows M ε (rateSlack ε γ M) (1/16) : ℝ) ≤
      upperConstant ε γ * sampleRate k := by
  let z := (logStar M : ℝ)+1
  let a := Real.log (10^6 / ((1/16)*ε))
  let p := schedulePower γ
  have hz : 0 < z := by unfold z; positivity
  have hz' : z ≤ 2*(k : ℝ) := by unfold z; exact_mod_cast hM
  have hk' : (1024 : ℝ) ≤ k := by exact_mod_cast hk
  have hl : 1 ≤ Real.log k := (Real.le_log_iff_exp_le (by linarith)).mpr
    (by linarith [Real.exp_one_lt_three])
  have ha : 0 ≤ a := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hx : Real.log z ≤ 2*Real.log k := by
    have hh := Real.log_le_log hz (show z ≤ (k : ℝ)^2 by nlinarith)
    simpa [Real.log_pow] using hh
  have hs := schedule_bound M p he he' (by norm_num : (0 : ℝ) < 1/16) (by norm_num)
  have hz₀ : 0 ≤ Real.log z := Real.log_nonneg (by unfold z; simp)
  have hh : (scheduledRows M ε (rateSlack ε γ M) (1/16) : ℝ) ≤
      8*z*(64*(a+((p : ℝ)+1)*Real.log z)/(ε/40)+1) := by
    simpa only [Nat.cast_add,Nat.cast_one,rateSlack,p,z,a] using hs
  have hlog : a+((p : ℝ)+1)*Real.log z ≤ (a+2*((p : ℝ)+1))*Real.log k := by
    nlinarith [mul_le_mul_of_nonneg_left hx (show 0 ≤ (p : ℝ)+1 by positivity)]
  refine (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 512)).trans ?_
  have hbound : 64*(a+((p : ℝ)+1)*Real.log z)/(ε/40)+1 ≤
      64*((a+2*((p : ℝ)+1))*Real.log k)/(ε/40)+Real.log k := by gcongr
  refine (mul_le_mul_of_nonneg_left (mul_le_mul
    (mul_le_mul_of_nonneg_left hz' (by norm_num : (0:ℝ) ≤ 8)) hbound
    (by positivity) (by positivity)) (by norm_num : (0:ℝ) ≤ 512)).trans_eq ?_
  unfold upperConstant sampleRate
  unfold a p
  ring

lemma rate_conversion (he : 0 < ε) (he' : ε ≤ 1) (hc : 0 < c) (hg : 0 < γ)
    (hk : rateStart ε c γ ≤ k) (hlo : k ≤ logStar M+1) (hhi : logStar M+1 ≤ 2*k)
    (hn : 0 < n) (hu : n ≤ 512*scheduledRows M ε (rateSlack ε γ M) (1/16)) :
    (n : ℝ) ≤ upperConstant ε γ * sampleRate k ∧ rateSlack ε γ M ≤ powerSlack c γ n := by
  obtain ⟨hk₀,hC,hc',_⟩ := rateStart_spec hk
  have h₀ : (1024 : ℝ) ≤ k := by exact_mod_cast hk₀
  have hkp : (0 : ℝ) < k := by linarith
  have hn' := (show (n : ℝ) ≤ 512*scheduledRows M ε (rateSlack ε γ M) (1/16)
    by exact_mod_cast hu).trans (upper_rate he he' hk₀ hhi γ)
  refine ⟨hn',?_⟩
  have hpow : (n : ℝ) ≤ (k : ℝ)^3 := by
    have hl := Real.log_le_sub_one_of_pos hkp
    refine hn'.trans ?_
    unfold sampleRate
    rw [show (k : ℝ)^3 = k*((k : ℝ)*k) by ring]
    have := Real.log_nonneg (show (1 : ℝ) ≤ k by linarith)
    gcongr
    linarith
  have hγ : 0 ≤ 1+γ := by positivity
  have h₁ := Real.rpow_le_rpow (by positivity : 0 ≤ (n : ℝ)) hpow hγ
  have hx : (k : ℝ) ≤ (logStar M : ℝ)+1 := by exact_mod_cast hlo
  have h₂ : ((k : ℝ)^3) ^ (1+γ) * k ≤ ((logStar M : ℝ)+1)^schedulePower γ := by
    calc
      _ = (k : ℝ)^(3*(1+γ)+1) := by
        rw [Real.rpow_add hkp,Real.rpow_one,Real.rpow_mul hkp.le]
        norm_num
      _ ≤ (k : ℝ)^(schedulePower γ : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil _)
      _ ≤ _ := by rw [Real.rpow_natCast]; gcongr
  unfold rateSlack powerSlack
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h₃ := (div_le_iff₀ hc).mp hc'
  calc
    _ ≤ (k*c)*(((k : ℝ)^3)^(1+γ)) := mul_le_mul (he'.trans h₃) h₁ (by positivity) (by positivity)
    _ = c*(((k : ℝ)^3)^(1+γ)*k) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h₂ hc.le

end MatchingRates


section HeightTransfer
variable {M k : ℕ} {c γ : ℝ}

lemma logStar_mono {a b : ℕ} (h : a ≤ b) : logStar a ≤ logStar b :=
  logStar_le.mpr (h.trans (logStar_le.mp le_rfl))

lemma successor_height (M : ℕ) : logStar (M+1) ≤ logStar M + 1 := by
  apply logStar_le.mpr
  have hh : M ≤ tower (logStar M) := logStar_le.mp le_rfl
  exact lt_of_le_of_lt hh (tower_strict (Nat.lt_succ_self _))

lemma vc_height (L : ℕ) : logStar L ≤ logStar (2^(L+1)) ∧
    logStar (2^(L+1)) ≤ logStar L + 2 := by
  constructor
  · exact logStar_mono (Nat.le_succ L |>.trans (Nat.lt_two_pow_self.le))
  · apply logStar_le.mpr
    rw [show logStar L+2 = (logStar L+1)+1 by omega, tower]
    exact Nat.pow_le_pow_right (by decide) (logStar_le.mp (successor_height L))

lemma powerSlack_bound (hc : c ≤ 1/100) (γ : ℝ) (n : ℕ) :
    powerSlack c γ n ≤ 1/(100 * (n:ℝ)^(1+γ)) := by
  rw [← div_div]
  exact div_le_div_of_nonneg_right hc (by positivity)

lemma rateSlack_pos (he : 0 < ε) (γ : ℝ) (M : ℕ) : 0 < rateSlack ε γ M := by
  unfold rateSlack
  positivity

lemma rate_budget (he : 0 < ε) (he' : ε ≤ 1) (hc : 0 < c) (hg : 0 < γ)
    (hk : rateStart ε c γ ≤ k) (hlo : k ≤ logStar M) (hhi : logStar M ≤ k+2)
    {a : ℕ} (ha : 1 ≤ a) (ha' : a ≤ 512) :
    let r := scheduledRows M ε (rateSlack ε γ M) (1/16)
    0 < a*r ∧ ((a*r : ℕ) : ℝ) ≤ upperConstant ε γ * sampleRate k ∧
      rateSlack ε γ M ≤ powerSlack c γ (a*r) := by
  intro r
  have h₀ := (rateStart_spec hk).1
  have hmin : 64 ≤ r := (scheduled_min M he he' (rateSlack_pos he γ M)
    (by norm_num) (by norm_num)).1
  have hn : 0 < a*r := Nat.mul_pos ha (by omega)
  exact ⟨hn,rate_conversion he he' hc hg hk (by omega) (by omega) hn
    (Nat.mul_le_mul_right _ ha')⟩

end HeightTransfer


section MatchingTheorems
variable {c γ : ℝ}

/-- Explicit two-sided comparison at the same sample-dependent slack.
The constants are independent of the universe size. -/
theorem ip_matching (he : 0 < ε) (he' : ε ≤ 1) (hc : 0 < c) (hc' : c ≤ 1/100)
    (hg : 0 < γ) (hk : rateStart ε c γ ≤ logStar N) :
    (∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ upperConstant ε γ * sampleRate (logStar N) ∧
      ∃ A : (Fin n → Fin N) → Measure (Fin N),
        ProbApproxDP A HammingAdj ε (powerSlack c γ n) ∧ IPAcc A (1/4)) ∧
    (∀ n : ℕ, 0 < n → ∀ A : (Fin n → Fin N) → Measure (Fin N),
      ProbApproxDP A HammingAdj ε (powerSlack c γ n) → IPAcc A (1/4) →
      lowerConstant γ * sampleRate (logStar N) < n) := by
  have hk₀ := (rateStart_spec hk).1
  constructor
  · cases N with
    | zero =>
      have hz : logStar 0 ≤ 0 := logStar_le.mpr (Nat.zero_le _)
      omega
    | succ M =>
      have hd := rateSlack_pos he γ (M+1)
      obtain ⟨hp,ha⟩ := recIP_private_upper M he he' hd
        (by norm_num : (0 : ℝ) < 1/16) (by norm_num)
      have hh := rate_budget he he' hc hg hk (M := M+1) le_rfl (by omega)
        (a := 1) le_rfl (by decide)
      simp only [one_mul] at hh
      refine ⟨_,hh.1,hh.2.1,_,relax_privacy hp le_rfl hh.2.2,fun x => ?_⟩
      exact le_trans (ENNReal.ofReal_le_ofReal (by norm_num : (1:ℝ)-1/4 ≤ 1-1/16)) (ha x)
  · intro n hn A hp ha
    exact lower_rate hg hk (by norm_num : (1:ℝ) < 9) (by norm_num)
      (ip_power_lower hp ha he' hn (by omega) hg (powerSlack_bound hc' γ n))

theorem threshold_matching (he : 0 < ε) (he' : ε ≤ 1) (hc : 0 < c) (hc' : c ≤ 1/100)
    (hg : 0 < γ) (hk : rateStart ε c γ ≤ logStar N) :
    (∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ upperConstant ε γ * sampleRate (logStar N) ∧
      ∃ A : Learner n N, ProbApproxDP (fun s => (A s).toMeasure) HammingAdj ε (powerSlack c γ n) ∧
        PAC threshold A (1/4) (1/4)) ∧
    (∀ n : ℕ, 0 < n → ∀ A : Learner n N,
      ProbApproxDP (fun s => (A s).toMeasure) HammingAdj ε (powerSlack c γ n) →
      PAC threshold A (1/4) (1/4) → lowerConstant γ * sampleRate (logStar N) < n) := by
  have hk₀ := (rateStart_spec hk).1
  constructor
  · let r := scheduledRows (N+1) ε (rateSlack ε γ (N+1)) (1/16)
    obtain ⟨hn,hsize,hslack⟩ := rate_budget he he' hc hg hk (M := N+1)
      (logStar_mono (Nat.le_succ N)) ((successor_height N).trans (by omega))
      (a := 256) (by decide) (by decide)
    obtain ⟨A,hp,ha⟩ := recIP_threshold_upper (n := 256*r) N he he' (rateSlack_pos he γ (N+1))
      (by norm_num : (0:ℝ) < 1/16) (by norm_num) (by norm_num : (0:ℝ) ≤ 1/4)
      (by unfold r; push_cast; exact le_of_eq (by ring))
    exact ⟨_,hn,hsize,A,relax_privacy hp le_rfl hslack,pac_mono ha le_rfl (by norm_num)⟩
  · intro n hn A hp ha
    exact lower_rate hg hk (by norm_num : (1:ℝ) < 81) le_rfl
      (threshold_power_lower hp ha he' hn (by omega) hg (powerSlack_bound hc' γ n))

theorem vc_one_matching {L : ℕ} (he : 0 < ε) (he' : ε ≤ 1) (hc : 0 < c)
    (hc' : c ≤ 1/100) (hg : 0 < γ) (hk : rateStart ε c γ ≤ logStar L) :
    (∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ upperConstant ε γ * sampleRate (logStar L) ∧
      ∀ (X H : Type) [Fintype X] [DecidableEq X] [Fintype H] [Nonempty H]
        [MeasurableSpace H] [DiscreteMeasurableSpace H] (f : H → X → Bool),
        VCOne f → LdimLE f L →
        ∃ A : (Fin n → X × Bool) → PMF H,
          ProbApproxDP (fun s => (A s).toMeasure) HammingAdj ε (powerSlack c γ n) ∧
          PAC f A (1/4) (1/4)) ∧
    (∀ n : ℕ, 0 < n → ∃ f : Fin (L+1) → Fin L → Bool, VCOne f ∧ LdimLE f L ∧
      ∀ A : Learner n L,
        ProbApproxDP (fun s => (A s).toMeasure) HammingAdj ε (powerSlack c γ n) →
        PAC f A (1/4) (1/4) → lowerConstant γ * sampleRate (logStar L) < n) := by
  have hk₀ := (rateStart_spec hk).1
  constructor
  · obtain ⟨M,hM⟩ : ∃ M, 2^(L+1) = M+1 :=
      ⟨2^(L+1)-1,(Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))).symm⟩
    obtain ⟨hlo,hhi⟩ := vc_height L
    rw [hM] at hlo hhi
    let d := rateSlack ε γ (M+1)
    let r := scheduledRows (M+1) ε d (1/16)
    have hd : 0 < d := rateSlack_pos he γ _
    obtain ⟨hn,hsize,hslack⟩ := rate_budget he he' hc hg hk hlo hhi
      (a := 512) (by decide) (by decide)
    refine ⟨512*r,hn,hsize,?_⟩
    intro X H _ _ _ _ _ _ f hv hl
    have hm : (32 : ℕ) + Real.log (1/(1/16)) ≤ ((256*r : ℕ) : ℝ)*(ε/40)*(1/4)/4 := by
      have hb₀ := (schedule_exponential (M+1) he he' hd
        (by norm_num : (0:ℝ) < 1/16) (by norm_num)).1
      have ht := (scheduled_min (M+1) he he' hd
        (by norm_num : (0:ℝ) < 1/16) (by norm_num)).2
      have hr : (blockSize (M+1) ε d (1/16) : ℝ) ≤ r :=
        Nat.cast_le.mpr (by unfold r; omega)
      have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1/(1/16))
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hr he.le]
    obtain ⟨A,hp,ha⟩ := recIP_vc_upper (n := 256*r) (m := 256*r) hv hl hM.le
      (Classical.arbitrary H) he he' hd (by norm_num : (0:ℝ) < 1/16) (by norm_num)
      (by norm_num : (0:ℝ) ≤ 1/4) (J := 32) (by norm_num) (by unfold r; omega)
      (by unfold r; push_cast; exact le_of_eq (by ring)) hm
    rw [show 512*r = 256*r + 256*r by omega] at hslack ⊢
    exact ⟨A,relax_privacy hp le_rfl hslack,pac_mono ha le_rfl (by norm_num)⟩
  · intro n hn
    obtain ⟨f,hv,hl,hA⟩ := vc_one_lower L (by omega) hn he' hg (powerSlack_bound hc' γ n)
    exact ⟨f,hv,hl,fun A hp ha => lower_rate hg hk (by norm_num : (1:ℝ) < 81) le_rfl
      (hA A hp ha)⟩

end MatchingTheorems

end
end DPTheory.ThresholdsVC1

#print axioms DPTheory.ThresholdsVC1.tower_strict
#print axioms DPTheory.ThresholdsVC1.tower_exists
#print axioms DPTheory.ThresholdsVC1.logStar_le
#print axioms DPTheory.ThresholdsVC1.logStar_tower
#print axioms DPTheory.ThresholdsVC1.depth_bound
#print axioms DPTheory.ThresholdsVC1.size_invariant
#print axioms DPTheory.ThresholdsVC1.median_score
#print axioms DPTheory.ThresholdsVC1.ip_private
#print axioms DPTheory.ThresholdsVC1.ip_tail
#print axioms DPTheory.ThresholdsVC1.ip_packing
#print axioms DPTheory.ThresholdsVC1.learn_private
#print axioms DPTheory.ThresholdsVC1.iid_mass
#print axioms DPTheory.ThresholdsVC1.finite_pac
#print axioms DPTheory.ThresholdsVC1.threshold_pac
#print axioms DPTheory.ThresholdsVC1.threshold_vc
#print axioms DPTheory.ThresholdsVC1.laminar
#print axioms DPTheory.ThresholdsVC1.chain_identifies
#print axioms DPTheory.ThresholdsVC1.binary_search
#print axioms DPTheory.ThresholdsVC1.pac_packing
#print axioms DPTheory.ThresholdsVC1.threshold_packing
#print axioms DPTheory.ThresholdsVC1.randomBits_private
#print axioms DPTheory.ThresholdsVC1.randomBits_separation
#print axioms DPTheory.ThresholdsVC1.pointwise_private
#print axioms DPTheory.ThresholdsVC1.pointwise_error
#print axioms DPTheory.ThresholdsVC1.ip_upper
#print axioms DPTheory.ThresholdsVC1.zero_rejected
#print axioms DPTheory.ThresholdsVC1.exact_rejected
#print axioms DPTheory.ThresholdsVC1.independent_ip_rejected
#print axioms DPTheory.ThresholdsVC1.independent_threshold_rejected
#print axioms DPTheory.ThresholdsVC1.ip_witness
#print axioms DPTheory.ThresholdsVC1.threshold_witness
#print axioms DPTheory.ThresholdsVC1.ip_lower_witness
#print axioms DPTheory.ThresholdsVC1.threshold_lower_witness
#print axioms DPTheory.ThresholdsVC1.finite_ramsey
#print axioms DPTheory.ThresholdsVC1.erasure_packing
#print axioms DPTheory.ThresholdsVC1.ramsey_tower
#print axioms DPTheory.ThresholdsVC1.ramsey_fits
#print axioms DPTheory.ThresholdsVC1.block_lower
#print axioms DPTheory.ThresholdsVC1.ip_linear
#print axioms DPTheory.ThresholdsVC1.ip_log_lower
#print axioms DPTheory.ThresholdsVC1.ip_power_lower
#print axioms DPTheory.ThresholdsVC1.large_ip_lower_witness
#print axioms DPTheory.ThresholdsVC1.flat_mass
#print axioms DPTheory.ThresholdsVC1.threshold_erasure
#print axioms DPTheory.ThresholdsVC1.threshold_block_lower
#print axioms DPTheory.ThresholdsVC1.threshold_linear
#print axioms DPTheory.ThresholdsVC1.threshold_power_lower
#print axioms DPTheory.ThresholdsVC1.tree_card
#print axioms DPTheory.ThresholdsVC1.threshold_Ldim
#print axioms DPTheory.ThresholdsVC1.vc_one_lower
#print axioms DPTheory.ThresholdsVC1.large_threshold_lower_witness
#print axioms DPTheory.ThresholdsVC1.randomBits_witness
#print axioms DPTheory.ThresholdsVC1.pointwise_witness
#print axioms DPTheory.ThresholdsVC1.single_database
#print axioms DPTheory.ThresholdsVC1.vc_obstruction
#print axioms DPTheory.ThresholdsVC1.tower_obstruction
#print axioms DPTheory.ThresholdsVC1.power_obstruction
#print axioms DPTheory.ThresholdsVC1.singleton_vc
#print axioms DPTheory.ThresholdsVC1.singleton_witness
#print axioms DPTheory.ThresholdsVC1.independent_singleton_rejected
#print axioms DPTheory.ThresholdsVC1.vc_lower_witness
#print axioms DPTheory.ThresholdsVC1.output_witness
#print axioms DPTheory.ThresholdsVC1.ip_sample_bound
#print axioms DPTheory.ThresholdsVC1.class_sample_bound
#print axioms DPTheory.ThresholdsVC1.pac_mono

#print axioms DPTheory.ThresholdsVC1.schedule_bound
#print axioms DPTheory.ThresholdsVC1.band_substitution
#print axioms DPTheory.ThresholdsVC1.all_sizes_private
#print axioms DPTheory.ThresholdsVC1.bagIP_private
#print axioms DPTheory.ThresholdsVC1.bagIP_tail
#print axioms DPTheory.ThresholdsVC1.padded_ip_upper
#print axioms DPTheory.ThresholdsVC1.fromIP_private
#print axioms DPTheory.ThresholdsVC1.fromIP_pac
#print axioms DPTheory.ThresholdsVC1.bag_threshold_upper
#print axioms DPTheory.ThresholdsVC1.uniformRow_exact
#print axioms DPTheory.ThresholdsVC1.uniformRow_band
#print axioms DPTheory.ThresholdsVC1.uniformRow_wrapper
#print axioms DPTheory.ThresholdsVC1.row_threshold_upper
#print axioms DPTheory.ThresholdsVC1.row_wrapper_witness
#print axioms DPTheory.ThresholdsVC1.row_vc_threshold_witness
#print axioms DPTheory.ThresholdsVC1.pure_threshold_rejected
#print axioms DPTheory.ThresholdsVC1.buffer_sync
#print axioms DPTheory.ThresholdsVC1.buffer_ratio
#print axioms DPTheory.ThresholdsVC1.core_card
#print axioms DPTheory.ThresholdsVC1.depthInput_card
#print axioms DPTheory.ThresholdsVC1.recursive_size
#print axioms DPTheory.ThresholdsVC1.recIP_probability
#print axioms DPTheory.ThresholdsVC1.recIP_base
#print axioms DPTheory.ThresholdsVC1.heavyScore_change
#print axioms DPTheory.ThresholdsVC1.heavyScore_le
#print axioms DPTheory.ThresholdsVC1.heavy_stop_shift
#print axioms DPTheory.ThresholdsVC1.recIP_base_upper
#print axioms DPTheory.ThresholdsVC1.prefixWindow_private
#print axioms DPTheory.ThresholdsVC1.extension_exists
#print axioms DPTheory.ThresholdsVC1.vc_extension
#print axioms DPTheory.ThresholdsVC1.validation_tail
#print axioms DPTheory.ThresholdsVC1.vc_extension_validation
#print axioms DPTheory.ThresholdsVC1.band_to_replacement
#print axioms DPTheory.ThresholdsVC1.recIP_base_witness

#print axioms DPTheory.ThresholdsVC1.depth_path_invariant
#print axioms DPTheory.ThresholdsVC1.depth_stability
#print axioms DPTheory.ThresholdsVC1.lift_candidate
#print axioms DPTheory.ThresholdsVC1.heavyDraw_exact
#print axioms DPTheory.ThresholdsVC1.liftDraw_tail
#print axioms DPTheory.ThresholdsVC1.runIP_tail
#print axioms DPTheory.ThresholdsVC1.stopLaw_tail
#print axioms DPTheory.ThresholdsVC1.recIP_tail
#print axioms DPTheory.ThresholdsVC1.recIP_scheduled_accuracy
#print axioms DPTheory.ThresholdsVC1.recIP_rows_accuracy
#print axioms DPTheory.ThresholdsVC1.recIP_threshold_pac
#print axioms DPTheory.ThresholdsVC1.joint_buffer_sync
#print axioms DPTheory.ThresholdsVC1.buffer_trajectory
#print axioms DPTheory.ThresholdsVC1.shiftStop_injective
#print axioms DPTheory.ThresholdsVC1.stopping_trajectory
#print axioms DPTheory.ThresholdsVC1.liftDraw_private
#print axioms DPTheory.ThresholdsVC1.liftDraw_stable
#print axioms DPTheory.ThresholdsVC1.occupied_card
#print axioms DPTheory.ThresholdsVC1.heavyIndex_tail
#print axioms DPTheory.ThresholdsVC1.heavyIndex_private
#print axioms DPTheory.ThresholdsVC1.heavyDraw_private
#print axioms DPTheory.ThresholdsVC1.ancestorHistogram_private
#print axioms DPTheory.ThresholdsVC1.ancestorHistogram_tail
#print axioms DPTheory.ThresholdsVC1.mappedHistogram_private
#print axioms DPTheory.ThresholdsVC1.ancestor_exists
#print axioms DPTheory.ThresholdsVC1.ancestorKey_unique
#print axioms DPTheory.ThresholdsVC1.ancestorKey_present
#print axioms DPTheory.ThresholdsVC1.vcAncestor_private
#print axioms DPTheory.ThresholdsVC1.vcAncestor_tail
#print axioms DPTheory.ThresholdsVC1.recIP_accuracy_witness
#print axioms DPTheory.ThresholdsVC1.centered_tree
#print axioms DPTheory.ThresholdsVC1.vc_level_bound
#print axioms DPTheory.ThresholdsVC1.prefixWindow_counts
#print axioms DPTheory.ThresholdsVC1.vc_window_counts
#print axioms DPTheory.ThresholdsVC1.vcPrefix_private
#print axioms DPTheory.ThresholdsVC1.prefixChoice_tail
#print axioms DPTheory.ThresholdsVC1.missedWindow_tail
#print axioms DPTheory.ThresholdsVC1.recIP_vc_prefix
#print axioms DPTheory.ThresholdsVC1.split_pac
#print axioms DPTheory.ThresholdsVC1.split_private
#print axioms DPTheory.ThresholdsVC1.properValidators
#print axioms DPTheory.ThresholdsVC1.recIP_vc_pac

#print axioms DPTheory.ThresholdsVC1.noiseLaw_density
#print axioms DPTheory.ThresholdsVC1.noiseLaw_shift
#print axioms DPTheory.ThresholdsVC1.stopLaw_integral
#print axioms DPTheory.ThresholdsVC1.recIP_integral
#print axioms DPTheory.ThresholdsVC1.conditionalRun_succ
#print axioms DPTheory.ThresholdsVC1.mixStop_compare
#print axioms DPTheory.ThresholdsVC1.sum_coupled_cuts
#print axioms DPTheory.ThresholdsVC1.conditionalRun_compare
#print axioms DPTheory.ThresholdsVC1.recIP_compare
#print axioms DPTheory.ThresholdsVC1.recIP_band_private
#print axioms DPTheory.ThresholdsVC1.scheduled_privacy_loss
#print axioms DPTheory.ThresholdsVC1.recIP_scheduled_private
#print axioms DPTheory.ThresholdsVC1.recIP_padded_upper
#print axioms DPTheory.ThresholdsVC1.recIP_private_upper
#print axioms DPTheory.ThresholdsVC1.recIP_private_witness
#print axioms DPTheory.ThresholdsVC1.recIP_threshold_upper
#print axioms DPTheory.ThresholdsVC1.recIP_vc_upper
#print axioms DPTheory.ThresholdsVC1.ip_matching
#print axioms DPTheory.ThresholdsVC1.threshold_matching
#print axioms DPTheory.ThresholdsVC1.vc_one_matching
#print axioms DPTheory.ThresholdsVC1.constant_positive
#print axioms DPTheory.ThresholdsVC1.lower_rate
#print axioms DPTheory.ThresholdsVC1.upper_rate
#print axioms DPTheory.ThresholdsVC1.rate_conversion
#print axioms DPTheory.ThresholdsVC1.rate_budget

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
  logInfo m!"ThresholdsVC1 automated axiom gate PASSED: {checked} declarations axiom-checked ({unsafeExempted} compiler-generated ctorIdx._impl unsafe {unsafeNoun} and {partialExempted} compiler-generated _unsafe_rec partial {partialNoun} verified and still axiom-checked); 0 custom axioms, 0 opaque declarations, 0 user partial definitions, 0 user unsafe/extern/implemented_by; all axioms ⊆ \{propext, Classical.choice, Quot.sound}."
