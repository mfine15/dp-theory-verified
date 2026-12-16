module

public import DPTheory
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
meta import Lean.Util.CollectAxioms

/-!
# Resource-Constrained Adaptive Machine Unlearning vs. Differential Privacy
## Partially Resolved — checked scope

This file proves a subset of the paper. All guarantees below use mathematical
operations. The proofs do not model floating point execution.

* Definitions 1–4. `Certified` uses probability-guarded DP for both directions.
  `Conditional` compares laws at a given history. `ConditionalRounds` uses the
  conditional multiplication identity on measurable prefix rectangles. `Joint`
  quantifies over an adversary index. The lower bounds fix one deletion order.
* DISA. `history_exact` and `disa_conditional` prove state and release equality
  for every realized edit list and deterministic shard solver. IDs are zero-based.
  Edits insert or erase an ID-value pair. The invariant also holds outside the
  intended fresh-ID protocol. `pass_calls` counts single-pass fold steps.
  `initial_load`, `deletion_calls`, `balanced_calls` bound shard work by initial
  load plus insertions into that shard. Deletions require no balance hypothesis.
  `adaptive_quadratic_risk` proves 1/n + (2m/n)² for scalar quadratic mean
  estimation, finite iid populations and equal initial shard sizes.
* Storage. `StorageProblem.unlearning_storage_lower` proves the end-to-end
  data-free lower bound for finite release alphabets in the product of two
  Euclidean balls. The loss uses the paper's quartic gate and linear selectors.
  `smooth_convex_loss` checks convexity and the 1, 1, 14 bounds by directional
  differentiation. The 8:1:1 iid experiment deletes positive selectors in ID
  order. `survivors_iid`, `deletion_tail` and `projection_bridge` derive the
  input to `storage_risk` from expected excess risk on fresh iid survivors.
  The certificate is marginal for each fixed sample and sorted deletion list.
  For n ≥ 1600, m ≥ 10√n, 160T ≤ n ≤ 8Tm and 1/6400 ≤ Tα ≤ 1/3200,
  B ≥ exp(-ε)dT/40 ≥ exp(-ε)d/(256000α). This uses coordinate selectors
  T ≤ k and the coding bound's d = 2k ≥ 40 exp ε. The paper's logarithmic
  packing, weaker dimension threshold, feasibility argument and sharper
  choice of T are outside this result. `storage_floor` takes T = ⌊1/(3200α)⌋
  when 1/(20n) ≤ α ≤ m/(800n) and 4m ≤ n. `witness_unlearning_storage_lower`
  realizes the assumptions with a full-storage retrainer at d = 80.
* Joint privacy. `transfer_joint` proves the triangle step given a comparison
  of entire transcript laws. `conditional_product`, `joint_sqrt_penalty` and
  `joint_scalar_risk` prove the pure-DP, exact-conditional square-root testing
  and scalar risk bounds using tensorized KL. The two sparse laws have masses
  η at ±1 respectively and the remaining mass at zero. The multidimensional
  √m transcript separation remains open here.
* Tree. `padded_tree_private` and `padded_tree_marginal` cover arbitrary-height
  integer trees with discrete Laplace nodes and prefix sums. The leaf map puts
  survivors in leaf zero and scheduled deletions in reverse order. Each level
  has a dummy node. `strict_tree_separation` is a separate three-leaf parity
  tree using randomized response. It fails conditional exactness.
* Zero-update. `zero_update_dp`, `bootstrap_iid`, `bootstrap_privacy` and
  `zero_scalar_risk` give group privacy, the resampling law, conditional
  multiplicity bound and scalar two-point bound, respectively.
* Non-convex section. `max_shard_exact`, `largest_size` and `max_shard_load`
  apply to deterministic solvers. Both scalar lower bounds include the clipped
  Huber residual. No differentiation theorem for this residual is asserted.
* Outstanding results include projected SGD, accelerated and Newton baselines,
  general convex and strongly convex DISA rates, advanced composition,
  high-dimensional approximate-DP fingerprinting and minimax bounds, Gaussian
  tree utility, and SPIDER convergence, validation and complexity. The paper's
  unresolved regimes remain unresolved.
-/

@[expose] public section
noncomputable section
namespace DPTheory.AdaptiveMachineUnlearning
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

open InformationTheory

variable {Y : Type} [MeasurableSpace Y]

/-- Two-sided comparison. The Boolean selects the actual or fresh experiment. -/
def Certified (actual fresh : Measure Y) (ε δ : ℝ) : Prop :=
  ProbApproxDP (fun b : Bool => if b then actual else fresh) (fun _ _ => True) ε δ

theorem certified_self (μ : Measure Y) [IsProbabilityMeasure μ] : Certified μ μ 0 0 := by
  refine ⟨by intro b; simp; infer_instance, le_rfl, le_rfl, ?_⟩
  intro a b _ s _
  simp

theorem certified_exact {μ ν : Measure Y} (h : Certified μ ν 0 0) : μ = ν := by
  ext s hs
  exact le_antisymm (by simpa using h.2.2.2 true false trivial s hs)
    (by simpa using h.2.2.2 false true trivial s hs)

/-- Conditional comparison at each realized history, including the pending request. -/
def Conditional {H : Type} (actual fresh : H → Measure Y) (ε δ : ℝ) : Prop :=
  ∀ h, Certified (actual h) (fresh h) ε δ

def Joint {D A : Type} (law : A → D → Measure Y) (adj : D → D → Prop) (ε δ : ℝ) :=
  ∀ a, ProbApproxDP (law a) adj ε δ

section Shards
variable {X W O : Type} [DecidableEq X] {K : ℕ} [NeZero K]

abbrev Data (X : Type) := Finset (ℕ × X)
abbrev Request (X : Type) := Bool × ℕ × X

def bucket (K : ℕ) [NeZero K] (i : ℕ) : Fin K := ⟨i % K, Nat.mod_lt _ (NeZero.pos _)⟩

def shard (s : Data X) (k : Fin K) := s.filter fun r => bucket K r.1 = k

def edit (s : Data X) (u : Request X) : Data X :=
  if u.1 then insert u.2 s else s.erase u.2

theorem unchanged (s : Data X) (u : Request X) (k : Fin K)
    (hne : k ≠ bucket K u.2.1) : shard (edit s u) k = shard s k := by
  unfold edit shard
  split
  · simp [filter_insert, Ne.symm hne]
  · rw [filter_erase, erase_eq_of_notMem]
    simp [Ne.symm hne]

abbrev State (K : ℕ) (X W : Type) := Data X × (Fin K → W)

variable (solve : Data X → W)

def train (K : ℕ) [NeZero K] (s : Data X) : State K X W :=
  (s, fun k => solve (shard s k))

def update (st : State K X W) (u : Request X) : State K X W :=
  let s := edit st.1 u
  let k := bucket K u.2.1
  (s, Function.update st.2 k (solve (shard s k)))

theorem update_train (s : Data X) (u : Request X) :
    update solve (train solve K s) u = train solve K (edit s u) := by
  refine Prod.ext rfl ?_
  funext k
  by_cases h : k = bucket K u.2.1
  · subst k; simp [update, train]
  · simp [update, train, h, unchanged s u k h]

theorem history_exact (s : Data X) (us : List (Request X)) :
    us.foldl (update solve) (train solve K s) = train solve K (us.foldl edit s) := by
  induction us generalizing s with
  | nil => rfl
  | cons u us ih => simp only [List.foldl_cons, update_train, ih]

/-- The release may use all shard outputs and the shard sizes, including deterministic
max-shard selection. A history may depend arbitrarily on prior states and releases. -/
theorem disa_conditional {H : Type} [MeasurableSpace (State K X W × O)]
    (release : State K X W → O) (initial : H → Data X) (requests : H → List (Request X)) :
    Conditional (fun h =>
      let st := (requests h).foldl (update solve) (train solve K (initial h))
      Measure.dirac (st, release st))
      (fun h =>
      let st := train solve K ((requests h).foldl edit (initial h))
      Measure.dirac (st, release st)) 0 0 := by
  intro h
  simp only [history_exact]
  exact certified_self _

def arrivals (k : Fin K) (us : List (Request X)) :=
  (us.filter fun u => u.1 && decide (bucket K u.2.1 = k)).length

theorem load_bound (s : Data X) (us : List (Request X)) (k : Fin K) :
    (shard (us.foldl edit s) k).card ≤ (shard s k).card + arrivals k us := by
  induction us generalizing s with
  | nil => simp [arrivals]
  | cons u us ih =>
    rw [List.foldl_cons]
    refine (ih (edit s u)).trans ?_
    cases u with
    | mk b r =>
      cases b
      · simp only [arrivals, List.filter_cons, Bool.false_and, Bool.false_eq_true,
          ↓reduceIte, edit, shard, filter_erase]
        exact Nat.add_le_add_right (card_le_card (erase_subset _ _)) _
      · by_cases h : bucket K r.1 = k
        · simp [arrivals, edit, shard, filter_insert, h]
          have hc := card_insert_le r (shard s k)
          unfold shard at hc
          omega
        · simp [arrivals, edit, shard, filter_insert, h]

/-- A fold with one counted oracle evaluation per record. -/
def pass {A : Type} (step : A → ℕ × X → A) (a : A) (s : Data X) : A × ℕ :=
  s.toList.foldl (fun p r => (step p.1 r, p.2 + 1)) (a, 0)

omit [DecidableEq X] in
theorem pass_calls {A : Type} (step : A → ℕ × X → A) (a : A) (s : Data X) :
    (pass step a s).2 = s.card := by
  have aux (l : List (ℕ × X)) (p : A × ℕ) :
      (l.foldl (fun q r => (step q.1 r, q.2 + 1)) p).2 = p.2 + l.length := by
    induction l generalizing p with
    | nil => simp
    | cons r l ih => simp only [List.foldl_cons, ih, List.length_cons]; omega
  simp [pass, aux]

theorem balanced_calls {A : Type} (step : A → ℕ × X → A) (a : A)
    (s : Data X) (us : List (Request X)) (k : Fin K) {q b : ℕ}
    (init : (shard s k).card ≤ q) (balance : arrivals k us ≤ b) :
    (pass step a (shard (us.foldl edit s) k)).2 ≤ q + b := by
  rw [pass_calls]
  exact (load_bound s us k).trans (Nat.add_le_add init balance)

theorem deletion_calls {A : Type} (step : A → ℕ × X → A) (a : A)
    (s : Data X) (us : List (Request X)) (k : Fin K)
    (del : ∀ u ∈ us, u.1 = false) :
    (pass step a (shard (us.foldl edit s) k)).2 ≤ (shard s k).card := by
  have h : arrivals k us = 0 := by
    unfold arrivals
    rw [List.filter_eq_nil_iff.mpr]
    · rfl
    · intro u hu; simp [del u hu]
  simpa [h] using balanced_calls step a s us k le_rfl h.le

def initialData (x : ℕ → X) (n : ℕ) : Data X := (range n).image fun i => (i, x i)

theorem initial_load (x : ℕ → X) {n q : ℕ} (k : Fin K) (h : n ≤ K * q) :
    (shard (initialData x n) k).card ≤ q := by
  rw [← card_range q]
  apply card_le_card_of_injOn (fun r => r.1 / K)
  · intro r hr
    obtain ⟨hr, _⟩ := mem_filter.mp hr
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hr
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul (NeZero.pos K)).mpr
      ((mem_range.mp hi).trans_le (by rw [Nat.mul_comm]; exact h)))
  · intro r hr t ht he
    obtain ⟨hr, er⟩ := mem_filter.mp hr
    obtain ⟨ht, et⟩ := mem_filter.mp ht
    obtain ⟨i, _, rfl⟩ := mem_image.mp hr
    obtain ⟨j, _, rfl⟩ := mem_image.mp ht
    have hm : i % K = j % K := congrArg Fin.val (er.trans et.symm)
    change i / K = j / K at he
    have e := Nat.mod_add_div i K
    rw [hm, he, Nat.mod_add_div] at e
    rw [e]

end Shards

section Transcript
variable {m : ℕ} {D : Type}

/-- Events in the history before time t. -/
def prefixEvent (s : Fin m → Set Y) (t : ℕ) : Set (Fin m → Y) :=
  {z | ∀ i : Fin m, i.val < t → z i ∈ s i}

/-- Conditional laws on positive-probability history events, with the multiplication
identity also on null events. The rectangle formulation suffices for exactness. -/
def ConditionalRounds (μ : Measure (Fin m → Y)) (p : Fin m → Measure Y) (ε δ : ℝ) :=
  ∀ (s : Fin m → Set Y), (∀ i, MeasurableSet (s i)) → ∀ i : Fin m,
    ∃ q : Measure Y, Certified q (p i) ε δ ∧
      μ (prefixEvent s (i.val + 1)) = μ (prefixEvent s i.val) * q (s i)

theorem conditional_product {μ : Measure (Fin m → Y)} [IsProbabilityMeasure μ]
    {p : Fin m → Measure Y} [∀ i, IsProbabilityMeasure (p i)]
    (hc : ConditionalRounds μ p 0 0) : μ = Measure.pi p := by
  symm
  apply Measure.pi_eq
  intro s hs
  have aux (t : ℕ) (ht : t ≤ m) :
      μ (prefixEvent s t) = ∏ i : Fin m with i.val < t, p i (s i) := by
    induction t with
    | zero =>
      have he : prefixEvent s 0 = Set.univ := by ext; simp [prefixEvent]
      simp [he]
    | succ t ih =>
      let i : Fin m := ⟨t, ht⟩
      obtain ⟨q, hq, he⟩ := hc s hs i
      rw [certified_exact hq] at he
      have hf : (univ.filter fun j : Fin m => j.val < t + 1) =
          insert i (univ.filter fun j : Fin m => j.val < t) := by
        ext j
        simp [i, Fin.ext_iff]
        omega
      rw [hf, prod_insert (by simp [i]), mul_comm, ← ih (by omega)]
      exact he
  have he : prefixEvent s m = Set.univ.pi s := by
    ext z
    simp [prefixEvent, Set.mem_pi]
  simpa [he, Fin.isLt] using aux m le_rfl

/-- Pure joint privacy bounds total squared per-release statistical distance.
In particular a uniform distinguishing advantage a costs at least 2√m a. -/
theorem joint_sqrt_penalty {law : D → Measure (Fin m → Y)}
    {adj : D → D → Prop} {ε : ℝ} (dp : ProbPureDP law adj ε)
    (p : D → Fin m → Measure Y) [∀ x i, IsProbabilityMeasure (p x i)]
    (hc : ∀ x, ConditionalRounds (law x) (p x) 0 0)
    {x y : D} (xy : adj x y) (yx : adj y x) :
    4 * (∑ i, tvProb (p x i) (p y i)) ^ 2 ≤ m * ε ^ 2 := by
  let : ∀ z, IsProbabilityMeasure (law z) := dp.1
  have h := klDiv_le_half_sq_of_pureDP_symm dp.2.1 dp.2.2 xy yx
  rw [conditional_product (hc x), conditional_product (hc y), klDiv_pi_eq_sum] at h
  have hn := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_sum (ENNReal.sum_ne_top.mp hn),
      ENNReal.toReal_ofReal (by positivity)] at hr
  have hb : ∑ i, tvProb (p x i) (p y i) ^ 2 ≤ ε ^ 2 / 2 / 2 := by
    refine le_trans ?_ (div_le_div_of_nonneg_right hr (by norm_num : (0 : ℝ) ≤ 2))
    rw [sum_div]
    refine sum_le_sum fun i hi => ?_
    have ht := tvProb_le_sqrt_half_klDiv (p x i) (p y i) (ENNReal.sum_ne_top.mp hn i hi)
    exact (sq_le_sq₀ (tvProb_nonneg _ _) (Real.sqrt_nonneg _)).mpr ht |>.trans
      (Real.sq_sqrt (by positivity)).le
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin m => (1 : ℝ))
    (fun i => tvProb (p x i) (p y i))
  simp at cs
  linarith [cs.trans (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg m))]

theorem chain_close {μ ν ρ : Measure Y} {a b c d : ℝ}
    (h : EpsDeltaClose μ ν a b) (g : EpsDeltaClose ν ρ c d)
    (hb : 0 ≤ b) (hd : 0 ≤ d) :
    EpsDeltaClose μ ρ (a + c) (b + Real.exp a * d) := by
  intro s hs
  refine (h s hs).trans ((add_le_add_left (mul_le_mul_right (g s hs) _) _).trans ?_)
  rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_add hb (by positivity), ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact le_of_eq (by ring)

/-- Triangle step with the paper's exact delta amplification. -/
theorem transfer_joint [Nonempty D] {law fresh : D → Measure Y} {adj : D → D → Prop}
    {ε δ c d : ℝ} (dp : ProbApproxDP law adj ε δ)
    (hc : Conditional law fresh c d) :
    ProbApproxDP fresh adj (ε + 2*c)
      (Real.exp c * δ + (1 + Real.exp (c + ε)) * d) := by
  have hc' (x : D) : IsProbabilityMeasure (fresh x) := (hc x).1 false
  refine ⟨hc', ?_, ?_, ?_⟩
  · exact add_nonneg dp.2.1 (mul_nonneg (by norm_num) (hc (Classical.arbitrary D)).2.1)
  · have := (hc (Classical.arbitrary D)).2.2.1; have := dp.2.2.1; positivity
  · intro x y h
    have hd := (hc x).2.2.1
    have hδ := dp.2.2.1
    have l : EpsDeltaClose (fresh x) (law x) c d := (hc x).2.2.2 false true trivial
    have r : EpsDeltaClose (law y) (fresh y) c d := (hc y).2.2.2 true false trivial
    convert chain_close (chain_close l (dp.2.2.2 x y h) hd hδ) r
      (by positivity) hd using 1 <;> ring

/-- Deleting a common set of changed IDs makes the two inputs coincide. -/
def CommonSurvivors (drop : D → D → Prop) (x y : D) := ∃ z, drop x z ∧ drop y z

theorem zero_update_dp {base : D → Measure Y} [∀ x, IsProbabilityMeasure (base x)]
    {drop : D → D → Prop} {ε δ : ℝ} (he : 0 ≤ ε) (hd : 0 ≤ δ)
    (cert : ∀ x z, drop x z → Certified (base x) (base z) ε δ) :
    ProbApproxDP base (CommonSurvivors drop) (2 * ε) ((1 + Real.exp ε) * δ) := by
  refine ⟨fun _ => inferInstance, by positivity, by positivity, ?_⟩
  rintro x y ⟨z, hx, hy⟩
  have l : EpsDeltaClose (base x) (base z) ε δ := (cert x z hx).2.2.2 true false trivial
  have r : EpsDeltaClose (base z) (base y) ε δ := (cert y z hy).2.2.2 false true trivial
  convert chain_close l r hd hd using 1 <;> ring

end Transcript

section Storage
open Real
variable {k T B : ℕ}

abbrev Signs (k : ℕ) := Fin k → Bool
abbrev Blocks (k T : ℕ) := Fin T → Signs k
abbrev Bits (B : ℕ) := Fin B → Bool

def signed (a : ℝ) (b : Bool) := if b then a else -a

def cap (v : Y → Fin k → ℝ) (w : Signs k) : Set Y :=
  {y | √(k : ℝ) / 2 < ∑ j, signed (v y j) (w j)}

omit [MeasurableSpace Y] in
/-- Counting the sign vectors covered by one unit vector, via the product MGF. -/
theorem cap_count (v : Y → Fin k → ℝ) (y : Y) (hv : ∑ j, v y j ^ 2 ≤ 1) :
    exp (k / 8 : ℝ) * (∑ w : Signs k, (cap v w).indicator (1 : Y → ℝ) y)
      ≤ Fintype.card (Signs k) := by
  let a (j : Fin k) := √(k : ℝ) / 2 * v y j
  have ha : ∑ j, a j ^ 2 / 2 ≤ (k : ℝ) / 8 := by
    simp only [a, mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg k), ← sum_div, ← mul_sum]
    nlinarith [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg k)]
  have he (w : Signs k) : exp (k / 4 : ℝ) * (cap v w).indicator (1 : Y → ℝ) y ≤
      ∏ j, exp (signed (a j) (w j)) := by
    rw [← Real.exp_sum]
    by_cases hw : y ∈ cap v w
    · rw [Set.indicator_of_mem hw, Pi.one_apply, mul_one, Real.exp_le_exp]
      have h := mul_le_mul_of_nonneg_left (le_of_lt (show √(k : ℝ) / 2 <
        ∑ j, signed (v y j) (w j) from hw)) (by positivity : 0 ≤ √(k : ℝ) / 2)
      rw [mul_sum] at h
      rw [show (k : ℝ) / 4 = √(k : ℝ) / 2 * (√(k : ℝ) / 2) by
        nlinarith [Real.sq_sqrt (Nat.cast_nonneg k)]]
      simpa [a, signed, mul_ite] using h
    · rw [Set.indicator_of_notMem hw, mul_zero]; positivity
  have hm (j : Fin k) : ∑ b : Bool, exp (signed (a j) b) ≤ 2 * exp (a j ^ 2 / 2) := by
    simp [signed]
    have h := Real.cosh_le_exp_half_sq (a j)
    rw [Real.cosh_eq] at h
    linarith
  apply le_of_mul_le_mul_left _ (Real.exp_pos (k / 8 : ℝ))
  rw [← mul_assoc, ← Real.exp_add, show (k : ℝ)/8 + k/8 = k/4 by ring, mul_sum]
  refine (sum_le_sum fun w _ => he w).trans ?_
  rw [← Fintype.prod_sum (fun j (b : Bool) => exp (signed (a j) b))]
  refine (prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => (exp_pos _).le) (fun j _ => hm j)).trans ?_
  rw [prod_mul_distrib, ← Real.exp_sum, prod_const, card_univ, Fintype.card_fin]
  simp only [Signs, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ha) (by positivity)

theorem decoder_mgf (v : Y → Fin k → ℝ) (hv : ∀ y, ∑ j, v y j ^ 2 ≤ 1)
    (meas : ∀ w, MeasurableSet (cap v w)) (μ : Measure Y) [IsProbabilityMeasure μ] :
    ∑ w : Signs k, exp (k / 8 * μ.real (cap v w)) ≤ 2 * Fintype.card (Signs k) := by
  have hi (w : Signs k) (_ : w ∈ univ) :
      Integrable ((cap v w).indicator (1 : Y → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator (meas w)
  have hc := integral_mono ((integrable_finsetSum univ hi).const_mul (exp (k / 8 : ℝ)))
    (integrable_const (μ := μ) (Fintype.card (Signs k) : ℝ)) (fun y => cap_count v y (hv y))
  rw [integral_const_mul, integral_finsetSum _ hi, integral_const, probReal_univ,
    one_smul] at hc
  simp_rw [fun w => integral_indicator_one (μ := μ) (meas w)] at hc
  calc
    _ ≤ ∑ w : Signs k, (1 + exp (k / 8 : ℝ) * μ.real (cap v w)) := by
      refine sum_le_sum fun w _ => ?_
      let p := μ.real (cap v w)
      have hp : 0 ≤ p := measureReal_nonneg
      have hq : p ≤ 1 := measureReal_le_one
      have h := convexOn_exp.2 (Set.mem_univ (k / 8 : ℝ)) (Set.mem_univ 0)
        hp (sub_nonneg.mpr hq) (by ring)
      simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at h
      change exp (_ * p) ≤ 1 + _ * p
      rw [mul_comm _ p]
      linarith
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
      linarith

def score (v : Y → Fin k → ℝ) (dec : Bits B → Fin T → Measure Y)
    (w : Blocks k T) (b : Bits B) := ∑ i, (dec b i).real (cap v (w i))

theorem storage_moment (v : Y → Fin k → ℝ) (hv : ∀ y, ∑ j, v y j ^ 2 ≤ 1)
    (meas : ∀ w, MeasurableSet (cap v w))
    (dec : Bits B → Fin T → Measure Y) [∀ b i, IsProbabilityMeasure (dec b i)] :
    ∑ w : Blocks k T, ∑ b : Bits B, exp (k / 8 * score v dec w b) ≤
      (Fintype.card (Blocks k T) : ℝ) * 2 ^ (B + T) := by
  rw [sum_comm]
  calc
    _ ≤ ∑ _b : Bits B, (2 * (Fintype.card (Signs k) : ℝ)) ^ T := by
      refine sum_le_sum fun b _ => ?_
      simp only [score, mul_sum, Real.exp_sum]
      rw [← Fintype.prod_sum (fun i (w : Signs k) => exp (k / 8 * (dec b i).real (cap v w)))]
      refine (prod_le_prod₀ (fun _ _ => by positivity)
        (fun i _ => decoder_mgf v hv meas (dec b i))).trans ?_
      simp
    _ = _ := by
      rw [sum_const, card_univ, nsmul_eq_mul, mul_pow, pow_add]
      simp only [Blocks, Bits, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
        Nat.cast_pow, Nat.cast_ofNat]
      ring

variable {S : Type} [Fintype S]

def avg (p : PMF S) (f : S → ℝ) := ∑ s, (p s).toReal * f s

theorem mass_one (p : PMF S) : ∑ s, (p s).toReal = 1 := by
  have h := p.tsum_coe
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum (fun s _ => p.apply_ne_top s), h, ENNReal.toReal_one]

theorem avg_exp (p : PMF S) (a : ℝ) (f : S → ℝ) :
    exp (a * avg p f) ≤ avg p (fun s => exp (a * f s)) := by
  have h := convexOn_exp.map_sum_le (p := fun s => a * f s)
    (fun s _ => ENNReal.toReal_nonneg) (mass_one p) (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at h
  unfold avg
  rw [mul_sum]
  simpa only [mul_left_comm a] using h

theorem avg_mono (p : PMF S) {f g : S → ℝ} (h : ∀ s, f s ≤ g s) : avg p f ≤ avg p g :=
  sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h s) ENNReal.toReal_nonneg

theorem avg_const (p : PMF S) (a : ℝ) : avg p (fun _ => a) = a := by
  rw [avg, ← sum_mul, mass_one, one_mul]

theorem avg_sum {I : Type} [Fintype I] (p : PMF S) (f : S → I → ℝ) :
    avg p (fun s => ∑ i, f s i) = ∑ i, avg p (fun s => f s i) := by
  simp only [avg, mul_sum]
  rw [sum_comm]

theorem bind_real (p : PMF S) (f : S → PMF Y) {e : Set Y} (he : MeasurableSet e) :
    (p.bind f).toMeasure.real e = avg p (fun s => (f s).toMeasure.real e) := by
  unfold Measure.real avg
  rw [PMF.toMeasure_bind_apply p f e he, tsum_fintype,
    ENNReal.toReal_sum (fun s _ => ENNReal.mul_ne_top (p.apply_ne_top s) (measure_ne_top _ _))]
  simp only [ENNReal.toReal_mul]

theorem success_transfer (p : PMF S) (fresh actual : S → Measure Y)
    [∀ s, IsProbabilityMeasure (fresh s)] [∀ s, IsProbabilityMeasure (actual s)]
    {ε δ : ℝ} (hδ : δ ≤ 1/4) (hc : Conditional actual fresh ε δ)
    {e : Set Y} (he : MeasurableSet e)
    (good : 0.89 ≤ avg p (fun s => (fresh s).real e)) :
    0.64 * exp (-ε) ≤ avg p (fun s => (actual s).real e) := by
  have h : ∀ s, (fresh s).real e ≤ exp ε * (actual s).real e + δ := by
    intro s
    have hl : EpsDeltaClose (fresh s) (actual s) ε δ := (hc s).2.2.2 false true trivial
    have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _), ENNReal.ofReal_ne_top⟩)
      (hl e he)
    rwa [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      ENNReal.ofReal_ne_top, ENNReal.toReal_mul, ENNReal.toReal_ofReal (exp_pos _).le,
      ENNReal.toReal_ofReal (hc s).2.2.1] at hr
  have ht := good.trans (avg_mono p h)
  simp only [avg, mul_add, sum_add_distrib, ← sum_mul, mass_one, one_mul,
    mul_left_comm _ (exp ε), ← mul_sum] at ht
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  unfold avg
  linarith

/-- Random-access storage bound with side information independent of the hidden
blocks. The decoder only receives the seed, the B bits and the queried block.
The success requirement is on fresh training, averaged over the seed. -/
theorem storage_bits (v : Y → Fin k → ℝ) (hv : ∀ y, ∑ j, v y j ^ 2 ≤ 1)
    (meas : ∀ w, MeasurableSet (cap v w))
    (p : PMF S) (enc : Blocks k T → S → PMF (Bits B))
    (dec : S → Bits B → Fin T → PMF Y)
    (fresh : Blocks k T → Fin T → S → Measure Y)
    [∀ w i s, IsProbabilityMeasure (fresh w i s)]
    {ε δ : ℝ} (hd : δ ≤ 1/4) (dim : 40 * exp ε ≤ 2 * k)
    (hc : ∀ w i, Conditional (fun s => ((enc w s).bind fun b => dec s b i).toMeasure)
      (fresh w i) ε δ)
    (good : ∀ w i, 0.89 ≤ avg p (fun s => (fresh w i s).real (cap v (w i)))) :
    exp (-ε) * (2 * k) / 40 * T ≤ B := by
  let d (s : S) (b : Bits B) (i : Fin T) := (dec s b i).toMeasure
  let a := (k : ℝ) / 8
  let r := 0.64 * exp (-ε)
  let f (w : Blocks k T) (s : S) (b : Bits B) := score v (d s) w b
  have lower (w : Blocks k T) : T * r ≤ avg p (fun s => avg (enc w s) (f w s)) := by
    have hl (i : Fin T) := by
      have hh := success_transfer p (fresh w i) _ hd (hc w i)
        (meas (w i)) (good w i)
      simp_rw [bind_real _ _ (meas (w i))] at hh
      exact hh
    have hs := sum_le_sum (s := univ) (fun i _ => hl i)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    simp only [f, score, avg_sum, d]
    exact hs
  have main (w : Blocks k T) : exp (a * (T * r)) ≤
      avg p (fun s => ∑ b, exp (a * f w s b)) := by
    refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (lower w)
      (show 0 ≤ a by unfold a; positivity))).trans ((avg_exp p a _).trans ?_)
    apply avg_mono
    intro s
    refine (avg_exp (enc w s) a _).trans ?_
    apply sum_le_sum
    intro b _
    exact mul_le_of_le_one_left (exp_pos _).le
      (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top ((enc w s).coe_le_one b))
  have hs := sum_le_sum (s := univ) (fun w _ => main w)
  rw [sum_const, card_univ, nsmul_eq_mul, ← avg_sum p
    (fun s w => ∑ b, exp (a * f w s b))] at hs
  have hu := hs.trans (avg_mono p (fun s => storage_moment v hv meas (d s)))
  rw [avg_const] at hu
  have hp : (0 : ℝ) < Fintype.card (Blocks k T) := by exact_mod_cast Fintype.card_pos
  have he := le_of_mul_le_mul_left hu hp
  rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_natCast_mul,
    Real.exp_le_exp, Nat.cast_add] at he
  have hlog : Real.log 2 ≤ 3 / 4 := by linarith [Real.log_two_lt_d9]
  have hdim := mul_le_mul_of_nonneg_left dim (exp_pos (-ε)).le
  have ht : 40 ≤ exp (-ε) * (2 * k) := by
    rw [← mul_assoc, mul_comm (exp (-ε)), mul_assoc, ← exp_add, neg_add_cancel,
      exp_zero, mul_one] at hdim
    exact hdim
  unfold a r at he
  linarith [he.trans (mul_le_mul_of_nonneg_left hlog
    (show (0 : ℝ) ≤ B + T by positivity)), mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg T)]

end Storage

section Tree
/-- Three leaves, the last containing the parity of all untouched records.
The initial cover uses the parent of the first two leaves. After a deletion
it uses the second leaf, then a dummy zero. The right node is reused. -/
abbrev Triple := Bool × Bool × Bool

def pair {A C : Type} (p : PMF A) (q : PMF C) : PMF (A × C) :=
  p.bind fun a => q.map fun c => (a,c)

theorem pair_dp {D A C : Type} [MeasurableSpace A] [DiscreteMeasurableSpace A]
    [MeasurableSpace C] [DiscreteMeasurableSpace C] {adj : D → D → Prop}
    {p : D → PMF A} {q : D → PMF C} {a b : ℝ}
    (hp : PureDP (fun x => (p x).toMeasure) adj a)
    (hq : PureDP (fun x => (q x).toMeasure) adj b) :
    PureDP (fun x => (pair (p x) (q x)).toMeasure) adj (a + b) :=
  PureDP.adaptive_pmf_joint (P₂ := fun x _ => q x) hp (fun _ => hq)

def node (b : Bool) := rrBoolPMF (Real.log (4/3)) b

def treeNodes (x : Triple) :=
  pair (node x.2.2) (pair (node (x.1 ^^ x.2.1)) (pair (node x.2.1) (node false)))

def publish (z : Bool × Triple) : Triple :=
  (z.1 ^^ z.2.1, z.1 ^^ z.2.2.1, z.1 ^^ z.2.2.2)

def tree (x : Triple) := (treeNodes x).map publish

def treeBudget := Real.log (4/3) + (Real.log (4/3) + (Real.log (4/3) + 0))

theorem tree_budget : 0 < treeBudget ∧ treeBudget ≤ 1 := by
  unfold treeBudget
  constructor
  · have := Real.log_pos (by norm_num : (1 : ℝ) < 4/3)
    linarith
  · linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4/3)]

theorem tree_joint : ProbPureDP (fun x => (tree x).toMeasure) (fun _ _ => True) treeBudget := by
  have hn (f : Triple → Bool) : PureDP (fun x => (node (f x)).toMeasure)
      (fun _ _ => True) (Real.log (4/3)) := by
    intro x y _
    exact rrBoolPMF_pureDP (Adj := fun _ _ => True) (Real.log_nonneg (by norm_num))
      (f x) (f y) trivial
  have hz : PureDP (fun _ : Triple => (node false).toMeasure) (fun _ _ => True) 0 := by
    intro _ _ _ _ _; simp
  refine ⟨fun _ => inferInstance, tree_budget.1.le, ?_⟩
  exact (pair_dp (hn fun x => x.2.2) (pair_dp (hn fun x => x.1 ^^ x.2.1)
    (pair_dp (hn fun x => x.2.1) hz))).postprocess_pmf_map publish

def freshParity (x : Bool) := (node x).bind fun b => (node false).map fun c => b ^^ c

theorem node_xor (b a : Bool) :
    (node a).map (fun c => b ^^ c) = (node false).map (fun c => (b ^^ a) ^^ c) := by
  ext c
  cases b <;> cases a <;> cases c <;>
    simp [PMF.map_apply, tsum_fintype, node, rrBoolPMF_apply]

theorem fresh_xor (a b : Bool) :
    ((node a).bind fun z => (node b).map fun c => z ^^ c) = freshParity (a ^^ b) := by
  have h : (node a).map (fun z => z ^^ b) = node (a ^^ b) := by
    ext c
    cases b <;> cases a <;> cases c <;>
      simp [PMF.map_apply, tsum_fintype, node, rrBoolPMF_apply]
  unfold freshParity
  rw [← h, PMF.bind_map]
  apply congrArg (PMF.bind (node a))
  funext z
  exact node_xor z b

theorem drop_map {A C : Type} (p : PMF A) (c : C) : p.map (fun _ => c) = PMF.pure c :=
  PMF.map_const p c

theorem bind_to_map {A C : Type} (p : PMF A) (f : A → C) :
    (p.bind fun x => PMF.pure (f x)) = p.map f := rfl

theorem tree_marginal (x : Triple) :
    Certified ((tree x).map Prod.fst).toMeasure
      (freshParity (x.2.2 ^^ (x.1 ^^ x.2.1))).toMeasure 0 0 ∧
    Certified ((tree x).map (fun y => y.2.1)).toMeasure
      (freshParity (x.2.2 ^^ x.2.1)).toMeasure 0 0 ∧
    Certified ((tree x).map (fun y => y.2.2)).toMeasure
      (freshParity x.2.2).toMeasure 0 0 := by
  simp only [tree, treeNodes, pair, PMF.map_comp, PMF.map_bind, Function.comp_def,
    publish, drop_map, PMF.bind_const, bind_to_map]
  simp only [fresh_xor, Bool.xor_false]
  exact ⟨certified_self _, certified_self _, certified_self _⟩


def firstTwo (x : Triple) := (tree x).map (fun y => (y.1, y.2.1))

def zeros : Triple := (false,false,false)

theorem fresh_mass : (freshParity false false).toReal = 25/49 := by
  norm_num [freshParity, PMF.bind_apply, PMF.map_apply, tsum_fintype, node,
    rrBoolPMF_apply, Real.exp_log, ENNReal.toReal_add, ENNReal.toReal_mul,
    ENNReal.mul_ne_top]

theorem shared_mass : (firstTwo zeros (false,false)).toReal = 13/49 := by
  have he : firstTwo zeros = ((node false).bind fun z =>
      (node false).bind fun a => (node false).map fun b => (z ^^ a, z ^^ b)) := by
    simp only [firstTwo, tree, treeNodes, zeros, pair, PMF.map_comp, PMF.map_bind,
      Function.comp_def, publish, Bool.false_xor]
    congr 1
    funext z
    congr 1
    funext a
    apply congrArg (PMF.bind (node false))
    funext b
    exact PMF.map_const _ _
  rw [he]
  norm_num [PMF.bind_apply, PMF.map_apply, tsum_fintype, node,
    rrBoolPMF_apply, Real.exp_log, ENNReal.toReal_add, ENNReal.toReal_mul,
    ENNReal.mul_ne_top, ENNReal.add_ne_top]
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num [ENNReal.toReal_mul]

theorem tree_not_conditional :
    ¬ ∃ q : Measure Bool, Certified q (freshParity false).toMeasure 0 0 ∧
      (firstTwo zeros).toMeasure {(false,false)} =
      ((tree zeros).map Prod.fst).toMeasure {false} * q {false} := by
  rintro ⟨q,hq,he⟩
  rw [certified_exact hq, certified_exact (tree_marginal zeros).1] at he
  change (firstTwo zeros).toMeasure {(false,false)} =
    (freshParity false).toMeasure {false} * (freshParity false).toMeasure {false} at he
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] at he
  have h := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_mul, fresh_mass, shared_mass] at h
  norm_num at h

end Tree

section SelectorRisk
open Real
variable {k T B : ℕ}

def gate (t : ℝ) : ℝ := if t ≤ 0 then 0 else
  if t < 1/4 then 16*t^3 - 32*t^4 else t - 1/8

theorem gate_support (t : ℝ) : 0 ≤ gate t ∧ t - 1/8 ≤ gate t := by
  unfold gate
  split
  · constructor <;> linarith
  · split
    · constructor
      · have : 0 ≤ 16*t^3*(1-2*t) := by
          have : 0 < t := by linarith
          have : 0 < 1-2*t := by linarith
          positivity
        linarith
      · have h : 0 ≤ (1-4*t)^3*(1+4*t) := by
          have : 0 < 1-4*t := by linarith
          have : 0 < 1+4*t := by linarith
          positivity
        linarith
    · constructor <;> linarith

def correlation (v : Y → Fin k → ℝ) (w : Signs k) (y : Y) :=
  (∑ j, signed (v y j) (w j)) / √(k : ℝ)

omit [MeasurableSpace Y] in
theorem correlation_le (hk : 0 < k) (v : Y → Fin k → ℝ)
    (hv : ∀ y, ∑ j, v y j ^ 2 ≤ 1) (w : Signs k) (y : Y) : correlation v w y ≤ 1 := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin k => (1 : ℝ))
    (fun j => signed (v y j) (w j))
  have hs (j : Fin k) : signed (v y j) (w j) ^ 2 = v y j ^ 2 := by
    unfold signed; split <;> ring
  simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, hs] at h
  rw [correlation, div_le_iff₀ (by positivity), one_mul]
  nlinarith [Real.sqrt_nonneg (k : ℝ), Real.sq_sqrt (Nat.cast_nonneg k),
    mul_le_mul_of_nonneg_left (hv y) (Nat.cast_nonneg k)]

/-- Population loss after cancelling selector pairs, relative to the paper's
explicit comparator. u y i is the projection onto selector i. -/
def selectorRisk (u : Y → Fin T → ℝ) (v : Y → Fin k → ℝ)
    (w : Blocks k T) (i : Fin T) (y : Y) :=
  (-u y i + (∑ j, gate (u y j - 1/2 - correlation v (w j) y / 4)) / 8 + 63/64)
    / (3 * T - 1 : ℝ)

omit [MeasurableSpace Y] in
theorem selector_gap (hk : 0 < k) (u : Y → Fin T → ℝ) (v : Y → Fin k → ℝ)
    (hu : ∀ y i, u y i ≤ 1) (hv : ∀ y, ∑ j, v y j ^ 2 ≤ 1)
    (w : Blocks k T) (i : Fin T) (y : Y) :
    1 ≤ (cap v (w i)).indicator (1 : Y → ℝ) y + 384 * T * selectorRisk u v w i y := by
  have ht : (1 : ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T from Nat.succ_le_of_lt (Nat.zero_lt_of_lt i.isLt))
  have hd : 0 < (3 * T - 1 : ℝ) := by linarith
  have hl := (gate_support (u y i - 1/2 - correlation v (w i) y / 4)).2.trans
    (single_le_sum (f := fun j => gate (u y j - 1/2 - correlation v (w j) y / 4))
      (fun j _ => (gate_support _).1) (mem_univ i))
  have h : (1 - correlation v (w i) y) / 32 ≤
      selectorRisk u v w i y * (3 * T - 1 : ℝ) := by
    rw [selectorRisk, div_mul_cancel₀ _ hd.ne']
    linarith [hu y i]
  have hr : 0 ≤ selectorRisk u v w i y :=
    nonneg_of_mul_nonneg_left (le_trans (by linarith [correlation_le hk v hv (w i) y]) h) hd
  by_cases hy : y ∈ cap v (w i)
  · rw [Set.indicator_of_mem hy, Pi.one_apply]
    exact le_add_of_nonneg_right (by positivity)
  · rw [Set.indicator_of_notMem hy, zero_add]
    have hb : correlation v (w i) y ≤ 1/2 := by
      rw [correlation, div_le_iff₀ (by positivity)]
      simp only [cap, Set.mem_ofPred_eq, not_lt] at hy
      linarith
    linarith

theorem storage_risk {S : Type} [Fintype S] (hk : 0 < k)
    (u : Y → Fin T → ℝ) (v : Y → Fin k → ℝ)
    (hu : ∀ y i, u y i ≤ 1) (hv : ∀ y, ∑ j, v y j ^ 2 ≤ 1)
    (meas : ∀ w, MeasurableSet (cap v w))
    (p : PMF S) (enc : Blocks k T → S → PMF (Bits B))
    (dec : S → Bits B → Fin T → PMF Y)
    (fresh : Blocks k T → Fin T → S → Measure Y)
    [∀ w i s, IsProbabilityMeasure (fresh w i s)]
    {ε δ α : ℝ} (hd : δ ≤ 1/4) (dim : 40 * exp ε ≤ 2 * k)
    (hc : ∀ w i, Conditional (fun s => ((enc w s).bind fun b => dec s b i).toMeasure)
      (fresh w i) ε δ)
    (hint : ∀ w i s, Integrable (selectorRisk u v w i) (fresh w i s))
    (risk : ∀ w i, avg p (fun s => ∫ y, selectorRisk u v w i y ∂fresh w i s) ≤ α)
    (ht : 3840 * T * α ≤ 1) :
    exp (-ε) * (2 * k) / 40 * T ≤ B := by
  apply storage_bits v hv meas p enc dec fresh hd dim hc
  intro w i
  have lower (s : S) : 1 ≤ (fresh w i s).real (cap v (w i)) +
      384 * T * ∫ y, selectorRisk u v w i y ∂fresh w i s := by
    have hi : Integrable ((cap v (w i)).indicator (1 : Y → ℝ)) (fresh w i s) :=
      (integrable_const (1 : ℝ)).indicator (meas _)
    have h := integral_mono (integrable_const (1 : ℝ))
      (hi.add ((hint w i s).const_mul (384 * T : ℝ))) (selector_gap hk u v hu hv w i)
    simp only [Pi.add_apply] at h
    rwa [integral_const, probReal_univ, one_smul,
      integral_add hi ((hint w i s).const_mul _), integral_const_mul,
      integral_indicator_one (meas _)] at h
  have hl := avg_mono p lower
  rw [avg_const] at hl
  simp only [avg, mul_add, sum_add_distrib, mul_left_comm _ (384 * T : ℝ), ← mul_sum] at hl
  have hr := mul_le_mul_of_nonneg_left (risk w i) (by positivity : (0 : ℝ) ≤ 384 * T)
  unfold avg at hr ⊢
  linarith

end SelectorRisk

section SpecAuditWitnesses

theorem zero_rejected (ε δ : ℝ) : ¬ Certified (0 : Measure Bool) 0 ε δ := by
  intro h
  have ht : IsProbabilityMeasure (0 : Measure Bool) := h.1 true
  have he := ht.measure_univ
  simp at he

theorem stale_state_rejected (ε δ : ℝ) (hd : δ < 1) :
    ¬ Certified (Measure.dirac (true, false)) (Measure.dirac (false, false)) ε δ := by
  intro h
  exact deterministic_not_approxDP (f := fun b : Bool => (b, false))
    (Adj := fun _ _ => True) (x := true) (y := false) trivial (by decide)
    ε hd (by intro a b hab; have hh := h.2.2.2 a b hab; cases a <;> cases b <;> exact hh)

theorem overload :
    let s := initialData (fun _ => false) 16
    let us : List (Request Bool) := (List.range 8).map (fun i => (true, 16 + 4*i, true))
    (shard (us.foldl edit s) (0 : Fin 4)).card = 12 ∧ 2 * (16 / 4) < 12 := by
  change (shard ((List.range 8 |>.map (fun i => (true, 16 + 4*i, true))).foldl edit
    (initialData (fun _ => false) 16)) (0 : Fin 4)).card = 12 ∧ _
  decide

theorem square_regime (K : ℕ) [NeZero K] (hK : 2 < K) (x : ℕ → Bool)
    (us : List (Request Bool)) (k : Fin K) (balance : arrivals k us ≤ K) :
    let s := initialData x (K*K)
    let step := fun (a : ℕ) (r : ℕ × Bool) => if r.2 then a+1 else a
    let solver := fun t => (pass step 0 t).1
    us.foldl (update solver) (train solver K s) = train solver K (us.foldl edit s) ∧
    (pass step 0 (shard (us.foldl edit s) k)).2 ≤ 2*K ∧ 2*K < K*K := by
  intro s step solver
  refine ⟨history_exact _ _ _, ?_, Nat.mul_lt_mul_of_pos_right hK (NeZero.pos _)⟩
  rw [two_mul]
  exact balanced_calls step 0 s us k (initial_load x k le_rfl) balance

theorem strict_tree_separation :
    ProbPureDP (fun x => (tree x).toMeasure) (fun _ _ => True) treeBudget ∧
    Certified ((tree zeros).map (fun y => y.2.1)).toMeasure (freshParity false).toMeasure 0 0 ∧
    ¬ ∃ q : Measure Bool, Certified q (freshParity false).toMeasure 0 0 ∧
      (firstTwo zeros).toMeasure {(false,false)} =
      ((tree zeros).map Prod.fst).toMeasure {false} * q {false} :=
  ⟨tree_joint, (tree_marginal zeros).2.1, tree_not_conditional⟩

end SpecAuditWitnesses

section SparseTesting
open Real
variable {n m : ℕ}

def sparse (b : Bool) (x : Fin n → Bool) : Fin n → Option Bool :=
  fun i => if x i then some b else none

def hits (x : Fin n → Bool) : ℝ := ∑ i, if x i then 1 else 0

theorem hits_mean (μ : Measure Bool) [IsProbabilityMeasure μ] :
    (∫ x, hits x ∂Measure.pi (fun _ : Fin n => μ)) = n * μ.real {true} := by
  let ν := Measure.pi (fun _ : Fin n => μ)
  have he (i : Fin n) : (∫ x, (if x i then (1 : ℝ) else 0) ∂ν) = μ.real {true} := by
    have hm : ν.map (Function.eval i) = μ := by
      simp only [ν, Measure.pi_map_eval, measure_univ, prod_const_one, one_smul]
    have hi := integral_map (μ := ν) (measurable_pi_apply i).aemeasurable
      (f := ({true} : Set Bool).indicator (1 : Bool → ℝ))
      (Measurable.of_discrete.aestronglyMeasurable)
    rw [hm, integral_indicator_one (measurableSet_singleton _)] at hi
    simpa [Set.indicator, Function.eval] using hi.symm
  unfold hits
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  simp [he, ν]

def mistakes (p : (Fin n → Option Bool) → Fin m → Measure Y) (e : Set Y)
    (x : Fin n → Bool) :=
  ∑ i, (1 - (p (sparse true x) i).real e + (p (sparse false x) i).real e)

/-- Scalar population testing bound for exact conditional unlearning.
For iid masks of density η ≤ √m/(n ε), and any measurable decision event,
the sum over signs and rounds of wrong-sign probabilities is at least m/2. -/
theorem joint_sparse_lower (μ : Measure Bool) [IsProbabilityMeasure μ]
    {law : (Fin n → Option Bool) → Measure (Fin m → Y)} {ε : ℝ}
    (dp : ProbPureDP law HammingAdj ε)
    (p : (Fin n → Option Bool) → Fin m → Measure Y) [∀ x i, IsProbabilityMeasure (p x i)]
    (hc : ∀ x, ConditionalRounds (law x) (p x) 0 0)
    {e : Set Y} (he : MeasurableSet e) (hη : n * μ.real {true} * ε ≤ √(m : ℝ)) :
    (m : ℝ)/2 ≤ ∫ x, mistakes p e x ∂Measure.pi (fun _ : Fin n => μ) := by
  let ν := Measure.pi (fun _ : Fin n => μ)
  have hε := dp.2.1
  have lower (x : Fin n → Bool) :
      (m : ℝ) - √(m : ℝ) * (hits x * ε) / 2 ≤ mistakes p e x := by
    let a := sparse true x
    let b := sparse false x
    let k := HammingDist a b
    have hk : (k : ℝ) = hits x := by
      unfold k HammingDist hammingDist hits
      rw [← sum_boole]
      apply sum_congr rfl
      intro i _
      cases h : x i <;> simp [a, b, sparse, h]
    have hg : ProbPureDP law (fun x y => HammingDist x y ≤ k) (k * ε) :=
      ⟨dp.1, by positivity, dp.2.2.group_privacy_hamming k⟩
    have h := joint_sqrt_penalty hg p hc (x := a) (y := b) le_rfl
      (by rw [HammingDist_comm])
    rw [hk] at h
    let t := ∑ i, tvProb (p a i) (p b i)
    have hh : 0 ≤ hits x := by unfold hits; exact sum_nonneg fun _ _ => by split <;> norm_num
    have ht : 2*t ≤ √(m : ℝ) * (hits x * ε) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
      norm_num [t]; exact h
    have hu : (m : ℝ) - t ≤ mistakes p e x := by
      have hs : (∑ _ : Fin m, (1 : ℝ)) = m := by simp
      unfold mistakes
      unfold t
      rw [← hs, ← sum_sub_distrib]
      apply sum_le_sum
      intro i _
      have hi := (le_abs_self _).trans (abs_sub_le_tvProb (p a i) (p b i) he)
      change 1 - _ ≤ 1 - (p a i e).toReal + (p b i e).toReal
      linarith
    linarith
  have hi := integral_mono (μ := ν) Integrable.of_finite Integrable.of_finite lower
  rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_const, probReal_univ,
    one_smul, integral_div, integral_const_mul, integral_mul_const, hits_mean] at hi
  refine le_trans ?_ hi
  nlinarith [mul_le_mul_of_nonneg_left hη (Real.sqrt_nonneg (m : ℝ)),
    Real.sq_sqrt (Nat.cast_nonneg m)]

end SparseTesting

section SpecAuditWitnesses

def signOutput (w : Signs 64) (j : Fin 64) := signed (1/8) (w j)

def reads {B : ℕ} (enc : Blocks 64 128 → PMF (Bits B))
    (dec : Bits B → Fin 128 → PMF (Signs 64)) :=
  ∀ w i, (enc w).bind (fun b => dec b i) = PMF.pure (w i)

theorem storage_strict {B : ℕ} (enc : Blocks 64 128 → PMF (Bits B))
    (dec : Bits B → Fin 128 → PMF (Signs 64)) (hr : reads enc dec) : 3 * 128 < B := by
  have hv (y : Signs 64) : ∑ j, signOutput y j ^ 2 ≤ 1 := by
    have h (j : Fin 64) : signOutput y j ^ 2 = 1/64 := by
      unfold signOutput signed; split <;> norm_num
    norm_num [h]
  have hm (w : Signs 64) : MeasurableSet (cap signOutput w) := Set.Finite.measurableSet
    (Set.toFinite _)
  have he (w : Signs 64) : w ∈ cap signOutput w := by
    have h (j : Fin 64) : signed (signOutput w j) (w j) = 1/8 := by
      unfold signOutput signed; split <;> norm_num
    have hs : Real.sqrt 64 = 8 := by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num
    simp only [cap, Set.mem_ofPred_eq, h, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    norm_num [hs]
  have hl := storage_bits signOutput hv hm (PMF.pure ())
    (fun w _ => enc w) (fun _ => dec)
    (fun w i _ => (PMF.pure (w i)).toMeasure) (ε := 0) (δ := 0)
    (by norm_num) (by norm_num)
    (by intro w i s; rw [hr]; exact certified_self _)
    (by
      intro w i
      rw [avg_const, Measure.real, PMF.toMeasure_pure, Measure.dirac_apply' _ (hm _),
        Set.indicator_of_mem (he _)]
      norm_num)
  norm_num at hl
  have : (384 : ℝ) < B := by linarith
  exact_mod_cast this

theorem storage_realized :
    ∃ (enc : Blocks 64 128 → PMF (Bits (128*64)))
      (dec : Bits (128*64) → Fin 128 → PMF (Signs 64)), reads enc dec := by
  let e : Fin 128 × Fin 64 ≃ Fin (128*64) := finProdFinEquiv
  refine ⟨fun w => PMF.pure (fun i => w (e.symm i).1 (e.symm i).2),
    fun b i => PMF.pure (fun j => b (e (i,j))), ?_⟩
  intro w i
  simp

end SpecAuditWitnesses

section Quadratic

variable {X : Type} [DecidableEq X] {K : ℕ} [NeZero K]

def total (z : X → ℝ) (s : Data X) := ∑ r ∈ s, z r.2

def mean (z : X → ℝ) (s : Data X) := total z s / s.card

def disaMean (K : ℕ) [NeZero K] (z : X → ℝ) (s : Data X) :=
  (∑ k : Fin K, mean z (shard s k)) / K

omit [DecidableEq X] in
theorem mean_spec (z : X → ℝ) (hz : ∀ x, |z x| ≤ 1) (s : Data X) :
    |mean z s| ≤ 1 ∧ s.card * mean z s = total z s := by
  by_cases hs : s.card = 0
  · rw [card_eq_zero.mp hs]; simp [mean, total]
  have hp : (0 : ℝ) < s.card := by exact_mod_cast Nat.pos_of_ne_zero hs
  unfold mean
  constructor
  · rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, one_mul]
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun r _ => hz r.2)).trans (by simp))
  · field_simp

theorem edit_change (z : X → ℝ) (hz : ∀ x, |z x| ≤ 1) (s : Data X) (u : Request X) :
    |total z (edit s u) - total z s| ≤ 1 ∧
    |((edit s u).card : ℝ) - s.card| ≤ 1 := by
  unfold total edit
  split
  · by_cases h : u.2 ∈ s
    · simp [insert_eq_of_mem h]
    · simp [sum_insert h, card_insert_of_notMem h, hz]
  · by_cases h : u.2 ∈ s
    · have he := sum_erase_add (f := fun r : ℕ × X => z r.2) s h
      have hc : ((s.erase u.2).card : ℝ) + 1 = s.card := by
        exact_mod_cast card_erase_add_one h
      rw [← he, ← hc]
      simp [hz]
    · simp [erase_eq_of_notMem h]

theorem total_change (z : X → ℝ) (hz : ∀ x, |z x| ≤ 1) (s : Data X)
    (us : List (Request X)) :
    |total z (us.foldl edit s) - total z s| ≤ us.length := by
  induction us generalizing s with
  | nil => simp
  | cons u us ih =>
    rw [List.foldl_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    exact (abs_sub_le _ (total z (edit s u)) _).trans
      (add_le_add (ih _) (edit_change z hz s u).1)

theorem load_drift (s : Data X) (us : List (Request X)) (q : ℕ) :
    (∑ k : Fin K, |(q : ℝ) - (shard (us.foldl edit s) k).card|) ≤
      (∑ k : Fin K, |(q : ℝ) - (shard s k).card|) + us.length := by
  induction us generalizing s with
  | nil => simp
  | cons u us ih =>
    rw [List.foldl_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_comm _ (1 : ℝ),
      ← add_assoc]
    refine (ih _).trans (add_le_add_left ?_ _)
    let j := bucket K u.2.1
    have hc (k : Fin K) :
        |(q : ℝ) - (shard (edit s u) k).card| ≤
          |(q : ℝ) - (shard s k).card| + if k = j then 1 else 0 := by
      by_cases h : k = j
      · subst k
        have hsh : shard (edit s u) j = edit (shard s j) u := by
          unfold shard edit
          split <;> simp [filter_insert, filter_erase, j]
        rw [ite_eq_left rfl, hsh]
        refine (abs_sub_le _ ((shard s j).card : ℝ) _).trans (by
          rw [abs_sub_comm ((shard s j).card : ℝ)]
          exact add_le_add le_rfl (edit_change (fun _ => 0) (by simp) _ u).2)
      · rw [ite_eq_right h, unchanged s u k h, add_zero]
    simpa [sum_add_distrib] using sum_le_sum (s := univ) (fun k _ => hc k)

omit [DecidableEq X] in
theorem total_split (z : X → ℝ) (s : Data X) :
    ∑ k : Fin K, total z (shard s k) = total z s := by
  simp only [total, shard, sum_filter]
  rw [sum_comm]
  simp

/-- Scalar quadratic ERM on each shard, including the empty-shard convention.
Adaptive corruption increases the root error by at most 2m/n. -/
theorem quadratic_disa (z : X → ℝ) (hz : ∀ x, |z x| ≤ 1) (s : Data X)
    (us : List (Request X)) {q : ℕ} (hq : 0 < q)
    (init : ∀ k : Fin K, (shard s k).card = q) (μ : ℝ) :
    (disaMean K z (us.foldl edit s) - μ)^2 / 2 ≤
      (total z s / (K*q : ℝ) - μ)^2 + (2 * us.length / (K*q : ℝ))^2 := by
  let t := us.foldl edit s
  have hK := NeZero.pos K
  have hd := load_drift (K := K) s us q
  simp only [init, sub_self, abs_zero, sum_const_zero, zero_add] at hd
  have he : |(K*q : ℝ) * disaMean K z t - total z t| ≤ us.length := by
    unfold disaMean
    rw [show (K*q : ℝ) * ((∑ k : Fin K, mean z (shard t k)) / K) =
      q * (∑ k : Fin K, mean z (shard t k)) by field_simp,
      ← total_split (K := K) z t, mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans hd)
    intro k _
    obtain ⟨hl, hm⟩ := mean_spec z hz (shard t k)
    rw [← hm, ← sub_mul, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hl
  have hp : 0 < (K*q : ℝ) := by positivity
  have h : |disaMean K z t - total z s / (K*q : ℝ)| ≤ 2 * us.length / (K*q : ℝ) := by
    rw [← mul_div_cancel_left₀ (disaMean K z t) hp.ne', ← sub_div, abs_div, abs_of_pos hp,
      two_mul]
    exact div_le_div_of_nonneg_right ((abs_sub_le _ (total z t) _).trans
      (add_le_add he (total_change z hz s us))) hp.le
  have hh := sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2
  change (disaMean K z t - μ)^2 / 2 ≤ _
  nlinarith [sq_nonneg (disaMean K z t - 2 * (total z s / (K*q : ℝ)) + μ)]

end Quadratic

section Population
variable {X : Type} [DecidableEq X] {K : ℕ} [NeZero K]

theorem equal_initial (x : ℕ → X) (q : ℕ) (k : Fin K) :
    (shard (initialData x (K*q)) k).card = q := by
  refine le_antisymm (initial_load x k le_rfl) ?_
  rw [← card_range q]
  apply card_le_card_of_injOn (fun i => (k.val + K*i, x (k.val + K*i)))
  · intro i hi
    have h := Nat.mul_le_mul_left K (mem_range.mp hi)
    rw [Nat.mul_succ] at h
    apply mem_filter.mpr
    refine ⟨mem_image.mpr ⟨_, mem_range.mpr ?_, rfl⟩, ?_⟩
    · rw [card_range]
      omega
    · apply Fin.ext
      exact (Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt k.isLt)
  · intro i _ j _ h
    exact Nat.eq_of_mul_eq_mul_left (NeZero.pos K) (Nat.add_left_cancel (congrArg Prod.fst h))

variable [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]

omit [DecidableEq X] in
theorem iid_mse {n : ℕ} (hn : 0 < n) (μ : Measure X) [IsProbabilityMeasure μ]
    (z : X → ℝ) (hz : ∀ x, |z x| ≤ 1) :
    (∫ x, ((∑ i, z (x i)) / n - ∫ y, z y ∂μ)^2 ∂Measure.pi (fun _ : Fin n => μ))
      ≤ 1 / (n : ℝ) := by
  let ν := Measure.pi (fun _ : Fin n => μ)
  let f (x : Fin n → X) := ∑ i, z (x i)
  have hm : Measurable z := measurable_of_finite z
  have hp : MemLp z 2 μ := MemLp.of_bound hm.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => by simpa using hz x)
  have hv : variance z μ ≤ 1 := by
    have h := variance_le_sq_of_bounded (a := -1) (b := 1)
      (Filter.Eventually.of_forall fun x => abs_le.mp (hz x)) hm.aemeasurable (μ := μ)
    norm_num at h
    exact h
  have hs : variance f ν ≤ n := by
    have h := variance_sum_pi (μ := fun _ : Fin n => μ) (X := fun _ => z) (fun _ => hp)
    have hf : f = ∑ i : Fin n, fun x : Fin n → X => z (x i) := by
      funext x; simp [f]
    rw [hf, h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) hv
  have he : (∫ x, f x ∂ν) = n * ∫ y, z y ∂μ := by
    have hi (i : Fin n) : (∫ x, z (x i) ∂ν) = ∫ y, z y ∂μ := by
      have h := integral_map (μ := ν) (measurable_pi_apply i).aemeasurable
        hm.aestronglyMeasurable
      rw [(measurePreserving_eval _ i).map_eq] at h
      exact h.symm
    unfold f
    rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
    simp [hi]
  rw [variance_eq_integral (measurable_of_finite f).aemeasurable, he] at hs
  have hdiv (x : Fin n → X) :
      ((∑ i, z (x i)) / n - ∫ y, z y ∂μ)^2 =
      (f x - n * ∫ y, z y ∂μ)^2 / (n : ℝ)^2 := by
    unfold f
    field_simp
  simp_rw [hdiv]
  rw [integral_div]
  refine (div_le_div_of_nonneg_right hs (sq_nonneg _)).trans ?_
  exact le_of_eq (by field_simp)

def indexed {n : ℕ} (x : Fin n → X) (fallback : X) (i : ℕ) :=
  if h : i < n then x ⟨i,h⟩ else fallback

/-- Finite population, iid training, arbitrary data-aware requests including
insertions. No load assumption on the updates is needed for this risk bound. -/
theorem adaptive_quadratic_risk {q m : ℕ} (hq : 0 < q)
    (μ : Measure X) [IsProbabilityMeasure μ] (z : X → ℝ) (hz : ∀ x, |z x| ≤ 1)
    (fallback : X) (adv : (Fin (K*q) → X) → List (Request X)) (budget : ∀ x, (adv x).length ≤ m) :
    (∫ x, (disaMean K z ((adv x).foldl edit (initialData (indexed x fallback) (K*q))) -
      ∫ y, z y ∂μ)^2 / 2 ∂Measure.pi (fun _ : Fin (K*q) => μ)) ≤
      1 / (K*q : ℝ) + (2 * m / (K*q : ℝ))^2 := by
  have hK := NeZero.pos K
  have h (x : Fin (K*q) → X) := quadratic_disa z hz _ (adv x) hq
    (equal_initial (K := K) (indexed x fallback) q) (∫ y, z y ∂μ)
  have he (x : Fin (K*q) → X) :
      total z (initialData (indexed x fallback) (K*q)) = ∑ i, z (x i) := by
    unfold total initialData
    rw [sum_image (by intro i _ j _ hij; exact congrArg Prod.fst hij), sum_range]
    simp [indexed]
  simp_rw [he] at h
  have hb (x : Fin (K*q) → X) :
      (2 * (adv x).length / (K*q : ℝ))^2 ≤ (2 * m / (K*q : ℝ))^2 := by
    gcongr; exact budget x
  have hi := integral_mono (μ := Measure.pi (fun _ : Fin (K*q) => μ))
    Integrable.of_finite Integrable.of_finite
    (fun x => (h x).trans (add_le_add le_rfl (hb x)))
  rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const, probReal_univ,
    one_smul] at hi
  have hm := iid_mse (Nat.mul_pos hK hq) μ z hz
  rw [Nat.cast_mul] at hm
  exact hi.trans (add_le_add hm le_rfl)

end Population

section Bootstrap
variable {n N m : ℕ} {X : Type} [DecidableEq X]

/-- Holes retain their external IDs. -/
def deletes (m : ℕ) (s t : Fin n → Option X) : Prop :=
  ∃ I : Finset (Fin n), I.card ≤ m ∧ t = fun i => if i ∈ I then none else s i

theorem common_of_hamming {x y : Fin n → Option X} (h : HammingDist x y ≤ m) :
    CommonSurvivors (deletes m) x y := by
  let I := univ.filter fun i => x i ≠ y i
  refine ⟨_, ⟨I,h,rfl⟩, I,h,?_⟩
  funext i
  by_cases hi : x i = y i <;> simp [I,hi]

theorem chain_split {D : Type} {rel : D → D → Prop} {a b : ℕ} {x y : D}
    (h : AdjChain rel (a+b) x y) : ∃ z, AdjChain rel a x z ∧ AdjChain rel b z y := by
  induction a generalizing x with
  | zero =>
    rw [zero_add] at h
    exact ⟨x,.refl _,h⟩
  | succ a ih =>
    rw [Nat.succ_add] at h
    cases h with
    | step hx ht =>
      obtain ⟨z,hz,hy⟩ := ih ht
      exact ⟨z,.step hx hz,hy⟩

theorem chain_length {x y : Fin n → Option X} {r : ℕ}
    (h : AdjChain HammingAdj r x y) : HammingDist x y ≤ r := by
  induction h with
  | refl => simp
  | step h _ ih =>
    rw [Nat.add_comm]
    exact (HammingDist_triangle _ _ _).trans (Nat.add_le_add h ih)

theorem deletion_groups {x y : Fin n → Option X} {r : ℕ}
    (h : HammingDist x y ≤ r*m) : AdjChain (CommonSurvivors (deletes m)) r x y := by
  induction r generalizing x with
  | zero =>
    simp at h
    subst x
    exact .refl _
  | succ r ih =>
    rw [Nat.succ_mul, Nat.add_comm] at h
    obtain ⟨z,hz,hy⟩ := chain_split (a := m) (b := r*m)
      (adjChain_hammingAdj_of_hammingDist_le h)
    exact .step (common_of_hamming (chain_length hz)) (ih (chain_length hy))

omit [DecidableEq X] in
theorem bootstrap_iid [MeasurableSpace X] (t : Fin N → X) (p : Measure (Fin N))
    [IsProbabilityMeasure p] :
    (Measure.pi (fun _ : Fin n => p)).map (fun j i => t (j i)) =
    Measure.pi (fun _ : Fin n => p.map t) :=
  Measure.pi_map_pi (f := fun _ => t) (fun _ => Measurable.of_discrete.aemeasurable)

/-- Conditional on the bootstrap indices, changing one population record
costs r groups whenever its multiplicity is at most r*m. -/
theorem bootstrap_privacy {base : (Fin n → Option X) → Measure Y}
    [∀ x, IsProbabilityMeasure (base x)] {ε δ : ℝ} (he : 0 ≤ ε) (hd : 0 ≤ δ)
    (cert : ∀ x z, deletes m x z → Certified (base x) (base z) ε δ)
    (t : Fin N → Option X) (i : Fin N) (v : Option X) (j : Fin n → Fin N)
    (r : ℕ) (mult : (univ.filter fun a => j a = i).card ≤ r*m) :
    EpsDeltaClose (base (t ∘ j)) (base (Function.update t i v ∘ j))
      (r * (2 * ε)) ((∑ k ∈ range r, Real.exp (k * (2 * ε))) * ((1 + Real.exp ε) * δ)) := by
  have dp := zero_update_dp he hd cert
  apply dp.2.2.2.group_privacy dp.2.2.1 r
  apply deletion_groups
  unfold HammingDist hammingDist
  refine (card_le_card ?_).trans mult
  intro a ha
  have h := (mem_filter.mp ha).2
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  by_contra hn
  exact h (by simp [Function.update_of_ne hn])

end Bootstrap

section ZeroRisk
open Real
variable {n m : ℕ}

theorem sparse_dist (x : Fin n → Bool) :
    (HammingDist (sparse true x) (sparse false x) : ℝ) = hits x := by
  unfold HammingDist hammingDist hits
  rw [← sum_boole]
  apply sum_congr rfl
  intro i _
  cases h : x i <;> simp [sparse, h]

def errorPair (base : (Fin n → Option Bool) → Measure Y) (e : Set Y)
    (x : Fin n → Bool) := 1 - (base (sparse true x)).real e + (base (sparse false x)).real e

/-- Scalar two-point population bound for zero-update. The sparse populations
put mass η on +1 or -1 and the rest at zero. -/
theorem zero_sparse_lower (μ : Measure Bool) [IsProbabilityMeasure μ]
    {base : (Fin n → Option Bool) → Measure Y} [∀ x, IsProbabilityMeasure (base x)]
    {ε δ : ℝ} (he : 0 ≤ ε) (hd : 0 ≤ δ)
    (cert : ∀ x z, deletes m x z → Certified (base x) (base z) ε δ)
    {e : Set Y} (hevent : MeasurableSet e) (r : ℕ) (hr : 0 < r*m)
    (hη : n * μ.real {true} ≤ (r*m : ℝ)/2)
    (hδ : (∑ k ∈ range r, exp (k * (2 * ε))) * ((1 + exp ε) * δ) ≤ 1/4) :
    exp (-(r * (2 * ε))) / 4 ≤
      ∫ x, errorPair base e x ∂Measure.pi (fun _ : Fin n => μ) := by
  let c := exp (r * (2 * ε))
  let a := (r*m : ℝ)
  have ha : 0 < a := by unfold a; exact_mod_cast hr
  have hc : 1 ≤ c := one_le_exp_iff.mpr (by positivity)
  have hl (x : Fin n → Bool) :
      3/4 - hits x / a ≤ c * errorPair base e x := by
    have hu : (base (sparse true x)).real e ≤ 1 := measureReal_le_one
    have hv : 0 ≤ (base (sparse false x)).real e := measureReal_nonneg
    have hh : 0 ≤ hits x := by rw [← sparse_dist]; positivity
    by_cases h : HammingDist (sparse true x) (sparse false x) ≤ r*m
    · have dp := zero_update_dp he hd cert
      have hdp := dp.2.2.2.group_privacy dp.2.2.1 r _ _ (deletion_groups h) e hevent
      have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _), ENNReal.ofReal_ne_top⟩)
        hdp
      rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
        ENNReal.ofReal_ne_top, ENNReal.toReal_mul, ENNReal.toReal_ofReal (exp_pos _).le,
        ENNReal.toReal_ofReal (by positivity)] at hreal
      unfold errorPair c
      unfold Measure.real at *
      unfold c at hc
      nlinarith [div_nonneg hh ha.le, mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hu)]
    · have hx : a ≤ hits x := by
        rw [← sparse_dist]; unfold a; exact_mod_cast le_of_not_ge h
      have hn : 0 ≤ errorPair base e x := add_nonneg (sub_nonneg.mpr hu) hv
      linarith [(le_div_iff₀ ha).mpr (show 1 * a ≤ hits x by simpa),
        mul_nonneg (zero_le_one.trans hc) hn]
  have hi := integral_mono (μ := Measure.pi (fun _ : Fin n => μ))
    Integrable.of_finite Integrable.of_finite hl
  rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_const, probReal_univ,
    one_smul, integral_div, hits_mean, integral_const_mul] at hi
  have hb : n * μ.real {true} / a ≤ 1/2 := (div_le_iff₀ ha).mpr (by unfold a; linarith)
  rw [exp_neg, ← one_div, div_div, div_le_iff₀ (by positivity)]
  unfold c at hi
  nlinarith

end ZeroRisk

section ScalarLoss
open Real
variable {n m : ℕ}

def clip (x : ℝ) := max (-1) (min 1 x)

/-- False selects linear excess risk on the clipped decision. True selects
the absolute residual of the Huber stationarity equation. -/
def scalarLoss (stationary : Bool) (η : ℝ) (x : ℝ) :=
  if stationary then |clip x - η| else η * (1 - clip x)

theorem scalar_sign (stationary : Bool) {η : ℝ} (hη : 0 ≤ η) (x : ℝ) :
    0 ≤ scalarLoss stationary η x ∧ (x ≤ 0 → η ≤ scalarLoss stationary η x) := by
  have hx : clip x ≤ 1 := max_le (by norm_num) (min_le_left _ _)
  have hn : x ≤ 0 → clip x ≤ 0 := fun h =>
    max_le (by norm_num) ((min_le_right _ _).trans h)
  cases stationary <;> simp only [scalarLoss, Bool.false_eq_true, ↓reduceIte]
  · exact ⟨mul_nonneg hη (by linarith), fun h => by nlinarith [hn h]⟩
  · exact ⟨abs_nonneg _, fun h => by linarith [hn h, neg_le_abs (clip x - η)]⟩

theorem scalar_integrable (stationary : Bool) {η : ℝ} (hη : 0 ≤ η)
    (P : Measure ℝ) [IsProbabilityMeasure P] (b : Bool) :
    Integrable (fun x => scalarLoss stationary η (signed x b)) P := by
  apply Integrable.of_bound _ (2*η+1)
  · apply Filter.Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (scalar_sign stationary hη _).1]
    have hlo : -1 ≤ clip (signed x b) := le_max_left _ _
    have hhi : clip (signed x b) ≤ 1 := max_le (by norm_num) (min_le_left _ _)
    unfold scalarLoss
    split
    · exact abs_le.mpr ⟨by linarith, by linarith⟩
    · nlinarith
  · cases b <;> cases stationary <;> simp only [scalarLoss, signed, Bool.false_eq_true,
      ↓reduceIte, clip] <;> fun_prop

def pairedRisk (stationary : Bool) (η : ℝ)
    (p : (Fin n → Option Bool) → Measure ℝ) (x : Fin n → Bool) :=
  (∫ y, scalarLoss stationary η y ∂p (sparse true x)) +
  (∫ y, scalarLoss stationary η (-y) ∂p (sparse false x))

theorem error_to_risk (stationary : Bool) {η : ℝ} (hη : 0 ≤ η)
    (p : (Fin n → Option Bool) → Measure ℝ) [∀ x, IsProbabilityMeasure (p x)]
    (x : Fin n → Bool) :
    η * errorPair p (Set.Ioi 0) x ≤ pairedRisk stationary η p x := by
  have he : MeasurableSet (Set.Ioi (0 : ℝ)) := measurableSet_Ioi
  have h (P : Measure ℝ) [IsProbabilityMeasure P] (b : Bool) (e : Set ℝ)
      (hm : MeasurableSet e) (hw : ∀ y ∈ e, signed y b ≤ 0) :
      η * P.real e ≤ ∫ y, scalarLoss stationary η (signed y b) ∂P := by
    rw [← integral_indicator_one hm, ← integral_const_mul]
    refine integral_mono (((integrable_const (1 : ℝ)).indicator hm).const_mul η)
      (scalar_integrable stationary hη P b) ?_
    intro y
    by_cases hy : y ∈ e
    · simpa [hy] using (scalar_sign stationary hη _).2 (hw y hy)
    · simpa [hy] using (scalar_sign stationary hη (signed y b)).1
  have hp := h (p (sparse true x)) true _ he.compl (by simp [signed])
  have hn := h (p (sparse false x)) false _ he (by
    intro y hy; exact neg_nonpos.mpr (le_of_lt hy))
  rw [measureReal_compl he, probReal_univ] at hp
  rw [errorPair, mul_add]
  exact add_le_add hp hn

theorem joint_scalar_risk (stationary : Bool) (μ : Measure Bool) [IsProbabilityMeasure μ]
    {law : (Fin n → Option Bool) → Measure (Fin m → ℝ)} {ε : ℝ}
    (dp : ProbPureDP law HammingAdj ε)
    (p : (Fin n → Option Bool) → Fin m → Measure ℝ) [∀ x i, IsProbabilityMeasure (p x i)]
    (hc : ∀ x, ConditionalRounds (law x) (p x) 0 0)
    (hη : n * μ.real {true} * ε ≤ √(m : ℝ)) :
    μ.real {true} * (m / 2 : ℝ) ≤
      ∫ x, ∑ i, pairedRisk stationary (μ.real {true}) (fun s => p s i) x
        ∂Measure.pi (fun _ : Fin n => μ) := by
  have h := joint_sparse_lower μ dp p hc (e := Set.Ioi 0) measurableSet_Ioi hη
  refine (mul_le_mul_of_nonneg_left h measureReal_nonneg).trans ?_
  rw [← integral_const_mul]
  refine integral_mono Integrable.of_finite Integrable.of_finite ?_
  intro x
  simp only [mistakes, mul_sum]
  exact sum_le_sum fun i _ => error_to_risk stationary measureReal_nonneg (fun s => p s i) x

theorem zero_scalar_risk (stationary : Bool) (μ : Measure Bool) [IsProbabilityMeasure μ]
    {base : (Fin n → Option Bool) → Measure ℝ} [∀ x, IsProbabilityMeasure (base x)]
    {ε δ : ℝ} (he : 0 ≤ ε) (hd : 0 ≤ δ)
    (cert : ∀ x z, deletes m x z → Certified (base x) (base z) ε δ)
    (r : ℕ) (hr : 0 < r*m) (hη : n * μ.real {true} ≤ (r*m : ℝ)/2)
    (hδ : (∑ k ∈ range r, exp (k * (2 * ε))) * ((1 + exp ε) * δ) ≤ 1/4) :
    μ.real {true} * (exp (-(r * (2 * ε))) / 4) ≤
      ∫ x, pairedRisk stationary (μ.real {true}) base x ∂Measure.pi (fun _ : Fin n => μ) := by
  have h := zero_sparse_lower μ he hd cert (e := Set.Ioi 0) measurableSet_Ioi r hr hη hδ
  refine (mul_le_mul_of_nonneg_left h measureReal_nonneg).trans ?_
  rw [← integral_const_mul]
  exact integral_mono Integrable.of_finite Integrable.of_finite
    (error_to_risk stationary measureReal_nonneg base)

end ScalarLoss

section Dyadic
variable {n N h : ℕ}

/-- Reverse the deletion order so the surviving leaves form a prefix of length t.
Slot zero at each level is a noise-only padding node. -/
def slot (l : ℕ) (t : Fin (N+1)) : Fin (N+1) :=
  if t.val / 2^l % 2 = 1 then
    ⟨t.val / 2^l, lt_of_le_of_lt (Nat.div_le_self _ _) t.isLt⟩ else 0

def nodeAt (l : ℕ) (i : Fin N) : Fin (N+1) :=
  ⟨i.val / 2^l + 1, Nat.succ_lt_succ (lt_of_le_of_lt (Nat.div_le_self _ _) i.isLt)⟩

theorem dyadic_step (l : ℕ) (i : Fin N) (t : Fin (N+1)) :
    (if nodeAt l i = slot l t then (1 : ℤ) else 0) +
      (if i.val / 2^(l+1) < t.val / 2^(l+1) then 1 else 0) =
    (if i.val / 2^l < t.val / 2^l then 1 else 0) := by
  rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  have he : nodeAt l i = slot l t ↔ i.val / 2^l + 1 = t.val / 2^l ∧ t.val / 2^l % 2 = 1 := by
    unfold slot nodeAt
    split <;> simp_all [Fin.ext_iff]
  simp only [he]
  generalize i.val / 2^l = a
  generalize t.val / 2^l = b
  split_ifs <;> omega

theorem dyadic_cover (i : Fin N) (t : Fin (N+1)) (height : N < 2^h) :
    (∑ l : Fin h, if nodeAt l i = slot l t then (1 : ℤ) else 0) =
      if i.val < t.val then 1 else 0 := by
  have he (r : ℕ) :
      (∑ l ∈ range r, if nodeAt l i = slot l t then (1 : ℤ) else 0) +
      (if i.val / 2^r < t.val / 2^r then 1 else 0) =
      if i.val < t.val then 1 else 0 := by
    induction r with
    | zero => simp
    | succ r ih => rw [sum_range_succ, add_assoc, dyadic_step, ih]
  have ht := Nat.div_eq_of_lt (show t.val < 2^h by omega)
  simpa only [sum_range, ht, Nat.not_lt_zero, ↓reduceIte, add_zero] using he h

def nodeSum (leaf : Fin n → Fin N) (l : ℕ) (j : Fin (N+1)) (x : Fin n → ℤ) :=
  ∑ i, if nodeAt l (leaf i) = j then x i else 0

def survivorSum (leaf : Fin n → Fin N) (x : Fin n → ℤ) (t : Fin (N+1)) :=
  ∑ i, if (leaf i).val < t.val then x i else 0

theorem dyadic_sum (leaf : Fin n → Fin N) (x : Fin n → ℤ) (t : Fin (N+1))
    (height : N < 2^h) :
    ∑ l : Fin h, nodeSum leaf l (slot l t) x = survivorSum leaf x t := by
  unfold nodeSum survivorSum
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  have he := congrArg (fun z : ℤ => z * x i) (dyadic_cover (leaf i) t height)
  simpa only [sum_mul, ite_mul, one_mul, zero_mul] using he

def replaceOne (x y : Fin n → ℤ) :=
  ∃ i, |x i - y i| ≤ 2 ∧ ∀ j, j ≠ i → x j = y j

variable {ε : ℝ} (hε : 0 < ε)

def noisyNode (z : ℤ) := (discLapMech id 2 (by decide) ε hε z).toMeasure

instance node_probability (z : ℤ) : IsProbabilityMeasure (noisyNode hε z) := by
  unfold noisyNode; infer_instance

def noisyLevel (leaf : Fin n → Fin N) (l : ℕ) (x : Fin n → ℤ) :=
  Measure.pi (fun j => noisyNode hε (nodeSum leaf l j x))

instance level_probability (leaf : Fin n → Fin N) (l : ℕ) (x : Fin n → ℤ) :
    IsProbabilityMeasure (noisyLevel hε leaf l x) := by
  unfold noisyLevel; infer_instance

theorem private_level (leaf : Fin n → Fin N) (l : ℕ) :
    PureDP (noisyLevel hε leaf l) replaceOne ε := by
  apply PureDP.parallel_pi (AdjB := fun _ a b => |a - b| ≤ (2 : ℤ))
    (fun j => nodeSum leaf l j) _ (fun _ => noisyNode hε) hε.le
  · intro j
    exact discLapMech_pureDP (q := id) (Δ := 2) (by decide) hε (fun _ _ h => h)
  · rintro x y ⟨i,hi,rest⟩
    right
    refine ⟨nodeAt l (leaf i), ?_, ?_⟩
    · unfold nodeSum
      rw [← sum_sub_distrib, sum_eq_single i]
      · simpa using hi
      · intro j _ hj; simp [rest j hj]
      · simp
    · intro k hk
      apply sum_congr rfl
      intro j _
      by_cases hj : j = i
      · subst j; simp [Ne.symm hk]
      · rw [rest j hj]

def noisyTree (h : ℕ) (leaf : Fin n → Fin N) (x : Fin n → ℤ) :=
  Measure.pi (fun l : Fin h => noisyLevel hε leaf l x)

instance tree_probability (leaf : Fin n → Fin N) (x : Fin n → ℤ) :
    IsProbabilityMeasure (noisyTree hε h leaf x) := by
  unfold noisyTree; infer_instance

def releases (z : Fin h → Fin (N+1) → ℤ) (t : Fin (N+1)) :=
  ∑ l, z l (slot l t)

theorem padded_tree_private (h : ℕ) (leaf : Fin n → Fin N) :
    ProbPureDP (fun x => (noisyTree hε h leaf x).map releases) replaceOne (h * ε) := by
  have hm : Measurable (releases (N := N) (h := h)) := measurable_of_countable _
  have hp := PureDP.pi_comp (M := fun l : Fin h => noisyLevel hε leaf l)
    (ε := fun _ => ε) (fun l => private_level hε leaf l)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hp
  exact ⟨fun _ => inferInstance, by positivity,
    hp.postprocess_map hm⟩

def noiseLaw := (discLapPMF (ε / (2 : ℕ)) (div_pos hε (by norm_num))).toMeasure

instance noise_probability : IsProbabilityMeasure (noiseLaw hε) := by
  unfold noiseLaw; infer_instance

def paddedFresh (h : ℕ) (s : ℤ) :=
  (Measure.pi (fun _ : Fin h => noiseLaw hε)).map (fun v => s + ∑ l, v l)

theorem padded_tree_marginal (leaf : Fin n → Fin N) (x : Fin n → ℤ)
    (t : Fin (N+1)) (height : N < 2^h) :
    Certified (((noisyTree hε h leaf x).map releases).map (Function.eval t))
      (paddedFresh hε h (survivorSum leaf x t)) 0 0 := by
  let pick (l : Fin h) := Function.eval (β := fun _ : Fin (N+1) => ℤ) (slot l t)
  let a (l : Fin h) := nodeSum leaf l (slot l t) x
  let shift (l : Fin h) (v : ℤ) := a l + v
  let addAll (v : Fin h → ℤ) := ∑ l, v l
  have hp (l : Fin h) : (noisyLevel hε leaf l x).map (pick l) = noisyNode hε (a l) :=
    (measurePreserving_eval _ _).map_eq
  have hs (l : Fin h) : (noiseLaw hε).map (shift l) = noisyNode hε (a l) := by
    unfold noisyNode discLapMech
    rw [pmf_map_toMeasure]
    rfl
  have he : (noisyTree hε h leaf x).map (fun z l => pick l (z l)) =
      (Measure.pi (fun _ : Fin h => noiseLaw hε)).map (fun z l => shift l (z l)) := by
    unfold noisyTree
    rw [Measure.pi_map_pi (f := pick) (fun l => (measurable_of_countable _).aemeasurable),
      Measure.pi_map_pi (f := shift) (fun l => (measurable_of_countable _).aemeasurable)]
    simp_rw [hp, hs]
  have hm := congrArg (Measure.map addAll) he
  rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _)] at hm
  have hf : addAll ∘ (fun (z : Fin h → ℤ) l => shift l (z l)) =
      (fun z => survivorSum leaf x t + ∑ l, z l) := by
    funext z
    simp only [Function.comp_def, addAll, shift, a, sum_add_distrib, dyadic_sum leaf x t height]
  rw [hf] at hm
  rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  change Certified ((noisyTree hε h leaf x).map (addAll ∘ (fun (z : Fin h → Fin (N+1) → ℤ) l => pick l (z l)))) _ 0 0
  rw [hm]
  unfold paddedFresh
  exact certified_self _

end Dyadic

section MaxShard
variable {K : ℕ} [NeZero K] {X W : Type}

def largest (K : ℕ) [NeZero K] (s : Data X) : Fin K :=
  Classical.choose (exists_max_image univ (fun k : Fin K => (shard s k).card) univ_nonempty)

def maxRelease (st : State K X W) := st.2 (largest K st.1)

theorem largest_size (s : Data X) :
    s.card ≤ K * (shard s (largest K s)).card := by
  have hh := (Classical.choose_spec
    (exists_max_image univ (fun k : Fin K => (shard s k).card) univ_nonempty)).2
  have ht := total_split (K := K) (fun _ => 1) s
  simp only [total, sum_const, nsmul_eq_mul, mul_one] at ht
  have h : (∑ k : Fin K, (shard s k).card) = s.card := by exact_mod_cast ht
  rw [← h]
  simpa using sum_le_sum (s := univ) (fun k hk =>
    show (shard s k).card ≤ (shard s (largest K s)).card from hh k hk)

variable [DecidableEq X]

theorem max_shard_exact {H : Type} [MeasurableSpace (State K X W × W)]
    (solve : Data X → W) (initial : H → Data X) (requests : H → List (Request X)) :
    Conditional (fun h =>
      let st := (requests h).foldl (update solve) (train solve K (initial h))
      Measure.dirac (st, maxRelease st))
      (fun h =>
      let st := train solve K ((requests h).foldl edit (initial h))
      Measure.dirac (st, maxRelease st)) 0 0 :=
  disa_conditional solve maxRelease initial requests

theorem max_shard_load (x : ℕ → X) {n q b : ℕ} (hn : n ≤ K*q)
    (us : List (Request X)) (hb : ∀ k : Fin K, arrivals k us ≤ b) :
    let s := us.foldl edit (initialData x n)
    (shard s (largest K s)).card ≤ q + b := by
  intro s
  exact (load_bound _ _ _).trans (Nat.add_le_add (initial_load _ _ hn) (hb _))

end MaxShard


namespace StorageProblem
open Real
variable {n m k T B : ℕ}

def slope (x : ℝ) := if x ≤ 0 then 0 else
  if x < 1/4 then 48*x^2 - 128*x^3 else 1

def curve (x : ℝ) := if x ≤ 0 then 0 else
  if x < 1/4 then 96*x*(1-4*x) else 0

private theorem joinPieces {f g : ℝ → ℝ} {a b c : ℝ}
    (hf : HasDerivAt f c a) (hg : HasDerivAt g c a)
    (he : a = b → f a = g a) :
    HasDerivAt (fun x => if x ≤ b then f x else g x) c a := by
  rcases lt_trichotomy a b with h|h|h
  · exact hf.congr_of_eventuallyEq ((gt_mem_nhds h).mono fun x hx => ite_eq_left (le_of_lt hx))
  · subst b
    rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := a)]
    apply HasDerivWithinAt.union
    · exact hf.hasDerivWithinAt.congr (fun _ hx => ite_eq_left hx) (ite_eq_left le_rfl)
    · apply hg.hasDerivWithinAt.congr
      · intro x hx
        split
        · rw [le_antisymm ‹x ≤ a› hx, he rfl]
        · rfl
      · simp [he rfl]
  · exact hg.congr_of_eventuallyEq ((lt_mem_nhds h).mono fun x hx => ite_eq_right (not_le.mpr hx))

private theorem glue {f g h f' g' h' : ℝ → ℝ}
    (df : ∀ x, HasDerivAt f (f' x) x)
    (dg : ∀ x, HasDerivAt g (g' x) x)
    (dh : ∀ x, HasDerivAt h (h' x) x)
    (e : f 0 = g 0) (e' : f' 0 = g' 0)
    (d : g (1/4) = h (1/4)) (d' : g' (1/4) = h' (1/4)) (a : ℝ) :
    HasDerivAt (fun x => if x ≤ 0 then f x else if x < 1/4 then g x else h x)
      (if a ≤ 0 then f' a else if a < 1/4 then g' a else h' a) a := by
  have mid (x : ℝ) : HasDerivAt (fun t => if t < 1/4 then g t else h t)
      (if x < 1/4 then g' x else h' x) x := by
    rcases lt_trichotomy x (1/4) with hx|hx|hx
    · rw [ite_eq_left hx]
      exact (dg x).congr_of_eventuallyEq ((gt_mem_nhds hx).mono fun _ ht => ite_eq_left ht)
    · subst x
      rw [ite_eq_right (lt_irrefl _), ← d']
      have q := joinPieces (b := 1/4) (dg (1/4)) ((dh (1/4)).congr_deriv d'.symm) (fun _ => d)
      convert q using 1
      funext t
      rcases lt_trichotomy t (1/4) with ht|ht|ht
      · simp only [ite_eq_left, ht, ht.le]
      · subst t; rw [ite_eq_right (lt_irrefl _), ite_eq_left le_rfl, d]
      · simp only [ht.not_ge, ht.not_gt]
    · rw [ite_eq_right hx.not_gt]
      exact (dh x).congr_of_eventuallyEq ((lt_mem_nhds hx).mono fun _ ht =>
        ite_eq_right (not_lt.mpr (le_of_lt ht)))
  rcases lt_trichotomy a 0 with ha|ha|ha
  · rw [ite_eq_left ha.le]
    exact (df a).congr_of_eventuallyEq ((gt_mem_nhds ha).mono fun _ ht => ite_eq_left (le_of_lt ht))
  · subst a
    rw [ite_eq_left le_rfl]
    apply joinPieces (df 0) ((mid 0).congr_deriv (by norm_num [e']))
    norm_num [e]
  · rw [ite_eq_right ha.not_ge]
    exact (mid a).congr_of_eventuallyEq ((lt_mem_nhds ha).mono fun _ ht => ite_eq_right (not_le.mpr ht))

theorem gate_deriv (x : ℝ) : HasDerivAt gate (slope x) x := by
  refine glue (f' := fun _ => 0) (g' := fun t => 48*t^2 - 128*t^3) (h' := fun _ => 1)
    (fun t => hasDerivAt_const t 0) (g := fun t => 16*t^3 - 32*t^4)
    (fun t => ?_) (fun t => (hasDerivAt_id' t).sub_const (1/8)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) x
  convert (((hasDerivAt_id' t).fun_pow 3).const_mul 16).fun_sub
    (((hasDerivAt_id' t).fun_pow 4).const_mul 32) using 1
  norm_num
  ring

theorem slope_deriv (x : ℝ) : HasDerivAt slope (curve x) x := by
  refine glue (f' := fun _ => 0) (g' := fun t => 96*t*(1-4*t)) (h' := fun _ => 0)
    (fun t => hasDerivAt_const t 0) (g := fun t => 48*t^2 - 128*t^3)
    (fun t => ?_) (fun t => hasDerivAt_const t 1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) x
  convert (((hasDerivAt_id' t).fun_pow 2).const_mul 48).fun_sub
    (((hasDerivAt_id' t).fun_pow 3).const_mul 128) using 1
  norm_num
  ring

theorem curve_bounds (x : ℝ) : 0 ≤ curve x ∧ curve x ≤ 6 := by
  unfold curve
  split
  · norm_num
  split
  · constructor <;> nlinarith [sq_nonneg (8*x-1)]
  · norm_num

theorem gate_convex : ConvexOn ℝ Set.univ gate := by
  have e : deriv gate = slope := funext fun x => (gate_deriv x).deriv
  apply convexOn_univ_of_deriv2_nonneg (fun x => (gate_deriv x).differentiableAt)
  · rw [e]; exact fun x => (slope_deriv x).differentiableAt
  · intro x
    rw [Function.iterate_succ_apply, Function.iterate_one, e, (slope_deriv x).deriv]
    exact (curve_bounds x).1

theorem curve_lip (x y : ℝ) : |curve x - curve y| ≤ 96 * |x-y| := by
  let c (t : ℝ) := max (1/4 - max t 0) 0
  have eq (t : ℝ) : curve t = 96*c t*(1-4*c t) := by
    unfold curve c
    split
    · rw [max_eq_right ‹t ≤ 0›, max_eq_left (by norm_num)]; ring
    · rw [max_eq_left (show 0 ≤ t by linarith)]
      split
      · rw [max_eq_left (by linarith)]; ring
      · rw [max_eq_right (by linarith)]; ring
  have b (t : ℝ) : 0 ≤ c t ∧ c t ≤ 1/4 :=
    ⟨le_max_right _ _, max_le (sub_le_self _ (le_max_right _ _)) (by norm_num)⟩
  have h : |c x-c y| ≤ |x-y| := by
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [sub_sub_sub_cancel_left, abs_sub_comm]
    exact abs_max_sub_max_le_abs _ _ _
  rw [eq, eq, show 96*c x*(1-4*c x)-96*c y*(1-4*c y) =
    96*(c x-c y)*(1-4*(c x+c y)) by ring, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<96)]
  exact (mul_le_of_le_one_right (by positivity) (abs_le.mpr (by constructor <;>
    linarith [(b x).1,(b x).2,(b y).1,(b y).2]))).trans (by gcongr)

abbrev Vec (k : ℕ) := Fin k → ℝ
abbrev Plane (k : ℕ) := Vec k × Vec k
def energy (x : Vec k) := ∑ j, x j ^ 2
abbrev Point (k : ℕ) := {p : Plane k // energy p.1 ≤ 1 ∧ energy p.2 ≤ 1}
abbrev Tag (T : ℕ) := Fin T × Option (Option (Fin 8))
abbrev Record (k T : ℕ) := Fin T × Option (Option (Signs k))

def positive (i : Fin T) : Tag T := (i, none)
abbrev Other (i : Fin T) := {a : Tag T // a ≠ positive i}

instance (i : Fin T) : Nonempty (Other i) := ⟨⟨(i,some none), by simp [positive]⟩⟩

def recordOf (w : Blocks k T) (a : Tag T) : Record k T :=
  (a.1, a.2.map (Option.map fun _ => w a.1))

def dotSign (w : Signs k) (v : Vec k) := correlation id w v

def loss (h : T ≤ k) (z : Record k T) (p : Plane k) : ℝ :=
  let x := p.1 (Fin.castLE h z.1)
  match z.2 with
  | none => x
  | some none => -x
  | some (some w) => gate (x - 1/2 - dotSign w p.2 / 4) / 8

theorem dot_bound (hk : 0 < k) (w : Signs k) (v : Vec k) :
    dotSign w v ^ 2 ≤ energy v := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin k => (1 : ℝ))
    (fun j => signed (v j) (w j))
  have hs (j : Fin k) : signed (v j) (w j) ^ 2 = v j ^ 2 := by
    unfold signed; split <;> ring
  simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, hs] at h
  unfold dotSign correlation energy
  rw [div_pow, sq_sqrt (Nat.cast_nonneg _), div_le_iff₀ (by positivity), mul_comm]
  exact h

theorem dot_range (hk : 0 < k) (w : Signs k) (p : Point k) :
    -1 ≤ dotSign w p.val.2 ∧ dotSign w p.val.2 ≤ 1 := by
  have h := (dot_bound hk w _).trans p.property.2
  constructor <;> nlinarith

def unitSign (w : Signs k) (j : Fin k) := signed (1 / √(k : ℝ)) (w j)

theorem unitSign_spec (hk : 0 < k) (w : Signs k) :
    energy (unitSign w) = 1 ∧ dotSign w (unitSign w) = 1 := by
  have a (j : Fin k) : unitSign w j ^ 2 = 1 / (k : ℝ) := by
    unfold unitSign signed
    split <;> simp [sq_sqrt]
  have b (j : Fin k) : signed (unitSign w j) (w j) = 1 / √(k : ℝ) := by
    simp [unitSign, signed]; split <;> simp
  simp only [energy, dotSign, correlation, id_eq, a, b, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← mul_div_assoc, mul_one, div_div, mul_self_sqrt
    (Nat.cast_nonneg _), div_self (by positivity : (k : ℝ) ≠ 0), and_self]

def best (h : T ≤ k) (i : Fin T) (w : Signs k) : Point k :=
  ⟨(fun j => if j = i.castLE h then 1 else 0, unitSign w), by
    constructor
    · simp [energy, ite_pow]
    · exact (unitSign_spec (by have := i.isLt; omega) w).1.le⟩

def uniform (A : Type) [Fintype A] [Nonempty A] : PMF A :=
  PMF.ofFintype (fun _ => (Fintype.card A : ℝ≥0∞)⁻¹) (by
    simp [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
      (ENNReal.natCast_ne_top _)])

theorem uniform_avg {A : Type} [Fintype A] [Nonempty A] (f : A → ℝ) :
    avg (uniform A) f = (∑ x, f x) / Fintype.card A := by
  simp [avg, uniform, ← mul_sum, div_eq_inv_mul]

def population (h : T ≤ k) (w : Blocks k T) (i : Fin T) (p : Point k) :=
  avg (uniform (Other i)) fun a => loss h (recordOf w a.val) p.val

theorem population_eq (h : T ≤ k) (w : Blocks k T) (i : Fin T) (p : Point k) :
    population h w i p =
      (-p.val.1 (i.castLE h) + ∑ j, gate (p.val.1 (j.castLE h) - 1/2 -
        dotSign (w j) p.val.2 / 4)) / (10*T-1 : ℝ) := by
  let f (a : Tag T) := loss h (recordOf w a) p.val
  have card : (Fintype.card (Other i) : ℝ) = 10*T-1 := by
    change (Fintype.card {a : Tag T // ¬ a = positive i} : ℝ) = _
    rw [Fintype.card_subtype_compl]
    simp [Tag]
    rw [Nat.cast_sub (by have := i.isLt; omega)]
    push_cast
    ring
  have s := Fintype.sum_subtype_add_sum_subtype (fun a => a = positive i) f
  simp only [Fintype.sum_prod_type] at s
  have a : (∑ x : Other i, f x.val) = (∑ j, ∑ t, f (j,t)) - f (positive i) := by
    apply eq_sub_of_add_eq'
    convert s using 2
    simp
  rw [population, uniform_avg, card]
  congr 1
  change (∑ x : Other i, f x.val) = _
  rw [a, sub_eq_neg_add]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  simp [Fintype.sum_option, f, loss, recordOf]
  ring

/-- Unit directions for the Euclidean product metric. -/
def short (p : Plane k) := energy p.1 + energy p.2 ≤ 1

/-- Operator bounds written on arbitrary unit directions. The first and
second variations are differentiated along independent affine lines. -/
def Regular (f : Plane k → ℝ) :=
  ConvexOn ℝ Set.univ f ∧
  ∃ (G : Plane k → Plane k → ℝ) (H : Plane k → Plane k → Plane k → ℝ),
    (∀ p u, HasDerivAt (fun t : ℝ => f (p + t • u)) (G p u) 0) ∧
    (∀ p u v, HasDerivAt (fun t : ℝ => G (p + t • v) u) (H p u v) 0) ∧
    (∀ p u, short u → |G p u| ≤ 1) ∧
    (∀ p u v, short u → short v → |H p u v| ≤ 1) ∧
    (∀ p u v z (t : ℝ), short u → short v → short z →
      |H (p + t • z) u v - H p u v| ≤ 14 * |t|)

theorem slope_bound (x : ℝ) : |slope x| ≤ 1 := by
  unfold slope
  split
  · norm_num
  split
  · rw [abs_le]
    constructor
    · nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 48-128*x by linarith)]
    · nlinarith [mul_nonneg (sq_nonneg (1-4*x)) (show 0 ≤ 1+8*x by linarith)]
  · norm_num

theorem coord_bound (v : Plane k) (hv : short v) (j : Fin k) : |v.1 j| ≤ 1 := by
  have b : v.1 j ^ 2 ≤ energy v.1 :=
    single_le_sum (f := fun i => v.1 i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ _)
  have e : 0 ≤ energy v.2 := sum_nonneg fun _ _ => sq_nonneg _
  unfold short at hv
  rw [abs_le]; constructor <;> nlinarith

private theorem selector_regular (j : Fin k) (c : ℝ) (hc : |c| ≤ 1) :
    Regular (fun p : Plane k => c * p.1 j) := by
  refine ⟨⟨convex_univ, ?_⟩, fun _ u => c*u.1 j, fun _ _ _ => 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro p _ q _ a b _ _ _
    simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact le_of_eq (by ring)
  · intro p u
    simpa [mul_one] using ((((hasDerivAt_id' (0:ℝ)).mul_const (u.1 j)).const_add
      (p.1 j)).const_mul c)
  · intro p u v; exact hasDerivAt_const _ _
  · intro p u hu
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans (coord_bound u hu j)
  · intros; norm_num
  · intros; simp

def linearPart (j : Fin k) (w : Signs k) (p : Plane k) := p.1 j - dotSign w p.2 / 4

theorem linearPart_add (j : Fin k) (w : Signs k) (x y : Plane k) (a b : ℝ) :
    linearPart j w (a • x + b • y) = a * linearPart j w x + b * linearPart j w y := by
  have e (i : Fin k) : signed (a*x.2 i+b*y.2 i) (w i) =
      a*signed (x.2 i) (w i) + b*signed (y.2 i) (w i) := by
    unfold signed; split <;> ring
  simp only [linearPart, dotSign, correlation, id_eq, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e,
    sum_add_distrib, ← mul_sum]
  ring

theorem linearPart_bound (j : Fin k) (w : Signs k) (p : Plane k) (hp : short p) :
    |linearPart j w p| ≤ 1.04 := by
  have b : p.1 j ^ 2 ≤ energy p.1 :=
    single_le_sum (f := fun i => p.1 i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ _)
  have a := dot_bound (Nat.zero_lt_of_lt j.isLt) w p.2
  unfold short at hp
  unfold linearPart
  have q : (p.1 j - dotSign w p.2 / 4)^2 ≤ 17/16 := by
    nlinarith [sq_nonneg (p.1 j + 4*dotSign w p.2)]
  rw [abs_le]; constructor <;> nlinarith

theorem payload_regular (j : Fin k) (w : Signs k) :
    Regular (fun p => gate (linearPart j w p - 1/2) / 8) := by
  let l := linearPart j w
  have step (p u : Plane k) (t : ℝ) : l (p + t • u) = l p + t*l u := by
    simpa [l] using linearPart_add j w p u 1 t
  have der (p u : Plane k) : HasDerivAt (fun t : ℝ => l (p + t • u) - 1/2) (l u) 0 := by
    simp_rw [step]
    simpa using ((((hasDerivAt_id' (0:ℝ)).mul_const (l u)).const_add (l p)).sub_const (1/2))
  refine ⟨⟨convex_univ, ?_⟩, fun p u => slope (l p-1/2)*l u/8,
    fun p u v => curve (l p-1/2)*l v*l u/8, ?_, ?_, ?_, ?_, ?_⟩
  · intro p _ q _ a b ha hb hab
    have g := gate_convex.2 (Set.mem_univ (l p-1/2)) (Set.mem_univ (l q-1/2)) ha hb hab
    simp only [smul_eq_mul] at g ⊢
    rw [linearPart_add, show a * linearPart j w p + b * linearPart j w q - 1/2 =
      a*(l p-1/2)+b*(l q-1/2) by unfold l; linarith]
    linarith
  · intro p u
    simpa [Function.comp_def, l] using ((gate_deriv _).comp 0 (der p u)).div_const 8
  · intro p u v
    simpa [Function.comp_def] using (((slope_deriv _).comp 0 (der p v)).mul_const (l u)).div_const 8
  · intro p u hu
    rw [abs_div, abs_mul]
    exact (div_le_div_of_nonneg_right (mul_le_mul (slope_bound _) (linearPart_bound j w u hu)
      (abs_nonneg _) (by norm_num)) (abs_nonneg _)).trans (by norm_num)
  · intro p u v hu hv
    rw [abs_div, abs_mul, abs_mul, abs_of_nonneg (curve_bounds _).1]
    have h := (curve_bounds (l p-1/2)).2
    calc
      _ ≤ 6 * 1.04 * 1.04 / |(8:ℝ)| := by
        gcongr
        · exact linearPart_bound j w v hv
        · exact linearPart_bound j w u hu
      _ ≤ _ := by norm_num
  · intro p u v z t hu hv hz
    rw [← sub_div, ← sub_mul, ← sub_mul, abs_div, abs_mul, abs_mul]
    have r := curve_lip (l (p+t • z)-1/2) (l p-1/2)
    rw [sub_sub_sub_cancel_right, step, add_sub_cancel_left, abs_mul] at r
    calc
      _ ≤ 96 * (|t| * 1.04) * 1.04 * 1.04 / |(8:ℝ)| := by
        have r' := r.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (linearPart_bound j w z hz) (abs_nonneg t)) (by norm_num))
        rw [step]
        gcongr
        · exact linearPart_bound j w v hv
        · exact linearPart_bound j w u hu
      _ ≤ _ := by rw [abs_of_pos (by norm_num : (0:ℝ)<8)]; linarith [abs_nonneg t]

theorem smooth_convex_loss (h : T ≤ k) (z : Record k T) : Regular (loss h z) := by
  obtain ⟨i, _ | (_ | w)⟩ := z
  · unfold loss; simpa using selector_regular (i.castLE h) 1 (by norm_num)
  · unfold loss; simpa using selector_regular (i.castLE h) (-1) (by norm_num)
  · unfold loss; simpa [linearPart, sub_right_comm] using payload_regular (i.castLE h) w

theorem projected_sum (hk : 0 < k) (w : Blocks k T) (i : Fin T) (v : Vec k)
    (hv : energy v ≤ 1) :
    (∑ j, gate ((if j = i then 1 else 0) - 1/2 - dotSign (w j) v / 4)) =
    1/8 + (1 - dotSign (w i) v)/4 := by
  have b (j : Fin T) := (dot_bound hk (w j) v).trans hv
  rw [sum_eq_single i]
  · rw [ite_eq_left rfl, gate, ite_eq_right (by nlinarith [b i]),
      ite_eq_right (by nlinarith [b i])]
    ring
  · intro j _ hj
    rw [ite_eq_right hj, gate, ite_eq_left (by nlinarith [b j])]
  · simp

theorem population_min (h : T ≤ k) (w : Blocks k T) (i : Fin T) :
    population h w i (best h i (w i)) = (-7/8) / (10*T-1 : ℝ) := by
  have hk : 0 < k := (Nat.zero_lt_of_lt i.isLt).trans_le h
  rw [population_eq]
  have e (j : Fin T) : (best h i (w i)).val.1 (j.castLE h) =
      if j = i then 1 else 0 := by simp [best, Fin.ext_iff]
  simp only [e, ite_eq_left, projected_sum hk w i _ (best h i (w i)).property.2]
  change (-1 + (1/8 + (1 - dotSign (w i) (unitSign (w i)))/4)) / _ = _
  rw [(unitSign_spec hk _).2]
  ring

def excess (h : T ≤ k) (w : Blocks k T) (i : Fin T) (p : Point k) :=
  population h w i p - population h w i (best h i (w i))

theorem population_gap (h : T ≤ k) (w : Blocks k T) (i : Fin T) (p : Point k) :
    0 ≤ excess h w i p ∧
    (1-dotSign (w i) p.val.2)/4 ≤ excess h w i p * (10*T-1 : ℝ) := by
  have ht : (1:ℝ) ≤ T := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have hd : (0:ℝ) < 10*T-1 := by linarith
  have s := (gate_support (p.val.1 (i.castLE h) - 1/2 - dotSign (w i) p.val.2 / 4)).2.trans
    (single_le_sum (f := fun j => gate (p.val.1 (j.castLE h) - 1/2 -
      dotSign (w j) p.val.2 / 4)) (fun _ _ => (gate_support _).1) (mem_univ i))
  have g : (1-dotSign (w i) p.val.2)/4 ≤ excess h w i p * (10*T-1 : ℝ) := by
    rw [excess, population_min, population_eq, ← sub_div, div_mul_cancel₀ _ hd.ne']
    linarith
  exact ⟨nonneg_of_mul_nonneg_left ((show 0 ≤ (1-dotSign (w i) p.val.2)/4 by
    linarith [(dot_range ((Nat.zero_lt_of_lt i.isLt).trans_le h) (w i) p).2]).trans g) hd, g⟩

variable {A : Type}

def axis (q : Fin T × A) (j : Fin T) : ℝ := if j = q.1 then 1 else 0
def readY (out : A → Point k) (q : Fin T × A) := (out q.2).val.2

theorem projection_bridge (h : T ≤ k) (w : Blocks k T) (i : Fin T)
    (out : A → Point k) (y : A) :
    selectorRisk axis (readY out) w i (i,y) ≤ 9/16 * excess h w i (out y) ∧
    T * selectorRisk axis (readY out) w i (i,y) ≤ 1/32 := by
  have hk := (Nat.zero_lt_of_lt i.isLt).trans_le h
  have ht : (1:ℝ) ≤ T := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have hd : (0:ℝ) < 3*T-1 := by linarith
  have g := population_gap h w i (out y)
  have e : selectorRisk axis (readY out) w i (i,y) =
      ((1-dotSign (w i) (out y).val.2)/32) / (3*T-1 : ℝ) := by
    unfold selectorRisk
    change (-(if i = i then (1:ℝ) else 0) + (∑ j, gate ((if j = i then 1 else 0) -
      1/2 - dotSign (w j) (out y).val.2 / 4)) / 8 + 63/64) / _ = _
    rw [projected_sum hk w i _ (out y).property.2, ite_eq_left rfl]
    ring
  rw [e, div_le_iff₀ hd, ← mul_div_assoc, div_le_iff₀ hd]
  constructor
  · nlinarith [g.2, mul_nonneg g.1 (sub_nonneg.mpr ht)]
  · nlinarith [mul_le_mul_of_nonneg_left (dot_range hk (w i) (out y)).1 (Nat.cast_nonneg T)]

theorem iid_product [Fintype A] [Nonempty A] (f : Fin n → A → ℝ) :
    avg (uniform (Fin n → A)) (fun s => ∏ j, f j (s j)) =
      ∏ j, avg (uniform A) (f j) := by
  simp only [uniform_avg, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    prod_div_distrib, prod_const, card_univ, Fintype.prod_sum]

def deleted [DecidableEq A] (a : A) (s : Fin n → A) := univ.filter fun j => s j = a

def bad (m : ℕ) (D : Finset (Fin n)) : ℝ := if 1 ≤ D.card ∧ D.card ≤ m then 0 else 1

theorem count_mgf [Fintype A] [Nonempty A] [DecidableEq A] (n : ℕ) (a : A) (t : ℝ) :
    avg (uniform (Fin n → A)) (fun s => exp (t * (deleted a s).card)) ≤
      exp (n / (Fintype.card A : ℝ) * (exp t - 1)) := by
  let f (x : A) := if x = a then exp t else 1
  have eq (s : Fin n → A) : exp (t * (deleted a s).card) = ∏ j, f (s j) := by
    rw [mul_comm, exp_natCast_mul]
    simp [f, prod_ite, deleted]
  have e : avg (uniform A) f = (exp t - 1) / Fintype.card A + 1 := by
    have r (x : A) : f x = (if x = a then exp t - 1 else 0) + 1 := by
      unfold f; split <;> ring
    simp only [uniform_avg, r, sum_add_distrib, sum_ite_eq', mem_univ, ite_true,
      sum_const, card_univ, nsmul_eq_mul, mul_one, add_div,
      div_self (by positivity : (Fintype.card A : ℝ) ≠ 0)]
  simp_rw [eq]
  rw [iid_product (fun _ => f), prod_const, card_univ, Fintype.card_fin,
    show (n : ℝ) / Fintype.card A * (exp t - 1) = n * ((exp t - 1)/Fintype.card A) by ring,
    exp_natCast_mul]
  apply pow_le_pow_left₀
  · unfold avg; exact sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
      (by unfold f; split <;> positivity)
  · rw [e]; exact add_one_le_exp _

theorem deletion_tail [Fintype A] [Nonempty A] [DecidableEq A] (a : A)
    (hm : 400 ≤ m) (lo : 16 ≤ n / (Fintype.card A : ℝ))
    (hi : n / (Fintype.card A : ℝ) ≤ 4*m/5) :
    avg (uniform (Fin n → A)) (fun s => bad m (deleted a s)) ≤ 1/500 := by
  let p := uniform (Fin n → A)
  let N (s : Fin n → A) : ℝ := (deleted a s).card
  have upper (s : Fin n → A) : bad m (deleted a s) ≤
      exp (-1 * N s) + exp (0.22 * N s) * exp (-(0.22 * m)) := by
    unfold bad
    split
    · positivity
    · by_cases h : (deleted a s).card = 0
      · simp [N, h, (exp_pos _).le]
      · have hx : (m:ℝ) ≤ N s := by unfold N; exact_mod_cast (show m ≤ (deleted a s).card by omega)
        rw [← exp_add]
        exact le_add_of_nonneg_of_le (exp_pos _).le (one_le_exp_iff.mpr (by linarith))
  have small : exp (-8) ≤ 1/1000 := by
    rw [exp_neg, inv_eq_one_div, show (8:ℝ) = (8:ℕ)*1 by norm_num, exp_natCast_mul]
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
      (show 2.7 ≤ exp 1 by linarith [exp_one_gt_d9]) 8
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  have h1 : exp (-1) ≤ 1/2 := by
    rw [exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [exp_one_gt_d9])
  have h2 : exp 0.22 ≤ 1.25 := by
    rw [show (0.22:ℝ) = (20:ℕ)*0.011 by norm_num, exp_natCast_mul]
    exact (pow_le_pow_left₀ (exp_pos _).le
      (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)) 20).trans (by norm_num)
  have left := (count_mgf n a (-1)).trans ((exp_le_exp.mpr
    (show (n:ℝ) / Fintype.card A * (exp (-1) - 1) ≤ -8 by nlinarith)).trans small)
  have right := mul_le_mul_of_nonneg_right (count_mgf n a 0.22) (exp_pos (-(0.22*m))).le
  rw [← exp_add] at right
  have hm' : (400:ℝ) ≤ m := by exact_mod_cast hm
  have r := right.trans ((exp_le_exp.mpr (show (n:ℝ) / Fintype.card A * (exp 0.22 - 1) +
      -(0.22*m) ≤ -8 by nlinarith)).trans small)
  refine (avg_mono p upper).trans ?_
  simp only [avg, mul_add, sum_add_distrib, ← mul_assoc, ← sum_mul, p, N] at left r ⊢
  linarith

def retain {X : Type} (D : Finset (Fin n)) (s : Fin n → X) (j : Fin n) :=
  if j ∈ D then none else some (s j)

/-- Exchange every survivor with an independent non-target tag. This involution
preserves the full product law and leaves the set of deletion IDs unchanged. -/
theorem survivors_iid [Fintype A] [Nonempty A] [DecidableEq A] (a : A)
    [Nonempty {x : A // x ≠ a}]
    (F : Finset (Fin n) → (Fin n → Option A) → ℝ) :
    avg (uniform (Fin n → A)) (fun s => F (deleted a s) (retain (deleted a s) s)) =
    avg (uniform (Fin n → A)) (fun s =>
      avg (uniform (Fin n → {x : A // x ≠ a})) fun t =>
        F (deleted a s) (retain (deleted a s) fun j => (t j).val)) := by
  let C := {x : A // x ≠ a}
  let swap (z : (Fin n → A) × (Fin n → C)) : (Fin n → A) × (Fin n → C) :=
    (fun j => if z.1 j = a then a else (z.2 j).val,
     fun j => if h : z.1 j = a then z.2 j else ⟨z.1 j, h⟩)
  have inv : Function.Involutive swap := by
    intro z
    apply Prod.ext
    · funext j
      by_cases h : z.1 j = a <;> simp [swap, h, (z.2 j).property]
    · funext j
      by_cases h : z.1 j = a <;> simp [swap, h, (z.2 j).property]
  let g (s : Fin n → A) := F (deleted a s) (retain (deleted a s) s)
  let f (z : (Fin n → A) × (Fin n → C)) :=
    F (deleted a z.1) (retain (deleted a z.1) fun j => (z.2 j).val)
  have eq (z : (Fin n → A) × (Fin n → C)) : f z = g (swap z).1 := by
    have d : deleted a (swap z).1 = deleted a z.1 := by
      ext j; by_cases h : z.1 j = a <;> simp [deleted, swap, h, (z.2 j).property]
    unfold g f
    rw [d]
    congr 1
    funext j
    by_cases h : z.1 j = a <;> simp [retain, deleted, h, swap]
  have s := Fintype.sum_equiv inv.toPerm f (fun z => g z.1) eq
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at s
  change avg _ g = avg _ (fun x => avg (uniform (Fin n → C)) fun t => f (x,t))
  simp only [uniform_avg, ← sum_div, s, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  field_simp

abbrev Sample (n k T : ℕ) := Fin n → Record k T
abbrev Batch (n k T : ℕ) := Fin n → Option (Record k T)
abbrev Requests (n k T : ℕ) := List (Fin n × Record k T)

def requests (s : Sample n k T) (D : Finset (Fin n)) : Requests n k T :=
  (D.sort (· ≤ ·)).map fun j => (j,s j)

theorem deletion_list (s : Sample n k T) (D : Finset (Fin n)) :
    (requests s D).length = D.card ∧ ((requests s D).map Prod.fst).Nodup ∧
    ∀ j, j ∈ (requests s D).map Prod.fst ↔ j ∈ D := by
  simp [requests, Function.comp_def]

def query (i : Fin T) (s : Fin n → Tag T) : Requests n k T :=
  requests (fun _ => (i,none)) (deleted (positive i) s)

theorem query_eq (i : Fin T) (s : Fin n → Tag T) (w : Blocks k T) :
    query i s = requests (recordOf w ∘ s) (deleted (positive i) s) := by
  apply List.map_congr_left
  intro j hj
  have h : s j = positive i := by simpa [deleted] using hj
  simp [h, recordOf, positive]

/-- Initial information available to the updater, its release for a request
prefix, and the published component of a fresh run on arbitrary survivors. -/
structure Learner (n k T B : ℕ) (A : Type) where
  out : A → Point k
  encode : Sample n k T → PMF (Bits B)
  update : Bits B → Requests n k T → PMF A
  fresh : Batch n k T → PMF A

def Marginal [MeasurableSpace A] (L : Learner n k T B A) (m : ℕ) (ε δ : ℝ) :=
  ∀ (s : Sample n k T) (D : Finset (Fin n)), 1 ≤ D.card → D.card ≤ m →
    Certified ((L.encode s).bind fun b => L.update b (requests s D)).toMeasure
      (L.fresh (retain D s)).toMeasure ε δ

/-- Only the hard family of i.i.d. populations is required. All undeleted IDs
are filled independently, with the original ID space retained. -/
def Accurate [Fintype A] (h : T ≤ k) (L : Learner n k T B A) (m : ℕ) (α : ℝ) :=
  ∀ (w : Blocks k T) (i : Fin T) (D : Finset (Fin n)), D.card ≤ m →
    avg (uniform (Fin n → Other i)) (fun t =>
      avg (L.fresh (retain D fun j => recordOf w (t j).val)) fun y =>
        excess h w i (L.out y)) ≤ α

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

def trial (L : Learner n k T B A) (m : ℕ) (D : Finset (Fin n)) (s : Batch n k T) :=
  if 1 ≤ D.card ∧ D.card ≤ m then L.fresh s else L.fresh (fun _ => none)

def decoder (L : Learner n k T B A) (m : ℕ) (s : Fin n → Tag T) (b : Bits B) (i : Fin T) :=
  let D := deleted (positive i) s
  (if 1 ≤ D.card ∧ D.card ≤ m then L.update b (query i s)
   else L.fresh (fun _ => none)).map (Prod.mk i)

def benchmark (L : Learner n k T B A) (m : ℕ) (w : Blocks k T) (i : Fin T)
    (s : Fin n → Tag T) :=
  let D := deleted (positive i) s
  ((trial L m D (retain D (recordOf w ∘ s))).map (Prod.mk i)).toMeasure

private theorem map_cert {p q : PMF A} {ε δ : ℝ} (i : Fin T)
    (h : Certified p.toMeasure q.toMeasure ε δ) :
    Certified (p.map (Prod.mk i)).toMeasure (q.map (Prod.mk i)).toMeasure ε δ := by
  refine ⟨by intro b; cases b <;> infer_instance, h.2.1, h.2.2.1, ?_⟩
  intro b c _ E he
  have hm : Measurable (Prod.mk (β := A) i) := measurable_of_finite _
  have g := h.2.2.2 b c trivial _ (hm he)
  cases b <;> cases c <;> simpa only [Bool.false_eq_true, ite_false, ite_true,
    PMF.toMeasure_map_apply _ _ _ hm he] using g

theorem experiment_cert {L : Learner n k T B A} {ε δ : ℝ}
    (he : 0 ≤ ε) (hd : 0 ≤ δ) (hc : Marginal L m ε δ)
    (w : Blocks k T) (i : Fin T) :
    Conditional (fun s => ((L.encode (recordOf w ∘ s)).bind fun b => decoder L m s b i).toMeasure)
      (benchmark L m w i) ε δ := by
  intro s
  let D := deleted (positive i) s
  by_cases h : 1 ≤ D.card ∧ D.card ≤ m
  · simp only [decoder, benchmark, trial, ite_eq_left (show 1 ≤ (deleted (positive i) s).card ∧
        (deleted (positive i) s).card ≤ m from h), query_eq i s w, ← PMF.map_bind]
    exact map_cert i (hc _ D h.1 h.2)
  · simp only [decoder, benchmark, trial, ite_eq_right (show ¬(1 ≤ (deleted (positive i) s).card ∧
        (deleted (positive i) s).card ≤ m) from h), PMF.bind_const]
    refine ⟨by intro b; simp; infer_instance, he, hd, ?_⟩
    intro b c _ E _
    simp only [ite_self]
    exact le_add_right (le_mul_of_one_le_left (by positivity)
      (ENNReal.one_le_ofReal.mpr (one_le_exp_iff.mpr he)))

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem fixed_ids {L : Learner n k T B A} {h : T ≤ k} {α : ℝ}
    (ha : 0 ≤ α) (hr : Accurate h L m α) (w : Blocks k T) (i : Fin T) (D : Finset (Fin n)) :
    avg (uniform (Fin n → Other i)) (fun t =>
      avg (trial L m D (retain D fun j => recordOf w (t j).val)) fun y =>
        T * selectorRisk axis (readY L.out) w i (i,y)) ≤
      T * (9/16) * α + bad m D / 32 := by
  unfold trial bad
  split
  · rename_i hD
    refine (avg_mono _ fun t => avg_mono _ fun y =>
      mul_le_mul_of_nonneg_left (projection_bridge h w i L.out y).1 (Nat.cast_nonneg T)).trans ?_
    have g := mul_le_mul_of_nonneg_left (hr w i D hD.2) (by positivity : (0:ℝ) ≤ T*(9/16))
    have scale {X : Type} [Fintype X] (p : PMF X) (f : X → ℝ) (c : ℝ) :
        avg p (fun x => c * f x) = c * avg p f := by
      simp only [avg, mul_sum]; exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    simp only [scale, zero_div, add_zero, mul_assoc] at g ⊢
    exact g
  · refine (avg_mono _ fun t => avg_mono _ fun y =>
      (projection_bridge h w i L.out y).2).trans ?_
    rw [avg_const, avg_const]
    exact le_add_of_nonneg_left (by positivity)

theorem iid_selector_risk [NeZero T] {L : Learner n k T B A} {h : T ≤ k} {α : ℝ}
    (ha : 0 ≤ α) (hr : Accurate h L m α) (hm : 400 ≤ m)
    (lo : 16 ≤ n / (10*T : ℝ)) (hi : n / (10*T : ℝ) ≤ 4*m/5)
    (w : Blocks k T) (i : Fin T) :
    avg (uniform (Fin n → Tag T)) (fun s =>
      ∫ y, selectorRisk axis (readY L.out) w i y ∂benchmark L m w i s) ≤
      (T * (9/16) * α + 1/500 / 32) / T := by
  let F (D : Finset (Fin n)) (x : Fin n → Option (Tag T)) :=
    avg (trial L m D fun j => (x j).map (recordOf w)) fun y =>
      T * selectorRisk axis (readY L.out) w i (i,y)
  have eq (D : Finset (Fin n)) (s : Fin n → Tag T) :
      (fun j => (retain D s j).map (recordOf w)) = retain D (recordOf w ∘ s) := by
    funext j; simp [retain, apply_ite]
  have b (s : Fin n → Tag T) :
      T * (∫ y, selectorRisk axis (readY L.out) w i y ∂benchmark L m w i s) =
      F (deleted (positive i) s) (retain (deleted (positive i) s) s) := by
    have hm' : Measurable (Prod.mk (β := A) i) := measurable_of_finite _
    unfold benchmark F
    simp only [eq, ← PMF.toMeasure_map _ _ hm', integral_map hm'.aemeasurable
      (measurable_of_finite _).aestronglyMeasurable, PMF.integral_eq_sum, smul_eq_mul, avg, mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have ht := NeZero.pos T
  rw [le_div_iff₀ (by positivity), mul_comm]
  have scale {X : Type} [Fintype X] (p : PMF X) (f : X → ℝ) :
      T * avg p f = avg p (fun x => T * f x) := by
    simp only [avg, mul_sum]; exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [scale]
  simp_rw [b]
  rw [survivors_iid]
  have aux (s : Fin n → Tag T) := fixed_ids ha hr w i (deleted (positive i) s)
  simp only [F, eq, Function.comp_def]
  refine (avg_mono _ aux).trans ?_
  have card : (Fintype.card (Tag T) : ℝ) = 10*T := by simp [Tag]; ring
  have tail := deletion_tail (n := n) (positive i) hm (by rw [card]; exact lo)
    (by rw [card]; exact hi)
  simp only [avg, mul_add, sum_add_distrib, ← sum_mul, mass_one, one_mul, ← mul_div_assoc,
    ← sum_div] at tail ⊢
  linarith

/-- Data-free storage for the coordinate packing. The two inequalities on
Tα allow integer rounding. The two on n/T put the deletion mean in range. -/
theorem unlearning_storage_lower [NeZero T] {L : Learner n k T B A}
    {d : ℕ} {α ε δ : ℝ} (h : T ≤ k) (hdim : d = 2*k)
    (hn : 1600 ≤ n) (hm : 10 * √(n : ℝ) ≤ m)
    (lo : 160*T ≤ n) (hi : n ≤ 8*T*m)
    (he : 0 ≤ ε) (hd : 0 ≤ δ) (hd' : δ ≤ 1/4) (dim : 40 * exp ε ≤ d)
    (low : 1 ≤ 6400*T*α) (high : 3200*T*α ≤ 1)
    (hc : Marginal L m ε δ) (hr : Accurate h L m α) :
    exp (-ε) * d / 40 * T ≤ B ∧ exp (-ε) * d / (256000*α) ≤ B := by
  have ht := NeZero.pos T
  have hk := ht.trans_le h
  have ha : 0 < α := by
    by_contra! hα
    linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 6400*(T:ℝ)) hα]
  have hm' : 400 ≤ m := by
    have hn' : (1600:ℝ) ≤ n := by exact_mod_cast hn
    have : (400:ℝ) ≤ m := by nlinarith [sq_sqrt (Nat.cast_nonneg n), sqrt_nonneg (n:ℝ)]
    exact_mod_cast this
  have a : 16 ≤ n / (10*T : ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [show (160:ℝ)*T ≤ n by exact_mod_cast lo]
  have b : n / (10*T : ℝ) ≤ 4*m/5 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [show (n:ℝ) ≤ 8*T*m by exact_mod_cast hi]
  have e : (d:ℝ) = 2*k := by exact_mod_cast hdim
  have bound : exp (-ε) * d / 40 * T ≤ B := by
    rw [e]
    let : ∀ w i s, IsProbabilityMeasure (benchmark L m w i s) := fun _ _ _ =>
      by unfold benchmark; infer_instance
    apply storage_risk hk axis (readY L.out) (by intro y i; unfold axis; split <;> norm_num)
      (fun y => (L.out y.2).property.2) (fun _ => Set.Finite.measurableSet (Set.toFinite _))
      (uniform (Fin n → Tag T)) (fun w s => L.encode (recordOf w ∘ s)) (decoder L m)
      (benchmark L m) hd' (by rwa [← e]) (experiment_cert he hd hc)
      (fun _ _ _ => Integrable.of_finite) (iid_selector_risk ha.le hr hm' a b)
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left high (Nat.cast_nonneg T)]
  refine ⟨bound, le_trans ?_ bound⟩
  rw [div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left low (by positivity : 0 ≤ exp (-ε) * d)]

/-- Parameter choice in terms of risk and deletion budget alone. -/
theorem storage_floor {d : ℕ} {α ε δ : ℝ} (hn : 1600 ≤ n)
    (hm : 10 * √(n : ℝ) ≤ m) (budget : 4*m ≤ n)
    (ha : 1 ≤ 20*n*α) (small : 800*n*α ≤ m)
    (he : 0 ≤ ε) (hd : 0 ≤ δ) (hd' : δ ≤ 1/4) (dim : 40 * exp ε ≤ d)
    (hdim : d = 2*k) (h : ⌊1/(3200*α)⌋₊ ≤ k)
    (L : Learner n k ⌊1/(3200*α)⌋₊ B A)
    (hc : Marginal L m ε δ) (hr : Accurate h L m α) :
    exp (-ε) * d / 40 * ⌊1/(3200*α)⌋₊ ≤ B ∧ exp (-ε) * d / (256000*α) ≤ B := by
  let T := ⌊1/(3200*α)⌋₊
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ha' : 0 < α := by
    by_contra! hα
    linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 20*(n:ℝ)) hα]
  have hx : 1 ≤ 1/(3200*α) := by
    rw [le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ hn'
    linarith [show (4:ℝ)*m ≤ n by exact_mod_cast budget]
  have ht : 1 ≤ T := (Nat.le_floor (by simpa using hx : ((1:ℕ):ℝ) ≤ 1/(3200*α)))
  let : NeZero ⌊1/(3200*α)⌋₊ := ⟨Nat.ne_of_gt ht⟩
  have low : 1 ≤ 6400*T*α := by
    have e : 1/(3200*α) ≤ 2*T := by
      have g : 1/(3200*α) < T + 1 := Nat.lt_floor_add_one _
      linarith [show (1:ℝ) ≤ T by exact_mod_cast ht]
    linarith [(div_le_iff₀ (by positivity : 0 < 3200*α)).mp e]
  have high : 3200*T*α ≤ 1 := by
    have g : (T:ℝ) ≤ 1/(3200*α) := Nat.floor_le (by positivity)
    linarith [(le_div_iff₀ (by positivity : 0 < 3200*α)).mp g]
  have lo : 160*T ≤ n := by
    have g : (160:ℝ)*T ≤ n := by apply le_of_mul_le_mul_right _ ha'; linarith
    exact_mod_cast g
  have hi : n ≤ 8*T*m := by
    have g : (n:ℝ) ≤ 8*T*m := by
      linarith [mul_le_mul_of_nonneg_left low hn'.le,
        mul_le_mul_of_nonneg_left small (Nat.cast_nonneg T)]
    exact_mod_cast g
  exact unlearning_storage_lower h hdim hn hm lo hi he hd hd' dim low high hc hr

section Witness

def revealed (s : Batch n k 1) (v : Signs k) :=
  ∃ j, s j = some (0, some (some v))

open Classical in
def recover (s : Batch n k 1) :=
  if h : ∃ v, revealed s v then Classical.choose h else fun _ => false

def archive (hk : 1 ≤ k) (e : Sample n k 1 ↪ Bits B) : Learner n k 1 B (Signs k) where
  out := best hk 0
  encode s := PMF.pure (e s)
  update b l := PMF.pure (recover (retain (l.map Prod.fst).toFinset (Function.invFun e b)))
  fresh s := PMF.pure (recover s)

theorem archive_exact (hk : 1 ≤ k) (e : Sample n k 1 ↪ Bits B) (m : ℕ) :
    Marginal (archive hk e) m 0 0 := by
  intro s D _ _
  have eq : ((requests s D).map Prod.fst).toFinset = D := by
    ext j; rw [List.mem_toFinset, (deletion_list s D).2.2]
  simp only [archive, PMF.pure_bind, eq, Function.leftInverse_invFun e.injective s]
  exact certified_self _

def minus (i : Fin 1) : Other i := ⟨(i,some none), by simp [positive]⟩

theorem recover_payload (w : Blocks k 1) (D : Finset (Fin n)) (t : Fin n → Other (0 : Fin 1))
    (j : Fin n) (hj : j ∉ D) (ht : t j ≠ minus 0) :
    recover (retain D fun r => recordOf w (t r).val) = w 0 := by
  let s := retain D fun r => recordOf w (t r).val
  have payload : recordOf w (t j).val = (0,some (some (w 0))) := by
    generalize t j = a at ht ⊢
    obtain ⟨⟨i, _ | (_ | l)⟩, ha⟩ := a <;> (have hi : i = 0 := Subsingleton.elim _ _; subst i)
    · exact (ha rfl).elim
    · exact (ht rfl).elim
    · rfl
  have existsV : ∃ v, revealed s v := ⟨w 0, j, by simp [s, retain, hj, payload]⟩
  have unique (v : Signs k) (hv : revealed s v) : v = w 0 := by
    obtain ⟨r, hr⟩ := hv
    by_cases h : r ∈ D
    · simp [s, retain, h] at hr
    · simp only [s, retain, ite_eq_right h, Option.some.injEq] at hr
      generalize t r = a at hr
      obtain ⟨⟨i, _ | (_ | l)⟩, ha⟩ := a <;> simp [recordOf, Subsingleton.elim i 0] at hr
      exact hr.symm
  change recover s = _
  rw [recover, dite_eq_left existsV]
  exact unique _ (Classical.choose_spec existsV)

theorem archive_risk (hk : 1 ≤ k) (e : Sample n k 1 ↪ Bits B)
    (hm : m + 4 ≤ n) : Accurate hk (archive hk e) m (1/3200) := by
  classical
  intro w i D hd
  rw [Subsingleton.elim i 0]
  let f (j : Fin n) (a : Other (0 : Fin 1)) : ℝ := if j ∈ D then 1 else if a = minus 0 then 1 else 0
  have upper (t : Fin n → Other (0 : Fin 1)) :
      avg ((archive hk e).fresh (retain D fun j => recordOf w (t j).val))
        (fun y => excess hk w 0 ((archive hk e).out y)) ≤ ∏ j, f j (t j) := by
    simp only [archive, avg, PMF.pure_apply, apply_ite ENNReal.toReal, ENNReal.toReal_one,
      ENNReal.toReal_zero, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
    by_cases good : ∃ j, j ∉ D ∧ t j ≠ minus 0
    · obtain ⟨j,hj,ht⟩ := good
      rw [recover_payload w D t j hj ht, excess, sub_self]
      exact prod_nonneg fun _ _ => by unfold f; split_ifs <;> norm_num
    · push Not at good
      have all (j : Fin n) : f j (t j) = 1 := by
        unfold f; split
        · rfl
        · rw [ite_eq_left (good j (by assumption))]
      rw [prod_congr rfl (fun j _ => all j), prod_const_one]
      generalize recover _ = v
      rw [excess, population_min, population_eq]
      have r := dot_range (show 0 < k from hk) (w 0) (best hk 0 v)
      have x : (best hk 0 v).val.1 (Fin.castLE hk 0) = 1 := by simp [best]
      rw [Fintype.sum_unique, show (default : Fin 1) = 0 from rfl, x, gate]
      split_ifs <;> norm_num <;> linarith
  refine (avg_mono _ upper).trans ?_
  rw [iid_product f]
  have single (j : Fin n) : avg (uniform (Other (0 : Fin 1))) (f j) = if j ∈ D then 1 else 1/9 := by
    by_cases h : j ∈ D
    · simp only [f, ite_eq_left h, avg_const]
    · have c : Fintype.card (Other (0 : Fin 1)) = 9 := by
        change Fintype.card {a : Tag 1 // ¬ a = positive 0} = 9
        rw [Fintype.card_subtype_compl]
        simp [Tag]
      rw [uniform_avg]
      simp [f, h, c]
  simp_rw [single]
  rw [prod_ite, prod_const_one, one_mul, prod_const]
  have count : 4 ≤ (univ.filter fun j : Fin n => j ∉ D).card := by
    have := card_filter_add_card_filter_not (s := univ) (fun j => j ∈ D)
    simp at this
    omega
  exact (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/9) (by norm_num) count).trans (by norm_num)

theorem archive_exists (n k : ℕ) :
    ∃ B, Nonempty (Sample n k 1 ↪ Bits B) := by
  refine ⟨Fintype.card (Sample n k 1), Function.Embedding.nonempty_of_card_le ?_⟩
  simp only [Bits, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  exact (Nat.lt_two_pow_self).le

end Witness

end StorageProblem

open StorageProblem in
/-- The assumptions are realized by an exact retrainer. Even at one block
the state lower bound is two bits (n = 1600, m = 400, d = 80). -/
theorem witness_unlearning_storage_lower :
    ∃ (B : ℕ) (L : Learner 1600 40 1 B (Signs 40)),
      Marginal L 400 0 0 ∧ Accurate (by decide) L 400 (1/3200) ∧ 2 ≤ B := by
  obtain ⟨B, ⟨e⟩⟩ := archive_exists 1600 40
  have hc := archive_exact (by decide : 1 ≤ 40) e 400
  have hr := archive_risk (m := 400) (by decide : 1 ≤ 40) e (by decide)
  refine ⟨B, archive (by decide) e, hc, hr, ?_⟩
  have hs : Real.sqrt 1600 = 40 := by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num
  have b := (unlearning_storage_lower (d := 80) (by decide : 1 ≤ 40) rfl
    (by decide) (by norm_num [hs]) (by decide) (by decide) le_rfl le_rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc hr).1
  norm_num at b
  exact_mod_cast b

end DPTheory.AdaptiveMachineUnlearning
end
end

#print axioms DPTheory.AdaptiveMachineUnlearning.certified_self
#print axioms DPTheory.AdaptiveMachineUnlearning.certified_exact
#print axioms DPTheory.AdaptiveMachineUnlearning.unchanged
#print axioms DPTheory.AdaptiveMachineUnlearning.update_train
#print axioms DPTheory.AdaptiveMachineUnlearning.history_exact
#print axioms DPTheory.AdaptiveMachineUnlearning.disa_conditional
#print axioms DPTheory.AdaptiveMachineUnlearning.load_bound
#print axioms DPTheory.AdaptiveMachineUnlearning.pass_calls
#print axioms DPTheory.AdaptiveMachineUnlearning.balanced_calls
#print axioms DPTheory.AdaptiveMachineUnlearning.deletion_calls
#print axioms DPTheory.AdaptiveMachineUnlearning.initial_load
#print axioms DPTheory.AdaptiveMachineUnlearning.conditional_product
#print axioms DPTheory.AdaptiveMachineUnlearning.joint_sqrt_penalty
#print axioms DPTheory.AdaptiveMachineUnlearning.chain_close
#print axioms DPTheory.AdaptiveMachineUnlearning.transfer_joint
#print axioms DPTheory.AdaptiveMachineUnlearning.zero_update_dp
#print axioms DPTheory.AdaptiveMachineUnlearning.cap_count
#print axioms DPTheory.AdaptiveMachineUnlearning.decoder_mgf
#print axioms DPTheory.AdaptiveMachineUnlearning.storage_moment
#print axioms DPTheory.AdaptiveMachineUnlearning.mass_one
#print axioms DPTheory.AdaptiveMachineUnlearning.avg_exp
#print axioms DPTheory.AdaptiveMachineUnlearning.avg_mono
#print axioms DPTheory.AdaptiveMachineUnlearning.avg_const
#print axioms DPTheory.AdaptiveMachineUnlearning.avg_sum
#print axioms DPTheory.AdaptiveMachineUnlearning.bind_real
#print axioms DPTheory.AdaptiveMachineUnlearning.success_transfer
#print axioms DPTheory.AdaptiveMachineUnlearning.storage_bits
#print axioms DPTheory.AdaptiveMachineUnlearning.pair_dp
#print axioms DPTheory.AdaptiveMachineUnlearning.tree_budget
#print axioms DPTheory.AdaptiveMachineUnlearning.tree_joint
#print axioms DPTheory.AdaptiveMachineUnlearning.node_xor
#print axioms DPTheory.AdaptiveMachineUnlearning.fresh_xor
#print axioms DPTheory.AdaptiveMachineUnlearning.drop_map
#print axioms DPTheory.AdaptiveMachineUnlearning.bind_to_map
#print axioms DPTheory.AdaptiveMachineUnlearning.tree_marginal
#print axioms DPTheory.AdaptiveMachineUnlearning.fresh_mass
#print axioms DPTheory.AdaptiveMachineUnlearning.shared_mass
#print axioms DPTheory.AdaptiveMachineUnlearning.tree_not_conditional
#print axioms DPTheory.AdaptiveMachineUnlearning.gate_support
#print axioms DPTheory.AdaptiveMachineUnlearning.correlation_le
#print axioms DPTheory.AdaptiveMachineUnlearning.selector_gap
#print axioms DPTheory.AdaptiveMachineUnlearning.storage_risk
#print axioms DPTheory.AdaptiveMachineUnlearning.zero_rejected
#print axioms DPTheory.AdaptiveMachineUnlearning.stale_state_rejected
#print axioms DPTheory.AdaptiveMachineUnlearning.overload
#print axioms DPTheory.AdaptiveMachineUnlearning.square_regime
#print axioms DPTheory.AdaptiveMachineUnlearning.strict_tree_separation
#print axioms DPTheory.AdaptiveMachineUnlearning.hits_mean
#print axioms DPTheory.AdaptiveMachineUnlearning.joint_sparse_lower
#print axioms DPTheory.AdaptiveMachineUnlearning.storage_strict
#print axioms DPTheory.AdaptiveMachineUnlearning.storage_realized
#print axioms DPTheory.AdaptiveMachineUnlearning.mean_spec
#print axioms DPTheory.AdaptiveMachineUnlearning.edit_change
#print axioms DPTheory.AdaptiveMachineUnlearning.total_change
#print axioms DPTheory.AdaptiveMachineUnlearning.load_drift
#print axioms DPTheory.AdaptiveMachineUnlearning.total_split
#print axioms DPTheory.AdaptiveMachineUnlearning.quadratic_disa
#print axioms DPTheory.AdaptiveMachineUnlearning.equal_initial
#print axioms DPTheory.AdaptiveMachineUnlearning.iid_mse
#print axioms DPTheory.AdaptiveMachineUnlearning.adaptive_quadratic_risk
#print axioms DPTheory.AdaptiveMachineUnlearning.common_of_hamming
#print axioms DPTheory.AdaptiveMachineUnlearning.chain_split
#print axioms DPTheory.AdaptiveMachineUnlearning.chain_length
#print axioms DPTheory.AdaptiveMachineUnlearning.deletion_groups
#print axioms DPTheory.AdaptiveMachineUnlearning.bootstrap_iid
#print axioms DPTheory.AdaptiveMachineUnlearning.bootstrap_privacy
#print axioms DPTheory.AdaptiveMachineUnlearning.sparse_dist
#print axioms DPTheory.AdaptiveMachineUnlearning.zero_sparse_lower
#print axioms DPTheory.AdaptiveMachineUnlearning.scalar_sign
#print axioms DPTheory.AdaptiveMachineUnlearning.scalar_integrable
#print axioms DPTheory.AdaptiveMachineUnlearning.error_to_risk
#print axioms DPTheory.AdaptiveMachineUnlearning.joint_scalar_risk
#print axioms DPTheory.AdaptiveMachineUnlearning.zero_scalar_risk
#print axioms DPTheory.AdaptiveMachineUnlearning.dyadic_step
#print axioms DPTheory.AdaptiveMachineUnlearning.dyadic_cover
#print axioms DPTheory.AdaptiveMachineUnlearning.dyadic_sum
#print axioms DPTheory.AdaptiveMachineUnlearning.private_level
#print axioms DPTheory.AdaptiveMachineUnlearning.padded_tree_private
#print axioms DPTheory.AdaptiveMachineUnlearning.padded_tree_marginal
#print axioms DPTheory.AdaptiveMachineUnlearning.largest_size
#print axioms DPTheory.AdaptiveMachineUnlearning.max_shard_exact
#print axioms DPTheory.AdaptiveMachineUnlearning.max_shard_load

#print axioms DPTheory.AdaptiveMachineUnlearning.StorageProblem.gate_deriv
#print axioms DPTheory.AdaptiveMachineUnlearning.StorageProblem.slope_deriv
#print axioms DPTheory.AdaptiveMachineUnlearning.StorageProblem.curve_bounds
#print axioms DPTheory.AdaptiveMachineUnlearning.StorageProblem.gate_convex
#print axioms DPTheory.AdaptiveMachineUnlearning.StorageProblem.curve_lip
#print axioms DPTheory.AdaptiveMachineUnlearning.StorageProblem.dot_bound
#print axioms DPTheory.AdaptiveMachineUnlearning.StorageProblem.dot_range
#print axioms DPTheory.AdaptiveMachineUnlearning.StorageProblem.unitSign_spec
#print axioms DPTheory.AdaptiveMachineUnlearning.StorageProblem.uniform_avg
#print axioms DPTheory.AdaptiveMachineUnlearning.StorageProblem.population_eq
#print axioms DPTheory.AdaptiveMachineUnlearning.StorageProblem.slope_bound
#print axioms DPTheory.AdaptiveMachineUnlearning.StorageProblem.coord_bound
#print axioms DPTheory.AdaptiveMachineUnlearning.StorageProblem.linearPart_add
#print axioms DPTheory.AdaptiveMachineUnlearning.StorageProblem.linearPart_bound
#print axioms DPTheory.AdaptiveMachineUnlearning.StorageProblem.payload_regular
#print axioms DPTheory.AdaptiveMachineUnlearning.StorageProblem.smooth_convex_loss
#print axioms DPTheory.AdaptiveMachineUnlearning.StorageProblem.projected_sum
#print axioms DPTheory.AdaptiveMachineUnlearning.StorageProblem.population_min
#print axioms DPTheory.AdaptiveMachineUnlearning.StorageProblem.population_gap
#print axioms DPTheory.AdaptiveMachineUnlearning.StorageProblem.projection_bridge
#print axioms DPTheory.AdaptiveMachineUnlearning.StorageProblem.iid_product
#print axioms DPTheory.AdaptiveMachineUnlearning.StorageProblem.count_mgf
#print axioms DPTheory.AdaptiveMachineUnlearning.StorageProblem.deletion_tail
#print axioms DPTheory.AdaptiveMachineUnlearning.StorageProblem.survivors_iid
#print axioms DPTheory.AdaptiveMachineUnlearning.StorageProblem.deletion_list
#print axioms DPTheory.AdaptiveMachineUnlearning.StorageProblem.query_eq
#print axioms DPTheory.AdaptiveMachineUnlearning.StorageProblem.experiment_cert
#print axioms DPTheory.AdaptiveMachineUnlearning.StorageProblem.fixed_ids
#print axioms DPTheory.AdaptiveMachineUnlearning.StorageProblem.iid_selector_risk
#print axioms DPTheory.AdaptiveMachineUnlearning.StorageProblem.unlearning_storage_lower
#print axioms DPTheory.AdaptiveMachineUnlearning.StorageProblem.storage_floor
#print axioms DPTheory.AdaptiveMachineUnlearning.StorageProblem.archive_exact
#print axioms DPTheory.AdaptiveMachineUnlearning.StorageProblem.recover_payload
#print axioms DPTheory.AdaptiveMachineUnlearning.StorageProblem.archive_risk
#print axioms DPTheory.AdaptiveMachineUnlearning.StorageProblem.archive_exists
#print axioms DPTheory.AdaptiveMachineUnlearning.witness_unlearning_storage_lower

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
  logInfo m!"AdaptiveMachineUnlearning automated axiom gate PASSED: {checked} declarations axiom-checked ({unsafeExempted} compiler-generated ctorIdx._impl unsafe {unsafeNoun} and {partialExempted} compiler-generated _unsafe_rec partial {partialNoun} verified and still axiom-checked); 0 custom axioms, 0 opaque declarations, 0 user partial definitions, 0 user unsafe/extern/implemented_by; all axioms ⊆ \{propext, Classical.choice, Quot.sound}."
