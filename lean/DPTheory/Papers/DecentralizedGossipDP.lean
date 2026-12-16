module

public import DPTheory
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
public import Mathlib.Analysis.Complex.ExponentialBounds
meta import Lean.Util.CollectAxioms

/-!
# Decentralized Pairwise-Channel, Linear Gossip, and Multi-Party Computational
Differential Privacy on Arbitrary Graphs

Partial formalization of problem 33. The following scope uses the section numbering
of the supplied paper.

* §4. `boundarySubmodular`, `packingCover`, `integralHitting` and `sandwich` give
  submodularity, the packing lower bound on every fractional cover, and an integral
  hitting set of size at most ∑_{j≤k} νⱼ ≤ (k+1)νₖ. `minimalJoined` removes the
  need to choose connected components during uncrossing. `oddPacking`, `oddClique`
  and `gapSupremum` give packing one and the exact fractional optimum tending to
  two. Every finite ratio in this family is strictly below two. LP strong duality
  and the general block-cut tree characterization are outside this development.
* Lemma 5.1. `replayIff` and `interactiveFactorization` treat a finite partition
  into synchronous super-parties at fixed public coins, with finite independent
  tapes. The observer function supplies incident history. The caller represents
  internal interactions in the local program. `boundaryRatio` gives cancellation
  on a finite fiber and `boundaryPrivacy` gives measurable postprocessing.
  The graph-level proof below uses a direct exchange of interiors in two
  executions with identical cut messages. This gives the conditional expectation
  identity needed for the output and all other cuts, including the output tape.
  Disintegration for general coin spaces remains outside this development.
* Lemma 5.2. `leCamOfDP` proves the sharp bound on finite discrete spaces directly
  from bidirectional ProbApproxDP. `leCamAttained` verifies normalization,
  nonnegativity, both excesses and equality for the four-atom witness.
* §5. `PairwiseChannelDP` models a designated output, synchronous private
  channels on any finite undirected graph, finite independent vertex tapes
  and finite public coins. A coalition sees its inputs, coins and incident
  histories, including enough information to compute any output it receives.
  `pairwise_channel_sum_lower` proves worst-case expected absolute error
  above min(νₖ, √νₖ/(ε+√δ))/64000 for every such binary summation protocol
  on at least two vertices, k ≥ 1, 0 < ε ≤ 1 and 0 ≤ δ ≤ 1/4. The proof
  combines the sharp finite Le Cam inequality with a derivative bound for
  clipped estimates under product priors. `witness_pairwise_channel_lower`
  gives a strict separation from a central discrete Laplace release.
  `testingLower` and `groupSumLower` give two-point and group lower bounds.
  `collectorLaw`, `collectorAPrivacy`, `collectorBPrivacy`, `collectorCorrect`
  and `cliqueCoreRisk` give a two-collector integer protocol on a clique with
  unbounded messages, with sum MSE ≤ 16/ε² at ε=2a. Privacy is for the incoming
  or enlarged views defined below. `receiverView` permits independent coins
  and further processing. `shiftedCoreRisk` covers ignoring L pendant bits.
  `smallBudgetSeparation` compares this risk to L times the discrete Laplace
  variance at ε=1/L, for every L≥25.
  `centralThreshold`, `centralPacking`, `localThreshold`, `exactPendant` and
  `strictGraphWitness` concern the graph invariants. No matching general upper bound,
  negative-binomial modular protocol, broom/spider comparison, mean or heavy
  hitters theorem, or public broadcast lower bound is claimed.
* §6. `triangleSeparation` compares discrete Laplace initialization on K₃
  with two hidden edge masks against three independent noises at equal budget.
  `maskedPrivacy` and `independentPrivacy` cover the reduced neighbor views.
  `cancelTriangle` and `triangleConsensus` give the sum and averaging identities.
  `standardContraction`, `chebyshevAcceleration` and `obliviousLower` are scalar
  spectral bounds with γ=s² and the lower bound in affine coordinates.
  `lightCone` uses disjoint dependency balls and finite randomness.
  `conductanceLower` bounds cut transport for bounded trajectories.
  `gaussianFloor` is a zCDP necessity result. The full correlated Gaussian
  covariance analysis, graph spectral lifting, and diameter-to-locality
  reduction are open here. Two caveats about the theorem as stated follow.
  `twoVertexEndpoint` exhibits γ=1 on K₂, making the accelerated normalization
  singular. `largeGaussian` and `unboundedPrivateGossip` show why an upper
  bound uniform over all private variances fails. For any fixed δ>0, ε=1,
  on K₂ each neighbor release can be private while the one-round mean MSE
  at zero exceeds any prescribed constant. The upper bound needs calibration.
* §7. `universalEmbedding` uses Boolean encoding of signs, placing the two
  active parties first. `weightPairPrivate`, `weightTail` and `embeddingConfidence`
  give the fixed-level statistical privacy and failure bounds. `regimePartition`
  is arithmetic parameter-regime indexing only. The cryptographic trichotomy
  for computational DP, key agreement, OT, PPT semantics, Menger/BGW construction
  and oracle separation remain paper-only. The graph combinatorics listed above,
  interactive factorization, sharp Le Cam bound and finite pairwise-channel
  summation lower bound are machine-verified.
* SpecAuditWitnesses contains strict finite comparisons and the controls
  `rejectZero`, `rejectNoiseless` and `rejectIndependent`. The latter concerns
  finite randomized estimates independent of the data.
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset
open scoped ENNReal BigOperators
namespace DPTheory.DecentralizedGossip

section Transcript
variable {I R X B : Type} [Fintype I] [DecidableEq I] [Fintype R]

/-- At fixed public coins, each block replays its local program against the
candidate boundary history. Include the output tape check in the outside block. -/
def replayMass (p : I → R → ℝ) (accept : I → X → B → R → Bool)
    (x : I → X) (b : I → B) : ℝ :=
  ∑ r : I → R, if ∀ i, accept i (x i) (b i) (r i) = true then ∏ i, p i (r i) else 0

def kernel (p : R → ℝ) (ok : R → Bool) : ℝ :=
  ∑ r, if ok r then p r else 0

theorem transcriptFactorization (p : I → R → ℝ) (accept : I → X → B → R → Bool)
    (x : I → X) (b : I → B) :
    replayMass p accept x b = ∏ i, kernel (p i) (accept i (x i) (b i)) := by
  unfold replayMass kernel
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro r _
  split_ifs with h
  · simp [h]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    exact (prod_eq_zero (mem_univ i) (by simp [hi])).symm

theorem boundaryRatio {T : Type} (fiber : Finset T) (outside : T → ℝ)
    (a b : ℝ) :
    (∑ t ∈ fiber, a * outside t) / (∑ t ∈ fiber, b * outside t) = a / b ∨
    (∑ t ∈ fiber, b * outside t) = 0 := by
  rw [← mul_sum, ← mul_sum]
  by_cases h : ∑ t ∈ fiber, outside t = 0
  · right; rw [h, mul_zero]
  · left; exact mul_div_mul_right _ _ h

end Transcript

section LeCam

def slope (E : ℝ) := (E - 1) / (E + 1)

def lcTerm (a b : ℝ) := (a-b)^2 / (a+b)

lemma slope_bounds {E : ℝ} (h : 1 ≤ E) : 0 ≤ slope E ∧ slope E ≤ 1 ∧
    slope E * (E+1) = E-1 := by
  have hp : 0 < E+1 := by linarith
  exact ⟨div_nonneg (by linarith) hp.le, (div_le_iff₀ hp).2 (by linarith),
    div_mul_cancel₀ _ hp.ne'⟩

lemma lcOrdered {a b E : ℝ} (hb : 0 ≤ b) (h : b ≤ a) (he : 1 ≤ E) :
    lcTerm a b ≤ slope E ^ 2 * (a+b) + (1-slope E ^ 2) * max (a-E*b) 0 := by
  obtain ⟨ht, hu, hid⟩ := slope_bounds he
  rcases (show 0 ≤ a+b by linarith).eq_or_lt with hz | hp
  · have ha : a = 0 := by linarith
    have hb' : b = 0 := by linarith
    simp [ha, hb', lcTerm]
  unfold lcTerm
  rw [div_le_iff₀ hp]
  rcases le_total a (E*b) with h' | h'
  · rw [max_eq_right (by linarith : a-E*b ≤ 0)]
    have hi : a-b ≤ slope E * (a+b) := by
      nlinarith [congrArg (fun z : ℝ => z*b) hid, mul_nonneg ht (sub_nonneg.mpr h')]
    nlinarith [pow_le_pow_left₀ (sub_nonneg.mpr h) hi 2]
  · rw [max_eq_left (sub_nonneg.mpr h')]
    have heq : a-b = slope E * ((E+1)*b) + (a-E*b) := by
      rw [← mul_assoc, hid]; ring
    rw [heq, show a+b = (E+1)*b + (a-E*b) by ring]
    have hn := mul_nonneg (mul_nonneg (sub_nonneg.mpr h')
      (mul_nonneg (show 0 ≤ E+1 by linarith) hb)) (sq_nonneg (1-slope E))
    linarith only [hn]

lemma lcPoint {a b E : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 1 ≤ E) :
    lcTerm a b ≤ slope E ^ 2 * (a+b) +
      (1-slope E ^ 2) * (max (a-E*b) 0 + max (b-E*a) 0) := by
  obtain ⟨ht, hu, _⟩ := slope_bounds he
  have hs : 0 ≤ 1-slope E ^ 2 := by nlinarith
  rcases le_total b a with h | h
  · exact (lcOrdered hb h he).trans (by gcongr; exact le_add_of_nonneg_right (le_max_right ..))
  · rw [show lcTerm a b = lcTerm b a by unfold lcTerm; rw [add_comm, sub_sq_comm]]
    rw [add_comm a b]
    exact (lcOrdered ha h he).trans (by gcongr; exact le_add_of_nonneg_left (le_max_right ..))

variable {Y : Type} [Fintype Y]

def leCam (p q : Y → ℝ) := (∑ i, lcTerm (p i) (q i)) / 2

def excess (p q : Y → ℝ) (E : ℝ) := ∑ i, max (p i - E*q i) 0

theorem sharpLeCam {p q : Y → ℝ} {E δ : ℝ} (he : 1 ≤ E)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (sp : ∑ i, p i = 1) (sq : ∑ i, q i = 1)
    (pq : excess p q E ≤ δ) (qp : excess q p E ≤ δ) :
    leCam p q ≤ slope E ^ 2 + (1-slope E ^ 2)*δ := by
  have H := sum_le_sum (s := univ) (fun i _ => lcPoint (hp i) (hq i) he)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, sp, sq, sum_add_distrib] at H
  obtain ⟨ht, hu, _⟩ := slope_bounds he
  unfold leCam
  unfold excess at pq qp
  linarith only [H, mul_le_mul_of_nonneg_left (add_le_add pq qp)
    (show 0 ≤ 1-slope E ^ 2 by nlinarith)]

end LeCam

section Probability
variable {Y : Type} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]

def atoms (μ : Measure Y) (i : Y) := μ.real {i}

lemma excessBound {μ ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {ε δ : ℝ} (hd : 0 ≤ δ) (h : EpsDeltaClose μ ν ε δ) :
    excess (atoms μ) (atoms ν) (Real.exp ε) ≤ δ := by
  classical
  let s := univ.filter (fun i => Real.exp ε * atoms ν i ≤ atoms μ i)
  have he : excess (atoms μ) (atoms ν) (Real.exp ε) =
      ∑ i ∈ s, (atoms μ i - Real.exp ε * atoms ν i) := by
    unfold excess s
    rw [sum_filter]
    refine sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · exact max_eq_left (sub_nonneg.mpr hi)
    · exact max_eq_right (sub_nonpos.mpr (le_of_not_ge hi))
  rw [he, sum_sub_distrib, ← mul_sum]
  unfold atoms
  rw [sum_measureReal_singleton, sum_measureReal_singleton]
  have H := (ENNReal.toReal_le_toReal (measure_ne_top μ (s : Set Y))
    (by finiteness)).mpr (h s s.measurableSet)
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal hd] at H
  unfold Measure.real
  linarith

theorem leCamOfDP {X : Type} {M : X → Measure Y} {A : X → X → Prop}
    {ε δ : ℝ} (h : ProbApproxDP M A ε δ) {x y : X} (xy : A x y) (yx : A y x) :
    leCam (atoms (M x)) (atoms (M y)) ≤
      slope (Real.exp ε) ^ 2 + (1-slope (Real.exp ε) ^ 2)*δ := by
  have := h.1 x
  have := h.1 y
  exact sharpLeCam (Real.one_le_exp h.2.1) (fun _ => ENNReal.toReal_nonneg)
    (fun _ => ENNReal.toReal_nonneg) (by simp [atoms]) (by simp [atoms])
    (excessBound h.2.2.1 (h.2.2.2 x y xy)) (excessBound h.2.2.1 (h.2.2.2 y x yx))

end Probability

section Tightness

def revealRR (E δ : ℝ) : Fin 4 → ℝ :=
  ![δ, 0, E*((1-δ)/(E+1)), (1-δ)/(E+1)]

def swapRR (E δ : ℝ) : Fin 4 → ℝ :=
  ![0, δ, (1-δ)/(E+1), E*((1-δ)/(E+1))]

lemma lcScale {E b : ℝ} (he : 1 ≤ E) :
    lcTerm (E*b) b = slope E ^ 2 * ((E+1)*b) := by
  have h : E+1 ≠ 0 := by linarith
  by_cases hb : b = 0
  · simp [hb, lcTerm]
  unfold lcTerm slope
  rw [show E*b+b = (E+1)*b by ring]
  field_simp

theorem leCamAttained {E δ : ℝ} (he : 1 ≤ E) (hd : 0 ≤ δ) (hu : δ ≤ 1) :
    (∀ i, 0 ≤ revealRR E δ i ∧ 0 ≤ swapRR E δ i) ∧
    (∑ i, revealRR E δ i) = 1 ∧ (∑ i, swapRR E δ i) = 1 ∧
    excess (revealRR E δ) (swapRR E δ) E = δ ∧
    excess (swapRR E δ) (revealRR E δ) E = δ ∧
    leCam (revealRR E δ) (swapRR E δ) = slope E ^ 2 + (1-slope E ^ 2)*δ := by
  have hp : 0 < E+1 := by linarith
  have hE : 0 ≤ E := by linarith
  let b := (1-δ)/(E+1)
  have hb : 0 ≤ b := div_nonneg (by linarith) hp.le
  have hsum : (E+1)*b = 1-δ := mul_div_cancel₀ _ hp.ne'
  have hn : b-E*(E*b) ≤ 0 := by nlinarith [mul_nonneg (show 0 ≤ E^2-1 by nlinarith) hb]
  have hz : lcTerm δ 0 = δ := by by_cases h : δ = 0 <;> simp [h, lcTerm, sq]
  have hc (x y : ℝ) : lcTerm x y = lcTerm y x := by unfold lcTerm; rw [sub_sq_comm, add_comm]
  change (∀ i, 0 ≤ (![δ,0,E*b,b] : Fin 4 → ℝ) i ∧ 0 ≤ (![0,δ,b,E*b] : Fin 4 → ℝ) i) ∧ _
  constructor
  · intro i; fin_cases i <;> simp [hd, hb, mul_nonneg hE hb]
  unfold b at *
  simp only [revealRR, swapRR, excess, leCam, Fin.sum_univ_succ, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Finset.univ_eq_empty, sum_empty, add_zero, mul_zero, sub_zero,
    zero_sub, sub_self, max_self, max_eq_left hd, max_eq_right (neg_nonpos.mpr (mul_nonneg hE hd)),
    max_eq_right hn, hc 0 δ, hz, hc ((1-δ)/(E+1)) (E*((1-δ)/(E+1))), lcScale he, hsum]
  repeat' first | constructor | linarith

end Tightness

section Graph

variable {V : Type} [Fintype V] [DecidableEq V]
/-- Vertex boundary, with adjacency represented by a Boolean matrix. -/
def boundary (G : V → V → Bool) (C : Finset V) :=
  (univ \ C).filter fun v => ∃ u ∈ C, G u v = true

def joined (G : V → V → Bool) (C : Finset V) : Prop :=
  ∀ A : Finset V, A ⊆ C → A.Nonempty → (C \ A).Nonempty →
    ∃ a ∈ A, ∃ b ∈ C \ A, G a b = true

def isolable (G : V → V → Bool) (k : ℕ) (C : Finset V) : Prop :=
  C.Nonempty ∧ joined G C ∧ (boundary G C).card ≤ k

def cover (G : V → V → Bool) (k : ℕ) (w : V → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∀ C, isolable G k C → 1 ≤ ∑ i ∈ C, w i

def resilient (G : V → V → Bool) (k : ℕ) : Prop :=
  ∀ S : Finset V, S.card ≤ k → joined G (univ \ S)

def clique (a b : V) := decide (a ≠ b)

omit [Fintype V] in
lemma cliqueJoined (C : Finset V) : joined clique C := by
  rintro A _ ⟨a, ha⟩ ⟨b, hb⟩
  exact ⟨a, ha, b, hb, decide_eq_true fun e => (mem_sdiff.mp hb).2 (e ▸ ha)⟩

lemma cliqueCut {C : Finset V} (h : C.Nonempty) (k : ℕ) :
    isolable clique k C ↔ Fintype.card V ≤ C.card + k := by
  have eq : boundary clique C = univ \ C := by
    ext v
    simp only [boundary, mem_filter, mem_sdiff, mem_univ, true_and, and_iff_left_iff_imp]
    intro hv
    obtain ⟨u, hu⟩ := h
    exact ⟨u, hu, decide_eq_true fun e => hv (e ▸ hu)⟩
  simp only [isolable, h, cliqueJoined, true_and, eq, card_sdiff_of_subset (subset_univ _),
    card_univ]
  omega

lemma resilientSize {G : V → V → Bool} {k : ℕ} (h : resilient G k)
    {C : Finset V} (hc : isolable G k C) : Fintype.card V ≤ C.card + k := by
  let S := boundary G C
  have sub : C ⊆ univ \ S := by
    intro a ha
    simp [S, boundary, ha]
  have eq : univ \ S = C := by
    apply Subset.antisymm _ sub
    intro v hv
    by_contra hn
    obtain ⟨a, ha, b, hb, hab⟩ := h S hc.2.2 C sub hc.1 ⟨v, mem_sdiff.mpr ⟨hv, hn⟩⟩
    exact (mem_sdiff.mp (mem_sdiff.mp hb).1).2
      (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hb).2⟩, a, ha, hab⟩)
  have he := congrArg Finset.card eq
  rw [card_sdiff_of_subset (subset_univ _), card_univ] at he
  have : S.card ≤ k := hc.2.2
  omega

theorem centralThreshold {G : V → V → Bool} {k : ℕ} (h : resilient G k)
    (hk : 2*k < Fintype.card V) :
    (∀ A B, isolable G k A → isolable G k B → ¬ Disjoint A B) ∧
    cover G k (fun _ => 1 / ((Fintype.card V : ℝ)-k)) ∧
    (Fintype.card V : ℝ) / ((Fintype.card V : ℝ)-k) < 2 := by
  have hk' : 2*(k : ℝ) < Fintype.card V := by exact_mod_cast hk
  have hp : 0 < (Fintype.card V : ℝ)-k := by linarith
  refine ⟨?_, ⟨fun _ => by positivity, ?_⟩, (div_lt_iff₀ hp).mpr (by linarith)⟩
  · intro A B ha hb hd
    have hu := card_le_univ (A ∪ B)
    rw [card_union_of_disjoint hd] at hu
    have := resilientSize h ha
    have := resilientSize h hb
    omega
  · intro C hc
    have hs : (Fintype.card V : ℝ) ≤ C.card + (k : ℝ) := by exact_mod_cast resilientSize h hc
    rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, le_div_iff₀ hp]
    linarith

theorem localThreshold {G : V → V → Bool} {k : ℕ}
    (h : ∀ i, (boundary G {i}).card ≤ k) :
    (∀ i, isolable G k {i}) ∧ ∀ w, cover G k w → (Fintype.card V : ℝ) ≤ ∑ i, w i := by
  have hi (i : V) : isolable G k {i} := by
    refine ⟨singleton_nonempty _, ?_, h i⟩
    rintro A sub ⟨a, ha⟩ ⟨b, hb⟩
    have ea := mem_singleton.mp (sub ha)
    have eb := mem_singleton.mp (mem_sdiff.mp hb).1
    exact False.elim ((mem_sdiff.mp hb).2 (by rwa [eb, ← ea]))
  refine ⟨hi, fun w hw => ?_⟩
  simpa using sum_le_sum (s := univ) (fun i _ => hw.2 _ (hi i))

/-- Two minimum cuts overlapping at just i give 2 ≤ total + w i.
Summing in i gives the fractional optimum without LP duality. -/
theorem oddClique (r : ℕ) (hn : Fintype.card V = 2*r+1) :
    (∀ A B : Finset V, isolable clique r A → isolable clique r B → ¬ Disjoint A B) ∧
    cover (clique (V := V)) r (fun _ => 1 / ((r : ℝ)+1)) ∧
    ∀ w : V → ℝ, cover clique r w → (2*(r : ℝ)+1)/(r+1) ≤ ∑ i, w i := by
  have h := centralThreshold (V := V) (G := clique) (k := r)
    (fun _ _ => cliqueJoined _) (by omega)
  refine ⟨h.1, ?_, fun w hw => ?_⟩
  · convert h.2.1 using 2
    rw [hn]; push_cast; ring
  have point (i : V) : 2 ≤ (∑ j, w j) + w i := by
    let U := (univ : Finset V).erase i
    have hu : U.card = 2*r := by simp [U, hn]
    obtain ⟨A, ha, ea⟩ := exists_subset_card_eq (s := U) (n := r) (by omega)
    have eb : (U \ A).card = r := by rw [card_sdiff_of_subset ha]; omega
    have ni : i ∉ U := by simp [U]
    have na : i ∉ A := fun hi => ni (ha hi)
    have nb : i ∉ U \ A := fun hi => ni (mem_sdiff.mp hi).1
    have c1 := hw.2 _ ((cliqueCut (insert_nonempty i A) r).mpr
      (by rw [card_insert_of_notMem na]; omega))
    have c2 := hw.2 _ ((cliqueCut (insert_nonempty i (U \ A)) r).mpr
      (by rw [card_insert_of_notMem nb]; omega))
    rw [sum_insert na] at c1
    rw [sum_insert nb] at c2
    have su : (∑ j ∈ U, w j) + w i = ∑ j, w j := sum_erase_add _ _ (mem_univ i)
    linarith [sum_sdiff ha (f := w)]
  have hs := sum_le_sum (s := univ) (fun i _ => point i)
  rw [sum_add_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, card_univ, hn] at hs
  push_cast at hs
  rw [div_le_iff₀ (by positivity : 0 < (r : ℝ)+1)]
  linarith

theorem gapSupremum {c : ℝ} (h : c < 2) :
    ∃ r : ℕ, 1 ≤ r ∧ c < (2*(r : ℝ)+1)/(r+1) ∧ (2*(r : ℝ)+1)/(r+1) < 2 := by
  obtain ⟨r, hr⟩ := exists_nat_gt (1/(2-c))
  rw [div_lt_iff₀ (by linarith : 0 < 2-c)] at hr
  refine ⟨r+1, by omega, ?_⟩
  push_cast
  rw [lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  constructor <;> linarith

end Graph

section Protocol

abbrev PairInput := ℤ × ℤ
def oneChange (x y : PairInput) :=
  (x.1 = y.1 ∧ |x.2-y.2| ≤ 1) ∨ (x.2 = y.2 ∧ |x.1-y.1| ≤ 1)

def noisy {X : Type} (q : X → ℤ) (ε : ℝ) (h : 0 < ε) (x : X) :=
  (discLapMech q 1 (by decide) ε h x).toMeasure

instance noisyProb {X : Type} (q : X → ℤ) (ε : ℝ) (h : 0 < ε) (x : X) :
    IsProbabilityMeasure (noisy q ε h x) := by unfold noisy; infer_instance

theorem privateQuery {X : Type} {A : X → X → Prop} (q : X → ℤ) {ε : ℝ} (h : 0 < ε)
    (hs : ∀ x y, A x y → |q x - q y| ≤ 1) :
    ProbPureDP (noisy q ε h) A ε :=
  ⟨fun _ => inferInstance, h.le, discLapMech_pureDP (by decide) h (by simpa using hs)⟩

lemma unchanged {X : Type} {A : X → X → Prop} (q : X → ℤ) {ε : ℝ} (h : 0 < ε)
    (hs : ∀ x y, A x y → q x = q y) : PureDP (noisy q ε h) A 0 := by
  intro x y hxy s _
  simp [noisy, discLapMech, hs x y hxy]

/-- View at a receiver of the two independently perturbed neighbors. -/
def independentView (ε : ℝ) (h : 0 < ε) (x : PairInput) :=
  (noisy Prod.fst ε h x).prod (noisy Prod.snd ε h x)

theorem independentPrivacy {ε : ℝ} (h : 0 < ε) :
    ProbPureDP (independentView ε h) oneChange ε := by
  refine ⟨fun _ => by unfold independentView; infer_instance, h.le, ?_⟩
  intro x y hxy
  rcases hxy with hxy | hxy
  · let A := fun u v : PairInput => u.1 = v.1 ∧ |u.2-v.2| ≤ 1
    have H := (unchanged (A := A) Prod.fst h (fun _ _ g => g.1)).prod_comp
      (privateQuery (A := A) Prod.snd h (fun _ _ g => g.2)).2.2
    rw [zero_add] at H
    exact H x y hxy
  · let A := fun u v : PairInput => u.2 = v.2 ∧ |u.1-v.1| ≤ 1
    have H := (privateQuery (A := A) Prod.fst h (fun _ _ g => g.2)).2.2.prod_comp
      (unchanged (A := A) Prod.snd h (fun _ _ g => g.1))
    rw [add_zero] at H
    exact H x y hxy

/-- K₃ with local noises at A,B and independent masks on AC,BC.
For observer A, subtract its own known AC mask. The two remaining
messages are B+η_B−ζ_BC and C+ζ_BC. Observer B is symmetric. -/
def maskedView (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (x : PairInput) :=
  (((discLapPMF a ha).toMeasure).prod (discLapPMF b hb).toMeasure).map
    (fun z : ℤ × ℤ => (x.1+z.1-z.2, x.2+z.2))

theorem maskedPrivacy {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ProbPureDP (maskedView a b ha hb) oneChange (a+b) := by
  let q := fun x : PairInput => x.1+x.2
  have h₁ := privateQuery (A := oneChange) q ha (by
    intro x y h; unfold q; unfold oneChange at h; simp only [abs_le] at *; omega)
  have h₂ := privateQuery (A := oneChange) Prod.snd hb (by
    intro x y h; unfold oneChange at h; simp only [abs_le] at *; omega)
  let f := fun y : ℤ × ℤ => (y.1-y.2,y.2)
  have eq : maskedView a b ha hb =
      fun x => ((noisy q a ha x).prod (noisy Prod.snd b hb x)).map f := by
    funext x
    unfold noisy discLapMech maskedView
    simp only [Nat.cast_one, div_one, pmf_map_toMeasure]
    rw [Measure.map_prod_map _ _ Measurable.of_discrete Measurable.of_discrete,
      Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    congr 1
    funext z
    simp [q, f]
    omega
  rw [eq]
  refine ⟨fun x => (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance,
    by positivity, (h₁.2.2.prod_comp h₂.2.2).postprocess_map Measurable.of_discrete⟩

/-- Extra independent receiver randomness and deterministic reconstruction of the view. -/
theorem receiverView {X Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]
    {M : X → Measure Y} {A : X → X → Prop} {ε : ℝ} (h : ProbPureDP M A ε)
    (coins : Measure Z) [IsProbabilityMeasure coins] {T : Type} [MeasurableSpace T]
    {f : Y × Z → T} (hf : Measurable f) :
    ProbPureDP (fun x => ((M x).prod coins).map f) A ε := by
  have hm := h.1
  have hc : PureDP (fun _ : X => coins) A 0 := by intro x y _ s _; simp
  have H := h.2.2.prod_comp hc
  rw [add_zero] at H
  exact ⟨fun _ => (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance, h.2.1, H.postprocess_map hf⟩

theorem cancelTriangle (x y z u v s t : ℤ) :
    (x+u-s)+(y+v-t)+(z+s+t) - (x+y+z) = u+v := by ring

def lapVar (a : ℝ) := 2 * Real.exp (-a) / (1 - Real.exp (-a)) ^ 2

lemma shiftedSecond {a : ℝ} (ha : 0 < a) (c : ℝ) :
    (∫ k : ℤ, (c + (k : ℝ))^2 ∂(discLapPMF a ha).toMeasure) = c^2 + lapVar a := by
  let μ := (discLapPMF a ha).toMeasure
  have hs : Integrable (fun k : ℤ => (k : ℝ)^2) μ := by
    by_contra hn
    have eq := integral_undef hn
    have hv : (∫ k : ℤ, (k : ℝ)^2 ∂μ) = lapVar a := discLapPMF_variance ha
    have he : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hp : 0 < 1-Real.exp (-a) := by linarith
    have hvp : 0 < lapVar a := by unfold lapVar; positivity
    linarith
  have hi : Integrable (fun k : ℤ => (k : ℝ)) μ :=
    ((memLp_two_iff_integrable_sq (Measurable.of_discrete.aestronglyMeasurable)).mpr hs).integrable
      (by norm_num)
  simp_rw [show ∀ z : ℤ, (c+(z : ℝ))^2 = c^2 + 2*c*z + (z : ℝ)^2 by intro z; ring]
  have hi' : Integrable (fun k : ℤ => c^2 + 2*c*(k : ℝ)) μ :=
    (integrable_const (c^2)).add (hi.const_mul (2*c))
  rw [integral_add hi' hs,
    integral_add (integrable_const _) (hi.const_mul (2*c)), integral_const_mul,
    discLapPMF_mean ha, discLapPMF_variance ha]
  simp [lapVar]

def twoRisk (a : ℝ) (ha : 0 < a) :=
  ∫ u : ℤ, (∫ v : ℤ, ((u : ℝ)+v)^2 ∂(discLapPMF a ha).toMeasure) ∂(discLapPMF a ha).toMeasure

def threeRisk (a : ℝ) (ha : 0 < a) :=
  ∫ u : ℤ, (∫ v : ℤ, (∫ w : ℤ, ((u : ℝ)+v+w)^2 ∂(discLapPMF a ha).toMeasure)
    ∂(discLapPMF a ha).toMeasure) ∂(discLapPMF a ha).toMeasure

lemma shiftedPlus {a : ℝ} (ha : 0 < a) (c d : ℝ) :
    (∫ k : ℤ, ((c + (k : ℝ))^2 + d) ∂(discLapPMF a ha).toMeasure) =
      c^2 + lapVar a + d := by
  have hi : Integrable (fun k : ℤ => (c + (k : ℝ))^2) (discLapPMF a ha).toMeasure := by
    by_contra hn
    have hz := integral_undef hn
    rw [shiftedSecond ha] at hz
    have hp : 0 < 1-Real.exp (-a) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    have hvp : 0 < lapVar a := by unfold lapVar; positivity
    nlinarith
  rw [integral_add hi (integrable_const d), shiftedSecond ha]
  simp

theorem riskFormula {a : ℝ} (ha : 0 < a) :
    twoRisk a ha = 2*lapVar a ∧ threeRisk a ha = 3*lapVar a := by
  have hs (d : ℝ) : (∫ u : ℤ, ((u : ℝ)^2 + d) ∂(discLapPMF a ha).toMeasure) =
      lapVar a + d := by simpa using shiftedPlus ha 0 d
  constructor
  · unfold twoRisk
    simp_rw [shiftedSecond ha, hs]
    ring
  · unfold threeRisk
    simp_rw [shiftedSecond ha, shiftedPlus ha, add_assoc, hs]
    ring

end Protocol

section Spectrum
open Polynomial Polynomial.Chebyshev Real

def stretch (γ x : ℝ) := 2*x/(1-γ)-1

lemma denominatorBounds (r : ℕ) {s : ℝ} (hs : 0 ≤ s) (hu : s < 1) :
    exp (2*r*s)/2 ≤ (T ℝ r).eval (stretch (s^2) 1) ∧
    (T ℝ r).eval (stretch (s^2) 1) ≤ exp (2*r*s/(1-s^2)) := by
  let θ := log ((1+s)/(1-s))
  have hl : 2*s ≤ θ := by
    have H := sum_range_le_log_div hs hu 1
    norm_num at H
    unfold θ
    linarith
  have hh : θ ≤ 2*(s/(1-s^2)) := by
    have H := log_div_le_sum_range_add hs hu 0
    norm_num at H
    unfold θ
    linarith
  have hp : 0 < 1-s := by linarith
  have hq : 0 < 1+s := by linarith
  have eq : stretch (s^2) 1 = cosh θ := by
    unfold stretch θ
    rw [cosh_eq, exp_neg, exp_log (div_pos hq hp), inv_div,
      show 1-s^2 = (1-s)*(1+s) by ring]
    field_simp
    ring
  rw [eq, T_real_cosh, Int.cast_natCast, cosh_eq]
  have h₁ : 2*r*s ≤ (r : ℝ)*θ := by linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg r)]
  have h₂ : (r : ℝ)*θ ≤ 2*r*s/(1-s^2) := by
    convert mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg r) using 1
    ring
  have h₃ : -((r : ℝ)*θ) ≤ (r : ℝ)*θ := by nlinarith [show 0 ≤ 2*(r : ℝ)*s by positivity]
  constructor
  · linarith [exp_le_exp.mpr h₁, exp_pos (-((r : ℝ)*θ))]
  · linarith [exp_le_exp.mpr h₂, exp_le_exp.mpr h₃]

theorem chebyshevAcceleration (r : ℕ) {s x : ℝ} (hs : 0 ≤ s) (hu : s < 1)
    (hx : 0 ≤ x) (hx' : x ≤ 1-s^2) :
    |(T ℝ r).eval (stretch (s^2) x) / (T ℝ r).eval (stretch (s^2) 1)| ≤
      2 * exp (-(2*r*s)) := by
  have hp : 0 < 1-s^2 := by nlinarith
  have h := (denominatorBounds r hs hu).1
  have hd := lt_of_lt_of_le (by positivity) h
  have ht : |stretch (s^2) x| ≤ 1 := by
    unfold stretch
    rw [abs_le]
    constructor
    · linarith [div_nonneg (show 0 ≤ 2*x by positivity) hp.le]
    · linarith [(div_le_iff₀ hp).mpr (show 2*x ≤ 2*(1-s^2) by linarith)]
  rw [abs_div, abs_of_pos hd, div_le_iff₀ hd]
  refine (abs_eval_T_real_le_one _ ht).trans ?_
  have H := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*exp (-(2*r*s)) by positivity)
  refine le_trans ?_ H
  rw [exp_neg]
  field_simp
  norm_num

/-- The polynomial is expressed in the affine coordinate y = 2λ/(1−γ)−1. -/
theorem obliviousLower {r : ℕ} {s α : ℝ} (hs : 0 ≤ s) (hu : s < 1)
    (ha : 0 < α) (p : ℝ[X]) (hd : p.degree ≤ r)
    (hn : p.eval (stretch (s^2) 1) = 1)
    (hb : ∀ y ∈ Set.Icc (-1) 1, |p.eval y| ≤ α) :
    exp (-(2*r*s/(1-s^2))) ≤ α := by
  have hp : 0 < 1-s^2 := by nlinarith
  have hx : 1 ≤ stretch (s^2) 1 := by
    unfold stretch
    rw [le_sub_iff_add_le, le_div_iff₀ hp]
    nlinarith
  have deg : (C α⁻¹ * p).degree ≤ r :=
    ((degree_mul_le _ _).trans (add_le_add degree_C_le hd)).trans (by simp)
  have bd (y : ℝ) (hy : y ∈ Set.Icc (-1) 1) : |(C α⁻¹ * p).eval y| ≤ 1 := by
    rw [eval_mul, eval_C, abs_mul, abs_of_pos (inv_pos.mpr ha), inv_mul_le_iff₀ ha, mul_one]
    exact hb y hy
  have H := eval_iterate_derivative_le_of_forall_abs_le_one (k := 0) hx deg bd
  simp only [Function.iterate_zero_apply, eval_mul, eval_C, hn, mul_one] at H
  rw [exp_neg, inv_le_comm₀ (exp_pos _) ha]
  exact H.trans (denominatorBounds r hs hu).2

theorem standardContraction {γ x : ℝ} (h : 0 ≤ x) (hu : x ≤ 1-γ) (r : ℕ) :
    |x^r| ≤ exp (r*(-γ)) := by
  rw [abs_of_nonneg (pow_nonneg h _), exp_natCast_mul]
  exact pow_le_pow_left₀ h (by linarith [add_one_le_exp (-γ)]) _

end Spectrum

section Rounds
variable {V : Type} [Fintype V] [DecidableEq V]

/-- At one of two disjoint light cones at least half the data are invisible.
Inputs are represented by their sets of ones. -/
theorem lightCone {Ω : Type} [Fintype Ω] (p : Ω → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (ball : V → Finset V) (out : V → Finset V → Ω → ℝ)
    (locality : ∀ v x y, x ∩ ball v = y ∩ ball v → out v x = out v y)
    (a b : V) (hd : Disjoint (ball a) (ball b)) :
    ∃ v x, (Fintype.card V : ℝ)/4 ≤ ∑ i, p i * |out v x i - (x.card : ℝ)| := by
  have hc := card_le_univ (ball a ∪ ball b)
  rw [card_union_of_disjoint hd] at hc
  obtain ⟨v, hv⟩ : ∃ v, 2*(ball v).card ≤ Fintype.card V := by
    by_cases h : 2*(ball a).card ≤ Fintype.card V
    · exact ⟨a,h⟩
    · exact ⟨b,by omega⟩
  let C := univ \ ball v
  have hn : (Fintype.card V : ℝ) ≤ 2*(C.card : ℝ) := by
    exact_mod_cast (show Fintype.card V ≤ 2*C.card by
      unfold C; rw [card_sdiff_of_subset (subset_univ _), card_univ]; omega)
  have he := locality v ∅ C (by ext; simp [C])
  have H := sum_le_sum (s := univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (show (C.card : ℝ) ≤ |out v C i| + |out v C i - C.card| by
      linarith [le_abs_self (out v C i), neg_le_abs (out v C i - C.card)]) (hp i))
  simp_rw [mul_add] at H
  rw [← sum_mul, hs, sum_add_distrib] at H
  by_cases h : (Fintype.card V : ℝ)/4 ≤ ∑ i, p i * |out v C i - C.card|
  · exact ⟨v,C,h⟩
  · refine ⟨v,∅,?_⟩
    rw [he]
    simp only [card_empty, Nat.cast_zero, sub_zero]
    linarith

def crossing (G : V → V → Bool) (S : Finset V) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ univ \ S, if G i j then (1 : ℝ) else 0

/-- Apply gossip to the indicator of the smaller shore and track the
deficit there. The bound also holds without column stochasticity if
the restricted column sums are at most one. -/
theorem conductanceLower (G : V → V → Bool) (S : Finset V)
    (W : ℕ → V → V → ℝ) (z : ℕ → V → ℝ) (c : ℝ)
    (hw : ∀ t i j, 0 ≤ W t i j)
    (hr : ∀ t i, ∑ j, W t i j = 1) (hc : ∀ t j, ∑ i, W t i j = 1)
    (edge : ∀ t i j, i ≠ j → W t i j ≤ if G i j then c else 0)
    (init : ∀ i ∈ S, z 0 i = 1) (rangeZ : ∀ t i, 0 ≤ z t i ∧ z t i ≤ 1)
    (step : ∀ t i, z (t+1) i = ∑ j, W t i j * z t j)
    (r : ℕ) (acc : ∀ i ∈ S, z r i ≤ 3/4) :
    (S.card : ℝ)/4 ≤ r * (c * crossing G S) := by
  have H (t : ℕ) : ∑ i ∈ S, (1-z t i) ≤ t * (c * crossing G S) := by
    induction t with
    | zero =>
      rw [sum_eq_zero (fun i hi => by rw [init i hi, sub_self])]
      simp
    | succ t ih =>
      have row (i : V) (hi : i ∈ S) :
          1-z (t+1) i ≤ (∑ j ∈ S, W t i j * (1-z t j)) +
            c * ∑ j ∈ univ \ S, if G i j then (1 : ℝ) else 0 := by
        have eq : 1-z (t+1) i = ∑ j, W t i j * (1-z t j) := by
          simp_rw [mul_sub, mul_one, sum_sub_distrib, hr, step]
        rw [eq, ← sum_sdiff (subset_univ S), add_comm, mul_sum]
        apply add_le_add_right
        apply sum_le_sum
        intro j hj
        have hij : i ≠ j := fun e => (mem_sdiff.mp hj).2 (e ▸ hi)
        refine (mul_le_of_le_one_right (hw t i j) (by linarith [(rangeZ t j).1] :
          1-z t j ≤ 1)).trans ?_
        simpa [mul_ite] using edge t i j hij
      have col (j : V) : ∑ i ∈ S, W t i j * (1-z t j) ≤ 1-z t j := by
        rw [← sum_mul]
        apply mul_le_of_le_one_left (sub_nonneg.mpr (rangeZ t j).2)
        exact (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ => hw t i j)).trans
          (hc t j).le
      refine (sum_le_sum row).trans ?_
      rw [sum_add_distrib, sum_comm, ← mul_sum, Nat.cast_succ, add_mul, one_mul]
      exact add_le_add ((sum_le_sum (fun j _ => col j)).trans ih) le_rfl
  have L := sum_le_sum (s := S) (fun i hi => show (1 : ℝ)/4 ≤ 1-z r i by linarith [acc i hi])
  rw [sum_const, nsmul_eq_mul] at L
  linarith [H r]

end Rounds

section Pendant

variable {N L : ℕ}

/-- A clique with a pendant edge at each selected vertex. -/
def pendant (f : Fin L ↪ Fin N) : Fin N ⊕ Fin L → Fin N ⊕ Fin L → Bool
  | .inl a, .inl b => clique a b
  | .inl a, .inr j => decide (a = f j)
  | .inr j, .inl a => decide (a = f j)
  | .inr _, .inr _ => false

lemma pendantSingleton (f : Fin L ↪ Fin N) (j : Fin L) :
    isolable (pendant f) 1 {Sum.inr j} := by
  refine ⟨singleton_nonempty _, ?_, ?_⟩
  · intro A sub ha hb
    have eq := (singleton_subset_iff.mpr (show Sum.inr j ∈ A by
      obtain ⟨a, h⟩ := ha
      rwa [← mem_singleton.mp (sub h)]))
    rw [sdiff_eq_empty_iff_subset.mpr eq] at hb
    simp at hb
  · apply card_le_one.mpr
    intro x hx y hy
    have e (v) (hv : v ∈ boundary (pendant f) {Sum.inr j}) : v = Sum.inl (f j) := by
      cases v <;> simp [boundary, pendant] at hv ⊢
      exact hv
    exact (e x hx).trans (e y hy).symm

lemma pendantHit (f : Fin L ↪ Fin N) (hl : 2 ≤ L)
    {C : Finset (Fin N ⊕ Fin L)} (hc : isolable (pendant f) 1 C) :
    ∃ j, Sum.inr j ∈ C := by
  by_contra! h
  obtain ⟨u, hu⟩ := hc.1
  cases u with
  | inr j => exact h j hu
  | inl a =>
    let g : Fin L → Fin N ⊕ Fin L := fun j =>
      if Sum.inl (f j) ∈ C then Sum.inr j else Sum.inl (f j)
    have hg (j) : g j ∈ boundary (pendant f) C := by
      unfold g
      split_ifs with hj
      · exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, h j⟩, _, hj, by simp [pendant]⟩
      · have ne : a ≠ f j := fun e => hj (e ▸ hu)
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hj⟩, _, hu, by simp [pendant, clique, ne]⟩
    have hi : Function.Injective g := by
      intro i j
      unfold g
      split_ifs <;> simp
    have he := hi (card_le_one.mp hc.2.2 _ (hg ⟨0, by omega⟩) _ (hg ⟨1, by omega⟩))
    exact absurd (congrArg Fin.val he) (by simp)

theorem pendantOptimum (f : Fin L ↪ Fin N) (hl : 2 ≤ L) :
    (∀ j, isolable (pendant f) 1 {Sum.inr j}) ∧
    cover (pendant f) 1 (Sum.elim (fun _ => 0) (fun _ => 1)) ∧
    ∀ w, cover (pendant f) 1 w → (L : ℝ) ≤ ∑ v, w v := by
  have hn (i : Fin N ⊕ Fin L) : 0 ≤ Sum.elim (fun _ => (0 : ℝ)) (fun _ => 1) i := by
    cases i <;> simp
  refine ⟨pendantSingleton f, ⟨hn, ?_⟩, ?_⟩
  · intro C hc
    obtain ⟨j,hj⟩ := pendantHit f hl hc
    exact single_le_sum (fun i _ => hn i) hj
  · intro w hw
    rw [Fintype.sum_sum_type]
    apply le_add_of_nonneg_of_le (sum_nonneg (fun _ _ => hw.1 _))
    simpa using sum_le_sum (s := univ) (fun j _ => hw.2 _ (pendantSingleton f j))

end Pendant

section Embedding

def bit (a : Bool) : ℤ := if a then 1 else 0
def weight {n : ℕ} (a : Fin n → Bool) := ∑ j, bit (a j)
def signedIP {n : ℕ} (a b : Fin n → Bool) :=
  ∑ j, (2*bit (a j)-1)*(2*bit (b j)-1)

theorem universalEmbedding {n m : ℕ} (hm : 3 ≤ m) (a b : Fin n → Bool) :
    let ip := ∑ j, bit (a j)*bit (b j)*(∏ _ : Fin (m-2), (1 : ℤ))
    let maj := ∑ j, if ((m+1)/2 : ℕ) ≤
      bit (a j)+bit (b j)+(((m+1)/2-2 : ℕ) : ℤ) then (1 : ℤ) else 0
    let q := ∑ j, (bit (a j)+bit (b j)+(∑ _ : Fin (m-2), (0 : ℤ)))^2
    ((m+1)/2-2) + m/2 = m-2 ∧ maj = ip ∧
    signedIP a b = 4*ip - 2*weight a - 2*weight b + n ∧
    signedIP a b = 2*q - 4*weight a - 4*weight b + n ∧
    signedIP a b = ∑ j, (2*bit (a j)-1)*(2*bit (b j)-1)*(∏ _ : Fin (m-2), (1 : ℤ)) := by
  dsimp only
  refine ⟨by omega, sum_congr rfl ?_, ?_, ?_, by simp [signedIP]⟩
  · intro j _
    cases a j <;> cases b j <;> simp [bit] <;> omega
  all_goals
    simp only [signedIP, weight, sum_const_zero, add_zero, prod_const_one, mul_one, mul_sum,
      ← sum_sub_distrib]
    conv_rhs => rhs; rw [show (n : ℤ) = ∑ _ : Fin n, (1 : ℤ) by simp]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    cases a j <;> cases b j <;> norm_num [bit]

lemma weightSensitivity {n : ℕ} : ∀ x y : Fin n → Bool, HammingAdj x y →
    |weight x - weight y| ≤ 1 := by
  intro x y h
  unfold weight
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have eq (i : Fin n) : |bit (x i)-bit (y i)| = if x i ≠ y i then (1 : ℤ) else 0 := by
    cases x i <;> cases y i <;> norm_num [bit]
  simp_rw [eq]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast h

lemma weightPrivate {n : ℕ} {a : ℝ} (ha : 0 < a) :
    ProbPureDP (noisy (@weight n) a ha) HammingAdj a := by
  exact privateQuery weight ha weightSensitivity

theorem fixedWeightPrivacy (n : ℕ) :
    ProbPureDP (noisy (@weight n) 10 (by norm_num)) HammingAdj 10 := by
  exact weightPrivate (by norm_num)

theorem weightTail :
    (discLapPMF 10 (by norm_num)).toMeasure {k : ℤ | 0 < |k|} ≤
      ENNReal.ofReal (1/4000) := by
  have he : 8000 < Real.exp 10 := by
    have H := pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by decide : (10 : ℕ) ≠ 0)
    rw [← Real.exp_natCast_mul] at H
    norm_num at H
    linarith
  have H := discLapPMF_tail_eq (α := 10) (by norm_num) 0
  norm_num only [Nat.cast_zero, zero_add, pow_one] at H
  rw [H]
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_iff₀ (by positivity)]
  have hsmall : Real.exp (-10) < 1/8000 := by
    rw [Real.exp_neg, one_div]
    exact (inv_lt_inv₀ (by positivity) (by norm_num)).mpr he
  linarith [Real.exp_pos (-10)]

theorem regimePartition (m t κ : ℕ) :
    (κ ≥ t+1 ∧ 2*t < m) ∨ (κ ≤ t ∧ 2*t < m) ∨ (m+1)/2 ≤ t := by omega

end Embedding

section Replay

variable {I X R M B : Type} [Fintype I] [DecidableEq I] [Fintype R]

/-- A synchronous history is stored newest round first. A block emits
its whole outgoing vector from its input, tape and incident history.
Public randomness and fixed outside inputs can be curried into send. -/
def execute (observe : I → (I → M) → B) (send : I → X → R → List B → M)
    (x : I → X) (r : I → R) : ℕ → List (I → M)
  | 0 => []
  | t+1 =>
    let h := execute observe send x r t
    (fun i => send i (x i) (r i) (h.map (observe i))) :: h

def matchesLocal (emit : List B → M) : List (M × B) → Prop
  | [] => True
  | m :: h => m.1 = emit (h.map Prod.snd) ∧ matchesLocal emit h

def incident (observe : I → (I → M) → B) (h : List (I → M)) (i : I) :=
  h.map fun m => (m i, observe i m)

omit [Fintype I] [DecidableEq I] [Fintype R] in
theorem replayIff (observe : I → (I → M) → B) (send : I → X → R → List B → M)
    (x : I → X) (r : I → R) (h : List (I → M)) :
    execute observe send x r h.length = h ↔
    ∀ i, matchesLocal (send i (x i) (r i)) (incident observe h i) := by
  induction h with
  | nil => simp [execute, matchesLocal, incident]
  | cons m h ih =>
    simp only [List.length_cons, execute, List.cons.injEq]
    constructor
    · rintro ⟨eq, eh⟩ i
      have ei := congrFun eq i
      rw [eh] at ei
      simp only [incident, List.map_cons, matchesLocal, List.map_map, Function.comp_def]
      exact ⟨ei.symm, ih.mp eh i⟩
    · intro H
      simp only [incident, List.map_cons, matchesLocal, List.map_map, Function.comp_def] at H
      have eh := ih.mpr fun i => (H i).2
      exact ⟨by rw [eh]; funext i; exact (H i).1.symm, eh⟩

theorem interactiveFactorization (observe : I → (I → M) → B)
    (send : I → X → R → List B → M) (x : I → X) (p : I → R → ℝ)
    (h : List (I → M)) [DecidableEq M] :
    (∑ r : I → R, if execute observe send x r h.length = h then ∏ i, p i (r i) else 0) =
    ∏ i, ∑ u, p i u * (Set.indicator
      {s | matchesLocal (send i (x i) s) (incident observe h i)} (fun _ => (1 : ℝ)) u) := by
  classical
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro r _
  split_ifs with he
  · have H := (replayIff observe send x r h).mp he
    simp [Set.indicator, H]
  · rw [replayIff] at he
    push Not at he
    obtain ⟨i,hi⟩ := he
    exact (prod_eq_zero (mem_univ i) (by simp [Set.indicator, hi])).symm

theorem boundaryPrivacy {A Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]
    {M : A → Measure Y} {rel : A → A → Prop} {ε δ : ℝ}
    (h : ProbApproxDP M rel ε δ) {π : Y → Z} (hp : Measurable π) :
    ProbApproxDP (fun x => (M x).map π) rel ε δ :=
  ⟨fun x => (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).mpr (h.1 x),
    h.2.1, h.2.2.1, h.2.2.2.postprocess_map hp⟩

end Replay

section Testing
variable {X Y : Type} [MeasurableSpace Y]

/-- Lower bound for testing two sums with disjoint success events.
The event A is the decision in favour of x. -/
theorem testingLower {M : X → Measure Y} {rel : X → X → Prop} {ε δ : ℝ}
    (h : ProbApproxDP M rel ε δ) {x y : X} (xy : rel x y)
    (A : Set Y) (ha : MeasurableSet A) :
    (1-δ)/(1+Real.exp ε) ≤ max ((M x).real Aᶜ) ((M y).real A) := by
  have := h.1 x
  have := h.1 y
  have H := (ENNReal.toReal_le_toReal (measure_ne_top (M x) A)
    (by finiteness)).mpr (h.2.2.2 x y xy A ha)
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal h.2.2.1] at H
  rw [div_le_iff₀ (by positivity), measureReal_compl ha]
  simp only [Measure.real_def] at *
  generalize (M x A).toReal = a at *
  generalize (M y A).toReal = b at *
  simp only [measure_univ, ENNReal.toReal_one]
  linarith [le_max_left (1-a) b,
    mul_le_mul_of_nonneg_left (le_max_right (1-a) b) (Real.exp_pos ε).le]

end Testing

section SpecAuditWitnesses

theorem triangleSeparation :
    let a := Real.log (9/4)
    let b := Real.log (10/9)
    let ε := Real.log (5/2)
    ∃ (ha : 0 < a) (hb : 0 < b) (he : 0 < ε),
      ε ≤ 1 ∧ ProbPureDP (maskedView a b ha hb) oneChange ε ∧
      ProbPureDP (independentView a ha) oneChange ε ∧
      ProbPureDP (independentView ε he) oneChange ε ∧
      twoRisk a ha < threeRisk ε he := by
  dsimp only
  have ha : 0 < Real.log (9/4) := Real.log_pos (by norm_num)
  have hb : 0 < Real.log (10/9) := Real.log_pos (by norm_num)
  have he : 0 < Real.log (5/2) := Real.log_pos (by norm_num)
  have eq : Real.log (9/4) + Real.log (10/9) = Real.log (5/2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  refine ⟨ha,hb,he, (Real.log_le_iff_le_exp (by norm_num)).mpr
    (by linarith [Real.exp_one_gt_d9]), eq ▸ maskedPrivacy ha hb,
    ⟨(independentPrivacy ha).1, he.le, (independentPrivacy ha).2.2.mono (by linarith)⟩,
    independentPrivacy he, ?_⟩
  rw [(riskFormula ha).1, (riskFormula he).2]
  norm_num [lapVar, Real.exp_neg, Real.exp_log]

theorem triangleConsensus (x y z : ℝ) :
    (4*((2*x+y+z)/4)-x)/3 = (x+y+z)/3 := by ring

theorem twoVertexEndpoint (x y : ℝ) :
    (x-(x-y)/2 = (x+y)/2) ∧ (y-(y-x)/2 = (x+y)/2) ∧
    (1 : ℝ) - (1-2/2) = 1 ∧ ¬ ∃ c : ℝ, c*(1-1) = 2 := by
  refine ⟨by ring, by ring, by norm_num, by simp⟩

theorem oddFive :
    (∀ A B : Finset (Fin 5), isolable clique 2 A → isolable clique 2 B → ¬ Disjoint A B) ∧
    ∀ w : Fin 5 → ℝ, cover clique 2 w → 1 < ∑ i, w i := by
  have h := oddClique (V := Fin 5) 2 (by simp)
  exact ⟨h.1, fun w hw => lt_of_lt_of_le (by norm_num) (h.2.2 w hw)⟩

theorem cliqueLeaves :
    let f : Fin 3 ↪ Fin 4 := Fin.castLEEmb (by decide)
    (∀ j, isolable (pendant f) 1 {Sum.inr j}) ∧
    cover (pendant f) 1 (Sum.elim (fun _ => 0) (fun _ => 1)) ∧
    ∀ w, cover (pendant f) 1 w → 3 ≤ ∑ v, w v := by
  simpa using pendantOptimum (Fin.castLEEmb (show 3 ≤ 4 by decide)) (by decide)

theorem rejectZero (ε δ : ℝ) :
    ¬ ProbApproxDP (fun _ : Bool => (0 : Measure ℤ)) (fun _ _ => True) ε δ := by
  intro h
  have := (h.1 false).measure_univ
  simp at this

theorem rejectNoiseless {ε δ : ℝ} (hd : δ < 1) :
    ¬ ProbApproxDP (fun x : PairInput => Measure.dirac (x.1+x.2)) oneChange ε δ := by
  intro h
  have H := h.2.2.2 (0,0) (1,0) (by norm_num [oneChange]) {0} (measurableSet_singleton _)
  simp at H
  exact hd.not_ge H

theorem rejectIndependent {Ω : Type} [Fintype Ω] (p z : Ω → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (n : ℝ) :
    n/2 ≤ max (∑ i, p i * |z i|) (∑ i, p i * |z i-n|) := by
  have H := sum_le_sum (s := univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (show n ≤ |z i| + |z i-n| by
      linarith [le_abs_self (z i), neg_le_abs (z i-n)]) (hp i))
  simp_rw [mul_add] at H
  rw [← sum_mul, hs, sum_add_distrib] at H
  generalize (∑ i, p i * |z i|) = a at *
  generalize (∑ i, p i * |z i-n|) = b at *
  linarith [le_max_left a b, le_max_right a b]

end SpecAuditWitnesses

section Uncrossing
variable {V : Type} [Fintype V] [DecidableEq V] (G : V → V → Bool)

def closedN (A : Finset V) := A ∪ boundary G A

lemma closed_mem {v : V} {A : Finset V} :
    v ∈ closedN G A ↔ v ∈ A ∨ ∃ u ∈ A, G u v = true := by
  by_cases h : v ∈ A <;> simp [closedN, boundary, h]

lemma closed_card (A : Finset V) :
    (closedN G A).card = A.card + (boundary G A).card := by
  exact card_union_of_disjoint (disjoint_left.mpr fun _ hv hb =>
    (mem_sdiff.mp (mem_filter.mp hb).1).2 hv)

theorem boundarySubmodular (A B : Finset V) :
    (boundary G (A ∩ B)).card + (boundary G (A ∪ B)).card ≤
    (boundary G A).card + (boundary G B).card := by
  have eq : closedN G (A ∪ B) = closedN G A ∪ closedN G B := by
    ext v
    simp only [closed_mem, mem_union]
    grind
  have sub : closedN G (A ∩ B) ⊆ closedN G A ∩ closedN G B := by
    intro v
    simp only [closed_mem, mem_inter]
    grind
  have h := card_union_add_card_inter (closedN G A) (closedN G B)
  rw [← eq, closed_card, closed_card, closed_card] at h
  have le := card_le_card sub
  rw [closed_card] at le
  have := card_union_add_card_inter A B
  omega

def smallCut (k : ℕ) (C : Finset V) := C.Nonempty ∧ (boundary G C).card ≤ k

def minimalCut (k : ℕ) (C : Finset V) :=
  smallCut G k C ∧ ∀ D ⊆ C, smallCut G k D → D = C

lemma containsMinimal {k : ℕ} {C : Finset V} (h : smallCut G k C) :
    ∃ D ⊆ C, minimalCut G k D := by
  classical
  let S := C.powerset.filter (smallCut G k)
  obtain ⟨D,hd,hm⟩ := S.exists_min_image Finset.card
    ⟨C, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),h⟩⟩
  have hs := mem_powerset.mp (mem_filter.mp hd).1
  refine ⟨D, hs, (mem_filter.mp hd).2, fun E he hc => eq_of_subset_of_card_le he ?_⟩
  exact hm E (mem_filter.mpr ⟨mem_powerset.mpr (he.trans hs),hc⟩)

lemma minimalJoined {k : ℕ} {C : Finset V} (h : minimalCut G k C) :
    isolable G k C := by
  refine ⟨h.1.1, ?_, h.1.2⟩
  intro A ha hn hne
  by_contra! hno
  have sub : boundary G A ⊆ boundary G C := by
    intro v hv
    obtain ⟨hv', u, hu, he⟩ := mem_filter.mp hv
    have hc : v ∉ C := fun hc => hno u hu v (mem_sdiff.mpr ⟨hc,(mem_sdiff.mp hv').2⟩) he
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hc⟩,u,ha hu,he⟩
  have heq := h.2 A ha ⟨hn,(card_le_card sub).trans h.1.2⟩
  rw [heq,sdiff_self] at hne
  exact not_nonempty_empty hne

def packing (k : ℕ) (F : Finset (Finset V)) :=
  (∀ A ∈ F, isolable G k A) ∧ (F : Set (Finset V)).PairwiseDisjoint id

def ν (k : ℕ) : ℕ := by
  classical
  exact (univ.filter (packing G k)).sup Finset.card

lemma packing_le {k : ℕ} {F : Finset (Finset V)} (h : packing G k F) :
    F.card ≤ ν G k := by
  classical
  exact le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_univ F,h⟩)

theorem packingCover {k : ℕ} {w : V → ℝ} (hw : cover G k w) :
    (ν G k : ℝ) ≤ ∑ v, w v := by
  classical
  have pos := sum_nonneg (s := univ) (fun i _ => hw.1 i)
  have hc : ν G k ≤ ⌊∑ v, w v⌋₊ := by
    apply Finset.sup_le
    intro F hf
    have h : packing G k F := (mem_filter.mp hf).2
    apply Nat.le_floor
    have le := sum_le_sum (s := F) (fun A ha => hw.2 A (h.1 A ha))
    rw [sum_const, nsmul_eq_mul, mul_one] at le
    have he : (∑ A ∈ F, ∑ i ∈ A, w i) = ∑ i ∈ F.biUnion id, w i := (sum_biUnion h.2).symm
    rw [he] at le
    exact le.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hw.1 i))
  exact (Nat.cast_le.mpr hc).trans (Nat.floor_le pos)

theorem uncrossStep (k : ℕ) (H : Finset V)
    (prev : ∀ A : Finset V, A.Nonempty → (boundary G A).card < k → ¬ Disjoint A H) :
    ∃ K : Finset V, K.card ≤ H.card + ν G k ∧
      ∀ A, smallCut G k A → ¬ Disjoint A K := by
  classical
  let F := univ.filter (fun A => minimalCut G k A ∧ Disjoint A H)
  have mem {A} : A ∈ F ↔ minimalCut G k A ∧ Disjoint A H := by simp [F]
  have pack : packing G k F := by
    refine ⟨fun _ ha => minimalJoined G (mem.mp ha).1, ?_⟩
    intro A ha B hb ne
    obtain ⟨ma, da⟩ := mem.mp ha
    obtain ⟨mb, db⟩ := mem.mp hb
    change Disjoint A B
    by_contra hd
    obtain ⟨v,hv,hw⟩ := not_disjoint_iff.mp hd
    have hi : k < (boundary G (A ∩ B)).card := by
      by_contra! le
      have sm : smallCut G k (A ∩ B) := ⟨⟨v,mem_inter.mpr ⟨hv,hw⟩⟩,le⟩
      exact ne ((ma.2 _ inter_subset_left sm).symm.trans (mb.2 _ inter_subset_right sm))
    have hu := boundarySubmodular G A B
    have ca := ma.1.2
    have cb := mb.1.2
    exact prev (A ∪ B) ⟨v,mem_union_left _ hv⟩ (by omega) (disjoint_union_left.mpr ⟨da,db⟩)
  let pick : F → V := fun A => Classical.choose (mem.mp A.property).1.1.1
  refine ⟨H ∪ F.attach.image pick, (card_union_le _ _).trans (Nat.add_le_add_left ?_ _), ?_⟩
  · exact card_image_le.trans (by rw [card_attach]; exact packing_le G pack)
  · intro A ha hd
    obtain ⟨D,sub,md⟩ := containsMinimal G ha
    have hD : D ∈ F := mem.mpr ⟨md, Disjoint.mono_left sub (disjoint_union_right.mp hd).1⟩
    let d : F := ⟨D,hD⟩
    exact disjoint_left.mp (disjoint_union_right.mp hd).2
      (sub (show pick d ∈ D from Classical.choose_spec (mem.mp d.property).1.1.1))
      (mem_image_of_mem pick (mem_attach _ d))

theorem integralHitting (k : ℕ) :
    ∃ H : Finset V, H.card ≤ ∑ j ∈ range (k+1), ν G j ∧
      ∀ A, smallCut G k A → ¬ Disjoint A H := by
  induction k with
  | zero =>
    simpa using uncrossStep G 0 ∅ (by intro A _ h; omega)
  | succ k ih =>
    obtain ⟨H,hs,hh⟩ := ih
    obtain ⟨K,hk,hit⟩ := uncrossStep G (k+1) H
      (fun A hn hl => hh A ⟨hn,Nat.le_of_lt_succ hl⟩)
    exact ⟨K,by rw [sum_range_succ]; exact hk.trans (add_le_add_left hs _),hit⟩

end Uncrossing

section Sandwich
variable {V : Type} [Fintype V] [DecidableEq V] (G : V → V → Bool)

theorem sandwich (k : ℕ) :
    ∃ H : Finset V, (∀ A, isolable G k A → ¬ Disjoint A H) ∧
      cover G k (fun v => if v ∈ H then 1 else 0) ∧
      H.card ≤ ∑ j ∈ range (k+1), ν G j ∧
      (∑ j ∈ range (k+1), ν G j) ≤ (k+1)*ν G k := by
  classical
  obtain ⟨H,hs,hh⟩ := integralHitting G k
  have hit (A) (ha : isolable G k A) := hh A ⟨ha.1,ha.2.2⟩
  have hn (i : V) : (0 : ℝ) ≤ if i ∈ H then 1 else 0 := by split <;> norm_num
  refine ⟨H,hit,⟨hn,?_⟩,hs,?_⟩
  · intro A ha
    obtain ⟨i,hi,hi'⟩ := not_disjoint_iff.mp (hit A ha)
    simpa [hi'] using (single_le_sum (s := A) (fun j _ => hn j) hi)
  · have mono (j : ℕ) (hj : j ∈ range (k+1)) : ν G j ≤ ν G k := by
      apply Finset.sup_le
      intro F hf
      have h : packing G j F := (mem_filter.mp hf).2
      refine packing_le G ⟨?_,h.2⟩
      intro A ha
      obtain ⟨ne,hc,le⟩ := h.1 A ha
      exact ⟨ne,hc, le.trans (Nat.le_of_lt_succ (mem_range.mp hj))⟩
    simpa using sum_le_sum mono

theorem centralPacking [Nonempty V] {k : ℕ} (h : resilient G k)
    (hk : 2*k < Fintype.card V) : ν G k = 1 := by
  classical
  apply le_antisymm
  · apply Finset.sup_le
    intro F hf
    have H : packing G k F := (mem_filter.mp hf).2
    exact card_le_one.mpr fun A ha B hb => by
      by_contra hn
      exact (centralThreshold h hk).1 A B (H.1 A ha) (H.1 B hb) (H.2 ha hb hn)
  · have hp : packing G k {univ} := by
      constructor
      · intro A ha
        rw [mem_singleton.mp ha]
        exact ⟨univ_nonempty, by simpa using h ∅ (by simp), by simp [boundary]⟩
      · simp
    simpa using packing_le G hp

theorem exactPendant {N L : ℕ} (f : Fin L ↪ Fin N) (hl : 2 ≤ L) :
    ν (pendant f) 1 = L := by
  apply le_antisymm
  · have h := packingCover _ (pendantOptimum f hl).2.1
    simpa [Fintype.sum_sum_type] using h
  · let g := fun j : Fin L => ({Sum.inr j} : Finset (Fin N ⊕ Fin L))
    have hg : Function.Injective g := by intro i j; simp [g]
    have hp : packing (pendant f) 1 (univ.image g) := by
      constructor
      · intro A ha
        obtain ⟨j,_,rfl⟩ := mem_image.mp ha
        exact pendantSingleton f j
      · intro A ha B hb
        obtain ⟨i,_,rfl⟩ := mem_image.mp ha
        obtain ⟨j,_,rfl⟩ := mem_image.mp hb
        simp [g, Function.onFun]
    simpa [card_image_of_injective _ hg] using packing_le _ hp

end Sandwich

section Gaussian
open ProbabilityTheory
open scoped NNReal

theorem gaussianFloor {v : ℝ≥0} (hv : v ≠ 0) {ρ : ℝ}
    (h : ProbZCDP (gaussianMech (fun x : ℝ => x) v) (fun x y => |x-y| ≤ 1) ρ) :
    1/(2*(v : ℝ)) ≤ ρ := by
  simpa using gaussianMech_zcdp_tight hv h.2.2 h.2.1 (x := 1) (y := 0) (by norm_num)

/-- A sufficient (deliberately loose) calibration by trimming the Gaussian tails. -/
theorem largeGaussian {v : ℝ≥0} (hv : 1 ≤ (v : ℝ)) :
    ProbApproxDP (gaussianMech (fun x : ℝ => x) v)
      (fun x y => |x-y| ≤ 1) 1 (4/(v : ℝ)) := by
  have hp : 0 < (v : ℝ) := by linarith
  have hn : v ≠ 0 := (NNReal.coe_pos.mp hp).ne'
  refine ⟨fun _ => inferInstance, by norm_num, by positivity, ?_⟩
  intro x y hxy A _
  let B := {z : ℝ | (v : ℝ)/2 ≤ |z-x|}
  have tail : gaussianReal x v B ≤ ENNReal.ofReal (4/(v : ℝ)) := by
    have hi : MemLp (fun u : ℝ => u) 2 (gaussianReal x v) :=
      memLp_id_gaussianReal' 2 (by norm_num)
    have H := meas_ge_le_variance_div_sq hi (show 0 < (v : ℝ)/2 by positivity)
    rw [variance_fun_id_gaussianReal, integral_id_gaussianReal,
      show (v : ℝ) / ((v : ℝ)/2)^2 = 4/(v : ℝ) by field_simp; ring] at H
    exact H
  have good : gaussianReal x v (A \ B) ≤ ENNReal.ofReal (Real.exp 1)*gaussianReal y v A := by
    refine le_trans ?_ (mul_le_mul_right (measure_mono (Set.sdiff_subset (s := A) (t := B))
      (μ := gaussianReal y v)) _)
    rw [gaussianReal_apply _ hn, gaussianReal_apply _ hn,
      ← lintegral_const_mul _ (measurable_gaussianPDF _ _)]
    apply setLIntegral_mono (measurable_const.mul (measurable_gaussianPDF _ _))
    intro z hz
    have hz' : |z-x| < (v : ℝ)/2 := lt_of_not_ge hz.2
    have hd : (z-y)^2 ≤ (z-x)^2 + 2*(v : ℝ) := by
      have ht := abs_sub_le z x y
      have hs := pow_le_pow_left₀ (abs_nonneg (z-y)) (ht.trans (add_le_add_right hxy _)) 2
      rw [sq_abs] at hs
      nlinarith [sq_abs (z-x)]
    unfold gaussianPDF
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    unfold gaussianPDFReal
    rw [mul_left_comm (Real.exp 1), ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.exp_le_exp]
    field_simp
    linarith
  exact (measure_mono (show A ⊆ (A \ B) ∪ B by grind)).trans
    ((measure_union_le _ _).trans (add_le_add good tail))

end Gaussian

section GaussianCounterexample
open ProbabilityTheory
open scoped NNReal

/-- At input (0,0) the K₂ sum output is the convolution of two independent
initial noise laws. Even at fixed privacy parameters its MSE is unbounded. -/
theorem unboundedPrivateGossip {δ : ℝ} (hd : 0 < δ) (L : ℝ) :
    ∃ v : ℝ≥0, ProbApproxDP (gaussianMech (fun x : ℝ => x) v)
        (fun x y => |x-y| ≤ 1) 1 δ ∧
      L < ∫ z : ℝ, (z/2)^2 ∂(gaussianReal 0 v ∗ gaussianReal 0 v) := by
  let v : ℝ≥0 := ⟨1+4/δ+2*|L|, by positivity⟩
  have hv : (v : ℝ) = 1+4/δ+2*|L| := rfl
  have hp : 0 < 4/δ := by positivity
  have hu : 1 ≤ (v : ℝ) := by linarith [abs_nonneg L]
  have h := largeGaussian hu
  refine ⟨v, ⟨h.1,h.2.1,hd.le,h.2.2.2.mono le_rfl ?_⟩, ?_⟩
  · rw [div_le_iff₀ (by linarith : 0 < (v : ℝ)), mul_comm]
    exact (div_le_iff₀ hd).mp (by linarith [abs_nonneg L] : 4/δ ≤ (v : ℝ))
  · have H := variance_fun_id_gaussianReal (μ := 0) (v := v+v)
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at H
    simp only [sub_zero, NNReal.coe_add] at H
    rw [gaussianReal_conv_gaussianReal, add_zero]
    simp_rw [div_pow, integral_div, H]
    linarith [le_abs_self L]

end GaussianCounterexample

section TwoCollectors

variable {n : ℕ} {a : ℝ}

/-- The clique core has two distinct collectors A and B. Each vertex
(including collectors) samples rᵢ and privately sends xᵢ+rᵢ to A and rᵢ
to B. B sends η_B−∑rᵢ to A. A adds η_A and releases the sum.
This is A's incoming transcript before adding its independent η_A. -/
def collectorA (n : ℕ) (a : ℝ) (ha : 0 < a) (x : Fin n → Bool) :=
  ((Measure.pi (fun i => noisy bit a ha (x i))).prod
    (noisy weight a ha x)).map
      (fun z : (Fin n → ℤ) × ℤ => (z.1,z.2 - ∑ i, z.1 i))

def masks (n : ℕ) (a : ℝ) (ha : 0 < a) :=
  Measure.pi (fun _ : Fin n => (discLapPMF a ha).toMeasure)

theorem collectorLaw (ha : 0 < a) (x : Fin n → Bool) :
    collectorA n a ha x =
      ((masks n a ha).prod (discLapPMF a ha).toMeasure).map
        (fun z => (fun i => bit (x i)+z.1 i, z.2 - ∑ i, z.1 i)) := by
  let f := fun i r => bit (x i) + (r : ℤ)
  have eq : Measure.pi (fun i => noisy bit a ha (x i)) =
      (masks n a ha).map (fun r i => f i (r i)) := by
    have inst (i : Fin n) : IsProbabilityMeasure
        ((discLapPMF a ha).toMeasure.map (f i)) :=
      (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
    unfold masks noisy discLapMech
    simp only [Nat.cast_one, div_one, pmf_map_toMeasure]
    exact (Measure.pi_map_pi (X := fun _ : Fin n => ℤ) (Y := fun _ => ℤ)
      (μ := fun _ => (discLapPMF a ha).toMeasure) (f := f)
      (fun _ => Measurable.of_discrete.aemeasurable)).symm
  unfold collectorA
  rw [eq]
  unfold noisy discLapMech
  simp only [Nat.cast_one, div_one, pmf_map_toMeasure]
  rw [Measure.map_prod_map _ _ Measurable.of_discrete Measurable.of_discrete,
    Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  congr 1
  funext z
  simp [f, weight, sum_add_distrib]

set_option maxHeartbeats 600000 in
theorem collectorAPrivacy (n : ℕ) (ha : 0 < a) :
    ProbPureDP (collectorA n a ha) HammingAdj (a+a) := by
  have H : PureDP (fun x : Fin n → Bool => Measure.pi (fun i => noisy bit a ha (x i)))
      HammingAdj a := by
    refine PureDP.parallel_pi (α := Fin n → Bool) (Adj := HammingAdj)
      (B := fun _ : Fin n => Bool) (β := fun _ => ℤ)
      (AdjB := fun _ _ _ => True) (fun i x => x i) ?_ (fun _ => noisy bit a ha) ha.le ?_
    · intro x y h
      by_cases he : ∀ i, x i = y i
      · exact Or.inl he
      push Not at he
      obtain ⟨i,hi⟩ := he
      refine Or.inr ⟨i,trivial,fun j hj => ?_⟩
      by_contra hn
      unfold HammingAdj HammingDist hammingDist at h
      exact hj (card_le_one.mp h _ (mem_filter.mpr ⟨mem_univ _,hn⟩) _
        (mem_filter.mpr ⟨mem_univ _,hi⟩))
    · intro i
      exact (privateQuery (A := fun _ _ => True) bit ha
        (by intro x y _; cases x <;> cases y <;> norm_num [bit])).2.2
  unfold collectorA
  exact ⟨fun _ => (Measure.isProbabilityMeasure_map_iff
    Measurable.of_discrete.aemeasurable).mpr inferInstance, by positivity,
    (H.prod_comp (weightPrivate ha).2.2).postprocess_map Measurable.of_discrete⟩

/-- B's tape, all masks and public result. Any other non-A party's
view is reconstructible from this enlarged view and its own fixed input. -/
def collectorB (n : ℕ) (a : ℝ) (ha : 0 < a) (x : Fin n → Bool) :=
  ((noisy weight a ha x).prod ((masks n a ha).prod (discLapPMF a ha).toMeasure)).map
    (fun z => (z.2,z.1+z.2.2))

theorem collectorBPrivacy (n : ℕ) (ha : 0 < a) :
    ProbPureDP (collectorB n a ha) HammingAdj (a+a) := by
  have hm : IsProbabilityMeasure (masks n a ha) := by unfold masks; infer_instance
  have H := receiverView (weightPrivate (n := n) ha)
    ((masks n a ha).prod (discLapPMF a ha).toMeasure)
    (f := fun z => (z.2,z.1+z.2.2)) Measurable.of_discrete
  exact ⟨H.1,by positivity,H.2.2.mono (by linarith)⟩

theorem collectorCorrect (x : Fin n → Bool) (r : Fin n → ℤ) (u v : ℤ) :
    (∑ i, (bit (x i)+r i)) + (v - ∑ i, r i) + u = weight x + u + v := by
  rw [sum_add_distrib]
  unfold weight
  ring

lemma varianceBound (ha : 0 < a) : lapVar a ≤ 2/a^2 := by
  have he := Real.self_le_sinh_iff.mpr (show 0 ≤ a/2 by positivity)
  have hs := pow_le_pow_left₀ (by positivity : 0 ≤ a/2) he 2
  have eq : Real.sinh (a/2)^2 = (1-Real.exp (-a))^2/(4*Real.exp (-a)) := by
    rw [Real.sinh_eq, Real.exp_neg, Real.exp_neg, show Real.exp a = Real.exp (a/2)^2 by
      rw [← Real.exp_natCast_mul]; norm_num; ring]
    field_simp
    ring
  rw [eq, le_div_iff₀ (by positivity)] at hs
  have hp := sub_pos.mpr (Real.exp_lt_one_iff.mpr (show -a < 0 by linarith))
  unfold lapVar
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem cliqueCoreRisk (ha : 0 < a) :
    twoRisk a ha ≤ 16/(a+a)^2 := by
  rw [(riskFormula ha).1]
  refine (mul_le_mul_of_nonneg_left (varianceBound ha) (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  field_simp
  nlinarith

end TwoCollectors

section FurtherBounds

theorem groupSumLower {n : ℕ} {ε δ : ℝ} {M : (Fin n → Bool) → Measure ℝ}
    (h : ProbApproxDP M HammingAdj ε δ) (k : ℕ)
    (x y : Fin n → Bool) (hd : HammingDist x y ≤ k) :
    let d := |(weight x : ℝ)-weight y|/2
    (1-(∑ j ∈ range k, Real.exp ((j : ℝ)*ε))*δ)/(1+Real.exp (k*ε)) ≤
      max ((M x).real {z | d ≤ |z-weight x|}) ((M y).real {z | d ≤ |z-weight y|}) := by
  intro d
  let A := {z : ℝ | |z-weight x| < d}
  have hm : MeasurableSet A := measurableSet_lt (by fun_prop) measurable_const
  have H := h.2.2.2.group_privacy_hamming h.2.2.1 k
  have hε := h.2.1
  have hδ := h.2.2.1
  have ht := testingLower ⟨h.1,by positivity,by positivity,H⟩ (x := x) (y := y) hd A hm
  have := h.1 x
  have := h.1 y
  refine ht.trans (max_le_max (measureReal_mono ?_) (measureReal_mono ?_))
  · intro z hz
    change ¬ |z-weight x| < d at hz
    exact le_of_not_gt hz
  · intro z hz
    change |z-weight x| < d at hz
    change d ≤ |z-weight y|
    have hp := abs_sub_le (weight x : ℝ) z (weight y)
    rw [abs_sub_comm (weight x : ℝ) z] at hp
    unfold d at *
    linarith

theorem shiftedCoreRisk {a : ℝ} (ha : 0 < a) (L s : ℝ) (hl : 0 ≤ s) (hu : s ≤ L) :
    (∫ u : ℤ, (∫ v : ℤ, (L/2-s+(u : ℝ)+v)^2 ∂(discLapPMF a ha).toMeasure)
      ∂(discLapPMF a ha).toMeasure) ≤ (L/2)^2 + 16/(a+a)^2 := by
  simp_rw [shiftedSecond ha, shiftedPlus ha]
  have h := cliqueCoreRisk ha
  rw [(riskFormula ha).1] at h
  nlinarith [mul_nonneg hl (sub_nonneg.mpr hu)]

theorem oddPacking (r : ℕ) :
    ν (clique (V := Fin (2*r+1))) r = 1 := by
  exact centralPacking _ (fun _ _ => cliqueJoined _) (by simp)

theorem weightPairPrivate (n : ℕ) :
    ProbPureDP (fun x : (Fin n → Bool) × (Fin n → Bool) =>
      independentView 10 (by norm_num) (weight x.1,weight x.2))
      (fun x y => (x.1 = y.1 ∧ HammingAdj x.2 y.2) ∨ (x.2 = y.2 ∧ HammingAdj x.1 y.1)) 10 := by
  have hs := weightSensitivity (n := n)
  have H := independentPrivacy (ε := 10) (by norm_num)
  refine ⟨fun _ => H.1 _, H.2.1, ?_⟩
  intro x y h
  apply H.2.2
  rcases h with ⟨e,he⟩ | ⟨e,he⟩
  · exact Or.inl ⟨congrArg weight e,hs _ _ he⟩
  · exact Or.inr ⟨congrArg weight e,hs _ _ he⟩

/-- Applies to (c,b) = (4,2) for binary IP and majority or (2,4) for Q.
The target is the affine combination identified by universalEmbedding. -/
theorem embeddingConfidence {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (z : Ω → ℝ) (u v : Ω → ℤ)
    (hu : Measurable u) (hv : Measurable v)
    (lu : μ.map u = (discLapPMF 10 (by norm_num)).toMeasure)
    (lv : μ.map v = (discLapPMF 10 (by norm_num)).toMeasure)
    (c b F p q n α : ℝ) (hc : 0 ≤ c) :
    μ.real {i | c*α < |(c*z i-b*(p+u i)-b*(q+v i)+n) - (c*F-b*p-b*q+n)|} ≤
      μ.real {i | α < |z i-F|} + 1/2000 := by
  let S := {k : ℤ | 0 < |k|}
  have ht (w : Ω → ℤ) (hw : Measurable w)
      (lw : μ.map w = (discLapPMF 10 (by norm_num)).toMeasure) :
      μ.real (w ⁻¹' S) ≤ 1/4000 := by
    rw [Measure.real_def, ← Measure.map_apply hw (Set.to_countable S).measurableSet, lw]
    exact (ENNReal.toReal_mono (by finiteness) weightTail).trans (by norm_num)
  let A := {i | α < |z i-F|}
  refine le_trans (measureReal_mono (s₂ := A ∪ (u ⁻¹' S ∪ v ⁻¹' S)) ?_) ?_
  · intro i hi
    by_contra hn
    simp [A,S] at hn
    have H := mul_le_mul_of_nonneg_left hn.1 hc
    rw [← abs_of_nonneg hc, ← abs_mul, abs_of_nonneg hc] at H
    simp only [Set.mem_ofPred_eq, hn.2.1, hn.2.2, Int.cast_zero, add_zero] at hi
    rw [show c*z i-b*p-b*q+n-(c*F-b*p-b*q+n) = c*(z i-F) by ring] at hi
    exact hi.not_ge H
  · refine (measureReal_union_le _ _).trans (add_le_add le_rfl ?_)
    exact (measureReal_union_le _ _).trans ((add_le_add (ht u hu lu) (ht v hv lv)).trans
      (by norm_num))

end FurtherBounds

section SpecAuditWitnesses


/-- At ε = 1/L the clique-only protocol has MSE at most 65L²/4,
strictly below the unwrapped L-unit discrete Laplace variance for L ≥ 25.
This comparison does not require an asymptotic convention for the gap. -/
theorem smallBudgetSeparation {N L : ℕ} (f : Fin L ↪ Fin N) (hl : 25 ≤ L)
    (s : ℝ) (hs : 0 ≤ s) (hu : s ≤ L) :
    let ε := 1/(L : ℝ)
    ∃ ha : 0 < ε/2,
      ProbPureDP (collectorA N (ε/2) ha) HammingAdj ε ∧
      ProbPureDP (collectorB N (ε/2) ha) HammingAdj ε ∧
      (∫ u : ℤ, (∫ v : ℤ, ((L : ℝ)/2-s+(u : ℝ)+v)^2 ∂(discLapPMF (ε/2) ha).toMeasure)
        ∂(discLapPMF (ε/2) ha).toMeasure) < (ν (pendant f) 1 : ℝ)*lapVar ε := by
  intro ε
  have hc : (25 : ℝ) ≤ L := by exact_mod_cast hl
  have hp : 0 < (L : ℝ) := by linarith
  have he : 0 < ε := by unfold ε; positivity
  have he1 : ε ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  have ha : 0 < ε/2 := by positivity
  have A := collectorAPrivacy N ha
  have B := collectorBPrivacy N ha
  have H := shiftedCoreRisk ha L s hs hu
  rw [add_halves] at A B H
  refine ⟨ha,A,B,H.trans_lt ?_⟩
  rw [exactPendant f (by omega)]
  have heq : (L : ℝ)^2 = 1/ε^2 := by unfold ε; field_simp
  have hr : 1/3 < Real.exp (-ε) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (Real.exp_pos _) ((Real.exp_le_exp.mpr he1).trans_lt
      Real.exp_one_lt_three)
  have hq : 0 < 1-Real.exp (-ε) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hd : (1-Real.exp (-ε))^2 ≤ ε^2 :=
    pow_le_pow_left₀ hq.le (by linarith [Real.add_one_le_exp (-ε)]) 2
  have hv : (2/3)*(L : ℝ)^2 ≤ lapVar ε := by
    rw [lapVar, heq, ← mul_div_assoc, mul_one]
    exact div_le_div₀ (by positivity) (by linarith : 2/3 ≤ 2*Real.exp (-ε))
      (by positivity) hd
  have hh : 16/ε^2 = 16*(L : ℝ)^2 := by rw [heq]; ring
  rw [hh]
  nlinarith [mul_le_mul_of_nonneg_left hv hp.le, mul_nonneg (sub_nonneg.mpr hc)
    (sq_nonneg (L : ℝ))]

theorem strictGraphWitness :
    ν (clique (V := Fin 7)) 1 = 1 ∧
    ν (pendant (Fin.castLEEmb (show 3 ≤ 4 by decide))) 1 = 3 ∧
    ν (clique (V := Fin 7)) 6 = 7 := by
  refine ⟨centralPacking _ (fun _ _ => cliqueJoined _) (by simp),
    exactPendant _ (by decide), ?_⟩
  let G := clique (V := Fin 7)
  have hc : cover G 6 (fun _ => 1) := by
    refine ⟨fun _ => zero_le_one, ?_⟩
    intro A ha
    obtain ⟨i,hi⟩ := ha.1
    exact single_le_sum (f := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) hi
  apply le_antisymm
  · have H := packingCover G hc
    rw [sum_const, nsmul_eq_mul, mul_one, card_univ, Fintype.card_fin] at H
    exact Nat.cast_le.mp H
  · let g := fun i : Fin 7 => ({i} : Finset (Fin 7))
    have hg : Function.Injective g := by intro i j; simp [g]
    have hp : packing G 6 (univ.image g) := by
      constructor
      · intro A ha
        obtain ⟨j,_,rfl⟩ := mem_image.mp ha
        exact (cliqueCut (singleton_nonempty j) 6).mpr (by simp)
      · intro A ha B hb
        obtain ⟨i,_,rfl⟩ := mem_image.mp ha
        obtain ⟨j,_,rfl⟩ := mem_image.mp hb
        simp [g, Function.onFun]
    have H := packing_le _ hp
    rw [card_image_of_injective _ hg, card_univ, Fintype.card_fin] at H
    exact H

end SpecAuditWitnesses

section Channels
variable {V R P M : Type} [Fintype V] [DecidableEq V] [Fintype R] [Fintype P]
  {G : V → V → Bool}

/-- Finite private and public coins. A row is addressed by recipient.
Only mutual edges carry messages, so a symmetric adjacency matrix is used as is. -/
structure Channel (G : V → V → Bool) (R P M : Type) [Fintype R] [Fintype P] where
  root : V
  rounds : ℕ
  pub : P → ℝ
  tape : V → R → ℝ
  pub_nn : ∀ c, 0 ≤ pub c
  tape_nn : ∀ v r, 0 ≤ tape v r
  pub_one : ∑ c, pub c = 1
  tape_one : ∀ v, ∑ r, tape v r = 1
  send : P → V → Bool → R → List (V → Option M) → V → M
  read : P → Bool → R → List (V → Option M) → ℝ

abbrev Coins (V R P : Type) := P × (V → R)

namespace Channel
variable (A : Channel G R P M)

def mass (r : Coins V R P) := A.pub r.1 * ∏ v, A.tape v (r.2 v)

omit [DecidableEq V] in
lemma mass_nn (r : Coins V R P) : 0 ≤ A.mass r :=
  mul_nonneg (A.pub_nn _) (prod_nonneg fun _ _ => A.tape_nn _ _)

lemma mass_one : ∑ r, A.mass r = 1 := by
  simp only [mass, Fintype.sum_prod_type, ← mul_sum, ← Fintype.prod_sum, A.tape_one,
    prod_const_one, mul_one, A.pub_one]

variable (G) in
def inbox (v : V) (m : V → V → M) (u : V) :=
  if G u v && G v u then some (m u v) else none

def hist (x : V → Bool) (r : Coins V R P) :=
  execute (inbox G) (A.send r.1) x r.2 A.rounds

def output (x : V → Bool) (r : Coins V R P) :=
  A.read r.1 (x A.root) (r.2 A.root) ((A.hist x r).map (inbox G A.root))

def risk (x : V → Bool) :=
  ∑ r, A.mass r * |A.output x r - ∑ v, (bit (x v) : ℝ)|

/-- Equality of coalition views. The local state and inbox determine all
outgoing messages and the final answer at a corrupted output vertex. -/
def same (S : Finset V) (x : V → Bool) (r : Coins V R P)
    (y : V → Bool) (s : Coins V R P) :=
  r.1 = s.1 ∧ ∀ v ∈ S, x v = y v ∧ r.2 v = s.2 v ∧
    (A.hist x r).map (inbox G v) = (A.hist y s).map (inbox G v)

end Channel

open scoped Classical in
def histogram {Ω Y : Type} [Fintype Ω] (w : Ω → ℝ) (f : Ω → Y) (y : Y) :=
  ∑ r with f r = y, w r

/-- Finite hockey-stick formulation of approximate DP. Every finite statistic
constant on view fibers is allowed, including an encoding of the entire view. -/
def PairwiseChannelDP (A : Channel G R P M) (k : ℕ) (ε δ : ℝ) :=
  0 ≤ ε ∧ 0 ≤ δ ∧ ∀ S : Finset V, S.card ≤ k →
    ∀ (Y : Type) [Fintype Y] (f : (V → Bool) → Coins V R P → Y),
    (∀ x r y s, A.same S x r y s → f x r = f y s) →
    ∀ u ∉ S, ∀ x y, (∀ v, v ≠ u → x v = y v) →
      excess (histogram A.mass (f x)) (histogram A.mass (f y)) (Real.exp ε) ≤ δ

namespace Channel
variable (A : Channel G R P M)

omit [Fintype V] [DecidableEq V] in
lemma inbox_eq {v : V} {x y : V → Bool} {r s : Coins V R P}
    (hc : r.1 = s.1) (hx : x v = y v) (hr : r.2 v = s.2 v)
    (hi : (A.hist x r).map (inbox G v) = (A.hist y s).map (inbox G v)) :
    (A.hist x r).map (fun m => m v) = (A.hist y s).map (fun m => m v) := by
  unfold hist at *
  revert hi
  induction A.rounds with
  | zero => intro; rfl
  | succ n ih =>
    intro hi
    simp only [execute, List.map_cons, List.cons.injEq] at hi ⊢
    exact ⟨by rw [hi.2, hc, hx, hr], ih hi.2⟩

/-- Record the public coin and the incident incoming and outgoing rows of
the boundary restricted to crossing edges. -/
def cut (C : Finset V) (x : V → Bool) (r : Coins V R P) :=
  (r.1, fun u v : V => if (u ∈ C ↔ v ∈ C) then [] else
    (A.hist x r).map (fun m => inbox G v m u))


lemma cut_same {C : Finset V} {x y : V → Bool} {r s : Coins V R P}
    (h : A.same (boundary G C) x r y s) : A.cut C x r = A.cut C y s := by
  refine Prod.ext h.1 ?_
  funext u v
  simp only [cut]
  split_ifs with hc
  · rfl
  by_cases e : (G u v && G v u) = true
  · obtain ⟨e₁,e₂⟩ := Bool.and_eq_true _ _ |>.mp e
    by_cases hu : u ∈ C
    · have hv : v ∉ C := fun hv => hc (by simp [hu,hv])
      have hi := (h.2 v (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hv⟩,u,hu,e₁⟩)).2.2
      simpa [Function.comp_def] using congrArg (List.map (fun b => b u)) hi
    · have hv : v ∈ C := by by_contra hn; exact hc (by simp [hn,hu])
      obtain ⟨hx,hr,hi⟩ := h.2 u (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hu⟩,v,hv,e₂⟩)
      simpa [Function.comp_def, inbox, e₁, e₂] using
        congrArg (List.map (fun b => some (b v))) (A.inbox_eq h.1 hx hr hi)
  · have len (z : V → Bool) (t : Coins V R P) (n : ℕ) :
        (execute (inbox G) (A.send t.1) z t.2 n).length = n := by
      induction n <;> simp_all [execute]
    simp [inbox, e, List.map_const', hist, len]

omit [Fintype V] in
lemma splice {C : Finset V} {x y : V → Bool} {r s : Coins V R P}
    (he : A.cut C x r = A.cut C y s) :
    ∀ v, (A.hist (C.piecewise x y) (r.1, C.piecewise r.2 s.2)).map (inbox G v) =
      if v ∈ C then (A.hist x r).map (inbox G v) else (A.hist y s).map (inbox G v) := by
  obtain ⟨hc, h⟩ := Prod.mk.inj he
  unfold hist at *
  revert h
  induction A.rounds with
  | zero => intro h v; simp [execute]
  | succ n ih =>
    intro h v
    have cross (u v : V) (hu : ¬ (u ∈ C ↔ v ∈ C)) := by
      have hh := congrFun (congrFun h u) v
      simp only [ite_eq_right hu, execute, List.map_cons, List.cons.injEq] at hh
      exact hh
    have H := ih (by funext u v; split_ifs with hu; · rfl
                     exact (cross u v hu).2)
    simp only [execute, List.map_cons, H]
    split_ifs with hv <;> congr 1 <;> funext u
    · by_cases hu : u ∈ C
      · simp [inbox, piecewise, hu]
      · have hh := (cross u v (by simp [hu,hv])).1.symm
        simp only [inbox, piecewise, ite_eq_right hu] at hh ⊢
        rw [hc] at hh ⊢
        exact hh
    · by_cases hu : u ∈ C
      · simpa [inbox, piecewise, hu, H] using (cross u v (by simp [hu,hv])).1
      · simp [inbox, piecewise, hu, hc]

end Channel
end Channels

namespace CutExperiment
open scoped Classical
variable {Ω Y : Type} [Fintype Ω]

def avg (w f : Ω → ℝ) := ∑ x, w x * f x

lemma mono {w f g : Ω → ℝ} (hw : ∀ x, 0 ≤ w x) (h : ∀ x, f x ≤ g x) :
    avg w f ≤ avg w g := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)

lemma push [Fintype Y] (w : Ω → ℝ) (f : Ω → Y) (g : Y → ℝ) :
    avg w (fun x => g (f x)) = avg (histogram w f) g := by
  unfold avg histogram
  rw [← sum_fiberwise univ f (fun x => w x * g (f x))]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

/-- Cross multiplication on a cut fiber, using the involution exchanging
the two interiors. Zero mass fibers contribute zero. -/
lemma project (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (f : Ω → Y)
    (swap : Ω → Ω → Ω)
    (inv : ∀ x y, swap (swap x y) (swap y x) = x)
    (mass : ∀ x y, w (swap x y) * w (swap y x) = w x * w y)
    (keep : ∀ x y, f x = f y → f (swap x y) = f x)
    (s g : Ω → ℝ) (inside : ∀ x y, s (swap x y) = s x)
    (outside : ∀ x y, f x = f y → g (swap x y) = g y) :
    avg w (fun x => s x * g x) =
      avg w (fun x => (histogram (fun z => w z * s z) f (f x) / histogram w f (f x)) * g x) := by
  let e : Ω × Ω ≃ Ω × Ω :=
    ⟨fun z => (swap z.1 z.2, swap z.2 z.1), fun z => (swap z.1 z.2, swap z.2 z.1),
      fun z => Prod.ext (inv _ _) (inv _ _), fun z => Prod.ext (inv _ _) (inv _ _)⟩
  let B := univ.image f
  let F : Ω → B := fun x => ⟨f x,mem_image_of_mem f (mem_univ x)⟩
  unfold avg
  rw [← sum_fiberwise univ F, ← sum_fiberwise univ F
    (fun x => w x * (histogram (fun z => w z * s z) f (f x) / histogram w f (f x) * g x))]
  refine sum_congr rfl fun b _ => ?_
  let t := univ.filter fun x => f x = b.val
  have ht : univ.filter (fun x => F x = b) = t := by ext; simp [F,t,Subtype.ext_iff]
  rw [ht]
  have hmem {x} (hx : x ∈ t) := (mem_filter.mp hx).2
  have key : (∑ x ∈ t, w x * (s x * g x)) * (∑ y ∈ t, w y) =
      (∑ x ∈ t, w x * s x) * (∑ y ∈ t, w y * g y) := by
    simp only [sum_mul_sum, ← sum_product']
    refine sum_nbij' e e ?_ ?_ (fun z _ => e.left_inv z) (fun z _ => e.right_inv z) ?_
    · intro z hz
      obtain ⟨a,d⟩ := mem_product.mp hz
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,(keep _ _ ((hmem a).trans
        (hmem d).symm)).trans (hmem a)⟩,mem_filter.mpr ⟨mem_univ _,(keep _ _
        ((hmem d).trans (hmem a).symm)).trans (hmem d)⟩⟩
    · intro z hz
      obtain ⟨a,d⟩ := mem_product.mp hz
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,(keep _ _ ((hmem a).trans
        (hmem d).symm)).trans (hmem a)⟩,mem_filter.mpr ⟨mem_univ _,(keep _ _
        ((hmem d).trans (hmem a).symm)).trans (hmem d)⟩⟩
    · intro z hz
      obtain ⟨a,d⟩ := mem_product.mp hz
      dsimp [e]
      rw [inside, outside _ _ ((hmem d).trans (hmem a).symm)]
      linear_combination -s z.1 * g z.1 * mass z.1 z.2
  by_cases hz : (∑ y ∈ t, w y) = 0
  · have zero := (sum_eq_zero_iff_of_nonneg (s := t) (fun x _ => hw x)).mp hz
    exact sum_congr rfl fun x hx => by rw [zero x hx, zero_mul, zero_mul]
  calc
    _ = ((∑ x ∈ t, w x * s x) / ∑ y ∈ t, w y) * ∑ y ∈ t, w y * g y := by
      rw [div_mul_eq_mul_div, eq_div_iff hz]; exact key
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun x hx => ?_
      rw [hmem hx, mul_left_comm]
      rfl

variable {I : Type} [Fintype I] [DecidableEq I]

def coin (p : ℝ) (b : Bool) := if b then p else 1-p
def prior (p : ℝ) (x : I → Bool) := ∏ i, coin p (x i)
def sc (p : ℝ) (b : Bool) := (if b then 1 else -1) / coin p b

lemma prior_one (p : ℝ) : ∑ x : I → Bool, prior p x = 1 := by
  unfold prior
  rw [← Fintype.prod_sum (fun (_ : I) b => coin p b)]
  simp [coin]

omit [DecidableEq I] in
lemma prior_nn {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (x : I → Bool) : 0 ≤ prior p x :=
  prod_nonneg fun i _ => by unfold coin; split <;> linarith

lemma replaceBit (p : ℝ) (i : I) (g : (I → Bool) → ℝ) :
    avg (prior p) g = avg (prior p) (fun x =>
      p * g (Function.update x i true) + (1-p) * g (Function.update x i false)) := by
  let flip := fun x : I → Bool => Function.update x i (!(x i))
  have inv : Function.Involutive flip := by intro x; simp [flip]
  let d := fun x => prior p x * (g x -
    (p * g (Function.update x i true) + (1-p) * g (Function.update x i false)))
  have cancel (x) : d (flip x) = -d x := by
    have mass (b : Bool) : prior p (Function.update x i b) =
        coin p b * ∏ j ∈ univ.erase i, coin p (x j) := by
      unfold prior
      rw [← mul_prod_erase _ _ (mem_univ i), Function.update_self]
      congr 1
      exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
    unfold d flip
    rw [mass, Function.update_idem, Function.update_idem]
    unfold prior
    rw [← mul_prod_erase _ _ (mem_univ i)]
    cases h : x i
    · simp only [Bool.not_false, coin, Bool.false_eq_true, ↓reduceIte,
        show Function.update x i false = x by rw [← h, Function.update_eq_self]]
      ring
    · simp only [Bool.not_true, coin, Bool.false_eq_true, ↓reduceIte,
        show Function.update x i true = x by rw [← h, Function.update_eq_self]]
      ring
  have eq := Fintype.sum_equiv (inv.toPerm) d (fun x => -d x) (by intro x; simp [cancel])
  rw [sum_neg_distrib] at eq
  unfold d at eq
  simp only [mul_sub, sum_sub_distrib] at eq
  unfold avg
  linarith


def theta (ε δ : ℝ) := slope (Real.exp ε)^2 + (1-slope (Real.exp ε)^2)*δ

lemma variational [Fintype Y] (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (a b : Ω → Y) (g : Y → ℝ) {p t : ℝ} (hp : 1/2 ≤ p) (hu : p ≤ 11/20)
    (hl : leCam (histogram w a) (histogram w b) ≤ t) :
    p * avg w (fun x => 2 * sc p true * g (a x) - g (a x)^2) +
    (1-p) * avg w (fun x => 2 * sc p false * g (b x) - g (b x)^2) ≤ 5*t := by
  have point (u v z : ℝ) (hu' : 0 ≤ u) (hv : 0 ≤ v) :
      p * (u * (2 * sc p true * z - z^2)) +
      (1-p) * (v * (2 * sc p false * z - z^2)) ≤ 5/2 * lcTerm u v := by
    have ep : p * sc p true = 1 := by simp [sc,coin, show p ≠ 0 by linarith]
    have en : (1-p) * sc p false = -1 := by
      simp [sc,coin]; field_simp [show 1-p ≠ 0 by linarith]
    have H : 2*(u-v)*z - 2/5*(u+v)*z^2 ≤ 5/2 * lcTerm u v := by
      rcases (add_nonneg hu' hv).eq_or_lt with h|h
      · simp [show u = 0 by linarith, show v = 0 by linarith, lcTerm]
      unfold lcTerm
      rw [← mul_div_assoc, le_div_iff₀ h]
      nlinarith only [sq_nonneg (5*(u-v)-2*(u+v)*z)]
    have h₁ : 2/5 ≤ p := by linarith
    have h₂ : 2/5 ≤ 1-p := by linarith
    linear_combination H + 2*u*z*ep + 2*v*z*en +
      u*z^2*h₁ + v*z^2*h₂
  rw [push w a (fun z => 2 * sc p true * g z - g z^2),
    push w b (fun z => 2 * sc p false * g z - g z^2)]
  unfold avg
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine (sum_le_sum (fun y _ => point (histogram w a y) (histogram w b y) (g y) (sum_nonneg fun x _ => hw x)
    (sum_nonneg fun x _ => hw x))).trans ?_
  rw [← mul_sum]
  unfold leCam at hl
  linarith

variable {V R P M : Type} [Fintype V] [DecidableEq V] [Fintype R] [Fintype P]
  {G : V → V → Bool} (A : Channel G R P M)

structure Blocks (G : V → V → Bool) (root : V) (k : ℕ) (I : Type) where
  set : I → Finset V
  rep : I → V
  mem : ∀ i, rep i ∈ set i
  away : ∀ i, root ∉ set i
  sep : ∀ i j, i ≠ j → Disjoint (set i) (set j)
  small : ∀ i, (boundary G (set i)).card ≤ k

variable {k : ℕ} (D : Blocks G A.root k I)

def input (x : I → Bool) (v : V) : Bool := decide (∃ i, D.rep i = v ∧ x i = true)

omit [Fintype I] in
lemma inj : Function.Injective D.rep := by
  intro i j h
  by_contra hn
  exact disjoint_left.mp (D.sep i j hn) (D.mem i) (h.symm ▸ D.mem j)

lemma total (x : I → Bool) :
    ∑ v, (bit (input A D x v) : ℝ) = ∑ i, (bit (x i) : ℝ) := by
  trans ∑ v ∈ univ.image D.rep, (bit (input A D x v) : ℝ)
  · symm
    apply sum_subset (subset_univ _)
    intro v _ hv
    have hn : ¬ ∃ i, D.rep i = v ∧ x i = true := fun ⟨i,h,_⟩ =>
      hv (mem_image.mpr ⟨i,mem_univ _,h⟩)
    simp [input,hn,bit]
  rw [sum_image (inj A D).injOn]
  exact sum_congr rfl fun i _ => by simp [input,(inj A D).eq_iff]

abbrev Run (I V R P : Type) := (I → Bool) × Coins V R P

def law (p : ℝ) (z : Run I V R P) := prior p z.1 * A.mass z.2
def answer (z : Run I V R P) := A.output (input A D z.1) z.2
def key (i : I) (z : Run I V R P) := A.cut (D.set i) (input A D z.1) z.2
def mix (i : I) (z t : Run I V R P) : Run I V R P :=
  (Function.update t.1 i (z.1 i), z.2.1, (D.set i).piecewise z.2.2 t.2.2)

lemma spliceInput (i : I) (x y : I → Bool) :
    input A D (Function.update y i (x i)) =
      (D.set i).piecewise (input A D x) (input A D y) := by
  funext v
  by_cases hv : v ∈ D.set i
  · have hh (j) (h : D.rep j = v) : j = i := by
      by_contra hn
      exact disjoint_left.mp (D.sep j i hn) (D.mem j) (h.symm ▸ hv)
    simp only [piecewise,hv,↓reduceIte,input]
    congr 1
    apply propext
    constructor <;> rintro ⟨j,h,e⟩ <;> refine ⟨j,h,?_⟩ <;> simpa [hh j h] using e
  · have hh (j) (h : D.rep j = v) : j ≠ i := by rintro rfl; exact hv (h ▸ D.mem _)
    simp only [piecewise,hv,↓reduceIte,input]
    congr 1
    apply propext
    constructor <;> rintro ⟨j,h,e⟩ <;> refine ⟨j,h,?_⟩ <;>
      simpa [Function.update_of_ne (hh j h)] using e


lemma stable (i : I) (z t : Run I V R P) (h : key A D i z = key A D i t) :
    answer A D (mix A D i z t) = answer A D t ∧
    ∀ j, key A D j (mix A D i z t) = key A D j t := by
  have hc : z.2.1 = t.2.1 := (Prod.mk.inj h).1
  let l := mix A D i z t
  have hi (v) : (A.hist (input A D l.1) l.2).map (Channel.inbox G v) =
      if v ∈ D.set i then (A.hist (input A D z.1) z.2).map (Channel.inbox G v)
      else (A.hist (input A D t.1) t.2).map (Channel.inbox G v) := by
    unfold l mix
    dsimp only
    rw [spliceInput]
    exact A.splice h v
  constructor
  · change answer A D l = _
    unfold answer Channel.output
    rw [hi]
    simp [l,mix,spliceInput,D.away,piecewise,hc]
  intro j
  refine Prod.ext hc ?_
  funext u v
  change (if _ then _ else (A.hist (input A D l.1) l.2).map _) = _
  simp only [key,Channel.cut]
  split_ifs with he
  · rfl
  by_cases hv : v ∈ D.set i
  · have hu : u ∉ D.set i := by
      intro hu
      by_cases e : j = i
      · subst j; exact he (by simp [hu,hv])
      exact he (iff_of_false (disjoint_left.mp (D.sep i j (Ne.symm e)) hu)
        (disjoint_left.mp (D.sep i j (Ne.symm e)) hv))
    have hr := A.inbox_eq (x := input A D l.1) (y := input A D t.1) (r := l.2)
      (s := t.2) (v := u) hc (by simp [l,mix,spliceInput,piecewise,hu])
      (by simp [l,mix,piecewise,hu]) (by rw [hi,ite_eq_right hu])
    simpa [Function.comp_def, Channel.inbox] using
      congrArg (List.map (fun b => if G u v && G v u then some (b v) else none)) hr
  · simpa [Function.comp_def,hv] using congrArg (List.map (fun b => b u)) (hi v)

def score (p : ℝ) (i : I) (z : Run I V R P) :=
  histogram (fun t => law A p t * sc p (t.1 i)) (key A D i) (key A D i z) /
    histogram (law A p) (key A D i) (key A D i z)

lemma swapProd {J T : Type} [Fintype J] (f : J → T → ℝ) (a b c d : J → T)
    (h : ∀ j, (a j = c j ∧ b j = d j) ∨ (a j = d j ∧ b j = c j)) :
    (∏ j, f j (a j)) * (∏ j, f j (b j)) = (∏ j, f j (c j)) * (∏ j, f j (d j)) := by
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  exact prod_congr rfl fun j _ => by
    rcases h j with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rw [h₁,h₂]
    ring

lemma projection {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (i : I)
    (g : Run I V R P → ℝ)
    (hg : ∀ z t, key A D i z = key A D i t → g (mix A D i z t) = g t) :
    avg (law A p) (fun z => sc p (z.1 i) * g z) =
    avg (law A p) (fun z => score A D p i z * g z) := by
  unfold score
  refine project (law A p) (fun z => mul_nonneg (prior_nn hp hu z.1) (A.mass_nn _))
    (key A D i) (mix A D i) ?_ ?_ (fun z t h => ((stable A D i z t h).2 i).trans h.symm)
    (fun z => sc p (z.1 i)) g (by intro z t; simp [mix]) hg
  · intro z t
    simp [mix,Prod.ext_iff,funext_iff,piecewise]
  · intro z t
    have hb := swapProd (fun (_ : I) => coin p) (mix A D i z t).1 (mix A D i t z).1
      z.1 t.1 (by intro j; by_cases h : j = i <;> simp [mix,h])
    have hr := swapProd A.tape (mix A D i z t).2.2 (mix A D i t z).2.2
      z.2.2 t.2.2 (by intro j; by_cases h : j ∈ D.set i <;> simp [mix,piecewise,h])
    unfold law prior Channel.mass
    dsimp only [mix] at *
    rw [mul_mul_mul_comm, hb, mul_mul_mul_comm (A.pub _), hr]
    ring


lemma avg_sub (w f g : Ω → ℝ) :
    avg w (fun z => f z - g z) = avg w f - avg w g := by simp [avg,mul_sub,sum_sub_distrib]

lemma avg_add (w f g : Ω → ℝ) :
    avg w (fun z => f z + g z) = avg w f + avg w g := by simp [avg,mul_add,sum_add_distrib]

lemma avg_mul (w : Ω → ℝ) (c : ℝ) (f : Ω → ℝ) :
    avg w (fun z => c * f z) = c * avg w f := by simp [avg,mul_sum,mul_left_comm]

omit [DecidableEq I] in
lemma avg_sum (w : Ω → ℝ) (f : I → Ω → ℝ) :
    avg w (fun z => ∑ i, f i z) = ∑ i, avg w (f i) := by
  simp only [avg,mul_sum]; rw [sum_comm]

lemma avg_const {w : Ω → ℝ} (h : ∑ x, w x = 1) (c : ℝ) :
    avg w (fun _ => c) = c := by rw [avg, ← sum_mul,h,one_mul]

lemma splitLaw (p : ℝ) (g : Run I V R P → ℝ) :
    avg (law A p) g = avg (prior p) (fun x => avg A.mass (fun r => g (x,r))) := by
  simp only [avg, law, Fintype.sum_prod_type, mul_sum, mul_assoc]


def keyFn (p : ℝ) (i : I) (y : P × (V → V → List (Option M))) :=
  histogram (fun t => law A p t * sc p (t.1 i)) (key A D i) y /
    histogram (law A p) (key A D i) y

lemma scoreBound {ε δ p : ℝ} (hd : PairwiseChannelDP A k ε δ)
    (hp : 1/2 ≤ p) (hu : p ≤ 11/20) (i : I) :
    avg (law A p) (fun z => (score A D p i z)^2) ≤ 5 * theta ε δ := by
  have hn : 0 ≤ p := by linarith
  have ht : p ≤ 1 := by linarith
  have eq := projection A D hn ht i (score A D p i) (by
    intro z t h
    unfold score
    rw [(stable A D i z t h).2 i])
  let g (z : Run I V R P) := 2 * sc p (z.1 i) * score A D p i z - (score A D p i z)^2
  have eg : avg (law A p) g = avg (law A p) (fun z => (score A D p i z)^2) := by
    unfold g
    simp only [mul_assoc,avg_sub,avg_mul,eq,sq]
    ring
  rw [← eg,splitLaw,replaceBit p i,← avg_const (prior_one (I := I) p) (5 * theta ε δ)]
  apply mono (prior_nn hn ht)
  intro x
  let L := univ.image (fun z : (V → Bool) × Coins V R P => A.cut (D.set i) z.1 z.2)
  let f (y : V → Bool) (r : Coins V R P) : L :=
    ⟨A.cut (D.set i) y r, mem_image_of_mem _ (mem_univ (y,r))⟩
  let a (b : Bool) := input A D (Function.update x i b)
  have ex (b c : Bool) :
      excess (histogram A.mass (f (a b))) (histogram A.mass (f (a c))) (Real.exp ε) ≤ δ := by
    refine hd.2.2 _ (D.small i) L f (fun y r z s h => Subtype.ext (A.cut_same h))
      (D.rep i) (fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 (D.mem i)) _ _ ?_
    intro v hv
    have hh (j) (h : D.rep j = v) : j ≠ i := by rintro rfl; exact hv h.symm
    unfold a input
    congr 1
    apply propext
    constructor <;> rintro ⟨j,h,e⟩ <;> refine ⟨j,h,?_⟩ <;>
      simpa [Function.update_of_ne (hh j h)] using e
  have norm (b : Bool) : ∑ y, histogram A.mass (f (a b)) y = 1 :=
    (sum_fiberwise univ _ A.mass).trans A.mass_one
  have hl := sharpLeCam (Real.one_le_exp hd.1)
    (fun y => show 0 ≤ histogram A.mass (f (a true)) y from
      sum_nonneg fun r _ => A.mass_nn r)
    (fun y => show 0 ≤ histogram A.mass (f (a false)) y from
      sum_nonneg fun r _ => A.mass_nn r)
    (norm _) (norm _) (ex _ _) (ex _ _)
  dsimp only [g]
  simp only [Function.update_self]
  exact variational A.mass A.mass_nn (f (a true)) (f (a false))
    (fun y => keyFn A D p i y.val) hp hu hl


omit [DecidableEq I] in
lemma avg_sq (w : Ω → ℝ) (f : I → Ω → ℝ)
    (h : ∀ i j, i ≠ j → avg w (fun z => f i z * f j z) = 0) :
    avg w (fun z => (∑ i, f i z)^2) = ∑ i, avg w (fun z => f i z ^ 2) := by
  simp only [sq,sum_mul_sum,avg_sum]
  exact sum_congr rfl fun i _ => sum_eq_single i (fun j _ hn => h i j (Ne.symm hn))
    (by simp)

lemma centered {p : ℝ} (hp : 0 < p) (hu : p < 1) (i : I) (g : Run I V R P → ℝ)
    (hg : ∀ x r b, g (Function.update x i b,r) = g (x,r)) :
    avg (law A p) (fun z => sc p (z.1 i) * g z) = 0 := by
  rw [splitLaw,replaceBit p i]
  apply sum_eq_zero
  intro x _
  simp only [Function.update_self,hg,avg_mul]
  have ep : p * sc p true = 1 := by simp [sc,coin,hp.ne']
  have en : (1-p) * sc p false = -1 := by
    simp [sc,coin]; field_simp [show 1-p ≠ 0 by linarith]
  rw [← mul_assoc, ← mul_assoc (1-p), ep,en]
  ring

lemma info {ε δ p : ℝ} (hd : PairwiseChannelDP A k ε δ)
    (hp : 1/2 ≤ p) (hu : p ≤ 11/20) :
    avg (law A p) (fun z => (∑ i, score A D p i z)^2) ≤
      (Fintype.card I : ℝ) * (5 * theta ε δ) := by
  rw [avg_sq _ (score A D p)]
  · simpa using sum_le_sum (s := univ) (fun i _ => scoreBound A D hd hp hu i)
  intro i j hij
  have hn : 0 < p := by linarith
  have ht : p < 1 := by linarith
  rw [← projection A D hn.le ht.le i (score A D p j) (by
    intro z t h; unfold score; rw [(stable A D i z t h).2 j])]
  simp_rw [mul_comm (sc p _)]
  rw [← projection A D hn.le ht.le j (fun z => sc p (z.1 i)) (by
    intro z t _; simp [mix,Function.update_of_ne hij])]
  exact centered A hn ht j _ (by intro x r b; simp [Function.update_of_ne hij])


def count (x : I → Bool) : ℝ := ∑ i, (bit (x i) : ℝ)

lemma variance (p c : ℝ) :
    avg (prior p) (fun x : I → Bool => (count x - c)^2) ≤
      (Fintype.card I : ℝ)/4 + (p*Fintype.card I-c)^2 := by
  let f (i : I) (x : I → Bool) := (bit (x i) : ℝ) - p
  have off (i j : I) (h : i ≠ j) : avg (prior p) (fun x => f i x * f j x) = 0 := by
    rw [replaceBit p i]
    apply sum_eq_zero
    intro x _
    simp [f, Function.update_of_ne (Ne.symm h),bit]
    right; ring
  have diag (i : I) : avg (prior p) (fun x => (f i x)^2) = p*(1-p) := by
    rw [replaceBit p i]
    simp only [f,Function.update_self,avg_const (prior_one p)]
    norm_num [bit]
    ring
  have mean (i : I) : avg (prior p) (f i) = 0 := by
    rw [replaceBit p i]
    simp only [f,Function.update_self,avg_const (prior_one p)]
    norm_num [bit]
    ring
  let d := p * Fintype.card I - c
  have expn (x : I → Bool) :
      (count x - c)^2 =
      (∑ i, f i x)^2 + (2*d)*(∑ i, f i x) + d^2 := by
    simp [f,count,sum_sub_distrib,d]; ring
  simp only [expn,avg_add,avg_mul,avg_sq _ _ off,avg_sum,mean,diag,avg_const (prior_one p)]
  simp [d]
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card I)) (sq_nonneg (p-1/2))]

lemma diff {p : ℝ} (hp : 0 < p) (hu : p < 1) (g : ℝ → ℝ) :
    HasDerivAt (fun q => avg (law A q) (fun z => g (answer A D z)))
      (avg (law A p) (fun z => (∑ i, score A D p i z) * g (answer A D z))) p := by
  have eq : avg (law A p) (fun z => (∑ i, score A D p i z) * g (answer A D z)) =
      avg (law A p) (fun z => (∑ i, sc p (z.1 i)) * g (answer A D z)) := by
    simp only [sum_mul,avg_sum]
    exact sum_congr rfl fun i _ => (projection A D hp.le hu.le i _
      (fun z t h => congrArg g (stable A D i z t h).1)).symm
  rw [eq]
  unfold avg law
  refine HasDerivAt.fun_sum fun z _ => ?_
  have deriv (i : I) : HasDerivAt (fun q => coin q (z.1 i))
      (coin p (z.1 i) * sc p (z.1 i)) p := by
    cases z.1 i
    · have h : (1-p)*sc p false = -1 := by
        simp [sc,coin]; field_simp [show 1-p ≠ 0 by linarith]
      simpa [coin] using (show HasDerivAt (fun q => 1-q) ((1-p)*sc p false) p by
        rw [h]; simpa using (hasDerivAt_id' p).const_sub 1)
    · simpa [coin,sc,hp.ne'] using hasDerivAt_id' p
  have h := HasDerivAt.fun_finsetProd (u := univ) (fun i _ => deriv i)
  simp only [smul_eq_mul] at h
  convert (h.mul_const (A.mass z.2)).mul_const (g (answer A D z)) using 1
  · rfl
  unfold prior
  simp only [mul_sum,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_prod_erase _ (fun j => coin p (z.1 j)) (mem_univ i)]
  ring


def clip (L x : ℝ) := max (-L) (min L x)

lemma clip_bounds {L a d : ℝ} (ha : 0 < a) (hd : 0 ≤ d)
    (hL : d + 16/a ≤ L) (x y : ℝ) :
    |clip L x - y| ≤ |x-y| + a/16*(y-d)^2 ∧
    clip L x ^ 2 ≤ y^2 + 2*L*|x-y| := by
  have hp : 0 < L := by linarith [show 0 < 16/a by positivity]
  have ha' : a*(L-d) ≥ 16 := by
    have := (div_le_iff₀ ha).mp (show 16/a ≤ L-d by linarith)
    linarith
  have pos := mul_nonneg (show 0 ≤ a/16 by positivity) (sq_nonneg (y-d))
  have hi : y-L ≤ a/16*(y-d)^2 := by
    apply le_of_mul_le_mul_left _ ha
    nlinarith [sq_nonneg (a*(y-d)-8)]
  have lo : -L-y ≤ a/16*(y-d)^2 := by
    apply le_of_mul_le_mul_left _ ha
    nlinarith [sq_nonneg (a*(y-d)+8),mul_nonneg ha.le hd]
  have hb : -L ≤ clip L x ∧ clip L x ≤ L :=
    ⟨le_max_left ..,max_le (by linarith) (min_le_left ..)⟩
  have h₁ : clip L x - y ≤ |x-y| ∨ clip L x = -L := by
    rcases max_choice (-L) (min L x) with h|h
    · exact Or.inr h
    · left; unfold clip; rw [h]; linarith [min_le_right L x,le_abs_self (x-y)]
  have h₂ : y - clip L x ≤ |x-y| ∨ clip L x = L := by
    rcases min_choice L x with h|h
    · right; simp [clip,h,max_eq_right (by linarith : -L ≤ L)]
    · left; unfold clip; rw [h]; linarith [le_max_right (-L) x,neg_le_abs (x-y)]
  constructor
  · rw [abs_le]
    constructor
    · rcases h₂ with e|e <;> linarith [abs_nonneg (x-y)]
    · rcases h₁ with e|e <;> linarith [abs_nonneg (x-y)]
  have H : clip L x * (clip L x-y) ≤ L*|x-y| := by
    rcases le_total 0 (clip L x) with h|h
    · exact (mul_le_mul_of_nonneg_left (h₁.resolve_right (by intro e; linarith)) h).trans
        (mul_le_mul_of_nonneg_right hb.2 (abs_nonneg _))
    · have h' := mul_le_mul_of_nonneg_left (h₂.resolve_right (by intro e; linarith))
        (neg_nonneg.mpr h)
      nlinarith [mul_nonneg (sub_nonneg.mpr hb.1) (abs_nonneg (x-y))]
  nlinarith [sq_nonneg (clip L x-y)]


def clipped (L : ℝ) (z : Run I V R P) := clip L (answer A D z - Fintype.card I / 2)

lemma moments {p a L : ℝ} (ha : 0 < a) (hp : 1/2 ≤ p) (hu : p ≤ 1/2+a)
    (ht : p ≤ 1) (hL : L = (Fintype.card I : ℝ)*a + 16/a)
    (low : ∀ x, A.risk x ≤ Fintype.card I * a / 1000) :
    let m : ℝ := Fintype.card I
    |avg (law A p) (clipped A D L) - (p*m-m/2)| ≤ m*a/32 ∧
    avg (law A p) (fun z => clipped A D L z ^ 2) ≤
      m/4 + (m*a)^2 + 2*L*(m*a/1000) := by
  intro m
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hL' : 0 ≤ L := by rw [hL]; positivity
  have hn := prior_nn (I := I) (show 0 ≤ p by linarith) ht
  have hw (z : Run I V R P) : 0 ≤ law A p z := mul_nonneg (hn _) (A.mass_nn _)
  let d := p*m-m/2
  have hd : 0 ≤ d := by unfold d; nlinarith
  have he : d ≤ m*a := by unfold d; nlinarith
  let y (z : Run I V R P) := count z.1 - m/2
  let err (z : Run I V R P) := |answer A D z - count z.1|
  have H (z : Run I V R P) :
      |clipped A D L z - y z| ≤ err z + a/16*(count z.1-p*m)^2 ∧
      clipped A D L z ^ 2 ≤ y z ^ 2 + 2*L*err z := by
    have h := clip_bounds ha hd (show d+16/a ≤ L by linarith) (answer A D z-m/2) (y z)
    rw [show answer A D z-m/2-y z = answer A D z-count z.1 by unfold y; ring,
        show y z-d = count z.1-p*m by unfold y d; ring] at h
    exact h
  have risk : avg (law A p) err ≤ m*a/1000 := by
    rw [splitLaw,← avg_const (prior_one (I := I) p) (m*a/1000)]
    apply mono hn
    intro x
    simpa only [Channel.risk,total,err,answer,count,avg] using low (input A D x)
  have var (c : ℝ) : avg (law A p) (fun z : Run I V R P => (count z.1-c)^2) ≤
      m/4 + (p*m-c)^2 := by
    rw [splitLaw]
    simp only [avg_const A.mass_one]
    exact variance p c
  have mean : avg (law A p) y = d := by
    rw [splitLaw]
    simp only [y,avg_const A.mass_one,avg_sub,avg_const (prior_one p),count,avg_sum]
    have eq (i : I) : avg (prior p) (fun x : I → Bool => (bit (x i) : ℝ)) = p := by
      rw [replaceBit p i]
      simp only [Function.update_self,avg_const (prior_one p)]
      norm_num [bit]
    simp [eq,d,m,mul_comm]
  constructor
  · unfold d at mean
    rw [← mean,← avg_sub]
    have h := mono hw (fun z => (H z).1)
    rw [avg_add,avg_mul] at h
    refine le_trans (b := avg (law A p) (fun z => |clipped A D L z - y z|)) ?_ ?_
    · unfold avg
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => by
        rw [abs_mul,abs_of_nonneg (hw z)])
    have v := var (p*m)
    rw [sub_self,zero_pow (by decide : 2 ≠ 0),add_zero] at v
    nlinarith [mul_le_mul_of_nonneg_left v ha.le]
  · have h := mono hw (fun z => (H z).2)
    rw [avg_add,avg_mul] at h
    exact h.trans (add_le_add ((var (m/2)).trans (by
      exact add_le_add le_rfl (pow_le_pow_left₀ hd he 2)))
      (mul_le_mul_of_nonneg_left risk (by positivity)))


lemma young {w : Ω → ℝ} (hw : ∀ z, 0 ≤ w z) (s f : Ω → ℝ) {t : ℝ} :
    12*t*avg w (fun z => s z * f z) ≤
      avg w (fun z => s z ^ 2) + 36*t^2*avg w (fun z => f z ^ 2) := by
  rw [← avg_mul,← avg_mul,← avg_add]
  exact mono hw fun z => by nlinarith [sq_nonneg (s z - 6*t*f z)]

include D in
lemma lower {ε δ a t : ℝ} (hd : PairwiseChannelDP A k ε δ)
    (ht : 0 < t) (ht' : t ≤ 7/16) (hb : theta ε δ ≤ t)
    (hm : 0 < (Fintype.card I : ℝ)) (ha : 0 < a) (ha' : a ≤ 1/32)
    (small : Fintype.card I * a^2 * t ≤ 1/1024) :
    ∃ x, Fintype.card I * a / 1000 < A.risk x := by
  by_contra! low
  let m : ℝ := Fintype.card I
  let L := m*a+16/a
  let F (p : ℝ) := avg (law A p) (clipped A D L)
  let B (p : ℝ) := avg (law A p) (fun z => (∑ i, score A D p i z) * clipped A D L z)
  have deriv (p) (hp : p ∈ Set.Icc (1/2 : ℝ) (1/2+a)) : HasDerivAt F (B p) p :=
    diff A D (by linarith [hp.1]) (by linarith [hp.2])
      (fun x => clip L (x-m/2))
  obtain ⟨p,hp,e⟩ := exists_hasDerivAt_eq_slope F B
    (show (1/2 : ℝ) < 1/2+a by linarith)
    (fun q hq => (deriv q hq).continuousAt.continuousWithinAt)
    (fun q hq => deriv q (Set.Ioo_subset_Icc_self hq))
  have mom (q : ℝ) (hq : 1/2 ≤ q) (hq' : q ≤ 1/2+a) :=
    moments A D ha hq hq' (by linarith) (L := L) rfl low
  have b : 9/10*m ≤ B p := by
    rw [e, le_div_iff₀ (by linarith : (0:ℝ) < 1/2+a-1/2)]
    have l := (abs_le.mp (mom (1/2) le_rfl (by linarith)).1).2
    have r := (abs_le.mp (mom (1/2+a) (by linarith) le_rfl).1).1
    unfold F m
    nlinarith
  have y := young (w := law A p) (fun z : Run I V R P =>
    mul_nonneg (prior_nn (by linarith [hp.1]) (by linarith [hp.2]) _) (A.mass_nn _))
    (fun z => ∑ i, score A D p i z) (clipped A D L) (t := t)
  have v := (mom p hp.1.le hp.2.le).2
  have u := info A D hd hp.1.le (by linarith [hp.2])
  have vl : t * avg (law A p) (fun z => clipped A D L z ^ 2) ≤ 3/20*m := by
    refine (mul_le_mul_of_nonneg_left v ht.le).trans ?_
    have hL : L*a = m*a^2+16 := by unfold L; field_simp
    change t * (m/4 + (m*a)^2 + 2*L*(m*a/1000)) ≤ _
    have hs : m * a^2 * t ≤ 1/1024 := small
    have h : 0 < m := hm
    linear_combination m * (501/500) * hs + m * (1/4 + 32/1000) * ht' +
      (t*m/500) * hL + (3/20 - 501/500/1024 - (1/4+32/1000)*7/16) * h
  have ub : avg (law A p) (fun z => (∑ i, score A D p i z)^2) ≤ m*(5*t) :=
    u.trans (mul_le_mul_of_nonneg_left (by linarith) hm.le)
  change 12*t*B p ≤ _ at y
  have h : 0 < m := hm
  nlinarith only [y,ub,mul_le_mul_of_nonneg_left vl ht.le,
    mul_le_mul_of_nonneg_left b ht.le,mul_pos ht h]


lemma available [Nontrivial V] (hk : 1 ≤ k) :
    ∃ (F : Finset (Finset V)), Nonempty (Blocks G A.root k F) ∧
      0 < F.card ∧ ν G k ≤ 2*F.card := by
  by_cases h : ν G k ≤ 1
  · obtain ⟨v,hv⟩ := exists_ne A.root
    let C := univ.erase A.root
    have hc : (boundary G C).card ≤ k := by
      have sub : boundary G C ⊆ {A.root} := by
        intro u hu
        have := (mem_sdiff.mp (mem_filter.mp hu).1).2
        simpa [C] using this
      exact (card_le_card sub).trans (by simpa using hk)
    refine ⟨{C},⟨⟨fun _ => C, fun _ => v, fun _ => by simp [C,hv],
      fun _ => by simp [C], ?_, fun _ => hc⟩⟩,by simp,by simp; omega⟩
    intro i j hij
    exact (hij (Subtype.ext ((mem_singleton.mp i.property).trans
      (mem_singleton.mp j.property).symm))).elim
  have empty : packing G k ∅ := by simp [packing]
  obtain ⟨F,hF,eq⟩ := exists_mem_eq_sup (univ.filter (packing G k))
    ⟨∅,mem_filter.mpr ⟨mem_univ _,empty⟩⟩ Finset.card
  have pack := (mem_filter.mp hF).2
  change ν G k = F.card at eq
  let B := F.filter fun C => A.root ∉ C
  have le : F.card ≤ B.card + 1 := by
    have h1 : (F.filter fun C => A.root ∈ C).card ≤ 1 := by
      apply card_le_one.mpr
      intro C hc E he
      by_contra hn
      exact disjoint_left.mp (pack.2 (mem_filter.mp hc).1 (mem_filter.mp he).1 hn)
        (mem_filter.mp hc).2 (mem_filter.mp he).2
    have sum := card_filter_add_card_filter_not (s := F) (fun C => A.root ∈ C)
    unfold B
    omega
  have good (i : B) := pack.1 i.val (mem_filter.mp i.property).1
  refine ⟨B,⟨⟨Subtype.val, fun i => (good i).1.choose, fun i => (good i).1.choose_spec,
    fun i => (mem_filter.mp i.property).2, ?_, fun i => (good i).2.2⟩⟩,by omega,by omega⟩
  exact fun i j hn => pack.2 (mem_filter.mp i.property).1 (mem_filter.mp j.property).1
    (fun e => hn (Subtype.ext e))

lemma thetaBound {ε δ : ℝ} (he : 0 < ε) (hu : ε ≤ 1) (hd : 0 ≤ δ) (hv : δ ≤ 1/4) :
    theta ε δ ≤ min (7/16) ((ε + Real.sqrt δ)^2) := by
  obtain ⟨hs,_,eq⟩ := slope_bounds (Real.one_le_exp he.le)
  have ex := (Real.exp_le_exp.mpr hu).trans Real.exp_one_lt_d9.le
  have h : slope (Real.exp ε) ≤ 1/2 := by
    unfold slope
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h' : slope (Real.exp ε) ≤ ε := by
    have e := Real.add_one_le_exp (-ε)
    rw [Real.exp_neg,← one_div,le_div_iff₀ (by positivity)] at e
    unfold slope
    rw [div_le_iff₀ (by positivity)]
    linarith
  unfold theta
  apply le_min
  · have l : slope (Real.exp ε)^2 ≤ 1/4 := by nlinarith
    nlinarith
  · nlinarith [Real.sq_sqrt hd,Real.sqrt_nonneg δ,
      mul_nonneg hd (sq_nonneg (slope (Real.exp ε)))]

end CutExperiment

section PairwiseLower
open CutExperiment
variable {V R P M : Type} [Fintype V] [DecidableEq V] [Fintype R] [Fintype P]
  {G : V → V → Bool}

/-- Worst-case expected absolute error. All rounds and all finite coin laws
are quantified. The output vertex can use its own unprotected bit. -/
theorem pairwise_channel_sum_lower [Nontrivial V] {k : ℕ} {ε δ : ℝ}
    (A : Channel G R P M) (hd : PairwiseChannelDP A k ε δ)
    (hk : 1 ≤ k) (he : 0 < ε) (hu : ε ≤ 1) (hv : δ ≤ 1/4) :
    ∃ x, min (ν G k : ℝ) (Real.sqrt (ν G k) / (ε + Real.sqrt δ)) / 64000 <
      A.risk x := by
  obtain ⟨F,⟨D⟩,hp,hc⟩ := available A hk
  let m : ℝ := Fintype.card F
  have hm : 0 < m := by unfold m; simp; exact card_pos.mp hp
  have hν : (ν G k : ℝ) ≤ 2*m := by unfold m; rw [Fintype.card_coe]; exact_mod_cast hc
  let d := ε + Real.sqrt δ
  have h : 0 < d := by unfold d; positivity
  let t := min (7/16) (d^2)
  let a := min (1/32) (1/(32*Real.sqrt m*d))
  have ha : 0 < a := by unfold a; positivity
  have hs : m * a^2 * t ≤ 1/1024 := by
    calc
      _ ≤ m * (1/(32*Real.sqrt m*d))^2 * d^2 := by
        have ht : 0 ≤ t := by unfold t; positivity
        gcongr
        · exact min_le_right ..
        · exact min_le_right ..
      _ = _ := by field_simp; rw [Real.sq_sqrt hm.le]; ring
  obtain ⟨x,hx⟩ := lower A D hd (show 0 < t by unfold t; positivity)
    (min_le_left ..) (thetaBound he hu hd.2.1 hv) hm ha (min_le_left ..) hs
  refine ⟨x,lt_of_le_of_lt ?_ hx⟩
  change min _ (_ / d) / 64000 ≤ m*a/1000
  rcases min_choice (1/32 : ℝ) (1/(32*Real.sqrt m*d)) with e|e
  · unfold a; rw [e]
    linarith [min_le_left (ν G k : ℝ) (Real.sqrt (ν G k)/d)]
  · have hh : Real.sqrt (ν G k) ≤ 2*Real.sqrt m := by
      nlinarith [Real.sq_sqrt hm.le,Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (ν G k)),
        Real.sqrt_nonneg m]
    refine le_trans (div_le_div_of_nonneg_right (min_le_right ..) (by norm_num)) ?_
    unfold a
    rw [e]
    field_simp
    nlinarith [Real.sq_sqrt hm.le,mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg m)]

/-- A silent protocol with a designated output and one synchronous round. -/
def silent (G : V → V → Bool) (v : V) : Channel G Unit Unit Unit where
  root := v
  rounds := 1
  pub := fun _ => 1
  tape := fun _ _ => 1
  pub_nn := by simp
  tape_nn := by simp
  pub_one := by simp
  tape_one := by simp
  send := fun _ _ _ _ _ _ => ()
  read := fun _ _ _ _ => 0

theorem silent_private (G : V → V → Bool) (v : V) :
    PairwiseChannelDP (silent G v) 1 1 0 := by
  refine ⟨by norm_num,le_rfl,?_⟩
  intro S _ Y inst f hf u hu x y h
  have e : f x = f y := by
    funext r
    exact hf _ _ _ _ ⟨rfl,fun w hw => ⟨h w (by rintro rfl; contradiction),rfl,rfl⟩⟩
  rw [e]
  apply sum_nonpos
  intro i _
  exact max_le (sub_nonpos.mpr (le_mul_of_one_le_left
    (sum_nonneg fun r _ => Channel.mass_nn _ _) (Real.one_le_exp (by norm_num)))) le_rfl

def centralSum (x : V → Bool) := ∑ v, bit (x v)
def adjacentBit (x y : V → Bool) := ∃ i, ∀ j, j ≠ i → x j = y j

omit [DecidableEq V] in
theorem central_sum_control :
    ProbPureDP (noisy (@centralSum V _) 1 (by norm_num)) adjacentBit 1 ∧
    ∀ x : V → Bool, (∫ z, |(z : ℝ) - centralSum x| ∂noisy centralSum 1 (by norm_num) x) ≤ 2 := by
  constructor
  · apply privateQuery
    rintro x y ⟨i,h⟩
    unfold centralSum
    rw [← sum_sub_distrib,sum_eq_single i]
    · cases x i <;> cases y i <;> norm_num [bit]
    · intro j _ hj; rw [h j hj,sub_self]
    · simp
  intro x
  unfold noisy discLapMech
  simp only [Nat.cast_one,div_one,pmf_map_toMeasure]
  rw [integral_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  simp only [Int.cast_add,add_sub_cancel_left]
  let μ := (discLapPMF 1 (by norm_num)).toMeasure
  have hv : (∫ z : ℤ, (z : ℝ)^2 ∂μ) = lapVar 1 := discLapPMF_variance (by norm_num)
  have hi : Integrable (fun z : ℤ => (z : ℝ)^2) μ := by
    by_contra hn
    have ep : 0 < lapVar 1 := by
      have ez : 0 < 1-Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
      unfold lapVar; positivity
    exact ep.ne (by rw [← hv,integral_undef hn])
  have ha : Integrable (fun z : ℤ => |(z : ℝ)|) μ :=
    ((memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mpr hi).integrable
      (by norm_num) |>.abs
  refine (integral_mono ha hi (fun z => ?_)).trans (hv.le.trans ?_)
  · have hz : |z| ≤ z^2 := by nlinarith [sq_abs z,abs_nonneg z]
    exact_mod_cast hz
  · simpa using varianceBound (show (0:ℝ) < 1 by norm_num)


/-- A clique with one distinct pendant per core vertex. The large size
compensates for the universal constant in the absolute-error bound. -/
abbrev SeparationVertex := Fin 40000000000 ⊕ Fin 40000000000

def separationGraph : SeparationVertex → SeparationVertex → Bool :=
  pendant (Function.Embedding.refl _)

/-- Nonempty decentralized class, a uniform lower bound over that class,
and an achievable central risk on precisely the same vertex domain. -/
theorem witness_pairwise_channel_lower :
    ν separationGraph 1 = 40000000000 ∧
    PairwiseChannelDP (silent separationGraph (.inl 0)) 1 1 0 ∧
    (∀ {R P M : Type} [Fintype R] [Fintype P] (A : Channel separationGraph R P M),
      PairwiseChannelDP A 1 1 0 → ∃ x, 3 < A.risk x) ∧
    ProbPureDP (noisy (@centralSum SeparationVertex _) 1 (by norm_num)) adjacentBit 1 ∧
    ∀ x : SeparationVertex → Bool,
      (∫ z, |(z : ℝ) - centralSum x| ∂noisy centralSum 1 (by norm_num) x) ≤ 2 := by
  have hn : ν separationGraph 1 = 40000000000 :=
    exactPendant (Function.Embedding.refl _) (by norm_num)
  refine ⟨hn,silent_private _ _,?_,central_sum_control⟩
  intro R P M _ _ A hd
  obtain ⟨x,hx⟩ := pairwise_channel_sum_lower A hd le_rfl (by norm_num) le_rfl (by norm_num)
  refine ⟨x,lt_of_le_of_lt ?_ hx⟩
  rw [hn]
  have hs : Real.sqrt 40000000000 = 200000 := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num
  norm_num [hs]

end PairwiseLower

end DPTheory.DecentralizedGossip
end
#print axioms DPTheory.DecentralizedGossip.transcriptFactorization
#print axioms DPTheory.DecentralizedGossip.boundaryRatio
#print axioms DPTheory.DecentralizedGossip.sharpLeCam
#print axioms DPTheory.DecentralizedGossip.leCamOfDP
#print axioms DPTheory.DecentralizedGossip.leCamAttained
#print axioms DPTheory.DecentralizedGossip.centralThreshold
#print axioms DPTheory.DecentralizedGossip.localThreshold
#print axioms DPTheory.DecentralizedGossip.oddClique
#print axioms DPTheory.DecentralizedGossip.gapSupremum
#print axioms DPTheory.DecentralizedGossip.privateQuery
#print axioms DPTheory.DecentralizedGossip.independentPrivacy
#print axioms DPTheory.DecentralizedGossip.maskedPrivacy
#print axioms DPTheory.DecentralizedGossip.receiverView
#print axioms DPTheory.DecentralizedGossip.cancelTriangle
#print axioms DPTheory.DecentralizedGossip.riskFormula
#print axioms DPTheory.DecentralizedGossip.chebyshevAcceleration
#print axioms DPTheory.DecentralizedGossip.obliviousLower
#print axioms DPTheory.DecentralizedGossip.standardContraction
#print axioms DPTheory.DecentralizedGossip.lightCone
#print axioms DPTheory.DecentralizedGossip.conductanceLower
#print axioms DPTheory.DecentralizedGossip.pendantOptimum
#print axioms DPTheory.DecentralizedGossip.universalEmbedding
#print axioms DPTheory.DecentralizedGossip.fixedWeightPrivacy
#print axioms DPTheory.DecentralizedGossip.weightTail
#print axioms DPTheory.DecentralizedGossip.regimePartition
#print axioms DPTheory.DecentralizedGossip.replayIff
#print axioms DPTheory.DecentralizedGossip.interactiveFactorization
#print axioms DPTheory.DecentralizedGossip.boundaryPrivacy
#print axioms DPTheory.DecentralizedGossip.testingLower
#print axioms DPTheory.DecentralizedGossip.triangleSeparation
#print axioms DPTheory.DecentralizedGossip.triangleConsensus
#print axioms DPTheory.DecentralizedGossip.twoVertexEndpoint
#print axioms DPTheory.DecentralizedGossip.oddFive
#print axioms DPTheory.DecentralizedGossip.cliqueLeaves
#print axioms DPTheory.DecentralizedGossip.rejectZero
#print axioms DPTheory.DecentralizedGossip.rejectNoiseless
#print axioms DPTheory.DecentralizedGossip.rejectIndependent
#print axioms DPTheory.DecentralizedGossip.boundarySubmodular
#print axioms DPTheory.DecentralizedGossip.packingCover
#print axioms DPTheory.DecentralizedGossip.uncrossStep
#print axioms DPTheory.DecentralizedGossip.integralHitting
#print axioms DPTheory.DecentralizedGossip.sandwich
#print axioms DPTheory.DecentralizedGossip.centralPacking
#print axioms DPTheory.DecentralizedGossip.exactPendant
#print axioms DPTheory.DecentralizedGossip.gaussianFloor
#print axioms DPTheory.DecentralizedGossip.largeGaussian
#print axioms DPTheory.DecentralizedGossip.unboundedPrivateGossip
#print axioms DPTheory.DecentralizedGossip.collectorLaw
#print axioms DPTheory.DecentralizedGossip.collectorAPrivacy
#print axioms DPTheory.DecentralizedGossip.collectorBPrivacy
#print axioms DPTheory.DecentralizedGossip.collectorCorrect
#print axioms DPTheory.DecentralizedGossip.cliqueCoreRisk

#print axioms DPTheory.DecentralizedGossip.groupSumLower
#print axioms DPTheory.DecentralizedGossip.shiftedCoreRisk
#print axioms DPTheory.DecentralizedGossip.oddPacking
#print axioms DPTheory.DecentralizedGossip.weightPairPrivate
#print axioms DPTheory.DecentralizedGossip.embeddingConfidence
#print axioms DPTheory.DecentralizedGossip.smallBudgetSeparation
#print axioms DPTheory.DecentralizedGossip.strictGraphWitness

#print axioms DPTheory.DecentralizedGossip.PairwiseChannelDP
#print axioms DPTheory.DecentralizedGossip.Channel.splice
#print axioms DPTheory.DecentralizedGossip.CutExperiment.project
#print axioms DPTheory.DecentralizedGossip.CutExperiment.projection
#print axioms DPTheory.DecentralizedGossip.CutExperiment.scoreBound
#print axioms DPTheory.DecentralizedGossip.CutExperiment.info
#print axioms DPTheory.DecentralizedGossip.CutExperiment.lower
#print axioms DPTheory.DecentralizedGossip.pairwise_channel_sum_lower
#print axioms DPTheory.DecentralizedGossip.silent_private
#print axioms DPTheory.DecentralizedGossip.central_sum_control
#print axioms DPTheory.DecentralizedGossip.witness_pairwise_channel_lower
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
  logInfo m!"DecentralizedGossipDP automated axiom gate PASSED: {checked} declarations axiom-checked ({unsafeExempted} compiler-generated ctorIdx._impl unsafe {unsafeNoun} and {partialExempted} compiler-generated _unsafe_rec partial {partialNoun} verified and still axiom-checked); 0 custom axioms, 0 opaque declarations, 0 user partial definitions, 0 user unsafe/extern/implemented_by; all axioms ⊆ \{propext, Classical.choice, Quot.sound}."
