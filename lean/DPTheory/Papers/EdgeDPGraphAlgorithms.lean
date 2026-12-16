module

public import DPTheory
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Analysis.Complex.ExponentialBounds
meta import Lean.Util.CollectAxioms

/-!
# Edge-private algorithms on finite simple graphs

Partial formalization of *Tight Bounds for Edge-Differentially Private Densest
Subgraph, Bounded-Arboricity Spectral Approximation, and Maximum Matching*.

## Correspondence with the paper

* Section 3. Edges are strictly ordered pairs of vertices in Fin n. EdgeAdj
  allows equality and insertion or deletion of one edge. bernoulli_correlation
  proves the conditional unit-range inequality. bit_gap and bit_cube give
  the absolute-error bound for a bit and its sum over the uniform cube.
* Section 4. one_vertex_removal gives the exact planted-clique expectation
  inequality, multiplied through by the number of cliques. density_lower
  gives the resulting additive lower bound. Clique size is k+1 and slack
  is the finite group-privacy sum. dense_private and dense_log prove a
  different pure-DP upper bound. An exponential mechanism selects the size,
  then another selects the subset. The error is 6 log(2n/γ)/ε.
  grid_private and grid_log restrict the sizes to multiples of b capped
  at n. With m bins covering n the error is b/2 + (6 log(2m/γ)+4)/ε.
  fingerprint_population uses a discrete geometric prior on nested blocks
  of bipartite edges. Swapping one column with an independent draw and
  charging normalized membership to the preceding height gives β ≥ bL/(6α)
  for L ≥ 6α, nδ ≤ 1 and an explicit population requirement. This is a
  different fingerprinting construction from the paper's Beta prior.
* Section 5. nu_sens, matching_private, matching_utility and matching_lower
  cover central size release with discrete Laplace noise and a two-input
  lower bound. matching_exact_tail gives the exact two-sided failure
  probability at every integer radius. kernel_degree and kernel_size prove both expected overlap
  inequalities for uniform matchings of size k+1, in sum form. Finite
  outputs are decoded to edge sets obeying the respective pointwise caps.
  saturated_counterexample disproves a positive insertion-only lower bound
  at the full edge count under fixed-length replacement privacy on valid
  streams. Every stream is a permutation, so the exact online transcript
  is private. Padded permits no-ops and requires distinct actual insertions.
  PadAdj requires exactly one changed slot. continual_matching_lower and
  continual_matching_rms pack m bursts of r disjoint edges when mr ≤ T and
  2r ≤ n. They apply even to offline transcripts with measurable readouts.
  The RMS version assumes integrable squared maximum error. padded_witness
  forces RMS error above 3/4 at n = 16, T = 120, ε = 1 and δ = 1/100.
  checkpoint_private and checkpoint_utility cover discrete Laplace release
  at public times with a causal hold rule. hybrid_utility proves the mixed
  error bound for the hybrid comparison recursion under bounded noise.
* Section 6. cut_lower gives a mixed-error bound for measurable cut oracles
  on all submatchings of any matching T. A measurable minimum-loss decoder
  gives the factor (1-γ)|T|/4 times the bit lower bound. degree_private
  releases independent discrete Laplace degree estimates. degreeSum_weights
  proves the implicit graph formula after clipping. spectral_utility proves
  simultaneous quadratic-form and cut bounds with error coefficient
  min(2D, min(2a,D) + 2√(aD)) + 2t and failure at most n exp(-εt/2).
  ArboricityLE uses a partition into oriented rooted forests, certified by
  increasing ranks and one outgoing edge per vertex per color. planted_lower
  proves the expected operator lower bound for ordered center and leaf sets
  and the exact group slack. OperatorOK tests the action on every vector.
  star_packing and spectral_cut_lower prove the finite unknown-center
  probability obstruction for both spectral and additive cut estimates.
* SpecAuditWitnesses checks concrete mechanisms and lower-bound instances.
  The negative controls test normalization, exact release and utility of
  input-independent outputs. Input independence alone is compatible with DP.

## Scope limits

The continuous Beta identity, the paper's exact small-ε parameters,
closed-form minimax corollaries, exact SPEM and the remaining moment
statements of Section 3 are outside this module. Burst packing gives
logarithmic horizon dependence for pure privacy. The Hadamard reduction,
fourth-root horizon bound, dynamic streams, hybrid SVT noise law, privacy
and stopping count, general regular-block and high-degree oracle lower
bounds, continuous Laplace or Gaussian degree noise, the known-degree
crossover, expected star packing, running times and asymptotic statements
remain open in this formalization. No equivalence to a library matrix norm
or an alternative forest definition is assumed. The errors are stated
directly as inequalities on real vectors or cut queries.
-/

@[expose] public section
noncomputable section
namespace DPTheory.EdgeGraph
open MeasureTheory Finset
open scoped ENNReal
variable {n : ℕ}

abbrev Edge (n : ℕ) := {e : Fin n × Fin n // e.1 < e.2}
abbrev Graph (n : ℕ) := Finset (Edge n)
abbrev Vertices (n : ℕ) := Finset (Fin n)

def EdgeAdj (G H : Graph n) : Prop :=
  G = H ∨ (∃ e, H = insert e G) ∨ ∃ e, G = insert e H

theorem EdgeAdj.symm {G H : Graph n} (h : EdgeAdj G H) : EdgeAdj H G := by
  unfold EdgeAdj at *
  tauto

theorem chain_empty (G : Graph n) : AdjChain EdgeAdj G.card G ∅ := by
  induction G using Finset.induction_on with
  | empty => exact .refl _
  | @insert e G he ih =>
    rw [card_insert_of_notMem he]
    exact .step (.inr (.inr ⟨e, rfl⟩)) ih

def inside (G : Graph n) (S : Vertices n) :=
  G.filter fun e => e.val.1 ∈ S ∧ e.val.2 ∈ S

def density (G : Graph n) (S : Vertices n) : ℝ :=
  (inside G S).card / (S.card : ℝ)

theorem filter_sens (G H : Graph n) (h : EdgeAdj G H)
    (p : Edge n → Prop) [DecidablePred p] :
    |((G.filter p).card : ℤ) - (H.filter p).card| ≤ 1 := by
  have aux (A : Graph n) (e : Edge n) :
      |(((insert e A).filter p).card : ℤ) - (A.filter p).card| ≤ 1 := by
    rw [filter_insert]
    split
    · by_cases he : e ∈ A.filter p
      · simp [he]
      · rw [card_insert_of_notMem he]
        rw [abs_le]
        omega
    · simp
  rcases h with rfl | ⟨e, rfl⟩ | ⟨e, rfl⟩
  · simp
  · rw [abs_sub_comm]
    exact aux _ _
  · exact aux _ _

def degree (G : Graph n) (v : Fin n) : ℤ :=
  (G.filter fun e => e.val.1 = v ∨ e.val.2 = v).card

def IsMatching (G : Graph n) := ∀ v, degree G v ≤ 1

def nu (G : Graph n) : ℕ :=
  G.powerset.sup fun H => if ∀ v, degree H v ≤ 1 then H.card else 0

theorem nu_ge {G H : Graph n} (h : H ⊆ G) (hm : IsMatching H) : H.card ≤ nu G := by
  unfold nu
  apply le_sup_of_le (mem_powerset.mpr h)
  simp [show ∀ v, degree H v ≤ 1 from hm]

theorem nu_le (G : Graph n) : nu G ≤ G.card := by
  apply Finset.sup_le
  intro H h
  split
  · exact card_le_card (mem_powerset.mp h)
  · exact Nat.zero_le _

theorem nu_insert (G : Graph n) (e : Edge n) :
    nu G ≤ nu (insert e G) ∧ nu (insert e G) ≤ nu G + 1 := by
  constructor
  · apply Finset.sup_le
    intro H h
    split
    · exact nu_ge ((mem_powerset.mp h).trans (subset_insert _ _)) ‹_›
    · exact Nat.zero_le _
  · apply Finset.sup_le
    intro H h
    split
    · rename_i hm
      have sub : H.erase e ⊆ G := by
        intro a ha
        exact (mem_insert.mp (mem_powerset.mp h (mem_erase.mp ha).2)).resolve_left
          (mem_erase.mp ha).1
      have h' : IsMatching (H.erase e) := by
        intro v
        exact le_trans (Int.ofNat_le.mpr (card_le_card (filter_subset_filter _ (erase_subset _ _)))) (hm v)
      have := nu_ge sub h'
      have := card_erase_of_mem (s := H) (a := e)
      by_cases he : e ∈ H
      · specialize this he; omega
      · rw [erase_eq_of_notMem he] at *; omega
    · exact Nat.zero_le _

theorem nu_sens (G H : Graph n) (h : EdgeAdj G H) :
    |(nu G : ℤ) - nu H| ≤ 1 := by
  rcases h with rfl | ⟨e, rfl⟩ | ⟨e, rfl⟩
  · simp
  · have := nu_insert G e
    rw [abs_le]
    omega
  · have := nu_insert H e
    rw [abs_le]
    omega

def matchingRelease (ε : ℝ) (hε : 0 < ε) (G : Graph n) :=
  (discLapMech (fun H : Graph n => (nu H : ℤ)) 1 (by decide) ε hε G).toMeasure

theorem matching_private {ε : ℝ} (hε : 0 < ε) :
    ProbPureDP (matchingRelease (n := n) ε hε) EdgeAdj ε :=
  ⟨fun _ => by unfold matchingRelease; infer_instance, hε.le,
    discLapMech_pureDP (by decide : 0 < 1) hε nu_sens⟩

theorem lap_tail {α : Type} (q : α → ℤ) (x : α) {ε : ℝ} (hε : 0 < ε) (t : ℕ) :
    (discLapMech q 1 (by decide) ε hε x).toMeasure {z | (t : ℤ) < |z - q x|} ≤
      ENNReal.ofReal (Real.exp (-ε * t)) := by
  unfold discLapMech
  rw [PMF.toMeasure_map_apply _ _ _ Measurable.of_discrete (Set.to_countable _).measurableSet]
  simpa [Set.preimage, add_sub_cancel_left] using discLapPMF_tail_le hε t

theorem matching_utility {ε : ℝ} (hε : 0 < ε) (G : Graph n) (t : ℕ) :
    matchingRelease ε hε G {z | (t : ℤ) < |z - nu G|} ≤
      ENNReal.ofReal (Real.exp (-ε * t)) :=
  lap_tail (fun H : Graph n => nu H) G hε t

section Density

abbrev Layer (i : Fin n) := ↥(powersetCard (i.val + 1) (univ : Vertices n))
instance (i : Fin n) : Nonempty (Layer i) := by
  obtain ⟨S, h⟩ := powersetCard_nonempty.mpr
    (show i.val + 1 ≤ (univ : Vertices n).card by simp)
  exact ⟨⟨S,h⟩⟩

theorem layer_card {i : Fin n} (S : Layer i) : S.val.card = i.val + 1 :=
  (mem_powersetCard.mp S.property).2

def edgesAt (i : Fin n) (G : Graph n) (S : Layer i) : ℝ := (inside G S.val).card
def best (G : Graph n) (i : Fin n) : ℝ := optScore (fun H (S : Layer i) => density H S.val) G

theorem edges_sens (i : Fin n) (G H : Graph n) (h : EdgeAdj G H) (S : Layer i) :
    |edgesAt i G S - edgesAt i H S| ≤ 1 := by
  unfold edgesAt inside
  exact_mod_cast filter_sens G H h (fun e => e.val.1 ∈ S.val ∧ e.val.2 ∈ S.val)

theorem density_sens (G H : Graph n) (h : EdgeAdj G H) (S : Vertices n) :
    |density G S - density H S| ≤ 1 / 2 := by
  by_cases hs : S.card ≤ 1
  · have zero (A : Graph n) : inside A S = ∅ := by
      apply eq_empty_of_forall_notMem
      intro e he
      obtain ⟨_, hx, hy⟩ := mem_filter.mp he
      exact e.property.ne (card_le_one.mp hs _ hx _ hy)
    simp [density, zero]
  have hc : (2 : ℝ) ≤ S.card := by exact_mod_cast (show 2 ≤ S.card by omega)
  rw [density, density, ← sub_div, abs_div, Nat.abs_cast, div_le_iff₀ (by linarith : (0:ℝ) < S.card)]
  have he : |((inside G S).card : ℝ) - (inside H S).card| ≤ 1 := by
    unfold inside
    exact_mod_cast filter_sens G H h (fun e => e.val.1 ∈ S ∧ e.val.2 ∈ S)
  linarith

theorem best_sens (G H : Graph n) (h : EdgeAdj G H) (i : Fin n) :
    |best G i - best H i| ≤ 1 / 2 := by
  have aux (A B : Graph n) (hab : EdgeAdj A B) : best A i ≤ best B i + 1 / 2 := by
    apply Finset.sup'_le univ_nonempty
    intro S _
    have hb : density B S.val ≤ best B i := Finset.le_sup'
      (f := fun S : Layer i => density B S.val) (mem_univ S)
    linarith [(abs_le.mp (density_sens A B hab S.val)).2]
  exact abs_sub_le_iff.mpr ⟨by linarith [aux G H h], by linarith [aux H G h.symm]⟩

variable [NeZero n]

def chooseLayer (ε : ℝ) (G : Graph n) := expMechPMF best (1/2) (ε/2) G
def within (ε : ℝ) (G : Graph n) (i : Fin n) :=
  (expMechPMF (edgesAt i) 1 (ε/2) G).map Subtype.val
def denseRelease (ε : ℝ) (G : Graph n) :=
  ((chooseLayer ε G).bind (within ε G)).toMeasure

theorem dense_private {ε : ℝ} (hε : 0 ≤ ε) :
    ProbPureDP (denseRelease (n := n) ε) EdgeAdj ε := by
  refine ⟨fun _ => by unfold denseRelease; infer_instance, hε, ?_⟩
  have h₁ : PureDP (fun G : Graph n => (chooseLayer ε G).toMeasure) EdgeAdj (ε/2) :=
    expMechPMF_pureDP (by norm_num) (div_nonneg hε (by norm_num)) best_sens
  have h₂ (i : Fin n) : PureDP (fun G => (within ε G i).toMeasure) EdgeAdj (ε/2) :=
    (expMechPMF_pureDP zero_lt_one (div_nonneg hε (by norm_num)) (edges_sens i)).postprocess_pmf_map _
  exact (PureDP.adaptive_pmf_bind (P₂ := within ε) h₁ h₂).mono (by linarith)

theorem density_le_opt (G : Graph n) (S : Vertices n) (hs : S.Nonempty) :
    density G S ≤ optScore best G := by
  let i : Fin n := ⟨S.card - 1, by have := card_le_univ S; simp at this; have := card_pos.mpr hs; omega⟩
  let s : Layer i := ⟨S, mem_powersetCard.mpr ⟨subset_univ _, by
    dsimp [i]; have := card_pos.mpr hs; omega⟩⟩
  exact (Finset.le_sup' (f := fun t : Layer i => density G t.val) (mem_univ s)).trans
    (show best G i ≤ optScore best G from Finset.le_sup' (best G) (mem_univ i))

omit [NeZero n] in
theorem within_count {ε : ℝ} (hε : 0 ≤ ε) (G : Graph n) (i : Fin n) (b : ℝ)
    {C : ℝ} (hc₀ : 0 ≤ C) (hcard : (Fintype.card (Layer i) : ℝ) ≤ C^(i.val+1))
    (hb : C * Real.exp (-(ε*b/4)) ≤ 1) :
    (within ε G i).toMeasure {S | S = ∅ ∨ density G S ≤ best G i - b} ≤
      ENNReal.ofReal (C * Real.exp (-(ε*b/4))) := by
  let k := i.val + 1
  have hk : (0 : ℝ) < k := by unfold k; positivity
  unfold within
  rw [PMF.toMeasure_map_apply _ _ _ Measurable.of_discrete (Set.to_countable _).measurableSet]
  refine le_trans (measure_mono ?_) ((expMechPMF_utility_tail (edgesAt i) zero_lt_one
    (div_nonneg hε (by norm_num : (0:ℝ) ≤ 2)) G (b*k)).trans ?_)
  · intro S hs
    change S.val = ∅ ∨ density G S.val ≤ best G i - b at hs
    have hc : S.val.card = k := layer_card S
    have hn : S.val ≠ ∅ := by intro h; rw [h,card_empty] at hc; unfold k at hc; omega
    have h := hs.resolve_left hn
    obtain ⟨T, _, ht⟩ := Finset.exists_mem_eq_sup' univ_nonempty (fun T : Layer i => density G T.val)
    change best G i = density G T.val at ht
    rw [ht, density, density, hc, layer_card T] at h
    change edgesAt i G S ≤ optScore (edgesAt i) G - b * k
    have ht' : edgesAt i G T ≤ optScore (edgesAt i) G := Finset.le_sup' _ (mem_univ T)
    change edgesAt i G S / k ≤ edgesAt i G T / k - b at h
    rw [div_le_iff₀ hk, sub_mul, div_mul_cancel₀ _ hk.ne'] at h
    linarith
  · apply ENNReal.ofReal_le_ofReal
    rw [show -(ε / 2 * (b * k) / (2 * 1)) = k * (-(ε*b/4)) by ring, Real.exp_natCast_mul]
    refine (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ Real.exp (-(ε*b/4))^k)).trans ?_
    rw [← mul_pow]
    exact pow_le_of_le_one (by positivity) hb (Nat.succ_ne_zero _)

omit [NeZero n] in
theorem within_tail {ε : ℝ} (hε : 0 ≤ ε) (G : Graph n) (i : Fin n) (b : ℝ)
    (hb : n * Real.exp (-(ε*b/4)) ≤ 1) :
    (within ε G i).toMeasure {S | S = ∅ ∨ density G S ≤ best G i - b} ≤
      ENNReal.ofReal (n * Real.exp (-(ε*b/4))) := by
  apply within_count hε G i b (Nat.cast_nonneg n) _ hb
  unfold Layer
  rw [Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin]
  exact_mod_cast Nat.choose_le_pow n (i.val+1)

theorem bind_failure {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β]
    (p : PMF α) (q : α → PMF β) (A : Set α) (B : Set β) (r : ℝ≥0∞)
    (h : ∀ i, i ∉ A → (q i).toMeasure B ≤ r) :
    (p.bind q).toMeasure B ≤ p.toMeasure A + r := by
  classical
  rw [PMF.toMeasure_bind_apply _ _ _ (.of_discrete), PMF.toMeasure_apply _ (.of_discrete)]
  calc
    _ ≤ ∑' i, (A.indicator (⇑p) i + p i * r) := by
      apply tsum_le_tsum
      intro i
      by_cases hi : i ∈ A
      · dsimp only; rw [Set.indicator_of_mem hi]
        exact le_add_right (mul_le_of_le_one_right' (prob_le_one))
      · exact le_add_left (mul_le_mul_right (h i hi) _)
    _ = _ := by rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

theorem dense_utility {ε : ℝ} (hε : 0 ≤ ε) (G : Graph n) (a b : ℝ)
    (hb : n * Real.exp (-(ε*b/4)) ≤ 1) :
    denseRelease ε G {S | S = ∅ ∨ density G S ≤ optScore best G - (a+b)} ≤
      ENNReal.ofReal (n * Real.exp (-(ε*a/2))) + ENNReal.ofReal (n * Real.exp (-(ε*b/4))) := by
  refine (bind_failure (chooseLayer ε G) (within ε G)
    {i | best G i ≤ optScore best G - a} _ _ ?_).trans (add_le_add_left ?_ _)
  · intro i hi
    change ¬ best G i ≤ optScore best G - a at hi
    refine (measure_mono ?_).trans (within_tail hε G i b hb)
    intro S h
    exact Or.imp_right (fun hs => by dsimp at *; linarith) h
  · simpa only [chooseLayer, Fintype.card_fin, show ε / 2 * a / (2 * (1 / 2)) = ε * a / 2 by ring] using
      expMechPMF_utility_tail (best (n := n)) (by norm_num : (0:ℝ) < 1/2)
        (div_nonneg hε (by norm_num : (0:ℝ) ≤ 2)) G a
end Density
section Spectral

def marginal (ε : ℝ) (hε : 0 < ε) (v : Fin n) (G : Graph n) :=
  (discLapMech (fun H => degree H v) 1 Nat.zero_lt_one (ε/2) (half_pos hε) G).toMeasure

instance {ε : ℝ} (hε : 0 < ε) (v : Fin n) (G : Graph n) :
    IsProbabilityMeasure (marginal ε hε v G) := by unfold marginal; infer_instance

def degreeRelease (ε : ℝ) (hε : 0 < ε) (G : Graph n) :=
  Measure.pi (fun v => marginal ε hε v G)

instance {ε : ℝ} (hε : 0 < ε) (G : Graph n) :
    IsProbabilityMeasure (degreeRelease ε hε G) := by unfold degreeRelease; infer_instance

theorem degree_private {ε : ℝ} (hε : 0 < ε) :
    ProbPureDP (degreeRelease (n := n) ε hε) EdgeAdj ε := by
  refine ⟨fun _ => inferInstance, hε.le, ?_⟩
  have aux (e : Edge n) : PureDP (degreeRelease ε hε)
      (fun G H => G = insert e H ∨ H = insert e G) ε := by
    let cost (v : Fin n) := (if e.val.1 = v then ε/2 else 0) +
      (if e.val.2 = v then ε/2 else 0)
    refine (PureDP.pi_comp (β := fun _ => ℤ) (M := marginal ε hε) (ε := cost) ?_).mono ?_
    · intro v
      by_cases hv : e.val.1 = v ∨ e.val.2 = v
      · have hc : ε/2 ≤ cost v := by
          unfold cost
          split <;> split <;> simp_all; linarith
        refine (discLapMech_pureDP Nat.zero_lt_one (half_pos hε) ?_).mono hc
        intro G H h
        exact filter_sens G H (by rcases h with h|h; exact .inr (.inr ⟨e,h⟩); exact .inr (.inl ⟨e,h⟩))
          (fun a => a.val.1 = v ∨ a.val.2 = v)
      · have heq (G : Graph n) : marginal ε hε v (insert e G) = marginal ε hε v G := by
          simp [marginal, discLapMech, degree, filter_insert, hv]
        simp only [cost, (not_or.mp hv).1, (not_or.mp hv).2, ↓reduceIte, zero_add]
        intro G H h S _
        rcases h with rfl | rfl <;> simp [heq]
    · simp [cost, sum_add_distrib]
  intro G H h S hs
  rcases h with rfl | ⟨e, he⟩ | ⟨e, he⟩
  · exact le_mul_of_one_le_left' (by simp [Real.one_le_exp_iff, hε.le])
  · exact aux e G H (.inr he) S hs
  · exact aux e G H (.inl he) S hs

theorem degree_tail {ε : ℝ} (hε : 0 < ε) (G : Graph n) (t : ℕ) :
    degreeRelease ε hε G {z | ∃ v, (t : ℤ) < |z v - degree G v|} ≤
      n * ENNReal.ofReal (Real.exp (-(ε/2) * t)) := by
  let B (v : Fin n) := {k : ℤ | (t : ℤ) < |k - degree G v|}
  let μ := fun v => marginal ε hε v G
  let E (v : Fin n) := (Function.eval v : (Fin n → ℤ) → ℤ) ⁻¹' B v
  have h (v : Fin n) : Measure.pi μ (E v) ≤ ENNReal.ofReal (Real.exp (-(ε/2) * t)) := by
    unfold E
    rw [← Measure.map_apply (measurable_pi_apply v) (Set.to_countable _).measurableSet,
        (measurePreserving_eval μ v).map_eq]
    exact lap_tail (fun H => degree H v) G (half_pos hε) t
  refine (measure_mono (show _ ⊆ ⋃ v, E v from fun z hz => Set.mem_iUnion.mpr hz)).trans
    ((measure_iUnion_le E).trans ?_)
  rw [tsum_fintype]
  simpa [degreeRelease, μ] using sum_le_sum (s := univ) (fun v _ => h v)

abbrev Vec (n : ℕ) := Fin n → ℝ
def energy (x : Vec n) := ∑ v, x v ^ 2
def lap (G : Graph n) (x : Vec n) := ∑ e ∈ G, (x e.val.1 - x e.val.2)^2
def diag (d : Vec n) (x : Vec n) := ∑ v, d v * x v ^ 2
def deg (G : Graph n) : Vec n := fun v => degree G v

theorem deg_nn (G : Graph n) (v : Fin n) : 0 ≤ deg G v := by
  unfold deg degree
  positivity

theorem diag_eq (G : Graph n) (x : Vec n) :
    diag (deg G) x = ∑ e ∈ G, (x e.val.1 ^ 2 + x e.val.2 ^ 2) := by
  unfold diag deg degree
  simp only [Int.cast_natCast]
  simp only [← sum_boole (R := ℝ), sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  calc
    _ = ∑ v, ((if e.val.1 = v then x v ^ 2 else 0) +
              (if e.val.2 = v then x v ^ 2 else 0)) := by
      apply sum_congr rfl
      intro v _
      by_cases h : e.val.1 = v
      · subst v; simp [e.property.ne']
      · simp [h, ite_mul]
    _ = _ := by simp [sum_add_distrib]

def Orients (G : Graph n) (u w : Edge n → Fin n) :=
  ∀ e ∈ G, (u e = e.val.1 ∧ w e = e.val.2) ∨ (u e = e.val.2 ∧ w e = e.val.1)

def Load (G : Graph n) (u : Edge n → Fin n) (a : ℕ) :=
  ∀ v, (G.filter (fun e => u e = v)).card ≤ a

/-- Edges partitioned into rooted forests. Each color has at most one parent
per vertex, and rank increases strictly along parent edges. -/
def ArboricityLE (G : Graph n) (a : ℕ) :=
  ∃ (u w : Edge n → Fin n) (c : Edge n → ℕ) (r : ℕ → Fin n → ℕ),
    Orients G u w ∧ (∀ e ∈ G, c e < a) ∧ (∀ e ∈ G, r (c e) (u e) < r (c e) (w e)) ∧
    ∀ e ∈ G, ∀ f ∈ G, u e = u f → c e = c f → e = f

def MaxDegreeLE (G : Graph n) (D : ℕ) := ∀ v, degree G v ≤ D

theorem loads {G : Graph n} {a D : ℕ} (ha : ArboricityLE G a) (hd : MaxDegreeLE G D) :
    ∃ u w, Orients G u w ∧ Load G u a ∧ Load G w D := by
  obtain ⟨u,w,c,_,ho,ca,_,hc⟩ := ha
  refine ⟨u,w,ho,?_,?_⟩
  · intro v
    rw [← card_range a]
    apply card_le_card_of_injOn c (fun e he => mem_range.mpr (ca e (mem_filter.mp he).1))
    intro e he f hf h
    obtain ⟨he,h₁⟩ := mem_filter.mp he
    obtain ⟨hf,h₂⟩ := mem_filter.mp hf
    exact hc e he f hf (h₁.trans h₂.symm) h
  · intro v
    apply Int.ofNat_le.mp
    refine le_trans (Int.ofNat_le.mpr (card_le_card ?_)) (hd v)
    intro e he
    obtain ⟨he,hw⟩ := mem_filter.mp he
    apply mem_filter.mpr
    exact ⟨he, by rcases ho e he with h|h; exact .inr (h.2.symm.trans hw); exact .inl (h.2.symm.trans hw)⟩

theorem load_energy {G : Graph n} {u : Edge n → Fin n} {a : ℕ} (h : Load G u a)
    (x : Vec n) : (∑ e ∈ G, x (u e)^2) ≤ a * energy x := by
  rw [← sum_fiberwise G u, energy, mul_sum]
  apply sum_le_sum
  intro v _
  calc
    _ = ∑ _e ∈ G.filter (fun e => u e = v), x v ^ 2 := by
      exact sum_congr rfl fun e he => by rw [(mem_filter.mp he).2]
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h v) (sq_nonneg _)

theorem adjacency_bound {G : Graph n} {a D : ℕ} (ha : ArboricityLE G a)
    (hd : MaxDegreeLE G D) (x : Vec n) :
    |diag (deg G) x - lap G x| ≤ 2 * Real.sqrt (a * (D : ℝ)) * energy x := by
  obtain ⟨u,w,ho,hu,hw⟩ := loads ha hd
  have eq : diag (deg G) x - lap G x = 2 * ∑ e ∈ G, x (u e) * x (w e) := by
    rw [diag_eq, lap, ← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intro e he
    rcases ho e he with ⟨h,k⟩|⟨h,k⟩ <;> rw [h,k] <;> ring
  have hx : 0 ≤ energy x := sum_nonneg fun _ _ => sq_nonneg _
  have cs := (sum_mul_sq_le_sq_mul_sq G (fun e => x (u e)) (fun e => x (w e))).trans
    (mul_le_mul (load_energy hu x) (load_energy hw x) (by positivity) (by positivity))
  rw [eq, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity)]
  exact cs.trans_eq (by ring)
variable [NeZero n]

def avg (x : Vec n) := (∑ v, x v) / (n:ℝ)
def center (x : Vec n) : Vec n := fun v => x v - avg x
def degreeSum (d x : Vec n) := diag d (center x) + avg d * energy (center x)
def clipped (z : Fin n → ℤ) : Vec n := fun v => max (z v : ℝ) 0

theorem avg_id (x : Vec n) : n * avg x = ∑ v, x v := by
  rw [avg, mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne n : (n:ℝ) ≠ 0)]

theorem center_sum (x : Vec n) : ∑ v, center x v = 0 := by
  simp [center, sum_sub_distrib, avg_id]

theorem center_energy (x : Vec n) : energy (center x) ≤ energy x := by
  unfold energy center
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← avg_id x]
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg (avg x))]

omit [NeZero n] in
theorem center_lap (G : Graph n) (x : Vec n) : lap G (center x) = lap G x := by
  simp [lap, center]

/-- Each ordered pair contributes dᵢ/n, so the two orders give weight (dᵢ+dⱼ)/n. -/
theorem degreeSum_weights (d x : Vec n) :
    degreeSum d x = ∑ i, ∑ j, d i / n * (x i - x j)^2 := by
  let y := center x
  have row (i : Fin n) : (∑ j, d i / n * (x i - x j)^2) =
      d i * y i ^ 2 + d i / n * energy y := by
    have eq (j : Fin n) : x i - x j = y i - y j := by simp [y,center]
    simp_rw [eq, sub_sq]
    rw [← mul_sum, sum_add_distrib, sum_sub_distrib, ← mul_sum, center_sum, sum_const,
        card_univ, Fintype.card_fin, nsmul_eq_mul]
    change _ = _ + _ * (∑ j, y j ^ 2)
    field_simp [show (n:ℝ) ≠ 0 by exact_mod_cast NeZero.ne n]
    ring
  simp_rw [row]
  rw [sum_add_distrib, ← sum_mul, ← sum_div]
  rfl

theorem avg_le {d : Vec n} {b : ℝ} (h : ∀ v, d v ≤ b) : avg d ≤ b := by
  rw [avg, div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n) : (0:ℝ) < n)]
  simpa [mul_comm] using sum_le_sum (s := univ) (fun v _ => h v)

theorem deg_avg_bound {G : Graph n} {a D : ℕ} (ha : ArboricityLE G a) (hd : MaxDegreeLE G D) :
    avg (deg G) ≤ min (2 * (a:ℝ)) D := by
  obtain ⟨u,_,_,hu,_⟩ := loads ha hd
  have h := load_energy hu (fun _ => 1)
  simp [energy] at h
  have he := diag_eq G (fun _ => 1)
  simp [diag] at he
  refine le_min ?_ (avg_le fun v => by unfold deg; exact_mod_cast hd v)
  rw [avg, div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n) : (0:ℝ) < n), he]
  nlinarith

theorem degreeSum_noise {G : Graph n} {z : Fin n → ℤ} {t : ℕ}
    (h : ∀ v, |z v - degree G v| ≤ (t:ℤ)) (x : Vec n) :
    |degreeSum (clipped z) x - degreeSum (deg G) x| ≤ 2 * t * energy (center x) := by
  have herr (v : Fin n) : |clipped z v - deg G v| ≤ (t:ℝ) := by
    have hh : |(z v:ℝ) - deg G v| ≤ (t:ℝ) := by unfold deg; exact_mod_cast h v
    unfold clipped
    rw [abs_le]
    constructor
    · linarith [(abs_le.mp hh).1, le_max_left (z v:ℝ) 0]
    · exact sub_le_iff_le_add.mpr (max_le (by linarith [(abs_le.mp hh).2])
        (by linarith [deg_nn G v, Nat.cast_nonneg (α := ℝ) t]))
  have hav : |avg (clipped z) - avg (deg G)| ≤ (t:ℝ) := by
    rw [avg, avg, ← sub_div, ← sum_sub_distrib, abs_div, Nat.abs_cast,
      div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n) : (0:ℝ) < n)]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa [mul_comm] using sum_le_sum (s := univ) (fun v _ => herr v)
  have he : 0 ≤ energy (center x) := sum_nonneg fun _ _ => sq_nonneg _
  unfold degreeSum diag
  rw [add_sub_add_comm, ← sub_mul, ← sum_sub_distrib, two_mul, add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [energy, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_)
    rw [← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg (center x v))]
    exact mul_le_mul_of_nonneg_right (herr v) (sq_nonneg _)
  · rw [abs_mul, abs_of_nonneg he]
    exact mul_le_mul_of_nonneg_right hav he

omit [NeZero n] in
theorem diag_bound {d x : Vec n} {D : ℕ} (h : ∀ v, d v ≤ D) :
    diag d x ≤ D * energy x := by
  rw [energy, mul_sum]
  exact sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (h v) (sq_nonneg _)

def bias (a D : ℕ) : ℝ :=
  min (2 * D) (min (2 * (a:ℝ)) D + 2 * Real.sqrt (a * (D:ℝ)))

theorem degreeSum_bias {G : Graph n} {a D : ℕ} (ha : ArboricityLE G a) (hd : MaxDegreeLE G D)
    (x : Vec n) : |degreeSum (deg G) x - lap G x| ≤ bias a D * energy (center x) := by
  let y := center x
  have he : 0 ≤ energy y := sum_nonneg fun _ _ => sq_nonneg _
  have hav := deg_avg_bound ha hd
  have hav0 : 0 ≤ avg (deg G) := div_nonneg (sum_nonneg fun v _ => deg_nn _ v) (by positivity)
  have hdiag : diag (deg G) y ≤ D * energy y :=
    diag_bound (fun v => by unfold deg; exact_mod_cast hd v)
  rw [← center_lap G x, degreeSum, bias, min_mul_of_nonneg _ _ he]
  apply le_min
  · have hlap : lap G y ≤ 2 * diag (deg G) y := by
      rw [diag_eq, mul_sum]
      exact sum_le_sum fun e _ => by nlinarith [sq_nonneg (y e.val.1 + y e.val.2)]
    have hl0 : 0 ≤ lap G y := sum_nonneg fun _ _ => sq_nonneg _
    have hd0 : 0 ≤ diag (deg G) y := sum_nonneg fun v _ => mul_nonneg (deg_nn _ v) (sq_nonneg _)
    change |diag (deg G) y + avg (deg G) * energy y - lap G y| ≤ _
    rw [abs_le]
    constructor <;> linarith [mul_nonneg hav0 he, mul_le_mul_of_nonneg_right (le_min_iff.mp hav).2 he]
  · rw [add_mul, add_sub_right_comm, add_comm (_ * energy y)]
    refine (abs_add_le _ _).trans (add_le_add (adjacency_bound ha hd y) ?_)
    rw [abs_of_nonneg (mul_nonneg hav0 he)]
    exact mul_le_mul_of_nonneg_right hav he

def SpectralOK (G : Graph n) (z : Fin n → ℤ) (b : ℝ) :=
  ∀ x : Vec n, |degreeSum (clipped z) x - lap G x| ≤ b * energy x

def cutVec (S : Vertices n) : Vec n := fun v => if v ∈ S then 1 else 0
def CutOK (G : Graph n) (z : Fin n → ℤ) (b : ℝ) :=
  ∀ S : Vertices n, |degreeSum (clipped z) (cutVec S) - lap G (cutVec S)| ≤ b * S.card

omit [NeZero n] in
theorem SpectralOK.cuts {G : Graph n} {z : Fin n → ℤ} {b : ℝ}
    (h : SpectralOK G z b) : CutOK G z b := by
  intro S
  simpa [energy, cutVec, ite_pow, sum_boole] using h (cutVec S)

theorem spectral_utility {ε : ℝ} (hε : 0 < ε) {G : Graph n} {a D : ℕ}
    (ha : ArboricityLE G a) (hd : MaxDegreeLE G D) (t : ℕ) :
    degreeRelease ε hε G {z | ¬ (SpectralOK G z (bias a D + 2*t) ∧
        CutOK G z (bias a D + 2*t))} ≤ n * ENNReal.ofReal (Real.exp (-(ε/2) * t)) := by
  refine (measure_mono ?_).trans (degree_tail hε G t)
  intro z hz
  by_contra h
  have ht (v : Fin n) : |z v - degree G v| ≤ (t:ℤ) := le_of_not_gt fun hv => h ⟨v,hv⟩
  have hs : SpectralOK G z (bias a D + 2*t) := by
    intro x
    refine (abs_sub_le _ (degreeSum (deg G) x) _).trans
      ((add_le_add (degreeSum_noise ht x) (degreeSum_bias ha hd x)).trans ?_)
    rw [← add_mul, add_comm]
    exact mul_le_mul_of_nonneg_left (center_energy x) (by unfold bias; positivity)
  exact hz ⟨hs, hs.cuts⟩

end Spectral
section Removal

def clique (T : Vertices n) : Graph n := inside univ T

theorem mem_clique {T : Vertices n} {e : Edge n} :
    e ∈ clique T ↔ e.val.1 ∈ T ∧ e.val.2 ∈ T := by simp [clique,inside]

theorem clique_mono {T U : Vertices n} (h : T ⊆ U) : clique T ⊆ clique U :=
  fun _ he => mem_clique.mpr ⟨h (mem_clique.mp he).1, h (mem_clique.mp he).2⟩

def other (v : Fin n) (e : Edge n) := if e.val.1 = v then e.val.2 else e.val.1

theorem clique_diff (T : Vertices n) (v : Fin n) (hv : v ∉ T) :
    (clique (insert v T) \ clique T).card = T.card := by
  have pair (e : Edge n) (he : e ∈ clique (insert v T) \ clique T) :
      (e.val.1 = v ∧ e.val.2 ∈ T) ∨ (e.val.2 = v ∧ e.val.1 ∈ T) := by
    simp only [mem_sdiff,mem_clique,mem_insert] at he
    have := e.property.ne
    grind
  apply card_bij (fun e _ => other v e)
  · intro e he
    rcases pair e he with h|h <;> simp [other,h.1,h.2]; grind
  · intro e he f hf h
    apply Subtype.ext
    apply Prod.ext <;> have he' := pair e he <;> have hf' := pair f hf <;>
      have := e.property <;> have := f.property <;> unfold other at h <;> grind
  · intro w hw
    have hne : w ≠ v := by rintro rfl; contradiction
    rcases lt_or_gt_of_ne hne with h|h
    · refine ⟨⟨(w,v),h⟩, ?_, ?_⟩ <;> simp [mem_clique,other,hv,hw,hne]
    · refine ⟨⟨(v,w),h⟩, ?_, ?_⟩ <;> simp [mem_clique,other,hv,hw]

theorem clique_size (T : Vertices n) :
    2 * ((clique T).card:ℝ) = T.card * ((T.card:ℝ) - 1) := by
  induction T using Finset.induction_on with
  | empty => simp [clique,inside]
  | @insert v T hv ih =>
    have h := card_sdiff_add_card_eq_card (clique_mono (subset_insert v T))
    rw [clique_diff T v hv] at h
    rw [← h, card_insert_of_notMem hv]
    push_cast
    linarith

theorem chain_sub {G H : Graph n} (h : H ⊆ G) :
    AdjChain EdgeAdj (G \ H).card G H := by
  have aux (A : Graph n) : AdjChain EdgeAdj A.card (A ∪ H) H := by
    induction A using Finset.induction_on with
    | empty => simp; exact .refl _
    | @insert e A he ih =>
      rw [card_insert_of_notMem he, insert_union]
      exact .step (.inr (.inr ⟨e,rfl⟩)) ih
  simpa only [sdiff_union_of_subset h] using aux (G \ H)

def share (v : Fin n) (S : Vertices n) : ℝ :=
  if v ∈ S ∧ 2 ≤ S.card then 2 / (S.card:ℝ) else 0

theorem share_range (v : Fin n) (S : Vertices n) : 0 ≤ share v S ∧ share v S ≤ 1 := by
  unfold share
  split
  · rename_i h
    have h2 : (2:ℝ) ≤ S.card := by exact_mod_cast h.2
    exact ⟨by positivity, (div_le_one (by linarith)).mpr h2⟩
  · simp

theorem share_sum (T S : Vertices n) :
    ∑ v ∈ T, share v S = if 2 ≤ S.card then (T ∩ S).card * (2 / (S.card:ℝ)) else 0 := by
  by_cases h : 2 ≤ S.card
  · simp [share,h]
  · simp [share,h]

theorem density_share (T S : Vertices n) :
    density (clique T) S ≤ ((T.card:ℝ)-1)/4 * ∑ v ∈ T, share v S := by
  have eq : inside (clique T) S = clique (T ∩ S) := by
    ext e
    simp only [inside,mem_filter,mem_clique,mem_inter]
    tauto
  rw [density,eq,share_sum]
  have h := clique_size (T ∩ S)
  split
  · rename_i hs
    have hp : (0:ℝ) < S.card := by exact_mod_cast (show 0 < S.card by omega)
    have hle : ((T ∩ S).card:ℝ) ≤ T.card := by exact_mod_cast card_le_card inter_subset_left
    field_simp
    nlinarith [Nat.cast_nonneg (α := ℝ) (T ∩ S).card]
  · rename_i hs
    have := card_le_card (inter_subset_right (s₁ := T) (s₂ := S))
    have ht : (T ∩ S).card = 0 ∨ (T ∩ S).card = 1 := by omega
    rcases ht with h'|h' <;> rw [h'] at h <;> norm_num at h <;> simp [h]

def extSet {α : Type} [DecidableEq α] [Fintype α] (A : Finset (Finset α)) (U : Finset α) :=
  univ.filter fun v => v ∉ U ∧ insert v U ∈ A

theorem deletion_sum {α : Type} [DecidableEq α] [Fintype α] (A : Finset (Finset α))
    (f : Finset α → α → ℝ) :
    ∑ T ∈ A, ∑ v ∈ T, f (T.erase v) v =
    ∑ U, ∑ v ∈ extSet A U, f U v := by
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun p _ => ⟨p.1.erase p.2,p.2⟩) (fun p _ => ⟨insert p.2 p.1,p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨T,v⟩ h
    obtain ⟨hT,hv⟩ := mem_sigma.mp h
    simp [extSet,insert_erase hv,hT]
  · rintro ⟨U,v⟩ h
    simp [extSet] at h
    simp [h]
  · rintro ⟨T,v⟩ h
    simp [insert_erase (mem_sigma.mp h).2]
  · rintro ⟨U,v⟩ h
    simp [extSet] at h
    simp [h.1]
  · intros; rfl

theorem deletion_bound {α : Type} [DecidableEq α] [Fintype α] (A : Finset (Finset α))
    (f : Finset α → α → ℝ) (b : ℝ)
    (h : ∀ U, (extSet A U).Nonempty → ∑ v ∈ extSet A U, f U v ≤ (extSet A U).card * b) :
    ∑ T ∈ A, ∑ v ∈ T, f (T.erase v) v ≤ ∑ T ∈ A, ∑ _v ∈ T, b := by
  rw [deletion_sum, deletion_sum A (fun _ _ => b)]
  apply sum_le_sum
  intro U _
  rcases (extSet A U).eq_empty_or_nonempty with hU|hU
  · simp [hU]
  · simpa using h U hU

def slack (k : ℕ) (ε δ : ℝ) := (∑ j ∈ range k, Real.exp ((j:ℝ)*ε)) * δ

theorem share_integral (μ : Measure (Vertices n)) [IsProbabilityMeasure μ] (U : Vertices n) :
    (∑ v ∈ U, ∫ S, share v S ∂μ) ≤ 2 := by
  rw [← integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  refine (integral_mono Integrable.of_finite (integrable_const (2:ℝ)) ?_).trans_eq (by simp)
  intro S
  dsimp only
  rw [share_sum]
  split
  · rename_i h
    have hc : ((U ∩ S).card:ℝ) ≤ S.card := by exact_mod_cast card_le_card inter_subset_right
    have hp : (0:ℝ) < S.card := by exact_mod_cast (show 0 < S.card by omega)
    rw [← mul_div_assoc,div_le_iff₀ hp]
    linarith
  · norm_num

def layers (n k : ℕ) := powersetCard k (univ : Vertices n)

theorem layer_ext {U : Vertices n} {k : ℕ} (h : (extSet (layers n (k+1)) U).Nonempty) :
    (extSet (layers n (k+1)) U).card = n-k := by
  obtain ⟨v,hv⟩ := h
  simp [extSet,layers] at hv
  have hc : U.card = k := by simpa [card_insert_of_notMem hv.1] using hv.2
  have he : extSet (layers n (k+1)) U = univ \ U := by
    ext w
    by_cases hw : w ∈ U <;> simp [extSet,layers,hw,card_insert_of_notMem,hc]
  rw [he,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hc]

variable {M : Graph n → Measure (Vertices n)} {ε δ : ℝ}

theorem removal_step (h : ProbApproxDP M EdgeAdj ε δ) (k : ℕ) (T : Vertices n)
    (hc : T.card = k+1) (v : Fin n) (hv : v ∈ T) :
    (∫ S, share v S ∂M (clique T)) ≤ Real.exp (k*ε) *
      (∫ S, share v S ∂M (clique (T.erase v))) + slack k ε δ := by
  have := h.1
  have chain := chain_sub (clique_mono (erase_subset v T))
  have he := clique_diff (T.erase v) v (notMem_erase _ _)
  rw [insert_erase hv,card_erase_of_mem hv,hc,Nat.add_sub_cancel] at he
  rw [he] at chain
  exact integral_le_of_approxDP_pair
    (mul_nonneg (sum_nonneg fun _ _ => Real.exp_nonneg _) h.2.2.1)
    (h.2.2.2.group_privacy h.2.2.1 k _ _ chain) Measurable.of_discrete
    (fun S => (share_range v S).1) (fun S => (share_range v S).2)

theorem one_vertex_removal (h : ProbApproxDP M EdgeAdj ε δ) (k : ℕ) (hk : k < n) :
    (∑ T ∈ layers n (k+1), ∫ S, density (clique T) S ∂M (clique T)) ≤
      (layers n (k+1)).card * (((k:ℝ)+1)*k/2 *
        (Real.exp (k*ε) / (n-k:ℕ) + slack k ε δ / 2)) := by
  have := h.1
  let f (U : Vertices n) (v : Fin n) := Real.exp (k*ε) *
    (∫ S, share v S ∂M (clique U)) + slack k ε δ
  let b := Real.exp (k*ε) * (2 / (n-k:ℕ)) + slack k ε δ
  let A := layers n (k+1)
  have he (U : Vertices n) (hu : (extSet A U).Nonempty) :
      ∑ v ∈ extSet A U, f U v ≤ (extSet A U).card * b := by
    unfold f b
    rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,layer_ext hu,mul_add]
    have hn : ((n-k:ℕ):ℝ) ≠ 0 := by exact_mod_cast (Nat.sub_pos_of_lt hk).ne'
    rw [mul_left_comm _ (Real.exp _),mul_div_cancel₀ _ hn]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (share_integral _ _) (Real.exp_nonneg _)) _
  have hc (T : Vertices n) (ht : T ∈ A) := (mem_powersetCard.mp ht).2
  calc
    _ ≤ (k:ℝ)/4 * ∑ T ∈ A, ∑ v ∈ T, f (T.erase v) v := by
      rw [mul_sum]
      apply sum_le_sum
      intro T ht
      refine (integral_mono Integrable.of_finite Integrable.of_finite (density_share T)).trans ?_
      rw [integral_const_mul,integral_finsetSum _ (fun _ _ => Integrable.of_finite),hc T ht]
      push_cast
      rw [add_sub_cancel_right]
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum fun v hv => removal_step h k T (hc T ht) v hv) (by positivity)
    _ ≤ (k:ℝ)/4 * ∑ T ∈ A, ∑ _v ∈ T, b :=
      mul_le_mul_of_nonneg_left (deletion_bound A f b he) (by positivity)
    _ = _ := by
      have hh : ∑ T ∈ A, ∑ _v ∈ T, b = ∑ _T ∈ A, ((k:ℝ)+1)*b :=
        sum_congr rfl fun T ht => by rw [sum_const,nsmul_eq_mul,hc T ht]; push_cast; rfl
      rw [hh,sum_const,nsmul_eq_mul]
      unfold A b
      ring

theorem density_lower (h : ProbApproxDP M EdgeAdj ε δ) (k : ℕ) (hk : k < n)
    (α β : ℝ) (acc : ∀ G S, S.Nonempty → density G S / α - β ≤ ∫ U, density G U ∂M G) :
    (k:ℝ)/2 * (1/α - ((k:ℝ)+1) * Real.exp (k*ε) / (n-k:ℕ) -
      ((k:ℝ)+1)*slack k ε δ / 2) ≤ β := by
  let A := layers n (k+1)
  have hp : (0:ℝ) < A.card := by
    exact_mod_cast card_pos.mpr (powersetCard_nonempty.mpr (by simp [hk]))
  have hacc (T : Vertices n) (ht : T ∈ A) :
      (k:ℝ)/2/α - β ≤ ∫ U, density (clique T) U ∂M (clique T) := by
    have hc := (mem_powersetCard.mp ht).2
    have ht' : (0:ℝ) < T.card := by rw [hc]; positivity
    have eq : density (clique T) T = k/2 := by
      have he : inside (clique T) T = clique T := by ext; simp [inside,mem_clique]
      rw [density,he,div_eq_iff ht'.ne']
      have hs := clique_size T
      rw [hc] at hs ⊢
      push_cast at *
      linarith
    rw [← eq]
    exact acc _ _ (card_pos.mp (by omega))
  have hl := (sum_le_sum hacc).trans (one_vertex_removal h k hk)
  rw [sum_const,nsmul_eq_mul] at hl
  have := (mul_le_mul_iff_right₀ hp).mp hl
  simp only [div_eq_mul_inv] at this ⊢
  linarith

end Removal

section Kernels

def free (G : Graph n) := univ.filter fun v => degree G v = 0

theorem degree_insert {G : Graph n} {e : Edge n} (he : e ∉ G) (v : Fin n) :
    degree (insert e G) v = degree G v + if e.val.1 = v ∨ e.val.2 = v then 1 else 0 := by
  unfold degree
  rw [filter_insert]
  split
  · rw [card_insert_of_notMem (by simp [he])]
    simp
  · simp

theorem inc_iff {G : Graph n} {e : Edge n} (he : e ∉ G) :
    IsMatching (insert e G) ↔ IsMatching G ∧ e ∈ clique (free G) := by
  simp only [IsMatching,degree_insert he,mem_clique,free,mem_filter,mem_univ,true_and]
  constructor
  · intro h
    have h₁ := h e.val.1
    have h₂ := h e.val.2
    simp at h₁ h₂
    have hn (v : Fin n) : 0 ≤ degree G v := by unfold degree; positivity
    exact ⟨fun v => by specialize h v; split at h <;> omega,
      by have := hn e.val.1; omega, by have := hn e.val.2; omega⟩
  · rintro ⟨h,h₁,h₂⟩ v
    split
    · rename_i hv
      rcases hv with rfl|rfl <;> simp [h₁,h₂]
    · simpa using h v

theorem free_size {G : Graph n} (h : IsMatching G) : (free G).card + 2 * G.card = n := by
  have he := diag_eq G (fun _ => 1)
  simp [diag,deg] at he
  have hf : ((free G).card:ℝ) + ∑ v, (degree G v:ℝ) = n := by
    unfold free
    rw [← sum_boole (R := ℝ), ← sum_add_distrib]
    have eq (v : Fin n) : (if degree G v = 0 then (1:ℝ) else 0) + degree G v = 1 := by
      have hv := h v
      have hn : 0 ≤ degree G v := by unfold degree; positivity
      by_cases hz : degree G v = 0
      · simp [hz]
      · simp [show degree G v = 1 by omega]
    simp [eq]
  have : ((free G).card:ℝ) + 2 * G.card = n := by linarith
  exact_mod_cast this

def matchings (n k : ℕ) : Finset (Graph n) :=
  (powersetCard k univ).filter (fun G => ∀ v, degree G v ≤ 1)

theorem mem_matchings {G : Graph n} {k : ℕ} :
    G ∈ matchings n k ↔ G.card = k ∧ IsMatching G := by simp [matchings,IsMatching]

theorem matching_ext {G : Graph n} {k : ℕ} (h : (extSet (matchings n (k+1)) G).Nonempty) :
    G.card = k ∧ IsMatching G ∧ extSet (matchings n (k+1)) G = clique (free G) := by
  obtain ⟨e,he⟩ := h
  simp only [extSet,mem_filter,mem_univ,true_and,mem_matchings] at he
  have hm := ((inc_iff he.1).mp he.2.2).1
  have hc : G.card = k := by simpa [card_insert_of_notMem he.1] using he.2.1
  refine ⟨hc,hm,?_⟩
  ext f
  simp only [extSet,mem_filter,mem_univ,true_and,mem_matchings]
  by_cases hf : f ∈ G
  · have hn : f.val.1 ∉ free G := by
      have hpos : 0 < (G.filter (fun a => a.val.1 = f.val.1 ∨ a.val.2 = f.val.1)).card :=
        card_pos.mpr ⟨f,by simp [hf]⟩
      intro hh
      have hz := (mem_filter.mp hh).2
      unfold degree at hz
      omega
    simp [hf,mem_clique,hn]
  · simp [hf,card_insert_of_notMem,inc_iff hf,hm,hc]

theorem inside_bound {G : Graph n} {b : ℕ} (h : MaxDegreeLE G b) (T : Vertices n) :
    2 * ((clique T ∩ G).card:ℝ) ≤ b * (T.card:ℝ) := by
  have hb : diag (deg G) (cutVec T) ≤ b * (T.card:ℝ) := by
    simpa [energy,cutVec,ite_pow] using
      (diag_bound (d := deg G) (x := cutVec T) (D := b) fun v => by unfold deg; exact_mod_cast h v)
  rw [diag_eq] at hb
  have eq : clique T ∩ G = G.filter (fun e => e.val.1 ∈ T ∧ e.val.2 ∈ T) := by
    ext; simp [mem_clique,and_comm]
  rw [eq,← sum_boole (R := ℝ),mul_sum]
  refine le_trans (sum_le_sum ?_) hb
  intro e _
  unfold cutVec
  split
  · rename_i h
    norm_num [h.1,h.2]
  · simp only [mul_zero]; positivity

variable {Ω : Type} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {M : Graph n → Measure Ω} {ε δ : ℝ}

def overlap (G H : Graph n) : ℝ := (G ∩ H).card

theorem kernel_bound (h : ProbApproxDP M EdgeAdj ε δ) (out : Ω → Graph n)
    (k : ℕ) (p : ℝ)
    (cap : ∀ T : Vertices n, T.card = n - 2*k → ∀ y, overlap (clique T) (out y) ≤
      (clique T).card * p) :
    (∑ G ∈ matchings n (k+1), ∫ y, overlap G (out y) ∂M G) ≤
      (matchings n (k+1)).card * (((k:ℝ)+1) * (Real.exp ε * p + δ)) := by
  have := h.1
  let f (e : Edge n) (y : Ω) : ℝ := if e ∈ out y then 1 else 0
  let q (G : Graph n) (e : Edge n) := Real.exp ε * (∫ y, f e y ∂M G) + δ
  let A := matchings n (k+1)
  have he (G H : Graph n) : (∑ e ∈ H, ∫ y, f e y ∂M G) = ∫ y, overlap H (out y) ∂M G := by
    rw [← integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
    simp [f,overlap]
  have hc (U : Graph n) (hu : (extSet A U).Nonempty) :
      ∑ e ∈ extSet A U, q U e ≤ (extSet A U).card * (Real.exp ε * p + δ) := by
    obtain ⟨hk,hm,hu'⟩ := matching_ext hu
    have hs := free_size hm
    have hb := integral_mono (μ := M U) Integrable.of_finite (integrable_const _)
      (cap (free U) (by omega))
    rw [integral_const,probReal_univ,one_smul] at hb
    unfold q A
    rw [hu',sum_add_distrib,← mul_sum,he,sum_const,nsmul_eq_mul,mul_add,
      mul_left_comm _ (Real.exp _)]
    exact add_le_add_left (mul_le_mul_of_nonneg_left hb (Real.exp_nonneg _)) _
  calc
    _ ≤ ∑ G ∈ A, ∑ e ∈ G, q (G.erase e) e := by
      apply sum_le_sum
      intro G _
      rw [← he]
      apply sum_le_sum
      intro e he'
      exact integral_le_of_approxDP_pair h.2.2.1
        (h.2.2.2 G (G.erase e) (.inr (.inr ⟨e,(insert_erase he').symm⟩)))
        Measurable.of_discrete (by intro y; unfold f; split <;> norm_num)
        (by intro y; unfold f; split <;> norm_num)
    _ ≤ _ := by
      refine (deletion_bound A q _ hc).trans_eq ?_
      rw [← nsmul_eq_mul,← sum_const]
      apply sum_congr rfl
      intro G hG
      rw [sum_const,nsmul_eq_mul,(mem_matchings.mp hG).1]
      push_cast
      rfl

theorem kernel_degree (h : ProbApproxDP M EdgeAdj ε δ) (out : Ω → Graph n)
    (k b : ℕ) (hk : 2*(k+1) ≤ n) (hb : ∀ y, MaxDegreeLE (out y) b) :
    (∑ G ∈ matchings n (k+1), ∫ y, overlap G (out y) ∂M G) ≤
      (matchings n (k+1)).card * (((k:ℝ)+1) *
        (Real.exp ε * (b / ((n-2*k:ℕ) - (1:ℝ))) + δ)) := by
  apply kernel_bound h
  intro T ht y
  rw [← ht,← mul_div_assoc]
  have hp : (1:ℝ) < T.card := by exact_mod_cast (show 1 < T.card by omega)
  rw [le_div_iff₀ (by linarith : 0 < (T.card:ℝ)-1)]
  unfold overlap
  nlinarith [mul_le_mul_of_nonneg_right (inside_bound (hb y) T) (sub_nonneg.mpr hp.le),
    congrArg (fun z : ℝ => z*b) (clique_size T)]

theorem kernel_size (h : ProbApproxDP M EdgeAdj ε δ) (out : Ω → Graph n)
    (k s : ℕ) (hk : 2*(k+1) ≤ n) (hs : ∀ y, (out y).card ≤ s) :
    (∑ G ∈ matchings n (k+1), ∫ y, overlap G (out y) ∂M G) ≤
      (matchings n (k+1)).card * (((k:ℝ)+1) *
        (Real.exp ε * (s / (((n-2*k:ℕ):ℝ) * ((n-2*k:ℕ) - (1:ℝ))/2)) + δ)) := by
  apply kernel_bound h
  intro T ht y
  have hp : (1:ℝ) < T.card := by exact_mod_cast (show 1 < T.card by omega)
  have he := clique_size T
  have hh : 0 < ((clique T).card:ℝ) := by nlinarith
  rw [← ht,← he,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),mul_div_cancel₀ _ hh.ne']
  unfold overlap
  exact_mod_cast (card_le_card inter_subset_right).trans (hs y)

end Kernels

section Stars

def star (v : Fin n) (T : Vertices n) := clique (insert v T) \ clique T

theorem star_pair {v : Fin n} {T : Vertices n} (_hv : v ∉ T)
    {e : Edge n} (he : e ∈ star v T) :
    (e.val.1 = v ∧ e.val.2 ∈ T) ∨ (e.val.2 = v ∧ e.val.1 ∈ T) := by
  simp only [star,mem_sdiff,mem_clique,mem_insert] at he
  have := e.property.ne
  grind

theorem star_forest {v : Fin n} {T : Vertices n} (hv : v ∉ T) :
    ArboricityLE (star v T) 1 := by
  refine ⟨other v, fun _ => v, fun _ => 0, fun _ i => if i = v then 1 else 0, ?_,
    fun _ _ => Nat.zero_lt_one, ?_, ?_⟩
  · intro e he
    have := star_pair hv he
    unfold other
    grind
  · intro e he
    have := star_pair hv he
    unfold other
    grind
  · intro e he f hf h _
    have := star_pair hv he
    have := star_pair hv hf
    have := e.property
    have := f.property
    unfold other at h
    apply Subtype.ext
    apply Prod.ext <;> grind

theorem degree_le_edges (G : Graph n) (v : Fin n) : degree G v ≤ G.card :=
  Int.ofNat_le.mpr (card_filter_le _ _)

theorem star_center {v : Fin n} {T : Vertices n} (hv : v ∉ T) :
    degree (star v T) v = T.card := by
  have eq : (star v T).filter (fun e => e.val.1 = v ∨ e.val.2 = v) = star v T := by
    apply filter_true_of_mem
    intro e he
    exact (star_pair hv he).imp And.left And.left
  rw [degree,eq,star,clique_diff _ _ hv]

theorem star_leaf {v w : Fin n} {T : Vertices n} (hv : v ∉ T) (hw : w ≠ v) :
    degree (star v T) w ≤ 1 := by
  unfold degree
  norm_cast
  apply card_le_one.mpr
  intro e he f hf
  have := star_pair hv (mem_filter.mp he).1
  have := star_pair hv (mem_filter.mp hf).1
  have := (mem_filter.mp he).2
  have := (mem_filter.mp hf).2
  have := e.property
  have := f.property
  apply Subtype.ext
  apply Prod.ext <;> grind

theorem singleton_cut (G : Graph n) (v : Fin n) :
    lap G (cutVec {v}) = deg G v := by
  unfold lap deg degree
  rw [Int.cast_natCast,← sum_boole (R := ℝ)]
  apply sum_congr rfl
  intro e _
  by_cases h : e.val.1 = v
  · subst v; simp [cutVec,e.property.ne']
  · by_cases h' : e.val.2 = v <;> norm_num [cutVec,h,h']

def Sparse (G : Graph n) (d : ℕ) := ArboricityLE G 1 ∧ MaxDegreeLE G d

theorem stars_exist (d : ℕ) (hd : d < n) (v : Fin n) :
    ∃ G : Graph n, Sparse G d ∧ G.card = d ∧ degree G v = d ∧
      ∀ w, w ≠ v → degree G w ≤ 1 := by
  obtain ⟨T,ht,hc⟩ := exists_subset_card_eq
    (s := (univ : Vertices n).erase v) (n := d) (by simp; omega)
  have hv : v ∉ T := fun h => notMem_erase v univ (ht h)
  have he : (star v T).card = d := (clique_diff T v hv).trans hc
  exact ⟨star v T,⟨star_forest hv, fun w => (degree_le_edges _ w).trans (by rw [he])⟩,
    he, by rw [star_center hv,hc], fun _ hw => star_leaf hv hw⟩

variable {Ω : Type} [MeasurableSpace Ω] {M : Graph n → Measure Ω} {ε δ : ℝ}

/-- The output may be any object that estimates all singleton cuts. -/
theorem star_packing (h : ProbApproxDP M EdgeAdj ε δ) (d : ℕ) (hd : d < n) (hd' : 2 < d)
    (readout : Ω → Vec n) (hm : ∀ i, Measurable (fun y => readout y i)) (η : ℝ)
    (acc : ∀ G, Sparse G d → ENNReal.ofReal (1-η) ≤
      M G {y | ∀ i, |readout y i - deg G i| ≤ (d:ℝ)/4}) :
    n * (1-η-slack d ε δ) ≤ Real.exp (d*ε) := by
  have := h.1
  choose F hf hc hdeg hleaf using stars_exist d hd
  let E (v : Fin n) := {y : Ω | 3*(d:ℝ)/4 ≤ readout y v} ∩
    ⋂ w : Fin n, ⋂ _ : w ≠ v, {y : Ω | readout y w < 3*(d:ℝ)/4}
  have chain (v) : AdjChain EdgeAdj d (F v) ∅ := by
    simpa only [hc] using chain_empty (F v)
  have hm' (v) : MeasurableSet (E v) := (measurableSet_le measurable_const (hm v)).inter
    (MeasurableSet.iInter fun w => MeasurableSet.iInter fun _ => measurableSet_lt (hm w) measurable_const)
  have dis : Pairwise fun i j => Disjoint (E i) (E j) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro y hi hj
    exact not_lt_of_ge (show 3*(d:ℝ)/4 ≤ readout y i from hi.1) (Set.mem_iInter.mp (Set.mem_iInter.mp hj.2 i) hij)
  have hs (v) : ENNReal.ofReal (1-η) ≤ M (F v) (E v) := by
    refine (acc _ (hf v)).trans (measure_mono ?_)
    intro y hy
    constructor
    · have he : deg (F v) v = d := by unfold deg; exact_mod_cast hdeg v
      change _ ≤ readout y v
      linarith [(abs_le.mp (hy v)).1]
    · refine Set.mem_iInter.mpr fun w => Set.mem_iInter.mpr fun hw => ?_
      have he : deg (F v) w ≤ 1 := by unfold deg; exact_mod_cast hleaf v w hw
      have hh : (2:ℝ) < d := by exact_mod_cast hd'
      change readout y w < _
      linarith [(abs_le.mp (hy w)).2]
  simpa only [Fintype.card_fin,slack] using
    packing_lower_bound_approxDP h.2.2.2 h.2.2.1 ∅ d F chain E hm' dis hs

theorem spectral_cut_lower (h : ProbApproxDP M EdgeAdj ε δ) (d : ℕ) (hd : d < n) (hd' : 2 < d)
    (Q : Ω → Vec n → ℝ) (hm : ∀ x, Measurable (fun y => Q y x)) (η b : ℝ)
    (small : Real.exp (d*ε) < n * (1-η-slack d ε δ))
    (acc : ∀ G, Sparse G d → ENNReal.ofReal (1-η) ≤ M G
      {y | (∀ x, |Q y x - lap G x| ≤ b * energy x) ∨
           (∀ S, |Q y (cutVec S) - lap G (cutVec S)| ≤ b)}) :
    (d:ℝ)/4 < b := by
  by_contra! hb
  apply small.not_ge
  refine star_packing h d hd hd' (fun y i => Q y (cutVec {i})) (fun i => hm _) η ?_
  intro G hg
  refine (acc G hg).trans (measure_mono ?_)
  intro y hy i
  rw [← singleton_cut]
  apply le_trans _ hb
  rcases hy with hs|hs
  · simpa [energy,cutVec,ite_pow] using hs (cutVec {i})
  · exact hs {i}

end Stars

section Binary

variable {Ω : Type} [MeasurableSpace Ω] {M : Graph n → Measure Ω} {ε δ : ℝ}

theorem bit_gap_general {P : Graph n → Graph n → Prop} (h : ProbApproxDP M P ε δ)
    {G H : Graph n} (hg : P G H) (hg' : P H G)
    (f : Ω → ℝ) (hf : Measurable f) (hr : ∀ y, f y ∈ Set.Icc (0:ℝ) 1) :
    ((∫ y, f y ∂M G) + (1 - ∫ y, f y ∂M H))/2 ≥ (1-δ)/(Real.exp ε+1) := by
  have := h.1
  have hu := integral_le_of_approxDP_pair h.2.2.1 (h.2.2.2 H G hg') hf
    (fun y => (hr y).1) (fun y => (hr y).2)
  have hc := integral_le_of_approxDP_pair h.2.2.1 (h.2.2.2 G H hg) (measurable_const.sub hf)
    (fun y => sub_nonneg.mpr (hr y).2) (fun y => sub_le_self 1 (hr y).1)
  have hi (A : Graph n) : Integrable f (M A) := by
    refine (integrable_const (μ := M A) (1:ℝ)).mono hf.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    simp [Real.norm_eq_abs,abs_of_nonneg (hr y).1,(hr y).2]
  simp only [Pi.sub_apply] at hc
  rw [integral_sub (integrable_const _) (hi G),integral_sub (integrable_const _) (hi H)] at hc
  simp at hc
  rw [ge_iff_le,div_le_iff₀ (by positivity : 0 < Real.exp ε+1)]
  linarith

theorem bit_gap (h : ProbApproxDP M EdgeAdj ε δ) {G H : Graph n} (hg : EdgeAdj G H)
    (f : Ω → ℝ) (hf : Measurable f) (hr : ∀ y, f y ∈ Set.Icc (0:ℝ) 1) :
    ((∫ y, f y ∂M G) + (1 - ∫ y, f y ∂M H))/2 ≥ (1-δ)/(Real.exp ε+1) :=
  bit_gap_general h hg hg.symm f hf hr

theorem bernoulli_correlation (h : ProbApproxDP M EdgeAdj ε δ) {G H : Graph n} (hg : EdgeAdj G H)
    (f : Ω → ℝ) (hf : Measurable f) (hr : ∀ y, f y ∈ Set.Icc (0:ℝ) 1)
    (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    let q₀ := ∫ y, f y ∂M G
    let q₁ := ∫ y, f y ∂M H
    p*(1-p)*(q₁-q₀) ≤ p*(1-p)*((Real.exp ε-1)*(p*q₁+(1-p)*q₀)+δ) := by
  have := h.1
  have hu := integral_le_of_approxDP_pair h.2.2.1 (h.2.2.2 H G hg.symm) hf
    (fun y => (hr y).1) (fun y => (hr y).2)
  intro q₀ q₁
  have he := sub_nonneg.mpr (Real.one_le_exp_iff.mpr h.2.1)
  have hn : 0 ≤ q₀ := integral_nonneg fun y => (hr y).1
  have hn' : 0 ≤ q₁ := integral_nonneg fun y => (hr y).1
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hp.1 (sub_nonneg.mpr hp.2))
  rcases le_total q₁ q₀ with hl|hl
  · exact (sub_nonpos.mpr hl).trans (add_nonneg (mul_nonneg he
      (add_nonneg (mul_nonneg hp.1 hn') (mul_nonneg (sub_nonneg.mpr hp.2) hn))) h.2.2.1)
  · have hh : q₁ - q₀ ≤ (Real.exp ε - 1)*q₀ + δ := by unfold q₁ q₀; linarith
    exact hh.trans (add_le_add_left (mul_le_mul_of_nonneg_left
      (by nlinarith [mul_nonneg hp.1 (sub_nonneg.mpr hl)]) he) _)

theorem matching_lower {P : Graph n → Measure ℤ} (h : ProbApproxDP P EdgeAdj ε δ)
    (G : Graph n) (hg : IsMatching G) (t : ℕ) (ht : 2*t < G.card) :
    1 ≤ (P G).real {z | (t:ℤ) < |z - nu G|} +
      Real.exp (G.card*ε) * (P ∅).real {z | (t:ℤ) < |z - nu (∅ : Graph n)|} + slack G.card ε δ := by
  have := h.1
  let A := {z : ℤ | (t:ℤ) < |z - nu G|}
  let B := {z : ℤ | (t:ℤ) < |z - nu (∅ : Graph n)|}
  have sub : Aᶜ ⊆ B := by
    have he := nu_le (∅ : Graph n)
    have hG := nu_ge (Subset.refl G) hg
    rw [card_empty] at he
    intro z hz
    change ¬ (t:ℤ) < |z - nu G| at hz
    change (t:ℤ) < |z - nu (∅ : Graph n)|
    rw [not_lt,abs_le] at hz
    rw [lt_abs]
    omega
  have hm : MeasurableSet A := .of_discrete
  have hh := h.2.2.2.group_privacy h.2.2.1 G.card G ∅ (chain_empty G) Aᶜ hm.compl
  have hs : 0 ≤ slack G.card ε δ :=
    mul_nonneg (sum_nonneg fun _ _ => Real.exp_nonneg _) h.2.2.1
  have hh' : (P G).real Aᶜ ≤ Real.exp (G.card*ε)*(P ∅).real Aᶜ + slack G.card ε δ := by
    have hr := ENNReal.toReal_mono (by finiteness) hh
    unfold slack at hs
    rw [ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.exp_nonneg _),ENNReal.toReal_ofReal hs] at hr
    exact hr
  rw [measureReal_compl hm,probReal_univ] at hh'
  change 1 ≤ (P G).real A + Real.exp _ * (P ∅).real B + _
  linarith [mul_le_mul_of_nonneg_left (measureReal_mono (μ := P ∅) sub)
    (Real.exp_nonneg (G.card*ε))]
end Binary

theorem relax {Ω : Type} [MeasurableSpace Ω] {M : Graph n → Measure Ω} {ε δ : ℝ}
    (h : ProbPureDP M EdgeAdj ε) (hδ : 0 ≤ δ) : ProbApproxDP M EdgeAdj ε δ :=
  ⟨h.1,h.2.1,hδ,h.2.2.approxDP⟩

theorem dense_log [NeZero n] {ε γ : ℝ} (he : 0 < ε) (hg : 0 < γ) (hg' : γ ≤ 1) (G : Graph n) :
    denseRelease ε G {S | S = ∅ ∨ density G S ≤ optScore best G -
      6 * Real.log (2*n/γ) / ε} ≤ ENNReal.ofReal γ := by
  let L := Real.log (2*n/γ)
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have h : n * Real.exp (-L) = γ/2 := by
    rw [Real.exp_neg,Real.exp_log (by positivity : (0:ℝ) < 2*n/γ)]
    field_simp
  have h₁ : ε * (2*L/ε)/2 = L := by field_simp
  have h₂ : ε * (4*L/ε)/4 = L := by field_simp
  have hu := dense_utility he.le G (2*L/ε) (4*L/ε) (by rw [h₂,h]; linarith)
  rw [h₁,h₂,h,← ENNReal.ofReal_add (by positivity) (by positivity), add_halves,
    show 2*L/ε + 4*L/ε = 6*L/ε by ring] at hu
  exact hu

theorem lap_exact {α : Type} (q : α → ℤ) (x : α) {ε : ℝ} (he : 0 < ε) :
    (discLapMech q 1 (by decide) ε he x).toMeasure {z | z ≠ q x} ≤
      ENNReal.ofReal (2 / (ε+1)) := by
  unfold discLapMech
  rw [PMF.toMeasure_map_apply _ _ _ Measurable.of_discrete (Set.to_countable _).measurableSet]
  have h := discLapPMF_tail_eq he 0
  have heq : (fun z => q x + z) ⁻¹' {z | z ≠ q x} = {k : ℤ | ((0:ℕ):ℤ) < |k|} := by
    ext; simp [abs_pos]
  rw [heq]
  simp only [Nat.cast_one,div_one]
  rw [h]
  apply ENNReal.ofReal_le_ofReal
  rw [pow_one]
  refine (div_le_self (by positivity) (by linarith [Real.exp_pos (-ε)])).trans ?_
  rw [Real.exp_neg,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (Real.add_one_le_exp ε)

section SpecAuditWitnesses

def e01 : Edge 4 := ⟨(0,1), by decide⟩
def e23 : Edge 4 := ⟨(2,3), by decide⟩
def pairGraph : Graph 4 := {e01,e23}
def lone : Graph 4 := {e01}

theorem pair_nu : nu pairGraph = 2 := by
  have hm : IsMatching pairGraph := by unfold IsMatching; decide
  exact le_antisymm ((nu_le _).trans (by decide))
    (le_trans (by decide : 2 ≤ pairGraph.card) (nu_ge (Subset.refl _) hm))

theorem matching_witness :
    ProbPureDP (matchingRelease (n := 4) 10 (by norm_num)) EdgeAdj 10 ∧
    nu pairGraph = 2 ∧
    matchingRelease 10 (by norm_num) pairGraph {z | z ≠ 2} ≤ ENNReal.ofReal (2/11) := by
  refine ⟨matching_private _, pair_nu, ?_⟩
  have h := lap_exact (fun G : Graph 4 => (nu G:ℤ)) pairGraph (by norm_num : (0:ℝ) < 10)
  rw [pair_nu] at h
  norm_num at h
  exact h

theorem matching_lower_witness {P : Graph 4 → Measure ℤ}
    (h : ProbApproxDP P EdgeAdj 0 0) :
    1 ≤ (P pairGraph).real {z | z ≠ 2} + (P ∅).real {z | z ≠ 0} := by
  have h0 : nu (∅ : Graph 4) = 0 := Nat.eq_zero_of_le_zero (nu_le _)
  simpa [pair_nu,h0,slack,abs_pos,sub_ne_zero] using
    matching_lower h pairGraph (by unfold IsMatching; decide) 0 (by decide)

theorem density_witness :
    ProbPureDP (denseRelease (n := 4) 960) EdgeAdj 960 ∧
    density lone univ = 1/4 ∧ density lone ∅ = 0 ∧
    denseRelease 960 lone {S | density lone S ≤ 1/3} ≤ ENNReal.ofReal (8/21) := by
  have hu : (inside lone univ).card = 1 := by decide
  have hp : (inside lone {0,1}).card = 1 := by decide
  refine ⟨dense_private (by norm_num), by norm_num [density,hu], by simp [density], ?_⟩
  have ho := density_le_opt lone {0,1} (by simp)
  have hc : ({0,1} : Vertices 4).card = 2 := by decide
  rw [density,hp,hc] at ho
  norm_num at ho
  have hh : 4 * Real.exp (-20) ≤ 4/21 := by
    rw [Real.exp_neg,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (by linarith [Real.add_one_le_exp 20])
  have ht := dense_utility (by norm_num : (0:ℝ) ≤ 960) lone (1/24) (1/12)
    (by norm_num; linarith)
  refine (measure_mono ?_).trans (ht.trans ?_)
  · intro S hs
    right
    change density lone S ≤ 1/3 at hs
    linarith
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    norm_num
    linarith

theorem density_lower_witness {M : Graph 9 → Measure (Vertices 9)} {β : ℝ}
    (h : ProbApproxDP M EdgeAdj 0 0)
    (acc : ∀ G S, S.Nonempty → density G S - β ≤ ∫ U, density G U ∂M G) :
    3/8 ≤ β := by
  have hh := density_lower h 1 (by decide) 1 β (by simpa using acc)
  norm_num [slack] at hh
  exact hh

def single : Graph 2 := {⟨(0,1), by decide⟩}

theorem spectral_witness :
    ProbApproxDP (degreeRelease (n := 2) 40 (by norm_num)) EdgeAdj 40 0 ∧
    lap single (cutVec {0}) = 1 ∧
    degreeRelease 40 (by norm_num) single {z | ¬ SpectralOK single z 0} ≤
      ENNReal.ofReal (4/21) := by
  refine ⟨relax (degree_private _) le_rfl, ?_, ?_⟩
  · rw [singleton_cut,deg,show degree single 0 = 1 by decide]; norm_num
  let E (v : Fin 2) := {z : Fin 2 → ℤ | z v ≠ degree single v}
  have bound (v : Fin 2) : degreeRelease 40 (by norm_num) single (E v) ≤ ENNReal.ofReal (2/21) := by
    let B := {z : ℤ | z ≠ degree single v}
    let μ := fun i => marginal 40 (by norm_num) i single
    change Measure.pi μ (Function.eval v ⁻¹' B) ≤ _
    rw [← Measure.map_apply (measurable_pi_apply v) (Set.to_countable _).measurableSet,
        (measurePreserving_eval μ v).map_eq]
    have h := lap_exact (fun G => degree G v) single (by norm_num : (0:ℝ) < 40/2)
    rw [show (40:ℝ)/2 + 1 = 21 by norm_num] at h
    exact h
  refine (measure_mono ?_).trans ((measure_union_le (E 0) (E 1)).trans
    ((add_le_add (bound 0) (bound 1)).trans ?_))
  · intro z hz
    by_contra hn
    have h0 : z 0 = 1 := (not_ne_iff.mp (not_or.mp hn).1).trans (by decide : degree single 0 = 1)
    have h1 : z 1 = 1 := (not_ne_iff.mp (not_or.mp hn).2).trans (by decide : degree single 1 = 1)
    apply hz
    intro x
    rw [degreeSum_weights]
    norm_num [Fin.sum_univ_two,clipped,h0,h1,lap,single]
    ring_nf
  · rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num

theorem zero_rejected (ε δ : ℝ) :
    ¬ ProbApproxDP (fun _ : Graph n => (0 : Measure (Graph n))) EdgeAdj ε δ := by
  intro h
  have hh := (h.1 ∅).measure_univ
  simp at hh

theorem exact_rejected (ε : ℝ) {δ : ℝ} (hd : δ < 1) :
    ¬ ProbApproxDP (fun G : Graph 4 => Measure.dirac G) EdgeAdj ε δ :=
  fun h => deterministic_not_approxDP (f := id) (show EdgeAdj lone ∅ from
    .inr (.inr ⟨e01,rfl⟩)) (by simp [lone]) ε hd h.2.2.2

theorem input_independent_rejected (P : Graph 2 → Measure (Graph 2))
    (hp : ∀ G, IsProbabilityMeasure (P G)) (hi : ∀ G H, P G = P H) :
    ¬ ∀ G, 1/2 < (P G).real {H | |lap H (cutVec {0}) - lap G (cutVec {0})| < 1/2} := by
  intro h
  let A (G : Graph 2) := {H : Graph 2 | |lap H (cutVec {0}) - lap G (cutVec {0})| < 1/2}
  have dis : Disjoint (A single) (A ∅) := by
    apply Set.disjoint_left.mpr
    intro H h₁ h₂
    have hs : lap single (cutVec {0}) = 1 := spectral_witness.2.1
    have hz : lap (∅ : Graph 2) (cutVec {0}) = 0 := by simp [lap]
    simp only [A,Set.mem_ofPred_eq,hs,hz,abs_lt] at h₁ h₂
    linarith
  have hh : (P ∅).real (A single ∪ A ∅) ≤ 1 := measureReal_le_one
  rw [measureReal_union dis (.of_discrete)] at hh
  have hs : 1/2 < (P single).real (A single) := h single
  rw [hi single ∅] at hs
  have he : 1/2 < (P ∅).real (A ∅) := h ∅
  linarith

theorem kernel_witness {P : Graph 4 → Measure (Graph 4)}
    (hp : ProbApproxDP P EdgeAdj 0 0)
    (out : Graph 4 → Graph 4) (ho : ∀ y, IsMatching (out y)) :
    lone ∈ matchings 4 1 ∧
    (∑ G ∈ matchings 4 1, ∫ y, overlap G (out y) ∂P G) ≤ (matchings 4 1).card * (1/3:ℝ) := by
  refine ⟨mem_matchings.mpr ⟨by decide,by unfold IsMatching; decide⟩, ?_⟩
  have h := kernel_degree hp out 0 1 (by decide) (fun y => by simpa [MaxDegreeLE, IsMatching] using ho y)
  norm_num at h ⊢
  exact h

theorem star_witness {Ω : Type} [MeasurableSpace Ω] {P : Graph 8 → Measure Ω}
    (h : ProbApproxDP P EdgeAdj (1/3) 0)
    (Q : Ω → Vec 8 → ℝ) (hm : ∀ x, Measurable (fun y => Q y x)) (b : ℝ)
    (acc : ∀ G, Sparse G 3 → ENNReal.ofReal (1/2) ≤ P G
      {y | ∀ x, |Q y x - lap G x| ≤ b * energy x}) :
    3/4 < b := by
  have hh := spectral_cut_lower h 3 (by decide) (by decide) Q hm (1/2) b
    (by norm_num [slack]; linarith [Real.exp_one_lt_d9]) (fun G hg => by
      rw [show (1:ℝ)-1/2 = 1/2 by norm_num]
      exact (acc G hg).trans (measure_mono fun _ hy => Or.inl hy))
  norm_num at hh
  exact hh

end SpecAuditWitnesses

section Cube

theorem cube_split {α : Type} [DecidableEq α] (T : Finset α) {v : α} (hv : v ∈ T)
    (f : Finset α → ℝ) :
    ∑ S ∈ T.powerset, f S = ∑ S ∈ (T.erase v).powerset, (f S + f (insert v S)) := by
  let U := (T.erase v).powerset
  have hn (S) (hs : S ∈ U) : v ∉ S := fun h => notMem_erase v T (mem_powerset.mp hs h)
  have hd : Disjoint U (U.image (insert v)) := by
    apply disjoint_left.mpr
    intro S hS hs
    obtain ⟨B,_,rfl⟩ := mem_image.mp hs
    exact hn _ hS (mem_insert_self _ _)
  have hi : Set.InjOn (insert v) (↑U : Set (Finset α)) := by
    intro A ha B hb h
    simpa [erase_insert (hn A ha), erase_insert (hn B hb)] using congrArg (fun S : Finset α => S.erase v) h
  have eq := powerset_insert (T.erase v) v
  rw [insert_erase hv] at eq
  rw [eq,sum_union hd,sum_image hi,sum_add_distrib]

theorem reverse_chain {k : ℕ} {G H : Graph n} (h : AdjChain EdgeAdj k G H) :
    AdjChain EdgeAdj k H G := by
  induction h with
  | refl => exact .refl _
  | step h _ ih => exact ih.trans (AdjChain.single h.symm)

def loss {α : Type} [DecidableEq α] (S : Finset α) (v : α) (p : ℝ) :=
  if v ∈ S then 1-p else p

variable {α Ω : Type} [DecidableEq α] [MeasurableSpace Ω] {M : Graph n → Measure Ω}
  {ε δ : ℝ}

theorem bit_cube (h : ProbApproxDP M EdgeAdj ε δ) (T : Finset α)
    (F : Finset α → Graph n) (r : ℕ)
    (hc : ∀ v ∈ T, ∀ S ⊆ T.erase v, AdjChain EdgeAdj r (F S) (F (insert v S)))
    (f : Ω → α → ℝ) (hf : ∀ i, Measurable (fun y => f y i))
    (hr : ∀ y i, f y i ∈ Set.Icc (0:ℝ) 1) :
    T.powerset.card * (T.card * ((1-slack r ε δ)/(Real.exp (r*ε)+1))) ≤
      ∑ S ∈ T.powerset, ∑ v ∈ T, ∫ y, loss S v (f y v) ∂M (F S) := by
  have := h.1
  let b := (1-slack r ε δ)/(Real.exp (r*ε)+1)
  have hsum (v : α) (hv : v ∈ T) :
      ∑ _S ∈ T.powerset, b ≤ ∑ S ∈ T.powerset, ∫ y, loss S v (f y v) ∂M (F S) := by
    rw [cube_split T hv, cube_split T hv]
    apply sum_le_sum
    intro S hs
    have ch := hc v hv S (mem_powerset.mp hs)
    have hn : v ∉ S := fun hv => notMem_erase _ _ (mem_powerset.mp hs hv)
    let P (G H : Graph n) := G = F S ∧ H = F (insert v S) ∨ H = F S ∧ G = F (insert v S)
    have hp : ProbApproxDP M P (r*ε) (slack r ε δ) := by
      refine ⟨h.1,mul_nonneg (by positivity) h.2.1,
        mul_nonneg (sum_nonneg fun _ _ => Real.exp_nonneg _) h.2.2.1,?_⟩
      intro G H h'
      apply h.2.2.2.group_privacy h.2.2.1 r
      rcases h' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ch
      · exact reverse_chain ch
    have hi : Integrable (fun y => f y v) (M (F (insert v S))) := by
      refine (integrable_const (1:ℝ)).mono (hf v).aestronglyMeasurable (ae_of_all _ fun y => ?_)
      simp [Real.norm_eq_abs,abs_of_nonneg (hr y v).1,(hr y v).2]
    have hu := bit_gap_general hp (show P (F S) (F (insert v S)) from Or.inl ⟨rfl,rfl⟩)
      (Or.inr ⟨rfl,rfl⟩) _ (hf v) (fun y => hr y v)
    simp only [loss,hn,mem_insert_self,↓reduceIte,integral_sub (integrable_const _) hi,
      integral_const,probReal_univ,one_smul]
    unfold b
    linarith
  rw [sum_comm]
  have hh := sum_le_sum hsum
  simpa only [sum_const,nsmul_eq_mul,b,mul_left_comm] using hh

end Cube

section CutLower

theorem matching_sub {G H : Graph n} (h : G ⊆ H) (hm : IsMatching H) : IsMatching G := by
  intro v
  exact le_trans (Int.ofNat_le.mpr (card_le_card (filter_subset_filter _ h))) (hm v)

theorem endpoints_unique {G : Graph n} (h : IsMatching G) (v : Fin n)
    {e f : Edge n} (he : e ∈ G) (hf : f ∈ G)
    (he' : e.val.1 = v ∨ e.val.2 = v) (hf' : f.val.1 = v ∨ f.val.2 = v) : e = f := by
  have hc := h v
  unfold degree at hc
  norm_cast at hc
  exact card_le_one.mp hc _ (mem_filter.mpr ⟨he,he'⟩) _ (mem_filter.mpr ⟨hf,hf'⟩)

def leftEnds (G : Graph n) := G.image (fun e => e.val.1)

theorem matching_cut {T X A : Graph n} (hm : IsMatching T) (hx : X ⊆ T) (ha : A ⊆ T) :
    lap X (cutVec (leftEnds A)) = ((X ∩ A).card:ℝ) := by
  rw [lap,← filter_mem_eq_inter,← sum_boole (R := ℝ)]
  apply sum_congr rfl
  intro e he
  have h₁ : e.val.1 ∈ leftEnds A ↔ e ∈ A := by
    constructor
    · intro h
      obtain ⟨f,hf,hh⟩ := mem_image.mp h
      rw [endpoints_unique hm e.val.1 (hx he) (ha hf) (.inl rfl) (.inl hh)]
      exact hf
    · exact fun h => mem_image.mpr ⟨e,h,rfl⟩
  have h₂ : e.val.2 ∉ leftEnds A := by
    intro h
    obtain ⟨f,hf,hh⟩ := mem_image.mp h
    have := endpoints_unique hm e.val.2 (hx he) (ha hf) (.inr rfl) (.inl hh)
    subst f
    exact e.property.ne hh
  by_cases h : e ∈ A <;> simp [cutVec,h₁,h₂,h]

abbrev Oracle (n : ℕ) := Vertices n → ℝ
def cutLoss (γ : ℝ) (Q : Oracle n) (G : Graph n) :=
  univ.sup' univ_nonempty (fun S => |Q S - lap G (cutVec S)| - γ * lap G (cutVec S))

theorem cutLoss_le (γ : ℝ) (Q : Oracle n) (G : Graph n) (S : Vertices n) :
    |Q S - lap G (cutVec S)| - γ * lap G (cutVec S) ≤ cutLoss γ Q G :=
  Finset.le_sup' (fun U => |Q U - lap G (cutVec U)| - γ * lap G (cutVec U)) (mem_univ S)

theorem cut_separation {T X Y : Graph n} (hm : IsMatching T) (hx : X ⊆ T) (hy : Y ⊆ T)
    (γ : ℝ) (Q : Oracle n) :
    (1-γ) * ((X \ Y).card:ℝ) ≤ cutLoss γ Q X + cutLoss γ Q Y := by
  let A := X \ Y
  have ha : A ⊆ T := sdiff_subset.trans hx
  have h₁ := cutLoss_le γ Q X (leftEnds A)
  have h₂ := cutLoss_le γ Q Y (leftEnds A)
  have eq : X ∩ A = A := inter_eq_right.mpr sdiff_subset
  have eq' : Y ∩ A = ∅ := by ext; simp [A]
  rw [matching_cut hm hx ha,eq] at h₁
  rw [matching_cut hm hy ha,eq',card_empty,Nat.cast_zero] at h₂
  change (1-γ)*(A.card:ℝ) ≤ _
  linarith [le_abs_self (Q (leftEnds A) - 0),neg_le_abs (Q (leftEnds A) - A.card)]

theorem measurable_minimizer {Ω ι : Type} [MeasurableSpace Ω] [MeasurableSpace ι]
    (s : Finset ι) (hs : s.Nonempty) (q : ι → Ω → ℝ) (hq : ∀ i, Measurable (q i)) :
    ∃ D : Ω → ι, Measurable D ∧ Measurable (fun y => q (D y) y) ∧
      ∀ y, D y ∈ s ∧ ∀ i ∈ s, q (D y) y ≤ q i y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert i s _ ih =>
    rcases s.eq_empty_or_nonempty with rfl|hs'
    · exact ⟨fun _ => i,measurable_const,hq i,by simp⟩
    obtain ⟨D,hD,hm,ho⟩ := ih hs'
    let A := {y | q i y ≤ q (D y) y}
    have ha : MeasurableSet A := measurableSet_le (hq i) hm
    let F := A.piecewise (fun _ => i) D
    refine ⟨F,Measurable.piecewise ha measurable_const hD,?_,?_⟩
    · have eq : (fun y => q (F y) y) = A.piecewise (q i) (fun y => q (D y) y) := by
        ext y
        by_cases h : y ∈ A <;> simp [F,h]
      rw [eq]
      exact Measurable.piecewise ha (hq i) hm
    · intro y
      obtain ⟨h₁,h₂⟩ := ho y
      by_cases h : y ∈ A
      · simp only [F,Set.piecewise_eq_of_mem _ _ _ h]
        exact ⟨mem_insert_self _ _,fun j hj => (mem_insert.mp hj).elim
          (fun he => by rw [he]) (fun hj => le_trans h (h₂ j hj))⟩
      · simp only [F,Set.piecewise_eq_of_notMem _ _ _ h]
        exact ⟨mem_insert_of_mem h₁,fun j hj => (mem_insert.mp hj).elim
          (fun he => by rw [he]; exact le_of_not_ge h) (h₂ j)⟩

def guess (Y : Graph n) (e : Edge n) : ℝ := if e ∈ Y then 1 else 0

theorem mistakes {T X Y : Graph n} (hx : X ⊆ T) (hy : Y ⊆ T) :
    ∑ e ∈ T, loss X e (guess Y e) = ((X \ Y).card:ℝ) + (Y \ X).card := by
  have eq : X \ Y = T.filter (fun e => e ∈ X ∧ e ∉ Y) := by
    ext e; simp; grind
  have eq' : Y \ X = T.filter (fun e => e ∈ Y ∧ e ∉ X) := by
    ext e; simp; grind
  rw [eq,eq',← sum_boole (R := ℝ),← sum_boole (R := ℝ),← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  by_cases h : e ∈ X <;> by_cases k : e ∈ Y <;> simp [loss,guess,h,k]

theorem cut_decode {T X : Graph n} (hm : IsMatching T) (hx : X ⊆ T) (γ : ℝ) (Q : Oracle n)
    (Y : Graph n) (hy : Y ⊆ T) (hl : cutLoss γ Q Y ≤ cutLoss γ Q X) :
    (1-γ) * ∑ e ∈ T, loss X e (guess Y e) ≤ 4 * cutLoss γ Q X := by
  rw [mistakes hx hy]
  linarith [cut_separation hm hx hy γ Q,cut_separation hm hy hx γ Q,hl]

theorem cut_lower {Ω : Type} [MeasurableSpace Ω]
    {M : Graph n → Measure Ω} {ε δ γ β : ℝ} (h : ProbApproxDP M EdgeAdj ε δ)
    (T : Graph n) (hm : IsMatching T) (Q : Ω → Oracle n) (hQ : ∀ S, Measurable (fun y => Q y S)) (hg : γ ≤ 1)
    (acc : ∀ X, IsMatching X → Integrable (fun y => cutLoss γ (Q y) X) (M X) ∧
      (∫ y, cutLoss γ (Q y) X ∂M X) ≤ β) :
    (1-γ) * T.card * ((1-δ)/(Real.exp ε+1)) / 4 ≤ β := by
  have := h.1
  have hq (X : Graph n) : Measurable (fun y => cutLoss γ (Q y) X) := by
    let u (S : Vertices n) (y : Ω) := |Q y S - lap X (cutVec S)| - γ * lap X (cutVec S)
    have he : (fun y => cutLoss γ (Q y) X) = univ.sup' univ_nonempty u := by
      funext y
      rw [Finset.sup'_apply]
      rfl
    rw [he]
    apply Finset.measurable_sup'
    intro S _
    unfold u
    fun_prop
  obtain ⟨D,hD,_,ho⟩ := measurable_minimizer T.powerset (powerset_nonempty _)
    (fun X y => cutLoss γ (Q y) X) hq
  let f (y : Ω) := guess (D y)
  have hf (e : Edge n) : Measurable (fun y => f y e) :=
    (show Measurable (fun G : Graph n => guess G e) from Measurable.of_discrete).comp hD
  have hc (v : Edge n) (_ : v ∈ T) (S : Graph n) (_ : S ⊆ T.erase v) :
      AdjChain EdgeAdj 1 (id S) (id (insert v S)) := .single (.inr (.inl ⟨v,rfl⟩))
  have hr (y : Ω) (i : Edge n) : f y i ∈ Set.Icc (0:ℝ) 1 := by
    unfold f guess; split <;> simp
  have hb := bit_cube h T id 1 hc f hf hr
  simp only [slack,sum_range_one,Nat.cast_zero,zero_mul,Real.exp_zero,one_mul,
    Nat.cast_one,id_eq] at hb
  have hstep (X : Graph n) (hX : X ∈ T.powerset) :
      (1-γ)*(∑ e ∈ T, ∫ y, loss X e (f y e) ∂M X) ≤ 4*β := by
    have hx := mem_powerset.mp hX
    obtain ⟨hi,ha⟩ := acc X (matching_sub hx hm)
    have hl (e : Edge n) (_ : e ∈ T) : Integrable (fun y => loss X e (f y e)) (M X) := by
      have hme : Measurable (fun y => loss X e (f y e)) := by
        unfold loss; split <;> fun_prop
      refine (integrable_const (1:ℝ)).mono hme.aestronglyMeasurable
        (ae_of_all _ fun y => ?_)
      unfold loss f guess
      split_ifs <;> norm_num
    rw [← integral_finsetSum _ hl, ← integral_const_mul]
    exact (integral_mono ((integrable_finsetSum _ hl).const_mul _) (hi.const_mul 4)
      (fun y => cut_decode hm hx γ (Q y) (D y) (mem_powerset.mp (ho y).1) ((ho y).2 X hX))).trans (by rw [integral_const_mul]; linarith)
  have hh := sum_le_sum hstep
  rw [← mul_sum,sum_const,nsmul_eq_mul] at hh
  have hp : (0:ℝ) < T.powerset.card := by simp
  apply (mul_le_mul_iff_right₀ hp).mp
  linarith [mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hg)]

end CutLower

section Planted

def bip (C X : Vertices n) : Graph n :=
  univ.filter (fun e => e.val.1 ∈ C ∧ e.val.2 ∈ X)

theorem mem_bip {C X : Vertices n} {e : Edge n} :
    e ∈ bip C X ↔ e.val.1 ∈ C ∧ e.val.2 ∈ X := by simp [bip]

def Separated (C W : Vertices n) := ∀ i ∈ C, ∀ j ∈ W, i < j

theorem bip_arboricity (C X : Vertices n) : ArboricityLE (bip C X) C.card := by
  let c (v : Fin n) : ℕ :=
    if h : v ∈ C then (C.equivFin ⟨v,h⟩).val else 0
  refine ⟨fun e => e.val.2, fun e => e.val.1, fun e => c e.val.1, fun _ v => n-v.val,
    fun _ _ => Or.inr ⟨rfl,rfl⟩, ?_, ?_, ?_⟩
  · intro e he
    unfold c
    simp only [(mem_bip.mp he).1,↓reduceDIte]
    exact Fin.isLt _
  · intro e _
    have := e.property
    dsimp only
    omega
  · intro e he f hf h₂ h₁
    unfold c at h₁
    simp only [(mem_bip.mp he).1,(mem_bip.mp hf).1,↓reduceDIte] at h₁
    exact Subtype.ext (Prod.ext (congrArg Subtype.val (C.equivFin.injective (Fin.ext h₁))) h₂)

theorem bip_degree {C W X : Vertices n} (hs : Separated C W) (h : C.card ≤ W.card)
    (hx : X ⊆ W) : MaxDegreeLE (bip C X) W.card := by
  intro v
  unfold degree
  apply Int.ofNat_le.mpr
  by_cases hv : v ∈ C
  · have aux (e : Edge n) (he : e ∈ (bip C X).filter (fun a => a.val.1 = v ∨ a.val.2 = v)) :
        e.val.1 = v ∧ e.val.2 ∈ W := by
      have hy := hx (mem_bip.mp (mem_filter.mp he).1).2
      exact ⟨(mem_filter.mp he).2.resolve_right (hs v hv _ hy).ne',hy⟩
    apply card_le_card_of_injOn (fun e => e.val.2) (fun e he => (aux e he).2)
    intro e he f hf h'
    exact Subtype.ext (Prod.ext ((aux e he).1.trans (aux f hf).1.symm) h')
  · refine le_trans (card_le_card_of_injOn (fun e => e.val.1)
      (fun e he => (mem_bip.mp (mem_filter.mp he).1).1) ?_) h
    intro e he f hf h'
    simp only [SetLike.mem_coe,mem_filter,mem_bip] at he hf
    apply Subtype.ext
    apply Prod.ext h'
    grind

theorem bip_chain {C W : Vertices n} (hs : Separated C W) (v : Fin n) (hv : v ∈ W)
    (X : Vertices n) (hx : X ⊆ W.erase v) :
    AdjChain EdgeAdj C.card (bip C X) (bip C (insert v X)) := by
  have hn : v ∉ X := fun h => notMem_erase _ _ (hx h)
  have he : (bip C (insert v X) \ bip C X).card = C.card := by
    apply card_bij (fun e _ => e.val.1)
    · exact fun _ h => (mem_bip.mp (mem_sdiff.mp h).1).1
    · intro e he f hf h
      simp only [mem_sdiff,mem_bip,mem_insert] at he hf
      exact Subtype.ext (Prod.ext h (by grind))
    · intro w hw
      exact ⟨⟨(w,v),hs w hw v hv⟩,by simp [mem_bip,hw,hn],rfl⟩
  have hsub : bip C X ⊆ bip C (insert v X) := by
    intro e he
    exact mem_bip.mpr ⟨(mem_bip.mp he).1,mem_insert_of_mem (mem_bip.mp he).2⟩
  simpa only [he] using reverse_chain (chain_sub hsub)

def action (G : Graph n) (x : Vec n) (v : Fin n) : ℝ :=
  ∑ e ∈ G, ((if e.val.1 = v then 1 else 0) - (if e.val.2 = v then 1 else 0)) *
    (x e.val.1 - x e.val.2)

theorem bip_action {C W X : Vertices n} (hs : Separated C W) (hx : X ⊆ W)
    {v : Fin n} (hv : v ∈ W) :
    action (bip C X) (cutVec C) v = if v ∈ X then -(C.card:ℝ) else 0 := by
  have eq : action (bip C X) (cutVec C) v =
      -(((bip C X).filter (fun e => e.val.2 = v)).card:ℝ) := by
    rw [action,← sum_boole (R := ℝ),← sum_neg_distrib]
    apply sum_congr rfl
    intro e he
    obtain ⟨h₁,h₂⟩ := mem_bip.mp he
    have hn : e.val.2 ∉ C := fun h => (hs _ h _ (hx h₂)).false
    simp [cutVec,h₁,hn,(hs _ h₁ v hv).ne]
  rw [eq]
  split
  · rename_i h
    congr 2
    apply card_bij (fun e _ => e.val.1)
    · exact fun _ he => (mem_bip.mp (mem_filter.mp he).1).1
    · intro e he f hf h'
      exact Subtype.ext (Prod.ext h' ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm))
    · intro w hw
      exact ⟨⟨(w,v),hs w hw v hv⟩,by simp [mem_bip,hw,h],rfl⟩
  · rename_i h
    have he : (bip C X).filter (fun e => e.val.2 = v) = ∅ := by
      ext e
      simp [mem_bip]; grind
    simp [he]

def estimate (C : Vertices n) (z : Vec n) (v : Fin n) :=
  min 1 (max 0 (-z v / C.card))

theorem estimate_range (C : Vertices n) (z : Vec n) (v : Fin n) :
    estimate C z v ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem estimate_loss {C W X : Vertices n} (hs : Separated C W) (hx : X ⊆ W)
    (hc : C.Nonempty) (z : Vec n) (v : Fin n) (hv : v ∈ W) :
    C.card * loss X v (estimate C z v) ≤ |z v - action (bip C X) (cutVec C) v| := by
  have hp : (0:ℝ) < C.card := by exact_mod_cast card_pos.mpr hc
  have he : (C.card:ℝ) * (-z v / C.card) = -z v := mul_div_cancel₀ _ hp.ne'
  rw [bip_action hs hx hv]
  unfold loss estimate
  split
  · rw [mul_sub,mul_one,mul_min_of_nonneg _ _ hp.le,mul_one,mul_max_of_nonneg _ _ hp.le,
      mul_zero,he]
    rcases le_total (C.card:ℝ) (max 0 (-z v)) with h|h
    · rw [min_eq_left h,sub_self]; exact abs_nonneg _
    rw [min_eq_right h]
    linarith [le_abs_self (z v - -(C.card:ℝ)),le_max_right (0:ℝ) (-z v)]
  · rw [sub_zero,mul_min_of_nonneg _ _ hp.le,mul_max_of_nonneg _ _ hp.le,mul_zero,he]
    exact (min_le_right _ _).trans (max_le (abs_nonneg _) (neg_le_abs _))

def OperatorOK (G : Graph n) (L : Vec n → Vec n) (b : ℝ) :=
  0 ≤ b ∧ ∀ x, energy (L x - action G x) ≤ b^2 * energy x

theorem planted_error {C W X : Vertices n} (hs : Separated C W) (hx : X ⊆ W)
    (hc : C.Nonempty) (L : Vec n → Vec n) {b : ℝ} (hb : OperatorOK (bip C X) L b) :
    Real.sqrt (C.card * (W.card:ℝ)) * (∑ v ∈ W, loss X v (estimate C (L (cutVec C)) v)) ≤
      W.card * b := by
  let z := L (cutVec C)
  let r := z - action (bip C X) (cutVec C)
  let s := ∑ v ∈ W, loss X v (estimate C z v)
  have he : energy r ≤ b^2 * C.card := by
    simpa [energy,cutVec,ite_pow,r,z] using hb.2 (cutVec C)
  have hi : C.card * s ≤ ∑ v ∈ W, |r v| := by
    rw [show s = _ from rfl, mul_sum]
    exact sum_le_sum (estimate_loss hs hx hc z)
  have hnon : 0 ≤ s := by
    apply sum_nonneg
    intro v _
    unfold loss
    split
    · exact sub_nonneg.mpr (estimate_range _ _ _).2
    · exact (estimate_range _ _ _).1
  have hh : ((C.card:ℝ) * s)^2 ≤ W.card * (b^2 * C.card) := by
    refine (pow_le_pow_left₀ (mul_nonneg (by positivity) hnon) hi 2).trans ?_
    have hcs := sum_mul_sq_le_sq_mul_sq W (fun _ => (1:ℝ)) (fun v => |r v|)
    simp only [one_mul,one_pow,sq_abs,sum_const,nsmul_eq_mul,mul_one] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_left
      ((sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans he)
      (by positivity))
  have hp : (0:ℝ) < C.card := by exact_mod_cast card_pos.mpr hc
  change Real.sqrt _ * s ≤ _
  apply le_of_sq_le_sq _ (mul_nonneg (by positivity) hb.1)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  apply (mul_le_mul_iff_right₀ hp).mp
  linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) W.card)]

theorem planted_lower {Ω : Type} [MeasurableSpace Ω] {M : Graph n → Measure Ω}
    {ε δ β : ℝ} (h : ProbApproxDP M EdgeAdj ε δ)
    (C W : Vertices n) (hs : Separated C W) (hc : C.Nonempty) (hd : C.card ≤ W.card)
    (L : Ω → Vec n → Vec n) (hm : ∀ x v, Measurable (fun y => L y x v))
    (acc : ∀ G, ArboricityLE G C.card → MaxDegreeLE G W.card →
      ∃ B : Ω → ℝ, Integrable B (M G) ∧ (∫ y, B y ∂M G) ≤ β ∧
        ∀ y, OperatorOK G (L y) (B y)) :
    Real.sqrt (C.card * (W.card:ℝ)) *
      ((1-slack C.card ε δ)/(Real.exp (C.card*ε)+1)) ≤ β := by
  have := h.1
  let f (y : Ω) := estimate C (L y (cutVec C))
  have hf (v : Fin n) : Measurable (fun y => f y v) := by
    unfold f estimate
    fun_prop
  have hb := bit_cube h W (bip C) C.card (bip_chain hs) f hf
    (fun _ _ => estimate_range _ _ _)
  let K := Real.sqrt (C.card * (W.card:ℝ))
  have hstep (X : Vertices n) (hX : X ∈ W.powerset) :
      K * (∑ v ∈ W, ∫ y, loss X v (f y v) ∂M (bip C X)) ≤ W.card*β := by
    have hx := mem_powerset.mp hX
    obtain ⟨B,hi,ha,ho⟩ := acc _ (bip_arboricity C X) (bip_degree hs hd hx)
    have hl (v : Fin n) (_ : v ∈ W) :
        Integrable (fun y => loss X v (f y v)) (M (bip C X)) := by
      have hm' : Measurable (fun y => loss X v (f y v)) := by
        unfold loss
        split <;> fun_prop
      refine (integrable_const (1:ℝ)).mono hm'.aestronglyMeasurable (ae_of_all _ fun y => ?_)
      have hh : f y v ∈ Set.Icc (0:ℝ) 1 := estimate_range _ _ _
      simp only [Real.norm_eq_abs,abs_one,abs_le,loss]
      split <;> constructor <;> linarith [hh.1,hh.2]
    rw [← integral_finsetSum _ hl, ← integral_const_mul]
    exact (integral_mono ((integrable_finsetSum _ hl).const_mul _) (hi.const_mul (W.card:ℝ))
      (fun y => planted_error hs hx hc (L y) (ho y))).trans (by
        rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left ha (by positivity))
  have hh := sum_le_sum hstep
  rw [← mul_sum,sum_const,nsmul_eq_mul] at hh
  have hp : (0:ℝ) < W.powerset.card := by simp
  have hw : (0:ℝ) < W.card := by exact_mod_cast (card_pos.mpr hc).trans_le hd
  apply (mul_le_mul_iff_right₀ (mul_pos hp hw)).mp
  unfold K at hh
  linarith only [hh,mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg (C.card * (W.card:ℝ)))]

end Planted
section SpecAuditWitnesses

theorem cut_witness {Ω : Type} [MeasurableSpace Ω] {M : Graph 4 → Measure Ω}
    {β : ℝ} (h : ProbApproxDP M EdgeAdj 0 0)
    (Q : Ω → Oracle 4) (hq : ∀ S, Measurable (fun y => Q y S))
    (acc : ∀ X, IsMatching X → Integrable (fun y => cutLoss 0 (Q y) X) (M X) ∧
      (∫ y, cutLoss 0 (Q y) X ∂M X) ≤ β) :
    1/4 ≤ β := by
  have hh := cut_lower h pairGraph (by unfold IsMatching; decide) Q hq (by norm_num : (0:ℝ) ≤ 1) acc
  norm_num [show pairGraph.card = 2 by decide] at hh
  exact hh

theorem planted_witness {Ω : Type} [MeasurableSpace Ω] {M : Graph 5 → Measure Ω}
    {β : ℝ} (h : ProbApproxDP M EdgeAdj 0 0)
    (L : Ω → Vec 5 → Vec 5) (hm : ∀ x v, Measurable (fun y => L y x v))
    (acc : ∀ G, Sparse G 4 →
      ∃ B : Ω → ℝ, Integrable B (M G) ∧ (∫ y, B y ∂M G) ≤ β ∧
        ∀ y, OperatorOK G (L y) (B y)) : 1 ≤ β := by
  let C : Vertices 5 := {0}
  let W : Vertices 5 := {1,2,3,4}
  have hh := planted_lower h C W (by unfold Separated; decide) (by decide)
    (by decide) L hm (fun G ha hd => acc G ⟨by simpa [C] using ha,
      by rw [show W.card = 4 by decide] at hd; exact hd⟩)
  norm_num [slack,show C.card = 1 by decide,show W.card = 4 by decide] at hh
  have he : Real.sqrt 4 = 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  rw [he] at hh
  linarith

end SpecAuditWitnesses

section SaturatedStreams

/-- Fixed horizon, initially empty, distinct edge insertions as in Section 3. -/
abbrev Insertions (n T : ℕ) := Fin T ↪ Edge n

variable {T : ℕ}

def Replacement (x y : Insertions n T) := HammingAdj x.toFun y.toFun

theorem saturated_rigid (ht : T = Fintype.card (Edge n)) {x y : Insertions n T}
    (h : Replacement x y) : x = y := by
  have sur : Function.Surjective y := ((Fintype.bijective_iff_injective_and_card y).mpr
    ⟨y.injective, by simpa using ht⟩).2
  unfold Replacement HammingAdj HammingDist hammingDist at h
  apply Function.Embedding.ext
  intro i
  by_contra hn
  obtain ⟨j,hj⟩ := sur (x i)
  have hne : x j ≠ y j := by
    intro he
    have eq := x.injective (he.trans hj)
    subst j
    exact hn hj.symm
  have eq := card_le_one.mp h i (mem_filter.mpr ⟨mem_univ _,hn⟩)
    j (mem_filter.mpr ⟨mem_univ _,hne⟩)
  subst j
  exact hn hj.symm

def prefixGraph (x : Insertions n T) (t : Fin T) : Graph n :=
  (univ.filter fun i => i ≤ t).image x

def exactPath (x : Insertions n T) (t : Fin T) := nu (prefixGraph x t)

theorem exactPath_online (x y : Insertions n T) (t : Fin T)
    (h : ∀ i ≤ t, x i = y i) : exactPath x t = exactPath y t := by
  unfold exactPath prefixGraph
  exact congrArg nu (image_congr fun i hi => h i (mem_filter.mp hi).2)

def pathRelease (x : Insertions n T) := Measure.dirac (exactPath x)

theorem saturated_private (ht : T = Fintype.card (Edge n)) :
    ProbApproxDP (pathRelease (n := n) (T := T)) Replacement 1 0 := by
  refine ⟨fun _ => by unfold pathRelease; infer_instance, zero_le_one, le_rfl, ?_⟩
  intro x y h S _
  rw [saturated_rigid ht h]
  rw [ENNReal.ofReal_zero,add_zero]
  exact le_mul_of_one_le_left' (by simp [Real.one_le_exp_iff])

def pathRMS (x : Insertions n T) :=
  Real.sqrt (∫ y : Fin T → ℕ, (↑(univ.sup (fun t =>
    ((y t:ℤ) - nu (prefixGraph x t)).natAbs)) : ℝ)^2
    ∂pathRelease x)

theorem exactPath_zero (x : Insertions n T) : pathRMS x = 0 := by
  simp [pathRMS,pathRelease,exactPath]

/-- At ε = 1 and δ = 0 the paper's r is one. Both stated size conditions
hold for every n ≥ 16. Even a strictly positive worst-case error is impossible
to force on the domain of valid streams of this exact length. -/
theorem saturated_counterexample (hn : 16 ≤ n) :
    ∃ T : ℕ, 8 ≤ T ∧ Nonempty (Insertions n T) ∧
      ProbApproxDP (pathRelease (n := n) (T := T)) Replacement 1 0 ∧
      (∀ x y : Insertions n T, ∀ t, (∀ i ≤ t, x i = y i) → exactPath x t = exactPath y t) ∧
      ∀ x : Insertions n T, pathRMS x = 0 := by
  refine ⟨Fintype.card (Edge n),?_,⟨(Fintype.equivFin (Edge n)).symm.toEmbedding⟩,
    saturated_private rfl,exactPath_online,exactPath_zero⟩
  have h := clique_size (univ : Vertices n)
  simp [clique,inside] at h
  have hl : (16:ℝ) ≤ n := by exact_mod_cast hn
  have hc : (8:ℝ) ≤ Fintype.card (Edge n) := by nlinarith
  exact_mod_cast hc

end SaturatedStreams


section Padded

/-- None is a public clock tick. Each actual edge occurs at most once. -/
abbrev Padded (n T : ℕ) := {x : Fin T → Option (Edge n) //
  ∀ i j e, x i = some e → x j = some e → i = j}

variable {T r m : ℕ}

def PadAdj (x y : Padded n T) := ∃ i, x.val i ≠ y.val i ∧ ∀ j, j ≠ i → x.val j = y.val j

def seen (x : Padded n T) (t : Fin T) : Graph n :=
  univ.filter fun e => ∃ i ≤ t, x.val i = some e

def padPath (x : Padded n T) (t : Fin T) : ℕ := nu (seen x t)

theorem pad_online (x y : Padded n T) (t : Fin T)
    (h : ∀ i ≤ t, x.val i = y.val i) : padPath x t = padPath y t := by
  apply congrArg nu
  ext e
  simp only [seen,mem_filter,mem_univ,true_and]
  exact ⟨fun ⟨i,hi,he⟩ => ⟨i,hi,(h i hi).symm.trans he⟩,
    fun ⟨i,hi,he⟩ => ⟨i,hi,(h i hi).trans he⟩⟩

def rung (hn : 2*r ≤ n) (i : Fin r) : Edge n :=
  ⟨(⟨i.val,by omega⟩,⟨r+i.val,by omega⟩),by change i.val < r+i.val; omega⟩

theorem rung_inj (hn : 2*r ≤ n) : Function.Injective (rung hn) :=
  fun _ _ h => Fin.ext (congrArg (fun e : Edge n => e.val.1.val) h)

def silent (n T : ℕ) : Padded n T := ⟨fun _ => none,by simp⟩

def burst (hn : 2*r ≤ n) (a k : ℕ) : Padded n T :=
  ⟨fun t => if h : a ≤ t.val ∧ t.val < a+k ∧ t.val < a+r then
    some (rung hn ⟨t.val-a,by omega⟩) else none, by
    intro i j e hi hj
    dsimp only at hi hj
    split at hi <;> try contradiction
    split at hj <;> try contradiction
    have := congrArg Fin.val (rung_inj hn (Option.some.inj (hi.trans hj.symm)))
    dsimp at this
    exact Fin.ext (by omega)⟩

theorem burst_chain (hn : 2*r ≤ n) (a : ℕ) (ht : a+r ≤ T) (k : ℕ) (hk : k ≤ r) :
    AdjChain PadAdj k (burst hn a k) (silent n T) := by
  induction k with
  | zero =>
    have he : burst hn a 0 = silent n T := by
      apply Subtype.ext
      funext t
      simp only [burst,silent]
      split <;> first | rfl | omega
    rw [he]
    exact .refl _
  | succ k ih =>
    refine .step ⟨⟨a+k,by omega⟩,?_,?_⟩ (ih (by omega))
    · simp [burst,show k < r by omega]
    · intro j hj
      have hj' : j.val ≠ a+k := fun h => hj (Fin.ext h)
      simp only [burst]
      split <;> split <;> first | rfl | omega

theorem burst_before (hn : 2*r ≤ n) (a : ℕ) (t : Fin T) (h : t.val < a) :
    padPath (burst hn a r) t = 0 := by
  have he : seen (burst hn a r) t = ∅ := by
    ext e
    simp only [seen,mem_filter,notMem_empty,iff_false]
    rintro ⟨_,i,hi,he⟩
    simp [burst,show ¬a ≤ i.val by omega] at he
  rw [padPath,he]
  exact Nat.eq_zero_of_le_zero (nu_le _)

theorem burst_after (hn : 2*r ≤ n) (a : ℕ) (t : Fin T) (h : a+r ≤ t.val+1) :
    padPath (burst hn a r) t = r := by
  have he : seen (burst hn a r) t = univ.image (rung hn) := by
    ext e
    simp only [seen,mem_filter,mem_univ,true_and,mem_image]
    constructor
    · rintro ⟨i,_,hi⟩
      simp only [burst] at hi
      split at hi <;> simp_all only [Option.some.injEq,reduceCtorEq]
      exact ⟨_,hi⟩
    · rintro ⟨i,rfl⟩
      refine ⟨⟨a+i.val,by omega⟩,by change a+i.val ≤ t.val; omega,?_⟩
      simp [burst,i.isLt]
  have hm : IsMatching (univ.image (rung hn)) := by
    intro v
    unfold degree
    norm_cast
    apply card_le_one.mpr
    intro e he f hf
    obtain ⟨⟨i,_,rfl⟩,hi⟩ := (show e ∈ univ.image (rung hn) ∧ _ from mem_filter.mp he)
      |>.imp_left mem_image.mp
    obtain ⟨⟨j,_,rfl⟩,hj⟩ := (show f ∈ univ.image (rung hn) ∧ _ from mem_filter.mp hf)
      |>.imp_left mem_image.mp
    simp only [rung,Fin.ext_iff] at hi hj
    exact congrArg (rung hn) (Fin.ext (by omega))
  rw [padPath,he,le_antisymm (nu_le _) (nu_ge (Subset.refl _) hm),
    card_image_of_injective _ (rung_inj hn),card_univ,Fintype.card_fin]

end Padded


section PathPacking
variable {T m r : ℕ} {Ω : Type} [MeasurableSpace Ω]
  {M : Padded n T → Measure Ω} {ε δ : ℝ}

/-- Disjoint blocks encode a change time. Even an offline transcript is subject
to this bound, so no independence or causality assumption is needed. -/
theorem continual_matching_lower (h : ProbApproxDP M PadAdj ε δ)
    (hn : 2*r ≤ n) (hr : 0 < r) (ht : m*r ≤ T)
    (readout : Ω → Fin T → ℝ) (hm : ∀ t, Measurable fun y => readout y t)
    (η : ℝ) (acc : ∀ x, ENNReal.ofReal (1-η) ≤
      M x {y | ∀ t, |readout y t - padPath x t| < (r:ℝ)/2}) :
    m * (1-η-slack r ε δ) ≤ Real.exp (r*ε) := by
  have := h.1
  let F (i : Fin m) : Padded n T := burst hn (i.val*r) r
  let E (i : Fin m) := {y | ∀ t, |readout y t - padPath (F i) t| < (r:ℝ)/2}
  have bound (i : Fin m) : i.val*r+r ≤ T := by
    rw [← Nat.succ_mul]
    exact (Nat.mul_le_mul_right r i.isLt).trans ht
  have sep (i j : Fin m) (hij : i < j) : Disjoint (E i) (E j) := by
    let t : Fin T := ⟨i.val*r+r-1,by have := bound i; omega⟩
    have hl := Nat.mul_le_mul_right r (show i.val+1 ≤ j.val from hij)
    rw [Nat.succ_mul] at hl
    apply Set.disjoint_left.mpr
    intro y hi hj
    have ha := hi t
    have hb := hj t
    unfold F at ha hb
    rw [burst_after hn _ t (by dsimp [t]; omega),abs_lt] at ha
    rw [burst_before hn _ t (by dsimp [t]; omega),Nat.cast_zero,abs_lt] at hb
    linarith
  have meas (i) : MeasurableSet (E i) := by
    simp only [E,Set.ofPred_forall]
    exact MeasurableSet.iInter fun t =>
      by
        simp only [abs_lt,Set.ofPred_and]
        exact (measurableSet_lt measurable_const ((hm t).sub measurable_const)).inter
          (measurableSet_lt ((hm t).sub measurable_const) measurable_const)
  simpa only [Fintype.card_fin,slack] using
    packing_lower_bound_approxDP h.2.2.2 h.2.2.1 (silent n T) r F
      (fun i => burst_chain hn _ (bound i) r le_rfl) E meas
      (fun i j hij => (lt_or_gt_of_ne hij).elim (sep i j) (fun h => (sep j i h).symm))
      (fun i => acc (F i))

variable [NeZero T]

def pathSquare (x : Padded n T) (z : Fin T → ℝ) :=
  univ.sup' univ_nonempty fun t => (z t - padPath x t)^2

theorem continual_matching_rms (h : ProbApproxDP M PadAdj ε δ)
    (hn : 2*r ≤ n) (hr : 0 < r) (ht : m*r ≤ T)
    (readout : Ω → Fin T → ℝ) (hm : ∀ t, Measurable fun y => readout y t)
    (hi : ∀ x, Integrable (fun y => pathSquare x (readout y)) (M x))
    (β : ℝ) (acc : ∀ x, Real.sqrt (∫ y, pathSquare x (readout y) ∂M x) ≤ β) :
    m * (1-β^2/((r:ℝ)/2)^2-slack r ε δ) ≤ Real.exp (r*ε) := by
  have := h.1
  apply continual_matching_lower h hn hr ht readout hm
  intro x
  let f y := pathSquare x (readout y)
  have he (y t) : (readout y t - padPath x t)^2 ≤ f y :=
    le_sup' (fun s => (readout y s - padPath x s)^2) (mem_univ t)
  have hf : 0 ≤ᵐ[M x] f := ae_of_all _ fun y => (sq_nonneg _).trans (he y 0)
  have hm' : Measurable f := by
    convert
      Finset.measurable_sup' (s := (univ : Finset (Fin T))) univ_nonempty
        (f := fun t y => (readout y t - padPath x t)^2)
        (fun t _ => ((hm t).sub measurable_const).pow_const 2) using 1
    funext y
    simp only [f,pathSquare,Finset.sup'_apply]
  let A := {y | ((r:ℝ)/2)^2 ≤ f y}
  have ha : MeasurableSet A := measurableSet_le measurable_const hm'
  have hu : (M x).real A ≤ β^2/((r:ℝ)/2)^2 := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    refine (mul_meas_ge_le_integral_of_nonneg hf (hi x) _).trans ?_
    have hb := acc x
    exact (Real.sqrt_le_iff.mp hb).2
  refine le_trans ?_ (measure_mono (s := Aᶜ) ?_)
  · rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
    change _ ≤ (M x).real Aᶜ
    rw [measureReal_compl ha,probReal_univ]
    linarith
  · intro y hy t
    have hh := (he y t).trans_lt (not_le.mp (show ¬ ((r:ℝ)/2)^2 ≤ f y from hy))
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) (by rwa [sq_abs])

/-- A direct lower bound on worst-case RMS error for any feasible block size. -/
theorem continual_matching_gap (h : ProbApproxDP M PadAdj ε δ)
    (hn : 2*r ≤ n) (hr : 0 < r) (ht : m*r ≤ T)
    (hδ : slack r ε δ ≤ 1/4) (hmany : 2*Real.exp (r*ε) < m)
    (readout : Ω → Fin T → ℝ) (hm : ∀ t, Measurable fun y => readout y t)
    (hi : ∀ x, Integrable (fun y => pathSquare x (readout y)) (M x)) :
    ∃ x, (r:ℝ)/4 < Real.sqrt (∫ y, pathSquare x (readout y) ∂M x) := by
  by_contra! hsmall
  have hh := continual_matching_rms h hn hr ht readout hm hi (r/4) hsmall
  have hp : (0:ℝ) < r := by exact_mod_cast hr
  rw [show ((r:ℝ)/4)^2 / (r/2)^2 = 1/4 by field_simp; ring] at hh
  linarith [mul_le_mul_of_nonneg_left hδ (Nat.cast_nonneg (α := ℝ) m)]

end PathPacking


theorem continual_matching_pure {T m r : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {M : Padded n T → Measure Ω} {ε : ℝ} (h : ProbPureDP M PadAdj ε)
    (hn : 2*r ≤ n) (hr : 0 < r) (ht : m*r ≤ T)
    (readout : Ω → Fin T → ℝ) (hm : ∀ t, Measurable fun y => readout y t)
    (η : ℝ) (acc : ∀ x, ENNReal.ofReal (1-η) ≤
      M x {y | ∀ t, |readout y t - padPath x t| < (r:ℝ)/2}) :
    m * (1-η) ≤ Real.exp (r*ε) := by
  simpa [slack] using continual_matching_lower
    (show ProbApproxDP M PadAdj ε 0 from ⟨h.1,h.2.1,le_rfl,h.2.2.approxDP⟩)
    hn hr ht readout hm η acc

theorem padded_witness {Ω : Type} [MeasurableSpace Ω]
    {M : Padded 16 120 → Measure Ω} (h : ProbApproxDP M PadAdj 1 (1/100))
    (readout : Ω → Fin 120 → ℝ) (hm : ∀ t, Measurable fun y => readout y t)
    (hi : ∀ x, Integrable (fun y => pathSquare x (readout y)) (M x)) :
    ∃ x, 3/4 < Real.sqrt (∫ y, pathSquare x (readout y) ∂M x) := by
  by_contra! hsmall
  have hh := continual_matching_rms h (r := 2) (m := 60) (by decide) (by decide)
    (by decide) readout hm hi (3/4) hsmall
  norm_num [slack,Finset.sum_range_succ] at hh
  rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add] at hh
  nlinarith [Real.exp_one_lt_d9,Real.exp_pos 1]

theorem padded_exact_rejected {ε δ : ℝ} (hd : δ < 1) :
    Fintype.card (Edge 16) = 120 ∧
    ¬ ProbApproxDP (fun x : Padded 16 120 => Measure.dirac (padPath x)) PadAdj ε δ := by
  constructor
  · have hc := clique_size (univ : Vertices 16)
    simp [clique,inside] at hc
    exact_mod_cast (show (Fintype.card (Edge 16):ℝ) = 120 by linarith)
  · let hn : 2*1 ≤ 16 := by decide
    let x : Padded 16 120 := burst hn 0 1
    have ha : PadAdj x (silent 16 120) := by
      exact ⟨0,by simp [x,burst,silent],fun j hj => by
        simp [x,burst,silent,hj]⟩
    have he : padPath x ≠ padPath (silent 16 120) := by
      intro hh
      have hh' := congrFun hh 0
      have hz : seen (silent 16 120) 0 = ∅ := by ext; simp [seen,silent]
      unfold x at hh'
      rw [burst_after hn _ _ (by decide),padPath,hz] at hh'
      have := nu_le (∅ : Graph 16)
      rw [card_empty] at this
      omega
    exact fun h => deterministic_not_approxDP (f := padPath) ha he ε hd h.2.2.2


section Fingerprint

/-- A column has d blocks of b incident edges, with prior weight q^d. -/
abbrev Heights (n L : ℕ) := Fin n → Fin (L+1)

variable {L b : ℕ}

def weight (q : ℝ) (x : Heights n L) := ∏ v, q^(x v).val

theorem column_average {q : ℝ} (hq : 0 < q) (v : Fin n) (F G : Heights n L → ℝ)
    (h : ∀ x, (∑ d : Fin (L+1), q^d.val * F (Function.update x v d)) ≤
      ∑ d : Fin (L+1), q^d.val * G (Function.update x v d)) :
    ∑ x, weight q x * F x ≤ ∑ x, weight q x * G x := by
  let swap : Heights n L × Fin (L+1) → Heights n L × Fin (L+1) :=
    fun p => (Function.update p.1 v p.2,p.1 v)
  have inv : Function.Involutive swap := by
    rintro ⟨x,d⟩
    simp [swap]
  have eq (f : Heights n L → ℝ) :
      (∑ x, weight q x * f x) * (∑ d : Fin (L+1), q^d.val) =
      ∑ x, weight q x * ∑ d : Fin (L+1), q^d.val * f (Function.update x v d) := by
    rw [sum_mul]
    simp only [mul_sum]
    rw [← Fintype.sum_prod_type',← Fintype.sum_prod_type']
    apply Fintype.sum_equiv (Equiv.ofBijective swap inv.bijective)
    rintro ⟨x,d⟩
    simp only [Equiv.ofBijective_apply,swap,Function.update_idem,Function.update_eq_self]
    unfold weight
    rw [← mul_prod_erase _ _ (mem_univ v),← mul_prod_erase _ (fun i => q^(Function.update x v d i).val)
      (mem_univ v),Function.update_self]
    have he : (∏ i ∈ univ.erase v, q^(Function.update x v d i).val) =
        ∏ i ∈ univ.erase v, q^(x i).val := prod_congr rfl fun i hi => by
      rw [Function.update_of_ne (mem_erase.mp hi).1]
    rw [he]
    ring
  have hp : 0 < ∑ d : Fin (L+1), q^d.val :=
    sum_pos (fun _ _ => by positivity) univ_nonempty
  apply (mul_le_mul_iff_left₀ hp).mp
  rw [eq,eq]
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x)
    (prod_nonneg fun _ _ => by positivity)

def staircase (b : ℕ) (x : Heights n L) : Graph n :=
  univ.filter fun e => b*L ≤ e.val.2.val ∧ e.val.1.val < b*(x e.val.2).val

theorem column_chain (b : ℕ) (x : Heights n L) (v : Fin n) (d : Fin L) :
    ∃ k ≤ b, AdjChain EdgeAdj k (staircase b (Function.update x v d.succ))
      (staircase b (Function.update x v d.castSucc)) := by
  let G := staircase b (Function.update x v d.succ)
  let H := staircase b (Function.update x v d.castSucc)
  have sub : H ⊆ G := by
    intro e he
    simp only [H,G,staircase,mem_filter,mem_univ,true_and] at *
    refine ⟨he.1,he.2.trans_le (Nat.mul_le_mul_left _ ?_)⟩
    by_cases h : e.val.2 = v <;> simp [h]
  refine ⟨_,?_,chain_sub sub⟩
  have aux (e : Edge n) (he : e ∈ G \ H) :
      e.val.2 = v ∧ b*d.val ≤ e.val.1.val ∧ e.val.1.val < b*d.val+b := by
    simp only [G,H,staircase,mem_sdiff,mem_filter,mem_univ,true_and] at he
    by_cases h : e.val.2 = v
    · simp [h,Nat.mul_succ] at he
      exact ⟨h,by omega⟩
    · simp [Function.update_of_ne h] at he
      exact False.elim ((he.2 he.1.1).not_gt he.1.2)
  refine le_trans ?_ (card_range b).le
  apply card_le_card_of_injOn (fun e => e.val.1.val-b*d.val)
  · intro e he
    have := aux e he
    apply mem_range.mpr
    dsimp only
    omega
  · intro e he f hf eq
    dsimp only at eq
    have := aux e he
    have := aux f hf
    apply Subtype.ext
    apply Prod.ext
    · exact Fin.ext (by omega)
    · exact (aux e he).1.trans (aux f hf).1.symm


def token (b : ℕ) (v : Fin n) (S : Vertices n) : ℝ :=
  if v ∈ S ∧ b ≤ S.card then b / (S.card:ℝ) else 0

theorem token_range (hb : 0 < b) (v : Fin n) (S : Vertices n) :
    token b v S ∈ Set.Icc (0:ℝ) 1 := by
  unfold token
  split
  · rename_i h
    have hc : (b:ℝ) ≤ S.card := by exact_mod_cast h.2
    exact ⟨by positivity,(div_le_one (lt_of_lt_of_le (by positivity) hc)).mpr hc⟩
  · exact ⟨le_rfl,zero_le_one⟩

theorem token_sum (hb : 0 < b) (S : Vertices n) : ∑ v, token b v S ≤ b := by
  by_cases h : b ≤ S.card
  · have hc : (S.card:ℝ) ≠ 0 := by exact_mod_cast (hb.trans_le h).ne'
    simp [token,h,mul_div_cancel₀ _ hc]
  · simp [token,h]

theorem staircase_density (hb : 0 < b) (x : Heights n L) (S : Vertices n) :
    density (staircase b x) S ≤ b + ∑ v, (x v).val * token b v S := by
  by_cases hs : b ≤ S.card
  · apply le_add_of_nonneg_of_le (by positivity)
    rw [density,card_eq_sum_ones (inside (staircase b x) S),Nat.cast_sum]
    rw [← sum_fiberwise _ (fun e : Edge n => e.val.2),sum_div]
    refine sum_le_sum fun v _ => ?_
    let F := (inside (staircase b x) S).filter fun e => e.val.2 = v
    have aux (e) (he : e ∈ F) : e.val.2 = v ∧ v ∈ S ∧ e.val.1.val < b*(x v).val := by
      simp only [F,inside,staircase,mem_filter] at he
      exact ⟨he.2,he.2 ▸ he.1.2.2,by rw [← he.2]; exact he.1.1.2.2⟩
    have hc : F.card ≤ b*(x v).val := by
      refine le_trans ?_ (card_range _).le
      apply card_le_card_of_injOn (fun e => e.val.1.val)
      · exact fun e he => mem_range.mpr (aux e he).2.2
      · exact fun e he f hf h => Subtype.ext (Prod.ext (Fin.ext h)
          ((aux e he).1.trans (aux f hf).1.symm))
    simp only [Nat.cast_one,sum_const,nsmul_eq_mul,mul_one]
    change (F.card:ℝ) / S.card ≤ _
    by_cases hv : v ∈ S
    · simp only [token,hv,hs,and_self,↓reduceIte,← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by rw [mul_comm]; exact_mod_cast hc) (by positivity)
    · have he : F = ∅ := eq_empty_of_forall_notMem fun e he => hv (aux e he).2.1
      simp [he,token,hv]
  · apply le_add_of_le_of_nonneg _ (sum_nonneg fun v _ =>
      mul_nonneg (by positivity) (token_range hb v S).1)
    have hc : inside (staircase b x) S ⊆ clique S := fun _ he =>
      mem_clique.mpr (mem_filter.mp he).2
    by_cases hz : S.card = 0
    · simp [density,hz]
    have h₁ : ((inside (staircase b x) S).card:ℝ) ≤ (clique S).card :=
      by exact_mod_cast card_le_card hc
    have h₂ : (S.card:ℝ) ≤ b := by exact_mod_cast (not_le.mp hs).le
    rw [density,div_le_iff₀ (by positivity)]
    nlinarith [clique_size S,Nat.cast_nonneg (α := ℝ) S.card]

variable {ε δ q : ℝ} {M : Graph n → Measure (Vertices n)}

theorem column_charge (h : ProbApproxDP M EdgeAdj ε δ) (hb : 0 < b)
    (hq : 0 < q) (L : ℕ) (v : Fin n) :
    let f := fun x : Heights n L => ∫ S, token b v S ∂M (staircase b x)
    (∑ x, weight q x * ((x v).val * f x)) ≤
      ∑ x, weight q x * (L*q*(Real.exp (b*ε)*f x + slack b ε δ)) := by
  intro f
  have := h.1
  have nn (x) : 0 ≤ f x := integral_nonneg fun S => (token_range hb v S).1
  have hs (k : ℕ) : 0 ≤ slack k ε δ :=
    mul_nonneg (sum_nonneg fun _ _ => Real.exp_nonneg _) h.2.2.1
  apply column_average hq v
  intro x
  let g (d : Fin (L+1)) := f (Function.update x v d)
  have step (d : Fin L) : g d.succ ≤ Real.exp (b*ε)*g d.castSucc + slack b ε δ := by
    obtain ⟨k,hk,hc⟩ := column_chain b x v d
    have hu : g d.succ ≤ Real.exp (k*ε)*g d.castSucc + slack k ε δ :=
      integral_le_of_approxDP_pair (hs k) (h.2.2.2.group_privacy h.2.2.1 k _ _ hc)
        Measurable.of_discrete (fun S => (token_range hb v S).1) (fun S => (token_range hb v S).2)
    refine hu.trans (add_le_add (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) h.2.1)) (nn _)) ?_)
    exact mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg (range_mono hk)
      (fun _ _ _ => Real.exp_nonneg _)) h.2.2.1
  simp only [Function.update_self]
  rw [Fin.sum_univ_succ,Fin.val_zero,Nat.cast_zero,zero_mul,mul_zero,zero_add,
    Fin.sum_univ_castSucc (fun d : Fin (L+1) => q^d.val *
      (L*q*(Real.exp (b*ε)*g d + slack b ε δ)))]
  refine le_add_of_le_of_nonneg (sum_le_sum ?_) (by
    have := nn (Function.update x v (Fin.last L))
    have := hs b
    unfold g
    positivity)
  intro d _
  rw [Fin.val_succ,Fin.val_castSucc,pow_succ]
  have hd : ((d.val+1:ℕ):ℝ) ≤ L := by exact_mod_cast d.isLt
  have hu := mul_le_mul hd (step d) (nn _) (Nat.cast_nonneg (α := ℝ) L)
  exact (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ q^d.val*q)).trans_eq (by ring)

/-- The columns of maximum height form a complete bipartite subgraph. -/
def tall (b : ℕ) (x : Heights n L) : Vertices n :=
  univ.filter fun v => b*L ≤ v.val ∧ x v = Fin.last L

def fraction (b : ℕ) (x : Heights n L) : ℝ :=
  (tall b x).card / ((b*L:ℕ) + ((tall b x).card:ℝ))

theorem staircase_opt (x : Heights n L) (hk : 0 < b*L) (hn : b*L ≤ n) :
    ∃ S : Vertices n, S.Nonempty ∧ (b*L:ℕ) * fraction b x ≤ density (staircase b x) S := by
  let left : Fin (b*L) → Fin n := fun i => ⟨i.val,i.isLt.trans_le hn⟩
  let S := univ.image left ∪ tall b x
  have hl (i) : left i ∈ S := mem_union_left _ (mem_image_of_mem _ (mem_univ i))
  have hs : S.Nonempty := ⟨_,hl ⟨0,hk⟩⟩
  have hc : S.card ≤ b*L+(tall b x).card :=
    (card_union_le _ _).trans (Nat.add_le_add_right
      (card_image_le.trans (by simp)) _)
  let edge : Fin (b*L) × ↥(tall b x) → Edge n := fun p =>
    ⟨(left p.1,p.2.val),p.1.isLt.trans_le (mem_filter.mp p.2.property).2.1⟩
  have he : b*L*(tall b x).card ≤ (inside (staircase b x) S).card := by
    have hh : (univ.image edge) ⊆ inside (staircase b x) S := by
      intro e he
      obtain ⟨⟨i,v⟩,_,rfl⟩ := mem_image.mp he
      obtain ⟨hv,ht⟩ := (mem_filter.mp v.property).2
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hv,by
        change i.val < b*(x v.val).val
        rw [ht,Fin.val_last]
        exact i.isLt⟩,hl i,mem_union_right _ v.property⟩
    have hi : Function.Injective edge := by
      intro i j h
      exact Prod.ext (Fin.ext (congrArg (fun e : Edge n => e.val.1.val) h))
        (Subtype.ext (congrArg (fun e : Edge n => e.val.2) h))
    simpa [card_image_of_injective _ hi] using card_le_card hh
  refine ⟨S,hs,?_⟩
  rw [fraction,density,← mul_div_assoc]
  exact div_le_div₀ (by positivity) (by exact_mod_cast he)
    (by exact_mod_cast card_pos.mpr hs) (by exact_mod_cast hc)

def reward (b : ℕ) (v : Fin n) (x : Heights n L) : ℝ :=
  if v ∈ tall b x then 1 - fraction b x else 0

theorem fraction_compl (hk : 0 < b*L) (x : Heights n L) :
    1 - fraction b x = (b*L:ℕ) / ((b*L:ℕ) + ((tall b x).card:ℝ)) := by
  have hp : (0:ℝ) < (b*L:ℕ) := by exact_mod_cast hk
  unfold fraction
  rw [sub_eq_iff_eq_add,← add_div,div_self (by positivity)]

theorem reward_nn (hk : 0 < b*L) (v : Fin n) (x : Heights n L) :
    0 ≤ reward b v x := by
  unfold reward
  split
  · rw [fraction_compl hk]
    positivity
  · exact le_rfl

theorem reward_charge (hk : 0 < b*L) (hq : 0 < q) (v : Fin n) (hv : b*L ≤ v.val) :
    let Z := ∑ d : Fin (L+1), q^d.val
    (∑ x : Heights n L, weight q x * (q^L*(1-fraction b x))) ≤
      ∑ x, weight q x * (2*Z*reward b v (x : Heights n L)) := by
  intro Z
  apply column_average hq v
  intro x
  let y := Function.update x v (Fin.last L)
  have hy : v ∈ tall b y := by simp [tall,y,hv]
  have aux (d : Fin (L+1)) :
      1-fraction b (Function.update x v d) ≤ 2*reward b v y := by
    let z := Function.update x v d
    have hc : (tall b y).card ≤ (tall b z).card+1 := by
      refine (card_le_card (show tall b y ⊆ insert v (tall b z) from ?_)).trans
        (card_insert_le _ _)
      intro w hw
      by_cases hwv : w = v
      · exact mem_insert.mpr (.inl hwv)
      · exact mem_insert.mpr (.inr (by simpa [tall,y,z,hwv] using hw))
    have hc' : ((tall b y).card:ℝ) ≤ (tall b z).card+1 := by exact_mod_cast hc
    have hp : (1:ℝ) ≤ (b*L:ℕ) := by exact_mod_cast hk
    change 1-fraction b z ≤ _
    simp only [reward,hy,↓reduceIte]
    rw [fraction_compl hk,fraction_compl hk,← mul_div_assoc,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (show ((b*L:ℕ):ℝ) + (tall b y).card ≤
        2*(((b*L:ℕ):ℝ) + (tall b z).card) by linarith [Nat.cast_nonneg (α := ℝ) (tall b z).card])
        (Nat.cast_nonneg (α := ℝ) (b*L))]
  calc
    _ ≤ ∑ d : Fin (L+1), q^d.val * (q^L*(2*reward b v y)) :=
      sum_le_sum fun d _ => mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (aux d) (by positivity)) (by positivity)
    _ = q^(Fin.last L).val * (2*Z*reward b v y) := by rw [← sum_mul,Fin.val_last]; unfold Z; ring
    _ ≤ _ := single_le_sum (f := fun d : Fin (L+1) =>
      q^d.val * (2*Z*reward b v (Function.update x v d)))
      (fun d _ => mul_nonneg (by positivity) (mul_nonneg
        (by unfold Z; positivity) (reward_nn hk _ _))) (mem_univ (Fin.last L))

theorem fraction_average (hk : 0 < b*L) (hq : 0 < q)
    (R : Vertices n) (hr : ∀ v ∈ R, b*L ≤ v.val)
    (large : 2*(∑ d : Fin (L+1), q^d.val)*(b*L:ℕ) ≤ R.card*q^L) :
    (∑ x : Heights n L, weight q x) ≤ 2*∑ x : Heights n L, weight q x * fraction b x := by
  let Z := ∑ d : Fin (L+1), q^d.val
  let K : ℝ := (b*L:ℕ)
  have hz : 0 < Z := sum_pos (fun _ _ => by positivity) univ_nonempty
  have hp : 0 < K := by unfold K; exact_mod_cast hk
  have hw (x : Heights n L) : 0 ≤ weight q x := prod_nonneg fun _ _ => by positivity
  have hu (x : Heights n L) : ∑ v ∈ R, reward b v x ≤ K*fraction b x := by
    refine (sum_le_univ_sum_of_nonneg (fun v => reward_nn hk v x)).trans_eq ?_
    simp only [reward,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    rw [fraction_compl hk]
    unfold K fraction
    ring
  have hh := sum_le_sum (s := R) (fun v hv => reward_charge hk hq v (hr v hv))
  rw [sum_comm,sum_comm (s := R)] at hh
  have ht : (∑ x : Heights n L, 2*Z*K*(weight q x - weight q x*fraction b x)) ≤
      ∑ x : Heights n L, 2*Z*K*(weight q x * fraction b x) := by
    refine le_trans (sum_le_sum ?_) (hh.trans (sum_le_sum ?_))
    · intro x _
      rw [sum_const,nsmul_eq_mul]
      have hnn : 0 ≤ 1-fraction b x := by rw [fraction_compl hk]; positivity
      have hle : 2*Z*K ≤ R.card*q^L := large
      nlinarith only [mul_le_mul_of_nonneg_right hle (mul_nonneg (hw x) hnn)]
    · intro x _
      rw [← mul_sum,← mul_sum]
      change weight q x * (2*Z*_) ≤ _
      nlinarith only [mul_le_mul_of_nonneg_left (hu x)
        (mul_nonneg (hw x) (by positivity : 0 ≤ 2*Z))]
  rw [← mul_sum,← mul_sum,sum_sub_distrib] at ht
  linarith [(mul_le_mul_iff_right₀ (by positivity : 0 < 2*Z*K)).mp ht]

theorem fingerprint_upper (h : ProbApproxDP M EdgeAdj ε δ) (hb : 0 < b)
    (hq : 0 < q) (L : ℕ) :
    (∑ x : Heights n L, weight q x * ∫ S, density (staircase b x) S ∂M (staircase b x)) ≤
    (∑ x : Heights n L, weight q x) *
      (b + L*q*(Real.exp (b*ε)*b + n*slack b ε δ)) := by
  have := h.1
  let f (x : Heights n L) (v : Fin n) := ∫ S, token b v S ∂M (staircase b x)
  have hw (x : Heights n L) : 0 ≤ weight q x := prod_nonneg fun _ _ => by positivity
  have hsum (x : Heights n L) : ∑ v, f x v ≤ b := by
    unfold f
    rw [← integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
    exact (integral_mono Integrable.of_finite (integrable_const _) (token_sum hb)).trans_eq (by simp)
  have hu (x : Heights n L) : (∫ S, density (staircase b x) S ∂M (staircase b x)) ≤
      b + ∑ v, (x v).val * f x v := by
    refine (integral_mono Integrable.of_finite Integrable.of_finite (staircase_density hb x)).trans_eq ?_
    rw [integral_add (integrable_const _) Integrable.of_finite,
      integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
    simp [integral_const_mul,f]
  have hh := sum_le_sum (s := univ) (fun v _ => column_charge h hb hq L v)
  dsimp only at hh
  rw [sum_comm,sum_comm (s := (univ : Vertices n))] at hh
  refine (sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hu x) (hw x))).trans ?_
  rw [mul_add (∑ x : Heights n L, weight q x),sum_mul,sum_mul]
  simp_rw [mul_add (weight q _) (b:ℝ),mul_sum]
  rw [sum_add_distrib]
  refine add_le_add le_rfl (hh.trans (sum_le_sum ?_))
  intro x _
  rw [← mul_sum,← mul_sum,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,
    card_univ,Fintype.card_fin]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add_left (mul_le_mul_of_nonneg_left (hsum x) (Real.exp_nonneg _)) _)
      (by positivity)) (hw x)

/-- Discrete fingerprinting lower bound. For fixed α take L ≥ 6α and
q = exp(-bε)/(2L). The population requirement is exponential in bLε,
and the privacy slack condition is nδ ≤ 1. -/
theorem fingerprint_lower (h : ProbApproxDP M EdgeAdj ε δ)
    (hb : 0 < b) (hL : 0 < L) (hn : b*L ≤ n) (hq : 0 < q)
    (budget : 2*L*q*Real.exp (b*ε) ≤ 1) (hd : n*δ ≤ 1)
    (R : Vertices n) (hr : ∀ v ∈ R, b*L ≤ v.val)
    (large : 2*(∑ d : Fin (L+1), q^d.val)*(b*L:ℕ) ≤ R.card*q^L)
    (α β : ℝ) (ha : 0 < α) (hα : 6*α ≤ L)
    (acc : ∀ G S, S.Nonempty → density G S / α - β ≤ ∫ U, density G U ∂M G) :
    (b*L:ℕ) / (6*α) ≤ β := by
  have hk := Nat.mul_pos hb hL
  have hs : slack b ε δ ≤ b * Real.exp (b*ε) * δ := by
    apply mul_le_mul_of_nonneg_right _ h.2.2.1
    have hu := sum_le_sum (s := range b) (f := fun i : ℕ => Real.exp ((i:ℝ)*ε))
      (g := fun _ => Real.exp (b*ε)) fun i hi => Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_range.mp hi).le) h.2.1)
    simpa using hu
  have hc : (b:ℝ) + L*q*(Real.exp (b*ε)*b + n*slack b ε δ) ≤ 2*b := by
    have hd' : n*slack b ε δ ≤ b*Real.exp (b*ε) := by
      nlinarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) n),
        mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ b*Real.exp (b*ε))]
    nlinarith only [mul_le_mul_of_nonneg_left hd' (by positivity : 0 ≤ L*q),
      mul_le_mul_of_nonneg_right budget (Nat.cast_nonneg (α := ℝ) b)]
  let W := ∑ x : Heights n L, weight q x
  have hw (x : Heights n L) : 0 < weight q x := prod_pos fun _ _ => by positivity
  have hp : 0 < W := sum_pos (fun x _ => hw x) univ_nonempty
  have hl (x : Heights n L) :
      weight q x * ((b*L:ℕ) * fraction b x / α - β) ≤
      weight q x * ∫ S, density (staircase b x) S ∂M (staircase b x) := by
    obtain ⟨S,hs,hu⟩ := staircase_opt x hk hn
    exact mul_le_mul_of_nonneg_left ((sub_le_sub (div_le_div_of_nonneg_right hu ha.le) (le_refl β)).trans (acc _ S hs)) (hw x).le
  have ht := (sum_le_sum (s := univ) (fun x _ => hl x)).trans
    ((fingerprint_upper h hb hq L).trans (mul_le_mul_of_nonneg_left hc hp.le))
  have eq (x : Heights n L) : weight q x * ((b*L:ℕ) * fraction b x / α - β) =
      ((b*L:ℕ):ℝ)/α * (weight q x * fraction b x) - weight q x * β := by ring
  simp_rw [eq] at ht
  rw [sum_sub_distrib,← mul_sum,← sum_mul] at ht
  have hh := fraction_average hk hq R hr large
  have hu : ((b*L:ℕ):ℝ)/α / 2 - β ≤ 2*b := by
    apply (mul_le_mul_iff_right₀ hp).mp
    unfold W
    linarith only [ht,mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ ((b*L:ℕ):ℝ)/α)]
  push_cast at hu ⊢
  field_simp at hu ⊢
  nlinarith [mul_le_mul_of_nonneg_left hα (Nat.cast_nonneg (α := ℝ) b)]

theorem fingerprint_population (h : ProbApproxDP M EdgeAdj ε δ)
    (hb : 0 < b) (hL : 0 < L) (hn : b*L ≤ n) (hd : n*δ ≤ 1)
    (large : 2*((L:ℝ)+1)*(b*L:ℕ)*(2*L*Real.exp (b*ε))^L ≤ (n-b*L:ℕ))
    (α β : ℝ) (ha : 0 < α) (hα : 6*α ≤ L)
    (acc : ∀ G S, S.Nonempty → density G S / α - β ≤ ∫ U, density G U ∂M G) :
    (b*L:ℕ) / (6*α) ≤ β := by
  let A := 2*L*Real.exp (b*ε)
  have he := Real.one_le_exp_iff.mpr (mul_nonneg (Nat.cast_nonneg (α := ℝ) b) h.2.1)
  have ha' : 1 ≤ A := by
    have hl : (1:ℝ) ≤ L := by exact_mod_cast hL
    unfold A
    nlinarith
  have hp : 0 < A := by linarith
  let f : Fin (b*L) → Fin n := fun i => ⟨i.val,i.isLt.trans_le hn⟩
  let R := univ \ univ.image f
  have hf : Function.Injective f := fun _ _ h => Fin.ext (congrArg (fun v : Fin n => v.val) h)
  have hc : R.card = n-b*L := by
    unfold R
    rw [card_sdiff_of_subset (subset_univ _),card_image_of_injective _ hf]
    simp
  have hr (v) (hv : v ∈ R) : b*L ≤ v.val := by
    by_contra! hlt
    exact (mem_sdiff.mp hv).2 (mem_image.mpr ⟨⟨v.val,hlt⟩,mem_univ _,rfl⟩)
  refine fingerprint_lower h hb hL hn (inv_pos.mpr hp) ?_ hd R hr ?_ α β ha hα acc
  · rw [mul_right_comm]
    exact (mul_inv_cancel₀ hp.ne').le
  · have hz : (∑ d : Fin (L+1), A⁻¹^d.val) ≤ (L:ℝ)+1 := by
      simpa using sum_le_sum (s := univ) (fun d : Fin (L+1) => fun _ =>
        pow_le_one₀ (inv_nonneg.mpr hp.le) (inv_le_one_of_one_le₀ ha') (n := d.val))
    rw [hc,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hz (by norm_num)) (by positivity)) (by positivity)) large

end Fingerprint


theorem matching_exact_tail {ε : ℝ} (he : 0 < ε) (G : Graph n) (t : ℕ) :
    matchingRelease ε he G {z | (t:ℤ) < |z - nu G|} =
      ENNReal.ofReal (2 * Real.exp (-ε) ^ (t+1) / (1 + Real.exp (-ε))) := by
  unfold matchingRelease discLapMech
  rw [PMF.toMeasure_map_apply _ _ _ Measurable.of_discrete (Set.to_countable _).measurableSet]
  simpa [Set.preimage,add_sub_cancel_left] using discLapPMF_tail_eq he t

theorem saturated_contrast :
    ProbApproxDP (pathRelease (n := 16) (T := 120)) Replacement 1 0 ∧
    (∀ x : Insertions 16 120, pathRMS x = 0) ∧
    ¬ ProbApproxDP (fun x : Padded 16 120 => Measure.dirac (padPath x)) PadAdj 1 0 := by
  have hh := padded_exact_rejected (ε := 1) (δ := 0) zero_lt_one
  exact ⟨saturated_private hh.1.symm,exactPath_zero,hh.2⟩

section Checkpoints

variable {T m : ℕ}

theorem nu_sdiff (G H : Graph n) : nu G ≤ nu H + (G \ H).card := by
  apply Finset.sup_le
  intro F hF
  split
  · rename_i hm
    have h₁ := nu_ge (show F ∩ H ⊆ H from inter_subset_right)
      (show IsMatching (F ∩ H) from fun v => le_trans
        (Int.ofNat_le.mpr (card_le_card (filter_subset_filter _ inter_subset_left))) (hm v))
    have h₂ : (F \ H).card ≤ (G \ H).card :=
      card_le_card (sdiff_subset_sdiff (mem_powerset.mp hF) (Subset.refl _))
    have := card_sdiff_add_card_inter F H
    omega
  · exact Nat.zero_le _

theorem pad_sensitivity (t : Fin T) (x y : Padded n T) (h : PadAdj x y) :
    |(padPath x t:ℤ) - padPath y t| ≤ 1 := by
  have aux (a b : Padded n T) (ha : PadAdj a b) : padPath a t ≤ padPath b t + 1 := by
    refine (nu_sdiff _ _).trans (Nat.add_le_add_left ?_ _)
    obtain ⟨i,_,hi⟩ := ha
    have hh (e) (he : e ∈ seen a t \ seen b t) : a.val i = some e := by
      obtain ⟨he,hb⟩ := mem_sdiff.mp he
      obtain ⟨j,hj,hje⟩ := (mem_filter.mp he).2
      by_cases hji : j = i
      · exact hji ▸ hje
      exact False.elim (hb (mem_filter.mpr ⟨mem_univ _,j,hj,(hi j hji).symm.trans hje⟩))
    exact card_le_one.mpr fun e he f hf => Option.some.inj ((hh e he).symm.trans (hh f hf))
  have h₁ := aux x y h
  obtain ⟨i,hi,hj⟩ := h
  have h₂ := aux y x ⟨i,hi.symm,fun j hji => (hj j hji).symm⟩
  rw [abs_le]
  omega

theorem pad_drift (x : Padded n T) (s t : Fin T) (hst : s ≤ t) :
    padPath x s ≤ padPath x t ∧ padPath x t ≤ padPath x s + (t.val-s.val) := by
  have sub : seen x s ⊆ seen x t := by
    intro e he
    obtain ⟨i,hi,he⟩ := (mem_filter.mp he).2
    exact mem_filter.mpr ⟨mem_univ _,i,hi.trans hst,he⟩
  constructor
  · simpa [sdiff_eq_empty_iff_subset.mpr sub,padPath] using nu_sdiff (seen x s) (seen x t)
  · refine (nu_sdiff _ _).trans (Nat.add_le_add_left ?_ _)
    let D := seen x t \ seen x s
    have pick (e : ↥D) : ∃ i : Fin T, s < i ∧ i ≤ t ∧ x.val i = some e.val := by
      obtain ⟨he,hs⟩ := mem_sdiff.mp e.property
      obtain ⟨i,hi,he⟩ := (mem_filter.mp he).2
      exact ⟨i,lt_of_not_ge fun h => hs (mem_filter.mpr ⟨mem_univ _,i,h,he⟩),hi,he⟩
    choose i hi ht he using pick
    let j : ↥D → Fin (t.val-s.val) := fun e => ⟨(i e).val-s.val-1,by
      have := hi e; have := ht e; omega⟩
    have hj : Function.Injective j := by
      intro e f h
      have h' := congrArg Fin.val h
      dsimp [j] at h'
      have hi' : i e = i f := Fin.ext (by have := hi e; have := hi f; omega)
      exact Subtype.ext (Option.some.inj ((he e).symm.trans ((congrArg x.val hi').trans (he f))))
    simpa only [Fintype.card_coe,Fintype.card_fin,D] using Fintype.card_le_of_injective j hj

def checkLaw (s : Fin m → Fin T) (ε : ℝ) (he : 0 < ε) (j : Fin m) (x : Padded n T) :=
  (discLapMech (fun y : Padded n T => (padPath y (s j):ℤ)) 1 (by decide) ε he x).toMeasure

instance (s : Fin m → Fin T) (ε : ℝ) (he : 0 < ε) (j : Fin m) (x : Padded n T) :
    IsProbabilityMeasure (checkLaw s ε he j x) := by unfold checkLaw; infer_instance

def checkpoints (s : Fin m → Fin T) (ε : ℝ) (he : 0 < ε) (x : Padded n T) :=
  Measure.pi fun j => checkLaw s ε he j x

theorem checkpoint_private (s : Fin m → Fin T) {ε : ℝ} (he : 0 < ε) :
    ProbPureDP (checkpoints (n := n) s ε he) PadAdj (m*ε) := by
  refine ⟨fun _ => by unfold checkpoints; infer_instance,by positivity,?_⟩
  refine (PureDP.pi_comp (β := fun _ => ℤ) (M := checkLaw s ε he) (ε := fun _ => ε)
    (fun j => discLapMech_pureDP (by decide : 0 < 1) he (pad_sensitivity (s j)))).mono ?_
  simp

theorem checkpoint_utility (s : Fin m → Fin T) (j : Fin T → Fin m) (B : ℕ)
    (past : ∀ t, s (j t) ≤ t) (lag : ∀ t, t.val - (s (j t)).val ≤ B)
    {ε : ℝ} (he : 0 < ε) (x : Padded n T) (a : ℕ) :
    checkpoints s ε he x {z | ∃ t, (a:ℤ)+B < |z (j t) - padPath x t|} ≤
      m * ENNReal.ofReal (Real.exp (-ε*a)) := by
  let μ := fun i => checkLaw s ε he i x
  let E (i : Fin m) := {k : ℤ | (a:ℤ) < |k - padPath x (s i)|}
  let A (i : Fin m) := (Function.eval i : (Fin m → ℤ) → ℤ) ⁻¹' E i
  have hu (i) : Measure.pi μ (A i) ≤ ENNReal.ofReal (Real.exp (-ε*a)) := by
    unfold A
    rw [← Measure.map_apply (measurable_pi_apply i) (Set.to_countable _).measurableSet,
        (measurePreserving_eval μ i).map_eq]
    exact lap_tail (fun y : Padded n T => padPath y (s i)) x he a
  refine (measure_mono (t := ⋃ i, A i) ?_).trans ((measure_iUnion_le A).trans ?_)
  · rintro z ⟨t,ht⟩
    refine Set.mem_iUnion.mpr ⟨j t,?_⟩
    change (a:ℤ) < |z (j t) - padPath x (s (j t))|
    have := pad_drift x _ t (past t)
    have := lag t
    rw [lt_abs] at ht ⊢
    omega
  · rw [tsum_fintype]
    simpa [checkpoints,μ] using sum_le_sum (s := univ) (fun i _ => hu i)

end Checkpoints


section Grid

variable {m b : ℕ}

theorem layer_entropy (i : Fin n) (hm : n ≤ m*(i.val+1)) :
    (Fintype.card (Layer i):ℝ) ≤ (Real.exp 1*m)^(i.val+1) := by
  let k := i.val+1
  unfold Layer
  rw [Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin]
  have h : (k:ℝ)^k / k.factorial ≤ Real.exp k := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) (k+1))
    exact single_le_sum (f := fun j => (k:ℝ)^j / j.factorial)
      (fun j _ => by positivity) (mem_range.mpr (Nat.lt_succ_self k))
  change (n.choose k:ℝ) ≤ (Real.exp 1*m)^k
  rw [mul_pow,← Real.exp_natCast_mul,mul_one]
  refine (Nat.choose_le_pow_div (α := ℝ) k n).trans ?_
  have hn : (n:ℝ) ≤ k*(m:ℝ) := by rw [mul_comm]; exact_mod_cast hm
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hn k)
    (by positivity : 0 ≤ (k.factorial:ℝ))).trans ?_
  rw [mul_pow,mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right h (by positivity)

variable [NeZero n] [NeZero m]

def gridIndex (n b : ℕ) [NeZero n] (j : Fin m) : Fin n :=
  ⟨min ((j.val+1)*b) n - 1,by have := NeZero.ne n; omega⟩

omit [NeZero m] in
theorem grid_size (hb : 0 < b) (j : Fin m) :
    (gridIndex n b j).val + 1 = min ((j.val+1)*b) n := by
  exact Nat.sub_add_cancel (le_min (Nat.mul_pos (Nat.succ_pos j.val) hb)
    (Nat.pos_of_ne_zero (NeZero.ne n)))

def gridScore (b : ℕ) (G : Graph n) (j : Fin m) := best G (gridIndex n b j)

def gridRelease (m b : ℕ) [NeZero m] (ε : ℝ) (G : Graph n) :=
  ((expMechPMF (gridScore (m := m) b) (1/2) (ε/2) G).bind
    (fun j => within ε G (gridIndex n b j))).toMeasure

theorem grid_private (b : ℕ) {ε : ℝ} (he : 0 ≤ ε) :
    ProbPureDP (gridRelease (n := n) m b ε) EdgeAdj ε := by
  refine ⟨fun _ => by unfold gridRelease; infer_instance,he,?_⟩
  let Q (G : Graph n) (j : Fin m) := within ε G (gridIndex n b j)
  have h₁ : PureDP (fun G : Graph n =>
      (expMechPMF (gridScore (m := m) b) (1/2) (ε/2) G).toMeasure) EdgeAdj (ε/2) :=
    expMechPMF_pureDP (by norm_num) (div_nonneg he (by norm_num)) (fun G H h j => best_sens G H h _)
  have h₂ (j : Fin m) : PureDP (fun G => (Q G j).toMeasure) EdgeAdj (ε/2) :=
    (expMechPMF_pureDP zero_lt_one (div_nonneg he (by norm_num))
      (edges_sens (gridIndex n b j))).postprocess_pmf_map _
  exact (PureDP.adaptive_pmf_bind (P₂ := Q) h₁ h₂).mono (by linarith)

theorem grid_round (hb : 0 < b) (hm : n ≤ m*b) (G : Graph n) :
    optScore best G ≤ optScore (gridScore (m := m) b) G + b/2 := by
  apply Finset.sup'_le univ_nonempty
  intro i _
  apply Finset.sup'_le univ_nonempty
  intro S _
  let j : Fin m := ⟨i.val / b,(Nat.div_lt_iff_lt_mul hb).mpr (i.isLt.trans_le hm)⟩
  let k := (gridIndex n b j).val + 1
  have hj : j.val*b ≤ i.val := Nat.div_mul_le_self _ _
  have hj' : i.val < (j.val+1)*b := (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self _)
  have hk : S.val.card ≤ k ∧ k ≤ n ∧ k ≤ S.val.card+b := by
    unfold k
    rw [grid_size hb,layer_card]
    rw [Nat.succ_mul] at hj' ⊢
    omega
  obtain ⟨U,hU,_,hc⟩ := exists_subsuperset_card_eq (subset_univ S.val) hk.1
    (by simpa using hk.2.1)
  let u : Layer (gridIndex n b j) := ⟨U,mem_powersetCard.mpr ⟨subset_univ _,hc⟩⟩
  have hu : density G U ≤ optScore (gridScore (m := m) b) G :=
    (Finset.le_sup' (fun s : Layer (gridIndex n b j) => density G s.val) (mem_univ u)).trans
      (Finset.le_sup' (gridScore b G) (mem_univ j))
  refine le_trans ?_ (add_le_add_left hu _)
  have h₁ : inside G S.val ⊆ inside G U := by
    intro e he
    obtain ⟨he,hx,hy⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨he,hU hx,hU hy⟩
  have h₂ : inside G S.val ⊆ clique S.val := fun _ h => mem_clique.mpr (mem_filter.mp h).2
  have hs : (0:ℝ) < S.val.card := by rw [layer_card]; positivity
  have hk' : (S.val.card:ℝ) ≤ U.card := by exact_mod_cast card_le_card hU
  have hk'' : (U.card:ℝ) ≤ S.val.card+b := by exact_mod_cast hc.le.trans hk.2.2
  have hle : (density G S.val) ≤ (S.val.card:ℝ)/2 := by
    rw [density,div_le_iff₀ hs]
    have h₃ : ((inside G S.val).card:ℝ) ≤ (clique S.val).card := by exact_mod_cast card_le_card h₂
    linarith [clique_size S.val]
  have h₃ : density G S.val * S.val.card ≤ ((inside G U).card:ℝ) := by
    rw [density,div_mul_cancel₀ _ hs.ne']
    exact_mod_cast card_le_card h₁
  rw [← sub_le_iff_le_add]
  change density G S.val - _ ≤ ((inside G U).card:ℝ) / U.card
  rw [le_div_iff₀ (hs.trans_le hk')]
  nlinarith [mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hk'),
    mul_le_mul_of_nonneg_left (show (U.card:ℝ)-S.val.card ≤ b by linarith) hs.le,
    mul_le_mul_of_nonneg_left hk' (Nat.cast_nonneg (α := ℝ) b)]

/-- Size grid with mesh b. Taking m = ⌈n/b⌉ and b near 1/ε gives the
logarithmic dependence on nε without a continuous threshold sampler. -/
theorem grid_log (hb : 0 < b) (hbn : b ≤ n) (hm : n ≤ m*b)
    {ε γ : ℝ} (he : 0 < ε) (hg : 0 < γ) (hg' : γ ≤ 1) (G : Graph n) :
    gridRelease m b ε G {S | S = ∅ ∨ density G S ≤ optScore best G -
      (b/2 + (6*Real.log (2*m/γ)+4)/ε)} ≤ ENNReal.ofReal γ := by
  let L := Real.log (2*m/γ)
  let a := 2*L/ε
  let c := 4*(L+1)/ε
  have hp : (0:ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have h₁ : m * Real.exp (-(ε*a/2)) = γ/2 := by
    rw [show ε*a/2 = L by unfold a; field_simp,Real.exp_neg]
    unfold L
    rw [Real.exp_log (by positivity)]
    field_simp
  have h₂ : Real.exp 1*m * Real.exp (-(ε*c/4)) = γ/2 := by
    rw [← h₁,mul_comm (Real.exp 1),mul_assoc,← Real.exp_add]
    congr 2
    unfold a c
    field_simp
    ring
  let P := expMechPMF (gridScore (m := m) b) (1/2) (ε/2) G
  let A := {j : Fin m | gridScore b G j ≤ optScore (gridScore (m := m) b) G - a}
  have ha : P.toMeasure A ≤ ENNReal.ofReal (γ/2) := by
    rw [← h₁]
    simpa only [P,A,Fintype.card_fin,show ε/2*a/(2*(1/2)) = ε*a/2 by ring] using
      expMechPMF_utility_tail (gridScore (m := m) b) (by norm_num : (0:ℝ) < 1/2)
        (half_pos he).le G a
  refine (bind_failure P (fun j => within ε G (gridIndex n b j)) A _
    (ENNReal.ofReal (γ/2)) ?_).trans ((add_le_add_left ha _).trans_eq ?_)
  · intro j hj
    have hl : b ≤ (gridIndex n b j).val + 1 := by
      rw [grid_size hb]
      exact le_min (Nat.le_mul_of_pos_left b (Nat.succ_pos _)) hbn
    rw [← h₂]
    refine (measure_mono ?_).trans (within_count he.le G _ c (by positivity)
      (layer_entropy _ (hm.trans (Nat.mul_le_mul_left m hl))) (by rw [h₂]; linarith))
    intro S hS
    rcases hS with hS|hS
    · exact Or.inl hS
    right
    change ¬ best G (gridIndex n b j) ≤ optScore (gridScore (m := m) b) G - a at hj
    have heq : (6*Real.log (2*m/γ)+4)/ε = a+c := by unfold a c L; ring
    rw [heq] at hS
    linarith [grid_round hb hm G]
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity),add_halves]

end Grid


section Hybrid

def nextLevel (E γ a : ℝ) := a + max (2*E+2) (γ*a)

/-- The comparison noise is query noise minus the current threshold noise.
Only one advance is permitted per tick. -/
def advance (E γ a u z : ℝ) :=
  if nextLevel E γ a ≤ u+z then nextLevel E γ a else a

def hybridLevel {T : ℕ} (x : Padded n T) (E γ : ℝ) (z : Fin T → ℝ) : ℕ → ℝ :=
  Nat.rec 0 fun t a => if h : t < T then
    advance E γ a (padPath x ⟨t,h⟩) (z ⟨t,h⟩) else 0

theorem hybrid_succ {T : ℕ} (x : Padded n T) (E γ : ℝ) (z : Fin T → ℝ)
    {t : ℕ} (ht : t < T) : hybridLevel x E γ z (t+1) =
      advance E γ (hybridLevel x E γ z t) (padPath x ⟨t,ht⟩) (z ⟨t,ht⟩) := by
  change (if h : t < T then advance E γ (hybridLevel x E γ z t)
    (padPath x ⟨t,h⟩) (z ⟨t,h⟩) else 0) = _
  simp [ht]

theorem advance_invariant {E γ a u v z : ℝ} (he : 0 ≤ E) (hz : |z| ≤ E)
    (lo : a ≤ u+E) (hi : u < nextLevel E γ a + E) (hu : u ≤ v) (hv : v ≤ u+1) :
    advance E γ a v z ≤ v+E ∧ v < nextLevel E γ (advance E γ a v z) + E := by
  obtain ⟨hz₁,hz₂⟩ := abs_le.mp hz
  unfold advance
  split
  · have hh : nextLevel E γ a + (2*E+2) ≤ nextLevel E γ (nextLevel E γ a) :=
      add_le_add_right (le_max_left _ _) _
    constructor <;> linarith
  · constructor <;> linarith

theorem hybrid_utility {T : ℕ} (x : Padded n T) {E γ : ℝ} (he : 0 ≤ E) (hg : 0 ≤ γ)
    (z : Fin T → ℝ) (hz : ∀ t, |z t| ≤ E) (t : Fin T) :
    |hybridLevel x E γ z (t.val+1) - padPath x t| ≤ γ*padPath x t + (3+γ)*E + 2 := by
  have inv (i : ℕ) (hi : i < T) :
      hybridLevel x E γ z (i+1) ≤ padPath x ⟨i,hi⟩ + E ∧
      (padPath x ⟨i,hi⟩:ℝ) < nextLevel E γ (hybridLevel x E γ z (i+1)) + E := by
    induction i with
    | zero =>
      have hc : padPath x ⟨0,hi⟩ ≤ 1 := by
        refine (nu_le _).trans (card_le_one.mpr ?_)
        intro e he f hf
        obtain ⟨i,hi',he⟩ := (mem_filter.mp he).2
        obtain ⟨j,hj',hf⟩ := (mem_filter.mp hf).2
        have hij : i = j := Fin.ext (by
          change i.val ≤ 0 at hi'
          change j.val ≤ 0 at hj'
          omega)
        exact Option.some.inj (he.symm.trans ((congrArg x.val hij).trans hf))
      rw [hybrid_succ x E γ z hi,show hybridLevel x E γ z 0 = 0 by rfl]
      exact advance_invariant (γ := γ) (u := 0) he (hz _) (by linarith)
        (by unfold nextLevel; linarith [le_max_left (2*E+2) (γ*0)])
        (by positivity) (by simpa using (show (padPath x ⟨0,hi⟩:ℝ) ≤ 1 by exact_mod_cast hc))
    | succ i ih =>
      have hi' : i < T := by omega
      obtain ⟨hl,hu⟩ := ih hi'
      have hd := pad_drift x ⟨i,hi'⟩ ⟨i+1,hi⟩ (by simp)
      rw [hybrid_succ x E γ z hi]
      exact advance_invariant he (hz _) hl hu (by exact_mod_cast hd.1)
        (by exact_mod_cast (show padPath x ⟨i+1,hi⟩ ≤ padPath x ⟨i,hi'⟩ + 1 by
          simpa using hd.2))
  obtain ⟨hl,hu⟩ := inv t.val t.isLt
  have hn := mul_nonneg hg (Nat.cast_nonneg (α := ℝ) (padPath x t))
  have hm := mul_le_mul_of_nonneg_left hl hg
  rw [abs_le]
  unfold nextLevel at hu
  rcases max_choice (2*E+2) (γ*hybridLevel x E γ z (t.val+1)) with hh|hh <;>
    rw [hh] at hu <;> constructor <;> nlinarith

end Hybrid

end DPTheory.EdgeGraph
end
end

#print axioms DPTheory.EdgeGraph.pad_online
#print axioms DPTheory.EdgeGraph.burst_chain
#print axioms DPTheory.EdgeGraph.burst_before
#print axioms DPTheory.EdgeGraph.burst_after
#print axioms DPTheory.EdgeGraph.continual_matching_lower
#print axioms DPTheory.EdgeGraph.continual_matching_pure
#print axioms DPTheory.EdgeGraph.continual_matching_rms
#print axioms DPTheory.EdgeGraph.continual_matching_gap
#print axioms DPTheory.EdgeGraph.matching_exact_tail
#print axioms DPTheory.EdgeGraph.saturated_contrast
#print axioms DPTheory.EdgeGraph.padded_witness
#print axioms DPTheory.EdgeGraph.padded_exact_rejected
#print axioms DPTheory.EdgeGraph.column_average
#print axioms DPTheory.EdgeGraph.column_charge
#print axioms DPTheory.EdgeGraph.staircase_density
#print axioms DPTheory.EdgeGraph.staircase_opt
#print axioms DPTheory.EdgeGraph.fraction_average
#print axioms DPTheory.EdgeGraph.fingerprint_upper
#print axioms DPTheory.EdgeGraph.fingerprint_lower
#print axioms DPTheory.EdgeGraph.fingerprint_population
#print axioms DPTheory.EdgeGraph.pad_sensitivity
#print axioms DPTheory.EdgeGraph.pad_drift
#print axioms DPTheory.EdgeGraph.checkpoint_private
#print axioms DPTheory.EdgeGraph.checkpoint_utility
#print axioms DPTheory.EdgeGraph.within_count
#print axioms DPTheory.EdgeGraph.layer_entropy
#print axioms DPTheory.EdgeGraph.grid_private
#print axioms DPTheory.EdgeGraph.grid_round
#print axioms DPTheory.EdgeGraph.grid_log
#print axioms DPTheory.EdgeGraph.advance_invariant
#print axioms DPTheory.EdgeGraph.hybrid_utility
#print axioms DPTheory.EdgeGraph.saturated_rigid
#print axioms DPTheory.EdgeGraph.saturated_counterexample
#print axioms DPTheory.EdgeGraph.bernoulli_correlation
#print axioms DPTheory.EdgeGraph.bit_gap
#print axioms DPTheory.EdgeGraph.bit_cube
#print axioms DPTheory.EdgeGraph.density_sens
#print axioms DPTheory.EdgeGraph.one_vertex_removal
#print axioms DPTheory.EdgeGraph.density_lower
#print axioms DPTheory.EdgeGraph.dense_private
#print axioms DPTheory.EdgeGraph.dense_utility
#print axioms DPTheory.EdgeGraph.dense_log
#print axioms DPTheory.EdgeGraph.nu_sens
#print axioms DPTheory.EdgeGraph.matching_private
#print axioms DPTheory.EdgeGraph.matching_utility
#print axioms DPTheory.EdgeGraph.matching_lower
#print axioms DPTheory.EdgeGraph.kernel_degree
#print axioms DPTheory.EdgeGraph.kernel_size
#print axioms DPTheory.EdgeGraph.cut_lower
#print axioms DPTheory.EdgeGraph.degree_private
#print axioms DPTheory.EdgeGraph.degreeSum_weights
#print axioms DPTheory.EdgeGraph.degreeSum_bias
#print axioms DPTheory.EdgeGraph.spectral_utility
#print axioms DPTheory.EdgeGraph.planted_lower
#print axioms DPTheory.EdgeGraph.star_packing
#print axioms DPTheory.EdgeGraph.spectral_cut_lower
#print axioms DPTheory.EdgeGraph.relax
#print axioms DPTheory.EdgeGraph.density_witness
#print axioms DPTheory.EdgeGraph.density_lower_witness
#print axioms DPTheory.EdgeGraph.matching_witness
#print axioms DPTheory.EdgeGraph.matching_lower_witness
#print axioms DPTheory.EdgeGraph.kernel_witness
#print axioms DPTheory.EdgeGraph.spectral_witness
#print axioms DPTheory.EdgeGraph.cut_witness
#print axioms DPTheory.EdgeGraph.planted_witness
#print axioms DPTheory.EdgeGraph.star_witness
#print axioms DPTheory.EdgeGraph.zero_rejected
#print axioms DPTheory.EdgeGraph.exact_rejected
#print axioms DPTheory.EdgeGraph.input_independent_rejected

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  for (c, ci) in env.constants.map₂.toList do
    if ci.isUnsafe || ci.isPartial || Lean.isExtern env c ||
        (Lean.Compiler.getImplementedBy? env c).isSome then
      throwError "Forbidden declaration or implementation on {c}"
    match ci with
    | .axiomInfo _ | .opaqueInfo _ => throwError "Local axiom or opaque declaration {c}"
    | _ => pure ()
    let axioms ← liftCoreM <| Lean.collectAxioms c
    for ax in axioms do
      if !allowed.contains ax then
        throwError "{c} depends on disallowed axiom {ax}"
    checked := checked + 1
  if checked == 0 then throwError "Empty audit"
  logInfo m!"EdgeDPGraphAlgorithms gate PASSED: {checked} local declarations checked; 0 sorry, 0 custom axioms, 0 opaque, 0 unsafe/partial/extern/implemented_by; all axioms ⊆ \{propext, Classical.choice, Quot.sound}."
